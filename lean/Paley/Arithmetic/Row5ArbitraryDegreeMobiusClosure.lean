/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Row5TwoPermMellinClosure
import all Paley.Arithmetic.Row5TwoPermMellinClosure
import all Paley.Arithmetic.Row5MellinCommutationCollapse
import all Paley.Arithmetic.Row5UnifiedClosureAndResidual
import all Paley.Arithmetic.Row5EvenInversionAndPureCovariantClosure
import all Paley.Arithmetic.Row5TwoUShiftedLegendre
import all Paley.Arithmetic.Row5PureCovariantMarginalClosure
import Mathlib.Tactic

/-!
# Arbitrary-degree Möbius cuts in Row 5

The convolution convention is `C x y = f (y * x⁻¹)`. After removing the pole,
the diagonal sum runs over all but two field elements. The operator norm controls
both the full sum and the omitted values. Only the inverse pairs have an exceptional
dilation, whose contribution is governed by the normalized trace.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.Row5ArbitraryDegreeMobiusClosurePush

open Paley.FreeProb Row5ExactFrozen Row5ResidualSingleMellin Row5AllSingleUClosed
open Row5TwoUCollapse AppendixAAdmissible AppendixAMellinStep AppendixAMellinMulti
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics AppendixAColumnL2 AppendixAL2
open MellinOnlyPathClassification Paley.FreeProb.Row5FromMellinOnlyOpenWord
open Row5EvenInversionAndPureCovariantClosure Row5PureCovariantMarginalClosure
open Row5UnifiedClosureAndResidualPush

open Row5MellinCommutationCollapsePush Row5TwoUShiftedLegendre
open Row5OddInversionCovarianceClosure MellinOpenWord

open Row5CycleWitnessAndBalancedCovClosure Row5TwoPermMellinClosurePush

section Field

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable (hq : Fintype.card K % 4 = 1)

local notation "q" => (Fintype.card K : ℝ)
local notation "J" => permTorusMat K permRj
local notation "R" => permTorusMat K permRr

variable {f : Kˣ → ℝ} {M : ℝ}

private theorem row (f : Kˣ → ℝ) (x : Kˣ) :
    ∑ y, convMat f x y = ∑ y, f y :=
  Equiv.sum_comp (Equiv.mulRight x⁻¹) f

theorem abs_sum_le_of_matOpNormLe_convMat (h : Quartet.matOpNormLe (convMat f) M) :
    |∑ u, f u| ≤ M := by
  have e := h.2 (fun _ => 1)
  simp only [Matrix.mulVec, dotProduct, mul_one, row, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← sq, one_pow] at e
  rw [mul_comm (M ^ 2)] at e
  exact le_of_sq_le_sq (by rw [sq_abs]; exact le_of_mul_le_mul_left e card_units_real_pos) h.1

theorem sum_sq_le_of_matOpNormLe_convMat (h : Quartet.matOpNormLe (convMat f) M) :
    ∑ u, f u ^ 2 ≤ M ^ 2 := sum_sq_le_of_matOpNormLe h

theorem convMat_apply_one_eq_normTrace (f : Kˣ → ℝ) :
    f 1 = (convMat f).trace / (Fintype.card Kˣ : ℝ) := by
  rw [trace_convMat, mul_div_cancel_left₀ _ card_units_real_pos.ne']

private def extZero (f : Kˣ → ℝ) (x : K) : ℝ :=
  if h : x ≠ 0 then f (Units.mk0 x h) else 0

omit [Fintype K] in
private theorem ext_unit (f : Kˣ → ℝ) (x : Kˣ) : extZero f x = f x := by
  simp [extZero, x.ne_zero]

/-- The kernel is extended by zero so that both missing values can be counted in `K`. -/
private theorem partial_sum (h : Quartet.matOpNormLe (convMat f) M)
    (s : Finset Kˣ) (hs : s.card + 2 = Fintype.card K) (g : Kˣ → K)
    (hi : Set.InjOn g s) : |∑ x ∈ s, extZero f (g x)| ≤ 3 * M := by
  have e : ∑ x : K, extZero f x = ∑ u, f u := by
    rw [AppendixAS3.sum_eq_zero_add_sum_units]
    simp [ext_unit, show extZero f 0 = 0 by simp [extZero]]
  have b (x : K) : |extZero f x| ≤ M := by
    unfold extZero
    split
    · apply le_of_sq_le_sq _ h.1
      rw [sq_abs]
      exact (Finset.single_le_sum (f := fun u => f u ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ _)).trans (sum_sq_le_of_matOpNormLe h)
    · simpa using h.1
  rw [← Finset.sum_image hi]
  have hc := Finset.card_add_card_compl (s.image g)
  rw [Finset.card_image_of_injOn hi] at hc
  have he := Finset.sum_add_sum_compl (s.image g) (extZero f)
  rw [e] at he
  rw [eq_sub_of_add_eq he]
  refine (abs_sub _ _).trans ((add_le_add (abs_sum_le_of_matOpNormLe_convMat h)
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => b x))).trans ?_)
  rw [Finset.sum_const, show (s.image g)ᶜ.card = 2 by omega]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  linarith

private def block (f : Kˣ → ℝ) (r : Bool) :=
  R * (convMat f * (if r then R else 1))

private theorem entry (f : Kˣ → ℝ) (r : Bool) (t x : Kˣ) :
    block f r (t * x) x =
      extZero f ((if r then 1 - (x : K) else x) / (1 - (t : K) * x)) := by
  have inner (y : Kˣ) : (convMat f * (if r then R else 1)) y x =
      extZero f ((if r then 1 - (x : K) else x) / y) := by
    have aux (z : Kˣ) : convMat f y z = extZero f ((z : K) / y) := by
      rw [div_eq_mul_inv, ← Units.val_inv_eq_inv_val, ← Units.val_mul, ext_unit]
      rfl
    cases r
    · simpa using aux x
    have hr (w : Kˣ) : R w x = if (w : K) = 1 - x then 1 else 0 := by
      rw [← Matrix.transpose_apply (R), permTorusMat_transpose,
        show permRr⁻¹ = permRr by decide, AppendixASheaf.permTorusMat_permRr_apply]
    simp only [ite_true, Matrix.mul_apply, hr, mul_ite, mul_one, mul_zero]
    by_cases hx : 1 - (x : K) = 0
    · simp [hx, Units.ne_zero, extZero]
    let z := Units.mk0 _ hx
    rw [Finset.sum_eq_single z (fun w _ hw =>
      ite_eq_right fun h : (w : K) = 1 - x => hw (Units.ext h)) (by simp),
      ite_eq_left (show (z : K) = 1 - x from rfl)]
    exact aux z
  rw [block, Matrix.mul_apply]
  simp only [AppendixASheaf.permTorusMat_permRr_apply, ite_mul, one_mul, zero_mul, Units.val_mul]
  by_cases hx : 1 - (t : K) * x = 0
  · simp [hx, Units.ne_zero, extZero]
  let z := Units.mk0 _ hx
  rw [Finset.sum_eq_single z (fun w _ hw =>
    ite_eq_right fun h : (w : K) = 1 - (t : K) * x => hw (Units.ext h)) (by simp),
    ite_eq_left (show (z : K) = 1 - (t : K) * x from rfl)]
  exact inner z

private theorem good (h : Quartet.matOpNormLe (convMat f) M) (r : Bool)
    (t : Kˣ) (ht : r = true → t ≠ 1) : |diagSum (block f r) t| ≤ 3 * M := by
  let s := Finset.univ.erase t⁻¹
  have hs : s.card + 2 = Fintype.card K := by
    unfold s
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_units]
    have := Fintype.one_lt_card (α := K)
    omega
  have hn (x : Kˣ) (hx : x ∈ s) : 1 - (t : K) * x ≠ 0 := by
    intro e
    exact (Finset.mem_erase.mp hx).1 (eq_inv_of_mul_eq_one_right
      (show t * x = 1 from Units.ext (sub_eq_zero.mp e).symm))
  rw [diagSum, ← Finset.sum_erase_add _ _ (Finset.mem_univ t⁻¹), entry]
  simp only [Units.val_inv_eq_inv_val, mul_inv_cancel₀ t.ne_zero, sub_self, div_zero,
    show extZero f 0 = 0 by simp [extZero], add_zero, entry]
  apply partial_sum h s hs (fun x => (if r then 1 - (x : K) else x) / (1 - (t : K) * x))
  intro x hx y hy he
  have e := (div_eq_div_iff (hn x hx) (hn y hy)).mp he
  apply Units.ext
  cases r
  · simp only [Bool.false_eq_true, ite_false] at e
    linear_combination e
  · simp only [ite_true] at e
    have ne : (t : K) - 1 ≠ 0 := sub_ne_zero.mpr fun a => ht rfl (Units.ext a)
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp _).resolve_left ne
    linear_combination e

private def Bound (L : ℝ) (A : Matrix Kˣ Kˣ ℝ) := ∑ t, diagSum A t ^ 2 ≤ L

include hq in
private theorem coreBound (h : Quartet.matOpNormLe (convMat f) M) (r : Bool) :
    Bound (9 * M ^ 2 * q + if r then q ^ 2 * f 1 ^ 2 else 0) (block f r) := by
  have hc : (Fintype.card Kˣ : ℝ) ≤ q := by rw [card_units_real hq]; linarith
  let L := if r then q ^ 2 * f 1 ^ 2 else 0
  have hl : 0 ≤ L := by unfold L; split <;> positivity
  have aux (t : Kˣ) : diagSum (block f r) t ^ 2 ≤ (3 * M) ^ 2 + if t = 1 then L else 0 := by
    by_cases ht : r = true ∧ t = 1
    · obtain ⟨rfl, rfl⟩ := ht
      simp only [ite_true, L]
      apply le_add_of_nonneg_of_le (sq_nonneg _)
      rw [← mul_pow, ← sq_abs, ← sq_abs (q * _), abs_mul, abs_of_nonneg (by positivity : 0 ≤ q)]
      apply pow_le_pow_left₀ (abs_nonneg _)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
        (g := fun _ => |f 1|) ?_).trans ?_)
      · intro x _
        rw [entry]
        simp only [ite_true, Units.val_one, one_mul]
        by_cases hx : 1 - (x : K) = 0
        · simp [hx, extZero]
        rw [div_self hx, ← Units.val_one, ext_unit]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
    apply le_add_of_le_of_nonneg _ (by split <;> simp [hl])
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (good h r t (fun a b => ht ⟨a, b⟩)) _
  refine (Finset.sum_le_sum (fun t _ => aux t)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  apply add_le_add_left
  nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg M)]

variable {L : ℝ} {A : Matrix Kˣ Kˣ ℝ}

private theorem Bound.flip (h : Bound L A) : Bound L (J * A * J) := by
  have he (t : Kˣ) : diagSum (J * A * J) t = diagSum A t⁻¹ := by
    refine Fintype.sum_equiv (Equiv.inv _) _ _ fun x => ?_
    rw [mul_permRj_apply, permRj_mul_apply, mul_inv_rev, mul_comm, Equiv.inv_apply]
  unfold Bound
  simp_rw [he]
  exact le_trans (le_of_eq (Equiv.sum_comp (Equiv.inv Kˣ) (fun t => diagSum A t ^ 2))) h

private theorem Bound.transpose {A : Matrix Kˣ Kˣ ℝ} (h : Bound L A) :
    Bound L A.transpose := by
  have he (t : Kˣ) : diagSum A.transpose t = diagSum A t⁻¹ := by
    refine Fintype.sum_equiv (Equiv.mulLeft t) _ _ fun x => ?_
    simp
  unfold Bound
  simp_rw [he]
  exact le_trans (le_of_eq (Equiv.sum_comp (Equiv.inv Kˣ) (fun t => diagSum A t ^ 2))) h

omit [Fintype K] [DecidableEq K] in
private theorem trans (f : Kˣ → ℝ) :
    (convMat f).transpose = convMat (fun u => f u⁻¹) := by
  ext
  simp

private theorem flipConv (f : Kˣ → ℝ) :
    J * convMat f * J = (convMat f).transpose := by
  ext x y
  rw [mul_permRj_apply, permRj_mul_apply]
  simp [mul_comm]

def IsDegFreeMobiusPair (π σ : Equiv.Perm (Fin 3)) : Prop :=
  (π = permRr ∧ σ = 1) ∨ (π = permRx ∧ σ = 1) ∨
  (π = permRj * permRr ∧ σ = permRj) ∨ (π = permRr * permRj ∧ σ = permRj) ∨
  (π = 1 ∧ σ = permRr) ∨ (π = 1 ∧ σ = permRx) ∨
  (π = permRj ∧ σ = permRr * permRj) ∨ (π = permRj ∧ σ = permRj * permRr)

def IsInverseMovingPair (π σ : Equiv.Perm (Fin 3)) : Prop := Moving π ∧ π * σ = 1

include hq

private theorem single (h : Quartet.matOpNormLe (convMat f) M) :
    Bound (9 * M ^ 2 * q) (R * convMat f) := by
  simpa [block] using coreBound hq h false

theorem diagSum_energy_degFreeMobius (h : Quartet.matOpNormLe (convMat f) M)
    {π σ : Equiv.Perm (Fin 3)} (hp : IsDegFreeMobiusPair π σ) :
    ∑ t, diagSum (permTorusMat K π * convMat f * permTorusMat K σ) t ^ 2 ≤
      9 * M ^ 2 * q := by
  have a := single hq h
  have ht := matOpNormLe_transpose h
  rw [trans] at ht
  have b := single hq ht
  rw [← trans] at b
  have c := b.transpose
  have d := a.transpose
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, permTorusMat_transpose,
    show permRr⁻¹ = permRr by decide] at c d
  have u := b.flip
  have v := d.flip
  rw [← flipConv] at b d u v
  have jj' : (J) * J = 1 := permJ_mul_permJ
  simp only [Matrix.mul_assoc, jj', Matrix.mul_one] at a b c d u v
  rw [← Matrix.mul_assoc, jj', Matrix.one_mul] at v
  rcases hp with h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h <;>
    simp only [permRx, perm_j, j_perm, Row5PunctureAndRuleCombinatorics.permTorusMat_one,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  · exact a
  · exact u
  · simpa only [Bound, Matrix.mul_assoc] using a.flip
  · exact b
  · exact c
  · simpa only [Bound, Matrix.mul_assoc] using v
  · simpa only [Bound, Matrix.mul_assoc] using c.flip
  · exact d

theorem diagSum_energy_inverseMoving (h : Quartet.matOpNormLe (convMat f) M)
    {π σ : Equiv.Perm (Fin 3)} (hp : IsInverseMovingPair π σ) :
    ∑ t, diagSum (permTorusMat K π * convMat f * permTorusMat K σ) t ^ 2 ≤
      9 * M ^ 2 * q + q ^ 2 * f 1 ^ 2 := by
  have a := coreBound hq h true
  have ht := matOpNormLe_transpose h
  rw [trans] at ht
  have b := coreBound hq ht true
  simp only [block, ite_true, inv_one, ← trans, ← flipConv] at a b
  obtain ⟨hm, e⟩ := hp
  rw [show σ = π⁻¹ from (eq_inv_of_mul_eq_one_right e)]
  rcases perm_cases π with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hm.1 rfl).elim
  · exact (hm.2 rfl).elim
  all_goals
    simp only [permRx, mul_inv_rev, show permRr⁻¹ = permRr by decide,
      show permRj⁻¹ = permRj by decide, perm_j, j_perm, Matrix.mul_assoc]
  · exact a
  · simpa only [Bound, Matrix.mul_assoc] using a.flip
  · simpa only [Bound, Matrix.mul_assoc] using b
  · simpa only [Bound, Matrix.mul_assoc] using b.flip

omit hq

def absorb (i : Bool) (π : Equiv.Perm (Fin 3)) := if i then permRj * π else π

/-- Move inversion parity to the following permutation. -/
def straighten (i : Bool) (A : Matrix Kˣ Kˣ ℝ) := if i then A * J else A

variable {B : Matrix Kˣ Kˣ ℝ} {β C : ℝ} {i j : Bool} {π σ : Equiv.Perm (Fin 3)}

private theorem absorb_eq (i : Bool) (A : Matrix Kˣ Kˣ ℝ) (π : Equiv.Perm (Fin 3)) :
    A * permTorusMat K π = straighten i A * permTorusMat K (absorb i π) := by
  cases i
  · rfl
  simp only [straighten, absorb, ite_true, j_perm]
  rw [← Matrix.mul_assoc, Matrix.mul_assoc A (J) (J),
    show (J) * J = 1 from permJ_mul_permJ, Matrix.mul_one]

include hq

private theorem straight (ha : Cov i false A) (hop : Quartet.matOpNormLe A β) :
    Cov false false (straighten i A) ∧ Quartet.matOpNormLe (straighten i A) β := by
  cases i
  · exact ⟨ha, hop⟩
  have hj : Cov true false (J) := cov_letter hq (s := .det (.perm permRj)) (.inr rfl)
  have hb := Quartet.matOpNormLe_mul hop (matOpNormLe_permTorusMat' permRj)
  rw [mul_one] at hb
  exact ⟨ha.mul hj, hb⟩

private theorem traceBound (ha : Cov false false A) (hop : Quartet.matOpNormLe A β)
    (hL : 0 ≤ L) (he : Bound ((3 * L) ^ 2 * q) B) :
    |(A * B).trace| / (Fintype.card Kˣ : ℝ) ≤ 4 * β * L / Real.sqrt q := by
  rw [convolution_of_balanced ha] at hop ⊢
  have hβ := hop.1
  have hs := Real.sqrt_le_sqrt he
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hs
  refine (div_le_div_of_nonneg_right ((abs_trace_convMat_mul_le_l2 _ _ hop).trans
    (mul_le_mul_of_nonneg_left hs hβ)) card_units_real_pos.le).trans ?_
  rw [card_units_real hq]
  calc β * (3 * L * Real.sqrt q) / (q - 1) = 3 * β * L * (Real.sqrt q / (q - 1)) := by ring
    _ ≤ 3 * β * L * ((5 / 4) / Real.sqrt q) :=
      mul_le_mul_of_nonneg_left (sqrt_div_card_sub_one_le hq) (by positivity)
    _ ≤ _ := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hβ hL]) (Real.sqrt_nonneg _)

private theorem paired (ha : Cov i false A) (hop : Quartet.matOpNormLe A β)
    (hb : Cov j false B) (hn : Quartet.matOpNormLe B M) (hc : 0 ≤ C)
    (hp : IsDegFreeMobiusPair (absorb i π) (absorb j σ) ∨
      IsInverseMovingPair (absorb i π) (absorb j σ) ∧
      |(straighten j B).trace / (Fintype.card Kˣ : ℝ)| ≤ C / Real.sqrt q) :
    |(A * permTorusMat K π * (B * permTorusMat K σ)).trace| / (Fintype.card Kˣ : ℝ) ≤
      4 * β * (M + C) / Real.sqrt q := by
  obtain ⟨a, u⟩ := straight hq ha hop
  obtain ⟨b, v⟩ := straight hq hb hn
  rw [absorb_eq i A, absorb_eq j B, Matrix.mul_assoc, ← Matrix.mul_assoc (permTorusMat K _)]
  have hm := hn.1
  apply traceBound hq a u (add_nonneg hm hc)
  rw [convolution_of_balanced b] at v hp ⊢
  rcases hp with h | ⟨h, e⟩
  · refine (diagSum_energy_degFreeMobius hq v h).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith [mul_nonneg hm hc]
  refine (diagSum_energy_inverseMoving hq v h).trans ?_
  rw [← convMat_apply_one_eq_normTrace, le_div_iff₀ (by positivity)] at e
  have es := pow_le_pow_left₀ (by positivity) e 2
  rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity)] at es
  have hq0 : 0 ≤ q := by positivity
  nlinarith only [mul_le_mul_of_nonneg_right es hq0,
    mul_nonneg (mul_nonneg hm hc) hq0, mul_nonneg (sq_nonneg C) hq0]

theorem abs_trace_degFreeMobius (ha : Cov i false A) (hop : Quartet.matOpNormLe A β)
    (hb : Cov j false B) (hn : Quartet.matOpNormLe B M)
    (hp : IsDegFreeMobiusPair (absorb i π) (absorb j σ)) :
    |(A * permTorusMat K π * (B * permTorusMat K σ)).trace| / (Fintype.card Kˣ : ℝ) ≤
      4 * β * M / Real.sqrt q := by
  simpa using paired hq ha hop hb hn (le_refl 0) (π := π) (σ := σ) (.inl hp)

/-- For odd inversion parity the trace hypothesis concerns `B * J`. -/
theorem abs_trace_inverseMoving (ha : Cov i false A) (hop : Quartet.matOpNormLe A β)
    (hb : Cov j false B) (hn : Quartet.matOpNormLe B M)
    (hp : IsInverseMovingPair (absorb i π) (absorb j σ))
    (ht : |(straighten j B).trace / (Fintype.card Kˣ : ℝ)| ≤ C / Real.sqrt q) :
    |(A * permTorusMat K π * (B * permTorusMat K σ)).trace| / (Fintype.card Kˣ : ℝ) ≤
      4 * β * (M + C) / Real.sqrt q :=
  paired hq ha hop hb hn (le_trans (by positivity)
    ((le_div_iff₀ (by positivity)).mp ht)) (.inr ⟨hp, ht⟩)

end Field

/-- Covariance is required over every field in the open-word estimate. -/
def Balanced (i : Bool) (p : OpenPath) : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (hq : Fintype.card K % 4 = 1),
    Cov i false (evalOpenPath K hq p)

def PositiveSingleton (p : OpenPath) : Prop := ∃ a b, 0 < a + b ∧ p = [.mellin a b]

def MobiusCore (P : OpenPath → Prop) (w : OpenPath) : Prop :=
  ∃ (p r : OpenPath) (i j : Bool) (π σ : Option (Equiv.Perm (Fin 3))),
    w = p ++ flank π ++ (r ++ flank σ) ∧ Balanced i p ∧ Balanced j r ∧
    (IsDegFreeMobiusPair (absorb i (π.getD 1)) (absorb j (σ.getD 1)) ∨
      IsInverseMovingPair (absorb i (π.getD 1)) (absorb j (σ.getD 1)) ∧ P r)

def IsArbitraryDegreeMobiusCutPath := RotClosure (MobiusCore PositiveSingleton)

def IsDegFreeMobiusCutPath := RotClosure (MobiusCore fun _ => False)

private def withInv (j : Bool) (r : OpenPath) : OpenPath :=
  r ++ (if j then [.det (.perm permRj)] else [])

private theorem singletonBound (hm : Mellin.MellinMarginalStmt) :
    OpenWordCancellationOn (fun w => ∃ j r, PositiveSingleton r ∧ w = withInv j r) := by
  apply (openWordCancellationOn_or (openWordCancellationOn_marginal hm)
    (elementary_bound.openWordCancellationOn (by norm_num))).mono
  rintro _ ⟨j, _, ⟨a, b, hab, rfl⟩, rfl⟩
  cases j
  · exact .inl (RotClosure.self (.inl ⟨[], [], a, b, hab, by
      change ∀ d ∈ ([] : List (Fin 4)), _
      simp, rfl⟩))
  refine .inr (.inl ⟨(a, b), [.perm permRj], by simp [IsMaskPermList], ?_, ?_⟩)
  · simp [gapPerm, show permRj ≠ 1 by decide]
  have hn : (a, b) ≠ (0, 0) := by simp; omega
  simp [withInv, merged, hn, letter]

private theorem cancellation {P : OpenPath → Prop}
    (hc : OpenWordCancellationOn (fun w => ∃ j r, P r ∧ w = withInv j r)) :
    OpenWordCancellationOn (RotClosure (MobiusCore P)) := by
  obtain ⟨C, D, hC, hD, h⟩ := hc
  let E := max 64 D
  have he : 1 ≤ E := hD.trans (le_max_right _ _)
  have hd : 0 < D := by linarith
  apply openWordCancellationOn_rotClosure
  refine ⟨4 * (1 + C * D), E, by positivity, he, ?_⟩
  rintro w ⟨p, r, i, j, π, σ, rfl, hp, hr, pair⟩ K _ _ _ hq hk
  have ev (τ : Option (Equiv.Perm (Fin 3))) :
      evalOpenPath K hq (flank τ) = permTorusMat K (τ.getD 1) := by
    cases τ <;> simp [flank, evalOpenPath, evalOpenLetter, evalDetLetter,
      Row5PunctureAndRuleCombinatorics.permTorusMat_one]
  rw [openPathNormTrace, abs_div, abs_of_pos card_units_real_pos, evalOpenPath_append,
    evalOpenPath_append, evalOpenPath_append, ev, ev]
  refine (paired hq (hp K hq) (matOpNormLe_evalOpenPath_uncond hq p)
    (hr K hq) (matOpNormLe_evalOpenPath_uncond hq r)
    (C := C * D * E ^ wordComplexity r) (by positivity) ?_).trans ?_
  · rcases pair with a | ⟨a, b⟩
    · exact .inl a
    refine .inr ⟨a, ?_⟩
    have e : straighten j (evalOpenPath K hq r) = evalOpenPath K hq (withInv j r) := by
      cases j <;> simp [withInv, straighten, evalOpenPath_append, evalOpenPath,
        evalOpenLetter, evalDetLetter]
    rw [e]
    refine (h _ ⟨j, r, b, rfl⟩ K hq hk).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    rw [mul_assoc C D]
    apply mul_le_mul_of_nonneg_left _ hC.le
    calc
      _ ≤ D ^ (wordComplexity r + 1) := by
        apply pow_le_pow_right₀ hD
        cases j <;> simp [withInv, wordComplexity_append, wordComplexity_cons,
          wordComplexity_nil, OpenLetter.complexity]
      _ ≤ _ := by
        rw [pow_succ', mul_le_mul_iff_right₀ hd]
        exact pow_le_pow_left₀ hd.le (le_max_right _ _) _
  apply div_le_div_of_nonneg_right _ (by positivity)
  have aux (v : OpenPath) : openPathNormBound v ≤ E ^ wordComplexity v :=
    (openPathNormBound_le v).2.trans (pow_le_pow_left₀ (by norm_num) (le_max_left _ _) _)
  have ep := (openPathNormBound_le p).1
  have er := (openPathNormBound_le r).1
  calc
    _ ≤ 4 * E ^ wordComplexity p * (E ^ wordComplexity r + C * D * E ^ wordComplexity r) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (aux p) (by norm_num))
        (add_le_add_left (aux r) _) (by positivity) (by positivity)
    _ = 4 * (1 + C * D) * E ^ (wordComplexity p + wordComplexity r) := by rw [pow_add]; ring
    _ ≤ _ := by
      simp only [wordComplexity_append]
      apply mul_le_mul_of_nonneg_left (pow_le_pow_right₀ he _) (by positivity)
      omega

theorem openWordCancellationOn_degFreeMobiusCut :
    OpenWordCancellationOn IsDegFreeMobiusCutPath := by
  apply cancellation
  exact ⟨1, 1, by norm_num, le_rfl, fun _ ⟨_, _, h, _⟩ => h.elim⟩

theorem openWordCancellationOn_arbitraryDegreeMobiusCut (hm : Mellin.MellinMarginalStmt) :
    OpenWordCancellationOn IsArbitraryDegreeMobiusCutPath :=
  cancellation (singletonBound hm)

def IsPostWave58HMobiusResidualPath (w : OpenPath) : Prop :=
  IsPostWave58ResidualMellinOnlyPath w ∧ ¬ IsArbitraryDegreeMobiusCutPath w

private theorem balTwo : Balanced false [.mellin 2 0] := by
  intro K _ _ _ hq
  apply cov_path hq (w := [.mellin 2 0])
  simp [IsOddInvDilationLetter]

theorem reflectionPair_closed : IsArbitraryDegreeMobiusCutPath
    [.mellin 2 0, .det (.perm permRr), .mellin 2 0, .det (.perm permRr)] :=
  RotClosure.self ⟨_, _, false, false, some permRr, some permRr, rfl, balTwo, balTwo,
    .inr ⟨⟨⟨by decide, by decide⟩, by decide⟩, 2, 0, by decide, rfl⟩⟩

theorem cliqueBound_c68634297_of_marginal_and_postWave58HResidual
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostWave58HMobiusResidualPath) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) := by
  apply cliqueBound_c68634297_of_marginal_and_postWave58Residual hmarg
  refine (openWordCancellationOn_or (openWordCancellationOn_arbitraryDegreeMobiusCut hmarg)
    hres).mono fun w hw => ?_
  by_cases h : IsArbitraryDegreeMobiusCutPath w
  · exact .inl h
  exact .inr ⟨hw, h⟩

theorem cliqueBound_c68634297_of_marginal_and_postWave58HResidual_decimal
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostWave58HMobiusResidualPath) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (0.35330 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (0.35330 : ℝ) / 3) < 0.68634297 :=
  frozen_decimal_iff.mpr
    (cliqueBound_c68634297_of_marginal_and_postWave58HResidual hmarg hres)

/-! The covariance tests below use the field of five elements. The diagonal of
the degree-two operator is strictly smaller than every off-diagonal entry. -/

section Five

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev F := ZMod 5
private theorem five : Fintype.card F % 4 = 1 := by rw [ZMod.card]

private abbrev T := mellinOp F five 2 0
private abbrev two : Fˣ := Units.mk0 2 (by decide)

private theorem sep {x y : Fˣ} (h : x ≠ y) : T 1 1 < T x y := by
  have a := (abs_le.mp (abs_mellinOp_one_zero_sq_le five 1 1)).2
  have b := (abs_le.mp (abs_mellinOp_one_zero_sq_le five x y)).1
  simp only [T, mellinOp_two_zero, Matrix.sub_apply, Matrix.one_apply, ite_true,
    ite_eq_right h]
  rw [ZMod.card] at a b
  norm_num at a b
  linarith

private theorem parity {i : Bool} (h : Balanced i [.mellin 2 0]) : i = false := by
  cases i
  · rfl
  have e := h F five 1 1 two
  simp only [evalOpenPath, evalOpenLetter, scale, twist, ite_true,
    Bool.false_eq_true, ite_false, one_mul, mul_one] at e
  have hn : two ≠ two⁻¹ := by
    intro eq
    have bad : two * two = 1 :=
      (congrArg (two * ·) eq).trans (mul_inv_cancel _)
    exact (by decide : two * two ≠ 1) bad
  exact ((sep hn).ne e.symm).elim

private def rows (U : Matrix Fˣ Fˣ ℝ) (x : Fˣ) := ∑ y, U x y

private theorem prod (U V : Matrix Fˣ Fˣ ℝ) (x : Fˣ) :
    rows (U * V) x = ∑ y, U x y * rows V y := by
  unfold rows
  simp only [Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem rowsT (x : Fˣ) : rows T x = -21 / 25 := by
  have h (z : Fˣ) : rows (convMat legendreKer) z = 2 / 5 := by
    rw [rows, row, sum_legendreKer five, ZMod.card]
    norm_num
  rw [T, mellinOp_two_zero, mellinOp_one_zero_eq, rows]
  simp only [Matrix.sub_apply, Finset.sum_sub_distrib, Matrix.one_apply, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  change rows (_ * _) x - 1 = _
  rw [prod]
  simp_rw [h, ← Finset.sum_mul]
  change rows _ x * _ - _ = _
  rw [h]
  norm_num

private theorem rowsR (x : Fˣ) :
    rows (permTorusMat F permRr) x = if x = 1 then 0 else 1 := by
  unfold rows
  simp only [AppendixASheaf.permTorusMat_permRr_apply]
  by_cases hx : x = 1
  · simp [hx, Units.ne_zero]
  have hn : 1 - (x : F) ≠ 0 := sub_ne_zero.mpr fun e => hx (Units.ext e.symm)
  let z := Units.mk0 _ hn
  rw [Finset.sum_eq_single z (fun w _ hw =>
    ite_eq_right fun h : (w : F) = 1 - x => hw (Units.ext h)) (by simp),
    ite_eq_left (show (z : F) = 1 - x from rfl), ite_eq_right hx]

private theorem rowsP {π : Equiv.Perm (Fin 3)} (hp : π = permRr ∨ π = permRx) (x : Fˣ) :
    rows (permTorusMat F π) x = if x = 1 then 0 else 1 := by
  rcases hp with rfl | rfl
  · exact rowsR x
  rw [permRx, perm_j, j_perm, rows]
  simp only [mul_permRj_apply, permRj_mul_apply]
  refine (Equiv.sum_comp (Equiv.inv Fˣ) (fun y => permTorusMat F permRr x⁻¹ y)).trans ?_
  simpa [rows] using rowsR x⁻¹

private theorem obstruction {π : Equiv.Perm (Fin 3)} (hp : π = permRr ∨ π = permRx)
    (i : Bool) : ¬ Balanced i [.mellin 2 0, .det (.perm π), .mellin 2 0] := by
  intro h
  let U := T * (permTorusMat F π * T)
  have hc : Cov i false U := by
    simpa only [evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_one] using h F five
  have e : rows U two = rows U 1 := by
    refine Fintype.sum_equiv (Equiv.mulLeft (scale i two)).symm _ _ fun y => ?_
    simpa [twist] using hc 1 ((Equiv.mulLeft (scale i two)).symm y) two
  have a (y : Fˣ) : rows (permTorusMat F π * T) y =
      (if y = 1 then 0 else 1) * (-21 / 25) := by
    rw [prod, ← rowsP hp]
    simp_rw [rowsT, ← Finset.sum_mul]
    rfl
  have b (x : Fˣ) : rows U x = (-21 / 25 - T x 1) * (-21 / 25) := by
    rw [show U = T * (permTorusMat F π * T) from rfl, prod]
    simp_rw [a, ← mul_assoc, ← Finset.sum_mul]
    have z (y : Fˣ) : T x y * (if y = 1 then 0 else 1) =
        T x y - (if y = 1 then T x y else 0) := by split <;> simp
    simp_rw [z, Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    rw [← rows, rowsT]
  rw [b, b] at e
  linarith [sep (x := two) (y := 1) (by decide)]

end Five

private abbrev m := OpenLetter.mellin 2 0
private abbrev detP (π : Equiv.Perm (Fin 3)) := OpenLetter.det (.perm π)

private theorem rotations {π : Equiv.Perm (Fin 3)} {w : OpenPath}
    (h : List.IsRotated nextHarderWitnessPath (detP π :: w)) :
    ∃ σ, ((π = permRr ∧ σ = permRx) ∨ (π = permRx ∧ σ = permRr)) ∧
      w = [m, detP σ, m] := by
  rw [List.isRotated_iff_mem_map_range] at h
  obtain ⟨n, hn, e⟩ := List.mem_map.mp h
  have h5 : n < 5 := List.mem_range.mp hn
  have hx : Equiv.swap (0 : Fin 3) 2 = permRx := by decide
  interval_cases n <;> revert e <;>
    simp only [nextHarderWitnessPath, hx, detP, List.rotate_cons_succ, List.cons_append,
      List.nil_append, List.rotate_zero, List.cons.injEq, OpenLetter.det.injEq,
      DetLetter.perm.injEq, and_imp, reduceCtorEq, false_implies]
  · rintro rfl rfl
    exact ⟨permRx, .inl ⟨rfl, rfl⟩, rfl⟩
  · rintro rfl rfl
    exact ⟨permRr, .inr ⟨rfl, rfl⟩, rfl⟩

private theorem singleImpossible {π : Equiv.Perm (Fin 3)} {p r : OpenPath} {i j : Bool}
    (hp : Balanced i p) (hr : Balanced j r)
    (h : List.IsRotated nextHarderWitnessPath (detP π :: (p ++ r))) : False := by
  obtain ⟨σ, hs, e⟩ := rotations h
  apply obstruction (π := σ) (hs.elim (fun a => .inr a.2) (fun a => .inl a.2)) (xor i j)
  rw [← e]
  intro K _ _ _ hq
  rw [evalOpenPath_append]
  exact (hp K hq).mul (hr K hq)

private theorem splitThree {p r : OpenPath} {σ τ : Equiv.Perm (Fin 3)}
    (e : r ++ detP σ :: p = [m, detP τ, m]) : r = [m] ∧ σ = τ := by
  rcases r with _ | ⟨a, _ | ⟨b, _ | ⟨c, d⟩⟩⟩ <;> revert e <;> simp [m, detP]
  grind

theorem nextHarderWitnessPath_postWave58H :
    IsMellinOnlyPath nextHarderWitnessPath ∧ AdmissibleOpenPath nextHarderWitnessPath ∧
      IsPostWave58HMobiusResidualPath nextHarderWitnessPath := by
  obtain ⟨hm, ha, hw⟩ := nextHarderWitnessPath_postWave58
  refine ⟨hm, ha, hw, ?_⟩
  rintro ⟨x, y, e, p, r, i, j, π, σ, eq, hp, hr, h⟩
  have rot : List.IsRotated nextHarderWitnessPath (p ++ flank π ++ (r ++ flank σ)) := by
    rw [e, ← eq]
    exact List.isRotated_append
  cases π with
  | none =>
    cases σ with
    | none =>
      have hh := h.imp_right And.left
      cases i <;> cases j <;> revert hh <;>
        unfold IsDegFreeMobiusPair IsInverseMovingPair Moving <;> decide
    | some σ =>
      simp only [flank, Option.toList_none, List.map_nil, List.append_nil] at rot
      rw [← List.append_assoc] at rot
      exact singleImpossible (π := σ) hp hr (rot.trans List.isRotated_append)
  | some π =>
    rw [List.append_assoc] at rot
    have rot' := rot.trans List.isRotated_append
    cases σ with
    | none =>
      apply singleImpossible (π := π) hr hp
      simpa [flank, detP] using rot'
    | some σ =>
      have a : List.IsRotated nextHarderWitnessPath (detP π :: (r ++ detP σ :: p)) := by
        simpa [flank, detP] using rot'
      obtain ⟨τ, hs, he⟩ := rotations a
      obtain ⟨rfl, rfl⟩ := splitThree he
      have hj := parity hr
      subst j
      have hh := h.imp_right And.left
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases i <;> revert hh <;>
        unfold IsDegFreeMobiusPair IsInverseMovingPair Moving <;> decide

end Paley.Arithmetic.Row5ArbitraryDegreeMobiusClosurePush
