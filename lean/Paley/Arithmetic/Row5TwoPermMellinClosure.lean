/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Row5CycleWitnessAndBalancedCovClosure
public import Mathlib.Algebra.Field.ZMod
import all Paley.Arithmetic.Row5MellinCommutationCollapse
import all Paley.Arithmetic.Row5UnifiedClosureAndResidual
import all Paley.Arithmetic.Row5EvenInversionAndPureCovariantClosure
import all Paley.Arithmetic.Row5TwoUShiftedLegendre
import all Paley.Arithmetic.Row5PureCovariantMarginalClosure
import Mathlib.Tactic

/-!
# Two permutations around an axis Mellin operator

Inversion reduces the diagonal sums to six rational maps. Completing the square
leaves a twisted Legendre sum and a constant term. The constant term on the second
axis is a Mellin multiplier times the field size, as illustrated by the field of
five elements. The energy estimate allows eight exceptional dilations.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.Row5TwoPermMellinClosurePush

open Paley.FreeProb Row5ExactFrozen Row5ResidualSingleMellin Row5AllSingleUClosed
open Row5TwoUCollapse AppendixAAdmissible AppendixAMellinStep AppendixAMellinMulti
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics AppendixAColumnL2 AppendixAL2
open MellinOnlyPathClassification Paley.FreeProb.Row5FromMellinOnlyOpenWord
open Row5EvenInversionAndPureCovariantClosure Row5PureCovariantMarginalClosure
open Row5UnifiedClosureAndResidualPush

open Row5MellinCommutationCollapsePush Row5TwoUShiftedLegendre
open Row5OddInversionCovarianceClosure MellinOpenWord

section Field

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable (hq : Fintype.card K % 4 = 1)

local notation "χ" => fun z : K => (quadraticChar K z : ℝ)
local notation "q" => (Fintype.card K : ℝ)
open Row5CycleWitnessAndBalancedCovClosure Polynomial

theorem quadratic_fiber_count (hk : ringChar K ≠ 2) {a : K} (ha : a ≠ 0) (b c : K) :
    (∑ x : K, if a * x ^ 2 + b * x + c = 0 then (1 : ℝ) else 0) =
      1 + χ (b ^ 2 - 4 * a * c) := by
  let d := b ^ 2 - 4 * a * c
  have h₂ : (2 : K) ≠ 0 := Ring.two_ne_zero hk
  have h₄ : (4 : K) ≠ 0 := by simpa [show (2 : K) * 2 = 4 by ring] using mul_ne_zero h₂ h₂
  let e := (Equiv.mulLeft₀ (2 * a) (mul_ne_zero h₂ ha)).trans (Equiv.addRight b)
  have he (x : K) : a * x ^ 2 + b * x + c = 0 ↔ e x ^ 2 = d := by
    change _ ↔ (2 * a * x + b) ^ 2 = d
    rw [← sub_eq_zero (a := (2 * a * x + b) ^ 2), show (2 * a * x + b) ^ 2 - d =
      4 * a * (a * x ^ 2 + b * x + c) by unfold d; ring]
    simp [ha, h₄]
  simp_rw [he]
  rw [e.sum_comp (fun y => if y ^ 2 = d then (1 : ℝ) else 0), ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one, add_comm]
  have h := quadraticChar_card_sqrts hk d
  rw [show (Finset.univ.filter fun x : K => x ^ 2 = d) =
    {x : K | x ^ 2 = d}.toFinset by ext; simp]
  exact_mod_cast h

def kernel (b : Bool) (x : K) : ℝ :=
  χ (x * (1 - x) * (if b then 1 else x)) * cubic x

@[simp] theorem kernel_zero (b : Bool) : kernel b (0 : K) = 0 := by simp [kernel]

@[simp] theorem kernel_one (b : Bool) : kernel b (1 : K) = 0 := by simp [kernel]

private theorem ker_unit (b : Bool) (x : Kˣ) :
    q⁻¹ * kernel b (x : K) = if b then quadKer x else legendreKer x := by
  have hx := quadraticChar_mul_self_unit _ x.ne_zero
  cases b <;> simp only [kernel, quadKer, legendreKer, cubic, ite_true, Bool.false_eq_true,
    ite_false, LegendreSecondMoment.legendreTraceSum, Int.cast_sum, map_mul, Int.cast_mul,
    map_one, Int.cast_one]
  · rw [mul_right_comm (χ (x : K)) _ (χ (x : K)), hx, one_mul, mul_assoc]
  · ring

include hq

theorem abs_kernel (b : Bool) (x : K) : |kernel b x| ≤ 2 * Real.sqrt q := by
  by_cases h : x = 0
  · simp [h]
  rw [kernel, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_quadraticChar_le_one _)).trans
    (abs_cubic hq h)

theorem kernel_sum (b : Bool) :
    q⁻¹ * ∑ x : K, kernel b x = mellinMult K hq (axis b).1 (axis b).2 1 := by
  rw [← sub_zero (∑ x : K, kernel b x), ← kernel_zero (K := K) b,
    ← sum_units_eq_sub, Finset.mul_sum]
  simp_rw [ker_unit]
  apply Complex.ofReal_injective
  cases b <;> simp [axis, mellinMult_one_zero_eq_sum, mellinMult_zero_one_eq_sum,
    Complex.ofReal_sum, MulChar.one_apply_coe]

theorem kernel_sum_false : ∑ x : K, kernel false x = 2 := by
  have h : q⁻¹ * ∑ x : K, kernel false x = 2 / q := by
    rw [← sub_zero (∑ x : K, kernel false x), ← kernel_zero (K := K) false,
      ← sum_units_eq_sub, Finset.mul_sum]
    simp_rw [ker_unit]
    exact sum_legendreKer hq
  field_simp at h
  exact h

theorem abs_kernel_sum (b : Bool) : |∑ x : K, kernel b x| ≤ 2 * q := by
  have h := abs_mellinMult_le hq (axis b).1 (axis b).2 1
  rw [← kernel_sum, abs_mul, abs_of_pos (by positivity : 0 < q⁻¹),
    inv_mul_le_iff₀ (by positivity)] at h
  cases b <;> norm_num [axis] at h <;> linarith

omit hq [Fintype K] [DecidableEq K] in
private theorem remove_sq {F P : K[X]} (hf : Squarefree F)
    (hn : ∀ c R, P ≠ C c * R ^ 2) (c : K) (R : K[X]) :
    F ^ 2 * P ≠ C c * R ^ 2 := by
  intro h
  have hp : P ≠ 0 := fun e => hn 0 0 (by simp [e])
  have hc : c ≠ 0 := by rintro rfl; simp [hf.ne_zero, hp] at h
  have hd : F ∣ C c * R ^ 2 := h ▸ dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
  obtain ⟨S, rfl⟩ := (hf.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    ((isUnit_C.mpr (Ne.isUnit hc)).dvd_mul_left.mp hd)
  exact hn c S (mul_left_cancel₀ (pow_ne_zero 2 hf.ne_zero)
    (h.trans (by ring)))

omit hq [Fintype K] [DecidableEq K] in
private theorem reflected_ns {D : K[X]} (hs : Squarefree D) (hn : ¬ D ∣ D.comp (1 - X))
    (c : K) (R : K[X]) : D * D.comp (1 - X) ≠ C c * R ^ 2 := by
  intro h
  have hc : c ≠ 0 := by
    rintro rfl
    simp only [C_0, zero_mul, mul_eq_zero, hs.ne_zero, false_or] at h
    exact hn (h ▸ dvd_zero _)
  have hd : D ∣ C c * R ^ 2 := h ▸ dvd_mul_right _ _
  obtain ⟨S, rfl⟩ := (hs.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    ((isUnit_C.mpr (Ne.isUnit hc)).dvd_mul_left.mp hd)
  exact hn ⟨C c * S ^ 2, mul_left_cancel₀ hs.ne_zero (h.trans (by ring))⟩

theorem abs_twist_large (hbig : 32 < Real.sqrt q) (b : Bool) {D : K[X]} (hd : D.natDegree ≤ 2)
    (hb : if b then ∀ c R, D * D.comp (1 - X) ≠ C c * R ^ 2
      else D.eval 0 ≠ 0 ∧ D.eval 1 ≠ 0) :
    |∑ x : K, χ (D.eval x) * kernel b x| ≤ 10 * q := by
  let F : K[X] := X * (1 - X)
  let S := F * (if b then 1 else X) * D
  have hf : Squarefree F := by
    simpa [F, show (X : K[X]) * (1 - X) = -1 * X ^ 2 + X by ring] using
      (squarefree_quadratic (a := (-1 : K)) (b := 1) (c := 0) (by simp))
  have hs : S.natDegree ≤ 5 := by
    apply natDegree_mul_le_of_le _ hd
    refine natDegree_mul_le_of_le (show F.natDegree ≤ 2 from
      natDegree_mul_le_of_le (natDegree_X.le) (natDegree_sub_le_of_le
        (natDegree_one.le.trans (by decide : 0 ≤ 1)) natDegree_X.le)) (show _ ≤ 1 from ?_)
    split <;> simp
  have hn : ∀ c R, S * S.comp (1 - X) ≠ C c * R ^ 2 := by
    cases b
    · change D.eval 0 ≠ 0 ∧ D.eval 1 ≠ 0 at hb
      rw [show S * S.comp (1 - X) =
        F ^ 2 * ((X - C 0) * ((1 - X) * D * D.comp (1 - X))) by
          simp [S, F, mul_comp, sub_comp]; ring]
      apply remove_sq hf
      apply mul_ne_C_mul_sq (irreducible_X_sub_C 0).squarefree (by simp)
      apply IsCoprime.symm
      apply isCoprime_X_sub_C
      simp [eval_comp, hb]
    · rw [show S * S.comp (1 - X) = F ^ 2 * (D * D.comp (1 - X)) by
        simp [S, F, mul_comp, sub_comp]; ring]
      exact remove_sq hf hb
  have hd' : (S.comp (1 - X)).natDegree ≤ 5 := by
    rw [natDegree_comp, ← natDegree_neg (1 - X : K[X]), neg_sub, ← C_1 (R := K),
      natDegree_X_sub_C]
    simpa only [mul_one] using hs
  obtain ⟨x, hx⟩ := negative_value hq hbig
    ((natDegree_mul_le_of_le hs hd').trans (by decide)) hn
  simp only [eval_mul, eval_comp, eval_sub, eval_one, eval_X, map_mul] at hx
  have hx₁ : S.eval x ≠ 0 := by intro h; simp [h] at hx
  have hx₂ : S.eval (1 - x) ≠ 0 := by intro h; simp [h] at hx
  have he (z : K) : χ (D.eval z) * kernel b z = χ (S.eval z) * cubic (X.eval z) := by
    cases b <;> simp [S, F, kernel, map_mul] <;> ring
  simp_rw [he]
  have h₀ : X ∣ S := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have h₁ : X - 1 ∣ S := by
    refine ⟨-X * (if b then 1 else X) * D, ?_⟩
    unfold S F
    ring
  refine (abs_sum_shifted_cubic_le (Basic.ringChar_ne_two_of_card_mod_four hq) h₀ h₁
    ⟨x, _, hx₁, hx₂, ?_, ?_⟩).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  · have h := AppendixAS3.legendreV_one_sub hq x
    unfold LegendreSymPower.legendreV at h
    rw [eval_X, eval_X]
    exact ((div_left_inj₀ (by positivity : Real.sqrt q ≠ 0)).mp h).symm
  · rcases quadraticChar_dichotomy hx₂ with h | h <;> simp_all only [mul_one,
      mul_neg, neg_neg, neg_inj]
  · have : (S.natDegree : ℝ) ≤ 5 := by exact_mod_cast hs
    linarith

theorem abs_twist (b : Bool) {D : K[X]} (hd : D.natDegree ≤ 2)
    (hb : if b then ∀ c R, D * D.comp (1 - X) ≠ C c * R ^ 2
      else D.eval 0 ≠ 0 ∧ D.eval 1 ≠ 0) :
    |∑ x : K, χ (D.eval x) * kernel b x| ≤ 64 * q := by
  by_cases hbig : 32 < Real.sqrt q
  · exact (abs_twist_large hq hbig b hd hb).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun x _ => show |χ (D.eval x) * kernel b x| ≤ 64 by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_quadraticChar_le_one _)).trans
        ((abs_kernel hq b x).trans (by linarith)))).trans ?_)
  simp [mul_comm]

/-- The full field weight includes the point omitted by the torus kernel. -/
def weight (b : Bool) (x : K) : ℝ :=
  χ (1 - x) * (if b then χ x else 1) * cubic x

theorem weight_eq (b : Bool) (x : K) :
    weight b x = kernel b x - if x = 0 ∧ b = false then 1 else 0 := by
  by_cases hx : x = 0
  · have : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
    have h := AppendixAS3.legendreV_one_sub hq (0 : K)
    rw [sub_zero, AppendixASheaf.legendreV_one] at h
    have he : cubic (0 : K) = -1 :=
      (div_left_inj₀ (by positivity : Real.sqrt q ≠ 0)).mp h.symm
    cases b <;> simp [weight, hx, he]
  cases b
  · simp only [weight, kernel, Bool.false_eq_true, ite_false, hx, false_and,
      sub_zero, map_mul, Int.cast_mul, mul_one]
    rw [mul_right_comm (χ x), quadraticChar_mul_self_unit _ hx, one_mul]
  · simp [kernel, weight, map_mul, mul_comm]

theorem weight_sum_false : ∑ x : K, weight false x = 1 := by
  simp_rw [weight_eq hq]
  simp [Finset.sum_sub_distrib, kernel_sum_false hq]
  norm_num

theorem weight_sum_true : ∑ x : K, weight true x = q * mellinMult K hq 0 1 1 := by
  simp_rw [weight_eq hq]
  have h := kernel_sum hq true
  rw [← show q⁻¹ * ∑ x : K, kernel true x = mellinMult K hq 0 1 1 from h,
    ← mul_assoc, mul_inv_cancel₀ (by positivity : q ≠ 0)]
  simp

theorem abs_weight_twist_trivial (b : Bool) (D : K[X]) :
    |∑ x : K, χ (D.eval x) * weight b x| ≤ 2 * Real.sqrt q * q := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun x _ => show |χ (D.eval x) * weight b x| ≤ 2 * Real.sqrt q by
      rw [abs_mul, weight_eq hq]
      refine (mul_le_of_le_one_left (abs_nonneg _) (abs_quadraticChar_le_one _)).trans ?_
      split
      · rename_i h
        rw [h.1, kernel_zero, zero_sub, abs_neg, abs_one]
        nlinarith [five_le_card hq, Real.sqrt_nonneg q, Real.sq_sqrt (by positivity : 0 ≤ q)]
      · rw [sub_zero]
        exact abs_kernel hq b x)).trans ?_)
  simp [mul_comm]

theorem abs_weight_twist (b : Bool) {D : K[X]} (hd : D.natDegree ≤ 2)
    (hb : if b then ∀ c R, D * D.comp (1 - X) ≠ C c * R ^ 2
      else D.eval 0 ≠ 0 ∧ D.eval 1 ≠ 0) :
    |∑ x : K, χ (D.eval x) * weight b x| ≤ 65 * q := by
  simp_rw [weight_eq hq, mul_sub]
  rw [Finset.sum_sub_distrib]
  refine (abs_sub _ _).trans ((add_le_add (abs_twist hq b hd hb)
    (show |∑ x : K, χ (D.eval x) * (if x = 0 ∧ b = false then 1 else 0)| ≤ 1 from ?_)).trans
      (by linarith [five_le_card hq]))
  cases b
  · simpa [mul_ite] using abs_quadraticChar_le_one (D.eval 0)
  · simp

private theorem twist_quad (b : Bool) {l c : K} (hd : l ^ 2 - 4 * c ≠ 0)
    (hl : 1 + l ≠ 0) (hc : c ≠ 0) (he : 1 + l + c ≠ 0) :
    |∑ x : K, χ (x ^ 2 + l * x + c) * kernel b x| ≤ 64 * q := by
  let D := C (1 : K) * X ^ 2 + C l * X + C c
  have hD : D.natDegree = 2 := natDegree_quadratic one_ne_zero
  have hn : ¬ D ∣ D.comp (1 - X) := by
    intro h
    have hdv := dvd_sub h (dvd_refl D)
    rw [show D.comp (1 - X) - D = C (-(2 * (1 + l))) * X + C (1 + l) by
      norm_num [D, add_comp, mul_comp, pow_comp]; rw [map_ofNat]; ring] at hdv
    have hne := neg_ne_zero.mpr (mul_ne_zero (two_ne_zero_of_card hq) hl)
    have hdeg := natDegree_linear (b := 1 + l) hne
    have := natDegree_le_of_dvd hdv (ne_zero_of_natDegree_gt
      (show 0 < _ by rw [hdeg]; decide))
    omega
  have hs : Squarefree D := squarefree_quadratic (by simpa using hd)
  have h := abs_twist hq b hD.le (by
    split
    · exact reflected_ns hs hn
    · simp [D, hc, he])
  simpa [D] using h

private theorem twist_line (b : Bool) {l c : K} (hl : l ≠ 0) (hc : c ≠ 0)
    (he : l + c ≠ 0) (hn : l + 2 * c ≠ 0) :
    |∑ x : K, χ (l * x + c) * kernel b x| ≤ 64 * q := by
  let D := C l * X + C c
  have hD : D.natDegree = 1 := natDegree_linear hl
  have hnd : ¬ D ∣ D.comp (1 - X) := by
    intro h
    have hdv := dvd_add h (dvd_refl D)
    rw [show D.comp (1 - X) + D = C (l + 2 * c) by
      norm_num [D, add_comp, mul_comp]; rw [map_ofNat]; ring] at hdv
    exact not_isUnit_of_natDegree_pos D (by omega)
      (isUnit_of_dvd_unit hdv (isUnit_C.mpr (Ne.isUnit hn)))
  have h := abs_twist hq b (show D.natDegree ≤ 2 by omega) (by
    split
    · exact reflected_ns (squarefree_linear hl) hnd
    · simp [D, hc, he])
  simpa [D] using h

private theorem fibers (b : Bool) (n d : K → K) (hd : ∀ x, d x = 0 → n x ≠ 0)
    (a l c D : K → K) (ha : ∀ u, u ≠ 0 → a u ≠ 0)
    (he : ∀ x u, n x - u * d x = a u * x ^ 2 + l u * x + c u)
    (hD : ∀ u, l u ^ 2 - 4 * a u * c u = D u)
    (hb : |∑ u, χ (D u) * kernel b u| ≤ 64 * q) :
    |∑ x, kernel b (n x / d x)| ≤ 66 * q := by
  have hp (x : K) : kernel b (n x / d x) =
      ∑ u : K, (if n x - u * d x = 0 then (1 : ℝ) else 0) * kernel b u := by
    by_cases hx : d x = 0
    · simp [hx, hd x hx]
    simp [sub_eq_zero, ← div_eq_iff hx, ite_mul]
  simp_rw [hp, he]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  have hh (u : K) : (∑ x, if a u * x ^ 2 + l u * x + c u = 0 then (1 : ℝ) else 0) *
      kernel b u = kernel b u + χ (D u) * kernel b u := by
    by_cases hu : u = 0
    · simp [hu]
    rw [quadratic_fiber_count (Basic.ringChar_ne_two_of_card_mod_four hq) (ha u hu),
      hD, add_mul, one_mul]
  simp_rw [hh]
  rw [Finset.sum_add_distrib]
  exact (abs_add_le _ _).trans (by linarith [abs_kernel_sum hq b])

private theorem mobius (b : Bool) {t : K} (ht : t ≠ 1) :
    |∑ x : K, kernel b ((1 - t * x) / (1 - x))| ≤ 66 * q := by
  let e := ((Equiv.subLeft (1 : K)).trans (Equiv.inv K)).trans
    ((Equiv.mulLeft₀ (1 - t) (sub_ne_zero.mpr ht.symm)).trans (Equiv.addLeft t))
  have he (x : K) : kernel b ((1 - t * x) / (1 - x)) =
      kernel b (e x) - if x = 1 then kernel b t else 0 := by
    by_cases hx : x = 1
    · simp [hx, e]
    rw [ite_eq_right hx, sub_zero]
    congr 1
    change _ = t + (1 - t) * (1 - x)⁻¹
    have h := sub_ne_zero.mpr (Ne.symm hx)
    field_simp
    ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib, e.sum_comp, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  refine (abs_sub _ _).trans ?_
  have h := five_le_card hq
  nlinarith [abs_kernel hq b t, abs_kernel_sum hq b, Real.sq_sqrt (by positivity : 0 ≤ q)]

private def bad (K : Type) [Field K] [Fintype K] [DecidableEq K] : Finset K :=
  {1, -1, 4, (4 : K)⁻¹, 2⁻¹, -(2 : K)⁻¹} ∪
    (Finset.univ.filter fun x : K => x ^ 2 = -1)

private theorem bad_size : (bad K).card ≤ 8 := by
  have ht := quadraticChar_card_sqrts (Basic.ringChar_ne_two_of_card_mod_four hq) (-1 : K)
  rw [show {x : K | x ^ 2 = -1}.toFinset =
    Finset.univ.filter (fun x : K => x ^ 2 = -1) by ext; simp] at ht
  have hh : (Finset.univ.filter fun x : K => x ^ 2 = -1).card ≤ 2 := by
    rcases quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0)) with h | h <;>
      omega
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ hh)
  iterate 5 apply (Finset.card_insert_le _ _).trans; apply Nat.succ_le_succ
  simp

private def arg (i j r : Bool) (t x : K) :=
  let y := if i then 1 - t / x else 1 - t * x
  let z := if r then 1 - x else x
  if j then y * z else y / z

private theorem core_sum (b i j r : Bool) {t : K} (ht : t ≠ 0) (hg : t ∉ bad K) :
    |∑ x : Kˣ, kernel b (arg i j r t x.val)| ≤ 68 * q := by
  simp only [bad, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hg
  obtain ⟨⟨h1, hm, h4, hi, hh, hn⟩, hs⟩ := hg
  have h₂ := two_ne_zero_of_card hq
  have h₄ := four_ne_zero_of_card hq
  have hp := mul_ne_zero h₄ ht
  have hq' : 2 * Real.sqrt q ≤ 2 * q := by
    nlinarith [five_le_card hq, Real.sq_sqrt (by positivity : 0 ≤ q)]
  have lift (f : K → K) (hf : |∑ x, kernel b (f x)| ≤ 66 * q) :
      |∑ x : Kˣ, kernel b (f x.val)| ≤ 68 * q := by
    rw [sum_units_eq_sub (fun x => kernel b (f x))]
    exact (abs_sub _ _).trans (by linarith [abs_kernel hq b (f 0)])
  have lin : |∑ x : Kˣ, kernel b (x.val - t)| ≤ 68 * q := by
    apply lift (fun x => x - t)
    change |∑ x, kernel b (Equiv.subRight t x)| ≤ _
    rw [(Equiv.subRight t).sum_comp (kernel b)]
    linarith [abs_kernel_sum hq b, five_le_card hq]
  have pol : |∑ x : Kˣ, kernel b ((1 - t * x.val) * x.val)| ≤ 68 * q := by
    apply lift (fun x => (1 - t * x) * x)
    conv_lhs => arg 1; arg 2; ext x; rw [← div_one ((1 - t * x) * x)]
    refine fibers hq b _ (fun _ => 1) (by simp) (fun _ => -t) (fun _ => 1)
      (fun u => -u) (fun u => -(4 * t) * u + 1) (by simp [ht])
      (by intros; ring) (by intros; ring) (twist_line hq b (neg_ne_zero.mpr hp) one_ne_zero ?_ ?_)
    · intro h
      exact hi (eq_inv_of_mul_eq_one_right (by linear_combination -h))
    · intro h
      exact hh (eq_inv_of_mul_eq_one_right (mul_left_cancel₀ h₂ (by linear_combination -h)))
  cases r <;> cases i <;> cases j
  · refine le_trans (le_of_eq (congrArg abs (Fintype.sum_equiv (Equiv.inv Kˣ) _ _ ?_))) lin
    intro x
    congr 1
    change (1 - t * (x : K)) / x = _
    rw [Equiv.inv_apply, Units.val_inv_eq_inv_val]
    field_simp
  · exact pol
  · refine le_trans (le_of_eq (congrArg abs (Fintype.sum_equiv (Equiv.inv Kˣ) _ _ ?_))) pol
    intro x
    simp [arg, div_eq_mul_inv, Units.val_inv_eq_inv_val]
  · convert lin using 3
    rename_i x _
    congr 1
    change (1 - t / (x : K)) * x = _
    field_simp
  · exact lift _ (mobius hq b h1)
  · apply lift (fun x => (1 - t * x) * (1 - x))
    conv_lhs => arg 1; arg 2; ext x; rw [← div_one ((1 - t * x) * (1 - x))]
    refine fibers hq b _ (fun _ => 1) (by simp) (fun _ => t) (fun _ => -(1 + t))
      (fun u => 1 - u) (fun u => 4 * t * u + (1 - t) ^ 2) (by simp [ht])
      (by intros; ring) (by intros; ring) (twist_line hq b hp
        (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm h1))) ?_ ?_)
    · rw [show 4 * t + (1 - t) ^ 2 = (t - -1) ^ 2 by ring]
      exact pow_ne_zero _ (sub_ne_zero.mpr hm)
    · intro h
      exact hs (mul_left_cancel₀ h₂ (by linear_combination h))
  · have h := lift (fun x => (x - t) / (x * (1 - x))) (by
      refine fibers hq b _ _ ?_ (fun u => u) (fun u => 1 - u) (fun _ => -t)
        (fun u => u ^ 2 + (4 * t - 2) * u + 1) (by simp)
        (by intros; ring) (by intros; ring) (twist_quad hq b ?_ ?_ one_ne_zero ?_)
      · intro x hx
        rcases mul_eq_zero.mp hx with h | h
        · simp [h, ht]
        · rw [← sub_eq_zero.mp h]; exact sub_ne_zero.mpr (Ne.symm h1)
      · rw [show (4 * t - 2) ^ 2 - 4 * 1 = 4 * (4 * t) * (t - 1) by ring]
        exact mul_ne_zero (mul_ne_zero h₄ hp) (sub_ne_zero.mpr h1)
      · intro h
        exact hi (eq_inv_of_mul_eq_one_right (by linear_combination h))
      · convert hp using 2
        ring)
    convert h using 3
    rename_i x _
    congr 1
    change (1 - t / (x : K)) / (1 - x) = _
    rw [← div_div, sub_div (x : K) t, div_self x.ne_zero]
  · have h := lift (fun x => (x - t) * (1 - x) / x) (by
      refine fibers hq b _ _ (by simp [ht]) (fun _ => -1) (fun u => 1 + t - u)
        (fun _ => -t) (fun u => u ^ 2 + (-(2 * (1 + t))) * u + (1 - t) ^ 2)
        (by simp) (by intros; ring) (by intros; ring)
        (twist_quad hq b ?_ ?_ (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm h1))) ?_)
      · rw [show (-(2 * (1 + t))) ^ 2 - 4 * (1 - t) ^ 2 = 4 * (4 * t) by ring]
        exact mul_ne_zero h₄ hp
      · intro h
        exact hn (neg_eq_iff_eq_neg.mp (eq_inv_of_mul_eq_one_right (by linear_combination h)))
      · rw [show 1 + -(2 * (1 + t)) + (1 - t) ^ 2 = t * (t - 4) by ring]
        exact mul_ne_zero ht (sub_ne_zero.mpr h4))
    convert h using 3
    rename_i x _
    congr 1
    change (1 - t / (x : K)) * (1 - x) = _
    field_simp

local notation "J" => permTorusMat K permRj
local notation "R" => permTorusMat K permRr

private def axisOp (b : Bool) := mellinOp K hq (axis b).1 (axis b).2

private theorem axis_entry (b : Bool) (y z : Kˣ) :
    axisOp hq b y z = q⁻¹ * kernel b ((y : K) / z) := by
  rw [axisOp, AppendixASheaf.mellinOp_apply, div_eq_mul_inv,
    ← Units.val_inv_eq_inv_val, ← Units.val_mul, ker_unit]
  cases b <;> simp [axis, mellinKernel_one_zero, mellinKernel_zero_one]

private theorem inner_entry (b j r : Bool) (y x : Kˣ) :
    ((if j then J else 1) * axisOp hq b * (if r then R else 1)) y x =
      q⁻¹ * kernel b (if j then (y : K) * (if r then 1 - (x : K) else x)
        else (y : K) / (if r then 1 - (x : K) else x)) := by
  have he (z : Kˣ) : ((if j then J else 1) * axisOp hq b) y z =
      q⁻¹ * kernel b (if j then (y : K) * z else (y : K) / z) := by
    cases j
    · simpa using axis_entry hq b y z
    simp only [ite_true, permRj_mul_apply]
    rw [← Matrix.transpose_apply (axisOp hq b), axisOp, mellinOp_transpose]
    have h := axis_entry hq b z y⁻¹
    rw [Units.val_inv_eq_inv_val, div_inv_eq_mul, mul_comm (z : K)] at h
    exact h
  cases r
  · simpa using he x
  rw [ite_eq_left (show true = true from rfl), Matrix.mul_apply]
  have hr (w : Kˣ) : R w x = if (w : K) = 1 - x then 1 else 0 := by
    rw [← Matrix.transpose_apply (R), permTorusMat_transpose,
      show permRr⁻¹ = permRr by decide, AppendixASheaf.permTorusMat_permRr_apply]
  simp only [ite_true, hr, mul_ite, mul_one, mul_zero]
  by_cases hx : 1 - (x : K) = 0
  · cases j <;> simp [hx, Units.ne_zero]
  let z := Units.mk0 _ hx
  rw [Finset.sum_eq_single z (fun w _ hw =>
    ite_eq_right fun h : (w : K) = 1 - x => hw (Units.ext h)) (by simp),
    ite_eq_left (show (z : K) = 1 - x from rfl)]
  exact he z

private def core (b i j r : Bool) :=
  (if i then J else 1) * (R * ((if j then J else 1) * axisOp hq b * (if r then R else 1)))

private theorem core_diag (b i j r : Bool) (t : Kˣ) :
    diagSum (core hq b i j r) t = q⁻¹ *
      ∑ x : Kˣ, kernel b (arg i j r (if i then (t : K)⁻¹ else t) x.val) := by
  rw [diagSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  let u := if i then (t * x)⁻¹ else t * x
  let A := (if j then J else 1) * axisOp hq b * (if r then R else 1)
  have hu : core hq b i j r (t * x) x = (R * A) u x := by
    cases i <;> simp [core, A, u, permRj_mul_apply]
  have hy : (if i then 1 - (if i then (t : K)⁻¹ else t) / x
      else 1 - (if i then (t : K)⁻¹ else t) * x) = 1 - (u : K) := by
    cases i <;> simp [u, Units.val_inv_eq_inv_val, div_eq_mul_inv, mul_comm]
  rw [hu, Matrix.mul_apply]
  simp only [arg, hy]
  conv_lhs => simp only [AppendixASheaf.permTorusMat_permRr_apply, ite_mul, one_mul, zero_mul]
  by_cases hx : 1 - (u : K) = 0
  · cases j <;> simp [hx, Units.ne_zero]
  let z := Units.mk0 _ hx
  rw [Finset.sum_eq_single z (fun w _ hw =>
    ite_eq_right fun h : (w : K) = 1 - u => hw (Units.ext h)) (by simp),
    ite_eq_left (show (z : K) = 1 - u from rfl)]
  exact inner_entry hq b j r z x

private def Energy (A : Matrix Kˣ Kˣ ℝ) := ∑ t, diagSum A t ^ 2 ≤ 70 ^ 2 * q

private theorem core_energy (b i j r : Bool) : Energy (core hq b i j r) := by
  let f : Kˣ → K := fun t => if i then (t : K)⁻¹ else t
  let B := Finset.univ.filter fun t => f t ∈ bad K
  have hc : (B.card : ℝ) ≤ 8 := by
    have hin : Function.Injective f := by
      intro x y h
      apply Units.ext
      cases i <;> simpa [f] using h
    exact_mod_cast (Finset.card_le_card_of_injOn f
      (fun _ h => (Finset.mem_filter.mp h).2) hin.injOn).trans (bad_size hq)
  let D := diagSum (core hq b i j r)
  have he (t : Kˣ) : |D t / 2| =
      q⁻¹ * |∑ x : Kˣ, kernel b (arg i j r (f t) x.val)| / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    unfold D
    rw [core_diag, abs_mul, abs_of_pos (by positivity : 0 < q⁻¹)]
  have hg (t : Kˣ) (ht : t ∉ B) : |D t / 2| ≤ 34 := by
    rw [he, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), inv_mul_le_iff₀ (by positivity)]
    have ht' : f t ∉ bad K := fun h => ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    linarith only [core_sum hq b i j r (by cases i <;> simp [f]) ht']
  have ha (t : Kˣ) : |D t / 2| ≤ Real.sqrt q := by
    rw [he, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), inv_mul_le_iff₀ (by positivity)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (fun _ _ => abs_kernel hq b _)).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_units_real hq]
    nlinarith [Real.sqrt_nonneg q]
  have h := sum_sq_le_of_exceptional hq (D := fun t => D t / 2) B hg ha
  simp only [div_pow, ← Finset.sum_div] at h
  change ∑ t, D t ^ 2 ≤ _
  nlinarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ q by positivity)]

omit hq

private theorem jj : (J) * J = 1 := permJ_mul_permJ

private def Both (A : Matrix Kˣ Kˣ ℝ) := Energy A ∧ Energy (J * A)

private theorem Energy.flip {A : Matrix Kˣ Kˣ ℝ} (h : Energy A) :
    Energy (J * A * J) := by
  have he (t : Kˣ) : diagSum (J * A * J) t = diagSum A t⁻¹ := by
    refine Fintype.sum_equiv (Equiv.inv _) _ _ fun x => ?_
    rw [mul_permRj_apply, permRj_mul_apply, mul_inv_rev, mul_comm, Equiv.inv_apply]
  unfold Energy
  simp_rw [he]
  exact le_trans (le_of_eq (Equiv.sum_comp (Equiv.inv Kˣ) (fun t => diagSum A t ^ 2))) h

private theorem Both.left {A : Matrix Kˣ Kˣ ℝ} (h : Both A) : Both (J * A) :=
  ⟨h.2, by rw [← Matrix.mul_assoc, jj, Matrix.one_mul]; exact h.1⟩

private theorem Both.right {A : Matrix Kˣ Kˣ ℝ} (h : Both A) : Both (A * J) := by
  have e := Energy.flip h.2
  rw [← Matrix.mul_assoc, jj, Matrix.one_mul] at e
  exact ⟨e, by rw [← Matrix.mul_assoc]; exact Energy.flip h.1⟩

private theorem Energy.transpose {A : Matrix Kˣ Kˣ ℝ} (h : Energy A) :
    Energy A.transpose := by
  have he (t : Kˣ) : diagSum A.transpose t = diagSum A t⁻¹ := by
    refine Fintype.sum_equiv (Equiv.mulLeft t) _ _ fun x => ?_
    simp
  unfold Energy
  simp_rw [he]
  exact le_trans (le_of_eq (Equiv.sum_comp (Equiv.inv Kˣ) (fun t => diagSum A t ^ 2))) h

private theorem Both.transpose {A : Matrix Kˣ Kˣ ℝ} (h : Both A) : Both A.transpose := by
  have e := Energy.transpose h.right.1
  rw [Matrix.transpose_mul, permTorusMat_transpose, show permRj⁻¹ = permRj by decide] at e
  exact ⟨Energy.transpose h.1, e⟩

private theorem perm_j (π : Equiv.Perm (Fin 3)) :
    permTorusMat K (π * permRj) = permTorusMat K π * J := by
  ext x y
  rw [mul_permRj_apply]
  simp [permTorusMat, AppendixAS3.pgl2Act_permPGL_mul,
    AppendixAS3.pgl2Act_permPGL_permRj y.ne_zero, Units.val_inv_eq_inv_val]

private theorem j_perm (π : Equiv.Perm (Fin 3)) :
    permTorusMat K (permRj * π) = J * permTorusMat K π := by
  have e := congrArg Matrix.transpose (perm_j (K := K) π⁻¹)
  simpa only [Matrix.transpose_mul, permTorusMat_transpose, mul_inv_rev, inv_inv,
    show permRj⁻¹ = permRj by decide] using e

def Moving (π : Equiv.Perm (Fin 3)) := π ≠ 1 ∧ π ≠ permRj

include hq

private theorem moving_left (b : Bool) (π σ : Equiv.Perm (Fin 3)) (hm : Moving π) :
    Both (permTorusMat K π * axisOp hq b * permTorusMat K σ) := by
  have aux (j r : Bool) :
      Both (R * ((if j then J else 1) * axisOp hq b * (if r then R else 1))) := by
    exact ⟨by simpa only [core, Bool.false_eq_true, ite_false, Matrix.one_mul] using
      core_energy hq b false j r, core_energy hq b true j r⟩
  have e : axisOp hq b * J = J * axisOp hq b := mellinMat_mul_invPerm hq _ _
  have right (j : Bool) :
      Both (R * (if j then J else 1) * axisOp hq b * permTorusMat K σ) := by
    have h (r : Bool) :
        Both (R * (if j then J else 1) * axisOp hq b * (if r then R else 1)) := by
      simpa only [Matrix.mul_assoc] using aux j r
    have h' : Both (R * (if j then J else 1) * axisOp hq b * (J * R)) := by
      have hs : (if j then J else 1) * J = (if !j then J else 1) := by
        cases j <;> simp [jj]
      rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (axisOp hq b), e,
        ← Matrix.mul_assoc _ (J), Matrix.mul_assoc (R) _ (J), hs]
      simpa only [Matrix.mul_assoc, ite_true] using aux (!j) true
    rcases perm_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [Row5PunctureAndRuleCombinatorics.permTorusMat_one]
      exact h false
    · simpa using (h false).right
    · exact h true
    · rw [j_perm]; exact h'
    · rw [perm_j, ← Matrix.mul_assoc]; exact (h true).right
    · rw [permRx, perm_j, j_perm, ← Matrix.mul_assoc]; exact h'.right
  have h : Both (R * axisOp hq b * permTorusMat K σ) := by simpa using right false
  rcases perm_cases π with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hm.1 rfl).elim
  · exact (hm.2 rfl).elim
  · exact h
  · rw [j_perm]
    simpa only [Matrix.mul_assoc] using h.left
  · rw [perm_j]; exact right true
  · rw [permRx, perm_j, j_perm]
    simpa only [Matrix.mul_assoc, ite_true] using (right true).left

private theorem both_perm (b : Bool) (π σ : Equiv.Perm (Fin 3)) (hm : Moving π ∨ Moving σ) :
    Both (permTorusMat K π * axisOp hq b * permTorusMat K σ) := by
  rcases hm with h | h
  · exact moving_left hq b π σ h
  have hi : Moving σ⁻¹ :=
    ⟨fun e => h.1 (inv_eq_one.mp e), fun e => h.2 (by
      rw [← inv_inv σ, e]; decide)⟩
  have ht := (moving_left hq b σ⁻¹ π⁻¹ hi).transpose
  simpa only [Matrix.transpose_mul, permTorusMat_transpose, inv_inv, axisOp,
    mellinOp_transpose, Matrix.mul_assoc] using ht

theorem two_perm_energy (b : Bool) (π σ : Equiv.Perm (Fin 3)) (hm : Moving π ∨ Moving σ) :
    ∑ t, diagSum (permTorusMat K π * mellinOp K hq (axis b).1 (axis b).2 *
      permTorusMat K σ) t ^ 2 ≤ 70 ^ 2 * q :=
  (both_perm hq b π σ hm).1

omit hq

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem second_axis_five : ∑ x : ZMod 5, weight true x = -6 := by
  have hq5 : Fintype.card (ZMod 5) % 4 = 1 := by rw [ZMod.card]
  simp only [weight_eq hq5, Bool.true_eq_false, and_false, ite_false, sub_zero]
  have h : (∑ x : ZMod 5, quadraticChar (ZMod 5) (x * (1 - x)) *
      ∑ u : ZMod 5, quadraticChar (ZMod 5) (u * (u - 1) * (u - x))) = -6 := by
    decide +kernel
  simpa only [kernel, ite_true, mul_one, cubic, Int.cast_sum, Int.cast_mul,
    Int.cast_neg, Int.cast_ofNat] using congrArg (Int.cast : ℤ → ℝ) h

include hq

private theorem trace_aux {A B : Matrix Kˣ Kˣ ℝ} {β : ℝ}
    (ha : Cov false false A) (hop : Quartet.matOpNormLe A β) (he : Energy B) :
    |(A * B).trace| / (Fintype.card Kˣ : ℝ) ≤ 88 * β / Real.sqrt q := by
  rw [convolution_of_balanced ha] at hop ⊢
  have hβ := hop.1
  have hs := Real.sqrt_le_sqrt he
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 70 ^ 2), Real.sqrt_sq (by norm_num)] at hs
  refine (div_le_div_of_nonneg_right ((abs_trace_convMat_mul_le_l2 _ _ hop).trans
    (mul_le_mul_of_nonneg_left hs hβ)) card_units_real_pos.le).trans ?_
  rw [card_units_real hq]
  calc β * (70 * Real.sqrt q) / (q - 1) = (70 * β) * (Real.sqrt q / (q - 1)) := by ring
    _ ≤ (70 * β) * ((5 / 4) / Real.sqrt q) :=
      mul_le_mul_of_nonneg_left (sqrt_div_card_sub_one_le hq) (by positivity)
    _ ≤ _ := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

theorem abs_trace_two_perm (i b : Bool) (π σ : Equiv.Perm (Fin 3)) (hm : Moving π ∨ Moving σ)
    {A : Matrix Kˣ Kˣ ℝ} {β : ℝ} (ha : Cov i false A) (hop : Quartet.matOpNormLe A β) :
    |(A * (permTorusMat K π * mellinOp K hq (axis b).1 (axis b).2 *
      permTorusMat K σ)).trace| / (Fintype.card Kˣ : ℝ) ≤ 88 * β / Real.sqrt q := by
  have h := both_perm hq b π σ hm
  cases i
  · exact trace_aux hq ha hop h.1
  have hj : Cov true false (J) := cov_letter hq
    (s := .det (.perm permRj)) (.inr rfl)
  have hc : Cov false false (A * J) := ha.mul hj
  have hb := Quartet.matOpNormLe_mul hop (matOpNormLe_permTorusMat' permRj)
  rw [mul_one] at hb
  have ht := trace_aux hq hc hb h.2
  rw [Matrix.mul_assoc A, ← Matrix.mul_assoc (J), jj, Matrix.one_mul] at ht
  exact ht

end Field

open Row5CycleWitnessAndBalancedCovClosure

def flank (π : Option (Equiv.Perm (Fin 3))) : OpenPath :=
  π.toList.map fun s => .det (.perm s)

def cut (π σ : Option (Equiv.Perm (Fin 3))) (b : Bool) : OpenPath :=
  flank π ++ [letter (axis b)] ++ flank σ

def BalancedTwoPermCore (w : OpenPath) : Prop :=
  ∃ (p : OpenPath) (i b : Bool) (π σ : Option (Equiv.Perm (Fin 3))),
    w = p ++ cut π σ b ∧ (Moving (π.getD 1) ∨ Moving (σ.getD 1)) ∧
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (hq : Fintype.card K % 4 = 1),
      Cov i false (evalOpenPath K hq p)

def IsBalancedTwoPermMellinCutPath := RotClosure BalancedTwoPermCore

section Paths

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable (hq : Fintype.card K % 4 = 1)

theorem abs_cut (p : OpenPath) (i b : Bool) (π σ : Option (Equiv.Perm (Fin 3)))
    (hm : Moving (π.getD 1) ∨ Moving (σ.getD 1)) (ha : Cov i false (evalOpenPath K hq p)) :
    |openPathNormTrace K hq (p ++ cut π σ b)| ≤
      88 * openPathNormBound p / Real.sqrt (Fintype.card K) := by
  have he (τ : Option (Equiv.Perm (Fin 3))) :
      evalOpenPath K hq (flank τ) = permTorusMat K (τ.getD 1) := by
    cases τ <;> simp [flank, evalOpenPath, evalOpenLetter, evalDetLetter,
      Row5PunctureAndRuleCombinatorics.permTorusMat_one]
  rw [openPathNormTrace, abs_div, abs_of_pos card_units_real_pos, evalOpenPath_append,
    cut, evalOpenPath_append, evalOpenPath_append, he, he]
  simpa only [letter, evalOpenPath, evalOpenLetter, Matrix.mul_one] using
    abs_trace_two_perm hq i b _ _ hm ha (matOpNormLe_evalOpenPath_uncond hq p)

theorem abs_openPathNormTrace_harderWitnessPath :
    |openPathNormTrace K hq harderWitnessPath| ≤ 176 / Real.sqrt (Fintype.card K) := by
  have hc : Cov false false (evalOpenPath K hq [.mellin 1 0]) := by
    apply cov_path hq (w := [.mellin 1 0])
    simp [IsOddInvDilationLetter]
  have h := abs_cut hq _ false false (some permRr) (some (Equiv.swap 0 2))
    (.inl ⟨by decide, by decide⟩) hc
  rw [show openPathNormBound [.mellin 1 0] = 2 by
    norm_num [openPathNormBound, openLetterNormBound], show (88 : ℝ) * 2 = 176 by norm_num] at h
  exact h

end Paths

def OpenWordCancellation (w : OpenPath) := OpenWordCancellationOn (fun u => u = w)

theorem openWordCancellation_harderWitnessPath : OpenWordCancellation harderWitnessPath := by
  refine ⟨176, 1, by norm_num, le_rfl, ?_⟩
  rintro w rfl K _ _ _ hq _
  simpa using abs_openPathNormTrace_harderWitnessPath hq

theorem openWordCancellationOn_balancedTwoPermMellinCut :
    OpenWordCancellationOn IsBalancedTwoPermMellinCutPath := by
  apply openWordCancellationOn_rotClosure
  refine ⟨88, 64, by norm_num, by norm_num, ?_⟩
  rintro w ⟨p, i, b, π, σ, rfl, hm, hp⟩ K _ _ _ hq _
  refine (abs_cut hq p i b π σ hm (hp K hq)).trans ?_
  rw [wordComplexity_append]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((openPathNormBound_le p).2.trans (pow_le_pow_right₀ (by norm_num)
      (Nat.le_add_right _ _))) (by norm_num)) (by positivity)

def IsPostWave58ResidualMellinOnlyPath (w : OpenPath) : Prop :=
  IsPostWave57ResidualMellinOnlyPath w ∧ ¬ IsBalancedTwoPermMellinCutPath w

theorem harderWitnessPath_removed : ¬ IsPostWave58ResidualMellinOnlyPath harderWitnessPath := by
  rintro ⟨_, hn⟩
  refine hn ⟨[], _, rfl, [.mellin 1 0], false, false, some permRr, some (Equiv.swap 0 2),
    rfl, .inl ⟨by decide, by decide⟩, ?_⟩
  intro K _ _ _ hq
  apply cov_path hq (w := [.mellin 1 0])
  simp [IsOddInvDilationLetter]

theorem cliqueBound_c68634297_of_marginal_and_postWave58Residual
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostWave58ResidualMellinOnlyPath) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) := by
  apply cliqueBound_c68634297_of_marginal_and_postWave57Residual hmarg
  refine (openWordCancellationOn_or openWordCancellationOn_balancedTwoPermMellinCut
    hres).mono fun w hw => ?_
  by_cases h : IsBalancedTwoPermMellinCutPath w
  · exact .inl h
  exact .inr ⟨hw, h⟩

theorem cliqueBound_c68634297_of_marginal_and_postWave58Residual_decimal
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostWave58ResidualMellinOnlyPath) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (0.35330 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (0.35330 : ℝ) / 3) < 0.68634297 :=
  frozen_decimal_iff.mpr
    (cliqueBound_c68634297_of_marginal_and_postWave58Residual hmarg hres)

private theorem interior {r : OpenPath} (h : OpenLetter.mellin 2 0 ∈ r.tail.dropLast) :
    ¬ MellinGapShape IsTwoUShiftedGap r ∧ ¬ MellinGapShape IsPushedGap r := by
  have aux (G : OpenPath → Prop) (hg : ∀ g, G g → ∃ l : List DetLetter, g = l.map .det) :
      ¬ MellinGapShape G r := by
    rintro ⟨g, he, hw⟩
    obtain ⟨l, rfl⟩ := hg g he
    rcases hw with ⟨a, b, rfl⟩ | ⟨a, b, c, d, rfl⟩
    · have ht := List.mem_of_mem_dropLast h
      simp at ht
    · simp at h
  constructor
  · apply aux
    intro g hg
    rcases hg with ⟨l, s, _, _, _, he | he⟩ | ⟨l, s, _, _, _, he | he⟩ |
      ⟨l, s, i, e, _, _, _, he⟩ <;> exact ⟨_, he⟩
  · exact aux _ fun _ ⟨g, _, he, _⟩ => ⟨g, he⟩

/-- Both Mellin letters now have degree two. -/
abbrev nextHarderWitnessPath : OpenPath :=
  [.mellin 2 0, .det (.perm permRr), .mellin 2 0, .det (.perm (Equiv.swap 0 2))]

private theorem exclude_transpositions {r : OpenPath} (hj : .det (.perm permRr) ∈ r)
    (hc : countMellin r ≠ 1) (hi : OpenLetter.mellin 2 0 ∈ r.tail.dropLast)
    (hm : ∃ s ∈ r.dropLast.dropLast, ¬ dilationLetter s)
    (h₁ : r.tail ∉ collapsingGaps) (h₂ : r.tail.dropLast ∉ collapsingGaps)
    (ht : openConfCount r.tail ≠ 1) (hd : openConfCount r.tail.dropLast ≠ 1)
    (hl : r.length = 4) : Excluded r := by
  obtain ⟨s, hs, hn⟩ := hm
  refine excluded_of_core (not_closed_marginal_of hj (not_singleGapShape_of_countMellin hc)
    (not_singleGapShape_of_countMellin hc) (not_dilationPermShape_of_mem hn hs) ?_ ?_)
    h₁ h₂ (.inr ht) (.inl (.inr hd))
  · rintro ⟨a, b, c, d, g, _, _, rfl⟩
    simp at hi
  · rintro ⟨a, b, c, d, e, rfl⟩
    simp at hl

private theorem nextHarderWitnessPath_prior :
    IsMellinOnlyPath nextHarderWitnessPath ∧ AdmissibleOpenPath nextHarderWitnessPath ∧
      IsPostWave55ResidualMellinOnlyPath nextHarderWitnessPath := by
  have hm : IsMellinOnlyPath nextHarderWitnessPath := fun s hs d h => by subst h; simp at hs
  have ha : AdmissibleOpenPath nextHarderWitnessPath := by
    refine ⟨⟨_, List.mem_cons_self, rfl⟩, ?_⟩
    simp only [AdmissibleFrom, isOutsidePairStabGap, inPairStabGap, List.nil_append]
    decide
  have hx : ∀ x y : OpenPath, nextHarderWitnessPath = x ++ y → Excluded (y ++ x) := by
    intro x y e
    by_contra hn
    rcases rotClosure_four (P := fun r => ¬ Excluded r) ⟨x, y, e, hn⟩ with h | h | h | h <;>
      apply h <;> refine exclude_transpositions (by simp) (by decide) (by simp) ?_
        (by simp [collapsingGaps, witnessGap, gapPath])
        (by simp [collapsingGaps, witnessGap, gapPath]) (by decide) (by decide) rfl <;>
      simp [dilationLetter]
  have hn : net nextHarderWitnessPath ^ 2 ≠ 1 := by decide
  refine ⟨hm, ha, ⟨isPostSingleUResidual_of hm ha (.inr (by decide)) hx, ?_⟩, ?_⟩
  · intro h
    rcases rotClosure_four h with h | h | h | h <;>
      exact not_twoUCollapseShape_of_blocks (by decide) h
  rintro (hs | h | h | h | hs)
  · rcases rotClosure_four hs with h | h | h | h <;>
      exact (interior (by simp)).1 h
  · exact hn (net_square (.inl h))
  · exact hn (net_square (.inr h))
  · have h' := h.1.1 (.det (.perm permRr)) (by simp)
    exact absurd h' (by change ¬ (permRr = 1 ∨ permRr = permRj); decide)
  · rcases rotClosure_four hs with h | h | h | h <;>
      exact (interior (by simp)).2 h

private theorem no_slide {x y : OpenPath} (e : nextHarderWitnessPath = x ++ y)
    {s : OpenLetter} (hs : s ∈ y ++ x) : ¬ SlideLetter s := by
  have hm : s ∈ nextHarderWitnessPath := by
    rw [e, List.mem_append, or_comm]
    exact List.mem_append.mp hs
  simp only [nextHarderWitnessPath, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl <;>
    simp [SlideLetter, BridgeLetter, show permRr ≠ permRj by decide,
      show permRr ≠ 1 by decide, show Equiv.swap (0 : Fin 3) 2 ≠ permRj by decide,
      show Equiv.swap (0 : Fin 3) 2 ≠ 1 by decide]

theorem nextHarderWitnessPath_postWave58 :
    IsMellinOnlyPath nextHarderWitnessPath ∧ AdmissibleOpenPath nextHarderWitnessPath ∧
      IsPostWave58ResidualMellinOnlyPath nextHarderWitnessPath := by
  obtain ⟨hm, ha, hr⟩ := nextHarderWitnessPath_prior
  refine ⟨hm, ha, ⟨⟨hr, ?_⟩, ?_, ?_⟩, ?_⟩
  · rintro ⟨x, y, e, h⟩
    obtain ⟨p, s, v, he, hs⟩ := first_two h
    exact no_slide e (by rw [he]; simp : s ∈ y ++ x) (.inr hs)
  · rintro ⟨x, y, e, p, i, rev, b, he, _⟩
    have hd : OpenLetter.det (.mask false true) ∈ nextHarderWitnessPath := by
      rw [e, List.mem_append, or_comm, ← List.mem_append, he]
      cases rev <;> simp [tailBlock]
    simp [nextHarderWitnessPath] at hd
  · rintro ⟨x, y, e, p, r, g, u, he, hn, hg, _⟩
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil g hn
    exact no_slide e (by rw [he]; simp [hs] : s ∈ y ++ x) (hg s hs)
  · rintro ⟨x, y, e, p, i, b, π, σ, he, _⟩
    have hd : letter (axis b) ∈ nextHarderWitnessPath := by
      rw [e, List.mem_append, or_comm, ← List.mem_append, he]
      simp [cut]
    cases b <;> simp [nextHarderWitnessPath, letter, axis] at hd

end Paley.Arithmetic.Row5TwoPermMellinClosurePush
