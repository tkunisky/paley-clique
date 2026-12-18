/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Row5ArbitraryDegreeMobiusClosure
import all Paley.Arithmetic.Row5ArbitraryDegreeMobiusClosure
import all Paley.Arithmetic.Row5TwoPermMellinClosure
import all Paley.Arithmetic.Row5MellinCommutationCollapse
import all Paley.Arithmetic.Row5UnifiedClosureAndResidual
import all Paley.Arithmetic.Row5EvenInversionAndPureCovariantClosure
import all Paley.Arithmetic.Row5TwoUShiftedLegendre
import all Paley.Arithmetic.Row5PureCovariantMarginalClosure
import Mathlib.Tactic

/-!
# Masked Möbius cuts in Row 5

For the two canonical blocks put $y = 1 - tx$ and take $z = x$ or $z = 1 - x$.
In the coordinate $u = y/z$, the masks introduce roots at $-t, 1-t$ in the first
case and at $t, 1$ in the second. Outside the exceptional dilations, reflection
about $1/2$ detects every surviving moving root. When none survive, the sum
reduces to one of four elementary twists with a bounded number of terms omitted.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.Row5MaskedMobiusBlocksClosurePush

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

open Polynomial Row5ArbitraryDegreeMobiusClosurePush
local notation:max "χ" z:max => (quadraticChar K z : ℝ)

include hq

private theorem reflC (x : K) : cubic (1 - x) = cubic x := by
  have h := AppendixAS3.legendreV_one_sub hq x
  exact (div_left_inj₀ (by positivity : Real.sqrt q ≠ 0)).mp h

private theorem allC (x : K) : |cubic x| ≤ 2 * Real.sqrt q := by
  by_cases h : x = 0
  · subst x
    simpa using (reflC hq (0 : K)) ▸
      (show |cubic (1 - (0 : K))| ≤ 2 * Real.sqrt q from abs_cubic hq (by simp))
  exact abs_cubic hq h

private theorem bare (a b : Bool) :
    |∑ x : K, χ ((if a then x else 1) * (if b then 1 - x else 1)) * cubic x| ≤
      2 * q := by
  have hz : ∑ x : K, cubic x = 0 := by
    unfold cubic
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ => ?_
    have h : ∑ i : K, χ (t - i) = 0 := by
      refine ((Equiv.subLeft t).sum_comp (fun z => χ z)).trans ?_
      rw [ ← Int.cast_sum,
        quadraticChar_sum_zero (Basic.ringChar_ne_two_of_card_mod_four hq), Int.cast_zero]
    simp only [map_mul, Int.cast_mul, ← Finset.mul_sum, h, mul_zero]
  have hu : ∑ x : K, χ (1 - x) * cubic x = 1 := by
    simpa [Row5TwoPermMellinClosurePush.weight] using weight_sum_false hq
  have hv : ∑ x : K, χ x * cubic x = 1 := by
    rw [← hu]
    exact Fintype.sum_equiv (Equiv.subLeft 1) _ _ fun x => by simp [reflC hq]
  have hc : (1 : ℝ) ≤ q := by exact_mod_cast Fintype.card_pos
  cases a <;> cases b
  · simp [hz]
  · simp only [Bool.false_eq_true, ite_false, ite_true, one_mul, hu, abs_one]; linarith
  · simp only [Bool.false_eq_true, ite_false, ite_true, mul_one, hv, abs_one]; linarith
  · simpa [kernel] using abs_kernel_sum hq true

private theorem deleted (a b : Bool) (P : K[X]) (hp : P ≠ 0) (hd : P.natDegree ≤ 12) :
    |∑ x : K, χ ((if a then x else 1) * (if b then 1 - x else 1) * P.eval x ^ 2) *
      cubic x| ≤ 26 * q := by
  let f (x : K) := χ ((if a then x else 1) * (if b then 1 - x else 1)) * cubic x
  let s := P.roots.toFinset
  have e (x : K) : χ ((if a then x else 1) * (if b then 1 - x else 1) * P.eval x ^ 2) *
      cubic x = f x - if x ∈ s then f x else 0 := by
    simp only [s, Multiset.mem_toFinset, mem_roots hp, IsRoot.def]
    by_cases h : P.eval x = 0
    · simp [h]
    unfold f
    simp only [h, ite_false, sub_zero, sq, map_mul, Int.cast_mul,
      quadraticChar_mul_self_unit _ h, mul_one]
  simp_rw [e]
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  refine (abs_sub _ _).trans ((add_le_add (bare hq a b)
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ =>
      show |f x| ≤ 2 * Real.sqrt q by
        unfold f
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (abs_quadraticChar_le_one _)).trans
          (allC hq x)))).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have hc : (s.card : ℝ) ≤ 12 := by
    exact_mod_cast (Multiset.toFinset_card_le _).trans ((card_roots' _).trans hd)
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast Fintype.card_pos
  nlinarith [Real.sq_sqrt (show 0 ≤ q by positivity), Real.sqrt_nonneg q,
    mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg q)]

/-- Reflection detects nonconstant square classes. In the elementary cases the
square factor can delete at most twelve terms from a complete sum. -/
theorem abs_sum_masked_cubic_le {S : K[X]} (hd : S.natDegree ≤ 12)
    (h₀ : X ∣ S) (h₁ : X - 1 ∣ S)
    (h : (∀ c P, S * S.comp (1 - X) ≠ C c * P ^ 2) ∨
      ∃ (m n : ℕ) (P : K[X]), S = X ^ m * (1 - X) ^ n * P ^ 2) :
    |∑ x : K, χ (S.eval x) * cubic x| ≤ 64 * q := by
  have parity (Y : K[X]) (n : ℕ) :
      ∃ (a : Bool) (P : K[X]), Y ^ n = (if a then Y else 1) * P ^ 2 := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨false, Y ^ k, by simp [pow_add, sq]⟩
    · exact ⟨true, Y ^ k, by simp only [ite_true, pow_succ, two_mul, pow_add]; ring1⟩
  have reduce : (∃ (m n : ℕ) (P : K[X]), S = X ^ m * (1 - X) ^ n * P ^ 2) →
      ∃ (a b : Bool) (P : K[X]), S =
        (if a then X else 1) * (if b then 1 - X else 1) * P ^ 2 := by
    rintro ⟨m, n, P, he⟩
    obtain ⟨a, A, ha⟩ := parity X m
    obtain ⟨b, B, hb⟩ := parity (1 - X) n
    exact ⟨a, b, A * B * P, by rw [he, ha, hb]; ring1⟩
  rcases h.imp_right reduce with hn | ⟨a, b, P, rfl⟩
  · by_cases hb : 32 < Real.sqrt q
    · have hd' : (S.comp (1 - X)).natDegree ≤ 12 := by
        rw [natDegree_comp, ← natDegree_neg (1 - X : K[X]), neg_sub, ← C_1 (R := K),
          natDegree_X_sub_C, mul_one]
        exact hd
      obtain ⟨x, hx⟩ := negative_value hq hb
        ((natDegree_mul_le_of_le hd hd').trans (by decide)) hn
      simp only [eval_mul, eval_comp, eval_sub, eval_one, eval_X, map_mul] at hx
      have hx₁ : S.eval x ≠ 0 := by intro e; simp [e] at hx
      have hx₂ : S.eval (1 - x) ≠ 0 := by intro e; simp [e] at hx
      suffices hh : |∑ z : K, χ (S.eval z) * cubic (X.eval z)| ≤ 64 * q by simpa using hh
      refine (abs_sum_shifted_cubic_le (Basic.ringChar_ne_two_of_card_mod_four hq) h₀ h₁
        ⟨x, _, hx₁, hx₂, ?_, ?_⟩).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      · simp only [eval_X, reflC hq]
      · rcases quadraticChar_dichotomy hx₂ with e | e <;> simp_all only [mul_one,
          mul_neg, neg_neg, neg_inj]
      · have : (S.natDegree : ℝ) ≤ 12 := by exact_mod_cast hd
        linarith
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (fun x _ => show |χ (S.eval x) * cubic x| ≤ 64 by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (abs_quadraticChar_le_one _)).trans
          ((allC hq x).trans (by linarith)))).trans ?_)
    simp [mul_comm]
  · by_cases hp : P = 0
    · simp [hp]
    have ht : (if a then X else (1 : K[X])) * (if b then 1 - X else 1) ≠ 0 := by
      have hne : (1 - X : K[X]) ≠ 0 := fun e => by
        simpa using congrArg (eval (0 : K)) e
      cases a <;> cases b <;> simp [hne]
    rw [natDegree_mul ht (pow_ne_zero _ hp), natDegree_pow] at hd
    have he := deleted hq a b P hp (by omega)
    cases a <;> cases b <;> simp only [ite_true, Bool.false_eq_true, ite_false, eval_mul,
      eval_pow, eval_one, eval_X, eval_sub] at he ⊢ <;>
      exact he.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

omit hq

private def sel {A : Type} [One A] (a : Bool) (x : A) := if a then x else 1

private def baseP (K : Type) [Field K] (a b : Bool) : K[X] :=
  sel a X * sel b (1 - X) * (X * (1 - X)) ^ 2

private def twistP (a b d e : Bool) (v w : K) : K[X] :=
  baseP K a b * sel d (X - C v) * sel e (X - C w)

omit [Fintype K] [DecidableEq K] in
private theorem base_ne (a b : Bool) {x : K} (h : x ≠ 0) (h' : x ≠ 1) :
    (baseP K a b).eval x ≠ 0 := by
  cases a <;> cases b <;> simp [baseP, sel, h, sub_ne_zero.mpr (Ne.symm h')]

omit [Fintype K] [DecidableEq K] in
private theorem simple {S P : K[X]} {v : K} (he : S = (X - C v) * P)
    (hp : P.eval v ≠ 0) (hm : S.eval (1 - v) ≠ 0) :
    ∀ c Q, S * S.comp (1 - X) ≠ C c * Q ^ 2 := by
  intro c Q
  rw [he, mul_assoc]
  apply mul_ne_C_mul_sq (irreducible_X_sub_C v).squarefree (by simp)
  apply IsCoprime.symm
  apply isCoprime_X_sub_C
  rw [eval_mul, eval_comp, ← he, eval_sub, eval_one, eval_X]
  exact mul_ne_zero hp hm

private def Regular (v : K) := v ≠ 0 ∧ v ≠ 1 ∧ 1 - v ≠ v

include hq

private theorem twist_bound (a b d e : Bool) (v w : K)
    (hv : Regular v) (hw : e = true → Regular w) (hvw : v ≠ w) (hs : 1 - v ≠ w) :
    |∑ x : K, χ ((twistP a b d e v w).eval x) * cubic x| ≤ 64 * q := by
  have deg (j : Bool) {P : K[X]} (hp : P.natDegree ≤ 1) : (sel j P).natDegree ≤ 1 := by
    cases j <;> simp [sel, hp]
  have h1 : (1 - X : K[X]).natDegree ≤ 1 :=
    natDegree_sub_le_of_le (natDegree_one.le.trans (by decide : 0 ≤ 1)) natDegree_X.le
  apply abs_sum_masked_cubic_le hq
  · have hb : (baseP K a b).natDegree ≤ 6 := by
      refine natDegree_mul_le_of_le (natDegree_mul_le_of_le (deg a natDegree_X.le)
        (deg b h1)) (show _ ≤ 4 from ?_)
      rw [natDegree_pow]
      have ht := natDegree_mul_le_of_le (natDegree_X.le) h1
      omega
    exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le hb
      (deg d (natDegree_X_sub_C v).le)) (deg e (natDegree_X_sub_C w).le)).trans (by decide)
  · apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_right
    exact dvd_pow (dvd_mul_right _ _) (by decide)
  · apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_right
    exact dvd_pow (dvd_mul_of_dvd_right (by exact ⟨-1, by ring1⟩ : X - 1 ∣ (1 - X : K[X]))
      _) (by decide)
  cases d
  · cases e
    · refine .inr ⟨a.toNat, b.toNat, X * (1 - X), ?_⟩
      cases a <;> cases b <;> simp [twistP, sel, baseP]
    obtain ⟨h, h', h''⟩ := hw rfl
    left
    apply simple (v := w) (P := baseP K a b) (by simp [twistP, sel, mul_comm])
      (base_ne a b h h')
    simp [twistP, sel, base_ne a b (sub_ne_zero.mpr (Ne.symm h'))
      (show 1 - w ≠ 1 by simpa using h), sub_ne_zero.mpr h'']
  obtain ⟨h, h', h''⟩ := hv
  left
  apply simple (v := v) (P := baseP K a b * sel e (X - C w))
    (by simp only [twistP, sel, ite_true]; ring1)
  · cases e <;> simp [sel, base_ne a b h h', sub_ne_zero.mpr hvw]
  · cases e <;> simp [twistP, sel, base_ne a b (sub_ne_zero.mpr (Ne.symm h'))
      (show 1 - v ≠ 1 by simpa using h), sub_ne_zero.mpr h'', sub_ne_zero.mpr hs]

omit hq

private theorem sel_mul (a : Bool) (x y : ℝ) :
    sel a (x * y) = sel a x * sel a y := by cases a <;> simp [sel]

private theorem sel_xor (a b : Bool) (x : ℝ) (h : x * x = 1) :
    sel a x * sel b x = sel (xor a b) x := by cases a <;> cases b <;> simp [sel, h]

private theorem sel_abs (a : Bool) (x : K) : |sel a (χ x)| ≤ 1 := by
  cases a
  · simp [sel]
  exact abs_quadraticChar_le_one _

private def kbit (r a l c : Bool) := xor (xor a c) (!r && l)
private def lbit (r l f : Bool) := xor f (r && l)

private theorem first_step (a l b c f r : Bool) (t u y z : K)
    (hu : u ≠ 0) (hz : z ≠ 0) (ho : 1 - z ≠ 0)
    (hy : y = u * z) (ht : 1 - y = t * (if r then 1 - z else z)) :
    sel a (χ y) * sel l (χ (1 - y)) * kernel b u * (sel c (χ z) * sel f (χ (1 - z))) =
      sel l (χ t) * sel (xor a b) (χ u) * χ (1 - u) * sel (kbit r a l c) (χ z) *
      sel (lbit r l f) (χ (1 - z)) * cubic u := by
  have hk : kernel b u = χ (1 - u) * sel b (χ u) * cubic u := by
    cases b
    · simp only [kernel, sel, Bool.false_eq_true, ite_false, map_mul, Int.cast_mul]
      rw [mul_right_comm (χ u), quadraticChar_mul_self_unit _ hu, one_mul, mul_one]
    · simp [kernel, sel, map_mul, mul_comm]
  have hx : sel l (χ (if r then 1 - z else z)) =
      sel (!r && l) (χ z) * sel (r && l) (χ (1 - z)) := by
    cases r <;> simp [sel]
  rw [hk, ht, hy, map_mul, Int.cast_mul, map_mul, Int.cast_mul, sel_mul, sel_mul, hx,
    kbit, lbit, ← sel_xor _ _ _ (quadraticChar_mul_self_unit _ hu),
    ← sel_xor _ _ _ (quadraticChar_mul_self_unit _ hz),
    ← sel_xor _ _ _ (quadraticChar_mul_self_unit _ hz),
    ← sel_xor _ _ _ (quadraticChar_mul_self_unit _ ho)]
  ring1

private theorem second_step (k l : Bool) (z D s E : K) (hD : D ≠ 0)
    (hs : z * D = s) (he : (1 - z) * D = E) :
    sel k (χ z) * sel l (χ (1 - z)) =
      sel k (χ s) * sel (xor k l) (χ D) * sel l (χ E) := by
  rw [← hs, ← he, map_mul, Int.cast_mul, map_mul, Int.cast_mul, sel_mul, sel_mul,
    ← sel_xor _ _ _ (quadraticChar_mul_self_unit _ hD)]
  have sqs (i : Bool) : sel i (χ D) ^ 2 = 1 := by
    cases i
    · simp [sel]
    exact (sq _).trans (quadraticChar_mul_self_unit _ hD)
  linear_combination -sel k (χ z) * sel l (χ (1 - z)) *
    (sel l (χ D) ^ 2 * sqs k + sqs l)

private def rootV (t : K) (r : Bool) := if r then t else -t
private def rootW (t : K) (r : Bool) := if r then 1 else 1 - t
private def scaleS (t : K) (r : Bool) := if r then 1 - t else 1

private theorem eval_sel (a : Bool) (P : K[X]) (x : K) :
    χ ((sel a P).eval x) = sel a (χ (P.eval x)) := by
  cases a <;> simp [sel]

include hq

private theorem last_step (a k l r : Bool) (t u : K) (hu : u ≠ 0) :
    sel a (χ u) * χ (1 - u) * sel (xor k l) (χ (u - rootV t r)) *
      sel l (χ (u - rootW t r)) =
    χ ((twistP a (!(r && l)) (xor k l) (!r && l) (rootV t r) (rootW t r)).eval u) := by
  by_cases h : 1 - u = 0
  · simp [twistP, baseP, h]
  have he : χ (u - 1) = χ (1 - u) := by
    rw [show u - 1 = -1 * (1 - u) by ring1, map_mul,
      Basic.quadraticChar_neg_one_of_card_mod_four hq, one_mul]
  have hsq : χ ((u * (1 - u)) ^ 2) = 1 := by
    rw [sq, map_mul, Int.cast_mul, quadraticChar_mul_self_unit _ (mul_ne_zero hu h)]
  have eb : χ ((baseP K a (!(r && l))).eval u) =
      sel a (χ u) * sel (!(r && l)) (χ (1 - u)) := by
    unfold baseP
    simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one]
    rw [map_mul, Int.cast_mul, hsq, mul_one, map_mul, Int.cast_mul, eval_sel, eval_sel,
      eval_X, eval_sub, eval_one, eval_X]
  rw [twistP, eval_mul, eval_mul, map_mul, Int.cast_mul, map_mul, Int.cast_mul,
    eb, eval_sel, eval_sel, eval_sub, eval_X, eval_C, eval_sub, eval_X, eval_C]
  cases r <;> cases l <;> simp only [sel, rootW, he, Bool.false_eq_true,
    ite_false, ite_true, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, mul_one]
  linear_combination (if a then χ u else 1) *
    (if xor k true then χ (u - rootV t true) else 1) * quadraticChar_mul_self_unit _ h

omit hq

private def valM (a l b c f : Bool) (y z : K) :=
  sel a (χ y) * sel l (χ (1 - y)) * kernel b (y / z) *
    (sel c (χ z) * sel f (χ (1 - z)))

private def mid (a l b c f : Bool) :=
  maskMat K a l * mellinOp K hq (axis b).1 (axis b).2 * maskMat K c f

def maskedMobiusBlock (π : Equiv.Perm (Fin 3)) (a₀ a₁ b c₀ c₁ : Bool)
    (σ : Equiv.Perm (Fin 3)) :=
  permTorusMat K π * maskMat K a₀ a₁ * mellinOp K hq (axis b).1 (axis b).2 *
    maskMat K c₀ c₁ * permTorusMat K σ

local notation "R" => permTorusMat K permRr

private def canonical (a l b c f r : Bool) :=
  R * (mid hq a l b c f * (if r then R else 1))

include hq

private theorem val_bound (a l b c f : Bool) (y z : K) :
    |valM a l b c f y z| ≤ 2 * Real.sqrt q := by
  have aux (j k : Bool) (x : K) : |sel j (χ x) * sel k (χ (1 - x))| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sel_abs j x)).trans (sel_abs k _)
  rw [valM, abs_mul, abs_mul]
  exact (mul_le_of_le_one_right (by positivity) (aux c f z)).trans
    ((mul_le_of_le_one_left (abs_nonneg _) (aux a l y)).trans (abs_kernel hq b _))

private theorem canonical_entry (a l b c f r : Bool) (t x : Kˣ) :
    canonical hq a l b c f r (t * x) x =
      q⁻¹ * valM a l b c f (1 - (t : K) * x) (if r then 1 - (x : K) else x) := by
  have inner (y : Kˣ) : (mid hq a l b c f * (if r then R else 1)) y x =
      q⁻¹ * valM a l b c f (y : K) (if r then 1 - (x : K) else x) := by
    have aux (z : Kˣ) : mid hq a l b c f y z = q⁻¹ * valM a l b c f (y : K) z := by
      rw [mid, maskMat, maskMat, Matrix.mul_diagonal, Matrix.diagonal_mul,
        show mellinOp K hq (axis b).1 (axis b).2 y z = _ from axis_entry hq b y z]
      unfold maskVal valM sel
      ring1
    cases r
    · simpa using aux x
    have hr (w : Kˣ) : R w x = if (w : K) = 1 - x then 1 else 0 := by
      rw [← Matrix.transpose_apply (R), permTorusMat_transpose,
        show permRr⁻¹ = permRr by decide, AppendixASheaf.permTorusMat_permRr_apply]
    simp only [ite_true, Matrix.mul_apply, hr, mul_ite, mul_one, mul_zero]
    by_cases hx : 1 - (x : K) = 0
    · simp [hx, Units.ne_zero, valM]
    let z := Units.mk0 _ hx
    rw [Finset.sum_eq_single z (fun w _ hw =>
      ite_eq_right fun h : (w : K) = 1 - x => hw (Units.ext h)) (by simp),
      ite_eq_left (show (z : K) = 1 - x from rfl)]
    exact aux z
  rw [canonical, Matrix.mul_apply]
  simp only [AppendixASheaf.permTorusMat_permRr_apply, ite_mul, one_mul, zero_mul, Units.val_mul]
  by_cases hx : 1 - (t : K) * x = 0
  · simp [hx, Units.ne_zero, valM]
  let z := Units.mk0 _ hx
  rw [Finset.sum_eq_single z (fun w _ hw =>
    ite_eq_right fun h : (w : K) = 1 - (t : K) * x => hw (Units.ext h)) (by simp),
    ite_eq_left (show (z : K) = 1 - (t : K) * x from rfl)]
  exact inner z

omit hq

private def denom (r : Bool) (x : K) := if r then 1 - x else x

private def argM (r : Bool) (t x : K) := (1 - t * x) / denom r x

private def polyM (a l b c f r : Bool) (t : K) :=
  let k := kbit r a l c
  let j := lbit r l f
  twistP (xor a b) (!(r && j)) (xor k j) (!r && j) (rootV t r) (rootW t r)

private def coeffM (a l c r : Bool) (t : K) :=
  sel l (χ t) * sel (kbit r a l c) (χ (scaleS t r))

omit [Fintype K] [DecidableEq K] in
private theorem coord_eq (r : Bool) (t x : K) (hz : denom r x ≠ 0) :
    denom r x * (argM r t x - rootV t r) = scaleS t r := by
  rw [mul_sub, argM, mul_div_cancel₀ _ hz]
  cases r <;> simp [rootV, scaleS, denom] <;> ring1

include hq

private theorem matchM (a l b c f r : Bool) (t x : K) (ht : t ≠ 1)
    (hx : x ≠ 0) (hx' : 1 - x ≠ 0) (hy : 1 - t * x ≠ 0) :
    valM a l b c f (1 - t * x) (denom r x) =
      coeffM a l c r t * (χ ((polyM a l b c f r t).eval (argM r t x)) *
        cubic (argM r t x)) := by
  let u := argM r t x
  let z := denom r x
  let k := kbit r a l c
  let j := lbit r l f
  have hz : z ≠ 0 := by cases r <;> simp [z, denom, hx, hx']
  have ho : 1 - z ≠ 0 := by cases r <;> simp [z, denom, hx, hx']
  have hu : u ≠ 0 := div_ne_zero hy hz
  have hs := coord_eq r t x hz
  have hD : u - rootV t r ≠ 0 := by
    intro e
    have h : scaleS t r ≠ 0 := by cases r <;> simp [scaleS, sub_ne_zero.mpr (Ne.symm ht)]
    exact h (hs.symm.trans ((congrArg (z * ·) e).trans (mul_zero _)))
  have he : (1 - z) * (u - rootV t r) = u - rootW t r := by
    rw [sub_mul, one_mul, show z * (u - rootV t r) = _ from hs]
    cases r <;> simp [rootV, rootW, scaleS]
    ring1
  unfold valM
  erw [first_step a l b c f r t u _ z hu hz ho (div_mul_cancel₀ _ hz).symm
    (by cases r <;> simp [z, denom])]
  unfold coeffM polyM
  dsimp only
  erw [← last_step hq _ k j r t u hu, mul_assoc _ (sel k (χ z)) (sel j (χ (1 - z))),
    second_step k j z _ _ _ hD hs he]
  ring1

private theorem fullM (a l b c f r : Bool) {t : K} (ht : t ≠ 0)
    (hg : t ∉ Row5TwoPermMellinClosurePush.bad K) :
    |∑ x : K, χ ((polyM a l b c f r t).eval x) * cubic x| ≤ 64 * q := by
  simp only [Row5TwoPermMellinClosurePush.bad, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hg
  obtain ⟨⟨h1, hm, _, _, hh, hn⟩, _⟩ := hg
  have hp : 1 - t ≠ t := fun h => hh (eq_inv_of_mul_eq_one_right (by linear_combination -h))
  have hn' : 1 - -t ≠ -t := by
    intro h
    exact hn (neg_eq_iff_eq_neg.mp (eq_inv_of_mul_eq_one_right (by linear_combination -h)))
  have hnt : -t ≠ 1 := fun h => hm (neg_eq_iff_eq_neg.mp h)
  apply twist_bound hq
  · cases r
    · exact ⟨neg_ne_zero.mpr ht, hnt, hn'⟩
    · exact ⟨ht, h1, hp⟩
  · cases r
    · change _ → Regular (1 - t)
      exact fun _ => ⟨sub_ne_zero.mpr (Ne.symm h1), by simpa using ht,
        by rw [sub_sub_cancel]; exact Ne.symm hp⟩
    · simp
  · cases r
    · change -t ≠ 1 - t
      intro e
      exact one_ne_zero (α := K) (by linear_combination -e)
    · exact h1
  · cases r
    · change 1 - -t ≠ 1 - t
      intro e
      exact mul_ne_zero (two_ne_zero_of_card hq) ht (by linear_combination e)
    · change 1 - t ≠ 1
      simpa using ht

private theorem sumM (a l b c f r : Bool) (t : Kˣ)
    (hg : (t : K) ∉ Row5TwoPermMellinClosurePush.bad K) :
    |∑ x : Kˣ, valM a l b c f (1 - (t : K) * x) (denom r (x : K))| ≤ 70 * q := by
  have ht : (t : K) ≠ 1 := by
    intro e
    exact hg (by simp [e, Row5TwoPermMellinClosurePush.bad])
  let s := (Finset.univ : Finset Kˣ).erase 1
  let g (x : Kˣ) := argM r (t : K) x
  let F (x : K) := χ ((polyM a l b c f r (t : K)).eval x) * cubic x
  let m := coeffM a l c r (t : K)
  have hm : |m| ≤ 1 := by
    unfold m coeffM
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sel_abs l _)).trans (sel_abs _ _)
  have hn (x : Kˣ) (hx : x ∈ s) : 1 - (x : K) ≠ 0 :=
    sub_ne_zero.mpr fun e => (Finset.mem_erase.mp hx).1 (Units.ext e.symm)
  have eq (x : Kˣ) (hx : x ∈ s) :
      valM a l b c f (1 - (t : K) * x) (denom r (x : K)) = m * F (g x) := by
    by_cases hy : 1 - (t : K) * x = 0
    · simp [valM, hy, g, argM, F, polyM, twistP, baseP]
    exact matchM hq a l b c f r t x ht x.ne_zero (hn x hx) hy
  have hi : Set.InjOn g s := by
    intro x hx y hy e
    have hd (z : Kˣ) (hz : z ∈ s) : denom r (z : K) ≠ 0 := by
      cases r <;> simp [denom, hn z hz]
    have he := (div_eq_div_iff (hd x hx) (hd y hy)).mp e
    apply Units.ext
    cases r
    · simp only [denom, Bool.false_eq_true, ite_false] at he
      linear_combination -he
    · simp only [denom, ite_true] at he
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr ht)
      linear_combination -he
  have hc : (s.image g)ᶜ.card = 2 := by
    have he := Finset.card_add_card_compl (s.image g)
    rw [Finset.card_image_of_injOn hi, show s.card = Fintype.card K - 1 - 1 by
      simp [s, Fintype.card_units]] at he
    have := Fintype.one_lt_card (α := K)
    omega
  have hF : |∑ x ∈ (s.image g)ᶜ, F x| ≤ 2 * (2 * Real.sqrt q) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (fun x _ => show |F x| ≤ 2 * Real.sqrt q by
        unfold F
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (abs_quadraticChar_le_one _)).trans
          (allC hq x))).trans ?_)
    simp [hc]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ 1), Finset.sum_congr rfl eq,
    ← Finset.mul_sum, ← Finset.sum_image hi,
    eq_sub_of_add_eq (Finset.sum_add_sum_compl (s.image g) F)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  refine (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hm).trans
    ((abs_sub _ _).trans (add_le_add (fullM hq a l b c f r t.ne_zero hg) hF)))
      (val_bound hq a l b c f _ _)).trans ?_
  nlinarith [five_le_card hq, Real.sq_sqrt (by positivity : 0 ≤ q)]

private theorem canonical_energy (a l b c f r : Bool) :
    Bound (72 ^ 2 * q) (canonical hq a l b c f r) := by
  let B := Finset.univ.filter fun t : Kˣ => (t : K) ∈ Row5TwoPermMellinClosurePush.bad K
  have hc : (B.card : ℝ) ≤ 8 := by
    exact_mod_cast (Finset.card_le_card_of_injOn (fun x : Kˣ => (x : K))
      (fun _ h => (Finset.mem_filter.mp h).2) Units.val_injective.injOn).trans (bad_size hq)
  let D := diagSum (canonical hq a l b c f r)
  have he (t : Kˣ) : |D t / 2| =
      q⁻¹ * |∑ x : Kˣ, valM a l b c f (1 - (t : K) * x) (denom r (x : K))| / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    unfold D diagSum
    simp only [canonical_entry, ← Finset.mul_sum, abs_mul,
      abs_of_pos (by positivity : 0 < q⁻¹), denom]
  have hg (t : Kˣ) (ht : t ∉ B) : |D t / 2| ≤ 35 := by
    rw [he, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), inv_mul_le_iff₀ (by positivity)]
    have ht' : (t : K) ∉ Row5TwoPermMellinClosurePush.bad K :=
      fun h => ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    linarith only [sumM hq a l b c f r t ht']
  have ha (t : Kˣ) : |D t / 2| ≤ Real.sqrt q := by
    rw [he, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), inv_mul_le_iff₀ (by positivity)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (fun _ _ => val_bound hq a l b c f _ _)).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_units_real hq]
    nlinarith [Real.sqrt_nonneg q]
  have h := sum_sq_le_of_exceptional hq (D := fun t => D t / 2) B hg ha
  simp only [div_pow, ← Finset.sum_div] at h
  change ∑ t, D t ^ 2 ≤ _
  nlinarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ q by positivity)]

private theorem mid_trans (a l b c f : Bool) :
    (mid hq a l b c f).transpose = mid hq c f b a l := by
  simp only [mid, Matrix.transpose_mul, maskMat, Matrix.diagonal_transpose,
    mellinOp_transpose, Matrix.mul_assoc]

private theorem mid_flip (a l b c f : Bool) :
    J * mid hq a l b c f * J = mid hq (xor a l) l b (xor c f) f := by
  have hm (j k : Bool) : J * maskMat K j k = maskMat K (xor j k) k * J := by
    rw [Row5RuleAndCenterClosing.permTorusMat_mul_maskMat hq, maskPermB_permRj]
  let M := mellinOp K hq (axis b).1 (axis b).2
  have hj : J * M * J = M := by
    unfold M
    rw [mellinOp_eq_convMat_mellinKernel, flipConv, ← mellinOp_eq_convMat_mellinKernel,
      mellinOp_transpose]
  have jj : (J) * J = 1 := permJ_mul_permJ
  have hj' : J * M = M * J := by
    calc J * M = J * M * J * J := by rw [Matrix.mul_assoc, jj, Matrix.mul_one]
      _ = _ := by rw [hj]
  change J * (maskMat K a l * M * maskMat K c f) * J = _
  simp only [mid, ← Matrix.mul_assoc, hm]
  rw [Matrix.mul_assoc _ (J) M, hj', ← Matrix.mul_assoc, Matrix.mul_assoc _ (J)
    (maskMat K c f), hm, ← Matrix.mul_assoc, Matrix.mul_assoc _ (J) (J), jj, Matrix.mul_one]

/-- Transposition exchanges the masks, and conjugation by inversion toggles
their first bits. These symmetries reduce the twelve pairs to two sums. -/
theorem maskedMobius_energy {π σ : Equiv.Perm (Fin 3)}
    (hp : IsDegFreeMobiusPair π σ ∨ IsInverseMovingPair π σ) (a l b c f : Bool) :
    ∑ t, diagSum (maskedMobiusBlock hq π a l b c f σ) t ^ 2 ≤ 72 ^ 2 * q := by
  have singleM (i j k n : Bool) : Bound (72 ^ 2 * q) (R * mid hq i j b k n) := by
    simpa [canonical] using canonical_energy hq i j b k n false
  have e : maskedMobiusBlock hq π a l b c f σ =
      permTorusMat K π * mid hq a l b c f * permTorusMat K σ := by
    simp only [maskedMobiusBlock, mid, Matrix.mul_assoc]
  rw [e]
  rcases hp with hp | ⟨hm, he⟩
  · have A := singleM a l c f
    have B := singleM (xor a l) l (xor c f) f
    have C := (singleM c f a l).transpose
    have D := (singleM (xor c f) f (xor a l) l).transpose
    simp only [Matrix.transpose_mul, mid_trans, permTorusMat_transpose,
      show permRr⁻¹ = permRr by decide] at C D
    have U := B.flip
    have V := D.flip
    rw [← mid_flip] at B D U V
    have jj' : (J) * J = 1 := permJ_mul_permJ
    simp only [Matrix.mul_assoc, jj', Matrix.mul_one] at A B C D U V
    rw [← Matrix.mul_assoc, jj', Matrix.one_mul] at V
    rcases hp with h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h <;>
      simp only [permRx, perm_j, j_perm, Row5PunctureAndRuleCombinatorics.permTorusMat_one,
        Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    · exact A
    · exact U
    · simpa only [Bound, Matrix.mul_assoc] using A.flip
    · exact B
    · exact C
    · simpa only [Bound, Matrix.mul_assoc] using V
    · simpa only [Bound, Matrix.mul_assoc] using C.flip
    · exact D
  have A := canonical_energy hq a l b c f true
  have B := canonical_energy hq (xor a l) l b (xor c f) f true
  simp only [canonical, ite_true] at A B
  rw [← mid_flip] at B
  rw [show σ = π⁻¹ from eq_inv_of_mul_eq_one_right he]
  rcases perm_cases π with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hm.1 rfl).elim
  · exact (hm.2 rfl).elim
  all_goals
    simp only [permRx, mul_inv_rev, show permRr⁻¹ = permRr by decide,
      show permRj⁻¹ = permRj by decide, perm_j, j_perm, Matrix.mul_assoc]
  · exact A
  · simpa only [Bound, Matrix.mul_assoc] using A.flip
  · simpa only [Bound, Matrix.mul_assoc] using B
  · simpa only [Bound, Matrix.mul_assoc] using B.flip

theorem abs_trace_maskedMobius {A : Matrix Kˣ Kˣ ℝ} {i : Bool} {β : ℝ}
    {π σ : Equiv.Perm (Fin 3)} (ha : Cov i false A) (hop : Quartet.matOpNormLe A β)
    (hp : IsDegFreeMobiusPair (absorb i π) σ ∨ IsInverseMovingPair (absorb i π) σ)
    (a l b c f : Bool) :
    |(A * maskedMobiusBlock hq π a l b c f σ).trace| / (Fintype.card Kˣ : ℝ) ≤
      96 * β / Real.sqrt q := by
  obtain ⟨h, u⟩ := straight hq ha hop
  have e : A * maskedMobiusBlock hq π a l b c f σ =
      straighten i A * maskedMobiusBlock hq (absorb i π) a l b c f σ := by
    simp only [maskedMobiusBlock, ← Matrix.mul_assoc]
    rw [absorb_eq i A]
  rw [e, show 96 * β = 4 * β * 24 by ring1]
  apply traceBound hq h u (by norm_num)
  rw [show (3 : ℝ) * 24 = 72 by norm_num]
  exact maskedMobius_energy hq hp a l b c f

end Field

open Row5ArbitraryDegreeMobiusClosurePush

def optMask (a l : Bool) : OpenPath :=
  if a || l then [.det (.mask a l)] else []

def maskedCut (π σ : Option (Equiv.Perm (Fin 3))) (a l b c f : Bool) : OpenPath :=
  flank π ++ optMask a l ++ [letter (axis b)] ++ optMask c f ++ flank σ

def IsMaskedMobiusCutPath := RotClosure fun w =>
  ∃ (p : OpenPath) (i : Bool) (π σ : Option (Equiv.Perm (Fin 3))) (a l b c f : Bool),
    w = p ++ maskedCut π σ a l b c f ∧
    Row5ArbitraryDegreeMobiusClosurePush.Balanced i p ∧
    (IsDegFreeMobiusPair (absorb i (π.getD 1)) (σ.getD 1) ∨
      IsInverseMovingPair (absorb i (π.getD 1)) (σ.getD 1))

theorem openWordCancellationOn_maskedMobiusCut :
    OpenWordCancellationOn IsMaskedMobiusCutPath := by
  apply openWordCancellationOn_rotClosure
  refine ⟨96, 64, by norm_num, by norm_num, ?_⟩
  rintro w ⟨p, i, π, σ, a, l, b, c, f, rfl, hp, hm⟩ K _ _ _ hq _
  have ev (τ : Option (Equiv.Perm (Fin 3))) :
      evalOpenPath K hq (flank τ) = permTorusMat K (τ.getD 1) := by
    cases τ <;> simp [flank, evalOpenPath, evalOpenLetter, evalDetLetter,
      Row5PunctureAndRuleCombinatorics.permTorusMat_one]
  have em (j k : Bool) : evalOpenPath K hq (optMask j k) = maskMat K j k := by
    cases j <;> cases k <;> simp [optMask, evalOpenPath, evalOpenLetter, evalDetLetter,
      Row5RuleAndCenterClosing.maskMat_false_false]
  have e : evalOpenPath K hq (maskedCut π σ a l b c f) =
      maskedMobiusBlock hq (π.getD 1) a l b c f (σ.getD 1) := by
    simp only [maskedCut, evalOpenPath_append, ev, em, letter, evalOpenPath,
      evalOpenLetter, Matrix.mul_one, maskedMobiusBlock]
  rw [openPathNormTrace, abs_div, abs_of_pos card_units_real_pos, evalOpenPath_append, e]
  refine (abs_trace_maskedMobius hq (hp K hq) (matOpNormLe_evalOpenPath_uncond hq p)
    hm a l b c f).trans ?_
  rw [wordComplexity_append]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((openPathNormBound_le p).2.trans (pow_le_pow_right₀ (by norm_num)
      (Nat.le_add_right _ _))) (by norm_num)) (by positivity)

def IsPostWave58KResidualMellinOnlyPath (w : OpenPath) : Prop :=
  IsPostWave58HMobiusResidualPath w ∧ ¬ IsMaskedMobiusCutPath w

abbrev maskedWitnessPath : OpenPath :=
  [.mellin 1 0, .det (.perm permRr), .det (.mask false true), .mellin 1 0,
    .det (.mask false true), .det (.perm permRr)]

theorem maskedWitnessPath_closed : IsMaskedMobiusCutPath maskedWitnessPath := by
  have h : Row5ArbitraryDegreeMobiusClosurePush.Balanced false [.mellin 1 0] := by
    intro K _ _ _ hq
    apply cov_path hq (w := [.mellin 1 0])
    simp [IsOddInvDilationLetter]
  exact RotClosure.self ⟨[.mellin 1 0], false, some permRr, some permRr, false, true,
    false, false, true, rfl, h, .inr ⟨⟨by decide, by decide⟩, by decide⟩⟩

theorem maskedWitnessPath_removed : ¬ IsPostWave58KResidualMellinOnlyPath maskedWitnessPath :=
  fun h => h.2 maskedWitnessPath_closed

theorem nextHarderWitnessPath_postWave58K :
    IsMellinOnlyPath nextHarderWitnessPath ∧ AdmissibleOpenPath nextHarderWitnessPath ∧
      IsPostWave58KResidualMellinOnlyPath nextHarderWitnessPath := by
  obtain ⟨hm, ha, hw⟩ := nextHarderWitnessPath_postWave58H
  refine ⟨hm, ha, hw, ?_⟩
  rintro ⟨x, y, e, p, i, π, σ, a, l, b, c, f, he, _⟩
  have hd : letter (axis b) ∈ nextHarderWitnessPath := by
    rw [e, List.mem_append, or_comm, ← List.mem_append, he]
    simp [maskedCut]
  cases b <;> simp [nextHarderWitnessPath, letter, axis] at hd

theorem cliqueBound_c68634297_of_marginal_and_postWave58KResidual
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostWave58KResidualMellinOnlyPath) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) := by
  apply cliqueBound_c68634297_of_marginal_and_postWave58HResidual hmarg
  refine (openWordCancellationOn_or openWordCancellationOn_maskedMobiusCut
    hres).mono fun w hw => ?_
  by_cases h : IsMaskedMobiusCutPath w
  · exact .inl h
  exact .inr ⟨hw, h⟩

theorem cliqueBound_c68634297_of_marginal_and_postWave58KResidual_decimal
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostWave58KResidualMellinOnlyPath) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (0.35330 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (0.35330 : ℝ) / 3) < 0.68634297 :=
  frozen_decimal_iff.mpr
    (cliqueBound_c68634297_of_marginal_and_postWave58KResidual hmarg hres)

end Paley.Arithmetic.Row5MaskedMobiusBlocksClosurePush
