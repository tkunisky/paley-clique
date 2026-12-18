/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer certificates for positive definite Bernstein matrix polynomials

The checker uses positive pivots and unnormalized midpoint sums. All its arithmetic is
integral. A control family of degree `d` uses indices `0` through `d`, inclusive.
The Chebyshev convention follows the verification certificate on the interval `[-2, 2]`.
-/

public section

namespace Paley.Tree

open Matrix Finset

variable {n : ℕ}

/-- The trailing Schur complement multiplied by the first pivot. -/
@[expose] def intSchur (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  of fun i j => A 0 0 * A i.succ j.succ - A 0 i.succ * A 0 j.succ

/-- Check positivity of every pivot. Symmetry is a separate hypothesis. -/
@[expose] def checkPD : {n : ℕ} → Matrix (Fin n) (Fin n) ℤ → Bool
  | 0, _ => true
  | _ + 1, A => decide (0 < A 0 0) && checkPD (intSchur A)

private theorem intSchur_symm {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ}
    (h : A.IsSymm) : (intSchur A).IsSymm := by
  apply IsSymm.ext
  intro i j
  simp only [intSchur, of_apply, h.apply i.succ j.succ, mul_comm (A 0 j.succ) (A 0 i.succ)]

section Pivot

variable {R : Type*} [CommRing R]

private theorem pivot_identity {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ}
    (h : A.IsSymm) (x : Fin (n + 1) → R) :
    let y := fun i : Fin n => x i.succ
    let b := fun i : Fin n => (A 0 i.succ : R)
    (A 0 0 : R) * (x ⬝ᵥ (A.map (↑) *ᵥ x)) =
      ((A 0 0 : R) * x 0 + b ⬝ᵥ y) ^ 2 + y ⬝ᵥ ((intSchur A).map (↑) *ᵥ y) := by
  intro y b
  let a : R := A 0 0
  let C : Matrix (Fin n) (Fin n) R := of fun i j => A i.succ j.succ
  have hs : (intSchur A).map (↑) = a • C - vecMulVec b b := by
    ext i j
    simp [intSchur, a, C, b, vecMulVec_apply]
  have hx : x ⬝ᵥ (A.map (↑) *ᵥ x) =
      x 0 * (a * x 0 + b ⬝ᵥ y) + y ⬝ᵥ (x 0 • b + C *ᵥ y) := by
    rw [dotProduct, Fin.sum_univ_succ]
    congr 1
    · rw [mulVec, dotProduct, Fin.sum_univ_succ]
      rfl
    · change _ = ∑ i : Fin n, y i * (x 0 • b + C *ᵥ y) i
      refine sum_congr rfl fun i _ => ?_
      rw [mulVec, dotProduct, Fin.sum_univ_succ, map_apply, h.apply 0 i.succ,
        mul_comm _ (x 0)]
      rfl
  rw [hs, hx, sub_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_add, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_comm y b]
  simp only [smul_eq_mul, op_smul_eq_mul, a]
  ring

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- Soundness of the integer pivot check for nonzero vectors over any ordered domain. -/
theorem checkPD_sound {A : Matrix (Fin n) (Fin n) ℤ} (hs : A.IsSymm)
    (hc : checkPD A = true) (x : Fin n → R) (hx : x ≠ 0) :
    0 < x ⬝ᵥ (A.map (↑) *ᵥ x) := by
  induction n with
  | zero => exact (hx (funext fun i => Fin.elim0 i)).elim
  | succ n ih =>
    rw [checkPD, Bool.and_eq_true, decide_eq_true_eq] at hc
    have ha : (0 : R) < A 0 0 := by exact_mod_cast hc.1
    rw [← mul_pos_iff_of_pos_left ha, pivot_identity hs x]
    let y : Fin n → R := fun i => x i.succ
    by_cases hy : y = 0
    · have h0 : x 0 ≠ 0 := by
        intro hz
        apply hx
        exact funext (Fin.cases hz fun i => congrFun hy i)
      simp only [show (fun i : Fin n => x i.succ) = 0 from hy, dotProduct_zero,
        zero_dotProduct, add_zero]
      exact sq_pos_of_ne_zero (mul_ne_zero ha.ne' h0)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (ih (intSchur_symm hs) hc.2 y hy)

/-- Matrix form of the pivot test, in particular for real or rational entries. -/
theorem checkPD_posDef [StarRing R] [TrivialStar R] {A : Matrix (Fin n) (Fin n) ℤ}
    (hs : A.IsSymm) (hc : checkPD A = true) :
    (A.map (Int.cast : ℤ → R)).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr (hs.map _))
  intro x hx
  rw [star_trivial]
  exact checkPD_sound hs hc x hx

end Pivot

/-- Clear a common positive denominator in a rational matrix certificate. -/
theorem checkPD_rat_posDef {A : Matrix (Fin n) (Fin n) ℤ} (hs : A.IsSymm)
    (hc : checkPD A = true) {q : ℚ} (hq : 0 < q) :
    (of fun i j => (A i j : ℚ) / q).PosDef := by
  convert (checkPD_posDef (R := ℚ) hs hc).smul (inv_pos.mpr hq) using 1
  ext i j
  simp [div_eq_inv_mul]

section Bernstein

/-- The degree-`d` Bernstein basis on the unit interval. -/
@[expose] noncomputable def bernsteinBasis (d k : ℕ) (t : ℝ) : ℝ :=
  t ^ k * (1 - t) ^ (d - k) * d.choose k

theorem bernsteinBasis_nonneg (d k : ℕ) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    0 ≤ bernsteinBasis d k t := by
  have : 0 ≤ 1 - t := sub_nonneg.mpr hu
  unfold bernsteinBasis
  positivity

theorem sum_bernsteinBasis (d : ℕ) (t : ℝ) :
    ∑ k ∈ range (d + 1), bernsteinBasis d k t = 1 := by
  unfold bernsteinBasis
  rw [← add_pow, add_sub_cancel, one_pow]

/-- Evaluate a real matrix polynomial in Bernstein form. -/
@[expose] noncomputable def bernsteinEval (d : ℕ) (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ k ∈ range (d + 1), bernsteinBasis d k t • A k

/-- Even at the endpoints at least one control has strictly positive weight. -/
theorem bernsteinEval_posDef {d : ℕ} {A : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ k ≤ d, (A k).PosDef) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    (bernsteinEval d A t).PosDef := by
  obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero
    ((sum_bernsteinBasis d t).trans_ne one_ne_zero)
  have hp := lt_of_le_of_ne (bernsteinBasis_nonneg d i ht hu) (Ne.symm hne)
  unfold bernsteinEval
  rw [← add_sum_erase _ _ hi]
  refine ((h i (Nat.le_of_lt_succ (mem_range.mp hi))).smul hp).add_posSemidef ?_
  apply posSemidef_sum
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp (mem_of_mem_erase hj))
  exact (h j hj').posSemidef.smul (bernsteinBasis_nonneg d j ht hu)

/-- Evaluate integer control matrices over the reals. -/
@[expose] noncomputable def intBernstein (d : ℕ) (A : ℕ → Matrix (Fin n) (Fin n) ℤ)
    (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  bernsteinEval d (fun k => (A k).map (↑)) t

/-- One row of the unnormalized de Casteljau triangle. -/
@[expose] def casteljauRow (A : ℕ → Matrix (Fin n) (Fin n) ℤ) :
    ℕ → ℕ → Matrix (Fin n) (Fin n) ℤ
  | 0, k => A k
  | r + 1, k => casteljauRow A r k + casteljauRow A r (k + 1)

/-- Left boundary of the triangle with all controls scaled by `2^d`. -/
@[expose] def splitLeft (d : ℕ) (A : ℕ → Matrix (Fin n) (Fin n) ℤ)
    (k : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  (2 : ℤ) ^ (d - k) • casteljauRow A k 0

/-- Right boundary in increasing parameter order, at the same scale. -/
@[expose] def splitRight (d : ℕ) (A : ℕ → Matrix (Fin n) (Fin n) ℤ)
    (k : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  (2 : ℤ) ^ k • casteljauRow A (d - k) k

variable (A : ℕ → Matrix (Fin n) (Fin n) ℤ)

private theorem casteljauRow_shift (r k : ℕ) :
    casteljauRow (fun j => A (j + 1)) r k = casteljauRow A r (k + 1) := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih => rw [casteljauRow, casteljauRow, ih, ih]

private theorem intBernstein_apply (d : ℕ) (t : ℝ) (i j : Fin n) :
    intBernstein d A t i j = ∑ k ∈ range (d + 1),
      (d.choose k : ℝ) * (t ^ k * (1 - t) ^ (d - k) * (A k i j : ℝ)) := by
  simp only [intBernstein, bernsteinEval, Matrix.sum_apply, bernsteinBasis,
    Matrix.smul_apply, smul_eq_mul, map_apply]
  exact sum_congr rfl fun k _ => by ring

private theorem intBernstein_succ (d : ℕ) (t : ℝ) (i j : Fin n) :
    intBernstein (d + 1) A t i j =
      (1 - t) * intBernstein d A t i j +
        t * intBernstein d (fun k => A (k + 1)) t i j := by
  simp only [intBernstein_apply]
  rw [sum_choose_succ_mul (fun k l => t ^ k * (1 - t) ^ l * (A k i j : ℝ)) d,
    Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine sum_congr rfl fun k hk => ?_
    have h : d + 1 - k = d - k + 1 := by
      have := mem_range.mp hk
      omega
    rw [h, pow_succ]
    ring
  · exact sum_congr rfl fun k _ => by rw [pow_succ]; ring

private theorem intBernstein_add {d : ℕ} (B C : ℕ → Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ k ≤ d, A k = B k + C k) (t : ℝ) (i j : Fin n) :
    intBernstein d A t i j = intBernstein d B t i j + intBernstein d C t i j := by
  simp only [intBernstein_apply, ← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [h k (Nat.le_of_lt_succ (mem_range.mp hk)), Matrix.add_apply, Int.cast_add]
  ring

/-- The left child parametrizes the first half, including the midpoint. -/
theorem intBernstein_splitLeft (d : ℕ) (t : ℝ) :
    intBernstein d (splitLeft d A) t = (2 : ℝ) ^ d • intBernstein d A (t / 2) := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul]
  induction d generalizing A with
  | zero => simp [intBernstein_apply, splitLeft, casteljauRow]
  | succ d ih =>
    let B := fun k => A (k + 1)
    have h₀ (k : ℕ) (hk : k ≤ d) :
        splitLeft (d + 1) A k = splitLeft d A k + splitLeft d A k := by
      unfold splitLeft
      rw [show d + 1 - k = d - k + 1 by omega, pow_succ', mul_smul, two_smul]
    have h₁ (k : ℕ) (_ : k ≤ d) :
        splitLeft (d + 1) A (k + 1) = splitLeft d A k + splitLeft d B k := by
      unfold splitLeft B
      rw [Nat.add_sub_add_right, casteljauRow, smul_add, casteljauRow_shift]
    rw [intBernstein_succ, intBernstein_succ,
      intBernstein_add _ _ _ h₀, intBernstein_add (fun k => splitLeft (d + 1) A (k + 1)) _ _ h₁,
      ih A, ih B, pow_succ]
    unfold B
    ring

/-- The right child parametrizes the second half in the original orientation. -/
theorem intBernstein_splitRight (d : ℕ) (t : ℝ) :
    intBernstein d (splitRight d A) t =
      (2 : ℝ) ^ d • intBernstein d A ((1 + t) / 2) := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul]
  induction d generalizing A with
  | zero => simp [intBernstein_apply, splitRight, casteljauRow]
  | succ d ih =>
    let B := fun k => A (k + 1)
    have h₀ (k : ℕ) (hk : k ≤ d) :
        splitRight (d + 1) A k = splitRight d A k + splitRight d B k := by
      unfold splitRight B
      rw [show d + 1 - k = d - k + 1 by omega, casteljauRow, smul_add, casteljauRow_shift]
    have h₁ (k : ℕ) (_ : k ≤ d) :
        splitRight (d + 1) A (k + 1) = splitRight d B k + splitRight d B k := by
      unfold splitRight B
      rw [Nat.add_sub_add_right, pow_succ', mul_smul, two_smul, casteljauRow_shift]
    rw [intBernstein_succ, intBernstein_succ,
      intBernstein_add _ _ _ h₀, intBernstein_add (fun k => splitRight (d + 1) A (k + 1)) _ _ h₁,
      ih A, ih B, pow_succ]
    unfold B
    ring

private theorem casteljauRow_symm {d : ℕ} (h : ∀ k ≤ d, (A k).IsSymm)
    (r k : ℕ) (hk : k + r ≤ d) : (casteljauRow A r k).IsSymm := by
  induction r generalizing k with
  | zero => exact h k hk
  | succ r ih =>
    rw [casteljauRow]
    exact (ih k (by omega)).add (ih (k + 1) (by omega))

/-- Test just the controls used in degree `d`. -/
@[expose] def checkControls (d : ℕ) (C : ℕ → Matrix (Fin n) (Fin n) ℤ) : Bool :=
  (List.range (d + 1)).all fun k => checkPD (C k)

/-- Stop at the first successful control test on each branch. -/
@[expose] def verifyBernstein (d : ℕ) :
    ℕ → (ℕ → Matrix (Fin n) (Fin n) ℤ) → Bool
  | 0, C => checkControls d C
  | depth + 1, C => checkControls d C ||
      (verifyBernstein d depth (splitLeft d C) && verifyBernstein d depth (splitRight d C))

private theorem checkControls_sound {d : ℕ} (hs : ∀ k ≤ d, (A k).IsSymm)
    (hc : checkControls d A = true) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    (intBernstein d A t).PosDef := by
  rw [checkControls, List.all_eq_true] at hc
  apply bernsteinEval_posDef _ ht hu
  intro k hk
  exact checkPD_posDef (hs k hk) (hc k (List.mem_range.mpr (Nat.lt_succ_of_le hk)))

private theorem posDef_of_scale {M : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} (hc : 0 < c)
    (h : (c • M).PosDef) : M.PosDef := by
  simpa only [inv_smul_smul₀ hc.ne'] using h.smul (inv_pos.mpr hc)

/-- Use a positive common scale to certify a real matrix with rational entries. -/
theorem checkPD_scaled_posDef {M : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin n) (Fin n) ℤ} (hs : C.IsSymm) (hc : checkPD C = true)
    {q : ℝ} (hq : 0 < q) (he : ∀ i j, q * M i j = (C i j : ℝ)) : M.PosDef := by
  apply posDef_of_scale hq
  have hm : q • M = C.map (↑) := Matrix.ext he
  rw [hm]
  exact checkPD_posDef hs hc

/-- Acceptance proves strict positive definiteness on the whole closed interval. -/
theorem verifyBernstein_sound {d depth : ℕ} (hs : ∀ k ≤ d, (A k).IsSymm)
    (hc : verifyBernstein d depth A = true) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    (intBernstein d A t).PosDef := by
  induction depth generalizing A t with
  | zero => exact checkControls_sound A hs hc ht hu
  | succ depth ih =>
    rw [verifyBernstein, Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with hc | ⟨hl, hr⟩
    · exact checkControls_sound A hs hc ht hu
    apply posDef_of_scale (show (0 : ℝ) < 2 ^ d by positivity)
    by_cases hm : t ≤ 1 / 2
    · have hsl : ∀ k ≤ d, (splitLeft d A k).IsSymm :=
        fun k hk => (casteljauRow_symm A hs k 0 (by omega)).smul _
      have hh := ih _ hsl hl (t := 2 * t) (by linarith) (by linarith)
      rwa [intBernstein_splitLeft, show 2 * t / 2 = t by ring] at hh
    · have hsr : ∀ k ≤ d, (splitRight d A k).IsSymm :=
        fun k hk => (casteljauRow_symm A hs (d - k) k (by omega)).smul _
      have hh := ih _ hsr hr (t := 2 * t - 1) (by linarith) (by linarith)
      rwa [intBernstein_splitRight, show (1 + (2 * t - 1)) / 2 = t by ring] at hh

/-- Quadratic form version for use with real test vectors. -/
theorem verifyBernstein_quad_pos {d depth : ℕ} (hs : ∀ k ≤ d, (A k).IsSymm)
    (hc : verifyBernstein d depth A = true) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (x : Fin n → ℝ) (hx : x ≠ 0) : 0 < x ⬝ᵥ (intBernstein d A t *ᵥ x) := by
  simpa only [star_trivial] using (verifyBernstein_sound A hs hc ht hu).dotProduct_mulVec_pos hx

/-- Extend a vector of controls by zero outside the range read by the verifier. -/
@[expose] def controlFamily {d : ℕ} (V : Fin (d + 1) → Matrix (Fin n) (Fin n) ℤ)
    (k : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  if hk : k < d + 1 then V ⟨k, hk⟩ else 0

/-- A finite vector interface with the degree inferred from the number of controls. -/
theorem verifyBernstein_fin_posDef {d depth : ℕ}
    (V : Fin (d + 1) → Matrix (Fin n) (Fin n) ℤ) (hs : ∀ k, (V k).IsSymm)
    (hc : verifyBernstein d depth (controlFamily V) = true) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    (∑ k : Fin (d + 1), bernsteinBasis d k t • (V k).map (Int.cast : ℤ → ℝ)).PosDef := by
  have hsym (k : ℕ) (hk : k ≤ d) : (controlFamily V k).IsSymm := by
    rw [controlFamily, dite_eq_left (Nat.lt_succ_of_le hk)]
    exact hs _
  have h := verifyBernstein_sound _ hsym hc ht hu
  rw [intBernstein, bernsteinEval, ← Fin.sum_univ_eq_sum_range] at h
  simpa only [controlFamily, dite_eq_left (Fin.isLt _), Fin.eta] using h

-- The second control is negative definite. Both halves pass after one bisection.
private def cubicTest : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ :=
  ![!![8, 1; 1, 7], !![-1, 0; 0, -1], !![3, 1; 1, 3], !![5, -1; -1, 5]]

example : verifyBernstein 3 0 (controlFamily cubicTest) = false ∧
    verifyBernstein 3 1 (controlFamily cubicTest) = true := by
  decide +kernel

example {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    (∑ k : Fin 4, bernsteinBasis 3 k t • (cubicTest k).map (Int.cast : ℤ → ℝ)).PosDef := by
  have hs : ∀ k i j, cubicTest k j i = cubicTest k i j := by
    intro k i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;> rfl
  exact verifyBernstein_fin_posDef (depth := 1) cubicTest (fun k => IsSymm.ext (hs k))
    (by decide) ht hu

end Bernstein

section Chebyshev

open Polynomial

/-- First-kind Chebyshev basis on `[-2,2]`, with the recurrence in the verification certificate. -/
@[expose] noncomputable def chebHalf : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, t => t / 2
  | k + 2, t => t * chebHalf (k + 1) t - chebHalf k t

/-- The recurrence evaluates Mathlib's first-kind polynomial at half the argument. -/
theorem chebHalf_eq_eval (k : ℕ) (t : ℝ) :
    chebHalf k t = (Chebyshev.T ℝ k).eval (t / 2) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [chebHalf]
    | 1 => simp [chebHalf]
    | k + 2 =>
      rw [chebHalf, ih (k + 1) (by omega), ih k (by omega)]
      push_cast
      rw [Chebyshev.T_add_two, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X]
      ring

/-- Matrix expansion in the rescaled Chebyshev basis. -/
@[expose] noncomputable def chebMatrix (d : ℕ) (B : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ k ∈ range (d + 1), chebHalf k t • B k

variable (A : ℕ → Matrix (Fin n) (Fin n) ℤ) (B : ℕ → Matrix (Fin n) (Fin n) ℝ)

/-- It suffices to match a scaled Chebyshev expansion to the integer Bernstein polynomial
at any `d + 1` distinct nodes. The change of variables is `t = 4u - 2`. -/
theorem chebMatrix_eq_intBernstein_of_nodes {d : ℕ} {q : ℝ} {z : Fin (d + 1) → ℝ}
    (hz : Function.Injective z)
    (h : ∀ l, q • chebMatrix d B (4 * z l - 2) = intBernstein d A (z l)) (u : ℝ) :
    q • chebMatrix d B (4 * u - 2) = intBernstein d A u := by
  ext i j
  let P : ℝ[X] := C q * ∑ k ∈ range (d + 1),
    (Chebyshev.T ℝ k).comp (C 2 * X - 1) * C (B k i j)
  let Q : ℝ[X] := ∑ k ∈ range (d + 1),
    X ^ k * (1 - X) ^ (d - k) * C (d.choose k : ℝ) * C (A k i j : ℝ)
  have hp (x : ℝ) : P.eval x = (q • chebMatrix d B (4 * x - 2)) i j := by
    simp only [P, eval_mul, eval_C, eval_finsetSum, eval_comp, eval_sub, eval_X, eval_one,
      chebMatrix, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, chebHalf_eq_eval,
      show (4 * x - 2) / 2 = 2 * x - 1 by ring]
  have hq (x : ℝ) : Q.eval x = intBernstein d A x i j := by
    simp only [Q, eval_finsetSum, eval_mul, eval_pow, eval_X, eval_sub, eval_one, eval_C,
      intBernstein, bernsteinEval, bernsteinBasis, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.map_apply]
  have dp : P.natDegree ≤ d := by
    apply (natDegree_C_mul_le ..).trans
    refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    refine (natDegree_mul_C_le ..).trans (natDegree_comp_le.trans ?_)
    have hd : (C (2 : ℝ) * X - 1).natDegree ≤ 1 :=
      (natDegree_sub_le ..).trans (max_le ((natDegree_C_mul_le ..).trans natDegree_X_le)
        (by simp))
    rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
    exact (Nat.mul_le_mul_left k hd).trans (by simpa using Nat.le_of_lt_succ (mem_range.mp hk))
  have dq : Q.natDegree ≤ d := by
    refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    refine (natDegree_mul_C_le ..).trans ((natDegree_mul_C_le ..).trans ?_)
    have hd : (1 - X : ℝ[X]).natDegree ≤ 1 :=
      (natDegree_sub_le ..).trans (by simp)
    have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
    exact (natDegree_mul_le_of_le (natDegree_pow_le_of_le k natDegree_X_le)
      (natDegree_pow_le_of_le (d - k) hd)).trans (by omega)
  have he := eq_of_natDegree_lt_card_of_eval_eq P Q hz
    (fun l => by rw [hp, h, hq]) (by rw [Fintype.card_fin]; exact Nat.lt_succ_of_le (max_le dp dq))
  rw [← hp, ← hq, he]

/-- Transfer the verified certificate to the original Chebyshev interval. -/
theorem chebMatrix_posDef_of_nodes {d depth : ℕ} {q : ℝ} {z : Fin (d + 1) → ℝ}
    (hs : ∀ k ≤ d, (A k).IsSymm) (hc : verifyBernstein d depth A = true)
    (hq : 0 < q) (hz : Function.Injective z)
    (h : ∀ l, q • chebMatrix d B (4 * z l - 2) = intBernstein d A (z l))
    {t : ℝ} (ht : -2 ≤ t) (hu : t ≤ 2) : (chebMatrix d B t).PosDef := by
  have he := chebMatrix_eq_intBernstein_of_nodes A B hz h ((t + 2) / 4)
  rw [show 4 * ((t + 2) / 4) - 2 = t by ring] at he
  apply posDef_of_scale hq
  rw [he]
  exact verifyBernstein_sound A hs hc (by linarith) (by linarith)

end Chebyshev

end Paley.Tree
