/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Tree.FiveEighthsCert
public import Paley.Tree.InnerBranchCert
public import Mathlib.Analysis.Matrix.Normed

import Paley.Mellin.PureMellinLaw
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive matrix polynomials and the length-three path test

The integer checker uses strict diagonal dominance after a square congruence.
Its subdivision tree may have different depths on different subintervals.
The application uses the rational entries of the verification certificate.
Direct subdivision takes 166 interior and 128 exterior leaves.
Removing two polynomial squares reduces each tree to two leaves.
The kernel verifies the coefficient identities, so the numerical factorization introduces
no approximation in the result.
-/

public section

namespace Paley.Higher

open Matrix Finset MeasureTheory Paley.Tree Paley.Tree.Cholesky

variable {n d : ℕ}

private lemma weighted_bound (A : Matrix (Fin n) (Fin n) ℝ) (ha : A.IsSymm)
    (v : Fin n → ℝ) :
    v ⬝ᵥ A *ᵥ v ≤ ∑ i, (∑ j, |A i j|) * (v i)^2 := by
  have he : (∑ i, ∑ j, |A i j| * (v j)^2) = ∑ i, ∑ j, |A i j| * (v i)^2 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [ha.apply]
  simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 by norm_num)
  rw [two_mul, two_mul]
  conv_rhs => rhs; rw [← he]
  simp only [← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have h := mul_le_mul_of_nonneg_left (sq_nonneg (|v i| - |v j|)) (abs_nonneg (A i j))
  rw [sub_sq, sq_abs, sq_abs] at h
  have h' := le_abs_self (v i * (A i j * v j))
  rw [abs_mul, abs_mul] at h'
  linarith only [h, h']

/-- The absolute row sum includes the diagonal. -/
theorem posDef_of_strictDiagDom {M : Matrix (Fin n) (Fin n) ℝ} (hs : M.IsSymm)
    (h : ∀ i, ∑ j, |M i j| < 2 * M i i) : M.PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hs)
  intro v hv
  rw [star_trivial]
  let D := diagonal fun i => 2 * M i i
  have hd : D.IsSymm := by simp [D, IsSymm]
  have hr (i j) : |(D - M) i j| = |M i j| := by
    by_cases hij : i = j
    · subst j
      simp [D, two_mul]
    · simp [D, diagonal_apply_ne _ hij]
  have hb := weighted_bound _ (hd.sub hs) v
  simp only [hr, sub_mulVec, dotProduct_sub] at hb
  suffices (∑ i, (∑ j, |M i j|) * (v i)^2) < v ⬝ᵥ D *ᵥ v by linarith only [hb, this]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  simp only [D, dotProduct, mulVec_diagonal]
  apply sum_lt_sum
  · intro j _
    exact (mul_le_mul_of_nonneg_right (h j).le (sq_nonneg _)).trans_eq (by ring)
  · exact ⟨i, mem_univ _, (mul_lt_mul_of_pos_right (h i) (sq_pos_of_ne_zero hi)).trans_eq
      (by ring)⟩

/-- Strict dominance of the transformed matrix already forces full rank. -/
theorem posDef_of_congruence_strictDiagDom {M W : Matrix (Fin n) (Fin n) ℝ}
    (hs : M.IsSymm) (h : ∀ i, ∑ j, |(W * M * Wᵀ) i j| < 2 * (W * M * Wᵀ) i i) :
    M.PosDef := by
  have hp := posDef_of_strictDiagDom (M := W * M * Wᵀ)
    (by rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hs.eq, Matrix.mul_assoc]) h
  have hu : IsUnit W := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have hn := hp.det_pos.ne'
    rw [det_mul, det_transpose] at hn
    exact right_ne_zero_of_mul hn
  apply hu.posDef_star_right_conjugate_iff.mp
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hp

private theorem total_real (f : ℕ → ℤ) :
    (total n f : ℝ) = ∑ i : Fin n, (f i.val : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (f i : ℝ))]
  induction n with
  | zero => simp [total]
  | succ n ih =>
    change ((total n f + f n : ℤ) : ℝ) = _
    rw [Int.cast_add, ih, sum_range_succ]

private theorem every_true {p : ℕ → Bool} (h : every n p = true) (i : Fin n) :
    p i.val = true := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    change (every n p && p n) = true at h
    obtain ⟨ha, hb⟩ := Bool.and_eq_true _ _ |>.mp h
    rcases Nat.lt_succ_iff_lt_or_eq.mp i.isLt with hi | hi
    · exact ih ha ⟨i.val, hi⟩
    · rwa [hi]

/-- Multiply by the transpose of the second table. -/
@[expose] def tableProduct (n : ℕ) (A B : Table) : Table :=
  fun i j => total n (fun k => A i k * B j k)

/-- Integer congruence test, with no determinant computation. -/
@[expose] def checkCongruencePD (n : ℕ) (M W : Table) : Bool :=
  let D := tableProduct n (tableProduct n W (flip M)) W
  every n fun i => (every n fun j => decide (M j i = M i j)) &&
    decide (total n (fun j => (D i j).natAbs) < 2 * D i i)

private theorem scale_cancel {M : Matrix (Fin n) (Fin n) ℝ} {q : ℝ} (hq : 0 < q)
    (h : (q • M).PosDef) : M.PosDef := by
  simpa only [inv_smul_smul₀ hq.ne'] using h.smul (inv_pos.mpr hq)

/-- Soundness at an arbitrary common positive denominator. -/
theorem checkCongruencePD_sound {M W : Table} {q : ℤ} (hq : 0 < q)
    (hc : checkCongruencePD n M W = true) : (scaled n M q).PosDef := by
  have hh (i : Fin n) := Bool.and_eq_true _ _ |>.mp (every_true hc i)
  apply scale_cancel (show (0 : ℝ) < q by exact_mod_cast hq)
  have he : (q : ℝ) • scaled n M q = scaled n M 1 := by
    ext i j
    simp [scaled, mul_div_cancel₀ _ (show (q : ℝ) ≠ 0 by exact_mod_cast hq.ne')]
  rw [he]
  apply posDef_of_congruence_strictDiagDom (W := scaled n W 1)
  · exact IsSymm.ext fun i j => by
      simp only [scaled, of_apply, of_decide_eq_true (every_true (hh i).1 j)]
  intro i
  have h := Int.cast_lt (R := ℝ) |>.mpr (of_decide_eq_true (hh i).2)
  simpa only [total_real, Int.natCast_natAbs, Int.cast_abs, Int.cast_mul, Int.cast_ofNat,
    tableProduct, flip, scaled, of_apply, Int.cast_one, div_one, Matrix.mul_apply,
    transpose_apply] using h

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- Bernstein evaluation after the change of variable `t = (1 + s) / 2`. -/
@[expose] noncomputable def bernsteinPoly (d : ℕ) (C : Fin (d + 1) → Square n) (s : ℝ) :=
  ∑ k : Fin (d + 1), bernsteinBasis d k ((1 + s) / 2) • C k

private theorem bernstein_range (d : ℕ) (A : ℕ → Square n) (s : ℝ) :
    bernsteinPoly d (fun k => A k) s = bernsteinEval d A ((1 + s) / 2) := by
  rw [bernsteinPoly, bernsteinEval, ← Fin.sum_univ_eq_sum_range]

/-- Extend the finite control vector by zeros outside its degree. -/
@[expose] noncomputable def extendControls (C : Fin (d + 1) → Square n) (k : ℕ) :=
  if h : k < d + 1 then C ⟨k, h⟩ else 0

private theorem extendControls_eq (C : Fin (d + 1) → Square n) :
    (fun k : Fin (d + 1) => extendControls C k) = C :=
  funext fun k => by simp only [extendControls, dite_eq_left k.isLt, Fin.eta]

theorem bernsteinPoly_posDef_of_controls {C : Fin (d + 1) → Square n}
    (hc : ∀ k, (C k).PosDef) (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (bernsteinPoly d C s).PosDef := by
  rw [← extendControls_eq C, bernstein_range]
  apply bernsteinEval_posDef _ (by linarith [hs.1]) (by linarith [hs.2])
  intro k hk
  simpa only [extendControls, dite_eq_left (Nat.lt_succ_of_le hk)] using
    hc ⟨k, Nat.lt_succ_of_le hk⟩

/-- Unnormalized rows. Entries outside the triangle are never inspected. -/
@[expose] def midpointRow {α : Type*} [Add α] (A : ℕ → α) : ℕ → ℕ → α
  | 0, k => A k
  | r + 1, k => midpointRow A r k + midpointRow A r (k + 1)

/-- The left boundary scaled by a common factor `2^d`. -/
@[expose] noncomputable def leftBoundary (d : ℕ) (A : ℕ → Square n) (k : ℕ) : Square n :=
  (2 : ℝ) ^ (d - k) • midpointRow A k 0

/-- The right boundary in increasing parameter order. -/
@[expose] noncomputable def rightBoundary (d : ℕ) (A : ℕ → Square n) (k : ℕ) : Square n :=
  (2 : ℝ) ^ k • midpointRow A (d - k) k

private lemma mid_shift (A : ℕ → Square n) (r k : ℕ) :
    midpointRow (fun i => A (i + 1)) r k = midpointRow A r (k + 1) := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih => rw [midpointRow, midpointRow, ih, ih]

private lemma bern_step (A : ℕ → Square n) (d : ℕ) (t : ℝ) (i j : Fin n) :
    bernsteinEval (d + 1) A t i j = (1 - t) * bernsteinEval d A t i j +
      t * bernsteinEval d (fun k => A (k + 1)) t i j := by
  have he (m : ℕ) (B : ℕ → Square n) : bernsteinEval m B t i j =
      ∑ k ∈ range (m + 1), (m.choose k : ℝ) * (t ^ k * (1 - t) ^ (m - k) * B k i j) := by
    simp only [bernsteinEval, Matrix.sum_apply, bernsteinBasis, Matrix.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun k _ => by ring
  simp only [he]
  rw [sum_choose_succ_mul (fun k l => t ^ k * (1 - t) ^ l * A k i j) d,
    Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine sum_congr rfl fun k hk => ?_
    have := mem_range.mp hk
    rw [show d + 1 - k = d - k + 1 by omega, pow_succ]
    ring
  · exact sum_congr rfl fun k _ => by rw [pow_succ]; ring

private lemma bern_add (A B C : ℕ → Square n) (h : ∀ k ≤ d, A k = B k + C k)
    (t : ℝ) (i j : Fin n) :
    bernsteinEval d A t i j = bernsteinEval d B t i j + bernsteinEval d C t i j := by
  simp only [bernsteinEval, Matrix.sum_apply, ← sum_add_distrib]
  exact sum_congr rfl fun k hk => by
    rw [h k (Nat.le_of_lt_succ (mem_range.mp hk)), smul_add, Matrix.add_apply]

/-- The left change of variable maps `[-1,0]` onto `[-1,1]`. -/
theorem bernsteinPoly_left (d : ℕ) (A : ℕ → Square n) (s : ℝ) :
    (2 : ℝ)^d • bernsteinPoly d (fun k => A k) s =
      bernsteinPoly d (fun k => leftBoundary d A k) (2 * s + 1) := by
  rw [bernstein_range, bernstein_range]
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul]
  induction d generalizing A with
  | zero => simp [bernsteinEval, bernsteinBasis, leftBoundary, midpointRow]
  | succ d ih =>
    let B := fun k => A (k + 1)
    have h₀ (k : ℕ) (hk : k ≤ d) :
        leftBoundary (d + 1) A k = leftBoundary d A k + leftBoundary d A k := by
      unfold leftBoundary
      rw [show d + 1 - k = d - k + 1 by omega, pow_succ', mul_smul, two_smul]
    have h₁ (k : ℕ) (_ : k ≤ d) :
        leftBoundary (d + 1) A (k + 1) = leftBoundary d A k + leftBoundary d B k := by
      unfold leftBoundary B
      rw [Nat.add_sub_add_right, midpointRow, smul_add, mid_shift]
    rw [bern_step, bern_step _ (d := d), bern_add _ _ _ h₀,
      bern_add (fun k => leftBoundary (d + 1) A (k + 1)) _ _ h₁, ← ih A, ← ih B, pow_succ]
    unfold B
    ring

/-- The right change of variable maps `[0,1]` onto `[-1,1]`. -/
theorem bernsteinPoly_right (d : ℕ) (A : ℕ → Square n) (s : ℝ) :
    (2 : ℝ)^d • bernsteinPoly d (fun k => A k) s =
      bernsteinPoly d (fun k => rightBoundary d A k) (2 * s - 1) := by
  rw [bernstein_range, bernstein_range]
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul]
  induction d generalizing A with
  | zero => simp [bernsteinEval, bernsteinBasis, rightBoundary, midpointRow]
  | succ d ih =>
    let B := fun k => A (k + 1)
    have h₀ (k : ℕ) (_ : k ≤ d) :
        rightBoundary (d + 1) A k =
          rightBoundary d A k + rightBoundary d B k := by
      unfold rightBoundary B
      rw [show d + 1 - k = d - k + 1 by omega, midpointRow, smul_add, mid_shift]
    have h₁ (k : ℕ) (_ : k ≤ d) :
        rightBoundary (d + 1) A (k + 1) =
          rightBoundary d B k + rightBoundary d B k := by
      unfold rightBoundary B
      rw [Nat.add_sub_add_right, pow_succ', mul_smul, two_smul, mid_shift]
    rw [bern_step, bern_step _ (d := d), bern_add _ _ _ h₀,
      bern_add (fun k => rightBoundary (d + 1) A (k + 1)) _ _ h₁, ← ih A, ← ih B, pow_succ]
    unfold B
    ring

/-- Scaled control vector on the left half. -/
@[expose] noncomputable def deCasteljauLeft (C : Fin (d + 1) → Square n)
    (k : Fin (d + 1)) := leftBoundary d (extendControls C) k

/-- Scaled control vector on the right half. -/
@[expose] noncomputable def deCasteljauRight (C : Fin (d + 1) → Square n)
    (k : Fin (d + 1)) := rightBoundary d (extendControls C) k

theorem bernsteinPoly_deCasteljauLeft (C : Fin (d + 1) → Square n) (s : ℝ) :
    (2 : ℝ)^d • bernsteinPoly d C s = bernsteinPoly d (deCasteljauLeft C) (2*s+1) := by
  have h := bernsteinPoly_left d (extendControls C) s
  rw [extendControls_eq] at h
  exact h

theorem bernsteinPoly_deCasteljauRight (C : Fin (d + 1) → Square n) (s : ℝ) :
    (2 : ℝ)^d • bernsteinPoly d C s = bernsteinPoly d (deCasteljauRight C) (2*s-1) := by
  have h := bernsteinPoly_right d (extendControls C) s
  rw [extendControls_eq] at h
  exact h

/-- Each leaf supplies all the congruences for its interval. -/
inductive BernsteinTree (d n : ℕ) where
  | leaf (witnesses : Fin (d + 1) → Table)
  | split (left right : BernsteinTree d n)

/-- Left and right integer controls use the same denominator as the parent. -/
@[expose] def leftTables (d : ℕ) (A : ℕ → Table) (k : ℕ) : Table :=
  fun i j => (2 : ℤ)^(d-k) * midpointRow A k 0 i j

@[expose] def rightTables (d : ℕ) (A : ℕ → Table) (k : ℕ) : Table :=
  fun i j => (2 : ℤ)^k * midpointRow A (d-k) k i j

/-- The checker reads only controls zero through `d`. -/
@[expose] def checkBernsteinTree : BernsteinTree d n → (ℕ → Table) → Bool
  | .leaf W, A => every (d + 1) fun k =>
      if hk : k < d + 1 then checkCongruencePD n (A k) (W ⟨k, hk⟩) else false
  | .split L R, A => checkBernsteinTree L (leftTables d A) &&
      checkBernsteinTree R (rightTables d A)

private lemma scaled_mid (A : ℕ → Table) (q : ℤ) (r k : ℕ) :
    scaled n (midpointRow A r k) q = midpointRow (fun i => scaled n (A i) q) r k := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    rw [midpointRow, midpointRow, ← ih, ← ih]
    ext i j
    simp [scaled, add_div]

theorem checkBernsteinTree_sound (tree : BernsteinTree d n) (A : ℕ → Table)
    {q : ℤ} (hq : 0 < q) (hc : checkBernsteinTree tree A = true)
    (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (bernsteinPoly d (fun k => scaled n (A k) q) s).PosDef := by
  induction tree generalizing A s with
  | leaf W =>
    apply bernsteinPoly_posDef_of_controls _ s hs
    intro k
    rw [checkBernsteinTree] at hc
    apply checkCongruencePD_sound (W := W k) hq
    simpa only [dite_eq_left k.isLt, Fin.eta] using every_true hc k
  | split L R ihl ihr =>
    rw [checkBernsteinTree, Bool.and_eq_true] at hc
    apply scale_cancel (show (0 : ℝ) < 2 ^ d by positivity)
    by_cases h : s ≤ 0
    · rw [bernsteinPoly_left d (fun k => scaled n (A k) q)]
      have he (k : ℕ) : leftBoundary d (fun k => scaled n (A k) q) k =
          scaled n (leftTables d A k) q := by
        rw [leftBoundary, ← scaled_mid]
        ext i j
        simp [leftTables, scaled, mul_div_assoc]
      simp_rw [he]
      exact ihl _ hc.1 _ ⟨by linarith [hs.1], by linarith⟩
    · rw [bernsteinPoly_right d (fun k => scaled n (A k) q)]
      have he (k : ℕ) : rightBoundary d (fun k => scaled n (A k) q) k =
          scaled n (rightTables d A k) q := by
        rw [rightBoundary, ← scaled_mid]
        ext i j
        simp [rightTables, scaled, mul_div_assoc]
      simp_rw [he]
      exact ihr _ hc.2 _ ⟨by linarith, by linarith [hs.2]⟩

/-- Chebyshev coefficients in the variable `s`, with no half weight on the constant. -/
@[expose] noncomputable def chebEval (d : ℕ) (B : Fin (d + 1) → Square n) (s : ℝ) :=
  ∑ k : Fin (d + 1), chebHalf k (2 * s) • B k

section Conversion

open Polynomial

private lemma bernstein_monomial {i : ℕ} (hi : i ≤ d) (t : ℝ) :
    (∑ j ∈ range (d+1), bernsteinBasis d j t * ((j.choose i : ℝ) / d.choose i)) = t^i := by
  have h₀ : (d.choose i : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hi
  rw [show d + 1 = i + (d - i + 1) by omega, sum_range_add]
  rw [sum_eq_zero (s := range i) (fun j hj => by
    simp only [Nat.choose_eq_zero_of_lt (mem_range.mp hj), Nat.cast_zero, zero_div, mul_zero])]
  rw [zero_add]
  conv_rhs => rw [← mul_one (t^i), ← sum_bernsteinBasis (d-i) t, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have h : (d.choose (i+j) : ℝ) * (i+j).choose i =
      (d.choose i : ℝ) * (d-i).choose j := by
    exact_mod_cast (Nat.choose_mul (n := d) (Nat.le_add_right i j)).trans
      (by rw [Nat.add_sub_cancel_left])
  unfold bernsteinBasis
  rw [pow_add, ← Nat.sub_sub, ← mul_div_assoc, mul_assoc _ (d.choose (i+j) : ℝ), h]
  field_simp

/-- Power coefficients of the shifted first-kind polynomial. -/
@[expose] noncomputable def shiftedCheb (k : ℕ) : ℝ[X] :=
  (Chebyshev.T ℝ k).comp (C 2 * X - 1)

/-- The conversion matrix has one column per Chebyshev polynomial. -/
@[expose] noncomputable def chebControl (d j k : ℕ) : ℝ :=
  ∑ i ∈ range (d+1), (shiftedCheb k).coeff i * ((j.choose i : ℝ) / d.choose i)

private lemma chebControl_eval (k : Fin (d + 1)) (s : ℝ) :
    (∑ j : Fin (d+1), bernsteinBasis d j ((1+s)/2) * chebControl d j k) =
      chebHalf k (2*s) := by
  have hl : (C 2 * X - 1 : ℝ[X]).natDegree ≤ 1 :=
    (natDegree_sub_le ..).trans (max_le ((natDegree_C_mul_le ..).trans natDegree_X_le)
      (by simp))
  have hd : (shiftedCheb k).natDegree < d + 1 := by
    refine lt_of_le_of_lt natDegree_comp_le ?_
    rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
    exact lt_of_le_of_lt ((Nat.mul_le_mul_left _ hl).trans (Nat.mul_one _).le) k.isLt
  have he : chebHalf k (2*s) = (shiftedCheb k).eval ((1+s)/2) := by
    rw [chebHalf_eq_eval, shiftedCheb, eval_comp, eval_sub, eval_mul, eval_C, eval_X,
      eval_one, show 2 * ((1 + s) / 2) - 1 = 2 * s / 2 by ring]
  rw [he, eval_eq_sum_range' hd, Fin.sum_univ_eq_sum_range
    (fun j => bernsteinBasis d j ((1+s)/2) * chebControl d j k)]
  simp only [chebControl, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← bernstein_monomial (Nat.le_of_lt_succ (mem_range.mp hi)), Finset.mul_sum]
  exact sum_congr rfl fun j _ => mul_left_comm ..

/-- Exact Bernstein controls of any Chebyshev expansion. -/
@[expose] noncomputable def chebToBernstein (d : ℕ) (B : Fin (d + 1) → Square n)
    (j : Fin (d + 1)) : Square n :=
  ∑ k : Fin (d + 1), chebControl d j k • B k

theorem chebEval_eq_bernsteinPoly_convert (d : ℕ) (B : Fin (d + 1) → Square n) (s : ℝ) :
    chebEval d B s = bernsteinPoly d (chebToBernstein d B) s := by
  simp only [chebEval, bernsteinPoly, chebToBernstein, Finset.smul_sum, smul_smul]
  rw [sum_comm (f := fun j k : Fin (d+1) =>
    (bernsteinBasis d j ((1+s)/2) * chebControl d j k) • B k)]
  simp only [← Finset.sum_smul, chebControl_eval]

end Conversion

@[expose] def nodeT (z : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => 2 * z - 1
  | k + 2 => (4 * z - 2) * nodeT z (k + 1) - nodeT z k

private theorem nodeT_real (z : ℤ) (k : ℕ) :
    (nodeT z k : ℝ) = chebHalf k (4 * z - 2) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [nodeT, chebHalf]
    | 1 => simp [nodeT, chebHalf]; ring
    | k + 2 =>
      rw [nodeT, chebHalf]
      push_cast
      rw [ih (k + 1) (by omega), ih k (by omega)]

private theorem total_range (f : ℕ → ℤ) :
    (total n f : ℝ) = ∑ k ∈ range n, (f k : ℝ) := by
  rw [total_real, ← Fin.sum_univ_eq_sum_range]

/-- Compare at distinct integer values of `(1+s)/2`. These need not lie in the interval. -/
@[expose] def checkConversion (d n : ℕ) (B A : ℕ → Table) : Bool :=
  every (d + 1) fun l => every n fun i => every n fun j =>
    let z : ℤ := l
    decide (total (d + 1) (fun k => nodeT z k * B k i j) =
      total (d + 1) (fun k => z^k * (1-z)^(d-k) * (d.choose k : ℤ) * A k i j))

/-- Exact change of basis for rational matrix coefficients, including degree zero. -/
theorem chebEval_eq_bernsteinPoly (B A : ℕ → Table) (q : ℤ)
    (h : checkConversion d n B A = true) (s : ℝ) :
    chebEval d (fun k => scaled n (B k) q) s =
      bernsteinPoly d (fun k => scaled n (A k) q) s := by
  let U (M : ℕ → Table) (k : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
    of fun i j => M k i j
  let C := fun k => (U B k).map (Int.cast : ℤ → ℝ)
  have he : (1 : ℝ) • chebMatrix d C (4 * ((1 + s) / 2) - 2) =
      intBernstein d (U A) ((1 + s) / 2) := by
    refine chebMatrix_eq_intBernstein_of_nodes _ _ (z := fun l => l.val) ?_ ?_ _
    · intro i j hij
      exact Fin.ext (Nat.cast_injective (R := ℝ) hij)
    intro l
    ext i j
    have hh := congrArg (Int.cast : ℤ → ℝ)
      (of_decide_eq_true (every_true (every_true (every_true h l) i) j))
    simp only [total_range, Int.cast_mul, nodeT_real, Int.cast_pow, Int.cast_sub, Int.cast_one,
      Int.cast_natCast] at hh
    simpa only [one_smul, one_mul, chebMatrix, C, U, Matrix.sum_apply, Matrix.smul_apply, of_apply,
      map_apply, smul_eq_mul, intBernstein, bernsteinEval, bernsteinBasis] using hh
  rw [one_smul, show 4 * ((1 + s) / 2) - 2 = 2 * s by ring] at he
  ext i j
  have hh := congrArg (fun M => M i j / (q : ℝ)) he
  simp only [chebMatrix, C, U, intBernstein, bernsteinEval, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, map_apply, of_apply, Finset.sum_div, ← Fin.sum_univ_eq_sum_range] at hh
  simpa only [chebEval, bernsteinPoly, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    scaled, of_apply, mul_div_assoc] using hh

section Squares

/-- Coefficient of index `k` in a matrix square in the unnormalized Bernstein basis.
An offset of one accounts for the extra factor `t(1-t)`. -/
@[expose] def gramCoeff (n m a : ℕ) (X : ℕ → Table) (k : ℕ) : Table :=
  fun i j => total (m + 1) fun l =>
    if l + a ≤ k ∧ k - (l + a) ≤ m then
      tableProduct n (X l) (X (k - (l + a))) i j
    else 0

private noncomputable def liftTable (n : ℕ) (M : Table) : Square n :=
  of fun i j => M i j

private theorem gramCoeff_real (m a : ℕ) (X : ℕ → Table) (k : ℕ) :
    liftTable n (gramCoeff n m a X k) =
      ∑ l ∈ range (m + 1), ∑ r ∈ range (m + 1),
        if k = l + a + r then liftTable n (X l) * (liftTable n (X r))ᵀ else 0 := by
  ext i j
  simp only [liftTable, of_apply, gramCoeff, total_range, Matrix.sum_apply]
  refine sum_congr rfl fun l _ => ?_
  by_cases h : l + a ≤ k ∧ k - (l + a) ≤ m
  · rw [ite_eq_left h, sum_eq_single_of_mem (k - (l + a)) (mem_range.mpr (by omega)),
      ite_eq_left (by omega)]
    · simp only [tableProduct, total_real, Int.cast_mul, Matrix.mul_apply, transpose_apply,
        of_apply]
    · intro r _ hr
      rw [ite_eq_right (by omega), Matrix.zero_apply]
  · rw [ite_eq_right h, Int.cast_zero, sum_eq_zero]
    intro r hr
    have := mem_range.mp hr
    rw [ite_eq_right (by omega), Matrix.zero_apply]

private noncomputable def wt (d k : ℕ) (t : ℝ) := t^k * (1-t)^(d-k)

private theorem gram_nonneg (m a : ℕ) (hd : d = 2 * (m + a)) (X : ℕ → Table)
    (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    (∑ k ∈ range (d + 1), wt d k t • liftTable n (gramCoeff n m a X k)).PosSemidef := by
  let Y := ∑ l ∈ range (m + 1), wt m l t • liftTable n (X l)
  have hp := (posSemidef_self_mul_conjTranspose Y).smul
    (pow_nonneg (mul_nonneg ht (sub_nonneg.mpr hu)) a)
  rw [conjTranspose_eq_transpose_of_trivial] at hp
  refine Eq.mp (congrArg Matrix.PosSemidef ?_) hp
  simp only [Y, transpose_sum, transpose_smul, Matrix.sum_mul, Matrix.mul_sum,
    gramCoeff_real, Finset.smul_sum]
  rw [sum_comm (s := range (m + 1))]
  rw [sum_comm (s := range (d + 1))]
  refine sum_congr rfl fun l hl => ?_
  rw [sum_comm (s := range (d + 1))]
  refine sum_congr rfl fun r hr => ?_
  have hl' := mem_range.mp hl
  have hr' := mem_range.mp hr
  rw [sum_eq_single_of_mem (l + a + r) (mem_range.mpr (by omega)), ite_eq_left rfl]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
    congr 1
    unfold wt
    rw [show d - (l + a + r) = a + (m-l) + (m-r) by omega, mul_pow]
    simp only [pow_add]
    ring
  · intro k _ hk
    rw [ite_eq_right hk, smul_zero]

/-- Check the exact numerator identity after removing two nonnegative matrix squares. -/
@[expose] def checkSquares (n m : ℕ) (A C X Y : ℕ → Table) (r : ℤ) : Bool :=
  every (2 * (m + 1) + 1) fun k => every n fun i => every n fun j =>
    decide (((2 * (m + 1)).choose k : ℤ) * (A k i j - C k i j) =
      r * (gramCoeff n (m+1) 0 X k i j + gramCoeff n m 1 Y k i j))

/-- A shorter certificate for ill-conditioned polynomials. Check the tree on the
remainder after removing `XXᵀ + t(1-t)YYᵀ`, where the factors can be rounded freely. -/
theorem checkSquares_posDef {m : ℕ} {A C X Y : ℕ → Table} {q r : ℤ} (hq : 0 < q)
    (hr : 0 ≤ r) (h : checkSquares n m A C X Y r = true)
    (tree : BernsteinTree (2 * (m + 1)) n) (hc : checkBernsteinTree tree C = true)
    (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (bernsteinPoly (2 * (m + 1)) (fun k => scaled n (A k) q) s).PosDef := by
  let D := 2 * (m + 1)
  let t := (1 + s) / 2
  have ht : 0 ≤ t := by unfold t; linarith [hs.1]
  have hu : t ≤ 1 := by unfold t; linarith [hs.2]
  have hx := gram_nonneg (n := n) (m + 1) 0 (d := D) rfl X t ht hu
  have hy := gram_nonneg (n := n) m 1 (d := D) rfl Y t ht hu
  have hp := (checkBernsteinTree_sound tree C hq hc s hs).add_posSemidef
    ((hx.add hy).smul (show (0 : ℝ) ≤ (r : ℝ) / q by positivity))
  refine Eq.mp (congrArg Matrix.PosDef ?_) hp
  rw [bernstein_range D (fun k => scaled n (C k) q),
    bernstein_range D (fun k => scaled n (A k) q)]
  simp only [bernsteinEval, ← sum_add_distrib, Finset.smul_sum]
  refine sum_congr rfl fun k hk => ?_
  ext i j
  have he := congrArg (Int.cast : ℤ → ℝ)
    (of_decide_eq_true (every_true (every_true (every_true h ⟨k, mem_range.mp hk⟩) i) j))
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_add, Int.cast_sub] at he
  change (D.choose k : ℝ) * _ = _ at he
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, scaled, of_apply,
    liftTable, bernsteinBasis, wt, t]
  linear_combination -((1+s)/2)^k * (1-(1+s)/2)^(D-k) / (q : ℝ) * he

end Squares

noncomputable section

/-! ## Parameters of the length-three path witness -/

-- The scalar parameters are c, θ, (α, pen, a, β), x and (u, v), in that order.
@[expose] def row13C : ℝ := 6148 / 10000

@[expose] def row13Theta : ℝ := 1686218391423563 / 50000000000000000

@[expose] def row13Alpha : ℝ := 5849752038405817 / 10000000000000000

@[expose] def row13Pen : ℝ := 168573786774603 / 625000000000000000

@[expose] def row13A : ℝ := 8155103185082421 / 10000000000000000

@[expose] def row13Beta : ℝ := 98013178725017 / 1000000000000000

@[expose] def row13X : ℝ := 32695447888596507 / 100000000000000000

@[expose] def row13U : ℝ := 13338762056828257 / 100000000000000000

@[expose] def row13VParam : ℝ := -4124455211577619 / 25000000000000000

/-- Common denominator for the outer matrices and both Bernstein remainders. -/
@[expose] def row13Den : ℤ := 2520000000000000000000000000000000

@[expose] def row13RInt : Table :=
  Degree8.readTable [
    [740910789817218367200000000000000, 355674211488001904400000000000000,
     -218017816768094893200000000000000, -134236007401056548400000000000000],
    [355674211488001904400000000000000, 451455592445383176000000000000000,
     -125536393697834309400000000000000, -103593407320400306400000000000000],
    [-218017816768094893200000000000000, -125536393697834309400000000000000,
     2389550921319110724000000000000000, 1136047702453063092000000000000000],
    [-134236007401056548400000000000000, -103593407320400306400000000000000,
     1136047702453063092000000000000000, 1847714670613304388000000000000000]]

@[expose] def row13R := scaled 4 row13RInt row13Den

/-- Numerators of the block matrix with diagonal blocks A + U/3 and C − 4U/3
and off-diagonal blocks B/2, using the two by two matrices in the witness. -/
@[expose] def row13HInt : Table :=
  Degree8.readTable [
    [1484783566780067198400000000000000, 634326369215576587200000000000000,
     -40790424100574868300000000000000, -36492896076952268520000000000000],
    [634326369215576587200000000000000, 488696247669752246880000000000000,
     -36492896076952268520000000000000, -47790747219402747000000000000000],
    [-40790424100574868300000000000000, -36492896076952268520000000000000,
     -2094228159757511988000000000000000, -825054585834704299200000000000000],
    [-36492896076952268520000000000000, -47790747219402747000000000000000,
     -825054585834704299200000000000000, -458190217688212800000000000000]]

@[expose] def row13H := scaled 4 row13HInt row13Den

/-- Chebyshev numerators of V in order of increasing degree. -/
@[expose] def row13Coeff : ℕ → Table
  | 0 => Degree8.readTable [
      [958131566570828160000000000000000, 666476672257496898000000000000000,
       -189506284361802727200000000000000, -123680046219529222080000000000000],
      [666476672257496898000000000000000, 914029011630939960000000000000000,
       -138458642477223650400000000000000, -107862394450104541800000000000000],
      [-189506284361802727200000000000000, -138458642477223650400000000000000,
       2433479055169894704000000000000000, 1138422862412807328000000000000000],
      [-123680046219529222080000000000000, -107862394450104541800000000000000,
       1138422862412807328000000000000000, 1848494702921868288000000000000000]]
  | 1 => Degree8.readTable [
      [1290033173326765140000000000000000, 891519915413373120000000000000000,
       63116505339411056400000000000000, 35134078551867802080000000000000],
      [891519915413373120000000000000000, -48356189424733438080000000000000,
       138151838455362496800000000000000, 53630874494430093000000000000000],
      [63116505339411056400000000000000, 138151838455362496800000000000000,
       497930902795339020000000000000000, -2149216086071368440000000000000],
      [35134078551867802080000000000000, 53630874494430093000000000000000,
       -2149216086071368440000000000000, -671248324960495632000000000000]]
  | 2 => Degree8.readTable [
      [434468007670107600000000000000000, 621604927879621660800000000000000,
       57023062357305996000000000000000, 21111921831634394040000000000000],
      [621604927879621660800000000000000, 925173303746046516000000000000000,
       -25844501085953031720000000000000, -8537975454661729272000000000000],
      [57023062357305996000000000000000, -25844501085953031720000000000000,
       87882720598914570000000000000000, 4750320213602604900000000000000],
      [21111921831634394040000000000000, -8537975454661729272000000000000,
       4750320213602604900000000000000, 1586516665388955048000000000000]]
  | 3 => Degree8.readTable [
      [17391599595509157900000000000000, -31455004525025281200000000000000,
       46123496348452714800000000000000, 14323708154979370980000000000000],
      [-31455004525025281200000000000000, -69657105241013988600000000000000,
       83332831252948678800000000000000, 26802578629680519960000000000000],
      [46123496348452714800000000000000, 83332831252948678800000000000000,
       6990206207692105440000000000000, -1249479260567261388000000000000],
      [14323708154979370980000000000000, 26802578629680519960000000000000,
       -1249479260567261388000000000000, -415042861079159888400000000000]]
  | 4 => Degree8.readTable [
      [38190998369625249960000000000000, 40297461898700316240000000000000,
       -5666326270305437520000000000000, -3516685749423330120000000000000],
      [40297461898700316240000000000000, 19792029820477418280000000000000,
       -15714402852562830360000000000000, -5019338977962312528000000000000],
      [-5666326270305437520000000000000, -15714402852562830360000000000000,
       9314980479728950320000000000000, 2468417215188492540000000000000],
      [-3516685749423330120000000000000, -5019338977962312528000000000000,
       2468417215188492540000000000000, 782806298141763252000000000000]]
  | 5 => Degree8.readTable [
      [2045910407622660936000000000000, 8435794174458230160000000000000,
       5978863004315906880000000000000, 1368384900671463948000000000000],
      [8435794174458230160000000000000, 25564401227838304440000000000000,
       6006737180561735520000000000000, -63216158010494076000000000000],
      [5978863004315906880000000000000, 6006737180561735520000000000000,
       -2028478576411337148000000000000, -715766242250678724000000000000],
      [1368384900671463948000000000000, -63216158010494076000000000000,
       -715766242250678724000000000000, -224139896428319373600000000000]]
  | 6 => Degree8.readTable [
      [-424404135468441903600000000000, -4251071442294406296000000000000,
       36108524648159548200000000000, 334101333105802836000000000000],
      [-4251071442294406296000000000000, -10570383676389121200000000000000,
       1547246839502353752000000000000, 1491879087140271480000000000000],
      [36108524648159548200000000000, 1547246839502353752000000000000,
       1057085050888947427200000000000, 153681441515391373920000000000],
      [334101333105802836000000000000, 1491879087140271480000000000000,
       153681441515391373920000000000, -15250586617282567320000000000]]
  | 7 => Degree8.readTable [
      [1310088298163857884000000000000, 2498110229977197948000000000000,
       -121563191939547985200000000000, -359122351052673432000000000000],
      [2498110229977197948000000000000, 3603433302234337320000000000000,
       -911133380746619100000000000000, -824625934030188360000000000000],
      [-121563191939547985200000000000, -911133380746619100000000000000,
       2575153255324814892000000000, 102799365815634531120000000000],
      [-359122351052673432000000000000, -824625934030188360000000000000,
       102799365815634531120000000000, 73122444959687398800000000000]]
  | 8 => Degree8.readTable [
      [-757294869950691231600000000000, -650154319515906559200000000000,
       537069821108461704000000000000, 135549040137316444800000000000],
      [-650154319515906559200000000000, -372947494277169075600000000000,
       578814360941132568000000000000, 261761167251986976000000000000],
      [537069821108461704000000000000, 578814360941132568000000000000,
       -54772050409809566400000000000, -79811909236663984800000000000],
      [135549040137316444800000000000, 261761167251986976000000000000,
       -79811909236663984800000000000, -45921539027267857800000000000]]
  | 9 => Degree8.readTable [
      [-148658931139904942400000000000, -215932861282234975200000000000,
       49901251266650926800000000000, -67058906424033119400000000000],
      [-215932861282234975200000000000, -315757822168360026000000000000,
       78522497872248263400000000000, -72825990110670094200000000000],
      [49901251266650926800000000000, 78522497872248263400000000000,
       67962761947076814720000000000, 37597767281695918080000000000],
      [-67058906424033119400000000000, -72825990110670094200000000000,
       37597767281695918080000000000, 15637359551984031960000000000]]
  | 10 => Degree8.readTable [
      [14848562857914828000000000000, 21464978861289113640000000000,
       -5034776589488303280000000000, -5819718147096419496000000000],
      [21464978861289113640000000000, 33453389655251420400000000000,
       -7710943191793168320000000000, -8274356368255008360000000000],
      [-5034776589488303280000000000, -7710943191793168320000000000,
       11326148394304252320000000000, -6166771783917312960000000000],
      [-5819718147096419496000000000, -8274356368255008360000000000,
       -6166771783917312960000000000, -4478699442135413880000000000]]
  | _ => fun _ _ => 0

/-- Chebyshev numerators of the signed test T, at the same common denominator. -/
@[expose] def row13TCoeff : ℕ → Table
  | 0 => Degree8.readTable [
      [4436065916615763108000000000000000, 2122477210016228520000000000000000],
      [2122477210016228520000000000000000, 2704098075269521644000000000000000]]
  | 1 => Degree8.readTable [
      [-678456374881508344800000000000000, -400904704342700636400000000000000],
      [-400904704342700636400000000000000, -309834995876701646400000000000000]]
  | 2 => Degree8.readTable [
      [-614334230055209109600000000000000, -298802715197344041600000000000000],
      [-298802715197344041600000000000000, 14543513160332156280000000000000]]
  | 3 => Degree8.readTable [
      [-71474258907476550720000000000000, -31680448217654864040000000000000],
      [-31680448217654864040000000000000, -2252326915787195268000000000000]]
  | 4 => Degree8.readTable [
      [-31221482996541312720000000000000, -2917128508804564488000000000000],
      [-2917128508804564488000000000000, -610126884930569655600000000000]]
  | 5 => Degree8.readTable [
      [-2680819593951109716000000000000, -539028163176710760000000000000],
      [-539028163176710760000000000000, -163101122185514864400000000000]]
  | 6 => Degree8.readTable [
      [-696806767416706732800000000000, -216771876623157811200000000000],
      [-216771876623157811200000000000, -68912945305531142760000000000]]
  | 7 => Degree8.readTable [
      [-261137962670450745600000000000, -84429304459327709280000000000],
      [-84429304459327709280000000000, -25563243414509655120000000000]]
  | 8 => Degree8.readTable [
      [-180067146761178784800000000000, -46274628670662127680000000000],
      [-46274628670662127680000000000, -11827892392801758000000000000]]
  | _ => fun _ _ => 0

@[expose] def row13V (s : ℝ) : Square 4 :=
  chebEval 10 (fun k => scaled 4 (row13Coeff k) row13Den) s

@[expose] def row13T (s : ℝ) : Square 2 :=
  chebEval 8 (fun k => scaled 2 (row13TCoeff k) row13Den) s

private def rWitness : Table :=
  Degree8.readTable [
    [17959, 0, 0, 0],
    [-14006, 29176, 0, 0],
    [2622, 754, 10140, 0],
    [-101, 1415, -6372, 13541]]

private def meanWitness : Table :=
  Degree8.readTable [
    [10002, 0, 0, 0],
    [-2, 10000, 0, 0],
    [1, 1, 10002, 0],
    [0, 0, 0, 10003]]

private def tControls : ℕ → Table
  | 0 => Degree8.readTable [
      [4542505920995441256144000000000000, 2253702929832777632882400000000000],
      [2253702929832777632882400000000000, 3030226707865313763911160000000000]]
  | 1 => Degree8.readTable [
      [4940493179524638055097400000000000, 2390955130438799136899400000000000],
      [2390955130438799136899400000000000, 2935074148755554682535680000000000]]
  | 2 => Degree8.readTable [
      [5121805698610771280799600000000000, 2481958083469558805722800000000000],
      [2481958083469558805722800000000000, 2845010263266910289652120000000000]]
  | 3 => Degree8.readTable [
      [5204581671868490012812200000000000, 2528622291370218384147480000000000],
      [2528622291370218384147480000000000, 2762932850762512455250560000000000]]
  | 4 => Degree8.readTable [
      [5113046246605488870311520000000000, 2492549906047212917059200000000000],
      [2492549906047212917059200000000000, 2682343518474245075971704000000000]]
  | 5 => Degree8.readTable [
      [5025117230330938603320600000000000, 2403376189028305773921000000000000],
      [2403376189028305773921000000000000, 2613486219567473987979840000000000]]
  | 6 => Degree8.readTable [
      [4666704571658943707403600000000000, 2185706775348070422699600000000000],
      [2185706775348070422699600000000000, 2540648975015329058810520000000000]]
  | 7 => Degree8.readTable [
      [4135518474367638708491400000000000, 1876358649532575678838200000000000],
      [1876358649532575678838200000000000, 2478240206989744574422080000000000]]
  | 8 => Degree8.readTable [
      [3036760738304228344180800000000000, 1387285709776794555063840000000000],
      [1387285709776794555063840000000000, 2405674733549136031536120000000000]]
  | _ => fun _ _ => 0

private def tWitness : ℕ → Table
  | 0 => Degree8.readTable [
      [10000, 0],
      [-7647, 15413]]
  | 1 => Degree8.readTable [
      [10000, 0],
      [-8067, 16670]]
  | 2 => Degree8.readTable [
      [10000, 0],
      [-8558, 17660]]
  | 3 => Degree8.readTable [
      [10000, 0],
      [-8948, 18417]]
  | 4 => Degree8.readTable [
      [10000, 0],
      [-9100, 18668]]
  | 5 => Degree8.readTable [
      [10000, 0],
      [-8861, 18527]]
  | 6 => Degree8.readTable [
      [10000, 0],
      [-8215, 17540]]
  | 7 => Degree8.readTable [
      [10000, 0],
      [-7234, 15944]]
  | 8 => Degree8.readTable [
      [10000, 0],
      [-5981, 13091]]
  | _ => fun _ _ => 0

private def tTree : BernsteinTree 8 2 := .leaf fun k => tWitness k

theorem row13_T_posDef (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) : (row13T s).PosDef := by
  rw [row13T, chebEval_eq_bernsteinPoly row13TCoeff tControls row13Den (by decide +kernel)]
  exact checkBernsteinTree_sound tTree tControls (by decide +kernel) (by decide +kernel) s hs

/-! ## The two outer tests

The top left block is the same Chebyshev expansion in each test.
The other blocks have degree at most two.
For each test, `Controls` is the exact Bernstein conversion, and `Rem` is what remains
after subtracting the polynomial squares in `checkSquares_posDef`.
The two factors use the unnormalized basis with denominator 2000000.
They come from a spectral factor of the polynomial minus two millionths times the identity.
The coefficient multiplier is `row13Den / 2000000²`.
The left and right witnesses are rounded inverse Cholesky factors at scale 10000.
-/

private def surround (X Y : ℕ → Table) (k : ℕ) : Table := fun i j =>
  if i < 4 then
    if j < 4 then row13Coeff k i j else X k i (j - 4)
  else
    if j < 4 then X k j (i - 4) else Y k (i - 4) (j - 4)

private def innerCross : ℕ → Table
  | 0 => Degree8.readTable [
      [388204930845370056035520000000000, -82528297350169565956320000000000],
      [939538407151794376080000000000, -63689226820582108374720000000000],
      [1328257864504322913334320000000000, 698442127468143188961600000000000],
      [627895346887668748936320000000000, 1135974979493059537742400000000000]]
  | 1 => Degree8.readTable [
      [711348422976003808800000000000000, 0],
      [902911184890766352000000000000000, 0],
      [-251072787395668618800000000000000, 0],
      [-207186814640800612800000000000000, 0]]
  | _ => fun _ _ => 0

private def innerBottom : ℕ → Table
  | 0 => Degree8.readTable [
      [1200369337083410314050941242194432, 388148739247955102257440432000000],
      [388148739247955102257440432000000, 1530060774345000175897487232000000]]
  | 1 => Degree8.readTable [
      [-294074361026425890415923264000000, -140281222034069380802160000000000],
      [-140281222034069380802160000000000, 0]]
  | 2 => Degree8.readTable [
      [-75317056668113326814361600000000, 0],
      [0, 0]]
  | _ => fun _ _ => 0

private def innerCheb := surround innerCross innerBottom

private def innerControlsLo : ℕ → Table
  | 0 => Degree8.readTable [
      [118991609471078879875200000000000, 452716418821368819365640000000000,
       -252728607457141816792680000000000, -156020969832264065755296000000000,
       -323143492130633752764480000000000, -82528297350169565956320000000000],
      [452716418821368819365640000000000, 1937245685374296000370800000000000,
       -404557992164486359611720000000000, -199147128026663840582160000000000,
       -901971646483614557623920000000000, -63689226820582108374720000000000],
      [-252728607457141816792680000000000, -404557992164486359611720000000000,
       2028727227055589476511508000000000, 1149683367057885213618960000000000,
       1579330651899991532134320000000000, 698442127468143188961600000000000],
      [-156020969832264065755296000000000, -199147128026663840582160000000000,
       1149683367057885213618960000000000, 1852020046338268623924240000000000,
       835082161528469361736320000000000, 1135974979493059537742400000000000],
      [-323143492130633752764480000000000, -901971646483614557623920000000000,
       1579330651899991532134320000000000, 835082161528469361736320000000000,
       1419126641441722877652502906194432, 528429961282024483059600432000000],
      [-82528297350169565956320000000000, -63689226820582108374720000000000,
       698442127468143188961600000000000, 1135974979493059537742400000000000,
       528429961282024483059600432000000, 1530060774345000175897487232000000]]
  | 1 => Degree8.readTable [
      [-28370221981302502990080000000000, 49828302249852627705960000000000,
       -162091602327685698942120000000000, -130635614280286215373896000000000,
       -180873807535432991004480000000000, -82528297350169565956320000000000],
      [49828302249852627705960000000000, 1236950318018764185893280000000000,
       -151984977184748104115040000000000, -140787827725355562162600000000000,
       -721389409505461287223920000000000, -63689226820582108374720000000000],
      [-162091602327685698942120000000000, -151984977184748104115040000000000,
       2024629052048585971051593600000000, 1133381377810864735414848000000000,
       1529116094420857808374320000000000, 698442127468143188961600000000000],
      [-130635614280286215373896000000000, -140787827725355562162600000000000,
       1133381377810864735414848000000000, 1848000925652210882854056000000000,
       793644798600309239176320000000000, 1135974979493059537742400000000000],
      [-180873807535432991004480000000000, -721389409505461287223920000000000,
       1529116094420857808374320000000000, 793644798600309239176320000000000,
       1420565414570928361020807533394432, 500373716875210606899168432000000],
      [-82528297350169565956320000000000, -63689226820582108374720000000000,
       698442127468143188961600000000000, 1135974979493059537742400000000000,
       500373716875210606899168432000000, 1530060774345000175897487232000000]]
  | 2 => Degree8.readTable [
      [-81798199688969537760000000000000, -322061969155432362641400000000000,
       -152346102464893127344680000000000, -109011973724590440964656000000000,
       -38604122940232229244480000000000, -82528297350169565956320000000000],
      [-322061969155432362641400000000000, 308632047429515709539920000000000,
       -15626254759130183447160000000000, -51824792103016506663040000000000,
       -540807172527308016823920000000000, -63689226820582108374720000000000],
      [-152346102464893127344680000000000, -15626254759130183447160000000000,
       2091356653772140177805362400000000, 1124401085505212258729328000000000,
       1478901536941724084614320000000000, 698442127468143188961600000000000],
      [-109011973724590440964656000000000, -51824792103016506663040000000000,
       1124401085505212258729328000000000, 1841748533054723213683392000000000,
       752207435672149116616320000000000, 1135974979493059537742400000000000],
      [-38604122940232229244480000000000, -540807172527308016823920000000000,
       1478901536941724084614320000000000, 752207435672149116616320000000000,
       1408614488736913697399892320594432, 472317472468396730738736432000000],
      [-82528297350169565956320000000000, -63689226820582108374720000000000,
       698442127468143188961600000000000, 1135974979493059537742400000000000,
       472317472468396730738736432000000, 1530060774345000175897487232000000]]
  | 3 => Degree8.readTable [
      [86662441105411405866240000000000, -334171537174382626745880000000000,
       -228165547031944630312680000000000, -150168501021475586112792000000000,
       103665561654968532515520000000000, -82528297350169565956320000000000],
      [-334171537174382626745880000000000, -145118063001174511368960000000000,
       -70589873699853557342160000000000, -92199830043941296067160000000000,
       -360224935549154746423920000000000, -63689226820582108374720000000000],
      [-228165547031944630312680000000000, -70589873699853557342160000000000,
       2187560527086530591207419200000000, 1146472208169790238944032000000000,
       1428686979462590360854320000000000, 698442127468143188961600000000000],
      [-150168501021475586112792000000000, -92199830043941296067160000000000,
       1146472208169790238944032000000000, 1852740227476656459129048000000000,
       710770072743988994056320000000000, 1135974979493059537742400000000000],
      [103665561654968532515520000000000, -360224935549154746423920000000000,
       1428686979462590360854320000000000, 710770072743988994056320000000000,
       1383273863939678886789757267794432, 444261228061582854578304432000000],
      [-82528297350169565956320000000000, -63689226820582108374720000000000,
       698442127468143188961600000000000, 1135974979493059537742400000000000,
       444261228061582854578304432000000, 1530060774345000175897487232000000]]
  | 4 => Degree8.readTable [
      [329761262354146379544960000000000, -115132381703842022640120000000000,
       -268682172948760309073640000000000, -154494237772475367110592000000000,
       245935246250169294275520000000000, -82528297350169565956320000000000],
      [-115132381703842022640120000000000, -94210929279135598015440000000000,
       -143226241461884891922600000000000, -107104557428070498317040000000000,
       -179642698571001476023920000000000, -63689226820582108374720000000000],
      [-268682172948760309073640000000000, -143226241461884891922600000000000,
       2258159545280760927202000800000000, 1132021745852848580645328000000000,
       1378472421983456637094320000000000, 698442127468143188961600000000000],
      [-154494237772475367110592000000000, -107104557428070498317040000000000,
       1132021745852848580645328000000000, 1845265466321799572663664000000000,
       669332709815828871496320000000000, 1135974979493059537742400000000000],
      [245935246250169294275520000000000, -179642698571001476023920000000000,
       1378472421983456637094320000000000, 669332709815828871496320000000000,
       1344543540179223929190402374994432, 416204983654768978417872432000000],
      [-82528297350169565956320000000000, -63689226820582108374720000000000,
       698442127468143188961600000000000, 1135974979493059537742400000000000,
       416204983654768978417872432000000, 1530060774345000175897487232000000]]
  | 5 => Degree8.readTable [
      [476584288026061949625600000000000, -13671007200275706343320000000000,
       -247893315857576601182760000000000, -150243646807397812039912000000000,
       388204930845370056035520000000000, -82528297350169565956320000000000],
      [-13671007200275706343320000000000, -138751996310656608298400000000000,
       -125087903618667827135040000000000, -102812106328516019302920000000000,
       939538407151794376080000000000, -63689226820582108374720000000000],
      [-247893315857576601182760000000000, -125087903618667827135040000000000,
       2329594752200413646748640000000000, 1138614829674513321297920000000000,
       1328257864504322913334320000000000, 698442127468143188961600000000000],
      [-150243646807397812039912000000000, -102812106328516019302920000000000,
       1138614829674513321297920000000000, 1849947931591957832398600000000000,
       627895346887668748936320000000000, 1135974979493059537742400000000000],
      [388204930845370056035520000000000, 939538407151794376080000000000,
       1328257864504322913334320000000000, 627895346887668748936320000000000,
       1292423517455548824601827642194432, 388148739247955102257440432000000],
      [-82528297350169565956320000000000, -63689226820582108374720000000000,
       698442127468143188961600000000000, 1135974979493059537742400000000000,
       388148739247955102257440432000000, 1530060774345000175897487232000000]]
  | _ => fun _ _ => 0

private def innerControlsHi : ℕ → Table
  | 6 => Degree8.readTable [
      [754020668188798354199040000000000, 222796646159206009798920000000000,
       -270815444549568169424040000000000, -162305579999917891647312000000000,
       530474615440570817795520000000000, -82528297350169565956320000000000],
      [222796646159206009798920000000000, -16503607495345719456240000000000,
       -149535540644007219013080000000000, -125676447328084131112800000000000,
       181521775385305064776080000000000, -63689226820582108374720000000000],
      [-270815444549568169424040000000000, -149535540644007219013080000000000,
       2448889598740376020501999200000000, 1134889050647198834439216000000000,
       1278043307025189189574320000000000, 698442127468143188961600000000000],
      [-162305579999917891647312000000000, -125676447328084131112800000000000,
       1134889050647198834439216000000000, 1845926239943105016279072000000000,
       586457983959508626376320000000000, 1135974979493059537742400000000000],
      [530474615440570817795520000000000, 181521775385305064776080000000000,
       1278043307025189189574320000000000, 586457983959508626376320000000000,
       1226913795768653573024033069394432, 360092494841141226097008432000000],
      [-82528297350169565956320000000000, -63689226820582108374720000000000,
       698442127468143188961600000000000, 1135974979493059537742400000000000,
       360092494841141226097008432000000, 1530060774345000175897487232000000]]
  | 7 => Degree8.readTable [
      [1113787424525689675641600000000000, 572023321238877782068200000000000,
       -285452242210947684691560000000000, -135998840018702128725432000000000,
       672744300035771579555520000000000, -82528297350169565956320000000000],
      [572023321238877782068200000000000, 256210092629777035861440000000000,
       -180626202197939058924720000000000, -105780928736662701149880000000000,
       362104012363458335176080000000000, -63689226820582108374720000000000],
      [-285452242210947684691560000000000, -180626202197939058924720000000000,
       2534304202222280595512260800000000, 1133464912659638150997216000000000,
       1227828749546055465814320000000000, 698442127468143188961600000000000],
      [-135998840018702128725432000000000, -105780928736662701149880000000000,
       1133464912659638150997216000000000, 1847554239774281545739064000000000,
       545020621031348503816320000000000, 1135974979493059537742400000000000],
      [672744300035771579555520000000000, 362104012363458335176080000000000,
       1227828749546055465814320000000000, 545020621031348503816320000000000,
       1148014375118538174457018656594432, 332036250434327349936576432000000],
      [-82528297350169565956320000000000, -63689226820582108374720000000000,
       698442127468143188961600000000000, 1135974979493059537742400000000000,
       332036250434327349936576432000000, 1530060774345000175897487232000000]]
  | 8 => Degree8.readTable [
      [1435809302036741130056320000000000, 895611622305963287095560000000000,
       -216882532454954179156840000000000, -131412700208620299546336000000000,
       815013984630972341315520000000000, -82528297350169565956320000000000],
      [895611622305963287095560000000000, 534814398358975658356720000000000,
       -126189499384580537295880000000000, -105848567406842131145680000000000,
       542686249341611605576080000000000, -63689226820582108374720000000000],
      [-216882532454954179156840000000000, -126189499384580537295880000000000,
       2676752330484817941825677600000000, 1134010290472571652401296000000000,
       1177614192066921742054320000000000, 698442127468143188961600000000000],
      [-131412700208620299546336000000000, -105848567406842131145680000000000,
       1134010290472571652401296000000000, 1846661655881648516640464000000000,
       503583258103188381256320000000000, 1135974979493059537742400000000000],
      [815013984630972341315520000000000, 542686249341611605576080000000000,
       1177614192066921742054320000000000, 503583258103188381256320000000000,
       1055725255505202628900784403794432, 303980006027513473776144432000000],
      [-82528297350169565956320000000000, -63689226820582108374720000000000,
       698442127468143188961600000000000, 1135974979493059537742400000000000,
       303980006027513473776144432000000, 1530060774345000175897487232000000]]
  | 9 => Degree8.readTable [
      [1972950690186694992372480000000000, 1421699439691005487707240000000000,
       -182111177837049751057320000000000, -99926956716818777964936000000000,
       957283669226173103075520000000000, -82528297350169565956320000000000],
      [1421699439691005487707240000000000, 1012695185176700439163680000000000,
       -98679599539555730522400000000000, -80629498539376606690920000000000,
       723268486319764875976080000000000, -63689226820582108374720000000000],
      [-182111177837049751057320000000000, -98679599539555730522400000000000,
       2824250604539626879622006400000000, 1134715687864344870266304000000000,
       1127399634587788018294320000000000, 698442127468143188961600000000000],
      [-99926956716818777964936000000000, -80629498539376606690920000000000,
       1134715687864344870266304000000000, 1847621785319756487862632000000000,
       462145895175028258696320000000000, 1135974979493059537742400000000000],
      [957283669226173103075520000000000, 723268486319764875976080000000000,
       1127399634587788018294320000000000, 462145895175028258696320000000000,
       950046436928646936355330310994432, 275923761620699597615712432000000],
      [-82528297350169565956320000000000, -63689226820582108374720000000000,
       698442127468143188961600000000000, 1135974979493059537742400000000000,
       275923761620699597615712432000000, 1530060774345000175897487232000000]]
  | 10 => Degree8.readTable [
      [2740255834864920703430400000000000, 2194282183684370883231240000000000,
       -22434201954128254749480000000000, -55220989132180204842096000000000,
       1099553353821373864835520000000000, -82528297350169565956320000000000],
      [2194282183684370883231240000000000, 1758923249458609710478800000000000,
       48759599847510720955080000000000, -40201557942745319722560000000000,
       903850723297918146376080000000000, -63689226820582108374720000000000],
      [-22434201954128254749480000000000, 48759599847510720955080000000000,
       3034653563739233856354732000000000, 1141735238146301257413360000000000,
       1077185077108654294534320000000000, 698442127468143188961600000000000],
      [-55220989132180204842096000000000, -40201557942745319722560000000000,
       1141735238146301257413360000000000, 1849576703782356016997760000000000,
       420708532246868136136320000000000, 1135974979493059537742400000000000],
      [1099553353821373864835520000000000, 903850723297918146376080000000000,
       1077185077108654294534320000000000, 420708532246868136136320000000000,
       830977919388871096820656378194432, 247867517213885721455280432000000],
      [-82528297350169565956320000000000, -63689226820582108374720000000000,
       698442127468143188961600000000000, 1135974979493059537742400000000000,
       247867517213885721455280432000000, 1530060774345000175897487232000000]]
  | _ => fun _ _ => 0

private def innerControls (k : ℕ) : Table :=
  if k < 6 then innerControlsLo k else innerControlsHi k

private def innerX : ℕ → Table
  | 0 => Degree8.readTable [
      [-315493, -255316, 36126, 40249, 123840, -76708],
      [-1238284, -1055197, -307107, 52114, 214395, -534042],
      [620176, 358316, -1258277, -115076, -877610, -583509],
      [4158, 218398, -752326, -1275753, -825984, 127289],
      [850432, 587819, -767144, -54659, -708311, -301009],
      [28359, 81757, 243006, -970597, -986498, -668493]]
  | 1 => Degree8.readTable [
      [10638709, 8375103, -3139826, -1777148, -3930919, 2004466],
      [33534518, 27354345, -6624326, -1242159, -3304294, 9971284],
      [-23259434, -16635547, 25254884, 7311082, 36665489, 11967792],
      [-6008004, -9761121, 21234867, 59478393, 22024643, 523036],
      [-25812353, -19100344, 19472496, 3328688, 28590054, 7760220],
      [-1569457, -1504506, -2393840, 42595029, 32441539, 33337001]]
  | 2 => Degree8.readTable [
      [-70218202, -55058860, 20377829, 6929206, 12174641, -16966848],
      [-112176596, -89800818, 42648404, 4651554, 13143961, -24966886],
      [94281698, 75001754, -51267352, -34743088, -100633663, -4747143],
      [46981283, 46013533, -51703254, -285090958, -38801994, -14615361],
      [62977780, 49984870, -39666115, -17179976, -91478840, -16465659],
      [8692819, -3126968, -28688805, -193728326, -95623111, -170761741]]
  | 3 => Degree8.readTable [
      [118271949, 90995478, -56181864, -966490, -9624685, 23365016],
      [114931948, 90283782, -56541821, -2535243, -13558505, 20096904],
      [-80052133, -61538005, 53915987, 24546178, -19909925, -26599833],
      [-59554494, -43165744, 27003302, 289678725, -30054981, 23032244],
      [-6151111, -5991725, 7483593, 16416717, 22921128, 3965867],
      [-10061503, 13274961, 68548863, 188679848, 39852376, 185950812]]
  | 4 => Degree8.readTable [
      [-41388861, -31546422, 24496884, -1734912, 6821882, -5333706],
      [-33604509, -26030123, 19476247, -566465, 6617054, -3945555],
      [13808703, 7644008, -22838272, -1337301, 40343651, 8391428],
      [14372221, 7759511, -4556046, -62471469, 22706565, -6870326],
      [-10719077, -9180964, 1216269, -2838021, 15482760, 275361],
      [2449326, -5019205, -23230483, -39349579, 3411077, -43101403]]
  | 5 => Degree8.readTable [
      [1450141, 1123362, -823261, 101860, -537753, 86262],
      [1154543, 908155, -636536, 57557, -471059, 61895],
      [-227981, 11852, 918803, -113317, -1972588, -129009],
      [-331412, -116295, 148116, 1389727, -905060, 200136],
      [502584, 459637, 893, 36486, -924015, 3395],
      [-60947, 159862, 706043, 850395, -341377, 1030138]]
  | _ => fun _ _ => 0

private def innerY : ℕ → Table
  | 0 => Degree8.readTable [
      [-2532529, -1983810, 736406, 397664, 968575, -449821],
      [-9633061, -7939789, 68122, 373916, 1032446, -3390317],
      [5602616, 3639799, -8632477, -1440875, -8829534, -4156319],
      [763033, 2150505, -6165183, -12993635, -6434570, 391961],
      [7116311, 5090182, -5886097, -657491, -6876659, -2324145],
      [316181, 575953, 1481013, -9585764, -8537105, -7046578]]
  | 1 => Degree8.readTable [
      [32063194, 25170210, -8165721, -4583213, -8944260, 7178973],
      [72786427, 58624494, -22892808, -2841273, -8009997, 18499934],
      [-57936214, -44238793, 42635868, 20425124, 81376264, 16103347],
      [-21931100, -26312449, 41487386, 160957299, 40645100, 5417243],
      [-52363465, -40094451, 35937717, 9518912, 66158048, 14533654],
      [-4576272, -1112588, 5005015, 112144322, 70576274, 93238403]]
  | 2 => Degree8.readTable [
      [-109110950, -84750739, 41775306, 5502118, 11394051, -25171017],
      [-130234511, -103046948, 56657558, 4842123, 15171556, -26071407],
      [104498544, 83575323, -54600694, -37125566, -55773015, 16431568],
      [64761735, 54082986, -44046064, -345296979, -6207979, -22693580],
      [41379355, 34312419, -25436374, -20519420, -72632425, -11171579],
      [11252593, -9841157, -58342601, -229444904, -81285292, -214027532]]
  | 3 => Degree8.readTable [
      [87158041, 66403932, -47380550, 1954915, -8936705, 13911640],
      [75105818, 58227005, -40581025, -115746, -10470695, 10847530],
      [-41719263, -28737663, 42413120, 9260505, -56118707, -19825277],
      [-36478754, -22964036, 12647922, 166250767, -38300674, 15591529],
      [12581300, 10183429, -842309, 8646615, -12193622, 248177],
      [-6140483, 10485119, 50559367, 106374634, 6838291, 110597341]]
  | 4 => Degree8.readTable [
      [-11525822, -8840141, 7031973, -646110, 2994930, -1161440],
      [-9172887, -7120946, 5452780, -301985, 2672294, -846403],
      [2614917, 841094, -7089916, 297628, 13879541, 1842434],
      [3301356, 1480012, -1134562, -13887701, 7005934, -1779948],
      [-3707817, -3289465, 243907, -512108, 6181952, 56768],
      [576882, -1356998, -6111379, -8624149, 2085892, -9939734]]
  | _ => fun _ _ => 0

private def innerRemLo : ℕ → Table
  | 0 => Degree8.readTable [
      [5005314098879875200000000000, -50722151180634360000000000, 61553998183207320000000000,
       154564145934244704000000000, 6865656247235520000000000,
       -306185809565956320000000000],
      [-50722151180634360000000000, 5371183926000370800000000000,
       454680303640388280000000000, -208131383840582160000000000,
       159422465442376080000000000, -212963512108374720000000000],
      [61553998183207320000000000, 454680303640388280000000000, 4889549249476511508000000000,
       -347646464786381040000000000, -179842378467865680000000000,
       84259653188961600000000000],
      [154564145934244704000000000, -208131383840582160000000000,
       -347646464786381040000000000, 4535267368623924240000000000,
       297176909361736320000000000, -412690180462257600000000000],
      [6865656247235520000000000, 159422465442376080000000000, -179842378467865680000000000,
       297176909361736320000000000, 4909803202877652502906194432,
       589916674483059600432000000],
      [-306185809565956320000000000, -212963512108374720000000000,
       84259653188961600000000000, -412690180462257600000000000,
       589916674483059600432000000, 4919265360175897487232000000]]
  | 1 => Degree8.readTable [
      [5142162866497009920000000000, 144617907627705960000000000,
       -44048398698942120000000000, -621653833215373896000000000,
       152102491008995520000000000, 833758744434043680000000000],
      [144617907627705960000000000, 3867646537185893280000000000,
       -1418357774104115040000000000, 678704103437837400000000000,
       -523908109287223920000000000, 460751998891625280000000000],
      [-44048398698942120000000000, -1418357774104115040000000000,
       6718806125971051593600000000, 1359516655735414848000000000,
       1020463372808374320000000000, -279363746811038400000000000],
      [-621653833215373896000000000, 678704103437837400000000000,
       1359516655735414848000000000, 6006061817882854056000000000,
       -711541769760823680000000000, 1290148222537742400000000000],
      [152102491008995520000000000, -523908109287223920000000000,
       1020463372808374320000000000, -711541769760823680000000000,
       5499405117361020807533394432, -1781345842393100831568000000],
      [833758744434043680000000000, 460751998891625280000000000,
       -279363746811038400000000000, 1290148222537742400000000000,
       -1781345842393100831568000000, 6089621526175897487232000000]]
  | 2 => Degree8.readTable [
      [4906302784462240000000000000, 264501619637358600000000000,
       693783620872655320000000000, 316840951559035344000000000,
       44981387770755520000000000, -330668295565956320000000000],
      [264501619637358600000000000, 6022002999709539920000000000,
       1320586055816552840000000000, -1034433906506663040000000000,
       520530561983176080000000000, -396462198108374720000000000],
      [693783620872655320000000000, 1320586055816552840000000000,
       1570221540177805362400000000, -2202773337741270672000000000,
       -1899850497915385680000000000, -732588210811038400000000000],
      [316840951559035344000000000, -1034433906506663040000000000,
       -2202773337741270672000000000, 5796555659213683392000000000,
       -404819426883383680000000000, -264700562462257600000000000],
      [44981387770755520000000000, 520530561983176080000000000,
       -1899850497915385680000000000, -404819426883383680000000000,
       4257016879697399892320594432, 225750310730738736432000000],
      [-330668295565956320000000000, -396462198108374720000000000,
       -732588210811038400000000000, -264700562462257600000000000,
       225750310730738736432000000, 3674936708175897487232000000]]
  | 3 => Degree8.readTable [
      [4787230449655866240000000000, -608278162126745880000000000,
       -733436580880312680000000000, 107907347163887208000000000,
       -48913987217484480000000000, -353188440065956320000000000],
      [-608278162126745880000000000, 4706001853738631040000000000,
       -715856271557342160000000000, 699249950953932840000000000,
       -177078831496423920000000000, 218431261141625280000000000],
      [-733436580880312680000000000, -715856271557342160000000000,
       7413814672091207419200000000, 1126355551988944032000000000,
       1022398506110854320000000000, 890906088188961600000000000],
      [107907347163887208000000000, 699249950953932840000000000,
       1126355551988944032000000000, 3445557491709129048000000000,
       778574269244056320000000000, -578274408712257600000000000],
      [-48913987217484480000000000, -177078831496423920000000000,
       1022398506110854320000000000, 778574269244056320000000000,
       5265960479136789757267794432, 1255399022604578304432000000],
      [-353188440065956320000000000, 218431261141625280000000000,
       890906088188961600000000000, -578274408712257600000000000,
       1255399022604578304432000000, 5822343574675897487232000000]]
  | 4 => Degree8.readTable [
      [5854046764379544960000000000, 586687270977359880000000000, -5683441309073640000000000,
       48850500632889408000000000, -229700372705724480000000000,
       618232855434043680000000000],
      [586687270977359880000000000, 5136421697401984560000000000,
       215012886108077400000000000, -599930184498317040000000000,
       -303380094476023920000000000, -385626487108374720000000000],
      [-5683441309073640000000000, 215012886108077400000000000, 4532776242927202000800000000,
       606006769580645328000000000, -77683341362905680000000000,
       -89884397811038400000000000],
      [48850500632889408000000000, -599930184498317040000000000, 606006769580645328000000000,
       6638677722572663664000000000, 85764692871496320000000000,
       66247771537742400000000000],
      [-229700372705724480000000000, -303380094476023920000000000,
       -77683341362905680000000000, 85764692871496320000000000,
       5078350173929190402374994432, -866219110021582127568000000],
      [618232855434043680000000000, -385626487108374720000000000,
       -89884397811038400000000000, 66247771537742400000000000,
       -866219110021582127568000000, 4116478902175897487232000000]]
  | 5 => Degree8.readTable [
      [4340906314449625600000000000, -340034503206343320000000000,
       -150830526601182760000000000, -499138402812039912000000000,
       26649872556035520000000000, -667533974565956320000000000],
      [-340034503206343320000000000, 4753453515891701600000000000,
       -38819310327135040000000000, 738653813980697080000000000,
       436150966794376080000000000, 550033777891625280000000000],
      [-150830526601182760000000000, -38819310327135040000000000,
       5373812493646748640000000000, -517112394178702080000000000,
       -38682227086665680000000000, -22173659311038400000000000],
      [-499138402812039912000000000, 738653813980697080000000000,
       -517112394178702080000000000, 3304602605332398600000000000,
       -103155401251063680000000000, -357510737962257600000000000],
      [26649872556035520000000000, 436150966794376080000000000, -38682227086665680000000000,
       -103155401251063680000000000, 5104970568824601827642194432,
       610922297602257440432000000],
      [-667533974565956320000000000, 550033777891625280000000000,
       -22173659311038400000000000, -357510737962257600000000000,
       610922297602257440432000000, 5510137692675897487232000000]]
  | _ => fun _ _ => 0

private def innerRemHi : ℕ → Table
  | 6 => Degree8.readTable [
      [4865332000354199040000000000, 88139305009798920000000000, 521622035830575960000000000,
       1192968802108352688000000000, 79263484817795520000000000,
       846965923434043680000000000],
      [88139305009798920000000000, 5839117633280543760000000000, -80183016219013080000000000,
       -1009681069131112800000000000, -451227826935223920000000000,
       -840482278108374720000000000],
      [521622035830575960000000000, -80183016219013080000000000,
       4506172655020501999200000000, -572908092165560784000000000,
       -101212961810425680000000000, -185491577811038400000000000],
      [1192968802108352688000000000, -1009681069131112800000000000,
       -572908092165560784000000000, 5821187015016279072000000000,
       -910517824373623680000000000, 788633632537742400000000000],
      [79263484817795520000000000, -451227826935223920000000000,
       -101212961810425680000000000, -910517824373623680000000000,
       4886668844573024033069394432, -1182485025773902991568000000],
      [846965923434043680000000000, -840482278108374720000000000,
       -185491577811038400000000000, 788633632537742400000000000,
       -1182485025773902991568000000, 5580823851175897487232000000]]
  | 7 => Degree8.readTable [
      [5828076480925641600000000000, -329811097467931800000000000,
       -923364162684691560000000000, -2288574462628725432000000000,
       -107580379920444480000000000, -1173728322815956320000000000],
      [-329811097467931800000000000, 3311339287285861440000000000,
       -26720959308924720000000000, 1647116132048850120000000000,
       178702161335176080000000000, 1940174357641625280000000000],
      [-923364162684691560000000000, -26720959308924720000000000,
       6070076838345512260800000000, 1360516283900997216000000000,
       400330687215814320000000000, 99203284688961600000000000],
      [-2288574462628725432000000000, 1647116132048850120000000000,
       1360516283900997216000000000, 5219393830045739064000000000,
       1575768084253816320000000000, -217752551212257600000000000],
      [-107580379920444480000000000, 178702161335176080000000000,
       400330687215814320000000000, 1575768084253816320000000000,
       5422621194174457018656594432, 1385282193849936576432000000],
      [-1173728322815956320000000000, 1940174357641625280000000000,
       99203284688961600000000000, -217752551212257600000000000,
       1385282193849936576432000000, 4716960111925897487232000000]]
  | 8 => Degree8.readTable [
      [4264341335130056320000000000, 1021776661287095560000000000,
       1924980873820843160000000000, 2853416497700453664000000000,
       571169102341315520000000000, 1097573512434043680000000000],
      [1021776661287095560000000000, 7559111441658356720000000000,
       421618971462704120000000000, -1764182750131145680000000000,
       584927739605576080000000000, -3034856334108374720000000000],
      [1924980873820843160000000000, 421618971462704120000000000,
       3374465539941825677600000000, -1610260216347598704000000000,
       -112599122257945680000000000, 795259551188961600000000000],
      [2853416497700453664000000000, -1764182750131145680000000000,
       -1610260216347598704000000000, 7100143096516640464000000000,
       -476294723618743680000000000, -143468262462257600000000000],
      [571169102341315520000000000, 584927739605576080000000000,
       -112599122257945680000000000, -476294723618743680000000000,
       5098925862628900784403794432, 239515623473776144432000000],
      [1097573512434043680000000000, -3034856334108374720000000000,
       795259551188961600000000000, -143468262462257600000000000,
       239515623473776144432000000, 3231803318175897487232000000]]
  | 9 => Degree8.readTable [
      [5983095574992372480000000000, -659249255512292760000000000,
       -2360933196751057320000000000, -2122568672777964936000000000,
       -685944886896924480000000000, -290582095565956320000000000],
      [-659249255512292760000000000, 3380025695439163680000000000,
       -48062713730522400000000000, 765249292393309080000000000,
       -422986360124023920000000000, 2370083485891625280000000000],
      [-2360933196751057320000000000, -48062713730522400000000000,
       5866179616879622006400000000, 759404007870266304000000000,
       -599839993981705680000000000, -260485166811038400000000000],
      [-2122568672777964936000000000, 765249292393309080000000000,
       759404007870266304000000000, 764390933487862632000000000,
       -1203535282741303680000000000, -8903398462257600000000000],
      [-685944886896924480000000000, -422986360124023920000000000,
       -599839993981705680000000000, -1203535282741303680000000000,
       4452901461936355330310994432, -957386202402384287568000000],
      [-290582095565956320000000000, 2370083485891625280000000000,
       -260485166811038400000000000, -8903398462257600000000000,
       -957386202402384287568000000, 8015034204175897487232000000]]
  | 10 => Degree8.readTable [
      [4900136550703430400000000000, 24345590883231240000000000, 800303091745250520000000000,
       517497199795157904000000000, 245847073864835520000000000,
       -181699699565956320000000000],
      [24345590883231240000000000, 5142615859710478800000000000,
       -214705799279044920000000000, -83989405319722560000000000,
       -65858011853623920000000000, -662089252108374720000000000],
      [800303091745250520000000000, -214705799279044920000000000,
       5151664793856354732000000000, -22547208742586640000000000,
       406734394294534320000000000, -290814626811038400000000000],
      [517497199795157904000000000, -83989405319722560000000000, -22547208742586640000000000,
       6357266856016997760000000000, 535512458136136320000000000,
       -32338390462257600000000000],
      [245847073864835520000000000, -65858011853623920000000000, 406734394294534320000000000,
       535512458136136320000000000, 5323335271096820656378194432,
       129108485721455280432000000],
      [-181699699565956320000000000, -662089252108374720000000000,
       -290814626811038400000000000, -32338390462257600000000000,
       129108485721455280432000000, 4139658000175897487232000000]]
  | _ => fun _ _ => 0

private def innerRem (k : ℕ) : Table :=
  if k < 6 then innerRemLo k else innerRemHi k

private def innerLeft : ℕ → Table
  | 0 => Degree8.readTable [
      [10359, 0, 0, 0, 0, 0],
      [101, 10000, 0, 0, 0, 0],
      [-138, -892, 10523, 0, 0, 0],
      [-343, 357, 748, 10925, 0, 0],
      [-2, -369, 372, -676, 10493, 0],
      [627, 526, -216, 1041, -1363, 10609]]
  | 1 => Degree8.readTable [
      [10696, 0, 0, 0, 0, 0],
      [-104, 11210, 0, 0, 0, 0],
      [-27, 1048, 10044, 0, 0, 0],
      [494, -645, -975, 10566, 0, 0],
      [-146, 314, -783, 472, 10608, 0],
      [-596, -168, 153, -853, 1145, 10383]]
  | 2 => Degree8.readTable [
      [10518, 0, 0, 0, 0, 0],
      [-269, 10811, 0, 0, 0, 0],
      [-366, 599, 10619, 0, 0, 0],
      [388, -76, -102, 10007, 0, 0],
      [-165, 205, 31, 716, 10557, 0],
      [-614, -87, 665, -828, 1383, 10537]]
  | 3 => Degree8.readTable [
      [10423, 0, 0, 0, 0, 0],
      [-149, 10449, 0, 0, 0, 0],
      [-348, 156, 10811, 0, 0, 0],
      [146, 150, 469, 10012, 0, 0],
      [-153, 25, 541, 571, 10518, 0],
      [-259, -46, 604, -444, 754, 10467]]
  | 4 => Degree8.readTable [
      [10231, 0, 0, 0, 0, 0],
      [-34, 10173, 0, 0, 0, 0],
      [-146, -7, 10543, 0, 0, 0],
      [-12, 186, 400, 10009, 0, 0],
      [-66, -18, 488, 237, 10337, 0],
      [-37, 31, 271, -99, 145, 10319]]
  | 5 => Degree8.readTable [
      [10069, 0, 0, 0, 0, 0],
      [11, 10033, 0, 0, 0, 0],
      [47, -28, 10225, 0, 0, 0],
      [-64, 149, 114, 10002, 0, 0],
      [26, 5, 278, -47, 10172, 0],
      [34, 69, 10, 153, -180, 10226]]
  | 6 => Degree8.readTable [
      [10008, 0, 0, 0, 0, 0],
      [16, 10000, 0, 0, 0, 0],
      [153, -11, 10042, 0, 0, 0],
      [-71, 100, -86, 10044, 0, 0],
      [84, 33, 116, -167, 10091, 0],
      [32, 76, -118, 277, -257, 10182]]
  | 7 => Degree8.readTable [
      [10046, 0, 0, 0, 0, 0],
      [17, 10047, 0, 0, 0, 0],
      [185, 11, 10002, 0, 0, 0],
      [-58, 56, -157, 10133, 0, 0],
      [106, 49, 20, -161, 10094, 0],
      [16, 56, -146, 278, -201, 10175]]
  | 8 => Degree8.readTable [
      [10087, 0, 0, 0, 0, 0],
      [21, 10086, 0, 0, 0, 0],
      [168, 25, 10001, 0, 0, 0],
      [-30, 16, -145, 10176, 0, 0],
      [101, 53, -33, -109, 10096, 0],
      [7, 20, -127, 204, -118, 10150]]
  | 9 => Degree8.readTable [
      [10094, 0, 0, 0, 0, 0],
      [20, 10090, 0, 0, 0, 0],
      [121, 26, 10001, 0, 0, 0],
      [0, -17, -99, 10147, 0, 0],
      [75, 41, -60, -68, 10072, 0],
      [6, -13, -104, 107, -69, 10110]]
  | 10 => Degree8.readTable [
      [10074, 0, 0, 0, 0, 0],
      [7, 10068, 0, 0, 0, 0],
      [66, 13, 10000, 0, 0, 0],
      [21, -35, -47, 10078, 0, 0],
      [40, 16, -71, -49, 10035, 0],
      [8, -26, -101, 25, -67, 10076]]
  | _ => fun _ _ => 0

private def innerRight : ℕ → Table
  | 0 => Degree8.readTable [
      [10074, 0, 0, 0, 0, 0],
      [7, 10068, 0, 0, 0, 0],
      [66, 13, 10000, 0, 0, 0],
      [21, -35, -47, 10078, 0, 0],
      [40, 16, -71, -49, 10035, 0],
      [8, -26, -101, 25, -67, 10076]]
  | 1 => Degree8.readTable [
      [10055, 0, 0, 0, 0, 0],
      [-5, 10046, 0, 0, 0, 0],
      [10, 0, 10001, 0, 0, 0],
      [41, -53, 5, 10013, 0, 0],
      [6, -10, -81, -31, 10000, 0],
      [8, -39, -99, -55, -65, 10044]]
  | 2 => Degree8.readTable [
      [10100, 0, 0, 0, 0, 0],
      [-30, 10091, 0, 0, 0, 0],
      [-53, -27, 10095, 0, 0, 0],
      [51, -57, 63, 10000, 0, 0],
      [-39, -49, -76, -35, 10044, 0],
      [12, -34, -118, -122, -109, 10109]]
  | 3 => Degree8.readTable [
      [10146, 0, 0, 0, 0, 0],
      [-75, 10140, 0, 0, 0, 0],
      [-105, -71, 10212, 0, 0, 0],
      [42, -40, 101, 10001, 0, 0],
      [-82, -101, -62, -70, 10109, 0],
      [13, 8, -182, -142, -211, 10219]]
  | 4 => Degree8.readTable [
      [10143, 0, 0, 0, 0, 0],
      [-145, 10143, 0, 0, 0, 0],
      [-123, -127, 10295, 0, 0, 0],
      [6, 9, 110, 10001, 0, 0],
      [-111, -163, -39, -106, 10149, 0],
      [-6, 99, -296, -97, -339, 10318]]
  | 5 => Degree8.readTable [
      [10042, 0, 0, 0, 0, 0],
      [-229, 10036, 0, 0, 0, 0],
      [-88, -189, 10284, 0, 0, 0],
      [-66, 105, 133, 10002, 0, 0],
      [-110, -222, 21, -54, 10109, 0],
      [-70, 232, -425, 6, -404, 10292]]
  | 6 => Degree8.readTable [
      [10031, 0, 0, 0, 0, 0],
      [-277, 10004, 0, 0, 0, 0],
      [40, -242, 10348, 0, 0, 0],
      [-154, 250, 229, 10282, 0, 0],
      [-67, -243, 164, 224, 10180, 0],
      [-183, 330, -490, 125, -278, 10212]]
  | 7 => Degree8.readTable [
      [10135, 0, 0, 0, 0, 0],
      [-192, 10161, 0, 0, 0, 0],
      [366, -230, 10468, 0, 0, 0],
      [-108, 378, 331, 11019, 0, 0],
      [59, -130, 389, 876, 10438, 0],
      [-275, 192, -366, 213, 162, 10014]]
  | 8 => Degree8.readTable [
      [10524, 0, 0, 0, 0, 0],
      [141, 10967, 0, 0, 0, 0],
      [1020, -47, 10798, 0, 0, 0],
      [532, 211, 122, 12514, 0, 0],
      [420, 219, 548, 1777, 11133, 0],
      [-131, -523, 36, 240, 821, 10041]]
  | 9 => Degree8.readTable [
      [10568, 0, 0, 0, 0, 0],
      [698, 11968, 0, 0, 0, 0],
      [1549, 443, 10619, 0, 0, 0],
      [1819, -952, -658, 13352, 0, 0],
      [689, 612, 234, 1125, 11222, 0],
      [491, -1973, 521, 382, 823, 10190]]
  | 10 => Degree8.readTable [
      [11390, 0, 0, 0, 0, 0],
      [-55, 11119, 0, 0, 0, 0],
      [-1842, 479, 11263, 0, 0, 0],
      [-1098, 179, 222, 10046, 0, 0],
      [-324, 94, -819, -903, 11013, 0],
      [343, 1644, 754, 91, -367, 12565]]
  | _ => fun _ _ => 0

private def innerTree : BernsteinTree 10 6 :=
  .split (.leaf fun k => innerLeft k) (.leaf fun k => innerRight k)

set_option maxHeartbeats 20000000 in
-- Kernel check of the degree-10 6x6 interior Chebyshev-to-Bernstein conversion.
private theorem innerConversion : checkConversion 10 6 innerCheb innerControls = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
-- Kernel check of the degree-10 6x6 interior polynomial-square decomposition.
private theorem innerSquares :
    checkSquares 6 4 innerControls innerRem innerX innerY 630000000000000000000 = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
-- Kernel check of the two-leaf Bernstein congruence positivity for the interior remainder.
private theorem innerPass : checkBernsteinTree innerTree innerRem = true := by
  decide +kernel

private def outerCross : ℕ → Table
  | 0 => Degree8.readTable [
      [-218017816768094893200000000000000, -134236007401056548400000000000000],
      [-125536393697834309400000000000000, -103593407320400306400000000000000],
      [2389550921319110724000000000000000, 1136047702453063092000000000000000],
      [1136047702453063092000000000000000, 1847714670613304388000000000000000]]
  | 1 => Degree8.readTable [
      [0, 0],
      [0, 0],
      [0, 0],
      [0, 0]]
  | _ => fun _ _ => 0

private def outerBottom : ℕ → Table
  | 0 => Degree8.readTable [
      [2428693078435852620000000000000000, 1137177001495135414800000000000000],
      [1137177001495135414800000000000000, 1848172860830992600800000000000000]]
  | 1 => Degree8.readTable [
      [-493986420774085680000000000000000, 0],
      [0, 0]]
  | 2 => Degree8.readTable [
      [0, 0],
      [0, 0]]
  | _ => fun _ _ => 0

private def outerCheb := surround outerCross outerBottom

private def outerControlsLo : ℕ → Table
  | 0 => Degree8.readTable [
      [118991609471078879875200000000000, 452716418821368819365640000000000,
       -252728607457141816792680000000000, -156020969832264065755296000000000,
       -218017816768094893200000000000000, -134236007401056548400000000000000],
      [452716418821368819365640000000000, 1937245685374296000370800000000000,
       -404557992164486359611720000000000, -199147128026663840582160000000000,
       -125536393697834309400000000000000, -103593407320400306400000000000000],
      [-252728607457141816792680000000000, -404557992164486359611720000000000,
       2028727227055589476511508000000000, 1149683367057885213618960000000000,
       2389550921319110724000000000000000, 1136047702453063092000000000000000],
      [-156020969832264065755296000000000, -199147128026663840582160000000000,
       1149683367057885213618960000000000, 1852020046338268623924240000000000,
       1136047702453063092000000000000000, 1847714670613304388000000000000000],
      [-218017816768094893200000000000000, -125536393697834309400000000000000,
       2389550921319110724000000000000000, 1136047702453063092000000000000000,
       2922679499209938300000000000000000, 1137177001495135414800000000000000],
      [-134236007401056548400000000000000, -103593407320400306400000000000000,
       1136047702453063092000000000000000, 1847714670613304388000000000000000,
       1137177001495135414800000000000000, 1848172860830992600800000000000000]]
  | 1 => Degree8.readTable [
      [-28370221981302502990080000000000, 49828302249852627705960000000000,
       -162091602327685698942120000000000, -130635614280286215373896000000000,
       -218017816768094893200000000000000, -134236007401056548400000000000000],
      [49828302249852627705960000000000, 1236950318018764185893280000000000,
       -151984977184748104115040000000000, -140787827725355562162600000000000,
       -125536393697834309400000000000000, -103593407320400306400000000000000],
      [-162091602327685698942120000000000, -151984977184748104115040000000000,
       2024629052048585971051593600000000, 1133381377810864735414848000000000,
       2389550921319110724000000000000000, 1136047702453063092000000000000000],
      [-130635614280286215373896000000000, -140787827725355562162600000000000,
       1133381377810864735414848000000000, 1848000925652210882854056000000000,
       1136047702453063092000000000000000, 1847714670613304388000000000000000],
      [-218017816768094893200000000000000, -125536393697834309400000000000000,
       2389550921319110724000000000000000, 1136047702453063092000000000000000,
       2823882215055121164000000000000000, 1137177001495135414800000000000000],
      [-134236007401056548400000000000000, -103593407320400306400000000000000,
       1136047702453063092000000000000000, 1847714670613304388000000000000000,
       1137177001495135414800000000000000, 1848172860830992600800000000000000]]
  | 2 => Degree8.readTable [
      [-81798199688969537760000000000000, -322061969155432362641400000000000,
       -152346102464893127344680000000000, -109011973724590440964656000000000,
       -218017816768094893200000000000000, -134236007401056548400000000000000],
      [-322061969155432362641400000000000, 308632047429515709539920000000000,
       -15626254759130183447160000000000, -51824792103016506663040000000000,
       -125536393697834309400000000000000, -103593407320400306400000000000000],
      [-152346102464893127344680000000000, -15626254759130183447160000000000,
       2091356653772140177805362400000000, 1124401085505212258729328000000000,
       2389550921319110724000000000000000, 1136047702453063092000000000000000],
      [-109011973724590440964656000000000, -51824792103016506663040000000000,
       1124401085505212258729328000000000, 1841748533054723213683392000000000,
       1136047702453063092000000000000000, 1847714670613304388000000000000000],
      [-218017816768094893200000000000000, -125536393697834309400000000000000,
       2389550921319110724000000000000000, 1136047702453063092000000000000000,
       2725084930900304028000000000000000, 1137177001495135414800000000000000],
      [-134236007401056548400000000000000, -103593407320400306400000000000000,
       1136047702453063092000000000000000, 1847714670613304388000000000000000,
       1137177001495135414800000000000000, 1848172860830992600800000000000000]]
  | 3 => Degree8.readTable [
      [86662441105411405866240000000000, -334171537174382626745880000000000,
       -228165547031944630312680000000000, -150168501021475586112792000000000,
       -218017816768094893200000000000000, -134236007401056548400000000000000],
      [-334171537174382626745880000000000, -145118063001174511368960000000000,
       -70589873699853557342160000000000, -92199830043941296067160000000000,
       -125536393697834309400000000000000, -103593407320400306400000000000000],
      [-228165547031944630312680000000000, -70589873699853557342160000000000,
       2187560527086530591207419200000000, 1146472208169790238944032000000000,
       2389550921319110724000000000000000, 1136047702453063092000000000000000],
      [-150168501021475586112792000000000, -92199830043941296067160000000000,
       1146472208169790238944032000000000, 1852740227476656459129048000000000,
       1136047702453063092000000000000000, 1847714670613304388000000000000000],
      [-218017816768094893200000000000000, -125536393697834309400000000000000,
       2389550921319110724000000000000000, 1136047702453063092000000000000000,
       2626287646745486892000000000000000, 1137177001495135414800000000000000],
      [-134236007401056548400000000000000, -103593407320400306400000000000000,
       1136047702453063092000000000000000, 1847714670613304388000000000000000,
       1137177001495135414800000000000000, 1848172860830992600800000000000000]]
  | 4 => Degree8.readTable [
      [329761262354146379544960000000000, -115132381703842022640120000000000,
       -268682172948760309073640000000000, -154494237772475367110592000000000,
       -218017816768094893200000000000000, -134236007401056548400000000000000],
      [-115132381703842022640120000000000, -94210929279135598015440000000000,
       -143226241461884891922600000000000, -107104557428070498317040000000000,
       -125536393697834309400000000000000, -103593407320400306400000000000000],
      [-268682172948760309073640000000000, -143226241461884891922600000000000,
       2258159545280760927202000800000000, 1132021745852848580645328000000000,
       2389550921319110724000000000000000, 1136047702453063092000000000000000],
      [-154494237772475367110592000000000, -107104557428070498317040000000000,
       1132021745852848580645328000000000, 1845265466321799572663664000000000,
       1136047702453063092000000000000000, 1847714670613304388000000000000000],
      [-218017816768094893200000000000000, -125536393697834309400000000000000,
       2389550921319110724000000000000000, 1136047702453063092000000000000000,
       2527490362590669756000000000000000, 1137177001495135414800000000000000],
      [-134236007401056548400000000000000, -103593407320400306400000000000000,
       1136047702453063092000000000000000, 1847714670613304388000000000000000,
       1137177001495135414800000000000000, 1848172860830992600800000000000000]]
  | 5 => Degree8.readTable [
      [476584288026061949625600000000000, -13671007200275706343320000000000,
       -247893315857576601182760000000000, -150243646807397812039912000000000,
       -218017816768094893200000000000000, -134236007401056548400000000000000],
      [-13671007200275706343320000000000, -138751996310656608298400000000000,
       -125087903618667827135040000000000, -102812106328516019302920000000000,
       -125536393697834309400000000000000, -103593407320400306400000000000000],
      [-247893315857576601182760000000000, -125087903618667827135040000000000,
       2329594752200413646748640000000000, 1138614829674513321297920000000000,
       2389550921319110724000000000000000, 1136047702453063092000000000000000],
      [-150243646807397812039912000000000, -102812106328516019302920000000000,
       1138614829674513321297920000000000, 1849947931591957832398600000000000,
       1136047702453063092000000000000000, 1847714670613304388000000000000000],
      [-218017816768094893200000000000000, -125536393697834309400000000000000,
       2389550921319110724000000000000000, 1136047702453063092000000000000000,
       2428693078435852620000000000000000, 1137177001495135414800000000000000],
      [-134236007401056548400000000000000, -103593407320400306400000000000000,
       1136047702453063092000000000000000, 1847714670613304388000000000000000,
       1137177001495135414800000000000000, 1848172860830992600800000000000000]]
  | _ => fun _ _ => 0

private def outerControlsHi : ℕ → Table
  | 6 => Degree8.readTable [
      [754020668188798354199040000000000, 222796646159206009798920000000000,
       -270815444549568169424040000000000, -162305579999917891647312000000000,
       -218017816768094893200000000000000, -134236007401056548400000000000000],
      [222796646159206009798920000000000, -16503607495345719456240000000000,
       -149535540644007219013080000000000, -125676447328084131112800000000000,
       -125536393697834309400000000000000, -103593407320400306400000000000000],
      [-270815444549568169424040000000000, -149535540644007219013080000000000,
       2448889598740376020501999200000000, 1134889050647198834439216000000000,
       2389550921319110724000000000000000, 1136047702453063092000000000000000],
      [-162305579999917891647312000000000, -125676447328084131112800000000000,
       1134889050647198834439216000000000, 1845926239943105016279072000000000,
       1136047702453063092000000000000000, 1847714670613304388000000000000000],
      [-218017816768094893200000000000000, -125536393697834309400000000000000,
       2389550921319110724000000000000000, 1136047702453063092000000000000000,
       2329895794281035484000000000000000, 1137177001495135414800000000000000],
      [-134236007401056548400000000000000, -103593407320400306400000000000000,
       1136047702453063092000000000000000, 1847714670613304388000000000000000,
       1137177001495135414800000000000000, 1848172860830992600800000000000000]]
  | 7 => Degree8.readTable [
      [1113787424525689675641600000000000, 572023321238877782068200000000000,
       -285452242210947684691560000000000, -135998840018702128725432000000000,
       -218017816768094893200000000000000, -134236007401056548400000000000000],
      [572023321238877782068200000000000, 256210092629777035861440000000000,
       -180626202197939058924720000000000, -105780928736662701149880000000000,
       -125536393697834309400000000000000, -103593407320400306400000000000000],
      [-285452242210947684691560000000000, -180626202197939058924720000000000,
       2534304202222280595512260800000000, 1133464912659638150997216000000000,
       2389550921319110724000000000000000, 1136047702453063092000000000000000],
      [-135998840018702128725432000000000, -105780928736662701149880000000000,
       1133464912659638150997216000000000, 1847554239774281545739064000000000,
       1136047702453063092000000000000000, 1847714670613304388000000000000000],
      [-218017816768094893200000000000000, -125536393697834309400000000000000,
       2389550921319110724000000000000000, 1136047702453063092000000000000000,
       2231098510126218348000000000000000, 1137177001495135414800000000000000],
      [-134236007401056548400000000000000, -103593407320400306400000000000000,
       1136047702453063092000000000000000, 1847714670613304388000000000000000,
       1137177001495135414800000000000000, 1848172860830992600800000000000000]]
  | 8 => Degree8.readTable [
      [1435809302036741130056320000000000, 895611622305963287095560000000000,
       -216882532454954179156840000000000, -131412700208620299546336000000000,
       -218017816768094893200000000000000, -134236007401056548400000000000000],
      [895611622305963287095560000000000, 534814398358975658356720000000000,
       -126189499384580537295880000000000, -105848567406842131145680000000000,
       -125536393697834309400000000000000, -103593407320400306400000000000000],
      [-216882532454954179156840000000000, -126189499384580537295880000000000,
       2676752330484817941825677600000000, 1134010290472571652401296000000000,
       2389550921319110724000000000000000, 1136047702453063092000000000000000],
      [-131412700208620299546336000000000, -105848567406842131145680000000000,
       1134010290472571652401296000000000, 1846661655881648516640464000000000,
       1136047702453063092000000000000000, 1847714670613304388000000000000000],
      [-218017816768094893200000000000000, -125536393697834309400000000000000,
       2389550921319110724000000000000000, 1136047702453063092000000000000000,
       2132301225971401212000000000000000, 1137177001495135414800000000000000],
      [-134236007401056548400000000000000, -103593407320400306400000000000000,
       1136047702453063092000000000000000, 1847714670613304388000000000000000,
       1137177001495135414800000000000000, 1848172860830992600800000000000000]]
  | 9 => Degree8.readTable [
      [1972950690186694992372480000000000, 1421699439691005487707240000000000,
       -182111177837049751057320000000000, -99926956716818777964936000000000,
       -218017816768094893200000000000000, -134236007401056548400000000000000],
      [1421699439691005487707240000000000, 1012695185176700439163680000000000,
       -98679599539555730522400000000000, -80629498539376606690920000000000,
       -125536393697834309400000000000000, -103593407320400306400000000000000],
      [-182111177837049751057320000000000, -98679599539555730522400000000000,
       2824250604539626879622006400000000, 1134715687864344870266304000000000,
       2389550921319110724000000000000000, 1136047702453063092000000000000000],
      [-99926956716818777964936000000000, -80629498539376606690920000000000,
       1134715687864344870266304000000000, 1847621785319756487862632000000000,
       1136047702453063092000000000000000, 1847714670613304388000000000000000],
      [-218017816768094893200000000000000, -125536393697834309400000000000000,
       2389550921319110724000000000000000, 1136047702453063092000000000000000,
       2033503941816584076000000000000000, 1137177001495135414800000000000000],
      [-134236007401056548400000000000000, -103593407320400306400000000000000,
       1136047702453063092000000000000000, 1847714670613304388000000000000000,
       1137177001495135414800000000000000, 1848172860830992600800000000000000]]
  | 10 => Degree8.readTable [
      [2740255834864920703430400000000000, 2194282183684370883231240000000000,
       -22434201954128254749480000000000, -55220989132180204842096000000000,
       -218017816768094893200000000000000, -134236007401056548400000000000000],
      [2194282183684370883231240000000000, 1758923249458609710478800000000000,
       48759599847510720955080000000000, -40201557942745319722560000000000,
       -125536393697834309400000000000000, -103593407320400306400000000000000],
      [-22434201954128254749480000000000, 48759599847510720955080000000000,
       3034653563739233856354732000000000, 1141735238146301257413360000000000,
       2389550921319110724000000000000000, 1136047702453063092000000000000000],
      [-55220989132180204842096000000000, -40201557942745319722560000000000,
       1141735238146301257413360000000000, 1849576703782356016997760000000000,
       1136047702453063092000000000000000, 1847714670613304388000000000000000],
      [-218017816768094893200000000000000, -125536393697834309400000000000000,
       2389550921319110724000000000000000, 1136047702453063092000000000000000,
       1934706657661766940000000000000000, 1137177001495135414800000000000000],
      [-134236007401056548400000000000000, -103593407320400306400000000000000,
       1136047702453063092000000000000000, 1847714670613304388000000000000000,
       1137177001495135414800000000000000, 1848172860830992600800000000000000]]
  | _ => fun _ _ => 0

private def outerControls (k : ℕ) : Table :=
  if k < 6 then outerControlsLo k else outerControlsHi k

private def outerX : ℕ → Table
  | 0 => Degree8.readTable [
      [-33677, -12675, 307962, -42197, 20365, -300893],
      [-82153, -56196, 1095834, -550802, -343808, -1201099],
      [142751, 38017, -764555, -756630, -1318657, 549983],
      [173868, 19735, -952238, -1414733, 10729, 27282],
      [143302, 39285, -619740, -843529, -1810401, 493880],
      [172778, 19182, -902949, -1444571, -10123, -34275]]
  | 1 => Degree8.readTable [
      [1451420, 676763, -5551822, -3111831, -1654154, 5849337],
      [2874798, 2827714, -7348672, -546802, 3138690, 15901063],
      [-6426848, -1884181, 28552676, 37578401, 38928668, -13439507],
      [-7718000, -837490, 40930029, 64834352, 97302, 394310],
      [-6726342, -2079266, 27590034, 38113254, 53159477, -14090024],
      [-7774990, -863201, 40632708, 65005695, 455526, 1542382]]
  | 2 => Degree8.readTable [
      [-10750304, -6833454, 19796675, 17683627, 284800, -19450916],
      [-19302601, -17524949, 13817511, 12769485, 2010197, -2432504],
      [30937959, 9896514, -129284698, -177665222, -66770495, 26727397],
      [35753534, 3673383, -189978715, -303214132, -806991, -2725063],
      [32685732, 11156591, -127361591, -178582589, -115970976, 27792133],
      [36283286, 4028272, -189619305, -303359911, -2125789, -7197785]]
  | 3 => Degree8.readTable [
      [27730121, 21938247, -12322326, -18998024, -2653621, -27310718],
      [28935958, 25513746, -10137068, -12783429, -9226329, -38774963],
      [-32210580, -11332917, 126767620, 179073592, -64055944, 11644382],
      [-35534689, -3485377, 189416177, 303587049, 936750, 2997637],
      [-33981867, -12609942, 125969688, 179303325, -16135609, 10169178],
      [-36283286, -4028272, 189619305, 303359911, 2125789, 7197785]]
  | 4 => Degree8.readTable [
      [-15320998, -12897388, 4707315, 902456, 5809744, 31533717],
      [-12399999, -10844720, 3815714, 451437, 6249917, 25915764],
      [6957989, 2561156, -26697440, -38680599, 46071686, -11029125],
      [7468493, 621842, -40500840, -65135063, -134644, -394489],
      [7559572, 3013563, -26695240, -38576584, 31766184, -10313676],
      [7774990, 863201, -40632708, -65005695, -455526, -1542382]]
  | 5 => Degree8.readTable [
      [751106, 649293, -376645, 230377, -422702, -1729234],
      [594442, 525138, -298885, 186388, -390292, -1373464],
      [-131002, -39117, 564603, 882802, -1880790, 403387],
      [-154404, -4016, 892270, 1454476, -5833, -17033],
      [-174163, -73889, 586599, 860690, -1334994, 409961],
      [-172778, -19182, 902949, 1444571, 10123, 34275]]
  | _ => fun _ _ => 0

private def outerY : ℕ → Table
  | 0 => Degree8.readTable [
      [-304002, -142105, 1400632, 604764, 399890, -1951613],
      [-655591, -656912, 3621998, -1019434, -1831481, -7609839],
      [1415478, 403550, -6510926, -8259113, -11056426, 4132206],
      [1724679, 196935, -9155065, -14373218, 25920, 69674],
      [1463882, 427455, -6164259, -8452452, -14958612, 4034957],
      [1727776, 191822, -9029491, -14445710, -101228, -342752]]
  | 1 => Degree8.readTable [
      [4793634, 2609166, -13137079, -9205452, -2108063, 14322317],
      [9507194, 8685090, -10686432, -6116600, 1779639, 15880427],
      [-17504142, -5387739, 74613794, 101095030, 72054056, -25628663],
      [-20551040, -2205608, 108747999, 173136602, 382902, 1362148],
      [-18307237, -5959952, 73175739, 101841269, 104013868, -26727308],
      [-20733306, -2301870, 108353889, 173348521, 1214736, 4113020]]
  | 2 => Degree8.readTable [
      [-19764214, -14134859, 18555968, 23115214, -504551, -3883349],
      [-27170252, -23792370, 14265650, 15678775, 6361042, 20186945],
      [37966012, 12703840, -153246843, -214270284, -4236949, 9625217],
      [42801256, 4306273, -227499046, -364162926, -1059097, -3448272],
      [40000559, 14259920, -151998767, -214731548, -59901220, 10573773],
      [43539943, 4833926, -227543166, -364031893, -2550946, -8637342]]
  | 3 => Degree8.readTable [
      [26021137, 21368813, -8696259, -7784096, -6430667, -43790846],
      [22873441, 19876241, -7196053, -5123256, -9352561, -41007509],
      [-18710980, -6795709, 71872914, 102658323, -78029906, 18144571],
      [-20190513, -1883929, 108136351, 173560787, 508147, 1558114],
      [-19788534, -7620924, 71584992, 102664967, -46965087, 16657048],
      [-20733306, -2301870, 108353889, 173348521, 1214736, 4113020]]
  | 4 => Degree8.readTable [
      [-5063132, -4304406, 1696093, -540629, 2464999, 11609134],
      [-3998583, -3473682, 1331907, -453630, 2368810, 9205451],
      [1492311, 527298, -5865184, -8653013, 14308777, -3312626],
      [1620775, 103665, -8985641, -14491178, -74, 9656],
      [1710765, 704284, -5899135, -8589735, 10204547, -3195769],
      [1727776, 191822, -9029491, -14445710, -101228, -342752]]
  | _ => fun _ _ => 0

private def outerRemLo : ℕ → Table
  | 0 => Degree8.readTable [
      [5206136048879875200000000000, 305879268819365640000000000,
       -235271761816792680000000000, -467466354065755296000000000,
       -176346464893200000000000000, -495365046548400000000000000],
      [305879268819365640000000000, 5227826796000370800000000000,
       -292831706359611720000000000, 228700536159417840000000000,
       -401877434309400000000000000, -135609170306400000000000000],
      [-235271761816792680000000000, -292831706359611720000000000,
       4988689199476511508000000000, -240704594786381040000000000,
       -157352709276000000000000000, -742725226908000000000000000],
      [-467466354065755296000000000, 228700536159417840000000000,
       -240704594786381040000000000, 5492793658623924240000000000,
       546232093092000000000000000, 247768244388000000000000000],
      [-176346464893200000000000000, -401877434309400000000000000,
       -157352709276000000000000000, 546232093092000000000000000,
       4383035208300000000000000000, -148019704585200000000000000],
      [-495365046548400000000000000, -135609170306400000000000000,
       -742725226908000000000000000, 247768244388000000000000000,
       -148019704585200000000000000, 5044914472600800000000000000]]
  | 1 => Degree8.readTable [
      [4498281761497009920000000000, -499771544372294040000000000,
       1552718227301057880000000000, 2699290366784626104000000000,
       1489379016106800000000000000, 2530390511451600000000000000],
      [-499771544372294040000000000, 4777381657185893280000000000,
       954998889895884960000000000, 331494219437837400000000000,
       1057671474690600000000000000, 165150498693600000000000000],
      [1552718227301057880000000000, 954998889895884960000000000,
       5443891694971051593600000000, 631537417735414848000000000,
       392375399724000000000000000, 2762303902092000000000000000],
      [2699290366784626104000000000, 331494219437837400000000000,
       631537417735414848000000000, 2614721417882854056000000000,
       -2580405427908000000000000000, -1420348023612000000000000000],
      [1489379016106800000000000000, 1057671474690600000000000000,
       392375399724000000000000000, -2580405427908000000000000000,
       6725527462164000000000000000, 62384041414800000000000000],
      [2530390511451600000000000000, 165150498693600000000000000,
       2762303902092000000000000000, -1420348023612000000000000000,
       62384041414800000000000000, 4620047827600800000000000000]]
  | 2 => Degree8.readTable [
      [5761409148462240000000000000, 434075275637358600000000000,
       -2053501143127344680000000000, -3613744336440964656000000000,
       -2107658238893200000000000000, -3483765048548400000000000000],
      [434075275637358600000000000, 5332038745709539920000000000,
       420862349816552840000000000, 624344599493336960000000000,
       164528769690600000000000000, 633868671693600000000000000],
      [-2053501143127344680000000000, 420862349816552840000000000,
       3771279798177805362400000000, -464355075741270672000000000,
       160403204724000000000000000, -1775319768908000000000000000],
      [-3613744336440964656000000000, 624344599493336960000000000,
       -464355075741270672000000000, 8137774105213683392000000000,
       3058328421092000000000000000, 2450546262388000000000000000],
      [-2107658238893200000000000000, 164528769690600000000000000,
       160403204724000000000000000, 3058328421092000000000000000,
       5682836278028000000000000000, 1268475501414800000000000000],
      [-3483765048548400000000000000, 633868671693600000000000000,
       -1775319768908000000000000000, 2450546262388000000000000000,
       1268475501414800000000000000, 6873095736600800000000000000]]
  | 3 => Degree8.readTable [
      [4469185785655866240000000000, -323917860376745880000000000,
       1279605500869687320000000000, 2373062524413887208000000000,
       1403448454606800000000000000, 2548309538451600000000000000],
      [-323917860376745880000000000, 4948729791988631040000000000,
       -988681892807342160000000000, -1274475117046067160000000000,
       -825157592309400000000000000, -1002557924306400000000000000],
      [1279605500869687320000000000, -988681892807342160000000000,
       5707167583091207419200000000, 49029443738944032000000000,
       -866101360026000000000000000, -597865079658000000000000000],
      [2373062524413887208000000000, -1274475117046067160000000000,
       49029443738944032000000000, 4043155216209129048000000000,
       -1554814704408000000000000000, -1988729093862000000000000000],
      [1403448454606800000000000000, -825157592309400000000000000,
       -866101360026000000000000000, -1554814704408000000000000000,
       2784451574142000000000000000, -1905328338085200000000000000],
      [2548309538451600000000000000, -1002557924306400000000000000,
       -597865079658000000000000000, -1988729093862000000000000000,
       -1905328338085200000000000000, 2040224350600800000000000000]]
  | 4 => Degree8.readTable [
      [5436896350379544960000000000, 148689154977359880000000000,
       -842535454309073640000000000, -906554573367110592000000000,
       -870367349893200000000000000, -1188909510548400000000000000],
      [148689154977359880000000000, 4957370081401984560000000000,
       327050445108077400000000000, 739149131501682960000000000,
       418029357690600000000000000, 519318198693600000000000000],
      [-842535454309073640000000000, 327050445108077400000000000,
       5549925153927202000800000000, 102010126580645328000000000,
       401236331724000000000000000, 1139264821092000000000000000],
      [-906554573367110592000000000, 739149131501682960000000000,
       102010126580645328000000000, 3675652329572663664000000000,
       -173656978908000000000000000, 366720134388000000000000000],
      [-870367349893200000000000000, 418029357690600000000000000,
       401236331724000000000000000, -173656978908000000000000000,
       5476828941756000000000000000, 622422148414800000000000000],
      [-1188909510548400000000000000, 519318198693600000000000000,
       1139264821092000000000000000, 366720134388000000000000000,
       622422148414800000000000000, 7131915892600800000000000000]]
  | 5 => Degree8.readTable [
      [5007956929449625600000000000, 130863041793656680000000000,
       315698323398817240000000000, -93540747812039912000000000,
       212742390106800000000000000, -16073204048400000000000000],
      [130863041793656680000000000, 5235912018391701600000000000,
       -171502650327135040000000000, -577581068519302920000000000,
       -433676786809400000000000000, -565461725306400000000000000],
      [315698323398817240000000000, -171502650327135040000000000,
       4103493746146748640000000000, -318441729178702080000000000,
       267004793224000000000000000, -977620064408000000000000000],
      [-93540747812039912000000000, -577581068519302920000000000,
       -318441729178702080000000000, 6662135852832398600000000000,
       981558153092000000000000000, 319554629388000000000000000],
      [212742390106800000000000000, -433676786809400000000000000,
       267004793224000000000000000, 981558153092000000000000000,
       6497488640120000000000000000, 600376040414800000000000000],
      [-16073204048400000000000000, -565461725306400000000000000,
       -977620064408000000000000000, 319554629388000000000000000,
       600376040414800000000000000, 4068950682600800000000000000]]
  | _ => fun _ _ => 0

private def outerRemHi : ℕ → Table
  | 6 => Degree8.readTable [
      [4669157863354199040000000000, -299109556990201080000000000,
       562109381830575960000000000, 893791795108352688000000000,
       642962385106800000000000000, 854744837451600000000000000],
      [-299109556990201080000000000, 4751869231280543760000000000,
       382729310780986920000000000, 871226038868887200000000000,
       678307110690600000000000000, 868085202693600000000000000],
      [562109381830575960000000000, 382729310780986920000000000,
       5899755503020501999200000000, 193458368834439216000000000,
       -237979752276000000000000000, 1558968145092000000000000000],
      [893791795108352688000000000, 871226038868887200000000000, 193458368834439216000000000,
       4035215642016279072000000000, -1185738409908000000000000000,
       542987615388000000000000000],
      [642962385106800000000000000, 678307110690600000000000000,
       -237979752276000000000000000, -1185738409908000000000000000,
       3519014606484000000000000000, -57818251585200000000000000],
      [854744837451600000000000000, 868085202693600000000000000,
       1558968145092000000000000000, 542987615388000000000000000,
       -57818251585200000000000000, 7131915892600800000000000000]]
  | 7 => Degree8.readTable [
      [5492980515175641600000000000, 465485688032068200000000000,
       -888002294184691560000000000, -1599983648878725432000000000,
       -945466335643200000000000000, -1407199709798400000000000000],
      [465485688032068200000000000, 5689830818785861440000000000,
       -88692032808924720000000000, -656836198701149880000000000,
       -618061393559400000000000000, -507736284056400000000000000],
      [-888002294184691560000000000, -88692032808924720000000000,
       4320012763845512260800000000, 108361458650997216000000000,
       -377892488526000000000000000, -1762678715658000000000000000],
      [-1599983648878725432000000000, -656836198701149880000000000,
       108361458650997216000000000, 6145450575295739064000000000,
       934611017592000000000000000, -934615703112000000000000000],
      [-945466335643200000000000000, -618061393559400000000000000,
       -377892488526000000000000000, 934611017592000000000000000,
       5169121462848000000000000000, -888189400585200000000000000],
      [-1407199709798400000000000000, -507736284056400000000000000,
       -1762678715658000000000000000, -934615703112000000000000000,
       -888189400585200000000000000, 2040224350600800000000000000]]
  | 8 => Degree8.readTable [
      [4225415357130056320000000000, -1032570682712904440000000000,
       392345741820843160000000000, 1201527657700453664000000000,
       1397610325106800000000000000, 947315535451600000000000000],
      [-1032570682712904440000000000, 3566624425658356720000000000,
       -1517500980537295880000000000, -774772146131145680000000000,
       -103063212309400000000000000, -999236606306400000000000000],
      [392345741820843160000000000, -1517500980537295880000000000,
       8043978135941825677600000000, 1647292655652401296000000000,
       1546610376724000000000000000, 1909018371092000000000000000],
      [1201527657700453664000000000, -774772146131145680000000000,
       1647292655652401296000000000, 5244003902516640464000000000,
       47712113092000000000000000, 996563424388000000000000000],
      [1397610325106800000000000000, -103063212309400000000000000,
       1546610376724000000000000000, 47712113092000000000000000,
       5290628303212000000000000000, 463580949414800000000000000],
      [947315535451600000000000000, -999236606306400000000000000,
       1909018371092000000000000000, 996563424388000000000000000,
       463580949414800000000000000, 6873095736600800000000000000]]
  | 9 => Degree8.readTable [
      [5487747679992372480000000000, 1526702190487707240000000000,
       617413223248942680000000000, -612471209777964936000000000,
       -1684097996893200000000000000, -244919193548400000000000000],
      [1526702190487707240000000000, 7292741243439163680000000000,
       2168808691269477600000000000, 1411685110393309080000000000,
       67908903690600000000000000, 1697144430693600000000000000],
      [617413223248942680000000000, 2168808691269477600000000000,
       -259270000120377993600000000, -3046248458129733696000000000,
       -2326466019276000000000000000, -2088537967908000000000000000],
      [-612471209777964936000000000, 1411685110393309080000000000,
       -3046248458129733696000000000, 3215530673487862632000000000,
       -673498558908000000000000000, -1102452228612000000000000000],
      [-1684097996893200000000000000, 67908903690600000000000000,
       -2326466019276000000000000000, -673498558908000000000000000,
       5259579191076000000000000000, 138744829414800000000000000],
      [-244919193548400000000000000, 1697144430693600000000000000,
       -2088537967908000000000000000, -1102452228612000000000000000,
       138744829414800000000000000, 4620047827600800000000000000]]
  | 10 => Degree8.readTable [
      [5410121550703430400000000000, -435832239116768760000000000,
       -390801368254749480000000000, 328242679795157904000000000,
       456403485106800000000000000, 65335583451600000000000000],
      [-435832239116768760000000000, 4108274299710478800000000000,
       -627082379279044920000000000, -226324045319722560000000000,
       99412935690600000000000000, -419610650306400000000000000],
      [-390801368254749480000000000, -627082379279044920000000000,
       6766362983856354732000000000, 901685471257413360000000000,
       781996820724000000000000000, 618067843092000000000000000],
      [328242679795157904000000000, -226324045319722560000000000,
       901685471257413360000000000, 5657288976016997760000000000,
       205896013092000000000000000, 302292224388000000000000000],
      [456403485106800000000000000, 99412935690600000000000000, 781996820724000000000000000,
       205896013092000000000000000, 5008072526940000000000000000,
       -48856444585200000000000000],
      [65335583451600000000000000, -419610650306400000000000000, 618067843092000000000000000,
       302292224388000000000000000, -48856444585200000000000000,
       5044914472600800000000000000]]
  | _ => fun _ _ => 0

private def outerRem (k : ℕ) : Table :=
  if k < 6 then outerRemLo k else outerRemHi k

private def outerLeft : ℕ → Table
  | 0 => Degree8.readTable [
      [10272, 0, 0, 0, 0, 0],
      [-603, 10268, 0, 0, 0, 0],
      [442, 563, 10520, 0, 0, 0],
      [954, -468, 503, 10062, 0, 0],
      [244, 926, 369, -1127, 11320, 0],
      [1048, 366, 1652, -387, 542, 10632]]
  | 1 => Degree8.readTable [
      [10699, 0, 0, 0, 0, 0],
      [211, 10539, 0, 0, 0, 0],
      [-1431, -718, 10433, 0, 0, 0],
      [-2795, -729, -55, 12124, 0, 0],
      [-2189, -911, -25, 3293, 10469, 0],
      [-2917, -184, -1961, 2814, 1001, 11430]]
  | 2 => Degree8.readTable [
      [10853, 0, 0, 0, 0, 0],
      [141, 10814, 0, 0, 0, 0],
      [-465, -1121, 11008, 0, 0, 0],
      [-744, -836, -201, 11229, 0, 0],
      [-414, -987, -312, 949, 10082, 0],
      [-511, -255, -1573, 145, -468, 10688]]
  | 3 => Degree8.readTable [
      [10475, 0, 0, 0, 0, 0],
      [56, 10469, 0, 0, 0, 0],
      [118, -757, 10789, 0, 0, 0],
      [211, -460, -47, 10319, 0, 0],
      [149, -591, -120, -72, 10019, 0],
      [188, -253, -407, -313, -427, 10363]]
  | 4 => Degree8.readTable [
      [10216, 0, 0, 0, 0, 0],
      [30, 10216, 0, 0, 0, 0],
      [266, -311, 10440, 0, 0, 0],
      [342, -116, 39, 10006, 0, 0],
      [259, -242, 104, -251, 10169, 0],
      [285, -108, 221, -192, -73, 10291]]
  | 5 => Degree8.readTable [
      [10099, 0, 0, 0, 0, 0],
      [14, 10107, 0, 0, 0, 0],
      [258, -17, 10208, 0, 0, 0],
      [249, 93, 72, 10004, 0, 0],
      [249, 2, 198, -166, 10285, 0],
      [215, 61, 393, 10, 176, 10276]]
  | 6 => Degree8.readTable [
      [10000, 0, 0, 0, 0, 0],
      [-2, 10014, 0, 0, 0, 0],
      [195, 117, 10036, 0, 0, 0],
      [134, 169, 86, 10018, 0, 0],
      [189, 119, 174, -55, 10226, 0],
      [127, 147, 323, 110, 204, 10152]]
  | 7 => Degree8.readTable [
      [10003, 0, 0, 0, 0, 0],
      [-14, 10014, 0, 0, 0, 0],
      [116, 138, 10002, 0, 0, 0],
      [54, 153, 88, 10071, 0, 0],
      [116, 140, 109, 12, 10176, 0],
      [68, 144, 177, 90, 112, 10065]]
  | 8 => Degree8.readTable [
      [10027, 0, 0, 0, 0, 0],
      [-18, 10029, 0, 0, 0, 0],
      [46, 112, 10001, 0, 0, 0],
      [19, 104, 65, 10084, 0, 0],
      [46, 116, 50, 36, 10135, 0],
      [43, 104, 43, 14, 17, 10005]]
  | 9 => Degree8.readTable [
      [10073, 0, 0, 0, 0, 0],
      [-13, 10062, 0, 0, 0, 0],
      [-1, 87, 10014, 0, 0, 0],
      [20, 67, 10, 10080, 0, 0],
      [-13, 88, 6, 30, 10135, 0],
      [44, 71, -49, -58, -29, 10001]]
  | 10 => Degree8.readTable [
      [10094, 0, 0, 0, 0, 0],
      [-3, 10069, 0, 0, 0, 0],
      [-27, 82, 10000, 0, 0, 0],
      [42, 55, -58, 10043, 0, 0],
      [-54, 75, -19, 9, 10130, 0],
      [56, 58, -94, -98, -28, 10007]]
  | _ => fun _ _ => 0

private def outerRight : ℕ → Table
  | 0 => Degree8.readTable [
      [10094, 0, 0, 0, 0, 0],
      [-3, 10069, 0, 0, 0, 0],
      [-27, 82, 10000, 0, 0, 0],
      [42, 55, -58, 10043, 0, 0],
      [-54, 75, -19, 9, 10130, 0],
      [56, 58, -94, -98, -28, 10007]]
  | 1 => Degree8.readTable [
      [10129, 0, 0, 0, 0, 0],
      [7, 10090, 0, 0, 0, 0],
      [-53, 77, 10000, 0, 0, 0],
      [63, 43, -126, 10022, 0, 0],
      [-95, 63, -44, -11, 10139, 0],
      [69, 46, -138, -137, -26, 10026]]
  | 2 => Degree8.readTable [
      [10175, 0, 0, 0, 0, 0],
      [21, 10119, 0, 0, 0, 0],
      [-58, 92, 10008, 0, 0, 0],
      [105, 58, -206, 10003, 0, 0],
      [-118, 65, -52, -48, 10176, 0],
      [91, 53, -138, -147, 22, 10089]]
  | 3 => Degree8.readTable [
      [10221, 0, 0, 0, 0, 0],
      [34, 10148, 0, 0, 0, 0],
      [-43, 145, 10016, 0, 0, 0],
      [149, 110, -283, 10006, 0, 0],
      [-117, 101, -42, -85, 10233, 0],
      [113, 96, -86, -105, 120, 10190]]
  | 4 => Degree8.readTable [
      [10216, 0, 0, 0, 0, 0],
      [32, 10125, 0, 0, 0, 0],
      [-28, 220, 10002, 0, 0, 0],
      [172, 185, -317, 10012, 0, 0],
      [-80, 169, -21, -106, 10227, 0],
      [122, 170, -1, -9, 218, 10251]]
  | 5 => Degree8.readTable [
      [10136, 0, 0, 0, 0, 0],
      [-10, 10018, 0, 0, 0, 0],
      [-55, 253, 10003, 0, 0, 0],
      [149, 223, -234, 10014, 0, 0],
      [-1, 235, 14, -101, 10088, 0],
      [97, 213, 99, 99, 214, 10186]]
  | 6 => Degree8.readTable [
      [10177, 0, 0, 0, 0, 0],
      [-131, 10001, 0, 0, 0, 0],
      [-189, 132, 10323, 0, 0, 0],
      [50, 123, 103, 10227, 0, 0],
      [125, 248, 130, -40, 10017, 0],
      [-4, 104, 237, 174, 45, 10137]]
  | 7 => Degree8.readTable [
      [10287, 0, 0, 0, 0, 0],
      [-378, 10007, 0, 0, 0, 0],
      [-474, -308, 11110, 0, 0, 0],
      [-166, -284, 1011, 10724, 0, 0],
      [307, 115, 569, 241, 10086, 0],
      [-216, -297, 534, 312, -192, 10120]]
  | 8 => Degree8.readTable [
      [10392, 0, 0, 0, 0, 0],
      [-771, 10027, 0, 0, 0, 0],
      [-664, -1194, 12601, 0, 0, 0],
      [-265, -1249, 3122, 11727, 0, 0],
      [667, -395, 1984, 1098, 10507, 0],
      [-298, -1143, 1628, 994, -126, 10402]]
  | 9 => Degree8.readTable [
      [10228, 0, 0, 0, 0, 0],
      [-1006, 10048, 0, 0, 0, 0],
      [-99, -1810, 13455, 0, 0, 0],
      [411, -1883, 4393, 12018, 0, 0],
      [1289, -881, 3254, 1520, 10907, 0],
      [456, -2116, 3998, 2330, 697, 11416]]
  | 10 => Degree8.readTable [
      [11183, 0, 0, 0, 0, 0],
      [1038, 12889, 0, 0, 0, 0],
      [861, 1633, 10101, 0, 0, 0],
      [-756, 303, -1493, 11084, 0, 0],
      [-1144, -640, -1469, -155, 11801, 0],
      [-126, 1005, -956, -435, 273, 11697]]
  | _ => fun _ _ => 0

private def outerTree : BernsteinTree 10 6 :=
  .split (.leaf fun k => outerLeft k) (.leaf fun k => outerRight k)

set_option maxHeartbeats 20000000 in
-- Kernel check of the degree-10 6x6 exterior Chebyshev-to-Bernstein conversion.
private theorem outerConversion : checkConversion 10 6 outerCheb outerControls = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
-- Kernel check of the degree-10 6x6 exterior polynomial-square decomposition.
private theorem outerSquares :
    checkSquares 6 4 outerControls outerRem outerX outerY 630000000000000000000 = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
-- Kernel check of the two-leaf Bernstein congruence positivity for the exterior remainder.
private theorem outerPass : checkBernsteinTree outerTree outerRem = true := by
  decide +kernel

/-- The discriminant condition pays for the square root in the exterior estimate. -/
theorem row13_params_valid :
    1/2 < row13C ∧ row13C < 1 ∧ 0 ≤ row13Theta ∧ 0 < row13Beta ∧ 0 < row13Pen ∧
    (row13Beta / 8)^2 <
      (row13Alpha - 3/4 * row13C * (1-row13C) * row13Beta) * row13Pen := by
  have check (c θ β p α : ℚ) (h : 1/2 < c ∧ c < 1 ∧ 0 ≤ θ ∧ 0 < β ∧ 0 < p ∧
      (β / 8)^2 < (α - 3/4 * c * (1-c) * β) * p) :
      1/2 < (c : ℝ) ∧ (c : ℝ) < 1 ∧ (0 : ℝ) ≤ θ ∧ (0 : ℝ) < β ∧ (0 : ℝ) < p ∧
      ((β : ℝ) / 8)^2 < ((α : ℝ) - 3/4 * c * (1-c) * β) * p := by
    simp only [← Rat.cast_lt (K := ℝ), ← Rat.cast_le (K := ℝ)] at h
    push_cast at h
    exact h
  simpa only [row13C, row13Theta, row13Beta, row13Pen, row13Alpha, Rat.cast_div,
    Rat.cast_ofNat] using check (6148/10000) (1686218391423563/50000000000000000)
      (98013178725017/1000000000000000) (168573786774603/625000000000000000)
      (5849752038405817/10000000000000000) (by decide +kernel)

theorem row13_R_posDef : row13R.PosDef :=
  checkCongruencePD_sound (W := rWitness) (by decide +kernel) (by decide +kernel)

section Mean

open Quartet Polynomial
open scoped Matrix.Norms.Elementwise

/-- The first-kind Chebyshev moments of the standard semicircle. -/
theorem semicircle_chebHalf (k : ℕ) :
    (∫ t in (-2 : ℝ)..2, semicircleDensity t * chebHalf k t) =
      if k = 0 then 1 else if k = 2 then -(1 / 2 : ℝ) else 0 := by
  let f (m : ℕ) (t : ℝ) := semicircleDensity t * (Chebyshev.U ℝ m).eval (t / 2)
  have hf (m : ℕ) : (∫ t in (-2 : ℝ)..2, f m t) = if m = 0 then 1 else 0 :=
    Mellin.integral_semicircle_chebyshev_U m
  have hi (m : ℕ) : IntervalIntegrable (f m) volume (-2) 2 :=
    (continuous_semicircleDensity.mul
      ((Chebyshev.U ℝ (m : ℤ)).continuous.comp (continuous_id.div_const 2))).intervalIntegrable _ _
  match k with
  | 0 => simpa [f, chebHalf] using hf 0
  | 1 =>
    have he (t : ℝ) : semicircleDensity t * chebHalf 1 t = 1/2 * f 1 t := by
      simp [f, chebHalf]
      ring
    simp_rw [he, intervalIntegral.integral_const_mul, hf]
    norm_num
  | m + 2 =>
    have he (t : ℝ) : semicircleDensity t * chebHalf (m + 2) t =
        1/2 * (f (m + 2) t - f m t) := by
      have h := congrArg (Polynomial.eval (t / 2)) (Chebyshev.two_mul_T_eq_U_sub_U ℝ m)
      rw [eval_mul, eval_ofNat, eval_sub] at h
      rw [chebHalf_eq_eval]
      unfold f
      push_cast
      linear_combination (semicircleDensity t / 2) * h
    simp_rw [he]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hi _) (hi _),
      hf, hf]
    by_cases h : m = 0
    · subst m
      norm_num
    · simp [h]

theorem row13_semicircle_mean :
    (∫ t in (-2 : ℝ)..2, semicircleDensity t • row13V (t / 2)) =
      scaled 4 (row13Coeff 0) row13Den - (1 / 2 : ℝ) • scaled 4 (row13Coeff 2) row13Den := by
  let B := fun k => scaled 4 (row13Coeff k) row13Den
  have he (t : ℝ) : semicircleDensity t • row13V (t / 2) =
      ∑ k ∈ range 11, (semicircleDensity t * chebHalf k t) • B k := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [row13V, chebEval, B, Finset.smul_sum, smul_smul,
      mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_smul_const, semicircle_chebHalf]
    norm_num [sum_range_succ, B, sub_eq_add_neg]
  · intro k _
    have hc : Continuous (chebHalf k) := by
      simp_rw [show chebHalf k = fun t => (Chebyshev.T ℝ k).eval (t / 2) from
        funext (chebHalf_eq_eval k)]
      exact (Chebyshev.T ℝ (k : ℤ)).continuous.comp (continuous_id.div_const 2)
    exact ((continuous_semicircleDensity.mul hc).smul continuous_const).intervalIntegrable _ _

private def meanTable : Table := fun i j =>
  2 * (row13RInt i j - row13Coeff 0 i j) + row13Coeff 2 i j

theorem row13_R_sub_semicircle_posDef :
    (row13R - ∫ t in (-2 : ℝ)..2, semicircleDensity t • row13V (t / 2)).PosDef := by
  rw [row13_semicircle_mean]
  have he : row13R - (scaled 4 (row13Coeff 0) row13Den -
      (1 / 2 : ℝ) • scaled 4 (row13Coeff 2) row13Den) = scaled 4 meanTable (2 * row13Den) := by
    ext i j
    simp only [row13R, scaled, of_apply, meanTable, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_ofNat]
    ring
  rw [he]
  exact checkCongruencePD_sound (W := meanWitness) (by decide +kernel) (by decide +kernel)

end Mean

/-- Interior correction, including the quadratic penalty and the cubic path term. -/
@[expose] def row13K (t : ℝ) :=
  let c := row13C
  let p := c * (t^2 - c^2) * row13Pen - 6 * row13Theta * (c^3 + (2*c-1)*c*(t-c))
  twoCopiesK c row13Alpha p row13A row13X (2 * row13U) (-2 * row13VParam) t

@[expose] def row13B (t : ℝ) := twoCopiesB row13A row13Beta row13X t

/-- Six by six interior polynomial in the normalized spectral variable. -/
@[expose] def row13Interior (s : ℝ) :=
  twoCopiesOuter (row13V s) row13R row13H (twoCopiesW row13C (2*s)) (row13K (2*s))

/-- Six by six exterior polynomial in the normalized spectral variable. -/
@[expose] def row13Exterior (s : ℝ) :=
  twoCopiesOuter (row13V s) row13R row13H twoCopiesY (-row13B (2*s))

private def series (m : ℕ) (X : ℕ → Table) (s : ℝ) : Matrix (Fin m) (Fin 2) ℝ :=
  of fun i j => ∑ k ∈ range 11, chebHalf k (2*s) * ((X k i j : ℝ) / row13Den)

private def flatten : Fin 4 ⊕ Fin 2 ≃ Fin 6 := finSumFinEquiv

private theorem surround_eq (X Y : ℕ → Table) (s : ℝ) (J : Matrix (Fin 4) (Fin 2) ℝ)
    (K : Square 2) (hx : series 4 X s = row13R * J)
    (hy : series 2 Y s = Jᵀ * (row13R - row13H) * J + K) :
    (chebEval 10 (fun k => scaled 6 (surround X Y k) row13Den) s).submatrix flatten flatten =
      twoCopiesOuter (row13V s) row13R row13H J K := by
  have hr := (isHermitian_iff_isSymm.mp row13_R_posDef.isHermitian).eq
  have hl : Jᵀ * row13R = (series 4 X s)ᵀ := by rw [hx, transpose_mul, hr]
  ext i j
  simp only [twoCopiesOuter, hl, ← hx, ← hy]
  have fl (i : Fin 4) : (flatten (.inl i)).val = i.val := rfl
  have fr (i : Fin 2) : (flatten (.inr i)).val = 4 + i.val := rfl
  have hn (i : Fin 2) : ¬ 4 + i.val < 4 := by omega
  cases i <;> cases j <;>
    simp only [submatrix_apply, fl, fr,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, transpose_apply, series, row13V, chebEval,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, scaled, of_apply, surround,
      ite_eq_left (Fin.isLt (n := 4) _), ite_eq_right (hn _), Nat.add_sub_cancel_left,
      ← Fin.sum_univ_eq_sum_range]

private lemma series_short {m : ℕ} (X : ℕ → Table) (s : ℝ) (i : Fin m) (j : Fin 2)
    (h : ∀ k, X (k + 3) = fun _ _ => 0) :
    series m X s i j = ((X 0 i j : ℝ) + s * X 1 i j + (2*s*s-1) * X 2 i j) / row13Den := by
  rw [series, of_apply, show 11 = 3 + 8 by rfl, sum_range_add]
  have hh (k : ℕ) : X (3 + k) i j = 0 := by rw [add_comm, h]
  simp only [hh, Int.cast_zero, zero_div, mul_zero, sum_const_zero, add_zero]
  norm_num [sum_range_succ, chebHalf]
  ring

set_option maxHeartbeats 1000000 in
-- Entrywise rational normalization of the 4x2 interior cross block.
private theorem inner_cross (s : ℝ) :
    series 4 innerCross s = row13R * twoCopiesW row13C (2*s) := by
  ext i j
  rw [series_short _ _ _ _ (fun _ => rfl)]
  fin_cases i <;> fin_cases j <;>
    norm_num [innerCross, Matrix.mul_apply, Fin.sum_univ_four, twoCopiesW, row13R, scaled,
      row13RInt, row13Den, row13C, Degree8.readTable] <;> ring

set_option maxHeartbeats 1000000 in
-- Entrywise rational normalization of the 4x2 exterior cross block.
private theorem outer_cross (s : ℝ) : series 4 outerCross s = row13R * twoCopiesY := by
  ext i j
  rw [series_short _ _ _ _ (fun _ => rfl)]
  fin_cases i <;> fin_cases j <;>
    norm_num [outerCross, Matrix.mul_apply, Fin.sum_univ_four, twoCopiesY, row13R, scaled,
      row13RInt, row13Den, Degree8.readTable]

set_option maxHeartbeats 2000000 in
-- Entrywise rational normalization of the 2x2 interior bottom block.
private theorem inner_bottom (s : ℝ) :
    let J := twoCopiesW row13C (2*s)
    series 2 innerBottom s = Jᵀ * (row13R - row13H) * J + row13K (2*s) := by
  dsimp only
  ext i j
  rw [series_short _ _ _ _ (fun _ => rfl)]
  fin_cases i <;> fin_cases j <;>
    norm_num [innerBottom, Matrix.mul_apply, Fin.sum_univ_four, twoCopiesW, row13R, scaled,
      row13RInt, row13H, row13HInt, row13Den, Degree8.readTable, row13K, twoCopiesK,
      twoCopiesKScalar, row13C, row13Theta, row13Alpha, row13Pen, row13A, row13X,
      row13U, row13VParam] <;> ring

set_option maxHeartbeats 2000000 in
-- Entrywise rational normalization of the 2x2 exterior bottom block.
private theorem outer_bottom (s : ℝ) :
    series 2 outerBottom s = twoCopiesYᵀ * (row13R - row13H) * twoCopiesY + -row13B (2*s) := by
  ext i j
  rw [series_short _ _ _ _ (fun _ => rfl)]
  fin_cases i <;> fin_cases j <;>
    norm_num [outerBottom, Matrix.mul_apply, Fin.sum_univ_four, twoCopiesY, row13R, scaled,
      row13RInt, row13H, row13HInt, row13Den, Degree8.readTable, row13B, twoCopiesB,
      row13Beta, row13A, row13X]
  ring

/-- Strict positivity on the closed interval, including both spectral edges. -/
theorem row13_interior_posDef (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (row13Interior s).PosDef := by
  rw [row13Interior, ← surround_eq _ _ _ _ _ (inner_cross s) (inner_bottom s),
    ← innerCheb, chebEval_eq_bernsteinPoly _ _ row13Den innerConversion]
  exact (checkSquares_posDef (q := row13Den) (by decide +kernel) (by decide +kernel)
    innerSquares innerTree innerPass s hs).submatrix flatten.injective

theorem row13_exterior_posDef (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (row13Exterior s).PosDef := by
  rw [row13Exterior, ← surround_eq _ _ _ _ _ (outer_cross s) (outer_bottom s),
    ← outerCheb, chebEval_eq_bernsteinPoly _ _ row13Den outerConversion]
  exact (checkSquares_posDef (q := row13Den) (by decide +kernel) (by decide +kernel)
    outerSquares outerTree outerPass s hs).submatrix flatten.injective

theorem row13_V_posDef (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) : (row13V s).PosDef :=
  (row13_exterior_posDef s hs).submatrix Sum.inl_injective

/-! ## Elimination and forcing -/

/-- The strict Schur inequality for either embedding. -/
theorem row13_schur {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    {J : Matrix (Fin 4) (Fin 2) ℝ} {K : Square 2}
    (h : (twoCopiesOuter (row13V s) row13R row13H J K).PosDef)
    {x : Fin 2 → ℝ} (hx : x ≠ 0) :
    ((row13R * J) *ᵥ x) ⬝ᵥ (row13V s)⁻¹ *ᵥ (row13R * J) *ᵥ x <
      x ⬝ᵥ (Jᵀ * (row13R - row13H) * J + K) *ᵥ x := by
  let b := (row13R * J) *ᵥ x
  let y := -((row13V s)⁻¹ *ᵥ b)
  have hn : Sum.elim y x ≠ 0 := by
    intro he
    exact hx (funext fun i => congrFun he (.inr i))
  have hv := row13_V_posDef s hs
  have he : row13V s *ᵥ y = -b := by
    rw [show y = -((row13V s)⁻¹ *ᵥ b) from rfl, mulVec_neg, mulVec_mulVec,
      mul_nonsing_inv _ ((row13V s).isUnit_iff_isUnit_det.mp hv.isUnit), one_mulVec]
  have hp := h.dotProduct_mulVec_pos hn
  rw [star_trivial, twoCopiesOuter_quad (isHermitian_iff_isSymm.mp row13_R_posDef.isHermitian),
    he, dotProduct_neg] at hp
  change b ⬝ᵥ _ < _
  rw [dotProduct_comm]
  simp only [y, b, neg_dotProduct] at hp ⊢
  linarith only [hp]

/-- Energy before adding the separate cubic contrast. The argument is in `[-2,2]`. -/
@[expose] def row13Energy (t : ℝ) (v : Fin 4 → ℝ) : ℝ :=
  v ⬝ᵥ (twoCopiesG row13R (row13V (t/2))⁻¹ - row13H) *ᵥ v

private lemma energy_strict {t : ℝ} (ht : t ∈ Set.Icc (-2 : ℝ) 2)
    {J : Matrix (Fin 4) (Fin 2) ℝ} {K : Square 2}
    (h : (twoCopiesOuter (row13V (t / 2)) row13R row13H J K).PosDef)
    {x : Fin 2 → ℝ} (hx : x ≠ 0) :
    0 < row13Energy t (J *ᵥ x) + x ⬝ᵥ K *ᵥ x := by
  have hr := (isHermitian_iff_isSymm.mp row13_R_posDef.isHermitian).eq
  have hp := row13_schur ⟨by linarith [ht.1], by linarith [ht.2]⟩ h hx
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
    ← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm _ (J *ᵥ x)] at hp
  rw [row13Energy, twoCopiesG, sub_mulVec, dotProduct_sub, sub_mulVec, dotProduct_sub,
    ← mulVec_mulVec, ← mulVec_mulVec]
  have hmove (y z : Fin 4 → ℝ) : y ⬝ᵥ row13R *ᵥ z = (row13R *ᵥ y) ⬝ᵥ z := by
    simpa only [hr] using (dotProduct_transpose_mulVec row13R y z).trans (dotProduct_comm ..)
  rw [hmove _ ((row13V (t/2))⁻¹ *ᵥ _)]
  simp only [sub_mulVec, dotProduct_sub] at hp
  linarith only [hp]

theorem row13_interior_energy {t : ℝ} (ht : t ∈ Set.Icc (-2 : ℝ) 2) (m : ℝ) :
    0 < row13Energy t ![1, t-row13C, row13C, row13C*m] + ![1, m] ⬝ᵥ row13K t *ᵥ ![1, m] := by
  have hp := row13_interior_posDef (t/2) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [row13Interior, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at hp
  have hn : ![1, m] ≠ (0 : Fin 2 → ℝ) := fun he => one_ne_zero (congrFun he 0)
  simpa only [twoCopiesW_mulVec] using energy_strict ht hp hn

theorem row13_exterior_energy {s : ℝ} (hs : s ∈ Set.Icc (-2 : ℝ) 2) (w w' : ℝ) :
    row13A * w^2 + row13Beta * (s * w^2) + 2 * row13X * (w * w') ≤
      row13Energy s ![0, 0, w, w'] := by
  have hp := row13_exterior_posDef (s/2) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [row13Exterior, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at hp
  by_cases hn : ![w, w'] = (0 : Fin 2 → ℝ)
  · have hw : w = 0 := congrFun hn 0
    have hw' : w' = 0 := congrFun hn 1
    rw [← twoCopiesY_mulVec, hn, hw, hw']
    simp [row13Energy]
  have he := energy_strict hs hp hn
  rw [twoCopiesY_mulVec, neg_mulVec, dotProduct_neg, row13B, twoCopiesB_quad,
    ← sub_eq_add_neg] at he
  exact (sub_pos.mp he).le

/-- Completing the square in the two square roots. This also handles either zero moment. -/
private theorem pay_exterior {α β p c δ z W : ℝ} (hp : 0 < p) (hb : 0 < β)
    (hd : 0 ≤ δ) (hz : 0 ≤ z) (hdisc : (β / 8) ^ 2 < (α - 3 / 4 * c * (1 - c) * β) * p)
    (hw : -3 / 4 * c * (1 - c) * δ - 1 / 4 * Real.sqrt (δ * z) ≤ W) :
    0 ≤ α * δ + p * z + β * W := by
  have hs := add_nonneg (sq_nonneg (p * Real.sqrt z - β/8 * Real.sqrt δ))
    (mul_nonneg (sub_nonneg.mpr hdisc.le) hd)
  have h : 0 ≤ (α - 3/4*c*(1-c)*β)*δ + p*z - β/4 * Real.sqrt (δ*z) := by
    rw [Real.sqrt_mul hd, ← mul_nonneg_iff_of_pos_left hp]
    rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hz, Real.sq_sqrt hd] at hs
    linarith only [hs]
  linarith only [h, mul_le_mul_of_nonneg_left hw hb.le]

section Laws

variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Γ}
  {t m : Ω → ℝ} {s w w' : Γ → ℝ} {δ J : ℝ}

private lemma integral_strict {f : Ω → ℝ} (hi : Integrable f μ) (h : ∀ᵐ i ∂μ, 0 < f i) :
    0 < ∫ i, f i ∂μ := by
  have hn : 0 ≤ᵐ[μ] f := h.mono fun _ hi => hi.le
  refine (integral_nonneg_of_ae hn).lt_of_ne fun he => ?_
  obtain ⟨i, hpos, heq⟩ := (h.and ((integral_eq_zero_iff_of_nonneg_ae hn hi).mp he.symm)).exists
  exact hpos.ne' heq

/-- Expansion using the two equal pairs of moments. -/
private lemma interior_mean (ht : ∀ᵐ i ∂μ, t i ∈ Set.Icc (-2 : ℝ) 2)
    (it : Integrable t μ) (itt : Integrable (fun i => t i ^ 2) μ)
    (im : Integrable m μ) (imm : Integrable (fun i => m i ^ 2) μ)
    (hD : ∫ i, t i - row13C ∂μ = δ) (hm : ∫ i, m i ∂μ = δ)
    (hmD : ∫ i, m i * (t i - row13C) ∂μ = J) (hmm : ∫ i, m i ^ 2 ∂μ = J) :
    Integrable (fun i => ![1, m i] ⬝ᵥ row13K (t i) *ᵥ ![1, m i]) μ ∧
    (∫ i, ![1, m i] ⬝ᵥ row13K (t i) *ᵥ ![1, m i] ∂μ) =
      row13A * ((1 - row13C^2 + 3*row13C*δ) / 4) +
      2 * row13X * ((1 - row13C^2)*δ/4 + 3*row13C*J/4) - row13Alpha*δ -
      row13Pen * (row13C * ((∫ i, t i ^ 2 ∂μ) - row13C^2)) +
      row13Theta * (6 * (row13C^3 + (2*row13C-1)*row13C*δ)) := by
  let c := row13C
  let a := row13A * (1-c^2) / 4 + 6 * row13Theta * c^3
  let b := 3*c*row13A/4 + row13X*(1-c^2)/2 - row13Alpha + 6*row13Theta*(2*c-1)*c
  let e := 3*c*row13X/2 + 2*row13VParam
  have hexp (t m : ℝ) : ![1, m] ⬝ᵥ row13K t *ᵥ ![1, m] =
      a + b * (t-c) + (-row13Pen*c) * (t^2-c^2) + 2*row13U * ((t-c)-m) +
        e * (m * (t-c)) + (-2*row13VParam) * m^2 := by
    rw [row13K, twoCopiesK_quad, twoCopiesKScalar]
    unfold a b e c
    ring
  have iD : Integrable (fun i => t i - c) μ := it.sub (integrable_const _)
  have imD : Integrable (fun i => m i * (t i - c)) μ := by
    refine im.mul_bdd (c := 3) iD.aestronglyMeasurable (ht.mono fun i h => ?_)
    rw [Real.norm_eq_abs, abs_le]
    obtain ⟨hl, hu, _⟩ := row13_params_valid
    unfold c
    constructor <;> linarith only [h.1, h.2, hl, hu]
  have i₀ := integrable_const (μ := μ) a
  have i₁ := iD.const_mul b
  have i₂ := (itt.sub' (integrable_const (c^2))).const_mul (-row13Pen*c)
  have i₃ := (iD.sub' im).const_mul (2*row13U)
  have i₄ := imD.const_mul e
  have i₅ := imm.const_mul (-2*row13VParam)
  have j₁ := i₀.fun_add i₁
  have j₂ := j₁.fun_add i₂
  have j₃ := j₂.fun_add i₃
  have j₄ := j₃.fun_add i₄
  simp_rw [hexp]
  refine ⟨j₄.fun_add i₅, ?_⟩
  rw [integral_add j₄ i₅, integral_add j₃ i₄, integral_add j₂ i₃, integral_add j₁ i₂,
    integral_add i₀ i₁]
  simp only [integral_const_mul, integral_sub itt (integrable_const _), integral_sub iD im,
    integral_const, probReal_univ, one_smul, c, hD, hm, hmD, hmm]
  unfold a b e c
  ring

/-- Row 13 forcing for joint laws of the interior and exterior rows.
Only the interior measure needs normalization. The cubic lower bound is used once.
The last hypothesis is the combined energy from the path and projection tests. -/
theorem row13_outer_contradiction {C₃ : ℝ}
    (ht : ∀ᵐ i ∂μ, t i ∈ Set.Icc (-2 : ℝ) 2)
    (it : Integrable t μ) (im : Integrable m μ) (imm : Integrable (fun i => m i ^ 2) μ)
    (ii : Integrable (fun i =>
      row13Energy (t i) ![1, t i - row13C, row13C, row13C * m i]) μ)
    (hD : ∫ i, t i - row13C ∂μ = δ) (hm : ∫ i, m i ∂μ = δ)
    (hmD : ∫ i, m i * (t i - row13C) ∂μ = J) (hmm : ∫ i, m i ^ 2 ∂μ = J) (hd : 0 ≤ δ)
    (hcubic : 6 * (row13C ^ 3 + (2 * row13C - 1) * row13C * δ) ≤ C₃)
    (hs : ∀ᵐ j ∂ν, s j ∈ Set.Icc (-2 : ℝ) 2)
    (iww : Integrable (fun j => w j ^ 2) ν) (iww' : Integrable (fun j => w j * w' j) ν)
    (isww : Integrable (fun j => s j * w j ^ 2) ν)
    (ie : Integrable (fun j => row13Energy (s j) ![0, 0, w j, w' j]) ν)
    (hww : ∫ j, w j ^ 2 ∂ν = (1 - row13C ^ 2 + 3 * row13C * δ) / 4)
    (hww' : ∫ j, w j * w' j ∂ν = (1 - row13C ^ 2) * δ / 4 + 3 * row13C * J / 4)
    (hw : -3 / 4 * row13C * (1 - row13C) * δ -
      1 / 4 * Real.sqrt (row13C * δ * ((∫ i, t i ^ 2 ∂μ) - row13C ^ 2)) ≤
      ∫ j, s j * w j ^ 2 ∂ν)
    (htotal : (∫ i, row13Energy (t i) ![1, t i - row13C, row13C, row13C * m i] ∂μ) +
      (∫ j, row13Energy (s j) ![0, 0, w j, w' j] ∂ν) + row13Theta * C₃ ≤ 0) : False := by
  have itt : Integrable (fun i => t i ^ 2) μ := by
    simp only [sq]
    refine it.mul_bdd (c := 2) it.aestronglyMeasurable (ht.mono fun i h => ?_)
    exact Real.norm_eq_abs _ ▸ abs_le.mpr h
  obtain ⟨hl, _, hθ, hb, hp, hdisc⟩ := row13_params_valid
  have hc : 0 ≤ row13C := by linarith only [hl]
  have hz : 0 ≤ row13C * ((∫ i, t i ^ 2 ∂μ) - row13C^2) := by
    apply mul_nonneg hc
    have iD : Integrable (fun i => t i - row13C) μ := it.sub (integrable_const _)
    have h := integral_mono ((iD.const_mul (2*row13C)).fun_add
      (integrable_const (row13C^2))) itt (fun i => by
        dsimp
        nlinarith only [sq_nonneg (t i - row13C)])
    rw [integral_add (iD.const_mul _) (integrable_const _), integral_const_mul,
      hD, integral_const, probReal_univ, one_smul] at h
    linarith only [h, mul_nonneg hc hd]
  rw [mul_comm row13C δ, mul_assoc δ] at hw
  have hpay := pay_exterior hp hb hd hz hdisc hw
  obtain ⟨ik, hk⟩ := interior_mean ht it itt im imm hD hm hmD hmm
  have hi := integral_strict (ii.fun_add ik) (ht.mono fun i h => row13_interior_energy h (m i))
  rw [integral_add ii ik, hk] at hi
  have ia := iww.const_mul row13A
  have ib := isww.const_mul row13Beta
  have ix := iww'.const_mul (2*row13X)
  have he := integral_mono_ae ((ia.fun_add ib).fun_add ix) ie
    (hs.mono fun j h => row13_exterior_energy h (w j) (w' j))
  rw [integral_add (ia.fun_add ib) ix, integral_add ia ib, integral_const_mul,
    integral_const_mul, integral_const_mul, hww, hww'] at he
  linarith only [hi, he, hpay, mul_le_mul_of_nonneg_left hcubic hθ, htotal]

end Laws

end

end Paley.Higher
