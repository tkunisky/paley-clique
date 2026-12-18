/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The degree-eight inner branch certificate

Test 1 of `lem:branch` in the verification certificate, using the verification certificate.
The separator has 22 coordinates. The recurrence acts on the root and three copies of it.
The integer tests use exact inputs, so no allowance for input rounding is necessary.
-/

open Matrix

public section

namespace Paley.Tree

variable {n : ℕ}

section Bounds

private lemma self_nonneg (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private lemma dot_sq (u v : Fin n → ℝ) : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

/-- Schur's bound on the squared Euclidean norm, including the empty matrix. -/
theorem mulVec_sq_le_of_abs_sums (M : Matrix (Fin n) (Fin n) ℝ) {R C : ℝ}
    (hr : ∀ i, ∑ j, |M i j| ≤ R) (hc : ∀ j, ∑ i, |M i j| ≤ C) (v : Fin n → ℝ) :
    (M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≤ R * C * (v ⬝ᵥ v) := by
  rcases isEmpty_or_nonempty (Fin n) with h | hk
  · simp [dotProduct]
  obtain ⟨k⟩ := hk
  have hR : 0 ≤ R := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (hr k)
  calc
    _ ≤ ∑ i, R * ∑ j, |M i j| * (v j * v j) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← sq, mulVec, dotProduct]
      have hn : ∀ j ∈ Finset.univ, 0 ≤ |M i j| * (v j * v j) :=
        fun j _ => mul_nonneg (abs_nonneg _) (mul_self_nonneg _)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hr i) (Finset.sum_nonneg hn))
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => abs_nonneg _) hn
      intro j _
      rw [mul_pow, ← mul_assoc, ← sq, sq_abs, sq (v j)]
    _ = R * ∑ j, (∑ i, |M i j|) * (v j * v j) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ R * (C * (v ⬝ᵥ v)) := by
      rw [dotProduct, Finset.mul_sum _ _ C]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hc j) (mul_self_nonneg _)) hR
    _ = _ := (mul_assoc ..).symm

private lemma quad_abs (M : Matrix (Fin n) (Fin n) ℝ) {R : ℝ}
    (hr : ∀ i, ∑ j, |M i j| ≤ R) (hc : ∀ j, ∑ i, |M i j| ≤ R) (v : Fin n → ℝ) :
    |v ⬝ᵥ M *ᵥ v| ≤ R * (v ⬝ᵥ v) := by
  rcases isEmpty_or_nonempty (Fin n) with h | hk
  · simp [dotProduct]
  obtain ⟨k⟩ := hk
  have hR : 0 ≤ R := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (hr k)
  apply abs_le_of_sq_le_sq _ (mul_nonneg hR (self_nonneg _))
  refine (dot_sq _ _).trans ?_
  exact (mul_le_mul_of_nonneg_left (mulVec_sq_le_of_abs_sums M hr hc v)
    (self_nonneg v)).trans_eq (by ring)

/-- A symmetric residual needs only a row bound. -/
theorem abs_quad_le_of_row_sums {M : Matrix (Fin n) (Fin n) ℝ} (hs : M.IsSymm) {R : ℝ}
    (hr : ∀ i, ∑ j, |M i j| ≤ R) (v : Fin n → ℝ) :
    |v ⬝ᵥ M *ᵥ v| ≤ R * (v ⬝ᵥ v) := by
  apply quad_abs M hr _ v
  intro j
  simpa only [fun i => hs.apply i j] using hr j

variable {A L W : Matrix (Fin n) (Fin n) ℝ} {η R C res : ℝ}

/-- Pair the approximate right inverse with `v` and apply Cauchy-Schwarz to
`⟨Lᵀv, Wv⟩`. This avoids square roots and any assumption of triangularity. -/
theorem cholesky_residual_lower_bound (hs : A.IsSymm) (hη : η < 1)
    (hR : 0 < R) (hC : 0 < C)
    (her : ∀ i, ∑ j, |(L * W - 1) i j| ≤ η) (hec : ∀ j, ∑ i, |(L * W - 1) i j| ≤ η)
    (hwr : ∀ i, ∑ j, |W i j| ≤ R) (hwc : ∀ j, ∑ i, |W i j| ≤ C)
    (ha : ∀ i, ∑ j, |(A - L * Lᵀ) i j| ≤ res) (v : Fin n → ℝ) :
    ((1 - η) ^ 2 / (R * C) - res) * (v ⬝ᵥ v) ≤ v ⬝ᵥ A *ᵥ v := by
  by_cases hv : v = 0
  · simp [hv]
  have hp : 0 < v ⬝ᵥ v := by simpa using dotProduct_self_star_pos_iff.mpr hv
  have he := (abs_le.mp (quad_abs _ her hec v)).1
  rw [sub_mulVec, one_mulVec, dotProduct_sub, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose] at he
  have hlo : (1 - η) * (v ⬝ᵥ v) ≤ (Lᵀ *ᵥ v) ⬝ᵥ (W *ᵥ v) := by linarith
  have hsq := (pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hη.le) hp.le) hlo 2).trans
    ((dot_sq _ _).trans (mul_le_mul_of_nonneg_left
      (mulVec_sq_le_of_abs_sums W hwr hwc v) (self_nonneg _)))
  have hL : (1 - η) ^ 2 / (R * C) * (v ⬝ᵥ v) ≤ (Lᵀ *ᵥ v) ⬝ᵥ (Lᵀ *ᵥ v) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hR hC)]
    apply le_of_mul_le_mul_right _ hp
    linarith only [hsq]
  have hE := (abs_le.mp (abs_quad_le_of_row_sums
    (hs.sub (isSymm_mul_transpose_self L)) ha v)).1
  rw [sub_mulVec, dotProduct_sub, ← mulVec_mulVec, dotProduct_mulVec v L,
    ← mulVec_transpose] at hE
  linarith only [hL, hE]

/-- Strict positivity from a factor, a right inverse witness and two residuals. -/
theorem posDef_of_cholesky_residual (hs : A.IsSymm) (_hη₀ : 0 ≤ η) (hη : η < 1)
    (hR : 0 < R) (hC : 0 < C) (_hres : 0 ≤ res)
    (her : ∀ i, ∑ j, |(L * W - 1) i j| ≤ η) (hec : ∀ j, ∑ i, |(L * W - 1) i j| ≤ η)
    (hwr : ∀ i, ∑ j, |W i j| ≤ R) (hwc : ∀ j, ∑ i, |W i j| ≤ C)
    (ha : ∀ i, ∑ j, |(A - L * Lᵀ) i j| ≤ res)
    (hlt : res < (1 - η) ^ 2 / (R * C)) : A.PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hs)
  intro v hv
  rw [star_trivial]
  exact (mul_pos (sub_pos.mpr hlt) (by simpa using dotProduct_self_star_pos_iff.mpr hv)).trans_le
    (cholesky_residual_lower_bound hs hη hR hC her hec hwr hwc ha v)

end Bounds

/-! ## Integer verification

The functions below are read on the first `n` rows and columns. Recursion on the length
keeps the finite sums independent of proof arguments during kernel reduction.
-/

namespace Cholesky

/-- A square integer table, indexed from zero. -/
abbrev Table := ℕ → ℕ → ℤ

/-- Interpret the leading square at the specified denominator. -/
@[expose] noncomputable def scaled (n : ℕ) (A : Table) (d : ℤ) :
    Matrix (Fin n) (Fin n) ℝ := of fun i j => (A i.val j.val : ℝ) / d

/-- Sum the first `n` entries. -/
@[expose] def total (n : ℕ) (f : ℕ → ℤ) : ℤ :=
  Nat.rec 0 (fun i s => s + f i) n

/-- Check a predicate on the first `n` indices. -/
@[expose] def every (n : ℕ) (p : ℕ → Bool) : Bool :=
  Nat.rec true (fun i b => b && p i) n

/-- Row bound after taking absolute values. -/
@[expose] def rowOK (n : ℕ) (A : Table) (r : ℤ) (i : ℕ) : Bool :=
  decide (total n (fun j => (A i j).natAbs) ≤ r)

/-- Only the lower triangles of the two witnesses are used. -/
@[expose] def lower (L : Table) : Table := fun i j => if j ≤ i then L i j else 0

/-- Numerator of `LW - I` when both factors have denominator `f`. -/
@[expose] def defect (L W : Table) (f : ℤ) : Table := fun i j =>
  total (i + 1 - j) (fun k => L i (j + k) * W (j + k) j) -
    (if i = j then f * f else 0)

/-- Numerator of the residual at denominator `d f²`. -/
@[expose] def residual (A L : Table) (d f : ℤ) : Table := fun i j =>
  f * f * A i j - d * total (min i j + 1) (fun k => L i k * L j k)

/-- All checks at index `i`, grouped to allow independent kernel reductions. -/
@[expose] def checkRow (n : ℕ) (A L W : Table) (d f e r c s : ℤ) (i : ℕ) : Bool :=
  (every n fun j => decide (A j i = A i j)) &&
  rowOK n (lower W) r i && rowOK n (flip (lower W)) c i &&
  rowOK n (defect L W f) e i && rowOK n (flip (defect L W f)) e i &&
  rowOK n (residual A L d f) s i

end Cholesky

open Cholesky

/-- Division-free test for `A/d`. Use the lower triangles of `L,W` at denominator `f`.
The bounds `e,r,c,s` control the defect, inverse rows, inverse columns and residual
on the integer scale. The resulting lower bound before the residual is subtracted is
`(f² - e)² / (f² r c)` and the residual costs at most `s / (d f²)`.
Products are formed only to fixed depth, independently of the matrix size. -/
@[expose] def checkCholeskyResidual (n : ℕ) (A L W : Table) (d f e r c s : ℤ) : Bool :=
  decide (0 < d ∧ 0 < f ∧ 0 ≤ e ∧ e < f * f ∧ 0 < r ∧ 0 < c ∧ 0 ≤ s ∧
    s * r * c < d * (f * f - e) ^ 2) &&
  every n (checkRow n A L W d f e r c s)

namespace Cholesky

private lemma total_cast (f : ℕ → ℤ) :
    (total n f : ℝ) = ∑ i : Fin n, (f i.val : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (f i : ℝ))]
  induction n with
  | zero => simp [total]
  | succ n ih =>
    change ((total n f + f n : ℤ) : ℝ) = _
    rw [Int.cast_add, ih, Finset.sum_range_succ]

private lemma every_spec {p : ℕ → Bool} (h : every n p = true) (i : Fin n) :
    p i.val = true := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    change (every n p && p n) = true at h
    obtain ⟨ha, hb⟩ := Bool.and_eq_true _ _ |>.mp h
    rcases Nat.lt_succ_iff_lt_or_eq.mp i.isLt with hi | hi
    · exact ih ha ⟨i.val, hi⟩
    · rwa [hi]

private lemma scaled_rows {A : Table} {d r : ℤ} (hd : 0 < d)
    (h : ∀ i : Fin n, rowOK n A r i.val = true)
    (i : Fin n) : ∑ j, |scaled n A d i j| ≤ (r : ℝ) / d := by
  have hi : total n (fun j => (A i.val j).natAbs) ≤ r :=
    of_decide_eq_true (h i)
  have hr : (total n (fun j => (A i.val j).natAbs) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hi
  rw [total_cast] at hr
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  simp only [scaled, of_apply, abs_div, abs_of_pos hd', ← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ hd'.le
  simpa using hr

private lemma scaled_cols {A : Table} {d r : ℤ} (hd : 0 < d)
    (h : ∀ i : Fin n, rowOK n (flip A) r i.val = true) (j : Fin n) :
    ∑ i, |scaled n A d i j| ≤ (r : ℝ) / d :=
  scaled_rows hd h j

private lemma scaled_mul (A B : Table) (f : ℤ) (i j : Fin n) :
    (scaled n A f * scaled n B f) i j =
      (total n (fun k => A i.val k * B k j.val) : ℝ) / ((f : ℝ) * f) := by
  rw [Matrix.mul_apply, total_cast]
  simp only [scaled, of_apply, div_mul_div_comm, Int.cast_mul, Finset.sum_div]

private lemma total_range (f : ℕ → ℤ) : total n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    change total n f + f n = _
    rw [ih, Finset.sum_range_succ]

private lemma trim (f : ℕ → ℤ) (a b : ℕ) (hb : b ≤ n)
    (h : ∀ k, k < a ∨ b ≤ k → f k = 0) :
    total n f = total (b - a) (fun k => f (a + k)) := by
  rw [total_range, total_range, ← Finset.sum_Ico_eq_sum_range]
  symm
  apply Finset.sum_subset
  · intro k hk
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hk).2.trans_le hb)
  · intro k _ hk
    simp only [Finset.mem_Ico] at hk
    exact h k (by omega)

private lemma defect_total (L W : Table) (i j : Fin n) :
    total n (fun k => lower L i.val k * lower W k j.val) =
      total (i.val + 1 - j.val) (fun k => L i.val (j.val + k) * W (j.val + k) j.val) := by
  rw [trim _ j.val (i.val + 1) i.isLt, total_range, total_range]
  · apply Finset.sum_congr rfl
    intro k hk
    have := Finset.mem_range.mp hk
    simp [lower, show j.val + k ≤ i.val by omega]
  · rintro k (hk | hk)
    · simp [lower, not_le.mpr hk]
    · simp [lower, show ¬ k ≤ i.val by omega]

private lemma residual_total (L : Table) (i j : Fin n) :
    total n (fun k => lower L i.val k * lower L j.val k) =
      total (min i.val j.val + 1) (fun k => L i.val k * L j.val k) := by
  rw [trim _ 0 (min i.val j.val + 1) (by omega), Nat.sub_zero, total_range, total_range]
  · apply Finset.sum_congr rfl
    intro k hk
    have := Finset.mem_range.mp hk
    simp [lower, show k ≤ i.val by omega, show k ≤ j.val by omega]
  · intro k hk
    by_cases hi : k ≤ i.val
    · simp [lower, show ¬ k ≤ j.val by omega]
    · simp [lower, hi]

private lemma scaled_defect (L W : Table) {f : ℤ} (hf : 0 < f) :
    scaled n (defect L W f) (f * f) = scaled n (lower L) f * scaled n (lower W) f - 1 := by
  ext i j
  rw [Matrix.sub_apply, scaled_mul, defect_total, Matrix.one_apply]
  have hf' : 0 < (f : ℝ) := by exact_mod_cast hf
  by_cases h : i = j
  · subst j
    simp [scaled, defect, sub_div, hf'.ne']
  · simp [scaled, defect, h, show i.val ≠ j.val from fun he => h (Fin.ext he)]

private lemma scaled_residual (A L : Table) {d f : ℤ} (hd : 0 < d) (hf : 0 < f) :
    scaled n (residual A L d f) (d * (f * f)) =
      scaled n A d - scaled n (lower L) f * (scaled n (lower L) f)ᵀ := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hf' : 0 < (f : ℝ) := by exact_mod_cast hf
  ext i j
  change _ = scaled n A d i j - (scaled n (lower L) f * scaled n (flip (lower L)) f) i j
  rw [scaled_mul]
  simp only [scaled, of_apply, residual, flip, Int.cast_mul, Int.cast_sub]
  rw [residual_total]
  field_simp

private lemma margin {d f e r c s : ℝ} (hd : 0 < d) (hf : 0 < f)
    (hr : 0 < r) (hc : 0 < c) (h : s * r * c < d * (f * f - e) ^ 2) :
    s / (d * (f * f)) < (1 - e / (f * f)) ^ 2 / (r / f * (c / f)) := by
  field_simp
  linarith only [h]

end Cholesky

/-- The integer test certifies strict positivity of the exact real matrix. -/
theorem checkCholeskyResidual_sound {A L W : Table} {d f e r c s : ℤ}
    (h : checkCholeskyResidual n A L W d f e r c s = true) :
    (scaled n A d).PosDef := by
  simp only [checkCholeskyResidual, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hd, hf, he, hef, hr, hc, hs, hm⟩, hrows⟩ := h
  have allRows := every_spec hrows
  simp only [checkRow, Bool.and_eq_true, forall_and] at allRows
  obtain ⟨⟨⟨⟨⟨sym, wr⟩, wc⟩, er⟩, ec⟩, ar⟩ := allRows
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hf' : 0 < (f : ℝ) := by exact_mod_cast hf
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hc' : 0 < (c : ℝ) := by exact_mod_cast hc
  have he' : 0 ≤ (e : ℝ) := by exact_mod_cast he
  have hs' : 0 ≤ (s : ℝ) := by exact_mod_cast hs
  have hff := mul_pos hf hf
  refine posDef_of_cholesky_residual (L := scaled n (lower L) f) (W := scaled n (lower W) f)
    (η := (e : ℝ) / ↑(f * f)) (res := (s : ℝ) / ↑(d * (f * f)))
    (IsSymm.ext ?_) (by positivity) ?_ (div_pos hr' hf') (div_pos hc' hf')
    (by positivity) ?_ ?_ (scaled_rows hf wr) (scaled_cols hf wc) ?_ ?_
  · intro i j
    have hij : A j.val i.val = A i.val j.val :=
      of_decide_eq_true (every_spec (sym i) j)
    simp only [scaled, of_apply, hij]
  · exact (div_lt_one (by positivity)).mpr (by exact_mod_cast hef)
  · rw [← scaled_defect L W hf]
    exact scaled_rows hff er
  · rw [← scaled_defect L W hf]
    exact scaled_cols hff ec
  · rw [← scaled_residual A L hd hf]
    exact scaled_rows (mul_pos hd hff) ar
  · push_cast
    exact margin hd' hf' hr' hc' (by exact_mod_cast hm)

/-! ## The parameters of the verification certificate -/

namespace Degree8

@[expose] def b : ℚ := 304394134121 / 500000000000
@[expose] def lam : ℚ := 3637 / 200000000000
@[expose] def gam : ℚ := 6939214913 / 500000000000
@[expose] def eta : ℚ := 92075206593 / 1000000000000
@[expose] def m0 : ℚ := 807841367609 / 200000000000
@[expose] def m1 : ℚ := 25661391941 / 500000000000
@[expose] def m2 : ℚ := 638697983 / 50000000000
@[expose] def z : ℚ := 393460531393 / 1000000000000

@[expose] def b' : ℚ :=
  121757653648400000000000000000000000 / 206848752824056293112405161912781241
@[expose] def lam' : ℚ :=
  2922533607749785816266433105282162 / 206848752824056293112405161912781241
@[expose] def z' : ℚ :=
  296975081854929045746730498048248675 / 827395011296225172449620647651124964
@[expose] def delta : ℚ := 1 / 500000

@[expose] def d : ℕ → ℚ
  | 0 => 14514085047400000000000000000000000 / 206848752824056293112405161912781241
  | 1 => 1980320507800000000000000000000000 / 206848752824056293112405161912781241
  | 2 => 4402002887400000000000000000000000 / 206848752824056293112405161912781241
  | 3 => 614078672400000000000000000000000 / 206848752824056293112405161912781241
  | 4 => 45021962000000000000000000000000 / 12167573695532723124259127171340073
  | 5 => 163384929000000000000000000000000 / 206848752824056293112405161912781241
  | 6 => 138637383800000000000000000000000 / 206848752824056293112405161912781241
  | 7 => 44739091800000000000000000000000 / 206848752824056293112405161912781241
  | 8 => 3087860800000000000000000000000 / 12167573695532723124259127171340073
  | _ => 0

/-- Factor relating the inner parameters to the outer precision. -/
@[expose] def r : ℚ := 1 + eta ^ 2 * m0

/-- Unscaled inner kernel. Multiply by `r` to obtain `normalized_coefficients`. -/
@[expose] def kernel : ℕ → ℚ
  | 0 => z' - d 0
  | 1 => -(lam' + d 1) / 4
  | 2 => -(3 * (1 - b') / 4 + d 2) / 12
  | k => -d k / 12

end Degree8

open Degree8

/-- Signs, the strict determinant condition, and all three precision identities. -/
theorem degree8_outer_params_valid :
    0 ≤ gam ∧ 0 < eta ∧ 0 ≤ lam ∧ 0 < m0 ∧ 0 < m2 ∧ m1 ^ 2 < m0 * m2 ∧ 0 < r ∧
    r * b' = b ∧ r * lam' = lam + eta * (gam * m0 + 2 * m1) ∧
    r * z' = z - m2 - gam * m1 - (gam ^ 2 + eta ^ 2) * m0 / 4 := by
  decide +kernel

namespace Degree8

/-- Read an integer table with implicit trailing zeros. -/
@[expose] def readTable (a : List (List ℤ)) : Table := fun i j =>
  (a[i]?.getD [])[j]?.getD 0

/-- The JSON stiffness numerators in separator order, extended by zero. -/
@[expose] def stiffness : Table := readTable [
    [268472204739, -8662461278, -8662461278, -8662461278, -34259355629, -34259355629,
     -34259355629, -256576918, -256576918, -256576918, -308388300, -308388300, -308388300,
     -65847490, -65847490, -65847490, -58808543, -58808543, -58808543, -19156378, -19156378,
     -19156378],
    [-8662461278, 257887821778, -27602767671, -27602767671, -11262759725, -37068488,
     -37068488, -34264286628, -56911, -56911, -256609302, -86, -86, -308410452, 0, 0,
     -68524710, 0, 0, -59834203, 0, 0],
    [-8662461278, -27602767671, 257887821778, -27602767671, -37068488, -11262759725,
     -37068488, -56911, -34264286628, -56911, -86, -256609302, -86, 0, -308410452, 0, 0,
     -68524710, 0, 0, -59834203, 0],
    [-8662461278, -27602767671, -27602767671, 257887821778, -37068488, -37068488,
     -11262759725, -56911, -56911, -34264286628, -86, -86, -256609302, 0, 0, -308410452, 0, 0,
     -68524710, 0, 0, -59834203],
    [-34259355629, -11262759725, -37068488, -37068488, 251107158268, -5037531, -5037531,
     -11271969105, -7009, -7009, -34264392528, -11, -11, -256678522, 0, 0, -316772643, 0, 0,
     -71728317, 0, 0],
    [-34259355629, -37068488, -11262759725, -37068488, -5037531, 251107158268, -5037531,
     -7009, -11271969105, -7009, -11, -34264392528, -11, 0, -256678522, 0, 0, -316772643, 0,
     0, -71728317, 0],
    [-34259355629, -37068488, -37068488, -11262759725, -5037531, -5037531, 251107158268,
     -7009, -7009, -11271969105, -11, -11, -34264392528, 0, 0, -256678522, 0, 0, -316772643,
     0, 0, -71728317],
    [-256576918, -34264286628, -56911, -56911, -11271969105, -7009, -7009, 251106664338, -10,
     -10, -11272080483, 0, 0, -34264489062, 0, 0, -266703024, 0, 0, -320613078, 0, 0],
    [-256576918, -56911, -34264286628, -56911, -7009, -11271969105, -7009, -10, 251106664338,
     -10, 0, -11272080483, 0, 0, -34264489062, 0, 0, -266703024, 0, 0, -320613078, 0],
    [-256576918, -56911, -56911, -34264286628, -7009, -7009, -11271969105, -10, -10,
     251106664338, 0, 0, -11272080483, 0, 0, -34264489062, 0, 0, -266703024, 0, 0, -320613078],
    [-308388300, -256609302, -86, -86, -34264392528, -11, -11, -11272080483, 0, 0,
     251105796922, 0, 0, -11272466119, 0, 0, -34309308140, 0, 0, -283869131, 0, 0],
    [-308388300, -86, -256609302, -86, -11, -34264392528, -11, 0, -11272080483, 0, 0,
     251105796922, 0, 0, -11272466119, 0, 0, -34309308140, 0, 0, -283869131, 0],
    [-308388300, -86, -86, -256609302, -11, -11, -34264392528, 0, 0, -11272080483, 0, 0,
     251105796922, 0, 0, -11272466119, 0, 0, -34309308140, 0, 0, -283869131],
    [-65847490, -308410452, 0, 0, -256678522, 0, 0, -34264489062, 0, 0, -11272466119, 0, 0,
     251105021629, 0, 0, -11312149528, 0, 0, -34324518237, 0, 0],
    [-65847490, 0, -308410452, 0, 0, -256678522, 0, 0, -34264489062, 0, 0, -11272466119, 0, 0,
     251105021629, 0, 0, -11312149528, 0, 0, -34324518237, 0],
    [-65847490, 0, 0, -308410452, 0, 0, -256678522, 0, 0, -34264489062, 0, 0, -11272466119, 0,
     0, 251105021629, 0, 0, -11312149528, 0, 0, -34324518237],
    [-58808543, -68524710, 0, 0, -316772643, 0, 0, -266703024, 0, 0, -34309308140, 0, 0,
     -11312149528, 0, 0, 246307575016, 0, 0, -13149936906, 0, 0],
    [-58808543, 0, -68524710, 0, 0, -316772643, 0, 0, -266703024, 0, 0, -34309308140, 0, 0,
     -11312149528, 0, 0, 246307575016, 0, 0, -13149936906, 0],
    [-58808543, 0, 0, -68524710, 0, 0, -316772643, 0, 0, -266703024, 0, 0, -34309308140, 0, 0,
     -11312149528, 0, 0, 246307575016, 0, 0, -13149936906],
    [-19156378, -59834203, 0, 0, -71728317, 0, 0, -320613078, 0, 0, -283869131, 0, 0,
     -34324518237, 0, 0, -13149936906, 0, 0, 245603122570, 0, 0],
    [-19156378, 0, -59834203, 0, 0, -71728317, 0, 0, -320613078, 0, 0, -283869131, 0, 0,
     -34324518237, 0, 0, -13149936906, 0, 0, 245603122570, 0],
    [-19156378, 0, 0, -59834203, 0, 0, -71728317, 0, 0, -320613078, 0, 0, -283869131, 0, 0,
     -34324518237, 0, 0, -13149936906, 0, 0, 245603122570]]

/-- Common denominator of all the exact inputs to Test 1. -/
@[expose] def den : ℤ := 620546258472168879337215485738343723000000000000

/-- Numerators of the nine inner kernel coefficients. -/
@[expose] def coeff : ℕ → ℤ
  | 0 => 179189056248996784310047873536186506250000000000
  | 1 => -3677140586662339362199824828961621500000000000
  | 2 => -17055081817285554958575967858646482687500000000
  | 3 => -153519668100000000000000000000000000000000000
  | 4 => -191343338500000000000000000000000000000000000
  | 5 => -40846232250000000000000000000000000000000000
  | 6 => -34659345950000000000000000000000000000000000
  | 7 => -11184772950000000000000000000000000000000000
  | 8 => -13123408400000000000000000000000000000000000
  | _ => 0

/-- Child number in the order of `attach`. Zero denotes the root. -/
@[expose] def child (i : ℕ) : ℕ := if i = 0 then 0 else (i - 1) / 22 + 1

/-- Separator index within the child. -/
@[expose] def slot (i : ℕ) : ℕ := (i - 1) % 22

/-- Length of the suffix after the first edge. -/
@[expose] def depth (i : ℕ) : ℕ := (slot i + 2) / 3

/-- Second letter after swapping zero with the incoming color. -/
@[expose] def second (i : ℕ) : ℕ :=
  let a := (slot i - 1) % 3 + 1
  if a = child i then 0 else a

/-- Position in the parent separator, where suffixes alternate between 0 and the child.
Index 22 denotes a vertex outside it. -/
@[expose] def parentSlot (i : ℕ) : ℕ :=
  if i = 0 then 0
  else if depth i = 0 ∨ (depth i < 7 ∧ second i = 0) then 3 * depth i + child i
  else 22

/-- Entries outside the diagonal child blocks. Paths in different children concatenate
without cancellation. Only their two initial colors may occur in the reduced word. -/
@[expose] def cross {α : Type} [Sub α] [Zero α] (K : ℕ → α) (δ : α) (i j : ℕ) : α :=
  if i = 0 then
    if j = 0 then K 0 - δ else K (1 + depth j)
  else if j = 0 then K (1 + depth i)
  else if (depth i = 0 ∨ second i = child j) ∧ (depth j = 0 ∨ second j = child i) then
    K (2 + depth i + depth j)
  else 0

/-- Test 1. Replace the three child blocks by the stiffness and subtract its restriction
to the parent separator. Index 22 in `S` must be padded with zeros. -/
@[expose] def branchEntry {α : Type} [Sub α] [Zero α] (S : ℕ → ℕ → α)
    (K : ℕ → α) (δ : α) (i j : ℕ) : α :=
  let base := if i ≠ 0 ∧ child i = child j then S (slot i) (slot j) else cross K δ i j
  base - S (parentSlot i) (parentSlot j)

/-- The integer input to the branch checker. -/
@[expose] def branchA : Table :=
  branchEntry (fun a b => (den / 1000000000000) * stiffness a b) coeff (den / 500000)

/-- Exact input stiffness, with padding to allow restriction to the parent. -/
@[expose] noncomputable def S (i j : ℕ) : ℝ := (stiffness i j : ℝ) / 1000000000000

/-- The input to the recurrence before scaling by `r`. -/
@[expose] noncomputable def branchTest : Matrix (Fin 67) (Fin 67) ℝ :=
  of fun i j => branchEntry S (fun k => (kernel k : ℝ)) (delta : ℝ) i.val j.val

/-- Entrywise check of the common denominator, including the tail beyond degree eight. -/
theorem coeff_eq (k : ℕ) : (coeff k : ℚ) / den = kernel k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => decide +kernel
  | _ + 9 => simp [coeff, kernel, d]

private lemma scaleS (i j : ℕ) :
    (((den / 1000000000000 * stiffness i j : ℤ) : ℝ) / den) = S i j := by
  rw [Int.cast_mul, mul_comm, mul_div_assoc]
  have h : ((den / 1000000000000 : ℤ) : ℝ) / den = 1 / 1000000000000 := by
    norm_num [den]
  rw [h, S, ← mul_div_assoc, mul_one]

/-- Exact agreement with the rational kernel and the stiffness in the JSON file. -/
theorem branchTest_eq : branchTest = scaled 67 branchA den := by
  have hk (k : ℕ) : (coeff k : ℝ) / den = (kernel k : ℝ) := by
    exact_mod_cast coeff_eq k
  have hd : ((den / 500000 : ℤ) : ℝ) / den = (delta : ℝ) := by norm_num [den, delta]
  ext i j
  simp only [branchTest, branchA, scaled, of_apply, branchEntry, cross]
  split_ifs <;> simp only [Int.cast_sub, sub_div, scaleS, hk, hd, Int.cast_zero, zero_div]

private def smallL : Table := readTable [
    [5181],
    [-167, 5076],
    [-167, -549, 5046],
    [-167, -549, -612, 5008],
    [-661, -244, -49, -56, 4961],
    [-661, -23, -248, -56, -92, 4960],
    [-661, -23, -25, -252, -92, -94, 4959],
    [-5, -675, -74, -83, -263, -13, -13, 4957],
    [-5, 0, -679, -83, -8, -263, -13, -13, 4957],
    [-5, 0, 0, -684, -8, -8, -263, -13, -13, 4957],
    [-6, -5, -1, -1, -692, -14, -14, -265, -3, -3, 4956],
    [-6, 0, -5, -1, -1, -692, -14, -2, -265, -3, -2, 4956],
    [-6, 0, 0, -5, -1, -1, -692, -2, -2, -265, -2, -2, 4956],
    [-1, -6, -1, -1, -6, 0, 0, -692, -2, -2, -265, -1, -1, 4956],
    [-1, 0, -6, -1, 0, -6, 0, 0, -692, -2, 0, -265, -1, 0, 4956],
    [-1, 0, 0, -6, 0, 0, -6, 0, 0, -692, 0, 0, -265, 0, 0, 4956],
    [-1, -1, 0, 0, -7, 0, 0, -6, 0, 0, -694, 0, 0, -266, 0, 0, 4907],
    [-1, 0, -1, 0, 0, -7, 0, 0, -6, 0, 0, -694, 0, 0, -266, 0, 0, 4907],
    [-1, 0, 0, -1, 0, 0, -7, 0, 0, -6, 0, 0, -694, 0, 0, -266, 0, 0, 4907],
    [0, -1, 0, 0, -2, 0, 0, -7, 0, 0, -6, 0, 0, -694, 0, 0, -307, 0, 0, 4897],
    [0, 0, -1, 0, 0, -2, 0, 0, -7, 0, 0, -6, 0, 0, -694, 0, 0, -307, 0, 0, 4897],
    [0, 0, 0, -1, 0, 0, -2, 0, 0, -7, 0, 0, -6, 0, 0, -694, 0, 0, -307, 0, 0, 4897]]

private def smallW : Table := readTable [
    [19300],
    [636, 19702],
    [709, 2145, 19819],
    [801, 2423, 2423, 19966],
    [2620, 1016, 224, 224, 20158],
    [2669, 243, 1021, 228, 376, 20162],
    [2720, 247, 247, 1025, 383, 383, 20166],
    [283, 2812, 351, 351, 1070, 55, 55, 20173],
    [284, 358, 2813, 351, 58, 1071, 55, 52, 20173],
    [285, 359, 359, 2813, 58, 58, 1071, 52, 52, 20173],
    [420, 316, 59, 59, 2873, 61, 61, 1078, 11, 11, 20178],
    [421, 59, 316, 59, 62, 2873, 61, 12, 1078, 11, 10, 20178],
    [421, 59, 59, 316, 62, 62, 2873, 12, 12, 1078, 10, 10, 20178],
    [72, 436, 57, 57, 326, 13, 13, 2876, 9, 9, 1080, 2, 2, 20178],
    [72, 57, 436, 57, 13, 326, 13, 9, 2876, 9, 2, 1080, 2, 1, 20178],
    [72, 57, 57, 436, 13, 13, 326, 9, 9, 2876, 2, 2, 1080, 1, 1, 20178],
    [72, 79, 13, 13, 452, 11, 11, 333, 2, 2, 2910, 2, 2, 1095, 0, 0, 20379],
    [72, 13, 79, 13, 11, 452, 11, 2, 333, 2, 2, 2910, 2, 0, 1095, 0, 0, 20379],
    [72, 13, 13, 79, 11, 11, 452, 2, 2, 333, 2, 2, 2910, 0, 0, 1095, 0, 0, 20379],
    [18, 76, 10, 10, 86, 3, 3, 457, 2, 2, 361, 1, 1, 2927, 0, 0, 1276, 0, 0, 20419],
    [18, 10, 76, 10, 3, 86, 3, 2, 457, 2, 1, 361, 1, 0, 2927, 0, 0, 1276, 0, 0, 20419],
    [18, 10, 10, 76, 3, 3, 86, 2, 2, 457, 1, 1, 361, 0, 0, 2927, 0, 0, 1276, 0, 0, 20419]]

set_option maxHeartbeats 4000000 in
-- Evaluate both products and all row bounds in the kernel.
private theorem smallCheck :
    checkCholeskyResidual 22 stiffness smallL smallW
      1000000000000 10000 104310
      25652 32055
      31176009200000000 = true := by
  decide +kernel


/- The two 67-by-67 witnesses are the lower triangles of the Cholesky factor of
`branchTest` and its triangular inverse, rounded at scale 10^10. To keep random access
cheap in the kernel we pack seven entries per hexadecimal literal, low bits first.
Each entry is biased by 2^47. The bit offset of (i,j) is 48 * (i(i+1)/2 + j).
The checker uses these integers only as witnesses. Neither rounding nor the packing
convention is a mathematical assumption. -/

private def pack (a : List ℕ) : ℕ :=
  a.foldr (fun x y => x + (y <<< 336)) 0

private def decode (a : ℕ) : Table := fun i j =>
  Int.ofNat ((a >>> (24 * i * (i + 1) + 48 * j)) &&& 281474976710655) - 140737488355328

private def branchL0 : ℕ := pack [
  0x7fff8cfbabfd800026cf1701800009f1bb6580001c5aa3fd80003c3e110c80000b7404b4800054e4ec35,
  0x7fff246847747fff5ed5476d7fffe2c7fb737fff8cfbabfd8000e31309b47fff5ed5476d7fffe2c7fb73,
  0x80000069d95d800000006f71800000000e6c8000000cf77b8000000592fc80000009d665800039ceff11,
  0x8000d55118987ffffff4d65180000e062d887ffff8e2e51a80003422f6837fff362837897ffffef6f5b1,
  0x7fff33d56ac17ffffff4d65180000bc0455980000a73171080003422f6837fff362837897ffffef6f5b1,
  0x800000187684800000012a05800000002692800000003488800000000a58800000000b6f80003dceb1e7,
  0x7fffca795d0e8000014460df7ffffebb71817ffffeb5a8f58000008bfc497fffffff73957fffffffeb36,
  0x7ffffeb5a8f58000d3d1ef80800001a3362380000d95d2aa7ffff745c15f800000e3893f7fff34ffe4f8,
  0x80000a79471380000c4a15ca800000e3893f7fff2e0fbcaf800000151ef88000014460df7ffffebb7181,
  0x800000001cff8000000022c28000000007498000000006b6800041ad195d7fff369e6b16800001a33623,
  0x80000002179e8000000055228000003c6cdc7fffffff9fee7ffffffff1c78000001535b980000000e00e,
  0x8000000ab6ed7fffff39f8b47fffffb21ed7800000a7625f7ffffe3bd3577fffffb97b66800000761672,
  0x8000d4d14fc37fffff912caf80000bfc29bb7ffff6b403297fffff2ddb027fff37737a6b7fffc5246567,
  0x7ffffe399ee48000000ab6ed7fffff2cab6d80000018e642800000a7625f7ffffe3bd3577fffffb97b66,
  0x80004f88df297fff3a9a5d937fffff912caf80000883072280000c8e00487fffff2ddb027fff2f00063f,
  0x7ffffff937018000089a1c2080000069c3118000000db01d8000001066f380000003709c800000032a99,
  0x7fffff8622bc7fffffe85f4e80000eddd4c080000111e2588000002b884f80001b9c98a17fffffd22b51,
  0x80000003e63f7ffffe5483777fffff89e0398000004246687fffffa7f6ec7fffffc429c9800019676aea,
  0x7ffff1b571118000037475347fff4661aab97fffc4fe261c7fffffff7e207ffffca98b247fffff46f0a1,
  0x8000e158e791800005db2ccc7ffff0ea1798]

private def branchL16 : ℕ := pack [
  0x7fffffb98c2980000003e63f7ffffe4486c58000000567158000004246687fffffa7f6ec7fffffc429c9,
  0x7fffecaaa3998000079e2e6f8000037475347fff3d3bcaaf7ffffe8c0b087fffffff7e207ffffc98937e,
  0x800000053e728000000648a480000001515e80000001368b80009cc1c1df7fff5e1be9ea800005db2ccc,
  0x80000068f64780000010aee480000a934c677fffffee71237ffffffd668c8000034ba38e8000002884a0,
  0x800000652fdd800000000e7d8000000005dd800009babae57fffffd14eec7ffffff6f279800005b3d0b9,
  0x7fffff2336c6800000022aa17fffffbc84b67fffffe9504380000023eabe7fffffaae2ef7fffffecb0b9,
  0x7fff5dd301487fffc2ca90c4800000066d597ffffe6541337fffff7ea9027ffffffc0e357ffffc02c726,
  0x7fffffaae2ef7fffffecb0b98000e6f606048000000161b77fffc9e152ce7fffddfdf0a07ffffcc8be31,
  0x7ffffffc0e357ffffbee9cdb7fffffab6bea800000022aa17fffffb8f75e80000004c27180000023eabe,
  0x7ffff2c8da1b7ffffcc8be317fff52b348547ffffc2a37fc800000066d597ffffe5164f37ffffffb9c8b,
  0x7fffff8aa32a7fffffe762f87fffffe957ea8000b81fbaaa7fff749153ac8000000161b77fffc17691e2,
  0x7ffffec867cd7fff3a7b863880000147ef34800000308cc87fffc2733e6c7ffffd0b3d147fffff9e0ef0,
  0x7ffffffefe177fffffff97997fff4a30143d800003688268800000a92ab97fff95a88f557ffff8579ad5,
  0x80000016dc227fffffe762f87fffffe957ea8000027cfb817fffffffef1f7ffffffff79c7fffff12405b,
  0x7fffff3359bc7fffffff6eb57ffffef89b3f7fffffc8ddd380000000f0017fffffb130037fffffe99dda,
  0x7fffbff704ed7fffc68784c77ffffffeea4f7ffffa633bb67ffffea459928000000f1a9e7ffffcc38c70,
  0x7fffffe762f87fffffe957ea80010e0cb6e77fffffdf05f57fffbc61f9e47fffcff5f7578000000c7393,
  0x7fffffff6eb57ffffef3ee2a7fffffe8739c80000000f0017fffffae15ff8000000194f380000016dc22,
  0x7ffffcbe33457ffffffeea4f7ffffa496a727fffff2982148000000f1a9e7ffffcacec5e7fffffc1b282,
  0x80010a30d3d37fffd282a0a47fffffdf05f57fffb0e1c3937fffe718b2818000000c73937fffaa04d3e8,
  0x8000000308db7ffffffff0207fffffeec2eb7fffffcb651d7ffff85999e77ffffe85e76780000b7404b4,
  0x800009a0a32f800001c6798a80000005a4b87fffff145ac97fffffc1ff46800000042f87800001e88b09,
  0x7fffffff05aa80000e9723908000073744068000000095d77ffffff556bd7ffffff2562f80000039e43c,
  0x7fffffd0f3c980004ecd87ff80001468692c7fff8cfbabfd800038086861800006165a788000052035ba,
  0x7ffffd575d7a7fffff7e83767fffffe7146e7ffffc05c0aa7fffff5845157ffffff59f2c800000799899,
  0x80000000bafc7ffff5a2f6b97ffffbc55f7e7fffffa165d27fffeb405ee77ffffbf298d080000004f300,
  0x8001061c768b7fffffa3e5177fffec255cfb7fffef3e92207ffffffcfefa7fffda1a43b87fffed2780dc,
  0x7ffffffcd0608000000394ca7fffffbdf4ac7ffffff773d27fffeca7dcde7ffffad3f65180001c5aa3fd,
  0x7fffffd544677ffffff7b6f98000000159858000000a6dbb80000001a857800000052c847fffffea7ac9,
  0x8000000002d27fffffdcc0df7fffffee7a917ffffffffeab800000275d428000000fef5980000001af93,
  0x800015dde8797fff8cfbabfd80001c10f51f7fffed3a6cdd800007fd1f0680000003fd43800000035d8b,
  0x7ffffff008a8800005cce617800000dbd5f77fffffec52d0800001b53b1080000038965a80004e6dd3df,
  0x800003da917380000070fa9e80001bdd67638000056710367ffffff207ff8000020001df800000516181,
  0x800017a4d9da800013f237b280000002925580003003e486800017de58bc7fffffff9122800009852162,
  0x8000012c02e97ffffe60dee97ffffef6f5b18000395c6cd97fff1c2ad0837fff9d5545267fffd2ca3334,
  0x8000010ad5817ffffff038b37ffff335816b7ffffe0e7cba8000000959ec8000005f1b6d7ffffffee7fd,
  0x800000e2f4c28000005a83277ffffe730f527fffbd3554f57ffff30601387fffffdba8f2800006b6c249,
  0x7fff5c2a81067fffd60867927fffdc984b7980000006d9ec7fff9adb9fc37fffcdb7a3a77ffffffbea12,
  0x7ffffff9494c7ffffffe373480000009d6658000c516806c800017eb6b108000104a891b7fffd291ad67,
  0x7fffffffff1d8000000001e0800000000a1e8000000001808000000001347fffffffe8a07ffffffffcfa,
  0x800000000c7b80000000050d8000000002b6800000004cd0800000000ee58000000000a97ffffffffa6f,
  0x80000004c557800000003afc8000000031c27ffffffffff8800000007e8e800000003ee9800000000005,
  0x8000003263977ffffef6f5b180000069d95c7ffffffff54080000000701c800000096c937ffffff9c3ce,
  0x7fffffffdb358000000d5dbd80000001fa957fffffffd2a980000003ef89800000008266800000b4ba87,
  0x80000008e1688000000104588000004035ed8000000c73137fffffffdfd0800000049bd980000000bb88,
  0x800000367bf18000002df68f8000000005ed8000006ea4f080000037006f7fffffffff0180000015f006,
  0x80003d3068be7fffffeb6e657fff466eeee48000012ac06d80003e4e52d97fffff19d4d67fff26de74b9,
  0x7fffff98dc738000000215717fffffd8c4c87fffffef8cc8800000fab8277fffffdb6dda7ffffeb5a8f5,
  0x7ffff2cddba57ffffd70109480000000304b7fffffc321997fffffeff8857ffffffd0e247ffffd65181b,
  0x7fffffffa0307fffea00657e7ffff51048c17fffffffde977ffffccf58027ffffeb464b87fffffbec8b8,
  0x7fffec435aff7fff39af3ff97fffdacdb0987fffca21428d80000a44d6e07ffff595b47e7ffff7367d72,
  0x7ffffffffffb7ffffffff8347ffffffffddc800000000b6f8000d1457a55800011bcedbe800000dec513,
  0x7fffffffffde7ffffffffffb8000000000027fffffffffa17ffffffffff28000000000027fffffffffda,
  0x8000000000007fffffffff687fffffffffc27ffffffffff97ffffffffe437fffffffffaa800000000001,
  0x800000000195800000000b907ffffffffe877ffffffffec28000000000007ffffffffd027ffffffffe83,
  0x8000008bfb338000000115737fffffff770780000018767b7fffffffdc2a800000012b82800000004446]

private def branchL32 : ℕ := pack [
  0x8000000277647fffffffc77d80000004e7c580000000a286800000e141868000003ecdc07ffffeb5a8f5,
  0x8000005007d98000000f844c7fffffffd7e180000005be8980000000e9bc7fffffffd22580000010a8c7,
  0x80000000076380000089e78a800000448d867ffffffffec28000001b57ae8000000b118680000001447d,
  0x800018a9e0d27fff2c3f8a2d800001ee3df17fffff4fb2ef7ffffe7b6fab80000043e864800000394991,
  0x7fffffb9158f7fffffb97b6680004198452a8000033154ef7fff397e6589800005fcbbba800000e91a3f,
  0x7ffffffd279c7ffffda4645a7fffffa1e02d80000001b7e28000000847777ffffffd66c780000045b12d,
  0x7fffffe21dbf7fffffb8fc1f7ffff3c043867ffffd9f52667ffffffa543d80000105912780000028db3b,
  0x7ffff80530de7ffff944a2398000000106807fffed2ec9a37ffff6a537f97fffffff57597fffffb69096,
  0x7fff3ccaab3f7fffffffc8947fffb43386ff800002d2f8b87ffff9f0f4c67ffffa0202bd800007ff2728,
  0x7ffffffffb6d7ffffffffeb98000000006b68000d20c17f580000d8652147fffff4507627ffff1f09ffe,
  0x7ffffffffffb8000000000017fffffffffa97ffffffffff38000000000017fffffffffe67ffffffffffd,
  0x7fffffffff727fffffffffc67ffffffffff97ffffffffe607fffffffffaf8000000000017fffffffffe2,
  0x8000000008a37ffffffffe9f7ffffffffed68000000000007ffffffffd337ffffffffe9c800000000000,
  0x80000000ccba7fffffffa2a88000001535b27fffffffe5ee80000000e150800000002f2a800000000393,
  0x8000003015e98000000d68227fffffb97b6680000076165d7fffffffbe728000000218188000003c6bba,
  0x8000000031e57ffffffff636800000038e688000000086c97ffffffff3f0800000010c128000000022b2,
  0x80000005d63a800000025ce080000000454580000011158f800000034ff87ffffffff7708000000139eb,
  0x7ffffe1165708000000e7f108000000c3aac8000000001948000001d70478000000ea2507fffffffffbc,
  0x80001117fa1e7fff2cd515798000000aa6177ffffe84ddda7fffff0d5403800000de580a7fffffd9cdd2,
  0x7ffffff02a297fffffc429c980004c7ace777fffff27a9b27fff3c01c4fa80000769ba8a7fffff0f0dbe,
  0x7fffffff52e07fffff528e6b7fffffe6241380000000a1017fffffebe55e7ffffff9178a8000002fc654,
  0x7fffff7c33707ffffff122c27ffffc9fdc6e7fffff586577800000010f9d7fffffb9fbdd7ffffff44dac,
  0x7ffffd0c8f2b7ffffd82afb97fffffffab897ffffa19c8a57ffffd113fc0800000000ef27ffffebaa558,
  0x7ffffdf9d6298000000261ce7ffffb6cee2b7fffff7fccb37ffffdf21adf7ffffda2db5c800002bbe499,
  0x8000e0f560d07ffff0e7d5dd8000036a7a4a7fffefed12057fff46f9aabf800000778e227fffc2b56cb4,
  0x7ffffffff9f380000000008b7ffffffff3f77ffffffffe717ffffffdd7437fffffff65e4800000032a99,
  0x7fffffff3b9e7fffffffd9ed8000000000627ffffffff1e87ffffffffdc28000000000717fffffffd71f,
  0x7fffffffffee7ffffffead9b7fffffff57c98000000000037fffffffbce87fffffffe4d77ffffffffce4,
  0x7ffffff3b22e8000006a5b4080000016421d80000001b0b08000000413ff7fffffff595e7fffffff736d,
  0x80000eddc24f7fffffde909b800001121fb780001b9c0aa2800000622deb7fffffd37b038000089a1902,
  0x800000001d7080000028cd5b8000000b60467fffffc429c9800019651a03800000a859597fffff7fac02,
  0x800000010a5e800000002a567ffffffff7b280000003048280000000725e7ffffffff5c380000000e377,
  0x7fffffffffc680000004f3e7800000020141800000003ac78000000e7f1b80000002cf887ffffffff8bc,
  0x7fffffe0069a7fffff9a2c5c8000000c4cf58000000a607a80000000015680000018fac68000000c6ade,
  0x8000000231de7ffffeac81877ffffc80178980000003ec5d7fffffec80667ffffe3766ac800000627b82,
  0x80009c93627f80000a0beceb7fff5e86990e7fffece2c8e88000037b8da780000940d6ec7fff3cf6e237,
  0x7fffffdf20d1800000009c848000000d688d80000001bc3f8000001559237fffffe3be457fffffecb0b9,
  0x7ffffb6f30ce7fffff1d62867ffffffcafa8800000a21bcb80000019c42d7ffffffedfad7fffff21f6f8,
  0x80000000a9367ffff94f90df7ffffcacbe147fffffffa5318000006f598e8000002d13427fffffe361b3,
  0x7ffffab799fc8000010447627ffffdc543147ffffdf3bdf08000032a03d97ffffd5e1bcc7ffffdc78068,
  0x7fffffe159147fffc036d8657ffffee1a9b57fffffff03897ffffdbd91577ffffd85024a800000007aab,
  0x7fffffffc4f680000001368b8000dff2cfa07fffc8c524497ffffd5e019b7fffdc1a668b7fff5654fa31,
  0x80000000002b7ffffffff0577ffffffffdae8000000000357ffffffffb637fffffffff677fffffff2c3e,
  0x7ffffffff5987ffffffffecf7fffffffb4c47ffffffff16a8000000000267ffffffffa9a7fffffffff24,
  0x7fffffffc0297fffffffca257ffffffffff97fffffff7e5c7fffffffbf8e8000000000017fffffffe64c,
  0x7fffffeef1be8000034ba25d7ffffffb494980000028beed8000000886fc80000000a5c4800000018ff6,
  0x800000407f9a7fffffced4ed800005b3c9a87ffffff32f9e800000690dcc80000a9315ff800000259cf6,
  0x8000000d2ac780000003abcf7fffffecb0b9800000652fdd800000000058800000000e7b800009b9d7a8,
  0x800000000daa7ffffffffd5280000000f94b8000000024e87ffffffffcb2800000004968800000000980,
  0x80000001992980000000a5a18000000012f880000004ad9880000000e8327ffffffffda88000000055f5,
  0x7fffffa22d0880000003f83080000003594380000000006f800000080fa28000000401d77fffffffffed,
  0x80000015c5cd7ffffbe02a8a80000002281d7fffffbd205e7fffffb250818000003113e17ffffff5991a,
  0x7ffffcd42b627ffff23612ef7fff4baa2695800000046a4e7ffffc3762837ffffe4a90bf7ffffffbf2f7,
  0x8000000f7307800000044eb47fffffe957ea8000a2a00966800000014ddb7fff644a26ff7fffc04ca985,
  0x8000000010087ffffffffcdb800000012481800000002b4e7ffffffffc20800000005621800000000b26,
  0x80000001e01480000000c257800000001641800000057d2c8000000110717ffffffffd408000000064dc,
  0x7fffffe2d1df80000004a85280000003edd980000000008280000009755180000004b3a57fffffffffea,
  0x7fffff37e50a7ffffef4a87480000000ebca7fffffd0d5ad7fffffae3fab80000014be3c7fffffdf24f7,
  0x80000179fe817fffc6695ff77ffffa24696d8000000e62d47ffffea72f977ffffcc2234980000000fc85,
  0x800000044eb47fffffe957ea80010872f1eb7fffaacee9d68000000c9c967fffcd3cbe957fffbfce5916,
  0x7ffffffffcdb800000012481800000002b4e7ffffffffc20800000005621800000000b268000000f7307,
  0x80000000c257800000001641800000057d2c8000000110717ffffffffd408000000064dc800000001008,
  0x80000004a85280000003edd980000000008280000009755180000004b3a57fffffffffea80000001e014,
  0x8000013e8d337fffc27354b98000005809fd7ffffd06fc297fffff60bc217ffffff3e7fa7fffffe2d1df,
  0x7ffffb4abf3480000396c9a87fff95a91355800000ef54607ffff855e3947fff3a7f7e607ffffd417e8c,
  0x8000027cfb7c7fffffffb2777ffffffff6067fffff12405c7ffffffffaf57ffffffefe387fff4a40aa6f,
  0x800000002b4e7ffffffffc20800000005621800000000b268000000f7307800000044eb47fffffe957ea,
  0x800000057d2c8000000110717ffffffffd408000000064dc8000000010087ffffffffcdb800000012481,
  0x80000000008280000009755180000004b3a57fffffffffea80000001e01480000000c257800000001641,
  0x7ffffff60f0b7fffffaa3ec580000022a11e7ffffff3e7fa7fffffe2d1df80000004a85280000003edd9,
  0x8000000eb8467fffff3512bd7ffffca99a3b7fffffffdb207fffffcb65a37ffffeed2c7880000000f064,
  0x7fffa12e757d8000000c87d07fffe579c56b7fffa9e061aa80000011fb697ffffcbc19807ffffa0bbc96,
  0x8000002e7bb17ffff85999e77ffffe85e76780000b7404b48001026e1bd27fffffd8d3787fffc6901ee8,
  0x7fffff0cbe487ffffff1e245800000042f87800001d4773f8000008aa5fa7ffffffff0207fffffe1efec,
  0x8000000095d77fffffeed61e80000002665180000039e43c80000997e61a800001f38bb380000005a4b8,
  0x80000ba69af87ffff5ae660780000613f670800005230b397fffffff05aa80000e8f939a800007467a82,
  0x80000001ebad800003dd1d917ffffe806e7680000004dee080000a21bafe7ffffcf4d1947ffffa3b8b78,
  0x7ffffffe9b948000003f76c5800001a854f880000a13a0cc8000000d2c8f800005e82afc7ffffdfbcb02,
  0x80002a0ff56c80000b868177800000000509800009b978b0800015cf962280000000985880000aedd545,
  0x7fffff7980e07ffffff59f2c800000699cc08000004c741980004ecd87ff80001468692c7fff8cfbabfd,
  0x7fffeb3d8c0f7ffffc01290280000004f3007ffffd50c28d7fffffa811e87fffffe7146e7ffffc00d51b,
  0x7ffffffcfefa7fffda18e3437fffed2a45e380000000bafc7ffff59cf0cf7ffffbd440817fffffa165d2,
  0x7fffe7de74c680000a704e0880006407e3af7fffa8a3e4258000369108737fffec23b2a47fffef408b81,
  0x7fffffdf85077ffffb1deb0d800004cd03817fffffe618a27ffff5a922ab80000ec0055e7fffffd487ab,
  0x8000370ab79d7fffffff948c800013990e038000093f61238000005c4e347fffff79dea280001d498fd1,
  0x800015dde8797fff8cfbabfd8000caa962ea800004f4624d80001f5c29ce80000004b7e38000183b7850,
  0x7ffffff008a8800005cce617800000dbd5f77fffffec52d0800001b53b1080000038965a80004e6dd3df,
  0x800003da917380000070fa9e80001bdd67638000056710367ffffff207ff8000020001df800000516181,
  0x800017a4d9da800013f237b280000002925580003003e486800017de58bc7fffffff9122800009852162,
  0x7ffff14680097ffffff2e21b80001f51a2567ffff7cc4f4880008375187f7fffc2d1da0a80000825147b,
  0x800000ce32987fffeadc134c800000111cd78000092fc1007ffff97f17ad7fffffc3e2aa80000cf6e970,
  0x7ffffffb649f7fffedac05747fffd8449c9880000000bc167ffff40dbd717ffff49bd5d67fffffadc239,
  0x80003cba4f267fff3ea69efc800004f4624d7fffe7965564]

private def branchL48 : ℕ := pack [
  0x7ffffffcd0608000000394ca7fffffbdf4ac7ffffff773d27fffeca7dcde7ffffad3f65180001c5aa3fd,
  0x7fffffd544677ffffff7b6f98000000159858000000a6dbb80000001a857800000052c847fffffea7ac9,
  0x8000000002d27fffffdcc0df7fffffee7a917ffffffffeab800000275d428000000fef5980000001af93,
  0x7fffffe01a8e7fffff82c3fd7fffe3eec9448000129e8c137ffff7bca01980000003fd43800000035d8b,
  0x80000002a8d87fffffe9cce38000001565f28000000a62447ffffffad13e7fffffe24131800000071d35,
  0x7fffffc6bcd07ffffffffe477fffffe36d8e8000004fc6c680000002edb98000001ce3f77fffffbecfa1,
  0x8000008dab1b7fffff72782f7fffffea4be57fffffcd23068000000a7de48000000005a9800000075cc5,
  0x7ffffe2767748000000959ec8000005bb1ef8000001945278000012c02e97ffffe60dee97ffffef6f5b1,
  0x7fffbd32c93c7ffff313229b7fffffdba8f2800006b4c9f6800001173a717ffffff038b37ffff331d10f,
  0x80000006d9ec7fff9adab2977fffcdb980c37ffffffbea12800000e2025c8000005cd9f27ffffe730f52,
  0x7fffbd507ea7800013c1e9a47fffdd574f377fffe222169f80003562b08d7fffd6080f237fffdc98b44d,
  0x7fffffd6cb637fffe4aadf3c8000078d29c18000001e63be7fffe4a654ee8000171630e37fffffe74dbe,
  0x7fffedca7df57ffffffffc017fffed82e73880000097c85d7ffffffed3207ffff51ba5888000000485d8,
  0x7ffffad08501800015d730457fffbc1a31767fff63c235c87ffff50f4be07ffffffe60ff7ffff45870d1,
  0x7fffffffd2a980000003ef89800000008266800000b4ba878000003263977ffffef6f5b18000a1b3d4a4,
  0x8000000c73137fffffffdfd0800000049bd980000000bb887fffffffdb358000000d5dbd80000001fa95,
  0x8000006ea4f080000037006f7fffffffff0180000015f00680000008e1688000000104588000004035ed,
  0x8000003046b1800001bbe64c7fffff72562f7ffffe21e448800000367bf18000002df68f8000000005ed,
  0x7ffff33a9a428000069c589c7fffffed5e9c8000017de95d7ffff2f6c410800000093c697ffffe972a96,
  0x7ffffffbda027fffc773dc9c8000006fbed47ffffe50fe10800000272bc77fffba1a580b7fffffd4c7db,
  0x8000007dca9f800047527fa87fff63c235c87fffbc14b71a80000001b7ae7fffc92a769f7fff7bee4a0d,
  0x7ffffffffcfa7ffffff9494c7ffffffe373480000009d66580003ab4ea8d7fff6954aeee7ffffad08501,
  0x7ffffffffa6f7fffffffff1d8000000001e0800000000a1e8000000001808000000001347fffffffe8a0,
  0x800000000005800000000c7b80000000050d8000000002b6800000004cd0800000000ee58000000000a9,
  0x800000069dc87ffffffcdc08800000003afc8000000031c27ffffffffff8800000007e8e800000003ee9,
  0x8000000003888000000021e47fffffffe7d98000000002908000000052d87fffffffb9247ffffff67375,
  0x800000001a688000000003558000000018e48000000049a1800000000160800000002f987ffffffff3fc,
  0x800000018c80800000007061800000000002800000005e3c80000000bb3d800000000005800000005d81,
  0x7ffffeb5a8f580000069ba5180000000ffb280000000300e800000052a6c7fffffffdf537ffffffffafd,
  0x7ffffd63d15d7fffffa17b728000000215717fffffd5df9980000005ebaa800000fab8277fffffdb6dda,
  0x7fffffbec8b87ffff2cd7f8d7ffffd71eb9380000000304b7fffffc129377ffffffc5dd47ffffffd0e24,
  0x7ffff736bc0a7fffffffa0307fffea0037ba7ffff510a4d27fffffffde977ffffccea2b27ffffeb624a0,
  0x7ffffffa407c7ffff1821c728000046791ea7ffff967b6437ffff89328ff80000be5726b7ffff5957fb1,
  0x8000003e532d7ffffff6c2d77ffffa16dc49800001afa565800000064aa27ffff9f8d192800005130d0f,
  0x7ffffdb178eb7ffffc8c0f247ffffffffe307ffffc330fad800000341838800000007b0b7ffffda05fc0,
  0x7fffcf01007d7ffff0c7fb2f7fff3d4c06ac7fffb58a286980001b1fd1757ffffde911837fffffffb0e7,
  0x80000000a286800000e141868000003ecdc07ffffeb5a8f58000c8c8acc7800000b7cfce800015b9de6a,
  0x80000005be8980000000e9bc7fffffffd22580000010a8c78000000277647fffffffc77d80000004e7c5,
  0x7ffffffffec28000001b57ae8000000b118680000001447d8000005007d98000000f844c7fffffffd7e1,
  0x7fffff5024ca7fffffb10ebd80000043e86480000039499180000000076380000089e78a800000448d86,
  0x7ffffffc9b2580000031ef187ffffd3cc917800000020a78800000085ab57fffffb7cb488000019697ec,
  0x7ffffcb473f67fffffc112bf7ffffeb8b4c77ffff233e9937ffffffefd0b7ffffd9d00417fffffb27f81,
  0x80001b1fd1757fffeffcdb867ffffffe60f87ffff3179a087fffe38b00ba7fffffffdc997ffff3dd228f,
  0x7fff420fdc19800000b7cfce80000274969c8000358a6c937ffff0c7fb2f7fff2fee831980000cb221ff,
  0x8000000000027fffffffffda7ffffffffffb7ffffffff8347ffffffffddc800000000b6f800041190119,
  0x7fffffffffaa8000000000017fffffffffde7ffffffffffb8000000000027fffffffffa17ffffffffff2,
  0x7ffffffffd027ffffffffe838000000000007fffffffff687fffffffffc27ffffffffff97ffffffffe43,
  0x8000000000597ffffffff39f80000000069e7ffffffffe247ffffffffe877ffffffffec2800000000000,
  0x7ffffffffed880000000001b8000000000057fffffffff2a8000000000488000000000027ffffffffdf8,
  0x8000000000007ffffffffdc77fffffffff787ffffffffffb7fffffffff737ffffffffe22800000000000,
  0x800000005563800000000d188000000010bc7ffffffffd728000000000007ffffffffddb7ffffffffb8c,
  0x8000008b852680000005b4b180000000f35d80000017f6c780000001e7e6800000005bb28000000ae431,
  0x7fffffab31ce80000001b7e2800000075848800000049ee080000045b12d7fffffb9158f7fffffb97b66,
  0x7ffff3c000207ffffda0ae027ffffffa543d8000010558228000002a41f57ffffffd279c7ffffda3032a,
  0x8000000106807fffed2eafc47ffff6a56c047fffffff57597fffffb674af7fffffe262ae7fffffb8fc1f,
  0x7ffff3983516800003b04f487ffff99e79d87ffffa5bbf7f800009f3c9937ffff805265f7ffff944aeaa,
  0x7ffffff84e367ffffaeaa76880000168e6ea80000005a17b7ffffae6a01e8000044c93b77ffffffb5f66,
  0x7ffffca5db217fffffffff307ffffc9370058000001d95e97fffffffd4d67ffffdf897a1800000052275,
  0x8000247f28948000053d796f7ffff521f33e80001631641f7ffffdfc20b67fffffffb3927ffffdd8e7d9,
  0x8000c979ea9b7fffff65b642800010e389327fffe2d248f08000003e3d307fff44d2cc557fff9f7c1de5,
  0x8000000086c97ffffffff3f0800000010c128000000022b28000003015e98000000d68227fffffb97b66,
  0x80000011158f800000034ff87ffffffff7708000000139eb8000000031e57ffffffff636800000038e68,
  0x8000000001948000001d70478000000ea2507fffffffffbc80000005d63a800000025ce0800000004545,
  0x7fffffc62c347ffffffdbc7c8000006a0be17fffffda5dde7fffffab4c438000000e7f108000000c3aac,
  0x7ffffff914947ffffdaae5fb800001000bee7ffffffcac828000003fd0617ffffd95ea3180000001b244,
  0x7fffe775cb497fffffff548e7ffff57f11aa7fffffa121997fffffb3f2c87fffffd9a2167ffff32efd93,
  0x8000247f2894800001be302880000bf02f8880001631641f7ffff33220f1800000000d6f7ffff5aa13d3,
  0x7fff42ee4cca7fffff65b642800006842d1c80002113fc888000003e3d307fff2e8dfc20800015f97e57,
  0x8000000000017fffffffffe67ffffffffffd7ffffffffb6d7ffffffffeb98000000006b68000459c204d,
  0x7fffffffffaf8000000000017fffffffffe27ffffffffffb8000000000017fffffffffa97ffffffffff3,
  0x7ffffffffd337ffffffffe9c8000000000007fffffffff727fffffffffc67ffffffffff97ffffffffe60,
  0x8000000000667ffffffff85b8000000003927fffffffff6f7ffffffffe9f7ffffffffed6800000000000,
  0x7ffffffffeec80000000001a8000000000037fffffffff388000000000488000000000017ffffffffe1b,
  0x8000000000007ffffffffdeb7fffffffff7c7ffffffffffa7fffffffff7a7ffffffffe44800000000000,
  0x800000004bab800000000b9b800000000e517ffffffffd998000000000007ffffffffdfb7ffffffffbd6,
  0x8000003bf95380000004482680000000b6a180000014dd2a8000000158fd8000000040d680000007a75c,
  0x800000018ff78000002fc6547ffffff02a297fffffc429c980000076105a7fffffff45b77fffffffdecc,
  0x7fffffb9ceca7ffffff569457fffffff52e07fffff5280fb7fffffe67ed680000000a1017fffffeaccba,
  0x800000000ef27ffffeba94b87fffff7c5c817ffffff122c27ffffc9fd6b87fffff5882e9800000010f9d,
  0x7ffffe0e06dc80000326ce847ffffd0c8a317ffffd82b59e7fffffffab897ffffa19c53b7ffffd1146a0,
  0x80000001ba377ffffe5f967a8000015ab5c07ffffffe7c077ffffc1d112e800001303d817ffffe1b5a3b,
  0x8000000b652f80000000058d7fffff5aea4580000008497b7ffffffd86187ffffe685cff80000074199d,
  0x80000747e63e7fffff66564f7fffffffe9427fffff5936bf7fffff0132977fffffffffa07ffffef39473,
  0x7fffbd7f950b7ffffe6e65718000071f10177ffff9d9324d80002033c3a67ffffe9bf7047ffffbc966d9,
  0x7fffffc429c98000d981bd068000026728168000031190607fffed660a25800005dc7a5a7fff42e1ddb6,
  0x80000003048280000000725e7ffffffff5c380000000e377800000001d7080000028cd5b8000000b6046,
  0x800000003ac78000000e7f1b80000002cf887ffffffff8bc800000010a5e800000002a567ffffffff7b2,
  0x8000000a607a80000000015680000018fac68000000c6ade7fffffffffc680000004f3e7800000020141,
  0x800000009ef87ffffffac3a77fffffe4c2f38000004c75727fffffe021e17fffffe7cc328000000c4cf5,
  0x7ffffc78a5d980000000bebd7fffff6132c27fffffb6c7447fffffff5024800000007e297fffff4a8d02,
  0x7ffffc6809f57ffff861ddec800000000e987ffffcbf0d217ffffeb3dae57ffffff2f5217fffff7c114b,
  0x8000085138c680002033c3a67ffffd691f418000039a596580000747e63e7ffffb8b0db17fffffff516d,
  0x7ffffc73ef59800012842046800005dc7a5a7fff3789758d80000198162e7ffffe6e657180000466eef4,
  0x7ffffffffe717ffffffdd7437fffffff65e4800000032a9980007dfbb6b17fff4eb1a8fd800002672816,
  0x7ffffffff1e87ffffffffdc28000000000717fffffffd71f7ffffffff9f380000000008b7ffffffff3f7,
  0x8000000000037fffffffbce87fffffffe4d77ffffffffce47fffffff3b9e7fffffffd9ed800000000062,
  0x80000001af297fffffffbb8b7fffffff595e7fffffff736d7fffffffffee7ffffffead9b7fffffff57c9,
  0x8000000001707fffffffa1a68000000021c380000000009e7fffffff1b028000000030107ffffffc64ac,
  0x7fffffffc1797ffffffffd647fffffffc0a07fffffff2eac7fffffffffea7fffffff7dce800000000c65,
  0x80000006c21c7ffffffeddd07fffffffffd47fffffff0c3b7ffffffe08bd8000000000037fffffff049f,
  0x8000005781068000086fe825800000a2ce1e8000001e98ee8000039ca16980000023bd56800000057b0a,
  0x8000018cab7b8000007e936a80000ed838e47fffffa3f9f67fffffef991280001b63c0f18000020d34e8,
  0x800000009c848000000d688d80000001bc3f8000001559237fffffe3be457fffffecb0b980001956c757,
  0x7fffff1d62867ffffffcafa8800000a21bcb80000019c42d7ffffffedfad7fffff21f6f87fffffdf20d1,
  0x7ffff94f90df7ffffcacbe147fffffffa5318000006f598e8000002d13427fffffe361b37ffffb6f30ce,
  0x8000014c3c037ffffdba15257ffffe0ba67680000389784a7ffffd5e1bcc7ffffdc7806880000000a936,
  0x7ffffe31c7128000007f234080000002011d7ffffe333d958000018714aa7ffffffe5f107ffffb96d537,
  0x7fffffffffba7ffffec823388000000a73e37ffffffff13b7fffff48bf7780000001b5477ffffffd4991,
  0x8000023275a77ffffc4253858000084d01b87fffff487c117fffffffe4cf7fffff3c3a5e7ffffecea46f,
  0x7fffff69d36b7ffffe8adcf27ffffb5bd0f87fffff8d2ef4800001bb35867ffff80b4b0080000980dc79,
  0x8000d84a9e89800000740d647fffda3ae2be7fffe50006077ffffea048e57fff48f801057fffbbce5794,
  0x8000000024e87ffffffffcb28000000049688000000009808000000d2ac780000003abcf7fffffecb0b9,
  0x80000004ad9880000000e8327ffffffffda88000000055f5800000000daa7ffffffffd5280000000f94b,
  0x80000000006f800000080fa28000000401d77fffffffffed80000001992980000000a5a18000000012f8,
  0x7fffffe6b3f58000000a66e98000001fbbf87ffffff5ae957fffffdf4de080000003f830800000035943,
  0x7ffffffc36797fffff1fd382800000a0786d7ffffffea03f80000020c7767fffff1dfd3a800000009a46,
  0x7ffff73eeeb27fffffffa3f77ffffc406be580000067b4167fffffe00b258000002959597ffffb38d733,
  0x80000980dc79800000f9a5638000043a358b8000084d01b87ffffba6d2868000000056377ffffc7d1814,
  0x800000c1e46d7fffff69d36b7ffffd1dc9f5800003eb06017fffff8d2ef47ffffeb988a48000080aa5c4,
  0x8000811674197fff52741c38800000740d647fffd192760980000021f8137ffffea048e57fff3cadd58c,
  0x7ffffffffdae8000000000357ffffffffb637fffffffff677fffffff2c3e7fffffffc4f680000001368b,
  0x7fffffffb4c47ffffffff16a8000000000267ffffffffa9a7fffffffff2480000000002b7ffffffff057,
  0x7ffffffffff97fffffff7e5c7fffffffbf8e8000000000017fffffffe64c7ffffffff5987ffffffffecf,
  0x7fffffffa84580000000126a7ffffffe9e4580000000a52e7fffffffe5c67fffffffc0297fffffffca25,
  0x7ffffffffff87fffffffce1f8000000004bf80000000008d7fffffffdbdb800000000cef80000000003c,
  0x7fffffff3f328000000000017fffffff9fb27fffffffe80c7fffffffff007fffffffe7b87fffffffafce,
  0x800001623b4b8000000db12b8000000219838000000296d17fffffff90d47fffffffffef7fffffffa29c,
  0x7ffffff9b6cf80000a7d84f1800000c935c18000002185f98000033b787c8000003e5f258000000bb8d8,
  0x7ffffffffff27ffffffffffb800009b45a6b80000097f773800000307df1800005b1aa7b7fffffdcbba7,
  0x800000652fdd]

private def branchL64 : ℕ := pack [
  0x800000002b4e7ffffffffc20800000005621800000000b268000000f7307800000044eb47fffffe957ea,
  0x800000057d2c8000000110717ffffffffd408000000064dc8000000010087ffffffffcdb800000012481,
  0x80000000008280000009755180000004b3a57fffffffffea80000001e01480000000c257800000001641,
  0x8000000666877ffffffea81780000019ceb57ffffff3f2e780000001e9d480000004a85280000003edd9,
  0x80000000009e80000003a39a7fffffffa7537ffffffff5b980000002a31c7fffffff0e697ffffffffb97,
  0x8000000e11027fffffffffeb8000000706b580000001bf678000000012ad80000001c57a80000005d9d1,
  0x80000c3823787ffffeaac72d7fffffbdeea97fffffcfa484800000081c5f80000000013780000006d043,
  0x7fffff3a1c697fffff5401b77ffffb46a1947ffffee1b9b47fffff694a09800001ac387880000035786c,
  0x7fff959b41967fffce8e3903800006dc83037fff9d9028487fffc19b94897fffffccbacc7ffffd9af107,
  0x800000005621800000000b268000000f7307800000044eb47fffffe957ea8000f449e1d58000000ce51f,
  0x7ffffffffd408000000064dc8000000010087ffffffffcdb800000012481800000002b4e7ffffffffc20,
  0x80000004b3a57fffffffffea80000001e01480000000c257800000001641800000057d2c800000011071,
  0x80000019ceb57ffffff3f2e780000001e9d480000004a85280000003edd9800000000082800000097551,
  0x7fffffffa7537ffffffff5b980000002a31c7fffffff0e697ffffffffb978000000666877ffffffea817,
  0x8000000706b580000001bf678000000012ad80000001c57a80000005d9d180000000009e80000003a39a,
  0x7fffffd8c8cb7fffffcfa484800000081c5f80000000013780000006d0438000000e11027fffffffffeb,
  0x7ffffb2b24987fffff86b64b7fffff694a09800001a26a3a80000069a52780000c3823787ffffea6a909,
  0x800006dc83037fff8b9e421e7ffff9d82d657fffffccbacc7ffffd7c52e07fffffe5e4437fffff5401b7,
  0x800000044eb47fffffe957ea8000dceafe797fff97baf11c8000000ce51f7fff8d1f85597fffe82cbf0f,
  0x7ffffffffcdb800000012481800000002b4e7ffffffffc20800000005621800000000b268000000f7307,
  0x80000000c257800000001641800000057d2c8000000110717ffffffffd408000000064dc800000001008,
  0x80000004a85280000003edd980000000008280000009755180000004b3a57fffffffffea80000001e014,
  0x7fffffff0e697ffffffffb978000000666877ffffffea81780000019ceb57ffffff3f2e780000001e9d4,
  0x80000001c57a80000005d9d180000000009e80000003a39a7fffffffa7537ffffffff5b980000002a31c,
  0x80000000013780000006d0438000000e11027fffffffffeb8000000706b580000001bf678000000012ad,
  0x7ffffb7313847fffff2510da7fffe627f7b37fffff0045817fffffd8c8cb7fffffcfa484800000081c5f,
  0x7fff95d0b68780000292b0528000007567317fff3c124bff7ffff151f9487ffffd8de1517fffc3a13871,
  0x7fffffffad8b7fffff12405c8000000006108000000002027fff4aa73d3d7ffff4e83ec17ffffc75d857,
  0x8000027cfb6d7fffffff7de7]

private def branchL : Table := decode (branchL0 +
  (branchL16 <<< 6528) +
  (branchL32 <<< 25344) +
  (branchL48 <<< 56448) +
  (branchL64 <<< 99840))

private def branchW0 : ℕ := pack [
  0x7ffff7f5148b8023c25e3f697ffa18e1b3087ff4da5fa5ef8017095c05017ffce461105b801058dee28a,
  0x80173729a48180c41ac451bd7ff688505f237fffc1db6f4980061c8f3e4c80196158d17f7ffec6524d1f,
  0x8d1c65365e2e7fffe6b9924b7fffe6b9924b7ffacca542cb7fff8cafbfee800002cbed34801801a6b70a,
  0x80068176b8a38000afa3ba957ffe6bf5bdcd7ffead7277877feb367f9fc98017d257216c7fffe0c14fc9,
  0x80157d789cca8004a25f29487ff638e53b897ff62f33410a7f73977c5c0a80a0e7bc51797fff2cf4359f,
  0x7db57a1262d87fffc7443b4f7fffc7443b4f7ffea2d3177d8000ce19431b80000244ed4d8016740a06c2,
  0x80185ed12c0c80ca51e52af57fed72984ecb7ffff46ef88189e9ea7090b880001685d48980001685d489,
  0x7fffb73ab37a80068d3b5f527fec613ae8f27ffe8f2bbed67ffee39b22e17ff62e81e1d1801792329d7c,
  0x7ff7ffd5e2d87ff7f26a3bb27fc23a6013a68096e0101f1c8096bf8a306484f8e4ff3b767f8b472528ca,
  0x7ffd2e8cb1557fe888d321e380026267a346800001fc405280152170efc7801416da9c4e7f848f4597bf,
  0x7fffa02813ac7fffa02813ac7aef98818fd580002c11e23680002c11e2367ed26a12dc177ffd2e8cb155,
  0x8004121f59407feef69021527fef0bcf13d77f37adaf55b680a429579dc37fff3b6d79b98bc089f61fc1,
  0x8006855ebc0980061eb4c4517ffecf2ae79b7fff27731ef0800d3f23169d80158c145452801674c7479c,
  0x807163bb28ee8014fef041ea7fa859ef51977fa855d0c92f7bf6ce03b9ed834eb17168fb7ffc0a244fab,
  0x801172e0042f80102f355e7a801f90934bed7ffac7fe9f927ffab6e0c51780445269fba5807190d919f1,
  0x800283c8e6c47ec09721d9687ff93f1c72177ff93f1c72177fc1952123b48014b3bfb4667fffeff1477b,
  0x800053b3da89800053b3da897920009bb0517fff3a221c9b7fff3a221c9b7836d8e51587800283c8e6c4,
  0x7fd8f9700c80807bbf297ea4807bdccb29b983fce3e2ff807fdff1b7588b7fff73c7e2948036a0df81f3,
  0x80017d0e498a80021cfb8b5180110198e5be8011e1a556bf7fe24b0c2f5280024425abbc80025ca13bcb,
  0x8006288cec467ffe949264a3800128da97bf]

private def branchW16 : ℕ := pack [
  0x8005b26db5e17f9f983399a88131dbfcca838131cffe0ea889d9ea9fb99d7fb0cfecc0fe7ffea59d6c70,
  0x8003565de2b780033447fbbd800538653823802b44d2cabc802aea207c817fb69d668a2f8005bc56dd94,
  0x7fffbd418ed07ffdc7d3066480004177c79f8000000fc1e08008da627f4980065c2f85537ffc7e38273f,
  0x7ffff70bb9337ffff70bb9338019e35f4c078000057a17258000057a17257ffedb4f9cc27fffbd418ed0,
  0x8db709ebd6397ffffebb826b7ffffebb826b7abf512930e98000004cfb008000004cfb007fbdc0b04750,
  0x8057a031b1c17fee8a5a6d578018b0a6ff7e8018b59c5ae87fe0d228fd27826916e709147ffc9b8c1329,
  0x800d359dd737800e112b2e5b80007d3498e68008cc8e2b488008e57cd18e80019252eefa80577eded40f,
  0x84d95e9250d27ff92cf9921d8006023b156e7fffeafee52180021311cca8800265aa0fef7fffc2e19854,
  0x80032955fdf580b02c8a022b80b01bf948537fdce09ffacb8031b12ca3d78031aeb5a3447fc147504b9d,
  0x80046adfc6657fff850cdfb8801ba609b9f5801b38e5d6798000fbdeae1b8011d2a1ecc78011c63d15e6,
  0x80057076a51f7fff86390ac07fffffa26ebf80078985dead80048cdccfdb7fffd5bf2274800493eeab21,
  0x8000169553527fc58af397de7ffff82305857ffff8230585800aa7512e948000a5b200b58000a5b200b5,
  0x80000342944d80000342944d8da1c424a6e38000002254fe8000002254fe7fa3cc387bed800016955352,
  0x8313102d021a819c992e30307ffd2a4323fc822dbdc14c16800000332249800000332249851e7796e056,
  0x80142924789a7fe989873aa2803ff90a9ef5803ffe646ffa7fd4a7fa24618073a7ffa7238073ac40e3e6,
  0x80039d532321800459eb370480009c7b910b800aac6a3cbe800ac3a61a078001fda14fd080140bc6fe86,
  0x81e916dcae2b7ffca3b80b4280052393f02f8000441b98098001e3214d8e8002354de55c7fffefd29410,
  0x7fe55f752308804bda954b07804bd611b5637fcc9ee7425680891d4b5156808919b46e6683a4f9be49f8,
  0x800469192cc38000b97e251a800cbe8b2cf5800caaf1867980025c1c10b28017e0f0a8ed8017c82ae045,
  0x800536a64f8a8000e0d23311800050bbf3528002900ff01380024abd5ae87fffecd2ce918005083281e2,
  0x7fa3b299557e8011797879fa7fe95224ad097fe9585cb0878041c04030327d73dcf905af7ffe9e9420e5,
  0x7ff1be28ba8a7ff1c11594da7fff8bf8b6117ff7219875277ff724c6f8347ffd6054a1bb7fa3a9fdae7d,
  0x7ffffabb75ff7ffd961a1c5e7ffd972214f280000376eddf7ffdab8a08137ffdaca72f2c800016e9f58b,
  0x8022f91a7716808d0199fae6816199de47038008b1f48d978018c469be667fff6f017c9d7fff6f3a6ea4,
  0x80080df2a4c680080e8660ec7ffc47f987a88033516f2be8803351ecba1e7fef9c9685268022f78afce6,
  0x7ffffb22336b8001c52589a88001c55bc4ca8000180355ec80081b964daf80081bcbd42f80009c225426,
  0x80054b6c21e9800008b400b9800064e57045800064edff2d800010daa66a800166b6121d800166c11916,
  0x803e587548e87fefa15b03bd801b7e678646801b7dad8f84804c0bb4be2781b3bbf0c88f7fed61232833,
  0x8009b8349d7e8009b783431a80008cd4141b8007a901c8c08007a87cc0bd7ffe42daa47b803e5a948df3,
  0x80000c79f13e8001a8ac3ac28001a86877ec7ffffba7e1e58001d2562a3c8001d22945658000096f0346,
  0x7f0f75e6e3948000f823051d803172512ae180038a8ef3bd7ff8f917203c80006c03663280006bf8ea14,
  0x8001235c98bc7fdd7741766f7fdd76747687800946d50b857feeee61d7db7feef31520f97fcfe435503f,
  0x7ffef344a5ce7ffff9872c527ffa9943eb8c7ffa992dc8027fffaf064f937ffb7d227b937ffb7e922fc6,
  0x7fffc22795957fffc2398b0b7ffff86d856e7fff13340a027fff1309eb82800002806b9e7ffef2b8ee4f,
  0x7fd34714833d8332a6ac55ba7ffb61c5825e80183199d9a280c465aba49480172c3bb62f7ff7ab2e0e45,
  0x800bb03dad688002316c58e180741e79ffb08074267b4a6e7fe8956e24d780205792d58380205d0dd9ba,
  0x800302021d56800302fa1ec37fffeb08ab5a8011f5495ba58011f811292f8000a59d1526800bad5d4d66,
  0x8016302bc4998000b98034468000b9b28a638000096e7c6880030b5e170080030c4ffe387ffffb02d07f,
  0x8000193249ba80012a1ddbdd8000032e74a580070a9a8a8c7ffd10500bf17fe413b700d67ffe1d89bace,
  0x8000050012ef7fffffa322cf80002a99f45980002a700e9e7ffff56b80fd80001172fe328000114ee773,
  0x800001393323800001330f27800000008078800006a2a8688000069438fe8000005527eb8000051177e6,
  0x7fff8df9f586800000493e8e800000480f9d80000006b61080000121dd0b8000011ceb217ffffffd660b,
  0x7ee53f64d4c38000ae4f9e378d1c6570c64c800000b70e4d7fffe613c2877ffac622dd547fffe664c2fb,
  0x7fff2c9135c07fd7e76174f77fd82062e4f48007fe7480307ff506f6d7507ff52e53440f8011cecb3732,
  0x7ffefe203806800007b9cd647ff9ccde59f37ff9e0641efd7fffc8108a6f7ffbfe6a8f097ffc12f0a7c6,
  0x7fffc0156a347fffc18299517ffffce81a657ffef2fa65567ffef9c6ac91800001aec18c7ffef71063b7,
  0x8016ae1f39bc800468416e1c80155ab66cd47ff6a237cfd17f75378e80dc7ff6507cb1c380a27da06d41,
  0x802fc75969b67ff40934a8568014c183c0d18014c37af4d4802b50f42602814e1176ff7f7ffe18e53b7e,
  0x800773e0a715800772391b1d800064109c0a8005d7f67aa28005d7f6028b7fff1a58271a802fccb4b4f8,
  0x800008aa7162800145cfa43b80014516a0947ffffcec469b8001652800988001652a85c980000424e3af,
  0x7ffedaa4698c801771ccd17680cc0e394e508018987a11c47fe9f88d392a8000530389a0800052f93742,
  0x7fffee63eda67ffff7def7857ffe877508ad8000076aa6c78006a1a8939a7ffe13de62807ff1ab7a49b3,
  0x7ffffa3a6be67ffffa4f31ee7fffffd18fed7fffca704ca07fffcabe19b480000bfced917fffee43d546,
  0x80000002cc857ffffe8e363b7ffffe953f3880000003cd1e7ffff7b214927ffff7cbf9e67fffffa4053f,
  0x7fff96658aef8000f77a00cb7fffffa8215b7fffffa9b6de7ffffff98c657ffffe96d2997ffffea06898,
  0x89e9fe22a1ba7ffff2db256580001a00ccdd7db59247012b800018d835b97fff98610a0e7ffd0a110fe4]

private def branchW32 : ℕ := pack [
  0x7ff2b8527963800365f1b0927ff9ef2fe7877ff9fed551c47ff169cb77f67fa40e0560ee80003ffb7294,
  0x7ffdf15faa627ffde958acc77fffe30e493c7ffe57469f8a7ffe590b4fe1800052d1db767ff2d3139912,
  0x7ffffd66afda7fffa5f3b0ef7fffa249d7c3800000e44e4e7fff9ba983127fff9c7a23e17ffffe511ba3,
  0x7ff7ee3fd188809707e5f55a84f974cabb788096cdcb27ec7f8c012ccf207fffe8cc8c327fffe8b4aea8,
  0x814fbd6885087ffd5fd4a90d80152826a5297f8477d164178014122da9c87ff81b76383f7fc22eb320b5,
  0x80007e15c13b802fb6285eb8802fef2d7c137ff5d9d75182800ee8a4b42f800f0e2a538a7ffba5266a52,
  0x80014bddc9627ffffa48ee2a8007643fc304800777b3618380004b4be599800505cf7bf5800519b1abc3,
  0x80004da3687a80004f079a2b800004f23cd080014149c88a8001481845277ffffdb7ae938001450ca29f,
  0x801575317b328005176a78a78016d47896d87fedc0f16e7f7f2f620f2b417fee31ee166d80a3fbbec6f3,
  0x80003f2602698001f56d561f7fffff8dddbd80069b634f877ffea342b2668010c768974d7fff26c01680,
  0x800008d179527ffffeb5790a800047c0312e80004872dec27fffee235d6480001f33069e80001f0a9f2b,
  0x800002189f958000021aee6780000005d51380000b302bc480000b67e3f180000095044a800008c7e3bb,
  0x8002bbe95ee08000007cbede8000007e730e8000000cea75800001e9303280000200c2877ffffffb6b31,
  0x7fff9fa392c9800037b325d77ed26d367c5f800038e35b987ffd23096eb87fe80af12da67ffd23a09b22,
  0x801c322ab3e680025d8df50e7ffbc74bd4648bc08c039da5800003aafa057fff9f3233a57aefa202617f,
  0x8000e29641277fff2eeb94b180007fd9c4e78001b38fe70d7ffed2f37fa2800327627fd58003f2990cd9,
  0x8000131d8cca8000380f15e4800005c50e5e800019a54ec4800082af213780000f782ac0800076f8e372,
  0x837621578c9080000352db8e80000adb6854800002264a078000053606b9800029fccaf27fffff8157d9,
  0x7ffa64904a638076cf52862e80160964bcd28076a5411dac7fa3b4e2252b7bc22e75067e7fa3b2d74985,
  0x80854f2108237ffeb8cf30d18012254d53cf80213e3c79928010ee871fa07ffa743f551e8047e1d982df,
  0x7fff7d8191c980131b2a8f3480131cf923e77ffb059faa5f8008deffb6448008fd404c7280167ae1c21f,
  0x800095847608800002ba9b7c8002fbbf7b9d8002fd52cbfe80002ab01c0480026a4712c3800274992db8,
  0x800021acb1e880002234d872800003da7754800082989cc980008267942a7ffffeaf0972800091cdf4ac,
  0x8002b0b9e4187fd0caab8ad48002f98f5310807b10d3828f83f6ac2c4c05807b53eeb4177fe341549b2c,
  0x80062b466c0b800137b16ef77fd48bf27a2280019ba3b75f8010effc19e67faed5cc76208011e241f8ba,
  0x80000b0b281f7ffffb35306a80000cb676d980000fa6362f80006990e41580001623da277ffff2866bb8,
  0x800000ac86e080000317b4568000003cc4a4800001fca79f800003e81a817ffffcf7877b800003c6fa2c,
  0x800000084e4a80000020a7d980000105a6857ffffffe0fbe80000056816a800000fc52bb80000015570a,
  0x8002a9b6d2f97ff5dc2cd6ad7fa51189053f7ff5db732fee80171a2015298000000febfc8000003570ad,
  0x7920924fabfe8000517402e67ffec6312cf1783863a109eb7ffec0661de78002aa4f75157ec1bf03976b,
  0x8000e8d2d7a380087d3046447ff9886bde847ffebd30a4218036a5daeea57fffd71a9c2f8000539fcd01,
  0x800007ebe5658000211795767fffbe87d6837fff21264f967fff24a6933b7fffde0a8b2b80009ec24f79,
  0x7fffffe6a3737ffffebd254b800007d0fde8800001dae6147fffdf35289a7fffe2c744ef80000302bc49,
  0x8131c81430967fb6402e97c67fffff540c798000009f257c80000088d8e77ffffaaf870d7ffffa19ae8f,
  0x7fb6b0a4b782802af466c67d80067e5ac0637f9f82d942a68006723d54698131d57780aa89d78bf83832,
  0x8008dd01b9b77ffc7e5981fd80065f4e9f588003732880a580053874fafb80035064d416802b4fbe93b5,
  0x8021a56558f37ff882dae34f800b9a17ac22800c5672ceee800b34a41b1180e555d082bb7ffaee32f02a,
  0x8005121aec7880056890c65080003af78ca38003a0f86be58004004d4b8c7fffec9701ea8020aa4a3270,
  0x8000046a4e408000dcc67cc18000fa77d2587ffffe33153d8000e5b3fb0c8001069001b37fffff03fd36,
  0x8062d6f21b2a80149e180e3a7fa2b1caaf498014e2e8b9f382b8acabda3280003644f05e80003ccb84b3,
  0x80006eaa463f800fc9d8e8be8008e5cfb90b800377faca7980091f5c0be88062618ac5707fee6fef2de3,
  0x8000002621508000000ef13780063265d39480022f946ed07fffc717211080028ef9373a800ecc204d38,
  0x80000001756780000005366e800000165d0680000000a92f7ffffffda9fa7ffffffa78687fffffd2ac91,
  0x800000005e797ffffffff56780000000c7e280000006278a7fffffffef84800000000424800000012b1b,
  0x80000000058d80000000327b7ffffffffd548000000021088000000261c980000000008c800000000fd3,
  0x80000592eb377ffedb72d73e80000592db927fffbcc37afb7ffdc37a503f7fffbcc3801c8000425b1d04,
  0x7ffffeb917118000004fb4097fbdc0ae2ee28000004ef3317ffff6fbb23c8019e37ff1027ffff6fba0d8,
  0x802f3141460a80e4f8a025137ff5d9ce191d8db709ec40f57ffffffa97287ffffeb95fe97abf512a7bb5,
  0x80050b48409a7ffee08e69508020d2d0d0ab80231ca906a17ff71d511407800f80950ae0801137f94648,
  0x8000fb007a3a800147aa657a8000066f661780051fe996c48005e9a10fec80004dee62e180042ce194b9,
  0x86599f414478800039c3e4b4800048fd8a638000071cc6078000e03a39e280012581ec9c7ffffd9779ca,
  0x8015059e150e80e5c331e8457fd70199774980e60841cdb7803061dec3997f26ee9415af8030a0ee8ef3,
  0x7fff857c83f980057737903b8023c03bcc6b800102fefc3d80237cb6f66d8014f00242ab800812c875f8,
  0x8018ce667e2880917169eb087ffb157b6dc38008889a5ade7fffe3d8277e8005eef1bf408005908f6f73,
  0x8002fac5017d7fff6fba4b4b8014d31833b68015c8396f007ffa8eecac8480095d7cd50e800a2ccd54b2,
  0x80009ce13b108000bfc92ee9800003072c2a80033f7e7e62800394ac34af80002ec28b72800295e2408b,
  0x828cc46e25998000244a2e1780002b0e07fd80000425ce1a80008e00b67a8000aaa987cd7ffffe8edd45,
  0x8016fd3354088061c71eb5967fcf41622e9c806201a241e080786a17313f82e0003744c280789799e653,
  0x7ffee5b94e328005249e419d800fdc386d04800225827c6a8010063dbe298016caa429e97feb5025bf4e,
  0x8000145e00cb7fffff1f636680053f70a35f8002bfc404637fff4f7caf2d800319d82eed80045d20885a,
  0x7fffffe712a7800002eb4871800002e6f8627fffff36751e8000015e161680000185316d8000041467f7,
  0x8000001acee9800000008dfc80000074a69a80000074916c80000006e35d8000005eab6f8000006b29ac,
  0x8000000520d680000005ba89800000009fdc80000013ef4380000012d4f07fffffffc9858000001643d5,
  0x80000161dab8800aa1980f0880000169f2388000b4a80f8a8005d3bf2bff8000b4ae5f2b7fffc28aa79e,
  0x800003d776d9800001a99ae17fa3cc7b6982800001af0db28000193c70917fc58820fac180001942f9d8,
  0x822dbdc5a831800000a3864480000077dffc851e778a888680000082f3c5800003bf0d898da1c41cfe4b,
  0x8014e0c0fede7ffab3778ca2800939c6736a800a3aa2cf1a801b7bbefa15808965bb1a557ffa25dbb048,
  0x800312f04d0880037c6bd07b80002e5337e380027eadd00a8002fba7e2e87fff5989c4248013b1356aa9,
  0x8000043557de8000867b8dfc8000a9f85d407ffffe91a28280009635ad818000c1742209800003b1f34f,
  0x80794ca572b98095e38ce108839577f523cb8096072bb61383282a855d7f80002299376f80002afa7bb8,
  0x80029db7c4668013bcbe8d61801c734aa5f07fe62c012704801c6ec9866e80791ed38c987fc36a06748e,
  0x8003bdf32c907fffead85bda8003808f98688006308e72f28000b1b6fd5e80059cd583db8013be6e8f1e,
  0x7fb5ffba72f4801ea8649e2279a2c141160180050136b08d80055eba9f598000548b796d80012a95b450,
  0x7fe7a57775d07fe6bf5ae5987ffd551d192d7f188343bf0f7f162a0650ef8030e2959c5d7fb7c8458c80,
  0x80000aeb2e1c7ff9d7c21fc77ff98864e49e80001db3d9467fdc24cc92057fdb559fc2d27ffe97826415,
  0x7fb5ffba72f479a2c14115fb7ffe87503ae17ffe7797968a7fffe892bdd07ff9ea02d3e97ff9a2fb7dcb,
  0x7ffd551d192d7fe6bf5ae5987f188343bf0e8030e2959c5d7f162a0650ee7fb7c8458c80801ea8649e26,
  0x7ff9d7c21fc780001db3d9467ff98864e49e7fdc24cc92057ffe978264157fdb559fc2d27fe7a57775d0,
  0x8020fe4e3e9c7ffe87503ae17fffe892bdd07ffe7797968a7ff9ea02d3e980000aeb2e1c7ff9a2fb7dcb,
  0x805c171773ba7fe5e061d6e880356585574a803481737dfb809fd49781a982864bea8ed2801d06853e86,
  0x800ea72b09ef800e421b03b68000e9aa08e4800d3d95a415800ccba113627ffc0d2fbed0805d3bcd7ae7,
  0x8000176f8d358002856c90bf800262ec39c77ffff8c34af58003024032058002dae81eb1800017b4ae15,
  0x7f8db983b81d7fc9053a79937f556f9bb1f97fc9be2493d57cdcabd12ca18000aecf56cc8000a70eb754,
  0x7ffeec64004f7fee53738f427ff141f60774800416fff6147ff19e3baad37f8ccd2c9c41801f5e22cf47,
  0x7ffcec610d0d800008856da57ffd0839a7057ffc8b3669da7fffe85731977ffcab12279b7fee01d4db05,
  0x7d90d731434a80bd4709951c8006d906e8447fff3181b6dc7fff347b8abd7fffe68149987fff3ac13851,
  0x800113c4c7e57fa866a93d437fa7d76d30e4801581cf83ea7ff28762ffdf7ff21a57af8e7fc3ab7d5ece,
  0x7ffdf8b38f537ffffc8500247ff29b7134b67ff26a0e420a7fff503013777ff8f5343ee27ff8be512e95,
  0x7fff8563d7967fff81a38f917ffff588b9f57ffdc27bcc3e7ffdb1907bf5800005651fa27ffe0ba63d7c,
  0x7fc85d242798800cb0dc73797fc77cc6fcdb800325f09cc67ff655e1340280027990a9197e6f238ce0e9,
  0x7ffeeb94a7807ff79d078ed57fff9e48c6237ff74fa0fd597ffd3fbca8a87fffd8349d5b7ffce939ab3d,
  0x7ffffd099d167fffb98118c27ffe9e3d40fc800002fa7e6c7ffe83c259797fff09728c44800003c86dd2,
  0x8016da3aa5c68015cd67910f7ffabd70abe27fffbf67f23f]

private def branchW48 : ℕ := pack [
  0x8002089157cd7ff942049a277ef19b2ffa7e7ef163844ce580445fb5517d808853d0fe5476e889ca9d66,
  0x7ffd4ac824717ffd4e9c2f98800042b350637fd77172bc6e7fd7612bc7827ffe279a8bda8001f6d35ddf,
  0x7fffd42f0fc57ffefe0e14e77fff011e9bcc7ffffde0dd5c7ff94fc0ef857ff949c1939c80000be080e3,
  0x8002089157cc7ef19b2ffa7d80445fb551777ef163844ce4808853d0fe507ffeb33ce54f7ffeb289df52,
  0x800042b350637ffd4e9c2f987fd77172bc6d7ffe279a8bda7fd7612bc7828001f6d35dde7ff942049a27,
  0x7ffefe0e14e77ffffde0dd5c7fff011e9bcc7ff94fc0ef8580000be080e37ff949c1939c7ffd4ac82471,
  0x89cbc48392c38016d48965678016d48965678006779790ff7ffeb33ce54f7fffd42f0fc57ffeb289df52,
  0x80ba8bc6c3897fd826487a69802eb87a77f8802d152355407fe3668b84068534e8a26f947f9d09098a3c,
  0x801d1c744ffa801c5efc4440800124d6604d80120dc8282080113ac4e9ce800248504ec780bcb1455b55,
  0x800010cce51d8004ec1931e78004ab38156d7ffff721c3e58004ba859643800471bf5af57fffe6fc0cf9,
  0x7f2e4feac5c77fb2d6b0b97380236433080d7fb438e1cc367a345cb3e85e800124bf1c32800116585553,
  0x7ffebbd4794b7fdfbdd6d9ac7fe80e6594547ffd5afa34ae7fe8c15473c47f2c7a4fafba802c3a7520a3,
  0x7ffa64f5da45800009cf78e37ffa9c7680d07ffa17ab435e80001c8e2aed7ffa555aecfa7fdf1c0e3c44,
  0x80506b4585847ffda540b0148000a9a524628020755077357ffe99a482517fffe8f73db77ffea5e11b43,
  0x80138c4748ae7fa35f7e89717fa2fadbb41a80181533ef277d6653222daf7df16b8e49d88008951180c6,
  0x7feff5e1a1e07fff72a95e3e7fec623a22d87fec31862f497ffe92d386457f9da7a33bda7f9d32dccac1,
  0x7ffd31518f2a7ffd23af31d28000044321d57ffbdd30755d7ffbcc53358d80000e73a5fe7ff01e878e07,
  0x7fbaa7bd7e32800c0e75090c7fb9b1ba42c47f77a9a3bfca7fff144323417fff110196457fffebac074c,
  0x7ffb5ae782eb7ff446d3e3647fff7fe14db77ff3ccd6c0d17fe8dee1ecc58003bf0df88e7fe7aa943be1,
  0x800000c076f67fff07949bfe7ffddceb246a800004623c6d7ffdb2c8b0767ffbc590fff17fffe69f0223,
  0x7ffbc856621b7ffb372cd10080acb4e9adb37fff8ea13cd57ffff3288fc67fff865e10237fff2bd6d26a,
  0x800d99c41b327ffca2f9540a7ffebde9dced8072b620c6ed8017a3a1ca38801606b7ccd681abe68583bd,
  0x800214e909e2800216bfdada800018cd7bc98000ad57168b8000af352ff6800029995b4f800d94fa576e,
  0x80000010d85c800059aba65e80005a52e81d7fffff5603d2800040c03b6c8000418166767ffffdfd6c8a,
  0x800d99c41b327ffebde9dced800011a90434800011c40c4a8000023f25df800011dd74f580001209ea0f,
  0x800018cd7bc9800216bfdada8000ad57168b800029995b4f8000af352ff6800d94fa576e7ffca2f9540b,
  0x800059aba65e7fffff5603d280005a52e81d800040c03b6c7ffffdfd6c8a800041816676800214e909e2,
  0x7ffd8147cdc2800011a904348000023f25df800011c40c4a800011dd74f580000010d85c80001209ea0f,
  0x802f24e23ae68d203ed15c9d7fffc6d47b217fffc6d47b217f8149ecfb117ffef4c6c8f17ffef4c6c8f1,
  0x80650a035ddb8064004c0cd87fe87b05d589802c83c88879802bb34a7ecf802e9f20ca5682c1add4570a,
  0x7fffff81ef4a800fc6258ecf800f6a5cc1098000bba98e0c800c8253141b800c1a591ff07fff692fb352,
  0x8000ab0d55af80000fec417d8002b295bcc18002934b29fd7ffffa42c3618002fc651a3f8002d884fbf9,
  0x801904f6dc9c7f96cc98dfbf7fdc5d6dba167fcb1e08add37fdd2138fd337d155871feb88000b21c8ad7,
  0x7fef8914d98e7fff3799069c7fefe314d8377ff487e8b3dd8000b9fed07a7ff4eb176ee37f95c7262698,
  0x7fff5967aa467ffd341e5403800006220e987ffd5309c9b27ffd23e504787fffffcd5e2f7ffd46105a6c,
  0x7fffb632aaf080a3db7107e68017c6bf2e0a801a185c37c87febdff3c39d7fff529dd5847ffff103ce7c,
  0x8013f44f9a4a7fe4ebcb1cfb7f0c0b893933811af67f38468006e96bf5477ff3fbcb4f237ffd7161747c,
  0x80011f9f2a5280012228c3a8800085a3b4b07fdf2e1143fc7fdf4d2c9a9f80088b7f3ee18013f8bd8c20,
  0x8000022bc0937fffe43cc0617fffe4f3b7587ffffdf401e27ffb3dfbd5227ffb47c5a5757fffb97081aa,
  0x80210b7d5d687ffe0436e14d7ffff0e8710c7ffff13f8e7f8000003d4bd97fff3eeb41627fff42fc85ec,
  0x80004d862f5c8004ff064d2f8001b622c06c8000753a23bb80017d6992b980215346dc2a7ff57fd51db5,
  0x8000dd91397c7ffffde770858000d29ca72d80009d0424b17ffffa182b5180008884858b80051e55cd3f,
  0x7f8734f53baa80002b7857f180000563944380002980d3038000293f9e5a800000316124800022f3787d,
  0x80142ab625727fb7e057df4f7ff7a65c2f6e7ff7459744e083d77c37b07c8095dc190886809579325608,
  0x80001086b5538012df6c5fcd8012e7ab1d477ffbed8f08e48002d2654d8d809d0de2964d8015518336fa,
  0x80007432abd57ffffe8fab998002ede953c28002f10396c280001f31a3718001953d714d800197f3dc42,
  0x80001d1693e580001d526f568000000cb93b80007f9f85dd800080ba3dd47fffff234b0c8000730ee5c1,
  0x8012df6c5fcd7ffbed8f08e48012e7ab1d478002d2654d8e80001951b6e18000197e859e80000330c152,
  0x80007432abd58002ede953c280001f31a3718002f10396c28001953d714d80001086b553800197f3dc42,
  0x8000000cb93b80001d526f5680007f9f85dd7fffff234b0c800080ba3dd48000730ee5c17ffffe8fab99,
  0x7ff81d8dab147ff81d8dab1480028e4124f880001951b6e180000330c1528000197e859e80001d1693e5,
  0x89f2618750877fff20cf330c7fff20cf330c7dc1e02d6bb18000130907478000130907477f229c7683c4,
  0x80657e31f25b7fe98637eb368011a427125a8010a24f8b2b8002470e8dee82d886aa980f7f763088fbad,
  0x800fcfafa750800f59e17bb78000a978d3908008aed67c2980082c9137a18000b9f484ba8066d43eca97,
  0x800008bcbb498002ab5db9cb800282f121187ffffad98f1d800264c0048e800237d73ab57ffff6028164,
  0x7f92a56fce797fcc40f709bd8007944f46b17fccdb8a30777cff21ad744480009619df7380008d3100d7,
  0x7fff52506e3c7fef0f783ad87ff1da1f4ab37ffef15f52637ff2279512fc7f91dd42b6bd8017584a2aac,
  0x7ffd0ee49c1f80000543e3907ffd267eddf27ffca921630c80000c90cdf47ffcc3da46067feeca68cef4,
  0x7fb28fab5f547fed15426dc77feec436ea2b80b281bf28d77fff388865937ffff14fe1987fff3dcee3ae,
  0x8006e3575f6680079dfcd29f7ffe35dac4677fff4ed227337ffe8886d4d880164aa166d5801943bbf9ff,
  0x7fd72878cce98006858f3ef97f9a24b527a07f9927c5b3fe801c1f9dcdd37f09623a02f97cfad0f5fe6f,
  0x7ff922a50ced7ff8aa8e56e37fffd598eb457feea27a23fb7fee20d7ef077ffee9c8684f7fd88624013b,
  0x7fffed3818397ffebc57d1d67ffe92dc37fb800001403a927ffcd600cbae7ffca95e15b68000093c1fc5,
  0x7ffcbd28cba27fa682c6834a801b2db3f44a7fa53c54f8b38014469367a57fff565ce2467fff4d6e9260,
  0x800012c2ce3d7ffe6bf0f4f17ff2b439a37a7fff3b29be597ff20d90ed067ffe7b79261f7ffe5ad1e404,
  0x7fffbc6065e47fffff64fd137fff877b54aa7ffddb968dd880000536ed4b7ffda22f61557fff05562007,
  0x7e4d87d1404d7f9abd330df57f9a7063156f83e982b0ffa87fff94ab45cf7ffff164f5737fff8935b720,
  0x8012b574d3fe802abc6221967ff922cc80857ff8f0b856817ff7c569452e8085abe586ba8085243d4137,
  0x8000007fc3f88004f943e5038004fa2a4dd07fff0e29e0f380011220c5c680291641ea558013efc0047a,
  0x8000206267697fffffc3b01c8000c6cea3598000c6ea58368000075b6159800078a999758000772d1512,
  0x80000839773c800008053e118000000234f28000220f398e8000221baba47fffffcb639b800020d452cd,
  0x8004f943e5037fff0e29e0f38004fa2a4dd080011220c5c7800006c5357f800006c40071800000d970d6,
  0x8000206267698000c6cea3598000075b61598000c6ea5836800078a999758000007fc3f88000772d1512,
  0x8000000234f2800008053e118000220f398e7fffffcb639b8000221baba4800020d452cd7fffffc3b01c,
  0x7ffc7b6916c57ffc7b6916c580078d30f40a800006c5357f800000d970d6800006c4007180000839773c,
  0x7af2c3cb46727fffa01d430b7fffa01d430b7ed477267ef88000e604cbf18000e604cbf17fb7cdabbf8b,
  0x8058bb6f200b8002fa0a3b2181192618932b8267af743c5d8bc1253f49f180001f74cd2480001f74cd24,
  0x800ff5697db4800fd3c0fe8980003830ec78802ca3623baf802c59864dca7ff7352a5b77805903b21a56,
  0x7ffffdfa9db780030bd7eace80030026d48f7ffffca93d8f8007b952a2c380079f5694c2800042c7091d,
  0x80394ef3f84d7ed1a77215f78000a49433908000a26073e58000124a2140800173a35ae780016b23d0fe,
  0x8000b6ce685d800688662dcf7fd9604ea2d4800aaa1a4e327fd9ea32d12e8038f4d5b4477fdc2a78b424,
  0x8000b36dd2897ffffd0549408000c3dc91137ffac627d7417fffa77918387ffaf5306ff58006587feaf1,
  0x7f8af0364c5d800017805f76800005f69a3380001adc33c67fff3eb875e0800002bab70c7fff4f36924f,
  0x8013b7485c4f7fe89f696cca7ff730e068877ff81cfb2b58820f8fab0896808676302d94808736773ad6,
  0x87897769ac52800661616dc57fdec17b22ca7fffb7a5f201800052e296007fc9b7ac2e1b801281e10d08,
  0x7ffc23cd315f7ffca9eb6f13800609ad3c8d80df9c526f4480dfd23598bb7fc6529f17267f81b0b3fcdf,
  0x7ffff628399f8001d9162b4a800205b7fd927fffc524421d80216a5fa63580218db3750a80018ab13e77,
  0x800112e617c68000240929ea8000bd57deda8000cddb6e1d800001de289b80057f504a9d80058b3ab8c2,
  0x7fffd44756648016f7e90afb80e9d719963b7fd2b505fa2e80e9d92c2987803be1952f6b800110330700,
  0x8005faf19a767ffff6b2dd7c80061046abd980247ba430708001624a39a8802484f1aa548016b55c670e,
  0x80013e2441e08001719b34ec8000005a1b2980017a254d0080063ee751897ffff60ada89800641d84f66,
  0x7fe5b1110b3186754c65537481a6adfc318881a670a14e4f7e912567d9ad80013d37733a800027f8149b,
  0x80002945ceb07ffff7bcb88f7f55e2f987ab803c15fc7a03803bb341ba1d7fb6bd309c657fe5fc6818fc,
  0x7ff9f32c0d2b8001a74b3c2b8004149bbe5f7fcb702cb4e4800b03fd1fcf8008fac8845c7f97d14c4c25,
  0x7fff1ae7546c7fff19b5d0347ffff4d90726800039fc4d6f800030c945e57fffd00be0707ff9f32eeebf,
  0x7ffffff17a277fffdaad5c697fffda4debaa80000046620d7ffff9358d807ffff645138a800001cb37d8,
  0x7ff9f32c0d2b8004149bbe5e7ffff8d963697ffff8b9dc2c7fffff08ec497ffffc7240507ffffb43114a,
  0x7ffff4d907267fff19b5d034800039fc4d6f7fffd00be070800030c945e57ff9f32eeebf8001a74b3c2a,
  0x7fffdaad5c6980000046620d7fffda4debaa7ffff9358d80800001cb37d87ffff645138a7fff1ae7546c,
  0x8025a881d4f87ffff8d963697fffff08ec497ffff8b9dc2c7ffffc7240507ffffff17a277ffffb43114a,
  0x7ffb4c67309c7ec805ab016580034cda8a0780034cda8a077f0b9f46641a7fdd423228db7fdd423228db,
  0x7fff538e65e07fff538e65e079242358e6de800034dcf1a7800034dcf1a778414214506a7ffb4c67309c,
  0x7ff6c574bf177ff8eb34b4dd7ff7c7755f7e7ffebb6b1868812e1d45df3f7f4c755e39728036c4bebeb2,
  0x8006152faddb800045204cc68001a9befaa58001161444b880005dbfe6e7802abd152e9680293817aec3,
  0x8001260a80708000f80a78aa7ffffde646028000bc203a20800089393c037ffffb6101ed80069b1e7cd3,
  0x7fe015f82155800990cac65e7fdf8beba4ea7efec0fc841e8000315fb6c580002743cb33800000bfe887,
  0x7ffa09c1c5fe7ff94a2344607fff7136fb5c7ff903ef465f7fdb3e83132880078b0b07007fda83ec4750,
  0x800001a40f777ffef876f0cc7ffe9e10eaca800005a1ac737ffe85e0202c7ffa49f0e1357fffc9989aab,
  0x7fff336179c87fffd23cfd6d8336227a39df7fffafd7eaf17ffff8b123237fffab069a037fff0e8ed417,
  0x8004ee4246908006942bb0418006fbbe4c577fec47db89cd8072333e8a21807320a9adde7f752bc6a547,
  0x80066a8eeca67fffe29d18d38001eccd901380025daf1b5380007394ae748010dd2f51ba801209e8c0fb,
  0x7ff89bb55c0780003b5116c17fc101a9790e7fbe9220ecae800e52ad32bc7fe72386533b7de1cb53f803,
  0x7fff4fd0d7eb7ffe3036740b800001c723957ff6fe07ec397ff5c1e0ea037fff8ecba2d27ffbdf4e91ea,
  0x7ffff4c34cb07ffff6c3e8957fff93e777e37fffffece7777ffeabe342db7ffe3eec09ab80000339281d,
  0x8012ab6823117fc93abeab3e800abc5311f67fc69851217580a05c5c0e1f7fffbc12b9c77fffa66909b9,
  0x80002aaebf8d80022d3be8147ff9c3d900ca7fffdd1ea1297ff86e0b6a0b80163206d70b7ffaad92e655,
  0x8000a814a9c47ffffeafc02180003d4da6487fff5f6185767fffffd40be47ffee991f3d8800363eee2e7,
  0x7e5cbe7033dd7ffea03b9a2a7ffe6ba14c3289b2cd6c0a327fffe6f6fc8f7ffff76e59397fffcf8cbf17,
  0x803481f62b1a800ee3f42e8e80148ba50cc680146959389e7fc472e1c16e815a6eaaa305815a200cbc1d,
  0x800ac02b9d688008a04466987fffa7413cf980068d60008a800667ff1bb480015d0c39488034e58a7d2b,
  0x80000085ad327fffffd1ff457ffffd900d277ffffd919463800000d9bda7800004cf32ce7fffe97358c4,
  0x80000013b7798000000d8e86800000018c0d7fffffac45ff7fffffaa44fc7ffffffb1953800000991daf,
  0x7fffffffa53f8000000393a0800000010d667ffffffff3b37ffffff3aec87ffffff3150a8000000019d2,
  0x80000085ad327ffffd900d27800000d9bda77ffffd919463800004cf32ce7ffffffde0117ffffffda421,
  0x800000018c0d8000000d8e867fffffac45ff7ffffffb19537fffffaa44fc800000991daf7fffffd1ff45,
  0x8000000393a07ffffffff3b3800000010d667ffffff3aec88000000019d27ffffff3150a80000013b779,
  0x7ffdc1b317617fffba4dbb747fffba4dbb7480004d93705e7ffffffde0117fffffffa53f7ffffffda421,
  0x8000007f51ca8019e3904db77ffff6b302ff7ffff6b302ff7ffedb2b8d2b800006fd4d98800006fd4d98,
  0x8000000185c68000000185c67abf512d06587ffffeb0c2e67ffffeb0c2e67fbdc0afcbd68000007f51ca,
  0x8db709ecc4dd]

private def branchW64 : ℕ := pack [
  0x800e9a1b36087ffede7031a78061e02c2844806096f5df0e7feb91369994803d6fe04b75830f57ef8c6f,
  0x8003d6a6a3a5800347900489800003cf912780100554afe1800f61f4f0128000a9afc3c9801037de8b6c,
  0x800010a82e498000edc149628000bd16a88b7fffffea1e1e8002e6c35c678002ae572fc87ffffafe3050,
  0x7ffec6415608805c14ab8eef7fe71a676e73805aea8d52527fcd43841004800094d60ad5800089c3ed6a,
  0x7fffe78941608000d9d0b4e7800e39ae4f218000abb2c6b8800da5f0eab780003b58d9c180027df5db99,
  0x800081881bd5800000c6ed55800055aa973e8002756da7887ffffbae1fc580024265a38180015ae1ba59,
  0x81e2f76c62c280cdd192e98080cdf5562c3184335d53c07280007a1237c180000e8594d6800070112678,
  0x801ac9e14fd97ff3244096af8027afda2f898027dfea4d127fcc151e7a3080a23712871480a265a525b3,
  0x8004aea2d34f80050e35ba827ffe909430a88007b372d0318008892abb9c800202fd6176801aa2322265,
  0x80940482d5a380921f78f7ae7fdad34ce8677fe4e4c9595884d3f02d46488005ae4f5f147fff46aaa57a,
  0x7fffe6bf2dcc80174ab16ec580165a36d05680010df394888007e93ddcb18005896429fe800238c7ebca,
  0x8000b7f9c6b3800000d1a4aa8004169654c48003c386de117ffff8dc23e580034f5fa3d780027d1e2d02,
  0x7fdda79e4c9c8095b8041052802bfd5a25a68000cd3bb36c8000bcf20b34800017eb7c528000ff7386c6,
  0x80186e057a3980010cad29da801773a2254a80120b1a08af7fffece9bb1b800f917946888097b0c30c3b,
  0x8000f9866f0180045e6b5b307ffff86ca1ac800407f124368004e253be6e7ffff8aadaef8004072f2c8a,
  0x8144cd107a0686a0ae5e19308000de326b7980001945ec458000cd3bb4388001440b332d80000045b173,
  0x803ed31672d2803eb4a00aae7fae1601e6e6810023ca9f7681000646028a82fa02f060048144e3bb1fd1,
  0x7ffdbc4af9ac800d12d35961800c8b5eacab80032c897450802a31728d50802a184b9df27febb65e96bd,
  0x7ffff5ac7e1c8001c58b3af080064828eb4d8002ae6945e67ffedb9601078007ccdc29f180079048eca3,
  0x80000062bd26800002678108800001f05723800000d35cca8000361589b18000358c52dc7ffff25ab9e1,
  0x8000015fc76c7ffffffd64488000010ed8da800000e43bc17ffffff6a5928000086adfe48000082dac15,
  0x80000048df0680000044f82180000008c59e8000004f68e780000041fcc3800000004d968000017524e7,
  0x800002678108800000d35cca800001f057238000361589b17ffff25ab9e18000358c52dc7ffff5ac7e1c,
  0x8000015fc76c8000010ed8da7ffffff6a592800000e43bc18000086adfe480000062bd268000082dac15,
  0x80000008c59e80000044f8218000004f68e7800000004d9680000041fcc38000017524e77ffffffd6448,
  0x80003424562380003424562380065883467580010bfefc3280010bfefc328001086f305380000048df06,
  0x7fa3cd0ee74180000a47a62380000a47a6237fc5849fd784800029279a3c800029279a3c800a92612650,
  0x80000148740f851e7767edde800002195f7a800002195f7a8da1c3e3abd5800006e75725800006e75725,
  0x822dbdd2755e80000148740f]

private def branchW : Table := decode (branchW0 +
  (branchW16 <<< 6528) +
  (branchW32 <<< 25344) +
  (branchW48 <<< 56448) +
  (branchW64 <<< 99840))

private def testRow := checkRow 67 branchA branchL branchW den 10000000000
  238314295954442 29163015377817 70827557585166
  58160337445839257992742985963074208823882101239000000000000

private lemma every_join {p : ℕ → Bool} {m k : ℕ} (h : every m p = true)
    (h' : every k (fun i => p (m + i)) = true) : every (m + k) p = true := by
  induction k with
  | zero => exact h
  | succ k ih =>
    change (every k (fun i => p (m + i)) && p (m + k)) = true at h'
    obtain ⟨ha, hb⟩ := (Bool.and_eq_true _ _).mp h'
    exact (Bool.and_eq_true _ _).mpr ⟨ih ha, hb⟩

set_option maxHeartbeats 5000000 in
-- Bound the kernel computation to rows 0 through 2.
private theorem rows0 : every 3 testRow = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
-- Bound the kernel computation to rows 3 through 5.
private theorem rows3 : every 3 (fun i => testRow (3 + i)) = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
-- Bound the kernel computation to rows 6 through 8.
private theorem rows6 : every 3 (fun i => testRow (6 + i)) = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
-- Bound the kernel computation to rows 9 through 11.
private theorem rows9 : every 3 (fun i => testRow (9 + i)) = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
-- Bound the kernel computation to rows 12 through 14.
private theorem rows12 : every 3 (fun i => testRow (12 + i)) = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
-- Bound the kernel computation to rows 15 through 17.
private theorem rows15 : every 3 (fun i => testRow (15 + i)) = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
-- Bound the kernel computation to rows 18 through 20.
private theorem rows18 : every 3 (fun i => testRow (18 + i)) = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
-- Bound the kernel computation to rows 21 through 23.
private theorem rows21 : every 3 (fun i => testRow (21 + i)) = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
-- Bound the kernel computation to rows 24 through 26.
private theorem rows24 : every 3 (fun i => testRow (24 + i)) = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
-- Bound the kernel computation to rows 27 through 29.
private theorem rows27 : every 3 (fun i => testRow (27 + i)) = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
-- Bound the kernel computation to rows 30 through 32.
private theorem rows30 : every 3 (fun i => testRow (30 + i)) = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
-- Bound the kernel computation to rows 33 through 35.
private theorem rows33 : every 3 (fun i => testRow (33 + i)) = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
-- Bound the kernel computation to rows 36 through 38.
private theorem rows36 : every 3 (fun i => testRow (36 + i)) = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
-- Bound the kernel computation to rows 39 through 41.
private theorem rows39 : every 3 (fun i => testRow (39 + i)) = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
-- Bound the kernel computation to rows 42 through 44.
private theorem rows42 : every 3 (fun i => testRow (42 + i)) = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
-- Bound the kernel computation to rows 45 through 47.
private theorem rows45 : every 3 (fun i => testRow (45 + i)) = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
-- Bound the kernel computation to rows 48 through 50.
private theorem rows48 : every 3 (fun i => testRow (48 + i)) = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
-- Bound the kernel computation to rows 51 through 53.
private theorem rows51 : every 3 (fun i => testRow (51 + i)) = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
-- Bound the kernel computation to rows 54 through 56.
private theorem rows54 : every 3 (fun i => testRow (54 + i)) = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
-- Bound the kernel computation to rows 57 through 59.
private theorem rows57 : every 3 (fun i => testRow (57 + i)) = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
-- Bound the kernel computation to rows 60 through 62.
private theorem rows60 : every 3 (fun i => testRow (60 + i)) = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
-- Bound the kernel computation to rows 63 through 65.
private theorem rows63 : every 3 (fun i => testRow (63 + i)) = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
-- Bound the kernel computation to the final row.
private theorem rows66 : every 1 (fun i => testRow (66 + i)) = true := by
  decide +kernel

private theorem branchCheck :
    checkCholeskyResidual 67 branchA branchL branchW den 10000000000
      238314295954442 29163015377817 70827557585166
      58160337445839257992742985963074208823882101239000000000000 = true := by
  refine (Bool.and_eq_true _ _).mpr ⟨by decide +kernel, ?_⟩
  have h3 := rows0
  have h6 : every 6 testRow = true := every_join (m := 3) (k := 3) h3 rows3
  have h9 : every 9 testRow = true := every_join (m := 6) (k := 3) h6 rows6
  have h12 : every 12 testRow = true := every_join (m := 9) (k := 3) h9 rows9
  have h15 : every 15 testRow = true := every_join (m := 12) (k := 3) h12 rows12
  have h18 : every 18 testRow = true := every_join (m := 15) (k := 3) h15 rows15
  have h21 : every 21 testRow = true := every_join (m := 18) (k := 3) h18 rows18
  have h24 : every 24 testRow = true := every_join (m := 21) (k := 3) h21 rows21
  have h27 : every 27 testRow = true := every_join (m := 24) (k := 3) h24 rows24
  have h30 : every 30 testRow = true := every_join (m := 27) (k := 3) h27 rows27
  have h33 : every 33 testRow = true := every_join (m := 30) (k := 3) h30 rows30
  have h36 : every 36 testRow = true := every_join (m := 33) (k := 3) h33 rows33
  have h39 : every 39 testRow = true := every_join (m := 36) (k := 3) h36 rows36
  have h42 : every 42 testRow = true := every_join (m := 39) (k := 3) h39 rows39
  have h45 : every 45 testRow = true := every_join (m := 42) (k := 3) h42 rows42
  have h48 : every 48 testRow = true := every_join (m := 45) (k := 3) h45 rows45
  have h51 : every 51 testRow = true := every_join (m := 48) (k := 3) h48 rows48
  have h54 : every 54 testRow = true := every_join (m := 51) (k := 3) h51 rows51
  have h57 : every 57 testRow = true := every_join (m := 54) (k := 3) h54 rows54
  have h60 : every 60 testRow = true := every_join (m := 57) (k := 3) h57 rows57
  have h63 : every 63 testRow = true := every_join (m := 60) (k := 3) h60 rows60
  have h66 : every 66 testRow = true := every_join (m := 63) (k := 3) h63 rows63
  have h67 : every 67 testRow = true := every_join (m := 66) (k := 1) h66 rows66
  exact h67

end Degree8

/-- Strict positivity of the 22-coordinate separator stiffness. -/
theorem degree8_branchStiffness_posDef :
    (of fun i j : Fin 22 => S i.val j.val).PosDef := by
  have h := checkCholeskyResidual_sound smallCheck
  simpa only [scaled, Int.cast_ofNat, S] using h

/-- Strict positivity of the full 67-coordinate Test 1 difference. -/
theorem degree8_branchTest_posDef : branchTest.PosDef := by
  rw [branchTest_eq]
  exact checkCholeskyResidual_sound branchCheck

/-- In the outer normalization the kernel, stiffness and root loss all acquire
the same positive factor. -/
theorem degree8_normalized_posDef :
    ((r : ℝ) • (of fun i j : Fin 22 => S i.val j.val)).PosDef ∧
    ((r : ℝ) • branchTest).PosDef := by
  obtain ⟨_, _, _, _, _, _, hr, _⟩ := degree8_outer_params_valid
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  exact ⟨degree8_branchStiffness_posDef.smul hr', degree8_branchTest_posDef.smul hr'⟩

end Paley.Tree

end
