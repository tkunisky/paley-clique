/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Tree.BernsteinPositivity

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The rank-three kernel of Lemma 20.3 (`lem:kernel`)

The grid and inverse Bernstein matrix follow the verification certificate. Both interpolation
and subdivision use integer numerators, with a common scale on each rectangle.
-/

public section

namespace Paley.Higher

open Finset Matrix Paley.Tree

/-- Abscissae in thousandths, on the same scale as the vector coordinates. -/
@[expose] def knotXInt : Fin 11 → ℤ :=
  ![0, 10, 40, 120, 360, 1000, 3000, 9000, 27000, 81000, 200000]

/-- The rows of the table of `1000 r` in Lemma 20.3 (`lem:kernel`). -/
@[expose] def knotVecInt : Fin 11 → Fin 3 → ℤ :=
  ![![833, 427, 345], ![797, 140, 1], ![604, -270, -316],
    ![276, -594, -285], ![-83, -692, -20], ![-431, -453, 296],
    ![-643, -38, 249], ![-599, 316, -145], ![-390, 393, -296],
    ![-65, 241, -169], ![-15, 149, 179]]

/-- The eleven breakpoints of the kernel. -/
@[expose] noncomputable def knots (i : Fin 11) : ℝ := knotXInt i / (1000 : ℝ)

/-- The values of the vector at the breakpoints. -/
@[expose] noncomputable def knotVec (i : Fin 11) (k : Fin 3) : ℝ :=
  knotVecInt i k / (1000 : ℝ)

/-- The second diagonal of the exterior kernel. The local namespace avoids a name
collision with the identical formula in `SixGramExterior`. -/
@[expose] noncomputable def ExteriorKernel.kernelQ0 (x y : ℝ) : ℝ :=
  (172 * (x + y) + 3300 * (x ^ 2 + y ^ 2) + 25 * (x ^ 3 + y ^ 3) + 31554 * x * y) /
    20000

open ExteriorKernel

/-- De Casteljau left boundary scaled by sixteen, applied to each column. -/
@[expose] def split2DLeft (C : Matrix (Fin 5) (Fin 5) ℤ) : Matrix (Fin 5) (Fin 5) ℤ :=
  of fun i j =>
    ![16 * C 0 j, 8 * (C 0 j + C 1 j), 4 * (C 0 j + 2 * C 1 j + C 2 j),
      2 * (C 0 j + 3 * C 1 j + 3 * C 2 j + C 3 j),
      C 0 j + 4 * C 1 j + 6 * C 2 j + 4 * C 3 j + C 4 j] i

/-- De Casteljau right boundary scaled by sixteen, in increasing parameter order. -/
@[expose] def split2DRight (C : Matrix (Fin 5) (Fin 5) ℤ) : Matrix (Fin 5) (Fin 5) ℤ :=
  of fun i j =>
    ![C 0 j + 4 * C 1 j + 6 * C 2 j + 4 * C 3 j + C 4 j,
      2 * (C 1 j + 3 * C 2 j + 3 * C 3 j + C 4 j),
      4 * (C 2 j + 2 * C 3 j + C 4 j), 8 * (C 3 j + C 4 j), 16 * C 4 j] i

/-- Check every control on the closed rectangle. -/
@[expose] def checkEntries2D (C : Matrix (Fin 5) (Fin 5) ℤ) : Bool :=
  (List.finRange 5).all fun i => (List.finRange 5).all fun j => decide (0 ≤ C i j)

/-- Bisect the first parameter and exchange the two axes at each internal node. -/
@[expose] def verifyBernstein2D : ℕ → Matrix (Fin 5) (Fin 5) ℤ → Bool
  | 0, C => checkEntries2D C
  | d + 1, C => checkEntries2D C ||
      (verifyBernstein2D d (split2DLeft C)ᵀ && verifyBernstein2D d (split2DRight C)ᵀ)

/-- Numerator at the quarter-grid point `k`, with denominator 4000. -/
@[expose] def gridNum (f : Fin 11 → ℤ) (I : Fin 10) (k : Fin 5) : ℤ :=
  (4 - (k.val : ℤ)) * f I.castSucc + k.val * f I.succ

/-- Determinant at the grid point multiplied by `20000 * 4000 ^ 5`. -/
@[expose] def gridDet (I J : Fin 10) : Matrix (Fin 5) (Fin 5) ℤ :=
  of fun k l =>
    let x := gridNum knotXInt I k
    let y := gridNum knotXInt J l
    let p := fun h => gridNum (fun i => knotVecInt i h) I k *
      gridNum (fun i => knotVecInt i h) J l
    (4000 ^ 2 - (p 0 + p 1 + p 2)) *
      (172 * 4000 ^ 2 * (x + y) + 3300 * 4000 * (x ^ 2 + y ^ 2) +
        25 * (x ^ 3 + y ^ 3) + 31554 * 4000 * x * y) -
      5000 * 4000 ^ 3 * (x + y) ^ 2

/-- The inverse of evaluation at the five equally spaced nodes, multiplied by 36. -/
@[expose] def invBernstein4 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![36, 0, 0, 0, 0; -39, 144, -108, 48, -9; 26, -128, 240, -128, 26;
    -9, 48, -108, 144, -39; 0, 0, 0, 0, 36]

/-- Multiply a column by the integer inverse matrix, expanding the short sum. -/
@[expose] def transform4 (f : Fin 5 → ℤ) (i : Fin 5) : ℤ :=
  let r := invBernstein4 i
  r 0 * f 0 + r 1 * f 1 + r 2 * f 2 + r 3 * f 3 + r 4 * f 4

/-- Integer controls obtained by applying the inverse in each variable. -/
@[expose] def rectCtrl (I J : Fin 10) : Matrix (Fin 5) (Fin 5) ℤ :=
  of fun i j => transform4 (fun k => transform4 (gridDet I J k) j) i

/-- Evaluation on the tensor product of the two degree-four Bernstein bases. -/
@[expose] noncomputable def bernstein2DEval (C : Matrix (Fin 5) (Fin 5) ℤ)
    (u v : ℝ) : ℝ :=
  ∑ i : Fin 5, ∑ j : Fin 5, bernsteinBasis 4 i u * bernsteinBasis 4 j v * (C i j : ℝ)

theorem bernstein2DEval_nonneg_of_entries {C : Matrix (Fin 5) (Fin 5) ℤ}
    (h : ∀ i j, 0 ≤ C i j) (u : ℝ) (hu : u ∈ Set.Icc 0 1)
    (v : ℝ) (hv : v ∈ Set.Icc 0 1) : 0 ≤ bernstein2DEval C u v := by
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (mul_nonneg
    (bernsteinBasis_nonneg _ _ hu.left hu.right)
    (bernsteinBasis_nonneg _ _ hv.left hv.right)) ?_
  exact_mod_cast h i j

theorem bernstein2DEval_transpose (C : Matrix (Fin 5) (Fin 5) ℤ) (u v : ℝ) :
    bernstein2DEval Cᵀ u v = bernstein2DEval C v u := by
  unfold bernstein2DEval
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by
    rw [transpose_apply, mul_comm (bernsteinBasis 4 i u)]

private noncomputable def eval4 (f : Fin 5 → ℤ) (u : ℝ) : ℝ :=
  ∑ i : Fin 5, bernsteinBasis 4 i u * (f i : ℝ)

private theorem eval4_eq (f : Fin 5 → ℤ) (u : ℝ) :
    eval4 f u = (1 - u) ^ 4 * f 0 + 4 * u * (1 - u) ^ 3 * f 1 +
      6 * u ^ 2 * (1 - u) ^ 2 * f 2 + 4 * u ^ 3 * (1 - u) * f 3 + u ^ 4 * f 4 := by
  rw [eval4, Fin.sum_univ_five]
  norm_num [bernsteinBasis, Nat.choose]
  ring

private theorem eval_columns (C : Matrix (Fin 5) (Fin 5) ℤ) (u v : ℝ) :
    bernstein2DEval C u v = ∑ j : Fin 5, bernsteinBasis 4 j v * eval4 (fun i => C i j) u := by
  rw [bernstein2DEval, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [eval4, Finset.mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem bernstein2DEval_splitLeft (C : Matrix (Fin 5) (Fin 5) ℤ) (s v : ℝ) :
    bernstein2DEval (split2DLeft C) s v = 16 * bernstein2DEval C (s / 2) v := by
  rw [eval_columns, eval_columns, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_left_comm (16 : ℝ), eval4_eq, eval4_eq]
  congr 1
  norm_num [split2DLeft]
  ring

theorem bernstein2DEval_splitRight (C : Matrix (Fin 5) (Fin 5) ℤ) (s v : ℝ) :
    bernstein2DEval (split2DRight C) s v = 16 * bernstein2DEval C ((1 + s) / 2) v := by
  rw [eval_columns, eval_columns, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_left_comm (16 : ℝ), eval4_eq, eval4_eq]
  congr 1
  norm_num [split2DRight]
  ring

private theorem entries_sound {C : Matrix (Fin 5) (Fin 5) ℤ} (h : checkEntries2D C = true) :
    ∀ i j, 0 ≤ C i j := by
  simpa [checkEntries2D, List.all_eq_true] using h

/-- An accepted tree proves nonnegativity everywhere on the closed unit square. -/
theorem verifyBernstein2D_sound {depth : ℕ} {C : Matrix (Fin 5) (Fin 5) ℤ}
    (h : verifyBernstein2D depth C = true) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, 0 ≤ bernstein2DEval C u v := by
  induction depth generalizing C with
  | zero => exact bernstein2DEval_nonneg_of_entries (entries_sound h)
  | succ d ih =>
    rw [verifyBernstein2D, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with he | ⟨hl, hr⟩
    · exact bernstein2DEval_nonneg_of_entries (entries_sound he)
    rintro u ⟨hu, hu'⟩ v hv
    by_cases hm : u ≤ 1 / 2
    · have hh := ih hl v hv (2 * u) ⟨by linarith, by linarith⟩
      rw [bernstein2DEval_transpose, bernstein2DEval_splitLeft,
        show 2 * u / 2 = u by ring] at hh
      linarith only [hh]
    · have hh := ih hr v hv (2 * u - 1) ⟨by linarith, by linarith⟩
      rw [bernstein2DEval_transpose, bernstein2DEval_splitRight,
        show (1 + (2 * u - 1)) / 2 = u by ring] at hh
      linarith only [hh]

/-- The formula for the controls is the integer matrix product `R M Rᵀ`. -/
theorem rectCtrl_eq_mul (I J : Fin 10) :
    rectCtrl I J = invBernstein4 * gridDet I J * invBernstein4ᵀ := by
  ext i j
  simp only [rectCtrl, of_apply, transform4, Matrix.mul_apply, transpose_apply,
    Fin.sum_univ_five]
  ring

/-- Abscissa on segment `I`, with parameter `u` in the unit interval. -/
@[expose] noncomputable def segmentX (I : Fin 10) (u : ℝ) : ℝ :=
  (1 - u) * knots I.castSucc + u * knots I.succ

/-- Vector on the same segment, with the same parameter. -/
@[expose] noncomputable def segmentVec (I : Fin 10) (u : ℝ) (k : Fin 3) : ℝ :=
  (1 - u) * knotVec I.castSucc k + u * knotVec I.succ k

/-- Determinant in local coordinates on a rectangle. -/
@[expose] noncomputable def rectDet (I J : Fin 10) (u v : ℝ) : ℝ :=
  (1 - ∑ k : Fin 3, segmentVec I u k * segmentVec J v k) *
    kernelQ0 (segmentX I u) (segmentX J v) - ((segmentX I u + segmentX J v) / 2) ^ 2

private theorem rectDet_swap (I J : Fin 10) (u v : ℝ) : rectDet I J u v = rectDet J I v u := by
  unfold rectDet kernelQ0
  simp_rw [mul_comm (segmentVec I u _)]
  ring

private noncomputable def node4 (k : Fin 5) : ℝ := (k.val : ℝ) / 4

private theorem gridNum_cast (f : Fin 11 → ℤ) (I : Fin 10) (k : Fin 5) :
    (gridNum f I k : ℝ) = 4000 * ((1 - node4 k) * ((f I.castSucc : ℝ) / 1000) +
      node4 k * ((f I.succ : ℝ) / 1000)) := by
  unfold gridNum node4
  push_cast
  ring

private theorem gridDet_cast (I J : Fin 10) (k l : Fin 5) :
    (gridDet I J k l : ℝ) = 20000 * 4000 ^ 5 * rectDet I J (node4 k) (node4 l) := by
  have hx (A : Fin 10) (i : Fin 5) :
      (gridNum knotXInt A i : ℝ) = 4000 * segmentX A (node4 i) := gridNum_cast _ _ _
  have hv (A : Fin 10) (i : Fin 5) (h : Fin 3) :
      (gridNum (fun a => knotVecInt a h) A i : ℝ) = 4000 * segmentVec A (node4 i) h :=
    gridNum_cast _ _ _
  simp only [gridDet, of_apply, rectDet, kernelQ0, Fin.sum_univ_three]
  push_cast
  simp only [hx, hv]
  ring

/-! The columns of the inverse matrix give 36 times the Lagrange cardinal polynomials.
We only need to reproduce a univariate quartic. Applying this twice handles the rectangle. -/

private noncomputable def weight4 (t : ℝ) (k : Fin 5) : ℝ :=
  eval4 (fun i => invBernstein4 i k) t

private theorem transform4_eval (f : Fin 5 → ℤ) (t : ℝ) :
    eval4 (transform4 f) t = ∑ k, weight4 t k * (f k : ℝ) := by
  simp only [weight4, eval4, Finset.sum_mul]
  rw [sum_comm (s := univ) (t := univ)]
  refine sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_five]
  unfold transform4
  push_cast
  ring

set_option maxHeartbeats 800000 in
-- Degree-4 Lagrange interpolation identity over 5 rational nodes.
private theorem reproduce_quartic (f : ℝ → ℝ) (a b c d e : ℝ)
    (hf : ∀ t, f t = a + b * t + c * t ^ 2 + d * t ^ 3 + e * t ^ 4) (u : ℝ) :
    ∑ k, weight4 u k * f (node4 k) = 36 * f u := by
  simp only [Fin.sum_univ_five, hf, weight4, eval4_eq, node4]
  norm_num [invBernstein4]
  ring

private theorem reproduce_kernel (a b x z y u : ℝ) :
    let f := fun t => (a + b * t) * kernelQ0 (x + z * t) y - ((x + z * t + y) / 2) ^ 2
    ∑ k, weight4 u k * f (node4 k) = 36 * f u := by
  intro f
  let p := kernelQ0 x y
  let q := (172 + 6600 * x + 75 * x ^ 2 + 31554 * y) * z / 20000
  let r := (3300 + 75 * x) * z ^ 2 / 20000
  let s := 25 * z ^ 3 / 20000
  have hp (t : ℝ) : kernelQ0 (x + z * t) y = p + q * t + r * t ^ 2 + s * t ^ 3 := by
    unfold p q r s kernelQ0
    ring
  apply reproduce_quartic f (a * p - ((x + y) / 2) ^ 2)
    (a * q + b * p - z * (x + y) / 2) (a * r + b * q - z ^ 2 / 4)
    (a * s + b * r) (b * s)
  intro t
  unfold f
  rw [hp]
  ring

private theorem reproduce_rectDet (I J : Fin 10) (u v : ℝ) :
    ∑ k, weight4 u k * rectDet I J (node4 k) v = 36 * rectDet I J u v := by
  let d := fun i => ∑ k : Fin 3, knotVec i k * segmentVec J v k
  have h (t : ℝ) : (1 - ∑ k : Fin 3, segmentVec I t k * segmentVec J v k) =
      1 - d I.castSucc + (d I.castSucc - d I.succ) * t := by
    simp only [d, segmentVec, Fin.sum_univ_three]
    ring
  have hx (t : ℝ) : segmentX I t =
      knots I.castSucc + (knots I.succ - knots I.castSucc) * t := by
    unfold segmentX
    ring
  simp only [rectDet, h, hx]
  exact reproduce_kernel _ _ _ _ _ _

private theorem eval_grid (I J : Fin 10) (k : Fin 5) (v : ℝ) :
    eval4 (transform4 (gridDet I J k)) v =
      20000 * 4000 ^ 5 * (36 * rectDet I J (node4 k) v) := by
  rw [transform4_eval, rectDet_swap I J, ← reproduce_rectDet, Finset.mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [gridDet_cast, rectDet_swap I J, mul_left_comm]

/-- Common denominator of the determinant controls after both changes of basis. -/
@[expose] noncomputable def rectScale : ℝ := 36 ^ 2 * 20000 * 4000 ^ 5

theorem rectScale_pos : 0 < rectScale := by
  unfold rectScale
  positivity

/-- Exact tensor-product interpolation on any two segments, including extrapolation. -/
theorem det_eq_bernstein2DEval (I J : Fin 10) (u v : ℝ) :
    rectDet I J u v = bernstein2DEval (rectCtrl I J) u v / rectScale := by
  rw [eq_div_iff rectScale_pos.ne', eval_columns]
  simp only [rectCtrl, of_apply, transform4_eval, Finset.mul_sum]
  rw [sum_comm]
  have h (k : Fin 5) :
      (∑ j : Fin 5, bernsteinBasis 4 j v *
        (weight4 u k * (transform4 (gridDet I J k) j : ℝ))) =
      weight4 u k * eval4 (transform4 (gridDet I J k)) v := by
    rw [eval4, Finset.mul_sum]
    exact sum_congr rfl fun j _ => mul_left_comm _ _ _
  simp only [h, eval_grid]
  calc
    _ = (20000 * 4000 ^ 5 * 36) * (36 * rectDet I J u v) := by unfold rectScale; ring
    _ = _ := by
      rw [← reproduce_rectDet, Finset.mul_sum]
      exact sum_congr rfl fun k _ => by ring

private theorem knots_lt (I : Fin 10) : knots I.castSucc < knots I.succ := by
  have h : ∀ i : Fin 10, knotXInt i.castSucc < knotXInt i.succ := by decide
  unfold knots
  exact div_lt_div_of_pos_right (by exact_mod_cast h I) (by norm_num)

private theorem knots_strictMono : StrictMono knots :=
  Fin.strictMono_iff_lt_succ.mpr knots_lt

private theorem knots_last : knots (Fin.last 10) = 200 := by
  change (200000 : ℤ) / (1000 : ℝ) = 200
  norm_num

theorem exists_knot_segment (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 200) :
    ∃ I : Fin 10, knots I.castSucc ≤ x ∧ x ≤ knots I.succ := by
  by_contra! hn
  have h (i : Fin 11) : knots i ≤ x := by
    induction i using Fin.induction with
    | zero => simpa [knots, knotXInt] using hx.left
    | succ i ih => exact (hn i ih).le
  exact (hn 9 (h _)).not_ge (hx.right.trans_eq knots_last.symm)

/-- Select any closed segment containing `x`. At a shared endpoint the two formulas agree. -/
@[expose] noncomputable def kernelVecR (x : ℝ) : Fin 3 → ℝ :=
  if hx : x ∈ Set.Icc (0 : ℝ) 200 then
    let I := (exists_knot_segment x hx).choose
    segmentVec I ((x - knots I.castSucc) / (knots I.succ - knots I.castSucc))
  else 0

theorem kernelVecR_on_segment (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 200) :
    ∃ I : Fin 10, ∃ u ∈ Set.Icc (0 : ℝ) 1, segmentX I u = x ∧ kernelVecR x = segmentVec I u := by
  let I := (exists_knot_segment x hx).choose
  have h : knots I.castSucc ≤ x ∧ x ≤ knots I.succ := (exists_knot_segment x hx).choose_spec
  have hd := sub_pos.mpr (knots_lt I)
  refine ⟨I, (x - knots I.castSucc) / (knots I.succ - knots I.castSucc),
    ⟨div_nonneg (sub_nonneg.mpr h.left) hd.le,
      (div_le_one hd).mpr (by linarith only [h.right])⟩, ?_, ?_⟩
  · unfold segmentX
    field_simp
    ring
  · rw [kernelVecR, dite_eq_left hx]

private theorem segmentX_strictMono (I : Fin 10) : StrictMono (segmentX I) := by
  intro u v huv
  unfold segmentX
  linarith only [mul_pos (sub_pos.mpr huv) (sub_pos.mpr (knots_lt I))]

private theorem segmentX_bounds (I : Fin 10) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    knots I.castSucc ≤ segmentX I u ∧ segmentX I u ≤ knots I.succ := by
  simpa [segmentX] using
    And.intro ((segmentX_strictMono I).monotone hu.left)
      ((segmentX_strictMono I).monotone hu.right)

private theorem segmentVec_overlap {I J : Fin 10} (h : I < J) {u v : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (he : segmentX I u = segmentX J v) : segmentVec I u = segmentVec J v := by
  have hk := knots_strictMono.monotone (show I.succ ≤ J.castSucc from h)
  have hi := (segmentX_bounds I hu).right
  have hj := (segmentX_bounds J hv).left
  have eq := knots_strictMono.injective (hk.antisymm (hj.trans (he.ge.trans hi)))
  have eu : u = 1 := (segmentX_strictMono I).injective (by
    rw [hi.antisymm (hk.trans (hj.trans he.ge))]
    simp [segmentX])
  have ev : v = 0 := (segmentX_strictMono J).injective (by
    rw [(he.ge.trans (hi.trans hk)).antisymm hj]
    simp [segmentX])
  funext k
  simp [eu, ev, segmentVec, eq]

/-- The value agrees with every segment parametrization, including at both endpoints. -/
theorem kernelVecR_segmentX (I : Fin 10) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    kernelVecR (segmentX I u) = segmentVec I u := by
  obtain ⟨hl, hr⟩ := segmentX_bounds I hu
  have hx : segmentX I u ∈ Set.Icc (0 : ℝ) 200 := by
    have h0 : knots 0 = 0 := by norm_num [knots, knotXInt]
    exact ⟨h0.ge.trans ((knots_strictMono.monotone (Fin.zero_le _)).trans hl),
      hr.trans ((knots_strictMono.monotone (Fin.le_last _)).trans_eq knots_last)⟩
  obtain ⟨J, v, hv, he, hr'⟩ := kernelVecR_on_segment _ hx
  rw [hr']
  rcases lt_trichotomy J I with h | h | h
  · exact segmentVec_overlap h hv hu he
  · subst J
    rw [(segmentX_strictMono I).injective he]
  · exact (segmentVec_overlap h hu hv he.symm).symm

private theorem knotVec_bound (i : Fin 11) : ∑ k : Fin 3, knotVec i k ^ 2 ≤ 1 := by
  have h : ∀ j : Fin 11,
      knotVecInt j 0 ^ 2 + knotVecInt j 1 ^ 2 + knotVecInt j 2 ^ 2 ≤ 1000000 := by decide
  have hi : (knotVecInt i 0 : ℝ) ^ 2 + (knotVecInt i 1 : ℝ) ^ 2 +
      (knotVecInt i 2 : ℝ) ^ 2 ≤ 1000000 := by exact_mod_cast h i
  rw [Fin.sum_univ_three]
  unfold knotVec
  linarith only [hi]

private theorem interp_sq_le (a b u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ((1 - u) * a + u * b) ^ 2 ≤ (1 - u) * a ^ 2 + u * b ^ 2 := by
  linarith only [mul_nonneg (mul_nonneg hu.left (sub_nonneg.mpr hu.right)) (sq_nonneg (a - b))]

/-- The entire interpolated curve lies in the unit ball. -/
theorem kernelVecR_norm_sq_le_one :
    ∀ x ∈ Set.Icc (0 : ℝ) 200, ∑ k : Fin 3, kernelVecR x k ^ 2 ≤ 1 := by
  intro x hx
  obtain ⟨I, u, hu, _, he⟩ := kernelVecR_on_segment x hx
  rw [he]
  calc
    _ ≤ ∑ k : Fin 3, ((1 - u) * knotVec I.castSucc k ^ 2 + u * knotVec I.succ k ^ 2) :=
      sum_le_sum fun k _ => interp_sq_le _ _ _ hu
    _ ≤ (1 - u) * 1 + u * 1 := by
      rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (knotVec_bound _) (sub_nonneg.mpr hu.right))
        (mul_le_mul_of_nonneg_left (knotVec_bound _) hu.left)
    _ = 1 := by ring

private theorem inner_le_one (x y : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 200)
    (hy : y ∈ Set.Icc (0 : ℝ) 200) :
    ∑ k : Fin 3, kernelVecR x k * kernelVecR y k ≤ 1 := by
  have h : ∑ k : Fin 3, kernelVecR x k * kernelVecR y k ≤
      ∑ k : Fin 3, (1 / 2) * (kernelVecR x k ^ 2 + kernelVecR y k ^ 2) := by
    refine sum_le_sum fun k _ => ?_
    linarith only [sq_nonneg (kernelVecR x k - kernelVecR y k)]
  rw [← Finset.mul_sum, sum_add_distrib] at h
  linarith only [h, kernelVecR_norm_sq_le_one x hx, kernelVecR_norm_sq_le_one y hy]

private theorem psd_of_det {A B t : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : (t / 2) ^ 2 ≤ A * B) (a b : ℝ) :
    0 ≤ A * a ^ 2 + t * a * b + B * b ^ 2 := by
  rcases ha.eq_or_lt with he | hp
  · subst A
    have ht : t = 0 := by nlinarith
    rw [ht]
    simpa using mul_nonneg hb (sq_nonneg b)
  apply nonneg_of_mul_nonneg_right _ hp
  linarith only [sq_nonneg (A * a + t / 2 * b),
    mul_nonneg (sub_nonneg.mpr h) (sq_nonneg b)]

/-- Count the terminal rectangles of the verifier, including any at the depth limit. -/
@[expose] def bernstein2DLeaves : ℕ → Matrix (Fin 5) (Fin 5) ℤ → ℕ
  | 0, _ => 1
  | d + 1, C => if checkEntries2D C then 1 else
      bernstein2DLeaves d (split2DLeft C)ᵀ + bernstein2DLeaves d (split2DRight C)ᵀ

/-- Total number of leaves over the upper triangle of the ten-by-ten grid.
In `three.py` the second transform acts on the transpose of the first result, so
the verifier starts with the transpose of `R M Rᵀ` and bisects the second parameter first. -/
@[expose] def rectLeafCount : ℕ :=
  ((List.finRange 10).map fun I =>
    ((List.finRange 10).map fun J =>
      if I ≤ J then bernstein2DLeaves 20 (rectCtrl I J)ᵀ else 0).sum).sum

set_option maxHeartbeats 8000000 in
-- Kernel-checked 2D bidegree-(4,4) Bernstein subdivision across all 55 rectangles (92 leaves).
private theorem rect_checks :
    (∀ I J : Fin 10, I ≤ J → verifyBernstein2D 20 (rectCtrl I J)ᵀ = true) ∧
      rectLeafCount = 92 := by
  decide +kernel

/-- All 55 rectangles up to symmetry pass the integer test. -/
theorem rectCtrl_verified : ∀ I J : Fin 10, I ≤ J →
    verifyBernstein2D 20 (rectCtrl I J)ᵀ = true := rect_checks.left

theorem rectLeafCount_eq : rectLeafCount = 92 := rect_checks.right

private theorem rectDet_nonneg (I J : Fin 10) (u v : ℝ)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ rectDet I J u v := by
  rcases le_total I J with h | h
  · rw [det_eq_bernstein2DEval, ← bernstein2DEval_transpose]
    exact div_nonneg (verifyBernstein2D_sound (rectCtrl_verified I J h) v hv u hu)
      rectScale_pos.le
  · rw [rectDet_swap, det_eq_bernstein2DEval, ← bernstein2DEval_transpose]
    exact div_nonneg (verifyBernstein2D_sound (rectCtrl_verified J I h) u hu v hv)
      rectScale_pos.le

/-- The determinant inequality of Lemma 19.3 on the whole square. -/
theorem kernel_det_nonneg :
    ∀ x ∈ Set.Icc (0 : ℝ) 200, ∀ y ∈ Set.Icc (0 : ℝ) 200,
      ((x + y) / 2) ^ 2 ≤
        (1 - ∑ k : Fin 3, kernelVecR x k * kernelVecR y k) * kernelQ0 x y := by
  intro x hx y hy
  obtain ⟨I, u, hu, hxu, hru⟩ := kernelVecR_on_segment x hx
  obtain ⟨J, v, hv, hyv, hrv⟩ := kernelVecR_on_segment y hy
  have h := rectDet_nonneg I J u v hu hv
  rw [rectDet, hxu, hyv, ← hru, ← hrv] at h
  exact sub_nonneg.mp h

/-- Positive semidefiniteness of the pointwise two-by-two kernel in Lemma 19.3. -/
theorem kernel_matrix_psd :
    ∀ x ∈ Set.Icc (0 : ℝ) 200, ∀ y ∈ Set.Icc (0 : ℝ) 200, ∀ a b : ℝ,
      0 ≤ (1 - ∑ k : Fin 3, kernelVecR x k * kernelVecR y k) * a ^ 2 +
        (x + y) * a * b + kernelQ0 x y * b ^ 2 := by
  intro x hx y hy a b
  refine psd_of_det (sub_nonneg.mpr (inner_le_one x y hx hy)) ?_
    (kernel_det_nonneg x hx y hy) a b
  have hx' := hx.left
  have hy' := hy.left
  unfold kernelQ0
  positivity

end Paley.Higher
