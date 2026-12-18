/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.LegendreHasse
public import Paley.Higher.ExteriorProjections
public import Paley.Higher.ExteriorKernelCert
public import Paley.Higher.SixGramExterior
public import Paley.Higher.PairAverages

import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exterior kernel energy and the last cross entry

The paper uses the moderate kernel on all three intervals.
The earlier small kernel uses different knots and eleven coordinates.
We apply the same tensor Bernstein verifier to its integer determinant controls.
-/

public section

set_option linter.mathlibStandardSet true

namespace Paley.Higher

open Finset Matrix Paley.Spectral Paley.Tree Filter
open scoped BigOperators Topology

noncomputable section

namespace SmallKernel

/-- Small-kernel abscissae in units of 10⁻⁷, from the verification certificate -/
@[expose] def knotXInt : Fin 11 → ℤ :=
  ![0, 50000, 162300, 526810, 1709980, 5550470, 18016480, 58480350,
    189823510, 616155030, 2000000000]

/-- Each row is a vector multiplied by 10⁷. -/
@[expose] def knotVecInt : Fin 11 → Fin 11 → ℤ :=
  ![![146, -26, -227322, 151850, -531996, -85015, 87976, 122379, -125567, -2586051, -9638925],
    ![0, 0, 412381, -884471, -4724, 280094, 24292, -382500, -24795, -1022902, -9140837],
    ![0, 0, 81404, 443694, 1551624, -833078, 133249, 343671, 7241, 1105041, -7939603],
    ![0, 0, 78798, 470990, -2126, 1936223, -428072, 343117, 280133, 5052062, -4570929],
    ![41, 146, -310149, -712900, 423921, -126033, -435720, 538709, 418702, 7114204, 903171],
    ![84, -374, 269561, 36758, -103358, -489043, -228061, 512257, 241966, 4387942, 5515794],
    ![99, 376, 300807, 172802, 229356, 106808, 105064, -300476, -69655, -837128, 7002007],
    ![43, -186, -145650, -305336, 1078448, 1112509, 317057, -1232797, -281401, -4575408, 5122428],
    ![0, 0, 14197, -97460, 160181, 201822, -2138359, 4766567, -405822, -3087659, 1224751],
    ![0, 0, -19, -54564, -16988, 151030, 3449562, 1929034, -4471997, 933822, 329614],
    ![0, 0, 1613, -35726, 13613, 123009, 2607197, 1692202, 5762279, -735235, 362432]]

/-- The eleven breakpoints of the kernel. -/
@[expose] noncomputable def knots (i : Fin 11) : ℝ := knotXInt i / (10000000 : ℝ)

/-- The values of the vector at the breakpoints. -/
@[expose] noncomputable def knotVec (i : Fin 11) (k : Fin 11) : ℝ :=
  knotVecInt i k / (10000000 : ℝ)

/-- Second diagonal for the small kernel. -/
@[expose] def poly (x y : ℝ) : ℝ :=
  (284 * (x + y) + 2623 * (x ^ 2 + y ^ 2) + 168 * (x ^ 3 + y ^ 3) + 34252 * x * y) /
    20000

private lemma sum_eleven (f : Fin 11 → ℝ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty]
  norm_num
  ring

/-- Determinant at the grid point multiplied by `20000 * 40000000 ^ 5`. -/
@[expose] def gridDet (I J : Fin 10) : Matrix (Fin 5) (Fin 5) ℤ :=
  of fun k l =>
    let x := gridNum knotXInt I k
    let y := gridNum knotXInt J l
    let p := fun h => gridNum (fun i => knotVecInt i h) I k *
      gridNum (fun i => knotVecInt i h) J l
    (40000000 ^ 2 - (p 0 + p 1 + p 2 + p 3 + p 4 + p 5 + p 6 + p 7 + p 8 + p 9 + p 10)) *
      (284 * 40000000 ^ 2 * (x + y) + 2623 * 40000000 * (x ^ 2 + y ^ 2) +
        168 * (x ^ 3 + y ^ 3) + 34252 * 40000000 * x * y) -
      5000 * 40000000 ^ 3 * (x + y) ^ 2

/-- Integer controls obtained by applying the inverse in each variable. -/
@[expose] def rectCtrl (I J : Fin 10) : Matrix (Fin 5) (Fin 5) ℤ :=
  of fun i j => transform4 (fun k => transform4 (gridDet I J k) j) i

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

/-- Abscissa on segment `I`, with parameter `u` in the unit interval. -/
@[expose] noncomputable def segmentX (I : Fin 10) (u : ℝ) : ℝ :=
  (1 - u) * knots I.castSucc + u * knots I.succ

/-- Vector on the same segment, with the same parameter. -/
@[expose] noncomputable def segmentVec (I : Fin 10) (u : ℝ) (k : Fin 11) : ℝ :=
  (1 - u) * knotVec I.castSucc k + u * knotVec I.succ k

/-- Determinant in local coordinates on a rectangle. -/
@[expose] noncomputable def rectDet (I J : Fin 10) (u v : ℝ) : ℝ :=
  (1 - ∑ k : Fin 11, segmentVec I u k * segmentVec J v k) *
    poly (segmentX I u) (segmentX J v) - ((segmentX I u + segmentX J v) / 2) ^ 2

private theorem rectDet_swap (I J : Fin 10) (u v : ℝ) : rectDet I J u v = rectDet J I v u := by
  unfold rectDet poly
  simp_rw [mul_comm (segmentVec I u _)]
  ring

private noncomputable def node4 (k : Fin 5) : ℝ := (k.val : ℝ) / 4

private theorem gridNum_cast (f : Fin 11 → ℤ) (I : Fin 10) (k : Fin 5) :
    (gridNum f I k : ℝ) = 40000000 * ((1 - node4 k) * ((f I.castSucc : ℝ) / 10000000) +
      node4 k * ((f I.succ : ℝ) / 10000000)) := by
  unfold gridNum node4
  push_cast
  ring

set_option maxHeartbeats 2000000 in
-- Clearing all eleven integer coordinate products.
private theorem gridDet_cast (I J : Fin 10) (k l : Fin 5) :
    (gridDet I J k l : ℝ) = 20000 * 40000000 ^ 5 * rectDet I J (node4 k) (node4 l) := by
  have hx (A : Fin 10) (i : Fin 5) :
      (gridNum knotXInt A i : ℝ) = 40000000 * segmentX A (node4 i) := gridNum_cast _ _ _
  have hv (A : Fin 10) (i : Fin 5) (h : Fin 11) :
      (gridNum (fun a => knotVecInt a h) A i : ℝ) = 40000000 * segmentVec A (node4 i) h :=
    gridNum_cast _ _ _
  simp only [gridDet, of_apply, rectDet, poly, sum_eleven]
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
    let f := fun t => (a + b * t) * poly (x + z * t) y - ((x + z * t + y) / 2) ^ 2
    ∑ k, weight4 u k * f (node4 k) = 36 * f u := by
  intro f
  let p := poly x y
  let q := (284 + 5246 * x + 504 * x ^ 2 + 34252 * y) * z / 20000
  let r := (2623 + 504 * x) * z ^ 2 / 20000
  let s := 168 * z ^ 3 / 20000
  have hp (t : ℝ) : poly (x + z * t) y = p + q * t + r * t ^ 2 + s * t ^ 3 := by
    unfold p q r s poly
    ring
  apply reproduce_quartic f (a * p - ((x + y) / 2) ^ 2)
    (a * q + b * p - z * (x + y) / 2) (a * r + b * q - z ^ 2 / 4)
    (a * s + b * r) (b * s)
  intro t
  unfold f
  rw [hp]
  ring

set_option maxHeartbeats 1000000 in
-- Expand the bilinear interpolant on eleven coordinates.
private theorem reproduce_rectDet (I J : Fin 10) (u v : ℝ) :
    ∑ k, weight4 u k * rectDet I J (node4 k) v = 36 * rectDet I J u v := by
  let d := fun i => ∑ k : Fin 11, knotVec i k * segmentVec J v k
  have h (t : ℝ) : (1 - ∑ k : Fin 11, segmentVec I t k * segmentVec J v k) =
      1 - d I.castSucc + (d I.castSucc - d I.succ) * t := by
    simp only [d, segmentVec, sum_eleven]
    ring
  have hx (t : ℝ) : segmentX I t =
      knots I.castSucc + (knots I.succ - knots I.castSucc) * t := by
    unfold segmentX
    ring
  simp only [rectDet, h, hx]
  exact reproduce_kernel _ _ _ _ _ _

private theorem eval_grid (I J : Fin 10) (k : Fin 5) (v : ℝ) :
    eval4 (transform4 (gridDet I J k)) v =
      20000 * 40000000 ^ 5 * (36 * rectDet I J (node4 k) v) := by
  rw [transform4_eval, rectDet_swap I J, ← reproduce_rectDet, Finset.mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [gridDet_cast, rectDet_swap I J, mul_left_comm]

/-- Common denominator of the determinant controls after both changes of basis. -/
@[expose] noncomputable def rectScale : ℝ := 36 ^ 2 * 20000 * 40000000 ^ 5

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
    _ = (20000 * 40000000 ^ 5 * 36) * (36 * rectDet I J u v) := by unfold rectScale; ring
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
  change (2000000000 : ℤ) / (10000000 : ℝ) = 200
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
@[expose] noncomputable def kernelVecR (x : ℝ) : Fin 11 → ℝ :=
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

set_option maxHeartbeats 20000000 in
-- Verify all 55 rectangles up to symmetry with exact integer arithmetic.
private theorem controls :
    ∀ I J : Fin 10, I ≤ J → verifyBernstein2D 20 (rectCtrl I J)ᵀ = true := by
  decide +kernel

private theorem rectDet_nonneg (I J : Fin 10) (u v : ℝ)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ rectDet I J u v := by
  rcases le_total I J with h | h
  · rw [det_eq_bernstein2DEval, ← bernstein2DEval_transpose]
    exact div_nonneg (verifyBernstein2D_sound (controls I J h) v hv u hu)
      rectScale_pos.le
  · rw [rectDet_swap, det_eq_bernstein2DEval, ← bernstein2DEval_transpose]
    exact div_nonneg (verifyBernstein2D_sound (controls J I h) u hu v hv)
      rectScale_pos.le

/-- The determinant inequality of the small kernel on the whole square. -/
theorem kernel_det_nonneg :
    ∀ x ∈ Set.Icc (0 : ℝ) 200, ∀ y ∈ Set.Icc (0 : ℝ) 200,
      ((x + y) / 2) ^ 2 ≤
        (1 - ∑ k : Fin 11, kernelVecR x k * kernelVecR y k) * poly x y := by
  intro x hx y hy
  obtain ⟨I, u, hu, hxu, hru⟩ := kernelVecR_on_segment x hx
  obtain ⟨J, v, hv, hyv, hrv⟩ := kernelVecR_on_segment y hy
  have h := rectDet_nonneg I J u v hu hv
  rw [rectDet, hxu, hyv, ← hru, ← hrv] at h
  exact sub_nonneg.mp h

private theorem knotVec_bound (i : Fin 11) : ∑ k, knotVec i k ^ 2 ≤ 1 := by
  have hi : ∀ j, knotVecInt j 0 ^ 2 + knotVecInt j 1 ^ 2 + knotVecInt j 2 ^ 2 +
      knotVecInt j 3 ^ 2 + knotVecInt j 4 ^ 2 + knotVecInt j 5 ^ 2 +
      knotVecInt j 6 ^ 2 + knotVecInt j 7 ^ 2 + knotVecInt j 8 ^ 2 +
      knotVecInt j 9 ^ 2 + knotVecInt j 10 ^ 2 ≤
      100000000000000 := by decide +kernel
  have hr : (knotVecInt i 0 : ℝ) ^ 2 + (knotVecInt i 1 : ℝ) ^ 2 + (knotVecInt i 2 : ℝ) ^ 2 +
      (knotVecInt i 3 : ℝ) ^ 2 + (knotVecInt i 4 : ℝ) ^ 2 + (knotVecInt i 5 : ℝ) ^ 2 +
      (knotVecInt i 6 : ℝ) ^ 2 + (knotVecInt i 7 : ℝ) ^ 2 + (knotVecInt i 8 : ℝ) ^ 2 +
      (knotVecInt i 9 : ℝ) ^ 2 + (knotVecInt i 10 : ℝ) ^ 2 ≤
      100000000000000 := by exact_mod_cast hi i
  rw [sum_eleven]
  unfold knotVec
  linarith only [hr]

private theorem interp_sq_le (a b u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ((1 - u) * a + u * b) ^ 2 ≤ (1 - u) * a ^ 2 + u * b ^ 2 := by
  linarith only [mul_nonneg (mul_nonneg hu.left (sub_nonneg.mpr hu.right)) (sq_nonneg (a - b))]

/-- The entire interpolated curve lies in the unit ball. -/
theorem kernelVecR_norm_sq_le_one :
    ∀ x ∈ Set.Icc (0 : ℝ) 200, ∑ k : Fin 11, kernelVecR x k ^ 2 ≤ 1 := by
  intro x hx
  obtain ⟨I, u, hu, _, he⟩ := kernelVecR_on_segment x hx
  rw [he]
  calc
    _ ≤ ∑ k : Fin 11, ((1 - u) * knotVec I.castSucc k ^ 2 + u * knotVec I.succ k ^ 2) :=
      sum_le_sum fun k _ => interp_sq_le _ _ _ hu
    _ ≤ (1 - u) * 1 + u * 1 := by
      rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (knotVec_bound _) (sub_nonneg.mpr hu.right))
        (mul_le_mul_of_nonneg_left (knotVec_bound _) hu.left)
    _ = 1 := by ring

end SmallKernel

/-- The two polynomial choices in the exterior test. -/
inductive KernelRow
  | small
  | moderate

namespace KernelRow

variable (r : KernelRow)

@[expose] def dim : ℕ := match r with
  | small => 11
  | moderate => 3

@[expose] def vec : ℝ → Fin r.dim → ℝ := match r with
  | small => SmallKernel.kernelVecR
  | moderate => kernelVecR

@[expose] def A : ℝ := match r with
  | small => 0.0284
  | moderate => 0.0172

@[expose] def B : ℝ := match r with
  | small => 0.2623
  | moderate => 0.3300

@[expose] def D : ℝ := match r with
  | small => 0.0168
  | moderate => 0.0025

@[expose] def F : ℝ := match r with
  | small => 1.7126
  | moderate => 1.5777

@[expose] def poly (x y : ℝ) : ℝ :=
  (r.A * (x + y) + r.B * (x ^ 2 + y ^ 2) + r.D * (x ^ 3 + y ^ 3)) / 2 + r.F * x * y

@[expose] def gap (x y : ℝ) : ℝ := 1 - ∑ k, r.vec x k * r.vec y k

private lemma poly_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ r.poly x y := by
  cases r <;> simp only [poly, A, B, D, F] <;> positivity

theorem vec_sq_le_one {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 200) :
    ∑ k, r.vec x k ^ 2 ≤ 1 := by
  cases r
  · exact SmallKernel.kernelVecR_norm_sq_le_one _ hx
  · exact kernelVecR_norm_sq_le_one _ hx

theorem gap_nonneg {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 200)
    (hy : y ∈ Set.Icc (0 : ℝ) 200) : 0 ≤ r.gap x y := by
  have h : ∑ k, r.vec x k * r.vec y k ≤
      ∑ k, (r.vec x k ^ 2 + r.vec y k ^ 2) / 2 := by
    refine sum_le_sum fun k _ => ?_
    linarith only [sq_nonneg (r.vec x k - r.vec y k)]
  rw [← sum_div, sum_add_distrib] at h
  unfold gap
  linarith only [h, r.vec_sq_le_one hx, r.vec_sq_le_one hy]

theorem determinant {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 200)
    (hy : y ∈ Set.Icc (0 : ℝ) 200) :
    ((x + y) / 2) ^ 2 ≤ r.gap x y * r.poly x y := by
  cases r
  · rw [show small.poly x y = SmallKernel.poly x y by
      simp only [poly, A, B, D, F, SmallKernel.poly]; ring]
    exact SmallKernel.kernel_det_nonneg x hx y hy
  · rw [show moderate.poly x y = ExteriorKernel.kernelQ0 x y by
      simp only [poly, A, B, D, F, ExteriorKernel.kernelQ0]; ring]
    exact kernel_det_nonneg x hx y hy

/-- Diagonal congruence by L and n C g / (200 √p), before summing. -/
theorem congruence {d e : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (he : e ∈ Set.Icc (0 : ℝ) 1)
    (L n p C g : ℝ) :
    (L * (n / Real.sqrt p * C * g * (d + e) / 2)) ^ 2 ≤
      L ^ 2 * r.gap (200 * d) (200 * e) *
        (r.poly (200 * d) (200 * e) * (n / (200 * Real.sqrt p) * C * g) ^ 2) := by
  have aux (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : 200 * x ∈ Set.Icc (0 : ℝ) 200 :=
    ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
  have h := mul_le_mul_of_nonneg_left (r.determinant (aux d hd) (aux e he))
    (sq_nonneg (L * (n / (200 * Real.sqrt p) * C * g)))
  convert h using 1 <;> ring

@[expose] def pureRow (x : ℝ) : ℝ := r.A / 200 * x + r.B * x ^ 2 + 200 * r.D * x ^ 3

@[expose] def pureCost (a H H₆ H₈ : ℝ) : ℝ :=
  r.A / 200 * (a - H) + r.B * (H - H₆) + 200 * r.D * (H₆ - H₈)

/-- The last diagonal after replacing the mean square by its upper bound. -/
@[expose] def N₀ (c H H₆ H₈ M₂ M₁ b₀ : ℝ) : ℝ :=
  r.pureCost (1 - c ^ 2) H H₆ H₈ + r.F * c ^ 2 * (M₂ - 2 * M₁ + b₀)

private lemma split_poly (x y : ℝ) :
    r.poly (200 * x) (200 * y) / 200 ^ 2 =
      (r.pureRow x + r.pureRow y) / 2 + r.F * x * y := by unfold poly pureRow; ring

private lemma split_sum {α : Type*} (E : Finset α) (d : α → ℝ) (g : α → α → ℝ)
    (t : ℝ) (hs : ∀ z u, g z u = g u z)
    (hr : ∀ z ∈ E, ∑ u ∈ E, g z u ^ 2 = t * (1 - d z)) :
    (∑ z ∈ E, ∑ u ∈ E, r.poly (200 * d z) (200 * d u) / 200 ^ 2 * g z u ^ 2) =
      t * (∑ z ∈ E, r.pureRow (d z) * (1 - d z)) +
        r.F * ∑ z ∈ E, ∑ u ∈ E, d z * d u * g z u ^ 2 := by
  have row : (∑ z ∈ E, ∑ u ∈ E, r.pureRow (d z) * g z u ^ 2) =
      t * ∑ z ∈ E, r.pureRow (d z) * (1 - d z) := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun z hz => ?_
    rw [← Finset.mul_sum, hr z hz, mul_left_comm]
  have col : (∑ z ∈ E, ∑ u ∈ E, r.pureRow (d u) * g z u ^ 2) =
      t * ∑ z ∈ E, r.pureRow (d z) * (1 - d z) := by
    rw [sum_comm, ← row]
    refine sum_congr rfl fun z _ => sum_congr rfl fun u _ => ?_
    rw [hs u z]
  have term (z u : α) :
      r.poly (200 * d z) (200 * d u) / 200 ^ 2 * g z u ^ 2 =
        (r.pureRow (d z) * g z u ^ 2 + r.pureRow (d u) * g z u ^ 2) / 2 +
          r.F * (d z * d u * g z u ^ 2) := by
    rw [split_poly]
    ring
  simp_rw [term, sum_add_distrib, ← sum_div, sum_add_distrib, row, col, ← Finset.mul_sum]
  ring

end KernelRow

namespace Exterior

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] (S : Finset (Option K))

local notation "p" => (Fintype.card K : ℝ)
local notation "n" => (S.card : ℝ)
local notation "f" => cliqueBias K S
local notation "h" => cliqueCorrH K S
local notation "g" => centeredH K S
local notation "C" => projConfR K
local notation "E" => (Sᶜ : Finset (Option K))

@[expose] def biasSq (z : Option K) := f z ^ 2

local notation "d" => biasSq S

@[expose] def overlap (z u : Option K) := h z u ^ 2 - n⁻¹

@[expose] def omega (δ : ℝ) : Finset (Option K × Option K) :=
  let low := (E).filter fun z => |f z| ≤ δ
  E ×ˢ E \ (low ×ˢ low)

@[expose] def moment (j : ℕ) := n / p * ∑ z ∈ E, d z ^ j

@[expose] def BB := (∑ z ∈ E, ∑ u ∈ E, (f z * f u * h z u) ^ 2) / p

@[expose] def BD := (∑ z ∈ E, ∑ u ∈ E, f z * f u * h z u * (d z * d u)) / p

@[expose] def rankCost (r : KernelRow) (δ : ℝ) :=
  (∑ t ∈ omega S δ, overlap S t.1 t.2 ^ 2 * r.gap (200 * d t.1) (200 * d t.2)) / p

/-- AC' or AE' according to whether the argument is h or the bias product. -/
@[expose] def cross (δ : ℝ) (w : Option K → Option K → ℝ) :=
  (∑ t ∈ omega S δ, overlap S t.1 t.2 *
    (n / Real.sqrt p * C t.1 t.2 * w t.1 t.2 * (d t.1 + d t.2) / 2)) / p

@[expose] def energy (r : KernelRow) (δ : ℝ) :=
  (∑ t ∈ omega S δ, r.poly (200 * d t.1) (200 * d t.2) *
    (n / (200 * Real.sqrt p) * C t.1 t.2 * g t.1 t.2) ^ 2) / p

@[expose] def fullEnergy (r : KernelRow) :=
  (n / Real.sqrt p) ^ 2 *
    (∑ z ∈ E, ∑ u ∈ E, r.poly (200 * d z) (200 * d u) / 200 ^ 2 * g z u ^ 2) / p

variable {S}

theorem conf_abs_le (hq : Fintype.card K % 4 = 1) (z u : Option K) : |C z u| ≤ 1 := by
  by_cases he : z = u
  · simp [he, projConfR_diag hq]
  exact abs_le_of_sq_le_sq (by rw [projConfR_sq_eq_one_of_ne hq he, one_pow]) zero_le_one

theorem bias_abs_le (hq : Fintype.card K % 4 = 1) (S : Finset (Option K)) (z : Option K) :
    |cliqueBias K S z| ≤ 1 := by
  rw [cliqueBias, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (S.card : ℝ)⁻¹)]
  have hh : |∑ a ∈ S, C z a| ≤ (S.card : ℝ) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa using sum_le_sum (s := S) (fun i _ => conf_abs_le hq z i)
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans inv_mul_le_one

theorem biasSq_mem (hq : Fintype.card K % 4 = 1) (z : Option K) : d z ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sq_nonneg _, by simpa only [biasSq, sq_abs, one_pow] using
    pow_le_pow_left₀ (abs_nonneg _) (bias_abs_le hq S z) 2⟩

/-- The diagonal correction is exactly the contribution from the omitted clique rows. -/
theorem row_energy (hq : Fintype.card K % 4 = 1) (hs : S.Nonempty)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → C a b = 1) {z : Option K} (hz : z ∈ E) :
    (∑ u ∈ E, g z u ^ 2) = p / n * (1 - d z) - (1 - d z) / n ∧
      |(∑ u ∈ E, g z u ^ 2) - p / n * (1 - d z)| ≤ 1 / n := by
  have he : (∑ u ∈ E, g z u ^ 2) = (p - 1) / n * (1 - d z) :=
    sum_ext_centered_h_sq hq hs hc (mem_compl.mp hz)
  have hd := biasSq_mem (S := S) hq z
  rw [he, show (p - 1) / n * (1 - d z) = p / n * (1 - d z) - (1 - d z) / n by ring,
    sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg
      (div_nonneg (sub_nonneg.mpr hd.2) (Nat.cast_nonneg _))]
  exact ⟨rfl, div_le_div_of_nonneg_right (by linarith only [hd.1]) (Nat.cast_nonneg _)⟩

theorem mixed_energy (hs : S.Nonempty) :
    (∑ z ∈ E, ∑ u ∈ E, d z * d u * g z u ^ 2) / p =
      BB S - 2 * BD S + (moment S 2 / (n / Real.sqrt p)) ^ 2 := by
  have hn : 0 < n := Nat.cast_pos.mpr hs.card_pos
  have hp : 0 < p := by positivity
  have term (z u : Option K) : d z * d u * g z u ^ 2 =
      (f z * f u * h z u) ^ 2 - 2 * (f z * f u * h z u * (d z * d u)) +
        d z ^ 2 * d u ^ 2 := by unfold biasSq centeredH; ring
  have he : (moment S 2 / (n / Real.sqrt p)) ^ 2 = (∑ z ∈ E, d z ^ 2) ^ 2 / p := by
    rw [moment, div_div_eq_mul_div, div_pow, mul_pow, Real.sq_sqrt hp.le]
    field_simp
  simp only [term, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, he,
    BB, BD]
  ring

variable (r : KernelRow) (δ : ℝ)

private lemma scale_mem (hq : Fintype.card K % 4 = 1) (z : Option K) :
    200 * d z ∈ Set.Icc (0 : ℝ) 200 := by
  have hz := biasSq_mem (S := S) hq z
  exact ⟨by linarith only [hz.1], by linarith only [hz.2]⟩

theorem cross_sub : cross S δ g = cross S δ h - cross S δ (fun z u => f z * f u) := by
  unfold cross
  rw [← sub_div, ← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun t _ => by dsimp only [centeredH]; ring

/-- Averaged two-by-two principal minor, with no extension or sign deletion yet. -/
theorem kernel_minor (hq : Fintype.card K % 4 = 1) :
    0 ≤ rankCost S r δ ∧ 0 ≤ energy S r δ ∧
      cross S δ g ^ 2 ≤ rankCost S r δ * energy S r δ := by
  have ha (t : Option K × Option K) (_ : t ∈ omega S δ) :
      0 ≤ overlap S t.1 t.2 ^ 2 * r.gap (200 * d t.1) (200 * d t.2) :=
    mul_nonneg (sq_nonneg _) (r.gap_nonneg (scale_mem hq _) (scale_mem hq _))
  have hb (t : Option K × Option K) (_ : t ∈ omega S δ) :
      0 ≤ r.poly (200 * d t.1) (200 * d t.2) *
        (n / (200 * Real.sqrt p) * C t.1 t.2 * g t.1 t.2) ^ 2 :=
    mul_nonneg (r.poly_nonneg (scale_mem hq _).1 (scale_mem hq _).1) (sq_nonneg _)
  refine ⟨div_nonneg (sum_nonneg ha) (Nat.cast_nonneg _),
    div_nonneg (sum_nonneg hb) (Nat.cast_nonneg _), ?_⟩
  rw [cross, rankCost, energy, div_pow, div_mul_div_comm, ← sq]
  refine div_le_div_of_nonneg_right (sum_sq_le_sum_mul_sum_of_sq_le_mul _ ha hb ?_)
    (sq_nonneg _)
  exact fun t _ => r.congruence (biasSq_mem hq _) (biasSq_mem hq _) _ _ _ _ _

theorem energy_le_full (hq : Fintype.card K % 4 = 1) : energy S r δ ≤ fullEnergy S r := by
  let b := fun t : Option K × Option K =>
    (n / Real.sqrt p) ^ 2 * (r.poly (200 * d t.1) (200 * d t.2) / 200 ^ 2 * g t.1 t.2 ^ 2)
  have hb (t) : 0 ≤ b t := mul_nonneg (sq_nonneg _) (mul_nonneg
    (div_nonneg (r.poly_nonneg (scale_mem hq _).1 (scale_mem hq _).1) (by norm_num))
    (sq_nonneg _))
  unfold energy fullEnergy
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ t ∈ omega S δ, b t := by
      refine sum_le_sum fun t _ => ?_
      have hC : C t.1 t.2 ^ 2 ≤ 1 := by
        simpa only [sq_abs, one_pow] using
          pow_le_pow_left₀ (abs_nonneg _) (conf_abs_le hq t.1 t.2) 2
      refine le_trans (le_of_eq ?_) (mul_le_of_le_one_right (hb t) hC)
      unfold b
      ring
    _ ≤ ∑ t ∈ E ×ˢ E, b t :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset (fun t _ _ => hb t)
    _ = _ := by simp only [sum_product, b, Finset.mul_sum]

/-- Normalization of the last diagonal. The 1/p correction multiplies only the pure powers. -/
theorem fullEnergy_eq (hq : Fintype.card K % 4 = 1) (hs : S.Nonempty)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → C a b = 1) :
    fullEnergy S r =
      (1 - p⁻¹) * r.pureCost (moment S 1) (moment S 2) (moment S 3) (moment S 4) +
      r.F * (n / Real.sqrt p) ^ 2 * (BB S - 2 * BD S + (moment S 2 / (n / Real.sqrt p)) ^ 2) := by
  have hn : 0 < n := Nat.cast_pos.mpr hs.card_pos
  have hp : 0 < p := by positivity
  have symm (z u : Option K) : g z u = g u z := by
    unfold centeredH cliqueCorrH
    simp only [mul_comm]
  have row (z : Option K) (hz : z ∈ E) : ∑ u ∈ E, g z u ^ 2 = (p - 1) / n * (1 - d z) :=
    sum_ext_centered_h_sq hq hs hc (mem_compl.mp hz)
  have pureEq : r.pureCost (moment S 1) (moment S 2) (moment S 3) (moment S 4) =
      n / p * ∑ z ∈ E, r.pureRow (d z) * (1 - d z) := by
    simp only [KernelRow.pureCost, moment, Finset.mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun z _ => by unfold KernelRow.pureRow; ring
  rw [fullEnergy, r.split_sum _ _ _ _ symm row, pureEq, ← mixed_energy hs, div_pow,
    Real.sq_sqrt hp.le]
  field_simp

/-- The exact finite bound holds for every cutoff, including an empty retained set. -/
theorem finite_kernel (hq : Fintype.card K % 4 = 1) :
    0 ≤ rankCost S r δ ∧ 0 ≤ fullEnergy S r ∧
      (cross S δ h - cross S δ (fun z u => f z * f u)) ^ 2 ≤ rankCost S r δ * fullEnergy S r := by
  obtain ⟨ha, hb, hm⟩ := kernel_minor (S := S) r δ hq
  have he := energy_le_full (S := S) r δ hq
  rw [cross_sub] at hm
  exact ⟨ha, hb.trans he, hm.trans (mul_le_mul_of_nonneg_left he ha)⟩

end Exterior

namespace LastCross

open Exterior

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
local notation "V" => Option K
local notation "U" => projU K
local notation "C" => projConfR K
local notation "p" => (Fintype.card K : ℝ)

variable (S : Finset (Option K)) (i j k : Option K)

/-- The remaining clique after fixing the ordered pair. -/
@[expose] def remaining := (S.erase i).erase j

@[expose] def pairB := cliqueVec (remaining S i j)

/-- Padded sign, equal to one throughout S. -/
@[expose] def sign (z : V) : ℝ := if z ∈ S then 1 else C z i

@[expose] def Q (z : V) := (1 + sign S i z * sign S j z) / 2

@[expose] def switchProjection := diagonal (Q S i j)

/-- The negative values at the deleted anchors distinguish this from the padded product. -/
@[expose] def mask (z : V) := if z = i ∨ z = j then (-1 : ℝ) else C z i * C z j

@[expose] def survives (z : V) : Prop :=
  z ≠ i ∧ z ≠ j ∧ z ≠ k ∧ C z i = C z j ∧ C z j = C z k

open scoped Classical in
@[expose] def keep (z : V) := if survives i j k z then (1 : ℝ) else 0

/-- Normalized unswitched face trace. -/
@[expose] def face (z : V) : ℝ :=
  (∑ u, C z u * (C u i * C u j) * C u k) / Real.sqrt p

/-- The switch on a surviving exterior row converts the trace to positive coordinates. -/
@[expose] def vertex (z : V) := C z j * face i j k z

/-- Edge kernel in positive pair coordinates, extended by zero off the chart. -/
@[expose] def edgeKernel (F : ℝ → ℝ) : Matrix V V ℝ :=
  of fun z x => if mask i j z = 1 ∧ mask i j x = 1 ∧ C z j * C z x * C x j = 1 then
    F (C z j * C x j * face i j x z) / Real.sqrt p else 0

@[expose] def rowSum (z : V) := ∑ x ∈ remaining S i j, C z j * C z x

/-- The two-step operator before the final row restriction. -/
@[expose] def twoStep (a v : V → ℝ) := U *ᵥ (a * (U *ᵥ v))

@[expose] def T₂ (v : V → ℝ) := twoStep (mask i j) v

/-- X² on vectors already supported on the triple chart. -/
@[expose] def secondImage (v : V → ℝ) := keep i j k * twoStep (keep i j k) v

@[expose] def R := U *ᵥ (sign S i * sign S j * extW S)

@[expose] def starRow (z : V) :=
  if z ∈ S then 0 else Q S i j z * C z j * cliqueBias K S z * R S i j z / 2

@[expose] def paddedE (z : V) :=
  if z ∈ S then 0 else Q S i j z * C z j * cliqueBias K S z * (U *ᵥ cliqueVec S) z

/-- The paper's pair vector e in unswitched coordinates. -/
@[expose] def eRow (z : V) :=
  if z ∈ S then 0 else Q S i j z * C z j * cliqueBias K (remaining S i j) z *
    (U *ᵥ pairB S i j) z

variable {S i j k}

theorem projection_eq (S : Finset V) (i j : V) :
    switchProjection S i j = diagonal (exteriorQ (sign S) 1 i j) := by
  unfold switchProjection
  congr 1
  funext z
  simp only [Q, exteriorQ, one_mul]

theorem mask_sq (hq : Fintype.card K % 4 = 1) (i j z : V) : mask i j z ^ 2 = 1 := by
  unfold mask
  split_ifs with hz
  · norm_num
  rw [mul_pow, projConfR_sq_eq_one_of_ne hq (not_or.mp hz).1,
    projConfR_sq_eq_one_of_ne hq (not_or.mp hz).2, one_mul]

theorem survival_expansion (hq : Fintype.card K % 4 = 1)
    (hc : C i j = 1) (hd : C j k = 1) (he : C k i = 1) (z : V) :
    4 * keep i j k z = 1 + mask i j z + mask j k z + mask k i z := by
  have hij : i ≠ j := by rintro rfl; rw [projConfR_diag hq] at hc; norm_num at hc
  have hjk : j ≠ k := by rintro rfl; rw [projConfR_diag hq] at hd; norm_num at hd
  have hki : k ≠ i := by rintro rfl; rw [projConfR_diag hq] at he; norm_num at he
  by_cases hz : z = i
  · subst z
    norm_num [keep, survives, mask, hij, hki.symm, hc, projConfR_symm hq i k, he]
  by_cases hj : z = j
  · subst z
    norm_num [keep, survives, mask, hz, hjk, hd, projConfR_symm hq j i, hc]
  by_cases hk : z = k
  · subst z
    norm_num [keep, survives, mask, hz, hj, he, projConfR_symm hq k j, hd]
  simpa only [keep, survives, hz, hj, hk, ne_eq, not_false_eq_true, true_and, mask,
    or_self, ↓reduceIte, mul_comm (C z k) (C z i), add_right_comm _ (C z j * C z k)] using
    four_mul_indicator_all_eq (projConfR_sq_eq_one_of_ne hq hz)
      (projConfR_sq_eq_one_of_ne hq hj) (projConfR_sq_eq_one_of_ne hq hk)

/-- The identity summand in the expansion is zero at exterior output rows. -/
theorem second_image_eq (hq : Fintype.card K % 4 = 1)
    (hc : C i j = 1) (hd : C j k = 1) (he : C k i = 1)
    {v : V → ℝ} {z : V} (hv : v z = 0) :
    4 * secondImage i j k v z =
      keep i j k z * (T₂ i j v z + T₂ j k v z + T₂ k i v z) := by
  have hi : (U *ᵥ (U *ᵥ v)) z = 0 := by
    rw [mulVec_mulVec, projU_mul_self hq, one_mulVec, hv]
  have aux : 4 * twoStep (keep i j k) v z =
      (U *ᵥ (U *ᵥ v)) z + T₂ i j v z + T₂ j k v z + T₂ k i v z := by
    simp only [T₂, twoStep, mulVec, dotProduct, Pi.mul_apply, Finset.mul_sum,
      ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    refine sum_congr rfl fun x _ => ?_
    linear_combination U z u * U u x * v x * survival_expansion hq hc hd he u
  rw [hi, zero_add] at aux
  rw [secondImage, Pi.mul_apply, mul_left_comm, aux]

/-- Exact deletion of two marks in a switched exterior-by-clique entry of T₂. -/
theorem trace_deletion (hq : Fintype.card K % 4 = 1) (hij : i ≠ j)
    {z x : V} (hz : C z i = C z j) (hzi : z ≠ j) (hi : C i x = 1) (hj : C j x = 1) :
    C z j * (∑ u, U z u * (mask i j u * U u x)) =
      vertex i j x z / Real.sqrt p - 2 / p := by
  have hp : 0 < p := by positivity
  have term (u : V) :
      U z u * (mask i j u * U u x) =
        (C z u * (C u i * C u j) * C u x -
          (if u = i then C z j else 0) - (if u = j then C z j else 0)) / p := by
    have hq' := Real.sq_sqrt hp.le
    simp only [projU, Matrix.smul_apply, smul_eq_mul, mask]
    by_cases hui : u = i
    · subst u
      simp only [hz, hi, hij, projConfR_diag hq, true_or, ↓reduceIte]
      field_simp
      rw [hq']
      ring
    by_cases huj : u = j
    · subst u
      simp only [hj, hui, projConfR_diag hq, or_true, ↓reduceIte]
      field_simp
      rw [hq']
      ring
    simp only [hui, huj, or_self, ↓reduceIte]
    field_simp
    rw [hq']
    ring
  simp only [term, ← sum_div, sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte, vertex, face]
  field_simp
  rw [Real.sq_sqrt hp.le]
  linear_combination -2 * p * projConfR_sq_eq_one_of_ne hq hzi

/-- Exact averaging over the third mark, as an entry of the edge kernel. -/
theorem edge_apply (hq : Fintype.card K % 4 = 1) (F : ℝ → ℝ)
    (hc : ∀ x ∈ remaining S i j, C x j = 1 ∧ C x i = 1) {z : V} (hz : z ∉ S)
    (hi : i ∈ S) (hj : j ∈ S) :
    let A := remaining S i j
    let m := (A.card : ℝ)
    (edgeKernel i j F *ᵥ pairB S i j) z =
      ∑ x ∈ A, keep i j x z * F (vertex i j x z) / Real.sqrt p / Real.sqrt m := by
  intro A m
  have hzi := ne_of_mem_of_not_mem hi hz |>.symm
  have hzj := ne_of_mem_of_not_mem hj hz |>.symm
  rw [mulVec, dotProduct, ← sum_subset (subset_univ A) (by
    intro x _ hx
    change x ∉ remaining S i j at hx
    simp only [pairB, cliqueVec, ite_eq_right hx, mul_zero])]
  refine sum_congr rfl fun x hx => ?_
  change x ∈ remaining S i j at hx
  have hxj := ne_of_mem_erase hx
  have hxi := ne_of_mem_erase (mem_of_mem_erase hx)
  have hzx := (ne_of_mem_of_not_mem (mem_of_mem_erase (mem_of_mem_erase hx)) hz).symm
  obtain ⟨h₁, h₂⟩ := hc x hx
  simp only [pairB, cliqueVec, ite_eq_left hx, edgeKernel, of_apply, mask, hzi, hzj, hxj,
    hxi, or_self, ↓reduceIte, h₁, h₂, mul_one, keep, survives, ne_eq, hzx, not_false_eq_true,
    true_and, vertex, m, A]
  rcases sq_eq_one_iff.mp (projConfR_sq_eq_one_of_ne hq hzi) with a | a <;>
    rcases sq_eq_one_iff.mp (projConfR_sq_eq_one_of_ne hq hzj) with b | b <;>
    rcases sq_eq_one_iff.mp (projConfR_sq_eq_one_of_ne hq hzx) with c | c <;>
    norm_num [a, b, c] <;> ring

/-- Exact averaging over the third mark, as an entry of the edge kernel. -/
theorem third_mark (hq : Fintype.card K % 4 = 1) (F : ℝ → ℝ)
    (hc : ∀ x ∈ remaining S i j, C x j = 1 ∧ C x i = 1) {z : V} (hz : z ∉ S)
    (hi : i ∈ S) (hj : j ∈ S) :
    let A := remaining S i j
    let m := (A.card : ℝ)
    rowSum S i j z / Real.sqrt (p * m) *
        ((∑ x ∈ A, keep i j x z * F (vertex i j x z)) / m) =
      rowSum S i j z / m * (edgeKernel i j F *ᵥ pairB S i j) z := by
  intro A m
  have row := edge_apply hq F hc hz hi hj
  dsimp only at row
  dsimp only [m, A]
  rw [row, ← sum_div, ← sum_div, Real.sqrt_mul (Nat.cast_nonneg _)]
  ring

omit [Field K] in
/-- Losing d points from a normalized indicator costs at most 2d/N in mean square. -/
theorem indicator_error {A : Finset V} (ha : A.Nonempty) (hs : A ⊆ S) :
    let v := cliqueVec A - cliqueVec S
    v ⬝ᵥ v ≤ 2 * ((S.card : ℝ) - A.card) / S.card := by
  have hp : 0 < (A.card : ℝ) := Nat.cast_pos.mpr ha.card_pos
  have hn : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (ha.mono hs).card_pos
  have hab : Real.sqrt A.card ≤ Real.sqrt S.card :=
    Real.sqrt_le_sqrt (by exact_mod_cast card_le_card hs)
  have dot : cliqueVec A ⬝ᵥ cliqueVec S =
      A.card * (1 / Real.sqrt A.card * (1 / Real.sqrt S.card)) := by
    rw [dotProduct, ← sum_subset (subset_univ A) (by
      intro x _ hx
      simp [cliqueVec, hx])]
    rw [sum_congr rfl (fun x hx => show cliqueVec A x * cliqueVec S x =
      1 / Real.sqrt A.card * (1 / Real.sqrt S.card) by simp [cliqueVec, hx, hs hx])]
    rw [sum_const, nsmul_eq_mul]
  have lower : (A.card : ℝ) / S.card ≤ cliqueVec A ⬝ᵥ cliqueVec S := by
    rw [dot, div_eq_mul_one_div, one_div_mul_one_div]
    refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) ?_) hp.le
    exact (mul_le_mul_of_nonneg_right hab (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt hn.le)
  dsimp only
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_cliqueVec_self ha,
    dotProduct_cliqueVec_self (ha.mono hs), dotProduct_comm (cliqueVec S)]
  rw [div_le_iff₀ hn] at lower
  rw [le_div_iff₀ hn]
  linarith only [lower]

theorem T₂_energy (hq : Fintype.card K % 4 = 1) (i j : V) (v : V → ℝ) :
    T₂ i j v ⬝ᵥ T₂ i j v = v ⬝ᵥ v := by
  rw [T₂, twoStep, dotProduct_projU_mulVec hq, ← dotProduct_projU_mulVec hq v v]
  refine sum_congr rfl fun z _ => ?_
  simp only [Pi.mul_apply, mul_mul_mul_comm (mask i j z) _ (mask i j z), ← sq, mask_sq hq,
    one_mul]

private lemma T₂_sub (i j : V) (v w : V → ℝ) :
    T₂ i j (v - w) = T₂ i j v - T₂ i j w := by
  simp only [T₂, twoStep, mulVec_sub, mul_sub]

private lemma pair_norm {α : Type*} [Fintype α] (A : Finset α)
    {a x y : α → ℝ} {B X Y : ℝ}
    (hB : 0 ≤ B) (ha : ∀ z ∈ A, |a z| ≤ B)
    (hx : x ⬝ᵥ x ≤ X) (hy : y ⬝ᵥ y ≤ Y) :
    |∑ z ∈ A, a z * x z * y z| ≤ B * Real.sqrt X * Real.sqrt Y := by
  have h (v : α → ℝ) : ∑ z ∈ A, |v z| ^ 2 ≤ v ⬝ᵥ v := by
    simp only [sq_abs]
    simpa only [dotProduct, sq] using
      (sum_le_univ_sum_of_nonneg (s := A) (fun i => sq_nonneg (v i)))
  have cs := sum_mul_sq_le_sq_mul_sq A (fun i => |x i|) (fun i => |y i|)
  have le : ∑ i ∈ A, |x i| * |y i| ≤ Real.sqrt X * Real.sqrt Y := by
    have hn : 0 ≤ X := (Paley.Quartet.dotProduct_self_nonneg _).trans hx
    rw [← Real.sqrt_mul hn]
    exact (le_abs_self _).trans (by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (cs.trans (mul_le_mul ((h x).trans hx) ((h y).trans hy)
        (by positivity) hn)))
  rw [mul_assoc]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left le hB))
  rw [Finset.mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [abs_mul, abs_mul, ← mul_assoc]
  gcongr
  exact ha i hi

/-- The full padded two-step image is R + cₚW. -/
theorem padded_image (S : Finset V) (i j : V) :
    twoStep (sign S i * sign S j) (cliqueVec S) =
      R S i j + cliqueCp S • (U *ᵥ cliqueVec S) := by
  have hh : sign S i * sign S j * (U *ᵥ cliqueVec S) =
      sign S i * sign S j * extW S + cliqueCp S • cliqueVec S := by
    funext x
    by_cases hx : x ∈ S
    · simp [extW, sign, hx]
    · simp [extW, cliqueVec, hx]
  rw [twoStep, hh, mulVec_add, mulVec_smul, R]

theorem padded_error (hq : Fintype.card K % 4 = 1)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → C a b = 1) (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) :
    let v := T₂ i j (cliqueVec S) - (R S i j + cliqueCp S • (U *ᵥ cliqueVec S))
    v ⬝ᵥ v = 8 * cliqueCp S ^ 2 / S.card := by
  have hn : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨i, hi⟩)
  dsimp only
  rw [← padded_image, T₂, twoStep, twoStep, ← mulVec_sub, dotProduct_projU_mulVec hq]
  let v := mask i j * (U *ᵥ cliqueVec S) - sign S i * sign S j * (U *ᵥ cliqueVec S)
  change v ⬝ᵥ v = _
  have hv (x : V) (hx : x ∉ ({i, j} : Finset V)) : v x = 0 := by
    simp only [mem_insert, mem_singleton, not_or] at hx
    by_cases h : x ∈ S
    · simp [v, mask, hx.1, hx.2, sign, h, hc x h i hi hx.1, hc x h j hj hx.2]
    · simp [v, mask, hx.1, hx.2, sign, h]
  rw [dotProduct, ← sum_subset (subset_univ {i, j}) (by
    intro x _ hx
    rw [hv x hx, zero_mul]), sum_pair hij]
  simp only [v, Pi.sub_apply, Pi.mul_apply, mask, true_or, or_true, ↓reduceIte, sign, hi, hj,
    projU_cliqueVec_on_clique hq hc hi, projU_cliqueVec_on_clique hq hc hj, cliqueVec]
  field_simp
  rw [Real.sq_sqrt hn.le]
  ring

theorem unswitch (hq : Fintype.card K % 4 = 1)
    (z : V) (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
    (hm : (remaining S i j).Nonempty) :
    let m := ((remaining S i j).card : ℝ)
    |rowSum S i j z / m - C z j * cliqueBias K S z| ≤ 4 / m := by
  intro m
  have hji : j ∈ S.erase i := mem_erase.mpr ⟨hij.symm, hj⟩
  have hn : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨i, hi⟩)
  have hmp : 0 < m := Nat.cast_pos.mpr hm.card_pos
  have eq : (S.card : ℝ) = m + 2 := by
    rw [show m = (((S.erase i).erase j).card : ℝ) from rfl, card_erase_of_mem hji,
      Nat.cast_sub (card_pos.mpr ⟨j, hji⟩), card_erase_of_mem hi,
      Nat.cast_sub (card_pos.mpr ⟨i, hi⟩), Nat.cast_one]
    ring
  have he : rowSum S i j z / m - C z j * cliqueBias K S z =
      C z j * (2 * cliqueBias K S z - C z i - C z j) / m := by
    have sumEq : (∑ x ∈ S, C z x) = (S.card : ℝ) * cliqueBias K S z := by
      rw [cliqueBias, mul_inv_cancel_left₀ hn.ne']
    rw [rowSum, ← Finset.mul_sum, remaining, sum_erase_eq_sub hji, sum_erase_eq_sub hi,
      sumEq, eq]
    field_simp
    ring
  rw [he, abs_div, abs_of_pos hmp, abs_mul]
  refine div_le_div_of_nonneg_right (le_trans (mul_le_of_le_one_left (abs_nonneg _)
    (conf_abs_le hq z j)) ?_) hmp.le
  have hh := abs_le.mp (bias_abs_le hq S z)
  have hx := abs_le.mp (conf_abs_le hq z i)
  have hy := abs_le.mp (conf_abs_le hq z j)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Projecting a padded image and multiplying by the unswitched bias. -/
theorem exterior_image (S : Finset V) (i j : V) {z : V} (hz : z ∉ S) (c : ℝ) :
    Q S i j z * C z j * cliqueBias K S z *
        (R S i j z + c * (U *ᵥ cliqueVec S) z) =
      2 * starRow S i j z + c * paddedE S i j z := by
  simp only [starRow, paddedE, hz, ↓reduceIte]
  ring

variable (S i j k)

@[expose] def tripleV := cliqueVec ((remaining S i j).erase k)

/-- The exterior pairing in the common unswitched gauge. -/
@[expose] def tripleEntry (F : ℝ → ℝ) :=
  let v := tripleV S i j k
  ∑ z ∈ Sᶜ, F (vertex i j k z) * secondImage i j k v z * (U *ᵥ v) z

@[expose] def weight (F : ℝ → ℝ) (z : V) := keep i j k z * F (vertex i j k z)

@[expose] def contribution (F : ℝ → ℝ) (v : V → ℝ) :=
  ∑ z ∈ Sᶜ, weight i j k F z * T₂ i j v z * (U *ᵥ v) z

@[expose] def model (c : ℝ) := R S i j + c • (U *ᵥ cliqueVec S)

@[expose] def approxEntry (F : ℝ → ℝ) (c : ℝ) :=
  ∑ z ∈ Sᶜ, weight i j k F z * model S i j c z * (U *ᵥ cliqueVec S) z

@[expose] def ratio (n : ℝ) := Real.sqrt n / Real.sqrt (n - 2)

@[expose] def pairApprox (F : ℝ → ℝ) (c : ℝ) :=
  ∑ z ∈ Sᶜ, weight i j k F z * (R S i j z * (U *ᵥ cliqueVec S) z +
    ratio S.card * c * (U *ᵥ pairB S i j) z ^ 2)

/-- The edge image is switched back by the sign on the exterior row. -/
@[expose] def pairEntry (F : ℝ → ℝ) (c : ℝ) :=
  ∑ z ∈ Sᶜ, (2 * starRow S i j z + c * eRow S i j z) *
    (C z j * (edgeKernel i j F *ᵥ pairB S i j) z)

variable {S i j k} {F : ℝ → ℝ} {B : ℝ}

private lemma weight_bound (hB : 0 ≤ B)
    (hf : ∀ z ∈ Sᶜ, survives i j k z → |F (vertex i j k z)| ≤ B) :
    ∀ z ∈ Sᶜ, |weight i j k F z| ≤ B := by
  intro z hz
  unfold weight keep
  split_ifs with he
  · simpa only [one_mul] using hf z hz he
  · simpa only [zero_mul, abs_zero] using hB

/-- Replacement in both factors, including the single-deletion v to b case. -/
theorem replace_indicators (hq : Fintype.card K % 4 = 1)
    (hB : 0 ≤ B) (hf : ∀ z ∈ Sᶜ, survives i j k z → |F (vertex i j k z)| ≤ B)
    {A D : Finset V} (ha : A.Nonempty) (hs : A ⊆ D) :
    |contribution S i j k F (cliqueVec A) - contribution S i j k F (cliqueVec D)| ≤
      2 * B * Real.sqrt (2 * ((D.card : ℝ) - A.card) / D.card) := by
  let v := cliqueVec A
  let w := cliqueVec D
  let e := 2 * ((D.card : ℝ) - A.card) / D.card
  have hx : (v - w) ⬝ᵥ (v - w) ≤ e := indicator_error ha hs
  have hw : T₂ i j w ⬝ᵥ T₂ i j w ≤ 1 := by
    rw [T₂_energy hq, dotProduct_cliqueVec_self (ha.mono hs)]
  have hv : (U *ᵥ v) ⬝ᵥ (U *ᵥ v) ≤ 1 := by
    rw [dotProduct_projU_mulVec hq, dotProduct_cliqueVec_self ha]
  have h₁ := pair_norm _ hB (weight_bound hB hf)
    (show T₂ i j (v - w) ⬝ᵥ T₂ i j (v - w) ≤ e by rw [T₂_energy hq]; exact hx) hv
  have h₂ := pair_norm _ hB (weight_bound hB hf) hw
    (show (U *ᵥ (v - w)) ⬝ᵥ (U *ᵥ (v - w)) ≤ e by
      rw [dotProduct_projU_mulVec hq]; exact hx)
  rw [Real.sqrt_one, mul_one] at h₁
  rw [Real.sqrt_one, mul_one] at h₂
  have he := (abs_add_le _ _).trans (add_le_add h₁ h₂)
  refine le_trans (le_of_eq ?_) (he.trans_eq (by unfold e; ring))
  congr 1
  rw [contribution, contribution, ← sum_sub_distrib, ← sum_add_distrib, T₂_sub, mulVec_sub]
  refine sum_congr rfl fun z _ => ?_
  simp only [Pi.sub_apply, v, w]
  ring

theorem contribution_error (hq : Fintype.card K % 4 = 1)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → C a b = 1) (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
    (hB : 0 ≤ B) (hf : ∀ z ∈ Sᶜ, survives i j k z → |F (vertex i j k z)| ≤ B)
    (hk : k ∈ remaining S i j) (hn : 4 ≤ S.card) (c : ℝ) :
    |contribution S i j k F (tripleV S i j k) - approxEntry S i j k F c| ≤
      2 * B * Real.sqrt (6 / S.card) + B * Real.sqrt (8 * cliqueCp S ^ 2 / S.card) +
        B * |cliqueCp S - c| := by
  have hji := mem_erase.mpr ⟨hij.symm, hj⟩
  have hcard : ((remaining S i j).erase k).card = S.card - 3 := by
    rw [card_erase_of_mem hk, remaining, card_erase_of_mem hji, card_erase_of_mem hi]
    omega
  have ha := card_pos.mp (show 0 < ((remaining S i j).erase k).card by rw [hcard]; omega)
  have h₁ := replace_indicators hq hB hf ha
    (show (remaining S i j).erase k ⊆ S from
      (erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _)))
  rw [hcard, Nat.cast_sub (by omega : 3 ≤ S.card), Nat.cast_ofNat,
    show 2 * ((S.card : ℝ) - (S.card - 3 : ℝ)) = 6 by ring] at h₁
  let W := U *ᵥ cliqueVec S
  have hw : W ⬝ᵥ W = 1 := by
    rw [show W = U *ᵥ cliqueVec S from rfl, dotProduct_projU_mulVec hq,
      dotProduct_cliqueVec_self ⟨i, hi⟩]
  have h₂ := pair_norm _ hB (weight_bound hB hf)
    (padded_error hq hc hi hj hij).le hw.le
  have h₃ := pair_norm _ hB (weight_bound hB hf) hw.le hw.le
  simp only [Real.sqrt_one, mul_one] at h₂ h₃
  have h₄ := mul_le_mul_of_nonneg_left h₃ (abs_nonneg (cliqueCp S - c))
  rw [← abs_mul] at h₄
  have he := (abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₄)
  refine le_trans (le_of_eq ?_) (he.trans_eq (by ring))
  congr 1
  simp only [contribution, tripleV, approxEntry, model, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, W, Finset.mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun z _ => by ring

private lemma full_adjacency (hs : S.Nonempty) (z : V) :
    (U *ᵥ cliqueVec S) z = Real.sqrt S.card / Real.sqrt p * cliqueBias K S z := by
  have hn : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  rw [mulVec, dotProduct, ← sum_subset (subset_univ S) (by
    intro x _ hx
    simp [cliqueVec, hx]), cliqueBias, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun x hx => ?_
  simp only [cliqueVec, hx, ↓reduceIte, projU, Matrix.smul_apply, smul_eq_mul]
  field_simp
  rw [Real.sq_sqrt hn.le]

/-- Switching e back gives exactly O²/(m√(pm)) on the surviving exterior rows. -/
theorem eRow_eq (hq : Fintype.card K % 4 = 1) (hj : j ∈ S) {z : V} (hz : z ∉ S)
    (ha : (remaining S i j).Nonempty) :
    let m := ((remaining S i j).card : ℝ)
    C z j * eRow S i j z = Q S i j z * rowSum S i j z ^ 2 / (m * Real.sqrt (p * m)) := by
  intro m
  have hm : 0 < m := Nat.cast_pos.mpr ha.card_pos
  have hs := projConfR_sq_eq_one_of_ne hq (ne_of_mem_of_not_mem hj hz).symm
  rw [eRow, ite_eq_right hz, pairB, full_adjacency ha, rowSum, ← Finset.mul_sum, Real.sqrt_mul
    (Nat.cast_nonneg _), cliqueBias]
  unfold m at *
  field_simp
  ring_nf
  rw [hs, Real.sq_sqrt hm.le]

private lemma pair_approx_error (hq : Fintype.card K % 4 = 1)
    (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) (ha : (remaining S i j).Nonempty)
    (hB : 0 ≤ B) (hf : ∀ z ∈ Sᶜ, survives i j k z → |F (vertex i j k z)| ≤ B) (c : ℝ) :
    |approxEntry S i j k F (ratio S.card * c) - pairApprox S i j k F c| ≤
      |ratio S.card * c| * (2 * B * Real.sqrt (4 / S.card)) := by
  let v := U *ᵥ cliqueVec S
  let w := U *ᵥ pairB S i j
  have hn : v ⬝ᵥ v ≤ 1 := by
    unfold v
    rw [dotProduct_projU_mulVec hq, dotProduct_cliqueVec_self ⟨i, hi⟩]
  have hw : w ⬝ᵥ w ≤ 1 := by
    unfold w pairB
    rw [dotProduct_projU_mulVec hq, dotProduct_cliqueVec_self ha]
  have hd : (v - w) ⬝ᵥ (v - w) ≤ 4 / S.card := by
    rw [← neg_sub w v, neg_dotProduct, dotProduct_neg, neg_neg]
    unfold v w pairB
    rw [← mulVec_sub, dotProduct_projU_mulVec hq]
    have hji := mem_erase.mpr ⟨hij.symm, hj⟩
    have bound := indicator_error ha
      (show remaining S i j ⊆ S from (erase_subset _ _).trans (erase_subset _ _))
    rw [remaining, card_erase_of_mem hji, Nat.cast_sub (card_pos.mpr ⟨j, hji⟩),
      card_erase_of_mem hi, Nat.cast_sub (card_pos.mpr ⟨i, hi⟩), Nat.cast_one] at bound
    exact bound.trans_eq (by ring)
  have h₁ := pair_norm _ hB (weight_bound hB hf) hd hn
  have h₂ := pair_norm _ hB (weight_bound hB hf) hd hw
  simp only [Real.sqrt_one, mul_one] at h₁ h₂
  have he := (abs_add_le _ _).trans (add_le_add h₁ h₂)
  have hl := mul_le_mul_of_nonneg_left he (abs_nonneg (ratio S.card * c))
  rw [← abs_mul] at hl
  refine le_trans (le_of_eq ?_) (hl.trans_eq (by ring))
  congr 1
  simp only [approxEntry, pairApprox, model, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, v, w, Finset.mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun z _ => by ring

/-- The factor √(n/m) accounts for the full indicator paired with R. -/
theorem mean_approx (hq : Fintype.card K % 4 = 1)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → C a b = 1) (hi : i ∈ S) (hj : j ∈ S)
    (F : ℝ → ℝ) (c : ℝ) (hm : (remaining S i j).Nonempty)
    (hcard : ((remaining S i j).card : ℝ) = (S.card : ℝ) - 2) :
    let m := ((remaining S i j).card : ℝ)
    (∑ x ∈ remaining S i j, pairApprox S i j x F c) =
      m * (Real.sqrt S.card / Real.sqrt m) * pairEntry S i j F c := by
  intro m
  have hp : 0 < m := Nat.cast_pos.mpr hm.card_pos
  have hs (x) (hx : x ∈ remaining S i j) : C x j = 1 ∧ C x i = 1 := by
    have hxS := mem_of_mem_erase (mem_of_mem_erase hx)
    exact ⟨hc x hxS j hj (ne_of_mem_erase hx),
      hc x hxS i hi (ne_of_mem_erase (mem_of_mem_erase hx))⟩
  rw [pairEntry, Finset.mul_sum]
  unfold pairApprox
  rw [sum_comm]
  refine sum_congr rfl fun z hz => ?_
  have hn := mem_compl.mp hz
  have he := edge_apply hq F hs hn hi hj
  dsimp only at he
  rw [he, starRow, eRow, ite_eq_right hn, ite_eq_right hn, Finset.mul_sum]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [full_adjacency ⟨i, hi⟩, pairB, full_adjacency hm, ratio, ← hcard, weight, keep]
  split_ifs with hw
  · have hsq := projConfR_sq_eq_one_of_ne hq (ne_of_mem_of_not_mem hj hn).symm
    have hQ : Q S i j z = 1 := by
      simp only [Q, sign, hn, ↓reduceIte, hw.2.2.2.1, ← sq, hsq]
      norm_num
    rw [hQ]
    change 0 < ((remaining S i j).card : ℝ) at hp
    unfold m
    field_simp
    ring_nf
    rw [hsq, show ∀ x : ℝ, x ^ 3 = x ^ 2 * x from fun x => by ring, Real.sq_sqrt hp.le]
    ring
  · ring

/-- A cyclic change of the distinguished pair leaves the positive vertex unchanged. -/
theorem rotate_weight (i j k : V) (F : ℝ → ℝ) (z : V) :
    weight j k i F z = weight i j k F z := by
  have he : survives j k i z ↔ survives i j k z := by
    unfold survives
    grind
  have ht : face j k i z = face i j k z := by
    unfold face
    congr 1
    exact sum_congr rfl fun u _ => by ring
  by_cases h : survives i j k z
  · simp only [weight, vertex, ht, keep, h, he.mpr h, ↓reduceIte, h.2.2.2.2]
  · simp [weight, keep, h, mt he.mp h]

omit [Field K] [Fintype K] in
private lemma rotate_v (S : Finset V) (i j k : V) :
    tripleV S j k i = tripleV S i j k := by
  unfold tripleV remaining
  congr 1
  ext x
  simp only [mem_erase]
  tauto

@[expose] def selected (S : Finset V) (F : ℝ → ℝ) (i j k : V) :=
  contribution S i j k F (tripleV S i j k)

theorem expand_triple (hq : Fintype.card K % 4 = 1)
    (hc : C i j = 1) (hd : C j k = 1) (he : C k i = 1) (S : Finset V) (F : ℝ → ℝ) :
    4 * tripleEntry S i j k F =
      selected S F i j k + selected S F j k i + selected S F k i j := by
  have hv (z : V) (hz : z ∈ Sᶜ) : tripleV S i j k z = 0 :=
    ite_eq_right fun ht => mem_compl.mp hz (mem_of_mem_erase (mem_of_mem_erase
      (mem_of_mem_erase ht)))
  simp only [tripleEntry, selected, contribution, Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  rw [rotate_v S j k i, rotate_v S i j k, rotate_weight j k i, rotate_weight i j k]
  unfold weight
  linear_combination F (vertex i j k z) * (U *ᵥ tripleV S i j k) z *
    second_image_eq hq hc hd he (hv z hz)

/-- Ordered sampling without replacement. -/
@[expose] def sampleSum (S : Finset V) (a : V → V → V → ℝ) :=
  ∑ t ∈ S.offDiag, ∑ x ∈ remaining S t.1 t.2, a t.1 t.2 x

omit [Field K] [Fintype K] in
theorem rotate_sum (S : Finset V) (a : V → V → V → ℝ) :
    sampleSum S (fun x y z => a y z x) = sampleSum S a := by
  unfold sampleSum
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun t _ => ⟨(t.1.2, t.2), t.1.1⟩)
    (fun t _ => ⟨(t.2, t.1.1), t.1.2⟩) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl)
  all_goals
    rintro ⟨⟨x, y⟩, z⟩ ht
    simp only [mem_sigma, mem_offDiag, remaining, mem_erase] at ht ⊢
    grind

@[expose] def tripleMean (S : Finset V) (F : ℝ → ℝ) :=
  sampleSum S (fun x y z => tripleEntry S x y z F) / S.offDiag.card / (S.card - 2 : ℝ)

@[expose] def pairMean (S : Finset V) (F : ℝ → ℝ) (c : ℝ) :=
  (∑ t ∈ S.offDiag, pairEntry S t.1 t.2 F c) / S.offDiag.card

theorem mean_expansion (hq : Fintype.card K % 4 = 1)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → C a b = 1) (F : ℝ → ℝ) :
    4 * tripleMean S F =
      3 * (sampleSum S (selected S F) / S.offDiag.card / (S.card - 2 : ℝ)) := by
  have he : 4 * sampleSum S (fun x y z => tripleEntry S x y z F) =
      sampleSum S (selected S F) + sampleSum S (fun x y z => selected S F y z x) +
        sampleSum S (fun x y z => selected S F z x y) := by
    simp only [sampleSum, Finset.mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun t ht => sum_congr rfl fun z hz => ?_
    obtain ⟨hx, hy, hxy⟩ := mem_offDiag.mp ht
    obtain ⟨hzy, hzx, hzS⟩ := (show z ≠ t.2 ∧ z ≠ t.1 ∧ z ∈ S by
      simpa only [remaining, mem_erase] using hz)
    exact expand_triple hq (hc _ hx _ hy hxy) (hc _ hy _ hzS hzy.symm) (hc _ hzS _ hx hzx) S F
  rw [rotate_sum S (fun x y z => selected S F y z x), rotate_sum S (selected S F)] at he
  rw [tripleMean, ← mul_div_assoc, ← mul_div_assoc, he]
  ring

/-- A bound uniform in the ordered anchors. -/
@[expose] def error (B c cp n : ℝ) :=
  2 * B * Real.sqrt (6 / n) + B * Real.sqrt (8 * cp ^ 2 / n) + B * |cp - ratio n * c| +
    |ratio n * c| * (2 * B * Real.sqrt (4 / n))

/-- Quantitative finite-field form of the last cross entry. Only surviving vertices need
the bound on the multiplier. -/
theorem finite_last_cross (hq : Fintype.card K % 4 = 1) (hn : 4 ≤ S.card)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → C a b = 1)
    (hB : 0 ≤ B) (hf : ∀ t ∈ S.offDiag, ∀ x ∈ remaining S t.1 t.2, ∀ z ∈ Sᶜ,
      survives t.1 t.2 x z → |F (vertex t.1 t.2 x z)| ≤ B) (c : ℝ) :
    |4 * tripleMean S F - 3 * (Real.sqrt S.card / Real.sqrt (S.card - 2 : ℝ)) *
      pairMean S F c| ≤ 3 * error B c (cliqueCp S) S.card := by
  let m := (S.card - 2 : ℝ)
  let r := Real.sqrt S.card / Real.sqrt m
  let b := error B c (cliqueCp S) S.card
  have hm : 0 < m := by
    have : (4 : ℝ) ≤ S.card := by exact_mod_cast hn
    unfold m
    linarith
  have hd : 0 < (S.offDiag.card : ℝ) := by
    rw [offDiag_card, ← Nat.mul_sub_one]
    exact Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  have step (t) (ht : t ∈ S.offDiag) :
      |(∑ x ∈ remaining S t.1 t.2, selected S F t.1 t.2 x) -
        m * r * pairEntry S t.1 t.2 F c| ≤ m * b := by
    obtain ⟨hi, hj, hij⟩ := mem_offDiag.mp ht
    have hcard : ((remaining S t.1 t.2).card : ℝ) = m := by
      rw [remaining, card_erase_of_mem (mem_erase.mpr ⟨hij.symm, hj⟩),
        card_erase_of_mem hi, Nat.sub_sub, Nat.cast_sub (by omega : 1 + 1 ≤ S.card)]
      simp [m]
    have ha := card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp (hcard.symm ▸ hm :
      0 < ((remaining S t.1 t.2).card : ℝ)))
    have he := mean_approx hq hc hi hj F c ha hcard
    dsimp only at he
    rw [hcard] at he
    unfold r
    rw [← he, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (fun x hx =>
      (abs_sub_le _ _ _).trans (add_le_add
        (contribution_error hq hc hi hj hij hB (hf t ht x hx) hx hn (ratio S.card * c))
        (pair_approx_error hq hi hj hij ha hB (hf t ht x hx) c)))).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, hcard]
    rfl
  have bound := (abs_sum_le_sum_abs _ _).trans (sum_le_sum step)
  rw [sum_sub_distrib, ← Finset.mul_sum, sum_const, nsmul_eq_mul] at bound
  rw [mean_expansion hq hc]
  let X := sampleSum S (selected S F)
  let Y := ∑ t ∈ S.offDiag, pairEntry S t.1 t.2 F c
  change |X - m * r * Y| ≤ S.offDiag.card * (m * b) at bound
  change |3 * (X / S.offDiag.card / m) - 3 * r * (Y / S.offDiag.card)| ≤ 3 * b
  rw [show 3 * (X / S.offDiag.card / m) - 3 * r * (Y / S.offDiag.card) =
    3 * ((X - m * r * Y) / (S.offDiag.card * m)) by field_simp,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_div, abs_of_pos (mul_pos hd hm)]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (mul_pos hd hm)).mpr
    (bound.trans_eq (by ring))) (by norm_num)

/-- Projection onto the actual pair chart, with both marks deleted. -/
@[expose] def pairKeep (i j z : V) := (1 + mask i j z) / 2

/-- Compressed adjacency in the original coordinates. -/
@[expose] def adjacency (a v : V → ℝ) := a * (U *ᵥ (a * v))

theorem pairKeep_eq (hi : i ∈ S) (hj : j ∈ S) {z : V} (hz : z ∉ S) :
    pairKeep i j z = Q S i j z := by
  simp [pairKeep, mask, Q, sign, hz, (ne_of_mem_of_not_mem hi hz).symm,
    (ne_of_mem_of_not_mem hj hz).symm]

private lemma keep_b (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → C a b = 1)
    (hi : i ∈ S) (hj : j ∈ S) :
    pairKeep i j * pairB S i j = pairB S i j := by
  funext x
  by_cases hx : x ∈ remaining S i j
  · obtain ⟨hxj, hxi, hs⟩ := (show x ≠ j ∧ x ≠ i ∧ x ∈ S by
      simpa only [remaining, mem_erase] using hx)
    norm_num [pairKeep, mask, hxj, hxi, hc _ hs _ hi hxi, hc _ hs _ hj hxj]
  · simp [pairB, cliqueVec, hx]

/-- Chebyshev T₂ of the compressed adjacency on the pair vector, extended by zero. -/
theorem compressed_T₂ (hq : Fintype.card K % 4 = 1)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → C a b = 1) (hi : i ∈ S) (hj : j ∈ S) :
    let s := adjacency (pairKeep i j)
    let b := pairB S i j
    (2 : ℝ) • s (s b) - b = pairKeep i j * T₂ i j b := by
  intro s b
  let a := pairKeep i j
  have hid (v : V → ℝ) : a * (a * v) = a * v := by
    funext z
    simp only [a, pairKeep, Pi.mul_apply]
    rcases sq_eq_one_iff.mp (mask_sq hq i j z) with h | h <;> rw [h] <;> ring
  have hv : mask i j * (U *ᵥ b) = (2 : ℝ) • (a * (U *ᵥ b)) - (U *ᵥ b) := by
    funext z
    simp only [a, pairKeep, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
    ring
  have hab : a * b = b := keep_b hc hi hj
  change (2 : ℝ) • (a * (U *ᵥ (a * (a * (U *ᵥ (a * b)))))) - b = a * T₂ i j b
  rw [hab, hid, T₂, twoStep, hv, mulVec_sub, mulVec_smul, mulVec_mulVec,
    projU_mul_self hq, one_mulVec, mul_sub, hab]
  funext z
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  ring

/-- Quantitative mean-square estimate on the unswitched exterior pair chart. -/
theorem projected_T₂_error (hq : Fintype.card K % 4 = 1)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → C a b = 1) (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
    (ha : (remaining S i j).Nonempty) :
    (∑ z ∈ Sᶜ, (pairKeep i j z * T₂ i j (pairB S i j) z -
      Q S i j z * model S i j (cliqueCp S) z) ^ 2) ≤ (8 + 16 * cliqueCp S ^ 2) / S.card := by
  let x := T₂ i j (pairB S i j) - T₂ i j (cliqueVec S)
  let y := T₂ i j (cliqueVec S) - model S i j (cliqueCp S)
  have hx : x ⬝ᵥ x ≤ 4 / S.card := by
    unfold x pairB
    rw [← T₂_sub, T₂_energy hq]
    have hji := mem_erase.mpr ⟨hij.symm, hj⟩
    have bound := indicator_error ha
      (show remaining S i j ⊆ S from (erase_subset _ _).trans (erase_subset _ _))
    rw [remaining, card_erase_of_mem hji, Nat.cast_sub (card_pos.mpr ⟨j, hji⟩),
      card_erase_of_mem hi, Nat.cast_sub (card_pos.mpr ⟨i, hi⟩), Nat.cast_one] at bound
    refine bound.trans_eq ?_
    ring
  have hy : y ⬝ᵥ y = 8 * cliqueCp S ^ 2 / S.card := padded_error hq hc hi hj hij
  have hrow (z : V) (hz : z ∈ Sᶜ) :
      (pairKeep i j z * T₂ i j (pairB S i j) z - Q S i j z * model S i j (cliqueCp S) z) ^ 2 ≤
        2 * (x z * x z + y z * y z) := by
    rw [← pairKeep_eq hi hj (mem_compl.mp hz), ← mul_sub, mul_pow]
    have hb : pairKeep i j z ^ 2 ≤ 1 := by
      rcases sq_eq_one_iff.mp (mask_sq hq i j z) with h | h <;> norm_num [pairKeep, h]
    refine (mul_le_of_le_one_left (sq_nonneg _) hb).trans ?_
    have he : T₂ i j (pairB S i j) z - model S i j (cliqueCp S) z = x z + y z := by
      simp only [x, y, Pi.sub_apply]
      ring
    rw [he]
    linarith only [sq_nonneg (x z - y z)]
  refine (sum_le_sum hrow).trans ?_
  rw [← Finset.mul_sum, sum_add_distrib]
  have aux (v : V → ℝ) : ∑ z ∈ Sᶜ, v z * v z ≤ v ⬝ᵥ v :=
    sum_le_univ_sum_of_nonneg fun z => mul_self_nonneg (v z)
  refine (mul_le_mul_of_nonneg_left (add_le_add ((aux x).trans hx) ((aux y).trans_eq hy))
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  ring

/-- The row expansion is the exterior inner product with the actual compressed X²v. -/
theorem tripleEntry_eq (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → C a b = 1)
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (F : ℝ → ℝ) :
    let v := tripleV S i j k
    let X := adjacency (keep i j k)
    tripleEntry S i j k F = ∑ z ∈ Sᶜ, X (X v) z * (F (vertex i j k z) * X v z) := by
  intro v X
  have hv : keep i j k * v = v := by
    funext x
    by_cases hx : x ∈ (remaining S i j).erase k
    · obtain ⟨hxk, hxj, hxi, hs⟩ := (show x ≠ k ∧ x ≠ j ∧ x ≠ i ∧ x ∈ S by
        simpa only [remaining, mem_erase] using hx)
      have he : survives i j k x := ⟨hxi, hxj, hxk, by rw [hc _ hs _ hi hxi, hc _ hs _ hj hxj],
        by rw [hc _ hs _ hj hxj, hc _ hs _ hk hxk]⟩
      simp [keep, he]
    · simp [v, tripleV, cliqueVec, hx]
  have hid (w : V → ℝ) : keep i j k * (keep i j k * w) = keep i j k * w := by
    funext z
    simp only [Pi.mul_apply, keep]
    split <;> simp
  have hx : X v = keep i j k * (U *ᵥ v) := by rw [show X = adjacency (keep i j k) by rfl,
    adjacency, hv]
  have hxx : X (X v) = secondImage i j k v := by
    rw [hx]
    change keep i j k * (U *ᵥ (keep i j k * _)) = _
    rw [hid]
    rfl
  rw [hxx, hx]
  refine sum_congr rfl fun z _ => ?_
  simp only [v, secondImage, Pi.mul_apply, keep]
  split <;> ring

/-- For a surviving row, including one with three negative signs, the switched trace
is exactly the vertex multiplier on the standard local chart. -/
theorem vertex_chart (hq : Fintype.card K % 4 = 1)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h₁ : C i j = 1) (h₂ : C i k = 1) (h₃ : C j k = 1)
    {z : V} (hz : survives i j k z) :
    ∃ x : localSet K, vertex i j k z = Quartet.vertexV K x := by
  obtain ⟨hi, _, _, e₁, e₂⟩ := hz
  let g := tripleChart hij hik hjk
  obtain ⟨gi, gj, gk⟩ := tripleChart_spec hij hik hjk
  have hinj := (pgl2Act_bijective g).1
  have hne : pgl2Act g z ≠ none := fun h => hi (hinj (h.trans gi.symm))
  obtain ⟨x, gx⟩ := Option.ne_none_iff_exists'.mp hne
  have hs := projConfR_sq_eq_one_of_ne hq hi
  have hx : x ∈ localSet K := by
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · have h := projConfR_chart_switching hq gi gj gk h₁ h₂ h₃ hij.symm hi
      change C (pgl2Act g j) (pgl2Act g z) = _ at h
      rw [gj, gx, h₁, projConfR_symm hq i z, projConfR_symm hq j z, ← e₁,
        one_mul, ← sq, hs, projConfR_some_some hq, Basic.quadraticChar_sub_comm hq,
        sub_zero] at h
      exact_mod_cast h
    · have h := projConfR_chart_switching hq gi gj gk h₁ h₂ h₃ hik.symm hi
      change C (pgl2Act g k) (pgl2Act g z) = _ at h
      rw [gk, gx, h₂, projConfR_symm hq i z, projConfR_symm hq k z, ← e₂, ← e₁,
        one_mul, ← sq, hs, projConfR_some_some hq, Basic.quadraticChar_sub_comm hq] at h
      exact_mod_cast h
  refine ⟨⟨x, hx⟩, ?_⟩
  simp only [vertex, face, Quartet.vertexV, Quartet.quartetV, ← gx, ← gi, ← gj, ← gk,
    div_eq_mul_inv, one_mul, ← mul_assoc, ← e₁]
  rw [mul_comm _ (Real.sqrt p)⁻¹, mul_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.ofBijective _ (pgl2Act_bijective g)) _ _ fun u => ?_
  simp only [Equiv.ofBijective_apply]
  by_cases hu : u = i
  · simp [hu, projConfR_diag hq, g]
  have hgu : C (pgl2Act g i) (pgl2Act g u) = 1 := by
    rw [gi]
    cases he : pgl2Act g u with
    | none => exact (hu (hinj (he.trans gi.symm))).elim
    | some a => exact projConfR_none_some hq a
  rw [hgu, projConfR_chart_switching hq gi gj gk h₁ h₂ h₃ hij.symm hu,
    projConfR_chart_switching hq gi gj gk h₁ h₂ h₃ hik.symm hu,
    projConfR_chart_switching hq gi gj gk h₁ h₂ h₃ hi hu, h₁, h₂,
    projConfR_symm hq u i, projConfR_symm hq u j, projConfR_symm hq u k,
    projConfR_symm hq i z]
  linear_combination -C z i * C z u * C j u * C k u * C i u *
    projConfR_sq_eq_one_of_ne hq (Ne.symm hu)

end LastCross

section LastCrossLimit

open LastCross

variable {ι : Type*} {l : Filter ι} [l.NeBot]
  {K : ι → Type*} [∀ t, Field (K t)] [∀ t, Fintype (K t)] [∀ t, DecidableEq (K t)]
  {S : ∀ t, Finset (Option (K t))} {F : ℝ → ℝ} {B c X Y : ℝ}

/-- Equation (lastcross) along any common subsequence of the two expectations.
This applies to each of t, t²−1 and t³−2t whenever the corresponding multiplier is used. -/
theorem last_cross (hq : ∀ t, Fintype.card (K t) % 4 = 1) (hn : ∀ t, 4 ≤ (S t).card)
    (hc : ∀ t, ∀ a ∈ S t, ∀ b ∈ S t, a ≠ b → projConfR (K t) a b = 1)
    (hB : 0 ≤ B) (hf : ∀ t, ∀ a ∈ (S t).offDiag, ∀ x ∈ remaining (S t) a.1 a.2,
      ∀ z ∈ (S t)ᶜ, survives a.1 a.2 x z → |F (vertex a.1 a.2 x z)| ≤ B)
    (hsize : Tendsto (fun t => ((S t).card : ℝ)⁻¹) l (𝓝 0))
    (hr : Tendsto (fun t => cliqueCp (S t)) l (𝓝 c))
    (hx : Tendsto (fun t => tripleMean (S t) F) l (𝓝 X))
    (hy : Tendsto (fun t => pairMean (S t) F c) l (𝓝 Y)) :
    X = 3 / 4 * Y := by
  have hs := ((hsize.const_mul 2).const_sub 1).sqrt
  rw [mul_zero, sub_zero, Real.sqrt_one] at hs
  have hratio : Tendsto (fun t => Real.sqrt (S t).card /
      Real.sqrt ((S t).card - 2 : ℝ)) l (𝓝 1) := by
    have hi := hs.inv₀ one_ne_zero
    rw [inv_one] at hi
    refine hi.congr fun t => ?_
    have hp : 0 < ((S t).card : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (hn t))
    have hm : 0 ≤ ((S t).card - 2 : ℝ) := by
      have h : (4 : ℝ) ≤ (S t).card := by exact_mod_cast hn t
      linarith
    rw [show 1 - 2 * ((S t).card : ℝ)⁻¹ = ((S t).card - 2 : ℝ) / (S t).card by
      field_simp, Real.sqrt_div hm, inv_div]
  have hrc := hratio.mul_const c
  rw [one_mul] at hrc
  have err := ((((hsize.const_mul 6).sqrt.const_mul (2 * B)).add
    ((((hr.pow 2).const_mul 8).mul hsize).sqrt.const_mul B)).add
      ((hr.sub hrc).abs.const_mul B)).add
    (hrc.abs.mul ((hsize.const_mul 4).sqrt.const_mul (2 * B)))
  simp only [mul_zero, Real.sqrt_zero, sub_self, abs_zero, add_zero] at err
  have hb := le_of_tendsto_of_tendsto
    (((hx.const_mul 4).sub ((hratio.const_mul 3).mul hy)).abs) (err.const_mul 3)
    (Eventually.of_forall fun t => by
      simpa only [error, ratio, div_eq_mul_inv] using
        finite_last_cross (hq t) (hn t) (hc t) hB (hf t) c)
  rw [mul_one, mul_zero, abs_nonpos_iff] at hb
  linarith only [hb]

/-- In prime fields Hasse supplies the bound for every continuous multiplier. -/
theorem last_cross_prime {q : ι → ℕ} [∀ t, Fact (q t).Prime]
    {A : ∀ t, Finset (Option (ZMod (q t)))}
    (hq : ∀ t, q t % 4 = 1) (hn : ∀ t, 4 ≤ (A t).card)
    (hc : ∀ t, ∀ a ∈ A t, ∀ b ∈ A t, a ≠ b → projConfR (ZMod (q t)) a b = 1)
    (hF : Continuous F)
    (hsize : Tendsto (fun t => ((A t).card : ℝ)⁻¹) l (𝓝 0))
    (hr : Tendsto (fun t => cliqueCp (A t)) l (𝓝 c))
    (hx : Tendsto (fun t => tripleMean (A t) F) l (𝓝 X))
    (hy : Tendsto (fun t => pairMean (A t) F c) l (𝓝 Y)) :
    X = 3 / 4 * Y := by
  obtain ⟨x, _, hm⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (-2 : ℝ) ≤ 2)) hF.abs.continuousOn
  have hq' (t) : Fintype.card (ZMod (q t)) % 4 = 1 := by rw [ZMod.card, hq]
  refine last_cross (K := fun t => ZMod (q t)) (S := A) hq' hn hc
    (abs_nonneg (F x)) ?_ hsize hr hx hy
  intro t a ha k hk z _ hz
  obtain ⟨hi, hj, hij⟩ := mem_offDiag.mp ha
  obtain ⟨hkj, hk⟩ := mem_erase.mp hk
  obtain ⟨hki, hk⟩ := mem_erase.mp hk
  obtain ⟨y, hy⟩ := vertex_chart (hq' t) hij hki.symm hkj.symm (hc t _ hi _ hj hij)
    (hc t _ hi _ hk hki.symm) (hc t _ hj _ hk hkj.symm) hz
  rw [hy]
  exact hm (abs_le.mp (Arithmetic.legendre_hasse_bound (hq t) y))

end LastCrossLimit

namespace Exterior

/-- A signed rank subtraction. Each column of the frame has the same coordinate squares.
The off-diagonal entries of the weighted frame operator contribute a sum of squares. -/
theorem weighted_rank {α β : Type*} [Fintype α] [Fintype β]
    (X : Matrix α β ℝ) (w : β → ℝ) (b : ℝ) (hx : ∀ i z, X i z ^ 2 = b) :
    Fintype.card α * b ^ 2 * (∑ z, ∑ u, w z * w u) ≤
      ∑ z, ∑ u, ((Xᵀ * X) z u) ^ 2 * (w z * w u) := by
  let t := fun i j : α => (∑ z, X i z * X j z * w z) ^ 2
  have diag (i : α) : t i i = b ^ 2 * (∑ z, ∑ u, w z * w u) := by
    simp only [t, ← sq, hx, ← Finset.mul_sum, ← Finset.sum_mul, mul_pow]
  calc
    _ = ∑ i, t i i := by simp only [diag, sum_const, card_univ, nsmul_eq_mul, mul_assoc]
    _ ≤ ∑ i, ∑ j, t i j := sum_le_sum fun i _ =>
      single_le_sum (f := t i) (fun _ _ => sq_nonneg _) (mem_univ i)
    _ = _ := by
      simp only [t, sq, Matrix.mul_apply, transpose_apply, Finset.sum_mul_sum]
      simp only [Finset.sum_mul]
      -- Interchange the two pairs of finite indices.
      simp only [← sum_product' (univ : Finset α) (univ : Finset α),
        ← sum_product' (univ : Finset β) (univ : Finset β)]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {S : Finset (Option K)}

local notation "p" => (Fintype.card K : ℝ)
local notation "n" => (S.card : ℝ)
local notation "E" => (Sᶜ : Finset (Option K))
local notation "d" => biasSq S

@[expose] def rankFactor (a : ℝ) := 2 * (a - 1) / a ^ 3

theorem weighted_overlap (hq : Fintype.card K % 4 = 1) (hs : S.Nonempty)
    (w : Option K → ℝ) :
    rankFactor n * (∑ t ∈ E ×ˢ E, w t.1 * w t.2) ≤
      ∑ t ∈ E ×ˢ E, overlap S t.1 t.2 ^ 2 * (w t.1 * w t.2) := by
  have hn : 0 < n := Nat.cast_pos.mpr hs.card_pos
  have hE : Disjoint E S := disjoint_compl_left
  have hx (i : S.powersetCard 2) (z : E) : extPairMatrix K S E i z ^ 2 = 2 * n⁻¹ ^ 2 := by
    have ht (x) (h : x ∈ i.val) : projConfR K z.val x ^ 2 = 1 := by
      have hm := (mem_powersetCard.mp i.property).1 h
      exact projConfR_sq_eq_one_of_ne hq (ne_of_mem_of_not_mem hm (mem_compl.mp z.property)).symm
    simp only [extPairMatrix, of_apply, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      ← prod_pow, prod_congr rfl ht, prod_const_one, mul_one]
  have hw := weighted_rank (extPairMatrix K S E) (fun z => w z.val) _ hx
  rw [Fintype.card_coe, card_powersetCard, Nat.cast_choose_two,
    show n * (n - 1) / 2 * (2 * n⁻¹ ^ 2) ^ 2 = rankFactor n by
      unfold rankFactor
      field_simp] at hw
  simp_rw [extPairMatrix_gram hq hE] at hw
  simp only [sum_product, ← sum_coe_sort E, overlap]
  exact hw

theorem gap_rank (r : KernelRow) (hq : Fintype.card K % 4 = 1) (hs : S.Nonempty) :
    let gap := fun t : Option K × Option K => r.gap (200 * d t.1) (200 * d t.2)
    (∑ t ∈ E ×ˢ E, overlap S t.1 t.2 ^ 2 * gap t) ≤
      (∑ t ∈ E ×ˢ E, overlap S t.1 t.2 ^ 2) -
        rankFactor n * (∑ t ∈ E ×ˢ E, (1 - gap t)) := by
  have hh := sum_le_sum (s := univ) (fun k _ =>
    weighted_overlap hq hs (fun z => r.vec (200 * d z) k))
  simp only [← Finset.mul_sum] at hh
  rw [sum_comm (s := univ), sum_comm (s := univ)] at hh
  simp only [← Finset.mul_sum] at hh
  simp only [KernelRow.gap, sub_sub_cancel, mul_sub, mul_one, sum_sub_distrib]
  exact sub_le_sub_left hh _

private lemma rank_cut {α : Type*} [DecidableEq α] {T L : Finset α} (hl : L ⊆ T)
    (a w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 2)
    {b ε κ : ℝ} (hk : 0 ≤ κ) (he : ∀ x ∈ L, |a x - b| ≤ ε)
    (hfull : (∑ x ∈ T, w x * a x) ≤ (∑ x ∈ T, w x) - κ * ∑ x ∈ T, (1 - a x))
    (hlo : κ * L.card ≤ ∑ x ∈ L, w x) :
    (∑ x ∈ T \ L, w x * a x) ≤
      (∑ x ∈ T, w x) - κ * L.card + κ * ((T.card : ℝ) - L.card + 2 * ε * L.card) := by
  have h₁ : (b - ε) * (κ * L.card) ≤ ∑ x ∈ L, w x * a x := by
    by_cases h : 0 ≤ b - ε
    · refine (mul_le_mul_of_nonneg_left hlo h).trans ?_
      rw [Finset.mul_sum]
      refine sum_le_sum fun x hx => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp (he x hx)).1]) (hw x)
    exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (by positivity)).trans
      (sum_nonneg fun x _ => mul_nonneg (hw x) (ha x).1)
  have h₂ : (L.card : ℝ) * (1 - (b + ε)) ≤ ∑ x ∈ L, (1 - a x) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun x hx => by linarith only [(abs_le.mp (he x hx)).2]
  have h₃ : -((T.card : ℝ) - L.card) ≤ ∑ x ∈ T \ L, (1 - a x) := by
    have h := sum_le_sum (s := T \ L) (fun x _ =>
      show (-1 : ℝ) ≤ 1 - a x by linarith only [(ha x).2])
    rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset hl, Nat.cast_sub (card_le_card hl),
      mul_neg_one] at h
    exact h
  rw [sum_sdiff_eq_sub hl] at h₃ ⊢
  linarith only [hfull, h₁, mul_le_mul_of_nonneg_left (add_le_add h₂ h₃) hk]

private lemma dot_ge_neg (r : KernelRow) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 200) (hy : y ∈ Set.Icc (0 : ℝ) 200) :
    r.gap x y ≤ 2 := by
  have h := sum_nonneg (s := univ) (fun k _ => sq_nonneg (r.vec x k + r.vec y k))
  simp only [add_sq, sum_add_distrib, mul_assoc, ← Finset.mul_sum] at h
  unfold KernelRow.gap
  linarith only [h, r.vec_sq_le_one hx, r.vec_sq_le_one hy]

@[expose] def lowRows (S : Finset (Option K)) (δ : ℝ) :=
  Sᶜ.filter fun z => |cliqueBias K S z| ≤ δ

/-- Finite modified rank subtraction. The error uses only the size of the retained region
and the oscillation of the certificate on the discarded square. -/
theorem modified_rank (r : KernelRow) (hq : Fintype.card K % 4 = 1) (hn : 2 ≤ S.card)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1) (δ ε : ℝ)
    (he : ∀ z ∈ lowRows S δ, ∀ u ∈ lowRows S δ,
      |r.gap (200 * d z) (200 * d u) - r.gap 0 0| ≤ ε) :
    let e := ((lowRows S δ).card : ℝ) / p
    let t := ((Sᶜ).card : ℝ) / p
    rankCost S r δ ≤ normalizedRemainder n⁻¹ p⁻¹ (n ^ 2 / p) (quartetMeanSq S) e -
      2 * (mixedCenteredSum K S / p) +
      2 * (1 - n⁻¹) / (n ^ 2 / p) * (t ^ 2 - e ^ 2 + 2 * ε * e ^ 2) := by
  intro e t
  let L := lowRows S δ
  have hl : L ⊆ E := filter_subset _ _
  have hs : S.Nonempty := card_pos.mp (by omega)
  have hn' : 1 < n := by exact_mod_cast (show 1 < S.card by omega)
  have hp : 0 < p := by positivity
  have hk : 0 ≤ rankFactor n := by unfold rankFactor; have := sub_pos.mpr hn'; positivity
  have hw : rankFactor n * ((L ×ˢ L).card : ℝ) ≤
      ∑ x ∈ L ×ˢ L, overlap S x.1 x.2 ^ 2 := by
    rw [sum_product, card_product, Nat.cast_mul, ← sq, rankFactor, div_mul_eq_mul_div]
    exact ext_h_centered_gram_lower_bound hq hn
      (disjoint_left.mpr fun _ hz => mem_compl.mp (hl hz))
  have hh := rank_cut (product_subset_product hl hl)
    (fun x => r.gap (200 * d x.1) (200 * d x.2)) (fun x => overlap S x.1 x.2 ^ 2)
    (fun _ => sq_nonneg _) (fun x =>
      ⟨r.gap_nonneg (scale_mem hq _) (scale_mem hq _),
       dot_ge_neg r (scale_mem hq _) (scale_mem hq _)⟩) hk
    (fun x hx => he _ (mem_product.mp hx).1 _ (mem_product.mp hx).2) (gap_rank r hq hs) hw
  rw [card_product, card_product, Nat.cast_mul, Nat.cast_mul, ← sq, ← sq, sum_product] at hh
  have hb : (∑ z ∈ E, ∑ u ∈ E, overlap S z u ^ 2) - rankFactor n * (L.card : ℝ) ^ 2 ≤
      extCubicRemainder K S L - 2 * mixedCenteredSum K S := by
    unfold overlap
    rw [ext_h_centered_sum_eq hq hc]
    simp only [extCubicRemainder, rankFactor, card_empty, Nat.cast_zero,
      zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, div_mul_eq_mul_div]
    exact le_of_eq (by ring)
  rw [← normalizedRemainder_eq hs L]
  refine (div_le_div_of_nonneg_right (hh.trans (add_le_add_left hb _)) hp.le).trans_eq ?_
  rw [add_div, sub_div, mul_div_assoc (2 : ℝ) (mixedCenteredSum K S)]
  congr 1
  dsimp only [rankFactor, e, t, L]
  have hnp : 0 < n := Nat.cast_pos.mpr hs.card_pos
  field_simp

private lemma affine_origin (r : KernelRow) :
    ∃ v : Fin r.dim → ℝ, ∀ x ∈ Set.Icc (0 : ℝ) (1 / 400), ∀ k,
      r.vec x k - r.vec 0 k = x * v k := by
  suffices ∃ u v : Fin r.dim → ℝ, ∀ x ∈ Set.Icc (0 : ℝ) (1 / 400), ∀ k,
      r.vec x k = u k + x * v k by
    obtain ⟨u, v, hv⟩ := this
    refine ⟨v, fun x hx k => ?_⟩
    rw [hv x hx, hv 0 ⟨le_rfl, by norm_num⟩]
    ring
  cases r
  · refine ⟨SmallKernel.knotVec 0, fun k =>
      200 * (SmallKernel.knotVec 1 k - SmallKernel.knotVec 0 k), fun x hx k => ?_⟩
    obtain ⟨I, t, ht, he, hv⟩ := SmallKernel.kernelVecR_on_segment x
      ⟨hx.1, by linarith only [hx.2]⟩
    have hI : I = 0 := by
      by_contra h
      have hlo := SmallKernel.knots_strictMono.monotone
        (show (1 : Fin 11) ≤ I.castSucc by change 1 ≤ I.val; omega)
      have hhi := SmallKernel.knots_lt I
      have h₁ : SmallKernel.knots 1 = 1 / 200 := by
        norm_num [SmallKernel.knots, SmallKernel.knotXInt]
      unfold SmallKernel.segmentX at he
      linarith only [he, h₁, hlo, hx.2, mul_nonneg ht.1 (sub_nonneg.mpr hhi.le)]
    subst I
    have ht' : t = 200 * x := by
      norm_num [SmallKernel.segmentX, SmallKernel.knots, SmallKernel.knotXInt] at he
      linarith
    change SmallKernel.kernelVecR x k = _
    rw [hv, ht']
    change (1 - 200 * x) * SmallKernel.knotVec 0 k + 200 * x * SmallKernel.knotVec 1 k = _
    ring
  · refine ⟨knotVec 0, fun k => 100 * (knotVec 1 k - knotVec 0 k), fun x hx k => ?_⟩
    have h := kernelVecR_segmentX 0 (u := 100 * x)
      ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
    have he : segmentX 0 (100 * x) = x := by norm_num [segmentX, knots, knotXInt]; ring
    rw [he] at h
    change kernelVecR x k = _
    rw [h]
    change (1 - 100 * x) * knotVec 0 k + 100 * x * knotVec 1 k = _
    ring

private lemma vec_abs (r : KernelRow) (k : Fin r.dim)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 200) : |r.vec x k| ≤ 1 :=
  abs_le_of_sq_le_sq (by
    rw [one_pow]
    exact (single_le_sum (f := fun i => r.vec x i ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ k)).trans (r.vec_sq_le_one hx)) zero_le_one

theorem gap_oscillation (r : KernelRow) :
    ∃ b : ℝ, ∀ x y t : ℝ, 0 ≤ x → x ≤ t → 0 ≤ y → y ≤ t → t ≤ 1 / 400 →
      |r.gap x y - r.gap 0 0| ≤ b * t := by
  obtain ⟨v, hv⟩ := affine_origin r
  refine ⟨∑ k, 2 * |v k|, fun x y t hx hx' hy hy' ht => ?_⟩
  rw [KernelRow.gap, KernelRow.gap, sub_sub_sub_cancel_left, abs_sub_comm, ← sum_sub_distrib,
    Finset.sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  have htn := hx.trans hx'
  have h₁ := vec_abs r k (x := y) ⟨hy, by linarith⟩
  have h₂ := vec_abs r k (x := 0) ⟨le_rfl, by norm_num⟩
  rw [show r.vec x k * r.vec y k - r.vec 0 k * r.vec 0 k =
    (r.vec x k - r.vec 0 k) * r.vec y k + r.vec 0 k * (r.vec y k - r.vec 0 k) by ring,
    hv x ⟨hx, hx'.trans ht⟩, hv y ⟨hy, hy'.trans ht⟩]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul, abs_of_nonneg hx, abs_of_nonneg hy]
  calc
    _ ≤ t * |v k| * 1 + 1 * (t * |v k|) := by gcongr
    _ = _ := by ring

theorem moment_one (hq : Fintype.card K % 4 = 1) (hs : S.Nonempty)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1) :
    moment S 1 = 1 - cliqueCp S ^ 2 := by
  have hn : 0 < n := Nat.cast_pos.mpr hs.card_pos
  have hp : 0 < p := by positivity
  rw [← dotProduct_extW_self hq hc hs, dotProduct, ← sum_subset (subset_univ E) (by
    intro z _ hz
    rw [extW_eq_zero_on_clique hq hc (by simpa using hz), zero_mul]), moment, Finset.mul_sum]
  refine sum_congr rfl fun z hz => ?_
  simp only [biasSq, pow_one, extW, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    LastCross.full_adjacency hs, cliqueVec, mem_compl.mp hz, ↓reduceIte, mul_zero, sub_zero]
  rw [← sq, mul_pow, div_pow, Real.sq_sqrt hn.le, Real.sq_sqrt hp.le]

end Exterior

namespace ExteriorLimit

open Exterior

variable {ι : Type*} {l : Filter ι} {K : ι → Type*} [∀ i, Field (K i)]
  [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)] {S : ∀ i, Finset (Option (K i))}
  {c Δ H H₆ H₈ M₂ M₁ W Z T₀ b₀ : ℝ} {δ : ι → ℝ}

omit [∀ i, DecidableEq (K i)] in
private lemma scales (hn : ∀ i, 2 ≤ (S i).card)
    (hx : Tendsto (fun i => ((S i).card : ℝ)⁻¹) l (𝓝 0))
    (hr : Tendsto (fun i => ((S i).card : ℝ) / Real.sqrt (Fintype.card (K i) : ℝ)) l (𝓝 c)) :
    Tendsto (fun i => cliqueCp (S i)) l (𝓝 c) ∧
    Tendsto (fun i => ((S i).card : ℝ) ^ 2 / (Fintype.card (K i) : ℝ)) l (𝓝 (c ^ 2)) ∧
    Tendsto (fun i => ((S i).card : ℝ) / (Fintype.card (K i) : ℝ)) l (𝓝 0) ∧
    Tendsto (fun i => (Fintype.card (K i) : ℝ)⁻¹) l (𝓝 0) := by
  have hp (i) : 0 < ((S i).card : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (hn i))
  have h := hr.pow 2
  simp only [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h
  have hcp := hr.mul (hx.const_sub 1)
  rw [sub_zero, mul_one] at hcp
  have hnq : Tendsto (fun i => ((S i).card : ℝ) / (Fintype.card (K i) : ℝ)) l (𝓝 0) := by
    have ht := h.mul hx
    rw [mul_zero] at ht
    refine ht.congr fun i => ?_
    have := hp i
    field_simp
  refine ⟨hcp.congr fun i => ?_, h, hnq, ?_⟩
  · have := hp i
    unfold cliqueCp
    field_simp
  · have ht := hnq.mul hx
    rw [mul_zero] at ht
    refine ht.congr fun i => ?_
    have := hp i
    field_simp

private lemma rem_limit {x y r m e : ι → ℝ} (hc : 0 < c)
    (hx : Tendsto x l (𝓝 0)) (hy : Tendsto y l (𝓝 0))
    (hr : Tendsto r l (𝓝 (c ^ 2))) (hm : Tendsto m l (𝓝 (Δ + c ^ 2)))
    (he : Tendsto e l (𝓝 1)) :
    Tendsto (fun i => normalizedRemainder (x i) (y i) (r i) (m i) (e i)) l (𝓝 Δ) := by
  have ha : c ^ 2 ≠ 0 := by positivity
  have h₁ := (((hx.const_sub 1).mul ((hx.const_mul 2).const_sub 1)).mul
    ((hx.const_mul 3).const_sub 1)).mul hm
  have h₂ := ((((((hx.const_sub 1).const_mul 3).mul ((hy.const_sub 1).pow 2)).add hx).sub_const
    2).add ((hy.const_add 1).pow 2)).div hr ha
  have h₃ := (((hx.const_mul 6).mul hy).mul (hx.const_sub 1)).mul ((hx.const_mul 2).const_sub 1)
  have h₄ := hx.mul ((((hx.const_sub 1).pow 2).sub hx).pow 2)
  have h₅ := (hx.const_sub 1).mul (((((hx.const_mul 2).const_sub 1).pow 2).sub hx).pow 2)
  have h₆ := (((hx.const_sub 1).const_mul 2).mul (he.pow 2)).div hr ha
  have h := ((((h₁.add h₂).add h₃).sub (hr.mul (h₄.add h₅)))).sub h₆
  norm_num at h
  rw [show Δ + c ^ 2 + 2 / c ^ 2 - c ^ 2 - 2 / c ^ 2 = Δ by ring] at h
  exact h

/-- One clique-by-exterior block removes exactly H in the limit. -/
theorem mixed_block_limit (hq : ∀ i, Fintype.card (K i) % 4 = 1)
    (hn : ∀ i, 2 ≤ (S i).card)
    (hcl : ∀ i, ∀ a ∈ S i, ∀ b ∈ S i, a ≠ b → projConfR (K i) a b = 1)
    (hx : Tendsto (fun i => ((S i).card : ℝ)⁻¹) l (𝓝 0))
    (hr : Tendsto (fun i => ((S i).card : ℝ) / Real.sqrt (Fintype.card (K i))) l (𝓝 c))
    (hH : Tendsto (fun i => moment (S i) 2) l (𝓝 H)) :
    Tendsto (fun i => mixedCenteredSum (K i) (S i) / Fintype.card (K i)) l (𝓝 H) := by
  obtain ⟨hcp, _, ht, hy⟩ := scales hn hx hr
  have h₁ := (((hx.const_mul 10).sub_const 2).sub ((hx.pow 2).const_mul 4)).mul
    ((hcp.pow 2).const_sub 1)
  have h₂ := ((hy.const_add 1).sub ht).mul ((hx.const_sub 1).pow 2)
  have h := (((hx.const_mul 4).const_sub 1).mul hH).add (hx.mul (h₁.add h₂))
  norm_num at h
  refine h.congr fun i => ?_
  have hs : (S i).Nonempty := card_pos.mp (lt_of_lt_of_le (by decide) (hn i))
  have hp : 0 < (Fintype.card (K i) : ℝ) := by positivity
  have hsize : 0 < ((S i).card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have he : moment (S i) 2 = extBiasMoment (K i) (S i) (S i)ᶜ := by
    simp only [moment, biasSq, cliqueBias, mul_pow, ← pow_mul, extBiasMoment, cliqueSignSum,
      ← Finset.mul_sum, show 2 * 2 = 4 by rfl]
    field_simp
  rw [he, mixedCenteredSum_eq (hq i) hs (hcl i), cliqueCp, div_pow, Real.sq_sqrt hp.le]
  field_simp

theorem density (hq : ∀ i, Fintype.card (K i) % 4 = 1) (hn : ∀ i, 2 ≤ (S i).card)
    (hx : Tendsto (fun i => ((S i).card : ℝ)⁻¹) l (𝓝 0))
    (hr : Tendsto (fun i => ((S i).card : ℝ) / Real.sqrt (Fintype.card (K i))) l (𝓝 c))
    (hdp : ∀ i, 0 < δ i)
    (hcut : Tendsto (fun i => (((S i).card : ℝ) * δ i ^ 2)⁻¹) l (𝓝 0)) :
    Tendsto (fun i => (((S i)ᶜ).card : ℝ) / (Fintype.card (K i) : ℝ)) l (𝓝 1) ∧
    Tendsto (fun i => ((lowRows (S i) (δ i)).card : ℝ) / (Fintype.card (K i) : ℝ)) l (𝓝 1) := by
  obtain ⟨_, _, hnp, hy⟩ := scales hn hx hr
  have ht : Tendsto (fun i => (((S i)ᶜ).card : ℝ) / (Fintype.card (K i) : ℝ)) l (𝓝 1) := by
    have h := (hy.const_add 1).sub hnp
    rw [add_zero, sub_zero] at h
    refine h.congr fun i => ?_
    rw [card_compl, Nat.cast_sub (card_le_univ _), Fintype.card_option, Nat.cast_add,
      Nat.cast_one]
    have hp : 0 < (Fintype.card (K i) : ℝ) := by positivity
    field_simp
  have he : Tendsto (fun i => ((lowRows (S i) (δ i)).card : ℝ) /
      (Fintype.card (K i) : ℝ)) l (𝓝 1) := by
    have hb := ht.sub hcut
    rw [sub_zero] at hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hb ht (fun i => ?_) (fun i => ?_)
    · have hS : (S i).Nonempty := card_pos.mp (lt_of_lt_of_le (by decide) (hn i))
      have hsub : lowRows (S i) (δ i) ⊆ (S i)ᶜ := filter_subset _ _
      have hlarge := ext_large_bias_card (R := (S i)ᶜ \ lowRows (S i) (δ i))
        (hq i) hS (hdp i) (by
          intro z hz
          obtain ⟨hz, h⟩ := mem_sdiff.mp hz
          by_contra! hh
          apply h
          refine mem_filter.mpr ⟨hz, ?_⟩
          rw [cliqueBias, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((S i).card : ℝ)⁻¹),
            inv_mul_le_iff₀ (Nat.cast_pos.mpr hS.card_pos), mul_comm]
          exact hh.le)
      rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)] at hlarge
      have hp : 0 < (Fintype.card (K i) : ℝ) := by positivity
      rw [sub_le_comm, ← sub_div, div_le_iff₀ hp, mul_comm, ← div_eq_mul_inv]
      exact hlarge
    · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact_mod_cast card_le_card (show lowRows (S i) (δ i) ⊆ (S i)ᶜ from filter_subset _ _)
  exact ⟨ht, he⟩

/-- Along a diagonal subsequence the low-bias square has relative side tending to one.
The condition on its size holds, for instance, at cutoff n^(-1/4). -/
theorem rank_limit (r : KernelRow) (hc : 0 < c)
    (hq : ∀ i, Fintype.card (K i) % 4 = 1) (hn : ∀ i, 2 ≤ (S i).card)
    (hcl : ∀ i, ∀ a ∈ S i, ∀ b ∈ S i, a ≠ b → projConfR (K i) a b = 1)
    (hx : Tendsto (fun i => ((S i).card : ℝ)⁻¹) l (𝓝 0))
    (hr : Tendsto (fun i => ((S i).card : ℝ) / Real.sqrt (Fintype.card (K i) : ℝ)) l (𝓝 c))
    (hm : Tendsto (fun i => quartetMeanSq (S i)) l (𝓝 (Δ + 2 * H + c ^ 2)))
    (hd : Tendsto δ l (𝓝 0)) (hdp : ∀ i, 0 < δ i)
    (hcut : Tendsto (fun i => (((S i).card : ℝ) * δ i ^ 2)⁻¹) l (𝓝 0))
    (hH : Tendsto (fun i => moment (S i) 2) l (𝓝 H)) :
    ∃ u : ι → ℝ, Tendsto u l (𝓝 Δ) ∧ ∀ᶠ i in l, rankCost (S i) r (δ i) ≤ u i := by
  obtain ⟨_, hs, _, hy⟩ := scales hn hx hr
  obtain ⟨ht, he⟩ := density hq hn hx hr hdp hcut
  obtain ⟨b, hb⟩ := gap_oscillation r
  have hsmall := (hd.pow 2).const_mul 200
  norm_num at hsmall
  have h₁ := ((hx.const_sub 1).const_mul 2).div hs (by positivity)
  have h₂ := ((ht.pow 2).sub (he.pow 2)).add
    (((hsmall.const_mul b).const_mul 2).mul (he.pow 2))
  have hmix := mixed_block_limit hq hn hcl hx hr hH
  have h := ((rem_limit hc hx hy hs hm he).sub (hmix.const_mul 2)).add (h₁.mul h₂)
  norm_num at h
  refine ⟨_, h, ?_⟩
  filter_upwards [hsmall.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 400))]
    with i hi
  refine modified_rank r (hq i) (hn i) (hcl i) (δ i) (b * (200 * δ i ^ 2)) ?_
  intro z hz u hu
  have le (x) (hx' : x ∈ lowRows (S i) (δ i)) : 200 * biasSq (S i) x ≤ 200 * δ i ^ 2 := by
    unfold biasSq
    exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr
      ((mem_filter.mp hx').2.trans (le_abs_self _))) (by norm_num)
  exact hb _ _ _ (by unfold biasSq; positivity) (le _ hz)
    (by unfold biasSq; positivity) (le _ hu) hi.le

theorem mixed_limit (hc : 0 < c) (hs : ∀ i, (S i).Nonempty)
    (hr : Tendsto (fun i => ((S i).card : ℝ) / Real.sqrt (Fintype.card (K i) : ℝ)) l (𝓝 c))
    (hH : Tendsto (fun i => moment (S i) 2) l (𝓝 H))
    (h₂ : Tendsto (fun i => BB (S i)) l (𝓝 M₂))
    (h₁ : Tendsto (fun i => BD (S i)) l (𝓝 M₁)) (hb : (H / c) ^ 2 ≤ b₀) :
    Tendsto (fun i => (∑ z ∈ (S i)ᶜ, ∑ u ∈ (S i)ᶜ,
      biasSq (S i) z * biasSq (S i) u * centeredH (K i) (S i) z u ^ 2) / (Fintype.card (K i) : ℝ))
        l (𝓝 (M₂ - 2 * M₁ + (H / c) ^ 2)) ∧
      M₂ - 2 * M₁ + (H / c) ^ 2 ≤ M₂ - 2 * M₁ + b₀ := by
  refine ⟨?_, by linarith only [hb]⟩
  exact ((h₂.sub (h₁.const_mul 2)).add ((hH.div hr hc.ne').pow 2)).congr
    (fun i => (mixed_energy (hs i)).symm)

/-- Both kernels at their exact coefficients. The inputs identify the four limiting
pairings BB, BD, AC' and AE' of the six-vector calculation along the common subsequence. -/
theorem kernel [l.NeBot] (r : KernelRow) (hc : 0 < c)
    (hq : ∀ i, Fintype.card (K i) % 4 = 1) (hn : ∀ i, 2 ≤ (S i).card)
    (hcl : ∀ i, ∀ a ∈ S i, ∀ b ∈ S i, a ≠ b → projConfR (K i) a b = 1)
    (hx : Tendsto (fun i => ((S i).card : ℝ)⁻¹) l (𝓝 0))
    (hr : Tendsto (fun i => ((S i).card : ℝ) / Real.sqrt (Fintype.card (K i) : ℝ)) l (𝓝 c))
    (hm : Tendsto (fun i => quartetMeanSq (S i)) l (𝓝 (Δ + 2 * H + c ^ 2)))
    (hd : Tendsto δ l (𝓝 0)) (hdp : ∀ i, 0 < δ i)
    (hcut : Tendsto (fun i => (((S i).card : ℝ) * δ i ^ 2)⁻¹) l (𝓝 0))
    (hH : Tendsto (fun i => moment (S i) 2) l (𝓝 H))
    (h₆ : Tendsto (fun i => moment (S i) 3) l (𝓝 H₆))
    (h₈ : Tendsto (fun i => moment (S i) 4) l (𝓝 H₈))
    (h₂ : Tendsto (fun i => BB (S i)) l (𝓝 M₂))
    (h₁ : Tendsto (fun i => BD (S i)) l (𝓝 M₁))
    (hac : Tendsto (fun i => cross (S i) (δ i) (cliqueCorrH (K i) (S i))) l
      (𝓝 (4 * W - 3 * (c * H + Z) - c * H₆)))
    (hae : Tendsto (fun i => cross (S i) (δ i)
      (fun z u => cliqueBias (K i) (S i) z * cliqueBias (K i) (S i) u)) l
      (𝓝 (T₀ - c * H₆))) (hb : (H / c) ^ 2 ≤ b₀) :
    0 ≤ r.N₀ c H H₆ H₈ M₂ M₁ b₀ ∧
      (4 * W - 3 * (c * H + Z) - T₀) ^ 2 ≤ Δ * r.N₀ c H H₆ H₈ M₂ M₁ b₀ := by
  obtain ⟨u, hu, hle⟩ := rank_limit r hc hq hn hcl hx hr hm hd hdp hcut hH
  obtain ⟨hcp, _, _, hy⟩ := scales hn hx hr
  have hs (i) : (S i).Nonempty := card_pos.mp (lt_of_lt_of_le (by decide) (hn i))
  have ha : Tendsto (fun i => moment (S i) 1) l (𝓝 (1 - c ^ 2)) :=
    ((hcp.pow 2).const_sub 1).congr fun i => (moment_one (hq i) (hs i) (hcl i)).symm
  have hpure := (((ha.sub hH).const_mul (r.A / 200)).add
    ((hH.sub h₆).const_mul r.B)).add ((h₆.sub h₈).const_mul (200 * r.D))
  have hmix := (h₂.sub (h₁.const_mul 2)).add ((hH.div hr hc.ne').pow 2)
  have hfull : Tendsto (fun i => fullEnergy (S i) r) l
      (𝓝 (r.N₀ c H H₆ H₈ M₂ M₁ ((H / c) ^ 2))) := by
    have h := ((hy.const_sub 1).mul hpure).add (((hr.pow 2).const_mul r.F).mul hmix)
    rw [sub_zero, one_mul] at h
    exact h.congr fun i => (fullEnergy_eq r (hq i) (hs i) (hcl i)).symm
  have hfin (i) := finite_kernel (S := S i) r (δ i) (hq i)
  have hΔ := ge_of_tendsto hu (hle.mono fun i hi => (hfin i).1.trans hi)
  have hN := ge_of_tendsto hfull (Eventually.of_forall fun i => (hfin i).2.1)
  have hp : 0 ≤ r.F := by cases r <;> norm_num [KernelRow.F]
  have hsub : r.N₀ c H H₆ H₈ M₂ M₁ ((H / c) ^ 2) ≤ r.N₀ c H H₆ H₈ M₂ M₁ b₀ := by
    unfold KernelRow.N₀
    gcongr
  refine ⟨hN.trans hsub, le_trans ?_ (mul_le_mul_of_nonneg_left hsub hΔ)⟩
  have hcross := hac.sub hae
  rw [sub_sub_sub_cancel_right] at hcross
  refine le_of_tendsto_of_tendsto (hcross.pow 2) (hu.mul hfull) ?_
  exact hle.mono fun i hi => (hfin i).2.2.trans (mul_le_mul_of_nonneg_right hi (hfin i).2.1)

end ExteriorLimit

section Holder

/-- Three-factor Hölder in the form used for the mean-square exterior image.
The two intermediate sums use √a, so the proof covers rows of zero mass. -/
theorem exterior_holder {α : Type*} (E : Finset α) (f a : α → ℝ)
    (ha : ∀ z ∈ E, 0 ≤ a z) :
    (∑ z ∈ E, f z ^ 2 * a z) ^ 3 ≤
      (∑ z ∈ E, f z ^ 6) * (∑ z ∈ E, a z ^ 2) * ∑ z ∈ E, a z := by
  let P := ∑ z ∈ E, f z ^ 2 * a z
  let L := fun z => f z ^ 4 * Real.sqrt (a z)
  let M := fun z => a z * Real.sqrt (a z)
  have h₁ : P ^ 2 ≤ (∑ z ∈ E, L z) * (∑ z ∈ E, M z) := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul E (fun z _ => by unfold L; positivity)
      (fun z hz => mul_nonneg (ha z hz) (Real.sqrt_nonneg _)) ?_
    intro z hz
    unfold L M
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (ha z hz)]
    exact le_of_eq (by ring)
  have h₂ : (∑ z ∈ E, L z) ^ 2 ≤ (∑ z ∈ E, f z ^ 6) * P := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul E (fun z _ => by positivity)
      (fun z hz => mul_nonneg (sq_nonneg _) (ha z hz)) ?_
    intro z hz
    unfold L
    rw [mul_pow, Real.sq_sqrt (ha z hz)]
    exact le_of_eq (by ring)
  have h₃ : (∑ z ∈ E, M z) ^ 2 ≤ (∑ z ∈ E, a z ^ 2) * ∑ z ∈ E, a z := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul E (fun z _ => sq_nonneg _) ha ?_
    intro z hz
    unfold M
    rw [mul_pow, Real.sq_sqrt (ha z hz)]
  by_cases hp : 0 < P
  · apply le_of_mul_le_mul_left _ hp
    have h := pow_le_pow_left₀ (sq_nonneg _) h₁ 2
    rw [mul_pow] at h
    have h₄ := h.trans (mul_le_mul h₂ h₃ (sq_nonneg _) (by positivity))
    change P * P ^ 3 ≤ _
    linarith only [h₄]
  have hz := le_antisymm (le_of_not_gt hp)
    (show 0 ≤ P from sum_nonneg fun z h => mul_nonneg (sq_nonneg _) (ha z h))
  change P ^ 3 ≤ _
  rw [hz, zero_pow (by decide : 3 ≠ 0)]
  exact mul_nonneg (by positivity) (sum_nonneg ha)

/-- Equation (appB3) and Hölder on a restricted set of input rows. -/
theorem holder_restricted {α : Type*} [Fintype α] [DecidableEq α]
    (E A : Finset α) (f W : α → ℝ) (h : α → α → ℝ) {p : ℝ} {U : Matrix α α ℝ}
    (hp : 0 < p) (hU : Uᵀ * U = 1) (he : ∀ u z, |U u z| ≤ 1 / Real.sqrt p)
    (ha : ∀ z ∈ E, 0 ≤ holderRow A W h U z) :
    let a := holderRow A W h U
    (∑ z ∈ E, f z ^ 2 * a z) ^ 3 ≤
      (∑ z ∈ E, f z ^ 6) *
        (1 / p * (∑ u ∈ A, ∑ v ∈ A, h u v ^ 4) * ∑ u ∈ A, W u ^ 4) * ∑ z ∈ E, a z := by
  intro a
  refine (exterior_holder E f a ha).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (by positivity)) (sum_nonneg ha))
  exact (sum_le_univ_sum_of_nonneg fun z => sq_nonneg (a z)).trans
    (holder_row_estimate A W h hp hU he)

/-- Slot 21 is P₀, the pairing AN in the seven-vector Gram matrix.
The two terms paid at the outer step are H₆ and H, with Δ paid separately. -/
theorem holder_payment {c H₆ H Δ U V W μ P : ℝ} (hc : 0 ≤ 1 - c ^ 2)
    (h₆ : 0 ≤ H₆) (hH : 0 ≤ H) (hΔ : 0 ≤ Δ)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hw : 0 ≤ W) (hμ : 0 ≤ μ) (hp : 0 ≤ P)
    (hh : P ^ 3 ≤ (1 - c ^ 2) * H₆ * H * Δ)
    (hd : (1 - c ^ 2) * μ ^ 3 ≤ U * V * W) :
    μ * P ≤ U / 3 * H₆ + V / 3 * H + W / 3 * Δ := by
  linarith only [holder_linearization hc h₆ hH hΔ hu hv hw hμ hp hh hd]

/-- The third-order projection contributes exactly one quarter of the third variance. -/
theorem third_moment_bound {c H M₁ M₂ M₃ v₁ v₂ v₃ : ℝ}
    (h₁ : M₁ = (H / c) ^ 2 + v₁ / 4)
    (h₂ : M₂ = (H / c) ^ 2 + v₁ / 2 + v₂ / 6)
    (h₃ : M₃ = (H / c) ^ 2 + 3 * v₁ / 4 + v₂ / 2 + v₃ / 4)
    (hv : 0 ≤ v₃) : (H / c) ^ 2 ≤ M₃ - 3 * M₂ + 3 * M₁ := by
  linarith only [h₁, h₂, h₃, hv]

end Holder

namespace FinalAssembly.Replay

variable (a : Replay) (m : Fin 64 → ℝ)

/-- Secant on the first two intervals and Jensen on the unbounded interval. -/
theorem square_le_b (hone : m 0 = 1) (hc : 0 < (a.q.c : ℝ))
    (hJ : (m 1 / (a.q.c : ℝ)) ^ 2 ≤ m 7)
    (hi : a.hi ≠ 0 → m 1 ∈ Set.Icc (a.lo : ℝ) a.hi) :
    (m 1 / (a.q.c : ℝ)) ^ 2 ≤ a.b m := by
  rw [b, hone]
  by_cases hz : a.hi = 0
  · simpa only [intervalBound, hz, Rat.cast_zero, ite_true] using hJ
  rw [div_pow]
  exact intervalBound_secant hc (by exact_mod_cast hz) (hi hz).1 (hi hz).2 _

/-- Literal evaluation of the polynomial row with the retained eighth moment. -/
theorem kernelNorm_eq (hone : m 0 = 1) :
    value a.kernelNorm m =
      KernelRow.moderate.N₀ a.q.c (m 1) (m 9) (m 55) (m 8) (m 7) (a.b m) := by
  simp only [kernelNorm, val_add, val_mul, val_sub, dot_unit, bound_eq, hone, Rat.cast_mul,
    Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat, KernelRow.N₀,
    KernelRow.pureCost, KernelRow.A, KernelRow.B, KernelRow.D, KernelRow.F]
  ring

open Exterior in
/-- Supplies the two kernel fields of Replay.Moments without assuming the Gram block. -/
theorem kernel_of_exterior_limits {ι : Type*} {l : Filter ι} [l.NeBot]
    {K : ι → Type*} [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    {S : ∀ i, Finset (Option (K i))} {δ : ι → ℝ}
    (hone : m 0 = 1) (hc : 0 < (a.q.c : ℝ)) (hJ : (m 1 / (a.q.c : ℝ)) ^ 2 ≤ m 7)
    (hi : a.hi ≠ 0 → m 1 ∈ Set.Icc (a.lo : ℝ) a.hi)
    (hq : ∀ i, Fintype.card (K i) % 4 = 1) (hn : ∀ i, 2 ≤ (S i).card)
    (hcl : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, x ≠ y → projConfR (K i) x y = 1)
    (hx : Tendsto (fun i => ((S i).card : ℝ)⁻¹) l (𝓝 0))
    (hr : Tendsto (fun i => ((S i).card : ℝ) / Real.sqrt (Fintype.card (K i))) l (𝓝 a.q.c))
    (hm : Tendsto (fun i => quartetMeanSq (S i)) l (𝓝 (m 56 + 2 * m 1 + (a.q.c : ℝ) ^ 2)))
    (hd : Tendsto δ l (𝓝 0)) (hdp : ∀ i, 0 < δ i)
    (hcut : Tendsto (fun i => (((S i).card : ℝ) * δ i ^ 2)⁻¹) l (𝓝 0))
    (hH : Tendsto (fun i => moment (S i) 2) l (𝓝 (m 1)))
    (h₆ : Tendsto (fun i => moment (S i) 3) l (𝓝 (m 9)))
    (h₈ : Tendsto (fun i => moment (S i) 4) l (𝓝 (m 55)))
    (h₂ : Tendsto (fun i => BB (S i)) l (𝓝 (m 8)))
    (h₁ : Tendsto (fun i => BD (S i)) l (𝓝 (m 7)))
    (hac : Tendsto (fun i => cross (S i) (δ i) (cliqueCorrH (K i) (S i))) l
      (𝓝 (4 * m 57 - 3 * ((a.q.c : ℝ) * m 1 + m 3) - a.q.c * m 9)))
    (hae : Tendsto (fun i => cross (S i) (δ i)
      (fun z u => cliqueBias (K i) (S i) z * cliqueBias (K i) (S i) u)) l
      (𝓝 (m 11 - a.q.c * m 9))) :
    0 ≤ value a.kernelNorm m ∧
      (4 * m 57 - 3 * ((a.q.c : ℝ) * m 1 + m 3) - m 11) ^ 2 ≤ m 56 * value a.kernelNorm m := by
  rw [kernelNorm_eq a m hone]
  exact ExteriorLimit.kernel .moderate hc hq hn hcl hx hr hm hd hdp hcut hH h₆ h₈ h₂ h₁ hac hae
    (a.square_le_b m hone hc hJ hi)

/-- Either of the two multipliers' diagonals is allowed to vanish. -/
theorem kernel_payment {p q w Δ N X : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hw : w ^ 2 ≤ 64 * p * q) (hΔ : 0 ≤ Δ) (hN : 0 ≤ N) (hx : X ^ 2 ≤ Δ * N) :
    0 ≤ p * Δ + q * N + w / 4 * X := by
  have h : (w / 4 * X) ^ 2 ≤ (p * Δ + q * N) ^ 2 := by
    linarith only [mul_le_mul hw hx (sq_nonneg _) (by positivity), sq_nonneg (p * Δ - q * N)]
  linarith only [(abs_le.mp (abs_le_of_sq_le_sq h (by positivity))).1]

/-- Direct payment at the Hölder row, before the remaining moment constraints are imposed. -/
theorem holder_nonneg (hc : a.Checks) (h₆ : 0 ≤ m 9) (hH : 0 ≤ m 1) (hΔ : 0 ≤ m 56)
    (hp : 0 ≤ m 21) (hh : m 21 ^ 3 ≤ (1 - (a.q.c : ℝ) ^ 2) * m 9 * m 1 * m 56) :
    0 ≤ value a.holder m := by
  obtain ⟨_, ha, hu, hv, hw, hm, hd, _⟩ := hc
  have h := holder_payment (c := a.q.c) (U := a.U) (V := a.V) (W := a.W) (μ := a.mu)
    (by exact_mod_cast ha) h₆ hH hΔ (by exact_mod_cast hu) (by exact_mod_cast hv)
    (by exact_mod_cast hw) (by exact_mod_cast hm) hp hh (by exact_mod_cast hd)
  simp only [holder, val_add, val_mul, val_sub, dot_unit, Rat.cast_div, Rat.cast_ofNat]
  linarith only [h]

end FinalAssembly.Replay

namespace Exterior

open LastCross

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {S : Finset (Option K)}

local notation "p" => (Fintype.card K : ℝ)
local notation "n" => (S.card : ℝ)
local notation "E" => (Sᶜ : Finset (Option K))
local notation "d" => biasSq S
local notation "h" => cliqueCorrH K S
local notation "f" => cliqueBias K S
local notation "U" => projU K

/-- The contribution of any subset of exterior input rows to R. -/
@[expose] def part (S A : Finset (Option K)) (i j z : Option K) :=
  ∑ u ∈ A, extW S u * U u z * (projConfR K u i * projConfR K u j)

@[expose] def powerRow (S A : Finset (Option K)) (z : Option K) :=
  𝔼 i ∈ S, 𝔼 j ∈ S, part S A i j z ^ 2

@[expose] def P₀ (S : Finset (Option K)) :=
  ∑ z ∈ Sᶜ, biasSq S z * powerRow S Sᶜ z

theorem part_eq (hq : Fintype.card K % 4 = 1)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1) (i j z : Option K) :
    part S E i j z = R S i j z := by
  rw [part, R, mulVec, dotProduct, ← sum_subset (subset_univ E) (by
    intro x _ hx
    simp only [Pi.mul_apply, extW_eq_zero_on_clique hq hc (by simpa using hx), mul_zero])]
  refine sum_congr rfl fun u hu => ?_
  simp only [Pi.mul_apply, sign, mem_compl.mp hu, ↓reduceIte, (projU_isSymm hq).apply u z]
  ring

/-- Independence factors the two masks into the square of h. -/
theorem powerRow_eq (S A : Finset (Option K)) (z : Option K) :
    powerRow S A z = holderRow A (extW S) (cliqueCorrH K S) U z := by
  have he (u v : Option K) :
      (𝔼 i ∈ S, projConfR K u i * projConfR K v i) = cliqueCorrH K S u v := by
    rw [expect_eq_sum_div_card, cliqueCorrH, div_eq_inv_mul]
  simp only [powerRow, part, sq, Finset.sum_mul_sum, expect_sum_comm, holderRow]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  have ht (i j) :
      extW S u * U u z * (projConfR K u i * projConfR K u j) *
        (extW S v * U v z * (projConfR K v i * projConfR K v j)) =
      (extW S u * extW S v * U u z * U v z) *
        (projConfR K u i * projConfR K v i) * (projConfR K u j * projConfR K v j) := by ring
  simp only [ht, ← mul_expect, ← expect_mul, he]
  ring

theorem power_nonneg (S A : Finset (Option K)) (z : Option K) : 0 ≤ powerRow S A z :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _

theorem power_total (hq : Fintype.card K % 4 = 1) (hs : S.Nonempty)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1) :
    ∑ z, powerRow S E z = 1 - cliqueCp S ^ 2 := by
  have ht (i j : Option K) (hi : i ∈ S) (hj : j ∈ S) :
      ∑ z, part S E i j z ^ 2 = 1 - cliqueCp S ^ 2 := by
    simp only [part_eq hq hc, sq (R S i j _)]
    change R S i j ⬝ᵥ R S i j = _
    rw [R, dotProduct_projU_mulVec hq, ← dotProduct_extW_self hq hc hs]
    refine sum_congr rfl fun z _ => ?_
    by_cases hz : z ∈ S
    · simp [sign, hz]
    simp only [Pi.mul_apply, sign, hz, ↓reduceIte, ← sq, mul_pow,
      projConfR_sq_eq_one_of_ne hq (ne_of_mem_of_not_mem hi hz).symm,
      projConfR_sq_eq_one_of_ne hq (ne_of_mem_of_not_mem hj hz).symm, one_pow, one_mul]
  simp only [powerRow, ← expect_sum_comm]
  conv_rhs => rw [← expect_const hs (1 - cliqueCp S ^ 2)]
  refine expect_congr rfl fun i hi => ?_
  conv_rhs => rw [← expect_const hs (1 - cliqueCp S ^ 2)]
  exact expect_congr rfl fun j hj => ht i j hi hj

/-- The hierarchy Y₁[1,1] ≤ t₃ ≤ P₀ by two applications of conditional Jensen. -/
theorem jensen_chain {α ι : Type*} [Fintype ι] [Nonempty ι]
    (A : Finset α) (g : α → ℝ) (x : α → ι → ι → ℝ) :
    (∑ z ∈ A, g z ^ 2 * (𝔼 j, 𝔼 i, x z i j) ^ 2) ≤
      (∑ z ∈ A, g z ^ 2 * (𝔼 j, (𝔼 i, x z i j) ^ 2)) ∧
    (∑ z ∈ A, g z ^ 2 * (𝔼 j, (𝔼 i, x z i j) ^ 2)) ≤
      ∑ z ∈ A, g z ^ 2 * (𝔼 j, 𝔼 i, x z i j ^ 2) := by
  refine ⟨weighted_jensen A g (fun z j => 𝔼 i, x z i j), ?_⟩
  refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (expect_le_expect fun j _ => ?_)
    (sq_nonneg _)
  classical
  simpa only [sum_singleton, one_pow, one_mul] using
    weighted_jensen ({z} : Finset α) (fun _ => 1) (fun w i => x w i j)

/-- The (1,1) entry of Y₁, with both anchors sampled independently. -/
@[expose] def Y₁₁ (S : Finset (Option K)) :=
  ∑ z ∈ Sᶜ, biasSq S z * (𝔼 j : S, 𝔼 i : S, R S i j z) ^ 2

theorem Y₁₁_le (hq : Fintype.card K % 4 = 1) (hs : S.Nonempty)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1) : Y₁₁ S ≤ P₀ S := by
  let _ : Nonempty S := hs.to_subtype
  have hJ := jensen_chain E f (fun z (i j : S) => R S i j z)
  refine (hJ.1.trans hJ.2).trans_eq ?_
  have he (a : Option K → ℝ) : (𝔼 j : S, a j) = 𝔼 j ∈ S, a j := by
    rw [expect_eq_sum_div_card, expect_eq_sum_div_card, card_univ, Fintype.card_coe,
      ← sum_attach S a]
    rfl
  refine sum_congr rfl fun z _ => congrArg (d z * ·) ?_
  simp only [powerRow, part_eq hq hc]
  rw [expect_comm]
  exact (he (fun i => 𝔼 j : S, R S i j z ^ 2)).trans
    (expect_congr rfl fun i _ => he (fun j => R S i j z ^ 2))

private lemma split_sq (x y t : ℝ) (ht : 0 < t) :
    (x + y) ^ 2 ≤ (1 + t) * x ^ 2 + (1 + t⁻¹) * y ^ 2 := by
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add, ← mul_assoc t (1 + t⁻¹), mul_add t 1, mul_inv_cancel₀ ht.ne']
  linarith only [sq_nonneg (t * x - y)]

private lemma split_power {A : Finset (Option K)} (ha : A ⊆ E) (z : Option K)
    {t : ℝ} (ht : 0 < t) :
    powerRow S E z ^ 2 ≤ (1 + t) ^ 3 * powerRow S (E \ A) z ^ 2 +
      (1 + t⁻¹) ^ 3 * powerRow S A z ^ 2 := by
  have he (i j : Option K) : part S E i j z = part S (E \ A) i j z + part S A i j z :=
    (sum_sdiff ha).symm
  have hb : powerRow S E z ≤ (1 + t) * powerRow S (E \ A) z + (1 + t⁻¹) * powerRow S A z := by
    simp only [powerRow, he, mul_expect, ← expect_add_distrib]
    exact expect_le_expect fun _ _ => expect_le_expect fun _ _ => split_sq _ _ _ ht
  exact (pow_le_pow_left₀ (power_nonneg _ _ _) hb 2).trans
    ((split_sq _ _ _ ht).trans_eq (by ring))

/-- Removing the centering from a set of rows costs at most 2|A|/n² after normalization. -/
theorem uncenter (hq : Fintype.card K % 4 = 1) (hs : S.Nonempty)
    {A : Finset (Option K)} (ha : A ⊆ E) :
    (∑ z ∈ A, ∑ u ∈ A, h z u ^ 4) ≤
      (∑ z ∈ A, ∑ u ∈ A, overlap S z u ^ 2) + A.card * (2 / n * (p / n)) := by
  rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun z hz => ?_
  have hr := (sum_le_univ_sum_of_nonneg (s := A) fun u => sq_nonneg (h z u)).trans_eq
    (sum_cliqueCorrH_sq_eq hq hs (mem_compl.mp (ha hz)))
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left hr
    (by positivity : 0 ≤ 2 / n)) _)
  rw [Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  unfold overlap
  rw [div_eq_mul_inv]
  linarith only [sq_nonneg n⁻¹]

/-- Unweighted rank subtraction, with the mixed blocks retained. -/
@[expose] def rankRemainder (S L : Finset (Option K)) :=
  extCubicRemainder K S L / p - 2 * (mixedCenteredSum K S / p)

@[expose] def fourthCap (S L : Finset (Option K)) :=
  rankRemainder S L + 2 * (((Sᶜ).card : ℝ) / p - L.card / p) / ((S.card : ℝ) ^ 2 / p)

theorem fourth_cap (hq : Fintype.card K % 4 = 1) (hn : 2 ≤ S.card)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1)
    {A L : Finset (Option K)} (hl : L ⊆ E) (ha : A ⊆ E \ L) :
    (∑ z ∈ A, ∑ u ∈ A, h z u ^ 4) / p ≤ fourthCap S L := by
  have hS : S.Nonempty := card_pos.mp (by omega)
  have hsub : A ×ˢ A ⊆ (E ×ˢ E) \ (L ×ˢ L) := by
    intro x hx
    obtain ⟨hz, hu⟩ := mem_product.mp hx
    exact mem_sdiff.mpr ⟨mem_product.mpr
      ⟨(mem_sdiff.mp (ha hz)).1, (mem_sdiff.mp (ha hu)).1⟩,
      fun ht => (mem_sdiff.mp (ha hz)).2 (mem_product.mp ht).1⟩
  have h₁ := (sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ =>
    sq_nonneg (overlap S x.1 x.2))).trans (ext_h_subtraction hq hn hc
      (disjoint_left.mpr fun _ hx => mem_compl.mp (hl hx)))
  rw [sum_product] at h₁
  have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card ha))
    (by positivity : 0 ≤ 2 / n * (p / n))
  have h₃ := (uncenter hq hS (ha.trans sdiff_subset)).trans (add_le_add h₁ h₂)
  rw [card_sdiff_of_subset hl, Nat.cast_sub (card_le_card hl)] at h₃
  refine (div_le_div_of_nonneg_right h₃ (Nat.cast_nonneg _)).trans_eq ?_
  have hnp : 0 < n := Nat.cast_pos.mpr hS.card_pos
  have hp : 0 < p := by positivity
  unfold fourthCap rankRemainder
  field_simp

private lemma w_fourth (hs : S.Nonempty) {A : Finset (Option K)} (ha : A ⊆ E) :
    ∑ z ∈ A, extW S z ^ 4 = n / p * (n / p * ∑ z ∈ A, d z ^ 2) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun z hz => ?_
  simp only [extW, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cliqueVec, mem_compl.mp (ha hz),
    ↓reduceIte, mul_zero, sub_zero, full_adjacency hs, biasSq]
  rw [show 4 = 2 * 2 by rfl, pow_mul, mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

private lemma row_bound (hq : Fintype.card K % 4 = 1) (hn : 2 ≤ S.card)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1)
    {A L : Finset (Option K)} (hl : L ⊆ E) (ha : A ⊆ E \ L) {b : ℝ}
    (hb : n / p * (∑ z ∈ A, d z ^ 2) ≤ b) :
    p / n * (∑ z, powerRow S A z ^ 2) ≤ fourthCap S L * b := by
  have hs : S.Nonempty := card_pos.mp (by omega)
  have hp : 0 < p := by positivity
  have hnp : 0 < n := Nat.cast_pos.mpr hs.card_pos
  have h₁ := fourth_cap hq hn hc hl ha
  have h₂ := projU_holder_row_estimate (S := S) hq A (extW S)
  rw [w_fourth hs (ha.trans sdiff_subset)] at h₂
  simp only [powerRow_eq]
  refine (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ p / n)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul h₁ hb (by positivity)
    ((by positivity : 0 ≤ (∑ z ∈ A, ∑ u ∈ A, h z u ^ 4) / p).trans h₁))
  field_simp

/-- A quantitative cutoff estimate. Two weighted square inequalities suffice in place
of the triangle inequality in the mixed fourth norm. -/
theorem row_cut (hq : Fintype.card K % 4 = 1) (hn : 2 ≤ S.card)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1) {δ : ℝ} (hd : 0 < δ) :
    p / n * (∑ z, powerRow S E z ^ 2) ≤
      (1 + Real.sqrt δ) ^ 3 * (fourthCap S (lowRows S δ) * moment S 2 +
        Real.sqrt δ * fourthCap S ∅) := by
  let L := lowRows S δ
  have hl : L ⊆ E := filter_subset _ _
  have high := row_bound hq hn hc hl (Subset.refl (E \ L)) (b := moment S 2)
    (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => sq_nonneg _)) (by positivity))
  have hsmall : n / p * (∑ z ∈ L, d z ^ 2) ≤ δ ^ 2 := by
    calc
      _ ≤ n / p * ∑ z ∈ E, δ ^ 2 * d z := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hl (fun _ _ _ => by
          unfold biasSq; positivity))
        refine sum_le_sum fun z hz => ?_
        rw [sq (d z)]
        exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr
          ((mem_filter.mp hz).2.trans (le_abs_self _))) (sq_nonneg _)
      _ = δ ^ 2 * moment S 1 := by rw [← Finset.mul_sum, mul_left_comm]; simp [moment]
      _ ≤ δ ^ 2 := by
        rw [moment_one hq (card_pos.mp (by omega)) hc]
        exact mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ (sq_nonneg _))
  have low := row_bound hq hn hc (empty_subset E)
    (show L ⊆ E \ ∅ by simpa using hl) hsmall
  have ht := Real.sqrt_pos.mpr hd
  have hsum := sum_le_sum (s := univ) fun z _ => split_power hl z ht
  rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  refine (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ p / n)).trans ?_
  rw [mul_add, mul_left_comm (p / n), mul_left_comm (p / n)]
  refine (add_le_add (mul_le_mul_of_nonneg_left high (by positivity : 0 ≤ (1 + Real.sqrt δ) ^ 3))
    (mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ (1 + (Real.sqrt δ)⁻¹) ^ 3))).trans_eq ?_
  rw [mul_add ((1 + Real.sqrt δ) ^ 3), show (1 + (Real.sqrt δ)⁻¹) ^ 3 *
      (fourthCap S ∅ * δ ^ 2) = (1 + Real.sqrt δ) ^ 3 * (Real.sqrt δ * fourthCap S ∅) by
    rw [show δ ^ 2 = Real.sqrt δ ^ 4 by
      rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hd.le]]
    field_simp
    ring]

/-- The finite Hölder inequality with explicit cost for the discarded rows. -/
theorem holder_cut (hq : Fintype.card K % 4 = 1) (hn : 2 ≤ S.card)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1) {δ : ℝ} (hd : 0 < δ) :
    P₀ S ^ 3 ≤ (1 - cliqueCp S ^ 2) * moment S 3 *
      ((1 + Real.sqrt δ) ^ 3 * (fourthCap S (lowRows S δ) * moment S 2 +
        Real.sqrt δ * fourthCap S ∅)) := by
  have hs : S.Nonempty := card_pos.mp (by omega)
  have hn' : 0 < n := Nat.cast_pos.mpr hs.card_pos
  have hp : 0 < p := by positivity
  have ha := power_nonneg S E
  have h₁ := exterior_holder E f (powerRow S E) (fun z _ => ha z)
  have h₂ := mul_le_mul
    (mul_le_mul_of_nonneg_left (sum_le_univ_sum_of_nonneg (s := E)
      (fun z => sq_nonneg (powerRow S E z))) (by positivity : 0 ≤ ∑ z ∈ E, f z ^ 6))
    (sum_le_univ_sum_of_nonneg (s := E) ha) (sum_nonneg fun z _ => ha z) (by positivity)
  have htotal := power_total hq hs hc
  have hpos : 0 ≤ 1 - cliqueCp S ^ 2 := htotal ▸ sum_nonneg (fun z _ => ha z)
  have hM : 0 ≤ moment S 3 := by unfold moment biasSq; positivity
  refine (h₁.trans h₂).trans (le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left (row_cut hq hn hc hd) (mul_nonneg hpos hM)))
  rw [htotal]
  simp only [moment, biasSq, ← pow_mul, show 2 * 3 = 6 by rfl]
  field_simp

/-- The AM–GM estimate on BB from the exterior Gram calculation. -/
theorem BB_le (hq : Fintype.card K % 4 = 1) (hs : S.Nonempty) :
    (n / Real.sqrt p) ^ 2 * BB S ≤ moment S 2 := by
  have hn : 0 < n := Nat.cast_pos.mpr hs.card_pos
  have hp : 0 < p := by positivity
  have row : (∑ z ∈ E, ∑ u ∈ E, d z ^ 2 * h z u ^ 2) ≤ (∑ z ∈ E, d z ^ 2) * (p / n) := by
    rw [Finset.sum_mul]
    refine sum_le_sum fun z hz => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      ((sum_le_univ_sum_of_nonneg fun u => sq_nonneg (h z u)).trans_eq
        (sum_cliqueCorrH_sq_eq hq hs (mem_compl.mp hz))) (sq_nonneg _)
  have col : (∑ z ∈ E, ∑ u ∈ E, d u ^ 2 * h z u ^ 2) ≤ (∑ z ∈ E, d z ^ 2) * (p / n) := by
    rw [sum_comm]
    have symm (z u : Option K) : h z u = h u z := by
      simp only [cliqueCorrH, mul_comm]
    simpa only [symm] using row
  have hb : (∑ z ∈ E, ∑ u ∈ E, (f z * f u * h z u) ^ 2) ≤ (∑ z ∈ E, d z ^ 2) * (p / n) := by
    apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
    rw [two_mul ((∑ z ∈ E, d z ^ 2) * _)]
    refine le_trans ?_ (add_le_add row col)
    simp only [Finset.mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun z _ => sum_le_sum fun u _ => ?_
    unfold biasSq
    linarith only [mul_nonneg (sq_nonneg (f z ^ 2 - f u ^ 2)) (sq_nonneg (h z u))]
  unfold BB moment
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb hp.le)
    (sq_nonneg _)).trans_eq ?_
  rw [div_pow, Real.sq_sqrt hp.le]
  field_simp

end Exterior

namespace ExteriorLimit

open Exterior

variable {ι : Type*} {l : Filter ι} {K : ι → Type*} [∀ i, Field (K i)]
  [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)] {S : ∀ i, Finset (Option (K i))}
  {c Δ H H₆ M₂ P : ℝ} {δ : ι → ℝ}

/-- The retained remainder tends to Δ. On the entire exterior square the additional
rank contribution tends to 2/c². -/
theorem rank_remainders (hc : 0 < c)
    (hq : ∀ i, Fintype.card (K i) % 4 = 1) (hn : ∀ i, 2 ≤ (S i).card)
    (hcl : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, x ≠ y → projConfR (K i) x y = 1)
    (hx : Tendsto (fun i => ((S i).card : ℝ)⁻¹) l (𝓝 0))
    (hr : Tendsto (fun i => ((S i).card : ℝ) / Real.sqrt (Fintype.card (K i))) l (𝓝 c))
    (hm : Tendsto (fun i => quartetMeanSq (S i)) l (𝓝 (Δ + 2 * H + c ^ 2)))
    (hdp : ∀ i, 0 < δ i)
    (hcut : Tendsto (fun i => (((S i).card : ℝ) * δ i ^ 2)⁻¹) l (𝓝 0))
    (hH : Tendsto (fun i => moment (S i) 2) l (𝓝 H)) :
    Tendsto (fun i => rankRemainder (S i) (lowRows (S i) (δ i))) l (𝓝 Δ) ∧
      Tendsto (fun i => rankRemainder (S i) ∅) l (𝓝 (Δ + 2 / c ^ 2)) := by
  obtain ⟨_, hs, _, hy⟩ := scales hn hx hr
  have he := (density hq hn hx hr hdp hcut).2
  have h := (rem_limit hc hx hy hs hm he).sub
    ((mixed_block_limit hq hn hcl hx hr hH).const_mul 2)
  rw [add_sub_cancel_right] at h
  have hn' (i) : (S i).Nonempty := card_pos.mp (lt_of_lt_of_le (by decide) (hn i))
  refine ⟨h.congr (fun i => ?_), ?_⟩
  · rw [rankRemainder, normalizedRemainder_eq (hn' i)]
  have h₁ := h.add ((((hx.const_sub 1).const_mul 2).mul (he.pow 2)).div hs (by positivity))
  norm_num at h₁
  refine h₁.congr fun i => ?_
  rw [rankRemainder, normalizedRemainder_eq (hn' i) ∅]
  simp only [normalizedRemainder, card_empty, Nat.cast_zero, zero_div,
    zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero]
  ring

/-- The full exterior square in the rank subtraction lemma. -/
theorem square_limit
    (hq : ∀ i, Fintype.card (K i) % 4 = 1)
    (hcl : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, x ≠ y → projConfR (K i) x y = 1)
    (ht : Tendsto (fun i => rankRemainder (S i) ∅) l (𝓝 (Δ + 2 / c ^ 2))) :
    Tendsto (fun i => (∑ z ∈ (S i)ᶜ, ∑ u ∈ (S i)ᶜ, overlap (S i) z u ^ 2) /
      Fintype.card (K i)) l (𝓝 (Δ + 2 / c ^ 2)) := by
  refine ht.congr fun i => ?_
  unfold overlap rankRemainder
  rw [ext_h_centered_sum_eq (hq i) (hcl i), sub_div, mul_div_assoc]

/-- The limiting homogeneous estimate from the finite row calculation.
Only the scalar moments and the clique ratio are taken as limits. -/
theorem holder [l.NeBot] (hc : 0 < c)
    (hq : ∀ i, Fintype.card (K i) % 4 = 1) (hn : ∀ i, 2 ≤ (S i).card)
    (hcl : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, x ≠ y → projConfR (K i) x y = 1)
    (hx : Tendsto (fun i => ((S i).card : ℝ)⁻¹) l (𝓝 0))
    (hr : Tendsto (fun i => ((S i).card : ℝ) / Real.sqrt (Fintype.card (K i))) l (𝓝 c))
    (hm : Tendsto (fun i => quartetMeanSq (S i)) l (𝓝 (Δ + 2 * H + c ^ 2)))
    (hH : Tendsto (fun i => moment (S i) 2) l (𝓝 H))
    (h₆ : Tendsto (fun i => moment (S i) 3) l (𝓝 H₆))
    (hP : Tendsto (fun i => P₀ (S i)) l (𝓝 P)) :
    0 ≤ P ∧ P ^ 3 ≤ (1 - c ^ 2) * H₆ * H * Δ := by
  have hn' (i) : 0 < ((S i).card : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (hn i))
  let t := fun i => Real.sqrt (Real.sqrt ((S i).card : ℝ)⁻¹)
  have hd : Tendsto t l (𝓝 0) := by simpa only [Real.sqrt_zero] using hx.sqrt.sqrt
  have hdp (i) : 0 < t i := by unfold t; have := hn' i; positivity
  have hcut : Tendsto (fun i => (((S i).card : ℝ) * t i ^ 2)⁻¹) l (𝓝 0) := by
    have h := hx.sqrt
    rw [Real.sqrt_zero] at h
    refine h.congr fun i => ?_
    have hn₀ := hn' i
    unfold t
    rw [Real.sq_sqrt (by positivity)]
    field_simp
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  obtain ⟨hcp, hs, _, _⟩ := scales hn hx hr
  obtain ⟨ht, he⟩ := density hq hn hx hr hdp hcut
  obtain ⟨h₁, h₂⟩ := rank_remainders hc hq hn hcl hx hr hm hdp hcut hH
  have hhi : Tendsto (fun i => fourthCap (S i) (lowRows (S i) (t i))) l (𝓝 Δ) := by
    have h := h₁.add (((ht.sub he).const_mul 2).div hs (by positivity))
    norm_num at h
    exact h
  have hlo : Tendsto (fun i => fourthCap (S i) ∅) l (𝓝 (Δ + 2 / c ^ 2 + 2 / c ^ 2)) := by
    have h := h₂.add ((ht.const_mul 2).div hs (by positivity))
    simp only [fourthCap, card_empty, Nat.cast_zero, zero_div, sub_zero]
    rw [mul_one] at h
    exact h
  have h := (((hcp.pow 2).const_sub 1).mul h₆).mul
    (((hd.sqrt.const_add 1).pow 3).mul ((hhi.mul hH).add (hd.sqrt.mul hlo)))
  simp only [Real.sqrt_zero, add_zero, one_pow, one_mul, zero_mul] at h
  refine ⟨ge_of_tendsto hP (Eventually.of_forall fun i =>
    sum_nonneg fun z _ => mul_nonneg (sq_nonneg _) (power_nonneg _ _ _)), ?_⟩
  exact (le_of_tendsto_of_tendsto (hP.pow 3) h (Eventually.of_forall fun i =>
    holder_cut (hq i) (hn i) (hcl i) (hdp i))).trans_eq (by ring)

/-- The same three-term charge controls the smaller conditional moment Y₁[1,1]. -/
theorem holder_Y₁₁ [l.NeBot] {Y U V W μ : ℝ}
    (hq : ∀ i, Fintype.card (K i) % 4 = 1) (hs : ∀ i, (S i).Nonempty)
    (hcl : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, x ≠ y → projConfR (K i) x y = 1)
    (hY : Tendsto (fun i => Y₁₁ (S i)) l (𝓝 Y)) (hP : Tendsto (fun i => P₀ (S i)) l (𝓝 P))
    (hc : 0 ≤ 1 - c ^ 2) (h₆ : 0 ≤ H₆) (hH : 0 ≤ H) (hΔ : 0 ≤ Δ)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hw : 0 ≤ W) (hμ : 0 ≤ μ)
    (hh : 0 ≤ P ∧ P ^ 3 ≤ (1 - c ^ 2) * H₆ * H * Δ)
    (hd : (1 - c ^ 2) * μ ^ 3 ≤ U * V * W) :
    μ * Y ≤ U / 3 * H₆ + V / 3 * H + W / 3 * Δ := by
  have hle := le_of_tendsto_of_tendsto hY hP
    (Eventually.of_forall fun i => Y₁₁_le (hq i) (hs i) (hcl i))
  exact (mul_le_mul_of_nonneg_left hle hμ).trans
    (holder_payment hc h₆ hH hΔ hu hv hw hμ hh.1 hh.2 hd)

/-- The BB estimate supplies the second-moment bound on the first interval. -/
theorem BB_limit [l.NeBot] (hq : ∀ i, Fintype.card (K i) % 4 = 1)
    (hs : ∀ i, (S i).Nonempty)
    (hr : Tendsto (fun i => ((S i).card : ℝ) / Real.sqrt (Fintype.card (K i))) l (𝓝 c))
    (hH : Tendsto (fun i => moment (S i) 2) l (𝓝 H))
    (h₂ : Tendsto (fun i => BB (S i)) l (𝓝 M₂)) : c ^ 2 * M₂ ≤ H :=
  le_of_tendsto_of_tendsto ((hr.pow 2).mul h₂) hH (Eventually.of_forall fun i =>
    BB_le (hq i) (hs i))

end ExteriorLimit

end

end Paley.Higher
