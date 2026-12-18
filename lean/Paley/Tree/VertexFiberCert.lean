/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Tree.OuterRootDilation

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two vertex fibers

We integrate the rational parametrization of the cubic outer roots exactly.
The moments of orders zero, two and four suffice for both the two eigenvalues of
the degree-eight witness in Section 11 and the lifted scalar Cauchy estimate.
The witness parameters come from the outer block of `certificate_fibers_degree8.json`.
The test at `0.66195` is labeled `thm:refined` in the paper.
-/

open MeasureTheory Real

public section

namespace Paley.Tree

noncomputable section

/-- Rightmost root in the rational parametrization of a cubic fiber. -/
@[expose] def rootRight (x : ℝ) : ℝ := 2 * (3 - x ^ 2) / (3 + x ^ 2)

/-- Leftmost root of the same cubic. -/
@[expose] def rootLeft (x : ℝ) : ℝ := -(3 - x ^ 2 + 6 * x) / (3 + x ^ 2)

/-- Conditional probability of choosing the right root, with conditional mean `-w/2`. -/
@[expose] def rootProb (x : ℝ) : ℝ :=
  (-rootRight x * (rootRight x ^ 2 - 3) / 2 - rootLeft x) / (rootRight x - rootLeft x)

/-- Density of the positive branch before multiplication by `6 √3 / π`. -/
@[expose] def rootWeight (x : ℝ) : ℝ := rootProb x / (3 + x ^ 2)

/-- Both signs contribute equally to the fourth moment. -/
@[expose] def fourthIntegrand (x : ℝ) : ℝ := 2 * rootWeight x * rootRight x ^ 4

/-- Both extreme roots map to the same point under the cubic. -/
theorem root_cubic_eq (x : ℝ) :
    rootLeft x ^ 3 - 3 * rootLeft x = rootRight x ^ 3 - 3 * rootRight x := by
  unfold rootLeft rootRight
  field_simp
  ring

theorem root_gap_eq (x : ℝ) :
    rootRight x - rootLeft x = 3 * (3 - x ^ 2 + 2 * x) / (3 + x ^ 2) := by
  unfold rootRight rootLeft
  ring

private lemma root_num_pos {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 < 3 - x ^ 2 := by
  nlinarith [hx.1, hx.2]

theorem root_gap_pos {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < rootRight x - rootLeft x := by
  rw [root_gap_eq]
  have hx₀ := hx.1
  have hn := root_num_pos hx
  positivity

theorem rootProb_eq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    rootProb x = 2 * x * (3 - x ^ 2 + 6 * x) / (3 + x ^ 2) ^ 2 := by
  rw [rootProb, div_eq_iff (root_gap_pos hx).ne']
  unfold rootRight rootLeft
  field_simp
  ring

theorem rootProb_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    rootProb x ∈ Set.Icc (0 : ℝ) 1 := by
  have hx₀ := hx.1
  have hx₁ := sub_nonneg.mpr hx.2
  have hn := root_num_pos hx
  rw [rootProb_eq hx, Set.mem_Icc, div_le_iff₀ (by positivity)]
  refine ⟨by positivity, ?_⟩
  rw [← sub_nonneg, show 1 * (3 + x ^ 2) ^ 2 - 2 * x * (3 - x ^ 2 + 6 * x) =
    (1 - x) * (x + 3) * (3 - x ^ 2) by ring]
  positivity

/-- The barycenter of the endpoint law is minus half the common cubic value. -/
theorem rootProb_mean {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    rootProb x * rootRight x + (1 - rootProb x) * rootLeft x =
      -(rootRight x ^ 3 - 3 * rootRight x) / 2 := by
  have h : rootProb x * (rootRight x - rootLeft x) =
      -rootRight x * (rootRight x ^ 2 - 3) / 2 - rootLeft x :=
    div_mul_cancel₀ _ (root_gap_pos hx).ne'
  linear_combination h

theorem rootWeight_eq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    rootWeight x = 2 * x * (3 - x ^ 2 + 6 * x) / (3 + x ^ 2) ^ 3 := by
  rw [rootWeight, rootProb_eq hx]
  field_simp

theorem fourthIntegrand_eq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    fourthIntegrand x =
      64 * x * (3 - x ^ 2 + 6 * x) * (3 - x ^ 2) ^ 4 / (3 + x ^ 2) ^ 7 := by
  rw [fourthIntegrand, rootWeight_eq hx, rootRight]
  field_simp
  ring

theorem rootLeft_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    rootLeft x ∈ Set.Icc (-2 : ℝ) (-1) := by
  have hd : 0 < 3 + x ^ 2 := by positivity
  rw [rootLeft, Set.mem_Icc, le_div_iff₀ hd, div_le_iff₀ hd]
  constructor
  · linarith only [sq_nonneg (x - 1)]
  · nlinarith [hx.1, hx.2]

theorem rootRight_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    rootRight x ∈ Set.Icc (1 : ℝ) 2 := by
  have hd : 0 < 3 + x ^ 2 := by positivity
  rw [rootRight, Set.mem_Icc, le_div_iff₀ hd, div_le_iff₀ hd]
  constructor <;> nlinarith [hx.1, hx.2]

private lemma weight_nonneg {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ rootWeight x := by
  rw [rootWeight_eq hx]
  have hx₀ := hx.1
  have hn := root_num_pos hx
  positivity

private lemma right_cont : Continuous rootRight := by
  unfold rootRight
  exact (by fun_prop : Continuous (fun x : ℝ => 2 * (3 - x ^ 2))).div
    (by fun_prop) (fun x => by positivity)

private lemma weight_cont : ContinuousOn rootWeight (Set.Icc 0 1) := by
  refine ContinuousOn.congr (f := fun x : ℝ =>
    2 * x * (3 - x ^ 2 + 6 * x) / (3 + x ^ 2) ^ 3) ?_ (fun _ hx => rootWeight_eq hx)
  exact Continuous.continuousOn (Continuous.div (by fun_prop) (by fun_prop)
    (fun x => by positivity))

/-- The arctangent part of each primitive contributes exactly `c` after normalization. -/
private lemma moment_integral (f g : ℝ → ℝ) (c : ℝ) (hf : ContinuousOn f (Set.Icc 0 1))
    (hg : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (f x - c / (3 + x ^ 2)) x) :
    (6 * √3 / π) * (∫ x in (0 : ℝ)..1, f x) = c + (6 * √3 / π) * (g 1 - g 0) := by
  let F := fun x => g x + c * (arctan (x / √3) / √3)
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (f x) x := by
    rw [Set.uIcc_of_le zero_le_one]
    intro x hx
    have h : HasDerivAt (fun y => arctan (y / √3) / √3) (1 / (3 + x ^ 2)) x := by
      convert (((hasDerivAt_id' x).div_const (√3)).arctan.div_const (√3)) using 1
      field_simp
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    convert (hg x hx).fun_add (h.const_mul c) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (hf.intervalIntegrable_of_Icc zero_le_one)]
  dsimp only [F]
  rw [one_div, arctan_inv_sqrt_three, zero_div, arctan_zero]
  field_simp
  ring

/-- The density of the two branches has total mass one. -/
theorem outer_root_mass :
    (6 * √3 / π) * (∫ x in (0 : ℝ)..1, 2 * rootWeight x) = 1 := by
  let g := fun x : ℝ => (x ^ 3 + 2 * x ^ 2 - 3 * x) / (3 + x ^ 2) ^ 2
  rw [moment_integral (fun x => 2 * rootWeight x) g 1 (continuousOn_const.mul weight_cont)]
  · norm_num [g]
  intro x hx
  rw [rootWeight_eq hx]
  have h := hasDerivAt_id' x
  have hn := ((h.fun_pow 3).fun_add ((h.fun_pow 2).const_mul 2)).fun_sub (h.const_mul 3)
  have hd := ((h.fun_pow 2).const_add 3).fun_pow 2
  convert hn.fun_div hd (by positivity) using 1
  norm_num
  field_simp
  ring

private lemma second_cont :
    ContinuousOn (fun x => 2 * rootWeight x * rootRight x ^ 2) (Set.Icc 0 1) :=
  (continuousOn_const.mul weight_cont).mul (right_cont.continuousOn.pow 2)

private lemma fourth_cont : ContinuousOn fourthIntegrand (Set.Icc 0 1) :=
  (continuousOn_const.mul weight_cont).mul (right_cont.continuousOn.pow 4)

/-- The rational coordinate gives the same variance as the angular calculation. -/
theorem outer_root_variance_eq :
    (6 * √3 / π) * (∫ x in (0 : ℝ)..1, 2 * rootWeight x * rootRight x ^ 2) =
      1 + 9 * √3 / (4 * π) := by
  let g := fun x : ℝ =>
    (x ^ 7 + 8 * x ^ 6 - 21 * x ^ 5 + 63 * x ^ 3 + 72 * x ^ 2 - 27 * x) / (3 + x ^ 2) ^ 4
  rw [moment_integral _ g 1 second_cont]
  · norm_num [g]
    ring
  intro x hx
  rw [rootWeight_eq hx, rootRight]
  have h := hasDerivAt_id' x
  have h₁ := ((h.fun_pow 7).fun_add ((h.fun_pow 6).const_mul 8)).fun_sub
    ((h.fun_pow 5).const_mul 21)
  have h₂ := (h₁.fun_add ((h.fun_pow 3).const_mul 63)).fun_add ((h.fun_pow 2).const_mul 72)
  have hd := ((h.fun_pow 2).const_add 3).fun_pow 4
  convert (h₂.fun_sub (h.const_mul 27)).fun_div hd (by positivity) using 1
  norm_num
  field_simp
  ring

/-- The rational part of the fourth-moment primitive increases by exactly `9/8`. -/
theorem outer_root_fourth_moment_eq :
    (6 * √3 / π) * (∫ x in (0 : ℝ)..1, fourthIntegrand x) =
      2 + 27 * √3 / (4 * π) := by
  let g := fun x : ℝ =>
    (2 * x ^ 11 + 32 * x ^ 10 - 94 * x ^ 9 + 468 * x ^ 7 + 960 * x ^ 6 -
      1404 * x ^ 5 + 2538 * x ^ 3 + 2592 * x ^ 2 - 486 * x) / (3 + x ^ 2) ^ 6
  rw [moment_integral _ g 2 fourth_cont]
  · norm_num [g]
    ring
  intro x hx
  rw [fourthIntegrand_eq hx]
  have h := hasDerivAt_id' x
  have h₁ := ((h.fun_pow 11).const_mul 2).fun_add ((h.fun_pow 10).const_mul 32)
  have h₂ := (h₁.fun_sub ((h.fun_pow 9).const_mul 94)).fun_add ((h.fun_pow 7).const_mul 468)
  have h₃ := (h₂.fun_add ((h.fun_pow 6).const_mul 960)).fun_sub ((h.fun_pow 5).const_mul 1404)
  have h₄ := (h₃.fun_add ((h.fun_pow 3).const_mul 2538)).fun_add ((h.fun_pow 2).const_mul 2592)
  have hd := ((h.fun_pow 2).const_add 3).fun_pow 6
  convert (h₄.fun_sub (h.const_mul 486)).fun_div hd (by positivity) using 1
  norm_num
  field_simp
  ring

theorem outer_root_variance_lt : 1 + 9 * √3 / (4 * π) < (2240491 / 1000000 : ℝ) := by
  have hs : √3 < (173205081 / 100000000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity)]
  linarith only [hs, Real.pi_gt_d6]

/-- This strict bound uses the exact identity `m₄ = 3 v - 1`. -/
theorem outer_root_fourth_moment_lt :
    (6 * √3 / π) * (∫ x in (0 : ℝ)..1, fourthIntegrand x) < (5721473 / 1000000 : ℝ) := by
  rw [outer_root_fourth_moment_eq]
  rw [show 27 * √3 / (4 * π) = 3 * (9 * √3 / (4 * π)) by ring]
  linarith only [outer_root_variance_lt]

/-! ## The degree-eight witness -/

namespace VertexFiber

/-- Upper left entry of the precision witness. -/
@[expose] def m0 : ℝ := 4309034766297 / 1000000000000

/-- Off-diagonal entry. -/
@[expose] def m1 : ℝ := 6179625943 / 200000000000

/-- Lower right entry. -/
@[expose] def m2 : ℝ := 763914401 / 125000000000

/-- Vertex rescaling factor `κ`. -/
@[expose] def scale : ℝ := 14862 / 10000

/-- Coefficient of the vertex potential before rescaling. -/
@[expose] def gam : ℝ := 712725187 / 100000000000

/-- Bilinear coefficient before rescaling. -/
@[expose] def eta : ℝ := 61284508619 / 1000000000000

/-- Linear coefficient of `X`. -/
@[expose] def lam : ℝ := 2088649287 / 500000000000

/-- Edge in the rational witness. -/
@[expose] def z : ℝ := 926748363 / 2500000000

/-- Clique ratio at which to test forcing. -/
@[expose] def target : ℝ := 66195 / 100000

end VertexFiber

open VertexFiber

/-- Scale, determinant and coefficient sign checks for the outer witness. -/
theorem vertexFiber_outer_valid :
    0 < scale ∧ m1 ^ 2 < m0 * m2 ∧ 0 ≤ gam ∧ 0 ≤ eta ∧ 0 ≤ lam := by
  norm_num [scale, m0, m1, m2, gam, eta, lam]

/-- The larger edge printed in Section 11 still leaves a margin above `0.00001`. -/
theorem vertexFiber_printed_margin_gt :
    (3 / 4 + 2 * eta / scale) * target ^ 2 + (lam + gam / scale) * target -
      370699345201 / 1000000000000 > 1 / 100000 := by
  norm_num [scale, gam, eta, lam, target]

/-- Forcing at the exact JSON edge. -/
theorem vertexFiber_forcing_margin_pos :
    (3 / 4 + 2 * eta / scale) * target ^ 2 + (lam + gam / scale) * target - z > 0 := by
  unfold z
  linarith only [vertexFiber_printed_margin_gt]

private lemma fiber_sq_lower {s : ℝ} (hs : s = -1 ∨ s = 1) :
    (78 / 10000 : ℝ) ≤ ((s * √(m0 * m2) + m1) / scale) ^ 2 := by
  have h : (16227 / 100000 : ℝ) ≤ √(m0 * m2) := by
    apply Real.le_sqrt_of_sq_le
    norm_num [m0, m2]
  have h' : (8839 / 100000 : ℝ) ≤ |(s * √(m0 * m2) + m1) / scale| := by
    rw [le_abs]
    unfold m1 scale
    rcases hs with rfl | rfl
    · right
      linarith only [h]
    · left
      linarith only [h]
  rw [← sq_abs]
  exact le_trans (by norm_num : (78 / 10000 : ℝ) ≤ (8839 / 100000) ^ 2)
    (pow_le_pow_left₀ (by norm_num) h' 2)

/-- Above this cutoff the first factor alone exceeds `m₄ r`, and the second is at least one. -/
private lemma fiber_poly_lower {v m₄ r : ℝ} (hv : v < 2240491 / 1000000)
    (hm : m₄ < 5721473 / 1000000) (hr : 78 / 10000 ≤ r) :
    let a := 1 + scale ^ 2 * r
    0 < r ∧ 4 * r < a ^ 2 ∧ 0 < (scale ^ 2 * a ^ 2 - v) * (a ^ 2 - 4 * r) - m₄ * r := by
  intro a
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr
  have hr2 := pow_le_pow_left₀ (by norm_num) hr 2
  have hden : 1 ≤ a ^ 2 - 4 * r := by
    dsimp only [a, scale]
    linarith only [hr, hr2]
  have hfirst : 5721473 / 1000000 * r < scale ^ 2 * a ^ 2 - v := by
    dsimp only [a, scale]
    linarith only [hr, hr2, hv]
  refine ⟨hr0, by linarith only [hden], sub_pos.mpr ?_⟩
  exact ((mul_lt_mul_of_pos_right hm hr0).trans hfirst).trans_le
    (le_mul_of_one_le_right (le_trans (by positivity) hfirst.le) hden)

/-- Strict polynomial tests at both eigenvalues of `M^{1/2} J M^{1/2} / κ`. -/
theorem vertexFiber_fock_poly_pos {s : ℝ} (hs : s = -1 ∨ s = 1) :
    let t := (s * √(m0 * m2) + m1) / scale
    let r := t ^ 2
    let a := 1 + scale ^ 2 * r
    let v := 1 + 9 * √3 / (4 * π)
    let m₄ := (6 * √3 / π) * (∫ x in (0 : ℝ)..1, fourthIntegrand x)
    0 < r ∧ 4 * r < a ^ 2 ∧ 0 < (scale ^ 2 * a ^ 2 - v) * (a ^ 2 - 4 * r) - m₄ * r :=
  fiber_poly_lower outer_root_variance_lt outer_root_fourth_moment_lt (fiber_sq_lower hs)

/-! ## From a polynomial majorant to the symmetric resolvent -/

/-- Cauchy transform of the scaled outer-root law, pairing the two signs. -/
@[expose] def outerRootCauchy (a t : ℝ) : ℝ :=
  (6 * √3 / π) * ∫ x in (0 : ℝ)..1,
    rootWeight x * (1 / (a - t * rootRight x) + 1 / (a + t * rootRight x))

private lemma right_sq_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    rootRight x ^ 2 ∈ Set.Icc (0 : ℝ) 4 := by
  obtain ⟨h₁, h₂⟩ := rootRight_mem hx
  exact ⟨sq_nonneg _, by nlinarith only [h₁, h₂]⟩

private lemma resolvent_den_pos {a t y : ℝ} (hd : 4 * t ^ 2 < a ^ 2)
    (hy : y ≤ 4) : 0 < a ^ 2 - t ^ 2 * y := by
  linarith only [hd, mul_le_mul_of_nonneg_left hy (sq_nonneg t)]

private lemma signed_den_pos {a t u : ℝ} (ha : 0 < a) (hd : 4 * t ^ 2 < a ^ 2)
    (hu : u ^ 2 ≤ 4) : 0 < a - t * u ∧ 0 < a + t * u := by
  have h : (t * u) ^ 2 < a ^ 2 := by
    rw [mul_pow]
    exact sub_pos.mp (resolvent_den_pos hd hu)
  rw [sq_lt_sq, abs_of_pos ha, abs_lt] at h
  constructor <;> linarith only [h.1, h.2]

/-- Pair the two resolvents and integrate a quadratic majorant in the squared root. -/
theorem outerRootCauchy_le {a t A B C : ℝ} (ha : 0 < a) (hd : 4 * t ^ 2 < a ^ 2)
    (h : ∀ y ∈ Set.Icc (0 : ℝ) 4, a / (a ^ 2 - t ^ 2 * y) ≤ A + B * y + C * y ^ 2) :
    outerRootCauchy a t ≤ A + B * (1 + 9 * √3 / (4 * π)) +
      C * ((6 * √3 / π) * (∫ x in (0 : ℝ)..1, fourthIntegrand x)) := by
  have hs := fun x (hx : x ∈ Set.Icc (0 : ℝ) 1) =>
    signed_den_pos ha hd (right_sq_mem hx).2
  have ht : ContinuousOn (fun x => t * rootRight x) (Set.Icc 0 1) :=
    continuousOn_const.mul right_cont.continuousOn
  have hf : ContinuousOn (fun x => rootWeight x *
      (1 / (a - t * rootRight x) + 1 / (a + t * rootRight x))) (Set.Icc 0 1) :=
    weight_cont.mul ((continuousOn_const.div (continuousOn_const.sub ht)
      (fun x hx => (hs x hx).1.ne')).add (continuousOn_const.div (continuousOn_const.add ht)
        (fun x hx => (hs x hx).2.ne')))
  have h₀ : IntervalIntegrable (fun x => 2 * rootWeight x) volume (0 : ℝ) 1 :=
    (weight_cont.intervalIntegrable_of_Icc zero_le_one).const_mul 2
  have h₂ := second_cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have h₄ := fourth_cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hab := (h₀.const_mul A).add (h₂.const_mul B)
  have hc := h₄.const_mul C
  unfold outerRootCauchy
  refine le_trans (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on zero_le_one
    (hf.intervalIntegrable_of_Icc zero_le_one) (hab.add hc) ?_) (by positivity)) ?_
  · intro x hx
    have hy := right_sq_mem hx
    have hden := resolvent_den_pos hd hy.2
    obtain ⟨h₁, h₂⟩ := hs x hx
    have heq : 1 / (a - t * rootRight x) + 1 / (a + t * rootRight x) =
        2 * (a / (a ^ 2 - t ^ 2 * rootRight x ^ 2)) := by
      field_simp
      ring
    rw [heq, fourthIntegrand]
    have hw := weight_nonneg hx
    linear_combination (2 * rootWeight x) * h _ hy
  · rw [intervalIntegral.integral_add hab hc,
      intervalIntegral.integral_add (h₀.const_mul A) (h₂.const_mul B),
      intervalIntegral.integral_const_mul A, intervalIntegral.integral_const_mul B,
      intervalIntegral.integral_const_mul C, ← outer_root_variance_eq]
    exact le_of_eq (by linear_combination A * outer_root_mass)

/-- The two-point resolvent has a geometric remainder bounded using `y ≤ 4`. -/
theorem fock_two_point_le {a t y : ℝ} (ha : 0 < a) (hd : 4 * t ^ 2 < a ^ 2)
    (hy : y ≤ 4) :
    a / (a ^ 2 - t ^ 2 * y) ≤
      1 / a + t ^ 2 / a ^ 3 * y + t ^ 4 / (a ^ 3 * (a ^ 2 - 4 * t ^ 2)) * y ^ 2 := by
  have hd₁ := resolvent_den_pos hd hy
  have hd₂ := resolvent_den_pos hd (le_refl 4)
  rw [mul_comm (4 : ℝ)]
  field_simp
  linear_combination t ^ 6 * y ^ 2 * hy

/-- Abstract scalar Fock test for a symmetric variable of radius at most two.
Here `v` and `m₄` are its second and fourth moments. -/
theorem fock_fiber_resolvent_le_one {κ t v m₄ : ℝ}
    (hd : 4 * t ^ 2 < (1 + κ ^ 2 * t ^ 2) ^ 2)
    (hp : 0 < (κ ^ 2 * (1 + κ ^ 2 * t ^ 2) ^ 2 - v) *
      ((1 + κ ^ 2 * t ^ 2) ^ 2 - 4 * t ^ 2) - m₄ * t ^ 2) :
    let a := 1 + κ ^ 2 * t ^ 2
    2 * |t| < a ∧
      1 / a + t ^ 2 / a ^ 3 * v + t ^ 4 / (a ^ 3 * (a ^ 2 - 4 * t ^ 2)) * m₄ ≤ 1 := by
  intro a
  have ha : 0 < a := by unfold a; positivity
  have ht : 2 * |t| < a := by
    rw [← sq_lt_sq₀ (by positivity) ha.le, mul_pow, sq_abs]
    norm_num
    exact hd
  refine ⟨ht, ?_⟩
  have h := refined_resolvent_le_one ht (sub_pos.mp hp).le
  change 0 < a ^ 2 - 4 * t ^ 2 ∧
    1 / a * (1 + v * t ^ 2 / a ^ 2 + m₄ * t ^ 4 / (a ^ 2 * (a ^ 2 - 4 * t ^ 2))) ≤ 1 at h
  refine le_trans (le_of_eq ?_) h.2
  have hden := h.1
  field_simp

/-- Both signed fibers pass the scalar test in the two-projections argument. -/
theorem vertexFiber_resolvent_le_one {s : ℝ} (hs : s = -1 ∨ s = 1) :
    let t := (s * √(m0 * m2) + m1) / scale
    let a := 1 + scale ^ 2 * t ^ 2
    2 * |t| < a ∧ outerRootCauchy a t ≤ 1 := by
  intro t a
  obtain ⟨_, hd, hp⟩ := vertexFiber_fock_poly_pos hs
  obtain ⟨ht, h⟩ := fock_fiber_resolvent_le_one hd hp
  have ha : 0 < a := by unfold a; positivity
  exact ⟨ht, (outerRootCauchy_le ha hd (fun _ hy => fock_two_point_le ha hd hy.2)).trans h⟩

/-! ## The lifted scalar edge -/

/-- Quadratic interpolation in the squared root, with a double node at two and a
simple node at four. After clearing denominators the error is `a t⁶ (y - 2)² (4 - y)`. -/
private lemma scalar_majorant {a t y : ℝ} (ha : 0 < a) (hd : 4 * t ^ 2 < a ^ 2)
    (hy : y ≤ 4) :
    let d := (a ^ 2 - 4 * t ^ 2) * (a ^ 2 - 2 * t ^ 2) ^ 2
    a / (a ^ 2 - t ^ 2 * y) ≤
      a * (a ^ 4 - 8 * a ^ 2 * t ^ 2 + 20 * t ^ 4) / d +
      a * t ^ 2 * (a ^ 2 - 8 * t ^ 2) / d * y + a * t ^ 4 / d * y ^ 2 := by
  intro d
  have h₂ : 0 < a ^ 2 - 2 * t ^ 2 := by linarith only [hd, sq_nonneg t]
  have hd' : 0 < d := mul_pos (sub_pos.mpr hd) (sq_pos_of_pos h₂)
  have hy' := resolvent_den_pos hd hy
  field_simp
  dsimp only [d]
  linear_combination t ^ 6 * (y - 2) ^ 2 * hy

/-- The exact moment bounds suffice for the scalar Cauchy certificate. -/
theorem scalar_vertex_cauchy_lt :
    outerRootCauchy (233623 / 1000000) (362 / 10000) < 45259262837 / 10000000000 := by
  let a : ℝ := 233623 / 1000000
  let t : ℝ := 362 / 10000
  let d := (a ^ 2 - 4 * t ^ 2) * (a ^ 2 - 2 * t ^ 2) ^ 2
  let A := a * (a ^ 4 - 8 * a ^ 2 * t ^ 2 + 20 * t ^ 4) / d
  let B := a * t ^ 2 * (a ^ 2 - 8 * t ^ 2) / d
  let C := a * t ^ 4 / d
  have ha : 0 < a := by norm_num [a]
  have hd : 4 * t ^ 2 < a ^ 2 := by norm_num [a, t]
  have hb : 0 < B := by norm_num [B, a, t, d]
  have hc : 0 < C := by norm_num [C, a, t, d]
  refine lt_of_le_of_lt (outerRootCauchy_le (A := A) (B := B) (C := C) ha hd
    (fun _ hy => scalar_majorant ha hd hy.2)) ?_
  refine lt_trans (add_lt_add (add_lt_add_right
    (mul_lt_mul_of_pos_left outer_root_variance_lt hb) A)
    (mul_lt_mul_of_pos_left outer_root_fourth_moment_lt hc)) ?_
  norm_num [A, B, C, d, a, t]

/-- The lifted scalar edge leaves a forcing margin of more than `0.00000649`. -/
theorem scalar_vertex_forcing_margin_pos :
    let c : ℝ := 66896 / 100000
    let edge : ℝ := 35211 / 100000 + 233623 / 1000000 - 1 / (45259262837 / 10000000000)
    3 / 4 * c ^ 2 + (7389505918 / 1000000000000 + 362 / 10000) * c - edge >
      649 / 100000000 := by
  norm_num

end

end Paley.Tree

end
