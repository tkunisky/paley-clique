/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.CubicContrast
public import Paley.Higher.ThreeIntervalAssembly
public import Paley.Tree.ExteriorMeanFourthMoment
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite exterior projections in Appendix E

The row estimate uses column orthogonality and an entrywise bound on the normalized matrix.
The conditional projections use pairwise differences, so no sign probability is inverted.
The finite exterior mean retains the clique correction and the centered quartet remainder.
Its limit gives the sharper mean with the actual distinct-quartet second moment.
The last theorem on the three Gram matrices passes their inequalities to the interval replay
under the indicated identifications of the limiting entries.
-/

public section

set_option linter.mathlibStandardSet true

namespace Paley.Higher

open Finset Paley.Spectral Paley.Tree
open scoped Matrix BigOperators

noncomputable section

section RowEstimate

variable {α : Type*} [Fintype α] {p : ℝ}

/-- The entries of the conjugated diagonal matrix. -/
@[expose] def holderQ (U : Matrix α α ℝ) (g : α → ℝ) (u v : α) : ℝ :=
  ∑ z, U u z * g z * U v z

/-- Restrict the two input rows to the set A. -/
@[expose] def holderRow (A : Finset α) (W : α → ℝ) (h : α → α → ℝ)
    (U : Matrix α α ℝ) (z : α) : ℝ :=
  ∑ u ∈ A, ∑ v ∈ A, W u * W v * h u v ^ 2 * U u z * U v z

variable [DecidableEq α] {U : Matrix α α ℝ}

/-- Parseval for a single row of Q. -/
theorem holderQ_row_sq (hU : Uᵀ * U = 1) (g : α → ℝ) (u : α) :
    ∑ v, holderQ U g u v ^ 2 = ∑ z, U u z ^ 2 * g z ^ 2 := by
  let x := fun z => U u z * g z
  have hx : holderQ U g u = U *ᵥ x := by
    funext v
    exact dotProduct_comm x (U v)
  rw [hx]
  change ∑ v, (U *ᵥ x) v ^ 2 = _
  simp only [← mul_pow]
  simp only [sq]
  change (U *ᵥ x) ⬝ᵥ (U *ᵥ x) = x ⬝ᵥ x
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hU,
    Matrix.one_mulVec]

private lemma holderQ_row_le (hp : 0 < p) (hU : Uᵀ * U = 1)
    (he : ∀ u z, |U u z| ≤ 1 / Real.sqrt p) (g : α → ℝ) (u : α) :
    ∑ v, holderQ U g u v ^ 2 ≤ 1 / p * ∑ z, g z ^ 2 := by
  rw [holderQ_row_sq hU, mul_sum]
  refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  simpa only [sq_abs, div_pow, Real.sq_sqrt hp.le, one_pow] using
    pow_le_pow_left₀ (abs_nonneg _) (he u z) 2

/-- The unit-vector row bound in the proof of the Hölder estimate. -/
theorem holderQ_row_unit (hp : 0 < p) (hU : Uᵀ * U = 1)
    (he : ∀ u z, |U u z| ≤ 1 / Real.sqrt p) {g : α → ℝ} (hg : ∑ z, g z ^ 2 = 1)
    (u : α) : ∑ v, holderQ U g u v ^ 2 ≤ 1 / p := by
  simpa only [hg, mul_one] using holderQ_row_le hp hU he g u

omit [DecidableEq α] in
private lemma weighted_rows (A : Finset α) (W : α → ℝ) (Q : α → α → ℝ)
    (hs : ∀ u v, Q u v = Q v u) {b : ℝ} (hb : ∀ u, ∑ v, Q u v ^ 2 ≤ b) :
    ∑ u ∈ A, ∑ v ∈ A, (W u * W v * Q u v) ^ 2 ≤ b * ∑ u ∈ A, W u ^ 4 := by
  have h : ∑ u ∈ A, ∑ v ∈ A, W u ^ 4 * Q u v ^ 2 ≤ b * ∑ u ∈ A, W u ^ 4 := by
    rw [mul_sum]
    refine sum_le_sum fun u _ => ?_
    rw [← mul_sum, mul_comm b]
    exact mul_le_mul_of_nonneg_left
      ((sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans (hb u)) (by positivity)
  have ht : ∑ u ∈ A, ∑ v ∈ A, W v ^ 4 * Q u v ^ 2 ≤ b * ∑ u ∈ A, W u ^ 4 := by
    rw [sum_comm]
    simpa only [hs] using h
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
  rw [two_mul (b * _), mul_sum]
  refine le_trans ?_ (add_le_add h ht)
  rw [← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  nlinarith only [mul_nonneg (sq_nonneg (W u ^ 2 - W v ^ 2)) (sq_nonneg (Q u v))]

private lemma holder_pairing_aux (A : Finset α) (W : α → ℝ) (h : α → α → ℝ)
    (hp : 0 < p) (hU : Uᵀ * U = 1) (he : ∀ u z, |U u z| ≤ 1 / Real.sqrt p)
    (g : α → ℝ) :
    (∑ u ∈ A, ∑ v ∈ A, W u * W v * h u v ^ 2 * holderQ U g u v) ^ 2 ≤
      1 / p * (∑ u ∈ A, ∑ v ∈ A, h u v ^ 4) * (∑ u ∈ A, W u ^ 4) * ∑ z, g z ^ 2 := by
  have hs (u v) : holderQ U g u v = holderQ U g v u :=
    sum_congr rfl fun z _ => by ring
  have hw := weighted_rows A W _ hs (holderQ_row_le hp hU he g)
  have hcs := sum_mul_sq_le_sq_mul_sq (A ×ˢ A)
    (fun t => h t.1 t.2 ^ 2) (fun t => W t.1 * W t.2 * holderQ U g t.1 t.2)
  simp only [sum_product, ← pow_mul, show 2 * 2 = 4 by rfl] at hcs
  calc
    _ = (∑ u ∈ A, ∑ v ∈ A, h u v ^ 2 * (W u * W v * holderQ U g u v)) ^ 2 := by
      congr 1
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
    _ ≤ _ := hcs.trans ((mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq (by ring))

/-- Cauchy–Schwarz against any unit test vector. -/
theorem holder_pairing_bound (A : Finset α) (W : α → ℝ) (h : α → α → ℝ)
    (hp : 0 < p) (hU : Uᵀ * U = 1) (he : ∀ u z, |U u z| ≤ 1 / Real.sqrt p)
    {g : α → ℝ} (hg : ∑ z, g z ^ 2 = 1) :
    (∑ u ∈ A, ∑ v ∈ A, W u * W v * h u v ^ 2 * holderQ U g u v) ^ 2 ≤
      1 / p * (∑ u ∈ A, ∑ v ∈ A, h u v ^ 4) * ∑ u ∈ A, W u ^ 4 := by
  simpa only [hg, mul_one] using holder_pairing_aux A W h hp hU he g

omit [DecidableEq α] in
theorem holderRow_pairing (A : Finset α) (W : α → ℝ) (h : α → α → ℝ)
    (U : Matrix α α ℝ) (g : α → ℝ) :
    ∑ z, g z * holderRow A W h U z =
      ∑ u ∈ A, ∑ v ∈ A, W u * W v * h u v ^ 2 * holderQ U g u v := by
  simp only [holderRow, holderQ, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun z _ => by ring

/-- Equation (B.1) (`eq:appB3`). Test against the row itself to avoid normalizing a zero vector. -/
theorem holder_row_estimate (A : Finset α) (W : α → ℝ) (h : α → α → ℝ)
    (hp : 0 < p) (hU : Uᵀ * U = 1) (he : ∀ u z, |U u z| ≤ 1 / Real.sqrt p) :
    ∑ z, holderRow A W h U z ^ 2 ≤
      1 / p * (∑ u ∈ A, ∑ v ∈ A, h u v ^ 4) * ∑ u ∈ A, W u ^ 4 := by
  have hb := holder_pairing_aux A W h hp hU he (holderRow A W h U)
  rw [← holderRow_pairing] at hb
  simp only [← sq] at hb
  by_cases hg : 0 < ∑ z, holderRow A W h U z ^ 2
  · rw [sq (∑ z, _)] at hb
    exact le_of_mul_le_mul_right hb hg
  exact (not_lt.mp hg).trans (by positivity)

end RowEstimate

section Conditional

variable {ι : Type*} [Fintype ι]

private lemma pair_variance (w x : ι → ℝ) :
    (𝔼 i, 𝔼 j, w i * (w j * (x i - x j) ^ 2)) =
      2 * ((𝔼 i, w i) * (𝔼 i, w i * x i ^ 2) - (𝔼 i, w i * x i) ^ 2) := by
  have h (i j : ι) : w i * (w j * (x i - x j) ^ 2) =
      w i * x i ^ 2 * w j + w i * (w j * x j ^ 2) -
        2 * (w i * x i) * (w j * x j) := by ring
  simp only [h, expect_sub_distrib, expect_add_distrib, ← mul_expect, ← expect_mul]
  ring

private lemma weighted_mean_sq (w x : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (𝔼 i, w i * x i) ^ 2 ≤ (𝔼 i, w i) * (𝔼 i, w i * x i ^ 2) := by
  have h : 0 ≤ 𝔼 i, 𝔼 j, w i * (w j * (x i - x j) ^ 2) :=
    expect_nonneg fun i _ => expect_nonneg fun j _ =>
      mul_nonneg (hw i) (mul_nonneg (hw j) (sq_nonneg _))
  rw [pair_variance] at h
  linarith only [h]

/-- The unnormalized mean in the first variable for a weight w. -/
@[expose] def rectMean (w : ι → ℝ) (R : ι → ι → ℝ) (j : ι) : ℝ :=
  𝔼 i, w i * R i j

-- Apply weighted Cauchy–Schwarz to the difference of two columns.
-- Expanding both pair variances recovers the projection onto both one-variable spaces.
private lemma rectangle_projection (w t : ι → ℝ) (R : ι → ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 ≤ t i) (hs : ∀ i j, R i j = R j i) :
    (𝔼 i, w i) * (𝔼 i, t i) * (𝔼 i, 𝔼 j, w i * (t j * R i j ^ 2)) ≥
      (𝔼 i, t i) * (𝔼 j, t j * rectMean w R j ^ 2) +
      (𝔼 i, w i) * (𝔼 j, w j * rectMean t R j ^ 2) -
      (𝔼 j, t j * rectMean w R j) ^ 2 := by
  have hjk (j k : ι) : (rectMean w R j - rectMean w R k) ^ 2 ≤
      (𝔼 i, w i) * (𝔼 i, w i * (R i j - R i k) ^ 2) := by
    simp only [rectMean, ← expect_sub_distrib, ← mul_sub]
    exact weighted_mean_sq w _ hw
  have h : (𝔼 j, 𝔼 k, t j * (t k * (rectMean w R j - rectMean w R k) ^ 2)) ≤
      (𝔼 i, w i) * (𝔼 i, w i * (𝔼 j, 𝔼 k, t j * (t k * (R i j - R i k) ^ 2))) := by
    simp only [mul_expect]
    conv_rhs =>
      rw [expect_comm]
      enter [2, j]
      rw [expect_comm]
    refine expect_le_expect fun j _ => expect_le_expect fun k _ => ?_
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hjk j k) (ht k)) (ht j)
    refine h.trans_eq ?_
    simp only [mul_expect]
    exact expect_congr rfl fun i _ => by ring
  have hy (i : ι) : (𝔼 j, t j * R i j) = rectMean t R i :=
    expect_congr rfl fun j _ => by rw [hs i j]
  have hd (a b c d : ℝ) : a * (2 * (b * c - d)) = 2 * b * (a * c) - 2 * (a * d) :=
    by ring
  simp only [pair_variance, hy] at h
  simp only [hd, expect_sub_distrib, ← mul_expect] at h
  simp only [← mul_expect]
  linarith only [h]

/-- Unweighted column mean. -/
@[expose] def condProjU (R : ι → ι → ℝ) (j : ι) : ℝ := 𝔼 i, R i j

/-- Column mean after multiplying by both signs. -/
@[expose] def condProjV (s : ι → ℝ) (R : ι → ι → ℝ) (j : ι) : ℝ :=
  𝔼 i, s i * s j * R i j

/-- Common signed mean of the two column means. -/
@[expose] def condProjG (s : ι → ℝ) (R : ι → ι → ℝ) : ℝ := 𝔼 j, s j * condProjU R j

variable {s : ι → ℝ} {R : ι → ι → ℝ}

theorem condproj_signed_mean (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hR : ∀ i j, R i j = R j i) :
    condProjG s R = 𝔼 j, s j * condProjV s R j := by
  simp only [condProjG, condProjU, condProjV, mul_expect]
  rw [expect_comm]
  refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => ?_
  rw [hR i j]
  rcases hs i with h | h <;> rw [h] <;> ring

private def signWeight (s : ι → ℝ) (σ : ℝ) (i : ι) := 1 + σ * s i

private lemma weight_rect_total (s : ι → ℝ) (R : ι → ι → ℝ) (hR : ∀ i j, R i j = R j i)
    (σ τ : ℝ) :
    (𝔼 j, signWeight s τ j * rectMean (signWeight s σ) R j) =
      (𝔼 j, condProjU R j) + σ * τ * (𝔼 j, condProjV s R j) + (σ + τ) * condProjG s R := by
  have h : (𝔼 j, 𝔼 i, s i * R i j) = condProjG s R := by
    rw [expect_comm]
    simp only [condProjG, condProjU, mul_expect]
    exact expect_congr rfl fun i _ => expect_congr rfl fun j _ => by rw [hR i j]
  rw [add_mul, show σ * condProjG s R = σ * (𝔼 j, 𝔼 i, s i * R i j) by rw [h]]
  simp only [rectMean, signWeight, condProjU, condProjV, condProjG, mul_expect,
    ← expect_add_distrib]
  refine expect_congr rfl fun j _ => expect_congr rfl fun i _ => ?_
  ring

/-- Second moment on a sign rectangle, with its original probability mass. -/
@[expose] def signRect (s : ι → ℝ) (R : ι → ι → ℝ) (σ τ : ℝ) : ℝ :=
  𝔼 i, 𝔼 j, if s i = σ ∧ s j = τ then R i j ^ 2 else 0

/-- Second moment on the two opposite-sign rectangles. -/
@[expose] def signOpp (s : ι → ℝ) (R : ι → ι → ℝ) : ℝ :=
  𝔼 i, 𝔼 j, if s i ≠ s j then R i j ^ 2 else 0

omit [Fintype ι] in
private lemma sign_weight_eq (hs : ∀ i, s i = 1 ∨ s i = -1) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (i : ι) :
    signWeight s σ i = if s i = σ then 2 else 0 := by
  rcases hσ with rfl | rfl <;> rcases hs i with h | h <;> norm_num [signWeight, h]

private lemma sign_rect_column (hs : ∀ i, s i = 1 ∨ s i = -1) (R : ι → ι → ℝ)
    (σ : ℝ) {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) :
    (𝔼 j, signWeight s τ j * rectMean (signWeight s σ) R j ^ 2) =
      2 * 𝔼 j, if s j = τ then (condProjU R j + σ * τ * condProjV s R j) ^ 2 else 0 := by
  rw [mul_expect]
  refine expect_congr rfl fun j _ => ?_
  rw [sign_weight_eq hs hτ]
  split_ifs with hj
  · congr 2
    simp only [rectMean, signWeight, condProjU, condProjV, mul_expect, ← expect_add_distrib]
    refine expect_congr rfl fun i _ => ?_
    rcases hτ with rfl | rfl <;> rw [hj] <;> ring
  · rw [zero_mul, mul_zero]

variable [Nonempty ι]

private lemma sign_rect_projection (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hR : ∀ i j, R i j = R j i) {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hτ : τ = 1 ∨ τ = -1) :
    (1 + σ * (𝔼 i, s i)) * (1 + τ * (𝔼 i, s i)) * (4 * signRect s R σ τ) ≥
      (1 + τ * (𝔼 i, s i)) *
        (2 * 𝔼 j, if s j = τ then (condProjU R j + σ * τ * condProjV s R j) ^ 2 else 0) +
      (1 + σ * (𝔼 i, s i)) *
        (2 * 𝔼 j, if s j = σ then (condProjU R j + τ * σ * condProjV s R j) ^ 2 else 0) -
      ((𝔼 j, condProjU R j) + σ * τ * (𝔼 j, condProjV s R j) + (σ + τ) * condProjG s R) ^ 2 := by
  have hw {a : ℝ} (ha : a = 1 ∨ a = -1) (i : ι) : 0 ≤ signWeight s a i := by
    rw [sign_weight_eq hs ha]
    split <;> norm_num
  have hm (a : ℝ) : (𝔼 i, signWeight s a i) = 1 + a * (𝔼 i, s i) := by
    rw [show signWeight s a = fun i => 1 + a * s i by rfl, expect_add_distrib,
      Fintype.expect_const, mul_expect]
  have he : (𝔼 i, 𝔼 j, signWeight s σ i * (signWeight s τ j * R i j ^ 2)) =
      4 * signRect s R σ τ := by
    simp only [signRect, mul_expect]
    refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => ?_
    rw [sign_weight_eq hs hσ, sign_weight_eq hs hτ]
    by_cases hi : s i = σ <;> by_cases hj : s j = τ <;> simp [hi, hj]
    ring
  have h := rectangle_projection _ _ R (hw hσ) (hw hτ) hR
  rwa [hm, hm, he, sign_rect_column hs R σ hτ, sign_rect_column hs R τ hσ,
    weight_rect_total s R hR] at h

/-- The positive square, including the case of no positive draws. -/
theorem condproj_pos (hs : ∀ i, s i = 1 ∨ s i = -1) (hR : ∀ i j, R i j = R j i) :
    (1 + (𝔼 i, s i)) ^ 2 * signRect s R 1 1 ≥
      (1 + (𝔼 i, s i)) * (𝔼 j, if s j = 1 then (condProjU R j + condProjV s R j) ^ 2 else 0) -
      ((𝔼 j, condProjU R j) + (𝔼 j, condProjV s R j) + 2 * condProjG s R) ^ 2 / 4 := by
  have h := sign_rect_projection hs hR (Or.inl rfl) (Or.inl rfl)
  simp only [one_mul] at h
  linarith only [h]

/-- The negative square, including the case of no negative draws. -/
theorem condproj_neg (hs : ∀ i, s i = 1 ∨ s i = -1) (hR : ∀ i j, R i j = R j i) :
    (1 - (𝔼 i, s i)) ^ 2 * signRect s R (-1) (-1) ≥
      (1 - (𝔼 i, s i)) * (𝔼 j, if s j = -1 then (condProjU R j + condProjV s R j) ^ 2 else 0) -
      ((𝔼 j, condProjU R j) + (𝔼 j, condProjV s R j) - 2 * condProjG s R) ^ 2 / 4 := by
  have h := sign_rect_projection hs hR (Or.inr rfl) (Or.inr rfl)
  simp only [neg_mul_neg, one_mul] at h
  linarith only [h]

/-- Both orders of the opposite-sign projection, including constant signs. -/
theorem condproj_opp (hs : ∀ i, s i = 1 ∨ s i = -1) (hR : ∀ i j, R i j = R j i) :
    (1 - (𝔼 i, s i) ^ 2) * signOpp s R ≥
      (𝔼 j, (1 + s j * (𝔼 i, s i)) * (condProjU R j - condProjV s R j) ^ 2) -
      ((𝔼 j, condProjU R j) - (𝔼 j, condProjV s R j)) ^ 2 / 2 := by
  have ho : signOpp s R = signRect s R 1 (-1) + signRect s R (-1) 1 := by
    simp only [signOpp, signRect, ← expect_add_distrib]
    refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => ?_
    rcases hs i with hi | hi <;> rcases hs j with hj | hj <;> norm_num [hi, hj]
  have he (x : ι → ℝ) (f : ℝ) : (𝔼 j, (1 + s j * f) * x j) =
      (1 + f) * (𝔼 j, if s j = 1 then x j else 0) +
      (1 - f) * (𝔼 j, if s j = -1 then x j else 0) := by
    rw [mul_expect, mul_expect, ← expect_add_distrib]
    refine expect_congr rfl fun j _ => ?_
    rcases hs j with hj | hj <;> norm_num [hj, sub_eq_add_neg]
  rw [ho, he (fun j => (condProjU R j - condProjV s R j) ^ 2)]
  have h := sign_rect_projection hs hR (Or.inl rfl) (Or.inr rfl)
  have h' := sign_rect_projection hs hR (Or.inr rfl) (Or.inl rfl)
  simp only [one_mul, mul_one, neg_one_mul, ← sub_eq_add_neg] at h h'
  linarith only [h, h']

end Conditional

section Moments

variable {α ι : Type*} [Fintype ι] (E : Finset α) (f W a v : α → ℝ)

/-- The fourth coordinate F uses the same bias as the weight in D. -/
@[expose] def exteriorGramRow (z : α) : Fin 4 → ℝ :=
  ![W z, a z, v z, f z ^ 2 * W z]

/-- Unweighted exterior Gram matrix. -/
@[expose] def gramCStar : Matrix (Fin 4) (Fin 4) ℝ :=
  ∑ z ∈ E, Matrix.vecMulVec (exteriorGramRow f W a v z) (exteriorGramRow f W a v z)

/-- Exterior Gram matrix weighted by the squared bias. -/
@[expose] def gramDStar : Matrix (Fin 4) (Fin 4) ℝ :=
  ∑ z ∈ E, f z ^ 2 • Matrix.vecMulVec (exteriorGramRow f W a v z) (exteriorGramRow f W a v z)

private lemma outer_psd (x : α → ℝ) : (Matrix.vecMulVec x x).PosSemidef := by
  simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star x

theorem gramCStar_posSemidef : (gramCStar E f W a v).PosSemidef :=
  Matrix.posSemidef_sum E fun _ _ => outer_psd _

theorem gramDStar_posSemidef : (gramDStar E f W a v).PosSemidef :=
  Matrix.posSemidef_sum E fun _ _ => (outer_psd _).smul (sq_nonneg _)

theorem gramCStar_sub_gramDStar_posSemidef (hf : ∀ z ∈ E, f z ^ 2 ≤ 1) :
    (gramCStar E f W a v - gramDStar E f W a v).PosSemidef := by
  rw [gramCStar, gramDStar, ← sum_sub_distrib]
  refine Matrix.posSemidef_sum E fun z hz => ?_
  simpa only [sub_smul, one_smul] using
    (outer_psd (exteriorGramRow f W a v z)).smul (sub_nonneg.mpr (hf z hz))

/-- The last diagonals are the sixth and eighth bias moments. -/
theorem gramStar_last_le (hf : ∀ z ∈ E, f z ^ 2 ≤ 1) :
    gramDStar E f W a v 3 3 ≤ gramCStar E f W a v 3 3 :=
  sub_nonneg.mp (gramCStar_sub_gramDStar_posSemidef E f W a v hf).diag_nonneg

/-- The weighted Jensen inequality for the (1,1) entry of Y₁. -/
theorem weighted_jensen [Nonempty ι] (u : α → ι → ℝ) :
    ∑ z ∈ E, f z ^ 2 * (𝔼 j, u z j) ^ 2 ≤
      ∑ z ∈ E, f z ^ 2 * (𝔼 j, u z j ^ 2) := by
  refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  simpa only [one_mul, Fintype.expect_const] using
    weighted_mean_sq (fun _ => 1) (u z) (fun _ => zero_le_one)

/-- Both localizing inequalities, for arbitrary evaluations of the vector polynomial. -/
theorem signed_polynomial_moments (s : α → ι → ℝ) (q l : α → ι → Fin 6 → ℝ)
    (hs : ∀ z ∈ E, ∀ j, |s z j * f z| ≤ 1) :
    (0 ≤ ∑ z ∈ E, 𝔼 j, (1 + s z j * f z) * (q z j ⬝ᵥ l z j) ^ 2) ∧
    (0 ≤ ∑ z ∈ E, 𝔼 j, (1 - s z j * f z) * (q z j ⬝ᵥ l z j) ^ 2) := by
  constructor
  · exact sum_nonneg fun z hz => expect_nonneg fun j _ =>
      mul_nonneg (by linarith only [(abs_le.mp (hs z hz j)).1]) (sq_nonneg _)
  · exact sum_nonneg fun z hz => expect_nonneg fun j _ =>
      mul_nonneg (sub_nonneg.mpr (abs_le.mp (hs z hz j)).2) (sq_nonneg _)

end Moments

section TwoMatrices

open Matrix

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]

/-- The missing quadratic form dominates the rank-one correction.
The proof also covers zero residual norm, when the correction vanishes. -/
theorem exterior_spectral_bound {P : Matrix α α ℝ} {W : α → ℝ} {c : ℝ}
    (hp : (1 - P).PosSemidef) (he : P *ᵥ W = (1 - c ^ 2) • W)
    (hn : W ⬝ᵥ W = 1 - c ^ 2) :
    (1 - (P + (c ^ 2 / (1 - c ^ 2)) • vecMulVec W W)).PosSemidef := by
  by_cases hc : 1 - c ^ 2 = 0
  · simpa only [hc, div_zero, zero_smul, add_zero] using hp
  let D := 1 - P
  have hd : D *ᵥ W = c ^ 2 • W := by
    rw [show D = 1 - P by rfl, sub_mulVec, one_mulVec, he, sub_smul, one_smul,
      sub_sub_cancel]
  have hs : Dᵀ = D := isHermitian_iff_isSymm.mp hp.isHermitian
  rw [← sub_sub]
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (hp.isHermitian.sub ((outer_psd W).isHermitian.smul (star_trivial _))) fun x => ?_
  let t := (W ⬝ᵥ x) / (1 - c ^ 2)
  have hx : 0 ≤ (x - t • W) ⬝ᵥ (D *ᵥ (x - t • W)) := by
    simpa only [star_trivial] using hp.dotProduct_mulVec_nonneg (x - t • W)
  have hw : W ⬝ᵥ (D *ᵥ x) = c ^ 2 * (W ⬝ᵥ x) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs, hd, smul_dotProduct, smul_eq_mul]
  rw [mulVec_sub, mulVec_smul, hd, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    smul_dotProduct, hw, smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_smul,
    dotProduct_smul, hn, dotProduct_comm x W] at hx
  have hv : vecMulVec W W *ᵥ x = (W ⬝ᵥ x) • W := by
    ext i
    simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    exact sum_congr rfl fun j _ => by ring
  rw [star_trivial, sub_mulVec, smul_mulVec, hv, dotProduct_sub, dotProduct_smul,
    dotProduct_smul, dotProduct_comm x W]
  refine hx.trans_eq ?_
  simp only [smul_eq_mul, t, D]
  field_simp
  ring

/-- Uniform average of vectors or matrices. -/
@[expose] def sampleMean {M : Type*} [AddCommMonoid M] [Module ℝ M] (x : ι → M) : M :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ j, x j

omit [DecidableEq α] in
theorem sampleMean_real (x : α → ℝ) : sampleMean x = 𝔼 j, x j := by
  rw [sampleMean, smul_eq_mul, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]

/-- Hilbert–Schmidt Gram of the two input matrices. -/
@[expose] def gramHS (B D : Matrix α α ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![∑ z, ∑ u, B z u ^ 2, ∑ z, ∑ u, B z u * D z u;
     ∑ z, ∑ u, B z u * D z u, ∑ z, ∑ u, D z u ^ 2]

/-- Two columns, in the order Bx and Dx. -/
@[expose] def twoImages (B D : Matrix α α ℝ) (x : α → ℝ) : Matrix α (Fin 2) ℝ :=
  of fun z i => (![B, D] i *ᵥ x) z

private def twoRows (B D : Matrix α α ℝ) (z : α) : Matrix (Fin 2) α ℝ :=
  of fun i u => ![B, D] i z u

private def rowGram (B D P : Matrix α α ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ∑ z, twoRows B D z * P * (twoRows B D z)ᵀ

private lemma rowGram_one (B D : Matrix α α ℝ) : rowGram B D 1 = gramHS B D := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rowGram, gramHS, Matrix.sum_apply, Matrix.mul_apply, twoRows, Function.swap,
      sq, mul_comm]

omit [DecidableEq α] in
private lemma rowGram_outer (B D : Matrix α α ℝ) (x : α → ℝ) :
    rowGram B D (vecMulVec x x) = (twoImages B D x)ᵀ * twoImages B D x := by
  simp only [rowGram, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]
  ext i j
  rw [Matrix.sum_apply, Matrix.mul_apply]
  rfl

omit [DecidableEq α] in
private lemma rowGram_mean (B D : Matrix α α ℝ) (P : ι → Matrix α α ℝ) :
    rowGram B D (sampleMean P) = sampleMean (fun j => rowGram B D (P j)) := by
  simp only [rowGram, sampleMean, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum,
    Matrix.sum_mul, ← Finset.smul_sum]
  rw [sum_comm]

omit [DecidableEq α] in
private lemma twoImages_mean (B D : Matrix α α ℝ) (R : ι → α → ℝ) :
    twoImages B D (sampleMean R) = sampleMean (fun j => twoImages B D (R j)) := by
  ext z i
  simp only [twoImages, of_apply, sampleMean, mulVec_smul, mulVec_sum, Pi.smul_apply,
    Finset.sum_apply, Matrix.smul_apply, Matrix.sum_apply]

/-- Projection of two matrices. Sum the congruences of the spectral inequality
by the two rows at each output coordinate. -/
theorem two_matrix_projection_bound (B D : Matrix α α ℝ) (R : ι → α → ℝ)
    {P : Matrix α α ℝ} {W : α → ℝ} {c : ℝ}
    (hP : sampleMean (fun j => vecMulVec (R j) (R j)) = P) (hW : sampleMean R = W)
    (h : (1 - (P + (c ^ 2 / (1 - c ^ 2)) • vecMulVec W W)).PosSemidef) :
    let L := fun j => twoImages B D (R j)
    (gramHS B D - (sampleMean (fun j => (L j)ᵀ * L j) +
      (c ^ 2 / (1 - c ^ 2)) • ((sampleMean L)ᵀ * sampleMean L))).PosSemidef := by
  intro L
  let k := c ^ 2 / (1 - c ^ 2)
  have hp : (rowGram B D (1 - (P + k • vecMulVec W W))).PosSemidef := by
    refine posSemidef_sum univ fun z _ => ?_
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      h.mul_mul_conjTranspose_same (twoRows B D z)
  have hlin : rowGram B D (1 - (P + k • vecMulVec W W)) =
      rowGram B D 1 - (rowGram B D P + k • rowGram B D (vecMulVec W W)) := by
    simp only [rowGram, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, sum_sub_distrib, sum_add_distrib, Finset.smul_sum]
  rw [hlin, rowGram_one, ← hP, rowGram_mean, rowGram_outer, ← hW, twoImages_mean] at hp
  simp only [rowGram_outer] at hp
  exact hp

end TwoMatrices

section Conference

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {S : Finset (Option K)}

/-- The normalized conference matrix meets the entry hypothesis in (B.1) (`eq:appB3`). -/
theorem projU_entry_bound (hq : Fintype.card K % 4 = 1) (x y : Option K) :
    |projU K x y| ≤ 1 / Real.sqrt (Fintype.card K) := by
  rw [projU, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity)]
  by_cases h : x = y
  · rw [h, projConfR_diag hq, abs_zero, mul_zero]
    positivity
  rw [show |projConfR K x y| = 1 by
    rw [← Real.sqrt_sq_eq_abs, projConfR_sq_eq_one_of_ne hq h, Real.sqrt_one], mul_one]

theorem projU_holder_row_estimate (hq : Fintype.card K % 4 = 1)
    (A : Finset (Option K)) (W : Option K → ℝ) :
    ∑ z, holderRow A W (cliqueCorrH K S) (projU K) z ^ 2 ≤
      1 / (Fintype.card K : ℝ) * (∑ u ∈ A, ∑ v ∈ A, cliqueCorrH K S u v ^ 4) *
        ∑ u ∈ A, W u ^ 4 :=
  holder_row_estimate A W _ (by positivity)
    (by rw [(projU_isSymm hq).eq, projU_mul_self hq]) (projU_entry_bound hq)

/-- The exterior block of the projection onto the clique columns of U. -/
@[expose] def extProjBlock (S : Finset (Option K)) : Matrix ↥(Sᶜ) ↥(Sᶜ) ℝ :=
  Matrix.of fun z u => ∑ i ∈ S, projU K z.val i * projU K u.val i

/-- Restriction of the exterior residual to its support. -/
@[expose] def extProjW (S : Finset (Option K)) (z : ↥(Sᶜ)) : ℝ := extW S z.val

/-- The j-th exterior sign vector scaled by √(n/q). -/
@[expose] def extSample (S : Finset (Option K)) (j : S) (z : ↥(Sᶜ)) : ℝ :=
  Real.sqrt S.card * projU K z.val j.val

theorem extProjBlock_eq_submatrix (hq : Fintype.card K % 4 = 1) (S : Finset (Option K)) :
    extProjBlock S =
      (projU K * Matrix.diagonal (fun x => if x ∈ S then (1 : ℝ) else 0) * projU K).submatrix
        (fun z : ↥(Sᶜ) => z.val) (fun z : ↥(Sᶜ) => z.val) := by
  ext z u
  rw [Matrix.submatrix_apply, Matrix.mul_apply,
    ← sum_subset (subset_univ S) (by
      intro j _ hj
      rw [Matrix.mul_diagonal, ite_eq_right hj, mul_zero, zero_mul])]
  refine sum_congr rfl fun j hj => ?_
  rw [Matrix.mul_diagonal, ite_eq_left hj, mul_one]
  exact congrArg (projU K z.val j * ·) (projU_isSymm hq |>.apply j u.val)

private def extCompression (S : Finset (Option K)) : Matrix ↥(Sᶜ) ↥(Sᶜ) ℝ :=
  (projU K).submatrix (fun z => z.val) (fun u => u.val)

private lemma extProjBlock_complement (hq : Fintype.card K % 4 = 1) (S : Finset (Option K)) :
    1 - extProjBlock S = extCompression S * (extCompression S)ᵀ := by
  rw [sub_eq_iff_eq_add, add_comm]
  ext z u
  rw [Matrix.one_apply, Matrix.add_apply, Matrix.mul_apply]
  simp only [extProjBlock, extCompression, Matrix.of_apply, Matrix.transpose_apply,
    Matrix.submatrix_apply]
  rw [sum_coe_sort Sᶜ (fun j => projU K z.val j * projU K u.val j),
    sum_add_sum_compl]
  simp only [projU, Matrix.smul_apply, smul_eq_mul,
    mul_mul_mul_comm (1 / Real.sqrt (Fintype.card K : ℝ)) _ (1 / Real.sqrt _),
    ← Finset.mul_sum, sum_projConfR_mul hq]
  have hq' : 0 < (Fintype.card K : ℝ) := by positivity
  rw [one_div_mul_one_div, Real.mul_self_sqrt hq'.le]
  by_cases h : z = u
  · rw [h, ite_eq_left rfl, ite_eq_left rfl, one_div_mul_cancel hq'.ne']
  rw [ite_eq_right h, ite_eq_right (mt Subtype.ext h), mul_zero]

theorem extProjBlock_le_one (hq : Fintype.card K % 4 = 1) (S : Finset (Option K)) :
    (1 - extProjBlock S).PosSemidef := by
  rw [extProjBlock_complement hq, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_self_mul_conjTranspose _

theorem extSample_mean (hS : S.Nonempty) : sampleMean (extSample S) = extProjW S := by
  funext z
  have hn : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hz := mem_compl.mp z.property
  simp only [sampleMean, Fintype.card_coe, Pi.smul_apply, smul_eq_mul,
    extProjW, extW, Pi.sub_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_apply]
  simp only [extSample]
  rw [sum_coe_sort S (fun i => Real.sqrt S.card * projU K z.val i),
    ← sum_subset (subset_univ S) (by
      intro i _ hi
      simp [cliqueVec, hi])]
  simp only [cliqueVec, ite_eq_right hz, mul_zero, sub_zero, Finset.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [ite_eq_left hi]
  field_simp
  rw [Real.sq_sqrt hn.le]

theorem extSample_second_moment (hS : S.Nonempty) :
    sampleMean (fun j => Matrix.vecMulVec (extSample S j) (extSample S j)) =
      extProjBlock S := by
  ext z u
  have hn : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  simp only [sampleMean, Fintype.card_coe, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, extSample, extProjBlock, Matrix.of_apply]
  rw [sum_coe_sort S (fun i => Real.sqrt S.card * projU K z.val i *
    (Real.sqrt S.card * projU K u.val i)), Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_mul_mul_comm, Real.mul_self_sqrt hn.le, inv_mul_cancel_left₀ hn.ne']

variable (hq : Fintype.card K % 4 = 1)
  (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1)

include hq hc

theorem extProjW_norm (hS : S.Nonempty) :
    extProjW S ⬝ᵥ extProjW S = 1 - cliqueCp S ^ 2 := by
  rw [← dotProduct_extW_self hq hc hS]
  simp only [dotProduct, extProjW]
  rw [sum_coe_sort Sᶜ (fun z => extW S z * extW S z)]
  refine sum_subset (subset_univ _) fun z _ hz => ?_
  rw [extW_eq_zero_on_clique hq hc (by simpa using hz), mul_zero]

/-- The finite eigenvalue is exactly 1 − (n − 1)²/q. -/
theorem extProjBlock_eigenvector :
    extProjBlock S *ᵥ extProjW S = (1 - cliqueCp S ^ 2) • extProjW S := by
  have ht : (extCompression S)ᵀ = extCompression S :=
    (projU_isSymm hq).submatrix _
  have he : extCompression S *ᵥ extProjW S = -cliqueCp S • extProjW S :=
    extW_eigenvector_of_ext_compression hq hc
  rw [← sub_sub_cancel 1 (extProjBlock S), extProjBlock_complement hq, ht, Matrix.sub_mulVec,
    Matrix.one_mulVec, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul, he, smul_smul,
    neg_mul_neg, ← sq, sub_smul, one_smul]

theorem extProjBlock_spectral_bound (hS : S.Nonempty) :
    (1 - (extProjBlock S + (cliqueCp S ^ 2 / (1 - cliqueCp S ^ 2)) •
      Matrix.vecMulVec (extProjW S) (extProjW S))).PosSemidef :=
  exterior_spectral_bound (extProjBlock_le_one hq S) (extProjBlock_eigenvector hq hc)
    (extProjW_norm hq hc hS)

/-- The two-matrix projection for the actual finite-field samples. -/
theorem projU_two_matrix_projection_bound (hS : S.Nonempty) (B D : Matrix ↥(Sᶜ) ↥(Sᶜ) ℝ) :
    let L := fun j => twoImages B D (extSample S j)
    (gramHS B D - (sampleMean (fun j => (L j)ᵀ * L j) +
      (cliqueCp S ^ 2 / (1 - cliqueCp S ^ 2)) •
        ((sampleMean L)ᵀ * sampleMean L))).PosSemidef :=
  two_matrix_projection_bound B D _ (extSample_second_moment hS) (extSample_mean hS)
    (extProjBlock_spectral_bound hq hc hS)

end Conference

section ExteriorMean

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {S E : Finset (Option K)}

/-- Linear part of the independent-anchor expression, with the second index in T.
The factor 1/√q is included in U. -/
@[expose] def extLinearTerm (S T : Finset (Option K)) : ℝ :=
  3 / (4 * (Fintype.card K : ℝ) * (S.card : ℝ) ^ 3) *
    ∑ z ∈ Sᶜ, ∑ u ∈ T, cliqueSignSum K S z ^ 2 * projU K z u *
      cliqueCorrH K S z u * cliqueSignSum K S u ^ 2

/-- The finite sum in the formula for W₀, before the asymptotic sampling errors. -/
@[expose] def exteriorMeanModel (S : Finset (Option K)) : ℝ :=
  extLinearTerm S univ + extCubicTerm K S Sᶜ

private lemma projU_lower (hq : Fintype.card K % 4 = 1) (x : Option K → ℝ) :
    -(x ⬝ᵥ x) ≤ x ⬝ᵥ (projU K *ᵥ x) := by
  have hp : 0 ≤ (x + projU K *ᵥ x) ⬝ᵥ (x + projU K *ᵥ x) :=
    sum_nonneg fun _ _ => mul_self_nonneg _
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_projU_mulVec hq,
    dotProduct_comm (projU K *ᵥ x)] at hp
  linarith only [hp]

private lemma signed_ext_lower (hq : Fintype.card K % 4 = 1) {i : Option K} (hi : i ∈ S)
    (y : Option K → ℝ) :
    -(∑ z ∈ Sᶜ, y z ^ 2) ≤
      ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, y z * projU K z u * (projConfR K z i * projConfR K u i) * y u := by
  let x := fun z => if z ∈ Sᶜ then projConfR K z i * y z else 0
  have hxx : x ⬝ᵥ x = ∑ z ∈ Sᶜ, y z ^ 2 := by
    rw [dotProduct, ← sum_subset (subset_univ Sᶜ) (fun z _ hz => by
      simp only [x, ite_eq_right hz, zero_mul])]
    refine sum_congr rfl fun z hz => ?_
    have hzi := (ne_of_mem_of_not_mem hi (mem_compl.mp hz)).symm
    simp only [x, ite_eq_left hz, ← sq, mul_pow, projConfR_sq_eq_one_of_ne hq hzi, one_mul]
  rw [← hxx]
  refine (projU_lower hq x).trans_eq ?_
  rw [dotProduct, ← sum_subset (subset_univ Sᶜ) (fun z _ hz => by
    simp only [x, ite_eq_right hz, zero_mul])]
  refine sum_congr rfl fun z hz => ?_
  rw [Matrix.mulVec, dotProduct, ← sum_subset (subset_univ Sᶜ)
    (fun u _ hu => by simp only [x, ite_eq_right hu, mul_zero]), mul_sum]
  refine sum_congr rfl fun u hu => ?_
  simp only [x, ite_eq_left hz, ite_eq_left hu]
  ring

/-- The exterior square is the average of signed conjugates of an orthogonal matrix. -/
theorem extLinearTerm_exterior_lower (hq : Fintype.card K % 4 = 1) (hS : S.Nonempty) :
    -3 * extBiasMoment K S Sᶜ / 4 ≤ extLinearTerm S Sᶜ := by
  let y := fun z => cliqueSignSum K S z ^ 2
  have hn : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have h : -(∑ z ∈ Sᶜ, y z ^ 2) ≤
      ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, y z * projU K z u * cliqueCorrH K S z u * y u := by
    have ha := sum_le_sum (s := S) fun i hi => signed_ext_lower hq hi y
    rw [sum_const, nsmul_eq_mul, sum_comm] at ha
    apply (mul_le_mul_iff_right₀ hn).mp
    refine ha.trans_eq ?_
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_mul, ← mul_sum, cliqueCorrH]
    field_simp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h
    (show 0 ≤ 3 / (4 * (Fintype.card K : ℝ) * (S.card : ℝ) ^ 3) by positivity))
  simp only [extBiasMoment, y, ← pow_mul, show 2 * 2 = 4 by rfl]
  exact le_of_eq (by ring)

variable (hq : Fintype.card K % 4 = 1)
  (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1)

include hq hc

private lemma clique_sign_sum_mem {u : Option K} (hu : u ∈ S) :
    cliqueSignSum K S u = (S.card : ℝ) - 1 := by
  rw [cliqueSignSum, ← add_sum_erase _ _ hu, projConfR_diag hq, zero_add,
    sum_congr rfl (show ∀ a ∈ S.erase u, projConfR K u a = 1 from fun a ha =>
      hc u hu a (mem_erase.mp ha).2 (mem_erase.mp ha).1.symm),
    sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem hu,
    Nat.cast_sub (card_pos.mpr ⟨u, hu⟩), Nat.cast_one]

private lemma ext_sign_energy :
    ∑ z ∈ Sᶜ, cliqueSignSum K S z ^ 2 =
      (Fintype.card K : ℝ) * S.card - S.card * ((S.card : ℝ) - 1) ^ 2 := by
  have h := sum_add_sum_compl S (fun z => cliqueSignSum K S z ^ 2)
  rw [sum_congr rfl (show ∀ z ∈ S, cliqueSignSum K S z ^ 2 = ((S.card : ℝ) - 1) ^ 2 from
    fun z hz => by rw [clique_sign_sum_mem hq hc hz]), sum_const, nsmul_eq_mul] at h
  rw [eq_sub_iff_add_eq, add_comm, h]
  exact projConfR_indicator_energy hq S

private lemma linear_clique_row (hS : S.Nonempty) {z : Option K} (hz : z ∈ Sᶜ) :
    let g := cliqueSignSum K S z
    let n := (S.card : ℝ)
    ∑ u ∈ S, g ^ 2 * projU K z u * cliqueCorrH K S z u * cliqueSignSum K S u ^ 2 =
      (n - 1) ^ 2 / Real.sqrt (Fintype.card K) * (g ^ 4 / n - g ^ 2) := by
  intro g n
  calc
    _ = g ^ 2 * (n - 1) ^ 2 / Real.sqrt (Fintype.card K) *
        ∑ u ∈ S, projConfR K z u * cliqueCorrH K S z u := by
      rw [mul_sum]
      refine sum_congr rfl fun u hu => ?_
      rw [clique_sign_sum_mem hq hc hu, projU, Matrix.smul_apply, smul_eq_mul]
      dsimp only [n]
      ring
    _ = _ := by
      rw [sum_clique_projConf_mul_cliqueCorrH_eq hq hS hc (mem_compl.mp hz)]
      dsimp only [g, n]
      ring

/-- The clique contribution tends to 3cH/4. Both corrections here are exact. -/
theorem extLinearTerm_clique_eq (hS : S.Nonempty) :
    let n := (S.card : ℝ)
    let c := cliqueCp S
    extLinearTerm S S = 3 / 4 * c * (1 - n⁻¹) *
      (extBiasMoment K S Sᶜ - (1 - c ^ 2) * n⁻¹) := by
  dsimp only
  have hn : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hq' : 0 < (Fintype.card K : ℝ) := by positivity
  rw [extLinearTerm, sum_congr rfl (fun z hz => linear_clique_row hq hc hS hz),
    ← mul_sum, sum_sub_distrib, ← sum_div, ext_sign_energy hq hc, extBiasMoment, cliqueCp]
  rw [div_pow, Real.sq_sqrt hq'.le]
  field_simp

/-- Finite sharper exterior mean. The small-bias square E² and the clique square are
both subtracted in the second factor of the last square root. -/
theorem sharper_exterior_mean_finite (hn : 2 ≤ S.card) (hE : Disjoint E S)
    {δ : ℝ} (hδ : 0 ≤ δ) (he : ∀ z ∈ E, |cliqueSignSum K S z| ≤ δ * S.card) :
    let n := (S.card : ℝ)
    let q := (Fintype.card K : ℝ)
    let c := cliqueCp S
    let H := extBiasMoment K S Sᶜ
    3 / 4 * c * (1 - n⁻¹) * (H - (1 - c ^ 2) * n⁻¹) - 3 * H / 4 -
      (δ * Real.sqrt (centeredFourthTotal K S / q) / 4 +
        Real.sqrt (H * (extCubicRemainder K S E / q)) / 4) ≤ exteriorMeanModel S := by
  have hS : S.Nonempty := card_pos.mp (by omega)
  have hlin : extLinearTerm S univ = extLinearTerm S S + extLinearTerm S Sᶜ := by
    simp only [extLinearTerm, ← mul_add, ← sum_add_distrib, sum_add_sum_compl]
  have hl := extLinearTerm_exterior_lower hq hS
  have hb := (abs_le.mp (ext_cubic_split hq hn hc hE hδ he)).1
  dsimp only
  rw [exteriorMeanModel, hlin, extLinearTerm_clique_eq hq hc hS]
  linarith only [hl, hb]

end ExteriorMean

section QuartetMoment

open Paley.Quartet

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {S : Finset (Option K)}

/-- Mean square of a uniformly chosen ordered distinct quartet. -/
@[expose] def quartetMeanSq (S : Finset (Option K)) : ℝ :=
  𝔼 t ∈ orderedQuadruples S, quartetV K t.1 t.2.1 t.2.2.1 t.2.2.2 ^ 2

private lemma quartet_sum_eq (S : Finset (Option K)) :
    let n := (S.card : ℝ)
    ∑ t ∈ orderedQuadruples S, quartetV K t.1 t.2.1 t.2.2.1 t.2.2.2 ^ 2 =
      n * (n - 1) * (n - 2) * (n - 3) * quartetMeanSq S := by
  have h := sum_orderedQuadruples_signs S (fun _ => 1) (by simp)
  simp only [mul_one, sum_const, nsmul_eq_mul] at h
  dsimp only
  rw [quartetMeanSq, ← card_mul_expect]
  congr 1
  rw [h]
  ring

/-- Centered fourth moment per field element in terms of x = 1/n, y = 1/q,
r = n²/q and the mean square m of a distinct quartet. -/
@[expose] def normalizedFourth (x y r m : ℝ) : ℝ :=
  (1 - x) * (1 - 2 * x) * (1 - 3 * x) * m +
    (3 * (1 - x) * (1 - y) ^ 2 + x - 2 + (1 + y) ^ 2) / r +
    6 * x * y * (1 - x) * (1 - 2 * x)

/-- Subtract the clique square, then the small-bias square of relative side length e. -/
@[expose] def normalizedRemainder (x y r m e : ℝ) : ℝ :=
  normalizedFourth x y r m -
    r * (x * ((1 - x) ^ 2 - x) ^ 2 + (1 - x) * ((1 - 2 * x) ^ 2 - x) ^ 2) -
    2 * (1 - x) * e ^ 2 / r

theorem normalizedFourth_eq (hS : S.Nonempty) :
    let n := (S.card : ℝ)
    let q := (Fintype.card K : ℝ)
    centeredFourthTotal K S / q = normalizedFourth n⁻¹ q⁻¹ (n ^ 2 / q) (quartetMeanSq S) := by
  have hn : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hq : 0 < (Fintype.card K : ℝ) := by positivity
  dsimp only [centeredFourthTotal, normalizedFourth]
  rw [quartet_sum_eq]
  field_simp
  ring

theorem normalizedRemainder_eq (hS : S.Nonempty) (E : Finset (Option K)) :
    let n := (S.card : ℝ)
    let q := (Fintype.card K : ℝ)
    extCubicRemainder K S E / q =
      normalizedRemainder n⁻¹ q⁻¹ (n ^ 2 / q) (quartetMeanSq S) (E.card / q) := by
  have hn : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hq : 0 < (Fintype.card K : ℝ) := by positivity
  dsimp only [extCubicRemainder, normalizedRemainder]
  rw [sub_div, sub_div, normalizedFourth_eq hS]
  congr 1
  · congr 1
    field_simp
  · field_simp

end QuartetMoment

section SharperLimit

open Filter Topology

variable {ι : Type*} {l : Filter ι}

private lemma fourth_tendsto {x y r m : ι → ℝ} {a b : ℝ} (ha : a ≠ 0)
    (hx : Tendsto x l (𝓝 0)) (hy : Tendsto y l (𝓝 0))
    (hr : Tendsto r l (𝓝 a)) (hm : Tendsto m l (𝓝 b)) :
    Tendsto (fun i => normalizedFourth (x i) (y i) (r i) (m i)) l (𝓝 (b + 2 / a)) := by
  have h₁ := (((hx.const_sub 1).mul ((hx.const_mul 2).const_sub 1)).mul
    ((hx.const_mul 3).const_sub 1)).mul hm
  have h₂ := ((((((hx.const_sub 1).const_mul 3).mul ((hy.const_sub 1).pow 2)).add hx).sub_const
    2).add ((hy.const_add 1).pow 2)).div hr ha
  have h₃ := (((hx.const_mul 6).mul hy).mul (hx.const_sub 1)).mul ((hx.const_mul 2).const_sub 1)
  have h := (h₁.add h₂).add h₃
  norm_num at h
  exact h

private lemma remainder_tendsto {x y r m e : ι → ℝ} {a b : ℝ} (ha : a ≠ 0)
    (hx : Tendsto x l (𝓝 0)) (hy : Tendsto y l (𝓝 0))
    (hr : Tendsto r l (𝓝 a)) (hm : Tendsto m l (𝓝 b)) (he : Tendsto e l (𝓝 1)) :
    Tendsto (fun i => normalizedRemainder (x i) (y i) (r i) (m i) (e i)) l (𝓝 (b - a)) := by
  have h₁ := hx.mul ((((hx.const_sub 1).pow 2).sub hx).pow 2)
  have h₂ := (hx.const_sub 1).mul (((((hx.const_mul 2).const_sub 1).pow 2).sub hx).pow 2)
  have h₃ := (((hx.const_sub 1).const_mul 2).mul (he.pow 2)).div hr ha
  have h := ((fourth_tendsto ha hx hy hr hm).sub (hr.mul (h₁.add h₂))).sub h₃
  norm_num at h
  rw [show b + 2 / a - a - 2 / a = b - a by ring] at h
  exact h

private def smallBiasRows {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) (δ : ℝ) : Finset (Option K) :=
  Sᶜ.filter fun z => |cliqueSignSum K S z| ≤ δ * S.card

private lemma small_bias_density {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) {S : Finset (Option K)} (hS : S.Nonempty) :
    let n := (S.card : ℝ)
    let q := (Fintype.card K : ℝ)
    let δ := Real.sqrt (Real.sqrt n⁻¹)
    let e := ((smallBiasRows S δ).card : ℝ) / q
    1 + q⁻¹ - n / q - δ ^ 2 ≤ e ∧ e ≤ 1 + q⁻¹ - n / q := by
  intro n q δ e
  let E := smallBiasRows S δ
  have hn : 0 < n := Nat.cast_pos.mpr hS.card_pos
  have hq' : 0 < q := by unfold q; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have he : E ⊆ Sᶜ := filter_subset _ _
  have hr (z) (hz : z ∈ Sᶜ \ E) : δ * S.card ≤ |cliqueSignSum K S z| := by
    obtain ⟨hz, hz'⟩ := mem_sdiff.mp hz
    exact (lt_of_not_ge fun h => hz' (mem_filter.mpr ⟨hz, h⟩)).le
  have hR := ext_large_bias_card hq hS hδ hr
  have hden : q / (n * δ ^ 2) = q * δ ^ 2 := by
    rw [div_eq_iff (by positivity)]
    calc
      _ = q * n * (δ ^ 2) ^ 2 := by
        dsimp only [δ]
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp
      _ = _ := by ring
  have hc : ((Sᶜ).card : ℝ) = q + 1 - n := by
    rw [card_compl, Nat.cast_sub (card_le_univ S), Fintype.card_option, Nat.cast_add, Nat.cast_one]
  have hE : (E.card : ℝ) ≤ q + 1 - n := by
    rw [← hc]
    exact_mod_cast card_le_card he
  rw [card_sdiff_of_subset he, Nat.cast_sub (card_le_card he), hc, hden] at hR
  change _ ≤ (E.card : ℝ) / q ∧ (E.card : ℝ) / q ≤ _
  rw [le_div_iff₀ hq', div_le_iff₀ hq', sub_mul, sub_mul, add_mul, inv_mul_cancel₀ hq'.ne',
    div_mul_cancel₀ _ hq'.ne']
  constructor <;> linarith only [hR, hE]

variable {K : ι → Type*} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
  [∀ i, DecidableEq (K i)] {S : ∀ i, Finset (Option (K i))}
  {c d m W₀ : ℝ}

omit [∀ i, DecidableEq (K i)] in
private lemma scale_limits (hn : ∀ i, 2 ≤ (S i).card)
    (hx : Tendsto (fun i => ((S i).card : ℝ)⁻¹) l (𝓝 0))
    (hc : Tendsto (fun i => ((S i).card : ℝ) / Real.sqrt (Fintype.card (K i))) l (𝓝 c)) :
    Tendsto (fun i => cliqueCp (S i)) l (𝓝 c) ∧
    Tendsto (fun i => ((S i).card : ℝ) ^ 2 / Fintype.card (K i)) l (𝓝 (c ^ 2)) ∧
    Tendsto (fun i => ((S i).card : ℝ) / Fintype.card (K i)) l (𝓝 0) ∧
    Tendsto (fun i => (Fintype.card (K i) : ℝ)⁻¹) l (𝓝 0) := by
  have hn' (i) : 0 < ((S i).card : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (hn i))
  have hr := hc.pow 2
  simp only [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hr
  have hcp := hc.mul (hx.const_sub 1)
  rw [sub_zero, mul_one] at hcp
  have hnq : Tendsto (fun i => ((S i).card : ℝ) / Fintype.card (K i)) l (𝓝 0) := by
    have h := hr.mul hx
    rw [mul_zero] at h
    refine h.congr fun i => ?_
    have := hn' i
    field_simp
  refine ⟨hcp.congr fun i => ?_, hr, hnq, ?_⟩
  · have := hn' i
    unfold cliqueCp
    field_simp
  · have h := hnq.mul hx
    rw [mul_zero] at h
    refine h.congr fun i => ?_
    have := hn' i
    field_simp

/-- Lemma 15.3 (`lem:sharper`) in the limit. The bias cutoff n^(-1/4) tends to zero and leaves
a small-bias square of asymptotic relative side length one.
Here m is the limiting uniform distinct-quartet second moment and H tends to cd. -/
theorem sharper_exterior_mean [l.NeBot] (hc : 0 < c)
    (hq : ∀ i, Fintype.card (K i) % 4 = 1) (hn : ∀ i, 2 ≤ (S i).card)
    (hcl : ∀ i, ∀ a ∈ S i, ∀ b ∈ S i, a ≠ b → projConfR (K i) a b = 1)
    (hx : Tendsto (fun i => ((S i).card : ℝ)⁻¹) l (𝓝 0))
    (hscale : Tendsto (fun i => ((S i).card : ℝ) / Real.sqrt (Fintype.card (K i))) l (𝓝 c))
    (hm : Tendsto (fun i => quartetMeanSq (S i)) l (𝓝 m))
    (hH : Tendsto (fun i => extBiasMoment (K i) (S i) (S i)ᶜ) l (𝓝 (c * d)))
    (hW : Tendsto (fun i => exteriorMeanModel (S i)) l (𝓝 W₀)) :
    -3 / 4 * c * (1 - c) * d - Real.sqrt (c * d * (m - c ^ 2)) / 4 ≤ W₀ := by
  obtain ⟨hcp, hr, hnq, hy⟩ := scale_limits hn hx hscale
  have hS (i) : (S i).Nonempty := card_pos.mp (lt_of_lt_of_le (by decide) (hn i))
  let δ := fun i => Real.sqrt (Real.sqrt ((S i).card : ℝ)⁻¹)
  let E := fun i => smallBiasRows (S i) (δ i)
  have hδ : Tendsto δ l (𝓝 0) := by simpa only [Real.sqrt_zero] using hx.sqrt.sqrt
  have hupper := (hy.const_add 1).sub hnq
  rw [add_zero, sub_zero] at hupper
  have hlower := hupper.sub (hδ.pow 2)
  rw [zero_pow (by decide : 2 ≠ 0), sub_zero] at hlower
  have he : Tendsto (fun i => ((E i).card : ℝ) / Fintype.card (K i)) l (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlower hupper
      (fun i => (small_bias_density (hq i) (hS i)).1)
      (fun i => (small_bias_density (hq i) (hS i)).2)
  have hc2 : c ^ 2 ≠ 0 := by positivity
  have hsmall := (hδ.mul (fourth_tendsto hc2 hx hy hr hm).sqrt).div_const 4
  have hlarge := (hH.mul (remainder_tendsto hc2 hx hy hr hm he)).sqrt.div_const 4
  have hlin := (((hcp.const_mul (3 / 4)).mul (hx.const_sub 1)).mul
    (hH.sub (((hcp.pow 2).const_sub 1).mul hx))).sub ((hH.const_mul 3).div_const 4)
  have hb := hlin.sub (hsmall.add hlarge)
  rw [sub_zero, mul_one, mul_zero, sub_zero, zero_mul, zero_div, zero_add,
    show 3 / 4 * c * (c * d) - 3 * (c * d) / 4 = -3 / 4 * c * (1 - c) * d by ring] at hb
  refine le_of_tendsto_of_tendsto hb hW (Eventually.of_forall fun i => ?_)
  have hd : Disjoint (E i) (S i) := disjoint_left.mpr fun z hz =>
    mem_compl.mp (mem_filter.mp hz).1
  have h := sharper_exterior_mean_finite (hq i) (hcl i) (hn i) hd
    (show 0 ≤ δ i from Real.sqrt_nonneg _) (fun z hz => (mem_filter.mp hz).2)
  dsimp only at h
  rw [normalizedFourth_eq (hS i), normalizedRemainder_eq (hS i)] at h
  exact h

end SharperLimit

section Assembly

open Filter Topology

variable {ι : Type*} {l : Filter ι} [l.NeBot]

private lemma psd_limit {n : ℕ} {X : ι → Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} (h : Tendsto X l (𝓝 A))
    (hp : ∀ i, (X i).PosSemidef) : A.PosSemidef :=
  isClosed_setOfPred_posSemidef.mem_of_tendsto h (Eventually.of_forall hp)

private lemma schurK_of_projection {c b b₀ m₁ m₂ x y z u v w : ℝ} (hb : b₀ ≤ b)
    (hp : (!![m₂, m₁; m₁, b₀] - (!![x, y; y, z] +
      (c ^ 2 / (1 - c ^ 2)) • !![u, v; v, w])).PosSemidef) :
    (schurK c b m₁ m₂ x y z u v w).PosSemidef := by
  have hd : (Matrix.diagonal ![0, b - b₀]).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i
    · exact le_rfl
    · exact sub_nonneg.mpr hb
  convert hp.add hd using 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [schurK, sub_eq_add_neg] <;> ring

/-- The three primal Gram hypotheses of the interval replay follow from the finite exterior
inequalities once the moment entries have been identified in the limit.
The last Hilbert–Schmidt entry can be increased to the upper bound used by the replay. -/
theorem FinalAssembly.Replay.gramBounds_of_exterior_limits
    (a : FinalAssembly.Replay) (m : Fin 64 → ℝ)
    {K : ι → Type*} [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    {S : ∀ i, Finset (Option (K i))}
    (hq : ∀ i, Fintype.card (K i) % 4 = 1) (hS : ∀ i, (S i).Nonempty)
    (hcl : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, x ≠ y → projConfR (K i) x y = 1)
    (f u v : ∀ i, ↥((S i)ᶜ) → ℝ) (hf : ∀ i z, f i z ^ 2 ≤ 1)
    (B D : ∀ i, Matrix ↥((S i)ᶜ) ↥((S i)ᶜ) ℝ)
    (hC : Tendsto (fun i => gramCStar univ (f i) (extProjW (S i)) (u i) (v i)) l
      (𝓝 (gramC a.q.c (m 0) (m 1) (m 4) (m 7) (m 9) (m 10) (m 11) (m 12) (m 13))))
    (hD : Tendsto (fun i => gramDStar univ (f i) (extProjW (S i)) (u i) (v i)) l
      (𝓝 (gramD a.q.c (m 1) (m 9) (m 55) (m 10) (m 11) (m 25) (m 26) (m 27) (m 36) (m 37))))
    (hcp : Tendsto (fun i => cliqueCp (S i)) l (𝓝 (a.q.c : ℝ)))
    (hc : 1 - (a.q.c : ℝ) ^ 2 ≠ 0) {b₀ : ℝ} (hb : b₀ ≤ a.b m)
    (hHS : Tendsto (fun i => gramHS (B i) (D i)) l (𝓝 !![m 8, m 7; m 7, b₀]))
    (hL : Tendsto (fun i => sampleMean (fun j =>
      let L := twoImages (B i) (D i) (extSample (S i) j)
      Lᵀ * L)) l (𝓝 !![m 34, m 46; m 46, m 48]))
    (hM : Tendsto (fun i =>
      let M := sampleMean (fun j => twoImages (B i) (D i) (extSample (S i) j))
      Mᵀ * M) l (𝓝 !![m 28, m 30; m 30, m 38])) :
    a.GramBounds m := by
  refine ⟨psd_limit hD (fun _ => gramDStar_posSemidef _ _ _ _ _), ?_, ?_⟩
  · exact psd_limit (hC.sub hD) fun i =>
      gramCStar_sub_gramDStar_posSemidef _ _ _ _ _ (fun z _ => hf i z)
  · have hk := (hcp.pow 2).div ((hcp.pow 2).const_sub 1) hc
    exact schurK_of_projection hb (psd_limit (hHS.sub (hL.add (hk.smul hM))) fun i =>
      projU_two_matrix_projection_bound (hq i) (hcl i) (hS i) (B i) (D i))

/-- The last diagonal of C − D is the replay's eighth-moment inequality. -/
theorem FinalAssembly.Replay.GramBounds.h8_le_h6 {a : FinalAssembly.Replay} {m : Fin 64 → ℝ}
    (h : a.GramBounds m) : m 55 ≤ m 9 :=
  sub_nonneg.mp (h.CD.diag_nonneg (i := 3))

end Assembly

end

end Paley.Higher

end
