/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row13DistinctMoments

import Mathlib.Tactic

/-!
Square-sum errors for the exterior columns and their weighted products.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.SignedLines

open Paley.FreeProb Paley.Quartet Paley.Spectral Paley.Tree
open CliqueFrameArithmeticBridge Row12TwoCopyOperatorBridge Row12FromOpenWordBridge
open Row12AndRows911BulkMomentsPush FiveFaceCliqueBridge
open Paley.Arithmetic Row5SineDiagonalization ChartToOpenPathComparison
open Filter Topology Matrix Finset
open scoped BigOperators

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {S : Finset (Option K)} {T : Option K × Option K × Option K}

open Row12IndependentMarkBridge Row12SpectralTailAndAnchorBridge AppendixAAdmissible

local notation "C" => projConfR K
local notation "U" => projU K

variable (hq : Fintype.card K % 4 = 1)
variable (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1)
variable (ht : T ∈ orderedTriples S)

open TwoCopiesRowLimitBridge Row12DistinctTripleRepair

local notation "n" => (S.card : ℝ)
local notation "yq" => ((1 : ℝ) / Real.sqrt (Fintype.card K : ℝ))

def columnCost (x r y : ℝ) :=
  18 * (9 * x^2 + 3 * x) + 2 * (row13C - (r - 4*y)) ^ 2

def cost (S : Finset (Option K)) := columnCost (S.card : ℝ)⁻¹ (TwoCopies.scale S) yq

omit [Field K] [DecidableEq K] in
theorem cost_main (S : Finset (Option K)) :
    cost S = 18 * (9 / (S.card : ℝ) ^ 2 + 3 / S.card) +
      2 * (row13C - ((S.card : ℝ) - 4) / Real.sqrt (Fintype.card K)) ^ 2 := by
  unfold cost columnCost TwoCopies.scale
  ring

include hq hc ht in
theorem shifted_point (u : Option K) :
    (weightB S T - shiftedWeight S T) u =
      (weightA S - weightA' S T) u * TwoCopies.face S T.1 T.2.1 T.2.2 u +
      weightA' S T u * (row13C - (n - 4) / Real.sqrt (Fintype.card K)) := by
  by_cases hu : u ∈ rest S T
  · simp only [Pi.sub_apply, shiftedWeight, weightA', weightA, weightB, hu, ite_true, shift,
      face_rest hq hc ht hu]
    ring
  · simp only [Pi.sub_apply, shiftedWeight, weightA', weightA, weightB, hu, ite_false]
    ring

theorem shifted_square {f : ℝ} (hf : |f| ≤ 3) (a b e : ℝ) :
    (a*f+b*e)^2 ≤ 18 * a^2 + 2 * e^2 * b^2 := by
  have h : f^2 ≤ 9 := by nlinarith [sq_abs f, abs_nonneg f]
  nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg a), sq_nonneg (a*f-b*e)]

namespace Regular

variable (h : Regular S)

include ht h in
theorem weight_first_cost : ∑ u ∈ S, (weightA S - weightA' S T) u ^ 2 ≤ cost S := by
  refine (sum_sq_weightA_sub ht h.size).trans ?_
  rw [cost_main]
  linarith only [show 0 ≤ 9 / n ^ 2 + 3 / n by positivity,
    sq_nonneg (row13C - (n - 4) / Real.sqrt (Fintype.card K))]

include ht h in
theorem weight_second_cost : ∑ u ∈ S, (weightB S T - shiftedWeight S T) u ^ 2 ≤ cost S := by
  simp only [shifted_point h.modfour h.clique ht]
  refine (sum_le_sum fun u hu => shifted_square
    (abs_face_le h.modfour h.clique ht h.size h.small (h.face T ht) hu) _ _ _).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_sq_weightA' ht h.size, mul_one, cost_main]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (sum_sq_weightA_sub ht h.size)
    (by norm_num)) _

end Regular

theorem weighted_product_small {ι : Type*} {s : Finset ι} {f g w : ι → ℝ} {e : ℝ}
    (hf : ∑ i ∈ s, f i ^ 2 ≤ e) (hg : ∑ i ∈ s, g i ^ 2 ≤ 9)
    (hw : ∀ i ∈ s, |w i| ≤ 2) :
    |∑ i ∈ s, f i * (w i * g i)| ≤ 6 * Real.sqrt e := by
  have he : 0 ≤ e := le_trans (by positivity) hf
  have h : ∑ i ∈ s, (w i * g i) ^ 2 ≤ 36 := by
    refine (sum_le_sum (g := fun i => 4 * g i ^ 2) fun i hi => ?_).trans ?_
    · rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      nlinarith only [hw i hi, sq_abs (w i), abs_nonneg (w i)]
    rw [← mul_sum]
    linarith only [hg]
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt he, mul_comm (6 ^ 2 : ℝ)]
  exact (sum_mul_sq_le_sq_mul_sq s f (fun i => w i * g i)).trans
    (mul_le_mul hf (by norm_num; exact h) (by positivity) he)

theorem weighted_product_gap {ι : Type*} {s : Finset ι} {a b a' b' w : ι → ℝ} {e : ℝ}
    (ha : ∑ i ∈ s, (a i - a' i) ^ 2 ≤ e) (hb : ∑ i ∈ s, (b i - b' i) ^ 2 ≤ e)
    (ha' : ∑ i ∈ s, a' i ^ 2 ≤ 9) (hb' : ∑ i ∈ s, b i ^ 2 ≤ 9)
    (hw : ∀ i ∈ s, |w i| ≤ 2) :
    |(∑ i ∈ s, w i * (a i * b i)) - ∑ i ∈ s, w i * (a' i * b' i)| ≤
      12 * Real.sqrt e := by
  have h₁ := weighted_product_small (f := fun i => a i - a' i) ha hb' hw
  have h₂ := weighted_product_small (f := fun i => b i - b' i) hb ha' hw
  rw [← sum_sub_distrib, sum_congr rfl (fun i _ => show
    w i * (a i * b i) - w i * (a' i * b' i) =
    (a i - a' i) * (w i * b i) + (b i - b' i) * (w i * a' i) by ring),
    sum_add_distrib]
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  linarith only

include hq in
theorem clique_product_gap (s : Finset (Option K)) {a b a' b' w : Option K → ℝ}
    (ha : ∑ i ∈ S, (a - a') i ^ 2 ≤ cost S) (hb : ∑ i ∈ S, (b - b') i ^ 2 ≤ cost S)
    (ha' : ∑ i ∈ S, a' i ^ 2 ≤ 9) (hb' : ∑ i ∈ S, b i ^ 2 ≤ 9)
    (hw : ∀ i ∈ s, |w i| ≤ 2) :
    |(∑ i ∈ s, w i * (cliqueSum S a i * cliqueSum S b i)) -
      ∑ i ∈ s, w i * (cliqueSum S a' i * cliqueSum S b' i)| ≤
      12 * Real.sqrt (cost S) := by
  refine weighted_product_gap ?_ ?_ ((sum_sq_cliqueSum_le hq s _).trans ha')
    ((sum_sq_cliqueSum_le hq s _).trans hb') hw
  · simp only [cliqueSum_sub]
    exact (sum_sq_cliqueSum_le hq s _).trans ha
  · simp only [cliqueSum_sub]
    exact (sum_sq_cliqueSum_le hq s _).trans hb

end

end Paley.Higher.SignedLines
