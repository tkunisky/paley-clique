/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.EnergyInteriorBound

import Mathlib.Tactic

/-!
Restoring the two exterior columns after the three deletions
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.EnergyPlan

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

open SignedLines

variable (P : EnergyPlan)

def columnCost (x r y : ℝ) :=
  18 * (9 * x^2 + 3 * x) + 2 * (P.c - (r - 4*y)) ^ 2

def cost (S : Finset (Option K)) := P.columnCost (S.card : ℝ)⁻¹ (TwoCopies.scale S) yq

omit [Field K] [DecidableEq K] in
theorem cost_main (S : Finset (Option K)) :
    P.cost S = 18 * (9 / (S.card : ℝ) ^ 2 + 3 / S.card) +
      2 * (P.c - ((S.card : ℝ) - 4) / Real.sqrt (Fintype.card K)) ^ 2 := by
  unfold cost columnCost TwoCopies.scale
  ring

include hq hc ht in
theorem shifted_point (u : Option K) :
    (weightB S T - P.shiftedWeight S T) u =
      (weightA S - weightA' S T) u * TwoCopies.face S T.1 T.2.1 T.2.2 u +
      weightA' S T u * (P.c - (n - 4) / Real.sqrt (Fintype.card K)) := by
  by_cases hu : u ∈ rest S T
  · simp only [Pi.sub_apply, shiftedWeight, weightA', weightA, weightB, hu, ite_true,
      VertexTest.shift, face_rest hq hc ht hu]
    ring
  · simp only [Pi.sub_apply, shiftedWeight, weightA', weightA, weightB, hu, ite_false]
    ring

include hq in
theorem clique_product_gap (s : Finset (Option K)) {a b a' b' w : Option K → ℝ}
    (ha : ∑ i ∈ S, (a - a') i ^ 2 ≤ P.cost S) (hb : ∑ i ∈ S, (b - b') i ^ 2 ≤ P.cost S)
    (ha' : ∑ i ∈ S, a' i ^ 2 ≤ 9) (hb' : ∑ i ∈ S, b i ^ 2 ≤ 9)
    (hw : ∀ i ∈ s, |w i| ≤ 2) :
    |(∑ i ∈ s, w i * (cliqueSum S a i * cliqueSum S b i)) -
      ∑ i ∈ s, w i * (cliqueSum S a' i * cliqueSum S b' i)| ≤
      12 * Real.sqrt (P.cost S) := by
  refine weighted_product_gap ?_ ?_ ((sum_sq_cliqueSum_le hq s _).trans ha')
    ((sum_sq_cliqueSum_le hq s _).trans hb') hw
  · simp only [cliqueSum_sub]
    exact (sum_sq_cliqueSum_le hq s _).trans ha
  · simp only [cliqueSum_sub]
    exact (sum_sq_cliqueSum_le hq s _).trans hb

variable (h : Regular S)

include ht h in
theorem weight_first_cost : ∑ u ∈ S, (weightA S - weightA' S T) u ^ 2 ≤ P.cost S := by
  refine (sum_sq_weightA_sub ht h.size).trans ?_
  rw [P.cost_main]
  linarith only [show 0 ≤ 9 / n ^ 2 + 3 / n by positivity,
    sq_nonneg (P.c - (n - 4) / Real.sqrt (Fintype.card K))]

include ht h in
theorem weight_second_cost : ∑ u ∈ S, (weightB S T - P.shiftedWeight S T) u ^ 2 ≤ P.cost S := by
  simp only [P.shifted_point h.modfour h.clique ht]
  refine (sum_le_sum fun u hu => shifted_square
    (abs_face_le h.modfour h.clique ht h.size h.small (h.face T ht) hu) _ _ _).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_sq_weightA' ht h.size, mul_one, P.cost_main]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (sum_sq_weightA_sub ht h.size)
    (by norm_num)) _

def vertexPrice (t : ℝ) := P.a + P.β * t

def outerPay (s a b : ℝ) :=
  P.vertexPrice s * (a*a) + (2 * P.x) * (a*b)

def repairedRow (S : Finset (Option K)) (T : Option K × Option K × Option K) :=
  ∑ z ∈ Sᶜ, P.outerPay (TwoCopies.outside T.1 T.2.1 T.2.2 z)
    (TwoCopies.weight S T.1 T.2.1 T.2.2 z) (cleanWeight' S T.1 T.2.1 T.2.2 z)

theorem price_bound {t : ℝ} (ht : |t| ≤ 2) : |P.vertexPrice t| ≤ 3 := P.price t ht

theorem cross_bound : |2 * P.x| ≤ 2 := P.cross

theorem outer_pay_le {s : ℝ} (hs : |s| ≤ 2) (a b : ℝ) :
    P.outerPay s a b ≤ P.energyAt s ![0, 0, a, b] := by
  refine le_trans (le_of_eq ?_) (P.outside s (abs_le.mp hs) a b)
  unfold outerPay vertexPrice
  ring

include hq ht in
theorem repaired_formula :
    P.repairedRow S T = ∑ z ∈ Sᶜ.filter (SignsAgree T),
      P.outerPay (C z T.1 * anchorV T z)
        (cliqueSum S (weightA S) z) (cliqueSum S (weightB S T) z) := by
  rw [repairedRow, sum_filter]
  refine sum_congr rfl fun z hz => ?_
  have hx := mem_compl.mp hz
  rw [cleanWeight'_of_distinct (anchors_mem ht).2, TwoCopies.weight, TwoCopies.weight']
  split_ifs with h
  · rw [mask_of_signsAgree hq hx ht h, one_mul, one_mul, extW_of_notMem hx,
      projU_mulVec_input, outside_of_signsAgree hq hx ht h]
    rfl
  · rw [mask_of_not_signsAgree hq hx ht h]
    simp [outerPay]

include h ht in
theorem exterior_triple :
    P.repairedRow S T ≤ P.outerEnergy S T + 30 * Real.sqrt (P.cost S) := by
  let s := Sᶜ.filter (SignsAgree T)
  have ha : ∑ i ∈ S, weightA S i ^ 2 ≤ 9 := by rw [sum_sq_weightA h.nonempty.card_pos]; norm_num
  have ha' : ∑ i ∈ S, weightA' S T i ^ 2 ≤ 9 := by rw [sum_sq_weightA' ht h.size]; norm_num
  have hb := sum_sq_weightB h.modfour h.clique ht h.size h.small (h.face T ht)
  have hm := (abs_le.mp (P.clique_product_gap h.modfour s
    (w := fun z => (2/3 : ℝ) * P.vertexPrice (C z T.1 * anchorV T z))
    (P.weight_first_cost ht h) (P.weight_first_cost ht h) ha' ha fun z hz => by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2/3)]
      linarith only [P.price_bound (h.agreed_vertex ht z hz)])).2
  simp only [mul_assoc (2/3 : ℝ), ← mul_sum] at hm
  have hx := (abs_le.mp (P.clique_product_gap h.modfour s (w := fun _ => 2 * P.x)
    (P.weight_first_cost ht h) (P.weight_second_cost ht h) ha' hb fun _ _ => P.cross_bound)).2
  rw [P.repaired_formula h.modfour ht, outerEnergy]
  refine le_trans (b := (∑ z ∈ s, P.outerPay (C z T.1 * anchorV T z)
    (cliqueSum S (weightA' S T) z) (cliqueSum S (P.shiftedWeight S T) z)) +
    30 * Real.sqrt (P.cost S)) ?_
      (add_le_add_left (sum_le_sum fun z hz => P.outer_pay_le (h.agreed_vertex ht z hz) _ _) _)
  simp only [outerPay, sum_add_distrib, s] at hm hx ⊢
  linarith only [hm, hx]

theorem price_estimate {s : ℝ} (hs : |s| ≤ 2) (a b : ℝ) :
    |P.outerPay s a b| ≤ 4 * a ^ 2 + b ^ 2 := by
  rw [outerPay]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul (2 * P.x)]
  refine (add_le_add (mul_le_mul_of_nonneg_right (P.price_bound hs) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right P.cross_bound (abs_nonneg _))).trans ?_
  rw [abs_mul a a, abs_mul a b]
  nlinarith only [sq_abs a, sq_abs b, sq_nonneg (|a| - |b|)]

include h in
theorem repaired_bound (ha : T ∈ S ×ˢ S ×ˢ S) :
    |P.repairedRow S T| ≤ 13 := by
  have hb := h.repaired_norm ha
  have he := h.outside T ha
  simp only [mem_product] at ha
  have hw := sum_sq_weight_le_one h.modfour ha.1 ha.2.1 ha.2.2
  rw [repairedRow]
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum fun z hz => P.price_estimate (he z hz) _ _).trans ?_)
  rw [sum_add_distrib, ← mul_sum]
  linarith only [hw, hb]

def outerMean (S : Finset (Option K)) := 𝔼 t ∈ orderedTriples S, P.outerEnergy S t

include h in
theorem repaired_le :
    cleanOuterRows S P.outerPay ≤ P.outerMean S + 30 * Real.sqrt (P.cost S) +
      3 / n * (13 + 13) := by
  have hr := (abs_le.mp (repeat_cost h.three (P.repairedRow S) (by norm_num)
    fun _ ht => P.repaired_bound h ht)).2
  have hm := expect_le_expect (s := orderedTriples S) fun _ ht => P.exterior_triple ht h
  rw [expect_add_distrib, expect_const (anchors_ne h.three)] at hm
  rw [cleanOuterRows, TwoCopies.marks, marks_eq_expect]
  change (𝔼 t ∈ S ×ˢ S ×ˢ S, P.repairedRow S t) ≤ _
  rw [outerMean]
  linarith only [hr, hm]

end

end Paley.Higher.EnergyPlan
