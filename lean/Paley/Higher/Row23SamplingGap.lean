/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row23DualCancellation
public import Paley.Higher.PairExteriorFloors
public import Paley.Higher.ExchangeSamplingGap

import Mathlib.Tactic

/-!
The finite lower estimate for the signed cubic certificate.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.RadialTree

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

local notation "yq" => ((1 : ℝ) / Real.sqrt (Fintype.card K : ℝ))

open SignedLines

open Rows7To12ModelComparisonsPush Rows9And11And12OutlierSectorBridge
open ExchangeTree
open PairCert.Row23 WideCert.Row23
open ResidualTree Row5FiniteFieldChart
open Exterior FinalCliqueFiniteFieldChartConstruction FinalSlotIdentification
open FinalBoxBoundsAndExteriorReduction FinalExteriorDischarge FinalResidualBridge
open FinalChartCoreAndRoundingBridge
local notation "n" => (S.card : ℝ)

include ht in
theorem mark_gap (h : Regular S) :
    markMean S T ^ 2 ≤ SignedLines.pairShift c23 S T ^ 2 + 14 * |PairSampling.offsetD c23 S| := by
  refine (mean_gap (d := PairSampling.offsetD c23 S) (h.mean T (orderedTriples_subset ht))).trans ?_
  refine add_le_add_left ?_ _
  rw [markMean, ← PairSampling.mean_shift c23 h.modfour h.clique ht, pairWeight_average ht
      c23 h.size, mul_pow]
  have hs : 0 < n := Nat.cast_pos.mpr h.nonempty.card_pos
  have he : ((rest S T).card : ℝ) / S.card ≤ 1 :=
    (div_le_one hs).mpr (Nat.cast_le.mpr (card_le_card rest_subset))
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by positivity) he)

def sampleGap (S : Finset (Option K)) :=
  3 / (S.card : ℝ) * (49 + 49) + 14 * |PairSampling.offsetD c23 S|

theorem sample_bound (h : Regular S) : TwoCopies.second S - pairJ c23 S ≤ sampleGap S := by
  have he := expect_le_expect (s := orderedTriples S) fun _ ht => mark_gap ht h
  rw [expect_add_distrib, expect_const (anchors_ne h.three), ← pairJ, ← jUnique] at he
  unfold sampleGap
  linarith only [he, (abs_le.mp h.j_gap).2]

theorem am_nonneg : 0 ≤ am := by norm_num [am, chargeC]

theorem total_pos : 0 < total23 := by norm_num [total23, totalB]

theorem theta23_eq : 6 * θ23 = (chargeZ : ℝ) + 2 * γ23 - 3 / 4 * total23 := by
  norm_num [θ23, theta, chargeZ, γ23, shiftG, total23, totalB]

def finiteDrift (S : Finset (Option K)) :=
  gramDrift (cliqueCp S) (TwoCopies.scale S) (fourthBias S) (M₁ S) (M₂ S)
    (H₆ S) (Vfull S 3 2) (Vfull S 4 2)

include hq hc in
theorem cost_bound (hs : S.Nonempty) :
    expense S + tailFee * (fourthBias S / 2 - rr S) ≤
      gramTarget (observedData S) + finiteDrift S :=
  (expense_le hq hc hs).trans_eq (cancellation _ _ _)

def priceCorrection (S : Finset (Option K)) :=
  α23 * c23 * M₂ S - (α23 + total23 / 4) * c23 * H₆ S

def movement (S : Finset (Option K)) :=
  4 * exteriorMeanModel S - 3 * (cliqueCp S * fourthBias S + Z S)

include hq hc in
theorem cost_identity (hs : S.Nonempty) :
    value S + expense S - gramTarget (observedData S) =
      plan.net S - am * (TwoCopies.second S - pairJ c23 S) + priceCorrection S +
        total23 / 4 * movement S - β23 * exteriorMeanModel S := by
  simp only [value, contrastValue, idealResponse, gramTarget, observedData, Jm,
    EnergyPlan.net, plan, show vertex.c = c23 from rfl, priceCorrection, movement, am,
    a₀, rate, b₁, cubic_eq hq hc hs,
    ← bias_exact hq hc hs]
  linear_combination Z S * theta23_eq - exteriorMeanModel S * total_eq

def overall (S : Finset (Option K)) :=
  (plan.adjustment S + β23 * exteriorMeanModel S) - priceCorrection S -
    total23 / 4 * exteriorFloor S (canonCutoff S) +
    tailFee * (powerCap S - fourthBias S / 2) + am * sampleGap S + finiteDrift S

theorem finite_balance (h : Regular S) {ε : ℝ} (he : plan.StableInside S ε) :
    ε ≤ value S + overall S := by
  have hδ : 0 < canonCutoff S := by
    have hn : 0 < n := Nat.cast_pos.mpr h.nonempty.card_pos
    unfold canonCutoff
    positivity
  have hs : 2 ≤ S.card := le_trans (by decide) h.size
  have hlow : exteriorFloor S (canonCutoff S) ≤ movement S :=
    centered_lower h.modfour h.clique hs hδ
  have hhi : rr S ≤ powerCap S := by
    rw [powerCap, le_div_iff₀' (by norm_num : (0 : ℝ) < 4)]
    exact Real.le_sqrt_of_sq_le (rr_sq_le h.modfour h.clique hs hδ)
  unfold overall
  linarith only [plan.balance h he, cost_bound h.modfour h.clique h.nonempty,
    cost_identity h.modfour h.clique h.nonempty,
    mul_le_mul_of_nonneg_left hhi tailFee_pos.le,
    mul_le_mul_of_nonneg_left hlow (div_nonneg total_pos.le (by norm_num : (0 : ℝ) ≤ 4)),
    mul_le_mul_of_nonneg_left (sample_bound h) am_nonneg]

end

end Paley.Higher.RadialTree
