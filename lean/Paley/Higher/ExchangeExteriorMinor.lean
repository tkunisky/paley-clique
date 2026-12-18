/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangePowerBound

import Mathlib.Tactic

/-!
Retaining the full diagonal in the exterior two-by-two minor
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ExchangeTree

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

open PairCert.Row17 Rows7To12ModelComparisonsPush

open Rows9And11And12OutlierSectorBridge

open WideCert.Row17

open ResidualTree
open Row5FiniteFieldChart

variable {i j k : Option K}
variable (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)

local notation "n" => (S.card : ℝ)
local notation "bS" => cliqueVec S
local notation "ws" => (U *ᵥ cliqueVec S)

open Exterior FinalCliqueFiniteFieldChartConstruction FinalSlotIdentification
open FinalBoxBoundsAndExteriorReduction FinalExteriorDischarge FinalResidualBridge
open FinalChartCoreAndRoundingBridge

local notation "pK" => (Fintype.card K : ℝ)
local notation "Eₛ" => Sᶜ
local notation "fS" => cliqueBias K S
local notation "hS" => cliqueCorrH K S

def diagonalCost (b y r H H6 M2 : ℝ) :=
  ((1 - y ^ 2) * H + r ^ 2 * M2 - (b ^ 2 - y ^ 2) * H6) / 2 - r * y * H

def remainderCost (b x y H H6 r : ℝ) :=
  3 * b * (1 - x) * (H - (1 - b ^ 2) * x) - 3 * b * H +
    r * H6 + y * ((-4 + 3 * x) * H + (x - x ^ 2) * (1 - b ^ 2))

def retained (S : Finset (Option K)) (δ : ℝ) :=
  rankRemainder S (lowRows S δ) *
    diagonalCost (cliqueCp S) yq (TwoCopies.scale S) (fourthBias S) (H₆ S) (M₂ S)

include hq hc in
theorem retained_sq (hn : 2 ≤ S.card) (δ : ℝ) :
    cross S δ hS ^ 2 ≤ retained S δ := by
  have hs : S.Nonempty := card_pos.mp (by omega)
  have hps := sevenGram_posSemidef S δ (fun _ => 0)
  have h := sq_le_of_posSemidef hps 0 2
  rw [sevenGram_A_C'] at h
  have h₂ := h.trans (mul_le_mul_of_nonneg_right
    (sevenGram_A_A_le hq hn hc δ (fun _ => 0)) (hps.diag_nonneg (i := 2)))
  rw [sevenGram_C'_C' hq hs hc, moment_two hq hc hs, moment_three hq hc hs, moment_BB hq hs]
    at h₂
  refine h₂.trans_eq ?_
  rw [retained, diagonalCost, TwoCopies.scale, div_pow, div_pow,
    Real.sq_sqrt (show 0 ≤ pK by positivity), div_mul_div_comm, Real.mul_self_sqrt (by positivity)]
  ring

def exteriorFloor (S : Finset (Option K)) (δ : ℝ) :=
  remainderCost (cliqueCp S) (S.card : ℝ)⁻¹ yq (fourthBias S) (H₆ S) (TwoCopies.scale S) -
    δ * Real.sqrt (centeredFourthTotal K S / pK) - Real.sqrt (retained S δ)

include hq hc in
theorem centered_lower (hn : 2 ≤ S.card) {δ : ℝ} (hd : 0 < δ) :
    exteriorFloor S δ ≤ 4 * exteriorMeanModel S - 3 * (cliqueCp S * fourthBias S + Z S) := by
  have hs : S.Nonempty := card_pos.mp (by omega)
  have hminor : -Real.sqrt (retained S δ) ≤ cross S δ hS :=
    (abs_le.mp (Real.abs_le_sqrt (retained_sq hq hc hn δ))).1
  have hlin : extLinearTerm S univ = extLinearTerm S S + extLinearTerm S Eₛ := by
    simp only [extLinearTerm, ← mul_add, ← Finset.sum_add_distrib, Finset.sum_add_sum_compl]
  have hcubic := four_mul_extCubicTerm_eq hq hc hs δ
  have hlow := abs_low_cross_le hq hc hs hd.le
  dsimp only at hlow hcubic
  have hl := (abs_le.mp hlow).1
  rw [moment_two hq hc hs, moment_three hq hc hs, moment_one hq hs hc] at hcubic
  rw [exteriorFloor, remainderCost, exteriorMeanModel, hlin, extLinearTerm_clique_eq hq hc hs,
    extBiasMoment_eq_moment_two hs, moment_two hq hc hs, mul_add 4, mul_add 4,
    four_mul_extLinearTerm_compl_eq hs, trace_Z hq hc hs, hcubic, TwoCopies.scale]
  linarith only [hl, hminor]

end

end Paley.Higher.ExchangeTree
