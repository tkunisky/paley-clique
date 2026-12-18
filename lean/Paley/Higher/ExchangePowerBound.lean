/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangeExteriorMoments

import Mathlib.Tactic

/-!
Control of the weighted residual by the exterior fourth moment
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

include hq hc in
theorem part_residual (i j z : Option K) : part S Eₛ i j z = residual S i j z := by
  rw [Exterior.part, residual, mulVec, dotProduct, ← sum_subset (subset_univ Eₛ) (by
    intro u _ hu
    rw [extW_eq_zero_on_clique hq hc (by simpa using hu), mul_zero, mul_zero])]
  refine sum_congr rfl fun u _ => ?_
  rw [(projU_isSymm hq).apply, projConfR_symm hq i u, projConfR_symm hq j u]
  ring

include hq hc hi hj in
theorem remainder_sq {z : Option K} (hz : z ∈ Eₛ) :
    4 * (remainder S i j z * remainder S i j z) ≤ biasSq S z * part S Eₛ i j z ^ 2 := by
  rw [part_residual hq hc, biasSq, ← bias_eq hq, ← sq]
  simp only [remainder, hold, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, exteriorTail,
    mem_compl.mp hz, ↓reduceIte]
  rcases keep_cases hq hi hj z with e|e
  · rw [e, zero_mul]
    simpa only [zero_pow two_ne_zero, mul_zero] using
      mul_nonneg (sq_nonneg (bias S z)) (sq_nonneg (residual S i j z))
  · rw [e, one_mul, mul_pow, mul_pow, mul_pow,
      projConfR_sq_eq_one_of_ne hq (ne_of_mem_of_not_mem hi (mem_compl.mp hz))]
    exact le_of_eq (by ring)

theorem rr_nonneg (S : Finset (Option K)) : 0 ≤ rr S :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => Quartet.dotProduct_self_nonneg _

include hq hc in
theorem rr_control : 4 * rr S ≤ P₀ S := by
  simp only [rr, ← along_remainder S, along, expect_sum_comm, Finset.mul_sum, P₀,
    powerRow, mul_expect]
  exact sum_le_sum fun _ hz => expect_le_expect fun _ hi => expect_le_expect fun _ hj =>
    remainder_sq hq hc hi hj hz

theorem P₀_sq (hs : S.Nonempty) :
    P₀ S ^ 2 ≤ moment S 2 * (pK / n * ∑ z, powerRow S Eₛ z ^ 2) := by
  have hn : 0 < n := Nat.cast_pos.mpr hs.card_pos
  have hp : 0 < pK := by positivity
  have he := sum_mul_sq_le_sq_mul_sq Eₛ (biasSq S) (powerRow S Eₛ)
  refine he.trans ?_
  rw [Exterior.moment, mul_mul_mul_comm, show n / pK * (pK / n) = 1 by field_simp, one_mul]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ Eₛ) (fun _ _ _ => sq_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _)

def powerBound (S : Finset (Option K)) (δ : ℝ) :=
  (1 + Real.sqrt δ) ^ 3 * (fourthCap S (lowRows S δ) * moment S 2 +
    Real.sqrt δ * fourthCap S ∅)

include hq hc in
theorem rr_sq_le (hn : 2 ≤ S.card) {δ : ℝ} (hd : 0 < δ) :
    (4 * rr S) ^ 2 ≤ moment S 2 * powerBound S δ := by
  have hs : S.Nonempty := card_pos.mp (by omega)
  exact (pow_le_pow_left₀ (mul_nonneg (by norm_num) (rr_nonneg S))
    (rr_control hq hc) 2).trans ((P₀_sq hs).trans
      (mul_le_mul_of_nonneg_left (row_cut hq hn hc hd) (FinalCliqueChartBridge.moment_nonneg hq _)))

end

end Paley.Higher.ExchangeTree
