/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ProductPairSampling
public import Paley.Higher.PairSamplingPrice

import Mathlib.Tactic

/-!
Support after the two marked indices are restored.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ProductPairs

open Paley.FreeProb Paley.Quartet Paley.Spectral Paley.Tree
open CliqueFrameArithmeticBridge Row12TwoCopyOperatorBridge Row12FromOpenWordBridge
open Row12AndRows911BulkMomentsPush FiveFaceCliqueBridge
open Paley.Arithmetic Row5SineDiagonalization ChartToOpenPathComparison
open Filter Topology Matrix Finset
open SignedLines
open scoped BigOperators
open Paley.Arithmetic AppendixAAdmissible AppendixAL2 AppendixAMellinStep
open MellinByConference MellinByConference.Curve.Convolution
open MellinByConference.Curve.Convolution.Vertex
open Row5RuleAndCenterClosing
open scoped Matrix
open AmalgamatedCentering Row10AndRow7OpenWordBridge Row5PunctureAndRuleCombinatorics
open FourAxis (Combo times promote runCombo)
open Row5SineSpaceModel Rows7To12FromOpenWordCascadePush Rows9And11And12OutlierSectorBridge
open Rows7To12ModelComparisonsPush
open TwoCopiesRowLimitBridge Row12DistinctTripleRepair
open ResidualTree Paley.Tree.Cholesky

noncomputable section

variable (c : ℝ)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {S : Finset (Option K)} {T : Option K × Option K × Option K}

open Row12IndependentMarkBridge Row12SpectralTailAndAnchorBridge AppendixAAdmissible

local notation "C" => projConfR K
local notation "U" => projU K

variable (hq : Fintype.card K % 4 = 1)
variable (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1)
variable (ht : T ∈ orderedTriples S)

open Row5DetAndAltOpenPaths Row5FiniteFieldChart

open ExchangeTree
open PairSampling (offsetD mean_shift)

variable {i j : Option K} (hi : i ∈ S) (hj : j ∈ S)

include hq hc hi hj in
theorem picked (hn : 3 ≤ S.card) (p : PairWord) (z : Option K)
    (he : pairImage S i j p z ≠ 0) : qPair i j z ≠ 0 := by
  have h : pairProj i j *ᵥ pairImage S i j p = pairImage S i j p := by
    rw [pairImage, mulVec_mulVec, (p.on_pair hq hc hi hj hn).2.1]
  intro hz
  apply he
  rw [← h, pairProj, mulVec_diagonal, hz, zero_mul]

include hq hc hi hj in
theorem read_hold (hn : 3 ≤ S.card) (p : PairWord) (v : Option K → ℝ) :
    pairImage S i j p ⬝ᵥ hold S i j v = pairImage S i j p ⬝ᵥ v := by
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : pairImage S i j p z = 0
  · rw [hz, zero_mul, zero_mul]
  rw [hold, Pi.mul_apply, keep_picked S (picked hq hc hi hj hn p z hz), one_mul]

include hq hc hi hj in
theorem read_project (hn : 3 ≤ S.card) (p : PairWord) (a : Fin 5) :
    pairImage S i j p ⬝ᵥ project S i j a =
      (pairImage S i j p ⬝ᵥ columns S i a + pairImage S i j p ⬝ᵥ columns S j a) / 2 := by
  rw [project, read_hold hq hc hi hj hn, dotProduct_smul, smul_eq_mul, dotProduct_add]
  ring

include hq hc hi hj in
theorem read_eta (hn : 3 ≤ S.card) (p : PairWord) :
    pairImage S i j p ⬝ᵥ project S i j 2 = pairImage S i j p ⬝ᵥ residualSign S i := by
  rw [project, read_hold hq hc hi hj hn]
  change pairImage S i j p ⬝ᵥ ((1/2 : ℝ) • (residualSign S i + residualSign S j)) = _
  rw [← hold_eta hq hc hi, read_hold hq hc hi hj hn]

include hq hc hi hj in
theorem conditional_picked (hn : 3 ≤ S.card) (p : PairWord) :
    pairImage S i j p ⬝ᵥ conditionalD c S i j =
      pairImage S i j p ⬝ᵥ bMean S i j + offsetD c S * (pairImage S i j p ⬝ᵥ cliqueVec S) := by
  simp only [dotProduct, Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  by_cases he : pairImage S i j p z = 0
  · simp [he]
  rw [conditionalD_entry, bMean, Pi.mul_apply]
  by_cases hz : z ∈ S
  · have hs := picked hq hc hi hj hn p z he
    have hg : i ≠ j ∧ C i z * C j z = 1 := by
      by_contra e
      exact hs (ite_eq_right e)
    have h₀ : i ≠ z := by
      rintro rfl
      simp [projConfR_diag hq] at hg
    have h₁ : j ≠ z := by
      rintro rfl
      simp [projConfR_diag hq] at hg
    have ht : (i,j,z) ∈ orderedTriples S := mem_filter.mpr
      ⟨mem_product.mpr ⟨hi, mem_product.mpr ⟨hj,hz⟩⟩, hg.1,h₀,h₁⟩
    rw [mean_shift c hq hc ht]
    ring
  simp [cliqueVec, hz]

theorem at_base (S : Finset (Option K)) (i j : Option K) (p : PairWord) :
    observed c S i j 0 p = pairImage S i j p ⬝ᵥ cliqueVec S := dotProduct_comm _ _

include hq hc hi hj in
theorem at_weight (hn : 3 ≤ S.card) (p : PairWord) :
    observed c S i j 1 p = pairImage S i j p ⬝ᵥ bMean S i j +
      offsetD c S * (pairImage S i j p ⬝ᵥ cliqueVec S) := by
  change conditionalD c S i j ⬝ᵥ pairImage S i j p = _
  rw [dotProduct_comm,
    conditional_picked c hq hc hi hj hn]

end

end Paley.Higher.ProductPairs
