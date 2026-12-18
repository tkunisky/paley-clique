/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ProductPairAdjoints

import Mathlib.Tactic

/-!
Exact expressions for the responses with one and two adjacency steps.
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
theorem twice_formula (hn : 3 ≤ S.card) (p : PairWord) :
    let v := pairImage S i j p
    8 * observed c S i j 3 p =
      v ⬝ᵥ cliqueVec S + v ⬝ᵥ image S i j + v ⬝ᵥ U *ᵥ meanColumn S i +
      v ⬝ᵥ U *ᵥ meanColumn S j + v ⬝ᵥ cliqueVec S +
      v ⬝ᵥ (avgSign S i * image S i j) + v ⬝ᵥ back S i + v ⬝ᵥ back S j := by
  intro v
  rw [observed_last]
  simp only [dotProduct, expect_sum_comm, ← mul_expect, Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : pairImage S i j p z = 0
  · simp [v, hz]
  rw [mul_left_comm, twice_mean_entry hq hc hi hj (picked hq hc hi hj hn p z hz),
    Pi.mul_apply]
  unfold v
  ring

include hq hc hi hj in
theorem once_formula (hn : 3 ≤ S.card) (p : PairWord) :
    let v := pairImage S i j p
    2 * observed c S i j 2 p = v ⬝ᵥ U *ᵥ cliqueVec S + v ⬝ᵥ meanColumn S i := by
  intro v
  rw [observed_first, mean_X_dot ⟨i,hi⟩, pairImage_project hq hc hi hj hn,
    pairImage_project hq hc hi hj hn, pairResid, pairImage_project hq hc hi hj hn,
    meanColumn, dotProduct_add, dotProduct_smul, smul_eq_mul, add_assoc]

include hq hc hi hj in
theorem first_formula (hn : 3 ≤ S.card) (p : PairWord) :
    readAt (observed c S i j) (ProductPairs.first c p) =
      pairImage S i j p ⬝ᵥ residualSign S i + defect S i j p +
        (cliqueCp S - c) * (pairImage S i j p ⬝ᵥ cliqueVec S) := by
  rw [ProductPairs.first, map_sub, map_sub, map_smul, map_smul, read_term,
    read_term, read_term,
    smul_eq_mul, smul_eq_mul, once_formula c hq hc hi hj hn,
    adjoint_base c hq hc hi hj hn,
    at_base c, meanColumn, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

include hq hc hi hj in
theorem last_formula (hn : 3 ≤ S.card) (p : PairWord) :
    let v := pairImage S i j p
    readAt (observed c S i j) (ProductPairs.last c p) =
      v ⬝ᵥ project S i j 4 + v ⬝ᵥ remainder S i j +
        (2 * cliqueCp S - c/2) * defect S i j p +
        (cliqueCp S - c)/2 * (v ⬝ᵥ meanColumn S i) +
        (TwoCopies.scale S - c)/2 * (v ⬝ᵥ bMean S i j) -
        c/2 * offsetD c S * (v ⬝ᵥ cliqueVec S) := by
  dsimp only
  have h := twice_formula c hq hc hi hj hn p
  dsimp only at h
  rw [tail_split hq hc] at h
  have g := once_formula c hq hc hi hj hn p
  have f := once_formula c hq hc hi hj hn (.cross .adj p)
  dsimp only at g f
  rw [adjoint_step hq hc hi hj hn,
    meanColumn, dotProduct_add, dotProduct_smul,
    smul_eq_mul, adjoint_eta hq hc hi hj hn,
    ← at_base c S i j (.cross .adj p), adjoint_base c hq hc hi hj hn] at f
  simp only [ProductPairs.last,
    map_sub, map_add, map_smul, read_term, smul_eq_mul,
    adjoint_base c hq hc hi hj hn, at_base c S i j p,
    at_weight c hq hc hi hj hn, read_project hq hc hi hj hn,
    remainder, read_hold hq hc hi hj hn, dotProduct_smul,
    show ∀ u, columns S u 4 = ResidualTree.back S u from fun u => rfl]
  simp only [meanColumn, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul,
    smul_eq_mul] at g h ⊢
  linear_combination h / 2 - f - c / 2 * g

end

end Paley.Higher.ProductPairs
