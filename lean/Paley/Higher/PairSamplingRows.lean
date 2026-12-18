/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.PairSampling
public import Paley.Higher.PairSamplingCenter
public import Paley.Higher.ExchangeEightRows

import Mathlib.Tactic

/-!
Identify the centered and residual rows for arbitrary center.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.PairSampling

open Paley.FreeProb Paley.Quartet Paley.Spectral Paley.Tree
open CliqueFrameArithmeticBridge Row12TwoCopyOperatorBridge Row12FromOpenWordBridge
open Row12AndRows911BulkMomentsPush FiveFaceCliqueBridge
open Paley.Arithmetic Row5SineDiagonalization ChartToOpenPathComparison
open Filter Topology Matrix Finset
open scoped BigOperators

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

open TwoCopiesRowLimitBridge Row12DistinctTripleRepair

local notation "yq" => ((1 : ℝ) / Real.sqrt (Fintype.card K : ℝ))

open SignedLines

open Rows7To12ModelComparisonsPush Rows9And11And12OutlierSectorBridge
open ExchangeTree
open ResidualTree Row5FiniteFieldChart
variable {i j k : Option K}
variable (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)

theorem observed0 (p : PairExpr) :
    observed c S i j 0 p = ExchangeTree.observed S i j 0 p := rfl

theorem observed2 (p : PairExpr) :
    observed c S i j 2 p = ExchangeTree.observed S i j 2 p := rfl

theorem observed3 (p : PairExpr) :
    observed c S i j 3 p = ExchangeTree.observed S i j 3 p := rfl

theorem at_base (S : Finset (Option K)) (i j : Option K) (p : PairExpr) :
    observed c S i j 0 p = pairImage S i j p ⬝ᵥ cliqueVec S := dotProduct_comm _ _

include hq hc hi hj in
theorem at_weight (hn : 3 ≤ S.card) (p : PairExpr) :
    observed c S i j 1 p = pairImage S i j p ⬝ᵥ bMean S i j +
      offsetD c S * (pairImage S i j p ⬝ᵥ cliqueVec S) := by
  change conditionalD c S i j ⬝ᵥ pairImage S i j p = _
  rw [dotProduct_comm,
    conditional_picked c hq hc hi hj hn]

include hq hc hi hj in
theorem first_formula (hn : 3 ≤ S.card) (p : PairExpr) :
    readAt (observed c S i j) (ExchangeTree.first c p) =
      pairImage S i j p ⬝ᵥ residualSign S i + defect S i j p +
        (cliqueCp S - c) * (pairImage S i j p ⬝ᵥ cliqueVec S) := by
  rw [ExchangeTree.first, map_sub, map_sub, map_smul, map_smul, read_term,
    read_term, read_term,
    smul_eq_mul, smul_eq_mul, observed0, observed0, observed2, once_formula hq hc hi hj hn,
    adjoint_base hq hc hi hj hn,
    ExchangeTree.at_base, meanColumn, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

include hq hc hi hj in
theorem last_formula (hn : 3 ≤ S.card) (p : PairExpr) :
    let v := pairImage S i j p
    readAt (observed c S i j) (ExchangeTree.last c p) =
      v ⬝ᵥ project S i j 4 + v ⬝ᵥ remainder S i j +
        (2 * cliqueCp S - c/2) * defect S i j p +
        (cliqueCp S - c)/2 * (v ⬝ᵥ meanColumn S i) +
        (TwoCopies.scale S - c)/2 * (v ⬝ᵥ bMean S i j) -
        c/2 * offsetD c S * (v ⬝ᵥ cliqueVec S) := by
  dsimp only
  have h := twice_formula hq hc hi hj hn p
  dsimp only at h
  rw [tail_split hq hc] at h
  have g := once_formula hq hc hi hj hn p
  have f := once_formula hq hc hi hj hn (.cross .adj p)
  dsimp only at g f
  rw [adjoint_step hq hc hi hj hn,
    meanColumn, dotProduct_add, dotProduct_smul,
    smul_eq_mul, adjoint_eta hq hc hi hj hn,
    ← ExchangeTree.at_base S i j (.cross .adj p), adjoint_base hq hc hi hj hn] at f
  simp only [ExchangeTree.last,
    map_sub, map_add, map_smul, read_term, smul_eq_mul,
    observed0, observed2, observed3, ExchangeTree.at_base, adjoint_base hq hc hi hj hn,
    at_weight c hq hc hi hj hn, read_project hq hc hi hj hn,
    remainder, read_hold hq hc hi hj hn, dotProduct_smul,
    show ∀ u, columns S u 4 = ResidualTree.back S u from fun u => rfl]
  simp only [meanColumn, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul,
    smul_eq_mul] at g h ⊢
  linear_combination h / 2 - f - c / 2 * g

end

end Paley.Higher.PairSampling
