/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ProductPairErrors

import Mathlib.Tactic

/-!
Complete the square against the eight vectors in the real clique chart.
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

def testRows (S : Finset (Option K)) (i j : Option K) (p : Fin 7 → PairWord) :=
  fun a => pairImage S i j (p (WideCert.slot a))

include hq hc hi hj in
theorem price_base (hn : 3 ≤ S.card) (p : PairWord) :
    pairImage S i j p ⬝ᵥ project S i j 0 = observed c S i j 0 p := by
  rw [read_project hq hc hi hj hn, at_base]
  have he (u : Option K) : columns S u 0 = cliqueVec S := rfl
  rw [he i, he j, add_self_div_two]

include hq hc hi hj in
theorem price_step (hn : 4 ≤ S.card) (p : PairWord) :
    pairImage S i j p ⬝ᵥ project S i j 1 ≤
      observed c S i j 0 (.cross .adj p) + missing S.card p := by
  have hn' : 3 ≤ S.card := by omega
  rw [read_project hq hc hi hj hn', adjoint_base c hq hc hi hj hn', missing]
  change (pairImage S i j p ⬝ᵥ U *ᵥ cliqueVec S + pairImage S i j p ⬝ᵥ U *ᵥ cliqueVec S) / 2 ≤ _
  rw [add_self_div_two]
  linarith only [(abs_le.mp (defect_bound hq hc hi hj hn p)).2]

def signalLoss (S : Finset (Option K)) (p : Fin 7 → PairWord) :=
  responseCosts c S.card (cliqueCp S) (TwoCopies.scale S) (offsetD c S) p

include hq hc hi hj in
theorem first_eta (hn : 4 ≤ S.card) (p : PairWord) :
    pairImage S i j p ⬝ᵥ project S i j 2 ≤
      readAt (observed c S i j) (ProductPairs.first c p) + p.linearError c S.card (cliqueCp S) := by
  rw [read_eta hq hc hi hj (by omega)]
  exact first_bound c hq hc hi hj hn p

include hq hc hi hj in
theorem second_eta (hn : 4 ≤ S.card) (p : PairWord) :
    pairImage S i j p ⬝ᵥ project S i j 3 ≤
      readAt (observed c S i j) (ProductPairs.first c (.cross .adj p)) +
        (PairWord.adj.cross p).linearError c S.card (cliqueCp S) := by
  have h := first_bound c hq hc hi hj hn (.cross .adj p)
  rw [adjoint_eta hq hc hi hj (by omega)] at h
  rw [read_project hq hc hi hj (by omega)]
  exact h

include hq hc hi hj in
theorem price_weight (hn : 3 ≤ S.card) (p : PairWord) :
    pairImage S i j p ⬝ᵥ bMean S i j ≤ observed c S i j 1 p + centering (offsetD c S) p := by
  rw [at_weight c hq hc hi hj hn, centering]
  linarith only [(abs_le.mp
    (signed_estimate (a := offsetD c S) (base_bound hq hc hi hj hn p))).1]

include hq hc hi hj in
theorem signal_bound (hn : 4 ≤ S.card) (hm : SmallMeans S) (p : Fin 7 → PairWord) :
    (∑ a, targets S i j a ⬝ᵥ testRows S i j p a) ≤
      readAt (observed c S i j) (signals c p) + signalLoss c S p := by
  have he : (∑ a, targets S i j a ⬝ᵥ testRows S i j p a) =
      pairImage S i j (p 0) ⬝ᵥ bMean S i j +
        pairImage S i j (p 1) ⬝ᵥ project S i j 2 +
        pairImage S i j (p 2) ⬝ᵥ project S i j 0 +
        pairImage S i j (p 3) ⬝ᵥ project S i j 1 +
        pairImage S i j (p 4) ⬝ᵥ project S i j 2 +
        pairImage S i j (p 5) ⬝ᵥ project S i j 3 +
        pairImage S i j (p 6) ⬝ᵥ project S i j 4 +
        pairImage S i j (p 6) ⬝ᵥ remainder S i j := by
    simp only [dotProduct_comm (targets S i j _), Fin.sum_univ_succ, univ_eq_empty,
      sum_empty, add_zero, add_assoc]
    rfl
  rw [he]
  simp only [signals, map_add, read_term, signalLoss, responseCosts]
  have hn' : 3 ≤ S.card := by omega
  linarith only [price_weight c hq hc hi hj hn' (p 0), first_eta c hq hc hi hj hn (p 1),
    price_base c hq hc hi hj hn' (p 2), price_step c hq hc hi hj hn (p 3),
    first_eta c hq hc hi hj hn (p 4), second_eta c hq hc hi hj hn (p 5),
    last_bound c hq hc hi hj hn hm (p 6)]

include hq in
theorem cost_eval (S : Finset (Option K)) (i j : Option K) (M : Square 8)
    (p : Fin 7 → PairWord) :
    readAt (observed c S i j) (cost M p) = WideCert.form M⁻¹ (testRows S i j p) := by
  simp only [ProductPairs.cost, WideCert.form, map_sum, map_smul, smul_eq_mul, read_term,
    testRows]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  exact congrArg (M⁻¹ a b * ·) (PairWord.cross_dot hq i j (p (WideCert.slot a))
    (p (WideCert.slot b)) (cliqueVec S) (cliqueVec S))

include hq hc hi hj in
theorem pair_lower (hn : 4 ≤ S.card) (hm : SmallMeans S) {M : Square 8} (hM : M.PosDef)
    (p : Fin 7 → PairWord) :
    0 ≤ readAt (observed c S i j) (price M c p) + WideCert.form M (targets S i j) +
      2 * signalLoss c S p := by
  have h := WideCert.complete_square hM (testRows S i j p) (targets S i j)
  rw [ProductPairs.price, map_add, map_smul, smul_eq_mul, cost_eval c hq]
  linarith only [h, signal_bound c hq hc hi hj hn hm p]

end

end Paley.Higher.ProductPairs
