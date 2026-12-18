/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangeResponseErrors

import Mathlib.Tactic

/-!
The completed square for the actual pair multipliers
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

def testRows (S : Finset (Option K)) (i j : Option K) (p : Fin 7 → PairExpr) :=
  fun a => pairImage S i j (p (WideCert.slot a))

def signalLoss (S : Finset (Option K)) (p : Fin 7 → PairExpr) :=
  responseCosts S.card (cliqueCp S) (TwoCopies.scale S) (offsetD S) p

include hq hc hi hj in
theorem first_eta (hn : 4 ≤ S.card) (p : PairExpr) :
    pairImage S i j p ⬝ᵥ project S i j 2 ≤
      readAt (observed S i j) (first c17 p) + p.linearError c17 S.card (cliqueCp S) := by
  rw [read_eta hq hc hi hj (by omega)]
  exact first_bound hq hc hi hj hn p

include hq hc hi hj in
theorem second_eta (hn : 4 ≤ S.card) (p : PairExpr) :
    pairImage S i j p ⬝ᵥ project S i j 3 ≤
      readAt (observed S i j) (first c17 (.cross .adj p)) +
        (PairExpr.adj.cross p).linearError c17 S.card (cliqueCp S) := by
  have h := first_bound hq hc hi hj hn (.cross .adj p)
  rw [adjoint_eta hq hc hi hj (by omega)] at h
  rw [read_project hq hc hi hj (by omega)]
  exact h

include hq hc hi hj in
theorem price_base (hn : 3 ≤ S.card) (p : PairExpr) :
    pairImage S i j p ⬝ᵥ project S i j 0 = observed S i j 0 p := by
  rw [read_project hq hc hi hj hn, at_base]
  have he (u : Option K) : columns S u 0 = cliqueVec S := rfl
  rw [he i, he j, add_self_div_two]

include hq hc hi hj in
theorem price_step (hn : 4 ≤ S.card) (p : PairExpr) :
    pairImage S i j p ⬝ᵥ project S i j 1 ≤
      observed S i j 0 (.cross .adj p) + missing S.card p := by
  have hn' : 3 ≤ S.card := by omega
  rw [read_project hq hc hi hj hn', adjoint_base hq hc hi hj hn', missing]
  change (pairImage S i j p ⬝ᵥ U *ᵥ cliqueVec S + pairImage S i j p ⬝ᵥ U *ᵥ cliqueVec S) / 2 ≤ _
  rw [add_self_div_two]
  linarith only [(abs_le.mp (defect_bound hq hc hi hj hn p)).2]

include hq hc hi hj in
theorem price_weight (hn : 3 ≤ S.card) (p : PairExpr) :
    pairImage S i j p ⬝ᵥ bMean S i j ≤ observed S i j 1 p + centering (offsetD S) p := by
  rw [at_weight hq hc hi hj hn, centering]
  linarith only [(abs_le.mp
    (signed_estimate (a := offsetD S) (base_bound hq hc hi hj hn p))).1]

include hq hc hi hj in
theorem signal_bound (hn : 4 ≤ S.card) (hm : SmallMeans S) (p : Fin 7 → PairExpr) :
    (∑ a, targets S i j a ⬝ᵥ testRows S i j p a) ≤
      readAt (observed S i j) (signals c17 p) + signalLoss S p := by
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
  linarith only [price_weight hq hc hi hj hn' (p 0), first_eta hq hc hi hj hn (p 1),
    price_base hq hc hi hj hn' (p 2), price_step hq hc hi hj hn (p 3),
    first_eta hq hc hi hj hn (p 4), second_eta hq hc hi hj hn (p 5),
    last_bound hq hc hi hj hn hm (p 6)]

include hq in
theorem cost_eval (S : Finset (Option K)) (i j : Option K) (M : Square 8)
    (p : Fin 7 → PairExpr) :
    readAt (observed S i j) (cost M p) = WideCert.form M⁻¹ (testRows S i j p) := by
  simp only [cost, WideCert.form, map_sum, map_smul, smul_eq_mul, read_term, testRows]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  exact congrArg (M⁻¹ a b * ·) (PairExpr.cross_dot hq i j (p (WideCert.slot a))
    (p (WideCert.slot b)) (cliqueVec S) (cliqueVec S))

include hq hc hi hj in
theorem pair_lower (hn : 4 ≤ S.card) (hm : SmallMeans S) {M : Square 8} (hM : M.PosDef)
    (p : Fin 7 → PairExpr) :
    0 ≤ readAt (observed S i j) (price M c17 p) + WideCert.form M (targets S i j) +
      2 * signalLoss S p := by
  have h := WideCert.complete_square hM (testRows S i j p) (targets S i j)
  rw [price, map_add, map_smul, smul_eq_mul, cost_eval hq]
  linarith only [h, signal_bound hq hc hi hj hn hm p]

end

end Paley.Higher.ExchangeTree
