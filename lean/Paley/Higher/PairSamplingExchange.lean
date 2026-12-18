/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.PairSamplingRows
public import Paley.Higher.ExchangeTwoWeights

import Mathlib.Tactic

/-!
Bound the two anchor exchanges at the chosen center.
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

include hq hc hi hj hk in
theorem centered_entry :
    weightedEntry (conditionalD c S) i j k =
      if distinct i j k then
        (TwoCopies.mean S i j k + offsetD c S) * (1 / Real.sqrt S.card) else 0 := by
  rw [weightedEntry, pairProj, mulVec_diagonal, qPair_distinct hq hc hi hj hk,
    conditionalD_entry, cliqueVec, ite_eq_left hk]
  split
  · rename_i h
    have ht : (i,j,k) ∈ orderedTriples S :=
      mem_filter.mpr ⟨mem_product.mpr ⟨hi, mem_product.mpr ⟨hj,hk⟩⟩, h⟩
    rw [mean_shift c hq hc ht, one_mul]
  · exact zero_mul _

variable (ha : |c| ≤ 1)

include ha hq hc in
theorem centered_exchange (hs : S.Nonempty) (hv : FaceBound S) :
    Exchangeable S (conditionalD c S) where
  vanish _ _ _ _ x hx := by simp [conditionalD_entry, cliqueVec, hx]
  bound i _ j _ := by
    rw [conditionalD_norm]
    apply expect_le hs
    intro x _
    have h := abs_expect_le (fun k (_ : k ∈ S) => pairWeight_bound ha hv (i,j,x) k)
      (by norm_num)
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq (by norm_num)
  swaps i hi j hj x hx := by
    rw [centered_entry c hq hc hi hx hj, centered_entry c hq hc hi hj hx,
      centered_entry c hq hc hx hj hi, (mean_permute S i j x).1, (mean_permute S i j x).2]
    simp only [distinct]
    grind

include hq hc in
theorem exchange_zero (hn : 4 ≤ S.card) :
    |actual c S (exchange 0)| ≤ 23 * Real.sqrt (deleteSize S.card) := by
  have h := exchangeable_bound hq hc hn (base_exchange hq hc (card_pos.mp (by omega)))
  simp only [actual, ExchangeTree.exchange, map_sub, read_term]
  exact h

include ha hq hc in
theorem exchange_one (hn : 4 ≤ S.card) (hv : FaceBound S) :
    |actual c S (exchange 1)| ≤ 23 * Real.sqrt (deleteSize S.card) := by
  have h := exchangeable_bound hq hc hn (centered_exchange c hq hc ha (card_pos.mp (by omega)) hv)
  simp only [actual, ExchangeTree.exchange, map_sub, read_term]
  exact h

end

end Paley.Higher.PairSampling
