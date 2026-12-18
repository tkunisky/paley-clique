/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangeSymmetry

import Mathlib.Tactic

/-!
The two column weights used in the signed comparison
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

def distinct (i j x : Option K) := i ≠ j ∧ i ≠ x ∧ j ≠ x

instance (i j x : Option K) : Decidable (distinct i j x) := by
  unfold distinct
  infer_instance

include hq hc hi hj hk in
theorem qPair_distinct :
    qPair i j k = if distinct i j k then 1 else 0 := by
  by_cases h : i = k
  · simp [qPair, distinct, h, projConfR_diag hq]
  by_cases g : j = k
  · simp [qPair, distinct, g, projConfR_diag hq]
  simp [qPair, distinct, hc _ hi _ hk h, hc _ hj _ hk g, h, g]

include hq hc hi hj hk in
theorem base_entry :
    weightedEntry (fun _ _ => cliqueVec S) i j k =
      if distinct i j k then 1 / Real.sqrt S.card else 0 := by
  rw [weightedEntry, pairProj, mulVec_diagonal, qPair_distinct hq hc hi hj hk, cliqueVec,
    ite_eq_left hk]
  split <;> simp

include hq hc hi hj hk in
theorem centered_entry :
    weightedEntry (conditionalD c17 S) i j k =
      if distinct i j k then
        (TwoCopies.mean S i j k + offsetD S) * (1 / Real.sqrt S.card) else 0 := by
  rw [weightedEntry, pairProj, mulVec_diagonal, qPair_distinct hq hc hi hj hk,
    conditionalD_entry, cliqueVec, ite_eq_left hk]
  split
  · rename_i h
    have ht : (i,j,k) ∈ orderedTriples S :=
      mem_filter.mpr ⟨mem_product.mpr ⟨hi, mem_product.mpr ⟨hj,hk⟩⟩, h⟩
    rw [mean_shift hq hc ht, one_mul]
  · exact zero_mul _

theorem mean_permute (S : Finset (Option K)) (i j k : Option K) :
    TwoCopies.mean S i k j = TwoCopies.mean S i j k ∧
      TwoCopies.mean S k j i = TwoCopies.mean S i j k := by
  constructor <;> rw [mean_expand, mean_expand] <;> congr 2 <;>
    exact sum_congr rfl fun _ _ => by ring

include hq hc in
theorem base_exchange (hs : S.Nonempty) : Exchangeable S (fun _ _ => cliqueVec S) where
  vanish _ _ _ _ x hx := by simp [cliqueVec, hx]
  bound _ _ _ _ := by rw [dotProduct_cliqueVec_self hs]; norm_num
  swaps i hi j hj x hx := by
    rw [base_entry hq hc hi hx hj, base_entry hq hc hi hj hx, base_entry hq hc hx hj hi]
    simp only [distinct]
    grind

include hq hc in
theorem centered_exchange (hs : S.Nonempty) (hv : FaceBound S) :
    Exchangeable S (conditionalD c17 S) where
  vanish _ _ _ _ x hx := by simp [conditionalD_entry, cliqueVec, hx]
  bound i _ j _ := by
    have ha : |c17| ≤ 1 := by norm_num [c17, centerC]
    rw [conditionalD_norm]
    apply expect_le hs
    intro x _
    have h := abs_expect_le (fun k (_ : k ∈ S) => pairWeight_bound ha hv (i,j,x) k)
      (by norm_num)
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq (by norm_num)
  swaps i hi j hj x hx := by
    rw [centered_entry hq hc hi hx hj, centered_entry hq hc hi hj hx,
      centered_entry hq hc hx hj hi, (mean_permute S i j x).1, (mean_permute S i j x).2]
    simp only [distinct]
    grind

include hq hc in
theorem exchange_zero (hn : 4 ≤ S.card) :
    |actual S (exchange 0)| ≤ 23 * Real.sqrt (deleteSize S.card) := by
  have h := exchangeable_bound hq hc hn (base_exchange hq hc (card_pos.mp (by omega)))
  simp only [actual, exchange, map_sub, read_term]
  exact h

include hq hc in
theorem exchange_one (hn : 4 ≤ S.card) (hv : FaceBound S) :
    |actual S (exchange 1)| ≤ 23 * Real.sqrt (deleteSize S.card) := by
  have h := exchangeable_bound hq hc hn (centered_exchange hq hc (card_pos.mp (by omega)) hv)
  simp only [actual, exchange, map_sub, read_term]
  exact h

end

end Paley.Higher.ExchangeTree
