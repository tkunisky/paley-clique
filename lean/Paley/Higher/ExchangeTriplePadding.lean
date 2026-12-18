/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangeTripleEmbedding
public import Paley.Higher.QuarticPermutations
import Mathlib.Tactic

/-!
Keeping the three marks in the two conference steps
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

def pad (S : Finset (Option K)) (T : Option K × Option K × Option K)
    (v : Option K → ℝ) (z : Option K) :=
  if z ∈ S ∨ inTriple T z then v z else 0

def once (S : Finset (Option K)) (T : Option K × Option K × Option K) :=
  pad S T (U *ᵥ cliqueVec S)

def twice (S : Finset (Option K)) (T : Option K × Option K × Option K) :=
  pad S T (U *ᵥ once S T)

theorem pad_le (S : Finset (Option K)) (T : Option K × Option K × Option K)
    (v : Option K → ℝ) : pad S T v ⬝ᵥ pad S T v ≤ v ⬝ᵥ v := by
  refine sum_le_sum fun z _ => ?_
  unfold pad
  split
  · exact le_rfl
  · simpa using mul_self_nonneg (v z)

theorem select_le (T : Option K × Option K × Option K) (v : Option K → ℝ) :
    selectTriple T v ⬝ᵥ selectTriple T v ≤ v ⬝ᵥ v := by
  refine sum_le_sum fun z _ => ?_
  unfold selectTriple
  split
  · exact le_rfl
  · simpa using mul_self_nonneg (v z)

include hq in
theorem once_norm (hs : S.Nonempty) (T : Option K × Option K × Option K) :
    once S T ⬝ᵥ once S T ≤ 1 :=
  (pad_le _ _ _).trans_eq
    ((dotProduct_projU_mulVec hq _ _).trans (dotProduct_cliqueVec_self hs))

include hq in
theorem twice_norm (hs : S.Nonempty) (T : Option K × Option K × Option K) :
    twice S T ⬝ᵥ twice S T ≤ 1 :=
  (pad_le _ _ _).trans ((dotProduct_projU_mulVec hq _ _).le.trans (once_norm hq hs T))

include hq hc ht in
theorem cutSquare_norm (hn : 4 ≤ S.card) : cutSquare S T ⬝ᵥ cutSquare S T ≤ 1 :=
  (select_le _ _).trans ((dotProduct_projU_mulVec hq _ _).le.trans (cutX_bound hq hc ht hn))

include hq hc ht in
theorem once_gap (hn : 4 ≤ S.card) :
    let v := once S T - cutX S T
    v ⬝ᵥ v ≤ 2 * deleteSize S.card := by
  intro v
  let d := cliqueVec S - cliqueVec (rest S T)
  have he : (U *ᵥ d) ⬝ᵥ (U *ᵥ d) + d ⬝ᵥ d ≤ 2 * deleteSize S.card := by
    rw [dotProduct_projU_mulVec hq, ← two_mul]
    exact mul_le_mul_of_nonneg_left (clique_gap ht hn) (by norm_num)
  refine le_trans ?_ he
  rw [dotProduct, dotProduct, dotProduct, ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  by_cases hz : inTriple T z
  · refine le_add_of_le_of_nonneg ?_ (mul_self_nonneg _)
    simp [v, d, once, pad, cutX, selectTriple, hz, mulVec_sub]
  by_cases hm : z ∈ S
  · have ha := mt (rest_inTriple hc ht) hz
    have hcp : cliqueCp S ^ 2 ≤ 1 := sub_nonneg.mp (by
      rw [← dotProduct_extW_self hq hc ⟨z,hm⟩]
      exact Quartet.dotProduct_self_nonneg _)
    refine le_add_of_nonneg_of_le (mul_self_nonneg _) ?_
    simp only [v, d, Pi.sub_apply, once, pad, hm, true_or, ↓reduceIte, cutX, selectTriple, hz,
      sub_zero, projU_cliqueVec_on_clique hq hc hm,
      show cliqueVec (rest S T) z = 0 by simp [cliqueVec, ha]]
    rw [← sq, mul_pow, ← sq]
    exact mul_le_of_le_one_left (sq_nonneg _) hcp
  have he : v z = 0 := by simp [v, once, pad, cutX, selectTriple, hz, hm]
  rw [he, mul_zero]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

end

end Paley.Higher.ExchangeTree
