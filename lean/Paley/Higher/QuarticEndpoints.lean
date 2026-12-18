/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.QuarticProjective

import Mathlib.Tactic

/-!
The middle mask at the three omitted anchors

For the two fourth-order paths used here, every mark is an endpoint
of at least one outer mask. At its own endpoint the corresponding
column is exactly the normalized clique indicator. This avoids an
entrywise character-sum estimate at unmarked points.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ResidualTree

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

local notation "n" => (S.card : ℝ)
local notation "yq" => ((1 : ℝ) / Real.sqrt (Fintype.card K : ℝ))

open SignedLines

open PairCert.Row15 Rows7To12ModelComparisonsPush

open Rows9And11And12OutlierSectorBridge

def signPair (S : Finset (Option K)) (i j : Option K) (z : Option K) :=
  if z ∈ S then (1 : ℝ) else C i z * C j z

def filled (S : Finset (Option K)) (t : Option K × Option K × Option K)
    (a : Fin 3) (z : Option K) :=
  if z ∈ S then (1 : ℝ) else pairSign t a z

theorem signPair_swap (S : Finset (Option K)) (i j : Option K) :
    signPair S i j = signPair S j i := by
  funext z
  simp only [signPair, mul_comm]

include hq hc in
theorem twoSign_mul (i j : Option K) :
    twoSign S i j = signPair S i j * (U *ᵥ cliqueVec S) := by
  funext z
  by_cases hz : z ∈ S
  · simp [twoSign, signPair, hz, extW_eq_zero_on_clique hq hc hz,
      projU_cliqueVec_on_clique hq hc hz]
  · simp [twoSign, signPair, hz, extW, cliqueVec]

include hq in
theorem filled_sq (ha : T ∈ S ×ˢ S ×ˢ S) (d : Fin 3) (z : Option K) :
    filled S T d z ^ 2 = 1 := by
  rw [filled]
  split
  · norm_num
  · rename_i hz
    obtain ⟨a,b,c⟩ : T.1 ∈ S ∧ T.2.1 ∈ S ∧ T.2.2 ∈ S := by simpa only [mem_product] using ha
    exact (mask_away hq (ne_of_mem_of_not_mem a hz).symm (ne_of_mem_of_not_mem b hz).symm
      (ne_of_mem_of_not_mem c hz).symm d).2

include hq hc ht in
theorem filled_away (d : Fin 3) (z : Option K)
    (h₀ : z ≠ T.1) (h₁ : z ≠ T.2.1) (h₂ : z ≠ T.2.2) :
    filled S T d z = anchorMask T d z := by
  rw [filled, (mask_away hq h₀ h₁ h₂ d).1]
  split
  · rename_i hz
    obtain ⟨⟨h0,h1,h2⟩,_⟩ := anchors_mem ht
    fin_cases d <;> simp [pairSign, hc _ h0 _ hz h₀.symm, hc _ h1 _ hz h₁.symm,
      hc _ h2 _ hz h₂.symm]
  · rfl

include hq hc in
theorem at_mark {i j : Option K} (hi : i ∈ S) (hj : j ∈ S) :
    (U *ᵥ twoSign S i j) i = 1 / Real.sqrt S.card := by
  have e : (U *ᵥ twoSign S i j) i =
      cliqueCp S * (U *ᵥ cliqueVec S) i + (U *ᵥ extW S) j := by
    simp only [mulVec, dotProduct, Finset.mul_sum, ← sum_add_distrib, twoSign]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_add, mul_left_comm]
    congr 1
    by_cases hz : z ∈ S
    · simp [extW_eq_zero_on_clique hq hc hz]
    simp only [projU, Matrix.smul_apply, smul_eq_mul]
    have h := projConfR_sq_eq_one_of_ne hq (ne_of_mem_of_not_mem hi hz)
    linear_combination (yq * C j z * extW S z) * h
  rw [e, extW, Matrix.mulVec_sub, mulVec_mulVec, projU_mul_self hq, one_mulVec,
    Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    projU_cliqueVec_on_clique hq hc hi, projU_cliqueVec_on_clique hq hc hj]
  simp [cliqueVec, hi, hj]

def marked (T : Option K × Option K × Option K) (i : Fin 3) :=
  ![T.1,T.2.1,T.2.2] i

include hq hc ht in
theorem own_mark (a k : Fin 3) (hne : a ≠ k) :
    (U *ᵥ fullColumn S T a) (marked T k) = 1 / Real.sqrt S.card := by
  obtain ⟨⟨x,y,z⟩,_⟩ := anchors_mem ht
  have h (i j : Option K) (hi : i ∈ S) (hj : j ∈ S) :
      (U *ᵥ twoSign S i j) j = 1 / Real.sqrt S.card := by
    rw [twoSign_swap]
    exact at_mark hq hc hj hi
  fin_cases a <;> fin_cases k
  · exact (hne rfl).elim
  · exact at_mark hq hc y z
  · exact h _ _ y z
  · exact at_mark hq hc x z
  · exact (hne rfl).elim
  · exact h _ _ x z
  · exact at_mark hq hc x y
  · exact h _ _ x y
  · exact (hne rfl).elim

end

end Paley.Higher.ResidualTree
