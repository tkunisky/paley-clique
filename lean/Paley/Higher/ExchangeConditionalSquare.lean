/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangePairProjection

import Mathlib.Tactic

/-!
The fourth input after conditioning on the pair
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

include hq hc hi hj hk in
theorem twice_entry {z : Option K} (hz : qPair i j z ≠ 0) :
    8 * twice S (i,j,k) z =
      cliqueVec S z + image S i j z + image S i k z + image S j k z +
      cliqueVec S z + signPair S i k z * image S i j z + returned S i k z +
      returned S j k z := by
  have h := keep_picked S hz
  have h₀ : signPair S i j z = 1 := by unfold keep at h; linarith
  have e := keep_sign hq hi hj k z
  rw [h, one_mul, one_mul] at e
  have h₁ : signPair S i k z * cliqueVec S z = cliqueVec S z := by
    by_cases g : z ∈ S <;> simp [cliqueVec, signPair, g]
  have f := congrFun (step_expand hq hc hi hj hk) z
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at f
  have g := pad_expand hq hi hj hk (U *ᵥ once S (i,j,k)) z
  rw [h₀, ← e] at g
  change _ = _ + signPair S j k z * image S j k z
  rw [← e]
  change _ = _ + signPair S i k z * image S i k z + _
  unfold twice
  linear_combination 2 * g + (1 + signPair S i k z) * f + h₁

include hq hc hi hj in
theorem twice_mean_entry {z : Option K} (hz : qPair i j z ≠ 0) :
    8 * (𝔼 k ∈ S, twice S (i,j,k) z) =
      cliqueVec S z + image S i j z + (U *ᵥ meanColumn S i) z +
      (U *ᵥ meanColumn S j) z + cliqueVec S z + avgSign S i z * image S i j z +
      back S i z + back S j z := by
  have hs : S.Nonempty := ⟨i,hi⟩
  have he (a : Option K) :
      (𝔼 k ∈ S, image S a k z) = (U *ᵥ meanColumn S a) z := by
    simp only [image, mulVec, dotProduct, expect_sum_comm, ← mul_expect, conditional_column hs]
  rw [mul_expect, expect_congr rfl (fun k hk => twice_entry hq hc hi hj hk hz)]
  simp only [expect_add_distrib, expect_const hs, he, ← expect_mul, sign_mean hs, ResidualTree.back]

include hq hc hi hj in
theorem twice_formula (hn : 3 ≤ S.card) (p : PairExpr) :
    let v := pairImage S i j p
    8 * observed S i j 3 p =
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
theorem once_formula (hn : 3 ≤ S.card) (p : PairExpr) :
    let v := pairImage S i j p
    2 * observed S i j 2 p = v ⬝ᵥ U *ᵥ cliqueVec S + v ⬝ᵥ meanColumn S i := by
  intro v
  rw [observed_first, mean_X_dot ⟨i,hi⟩, pairImage_project hq hc hi hj hn,
    pairImage_project hq hc hi hj hn, pairResid, pairImage_project hq hc hi hj hn,
    meanColumn, dotProduct_add, dotProduct_smul, smul_eq_mul, add_assoc]

end

end Paley.Higher.ExchangeTree
