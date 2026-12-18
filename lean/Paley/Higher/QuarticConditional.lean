/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.QuarticPermutations

import Mathlib.Tactic

/-!
Three conditional inner products for the returning column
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

local notation "yq" => ((1 : ℝ) / Real.sqrt (Fintype.card K : ℝ))

open SignedLines

open PairCert.Row15 Rows7To12ModelComparisonsPush

open Rows9And11And12OutlierSectorBridge

def returned (S : Finset (Option K)) (i j : Option K) :=
  signPair S i j * (U *ᵥ twoSign S i j)

def back (S : Finset (Option K)) (i : Option K) (z : Option K) :=
  𝔼 j ∈ S, returned S i j z

theorem back_dot (S : Finset (Option K)) (i : Option K) (v : Option K → ℝ) :
    back S i ⬝ᵥ v = 𝔼 j ∈ S, returned S i j ⬝ᵥ v := by
  simp only [dotProduct, back, expect_sum_comm, ← expect_mul]

theorem dot_back (S : Finset (Option K)) (i : Option K) (v : Option K → ℝ) :
    v ⬝ᵥ back S i = 𝔼 j ∈ S, v ⬝ᵥ returned S i j := by
  simp only [dotProduct, back, expect_sum_comm, ← mul_expect]

theorem dot_cond (hs : S.Nonempty) (i : Option K) (v : Option K → ℝ) :
    v ⬝ᵥ meanColumn S i = 𝔼 j ∈ S, v ⬝ᵥ twoSign S i j := by
  simp only [dotProduct, expect_sum_comm, ← mul_expect, conditional_column hs]

theorem dot_cond_U (hs : S.Nonempty) (i : Option K) (v : Option K → ℝ) :
    v ⬝ᵥ U *ᵥ meanColumn S i = 𝔼 j ∈ S, v ⬝ᵥ U *ᵥ twoSign S i j := by
  simp only [dotProduct, mulVec, expect_sum_comm, ← mul_expect, conditional_column hs]

include hq in
theorem signed_mul {i : Option K} (hi : i ∈ S) (j k z : Option K) :
    signPair S i j z * signPair S i k z = signPair S j k z := by
  by_cases hz : z ∈ S
  · simp [signPair, hz]
  simp only [signPair, ite_eq_right hz]
  linear_combination (C j z * C k z) *
    (projConfR_sq_eq_one_of_ne hq (ne_of_mem_of_not_mem hi hz))

include hq hc in
theorem back_adj (hs : S.Nonempty) :
    (𝔼 i ∈ S, back S i ⬝ᵥ U *ᵥ cliqueVec S) = altMean S := by
  rw [repeated_mean hs]
  refine expect_congr rfl fun i _ => ?_
  rw [back_dot]
  refine expect_congr rfl fun j _ => ?_
  rw [repeated, twoSign_mul hq hc, returned, twoSign_mul hq hc]
  refine sum_congr rfl fun z _ => ?_
  simp only [Pi.mul_apply]
  ring

theorem back_column (hs : S.Nonempty) :
    (𝔼 i ∈ S, back S i ⬝ᵥ U *ᵥ meanColumn S i) = fourMean S (fun a _ => a) := by
  rw [near_mean]
  refine expect_congr rfl fun i _ => ?_
  rw [back_dot]
  refine expect_congr rfl fun j _ => ?_
  rw [dot_cond_U hs]
  refine expect_congr rfl fun k _ => ?_
  rw [nearValue, middle, returned]
  refine sum_congr rfl fun z _ => ?_
  simp only [Pi.mul_apply]
  ring

include hq in
theorem back_self (S : Finset (Option K)) :
    (𝔼 i ∈ S, back S i ⬝ᵥ back S i) = fourMean S third := by
  rw [end_mean]
  refine expect_congr rfl fun i hi => ?_
  rw [back_dot]
  refine expect_congr rfl fun j _ => ?_
  rw [dot_back]
  refine expect_congr rfl fun k _ => ?_
  rw [endValue, middle, returned, returned]
  refine sum_congr rfl fun z _ => ?_
  simp only [Pi.mul_apply]
  rw [← signed_mul hq hi j k z]
  ring

include hq hc in
theorem back_interchange {i : Option K} (hi : i ∈ S) (j k : Option K) :
    returned S i j ⬝ᵥ twoSign S i k = common S j i k := by
  rw [common, twoSign_swap S j i, conf_swap hq, returned, twoSign_mul hq hc i k,
    twoSign_mul hq hc j k]
  refine sum_congr rfl fun z _ => ?_
  simp only [Pi.mul_apply]
  rw [← signed_mul hq hi j k z]
  ring

include hq hc in
theorem back_mean (hs : S.Nonempty) :
    (𝔼 i ∈ S, back S i ⬝ᵥ meanColumn S i) =
      𝔼 i ∈ S, meanColumn S i ⬝ᵥ U *ᵥ meanColumn S i := by
  conv_rhs =>
    arg 2; ext i
    rw [← conditional_edge hs]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun i hi => ?_
  rw [back_dot]
  refine expect_congr rfl fun j _ => ?_
  rw [dot_cond hs]
  exact expect_congr rfl fun k _ => back_interchange hq hc hi j k

end

end Paley.Higher.ResidualTree
