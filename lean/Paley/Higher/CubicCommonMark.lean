/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.CubicIndependentAnchors

import Mathlib.Tactic

/-!
Conditioning on the common mark

Each of the six edges has the same mean.
With the common anchor fixed the other two signs are independent.
Their conditional averages multiply the residual by the row bias.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.SignedLines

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

def twoSign (S : Finset (Option K)) (x y : Option K) (z : Option K) :=
  cliqueCp S * cliqueVec S z + C x z * C y z * extW S z

def common (S : Finset (Option K)) (a b c : Option K) :=
  twoSign S a b ⬝ᵥ U *ᵥ twoSign S a c

theorem twoSign_swap (S : Finset (Option K)) (x y : Option K) :
    twoSign S x y = twoSign S y x := by
  funext z
  rw [twoSign, twoSign, mul_comm (C x z)]

include hq in
theorem conf_swap (x y : Option K → ℝ) : x ⬝ᵥ U *ᵥ y = y ⬝ᵥ U *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, (projU_isSymm hq).eq, dotProduct_comm]

include hq in
theorem six_reduce (S : Finset (Option K)) (x y z : Option K) :
    sixEdges (fullColumn S (x,y,z)) =
      2 * (common S x y z + common S y x z + common S z x y) := by
  have ha : fullColumn S (x,y,z) 0 = twoSign S y z := rfl
  have hb : fullColumn S (x,y,z) 1 = twoSign S x z := rfl
  have hd : fullColumn S (x,y,z) 2 = twoSign S x y := rfl
  simp (config := { decide := true }) only [sixEdges, Fin.sum_univ_three, ha, hb, hd, common,
    ite_true, ite_false, zero_add, add_zero]
  rw [twoSign_swap S y x, twoSign_swap S z x, twoSign_swap S z y,
    conf_swap hq (twoSign S y z) (twoSign S x z),
    conf_swap hq (twoSign S y z) (twoSign S x y),
    conf_swap hq (twoSign S x z) (twoSign S x y)]
  ring

omit [Field K] [Fintype K] [DecidableEq K] in
theorem three_means (S : Finset (Option K)) (f : Option K → Option K → Option K → ℝ) :
    (𝔼 x ∈ S, 𝔼 y ∈ S, 𝔼 z ∈ S, 2 * (f x y z + f y x z + f z x y)) =
      6 * (𝔼 x ∈ S, 𝔼 y ∈ S, 𝔼 z ∈ S, f x y z) := by
  simp only [← mul_expect, expect_add_distrib]
  rw [expect_comm S S (fun x y => 𝔼 z ∈ S, f y x z)]
  have he :
      (𝔼 x ∈ S, 𝔼 y ∈ S, 𝔼 z ∈ S, f z x y) =
        𝔼 z ∈ S, 𝔼 x ∈ S, 𝔼 y ∈ S, f z x y := by
    conv_lhs => arg 2; ext x; rw [expect_comm]
    rw [expect_comm]
  rw [he]
  ring

def bias (S : Finset (Option K)) (z : Option K) := 𝔼 b ∈ S, C b z

def residualSign (S : Finset (Option K)) (a : Option K) (z : Option K) :=
  C a z * bias S z * extW S z

def meanColumn (S : Finset (Option K)) (a : Option K) :=
  cliqueCp S • cliqueVec S + residualSign S a

theorem conditional_column (hs : S.Nonempty) (a z : Option K) :
    (𝔼 b ∈ S, twoSign S a b z) = meanColumn S a z := by
  simp only [meanColumn, Pi.add_apply, Pi.smul_apply, smul_eq_mul, residualSign, bias,
    twoSign, expect_add_distrib, expect_const hs, ← expect_mul, ← mul_expect]

theorem conditional_edge (hs : S.Nonempty) (a : Option K) :
    (𝔼 b ∈ S, 𝔼 c ∈ S, common S a b c) = meanColumn S a ⬝ᵥ U *ᵥ meanColumn S a := by
  simp only [common, dotProduct, mulVec, Finset.mul_sum, expect_sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun t _ => ?_
  simp only [← mul_expect, ← expect_mul, conditional_column hs]

include hq in
theorem independent_reduce (hs : S.Nonempty) :
    independentCubic S = 6 * 𝔼 a ∈ S, meanColumn S a ⬝ᵥ U *ᵥ meanColumn S a := by
  rw [independentCubic, ← marks_eq_expect S (fun x y z => sixEdges (fullColumn S (x,y,z)))]
  simp_rw [six_reduce hq, three_means, conditional_edge hs]

include hq in
theorem bias_signSum (S : Finset (Option K)) (z : Option K) :
    bias S z = cliqueSignSum K S z / S.card := by
  simp only [bias, expect_eq_sum_div_card, cliqueSignSum, projConfR_symm hq _ z]

def fourthBias (S : Finset (Option K)) :=
  ∑ z, (bias S z * extW S z)^2

include hq hc in
theorem bias_exact (hs : S.Nonempty) :
    fourthBias S = TwoCopies.scale S * TwoCopies.first S := by
  have hn : (0 : ℝ) < S.card := Nat.cast_pos.mpr hs.card_pos
  have hp : (0 : ℝ) < Fintype.card K := by positivity
  rw [← TwoCopies.bias_eq hs, fourthBias, extBiasMoment,
    ← sum_subset (subset_univ Sᶜ), sum_div]
  · refine sum_congr rfl fun z hz => ?_
    rw [bias_signSum hq, TwoCopies.residual hz]
    field_simp
    rw [Real.sq_sqrt hn.le, Real.sq_sqrt hp.le]
    ring
  · intro z _ hz
    rw [extW_eq_zero_on_clique hq hc (not_not.mp (mt mem_compl.mpr hz)), mul_zero, zero_pow]
    decide

include hq hc in
theorem residual_orthogonal (a : Option K) :
    residualSign S a ⬝ᵥ cliqueVec S = 0 := by
  refine sum_eq_zero fun z _ => ?_
  by_cases hz : z ∈ S
  · simp [residualSign, extW_eq_zero_on_clique hq hc hz]
  · simp [cliqueVec, hz]

include hq hc in
theorem residual_norm {a : Option K} (ha : a ∈ S) :
    residualSign S a ⬝ᵥ residualSign S a = fourthBias S := by
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : z ∈ S
  · simp [residualSign, extW_eq_zero_on_clique hq hc hz]
  rw [← sq, residualSign, mul_assoc, mul_pow,
    projConfR_sq_eq_one_of_ne hq (ne_of_mem_of_not_mem ha hz), one_mul]

theorem residual_cross (S : Finset (Option K)) :
    (𝔼 a ∈ S, residualSign S a ⬝ᵥ extW S) = fourthBias S := by
  rw [fourthBias]
  simp only [dotProduct, residualSign, expect_sum_comm, ← expect_mul, bias]
  exact sum_congr rfl fun z _ => by ring

end

end Paley.Higher.SignedLines
