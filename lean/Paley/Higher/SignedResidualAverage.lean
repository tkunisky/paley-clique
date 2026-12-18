/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.SignedResidualCollisions

import Mathlib.Tactic

/-!
The independent signed response separates into linear and cubic terms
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

include hq in
theorem signedRow_eq (i j k z : Option K) :
    signedRow z i j k =
      ∑ u, U z u * ((C u i * C u j * (C z k * C u k) +
        (C z i * C u i) * (C z j * C u j) * (C z k * C u k)) / 2) := by
  rw [signedRow, quartetV, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [projConfR_symm hq i u, projConfR_symm hq j u, projConfR_symm hq k u,
    projU, Matrix.smul_apply, smul_eq_mul]
  ring

include hq in
theorem signedRow_average (S : Finset (Option K)) (z : Option K) :
    (𝔼 i ∈ S, 𝔼 j ∈ S, 𝔼 k ∈ S, signedRow z i j k) =
      ∑ u, U z u * ((cliqueCorrH K S z u * (cliqueSignSum K S u / S.card) ^ 2 +
        cliqueCorrH K S z u ^ 3) / 2) := by
  simp only [signedRow_eq hq, expect_sum_comm, ← mul_expect, ← expect_div,
    expect_add_distrib, ← expect_mul]
  refine sum_congr rfl fun u _ => ?_
  simp only [expect_eq_sum_div_card, cliqueCorrH, cliqueSignSum]
  ring

include hq in
theorem signedRow_mean (S : Finset (Option K)) :
    fromRows S signedRow = 2 / 3 * extLinearTerm S univ + 2 * extCubicTerm K S Sᶜ := by
  simp only [fromRows, signedRow_average hq, extLinearTerm, extCubicTerm, sum_div,
    Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  rw [TwoCopies.residual hz, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _)]
  refine sum_congr rfl fun u _ => ?_
  simp only [projU, Matrix.smul_apply, smul_eq_mul]
  ring

include hq in
theorem linear_exterior (S : Finset (Option K)) (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) :
    4/3 * extLinearTerm S Sᶜ = Z S := by
  have he (i : Option K) :
      residualSign S i ⬝ᵥ U *ᵥ residualSign S i =
      ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, residualSign S i z * (U z u * residualSign S i u) := by
    have hw (z : Option K) (_ : z ∈ univ) (hz : z ∉ Sᶜ) : residualSign S i z = 0 := by
      have h : z ∈ S := by simpa using hz
      rw [residualSign, extW_eq_zero_on_clique hq hc h, mul_zero]
    rw [dotProduct, ← sum_subset (subset_univ Sᶜ) (fun z h hz => by rw [hw z h hz, zero_mul])]
    refine sum_congr rfl fun z _ => ?_
    rw [mulVec, dotProduct, Finset.mul_sum,
      ← sum_subset (subset_univ Sᶜ) (fun u h hu => by rw [hw u h hu, mul_zero, mul_zero])]
  simp only [Z, he, expect_sum_comm, extLinearTerm, Finset.mul_sum]
  refine sum_congr rfl fun z hz => sum_congr rfl fun u hu => ?_
  have e (i : Option K) :
      residualSign S i z * (U z u * residualSign S i u) =
      (bias S z * extW S z * U z u * bias S u * extW S u) * (C z i * C u i) := by
    rw [residualSign, residualSign, projConfR_symm hq i z, projConfR_symm hq i u]
    ring
  simp_rw [e]
  rw [← mul_expect, expect_eq_sum_div_card, bias_signSum hq, bias_signSum hq,
    TwoCopies.residual hz, TwoCopies.residual hu, cliqueCorrH]
  ring_nf
  simp only [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

include hq hc in
theorem linear_clique_le (hs : S.Nonempty) :
    4/3 * extLinearTerm S S ≤ cliqueCp S * fourthBias S := by
  have hn : (1 : ℝ) ≤ S.card := by exact_mod_cast hs.card_pos
  have cp : 0 ≤ cliqueCp S := div_nonneg (sub_nonneg.mpr hn) (by positivity)
  have hi : 0 ≤ 1 - (S.card : ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hn)
  have hf : 0 ≤ fourthBias S := sum_nonneg fun _ _ => sq_nonneg _
  have hu : 0 ≤ 1 - cliqueCp S ^ 2 := by
    rw [← dotProduct_extW_self hq hc hs]
    exact Quartet.dotProduct_self_nonneg _
  rw [extLinearTerm_clique_eq hq hc hs, TwoCopies.bias_eq hs, ← bias_exact hq hc hs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right cp (sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg S.card)))) hf)
  linarith only [mul_nonneg (mul_nonneg cp hi) (mul_nonneg hu
    (inv_nonneg.mpr (Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card)))]

include hq hc in
theorem signed_lower (hn : 3 ≤ S.card) :
    idealResponse S (exteriorMeanModel S) ≤ PairExpr.signed.responseMean S := by
  have hs : S.Nonempty := card_pos.mp (by omega)
  have h : extLinearTerm S univ = extLinearTerm S S + extLinearTerm S Sᶜ := by
    simp only [extLinearTerm, ← mul_add, ← sum_add_distrib, sum_add_sum_compl]
  refine le_trans ?_ (collision_lower hq hc hn)
  rw [signedRow_mean hq, idealResponse, exteriorMeanModel, h]
  linarith only [linear_clique_le hq hc hs, linear_exterior hq S hc]

end

end Paley.Higher.ResidualTree
