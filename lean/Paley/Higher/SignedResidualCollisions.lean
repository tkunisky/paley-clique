/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.SignedResidualExpansion

import Mathlib.Tactic

/-!
When the three marks collide, the signed terms have a favorable total

For each exterior point with sign sum s the sum restored by removing
collisions is (n(n-3) + 2s²) / √q before averaging.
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

variable {i j k z : Option K}
variable (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hz : z ∈ Sᶜ)

include hq in
theorem same_pair (i j z : Option K) (hjz : j ≠ z) :
    quartetV K i i z j = -(yq * C j i * C z i) := by
  have e : ∑ u, C i u * C i u * C z u * C j u = -(C j i * C z i) := by
    rw [← add_sum_erase univ _ (mem_univ i)]
    simp only [projConfR_diag hq, zero_mul, zero_add]
    have h (u : Option K) (hu : u ∈ univ.erase i) :
        C i u * C i u * C z u * C j u = C j u * C z u := by
      rw [← sq, projConfR_sq_eq_one_of_ne hq (mem_erase.mp hu).1.symm, one_mul, mul_comm]
    rw [sum_congr rfl h]
    have a := sum_projConfR_mul hq j z
    rw [ite_eq_right hjz, ← add_sum_erase univ _ (mem_univ i)] at a
    linarith
  rw [quartetV, e]
  ring

include hq hc hi hk hz in
theorem same_row :
    cutRow z i i k - signedRow z i i k =
      yq * (C z i * C z k - if i = k then 1 else 0) := by
  have h := projConfR_sq_eq_one_of_ne hq (ne_of_mem_of_not_mem hi (mem_compl.mp hz)).symm
  simp only [cutRow, ne_eq, not_true_eq_false, false_and, ite_false, signedRow, ← sq, h,
    same_pair hq i k z (ne_of_mem_of_not_mem hk (mem_compl.mp hz))]
  by_cases hik : i = k
  · subst k
    rw [projConfR_diag hq, ite_eq_left rfl, ← sq, h]
    ring
  · rw [ite_eq_right hik, hc _ hk _ hi (Ne.symm hik)]
    ring

include hq hc hi hj hk hz in
theorem different_rows (hij : i ≠ j) :
    cutRow z i j k - signedRow z i j k =
      yq * ((1 + C z i * C z j) / 2) *
        ((if i = k then 1 else 0) + (if j = k then 1 else 0)) := by
  by_cases hik : i = k
  · subst k
    have e : quartetV K i j z i = quartetV K i i z j := by
      unfold quartetV
      congr 1
      exact sum_congr rfl fun u _ => by ring
    have h := projConfR_sq_eq_one_of_ne hq (ne_of_mem_of_not_mem hi (mem_compl.mp hz)).symm
    simp only [cutRow, ne_eq, hij.symm, not_true_eq_false, false_and, and_false, ite_true,
      ite_false, signedRow, e, same_pair hq i j z (ne_of_mem_of_not_mem hj (mem_compl.mp hz)),
      hc _ hj _ hi hij.symm]
    linear_combination yq * ((1 + C z i * C z j) / 2) * h
  by_cases hjk : j = k
  · subst k
    have e : quartetV K i j z j = quartetV K j j z i := by
      unfold quartetV
      congr 1
      exact sum_congr rfl fun u _ => by ring
    have h := projConfR_sq_eq_one_of_ne hq (ne_of_mem_of_not_mem hj (mem_compl.mp hz)).symm
    simp only [cutRow, ne_eq, hij, not_true_eq_false, and_false, ite_true, ite_false,
      signedRow, e, same_pair hq j i z (ne_of_mem_of_not_mem hi (mem_compl.mp hz)),
      hc _ hi _ hj hij]
    linear_combination yq * ((1 + C z i * C z j) / 2) * h
  simp [cutRow, hij, hik, hjk]

include hq hc hi hj hz in
theorem row_delta :
    (∑ k ∈ S, (cutRow z i j k - signedRow z i j k)) =
      yq * (1 + C z i * C z j + if i = j then C z i * cliqueSignSum K S z - 3 else 0) := by
  by_cases hij : i = j
  · subst j
    rw [sum_congr rfl (fun _ hk => same_row hq hc hi hk hz), ← Finset.mul_sum,
      sum_sub_distrib, ← Finset.mul_sum, sum_ite_eq, ite_eq_left hi, ite_eq_left rfl, ← sq,
      projConfR_sq_eq_one_of_ne hq (ne_of_mem_of_not_mem hi (mem_compl.mp hz)).symm]
    unfold cliqueSignSum
    ring
  · rw [sum_congr rfl (fun _ hk => different_rows hq hc hi hj hk hz hij), ← Finset.mul_sum,
      sum_add_distrib, sum_ite_eq, sum_ite_eq, ite_eq_left hi, ite_eq_left hj, ite_eq_right hij]
    ring

include hq hc hz in
theorem collision_sum :
    (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, (cutRow z i j k - signedRow z i j k)) =
      yq * (S.card * ((S.card : ℝ) - 3) + 2 * cliqueSignSum K S z ^ 2) := by
  have he (i : Option K) (hi : i ∈ S) :
      (∑ j ∈ S, ∑ k ∈ S, (cutRow z i j k - signedRow z i j k)) =
        yq * ((S.card : ℝ) - 3 + C z i * (2 * cliqueSignSum K S z)) := by
    rw [sum_congr rfl (fun _ hj => row_delta hq hc hi hj hz), ← Finset.mul_sum,
      sum_add_distrib, sum_add_distrib, sum_ite_eq, ite_eq_left hi, ← Finset.mul_sum, sum_const,
      nsmul_eq_mul]
    unfold cliqueSignSum
    ring
  rw [sum_congr rfl he, ← Finset.mul_sum, sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul]
  unfold cliqueSignSum
  ring

include hq hc in
theorem collision_lower (hn : 3 ≤ S.card) :
    fromRows S signedRow ≤ PairExpr.signed.responseMean S := by
  rw [response_expansion hq hc, fromRows, fromRows]
  refine sum_le_sum fun z hz => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine sub_nonneg.mp ?_
  simp only [← expect_sub_distrib]
  simp only [expect_eq_sum_div_card, ← sum_div, collision_sum hq hc hz]
  have h : 3 ≤ (S.card : ℝ) := by exact_mod_cast hn
  have hn' := sub_nonneg.mpr h
  positivity

end

end Paley.Higher.ResidualTree
