/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.QuarticConditional

import Mathlib.Tactic

/-!
Entries of the Gram matrix involving the returning column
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

def Z (S : Finset (Option K)) :=
  𝔼 i ∈ S, residualSign S i ⬝ᵥ U *ᵥ residualSign S i

include hq hc in
theorem base_adj (hs : S.Nonempty) :
    cliqueVec S ⬝ᵥ U *ᵥ cliqueVec S = cliqueCp S := by
  have h : U *ᵥ cliqueVec S = extW S + cliqueCp S • cliqueVec S := (sub_add_cancel _ _).symm
  rw [h, dotProduct_add, dotProduct_cliqueVec_extW_eq_zero hq hc, dotProduct_smul,
    smul_eq_mul, dotProduct_cliqueVec_self hs, mul_one, zero_add]

include hq hc in
theorem residual_adj :
    (𝔼 i ∈ S, residualSign S i ⬝ᵥ U *ᵥ cliqueVec S) = fourthBias S := by
  have h : U *ᵥ cliqueVec S = extW S + cliqueCp S • cliqueVec S := (sub_add_cancel _ _).symm
  simp only [h, dotProduct_add, dotProduct_smul, residual_orthogonal hq hc, smul_zero,
    add_zero, residual_cross]

include hq hc in
theorem d_eq (hs : S.Nonempty) :
    (𝔼 i ∈ S, meanColumn S i ⬝ᵥ U *ᵥ meanColumn S i) =
      cliqueCp S ^ 3 + 2 * cliqueCp S * fourthBias S + Z S := by
  simp only [meanColumn, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, base_adj hq hc hs, conf_swap hq (cliqueVec S)
    (residualSign S _), expect_add_distrib, ← mul_expect, expect_const hs,
    residual_adj hq hc, Z]
  ring

include hq hc in
theorem cubic_eq (hs : S.Nonempty) :
    independentCubic S = 6 * (cliqueCp S ^ 3 + 2 * cliqueCp S * fourthBias S + Z S) := by
  rw [independent_reduce hq hs, d_eq hq hc hs]

theorem back_on_clique (S : Finset (Option K)) (i : Option K) :
    back S i ⬝ᵥ cliqueVec S =
      𝔼 j ∈ S, cliqueVec S ⬝ᵥ U *ᵥ twoSign S i j := by
  rw [back_dot]
  refine expect_congr rfl fun j _ => ?_
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : z ∈ S
  · simp [returned, signPair, hz, mul_comm]
  · simp [cliqueVec, hz]

include hq hc in
theorem back_base (hs : S.Nonempty) :
    (𝔼 i ∈ S, back S i ⬝ᵥ cliqueVec S) = cliqueCp S ^ 2 + fourthBias S := by
  simp_rw [back_on_clique, ← dot_cond_U hs, conf_swap hq (cliqueVec S) (meanColumn S _)]
  simp only [meanColumn, add_dotProduct, smul_dotProduct, smul_eq_mul, base_adj hq hc hs,
    expect_add_distrib, expect_const hs, residual_adj hq hc, sq]

include hq hc in
theorem back_residual (hs : S.Nonempty) :
    (𝔼 i ∈ S, back S i ⬝ᵥ residualSign S i) = cliqueCp S * fourthBias S + Z S := by
  have h := (back_mean hq hc hs).trans (d_eq hq hc hs)
  simp only [meanColumn, dotProduct_add, dotProduct_smul, smul_eq_mul, expect_add_distrib,
    ← mul_expect, back_base hq hc hs] at h
  linarith only [h]

include hq hc in
theorem back_residual_adj (hs : S.Nonempty) :
    (𝔼 i ∈ S, back S i ⬝ᵥ U *ᵥ residualSign S i) =
      fourMean S (fun a _ => a) - cliqueCp S * altMean S := by
  have h := back_column hs
  simp only [meanColumn, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
    dotProduct_smul, smul_eq_mul, expect_add_distrib, ← mul_expect, back_adj hq hc hs] at h
  linarith only [h]

end

end Paley.Higher.ResidualTree
