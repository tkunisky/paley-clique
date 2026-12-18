/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangeSignedGramRows

import Mathlib.Tactic

/-!
The exact cross row of the weighted residual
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

local notation "n" => (S.card : ℝ)
local notation "bS" => cliqueVec S
local notation "ws" => (U *ᵥ cliqueVec S)

theorem residual_symm (S : Finset (Option K)) (i j : Option K) :
    residual S i j = residual S j i := by
  simp only [residual, mul_comm (C i _) (C j _)]

include hq hi in
theorem four_remainder (j z : Option K) :
    4 * remainder S i j z = (C i z + C j z) * bias S z * residual S i j z *
      (if z ∈ S then 0 else 1) := by
  by_cases hz : z ∈ S
  · simp [inside_remainder i j hz, hz]
  simp only [remainder, hold, keep, signPair, exteriorTail, hz, ↓reduceIte, Pi.mul_apply,
    Pi.smul_apply, smul_eq_mul]
  linear_combination C j z * bias S z * residual S i j z *
    projConfR_sq_eq_one_of_ne hq (ne_of_mem_of_not_mem hi hz)

include hq hi hj in
theorem remainder_symm : remainder S i j = remainder S j i := by
  ext z
  apply mul_left_cancel₀ (show (4 : ℝ) ≠ 0 by norm_num)
  rw [four_remainder hq hi, four_remainder hq hj, add_comm, residual_symm S i j]

include hq hi in
theorem four_at {z : Option K} (hz : z ∉ S) (j : Option K) :
    4 * remainder S i j z = C i z * bias S z * (residual S i j z + returned S i j z) -
      cliqueCp S * residualSign S j z := by
  rw [four_remainder hq hi]
  change _ = C i z * bias S z * (residual S i j z + signPair S i j z * image S i j z) - _
  simp only [signPair, hz, ↓reduceIte, image_split, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    w_out hz, residualSign]
  linear_combination -C j z * bias S z * (residual S i j z + cliqueCp S * extW S z) *
    projConfR_sq_eq_one_of_ne hq (ne_of_mem_of_not_mem hi hz)

include hq hi in
theorem average_four {z : Option K} (hz : z ∉ S) :
    4 * (𝔼 j ∈ S, remainder S i j z) =
      C i z * bias S z * (columns S i 3 z + columns S i 4 z) -
        cliqueCp S * avgColumn S 2 z := by
  rw [mul_expect]
  simp only [four_at hq hi hz, expect_sub_distrib, ← mul_expect,
    expect_add_distrib, avg_residual]
  rfl

include hq hi hj in
theorem project_remainder (a : Fin 5) :
    project S i j a ⬝ᵥ remainder S i j =
      (along Sᶜ (columns S i a) (remainder S i j) +
        along Sᶜ (columns S j a) (remainder S j i)) / 2 := by
  rw [dotProduct, ← sum_subset (subset_univ Sᶜ)
    (fun z _ hz => by rw [inside_remainder _ _ (not_not.mp (mt mem_compl.mpr hz)), mul_zero]),
    along, along, ← sum_add_distrib, Finset.sum_div, ← remainder_symm hq hi hj]
  refine sum_congr rfl fun z _ => ?_
  simp only [project, remainder, hold, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (columns S i a z + columns S j a z) * exteriorTail S i j z / 4 *
    keep_mul hq hi hj z

def crossRow (b : ℝ) (T D : Matrix (Fin 5) (Fin 5) ℝ) (a : Fin 5) :=
  (T 3 a + T 4 a - b * D 2 a) / 4

include hq in
theorem cross_row (S : Finset (Option K)) (a : Fin 5) :
    (𝔼 i ∈ S, 𝔼 j ∈ S, project S i j a ⬝ᵥ remainder S i j) =
      crossRow (cliqueCp S) (Tex S) (Dex S) a := by
  refine (expect_congr rfl fun i hi => expect_congr rfl fun j hj =>
    project_remainder hq hi hj a).trans ?_
  simp only [← expect_div, expect_add_distrib]
  rw [expect_comm S S (fun i j => along Sᶜ (columns S j a) (remainder S j i)), add_self_div_two]
  simp only [along, expect_sum_comm, ← mul_expect, crossRow, Tex, Dex, of_apply,
    Finset.mul_sum, ← sum_add_distrib, ← sum_sub_distrib, Finset.sum_div]
  refine sum_congr rfl fun z hz => ?_
  rw [eq_div_iff_mul_eq (by norm_num : (4 : ℝ) ≠ 0)]
  simp only [avgColumn, mul_expect, expect_mul, ← expect_add_distrib, ← expect_sub_distrib]
  refine expect_congr rfl fun i hi => ?_
  simp only [← mul_expect, ← expect_mul]
  have h := average_four hq hi (mem_compl.mp hz)
  unfold avgColumn at h
  linear_combination columns S i a z * h

end

end Paley.Higher.ExchangeTree
