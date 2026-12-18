/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangeSquareCompletion
public import Paley.Higher.PairAverages
import Mathlib.Tactic

/-!
The two sign diagonals differ only at the pair of marks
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

variable (hij : i ≠ j)
local notation "bS" => cliqueVec S
local notation "ws" => (U *ᵥ cliqueVec S)

def reflect (i j : Option K) := (2 : ℝ) • pairProj i j - 1

def raw (i j : Option K) := diagonal (fun z => C i z * C j z)

theorem reflect_entry (i j z : Option K) (v : Option K → ℝ) :
    (reflect i j *ᵥ v) z = (2 * qPair i j z - 1) * v z := by
  rw [reflect, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, pairProj, mulVec_diagonal]
  ring

theorem reflect_norm (i j : Option K) (v : Option K → ℝ) :
    (reflect i j *ᵥ v) ⬝ᵥ (reflect i j *ᵥ v) = v ⬝ᵥ v := by
  refine sum_congr rfl fun z _ => ?_
  rw [reflect_entry, qPair]
  split <;> ring

include hq in
theorem raw_entry_size (i z : Option K) : |C i z| ≤ 1 := by
  by_cases h : i = z
  · simp [h, projConfR_diag hq]
  rcases sq_eq_one_iff.mp (projConfR_sq_eq_one_of_ne hq h) with e|e <;> simp [e]

include hq in
theorem raw_norm (i j : Option K) (v : Option K → ℝ) :
    (raw i j *ᵥ v) ⬝ᵥ (raw i j *ᵥ v) ≤ v ⬝ᵥ v := by
  have h : matOpNormLe (raw i j) 1 := by
    apply matOpNormLe_diagonal zero_le_one
    intro z
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (raw_entry_size hq i z)).trans
      (raw_entry_size hq j z)
  simpa only [one_pow, one_mul] using h.2 v

include hq hij in
theorem signs_away {z : Option K} (hi : z ≠ i) (hj : z ≠ j) :
    2 * qPair i j z - 1 = C i z * C j z := by
  have h : (C i z * C j z)^2 = 1 := by
    rw [mul_pow, projConfR_sq_eq_one_of_ne hq hi.symm,
      projConfR_sq_eq_one_of_ne hq hj.symm, one_mul]
  rcases sq_eq_one_iff.mp h with e|e <;> norm_num [qPair, hij, e]

include hc hi hj hij in
theorem lost_away {z : Option K} (h₁ : z ≠ i) (h₂ : z ≠ j) : lost S i j z = 0 := by
  rw [lost, Pi.sub_apply, pairProj, mulVec_diagonal]
  by_cases hz : z ∈ S
  · simp [qPair, hc _ hi _ hz h₁.symm, hc _ hj _ hz h₂.symm, hij]
  simp [cliqueVec, hz]

include hq hc hi hj hij in
theorem raw_step :
    raw i j *ᵥ ws = twoSign S i j - cliqueCp S • lost S i j := by
  funext z
  rw [raw, mulVec_diagonal, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, twoSign_mul hq hc,
    Pi.mul_apply, signPair]
  by_cases hz : z ∈ S
  · rw [ite_eq_left hz, projU_cliqueVec_on_clique hq hc hz, lost, Pi.sub_apply, pairProj,
      mulVec_diagonal]
    by_cases h : i = z
    · simp [h, qPair, projConfR_diag hq]
    by_cases g : j = z
    · simp [g, qPair, projConfR_diag hq]
    simp [qPair, hij, hc _ hi _ hz h, hc _ hj _ hz g]
  rw [ite_eq_right hz, lost_away hc hi hj hij (ne_of_mem_of_not_mem hi hz).symm
    (ne_of_mem_of_not_mem hj hz).symm, mul_zero, sub_zero]

include hq hc hi hj hij in
theorem change_mask (v : Option K → ℝ) (a : ℝ)
    (hx : v i = a * cliqueVec S i) (hy : v j = a * cliqueVec S j) :
    reflect i j *ᵥ v = raw i j *ᵥ v - a • lost S i j := by
  funext z
  rw [reflect_entry, raw, Pi.sub_apply, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases h : z = i
  · subst z
    simp [lost, pairProj, qPair, mulVec_diagonal, projConfR_diag hq, hx]
  by_cases g : z = j
  · subst z
    simp [lost, pairProj, qPair, mulVec_diagonal, projConfR_diag hq, hy]
  rw [signs_away hq hij h g, lost_away hc hi hj hij h g, mul_zero, sub_zero]

include hq hc hi hj hij in
theorem reflect_step :
    reflect i j *ᵥ ws = twoSign S i j - (2 * cliqueCp S) • lost S i j := by
  rw [change_mask hq hc hi hj hij _ (cliqueCp S) (projU_cliqueVec_on_clique hq hc hi)
    (projU_cliqueVec_on_clique hq hc hj), raw_step hq hc hi hj hij]
  module

include hq hc hi hj hij in
theorem change_image :
    reflect i j *ᵥ image S i j = raw i j *ᵥ image S i j - lost S i j := by
  have e : image S i j j = 1 * cliqueVec S j := by
    rw [image, twoSign_swap, at_mark hq hc hj hi, cliqueVec, ite_eq_left hj, one_mul]
  rw [change_mask hq hc hi hj hij _ 1 _ e, one_smul]
  rw [image, at_mark hq hc hi hj, cliqueVec, ite_eq_left hi, one_mul]

end

end Paley.Higher.ExchangeTree
