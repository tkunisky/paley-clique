/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangeSigns

import Mathlib.Tactic

/-!
A finite comparison of the third harmonic with the unpadded kernel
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

theorem harmonic_eq (i j : Option K) :
    (PairCert.harmonic 3).proj i j =
      (4 : ℝ) • (pairAdj i j * pairAdj i j * pairAdj i j) - (3 : ℝ) • pairAdj i j := by
  have e : pairAdj i j * pairProj i j = pairAdj i j := by
    rw [pairAdj, Matrix.mul_assoc, pairProj_sq]
  simp only [PairCert.harmonic, PairExpr.proj, PairExpr.eval, Matrix.mul_add, Matrix.mul_smul,
    e, Matrix.mul_assoc]
  module

include hq in
theorem harmonic_formula (i j : Option K) (u : Option K → ℝ) :
    u ⬝ᵥ pairImage S i j (PairCert.harmonic 3) =
      (U *ᵥ pairProj i j *ᵥ u) ⬝ᵥ
        (reflect i j *ᵥ U *ᵥ reflect i j *ᵥ U *ᵥ pairProj i j *ᵥ bS) := by
  have h : (PairCert.harmonic 3).proj i j =
      pairProj i j * U * reflect i j * U * reflect i j * U * pairProj i j :=
    (harmonic_eq i j).trans (padded_pair_T3_eq U (pairProj i j)
      (projU_mul_self hq) (pairProj_sq i j)).symm
  rw [pairImage, h]
  simp only [← mulVec_mulVec]
  rw [dotProduct_mulVec, ← mulVec_transpose, pairProj, diagonal_transpose,
    conf_swap hq, dotProduct_comm (U *ᵥ _)]

def rough (S : Finset (Option K)) (i j : Option K) :=
  raw i j *ᵥ U *ᵥ raw i j *ᵥ (U *ᵥ cliqueVec S)

include hq hc hi hj hij in
theorem harmonic_error :
    (reflect i j *ᵥ U *ᵥ reflect i j *ᵥ U *ᵥ pairProj i j *ᵥ bS) =
      rough S i j - lost S i j -
        (2 * cliqueCp S) • (reflect i j *ᵥ U *ᵥ lost S i j) +
        cliqueCp S • (raw i j *ᵥ U *ᵥ lost S i j) -
        (reflect i j *ᵥ U *ᵥ reflect i j *ᵥ U *ᵥ lost S i j) := by
  have he : pairProj i j *ᵥ bS = bS - lost S i j := by rw [lost, sub_sub_cancel]
  rw [he]
  simp only [rough, mulVec_sub, reflect_step hq hc hi hj hij, raw_step hq hc hi hj hij,
    mulVec_smul, ← image.eq_def, change_image hq hc hi hj hij]
  module

include hc hi hj hij in
theorem lost_bound (hn : 4 ≤ S.card) :
    lost S i j ⬝ᵥ lost S i j ≤ deleteSize S.card := by
  obtain ⟨k,hk⟩ := choose_third hi hj (by omega) hij
  have e := pairProj_clique_gap hc hk hn
  dsimp only at e
  unfold lost
  exact e

include hq hc in
theorem cp_abs (hs : S.Nonempty) : |cliqueCp S| ≤ 1 := by
  have h : cliqueCp S ^ 2 ≤ 1 := sub_nonneg.mp (by
    rw [← dotProduct_extW_self hq hc hs]
    exact Quartet.dotProduct_self_nonneg _)
  simpa using h

omit [Field K] [DecidableEq K] in
theorem cap_dot {r : ℝ} {u v : Option K → ℝ} (hu : u ⬝ᵥ u ≤ 9) (hv : v ⬝ᵥ v ≤ r) :
    |u ⬝ᵥ v| ≤ 3 * Real.sqrt r := by
  exact (abs_dotProduct_le_sqrt _ _).trans (mul_le_mul (PairInput.sqrt_nine hu)
    (Real.sqrt_le_sqrt hv) (Real.sqrt_nonneg _) (by norm_num))

include hq hc hi hj hij in
theorem harmonic_bound (hn : 4 ≤ S.card) {u : Option K → ℝ} (hu : u ⬝ᵥ u ≤ 9) :
    |u ⬝ᵥ pairImage S i j (PairCert.harmonic 3) - (U *ᵥ pairProj i j *ᵥ u) ⬝ᵥ rough S i j| ≤
      15 * Real.sqrt (deleteSize S.card) := by
  have he := lost_bound hc hi hj hij hn
  have h : (U *ᵥ pairProj i j *ᵥ u) ⬝ᵥ (U *ᵥ pairProj i j *ᵥ u) ≤ 9 := by
    rw [dotProduct_projU_mulVec hq]
    simpa only [one_pow, one_mul] using ((pairProj_contracts i j).2 u).trans
      (by simpa using hu : 1 ^ 2 * (u ⬝ᵥ u) ≤ 9)
  let a := lost S i j
  have hb (v : Option K → ℝ) (hv : v ⬝ᵥ v ≤ deleteSize S.card) :
      |cliqueCp S * ((U *ᵥ pairProj i j *ᵥ u) ⬝ᵥ v)| ≤ 3 * Real.sqrt (deleteSize S.card) :=
    (signed_estimate (cap_dot h hv)).trans (mul_le_of_le_one_left (by positivity)
      (cp_abs hq hc ⟨i,hi⟩))
  have h₁ := cap_dot h he
  have h₂ := hb (reflect i j *ᵥ U *ᵥ a) (by
    rw [reflect_norm, dotProduct_projU_mulVec hq]; exact he)
  have h₃ := hb (raw i j *ᵥ U *ᵥ a) ((raw_norm hq i j _).trans
    (by rw [dotProduct_projU_mulVec hq]; exact he))
  have h₄ := cap_dot h (v := reflect i j *ᵥ U *ᵥ reflect i j *ᵥ U *ᵥ a)
    (r := deleteSize S.card) (by
      simp only [reflect_norm, dotProduct_projU_mulVec hq]; exact he)
  rw [harmonic_formula hq, harmonic_error hq hc hi hj hij]
  simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
  unfold a at h₂ h₃ h₄
  rw [abs_le] at h₁ h₂ h₃ h₄ ⊢
  constructor <;> linarith

end

end Paley.Higher.ExchangeTree
