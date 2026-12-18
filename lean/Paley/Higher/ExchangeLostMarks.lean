/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangeConditionalSquare

import Mathlib.Tactic

/-!
Pair projection errors on the clique and exterior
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

def lost (S : Finset (Option K)) (i j : Option K) :=
  cliqueVec S - pairProj i j *ᵥ cliqueVec S

def defect (S : Finset (Option K)) (i j : Option K) (p : PairExpr) :=
  pairImage S i j p ⬝ᵥ U *ᵥ lost S i j

theorem on_cross (S : Finset (Option K)) (i j : Option K) (p : PairExpr) :
    pairImage S i j (.cross .adj p) = pairAdj i j *ᵥ pairImage S i j p :=
  (mulVec_mulVec _ _ _).symm

include hq hc hi hj in
theorem adjoint_dot (hn : 3 ≤ S.card) (p : PairExpr) (v : Option K → ℝ) :
    pairImage S i j (.cross .adj p) ⬝ᵥ v =
      pairImage S i j p ⬝ᵥ U *ᵥ (pairProj i j *ᵥ v) := by
  have he : (pairProj i j)ᵀ = pairProj i j := diagonal_transpose _
  rw [on_cross, pairAdj, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_comm,
    dotProduct_mulVec, ← mulVec_transpose, he, conf_swap hq, dotProduct_comm,
    dotProduct_mulVec, ← mulVec_transpose, he, dotProduct_comm, pairImage_project hq hc hi hj hn]

include hq hc hi hj in
theorem adjoint_base (hn : 3 ≤ S.card) (p : PairExpr) :
    observed S i j 0 (.cross .adj p) =
      pairImage S i j p ⬝ᵥ U *ᵥ cliqueVec S - defect S i j p := by
  change cliqueVec S ⬝ᵥ pairImage S i j (.cross .adj p) = _
  rw [dotProduct_comm, adjoint_dot hq hc hi hj hn, defect, lost, mulVec_sub, dotProduct_sub,
    sub_sub_cancel]

include hq hc hi hj in
theorem defect_bound (hn : 4 ≤ S.card) (p : PairExpr) :
    |defect S i j p| ≤ p.bound * Real.sqrt (deleteSize S.card) := by
  let v := pairImage S i j p
  let d := pairProj i j *ᵥ (U *ᵥ cliqueVec S) - pairAdj i j *ᵥ cliqueVec S
  have hn' : 3 ≤ S.card := by omega
  have hd : d ⬝ᵥ d ≤ deleteSize S.card := pairAdj_gap_all hq hc hi hj hn
  have he : defect S i j p = v ⬝ᵥ d := by
    unfold v d
    rw [dotProduct_sub, pairImage_project hq hc hi hj hn', pairAdj,
      ← mulVec_mulVec, ← mulVec_mulVec, pairImage_project hq hc hi hj hn', defect,
      lost, mulVec_sub, dotProduct_sub]
  rw [he]
  exact (abs_dotProduct_le_sqrt v d).trans (mul_le_mul
    (pairImage_bound hq hc hi hj hn' p) (Real.sqrt_le_sqrt hd) (Real.sqrt_nonneg _) p.bound_nonneg)

include hq hi hj in
theorem hold_minus {v : Option K → ℝ} {a : ℝ}
    (he : ∀ z ∈ S, v z = a * cliqueVec S z) (hij : i ≠ j) :
    pairProj i j *ᵥ v = hold S i j v - a • lost S i j := by
  funext z
  simp only [pairProj, mulVec_diagonal, hold, Pi.mul_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, lost]
  by_cases hz : z ∈ S
  · rw [he z hz, keep_on_clique _ _ hz]
    ring
  rw [keep_off hq hi hj hz hij]
  simp [cliqueVec, hz]

include hq hc hi hj in
theorem adjoint_eta (hn : 3 ≤ S.card) (p : PairExpr) :
    pairImage S i j (.cross .adj p) ⬝ᵥ residualSign S i =
      (pairImage S i j p ⬝ᵥ U *ᵥ residualSign S i +
        pairImage S i j p ⬝ᵥ U *ᵥ residualSign S j) / 2 := by
  by_cases hij : i = j
  · subst j
    simp only [pairImage, PairExpr.proj_self, zero_mulVec, zero_dotProduct, add_zero, zero_div]
  have he (z : Option K) (hz : z ∈ S) : residualSign S i z = 0 * cliqueVec S z := by
    simp [residualSign, extW_eq_zero_on_clique hq hc hz]
  rw [adjoint_dot hq hc hi hj hn, hold_minus hq hi hj he hij, zero_smul, sub_zero,
    hold_eta hq hc hi, mulVec_smul, dotProduct_smul, mulVec_add, dotProduct_add, smul_eq_mul]
  ring

include hq hc hi hj in
theorem adjoint_step (hn : 3 ≤ S.card) (p : PairExpr) :
    pairImage S i j (.cross .adj p) ⬝ᵥ U *ᵥ cliqueVec S =
      (pairImage S i j p ⬝ᵥ cliqueVec S + pairImage S i j p ⬝ᵥ image S i j) / 2 -
        cliqueCp S * defect S i j p := by
  by_cases hij : i = j
  · subst j
    simp only [defect, pairImage, PairExpr.proj_self, zero_mulVec, zero_dotProduct, add_zero,
      zero_div, mul_zero, sub_zero]
  have he : hold S i j (U *ᵥ cliqueVec S) =
      (1/2 : ℝ) • (U *ᵥ cliqueVec S + twoSign S i j) := by
    funext z
    simp only [twoSign_mul hq hc, hold, keep, Pi.mul_apply, Pi.smul_apply, smul_eq_mul,
      Pi.add_apply]
    ring
  rw [adjoint_dot hq hc hi hj hn, hold_minus hq hi hj
    (fun _ hz => projU_cliqueVec_on_clique hq hc hz) hij, he, mulVec_sub,
    mulVec_smul, mulVec_smul, mulVec_add, mulVec_mulVec, projU_mul_self hq, one_mulVec,
    dotProduct_sub, dotProduct_smul, dotProduct_add, dotProduct_smul, defect, image]
  simp only [smul_eq_mul]
  ring

end

end Paley.Higher.ExchangeTree
