/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.PairProducts

import Mathlib.Tactic

/-!
The linear term in a pair multiplier.

Subtract the adjacency polynomial before restricting to the triple chart.
The resulting mixed term estimates the pairing with the exterior residual.
We retain a two-sided error, also for the later signed identity.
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

open Row5DetAndAltOpenPaths Row5FiniteFieldChart

open Row5SineSpaceModel AmalgamatedCentering Row5PunctureAndRuleCombinatorics
open Rows7To12FromOpenWordCascadePush Rows9And11And12OutlierSectorBridge
open Rows7To12ModelComparisonsPush
open scoped RealInnerProductSpace

open PairInput

theorem unit_restored (hs : S.Nonempty) (c : ℝ) (p : PairExpr) :
    unit.restoredMean c S p =
      𝔼 i ∈ S, 𝔼 j ∈ S, cliqueVec S ⬝ᵥ pairImage S i j p := by
  simp only [restoredMean, expect_product, full, expect_const hs]

theorem weight_restored (S : Finset (Option K)) (c : ℝ) (p : PairExpr) :
    weight.restoredMean c S p =
      𝔼 i ∈ S, 𝔼 j ∈ S, conditionalD c S i j ⬝ᵥ pairImage S i j p := by
  simp only [restoredMean, expect_product, full]
  simp_rw [dotProduct_comm (fullD _ _ _), conditionalD_form,
    dotProduct_comm _ (conditionalD _ _ _ _)]

theorem step_restored (S : Finset (Option K)) (c : ℝ) (p : PairExpr) :
    PairInput.step.restoredMean c S p =
      𝔼 i ∈ S, 𝔼 j ∈ S, 𝔼 k ∈ S, pairImage S i j p ⬝ᵥ fullX S (i,j,k) := by
  simp only [restoredMean, expect_product, full, dotProduct_comm (fullX _ _)]

namespace PairExpr

def subtractor (c : ℝ) (g : PairExpr) := (adj.cross g).add (.scale c g)

def response (c : ℝ) (g : PairExpr) : Family := fun l =>
  (2 : ℝ) • PairInput.step.test c g l - unit.test c (g.subtractor c) l

def responseMean (S : Finset (Option K)) (g : PairExpr) :=
  𝔼 i ∈ S, 𝔼 j ∈ S, pairImage S i j g ⬝ᵥ pairResid S i j

def linearError (c n r : ℝ) (g : PairExpr) :=
  g.bound * Real.sqrt (deleteSize n) + |r - c| * g.bound

def responseError (c n r : ℝ) (g : PairExpr) :=
  2 * sampleCost g n + sampleCost (g.subtractor c) n + g.linearError c n r

include hq in
theorem subtractor_dot (c : ℝ) (S : Finset (Option K)) (i j : Option K) (g : PairExpr) :
    cliqueVec S ⬝ᵥ pairImage S i j (g.subtractor c) =
      pairImage S i j g ⬝ᵥ pairImage S i j .adj + c * (pairImage S i j g ⬝ᵥ cliqueVec S) := by
  change cliqueVec S ⬝ᵥ (((adj.cross g).proj i j + c • g.proj i j) *ᵥ cliqueVec S) = _
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    cross_dot hq, dotProduct_comm _ (g.proj i j *ᵥ _), dotProduct_comm (cliqueVec S)]
  rfl

include hq hc in
theorem linear_bound (hn : 4 ≤ S.card) (c : ℝ) (g : PairExpr) :
    |2 * PairInput.step.restoredMean c S g - unit.restoredMean c S (g.subtractor c) -
      g.responseMean S| ≤ g.linearError c S.card (cliqueCp S) := by
  have hn' : 3 ≤ S.card := by omega
  have hs : S.Nonempty := card_pos.mp (by omega)
  have hp := g.bound_nonneg
  rw [step_restored, unit_restored hs, responseMean, linearError]
  simp only [mul_expect, ← expect_sub_distrib]
  refine abs_expect_le (fun i hi => abs_expect_le (fun j hj => ?_) (by positivity)) (by positivity)
  rw [subtractor_dot hq]
  let u := pairImage S i j g
  have he : |u ⬝ᵥ cliqueVec S| ≤ g.bound := by
    refine (abs_dotProduct_le_sqrt u _).trans ?_
    rw [dotProduct_cliqueVec_self hs, Real.sqrt_one, mul_one]
    exact pairImage_bound hq hc hi hj hn' g
  have hf : |(cliqueCp S - c) * (u ⬝ᵥ cliqueVec S)| ≤ |cliqueCp S - c| * g.bound := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left he (abs_nonneg _)
  have hx := adjacency_linear hq hc hi hj hn g
  dsimp only at hx
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add hx hf))
  unfold u
  congr 1
  rw [← mul_expect]
  ring

theorem response_bound {l : ℕ} [Fact l.Prime] (hp : l % 4 = 1)
    {A : Finset (Option (ZMod l))} (ha : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → projConfR (ZMod l) x y = 1)
    (hn : 4 ≤ A.card) {c : ℝ} (habs : |c| ≤ 1) (g : PairExpr) :
    |state A (g.response c l) - g.responseMean A| ≤
      g.responseError c A.card (cliqueCp A) := by
  have hq := card_zmod_mod_four l hp
  have hv : FaceBound A := fun _ h => rest_hasse hp h
  have h₁ := PairInput.step.sample_bound hq ha habs hv hn g
  have h₂ := unit.sample_bound hq ha habs hv hn (g.subtractor c)
  have h₃ := g.linear_bound hq ha hn c
  rw [response, map_sub, map_smul, smul_eq_mul, test_state hp ha hn, test_state hp ha hn,
    responseError]
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith

theorem responseError_limit {ι : Type*} {l : Filter ι} {n r : ι → ℝ} {c : ℝ}
    (hn : Tendsto n l atTop) (hr : Tendsto r l (𝓝 c)) (g : PairExpr) :
    Tendsto (fun i => g.responseError c (n i) (r i)) l (𝓝 0) := by
  have hs := (sampleCost_limit g).comp hn
  have ht := (sampleCost_limit (g.subtractor c)).comp hn
  have he := (deleteSize_limit.comp hn).sqrt
  have h := (hs.const_mul 2 |>.add ht).add
    ((he.const_mul g.bound).add ((hr.sub_const c).abs.mul_const g.bound))
  simpa [Function.comp_def, responseError, linearError] using h

end PairExpr

end

end Paley.Higher.SignedLines
