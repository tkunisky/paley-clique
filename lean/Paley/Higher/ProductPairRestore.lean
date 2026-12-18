/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ProductPairObservation

import Mathlib.Tactic

/-!
Bound the sampling error for the unit, weight and adjacency inputs.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ProductPairs

open Paley.FreeProb Paley.Quartet Paley.Spectral Paley.Tree
open CliqueFrameArithmeticBridge Row12TwoCopyOperatorBridge Row12FromOpenWordBridge
open Row12AndRows911BulkMomentsPush FiveFaceCliqueBridge
open Paley.Arithmetic Row5SineDiagonalization ChartToOpenPathComparison
open Filter Topology Matrix Finset
open SignedLines
open scoped BigOperators
open Paley.Arithmetic AppendixAAdmissible AppendixAL2 AppendixAMellinStep
open MellinByConference MellinByConference.Curve.Convolution
open MellinByConference.Curve.Convolution.Vertex
open Row5RuleAndCenterClosing
open scoped Matrix
open AmalgamatedCentering Row10AndRow7OpenWordBridge Row5PunctureAndRuleCombinatorics
open FourAxis (Combo times promote runCombo)
open Row5SineSpaceModel Rows7To12FromOpenWordCascadePush Rows9And11And12OutlierSectorBridge
open Rows7To12ModelComparisonsPush
open TwoCopiesRowLimitBridge Row12DistinctTripleRepair
open ResidualTree Paley.Tree.Cholesky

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

variable {c : ℝ} (habs : |c| ≤ 1) (hv : FaceBound S)

open SignedLines.PairInput (unit weight full sqrt_nine)

include hq hc ht habs hv in
theorem gap_dot (hn : 4 ≤ S.card) (p : PairWord) (a : PairInput) :
    |a.full c S T ⬝ᵥ pairImage S T.1 T.2.1 p -
      a.cut c S T ⬝ᵥ (p.proj T.1 T.2.1 *ᵥ cliqueVec (rest S T))| ≤
      p.bound * Real.sqrt (9 * deleteSize S.card) +
        p.bound * 3 * Real.sqrt (deleteSize S.card) := by
  have hs : S.Nonempty := card_pos.mp (by omega)
  let u := a.full c S T
  let v := a.cut c S T
  let P := p.proj T.1 T.2.1
  let b := cliqueVec S
  let d := cliqueVec (rest S T)
  have hp : matOpNormLe P p.bound := p.norm_proj hq hc ht
  have hg : (u - v) ⬝ᵥ (u - v) ≤ 9 * deleteSize S.card := a.gap hq hc ht habs hv hn
  have ha : |(u - v) ⬝ᵥ P *ᵥ b| ≤ p.bound * Real.sqrt (9 * deleteSize S.card) := by
    refine (hp.abs_dotProduct_mulVec_le _ _).trans ?_
    rw [show b ⬝ᵥ b = 1 from dotProduct_cliqueVec_self hs, Real.sqrt_one, mul_one]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg) hp.1
  have hb : |v ⬝ᵥ P *ᵥ (b - d)| ≤ p.bound * 3 * Real.sqrt (deleteSize S.card) := by
    refine (hp.abs_dotProduct_mulVec_le _ _).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_nine (a.cut_bound hq hc ht habs hv hn)) hp.1)
      (Real.sqrt_le_sqrt (clique_gap ht hn)) (Real.sqrt_nonneg _) (by have := hp.1; positivity)
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add ha hb))
  rw [sub_dotProduct, mulVec_sub, dotProduct_sub]
  change |u ⬝ᵥ P *ᵥ b - v ⬝ᵥ P *ᵥ d| = _
  congr 1
  ring

def sampleCost (p : PairWord) (n : ℝ) :=
  3 / n * (3 * p.bound + 3 * p.bound) +
    (p.bound * Real.sqrt (9 * deleteSize n) + p.bound * 3 * Real.sqrt (deleteSize n))

theorem sampleCost_limit (p : PairWord) : Tendsto (sampleCost p) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℝ => 3 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  unfold sampleCost
  simpa using (hn.mul_const (3 * p.bound + 3 * p.bound)).add
    ((((deleteSize_limit.const_mul 9).sqrt).const_mul p.bound).add
      (deleteSize_limit.sqrt.const_mul (p.bound * 3)))

include hq hc habs hv in
theorem sample_bound (hn : 4 ≤ S.card) (p : PairWord) (a : PairInput) :
    |restoredMean c S p a - exactMean c S p a| ≤ sampleCost p S.card := by
  have hs : S.Nonempty := card_pos.mp (by omega)
  have hn' : 3 ≤ S.card := by omega
  have hp := p.bound_nonneg
  let f := fun t : Option K × Option K × Option K =>
    a.full c S t ⬝ᵥ pairImage S t.1 t.2.1 p
  have hf : ∀ t ∈ S ×ˢ S ×ˢ S, |f t| ≤ 3 * p.bound := by
    intro t ht
    obtain ⟨hi,hj,_⟩ : t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S := by
      simpa only [mem_product] using ht
    exact (abs_dotProduct_le_sqrt _ _).trans
      (mul_le_mul (sqrt_nine (a.full_bound hq hc habs hv hs ht))
        (pairImage_bound hq hc hi hj hn' p) (Real.sqrt_nonneg _) (by norm_num))
  have h := repeat_cost hn' f (by positivity) hf
  rw [restoredMean, exactMean, sampleCost, ← sub_add_sub_cancel _
    (𝔼 t ∈ orderedTriples S, f t)]
  refine (abs_add_le _ _).trans (add_le_add h ?_)
  rw [← expect_sub_distrib]
  exact abs_expect_le (fun _ ht => gap_dot hq hc ht habs hv hn p a) (by positivity)

theorem unit_restored (hs : S.Nonempty) (c : ℝ) (p : PairWord) :
    restoredMean c S p unit =
      𝔼 i ∈ S, 𝔼 j ∈ S, cliqueVec S ⬝ᵥ pairImage S i j p := by
  simp only [restoredMean, expect_product, full, expect_const hs]

theorem weight_restored (S : Finset (Option K)) (c : ℝ) (p : PairWord) :
    restoredMean c S p weight =
      𝔼 i ∈ S, 𝔼 j ∈ S, conditionalD c S i j ⬝ᵥ pairImage S i j p := by
  simp only [restoredMean, expect_product, full]
  simp_rw [dotProduct_comm (fullD _ _ _), conditionalD_form,
    dotProduct_comm _ (conditionalD _ _ _ _)]

theorem step_restored (S : Finset (Option K)) (c : ℝ) (p : PairWord) :
    restoredMean c S p PairInput.step =
      𝔼 i ∈ S, 𝔼 j ∈ S, 𝔼 k ∈ S, pairImage S i j p ⬝ᵥ fullX S (i,j,k) := by
  simp only [restoredMean, expect_product, full, dotProduct_comm (fullX _ _)]

end

end Paley.Higher.ProductPairs
