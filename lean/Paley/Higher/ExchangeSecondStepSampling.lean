/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangePaddedExpansion

import Mathlib.Tactic

/-!
Replacing the triple chart by independent marks for the fourth input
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

local notation "nn" => (S.card : ℝ)

theorem sqrt_one_of_small {r : ℝ} (h : r ≤ 1) : Real.sqrt r ≤ 1 :=
  (Real.sqrt_le_sqrt h).trans_eq Real.sqrt_one

theorem triangle_sq {ι : Type} [Fintype ι] (x y z : ι → ℝ) :
    (x-z) ⬝ᵥ (x-z) ≤ 2 * ((x-y) ⬝ᵥ (x-y) + (y-z) ⬝ᵥ (y-z)) := by
  have h := Quartet.dotProduct_self_nonneg ((x-y) - (y-z))
  simp only [sub_dotProduct, dotProduct_sub] at *
  linarith

variable (hm : SmallMeans S)

include hq hc ht hm in
theorem twice_gap (hn : 4 ≤ S.card) :
    let v := twice S T - cutSquare S T
    v ⬝ᵥ v ≤ 132 * deleteSize nn := by
  let u := selectTriple T (U *ᵥ once S T)
  have hh : u - cutSquare S T = selectTriple T (U *ᵥ (once S T - cutX S T)) := by
    funext z
    simp only [u, cutSquare, Pi.sub_apply, selectTriple, mulVec_sub]
    split <;> simp
  have he : (u - cutSquare S T) ⬝ᵥ (u - cutSquare S T) ≤ 2 * deleteSize nn := by
    rw [hh]
    refine (select_le _ _).trans ?_
    rw [dotProduct_projU_mulVec hq]
    exact once_gap hq hc ht hn
  refine (triangle_sq (twice S T) u (cutSquare S T)).trans ?_
  have h₁ : (twice S T - u) ⬝ᵥ (twice S T - u) ≤ 192 / nn := outer_gap hq hc ht hm
  unfold deleteSize at *
  have h₂ : 0 ≤ 9 / nn^2 := by positivity
  simp only [div_eq_mul_inv] at h₁ h₂ he ⊢
  linarith only [h₁, he, h₂]

def restoredSquare (S : Finset (Option K)) (p : PairExpr) :=
  𝔼 t ∈ S ×ˢ S ×ˢ S, twice S t ⬝ᵥ pairImage S t.1 t.2.1 p

include hq hc ht hm in
theorem square_gap_dot (hn : 4 ≤ S.card) (p : PairExpr) :
    |twice S T ⬝ᵥ pairImage S T.1 T.2.1 p -
      cutSquare S T ⬝ᵥ (p.proj T.1 T.2.1 *ᵥ cliqueVec (rest S T))| ≤
      p.bound * Real.sqrt (132 * deleteSize S.card) +
        p.bound * 1 * Real.sqrt (deleteSize S.card) := by
  have hs : S.Nonempty := card_pos.mp (by omega)
  let u := twice S T
  let v := cutSquare S T
  let P := p.proj T.1 T.2.1
  let b := cliqueVec S
  let d := cliqueVec (rest S T)
  have hp : matOpNormLe P p.bound := p.norm_proj hq hc ht
  have hg : (u - v) ⬝ᵥ (u - v) ≤ 132 * deleteSize S.card := twice_gap hq hc ht hm hn
  have ha : |(u - v) ⬝ᵥ P *ᵥ b| ≤ p.bound * Real.sqrt (132 * deleteSize S.card) := by
    refine (hp.abs_dotProduct_mulVec_le _ _).trans ?_
    rw [show b ⬝ᵥ b = 1 from dotProduct_cliqueVec_self hs, Real.sqrt_one, mul_one]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg) hp.1
  have hb : |v ⬝ᵥ P *ᵥ (b - d)| ≤ p.bound * 1 * Real.sqrt (deleteSize S.card) := by
    refine (hp.abs_dotProduct_mulVec_le _ _).trans ?_
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (sqrt_one_of_small (cutSquare_norm hq hc ht hn)) hp.1)
      (Real.sqrt_le_sqrt (clique_gap ht hn)) (Real.sqrt_nonneg _) (by have := hp.1; positivity)
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add ha hb))
  rw [sub_dotProduct, mulVec_sub, dotProduct_sub]
  change |u ⬝ᵥ P *ᵥ b - v ⬝ᵥ P *ᵥ d| = _
  congr 1
  ring

def squareCost (p : PairExpr) (n : ℝ) :=
  3 / n * (1 * p.bound + 1 * p.bound) +
    (p.bound * Real.sqrt (132 * deleteSize n) + p.bound * 1 * Real.sqrt (deleteSize n))

theorem squareCost_limit (p : PairExpr) : Tendsto (squareCost p) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℝ => 3 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  unfold squareCost
  simpa using (hn.mul_const (1 * p.bound + 1 * p.bound)).add
    ((((deleteSize_limit.const_mul 132).sqrt).const_mul p.bound).add
      (deleteSize_limit.sqrt.const_mul (p.bound * 1)))

include hq hc hm in
theorem square_sample (hn : 4 ≤ S.card) (p : PairExpr) :
    |restoredSquare S p - squareMean S p| ≤ squareCost p S.card := by
  have hs : S.Nonempty := card_pos.mp (by omega)
  have hn' : 3 ≤ S.card := by omega
  have hp := p.bound_nonneg
  let f := fun t : Option K × Option K × Option K =>
    twice S t ⬝ᵥ pairImage S t.1 t.2.1 p
  have hf : ∀ t ∈ S ×ˢ S ×ˢ S, |f t| ≤ 1 * p.bound := by
    intro t ht
    obtain ⟨hi,hj,_⟩ : t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S := by
      simpa only [mem_product] using ht
    exact (abs_dotProduct_le_sqrt _ _).trans
      (mul_le_mul (sqrt_one_of_small (twice_norm hq hs t))
        (pairImage_bound hq hc hi hj hn' p) (Real.sqrt_nonneg _) (by norm_num))
  have h := repeat_cost hn' f (by positivity) hf
  rw [restoredSquare, squareMean, squareCost, ← sub_add_sub_cancel _
    (𝔼 t ∈ orderedTriples S, f t)]
  refine (abs_add_le _ _).trans (add_le_add h ?_)
  rw [← expect_sub_distrib]
  exact abs_expect_le (fun _ ht => square_gap_dot hq hc ht hm hn p) (by positivity)

end

end Paley.Higher.ExchangeTree
