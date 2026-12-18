/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ProductPairFormulas

import Mathlib.Tactic

/-!
Uniform error bounds on the linear and quadratic responses.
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

variable (c : ℝ)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {S : Finset (Option K)} {T : Option K × Option K × Option K}

open Row12IndependentMarkBridge Row12SpectralTailAndAnchorBridge AppendixAAdmissible

local notation "C" => projConfR K
local notation "U" => projU K

variable (hq : Fintype.card K % 4 = 1)
variable (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1)
variable (ht : T ∈ orderedTriples S)

open Row5DetAndAltOpenPaths Row5FiniteFieldChart

open ExchangeTree
open PairSampling (offsetD mean_shift)

variable {i j : Option K} (hi : i ∈ S) (hj : j ∈ S)

def missing (n : ℝ) (p : PairWord) := p.bound * Real.sqrt (deleteSize n)

def centering (e : ℝ) (p : PairWord) := |e| * p.bound

include hq hc hi hj in
theorem base_bound (hn : 3 ≤ S.card) (p : PairWord) :
    |pairImage S i j p ⬝ᵥ cliqueVec S| ≤ p.bound := by
  refine (abs_dotProduct_le_sqrt _ _).trans ?_
  rw [dotProduct_cliqueVec_self ⟨i,hi⟩, Real.sqrt_one, mul_one]
  exact pairImage_bound hq hc hi hj hn p

include hq hc hi hj in
theorem mean_bound (hn : 3 ≤ S.card) (p : PairWord) :
    |pairImage S i j p ⬝ᵥ meanColumn S i| ≤ p.bound := by
  rw [dot_cond ⟨i,hi⟩]
  refine abs_expect_le (fun k hk => ?_) p.bound_nonneg
  refine (abs_dotProduct_le_sqrt _ _).trans ?_
  have he : twoSign S i k ⬝ᵥ twoSign S i k = 1 :=
    full_norm hq hc ⟨i,hi⟩ (T := (i,j,k)) (by simp [hi,hj,hk]) 1
  rw [he, Real.sqrt_one, mul_one]
  exact pairImage_bound hq hc hi hj hn p

def PairWord.linearError (c n r : ℝ) (g : PairWord) :=
  g.bound * Real.sqrt (deleteSize n) + |r - c| * g.bound

def lastCost (n b r e : ℝ) (p : PairWord) :=
  |2 * b - c / 2| * missing n p + |(b - c) / 2| * p.bound +
    |(r - c) / 2| * (p.bound * 7) + |c / 2 * e| * p.bound

include hq hc hi hj in
theorem first_bound (hn : 4 ≤ S.card) (p : PairWord) :
    pairImage S i j p ⬝ᵥ residualSign S i ≤
      readAt (observed c S i j) (ProductPairs.first c p) + p.linearError c S.card (cliqueCp S) := by
  have hn' : 3 ≤ S.card := by omega
  have h₁ := defect_bound hq hc hi hj hn p
  have h₂ := signed_estimate (a := cliqueCp S - c) (base_bound hq hc hi hj hn' p)
  rw [first_formula c hq hc hi hj hn', PairWord.linearError]
  linarith only [(abs_le.mp h₁).1, (abs_le.mp h₂).1]

include hq hc hi hj in
theorem last_bound (hn : 4 ≤ S.card) (hm : SmallMeans S) (p : PairWord) :
    pairImage S i j p ⬝ᵥ project S i j 4 + pairImage S i j p ⬝ᵥ remainder S i j ≤
      readAt (observed c S i j) (ProductPairs.last c p) +
      lastCost c S.card (cliqueCp S) (TwoCopies.scale S) (offsetD c S) p := by
  have hn' : 3 ≤ S.card := by omega
  have h := signed_estimate (a := 2 * cliqueCp S - c/2) (defect_bound hq hc hi hj hn p)
  have f := signed_estimate (a := (cliqueCp S - c)/2) (mean_bound hq hc hi hj hn' p)
  have g := signed_estimate (a := c / 2 * offsetD c S) (base_bound hq hc hi hj hn' p)
  have he : |pairImage S i j p ⬝ᵥ bMean S i j| ≤ p.bound * 7 := by
    refine (abs_dotProduct_le_sqrt _ _).trans (mul_le_mul (pairImage_bound hq hc hi hj hn' p)
      ?_ (Real.sqrt_nonneg _) p.bound_nonneg)
    exact (Real.sqrt_le_sqrt (bMean_norm hi hj hm)).trans_eq (Real.sqrt_sq (by norm_num))
  have e := signed_estimate (a := (TwoCopies.scale S - c)/2) he
  rw [last_formula c hq hc hi hj hn', lastCost, missing]
  linarith only [(abs_le.mp h).1, (abs_le.mp f).1, (abs_le.mp g).2, (abs_le.mp e).1]

def responseCosts (n b r e : ℝ) (p : Fin 7 → PairWord) :=
  centering e (p 0) + (p 1).linearError c n b + missing n (p 3) +
    (p 4).linearError c n b + (PairWord.adj.cross (p 5)).linearError c n b +
    lastCost c n b r e (p 6)

variable {ι : Type*} {l : Filter ι} {n b r e : ι → ℝ}

theorem linear_limit (hn : Tendsto n l atTop) (hb : Tendsto b l (𝓝 c)) (p : PairWord) :
    Tendsto (fun i => p.linearError c (n i) (b i)) l (𝓝 0) := by
  simpa using! (((deleteSize_limit.comp hn).sqrt.const_mul p.bound).add
    ((hb.sub_const c).abs.mul_const p.bound))

theorem responseCosts_limit (hn : Tendsto n l atTop) (hb : Tendsto b l (𝓝 c))
    (hr : Tendsto r l (𝓝 c)) (he : Tendsto e l (𝓝 0)) (p : Fin 7 → PairWord) :
    Tendsto (fun i => responseCosts c (n i) (b i) (r i) (e i) p) l (𝓝 0) := by
  have hm (q : PairWord) : Tendsto (fun i => missing (n i) q) l (𝓝 0) := by
    simpa using! (deleteSize_limit.comp hn).sqrt.const_mul q.bound
  have h : Tendsto (fun i => lastCost c (n i) (b i) (r i) (e i) (p 6)) l (𝓝 0) := by
    simpa [lastCost] using ((((((hb.const_mul 2).sub_const (c/2)).abs.mul (hm (p 6))).add
      (((hb.sub_const c).div_const 2).abs.mul_const (p 6).bound)).add
      (((hr.sub_const c).div_const 2).abs.mul_const ((p 6).bound * 7))).add
      ((he.const_mul (c/2)).abs.mul_const (p 6).bound))
  simpa using! (((((he.abs.mul_const (p 0).bound).add (linear_limit c hn hb (p 1))).add
    (hm (p 3))).add (linear_limit c hn hb (p 4))).add
    (linear_limit c hn hb (PairWord.adj.cross (p 5)))).add h

end

end Paley.Higher.ProductPairs
