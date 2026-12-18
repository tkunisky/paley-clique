/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.PairSamplingPrice
public import Paley.Higher.PairSamplingExchange
public import Paley.Higher.Row23JointUpper
public import Paley.Higher.ExchangePairBalance

import Mathlib.Tactic

/-!
The cost of the four pair tests on a clique.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.RadialTree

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

open Rows7To12ModelComparisonsPush Rows9And11And12OutlierSectorBridge
open ExchangeTree
open PairCert.Row23 WideCert.Row23
open ResidualTree Row5FiniteFieldChart

theorem hc_abs : |c23| ≤ 1 := by norm_num [c23, centerC]

theorem matrix_eq (t : Tests) : PairSampling.matrix c23 t = matrix t := by
  have he : PairSampling.basic c23 = basic := by
    rw [PairSampling.basic, basic]
    have h : ExchangeTree.basic 3 =
        fun p => p.mixed squareStep (PairInput.unit.fam c23) := by
      change (fun p : PairExpr => p.mixed ExchangeTree.squareStep
        (PairInput.unit.fam ExchangeTree.c17)) = _
      rfl
    rw [h]
  unfold PairSampling.matrix matrix
  rw [he]

def expense (S : Finset (Option K)) :=
  𝔼 i ∈ S, 𝔼 j ∈ S, WideCert.form RadialDual.mass (targets S i j)

def swapLoss (n : ℝ) :=
  |σ₀| * (23 * Real.sqrt (deleteSize n)) + |2 * σ₁| * (23 * Real.sqrt (deleteSize n))

def pairLoss (n b r e : ℝ) :=
  2 * PairSampling.responseCosts c23 n b r e (spec.test 7) +
    2 * γ23 * PairExpr.signed.linearError c23 n b + swapLoss n + costOfSampling bill n

theorem pairLoss_limit {ι : Type*} {l : Filter ι} {n b r e : ι → ℝ}
    (hn : Tendsto n l atTop) (hb : Tendsto b l (𝓝 c23))
    (hr : Tendsto r l (𝓝 c23)) (he : Tendsto e l (𝓝 0)) :
    Tendsto (fun i => pairLoss (n i) (b i) (r i) (e i)) l (𝓝 0) := by
  have h := ((deleteSize_limit.comp hn).sqrt.const_mul 23)
  have h₁ : Tendsto (fun i => swapLoss (n i)) l (𝓝 0) := by
    simpa [swapLoss] using (h.const_mul |σ₀|).add (h.const_mul |2*σ₁|)
  simpa using! ((((PairSampling.responseCosts_limit c23 hn hb hr he (spec.test 7)).const_mul
      2).add
    ((PairSampling.linear_limit c23 hn hb .signed).const_mul (2 * γ23))).add h₁).add
      ((costOfSampling_limit bill).comp hn)

theorem actual_add (S : Finset (Option K)) (s t : Tests) :
    PairSampling.actual c23 S (s + t) = PairSampling.actual c23 S s + PairSampling.actual
      c23 S t := by
  simp only [PairSampling.actual, map_add, expect_add_distrib]

theorem actual_scale (S : Finset (Option K)) (r : ℝ) (t : Tests) :
    PairSampling.actual c23 S (r • t) = r * PairSampling.actual c23 S t := by
  simp only [PairSampling.actual, map_smul, smul_eq_mul, ← mul_expect]

include hq hc in
theorem signed_first (hn : 4 ≤ S.card) :
    idealResponse S (exteriorMeanModel S) ≤
      PairSampling.actual c23 S (ExchangeTree.first c23 .signed) +
      PairExpr.signed.linearError c23 S.card (cliqueCp S) := by
  have hs : S.Nonempty := card_pos.mp (by omega)
  have h := expect_le_expect (s := S) fun i hi =>
    expect_le_expect (s := S) fun j hj => PairSampling.first_bound c23 hq hc hi hj hn .signed
  simp only [expect_add_distrib, expect_const hs] at h
  refine (signed_lower hq hc (by omega)).trans (le_trans (le_of_eq ?_) h)
  exact expect_congr rfl fun i hi => expect_congr rfl fun j hj =>
    pairImage_project hq hc hi hj (by omega) _ _

include hq hc in
theorem corrections_lower (hn : 4 ≤ S.card) (hv : FaceBound S) :
    2 * γ23 * idealResponse S (exteriorMeanModel S) ≤ PairSampling.actual c23 S corrections +
      2 * γ23 * PairExpr.signed.linearError c23 S.card (cliqueCp S) + swapLoss S.card := by
  have h := signed_estimate (a := σ₀) (PairSampling.exchange_zero c23 hq hc hn)
  have f := signed_estimate (a := 2 * σ₁) (PairSampling.exchange_one c23 hq hc hc_abs hn hv)
  have hg : 0 ≤ 2 * γ23 := by norm_num [γ23, shiftG]
  rw [corrections, actual_add, actual_add, actual_scale, actual_scale, actual_scale, swapLoss]
  linarith only [(abs_le.mp h).1, (abs_le.mp f).1,
    mul_le_mul_of_nonneg_left (signed_first hq hc hn) hg]

include hq hc in
theorem price_lower (hn : 4 ≤ S.card) (hm : SmallMeans S) :
    0 ≤ PairSampling.actual c23 S (ExchangeTree.price spec.M spec.c (spec.test 7)) + expense S +
      2 * PairSampling.signalLoss c23 S (spec.test 7) := by
  have hs : S.Nonempty := card_pos.mp (by omega)
  have h := expect_le_expect (s := S) fun i hi =>
    expect_le_expect (s := S) fun j hj =>
      PairSampling.pair_lower c23 hq hc hi hj hn hm valid.positive (spec.test 7)
  have hM : spec.M = RadialDual.mass := mass_eq
  simp only [expect_add_distrib, expect_const hs] at h
  change 0 ≤ PairSampling.actual c23 S (ExchangeTree.price spec.M c23 (spec.test 7)) +
    (𝔼 i ∈ S, 𝔼 j ∈ S, WideCert.form spec.M (targets S i j)) + _ at h
  rw [hM] at h ⊢
  exact h

theorem main_pair_lower {l : ℕ} [Fact l.Prime] (hp : l % 4 = 1)
    {A : Finset (Option (ZMod l))} (hA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → projConfR (ZMod l) x y = 1)
    (hn : 4 ≤ A.card) (hm : SmallMeans A) :
    2 * γ23 * idealResponse A (exteriorMeanModel A) - expense A ≤
      state A (matrix bill l) +
        pairLoss A.card (cliqueCp A) (TwoCopies.scale A) (PairSampling.offsetD c23 A) := by
  have hq := card_zmod_mod_four _ hp
  have hv : FaceBound A := fun _ h => rest_hasse hp h
  have hb := (abs_le.mp (PairSampling.sampling_bound c23 hc_abs hp hA hn hm bill)).2
  rw [matrix_eq] at hb
  have he : PairSampling.actual c23 A bill =
      PairSampling.actual c23 A corrections + PairSampling.actual c23 A (ExchangeTree.price
      spec.M spec.c (spec.test 7)) := actual_add A _ _
  rw [he] at hb
  have h := price_lower hq hA hn hm
  rw [PairSampling.signalLoss] at h
  rw [pairLoss]
  linarith only [hb, h, corrections_lower hq hA hn hv]

end

end Paley.Higher.RadialTree
