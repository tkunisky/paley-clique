/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ProductPairCost
public import Paley.Higher.PairSamplingExchange
public import Paley.Higher.BlendAlternatingMode
public import Paley.Higher.ExchangePairBalance

import Mathlib.Tactic

/-!
The cost of the four pair tests on a clique.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.BlendTree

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
open PairCert.Blend WideCert.Blend
open ResidualTree Row5FiniteFieldChart

theorem hc_abs : |cP| ≤ 1 := by norm_num [cP, centerC]

abbrev probes := ProductPairs.blendTest spec supp.real 7

theorem exchange_eq (S : Finset (Option K)) (i : Fin 4) :
    ProductPairs.actual cP S (ProductPairs.exchange i) =
      PairSampling.actual cP S (ExchangeTree.exchange i) := by
  simp only [ProductPairs.actual, ProductPairs.exchange, PairSampling.actual, ExchangeTree.exchange,
    map_sub, ProductPairs.read_term, ExchangeTree.read_term]
  rfl

def expense (S : Finset (Option K)) :=
  𝔼 i ∈ S, 𝔼 j ∈ S, WideCert.form BlendDual.mass (targets S i j)

def swapLoss (n : ℝ) :=
  |σ₀| * (23 * Real.sqrt (deleteSize n)) + |2 * σ₁| * (23 * Real.sqrt (deleteSize n))

def pairLoss (n b r e : ℝ) :=
  2 * ProductPairs.responseCosts cP n b r e probes +
    2 * γP * ProductPairs.PairWord.signed.linearError cP n b + swapLoss n +
      ProductPairs.costOfSampling bill n

theorem pairLoss_limit {ι : Type*} {l : Filter ι} {n b r e : ι → ℝ}
    (hn : Tendsto n l atTop) (hb : Tendsto b l (𝓝 cP))
    (hr : Tendsto r l (𝓝 cP)) (he : Tendsto e l (𝓝 0)) :
    Tendsto (fun i => pairLoss (n i) (b i) (r i) (e i)) l (𝓝 0) := by
  have h := ((deleteSize_limit.comp hn).sqrt.const_mul 23)
  have h₁ : Tendsto (fun i => swapLoss (n i)) l (𝓝 0) := by
    simpa [swapLoss] using (h.const_mul |σ₀|).add (h.const_mul |2*σ₁|)
  simpa using! ((((ProductPairs.responseCosts_limit cP hn hb hr he probes).const_mul
      2).add
    ((ProductPairs.linear_limit cP hn hb .signed).const_mul (2 * γP))).add h₁).add
      ((ProductPairs.costOfSampling_limit bill).comp hn)

theorem actual_add (S : Finset (Option K)) (s t : ProductPairs.Tests) :
    ProductPairs.actual cP S (s + t) = ProductPairs.actual cP S s + ProductPairs.actual
      cP S t := by
  simp only [ProductPairs.actual, map_add, expect_add_distrib]

theorem actual_scale (S : Finset (Option K)) (r : ℝ) (t : ProductPairs.Tests) :
    ProductPairs.actual cP S (r • t) = r * ProductPairs.actual cP S t := by
  simp only [ProductPairs.actual, map_smul, smul_eq_mul, ← mul_expect]

include hq hc in
theorem signed_first (hn : 4 ≤ S.card) :
    idealResponse S (exteriorMeanModel S) ≤
      ProductPairs.actual cP S (ProductPairs.first cP .signed) +
      ProductPairs.PairWord.signed.linearError cP S.card (cliqueCp S) := by
  have hs : S.Nonempty := card_pos.mp (by omega)
  have h := expect_le_expect (s := S) fun i hi =>
    expect_le_expect (s := S) fun j hj => ProductPairs.first_bound cP hq hc hi hj hn .signed
  simp only [expect_add_distrib, expect_const hs] at h
  refine (signed_lower hq hc (by omega)).trans (le_trans (le_of_eq ?_) h)
  exact expect_congr rfl fun i hi => expect_congr rfl fun j hj =>
    ProductPairs.pairImage_project hq hc hi hj (by omega) .signed (residualSign S i)

include hq hc in
theorem corrections_lower (hn : 4 ≤ S.card) (hv : FaceBound S) :
    2 * γP * idealResponse S (exteriorMeanModel S) ≤ ProductPairs.actual cP S corrections +
      2 * γP * ProductPairs.PairWord.signed.linearError cP S.card (cliqueCp S) +
        swapLoss S.card := by
  have h := signed_estimate (a := σ₀) (PairSampling.exchange_zero cP hq hc hn)
  have f := signed_estimate (a := 2 * σ₁) (PairSampling.exchange_one cP hq hc hc_abs hn hv)
  have hg : 0 ≤ 2 * γP := by norm_num [γP, shiftG]
  rw [corrections, actual_add, actual_add, actual_scale, actual_scale, actual_scale, swapLoss]
  rw [exchange_eq, exchange_eq]
  linarith only [(abs_le.mp h).1, (abs_le.mp f).1,
    mul_le_mul_of_nonneg_left (signed_first hq hc hn) hg]

include hq hc in
theorem price_lower (hn : 4 ≤ S.card) (hm : SmallMeans S) :
    0 ≤ ProductPairs.actual cP S (ProductPairs.price spec.M spec.c probes) + expense S +
      2 * ProductPairs.signalLoss cP S probes := by
  have hs : S.Nonempty := card_pos.mp (by omega)
  have h := expect_le_expect (s := S) fun i hi =>
    expect_le_expect (s := S) fun j hj =>
      ProductPairs.pair_lower cP hq hc hi hj hn hm valid.positive probes
  have hM : spec.M = BlendDual.mass := mass_eq
  simp only [expect_add_distrib, expect_const hs] at h
  change 0 ≤ ProductPairs.actual cP S (ProductPairs.price spec.M cP probes) +
    (𝔼 i ∈ S, 𝔼 j ∈ S, WideCert.form spec.M (targets S i j)) + _ at h
  rw [hM] at h ⊢
  exact h

theorem main_pair_lower {l : ℕ} [Fact l.Prime] (hp : l % 4 = 1)
    {A : Finset (Option (ZMod l))} (hA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → projConfR (ZMod l) x y = 1)
    (hn : 4 ≤ A.card) (hm : SmallMeans A) :
    2 * γP * idealResponse A (exteriorMeanModel A) - expense A +
      ProductPairs.exchanged cP squareConstant squareSlope A ≤
      state A (ProductPairs.matrix cP bill l) +
        pairLoss A.card (cliqueCp A) (TwoCopies.scale A) (PairSampling.offsetD cP A) := by
  have hq := card_zmod_mod_four _ hp
  have hv : FaceBound A := fun _ h => rest_hasse hp h
  have hb := (abs_le.mp (ProductPairs.sampling_bound cP hc_abs hp hA hn hm bill)).2
  rw [bill, actual_add, actual_add,
    ProductPairs.square_exchange hq hA cP squareConstant squareSlope hn] at hb
  change ProductPairs.actual cP A corrections +
    ProductPairs.actual cP A (ProductPairs.price spec.M spec.c probes) +
    ProductPairs.exchanged cP squareConstant squareSlope A - state A (ProductPairs.matrix cP bill l)
      ≤ ProductPairs.costOfSampling bill A.card at hb
  have h := price_lower hq hA hn hm
  rw [ProductPairs.signalLoss] at h
  rw [pairLoss]
  linarith only [hb, h, corrections_lower hq hA hn hv]

end

end Paley.Higher.BlendTree
