/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangeTwoWeights
public import Paley.Higher.SignedResidualAverage
import Mathlib.Tactic

/-!
The cost of the joint test after averaging over the pair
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

def expense (S : Finset (Option K)) :=
  𝔼 i ∈ S, 𝔼 j ∈ S, WideCert.form ExchangeDual.mass (targets S i j)

def swapLoss (n : ℝ) :=
  |σ₀| * (23 * Real.sqrt (deleteSize n)) + |2 * σ₁| * (23 * Real.sqrt (deleteSize n))

def pairLoss (n b r e : ℝ) :=
  2 * responseCosts n b r e (spec.test 7) +
    2 * γ17 * PairExpr.signed.linearError c17 n b + swapLoss n + costOfSampling bill n

theorem pairLoss_limit {ι : Type*} {l : Filter ι} {n b r e : ι → ℝ}
    (hn : Tendsto n l atTop) (hb : Tendsto b l (𝓝 c17))
    (hr : Tendsto r l (𝓝 c17)) (he : Tendsto e l (𝓝 0)) :
    Tendsto (fun i => pairLoss (n i) (b i) (r i) (e i)) l (𝓝 0) := by
  have h := ((deleteSize_limit.comp hn).sqrt.const_mul 23)
  have h₁ : Tendsto (fun i => swapLoss (n i)) l (𝓝 0) := by
    simpa [swapLoss] using (h.const_mul |σ₀|).add (h.const_mul |2*σ₁|)
  simpa using! ((((responseCosts_limit hn hb hr he (spec.test 7)).const_mul 2).add
    ((linear_limit hn hb .signed).const_mul (2 * γ17))).add h₁).add
      ((costOfSampling_limit bill).comp hn)

theorem actual_add (S : Finset (Option K)) (s t : Tests) :
    actual S (s + t) = actual S s + actual S t := by
  simp only [actual, map_add, expect_add_distrib]

theorem actual_scale (S : Finset (Option K)) (r : ℝ) (t : Tests) :
    actual S (r • t) = r * actual S t := by
  simp only [actual, map_smul, smul_eq_mul, ← mul_expect]

include hq hc in
theorem signed_first (hn : 4 ≤ S.card) :
    idealResponse S (exteriorMeanModel S) ≤
      actual S (first c17 .signed) + PairExpr.signed.linearError c17 S.card (cliqueCp S) := by
  have hs : S.Nonempty := card_pos.mp (by omega)
  have h := expect_le_expect (s := S) fun i hi =>
    expect_le_expect (s := S) fun j hj => first_bound hq hc hi hj hn .signed
  simp only [expect_add_distrib, expect_const hs] at h
  refine (signed_lower hq hc (by omega)).trans (le_trans (le_of_eq ?_) h)
  exact expect_congr rfl fun i hi => expect_congr rfl fun j hj =>
    pairImage_project hq hc hi hj (by omega) _ _

include hq hc in
theorem corrections_lower (hn : 4 ≤ S.card) (hv : FaceBound S) :
    2 * γ17 * idealResponse S (exteriorMeanModel S) ≤ actual S corrections +
      2 * γ17 * PairExpr.signed.linearError c17 S.card (cliqueCp S) + swapLoss S.card := by
  have h := signed_estimate (a := σ₀) (exchange_zero hq hc hn)
  have f := signed_estimate (a := 2 * σ₁) (exchange_one hq hc hn hv)
  have hg : 0 ≤ 2 * γ17 := by norm_num [γ17, shiftG]
  rw [corrections, actual_add, actual_add, actual_scale, actual_scale, actual_scale, swapLoss]
  linarith only [(abs_le.mp h).1, (abs_le.mp f).1,
    mul_le_mul_of_nonneg_left (signed_first hq hc hn) hg]

include hq hc in
theorem price_lower (hn : 4 ≤ S.card) (hm : SmallMeans S) :
    0 ≤ actual S (price spec.M spec.c (spec.test 7)) + expense S +
      2 * signalLoss S (spec.test 7) := by
  have hs : S.Nonempty := card_pos.mp (by omega)
  have h := expect_le_expect (s := S) fun i hi =>
    expect_le_expect (s := S) fun j hj =>
      pair_lower hq hc hi hj hn hm valid.positive (spec.test 7)
  have hM : spec.M = ExchangeDual.mass := mass_eq
  simp only [expect_add_distrib, expect_const hs] at h
  change 0 ≤ actual S (price spec.M c17 (spec.test 7)) +
    (𝔼 i ∈ S, 𝔼 j ∈ S, WideCert.form spec.M (targets S i j)) + _ at h
  rw [hM] at h ⊢
  exact h

theorem main_pair_lower {l : ℕ} [Fact l.Prime] (hp : l % 4 = 1)
    {A : Finset (Option (ZMod l))} (hA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → projConfR (ZMod l) x y = 1)
    (hn : 4 ≤ A.card) (hm : SmallMeans A) :
    2 * γ17 * idealResponse A (exteriorMeanModel A) - expense A ≤
      state A (matrix bill l) +
        pairLoss A.card (cliqueCp A) (TwoCopies.scale A) (offsetD A) := by
  have hq := card_zmod_mod_four _ hp
  have hv : FaceBound A := fun _ h => rest_hasse hp h
  have hb := (abs_le.mp (sampling_bound hp hA hn hm bill)).2
  have he : actual A bill =
      actual A corrections + actual A (price spec.M spec.c (spec.test 7)) := actual_add A _ _
  rw [he] at hb
  have h := price_lower hq hA hn hm
  rw [signalLoss] at h
  rw [pairLoss]
  linarith only [hb, h, corrections_lower hq hA hn hv]

end

end Paley.Higher.ExchangeTree
