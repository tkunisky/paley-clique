/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.BlendLimitingPayment
public import Paley.Higher.BlendUpper
public import Paley.Higher.ExchangeJointLimits

import Mathlib.Tactic

/-!
Exclude limiting prime cliques at 0.583 using the cubic path and the centered quartet square.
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

open FinalBoxBoundsAndExteriorReduction (ultrafilter_exists_limit)

variable {ι : Type*} {l : Filter ι} {K : ι → Type} [∀ i, Field (K i)]
  [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)] {S : ∀ i, Finset (Option (K i))}

open Row12IndependentMarkBridge SignedLines
open ExchangeTree
open PairCert.Blend Rows7To12ModelComparisonsPush WideCert.Blend
open ResidualTree Row5FiniteFieldChart Exterior FinalChartCoreAndRoundingBridge

theorem common_limit (u : Ultrafilter ι)
    (hq : ∀ i, Fintype.card (K i) % 4 = 1) (hn : ∀ i, 2 ≤ (S i).card)
    (hc : ∀ i, ∀ a ∈ S i, ∀ b ∈ S i, a ≠ b → projConfR (K i) a b = 1)
    (hr : Tendsto (fun i => TwoCopies.scale (S i)) (u : Filter ι) (𝓝 cP))
    (hx : Tendsto (fun i => ((S i).card : ℝ)⁻¹) (u : Filter ι) (𝓝 0))
    (hy : Tendsto (fun i => 1 / Real.sqrt (Fintype.card (K i) : ℝ)) (u : Filter ι) (𝓝 0))
    (hreg : ∀ᶠ i in (u : Filter ι), Regular (S i)) :
    ∃ a : ℝ, a ≤ 0 ∧ Tendsto (fun i => overall (S i)) (u : Filter ι) (𝓝 a) := by
  obtain ⟨d, hd⟩ := ultrafilter_exists_limit u (fun i => plan.shiftUnique (S i)) (M := 3)
    (hreg.mono fun i h => abs_expect_le (fun t ht => abs_le.mpr
      (plan.rest_bound (h.face t ht))) (by norm_num))
  have hjb : ∀ᶠ i in (u : Filter ι), |jUnique (S i)| ≤ 49 := by
    filter_upwards [hreg] with i h
    refine abs_expect_le (fun t ht => ?_) (by norm_num)
    have e := h.mean t (orderedTriples_subset ht)
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith only [e, abs_nonneg (markMean (S i) t), sq_abs (markMean (S i) t)]
  obtain ⟨j, hj⟩ := ultrafilter_exists_limit u _ hjb
  obtain ⟨q, hm⟩ := ultrafilter_exists_limit u (fun i => quartetMeanSq (S i))
    (M := 4) (hreg.mono fun _ h => h.q_bound)
  obtain ⟨w, hw⟩ := ultrafilter_exists_limit u (fun i => exteriorMeanModel (S i))
    (M := 2) (hreg.mono fun _ h => h.model_bound)
  obtain ⟨m₁,m₂,G,z,t,hm₁,hm₂,hG,hz,ht⟩ := extra_limits u hreg
  let Δ := q - 2 * (cP * d) - cP ^ 2
  have hH : Tendsto (fun i => fourthBias (S i)) (u : Filter ι) (𝓝 (cP * d)) := by
    have h₁ := limit_first hx (plan.limit_center hr hx hy hd hreg) hreg
    exact (hr.mul h₁).congr fun i =>
      (bias_exact (hq i) (hc i) (card_pos.mp (lt_of_lt_of_le (by decide) (hn i)))).symm
  have e : PairExterior.Stats S (u : Filter ι) cP Δ (cP * d) G m₂ := by
    refine ⟨center_positive, center_small, hq, hn, hc, hr, hx, hy, ?_, hH, hG, hm₂⟩
    rwa [show Δ + 2 * (cP * d) + cP ^ 2 = q by dsimp [Δ]; ring]
  have hzero := gramDrift_limit e.cp hr hH hm₁ hm₂ hG hz ht
  exact ⟨_, limiting_nonpos (variance e hreg hd) e.facts.1 e.facts.2,
    overall_limit e hreg hd hj hw hzero⟩

theorem no_sequence (ho : FourAxis.Rate) (seq : PrimeCliqueSeq)
    (hp : Tendsto seq.p atTop atTop)
    (hr : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 cP)) :
    False := by
  have : ∀ i, Fact (seq.p i).Prime := seq.prime
  have hn (i) : 4 ≤ (seq.S i).card := le_trans (by decide) (seq.card_ge_five i)
  have hq (i) := card_zmod_mod_four _ (seq.mod_four i)
  have hr' : Tendsto (fun i => TwoCopies.scale (seq.S i)) atTop (𝓝 cP) := by
    simpa only [TwoCopies.scale, ZMod.card] using hr
  have hx : Tendsto (fun i => ((seq.S i).card : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp seq.card_tendsto)
  have hy : Tendsto (fun i => 1 / Real.sqrt (Fintype.card (ZMod (seq.p i)) : ℝ))
      atTop (𝓝 0) := by
    simp only [ZMod.card, one_div]
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp hp))
  have hreg : ∀ᶠ i in atTop, Regular (seq.S i) := by
    filter_upwards [hr'.eventually (le_mem_nhds plan.low),
      hr'.eventually (ge_mem_nhds plan.high)] with i hlo hhi
    exact regular_prime (seq.mod_four i) (seq.clique i) (hn i) hlo hhi
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨a, ha, had⟩ := common_limit (S := seq.S) u hq (fun i => le_trans (by decide) (hn i))
    seq.clique (hr'.mono_left hu) (hx.mono_left hu) (hy.mono_left hu) (hu hreg)
  obtain ⟨ε, hε, hs⟩ := plan.blend_margin squareConstant squareSlope plan_inside
  have hi : ∀ᶠ i in atTop, plan.BlendStable squareConstant squareSlope (seq.S i) ε :=
    (hr'.prodMk_nhds (hy.prodMk_nhds hx)).eventually hs
  have he := upper ho seq hp hr _ (half_pos hε)
  have hl : ε / 2 ≤ a := by
    apply ge_of_tendsto had
    apply hu
    filter_upwards [hi, hreg, he] with i hi' hreg' he'
    linarith only [finite_balance hreg' hi', he']
  exact (half_pos hε).not_ge (hl.trans ha)

theorem blend_bound_of_rate (ho : FourAxis.Rate) :
    paleyCliqueConst < ((583 / 1000 : ℝ) : EReal) := by
  rw [← show cP = 583 / 1000 by norm_num [cP, centerC]]
  by_contra! he
  obtain ⟨seq, _, hp, hr⟩ :=
    SignedChainBridge.exists_primeCliqueSeq_of_le_paleyCliqueConst center_positive he
  exact no_sequence ho seq hp hr

theorem blend_bound : paleyCliqueConst < ((583 / 1000 : ℝ) : EReal) :=
  blend_bound_of_rate FourAxis.rate

end

end Paley.Higher.BlendTree
