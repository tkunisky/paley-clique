/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangeLimitingPayment

import Mathlib.Tactic

/-!
Joint limits of the residual and moment corrections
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

open FinalBoxBoundsAndExteriorReduction (ultrafilter_exists_limit)

variable {ι : Type*} {l : Filter ι} {K : ι → Type} [∀ i, Field (K i)]
  [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)] {S : ∀ i, Finset (Option (K i))}

open Row12IndependentMarkBridge SignedLines
open PairCert.Row17 Rows7To12ModelComparisonsPush WideCert.Row17
open ResidualTree Row5FiniteFieldChart Exterior FinalChartCoreAndRoundingBridge

theorem extra_limits (u : Ultrafilter ι) (hreg : ∀ᶠ i in (u : Filter ι), Regular (S i)) :
    ∃ m₁ m₂ G z t : ℝ,
      Tendsto (fun i => M₁ (S i)) (u : Filter ι) (𝓝 m₁) ∧
      Tendsto (fun i => M₂ (S i)) (u : Filter ι) (𝓝 m₂) ∧
      Tendsto (fun i => H₆ (S i)) (u : Filter ι) (𝓝 G) ∧
      Tendsto (fun i => Vfull (S i) 3 2) (u : Filter ι) (𝓝 z) ∧
      Tendsto (fun i => Vfull (S i) 4 2) (u : Filter ι) (𝓝 t) := by
  have hM (i : ι) (h : Regular (S i)) : M₂ (S i) ≤ 49 :=
    (M₂_le h.nonempty).trans (second_le (small_of_regular h))
  obtain ⟨m₁, hm₁⟩ := ultrafilter_exists_limit u (fun i => M₁ (S i)) (M := 49)
    (hreg.mono fun i h => by
      rw [abs_of_nonneg (M₁_nonneg _)]
      exact (sub_nonneg.mp (second_ge h.nonempty)).trans (hM i h))
  obtain ⟨m₂, hm₂⟩ := ultrafilter_exists_limit u (fun i => M₂ (S i)) (M := 49)
    (hreg.mono fun i h => by rw [abs_of_nonneg (M₂_nonneg _)]; exact hM i h)
  obtain ⟨G, hG⟩ := ultrafilter_exists_limit u (fun i => H₆ (S i)) (M := 7)
    (hreg.mono fun _ h => by
      rw [abs_of_nonneg (H₆_nonneg _)]
      exact (H₆_le h.modfour h.clique h.nonempty).trans
        (fourth_le h.modfour h.clique h.nonempty (small_of_regular h)))
  obtain ⟨z, hz⟩ := ultrafilter_exists_limit u (fun i => Vfull (S i) 3 2) (M := 7)
    (hreg.mono fun _ h => V32_bound h.modfour h.clique h.nonempty (small_of_regular h))
  obtain ⟨t, ht⟩ := ultrafilter_exists_limit u (fun i => Vfull (S i) 4 2) (M := 7)
    (hreg.mono fun _ h => V42_bound h.modfour h.clique h.nonempty (small_of_regular h))
  exact ⟨m₁, m₂, G, z, t, hm₁, hm₂, hG, hz, ht⟩

theorem common_limit (u : Ultrafilter ι)
    (hq : ∀ i, Fintype.card (K i) % 4 = 1) (hn : ∀ i, 2 ≤ (S i).card)
    (hc : ∀ i, ∀ a ∈ S i, ∀ b ∈ S i, a ≠ b → projConfR (K i) a b = 1)
    (hr : Tendsto (fun i => TwoCopies.scale (S i)) (u : Filter ι) (𝓝 c17))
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
  let Δ := q - 2 * (c17 * d) - c17 ^ 2
  have hH : Tendsto (fun i => fourthBias (S i)) (u : Filter ι) (𝓝 (c17 * d)) := by
    have h₁ := limit_first hx (plan.limit_center hr hx hy hd hreg) hreg
    exact (hr.mul h₁).congr fun i =>
      (bias_exact (hq i) (hc i) (card_pos.mp (lt_of_lt_of_le (by decide) (hn i)))).symm
  have e : Limits S (u : Filter ι) Δ (c17 * d) G m₂ := by
    refine ⟨hq, hn, hc, hr, hx, hy, ?_, hH, hG, hm₂⟩
    rwa [show Δ + 2 * (c17 * d) + c17 ^ 2 = q by dsimp [Δ]; ring]
  have hzero := gramDrift_limit e.cp hr hH hm₁ hm₂ hG hz ht
  exact ⟨_, limiting_nonpos (e.variance hreg hd) e.facts.1 e.facts.2,
    e.overall_limit hreg hd hj hw hzero⟩

theorem no_sequence (ho : Rows6To23.OpenWordCancellationStmt) (seq : PrimeCliqueSeq)
    (hp : Tendsto seq.p atTop atTop)
    (hr : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c17)) :
    False := by
  have : ∀ i, Fact (seq.p i).Prime := seq.prime
  have hn (i) : 4 ≤ (seq.S i).card := le_trans (by decide) (seq.card_ge_five i)
  have hq (i) := card_zmod_mod_four _ (seq.mod_four i)
  have hr' : Tendsto (fun i => TwoCopies.scale (seq.S i)) atTop (𝓝 c17) := by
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
  obtain ⟨ε, hε, hs⟩ := plan.margin plan_inside
  have hi : ∀ᶠ i in atTop, plan.StableInside (seq.S i) ε :=
    (hr'.prodMk_nhds (hy.prodMk_nhds hx)).eventually hs
  have he := upper ho seq hp hr _ (half_pos hε)
  have hl : ε / 2 ≤ a := by
    apply ge_of_tendsto had
    apply hu
    filter_upwards [hi, hreg, he] with i hi' hreg' he'
    linarith only [finite_balance hreg' hi', he']
  exact (half_pos hε).not_ge (hl.trans ha)

theorem row17_of_openWord (ho : Rows6To23.OpenWordCancellationStmt) :
    paleyCliqueConst < ((5989 / 10000 : ℝ) : EReal) := by
  rw [← show c17 = 5989 / 10000 by norm_num [c17, centerC]]
  by_contra! he
  obtain ⟨seq, _, hp, hr⟩ :=
    SignedChainBridge.exists_primeCliqueSeq_of_le_paleyCliqueConst center_positive he
  exact no_sequence ho seq hp hr

end

end Paley.Higher.ExchangeTree
