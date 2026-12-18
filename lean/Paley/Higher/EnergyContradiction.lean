/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.EnergyLimits

import Mathlib.Tactic

/-!
The joint limit and the strict upper bound
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.EnergyPlan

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

variable (P : EnergyPlan)

local notation "c" => P.c

theorem adjusted_limit [l.NeBot] {d j q w : ℝ}
    (hq : ∀ i, Fintype.card (K i) % 4 = 1) (hn : ∀ i, 2 ≤ (S i).card)
    (hc : ∀ i, ∀ a ∈ S i, ∀ b ∈ S i, a ≠ b → projConfR (K i) a b = 1)
    (hr : Tendsto (fun i => TwoCopies.scale (S i)) l (𝓝 c))
    (hx : Tendsto (fun i => ((S i).card : ℝ)⁻¹) l (𝓝 0))
    (hy : Tendsto (fun i => 1 / Real.sqrt (Fintype.card (K i) : ℝ)) l (𝓝 0))
    (hreg : ∀ᶠ i in l, Regular (S i))
    (hd : Tendsto (fun i => P.shiftUnique (S i)) l (𝓝 d))
    (hj : Tendsto (fun i => jUnique (S i)) l (𝓝 j))
    (hm : Tendsto (fun i => quartetMeanSq (S i)) l (𝓝 q))
    (hw : Tendsto (fun i => exteriorMeanModel (S i)) l (𝓝 w)) :
    ∃ a : ℝ, a ≤ 0 ∧ Tendsto (fun i => P.adjustment (S i)) l (𝓝 a) := by
  have hd' := P.limit_center hr hx hy hd hreg
  have h₁ := limit_first hx hd' hreg
  have h₂ := limit_second hx hj hreg
  have hb : Tendsto (fun i => cliqueCp (S i)) l (𝓝 c) := by
    have h := hr.sub hy
    rw [sub_zero] at h
    exact h.congr fun i => by rw [TwoCopies.scale_eq, add_sub_cancel_right]
  have hH : Tendsto (fun i => extBiasMoment (K i) (S i) (S i)ᶜ) l (𝓝 (c * d)) := by
    refine (hr.mul h₁).congr (fun i => ?_)
    exact (TwoCopies.bias_eq (card_pos.mp (lt_of_lt_of_le (by decide) (hn i)))).symm
  have hp : 0 ≤ c * d := ge_of_tendsto hH (Eventually.of_forall fun i => by
    unfold extBiasMoment
    exact div_nonneg (sum_nonneg fun _ _ => by positivity) (by positivity))
  have hd₀ : 0 ≤ d := nonneg_of_mul_nonneg_right hp P.positive
  have hm' : c ^ 2 + 2 * c * d ≤ q :=
    le_of_tendsto_of_tendsto ((hd.const_mul (2*c)).const_add (c^2)) hm
      (hreg.mono fun _ h => P.q_unique_lower h.size)
  have hm₀ : c ^ 2 ≤ q := le_trans (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (by norm_num) P.positive.le) hd₀)) hm'
  have hl := sharper_exterior_mean P.positive hq hn hc hx hr hm hH hw
  refine ⟨_, P.surplus_nonpos (j := j) hd₀ hm₀ hl, ?_⟩
  have h := (P.limit_surplus hb hr h₁ h₂ hw hd' hj hm).add (P.limit_cost hx hr hy)
  rw [add_zero] at h
  exact h

theorem common_limit (u : Ultrafilter ι)
    (hq : ∀ i, Fintype.card (K i) % 4 = 1) (hn : ∀ i, 2 ≤ (S i).card)
    (hc : ∀ i, ∀ a ∈ S i, ∀ b ∈ S i, a ≠ b → projConfR (K i) a b = 1)
    (hr : Tendsto (fun i => TwoCopies.scale (S i)) (u : Filter ι) (𝓝 c))
    (hx : Tendsto (fun i => ((S i).card : ℝ)⁻¹) (u : Filter ι) (𝓝 0))
    (hy : Tendsto (fun i => 1 / Real.sqrt (Fintype.card (K i) : ℝ)) (u : Filter ι) (𝓝 0))
    (hreg : ∀ᶠ i in (u : Filter ι), Regular (S i)) :
    ∃ a : ℝ, a ≤ 0 ∧ Tendsto (fun i => P.adjustment (S i)) (u : Filter ι) (𝓝 a) := by
  obtain ⟨d, hd⟩ := ultrafilter_exists_limit u (fun i => P.shiftUnique (S i)) (M := 3)
    (hreg.mono fun i h => abs_expect_le (fun t ht => abs_le.mpr
      (P.rest_bound (h.face t ht))) (by norm_num))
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
  exact P.adjusted_limit hq hn hc hr hx hy hreg hd hj hm hw

def BoundedAbove (seq : PrimeCliqueSeq) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
    have : Fact (seq.p k).Prime := seq.prime k
    P.net (seq.S k) ≤ ε

theorem no_sequence (hI : P.Inside) (seq : PrimeCliqueSeq) (hA : P.BoundedAbove seq)
    (hp : Tendsto seq.p atTop atTop)
    (hr : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c)) :
    False := by
  have : ∀ i, Fact (seq.p i).Prime := seq.prime
  have hn (i) : 4 ≤ (seq.S i).card := le_trans (by decide) (seq.card_ge_five i)
  have hq (i) := card_zmod_mod_four _ (seq.mod_four i)
  have hr' : Tendsto (fun i => TwoCopies.scale (seq.S i)) atTop (𝓝 c) := by
    simpa only [TwoCopies.scale, ZMod.card] using hr
  have hx : Tendsto (fun i => ((seq.S i).card : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp seq.card_tendsto)
  have hy : Tendsto (fun i => 1 / Real.sqrt (Fintype.card (ZMod (seq.p i)) : ℝ))
      atTop (𝓝 0) := by
    simp only [ZMod.card, one_div]
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp hp))
  have hreg : ∀ᶠ i in atTop, Regular (seq.S i) := by
    filter_upwards [hr'.eventually (le_mem_nhds P.low),
      hr'.eventually (ge_mem_nhds P.high)] with i hlo hhi
    exact regular_prime (seq.mod_four i) (seq.clique i) (hn i) hlo hhi
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨a, ha, had⟩ := P.common_limit (S := seq.S) u hq (fun i => le_trans (by decide) (hn i))
    seq.clique (hr'.mono_left hu) (hx.mono_left hu) (hy.mono_left hu) (hu hreg)
  obtain ⟨ε, hε, hs⟩ := P.margin hI
  have hi : ∀ᶠ i in atTop, P.StableInside (seq.S i) ε :=
    (hr'.prodMk_nhds (hy.prodMk_nhds hx)).eventually hs
  have he := hA _ (half_pos hε)
  have hl : ε / 2 ≤ a := by
    apply ge_of_tendsto had
    apply hu
    filter_upwards [hi, hreg, he] with i hi' hreg' he'
    linarith only [P.balance hreg' hi', he']
  exact (half_pos hε).not_ge (hl.trans ha)

theorem strict (hI : P.Inside)
    (h : ∀ (seq : PrimeCliqueSeq), Tendsto seq.p atTop atTop →
      Tendsto (fun i => ((seq.S i).card : ℝ) / Real.sqrt (seq.p i : ℝ)) atTop (𝓝 c) →
      P.BoundedAbove seq) : paleyCliqueConst < (c : EReal) := by
  by_contra! he
  obtain ⟨seq, _, hp, hr⟩ :=
    SignedChainBridge.exists_primeCliqueSeq_of_le_paleyCliqueConst P.positive he
  exact P.no_sequence hI seq (h seq hp hr) hp hr

end

end Paley.Higher.EnergyPlan
