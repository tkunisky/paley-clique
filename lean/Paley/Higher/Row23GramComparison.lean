/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row23PairBalance
public import Paley.Higher.Row17GramComparison

import Mathlib.Tactic

/-!
Compare the value of the four-axis tests with the finite Gram cost.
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

def contrastValue (S : Finset (Option K)) :=
  θ23 * independentCubic S + j23 * fourMean S (fun a _ => a) + l23 * fourMean S third -
    (cliqueCp S * j23 + q23) * altMean S

def loss (n b r e : ℝ) :=
  |θ23| * samplingError n + |j23| * sampling n + |l23| * sampling n +
    |-(c23 * j23 + q23)| * sampling n + |j23| * |b - c23| +
    pairLoss n b r e

include hq hc in
theorem change_center (hs : S.Nonempty) :
    (c23 - cliqueCp S) * j23 * altMean S ≤ |j23| * |cliqueCp S - c23| := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul, abs_sub_comm, mul_comm _ |j23|]
  exact mul_le_of_le_one_right (by positivity) (altMean_bound hq hc hs)

theorem finite_lower {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    {S : Finset (Option (ZMod p))} (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR (ZMod p) x y = 1)
    (hn : 4 ≤ S.card) (hm : SmallMeans S) :
    contrastValue S + 2 * γ23 * idealResponse S (exteriorMeanModel S) - expense S ≤
      state S (extra p) + loss S.card (cliqueCp S) (TwoCopies.scale S)
        (PairSampling.offsetD c23 S) := by
  have hq := card_zmod_mod_four _ hp
  have hs : S.Nonempty := card_pos.mp (by omega)
  have h₁ := weighted_loss θ23 (SignedLines.sampling_bound hq hS hn)
  have h₂ := weighted_loss j23 (four_sample hp hS hn (fun a _ => a))
  have h₃ := weighted_loss l23 (four_sample hp hS hn third)
  have h₄ := weighted_loss (-(c23 * j23 + q23)) (alt_sample hp hS hn)
  have h₅ := change_center hq hS hs
  have h₆ := main_pair_lower hp hS hn hm
  simp only [contrastValue, loss, extra, plain, map_add, map_smul,
    smul_eq_mul, cubic_projective hp hS hn]
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

theorem loss_limit {ι : Type*} {l : Filter ι} {n b r e : ι → ℝ}
    (hn : Tendsto n l atTop) (hb : Tendsto b l (𝓝 c23))
    (hr : Tendsto r l (𝓝 c23)) (he : Tendsto e l (𝓝 0)) :
    Tendsto (fun i => loss (n i) (b i) (r i) (e i)) l (𝓝 0) := by
  have hs := sampling_limit.comp hn
  have ht := (samplingError_limit.comp hn).const_mul |θ23|
  have h := ((((ht.add (hs.const_mul |j23|)).add (hs.const_mul |l23|)).add
    (hs.const_mul |-(c23 * j23 + q23)|)).add
    ((hb.sub_const c23).abs.const_mul |j23|)).add
    (pairLoss_limit hn hb hr he)
  simpa [loss, Function.comp_def] using h

def value (S : Finset (Option K)) :=
  vertex.energyMean S +
    (contrastValue S + 2 * γ23 * idealResponse S (exteriorMeanModel S) - expense S)

theorem upper (ho : FourAxis.Rate) (seq : PrimeCliqueSeq)
    (hp : Tendsto seq.p atTop atTop)
    (hr : Tendsto (fun i => ((seq.S i).card : ℝ) / Real.sqrt (seq.p i : ℝ)) atTop (𝓝 c23)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      have : Fact (seq.p k).Prime := seq.prime k
      value (seq.S k) ≤ ε := by
  have : ∀ i, Fact (seq.p i).Prime := seq.prime
  have hn (i) : 4 ≤ (seq.S i).card := le_trans (by decide) (seq.card_ge_five i)
  have hr' : Tendsto (fun i => TwoCopies.scale (seq.S i)) atTop (𝓝 c23) := by
    simpa only [TwoCopies.scale, ZMod.card] using hr
  have hx : Tendsto (fun i => ((seq.S i).card : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp seq.card_tendsto)
  have hy : Tendsto (fun i => 1 / Real.sqrt (Fintype.card (ZMod (seq.p i)) : ℝ))
      atTop (𝓝 0) := by
    simp only [ZMod.card, one_div]
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp hp))
  have h := joint_upper ho seq hp hr
  have hd := loss_limit (tendsto_natCast_atTop_atTop.comp seq.card_tendsto)
    (vertex.cp_limit seq hp hr) hr' (PairSampling.offset_limit c23 hr' hy hx)
  intro ε hε
  filter_upwards [h _ (half_pos hε), hd.eventually (ge_mem_nhds (half_pos hε)),
    hr'.eventually (le_mem_nhds (show 1/2 < c23 from plan.low)),
    hr'.eventually (ge_mem_nhds (show c23 < 1 from plan.high))] with k hk he hlo hhi
  have hm := small_means (seq.mod_four k) (seq.clique k) (le_trans (by decide) (hn k)) hlo hhi
  have hl := finite_lower (seq.mod_four k) (seq.clique k) (hn k) hm
  simp only [evaluated, testValue] at hk
  simp only [Function.comp_apply] at he
  change value (seq.S k) ≤ ε
  rw [value]
  linarith only [hk, he, hl]

end

end Paley.Higher.RadialTree
