/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.BlendGramComparison
public import Paley.Higher.BlendJointUpper
import Mathlib.Tactic

/-!
Upper bound for the corrected energy in the large-prime limit.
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

theorem upper (ho : FourAxis.Rate) (seq : PrimeCliqueSeq)
    (hp : Tendsto seq.p atTop atTop)
    (hr : Tendsto (fun i => ((seq.S i).card : ℝ) / Real.sqrt (seq.p i : ℝ)) atTop (𝓝 cP)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      have : Fact (seq.p k).Prime := seq.prime k
      value (seq.S k) ≤ ε := by
  have : ∀ i, Fact (seq.p i).Prime := seq.prime
  have hn (i) : 4 ≤ (seq.S i).card := le_trans (by decide) (seq.card_ge_five i)
  have hr' : Tendsto (fun i => TwoCopies.scale (seq.S i)) atTop (𝓝 cP) := by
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
    (vertex.cp_limit seq hp hr) hr' (PairSampling.offset_limit cP hr' hy hx)
  intro ε hε
  filter_upwards [h _ (half_pos hε), hd.eventually (ge_mem_nhds (half_pos hε)),
    hr'.eventually (le_mem_nhds (show 1/2 < cP from plan.low)),
    hr'.eventually (ge_mem_nhds (show cP < 1 from plan.high))] with k hk he hlo hhi
  have hm := small_means (seq.mod_four k) (seq.clique k) (le_trans (by decide) (hn k)) hlo hhi
  have hl := finite_lower (seq.mod_four k) (seq.clique k) (hn k) hm
  simp only [evaluated, testValue] at hk
  simp only [Function.comp_apply] at he
  change value (seq.S k) ≤ ε
  rw [value]
  linarith only [hk, he, hl]

end

end Paley.Higher.BlendTree
