/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.VertexEnergy

import Mathlib.Tactic

/-!
Passing the model comparison to prime clique sequences
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.VertexTest

open Paley.FreeProb Paley.Quartet Paley.Spectral Paley.Tree
open CliqueFrameArithmeticBridge Row12TwoCopyOperatorBridge Row12FromOpenWordBridge
open Row12AndRows911BulkMomentsPush FiveFaceCliqueBridge
open Paley.Arithmetic Row5SineDiagonalization ChartToOpenPathComparison
open Filter Topology Matrix Finset
open scoped BigOperators

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {S : Finset (Option K)} {T : Option K × Option K × Option K}

open Rows7To12ModelComparisonsPush Realization
open SignedLines

variable (d : VertexTest)

open Row12IndependentMarkBridge Rows7To12FromOpenWordCascadePush
open Rows9And11And12OutlierSectorBridge
open scoped RealInnerProductSpace

def discounted (w : PairTest) (S : Finset (Option K)) :=
  d.energyMean S - w.m.a * pairJ d.c S - w.m.d * fourthBias S

def withExtra (w : PairTest) (C : Family) (seq : PrimeCliqueSeq) (k : ℕ) :=
  have : Fact (seq.p k).Prime := seq.prime k
  d.discounted w (seq.S k) + testValue seq C k

theorem cp_limit (seq : PrimeCliqueSeq) (hp : Tendsto seq.p atTop atTop)
    (hr : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 d.c)) :
    Tendsto (fun k => have : Fact (seq.p k).Prime := seq.prime k
                      cliqueCp (seq.S k)) atTop (𝓝 d.c) := by
  have : ∀ k, Fact (seq.p k).Prime := seq.prime
  have hr' : Tendsto (fun i => TwoCopies.scale (seq.S i)) atTop (𝓝 d.c) := by
    simpa only [TwoCopies.scale, ZMod.card] using hr
  have hy : Tendsto (fun i => 1 / Real.sqrt (Fintype.card (ZMod (seq.p i)) : ℝ))
      atTop (𝓝 0) := by
    simp only [ZMod.card, one_div]
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp hp))
  have h := hr'.sub hy
  rw [sub_zero] at h
  exact h.congr fun i => by rw [TwoCopies.scale_eq, add_sub_cancel_right]

theorem upper (ho : Rows6To23.OpenWordCancellationStmt)
    (hc : 0 < d.c) (ha : |d.c| ≤ 1) {w : PairTest} (hm : w.m.Positive)
    {C : Family} {f : Space ho → ℝ} (hl : Link ho C f)
    (h : ∀ x, ⟪x, d.chartTest ho x⟫ + (f x +
      (∑ a, PairCert.price ho d.c a w (d.inputs ho x)) / 6) ≤ 0)
    (seq : PrimeCliqueSeq) (hp : Tendsto seq.p atTop atTop)
    (hr : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 d.c)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, d.withExtra w C seq k ≤ ε := by
  have : ∀ k, Fact (seq.p k).Prime := seq.prime
  obtain ⟨hs,L,hL,he⟩ := hl.add (d.price_link ho w)
  have hf := combo_upper ho 1 d.terms hL hs (fun x => by rw [he]; exact h x) seq hc hp hr
  have hd := (errorSize_limit.comp
    (tendsto_natCast_atTop_atTop.comp hp)).const_mul d.correctionFactor
  have hw := w.error_limit (tendsto_natCast_atTop_atTop.comp seq.card_tendsto)
    (d.cp_limit seq hp hr)
  have hz := hd.add hw
  rw [mul_zero, zero_add] at hz
  intro ε hε
  filter_upwards [hf _ (half_pos hε), hz.eventually (ge_mem_nhds (half_pos hε))] with k hk he'
  have hq := card_zmod_mod_four _ (seq.mod_four k)
  have herr := d.state_correction ha hq (seq.clique k) (seq.card_ge_five k)
  have hw' := PairTest.finite (seq.mod_four k) (seq.clique k)
    (le_trans (by decide) (seq.card_ge_five k)) ha hm
  rw [ZMod.card] at herr
  simp only [testValue, map_add, d.state_combo hq, zero_add] at hk
  simp only [Function.comp_apply] at he'
  simp only [withExtra, discounted, testValue]
  linarith only [herr, hw', hk, he']

end

end Paley.Higher.VertexTest
