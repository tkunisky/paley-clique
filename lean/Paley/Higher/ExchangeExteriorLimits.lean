/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangeExteriorMinor

import Mathlib.Tactic

/-!
The exterior fourth moment and rank estimates on a common filter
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

structure Limits (S : ∀ i, Finset (Option (K i))) (l : Filter ι) (Δ H G M : ℝ) : Prop where
  modfour : ∀ i, Fintype.card (K i) % 4 = 1
  size : ∀ i, 2 ≤ (S i).card
  clique : ∀ i, ∀ a ∈ S i, ∀ b ∈ S i, a ≠ b → projConfR (K i) a b = 1
  scale : Tendsto (fun i => TwoCopies.scale (S i)) l (𝓝 c17)
  card : Tendsto (fun i => ((S i).card : ℝ)⁻¹) l (𝓝 0)
  root : Tendsto (fun i => 1 / Real.sqrt (Fintype.card (K i) : ℝ)) l (𝓝 0)
  square : Tendsto (fun i => quartetMeanSq (S i)) l (𝓝 (Δ + 2 * H + c17 ^ 2))
  fourth : Tendsto (fun i => fourthBias (S i)) l (𝓝 H)
  sixth : Tendsto (fun i => H₆ (S i)) l (𝓝 G)
  two : Tendsto (fun i => M₂ (S i)) l (𝓝 M)

theorem center_positive : 0 < c17 := plan.positive

variable {Δ H G M : ℝ}

namespace Limits

variable (e : Limits S l Δ H G M)
include e

theorem nonempty (i : ι) : (S i).Nonempty :=
  card_pos.mp (lt_of_lt_of_le (by decide) (e.size i))

theorem cp : Tendsto (fun i => cliqueCp (S i)) l (𝓝 c17) := by
  have h := e.scale.sub e.root
  rw [sub_zero] at h
  exact h.congr fun i => by rw [TwoCopies.scale_eq, add_sub_cancel_right]

theorem scale_sq :
    Tendsto (fun i => ((S i).card : ℝ) ^ 2 / Fintype.card (K i)) l (𝓝 (c17 ^ 2)) := by
  refine (e.scale.pow 2).congr fun i => ?_
  rw [TwoCopies.scale, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

theorem inverse : Tendsto (fun i => (Fintype.card (K i) : ℝ)⁻¹) l (𝓝 0) := by
  have h := e.root.pow 2
  simp only [one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), zero_pow two_ne_zero] at h
  exact h

theorem Hlim : Tendsto (fun i => Exterior.moment (S i) 2) l (𝓝 H) :=
  e.fourth.congr fun i => (moment_two (e.modfour i) (e.clique i) (e.nonempty i)).symm

theorem ranks :
    Tendsto (fun i => rankRemainder (S i) (lowRows (S i) (canonCutoff (S i)))) l (𝓝 Δ) ∧
      Tendsto (fun i => rankRemainder (S i) ∅) l (𝓝 (Δ + 2 / c17 ^ 2)) := by
  obtain ⟨hdp, _, hcut⟩ := canonCutoff_props S e.size e.card
  exact ExteriorLimit.rank_remainders center_positive e.modfour e.size e.clique
    e.card e.scale e.square hdp hcut e.Hlim

theorem power :
    Tendsto (fun i => powerBound (S i) (canonCutoff (S i))) l (𝓝 (Δ * H)) := by
  obtain ⟨hdp, hd, hcut⟩ := canonCutoff_props S e.size e.card
  obtain ⟨ht, he⟩ := ExteriorLimit.density e.modfour e.size e.card e.scale hdp hcut
  obtain ⟨h₁, h₂⟩ := e.ranks
  have hs := e.scale_sq
  have hc := center_positive
  have hhi : Tendsto (fun i => fourthCap (S i) (lowRows (S i) (canonCutoff (S i)))) l
      (𝓝 Δ) := by
    have h := h₁.add (((ht.sub he).const_mul 2).div hs (by positivity))
    norm_num at h
    exact h
  have hlo : Tendsto (fun i => fourthCap (S i) ∅) l (𝓝 (Δ + 2 / c17 ^ 2 + 2 / c17 ^ 2)) := by
    have h := h₂.add ((ht.const_mul 2).div hs (by positivity))
    simp only [fourthCap, card_empty, Nat.cast_zero, zero_div, sub_zero]
    rw [mul_one] at h
    exact h
  have h := ((hd.sqrt.const_add 1).pow 3).mul ((hhi.mul e.Hlim).add (hd.sqrt.mul hlo))
  simp only [Real.sqrt_zero, add_zero, one_pow, one_mul, zero_mul] at h
  exact h

theorem total_fourth :
    Tendsto (fun i => centeredFourthTotal (K i) (S i) / Fintype.card (K i)) l
      (𝓝 (Δ + 2 * H + c17 ^ 2 + 2 / c17 ^ 2)) := by
  have hx := e.card
  have hy := e.inverse
  have hc := center_positive
  have h₁ := (((hx.const_sub 1).mul ((hx.const_mul 2).const_sub 1)).mul
    ((hx.const_mul 3).const_sub 1)).mul e.square
  have h₂ := ((((((hx.const_sub 1).const_mul 3).mul ((hy.const_sub 1).pow 2)).add
    hx).sub_const 2).add ((hy.const_add 1).pow 2)).div e.scale_sq (by positivity)
  have h₃ := (((hx.const_mul 6).mul hy).mul (hx.const_sub 1)).mul ((hx.const_mul 2).const_sub 1)
  have h := (h₁.add h₂).add h₃
  norm_num at h
  exact h.congr fun i => (normalizedFourth_eq (e.nonempty i)).symm

end Limits

end

end Paley.Higher.ExchangeTree
