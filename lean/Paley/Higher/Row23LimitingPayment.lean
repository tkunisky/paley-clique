/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row23SamplingGap

import Mathlib.Tactic

/-!
The residual fee and all other corrections have nonpositive joint limit.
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

open FinalBoxBoundsAndExteriorReduction (ultrafilter_exists_limit)

variable {ι : Type*} {l : Filter ι} {K : ι → Type} [∀ i, Field (K i)]
  [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)] {S : ∀ i, Finset (Option (K i))}

open Row12IndependentMarkBridge SignedLines ExchangeTree
open PairExterior (Stats)
open PairCert.Row23 Rows7To12ModelComparisonsPush WideCert.Row23
open ResidualTree Row5FiniteFieldChart Exterior FinalChartCoreAndRoundingBridge

variable {Δ H G M : ℝ}

theorem center_positive : 0 < c23 := plan.positive

theorem center_small : c23 ^ 2 ≤ 1 := by norm_num [c23, centerC]

theorem mixed_payment {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    total23 / 4 * Real.sqrt (x * (y / 2)) ≤ α23 * x + pen23 * y := by
  have ha : 0 < α23 := by norm_num [α23, α]
  have hp : 0 < pen23 := plan.hpen
  have h := mul_le_mul_of_nonneg_right disc.le (mul_nonneg hx hy)
  have hs : 0 ≤ x * (y / 2) := by positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hs]
  linarith only [h, sq_nonneg (α23 * x - pen23 * y)]

def limiting (Δ d j w G M : ℝ) :=
  (plan.surplus c23 c23 d j w d j (Δ + 2 * (c23 * d) + c23 ^ 2) + β23 * w) -
    (α23 * c23 * M - (α23 + total23 / 4) * c23 * G) -
    total23 / 4 * PairExterior.exteriorLimit c23 Δ (c23 * d) G M +
    tailFee * (residualLimit Δ (c23 * d) - c23 * d / 2)

theorem limiting_nonpos {d j w : ℝ} (hΔ : Δ ∈ Set.Icc (0 : ℝ) 4)
    (hH : 0 ≤ c23 * d) (hu : 0 ≤ PairExterior.diagonalLimit c23 (c23 * d) G M) :
    limiting Δ d j w G M ≤ 0 := by
  have hx : 0 ≤ d + c23 * (M - G) := by
    apply nonneg_of_mul_nonneg_right _ center_positive
    unfold PairExterior.diagonalLimit at hu
    linarith only [hu]
  have hy := mul_nonneg center_positive.le hΔ.1
  have ht := mul_nonpos_of_nonneg_of_nonpos tailFee_pos.le
    (sub_nonpos.mpr (residualLimit_le hH hΔ.2))
  have hm := mixed_payment hx hy
  rw [show (d + c23 * (M - G)) * (c23 * Δ / 2) =
    Δ * (PairExterior.diagonalLimit c23 (c23 * d) G M / 2) by
      unfold PairExterior.diagonalLimit; ring] at hm
  simp only [limiting, EnergyPlan.surplus, EnergyPlan.innerPay, EnergyPlan.outerFloor,
    plan, vertex, αShift, PairExterior.exteriorLimit]
  linarith only [hm, ht]

variable {d j w : ℝ} (e : Stats S l c23 Δ (c23 * d) G M)
include e

theorem variance [l.NeBot] (hreg : ∀ᶠ i in l, Regular (S i))
    (hd : Tendsto (fun i => plan.shiftUnique (S i)) l (𝓝 d)) :
    Δ ∈ Set.Icc (0 : ℝ) 4 := by
  have hl := le_of_tendsto_of_tendsto ((hd.const_mul (2*c23)).const_add (c23^2))
    e.square (hreg.mono fun _ h => plan.q_unique_lower h.size)
  have hu := le_of_tendsto e.square
    (hreg.mono fun _ h => (le_abs_self _).trans h.q_bound)
  exact ⟨by linarith only [hl], by linarith only [hu, e.facts.1, sq_nonneg c23]⟩

theorem gap_limit : Tendsto (fun i => sampleGap (S i)) l (𝓝 0) := by
  have h := ((e.card.const_mul 3).mul_const (49+49)).add
    ((PairSampling.offset_limit c23 e.scale e.root e.card).abs.const_mul 14)
  simpa only [sampleGap, div_eq_mul_inv, mul_zero, zero_mul, abs_zero, add_zero] using h

theorem overall_limit (hreg : ∀ᶠ i in l, Regular (S i))
    (hd : Tendsto (fun i => plan.shiftUnique (S i)) l (𝓝 d))
    (hj : Tendsto (fun i => jUnique (S i)) l (𝓝 j))
    (hw : Tendsto (fun i => exteriorMeanModel (S i)) l (𝓝 w))
    (hg : Tendsto (fun i => finiteDrift (S i)) l (𝓝 0)) :
    Tendsto (fun i => overall (S i)) l (𝓝 (limiting Δ d j w G M)) := by
  have hd' := plan.limit_center e.scale e.card e.root hd hreg
  have h₁ := limit_first e.card hd' hreg
  have h₂ := limit_second e.card hj hreg
  have ha := (plan.limit_surplus e.cp e.scale h₁ h₂ hw hd' hj e.square).add
    (plan.limit_cost e.card e.scale e.root)
  have hp := (e.two.const_mul (α23 * c23)).sub (e.sixth.const_mul ((α23 + total23 / 4) * c23))
  have hl := ((ha.add (hw.const_mul β23)).sub hp).sub (e.floor.const_mul (total23 / 4))
  have ht := (e.residual.sub (e.fourth.div_const 2)).const_mul tailFee
  have h := ((hl.add ht).add ((gap_limit e).const_mul am)).add hg
  simp only [add_zero, mul_zero] at h
  exact h

end

end Paley.Higher.RadialTree
