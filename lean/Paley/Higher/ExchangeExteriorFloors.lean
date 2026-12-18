/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangeExteriorLimits

import Mathlib.Tactic

/-!
Sharp exterior payments from the retained rank and power limits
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

variable {Δ H G M : ℝ}
variable (e : Limits S l Δ H G M)

def powerCap {F : Type} [Field F] [Fintype F] [DecidableEq F] (A : Finset (Option F)) :=
  Real.sqrt (Exterior.moment A 2 * powerBound A (canonCutoff A)) / 4

def diagonalLimit (H G M : ℝ) := H + c17 ^ 2 * (M - G)

def exteriorLimit (Δ H G M : ℝ) :=
  c17 * G - Real.sqrt (Δ * (diagonalLimit H G M / 2))

def residualLimit (Δ H : ℝ) := Real.sqrt (H * (Δ * H)) / 4

namespace Limits

include e

theorem residual_le (i : ι) : rr (S i) ≤ powerCap (S i) := by
  have hd := (canonCutoff_props S e.size e.card).1 i
  rw [powerCap, le_div_iff₀' (by norm_num : (0 : ℝ) < 4)]
  exact Real.le_sqrt_of_sq_le (rr_sq_le (e.modfour i) (e.clique i) (e.size i) hd)

theorem residual :
    Tendsto (fun i => powerCap (S i)) l (𝓝 (residualLimit Δ H)) :=
  (e.Hlim.mul e.power).sqrt.div_const 4

theorem diagonal :
    Tendsto (fun i => diagonalCost (cliqueCp (S i)) (1 / Real.sqrt (Fintype.card (K i)))
      (TwoCopies.scale (S i)) (fourthBias (S i)) (H₆ (S i)) (M₂ (S i))) l
      (𝓝 (diagonalLimit H G M / 2)) := by
  have h := ((((((e.root.pow 2).const_sub 1).mul e.fourth).add
    ((e.scale.pow 2).mul e.two)).sub (((e.cp.pow 2).sub (e.root.pow 2)).mul e.sixth)).div_const
      2).sub ((e.scale.mul e.root).mul e.fourth)
  simp only [zero_pow two_ne_zero, sub_zero, one_mul, mul_zero, zero_mul] at h
  rw [show diagonalLimit H G M = H + c17 ^ 2 * M - c17 ^ 2 * G by unfold diagonalLimit; ring]
  exact h

theorem rem :
    Tendsto (fun i => remainderCost (cliqueCp (S i)) ((S i).card : ℝ)⁻¹
      (1 / Real.sqrt (Fintype.card (K i))) (fourthBias (S i)) (H₆ (S i))
      (TwoCopies.scale (S i))) l (𝓝 (c17 * G)) := by
  have h₁ := ((e.cp.const_mul 3).mul (e.card.const_sub 1)).mul
    (e.fourth.sub (((e.cp.pow 2).const_sub 1).mul e.card))
  have h₂ := (((e.card.const_mul 3).const_add (-4)).mul e.fourth).add
    ((e.card.sub (e.card.pow 2)).mul ((e.cp.pow 2).const_sub 1))
  have h := ((h₁.sub ((e.cp.const_mul 3).mul e.fourth)).add (e.scale.mul e.sixth)).add
    (e.root.mul h₂)
  simp only [zero_pow two_ne_zero, sub_zero, mul_one, mul_zero, sub_self, zero_add,
    zero_mul, add_zero] at h
  exact h

theorem floor :
    Tendsto (fun i => exteriorFloor (S i) (canonCutoff (S i))) l
      (𝓝 (exteriorLimit Δ H G M)) := by
  have hd := (canonCutoff_props S e.size e.card).2.1
  have h := (e.rem.sub (hd.mul e.total_fourth.sqrt)).sub (e.ranks.1.mul e.diagonal).sqrt
  rw [zero_mul, sub_zero] at h
  exact h

theorem lower (i : ι) :
    exteriorFloor (S i) (canonCutoff (S i)) ≤ 4 * exteriorMeanModel (S i) -
      3 * (cliqueCp (S i) * fourthBias (S i) + Z (S i)) :=
  centered_lower (e.modfour i) (e.clique i) (e.size i) ((canonCutoff_props S e.size e.card).1 i)

theorem facts [l.NeBot] : 0 ≤ H ∧ 0 ≤ diagonalLimit H G M := by
  have hG : 0 ≤ G := ge_of_tendsto' e.sixth fun _ => H₆_nonneg _
  have hM : 0 ≤ M := ge_of_tendsto' e.two fun _ => M₂_nonneg _
  have hGH := le_of_tendsto_of_tendsto e.sixth e.fourth
    (Eventually.of_forall fun i => H₆_le (e.modfour i) (e.clique i) (e.nonempty i))
  have hu : c17 ^ 2 ≤ 1 := by norm_num [c17, centerC]
  refine ⟨hG.trans hGH, ?_⟩
  unfold diagonalLimit
  linarith only [hGH, mul_le_mul_of_nonneg_right hu hG, mul_nonneg (sq_nonneg c17) hM]

end Limits

theorem residualLimit_le (hH : 0 ≤ H) (hd : Δ ≤ 4) : residualLimit Δ H ≤ H / 2 := by
  rw [residualLimit, div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by
    linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg H)]⟩

end

end Paley.Higher.ExchangeTree
