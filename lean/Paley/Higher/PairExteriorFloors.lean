/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.PairExteriorLimits
public import Paley.Higher.ExchangeExteriorFloors

import Mathlib.Tactic

/-!
The floor for the exterior payment, at any limiting ratio in (0,1].
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.PairExterior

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
open ExchangeTree Rows7To12ModelComparisonsPush
open ResidualTree Row5FiniteFieldChart Exterior FinalChartCoreAndRoundingBridge

variable {c Δ H G M : ℝ}
variable (e : Stats S l c Δ H G M)

def diagonalLimit (c H G M : ℝ) := H + c ^ 2 * (M - G)

def exteriorLimit (c Δ H G M : ℝ) :=
  c * G - Real.sqrt (Δ * (diagonalLimit c H G M / 2))

namespace Stats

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
      (𝓝 (diagonalLimit c H G M / 2)) := by
  have h := ((((((e.root.pow 2).const_sub 1).mul e.fourth).add
    ((e.scale.pow 2).mul e.two)).sub (((e.cp.pow 2).sub (e.root.pow 2)).mul e.sixth)).div_const
      2).sub ((e.scale.mul e.root).mul e.fourth)
  simp only [zero_pow two_ne_zero, sub_zero, one_mul, mul_zero, zero_mul] at h
  rw [show diagonalLimit c H G M = H + c ^ 2 * M - c ^ 2 * G by unfold diagonalLimit; ring]
  exact h

theorem rem :
    Tendsto (fun i => remainderCost (cliqueCp (S i)) ((S i).card : ℝ)⁻¹
      (1 / Real.sqrt (Fintype.card (K i))) (fourthBias (S i)) (H₆ (S i))
      (TwoCopies.scale (S i))) l (𝓝 (c * G)) := by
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
      (𝓝 (exteriorLimit c Δ H G M)) := by
  have hd := (canonCutoff_props S e.size e.card).2.1
  have h := (e.rem.sub (hd.mul e.total_fourth.sqrt)).sub (e.ranks.1.mul e.diagonal).sqrt
  rw [zero_mul, sub_zero] at h
  exact h

theorem lower (i : ι) :
    exteriorFloor (S i) (canonCutoff (S i)) ≤ 4 * exteriorMeanModel (S i) -
      3 * (cliqueCp (S i) * fourthBias (S i) + Z (S i)) :=
  centered_lower (e.modfour i) (e.clique i) (e.size i) ((canonCutoff_props S e.size e.card).1 i)

theorem facts [l.NeBot] : 0 ≤ H ∧ 0 ≤ diagonalLimit c H G M := by
  have hG : 0 ≤ G := ge_of_tendsto' e.sixth fun _ => H₆_nonneg _
  have hM : 0 ≤ M := ge_of_tendsto' e.two fun _ => M₂_nonneg _
  have hGH := le_of_tendsto_of_tendsto e.sixth e.fourth
    (Eventually.of_forall fun i => H₆_le (e.modfour i) (e.clique i) (e.nonempty i))
  have hu := e.small
  refine ⟨hG.trans hGH, ?_⟩
  unfold diagonalLimit
  linarith only [hGH, mul_le_mul_of_nonneg_right hu hG, mul_nonneg (sq_nonneg c) hM]

end Stats

end

end Paley.Higher.PairExterior
