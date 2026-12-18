/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisGapMarks
import all Paley.FreeProb.ChartToOpenPathComparison
import Mathlib.Tactic

/-!
The averaged discrepancy is exactly the common diagonal on each clique chart.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.FourAxis

open Paley.Arithmetic AppendixAAdmissible AppendixAL2 AppendixAMellinStep
open MellinByConference MellinByConference.Curve.Convolution
open MellinByConference.Curve.Convolution.Vertex
open Paley.FreeProb Row5PunctureAndRuleCombinatorics Row5DetAndAltOpenPaths
open ChartToOpenPathComparison Row5SineDiagonalization
open Paley.Spectral Paley.Quartet Matrix Finset
open scoped Matrix
open Paley.FreeProb FiveFaceCliqueBridge Row12TwoCopyOperatorBridge CliqueFrameArithmeticBridge
open SignedLines (state state_eq state_unit testValue Marks rot)
open Rows9And11And12OutlierSectorBridge
open Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]
variable (hp : p % 4 = 1)

include hp

theorem gapAt_apply (σ : Marks) (x y : localSet (ZMod p))
    (h : x = y ∨ projConfR (ZMod p) (some x.val) (some y.val) = 1) :
    gapAt σ p x y = (lost (ZMod p) • (1 : ChartMat (ZMod p))) x y := by
  have hq := card_zmod_mod_four p hp
  rw [gapAt, localRestrict_eq_submatrix, Matrix.submatrix_apply,
    turnGap, permConj_apply_localToUnit hq, Matrix.smul_apply, smul_eq_mul]
  by_cases e : x = y
  · subst y
    rw [gap_diagonal hq, Matrix.one_apply_eq, mul_one]
  rw [gap_off hq, Matrix.one_apply_ne e, mul_zero]
  rw [projConfR_permLocal_aux hq]
  exact h.resolve_left e

theorem combinedGap_apply (x y : localSet (ZMod p))
    (h : x = y ∨ projConfR (ZMod p) (some x.val) (some y.val) = 1) :
    combinedGap p x y = (lost (ZMod p) • (1 : ChartMat (ZMod p))) x y := by
  rw [combinedGap, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  simp_rw [fun i => gapAt_apply hp (rot i) x y h]
  rw [Fin.sum_univ_three]
  ring

theorem gap_state {S : Finset (Option (ZMod p))}
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR (ZMod p) x y = 1) (hn : 5 ≤ S.card) :
    state S (combinedGap p) = lost (ZMod p) := by
  have hq := card_zmod_mod_four p hp
  calc
    _ = state S (lost (ZMod p) • (1 : ChartMat (ZMod p))) := by
      rw [state_eq, state_eq]
      refine Finset.expect_congr rfl fun t ht => ?_
      simp only [Matrix.mulVec, dotProduct]
      apply sum_congr rfl
      intro x _
      by_cases hx : cliqueChartVec S t x = 0
      · rw [hx, zero_mul, zero_mul]
      congr 1
      refine sum_congr rfl fun y _ => ?_
      by_cases hy : cliqueChartVec S t y = 0
      · rw [hy, mul_zero, mul_zero]
      have h := or_iff_not_imp_left.mpr (projConfR_eq_one_of_cliqueChartVec hq hc ht hx hy)
      rw [combinedGap_apply hp x y h]
    _ = _ := by rw [map_smul, smul_eq_mul, state_unit hq hc hn, mul_one]

omit hp in
theorem gap_vanishes (seq : PrimeCliqueSeq) (h : Tendsto seq.p atTop atTop) :
    Tendsto (fun k => testValue seq combinedGap k) atTop (𝓝 0) := by
  have hq : Tendsto (fun k => 3 / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp h))
  apply squeeze_zero_norm (fun k => ?_) hq
  let : Fact (seq.p k).Prime := seq.prime k
  have hb := lost_bound (card_zmod_mod_four _ (seq.mod_four k))
  rw [ZMod.card] at hb
  rw [Real.norm_eq_abs, testValue, gap_state (seq.mod_four k) (seq.clique k)
    (seq.card_ge_five k)]
  exact hb

end

end Paley.Higher.FourAxis
