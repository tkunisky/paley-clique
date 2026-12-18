/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisCombinations

import Mathlib.Tactic

/-!
Extend the chart lifts from ChartToOpenPathComparison by inserting zero cubic degrees.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.FourAxis

open Paley.Arithmetic AppendixAAdmissible AppendixAL2 AppendixAMellinStep
open MellinByConference.Curve.Convolution MellinBlocks
open MellinByConference.Curve.Convolution.Vertex
open SquareAxis (Token Script project extent)
open Paley.FreeProb Row5PureCovariantMarginalClosure
open Row5MellinCommutationCollapsePush Row5CycleWitnessAndBalancedCovClosure
open Row5PunctureAndRuleCombinatorics Row5DetRuleAndCenterComplete
open Row5RuleAndCenterClosing Row5DetAndAltOpenPaths Row5SineDiagonalization
open AmalgamatedCentering NonRetainedDetSheafPush TwistedNonRetainedClosing
open Finset Polynomial.Chebyshev
open scoped Matrix
open Row10AndRow7OpenWordBridge ChartToOpenPathComparison CliqueFrameArithmeticBridge
open Rows6And8And10ChartBridge Rows9And11And12OutlierSectorBridge

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def inject : OpenLetter → Token
  | .det d => .det d
  | .ordinary n => .ordinary n
  | .mellin a b => .mellin a b 0 0 0 0

def embed (w : OpenPath) : Script := w.map inject

def promote (L : OpenCombo) : Combo := L.map fun t => (t.1, embed t.2)

theorem matrix_inject (hq : Fintype.card K % 4 = 1) (l : OpenLetter) :
    QuartetSquare.matrix hq (inject l) = evalOpenLetter K hq l := by
  cases l with
  | det | ordinary => rfl
  | mellin a b => exact (six_old hq a b 0 0).trans (four_old hq a b)

theorem eval_embed (hq : Fintype.card K % 4 = 1) (w : OpenPath) :
    QuartetSquare.eval hq (embed w) = evalOpenPath K hq w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [show embed (l :: w) = inject l :: embed w from rfl, QuartetSquare.eval, matrix_inject, ih]
    rfl

theorem run_promote (hq : Fintype.card K % 4 = 1) (L : OpenCombo) :
    runCombo K hq (promote L) = evalCombo K hq L := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    rw [show promote (t :: L) = (t.1, embed t.2) :: promote L from rfl,
      runCombo_cons, evalCombo_cons, ih, eval_embed]

def Lift (hq : Fintype.card K % 4 = 1) (M : ChartMat K) (L : Combo) (R a : ℝ) :
    Prop :=
  RemBound (localTorusExt M - runCombo K hq L) R ∧ Quartet.matOpNormLe (runCombo K hq L) a

variable {hq : Fintype.card K % 4 = 1}

theorem Lift.mono {M : ChartMat K} {L : Combo} {R R' a a' : ℝ}
    (h : Lift hq M L R a) (hR : R ≤ R') (ha : a ≤ a') : Lift hq M L R' a' :=
  ⟨h.1.mono hR, matOpNormLe_mono h.2 ha⟩

theorem Lift.add {M N : ChartMat K} {L L' : Combo} {R R' a a' : ℝ}
    (hM : Lift hq M L R a) (hN : Lift hq N L' R' a') :
    Lift hq (M + N) (L ++ L') (R + R') (a + a') := by
  refine ⟨?_, ?_⟩
  · have h := hM.1.add hN.1
    rwa [localTorusExt_add, runCombo_append, show ∀ A B C D : Matrix Kˣ Kˣ ℝ,
      A + B - (C + D) = (A - C) + (B - D) from fun A B C D => by abel]
  · rw [runCombo_append]
    exact Quartet.matOpNormLe_add hM.2 hN.2

theorem Lift.smul {M : ChartMat K} {L : Combo} {R a : ℝ}
    (hM : Lift hq M L R a) (r : ℝ) :
    Lift hq (r • M) (scaleCombo r L) (|r| * R) (|r| * a) := by
  refine ⟨?_, ?_⟩
  · rw [localTorusExt_smul, runCombo_scaleCombo, ← smul_sub]
    exact ChartToOpenPathComparison.remBound_smul hM.1 r
  · rw [runCombo_scaleCombo]
    exact Quartet.matOpNormLe_smul hM.2 r

theorem Lift.sub {M N : ChartMat K} {L L' : Combo} {R R' a a' : ℝ}
    (hM : Lift hq M L R a) (hN : Lift hq N L' R' a') :
    Lift hq (M - N) (L ++ scaleCombo (-1) L') (R + R') (a + a') := by
  have h := hM.add (hN.smul (-1))
  rw [abs_neg, abs_one, one_mul, one_mul, neg_one_smul, ← sub_eq_add_neg] at h
  exact h

/-- If `M` lifts with remainder `R` and `N` lifts with remainder `R'`, then
`M N` lifts to the concatenation product with remainder `R ‖N‖ + ‖L‖ R'`. -/
theorem Lift.mul {M N : ChartMat K} {L L' : Combo} {R R' a a' n : ℝ}
    (hM : Lift hq M L R a) (hN : Lift hq N L' R' a')
    (hNn : Quartet.matOpNormLe N n) :
    Lift hq (M * N) (times L L') (R * n + a * R') (a * a') := by
  refine ⟨?_, ?_⟩
  · have h := (hM.1.mul_right (matOpNormLe_localTorusExt hNn)).add (hN.1.mul_left hM.2)
    rw [localTorusExt_mul, runCombo_times]
    convert h using 1
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    abel
  · rw [runCombo_times]
    exact Quartet.matOpNormLe_mul hM.2 hN.2

theorem abs_normTrace {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    {M : ChartMat (ZMod p)} {L : Combo} {R a : ℝ}
    (h : Lift (Row5SineDiagonalization.card_zmod_mod_four p hp) M L R a) :
    |normTrace M - torusFactor p *
        evalLin (traceWord (ZMod p) (Row5SineDiagonalization.card_zmod_mod_four p hp)) L| ≤
      torusFactor p * (R / ((p : ℝ) - 1)) := by
  have hcard : (Fintype.card (ZMod p)ˣ : ℝ) = (p : ℝ) - 1 := by
    rw [card_units_eq_sub_one, ZMod.card]
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    rw [← hcard]; exact Nat.cast_pos.mpr Fintype.card_pos
  rw [normTrace_eq_torusFactor_mul, ← trace_runCombo_div, ← mul_sub, ← sub_div,
    ← Matrix.trace_sub, abs_mul, abs_of_nonneg torusFactor_nonneg, hcard, abs_div,
    abs_of_pos hp1]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h.1.abs_trace_le hp1.le)
    torusFactor_nonneg

theorem promote_lift {M : ChartMat K} {L : OpenCombo} {R a : ℝ}
    (h : LocalOpenLift hq M L R a) : Lift hq M (promote L) R a := by
  rw [Lift, run_promote]
  exact h

end

end Paley.Higher.FourAxis
