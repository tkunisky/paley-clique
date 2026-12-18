/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisLifts

import Mathlib.Tactic

/-!
Closure of the enlarged chart lifts under all powers, including the puncture correction.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.FourAxis

open Paley.Arithmetic AppendixAAdmissible AppendixAL2 AppendixAMellinStep
open MellinByConference.Curve.Convolution MellinBlocks
open MellinByConference.Curve.Convolution.Vertex
open Radial (Token Script project extent)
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

def power (L : Combo) : ℕ → Combo
  | 0 => promote dPlusCombo
  | k + 1 => times (power L k) L

theorem lift_power {hq : Fintype.card K % 4 = 1} {M : ChartMat K} {L : Combo}
    {R a n c : ℝ} (hM : Lift hq M L R a) (hn : Quartet.matOpNormLe M n) (hc : 1 ≤ c)
    (hnc : n ≤ c) (hac : a ≤ c) (k : ℕ) :
    Lift hq (M ^ k) (power L k) ((1 / 2 + k * R) * c ^ k) (c ^ k) := by
  induction k with
  | zero => simpa [power] using promote_lift (localOpenLift_one hq)
  | succ k ih =>
    have hR : 0 ≤ R := hM.1.nonneg
    have ha : 0 ≤ a := hM.2.1
    have hn0 : 0 ≤ n := hn.1
    have hc0 : 0 ≤ c := by linarith
    have hck : 0 ≤ c ^ k := pow_nonneg hc0 k
    have h := ih.mul hM hn
    rw [pow_succ M]
    refine h.mono ?_ ?_
    · have hRk : 0 ≤ (1 / 2 + k * R) := by positivity
      have h1 : (1 / 2 + k * R) * c ^ k * n ≤ (1 / 2 + k * R) * c ^ k * c :=
        mul_le_mul_of_nonneg_left hnc (by positivity)
      have h2 : c ^ k * R ≤ c ^ k * c * R :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hck hc) hR
      rw [pow_succ]
      push_cast
      nlinarith
    · rw [pow_succ]
      exact mul_le_mul_of_nonneg_left hac hck

theorem bounds_power {L : Combo} {W : ℝ} {Lc : ℕ}
    (hL : CostBound (fun _ => True) L W Lc) (k : ℕ) :
    CostBound (fun _ => True) (power L k) (W ^ k) (1 + k * Lc) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.zero_mul, add_zero]
    refine ⟨by norm_num [power, promote, dPlusCombo, l1Weight], fun t ht => ?_⟩
    simp only [power, promote, dPlusCombo, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> exact ⟨trivial, by decide⟩
  | succ k ih =>
    have h := ih.mul (R := fun _ => True) (fun _ _ _ _ => trivial) hL
    refine h.mono (le_of_eq (pow_succ W k).symm) (le_of_eq ?_)
    ring

end

end Paley.Higher.FourAxis
