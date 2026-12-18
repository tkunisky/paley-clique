/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisCubic
import all Paley.Arithmetic.Row5MellinCommutationCollapse
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import Mathlib.Tactic

/-!
Joint spectrum and transport of both signed pairs.
A conference step exchanges the axes of each pair.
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

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable (hq : Fintype.card K % 4 = 1)
local notation "M" => Matrix Kˣ Kˣ ℝ
local notation "D" => maskMat K true false

def Action (A : M) (η : MulChar K ℂ) (s : ℂ) (ζ : MulChar K ℂ) : Prop :=
  ∀ x : Kˣ, ∑ y : Kˣ, (A x y : ℂ) * η (y : K) = s * ζ (x : K)

theorem Action.mul {A B : M} {η ζ ξ : MulChar K ℂ} {s t : ℂ}
    (h : Action A ζ s ξ) (g : Action B η t ζ) : Action (A * B) η (s*t) ξ := by
  intro x
  simp only [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, g _, mul_left_comm _ t, ← Finset.mul_sum, h _]

theorem Action.ext {A B : M} (h : ∀ η, ∃ s ζ, Action A η s ζ ∧ Action B η s ζ) : A = B := by
  apply char_ext
  intro η x
  obtain ⟨s, ζ, e, f⟩ := h η
  exact (e x).trans (f x).symm

theorem d_action (η : MulChar K ℂ) : Action D η 1 (η * chiC K) := by
  intro x
  rw [one_mul]
  exact mask_action η x

def level (p : Pair) (η : MulChar K ℂ) : ℝ :=
  chebUHalf p.1 (Cube.multiplier η).re * chebUHalf p.2 (Cube.multiplier (η * chiC K)).re

theorem level_twist (p : Pair) (η : MulChar K ℂ) :
    level p (η * chiC K) = level p.swap η := by
  simp [level, mul_assoc η, chiC_mul_self, mul_comm]

include hq

theorem both_action (p : Pair) (η : MulChar K ℂ) :
    Action (Third.both K p.1 p.2) η (level p η) η := by
  have h (n : ℕ) (ξ : MulChar K ℂ) :
      Action (Third.op K n) ξ (chebUHalf n (Cube.multiplier ξ).re) ξ := cube_action hq n ξ
  have e := (((d_action (η * chiC K)).mul (h p.2 _)).mul (d_action η)).mul (h p.1 η)
  rw [mul_assoc η, chiC_mul_self, mul_one η] at e
  simpa only [Third.both, level, Complex.ofReal_mul, one_mul, mul_one, mul_comm] using e

theorem both_comm (p q : Pair) :
    Third.both K p.1 p.2 * Third.both K q.1 q.2 =
      Third.both K q.1 q.2 * Third.both K p.1 p.2 := by
  apply Action.ext
  intro η
  exact ⟨_, _, (both_action hq p η).mul (both_action hq q η),
    by rw [mul_comm (level p η : ℂ)]; exact (both_action hq q η).mul (both_action hq p η)⟩

theorem both_mellin (p q : Pair) :
    Third.both K p.1 p.2 * mellinOp K hq q.1 q.2 =
      mellinOp K hq q.1 q.2 * Third.both K p.1 p.2 := by
  apply Action.ext
  intro η
  have h : Action (mellinOp K hq q.1 q.2) η (mellinMult K hq q.1 q.2 η) η :=
    mellin_action hq _ _ _
  exact ⟨_, _, (both_action hq p η).mul h,
    by rw [mul_comm (level p η : ℂ)]; exact h.mul (both_action hq p η)⟩

theorem swap_both {A : M}
    (h : ∀ η, ∃ s, Action A η s (η * chiC K)) (p : Pair) :
    A * Third.both K p.1 p.2 = Third.both K p.2 p.1 * A := by
  apply Action.ext
  intro η
  obtain ⟨s, hs⟩ := h η
  refine ⟨_, _, hs.mul (both_action hq p η), ?_⟩
  rw [mul_comm s, ← show level p.swap (η * chiC K) = level p η by rw [level_twist, Prod.swap_swap]]
  exact (both_action hq p.swap _).mul hs

theorem mask_both (p : Pair) : D * Third.both K p.1 p.2 = Third.both K p.2 p.1 * D :=
  swap_both hq (fun η => ⟨_, d_action η⟩) p

theorem conf_both (p : Pair) :
    confTorusOp K * Third.both K p.1 p.2 = Third.both K p.2 p.1 * confTorusOp K :=
  swap_both hq (fun η => ⟨_, conf_action hq η⟩) p

end

end Paley.Higher.FourAxis
