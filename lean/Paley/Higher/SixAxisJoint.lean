/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.SixAxisSquare
import all Paley.Arithmetic.Row5MellinCommutationCollapse
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import Mathlib.Tactic

/-!
Both new axes commute with the previous four. The mask and conference step exchange the pair.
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

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable (hq : Fintype.card K % 4 = 1)
local notation "M" => Matrix Kˣ Kˣ ℝ
local notation "D" => maskMat K true false

def sqLevel (p : Pair) (η : MulChar K ℂ) : ℝ :=
  chebUHalf p.1 (QuartetSquare.multiplier η).re *
    chebUHalf p.2 (QuartetSquare.multiplier (η * chiC K)).re

theorem sqLevel_twist (p : Pair) (η : MulChar K ℂ) :
    sqLevel p (η * chiC K) = sqLevel p.swap η := by
  simp [sqLevel, mul_assoc η, chiC_mul_self, mul_comm]

theorem sqpair_action (p : Pair) (η : MulChar K ℂ) :
    Action (QuartetSquare.both K p.1 p.2) η (sqLevel p η) η := by
  have h (n : ℕ) (ξ : MulChar K ℂ) :
      Action (QuartetSquare.op K n) ξ (chebUHalf n (QuartetSquare.multiplier ξ).re) ξ :=
    square_action n ξ
  have e := (((d_action (η * chiC K)).mul (h p.2 _)).mul (d_action η)).mul (h p.1 η)
  rw [mul_assoc η, chiC_mul_self, mul_one η] at e
  simpa only [QuartetSquare.both, sqLevel, Complex.ofReal_mul, one_mul, mul_one, mul_comm] using e

theorem sqpair_comm (p q : Pair) :
    QuartetSquare.both K p.1 p.2 * QuartetSquare.both K q.1 q.2 =
      QuartetSquare.both K q.1 q.2 * QuartetSquare.both K p.1 p.2 := by
  apply Action.ext
  intro η
  exact ⟨_, _, (sqpair_action p η).mul (sqpair_action q η),
    by rw [mul_comm (sqLevel p η : ℂ)]; exact (sqpair_action q η).mul (sqpair_action p η)⟩

include hq in
theorem sqpair_mellin (p q : Pair) :
    QuartetSquare.both K p.1 p.2 * mellinOp K hq q.1 q.2 =
      mellinOp K hq q.1 q.2 * QuartetSquare.both K p.1 p.2 := by
  apply Action.ext
  intro η
  have h : Action (mellinOp K hq q.1 q.2) η (mellinMult K hq q.1 q.2 η) η :=
    mellin_action hq _ _ _
  exact ⟨_, _, (sqpair_action p η).mul h,
    by rw [mul_comm (sqLevel p η : ℂ)]; exact h.mul (sqpair_action p η)⟩

theorem swap_sqpair {A : M}
    (h : ∀ η, ∃ s, Action A η s (η * chiC K)) (p : Pair) :
    A * QuartetSquare.both K p.1 p.2 = QuartetSquare.both K p.2 p.1 * A := by
  apply Action.ext
  intro η
  obtain ⟨s, hs⟩ := h η
  refine ⟨_, _, hs.mul (sqpair_action p η), ?_⟩
  rw [mul_comm s, ← show sqLevel p.swap (η * chiC K) = sqLevel p η by
    rw [sqLevel_twist, Prod.swap_swap]]
  exact (sqpair_action p.swap _).mul hs

theorem mask_sqpair (p : Pair) :
    D * QuartetSquare.both K p.1 p.2 = QuartetSquare.both K p.2 p.1 * D :=
  swap_sqpair (fun η => ⟨_, d_action η⟩) p

include hq in
theorem conf_sqpair (p : Pair) :
    confTorusOp K * QuartetSquare.both K p.1 p.2 = QuartetSquare.both K p.2 p.1 * confTorusOp K :=
  swap_sqpair (fun η => ⟨_, conf_action hq η⟩) p

include hq in
theorem sqpair_cube (p q : Pair) :
    QuartetSquare.both K p.1 p.2 * Third.both K q.1 q.2 =
      Third.both K q.1 q.2 * QuartetSquare.both K p.1 p.2 := by
  apply Action.ext
  intro η
  exact ⟨_, _, (sqpair_action p η).mul (both_action hq q η),
    by rw [mul_comm (sqLevel p η : ℂ)]; exact (both_action hq q η).mul (sqpair_action p η)⟩

end

end Paley.Higher.FourAxis
