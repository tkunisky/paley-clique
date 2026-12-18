/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisWords
import all Paley.Arithmetic.Row5MellinCommutationCollapse
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import Mathlib.Tactic

/-!
Slide a six-axis block through a gap in the pair stabilizer.
This extends the transport argument in Rows7To12FromOpenWordCascadePush.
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

def debt (g : List DetLetter) : ℝ := 44 * g.length ^ 2 + 4

def turn (p : Quad) : Quad := (p.1.swap, p.2.swap)

def turnSix (p : Sextet) : Sextet := (turn p.1, p.2.swap)

@[simp] theorem turn_turn (p : Sextet) : turnSix (turnSix p) = p := rfl

private def Acts (A : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
    Matrix Fˣ Fˣ ℝ) : Prop :=
  ∀ p : Sextet, ∃ r : Sextet, (r = p ∨ r = turnSix p) ∧
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F % 4 = 1),
      A F * sixMel hq p = sixMel hq r * A F

private theorem acts_mul {A B : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
    Matrix Fˣ Fˣ ℝ} (ha : Acts A) (hb : Acts B) : Acts (fun F => A F * B F) := by
  intro p
  obtain ⟨r, hr, h⟩ := hb p
  obtain ⟨s, hs, k⟩ := ha r
  refine ⟨s, ?_, fun F _ _ _ hq => ?_⟩
  · rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;> simp
  · rw [Matrix.mul_assoc, h F hq, ← Matrix.mul_assoc, k F hq, Matrix.mul_assoc]

private theorem acts_mask {a : Fin 4} (ha : a = 0 ∨ a = 2) : Acts (fun F => maskOf F a) := by
  intro p
  rcases ha with rfl | rfl
  · exact ⟨p, .inl rfl, fun F _ _ _ _ => by
      simp only [maskOf_zero, Matrix.mul_one, Matrix.one_mul]⟩
  · exact ⟨turnSix p, .inr rfl, fun F _ _ _ hq => six_mask hq _ _ _ _ _ _⟩

private theorem acts_conf {w : List (Fin 4)}
    (h : ∀ a ∈ w, StabilizerStripping.letterSign a 1 = 0) :
    Acts (fun F => confWordMat F w) := by
  induction w with
  | nil =>
    exact fun p => ⟨p, .inl rfl, fun F _ _ _ _ => by
      simp only [confWordMat, Matrix.mul_one, Matrix.one_mul]⟩
  | cons a w ih =>
    obtain ⟨ha, hw⟩ := List.forall_mem_cons.mp h
    have hm := acts_mask (a := a) (by revert ha; fin_cases a <;> decide)
    have hu : Acts confTorusOp :=
      fun p => ⟨turnSix p, .inr rfl, fun _ _ _ _ hq => six_conf hq _ _ _ _ _ _⟩
    exact acts_mul (acts_mul (acts_mul hm hu) hm) (ih hw)

private theorem acts_nf {g : List DetLetter} (h : inPairStabGap g) :
    Acts (fun F => nfMat F (detNormalForm g)) := by
  obtain ⟨hp, hm, hw⟩ := h
  rw [stripStabilizer_eq_nil_iff] at hw
  apply acts_mul (acts_mul (acts_conf hw) (acts_mask hm))
  intro p
  refine ⟨p, .inl rfl, fun F _ _ _ hq => ?_⟩
  have e : (detNormalForm g).perm = 1 ∨ (detNormalForm g).perm = permRj := by
    exact (show ∀ π : Equiv.Perm (Fin 3), π 2 = 2 → π = 1 ∨ π = permRj by decide) _ hp
  rcases e with e | e
  · simp only [e, permTorusMat_one, Matrix.mul_one, Matrix.one_mul]
  · rw [e]
    exact (six_inv hq _ _ _ _ _ _).symm

theorem slide_mel (g : List DetLetter) (hg : inPairStabGap g) (p : Sextet) :
    ∃ r : Sextet, dimSix r = dimSix p ∧ degreeSix r = degreeSix p ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F % 4 = 1),
        Near (QuartetSquare.eval hq (ds g) * sixMel hq p)
          (sixMel hq r * QuartetSquare.eval hq (ds g)) (debt g * dimSix p) := by
  obtain ⟨r, hr, h⟩ := acts_nf hg p
  have e : dimSix r = dimSix p := by
    rcases hr with rfl | rfl <;>
      simp [dimSix, dim, dimPair, turnSix, turn, mul_comm]
  refine ⟨r, e, by rcases hr with rfl | rfl <;>
      simp [degreeSix, degree, turnSix, turn, add_comm],
    fun F _ _ _ hq => ?_⟩
  have hn (s : Sextet) : Quartet.matOpNormLe (sixMel hq s) (dimSix s) :=
    six_bound hq _ _ _ _ _ _
  rw [eval_ds]
  have ha := near_evalDetPath_nfMat hq g
  have hb := ((ha.mul_right (hn p)).trans_eq (h F hq)).trans (ha.symm.mul_left (hn r))
  refine hb.mono ?_
  rw [e, debt]
  nlinarith [show 0 ≤ dimSix p by unfold dimSix dim dimPair; positivity]

end

end Paley.Higher.FourAxis
