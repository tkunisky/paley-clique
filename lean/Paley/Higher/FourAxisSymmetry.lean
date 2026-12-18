/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisJoint
import all Paley.Arithmetic.Row5MellinCommutationCollapse
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import Mathlib.Tactic

/-!
Symmetry, inversion and bounds for the four-axis matrix.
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

theorem mask_inversion : D * permTorusMat K permRj = permTorusMat K permRj * D := by
  have h (η : MulChar K ℂ) : Action (permTorusMat K permRj) η 1 η⁻¹ := by
    intro x
    rw [one_mul]
    exact inversion_action η x
  apply Action.ext
  intro η
  refine ⟨_, _, (d_action _).mul (h η), ?_⟩
  have e := (h _).mul (d_action η)
  rw [mul_inv, chiC_inv] at e
  exact e

theorem both_left (n : ℕ) : Third.both K n 0 = Third.op K n := by
  rw [Third.both, Third.op_zero, Matrix.mul_one, maskMat_d0_mul_self, Matrix.one_mul]

theorem both_right (n : ℕ) : Third.both K 0 n = D * Third.op K n * D := by
  rw [Third.both, Third.op_zero, Matrix.mul_one]

theorem four_old (a b : ℕ) : Third.four hq a b 0 0 = mellinOp K hq a b := by
  rw [Third.four, both_left, Third.op_zero, Matrix.one_mul]

theorem four_new (c d : ℕ) : Third.four hq 0 0 c d = Third.both K c d := by
  rw [Third.four, zero_op, Matrix.mul_one]

theorem four_zero : Third.four hq 0 0 0 0 = 1 := by rw [four_old, zero_op]

include hq

theorem both_symm (c d : ℕ) : (Third.both K c d)ᵀ = Third.both K c d := by
  have h := both_comm hq (c,0) (0,d)
  simp only [both_left, both_right] at h
  rw [Third.both, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    cube_symm hq, cube_symm hq, show Dᵀ = D by simp [maskMat], ← Matrix.mul_assoc D, h]

theorem both_inv (c d : ℕ) :
    Third.both K c d * permTorusMat K permRj = permTorusMat K permRj * Third.both K c d := by
  have h : Commute D (permTorusMat K permRj) := mask_inversion
  have ht (n : ℕ) : Commute (Third.op K n) (permTorusMat K permRj) := cube_inversion hq _
  exact ((h.mul_left (ht d)).mul_left h).mul_left (ht c)

theorem four_symm (a b c d : ℕ) : (Third.four hq a b c d)ᵀ = Third.four hq a b c d := by
  rw [Third.four, Matrix.transpose_mul, both_symm hq, mellinOp_transpose]
  exact (both_mellin hq (c,d) (a,b)).symm

theorem four_inv (a b c d : ℕ) :
    Third.four hq a b c d * permTorusMat K permRj =
      permTorusMat K permRj * Third.four hq a b c d := by
  rw [Third.four, Matrix.mul_assoc, mellinMat_mul_invPerm, ← Matrix.mul_assoc,
    both_inv hq, Matrix.mul_assoc]

theorem four_mask (a b c d : ℕ) : D * Third.four hq a b c d = Third.four hq b a d c * D := by
  rw [Third.four, ← Matrix.mul_assoc, mask_both hq (c,d), Matrix.mul_assoc,
    mask_d0_mul_mellinMat, ← Matrix.mul_assoc]
  rfl

theorem four_conf (a b c d : ℕ) :
    confTorusOp K * Third.four hq a b c d = Third.four hq b a d c * confTorusOp K := by
  rw [Third.four, ← Matrix.mul_assoc, conf_both hq (c,d), Matrix.mul_assoc,
    conf_mul_mellinOp, ← Matrix.mul_assoc]
  rfl

theorem both_bound (c d : ℕ) :
    Quartet.matOpNormLe (Third.both K c d) (((c:ℝ)+1) * ((d:ℝ)+1)) := by
  have h := matOpNormLe_maskMat K true false
  simpa only [Third.both, one_mul, mul_one, Nat.cast_add, Nat.cast_one, mul_comm] using
    Quartet.matOpNormLe_mul (Quartet.matOpNormLe_mul
      (Quartet.matOpNormLe_mul h (cube_bound hq d)) h) (cube_bound hq c)

theorem four_bound (a b c d : ℕ) :
    Quartet.matOpNormLe (Third.four hq a b c d)
      (((a:ℝ)+1)*((b:ℝ)+1) * (((c:ℝ)+1)*((d:ℝ)+1))) := by
  rw [mul_comm]
  exact Quartet.matOpNormLe_mul (both_bound hq c d) (matOpNormLe_mellinOp_uncond hq a b)

end

end Paley.Higher.FourAxis
