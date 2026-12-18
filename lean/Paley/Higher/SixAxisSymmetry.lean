/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.SixAxisJoint
import all Paley.Arithmetic.Row5MellinCommutationCollapse
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import Mathlib.Tactic

/-!
The stabilizer acts on the six coordinates by a simultaneous exchange in each pair.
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

theorem sqpair_left (n : ℕ) : QuartetSquare.both K n 0 = QuartetSquare.op K n := by
  rw [QuartetSquare.both, QuartetSquare.op_zero, Matrix.mul_one, maskMat_d0_mul_self,
    Matrix.one_mul]

theorem sqpair_right (n : ℕ) : QuartetSquare.both K 0 n = D * QuartetSquare.op K n * D := by
  rw [QuartetSquare.both, QuartetSquare.op_zero, Matrix.mul_one]

theorem sqpair_symm (c d : ℕ) : (QuartetSquare.both K c d)ᵀ = QuartetSquare.both K c d := by
  have h := sqpair_comm (K := K) (c,0) (0,d)
  simp only [sqpair_left, sqpair_right] at h
  rw [QuartetSquare.both, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    square_symm, square_symm,
    show Dᵀ = D by simp [maskMat], ← Matrix.mul_assoc D, h]

theorem sqpair_inv (c d : ℕ) :
    QuartetSquare.both K c d * permTorusMat K permRj =
      permTorusMat K permRj * QuartetSquare.both K c d := by
  have h : Commute D (permTorusMat K permRj) := mask_inversion
  have ht (n : ℕ) : Commute (QuartetSquare.op K n) (permTorusMat K permRj) := square_inversion _
  exact ((h.mul_left (ht d)).mul_left h).mul_left (ht c)

include hq in
theorem sqpair_bound (c d : ℕ) :
    Quartet.matOpNormLe (QuartetSquare.both K c d) (((c:ℝ)+1) * ((d:ℝ)+1)) := by
  have h := matOpNormLe_maskMat K true false
  simpa only [QuartetSquare.both, one_mul, mul_one, Nat.cast_add, Nat.cast_one, mul_comm] using
    Quartet.matOpNormLe_mul (Quartet.matOpNormLe_mul
      (Quartet.matOpNormLe_mul h (square_bound hq d)) h) (square_bound hq c)
theorem six_old (a b c d : ℕ) :
    QuartetSquare.six hq a b c d 0 0 = Third.four hq a b c d := by
  rw [QuartetSquare.six, sqpair_left, QuartetSquare.op_zero, Matrix.one_mul]

theorem six_new (e f : ℕ) :
    QuartetSquare.six hq 0 0 0 0 e f = QuartetSquare.both K e f := by
  rw [QuartetSquare.six, four_zero, Matrix.mul_one]

theorem six_zero : QuartetSquare.six hq 0 0 0 0 0 0 = 1 := by rw [six_old, four_zero]

theorem sqpair_four (p : Pair) (r : Quad) : Commute (QuartetSquare.both K p.1 p.2) (mel hq r) :=
  (show Commute _ _ from sqpair_cube hq p r.2).mul_right (sqpair_mellin hq p r.1)

theorem six_symm (a b c d e f : ℕ) :
    (QuartetSquare.six hq a b c d e f)ᵀ = QuartetSquare.six hq a b c d e f := by
  rw [QuartetSquare.six, Matrix.transpose_mul, sqpair_symm, four_symm]
  exact (sqpair_four hq (e,f) ((a,b),(c,d))).symm

theorem six_inv (a b c d e f : ℕ) :
    QuartetSquare.six hq a b c d e f * permTorusMat K permRj =
      permTorusMat K permRj * QuartetSquare.six hq a b c d e f := by
  rw [QuartetSquare.six, Matrix.mul_assoc, four_inv, ← Matrix.mul_assoc,
    sqpair_inv, Matrix.mul_assoc]

theorem six_mask (a b c d e f : ℕ) :
    D * QuartetSquare.six hq a b c d e f = QuartetSquare.six hq b a d c f e * D := by
  rw [QuartetSquare.six, ← Matrix.mul_assoc, mask_sqpair (e,f), Matrix.mul_assoc,
    four_mask, ← Matrix.mul_assoc]
  rfl

theorem six_conf (a b c d e f : ℕ) :
    confTorusOp K * QuartetSquare.six hq a b c d e f =
      QuartetSquare.six hq b a d c f e * confTorusOp K := by
  rw [QuartetSquare.six, ← Matrix.mul_assoc, conf_sqpair hq (e,f), Matrix.mul_assoc,
    four_conf, ← Matrix.mul_assoc]
  rfl

theorem six_bound (a b c d e f : ℕ) :
    Quartet.matOpNormLe (QuartetSquare.six hq a b c d e f)
      (dimPair (a,b) * dimPair (c,d) * dimPair (e,f)) := by
  rw [mul_comm]
  exact Quartet.matOpNormLe_mul (sqpair_bound hq e f) (four_bound hq a b c d)

end

end Paley.Higher.FourAxis
