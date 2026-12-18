/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisFusion
public import Paley.Arithmetic.QuartetSquareUniform
import all Paley.Arithmetic.Row5MellinCommutationCollapse
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import Mathlib.Tactic

/-!
The centered square acts by a real Chebyshev multiplier of norm at most the dimension.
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

open LegendreSymPower

theorem square_comm (n m : ℕ) :
    QuartetSquare.op K n * QuartetSquare.op K m =
    QuartetSquare.op K m * QuartetSquare.op K n := by
  rw [QuartetSquare.op, QuartetSquare.op, convMat_mul, convMat_mul, AppendixAColumnL2.mconv_comm]

theorem square_symm (n : ℕ) : (QuartetSquare.op K n)ᵀ = QuartetSquare.op K n := by
  have h : (QuartetSquare.op K 1)ᵀ = QuartetSquare.op K 1 := by
    ext x y
    rw [Matrix.transpose_apply, QuartetSquare.op_one, convMat_apply, convMat_apply,
      ← QuartetSquare.entry_inv, mul_inv_rev, inv_inv]
  induction n using Nat.twoStepInduction with
  | zero => rw [QuartetSquare.op_zero, Matrix.transpose_one]
  | one => exact h
  | more n i j =>
    rw [QuartetSquare.op_rec, Matrix.transpose_sub, Matrix.transpose_mul, j, i, h, square_comm]

theorem square_inversion (n : ℕ) :
    QuartetSquare.op K n * permTorusMat K permRj =
      permTorusMat K permRj * QuartetSquare.op K n := by
  ext x y
  rw [AppendixAColumnL2.mul_permRj_apply, AppendixAColumnL2.permRj_mul_apply]
  conv_lhs => rw [← square_symm n, Matrix.transpose_apply]
  rw [QuartetSquare.op, convMat_apply, convMat_apply, inv_inv, inv_inv, mul_comm]

theorem square_act (v : Kˣ → ℝ) (n : ℕ) :
    QuartetSquare.op K n *ᵥ v = mconv v (QuartetSquare.chebKernel K n) := by
  funext x
  simp only [Matrix.mulVec, dotProduct, mconv]
  apply sum_congr rfl
  intro y _
  rw [← square_symm n, Matrix.transpose_apply, QuartetSquare.op, convMat_apply, mul_comm]

include hq in
theorem square_bound (n : ℕ) : Quartet.matOpNormLe (QuartetSquare.op K n) ((n+1 : ℕ) : ℝ) := by
  let _ : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  let _ := Fintype.ofFinite (MulChar K ℂ)
  refine ⟨by positivity, fun v ↦ ?_⟩
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < Fintype.card (MulChar K ℂ))
  rw [← QuartetSquare.energy, mul_left_comm, ← QuartetSquare.energy, Finset.mul_sum, square_act]
  refine sum_le_sum fun η _ ↦ ?_
  have h : |(QuartetSquare.multiplier η).re / 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [(Complex.abs_re_le_norm _).trans (QuartetSquare.bound hq η)]
  have e := QuartetSquare.eigen η n
  unfold mellinTransform at e
  rw [mellinTransform, sum_mulChar_mconv, e, norm_mul, mul_pow, mul_comm,
    Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (abs_chebyshev_U_eval_le n h) _) (sq_nonneg _)

theorem square_action (n : ℕ) (η : MulChar K ℂ) (x : Kˣ) :
    ∑ y : Kˣ, (QuartetSquare.op K n x y : ℂ) * η (y : K) =
      (chebUHalf n (QuartetSquare.multiplier η).re : ℂ) * η (x : K) := by
  rw [QuartetSquare.op, ← QuartetSquare.eigen η n, mellinTransform, Finset.sum_mul]
  symm
  refine Fintype.sum_equiv (Equiv.mulRight x) _ _ fun t => ?_
  simp only [convMat_apply, Equiv.coe_mulRight, mul_inv_cancel_right, Units.val_mul, map_mul]
  ring

end

end Paley.Higher.FourAxis
