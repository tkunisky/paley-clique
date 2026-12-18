/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisSpan
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Tree.FreeProductRealization
import all Paley.Tree.FreeProductProjection
import all Paley.Tree.CliqueStateFaces
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import all Paley.FreeProb.Rows7To12ModelComparisons
import all Paley.FreeProb.Rows7To12UnconditionalComparison
import all Paley.Higher.SignedLineMoments
import all Paley.Arithmetic.Row5MellinCommutationCollapse
import Mathlib.Tactic

/-!
The cubic pair has the same compressed moments even on the larger subspace generated
by the two quadratic axes. This follows from exact fusion and joint compression.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.FourAxis

open Paley.Arithmetic AppendixAAdmissible AppendixAL2
open MellinByConference.Curve.Convolution.Vertex
open MellinBlocks.Radial (Token Script project extent)
open Paley.FreeProb Row5PunctureAndRuleCombinatorics Row5DetAndAltOpenPaths Row5SineDiagonalization
open AmalgamatedCentering Row10AndRow7OpenWordBridge ChartToOpenPathComparison
open Rows6And8And10ChartBridge QuartetFreeMoments
open Rows9And11And12OutlierSectorBridge CliqueFrameArithmeticBridge
open Paley.Tree Paley.Quartet Filter Topology Matrix
open scoped RealInnerProductSpace Matrix
open AppendixACofactor MonodromyRecord Row5PureCovariantMarginalClosure
open Row5DetRuleAndCenterComplete
open scoped Matrix.Norms.Elementwise
open Row5MellinCommutationCollapsePush
open SignedLines (visits check_visits)

noncomputable section

attribute [local instance] instPrime
open UniformSpace

variable (ho : Rate)

theorem other_symm (a b : ℕ) : SymOp (otherCheb ho a b) := jointCheb_symm ho 0 0 a b

theorem mixed_zero {a b : ℕ} (h : 0 < a + b) (i j u v : ℕ) (x y : Space ho) :
    ⟪signedCheb ho i j (lineAway ho x),
      otherCheb ho a b (signedCheb ho u v (lineAway ho y))⟫ = 0 := by
  rw [signedCheb_symm ho, ← mul_apply_eq_comp (otherCheb ho a b), joint_right,
    ← joint_left, ← mul_apply_eq_comp (signedCheb ho i j), ← mul_assoc, old_product,
    mul_apply_eq_comp, _root_.sum_apply, inner_sum]
  apply Finset.sum_eq_zero
  intro p _
  rw [← mul_apply_eq_comp, joint_left]
  exact joint_compression ho (by omega) _ _

theorem cubic_compression : Compresses ho true (oldProjection ho) := by
  intro a b h x y
  change ⟪oldProjection ho x, otherCheb ho a b (oldProjection ho y)⟫ = 0
  rw [real_inner_comm]
  refine on_old_span ho (innerₗ (Space ho) (otherCheb ho a b (oldProjection ho y)))
    (continuous_const.inner continuous_id) ?_ x
  intro i j u
  change ⟪otherCheb ho a b (oldProjection ho y), signedCheb ho i j (lineAway ho u)⟫ = 0
  rw [real_inner_comm]
  let f := (innerₗ (Space ho) (signedCheb ho i j (lineAway ho u))).comp
    (otherCheb ho a b).toLinearMap
  refine on_old_span ho f ?_ (fun k l v => mixed_zero ho h i j k l u v) y
  change Continuous fun z => ⟪signedCheb ho i j (lineAway ho u), otherCheb ho a b z⟫
  fun_prop

theorem cubic_moments (x y : Space ho) (n : ℕ) :
    ⟪oldProjection ho x, (cubicMean ho ^ n) (oldProjection ho y)⟫ =
      (visits n 0 0 : ℝ) / 2^n * ⟪oldProjection ho x, oldProjection ho y⟫ := by
  have h := mean_return ho true (cubic_compression ho) x y n 0 0
  rw [pair_zero, mul_one] at h
  exact h

theorem cubic_one (x y : Space ho) :
    ⟪oldProjection ho x, cubicMean ho (oldProjection ho y)⟫ = 0 := by
  simpa [visits] using cubic_moments ho x y 1

theorem cubic_two (x y : Space ho) :
    ⟪oldProjection ho x, (cubicMean ho ^ 2) (oldProjection ho y)⟫ =
      (1 / 2 : ℝ) * ⟪oldProjection ho x, oldProjection ho y⟫ := by
  rw [cubic_moments]
  norm_num [visits]

theorem cubic_three (x y : Space ho) :
    ⟪oldProjection ho x, (cubicMean ho ^ 3) (oldProjection ho y)⟫ = 0 := by
  rw [cubic_moments]
  norm_num [visits]

end

end Paley.Higher.FourAxis
