/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisMixedMoments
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
The last two pairs have zero compression at every nonconstant multi-index,
even between polynomials in the first pair applied to the line tails.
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

def lastCheb (i j : ℕ) := sixCheb ho 0 0 0 0 i j

def finalPairs (a b i j : ℕ) := sixCheb ho 0 0 a b i j

theorem last_zero : lastCheb ho 0 0 = 1 := six_zero_op ho

theorem last_symm (a b : ℕ) : SymOp (lastCheb ho a b) := sixCheb_symm ho 0 0 0 0 a b

theorem last_bound (a b : ℕ) : ‖lastCheb ho a b‖ ≤ ((a : ℝ)+1) * (b+1) := by
  simpa [dimSix, dim, dimPair] using! six_op_bound ho 0 0 0 0 a b

theorem last_fuse (p r : Pair) :
    lastCheb ho p.1 p.2 * lastCheb ho r.1 r.2 =
      ∑ i ∈ degrees p r, lastCheb ho i.1 i.2 := by
  simpa only [fuseSix, fuseSet, Finset.sum_product, degrees_left_zero, Finset.sum_singleton]
    using! six_fuse ho (((0,0),(0,0)),p) (((0,0),(0,0)),r)

theorem first_final (a b i j u v : ℕ) :
    signedCheb ho u v * finalPairs ho a b i j = sixCheb ho u v a b i j := by
  simpa only [fuseSix, fuseSet, Finset.sum_product, degrees_left_zero, degrees_right_zero,
    Finset.sum_singleton] using!
    six_fuse ho (((u,v),(0,0)),(0,0)) (((0,0),(a,b)),(i,j))

theorem final_first (a b i j u v : ℕ) :
    finalPairs ho a b i j * signedCheb ho u v = sixCheb ho u v a b i j := by
  simpa only [fuseSix, fuseSet, Finset.sum_product, degrees_left_zero, degrees_right_zero,
    Finset.sum_singleton] using!
    six_fuse ho (((0,0),(a,b)),(i,j)) (((u,v),(0,0)),(0,0))

theorem final_forward (a b i j : ℕ) :
    otherCheb ho a b * lastCheb ho i j = finalPairs ho a b i j := by
  simpa only [fuseSix, fuseSet, Finset.sum_product, degrees_left_zero, degrees_right_zero,
    Finset.sum_singleton] using!
    six_fuse ho (((0,0),(a,b)),(0,0)) (((0,0),(0,0)),(i,j))

theorem final_reverse (a b i j : ℕ) :
    lastCheb ho i j * otherCheb ho a b = finalPairs ho a b i j := by
  simpa only [fuseSix, fuseSet, Finset.sum_product, degrees_left_zero, degrees_right_zero,
    Finset.sum_singleton] using!
    six_fuse ho (((0,0),(0,0)),(i,j)) (((0,0),(a,b)),(0,0))

theorem final_zero {a b c d : ℕ} (h : 0 < a + b + c + d)
    (i j u v : ℕ) (x y : Space ho) :
    ⟪signedCheb ho i j (lineAway ho x),
      finalPairs ho a b c d (signedCheb ho u v (lineAway ho y))⟫ = 0 := by
  rw [signedCheb_symm ho, ← mul_apply_eq_comp (finalPairs ho a b c d), final_first,
    ← first_final, ← mul_apply_eq_comp (signedCheb ho i j), ← mul_assoc, old_product,
    mul_apply_eq_comp, _root_.sum_apply, inner_sum]
  apply Finset.sum_eq_zero
  intro p _
  rw [← mul_apply_eq_comp, first_final]
  exact six_compression ho (by omega) _ _

theorem final_compression {a b c d : ℕ} (h : 0 < a + b + c + d) (x y : Space ho) :
    ⟪oldProjection ho x, finalPairs ho a b c d (oldProjection ho y)⟫ = 0 := by
  rw [real_inner_comm]
  refine on_old_span ho (innerₗ (Space ho) (finalPairs ho a b c d (oldProjection ho y)))
    (continuous_const.inner continuous_id) ?_ x
  intro i j u
  change ⟪finalPairs ho a b c d (oldProjection ho y), signedCheb ho i j (lineAway ho u)⟫ = 0
  rw [real_inner_comm]
  let f := (innerₗ (Space ho) (signedCheb ho i j (lineAway ho u))).comp
    (finalPairs ho a b c d).toLinearMap
  refine on_old_span ho f ?_ (fun k l v => final_zero ho h i j k l u v) y
  change Continuous fun z => ⟪signedCheb ho i j (lineAway ho u), finalPairs ho a b c d z⟫
  fun_prop

end

end Paley.Higher.FourAxis
