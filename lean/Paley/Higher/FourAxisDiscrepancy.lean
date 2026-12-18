/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row23LinkedUpper
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Tree.FreeProductRealization
import all Paley.Tree.FreeProductProjection
import all Paley.Tree.CliqueStateFaces
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import all Paley.FreeProb.Rows7To12ModelComparisons
import all Paley.FreeProb.Rows7To12UnconditionalComparison

import Mathlib.Tactic

/-!
Write the discrepancy as the average of three rotated matrix elements.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.FourAxis

open Paley.Arithmetic AppendixAAdmissible AppendixAL2
open MellinByConference.Curve.Convolution.Vertex
open MellinBlocks.SquareAxis (Token Script project extent)
open Paley.FreeProb Row5PunctureAndRuleCombinatorics Row5DetAndAltOpenPaths Row5SineDiagonalization
open AmalgamatedCentering Row10AndRow7OpenWordBridge ChartToOpenPathComparison
open Rows6And8And10ChartBridge QuartetFreeMoments
open Rows9And11And12OutlierSectorBridge CliqueFrameArithmeticBridge
open Paley.Tree Paley.Quartet Filter Topology Matrix
open scoped RealInnerProductSpace Matrix
open AppendixACofactor MonodromyRecord Row5PureCovariantMarginalClosure
open Row5DetRuleAndCenterComplete
open scoped Matrix.Norms.Elementwise
open SignedLines (Color Axis Marks maskLetters rot frame edge edges edge_nf edges_nf frame_gap
  frames_separate frame_cover pull Along axis_stabilizer edge_stabilizer frame_mask Tracks Position
  Outward first second pairAxis along_iff along_pair first_ne axis_ext Label relabel relabel_along
  relabel_pair relabel_mul onLines axis axis_along axis_mul axis_surjective labels_card
  label_sum scalar_sum sum_branch sum_axis site sum_positions)
open SignedLines (evenLine oddLine Color Axis Marks rot frame edge maskLetters zig)
open Finset
open PairCert (harmonic)
open RadialTree (discrepancy mode_three)

noncomputable section

attribute [local instance] instPrime
open UniformSpace

variable (ho : Rate)

/-- The third convolution before averaging with its quadratic twist. -/
def unsignedThree : Op ho := step ho 0 * step ho 2 * step ho 0

def rawGap : Op ho := unsignedThree ho + otherCheb ho 1 0

theorem mask_cubic :
    pairMaskOp ho * otherCheb ho 1 0 * pairMaskOp ho = otherCheb ho 0 1 := by
  change path ho [.det (.mask true false)] * path ho [.mellin 0 0 1 0 0 0] *
    path ho [.det (.mask true false)] = path ho [.mellin 0 0 0 1 0 0]
  rw [← path_append, ← path_append, path, path, op, op]
  apply congrArg (rep ho)
  apply Subtype.ext
  funext n
  change ev (single _) n = ev (single _) n
  rw [ev_single, ev_single, eval_append, eval_append, eval_singleton, eval_singleton,
    eval_singleton]
  have h := card_zmod_mod_four _ (good n)
  change maskMat _ true false * QuartetSquare.six h 0 0 1 0 0 0 * maskMat _ true false =
    QuartetSquare.six h 0 0 0 1 0 0
  rw [six_old, six_old, four_new, four_new, both_left, both_right]

theorem mask_unsigned :
    pairMaskOp ho * unsignedThree ho * pairMaskOp ho =
      step ho 2 * step ho 0 * step ho 2 := by
  rw [unsignedThree, ← pairMask_adj]
  simp only [mul_assoc]

theorem gap_average :
    mode ho 0 3 + cubicMean ho =
      (1/2 : ℝ) • (rawGap ho + pairMaskOp ho * rawGap ho * pairMaskOp ho) := by
  have hm : mode ho 0 3 = (1/2 : ℝ) •
      (unsignedThree ho + step ho 2 * step ho 0 * step ho 2) := by
    change (1/2 : ℝ) • (travel ho [0,2,0] + travel ho [2,0,2]) = _
    simp only [travel_cons, travel_nil, mul_one, unsignedThree, mul_assoc]
  rw [hm, cubicMean, rawGap, mul_add, add_mul, mask_cubic, mask_unsigned]
  module

theorem gap_fixed (x : Space ho) (hx : pairMaskOp ho x = x) :
    ⟪x,(mode ho 0 3 + cubicMean ho) x⟫ = ⟪x,rawGap ho x⟫ := by
  have h (y : Space ho) : ⟪x,pairMaskOp ho y⟫ = ⟪x,y⟫ := by
    conv_lhs => lhs; rw [← hx]
    exact act_inner ho _ _ _
  rw [gap_average, _root_.smul_apply, real_inner_smul_right, _root_.add_apply, inner_add_right,
    mul_apply_eq_comp, hx, mul_apply_eq_comp, h]
  ring

theorem mode_reindex (a : Axis) (k : ℕ) :
    reindex ho (frame a) (mode ho 0 k) = mode ho a k := by
  have ha : reindex ho (frame a) (lineAdj ho 0) = lineAdj ho a := by
    rw [lineAdj, show first (0 : Axis) = 0 from rfl, show second (0 : Axis) = 2 from rfl]
    exact lineAdj_reindex ho a
  have hm (A B : Op ho) :
      reindex ho (frame a) (A * B) = reindex ho (frame a) A * reindex ho (frame a) B := by
    simp only [reindex, ← mul_assoc]
    rw [mul_assoc _ (shiftBy ho (detPathAdj _)) (shiftBy ho _), act_back, mul_one]
  induction k using Nat.twoStepInduction with
  | zero => rw [mode_zero, mode_zero, reindex, mul_one, act_cancel]
  | one => rw [mode_one, mode_one, ha]
  | more k hi hj =>
    rw [mode_rec, mode_rec, ← hi, ← hj, ← ha, ← hm]
    simp only [reindex, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]

def atMark (x : Space ho) (i : Fin 3) :=
  shiftBy ho (detPathAdj (frame (evenLine i))) (chart ho x)

theorem discrepancy_marks (x : Space ho) :
    discrepancy ho x = (∑ i, ⟪atMark ho x i, rawGap ho (atMark ho x i)⟫) / 3 := by
  let z := chart ho x
  have hz : chart ho z = z := (chart_projection ho).idem x
  have he (f : Axis → ℝ) : ∑ a, f a = ∑ i, (f (evenLine i) + f (oddLine i)) := by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty]
    simp [evenLine, oddLine, add_assoc]
  have hm (a : Axis) :
      ⟪z,mode ho a 3 z⟫ + ⟪z,cubeLine ho a z⟫ =
      ⟪shiftBy ho (detPathAdj (frame a)) z,rawGap ho (shiftBy ho (detPathAdj (frame a)) z)⟫ := by
    rw [← mode_reindex ho a 3, cubeLine, reindex_inner, reindex_inner,
      ← inner_add_right, ← _root_.add_apply, gap_fixed ho _ (pairMask_framed ho a z hz)]
  rw [discrepancy, ← mode_three, ← add_div, ← sum_add_distrib]
  change (∑ a, (⟪z,mode ho a 3 z⟫ + ⟪z,cubeLine ho a z⟫)) / 6 = _
  simp_rw [hm]
  rw [he]
  simp_rw [frame_on_chart ho _ z hz, sum_add_distrib]
  unfold atMark
  dsimp only [z]
  ring

end

end Paley.Higher.FourAxis
