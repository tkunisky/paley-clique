/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisLink
public import Paley.Higher.QuarticChartLink
public import Paley.Higher.Row23QuarticForm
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
Identify each cubic chart form with a finite matrix.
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
open SignedLines (Color Axis Marks maskLetters rot frame edge edges edge_nf edges_nf frame_gap
  frames_separate frame_cover pull Along axis_stabilizer edge_stabilizer frame_mask Tracks Position
  Outward first second pairAxis along_iff along_pair first_ne axis_ext Label relabel relabel_along
  relabel_pair relabel_mul onLines axis axis_along axis_mul axis_surjective labels_card
  label_sum scalar_sum sum_branch sum_axis site sum_positions)
open Rows7To12FromOpenWordCascadePush (Represents)
open SignedLines (localDet localDet_rep localDet_transpose symmetricDet wordCombo
  adjCombo adj_eval selfPart rep_mul rep_adj fieldCubic PairExpr)
open Finset
open SignedLines (pairOf pairMask pairWord six_pairs)
open RadialTree (cubic alternatingThree nearFour endFour)
open ResidualTree (quarticWord third mask_table fieldAlt field4)

noncomputable section

attribute [local instance] instPrime
open UniformSpace

variable (ho : Rate)

theorem mask_fixed (i : Color) (x : Space ho) (hx : chart ho x = x) :
    shiftBy ho (maskLetters i) x = x := by
  change maskOp ho i x = x
  conv_lhs => rw [← hx, ← mul_apply_eq_comp, mask_chart, hx]

theorem combine_masks (i j : Color) (h : i ≠ j) :
    shiftBy ho (maskLetters i) * shiftBy ho (maskLetters j) =
      shiftBy ho (pairMask (pairOf i j)) := by
  rw [← act_append]
  apply act_normal
  fin_cases i <;> fin_cases j <;> first | rfl | exact (h rfl).elim

theorem three_walk (x : Space ho) (hx : chart ho x = x) (i j k : Color)
    (h : i ≠ j) (g : j ≠ k) :
    ⟪x, travel ho [i,j,k] x⟫ = ⟪x, shiftBy ho (pairWord (pairOf i j) (pairOf j k)) x⟫ := by
  have hleft (y : Space ho) : ⟪x, shiftBy ho (maskLetters i) y⟫ = ⟪x,y⟫ := by
    conv_lhs => lhs; rw [← mask_fixed ho i x hx]
    rw [act_inner]
  have he (c : Color) :
      step ho c =
        shiftBy ho (maskLetters c) * shiftBy ho [.confStep] * shiftBy ho (maskLetters c) := by
    rw [step, SignedLines.edge, act_append, act_append]
  rw [travel_cons, travel_cons, travel_cons, travel_nil, mul_one, he, he, he,
    pairWord, act_append, act_append, act_append, act_append, ← combine_masks ho i j h,
    ← combine_masks ho j k g]
  simp only [mul_apply_eq_comp, hleft, mask_fixed ho k x hx]

theorem cubic_form (x : Space ho) (hx : chart ho x = x) :
    cubic ho x x =
      ∑ a : Fin 3, ∑ b : Fin 3, if a = b then 0 else ⟪x, shiftBy ho (pairWord a b) x⟫ := by
  rw [← six_pairs (fun i j => ⟪x, shiftBy ho (pairWord i j) x⟫), RadialTree.cubic]
  apply congrArg (· / (4 : ℝ))
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split
  · rfl
  · rename_i h
    refine sum_congr rfl fun k _ => ?_
    split
    · rfl
    · rename_i g
      exact three_walk ho x hx i j k h (not_or.mp g).2

theorem cubic_link :
    Link ho fieldCubic (fun x => cubic ho (chart ho x) (chart ho x)) := by
  let C (a b : Fin 3) : Family := fun p =>
    if a = b then 0 else symmetricDet (pairWord a b) p
  let f (a b : Fin 3) (x : Space ho) :=
    if a = b then 0 else ⟪chart ho x, shiftBy ho (pairWord a b) (chart ho x)⟫
  have h (i j : Fin 3) : Link ho (C i j) (f i j) := by
    unfold C f
    split
    · exact Link.zero
    · exact symmetricDet_link ho _
  simp_rw [cubic_form ho _ ((chart_projection ho).idem _)]
  exact Link.sum univ (B := fun i p => ∑ j, C i j p)
    (f := fun i x => ∑ j, f i j x) fun i => Link.sum univ (h i)

end

end Paley.Higher.FourAxis
