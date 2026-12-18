/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisJointComparison
public import Paley.Higher.SignedLineColors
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
Deterministic rotations and the four involutions on the enlarged space.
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

noncomputable section

attribute [local instance] instPrime
open UniformSpace

variable (ho : Rate)

def shiftBy (f : List DetLetter) : Op ho := path ho (dets f)

def step (i : Color) : Op ho := shiftBy ho (edge i)

def travel (w : List Color) : Op ho := shiftBy ho (edges w)

theorem act_normal {f g : List DetLetter} (h : detNormalForm f = detNormalForm g) :
    shiftBy ho f = shiftBy ho g := det_eq ho h

theorem act_one : shiftBy ho [] = 1 := path_id ho

theorem act_append (f g : List DetLetter) :
    shiftBy ho (f ++ g) = shiftBy ho f * shiftBy ho g := by
  rw [shiftBy, dets, List.map_append, path_append]
  rfl

theorem act_adjoint (f : List DetLetter) (x y : Space ho) :
    ⟪shiftBy ho f x, y⟫ = ⟪x, shiftBy ho (detPathAdj f) y⟫ := by
  rw [shiftBy, path_dual, dets, adj_dets]
  rfl

theorem act_cancel (f : List DetLetter) :
    shiftBy ho f * shiftBy ho (detPathAdj f) = 1 := by
  rw [← act_append, ← act_one ho]
  exact act_normal ho (detNormalForm_append_detPathAdj f)

theorem act_back (f : List DetLetter) :
    shiftBy ho (detPathAdj f) * shiftBy ho f = 1 := by
  simpa only [detPathAdj_involutive] using act_cancel ho (detPathAdj f)

theorem act_inner (f : List DetLetter) (x y : Space ho) :
    ⟪shiftBy ho f x, shiftBy ho f y⟫ = ⟪x, y⟫ := by
  rw [act_adjoint, ← mul_apply_eq_comp, act_back, one_apply_eq_self]

theorem act_inverse (f : List DetLetter) (x : Space ho) :
    shiftBy ho (detPathAdj f) (shiftBy ho f x) = x := by
  rw [← mul_apply_eq_comp, act_back, one_apply_eq_self]

theorem act_forward (f : List DetLetter) (x : Space ho) :
    shiftBy ho f (shiftBy ho (detPathAdj f) x) = x := by
  rw [← mul_apply_eq_comp, act_cancel, one_apply_eq_self]

theorem travel_nil : travel ho [] = 1 := act_one ho

theorem travel_cons (i : Color) (w : List Color) :
    travel ho (i :: w) = step ho i * travel ho w := act_append ho _ _

theorem step_sq (i : Color) : step ho i * step ho i = 1 := S_sq ho i

theorem step_twice (i : Color) (x : Space ho) : step ho i (step ho i x) = x := by
  rw [← mul_apply_eq_comp, step_sq, one_apply_eq_self]

theorem step_symm (i : Color) : SymOp (step ho i) := S_symm ho i

theorem step_inner (i : Color) (x y : Space ho) :
    ⟪step ho i x, step ho i y⟫ = ⟪x,y⟫ := act_inner ho _ _ _

theorem act_decompose (f : List DetLetter) :
    ∃ (w : List Color) (g : List DetLetter), inMaskPermGap g ∧
      shiftBy ho f = travel ho w * shiftBy ho g := by
  let u := detNormalForm f
  refine ⟨u.confWord, maskLetters u.mask ++ [.perm u.perm], ?_, ?_⟩
  · rw [inMaskPermGap, frame_mask]
  · rw [travel, ← act_append]
    apply act_normal
    rw [detNormalForm_append, edges_nf (detNormalForm_reduced f), frame_mask]
    simp only [detNormalFormMul, List.map_nil, List.append_nil,
      reduceWord_eq_of_reduced (detNormalForm_reduced f), actMask_one, xorFin4_zero_left, one_mul]
    rfl

end

end Paley.Higher.FourAxis
