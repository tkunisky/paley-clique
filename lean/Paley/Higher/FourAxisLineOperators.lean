/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisPairStabilizer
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
Conjugate both signed means to each of the six positions.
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

def lineMean (a : Axis) : Op ho := reindex ho (frame a) (signedMean ho)

theorem lineMean_symm (a : Axis) : SymOp (lineMean ho a) :=
  reindex_symm ho _ (signedMean_symm ho)

theorem lineMean_commutes {a : Axis} {i : Color} (h : Along a i) :
    Commute (lineMean ho a) (step ho i) := by
  have e := (mean_stabilizer ho false (edge_stabilizer h)).eq
  rw [act_append, act_append] at e
  have t := congrArg (fun A => shiftBy ho (frame a) * A * shiftBy ho (detPathAdj (frame a))) e
  simp only [mul_assoc, act_cancel, mul_one] at t
  rw [← mul_assoc (shiftBy ho (frame a)) (shiftBy ho (detPathAdj (frame a))),
    act_cancel, one_mul] at t
  change lineMean ho a * step ho i = step ho i * lineMean ho a
  simpa only [lineMean, reindex, step, mul_assoc] using! t

theorem reindex_inner (f : List DetLetter) (T : Op ho) (x y : Space ho) :
    ⟪x, reindex ho f T y⟫ = ⟪shiftBy ho (detPathAdj f) x, T (shiftBy ho (detPathAdj f) y)⟫ := by
  rw [act_adjoint, detPathAdj_involutive]
  rfl

def cubeLine (a : Axis) : Op ho := reindex ho (frame a) (cubicMean ho)

theorem cubeLine_symm (a : Axis) : SymOp (cubeLine ho a) :=
  reindex_symm ho _ (cubicMean_symm ho)

theorem cubeLine_commutes {a : Axis} {i : Color} (h : Along a i) :
    Commute (cubeLine ho a) (step ho i) := by
  have e := (mean_stabilizer ho true (edge_stabilizer h)).eq
  rw [act_append, act_append] at e
  have t := congrArg (fun A => shiftBy ho (frame a) * A * shiftBy ho (detPathAdj (frame a))) e
  simp only [mul_assoc, act_cancel, mul_one] at t
  rw [← mul_assoc (shiftBy ho (frame a)) (shiftBy ho (detPathAdj (frame a))),
    act_cancel, one_mul] at t
  change cubeLine ho a * step ho i = step ho i * cubeLine ho a
  simpa only [cubeLine, reindex, step, mul_assoc] using! t

def evalForm {n : ℕ} (M : Square n) (L : Op ho) (x : Fin n → Space ho) :=
  ∑ a, ∑ b, M a b * ⟪x a,L (x b)⟫

theorem evalForm_inner {n : ℕ} (M : Square n) (L : Op ho) (x : Column n (Space ho)) :
    evalForm ho M L x = ⟪x, matrixLift M (diagAct L x)⟫ := by
  simp only [evalForm, matrixLift, PiLp.inner_apply, diagAct, inner_sum, real_inner_smul_right]

end

end Paley.Higher.FourAxis
