/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisMarkAverage
public import Paley.Higher.FourAxisFrameTransfer
public import Paley.Higher.SignedLineCubicMasks
public import Paley.Higher.RepresentedProducts
public import Paley.Higher.PairModelLines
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
Link a family of chart matrices to its limiting quadratic form.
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
open SignedLines (RealSymmetric localDet localDet_rep localDet_transpose symmetricDet wordCombo
  adjCombo adj_eval selfPart rep_mul rep_adj fieldCubic PairExpr)
open Finset

noncomputable section

attribute [local instance] instPrime
open UniformSpace

variable (ho : Rate)

variable {A C : Family} {L N : OpenCombo}

def old (L : OpenCombo) := op ho (promote L)

theorem old_mul (L N : OpenCombo) :
    old ho (comboMul L N) = old ho L * old ho N := promote_mul ho L N

theorem old_add (L N : OpenCombo) :
    old ho (L ++ N) = old ho L + old ho N := promote_add ho L N

theorem old_scale (r : ℝ) (L : OpenCombo) :
    old ho (scaleCombo r L) = r • old ho L := promote_scale ho r L

theorem word_form (g : List DetLetter) (x : Space ho) :
    ⟪x, old ho (wordCombo g) x⟫ = ⟪chart ho x, shiftBy ho g (chart ho x)⟫ := by
  rw [wordCombo, old_mul, old_mul, mul_apply_eq_comp, mul_apply_eq_comp, chart_symm]
  have h : embed (Rows7To12UnconditionalComparisonPush.dets g) = dets g := by
    rw [embed, Rows7To12UnconditionalComparisonPush.dets, List.map_map]
    rfl
  change ⟪x, chart ho (path ho (embed (Rows7To12UnconditionalComparisonPush.dets g))
    (chart ho x))⟫ = _
  rw [h]; rfl

def Link (A : Family) (q : Space ho → ℝ) : Prop :=
  RealSymmetric A ∧ ∃ L, Realizes A L ∧ ∀ x, ⟪x, op ho L x⟫ = q x

theorem symmetricDet_link (g : List DetLetter) :
    Link ho (symmetricDet g) (fun x => ⟪chart ho x, shiftBy ho g (chart ho x)⟫) := by
  refine ⟨?_,_,rep_scale (1/2) (rep_add (realizes_promote (localDet_rep g))
    (realizes_promote (localDet_rep (detPathAdj g)))),?_⟩
  · intro p _ hp
    rw [symmetricDet, ← localDet_transpose hp, isHermitian_iff_isSymm, IsSymm,
      transpose_smul, transpose_add, transpose_transpose, add_comm]
  · intro x
    rw [op_scale, op_append, _root_.smul_apply, _root_.add_apply, real_inner_smul_right,
      inner_add_right, ← old, ← old, word_form, word_form, ← act_adjoint,
      real_inner_comm (chart ho x) (shiftBy ho g _)]
    ring

variable {ho} {q r : Space ho → ℝ}

theorem Link.add (ha : Link ho A q) (hc : Link ho C r) :
    Link ho (fun p => A p + C p) (fun x => q x + r x) := by
  obtain ⟨hs,_,ha,he⟩ := ha
  obtain ⟨ht,_,hc,hf⟩ := hc
  refine ⟨fun p _ h => (hs p h).add (ht p h),_,rep_add ha hc,?_⟩
  intro x
  rw [op_append, _root_.add_apply, inner_add_right, he, hf]

theorem Link.scale (ha : Link ho A q) (s : ℝ) :
    Link ho (fun p => s • A p) (fun x => s * q x) := by
  obtain ⟨hs,_,ha,he⟩ := ha
  refine ⟨fun p _ h => isHermitian_iff_isSymm.mpr
    ((isHermitian_iff_isSymm.mp (hs p h)).smul s),_,rep_scale s ha,?_⟩
  intro x
  rw [op_scale, _root_.smul_apply, real_inner_smul_right, he]

theorem Link.zero : Link ho (fun _ => 0) (fun _ => 0) := by
  simpa only [zero_smul, zero_mul] using (symmetricDet_link ho []).scale 0

theorem Link.sum {ι : Type} (s : Finset ι) {B : ι → Family} {f : ι → Space ho → ℝ}
    (h : ∀ i, Link ho (B i) (f i)) :
    Link ho (fun p => ∑ i ∈ s, B i p) (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Link.zero
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

end

end Paley.Higher.FourAxis
