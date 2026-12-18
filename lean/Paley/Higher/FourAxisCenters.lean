/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisFrames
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
The six signed line projections and separation of their translates.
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

noncomputable section

attribute [local instance] instPrime
open UniformSpace

variable (ho : Rate)

/-- Conjugate an operator by a deterministic word. -/
def reindex (f : List DetLetter) (T : Op ho) : Op ho :=
  shiftBy ho f * T * shiftBy ho (detPathAdj f)

theorem reindex_apply (f : List DetLetter) (T : Op ho) (x : Space ho) :
    reindex ho f T x = shiftBy ho f (T (shiftBy ho (detPathAdj f) x)) := rfl

theorem reindex_symm (f : List DetLetter) {T : Op ho} (h : SymOp T) :
    SymOp (reindex ho f T) := by
  intro x y
  rw [reindex_apply, act_adjoint, h, act_adjoint, detPathAdj_involutive]
  rfl

theorem reindex_proj (f : List DetLetter) {T : Op ho} (h : OrthoProj T) :
    OrthoProj (reindex ho f T) := by
  refine ⟨reindex_symm ho f h.symm, fun x => ?_⟩
  rw [reindex_apply, reindex_apply, act_inverse, h.idem]

def axisQ (a : Axis) : Op ho := reindex ho (frame a) (lineStart ho)

theorem axisQ_proj (a : Axis) : OrthoProj (axisQ ho a) :=
  reindex_proj ho _ (lineStart_proj ho)

theorem axisQ_act (a : Axis) (x : Space ho) :
    axisQ ho a (shiftBy ho (frame a) x) = shiftBy ho (frame a) (lineStart ho x) := by
  rw [axisQ, reindex_apply, act_inverse]

theorem axisQ_commutes {a : Axis} {i : Color} (h : Along a i) :
    Commute (axisQ ho a) (step ho i) := by
  have e := (commute_lineStart ho (edge_stabilizer h)).eq
  change lineStart ho * shiftBy ho _ = shiftBy ho _ * lineStart ho at e
  rw [act_append, act_append] at e
  have t := congrArg (fun A => shiftBy ho (frame a) * A * shiftBy ho (detPathAdj (frame a))) e
  simp only [mul_assoc, act_cancel, mul_one] at t
  rw [← mul_assoc (shiftBy ho (frame a)) (shiftBy ho (detPathAdj (frame a))),
    act_cancel, one_mul] at t
  change axisQ ho a * step ho i = step ho i * axisQ ho a
  simpa only [axisQ, reindex, step, mul_assoc] using t

theorem axisQ_separate {a b : Axis} {w : List Color} (hw : Arithmetic.ReducedWord w)
    (h : a ≠ b ∨ ∃ i ∈ w, ¬Along b i) (x : Space ho) :
    axisQ ho a (travel ho w (axisQ ho b x)) = 0 := by
  have hf : isOutsidePairStabGap (detPathAdj (frame a) ++ edges w ++ frame b) := by
    rw [isOutsidePairStabGap, axis_stabilizer a b hw]
    rintro ⟨rfl, hw'⟩
    rcases h with h|⟨i, hi, hn⟩
    · exact h rfl
    · exact hn (hw' i hi)
  rw [axisQ, axisQ, reindex_apply, reindex_apply, travel]
  have hh := shift_lineStart ho hf (shiftBy ho (detPathAdj (frame b)) x)
  change lineStart ho (shiftBy ho _ _) = 0 at hh
  rw [act_append, act_append, mul_apply_eq_comp, mul_apply_eq_comp] at hh
  rw [hh, map_zero]

theorem act_mul (f g : List DetLetter) (x : Space ho) :
    shiftBy ho f (shiftBy ho g x) = shiftBy ho (f ++ g) x := by
  rw [act_append, mul_apply_eq_comp]

theorem axisQ_vertex (a : Axis) (f : List DetLetter) (x : Space ho) :
    axisQ ho a (shiftBy ho f (starts ho x)) = 0 := by
  rw [axisQ, reindex_apply, act_mul]
  rw [show lineStart ho (shiftBy ho (detPathAdj (frame a) ++ f) (starts ho x)) = 0 from
    lineStart_vertex ho _ x, map_zero]

theorem vertex_axisQ (a : Axis) (f : List DetLetter) (x : Space ho) :
    starts ho (shiftBy ho f (axisQ ho a x)) = 0 := by
  rw [axisQ, reindex_apply, act_mul]
  exact vertex_lineStart ho _ _

theorem act_ket (f : List DetLetter) (w : Script) :
    shiftBy ho f (ket ho w) = ket ho (dets f ++ w) := prepend ho _ _

theorem act_dets (f g : List DetLetter) :
    shiftBy ho f (ket ho (dets g)) = ket ho (dets (f ++ g)) := by
  rw [act_ket, dets, dets, dets, List.map_append]

theorem axisQ_dets (a : Axis) (f : List DetLetter) :
    axisQ ho a (ket ho (dets f)) = 0 := by
  rw [axisQ, reindex_apply, act_dets]
  rw [lineStart_zero, map_zero]
  rw [LineTail, ← List.append_nil (dets _), dets, adm_det]
  trivial

theorem starts_dets (f : List DetLetter) : starts ho (ket ho (dets f)) = 0 := by
  apply tails_zero
  rw [Tail, ← List.append_nil (dets _), dets, adm_det]
  trivial

theorem vacuum_separate {f g l : List DetLetter} (hf : inMaskPermGap f)
    (hg : inMaskPermGap g) (hl : isOutsideMaskPermGap l) :
    ⟪ket ho (dets f), shiftBy ho l (ket ho (dets g))⟫ = 0 := by
  rw [shiftBy, path_gram, dets, adj_dets, dets, dets, dets, ← List.map_append,
    ← List.map_append, modelTrace_det, Rows7To12FromOpenWordCascadePush.detMean, ite_eq_right]
  intro h
  have hm := inMaskPermGap_append hf (show inMaskPermGap _ from h.1)
  apply Rows7To12UnconditionalComparisonPush.no_mask_prod hl hg
  rw [inMaskPermGap, List.append_assoc, ← List.append_assoc, detNormalForm_append,
    detNormalForm_append_detPathAdj, detNormalFormMul_one_left _ (detNormalForm_reduced _)] at hm
  exact hm

/-- A center is either the vertex (including the finite deterministic group),
or a signed line with no preceding off-axis step. -/
inductive Center : Option Axis → Space ho → Prop
  | vertex {x : Space ho} (hx : starts ho x = x) : Center none x
  | finite {f : List DetLetter} (hf : inMaskPermGap f) : Center none (ket ho (dets f))
  | line {a : Axis} {x : Space ho} (hx : axisQ ho a x = x) : Center (some a) x

theorem Center.separate {s t : Option Axis} {x y : Space ho} (hx : Center ho s x)
    (hy : Center ho t y) {w : List Color} (hw : Arithmetic.ReducedWord w)
    (h : s ≠ t ∨ ∃ i ∈ w, ¬Tracks t i) : ⟪x, travel ho w y⟫ = 0 := by
  have n (a : Option Axis) (h' : a ≠ a ∨ ∃ i ∈ w, ¬Tracks a i) :
      isOutsideMaskPermGap (edges w) := by
    rw [isOutsideMaskPermGap, edges_nf hw]
    obtain ⟨i, hi, _⟩ := h'.resolve_left (not_not.mpr rfl)
    exact List.ne_nil_of_mem hi
  cases hx with
  | vertex hx =>
    rw [← hx, (starts_proj ho).symm, travel]
    cases hy with
    | vertex hy =>
      rw [← hy]
      exact (congrArg (⟪x, ·⟫) (shift_starts ho (n none h) y)).trans (inner_zero_right _)
    | finite hg => rw [act_dets, starts_dets, inner_zero_right]
    | line hy => rw [← hy, vertex_axisQ, inner_zero_right]
  | finite hf =>
    rw [travel]
    cases hy with
    | vertex hy =>
      rw [real_inner_comm, act_adjoint, ← hy, (starts_proj ho).symm, act_dets, starts_dets,
        inner_zero_right]
    | finite hg => exact vacuum_separate ho hf hg (n none h)
    | line hy =>
      rw [real_inner_comm, act_adjoint, ← hy, (axisQ_proj ho _).symm, act_dets, axisQ_dets,
        inner_zero_right]
  | @line a x hx =>
    rw [← hx, (axisQ_proj ho _).symm]
    cases hy with
    | vertex hy => rw [← hy, travel, axisQ_vertex, inner_zero_right]
    | finite hg => rw [travel, act_dets, axisQ_dets, inner_zero_right]
    | @line b y hy =>
      have h' : a ≠ b ∨ ∃ i ∈ w, ¬Along b i := by
        simpa only [ne_eq, Option.some.injEq, Tracks] using h
      rw [← hy, axisQ_separate ho hw h', inner_zero_right]

end

end Paley.Higher.FourAxis
