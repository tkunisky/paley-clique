/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisPositions
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Tree.FreeProductRealization
import all Paley.Tree.FreeProductProjection
import all Paley.Tree.CliqueStateFaces
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import all Paley.FreeProb.Rows7To12ModelComparisons
import all Paley.FreeProb.Rows7To12UnconditionalComparison
import all Paley.Higher.FourAxisStabilizer
import Mathlib.Tactic

/-!
A line stabilizer fixes each mean. It may interchange the two entries of each pair.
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
open Row5MellinCommutationCollapsePush

noncomputable section

attribute [local instance] instPrime
open UniformSpace

variable (ho : Rate)

theorem exchange_six {g : List DetLetter} (hg : inPairStabGap g) (p : Sextet) :
    let F := axial ho
    shiftBy ho g * F p = F p * shiftBy ho g ∨
    shiftBy ho g * F p = F (turnSix p) * shiftBy ho g := by
  obtain ⟨r, hr, h⟩ := acts_nf hg p
  have e : shiftBy ho g * axial ho p =
      axial ho r * shiftBy ho g := by
    rw [shiftBy, axial, axial, sixCheb, sixCheb, ← path_append, ← path_append]
    apply op_eq ho (A := fun n => nfMat (FieldAt n) (detNormalForm g) *
      sixMel (card_zmod_mod_four _ (good n)) p)
      (R := 22 * (g.length : ℝ) ^ 2 * dimSix p) (S := dimSix r * (22 * (g.length : ℝ) ^ 2))
    · intro n
      rw [ev_single, eval_append, eval_dets, eval_singleton]
      have hq := card_zmod_mod_four _ (good n)
      exact (near_evalDetPath_nfMat hq g).symm.mul_right (six_bound hq _ _ _ _ _ _)
    · intro n
      have hq := card_zmod_mod_four _ (good n)
      rw [ev_single, eval_append, eval_dets, eval_singleton, h _ hq]
      exact (near_evalDetPath_nfMat hq g).symm.mul_left (six_bound hq _ _ _ _ _ _)
  rcases hr with rfl|rfl
  · exact .inl e
  · exact .inr e

theorem exchange_axes {g : List DetLetter} (hg : inPairStabGap g) (p : Quad) :
    let F := fun r : Quad => jointCheb ho r.1.1 r.1.2 r.2.1 r.2.2
    shiftBy ho g * F p = F p * shiftBy ho g ∨
    shiftBy ho g * F p = F (turn p) * shiftBy ho g :=
  exchange_six ho hg (p,(0,0))

variable (j : Bool)

theorem degree_exchange {g : List DetLetter} (hg : inPairStabGap g) (a b : ℕ) :
    shiftBy ho g * pairOp ho j a b = pairOp ho j a b * shiftBy ho g ∨
    shiftBy ho g * pairOp ho j a b = pairOp ho j b a * shiftBy ho g := by
  cases j
  · exact exchange_axes ho hg ((a,b),(0,0))
  · exact exchange_axes ho hg ((0,0),(a,b))

theorem mean_stabilizer {g : List DetLetter} (hg : inPairStabGap g) :
    Commute (axisMean ho j) (shiftBy ho g) := by
  let U := shiftBy ho g
  let A := pairOp ho j 1 0
  let B := pairOp ho j 0 1
  have cancel (h : U * A = U * B) : A = B := by
    have e := congrArg (fun x => shiftBy ho (detPathAdj g) * x) h
    change shiftBy ho (detPathAdj g) * (shiftBy ho g * A) =
      shiftBy ho (detPathAdj g) * (shiftBy ho g * B) at e
    simpa only [← mul_assoc, act_back, one_mul] using e
  suffices U * (A+B) = (A+B) * U by
    change ((1 / 2 : ℝ) • (A+B)) * U = U * ((1 / 2 : ℝ) • (A+B))
    rw [smul_mul_assoc, mul_smul_comm, this]
  rw [mul_add, add_mul]
  rcases degree_exchange ho j hg 1 0 with ha|ha <;>
    rcases (degree_exchange ho j hg 0 1).symm with hb|hb
  · have e := cancel (ha.trans hb.symm)
    change U * A = A * U at ha
    rw [← e, ha]
  · exact congrArg₂ (· + ·) ha hb
  · exact (congrArg₂ (· + ·) ha hb).trans (add_comm _ _)
  · have e := cancel (ha.trans hb.symm)
    change U * B = B * U at hb
    rw [e, hb]

end

end Paley.Higher.FourAxis
