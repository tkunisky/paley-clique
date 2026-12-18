/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.SixAxisBlend
public import Paley.Higher.FourAxisLineOperators
public import Paley.Higher.FourAxisDiscrepancy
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
The signed square on the six pair charts.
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

theorem last_exchange {g : List DetLetter} (hg : inPairStabGap g) (a b : ℕ) :
    shiftBy ho g * lastCheb ho a b = lastCheb ho a b * shiftBy ho g ∨
    shiftBy ho g * lastCheb ho a b = lastCheb ho b a * shiftBy ho g :=
  exchange_six ho hg (((0,0),(0,0)),(a,b))

theorem square_stabilizer {g : List DetLetter} (hg : inPairStabGap g) :
    Commute (squareMean ho) (shiftBy ho g) := by
  let U := shiftBy ho g
  let A := lastCheb ho 1 0
  let B := lastCheb ho 0 1
  have cancel (h : U * A = U * B) : A = B := by
    have e := congrArg (fun x => shiftBy ho (detPathAdj g) * x) h
    change shiftBy ho (detPathAdj g) * (shiftBy ho g * A) =
      shiftBy ho (detPathAdj g) * (shiftBy ho g * B) at e
    simpa only [← mul_assoc, act_back, one_mul] using e
  suffices U * (A+B) = (A+B) * U by
    change ((1 / 2 : ℝ) • (A+B)) * U = U * ((1 / 2 : ℝ) • (A+B))
    rw [smul_mul_assoc, mul_smul_comm, this]
  rw [mul_add, add_mul]
  rcases last_exchange ho hg 1 0 with ha|ha <;>
    rcases (last_exchange ho hg 0 1).symm with hb|hb
  · have e := cancel (ha.trans hb.symm)
    change U * A = A * U at ha
    rw [← e, ha]
  · exact congrArg₂ (· + ·) ha hb
  · exact (congrArg₂ (· + ·) ha hb).trans (add_comm _ _)
  · have e := cancel (ha.trans hb.symm)
    change U * B = B * U at hb
    rw [e, hb]

def squareLine (a : Axis) : Op ho := reindex ho (frame a) (squareMean ho)

theorem squareLine_symm (a : Axis) : SymOp (squareLine ho a) :=
  reindex_symm ho _ (squareMean_symm ho)

theorem squareLine_commutes {a : Axis} {i : Color} (h : Along a i) :
    Commute (squareLine ho a) (step ho i) := by
  have e := (square_stabilizer ho (edge_stabilizer h)).eq
  rw [act_append, act_append] at e
  have t := congrArg (fun A => shiftBy ho (frame a) * A * shiftBy ho (detPathAdj (frame a))) e
  simp only [mul_assoc, act_cancel, mul_one] at t
  rw [← mul_assoc (shiftBy ho (frame a)) (shiftBy ho (detPathAdj (frame a))),
    act_cancel, one_mul] at t
  change squareLine ho a * step ho i = step ho i * squareLine ho a
  simpa only [squareLine, reindex, step, mul_assoc] using! t

theorem mask_last :
    pairMaskOp ho * lastCheb ho 1 0 * pairMaskOp ho = lastCheb ho 0 1 := by
  change path ho [.det (.mask true false)] * path ho [.mellin 0 0 0 0 1 0] *
    path ho [.det (.mask true false)] = path ho [.mellin 0 0 0 0 0 1]
  rw [← path_append, ← path_append, path, path, op, op]
  apply congrArg (rep ho)
  apply Subtype.ext
  funext n
  change ev (single _) n = ev (single _) n
  rw [ev_single, ev_single, eval_append, eval_append, eval_singleton, eval_singleton,
    eval_singleton]
  have h := card_zmod_mod_four _ (good n)
  change maskMat _ true false * QuartetSquare.six h 0 0 0 0 1 0 * maskMat _ true false =
    QuartetSquare.six h 0 0 0 0 0 1
  rw [six_new, six_new, sqpair_left, sqpair_right]
def blendLine (a : Axis) : Op ho := reindex ho (frame a) (weightedMean ho (1/4))

theorem blendLine_eq (a : Axis) :
    blendLine ho a = cubeLine ho a + (1/4 : ℝ) • squareLine ho a := by
  simp only [blendLine, cubeLine, squareLine, weightedMean, reindex,
    mul_add, add_mul, smul_mul_assoc, mul_smul_comm]

theorem blendLine_symm (a : Axis) : SymOp (blendLine ho a) :=
  reindex_symm ho _ (weightedMean_symm ho _)

theorem blendLine_commutes {a : Axis} {i : Color} (h : Along a i) :
    Commute (blendLine ho a) (step ho i) := by
  rw [blendLine_eq]
  exact (cubeLine_commutes ho h).add_left ((squareLine_commutes ho h).smul_left _)

end

end Paley.Higher.FourAxis
