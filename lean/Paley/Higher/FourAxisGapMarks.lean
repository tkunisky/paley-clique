/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisGapLift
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
Rotate the signed and unsigned discrepancy through the three marks.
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
open SignedLines (evenLine oddLine Color Axis Marks rot frame edge maskLetters zig)
open Finset
open PairCert (harmonic)
open RadialTree (discrepancy mode_three)

noncomputable section

attribute [local instance] instPrime
open UniformSpace

variable (ho : Rate)

def turnGap (K : Type) [Field K] [Fintype K] [DecidableEq K] (σ : Marks) :=
  permTorusMat K σ⁻¹ * gapMatrix K * permTorusMat K σ

def gapAt (σ : Marks) : Family := fun p => localRestrict (turnGap (ZMod p) σ)

def turnedWords (σ : Marks) : Combo :=
  times (times (promote (permCombo σ⁻¹)) gapCombo) (promote (permCombo σ))

def gapWords (σ : Marks) : Combo :=
  times (times (promote dPlusCombo) (turnedWords σ)) (promote dPlusCombo)

theorem gap_realizes (σ : Marks) : Realizes (gapAt σ) (gapWords σ) := by
  refine ⟨3, 3, 3, by norm_num, by norm_num, le_rfl, ?_⟩
  intro p _ hp
  have hq := card_zmod_mod_four p hp
  have hn : Quartet.matOpNormLe (turnGap (ZMod p) σ) 3 := by
    simpa only [turnGap, one_mul, mul_one] using Quartet.matOpNormLe_mul
      (Quartet.matOpNormLe_mul (matOpNormLe_permTorusMat _ σ⁻¹) (gap_bound hq))
      (matOpNormLe_permTorusMat _ σ)
  refine ⟨lift_localRestrict hq ?_ hn, matOpNormLe_localRestrict hn⟩
  rw [turnedWords, runCombo_times, runCombo_times, run_promote, run_promote,
    evalCombo_permCombo, evalCombo_permCombo, run_gap]
  rfl

theorem gapAt_symmetric (σ : Marks) : SignedLines.RealSymmetric (gapAt σ) := by
  intro p _ hp
  rw [gapAt, isHermitian_iff_isSymm, IsSymm, localRestrict, turnGap]
  simp only [transpose_mul, transpose_transpose, permTorusMat_transpose,
    gap_symmetric (card_zmod_mod_four _ hp), inv_inv, Matrix.mul_assoc]

theorem gapAt_link (i : Fin 3) :
    Link ho (gapAt (rot i)) (fun x => ⟪atMark ho x i, rawGap ho (atMark ho x i)⟫) := by
  refine ⟨gapAt_symmetric _, _, gap_realizes _, ?_⟩
  intro x
  have f : frame (evenLine i) = [.perm (rot i)⁻¹] := by fin_cases i <;> rfl
  have g : detPathAdj (frame (evenLine i)) = [.perm (rot i)] := by
    rw [f]
    change [DetLetter.perm ((rot i)⁻¹)⁻¹] = _
    rw [inv_inv]
  change ⟪x, op ho (gapWords (rot i)) x⟫ = ⟪atMark ho x i, rawGap ho (atMark ho x i)⟫
  unfold atMark
  rw [gapWords, turnedWords, op_mul, op_mul, op_mul, op_mul, op_gap,
    mul_apply_eq_comp, mul_apply_eq_comp, ← chart, ← chart_symm, mul_apply_eq_comp,
    mul_apply_eq_comp, act_adjoint, detPathAdj_involutive, g, f]
  rfl

def combinedGap : Family := fun p => (1/3 : ℝ) • ∑ i, gapAt (rot i) p

theorem gap_link : Link ho combinedGap (discrepancy ho) := by
  have h := (Link.sum univ (gapAt_link ho)).scale (1/3)
  obtain ⟨hs,L,hr,he⟩ := h
  refine ⟨hs,L,hr,fun x => ?_⟩
  rw [he, discrepancy_marks]
  ring

end

end Paley.Higher.FourAxis
