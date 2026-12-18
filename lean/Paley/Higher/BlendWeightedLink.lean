/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ProductWeightedState
public import Paley.Higher.BlendAlternatingMode
import all Paley.FreeProb.ChartToOpenPathComparison
import Mathlib.Tactic

/-!
Polarize the vanishing of the cubic discrepancy on the two supported columns.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.BlendTree

open Paley.Arithmetic AppendixAAdmissible AppendixAL2 AppendixAMellinStep
open MellinByConference MellinByConference.Curve.Convolution
open MellinByConference.Curve.Convolution.Vertex
open Paley.FreeProb Row5PunctureAndRuleCombinatorics Row5DetAndAltOpenPaths
open ChartToOpenPathComparison Row5SineDiagonalization
open Paley.Spectral Paley.Quartet Matrix Finset
open scoped Matrix
open Paley.FreeProb FiveFaceCliqueBridge Row12TwoCopyOperatorBridge CliqueFrameArithmeticBridge
open SignedLines (state state_eq state_unit testValue Marks rot)
open Rows9And11And12OutlierSectorBridge
open Filter Topology
open ProductTree (weightedGap weighted_limit)
open FourAxis
open SignedLines (centerV centerCombo rep_center state_bound)
open scoped RealInnerProductSpace
open Row5PureCovariantMarginalClosure
attribute [local instance] instPrime

noncomputable section

variable (ho : Rate)

def discrepancy (x y : Space ho) :=
  alternatingThree ho x y + (∑ a, ⟪x,cubeLine ho a y⟫) / 6

theorem weighted_link (c : ℝ) :
    Link ho (weightedGap c) (fun x =>
      discrepancy ho (chart ho (old ho (centerCombo c) x))
        (chart ho (old ho (centerCombo c) x))) := by
  obtain ⟨hs,L,hL,he⟩ := gap_link ho
  have h := realizes_promote (rep_center c)
  refine ⟨?_,_,realizes_mul (realizes_mul (realizes_adj h) hL) h,?_⟩
  · intro p _ hp
    have ha := (isHermitian_iff_isSymm.mp (hs p hp)).eq
    rw [weightedGap, isHermitian_iff_isSymm, IsSymm, transpose_mul, transpose_mul,
      transpose_transpose, ha, Matrix.mul_assoc]
  · intro x
    rw [op_mul, op_mul, mul_apply_eq_comp, mul_apply_eq_comp, ← op_transpose, he]
    rfl

theorem centered_input (x : Space ho) : chart ho (old ho (centerCombo cP) x) = aug ho x 1 :=
  vertex.radial_weight_input ho x

theorem sum_input (x : Space ho) :
    chart ho (old ho (centerCombo (cP-1)) x) = chart ho x + aug ho x 1 := by
  rw [← centered_input, op_center, op_center]
  simp only [map_sub, map_smul, (chart_projection ho).idem]
  module

def jointGap : Family := fun p =>
  (cubePay - cubeMix) • combinedGap p + (cubeDiag - cubeMix) • weightedGap cP p +
    cubeMix • weightedGap (cP-1) p

def jointCost (x y : Space ho) :=
  cubePay * discrepancy ho x x + cubeMix * (discrepancy ho x y + discrepancy ho y x) +
    cubeDiag * discrepancy ho y y

theorem joint_link :
    Link ho jointGap (fun x => jointCost ho (chart ho x) (aug ho x 1)) := by
  have h := (((gap_link ho).scale (cubePay - cubeMix)).add
    ((weighted_link ho cP).scale (cubeDiag - cubeMix))).add
    ((weighted_link ho (cP-1)).scale cubeMix)
  obtain ⟨hs, L, hl, he⟩ := h
  refine ⟨hs, L, hl, fun x => ?_⟩
  simp only [he, sum_input, centered_input]
  change (cubePay - cubeMix) * discrepancy ho (chart ho x) (chart ho x) + _ + _ = _
  simp only [jointCost, discrepancy, ← mode_three, map_add, inner_add_left, inner_add_right,
    sum_add_distrib]
  ring

theorem joint_limit (seq : PrimeCliqueSeq) (hp : Tendsto seq.p atTop atTop) :
    Tendsto (fun k => testValue seq jointGap k) atTop (𝓝 0) := by
  have hh := (((gap_vanishes seq hp).const_mul (cubePay - cubeMix)).add
    ((weighted_limit cP seq hp).const_mul (cubeDiag - cubeMix))).add
    ((weighted_limit (cP-1) seq hp).const_mul cubeMix)
  simp only [testValue, jointGap, map_add, map_smul, smul_eq_mul, mul_zero, add_zero] at hh ⊢
  exact hh

end

end Paley.Higher.BlendTree
