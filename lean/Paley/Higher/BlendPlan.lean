/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.BlendSchur
public import Paley.Higher.SixAxisEnergyBalance
public import Paley.Higher.EnergyContradiction
import Mathlib.Tactic

/-!
# The exchange plan at 0.583

The centered square contributes the linear correction to α below.
All of the signed residual is kept for the separate exterior inequality.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.BlendTree

open Paley.FreeProb Paley.Quartet Paley.Spectral Paley.Tree
open CliqueFrameArithmeticBridge Row12TwoCopyOperatorBridge Row12FromOpenWordBridge
open Row12AndRows911BulkMomentsPush FiveFaceCliqueBridge
open Paley.Arithmetic Row5SineDiagonalization ChartToOpenPathComparison
open Filter Topology Matrix Finset
open scoped BigOperators

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {S : Finset (Option K)} {T : Option K × Option K × Option K}

open Row12IndependentMarkBridge Row12SpectralTailAndAnchorBridge AppendixAAdmissible

local notation "C" => projConfR K

variable (hq : Fintype.card K % 4 = 1)
variable (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1)
variable (ht : T ∈ orderedTriples S)

open TwoCopiesRowLimitBridge Row12DistinctTripleRepair

local notation "n" => (S.card : ℝ)
local notation "yq" => ((1 : ℝ) / Real.sqrt (Fintype.card K : ℝ))

open SignedLines

variable (P : EnergyPlan)

open PairCert.Blend Rows7To12ModelComparisonsPush

open Realization Row12AndRows911BulkMomentsPush Row12IndependentMarkBridge
open scoped Matrix.Norms.Elementwise

def vertex : VertexTest where
  c := cP
  U := U2
  H := H
  R := R
  Q := V
  Qpos := V_posDef
  Qcont := by
    unfold V chebEval
    exact continuous_finsetSum _ fun k _ => ((continuous_chebHalf k).comp
      (by fun_prop : Continuous fun z : Box => 2 * ((z : ℝ) / 2))).smul continuous_const
  Rpos := R_posDef
  mean := mean_positive

def αShift := αP - 2 * cP^2 * penP

def plan : EnergyPlan where
  toVertexTest := vertex
  a := aP
  x := xP
  α := αShift
  β := βP
  pen := penP
  ma := am
  origin b := -a₀ b
  linear b := -rate b
  gain := 0
  s₀ := 3 * cP * aP / 4 + xP * (1 - cP^2) / 2 - αShift -
    rate cP * cP + 2 * uP
  s₁ := 3 * cP * xP / 2 + 2 * vP
  low := by change 1/2 < cP; norm_num [cP, centerC]
  high := by change cP < 1; norm_num [cP, centerC]
  hpen := by norm_num [penP, pen]
  hb := by norm_num [βP, β]
  disc := by
    change ((βP + 0) / 8)^2 < (αShift - 3/4 * cP * (1-cP) * (βP + 0)) * penP
    norm_num [βP, β, αShift, αP, α, cP, centerC, penP, pen]
  price := by
    intro t ht
    obtain ⟨hl, hu⟩ := abs_le.mp ht
    rw [abs_le]
    norm_num [aP, PairCert.Blend.ext, βP, β]
    constructor <;> linarith
  cross := by norm_num [xP, xcoef]
  origin_cont := by unfold a₀; fun_prop
  linear_cont := by unfold rate b₁; fun_prop
  outside := fun _ ht => exterior_energy ht

theorem plan_inside : plan.BlendInside squareConstant squareSlope := by
  intro t ht m
  have h := interior_energy ht m
  rw [k_form] at h
  have e : plan.meanCorrect plan.c 0 0 m = m := by unfold EnergyPlan.meanCorrect; ring
  simp only [EnergyPlan.blendGap, EnergyPlan.insideGap, e, EnergyPlan.insideVector, mul_zero,
    sub_zero, zero_mul]
  refine h.trans_eq ?_
  conv_rhs => rw [add_assoc]
  congr 1
  simp only [EnergyPlan.innerPay, EnergyPlan.innerSlope, plan, vertex, ProductPairs.squareBonus,
    VertexTest.shift, pP, αShift, twoCopiesKScalar]
  ring

theorem total_eq : totalP = βP + 4 * γP := by
  norm_num [totalP, totalB, βP, β, γP, shiftG]

theorem disc : totalP ^ 2 < 128 * αP * penP := by
  norm_num [totalP, totalB, αP, α, penP, pen]

end

end Paley.Higher.BlendTree
