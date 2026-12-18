/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row23Schur
public import Paley.Higher.EnergyContradiction
import Mathlib.Tactic

/-!
# The exchange plan at 0.59395

The centered square contributes the linear correction to α below.
All of the signed residual is kept for the separate exterior inequality.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.RadialTree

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

open PairCert.Row23 Rows7To12ModelComparisonsPush

open Realization Row12AndRows911BulkMomentsPush Row12IndependentMarkBridge
open scoped Matrix.Norms.Elementwise

def vertex : VertexTest where
  c := c23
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

def αShift := α23 - 2 * c23^2 * pen23

def plan : EnergyPlan where
  toVertexTest := vertex
  a := a23
  x := x23
  α := αShift
  β := β23
  pen := pen23
  ma := am
  origin b := -a₀ b
  linear b := -rate b
  gain := 0
  s₀ := 3 * c23 * a23 / 4 + x23 * (1 - c23^2) / 2 - αShift -
    rate c23 * c23 + 2 * u23
  s₁ := 3 * c23 * x23 / 2 + 2 * v23
  low := by change 1/2 < c23; norm_num [c23, centerC]
  high := by change c23 < 1; norm_num [c23, centerC]
  hpen := by norm_num [pen23, pen]
  hb := by norm_num [β23, β]
  disc := by
    change ((β23 + 0) / 8)^2 < (αShift - 3/4 * c23 * (1-c23) * (β23 + 0)) * pen23
    norm_num [β23, β, αShift, α23, α, c23, centerC, pen23, pen]
  price := by
    intro t ht
    obtain ⟨hl, hu⟩ := abs_le.mp ht
    rw [abs_le]
    norm_num [a23, PairCert.Row23.ext, β23, β]
    constructor <;> linarith
  cross := by norm_num [x23, xcoef]
  origin_cont := by unfold a₀; fun_prop
  linear_cont := by unfold rate b₁; fun_prop
  outside := fun _ ht => exterior_energy ht

theorem plan_inside : plan.Inside := by
  intro t ht m
  have h := interior_energy ht m
  rw [k23_form] at h
  refine h.trans_eq ?_
  congr 1
  simp only [EnergyPlan.innerPay, EnergyPlan.innerSlope, plan, vertex,
    VertexTest.shift, p23, αShift, twoCopiesKScalar]
  ring

theorem total_eq : total23 = β23 + 4 * γ23 := by
  norm_num [total23, totalB, β23, β, γ23, shiftG]

theorem disc : total23 ^ 2 < 128 * α23 * pen23 := by
  norm_num [total23, totalB, α23, α, pen23, pen]

end

end Paley.Higher.RadialTree
