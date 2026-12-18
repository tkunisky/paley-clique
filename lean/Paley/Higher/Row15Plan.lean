/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row15Schur
public import Paley.Higher.EnergyContradiction
import Mathlib.Tactic

/-!
The signed residual plan at 0.6055
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ResidualTree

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

open PairCert.Row15 Rows7To12ModelComparisonsPush

open Realization Row12AndRows911BulkMomentsPush Row12IndependentMarkBridge
open scoped Matrix.Norms.Elementwise

def vertex : VertexTest where
  c := c15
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

def plan : EnergyPlan where
  toVertexTest := vertex
  a := a15
  x := x15
  α := α15
  β := β15
  pen := pen15
  ma := am
  origin b := -a₀ b
  linear b := -b₁ b - 2 * γ15 * b - dm
  gain := 4 * γ15
  s₀ := 3 * c15 * a15 / 4 + x15 * (1 - c15^2) / 2 - α15 +
    (-b₁ c15 - 2 * γ15 * c15 - dm) * c15 + 2 * u15
  s₁ := 3 * c15 * x15 / 2 + 2 * v15
  low := by change 1/2 < c15; norm_num [c15, centerC]
  high := by change c15 < 1; norm_num [c15, centerC]
  hpen := by norm_num [pen15, pen]
  hb := by norm_num [β15, β, γ15, shiftG]
  disc := by
    change ((β15 + 4 * γ15) / 8)^2 < (α15 - 3/4 * c15 * (1-c15) * (β15 + 4 * γ15)) * pen15
    norm_num [β15, β, γ15, shiftG, α15, α, c15, centerC, pen15, pen]
  price := by
    intro t ht
    obtain ⟨hl, hu⟩ := abs_le.mp ht
    rw [abs_le]
    norm_num [a15, PairCert.Row15.ext, β15, β]
    constructor <;> linarith
  cross := by norm_num [x15, xcoef]
  origin_cont := by unfold a₀; fun_prop
  linear_cont := by unfold b₁; fun_prop
  outside := fun _ ht => exterior_energy ht

theorem plan_inside : plan.Inside := by
  intro t ht m
  have h := interior_energy ht m
  rw [k15_form] at h
  refine h.trans_eq ?_
  congr 1
  simp only [EnergyPlan.innerPay, EnergyPlan.innerSlope, plan, vertex,
    VertexTest.shift, p15, twoCopiesKScalar]
  ring

def test := spec.test 7

theorem test_a : test.m.a = am := by
  change (((MNum 0 0 : ℚ) / den : ℚ) : ℝ) = am
  simp [am]

theorem test_d : test.m.d = dm := by
  change (((MNum 1 1 : ℚ) / den : ℚ) : ℝ) = dm
  simp [dm]

def lower (b H w : ℝ) :=
  -a₀ b - b₁ b * H + 4 * γ15 * w - 2 * γ15 * b * H

include hq hc in
theorem net_eq (hs : S.Nonempty) :
    plan.net S = vertex.discounted test S +
      lower (cliqueCp S) (fourthBias S) (exteriorMeanModel S) := by
  rw [EnergyPlan.net, VertexTest.discounted, test_a, test_d, bias_exact hq hc hs]
  simp only [plan, lower]
  ring

end

end Paley.Higher.ResidualTree
