/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row14Augment
public import Paley.Higher.EnergyBalance
import Mathlib.Tactic

/-!
The scalar coefficients for the averaged anchor bound
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.AnchorTree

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
local notation "U" => projU K

variable (hq : Fintype.card K % 4 = 1)
variable (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1)
variable (ht : T ∈ orderedTriples S)

open TwoCopiesRowLimitBridge Row12DistinctTripleRepair

local notation "n" => (S.card : ℝ)
local notation "yq" => ((1 : ℝ) / Real.sqrt (Fintype.card K : ℝ))

open SignedLines

variable (P : EnergyPlan)

open PairCert.Row14 Rows7To12ModelComparisonsPush

def plan : EnergyPlan where
  toVertexTest := vertex
  a := a14
  x := x14
  α := α14
  β := β14
  pen := pen14
  ma := am
  origin b := θ14 * (6 * b^3)
  linear b := θ14 * 6 * (2*b-1) - dm
  gain := 0
  s₀ := 3 * c14 * a14 / 4 + x14 * (1 - c14^2) / 2 - α14 +
    6 * θ14 * (2*c14 - 1) * c14 - dm * c14 + 2 * u14
  s₁ := 3 * c14 * x14 / 2 + 2 * v14
  low := by change 1/2 < c14; norm_num [c14, centerC]
  high := by change c14 < 1; norm_num [c14, centerC]
  hpen := by norm_num [pen14, pen]
  hb := by norm_num [β14, β]
  disc := by
    change ((β14 + 0) / 8)^2 < (α14 - 3/4 * c14 * (1-c14) * (β14 + 0)) * pen14
    norm_num [β14, β, α14, α, c14, centerC, pen14, pen]
  price := by
    intro t ht
    obtain ⟨hl, hu⟩ := abs_le.mp ht
    rw [abs_le]
    norm_num [a14, PairCert.Row14.ext, β14, β]
    constructor <;> linarith
  cross := by norm_num [x14, xcoef]
  origin_cont := by fun_prop
  linear_cont := by fun_prop
  outside := fun _ ht => exterior_energy ht

theorem plan_inside : plan.Inside := by
  intro t ht m
  have h := interior_energy ht m
  rw [k14_form] at h
  refine h.trans_eq ?_
  congr 1
  simp only [EnergyPlan.innerPay, EnergyPlan.innerSlope, plan, vertex,
    VertexTest.shift, p14, twoCopiesKScalar]
  ring

def test := spec.test 5

theorem test_a : test.m.a = am := by
  change (((MNum 0 0 : ℚ) / den : ℚ) : ℝ) = am
  simp [am]

theorem test_d : test.m.d = dm := by
  change (((MNum 1 1 : ℚ) / den : ℚ) : ℝ) = dm
  simp [dm]

include hq hc in
theorem net_eq (hs : S.Nonempty) :
    plan.net S = vertex.discounted test S + θ14 * cubicFloor S := by
  rw [EnergyPlan.net, VertexTest.discounted, test_a, test_d, bias_exact hq hc hs, cubicFloor]
  simp only [plan]
  ring

end

end Paley.Higher.AnchorTree
