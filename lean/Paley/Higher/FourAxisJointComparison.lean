/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisSplit
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Tree.FreeProductRealization
import all Paley.Tree.FreeProductProjection
import all Paley.Tree.CliqueStateFaces
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

import Mathlib.Tactic

/-!
The four-axis line comparison used by the rational certificate.
The old signed mean has one matrix coefficient and the cubic mean has a single scalar coefficient.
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
open SignedLines (discreteValue)
open Cholesky Row13Tree Finset
open WideCert (chain)
open scoped Kronecker Matrix.Norms.Elementwise

noncomputable section

variable (ho : Rate)
local notation "P" => oldProjection ho
local notation "R" => diagAct (k := 12) (oldProjection ho)
local notation "S" => diagAct (k := 12) (signedMean ho)
local notation "L" => diagAct (k := 12) (lineAway ho)
local notation "V" => Column 12 (Space ho)

structure JointTest (A B T : Square 12) (p s l : ℝ) : Prop where
  cost : ScalarTest p s l
  toll : T.PosDef
  chain : (WideCert.chain (A - fee p) B T).PosDef
  minus : (A - fee s - (2 : ℝ) • B).PosDef
  plus : (A - fee s + (2 : ℝ) • B).PosDef

theorem joint_bound_of_test {A B T : Square 12} {p s l : ℝ} (h : JointTest A B T p s l)
    (x : V) :
    ⟪x, matrixLift T (L x)⟫ ≤
      ⟪x, matrixLift A x⟫ - ⟪x, matrixLift B (S x)⟫ + l * ⟪x 0,cubicMean ho (x 0)⟫ := by
  have hc := scalar_cost ho h.cost (x 0)
  have hr := chain_bound ho h.toll h.chain (R x)
  have he := endpoint ho h.minus h.plus (x - R x)
  rw [keep_line, subtract_fee] at hr
  rw [subtract_fee] at he
  change 0 ≤ p * ⟪R x 0,R x 0⟫ + s * ⟪(x - R x) 0,(x - R x) 0⟫ +
    l * ⟪x 0,cubicMean ho (x 0)⟫ at hc
  rw [split ho A x, split_signed]
  linarith only [hc, hr, he]

end

end Paley.Higher.FourAxis
