/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisPairCharts
public import Paley.Higher.FourAxisVertexReduction
public import Paley.Higher.VertexPairInputs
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
Identify the three vertex inputs under the chart projection.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.VertexTest

open Paley.Arithmetic AppendixAAdmissible AppendixAL2
open MellinByConference.Curve.Convolution.Vertex
open MellinBlocks.Radial (Token Script project extent)
open Paley.FreeProb Row5PunctureAndRuleCombinatorics Row5DetAndAltOpenPaths Row5SineDiagonalization
open AmalgamatedCentering Row10AndRow7OpenWordBridge ChartToOpenPathComparison
open Rows6And8And10ChartBridge QuartetFreeMoments
open Rows9And11And12OutlierSectorBridge CliqueFrameArithmeticBridge
open Paley.Tree Paley.Quartet Filter Topology Matrix
open scoped RealInnerProductSpace Matrix
open SignedLines (PairInput centerCombo)
open SignedLines.PairInput (unit weight)
open Rows7To12ModelComparisonsPush (coordinate vfun)
open FourAxis
open RadialTree (meanStep)

noncomputable section

attribute [local instance] instPrime

variable (d : VertexTest) (ho : Rate)

theorem radial_second_factor : d.radial_factor ho 1 = vertex ho - d.c • (1 : Op ho) := by
  let z : VertexAlgebra := ⟨fun x => (x : ℝ), continuous_subtypeVal⟩
  have he : vfun (d.weights 1) = z - d.c • (1 : VertexAlgebra) := by
    ext x
    change (x : ℝ) - d.c = (x : ℝ) - d.c * 1
    rw [mul_one]
  have hz : V ho z = vertex ho := by
    apply functional_diag
    intro n
    change ev (promote (ordCombo 2)) n = _
    rw [ev, run_promote, evalCombo_ordCombo, ordinaryOp]
    simp [z, coordinate, mul_div_cancel₀]
  rw [radial_factor, he, map_sub, map_smul, map_one, hz]

theorem radial_unit_input (x : Space ho) :
    chart ho (old ho (unit.words d.c) x) = d.radial_weighted ho x 0 := by
  rw [d.radial_weighted_zero]
  exact (chart_projection ho).idem _

theorem radial_weight_input (x : Space ho) :
    chart ho (old ho (weight.words d.c) x) = d.radial_weighted ho x 1 := by
  have he : old ho (weight.words d.c) = old ho (centerCombo d.c) := rfl
  conv_rhs => rw [← d.radial_weighted_chart ho x 1, radial_weighted, d.radial_second_factor,
    _root_.sub_apply,
    _root_.smul_apply, one_apply_eq_self]
  rw [he, op_center, map_sub, (chart_projection ho).idem, ← map_sub]

theorem radial_step_input (x : Space ho) :
    chart ho (old ho (PairInput.step.words d.c) x) = meanStep ho (d.radial_weighted ho x 0) := by
  have ha : chart ho * X ho = X ho := chart_left ho (realizes_promote SignedLines.rep_x)
  have hb : X ho * chart ho = X ho := chart_right ho (realizes_promote SignedLines.rep_x)
  rw [on_chart ho _ (d.radial_weighted_chart ho x 0), d.radial_weighted_zero,
    ← mul_apply_eq_comp (X ho), hb]
  change chart ho (X ho x) = _
  rw [← mul_apply_eq_comp, ha]

end

end Paley.Higher.VertexTest
