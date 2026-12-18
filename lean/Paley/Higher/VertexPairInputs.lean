/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.VertexWeights
public import Paley.Higher.PairMetricModel
import all Paley.FreeProb.Rows7To12UnconditionalComparison
import all Paley.FreeProb.Rows7To12ModelComparisons
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import Mathlib.Tactic

/-!
Realizing the pair inputs as the constant, the centered coordinate and the step
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.VertexTest

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree SignedLines
open Row13Tree (embed)
open scoped RealInnerProductSpace

noncomputable section

variable (d : VertexTest) (ho : Rows6To23.OpenWordCancellationStmt)

open Paley.Arithmetic AppendixAAdmissible Row5PunctureAndRuleCombinatorics
open Rows7To12UnconditionalComparisonPush Rows7To12FromOpenWordCascadePush
open ChartToOpenPathComparison Row12AndRows911BulkMomentsPush
open PairInput

attribute [local instance] Rows7To12ModelComparisonsPush.instPrime

theorem second_factor : d.factor ho 1 = vertex ho - d.c • (1 : Op ho) := by
  let z : VertexAlgebra := ⟨fun x => (x : ℝ), continuous_subtypeVal⟩
  have he : vfun (d.weights 1) = z - d.c • (1 : VertexAlgebra) := by
    ext x
    change (x : ℝ) - d.c = (x : ℝ) - d.c * 1
    rw [mul_one]
  have hz : V ho z = vertex ho := by
    apply functional_diag
    intro n
    change ev (ordCombo 2) n = _
    rw [ev, evalCombo_ordCombo, ordinaryOp]
    simp [z, coordinate, mul_div_cancel₀]
  rw [factor, he, map_sub, map_smul, map_one, hz]

theorem unit_input (x : Space ho) :
    chart ho (op ho (unit.words d.c) x) = d.weighted ho x 0 := by
  rw [d.weighted_zero]
  exact (chart_projection ho).idem _

theorem weight_input (x : Space ho) :
    chart ho (op ho (weight.words d.c) x) = d.weighted ho x 1 := by
  have he : op ho (weight.words d.c) = op ho (centerCombo d.c) := rfl
  conv_rhs => rw [← d.weighted_chart ho x 1, weighted, d.second_factor, _root_.sub_apply,
    _root_.smul_apply, one_apply_eq_self]
  rw [he, op_center, map_sub, (chart_projection ho).idem, ← map_sub]

theorem step_input (x : Space ho) :
    chart ho (op ho (PairInput.step.words d.c) x) = meanStep ho (d.weighted ho x 0) := by
  have ha : chart ho * X ho = X ho := chart_left ho (represents_poly 0 .edge)
  have hb : X ho * chart ho = X ho := chart_right ho (represents_poly 0 .edge)
  rw [on_chart ho _ (d.weighted_chart ho x 0), d.weighted_zero, ← mul_apply_eq_comp (X ho), hb]
  change chart ho (X ho x) = _
  rw [← mul_apply_eq_comp, ha]

end

end Paley.Higher.VertexTest
