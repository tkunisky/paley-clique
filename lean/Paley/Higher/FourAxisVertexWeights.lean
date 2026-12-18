/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisChartSource
public import Paley.Higher.FourAxisVertexPrice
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
Evaluate the original continuous vertex test on the larger representation.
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
open Rows7To12FromOpenWordCascadePush (comboWord VWeight)
open Rows7To12ModelComparisonsPush (coordinate vfun extend_eq meanV Box Four FourV atBox box_ext
  box_mul constantFour)
open Row12FromOpenWordBridge Row12AndRows911BulkMomentsPush
open Row12TwoCopyOperatorBridge WeightedInverse Row12IndependentMarkBridge
open Realization
open SignedLines (quad quad_inner)
open scoped Matrix.Norms.Elementwise
open FourAxis
open Finset
open RadialTree (Inputs source meanStep)
open SignedLines (coord sum_triple)

noncomputable section

variable (d : VertexTest) (ho : Rate)

def radial_factor (i : Fin 2) := V ho (vfun (d.weights i))

def radial_column (i : Fin 4) : Op ho :=
  if i.val < 2 then d.radial_factor ho (coord i) else X ho * d.radial_factor ho (coord i)

def radial_columnT (i : Fin 4) : Op ho :=
  if i.val < 2 then d.radial_factor ho (coord i) else d.radial_factor ho (coord i) * X ho

def radial_weighted (x : Space ho) (i : Fin 2) := d.radial_factor ho i (chart ho x)

theorem radial_weighted_chart (x : Space ho) (i : Fin 2) :
    chart ho (d.radial_weighted ho x i) = d.radial_weighted ho x i := by
  unfold radial_weighted radial_factor
  rw [← mul_apply_eq_comp, FourAxis.V_chart, mul_apply_eq_comp,
    (chart_projection ho).idem]

theorem radial_weighted_zero (x : Space ho) : d.radial_weighted ho x 0 = chart ho x := by
  change V ho 1 (chart ho x) = _
  rw [map_one, one_apply_eq_self]

theorem radial_column_eq (x : Space ho) (i : Fin 4) :
    d.radial_column ho i (chart ho x) = chartSource ho (d.radial_weighted ho x) i := by
  fin_cases i <;> rfl

theorem radial_column_dual (i : Fin 4) (x y : Space ho) :
    ⟪x,d.radial_columnT ho i y⟫ = ⟪d.radial_column ho i x,y⟫ := by
  simp only [radial_columnT, radial_column, radial_factor]
  split <;> simp only [mul_apply_eq_comp, V_symm ho _ _ _, X_symm ho _ _]

theorem radial_slots_action (i j : Fin 4) :
    action ho 1 (d.slots i j) = d.radial_columnT ho i * V ho (d.energy i j) *
      d.radial_column ho j := by
  have h (a b : VWeight) : vfun (a * b) = vfun a * vfun b := rfl
  simp only [slots, radial_columnT, radial_column, radial_factor]
  split <;> split <;> simp only [action, h, map_mul, extend_eq, mul_assoc]

theorem radial_defect_action (i j : Fin 2) :
    (∑ k : Fin 3, (d.terms (.inl (i,j,k))).1 • action ho 1 (d.terms (.inl (i,j,k))).2) =
      (4 / 3 * d.U i j) • (d.radial_factor ho i * defect ho * d.radial_factor ho j) := by
  have h (a b : VWeight) : vfun (a * b) = vfun a * vfun b := rfl
  have u : vfun 1 = 1 := rfl
  simp [Fin.sum_univ_three, terms, action, h, u, radial_factor, FourAxis.defect, mul_add,
    add_mul, mul_assoc, smul_add, smul_smul, div_eq_mul_inv, sub_eq_add_neg]

def radial_chartTest := limitOp ho 1 (comboWord d.terms)

theorem radial_chart_test (x : Space ho) :
    let y := d.radial_weighted ho x
    let v := chartSource ho y
    ⟪x,d.radial_chartTest ho x⟫ = 4/3 * evalForm ho d.U (defect ho) y +
      ⟪v,fourAct ho d.energy v⟫ := by
  dsimp only
  rw [radial_chartTest, combo_eq, mul_apply_eq_comp, mul_apply_eq_comp, ← chart_symm,
    Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, d.radial_defect_action]
  rw [_root_.add_apply, inner_add_right]
  apply congrArg₂ (· + ·)
  · simp only [_root_.sum_apply, inner_sum, _root_.smul_apply, real_inner_smul_right,
      mul_apply_eq_comp, evalForm, mul_sum, mul_assoc, radial_weighted, radial_factor,
      V_symm ho _ _ _]
  · simp only [terms, one_smul, d.radial_slots_action, _root_.sum_apply, inner_sum,
      mul_apply_eq_comp, d.radial_column_dual, d.radial_column_eq, PiLp.inner_apply, fourAct]

end

end Paley.Higher.VertexTest
