/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.VertexComparison
import all Paley.FreeProb.Rows7To12UnconditionalComparison
import Mathlib.Tactic

/-!
The chart test for the centered pair of weights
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

open Realization Row12AndRows911BulkMomentsPush Rows7To12FromOpenWordCascadePush
open Finset

def shift (t : ℝ) := t - d.c

def weights : Fin 2 → VWeight :=
  ![1, ⟨d.shift, by unfold shift; fun_prop⟩]

def slots (i j : Fin 4) : Piece VWeight :=
  let a := d.weights (coord i)
  let t := Rows7To12ModelComparisonsPush.extend (d.energy i j)
  let b := d.weights (coord j)
  if i.val < 2 then
    if j.val < 2 then .diag (a * t * b) else .edge (a * t) b
  else
    if j.val < 2 then .edge a (t * b) else .two a t b

abbrev Index := (Fin 2 × Fin 2 × Fin 3) ⊕ (Fin 4 × Fin 4)

def terms : Index → ℝ × Piece VWeight
  | .inr (i,j) => (1,d.slots i j)
  | .inl (i,j,k) =>
    let a := d.weights i
    let b := d.weights j
    let m := (4 / 3) * d.U i j
    ![(m,.mark a b), (-m,.two a 1 b), (m / 4,.diag (a*b))] k

def factor (i : Fin 2) := V ho (vfun (d.weights i))

def column (i : Fin 4) : Op ho :=
  if i.val < 2 then d.factor ho (coord i) else X ho * d.factor ho (coord i)

def columnT (i : Fin 4) : Op ho :=
  if i.val < 2 then d.factor ho (coord i) else d.factor ho (coord i) * X ho

def weighted (x : Space ho) (i : Fin 2) := d.factor ho i (chart ho x)

theorem weighted_chart (x : Space ho) (i : Fin 2) :
    chart ho (d.weighted ho x i) = d.weighted ho x i := by
  unfold weighted factor
  rw [← mul_apply_eq_comp, Rows7To12UnconditionalComparisonPush.V_chart, mul_apply_eq_comp,
    (chart_projection ho).idem]

theorem weighted_zero (x : Space ho) : d.weighted ho x 0 = chart ho x := by
  change V ho 1 (chart ho x) = _
  rw [map_one, one_apply_eq_self]

theorem column_eq (x : Space ho) (i : Fin 4) :
    d.column ho i (chart ho x) = chartSource ho (d.weighted ho x) i := by
  fin_cases i <;> rfl

theorem column_dual (i : Fin 4) (x y : Space ho) :
    ⟪x,d.columnT ho i y⟫ = ⟪d.column ho i x,y⟫ := by
  simp only [columnT, column, factor]
  split <;> simp only [mul_apply_eq_comp, V_symm ho _ _ _, X_symm ho _ _]

theorem slots_action (i j : Fin 4) :
    action ho 1 (d.slots i j) = d.columnT ho i * V ho (d.energy i j) * d.column ho j := by
  have h (a b : VWeight) : vfun (a * b) = vfun a * vfun b := rfl
  simp only [slots, columnT, column, factor]
  split <;> split <;> simp only [action, h, map_mul, extend_eq, mul_assoc]

theorem defect_action (i j : Fin 2) :
    (∑ k : Fin 3, (d.terms (.inl (i,j,k))).1 • action ho 1 (d.terms (.inl (i,j,k))).2) =
      (4 / 3 * d.U i j) • (d.factor ho i * defect ho * d.factor ho j) := by
  have h (a b : VWeight) : vfun (a * b) = vfun a * vfun b := rfl
  have u : vfun 1 = 1 := rfl
  simp [Fin.sum_univ_three, terms, action, h, u, factor, defect, mul_add,
    add_mul, mul_assoc, smul_add, smul_smul, div_eq_mul_inv, sub_eq_add_neg]

def chartTest := limitOp ho 1 (comboWord d.terms)

theorem chart_test (x : Space ho) :
    let y := d.weighted ho x
    let v := chartSource ho y
    ⟪x,d.chartTest ho x⟫ = 4/3 * evalForm ho d.U (defect ho) y +
      ⟪v,fourAct ho d.energy v⟫ := by
  dsimp only
  rw [chartTest, combo_eq, mul_apply_eq_comp, mul_apply_eq_comp, ← chart_symm,
    Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, d.defect_action]
  rw [_root_.add_apply, inner_add_right]
  apply congrArg₂ (· + ·)
  · simp only [_root_.sum_apply, inner_sum, _root_.smul_apply, real_inner_smul_right,
      mul_apply_eq_comp, evalForm, mul_sum, mul_assoc, weighted, factor, V_symm ho _ _ _]
  · simp only [terms, one_smul, d.slots_action, _root_.sum_apply, inner_sum, mul_apply_eq_comp,
      d.column_dual, d.column_eq, PiLp.inner_apply, fourAct]

end

end Paley.Higher.VertexTest
