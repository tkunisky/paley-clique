/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row13ChartBound
import all Paley.FreeProb.Rows7To12UnconditionalComparison
import Mathlib.Tactic

/-!
Writing the Row 13 bound as a single chart test

Apply the inequality to a vector and its multiple by the centered vertex observable.
The terms with at most two edges use the continuous weights of the bulk comparison.
The cubic contrast is kept separate.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.SignedLines

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree
open scoped RealInnerProductSpace

noncomputable section

variable (ho : Rows6To23.OpenWordCancellationStmt)

open Realization Row12AndRows911BulkMomentsPush Rows7To12FromOpenWordCascadePush
open Finset

def shift (t : ℝ) := t - row13C

def weights : Fin 2 → VWeight :=
  ![1, ⟨shift, by unfold shift; fun_prop⟩]

def slots (i j : Fin 4) : Piece VWeight :=
  let a := weights (coord i)
  let t := Rows7To12ModelComparisonsPush.extend (energy i j)
  let b := weights (coord j)
  if i.val < 2 then
    if j.val < 2 then .diag (a * t * b) else .edge (a * t) b
  else
    if j.val < 2 then .edge a (t * b) else .two a t b

abbrev Index13 := (Fin 2 × Fin 2 × Fin 3) ⊕ (Fin 4 × Fin 4)

def terms : Index13 → ℝ × Piece VWeight
  | .inr (i,j) => (1,slots i j)
  | .inl (i,j,k) =>
    let a := weights i
    let b := weights j
    let m := (4 / 3) * row13Coupling i j
    ![(m,.mark a b), (-m,.two a 1 b), (m / 4,.diag (a*b))] k

def factor (i : Fin 2) := V ho (vfun (weights i))

def column (i : Fin 4) : Op ho :=
  if i.val < 2 then factor ho (coord i) else X ho * factor ho (coord i)

def columnT (i : Fin 4) : Op ho :=
  if i.val < 2 then factor ho (coord i) else factor ho (coord i) * X ho

def weighted (x : Space ho) (i : Fin 2) := factor ho i (chart ho x)

theorem weighted_chart (x : Space ho) (i : Fin 2) :
    chart ho (weighted ho x i) = weighted ho x i := by
  unfold weighted factor
  rw [← mul_apply_eq_comp, Rows7To12UnconditionalComparisonPush.V_chart, mul_apply_eq_comp,
    (chart_projection ho).idem]

theorem weighted_zero (x : Space ho) : weighted ho x 0 = chart ho x := by
  change V ho 1 (chart ho x) = _
  rw [map_one, one_apply_eq_self]

theorem column_eq (x : Space ho) (i : Fin 4) :
    column ho i (chart ho x) = chartSource ho (weighted ho x) i := by
  fin_cases i <;> rfl

theorem column_dual (i : Fin 4) (x y : Space ho) :
    ⟪x,columnT ho i y⟫ = ⟪column ho i x,y⟫ := by
  simp only [columnT, column, factor]
  split <;> simp only [mul_apply_eq_comp, V_symm ho _ _ _, X_symm ho _ _]

theorem slots_action (i j : Fin 4) :
    action ho 1 (slots i j) = columnT ho i * V ho (energy i j) * column ho j := by
  have h (a b : VWeight) : vfun (a * b) = vfun a * vfun b := rfl
  simp only [slots, columnT, column, factor]
  split <;> split <;> simp only [action, h, map_mul, extend_eq, mul_assoc]

theorem defect_action (i j : Fin 2) :
    (∑ k : Fin 3, (terms (.inl (i,j,k))).1 • action ho 1 (terms (.inl (i,j,k))).2) =
      (4 / 3 * row13Coupling i j) • (factor ho i * defect ho * factor ho j) := by
  have h (a b : VWeight) : vfun (a * b) = vfun a * vfun b := rfl
  have u : vfun 1 = 1 := rfl
  simp [Fin.sum_univ_three, terms, action, h, u, factor, defect, mul_add,
    add_mul, mul_assoc, smul_add, smul_smul, div_eq_mul_inv, sub_eq_add_neg]

def chartTest := limitOp ho 1 (comboWord terms)

theorem chart_test (x : Space ho) :
    let y := weighted ho x
    let v := chartSource ho y
    ⟪x,chartTest ho x⟫ = 4/3 * evalForm ho row13Coupling (defect ho) y +
      ⟪v,fourAct ho energy v⟫ := by
  dsimp only
  rw [chartTest, combo_eq, mul_apply_eq_comp, mul_apply_eq_comp, ← chart_symm,
    Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, defect_action]
  rw [_root_.add_apply, inner_add_right]
  apply congrArg₂ (· + ·)
  · simp only [_root_.sum_apply, inner_sum, _root_.smul_apply, real_inner_smul_right,
      mul_apply_eq_comp, evalForm, mul_sum, mul_assoc, weighted, factor, V_symm ho _ _ _]
  · simp only [terms, one_smul, slots_action, _root_.sum_apply, inner_sum, mul_apply_eq_comp,
      column_dual, column_eq, PiLp.inner_apply, fourAct]

theorem chart_upper (x : Space ho) :
    ⟪x,chartTest ho x⟫ + row13Theta * cubic ho (chart ho x) (chart ho x) ≤ 0 := by
  have h := chart_bound ho (weighted ho x) (weighted_chart ho x)
  rw [weighted_zero] at h
  rw [chart_test]
  linarith only [h]

end

end Paley.Higher.SignedLines
