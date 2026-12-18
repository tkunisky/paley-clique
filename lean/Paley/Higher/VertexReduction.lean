/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.VertexWeights

import Mathlib.Tactic

/-!
Absorbing the quadratic terms and the signed mean into the chart comparison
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

open Matrix Finset

/-- Split off the square of the step operator from the lower diagonal block. -/
def Match (A F C : Square 2) : Prop :=
  d.H.submatrix (finSumFinEquiv (m := 2) (n := 2)) finSumFinEquiv =
    fromBlocks (A + (1 / 3 : ℝ) • d.U)
      ((1 / 2 : ℝ) • F) ((1 / 2 : ℝ) • F) (C - (4 / 3 : ℝ) • d.U)

variable {A F C : Square 2}

theorem H_form (hH : d.Match A F C) (x : Inputs ho) :
    quad d.H (chartSource ho x) =
      quad A x + evalForm ho F (X ho) x +
        quad C (fun i => X ho (x i)) +
        (4 / 3) * (evalForm ho d.U (defect ho) x -
          evalForm ho d.U (B ho 1) x) := by
  unfold Match at hH
  let e := finSumFinEquiv (m := 2) (n := 2)
  have hl (i : Fin 2) : chartSource ho x (e (.inl i)) = x i := by fin_cases i <;> rfl
  have hr (i : Fin 2) : chartSource ho x (e (.inr i)) = X ho (x i) := by fin_cases i <;> rfl
  have hm (i j : Fin 2 ⊕ Fin 2) :
      d.H (e i) (e j) = (d.H.submatrix e e) i j := rfl
  have re (f : Fin 4 → ℝ) : ∑ i, f i = ∑ i, f (e i) := (Equiv.sum_comp e f).symm
  simp only [quad, re, hm]
  simp only [show e = finSumFinEquiv from rfl, hH,
    Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, evalForm, defect, _root_.add_apply, _root_.sub_apply,
    _root_.smul_apply, one_apply_eq_self, inner_add_right, inner_sub_right, real_inner_smul_right,
    mul_apply_eq_comp]
  simp only [← show e = finSumFinEquiv from rfl, hl, hr, X_symm ho _ _,
    ← sum_add_distrib, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem B_cost (x : Inputs ho) (hx : ∀ i, chart ho (x i) = x i) :
    (∑ a, evalForm ho d.U (lineMean ho a) x) / 6 =
      (4 / 3) * evalForm ho d.U (B ho 1) x := by
  simp only [evalForm]
  rw [sum_triple]
  simp only [← mul_sum, B_form ho _ _ (hx _) (hx _)]
  simp only [sum_div, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- The additional terms may include longer paths and pair tests. -/
theorem reduce (hH : d.Match A F C) (x : Space ho) (z : ℝ)
    (h : let y := d.weighted ho x
         quad d.R (fun i => starts ho (source ho y i)) +
           (∑ a, evalForm ho d.U (lineMean ho a) y) / 6 + z ≤
         quad A y + evalForm ho F (meanStep ho) y +
           quad C (fun i => meanStep ho (y i))) :
    ⟪x,d.chartTest ho x⟫ + z ≤ 0 := by
  let y := d.weighted ho x
  have hy : ∀ i, chart ho (y i) = y i := d.weighted_chart ho x
  dsimp only at h
  rw [d.B_cost ho y hy, ← chartSource_eq ho y hy] at h
  have he : (fun i => meanStep ho (y i)) = fun i => X ho (y i) :=
    funext fun i => on_chart ho _ (hy i)
  have hf : evalForm ho F (meanStep ho) y = evalForm ho F (X ho) y := by
    simp only [evalForm, on_chart ho _ (hy _)]
  rw [he, hf] at h
  rw [d.chart_test, d.energy_action, d.H_form ho hH]
  linarith only [h, d.outer ho (chartSource ho y)]

end

end Paley.Higher.VertexTest
