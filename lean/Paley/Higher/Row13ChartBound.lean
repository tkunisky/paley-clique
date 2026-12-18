/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row13Vertex

import Mathlib.Tactic

/-!
The operator bound used on a clique

The constant block absorbs the centered square of X.
Only the difference of the two pair kernels will need to vanish on the clique.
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

open Cholesky Row13Tree Finset

def energy := price - constantFour row13H

def defect : Op ho := B ho 1 - X ho * X ho + (1/4 : ℝ) • 1

theorem energy_eval (z : Box) :
    atBox energy z = twoCopiesG row13R (q13 z)⁻¹ - row13H := by
  change atBox price z - row13H = _
  rw [price_eq]

theorem energy_action (v : Column 4 (Space ho)) :
    ⟪v, fourAct ho energy v⟫ = ⟪v, fourAct ho price v⟫ - quad row13H v := by
  have hs (M N : FourV) : fourAct ho (M - N) v = fourAct ho M v - fourAct ho N v := by
    ext i
    simp [fourAct, Finset.sum_sub_distrib]
  rw [energy, hs, constantFour_act, inner_sub_right, quad_inner]

def chartSource (x : Inputs ho) : Column 4 (Space ho) :=
  WithLp.toLp 2 (bundle x (fun i => X ho (x i)))

theorem chartSource_eq (x : Inputs ho) (hx : ∀ i, chart ho (x i) = x i) :
    (chartSource ho x : Fin 4 → Space ho) = source ho x := by
  simp only [chartSource, WithLp.ofLp_toLp, source, on_chart ho _ (hx _)]

theorem H_form (x : Inputs ho) :
    quad row13H (chartSource ho x) =
      quad Row13Tree.row13A x + evalForm ho Row13Tree.row13B (X ho) x +
        quad Row13Tree.row13C (fun i => X ho (x i)) +
        (4 / 3) * (evalForm ho row13Coupling (defect ho) x -
          evalForm ho row13Coupling (B ho 1) x) := by
  let e := finSumFinEquiv (m := 2) (n := 2)
  have hl (i : Fin 2) : chartSource ho x (e (.inl i)) = x i := by fin_cases i <;> rfl
  have hr (i : Fin 2) : chartSource ho x (e (.inr i)) = X ho (x i) := by fin_cases i <;> rfl
  have hm (i j : Fin 2 ⊕ Fin 2) :
      row13H (e i) (e j) = (row13H.submatrix e e) i j := rfl
  have re (f : Fin 4 → ℝ) : ∑ i, f i = ∑ i, f (e i) := (Equiv.sum_comp e f).symm
  simp only [quad, re, hm]
  simp only [show e = finSumFinEquiv from rfl, row13_H_eq,
    Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, evalForm, defect, _root_.add_apply, _root_.sub_apply,
    _root_.smul_apply, one_apply_eq_self, inner_add_right, inner_sub_right, real_inner_smul_right,
    mul_apply_eq_comp]
  simp only [← show e = finSumFinEquiv from rfl, hl, hr, X_symm ho _ _,
    ← sum_add_distrib, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem chart_bound (x : Inputs ho) (hx : ∀ i, chart ho (x i) = x i) :
    ⟪chartSource ho x, fourAct ho energy (chartSource ho x)⟫ +
      (4 / 3) * evalForm ho row13Coupling (defect ho) x +
      row13Theta * cubic ho (x 0) (x 0) ≤ 0 := by
  have h := root_bound ho x
  rw [B_cost ho x hx, polynomialForm, ← chartSource_eq ho x hx] at h
  have he : (fun i => meanStep ho (x i)) = fun i => X ho (x i) :=
    funext fun i => on_chart ho _ (hx i)
  have hf : evalForm ho Row13Tree.row13B (meanStep ho) x =
      evalForm ho Row13Tree.row13B (X ho) x := by
    simp only [evalForm, on_chart ho _ (hx _)]
  rw [he, hf] at h
  rw [energy_action, H_form]
  linarith only [h, outer13 ho (chartSource ho x)]

end

end Paley.Higher.SignedLines
