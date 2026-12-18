/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row13DriftAverage

import Mathlib.Tactic

/-!
# The polynomial left after canceling the drift

The two-step walks complete a square of the average step.
The all-distinct length-three walks give the cubic contrast.
All other words of length at least three have zero coefficient.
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

def meanStep : Op ho := (1 / 4 : ℝ) • ∑ i, step ho i

theorem meanStep_symm : SymOp (meanStep ho) := by
  intro x y
  simp only [meanStep, _root_.smul_apply, _root_.sum_apply, real_inner_smul_left,
    real_inner_smul_right, sum_inner, inner_sum, step_symm ho _ x y]

def cubic (x y : Space ho) :=
  (∑ i : Color, ∑ j : Color, if i = j then 0 else
    ∑ q : Color, if i = q ∨ j = q then 0 else ⟪x,travel ho [i,j,q] y⟫) / 4

theorem meanStep_form (x y : Space ho) :
    ⟪x,meanStep ho y⟫ = (∑ i, ⟪x,step ho i y⟫) / 4 := by
  rw [meanStep, _root_.smul_apply, real_inner_smul_right, _root_.sum_apply, inner_sum]
  ring

theorem two_step (x y : Space ho) :
    ⟪meanStep ho x, meanStep ho y⟫ = ⟪x,y⟫ / 4 +
      (∑ i : Color, ∑ j : Color, if i = j then 0 else ⟪x,travel ho [i,j] y⟫) / 16 := by
  have h (i : Color) : ∑ j, ⟪step ho i x,step ho j y⟫ = ⟪x,y⟫ +
      ∑ j : Color, if i = j then 0 else ⟪x,travel ho [i,j] y⟫ := by
    have e : ⟪x,y⟫ = ∑ j : Color, if i = j then ⟪x,y⟫ else 0 := by simp
    conv_rhs => lhs; rw [e]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    split
    · subst j; rw [step_inner, add_zero]
    · rw [step_symm, travel_cons, travel_cons, travel_nil, mul_one, mul_apply_eq_comp, zero_add]
  unfold meanStep
  rw [_root_.smul_apply, _root_.smul_apply, real_inner_smul_left, real_inner_smul_right,
    _root_.sum_apply, _root_.sum_apply, sum_inner]
  simp only [inner_sum, h, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

theorem long_pair (a b : Fin 2) (x y : Space ho) (i j : Color) :
    (∑ r : Fin 7, combined a b (r.val+3) * ⟪x,travel ho (zig i j (r.val+2)) y⟫) =
      (Row13Tree.row13C a b / 16) * ⟪x,travel ho [i,j] y⟫ := by
  rw [sum_eq_single (0 : Fin 7)]
  · rw [long_coefficient]
    rfl
  · intro r _ h
    simp only [long_coefficient, h, ite_false, zero_mul]
  · simp

theorem weighted_walk (a b : Fin 2) (x y : Space ho) :
    walkCost ho support x y (combined a b) =
      Row13Tree.row13A a b * ⟪x,y⟫ + Row13Tree.row13B a b * ⟪x,meanStep ho y⟫ +
      Row13Tree.row13C a b * ⟪meanStep ho x,meanStep ho y⟫ -
      if a = 0 ∧ b = 0 then row13Theta * cubic ho x y else 0 := by
  rw [walk_break, base_coefficient, edge_coefficient, meanStep_form, two_step]
  simp_rw [long_pair, cubic_coefficient]
  let t := if a = 0 ∧ b = 0 then -row13Theta / 4 else 0
  let D := Row13Tree.row13C a b / 16
  have h (i j : Color) :
      (if i = j then 0 else D * ⟪x,travel ho [i,j] y⟫ +
        ∑ q : Color, if i = q ∨ j = q then 0 else t * ⟪x,travel ho [i,j,q] y⟫) =
        D * (if i = j then 0 else ⟪x,travel ho [i,j] y⟫) +
          t * (if i = j then 0 else
            ∑ q : Color, if i = q ∨ j = q then 0 else ⟪x,travel ho [i,j,q] y⟫) := by
    by_cases e : i = j <;> simp only [e, ite_true, ite_false, mul_zero, add_zero, mul_sum,
      mul_ite]
  unfold D t at h
  simp_rw [h, sum_add_distrib, ← mul_sum]
  unfold cubic
  split <;> ring

def polynomialForm (x : Inputs ho) :=
  quad Row13Tree.row13A x + evalForm ho Row13Tree.row13B (meanStep ho) x +
    quad Row13Tree.row13C (fun i => meanStep ho (x i)) -
      row13Theta * cubic ho (x 0) (x 0)

theorem polynomial_identity (x : Inputs ho) :
    24 * fullForm ho x + ∑ σ, axisDrift ho x σ = 24 * polynomialForm ho x := by
  rw [drift_sum, ← mul_add, fullForm, ← sum_add_distrib]
  have he (a b : Fin 2) : walkCost ho support (x a) (x b) (entry a b) +
      walkCost ho support (x a) (x b) (correction a b) =
        walkCost ho support (x a) (x b) (combined a b) := by
    simp only [walkCost, combined, add_mul, mass_add]
  have e : (∑ a, ∑ b, if a = 0 ∧ b = 0 then row13Theta * cubic ho (x a) (x b) else 0) =
      row13Theta * cubic ho (x 0) (x 0) := by simp [Fin.sum_univ_two]
  simp_rw [← sum_add_distrib, he, weighted_walk]
  simp only [sum_sub_distrib, sum_add_distrib, e, polynomialForm, evalForm, quad]

theorem comparison_forms (x : Inputs ho) :
    (∑ σ, rootPrice x σ) + (∑ σ : Label, signedCost ho x (axis σ)) ≤
      24 * polynomialForm ho x :=
  (simultaneous ho x).trans_eq (polynomial_identity ho x)

end

end Paley.Higher.SignedLines
