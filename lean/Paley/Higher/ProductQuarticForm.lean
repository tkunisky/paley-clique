/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ProductDrift

import Mathlib.Tactic

/-!
Recovery of the quartic tests and the alternating cubic correction.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ProductTree

open Paley.FreeProb Paley.Tree Paley.Tree.Cholesky
open scoped RealInnerProductSpace
open SignedLines (Color Axis Marks maskLetters rot frame edge edges edge_nf edges_nf frame_gap
  frames_separate frame_cover pull Along axis_stabilizer edge_stabilizer frame_mask Tracks Position
  Outward first second pairAxis along_iff along_pair first_ne axis_ext Label relabel relabel_along
  relabel_pair relabel_mul onLines axis axis_along axis_mul axis_surjective labels_card
  label_sum scalar_sum sum_branch sum_axis site sum_positions)
open SignedLines (mass mass_nil mass_cons mass_append mass_map mass_flat mass_filter mass_congr
  mass_perm mass_fin mass_range mass_add mass_scale mass_sum mass_comm Walk Cut cuts forward
  incoming keep Item Entry shade paint IdentityUnderLabels localList local_permute zig zig_map
  fromPair sum_triple)
open SignedLines (alternate_fix zig_on_line zig_back)
open ResidualTree (moves moves_invariant moves_reduced cell axisWord axisCut diagList axisList
  distanceCode lineCharges root_paths branch_paths axis_paths charge_paths charge)
open SignedLines (copies visible visible_two visible_three visible_four)
open FourAxis Finset
open Row13Tree (embed)
open SignedLines (quad colors flip01 flip_fix squareList)

noncomputable section

variable (ho : Rate)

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

def alternatingThree (x y : Space ho) :=
  (∑ i : Color, ∑ j : Color, if i = j then 0 else ⟪x,travel ho [i,j,i] y⟫) / 12

def nearFour (x y : Space ho) :=
  ((∑ i : Color, ∑ j : Color, if i = j then 0 else
      ∑ q : Color, if i = q ∨ j = q then 0 else ⟪x,travel ho [i,j,i,q] y⟫) +
    (∑ i : Color, ∑ j : Color, if i = j then 0 else
      ∑ q : Color, if i = q ∨ j = q then 0 else ⟪x,travel ho [i,j,q,j] y⟫)) / 48

def endFour (x y : Space ho) :=
  (∑ i : Color, ∑ j : Color, if i = j then 0 else
    ∑ q : Color, if i = q ∨ j = q then 0 else ⟪x,travel ho [i,j,q,i] y⟫) / 24

def principal (x y : Space ho) :=
  θP * cubic ho x y + jP * nearFour ho x y + lP * endFour ho x y

def contrast (x y : Space ho) :=
  principal ho x x - (cP*jP+qP+σ₀+cubePay) * alternatingThree ho x x -
    (σ₁ + cubeMix) * (alternatingThree ho x y + alternatingThree ho y x) -
    cubeDiag * alternatingThree ho y y

theorem filter_add (p : Prop) [Decidable p] (a b : ℝ) :
    (if p then 0 else a + b) = (if p then 0 else a) + (if p then 0 else b) := by
  split <;> simp

theorem filter_mul (p : Prop) [Decidable p] (a b : ℝ) :
    (if p then 0 else a * b) = a * (if p then 0 else b) := by
  split <;> simp

theorem weighted_walk (a b : Fin 4) (x y : Space ho) :
    walkCost ho moves x y (combined a b) =
      A a b * ⟪x,y⟫ + B a b * ⟪x,meanStep ho y⟫ +
      C a b * ⟪meanStep ho x,meanStep ho y⟫ -
      ((if a = 0 ∧ b = 0 then principal ho x y else 0) -
        fee a b * alternatingThree ho x y) := by
  rw [walk_break, base_coefficient, edge_coefficient, meanStep_form, two_step]
  simp_rw [long_pair, cubic_coefficient, quartic_J_coefficient, quartic_L_coefficient]
  simp only [sum_add_distrib, filter_add, filter_mul, ← mul_sum]
  unfold principal cubic nearFour endFour alternatingThree
  split <;> ring

def polynomialForm (x : FourVec ho) :=
  quad A x + evalForm ho B (meanStep ho) x +
    quad C (fun i => meanStep ho (x i)) -
      contrast ho (x 0) (x 1)

theorem polynomial_identity (x : FourVec ho) :
    24 * fullForm ho x + ∑ σ, axisDrift ho x σ = 24 * polynomialForm ho x := by
  rw [drift_sum, ← mul_add, fullForm, ← sum_add_distrib]
  have he (a b : Fin 4) : walkCost ho moves (x a) (x b) (entry a b) +
      walkCost ho moves (x a) (x b) (correction a b) =
        walkCost ho moves (x a) (x b) (combined a b) := by
    simp only [walkCost, combined, add_mul, mass_add]
  have e : (∑ a, ∑ b, ((if a = 0 ∧ b = 0 then principal ho (x a) (x b) else 0) -
      fee a b * alternatingThree ho (x a) (x b))) = contrast ho (x 0) (x 1) := by
    simp [Fin.sum_univ_four, fee, contrast]
    ring
  simp_rw [← sum_add_distrib, he, weighted_walk]
  rw [polynomialForm, ← e]
  simp only [sum_sub_distrib, sum_add_distrib, evalForm, quad]

end

end Paley.Higher.ProductTree
