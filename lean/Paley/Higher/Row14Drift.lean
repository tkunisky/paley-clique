/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row14LineComparison

import Mathlib.Tactic

/-!
# Summing the drift over all color orders

The two orientations have the same average. The Chebyshev adjustments cancel
every alternating walk of length above two.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.AnchorTree

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree Paley.Tree.Cholesky SignedLines
open Row13Tree (embed)
open scoped RealInnerProductSpace

noncomputable section

variable (ho : Rows6To23.OpenWordCancellationStmt)

open PairCert.Row14 Finset

theorem correction_length (a b : Fin 3) (r : Fin 3) :
    correction a b (r.val + 3) = drift r.succ.succ a b / 12 := by
  simp only [correction, show ¬r.val + 3 = 1 from by omega, show ¬r.val + 3 = 2 from by omega,
    show ¬r.val + 3 = 6 from by omega, ite_false]
  rfl

def angle (a b : Fin 3) (x y : Space ho) (k : Fin 5) (i j : Color) :=
  drift k a b * ⟪x,travel ho (zig i j k) y⟫

theorem drift_angle (a b : Fin 3) (x y : Space ho) (k : Fin 5) :
    (∑ σ : Label, drift k a b * dualEntry ho (σ 0) (σ 1) 1 x y k) =
      ∑ σ : Label, angle ho a b x y k (σ 0) (σ 1) := by
  simp only [dualEntry, one_apply_eq_self, ← mul_div_assoc, mul_add, ← sum_div, sum_add_distrib]
  have he := sum_reverse (angle ho a b x y k)
  unfold angle at he ⊢
  rw [he]; ring

theorem walk_break (g : ℕ → ℝ) (x y : Space ho) :
    walkCost ho moves x y g =
      g 1 * ⟪x,y⟫ + ∑ i, (g 2 * ⟪x,step ho i y⟫ +
        ∑ j, if i = j then 0 else
          (∑ r : Fin 3, g (r.val + 3) * ⟪x,travel ho (zig i j (r.val + 2)) y⟫) +
          ∑ q : Color, if i = q ∨ j = q then 0 else
            g 6 * ⟪x,travel ho [i,j,q] y⟫) := by
  simp only [walkCost, moves, mass_cons, mass_flat, mass_fin, travel_nil, one_apply_eq_self]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [travel_cons, travel_nil, mul_one]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [shortPair]
  split
  · rfl
  rw [mass_append, mass_map, mass_range, mass_flat, mass_fin]
  congr 1
  apply sum_congr rfl
  intro q _
  split <;> simp

theorem average_correction (a b : Fin 3) (x y : Space ho) :
    (∑ σ : Label, ∑ k : Fin 5, drift k a b * dualEntry ho (σ 0) (σ 1) 1 x y k) =
      24 * walkCost ho moves x y (correction a b) := by
  rw [sum_comm]
  simp_rw [drift_angle]
  rw [Fin.sum_univ_succ]
  conv_lhs => rhs; rw [Fin.sum_univ_succ]
  let v := angle ho a b x y
  have h0 : (∑ σ : Label, v 0 (σ 0) (σ 1)) =
      24 * (correction a b 1 * ⟪x,y⟫) := by
    have he (σ : Label) : v 0 (σ 0) (σ 1) = correction a b 1 * ⟪x,y⟫ := by
      change drift 0 a b * ⟪x, travel ho [] y⟫ = _
      rw [travel_nil, one_apply_eq_self]; rfl
    simp_rw [he, scalar_sum]
  have h1 : (∑ σ : Label, v (Fin.succ 0) (σ 0) (σ 1)) =
      24 * ∑ i, correction a b 2 * ⟪x,step ho i y⟫ := by
    have he (σ : Label) : v (Fin.succ 0) (σ 0) (σ 1) =
        drift 1 a b * ⟪x,step ho (σ 0) y⟫ := by
      change drift 1 a b * ⟪x, travel ho [σ 0] y⟫ = _
      rw [travel_cons, travel_nil, mul_one]
    simp_rw [he]
    have hh := sum_branch (fun i => drift 1 a b * ⟪x,step ho i y⟫)
    rw [show correction a b 2 = drift 1 a b / 4 from rfl, ← mul_sum]
    rw [← mul_sum, ← mul_sum] at hh
    rw [← mul_sum]
    linarith only [hh]
  have hl : (∑ r : Fin 3, ∑ σ : Label, v r.succ.succ (σ 0) (σ 1)) =
      24 * ∑ i, ∑ j, if i = j then 0 else
        ∑ r : Fin 3, correction a b (r.val + 3) * ⟪x,travel ho (zig i j (r.val + 2)) y⟫ := by
    simp_rw [sum_pair, distinctPairs]
    simp only [mul_sum]
    rw [sum_triple]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases e : i = j
    · simp [e]
    simp only [e, ite_false, mul_sum, correction_length]
    apply sum_congr rfl
    intro r _
    simp only [v, angle, Fin.val_succ]
    ring
  rw [h0, h1, hl, walk_break]
  simp only [show correction a b 6 = 0 from rfl, zero_mul, ite_self, sum_const_zero, add_zero,
    sum_add_distrib]
  ring

theorem drift_sum (x : TripleVec ho) :
    ∑ σ, axisDrift ho x σ =
      24 * ∑ a, ∑ b, walkCost ho moves (x a) (x b) (correction a b) := by
  simp only [axisDrift, series_double]
  rw [sum_triple]
  simp only [mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => average_correction ho a b _ _

theorem long_pair (a b : Fin 3) (x y : Space ho) (i j : Color) :
    (∑ r : Fin 3, combined a b (r.val+3) * ⟪x,travel ho (zig i j (r.val+2)) y⟫) =
      (C a b / 16) * ⟪x,travel ho [i,j] y⟫ := by
  rw [sum_eq_single (0 : Fin 3)]
  · rw [long_coefficient]
    rfl
  · intro r _ h
    simp only [long_coefficient, h, ite_false, zero_mul]
  · simp

theorem weighted_walk (a b : Fin 3) (x y : Space ho) :
    walkCost ho moves x y (combined a b) =
      A a b * ⟪x,y⟫ + B a b * ⟪x,meanStep ho y⟫ +
      C a b * ⟪meanStep ho x,meanStep ho y⟫ -
      if a = 0 ∧ b = 0 then (theta : ℝ) * cubic ho x y else 0 := by
  rw [walk_break, base_coefficient, edge_coefficient, meanStep_form, two_step]
  simp_rw [long_pair, cubic_coefficient]
  let t := if a = 0 ∧ b = 0 then -(theta : ℝ) / 4 else 0
  let D := C a b / 16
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

def polynomialForm (x : TripleVec ho) :=
  quad A x + evalForm ho B (meanStep ho) x +
    quad C (fun i => meanStep ho (x i)) -
      (theta : ℝ) * cubic ho (x 0) (x 0)

theorem polynomial_identity (x : TripleVec ho) :
    24 * fullForm ho x + ∑ σ, axisDrift ho x σ = 24 * polynomialForm ho x := by
  rw [drift_sum, ← mul_add, fullForm, ← sum_add_distrib]
  have he (a b : Fin 3) : walkCost ho moves (x a) (x b) (entry a b) +
      walkCost ho moves (x a) (x b) (correction a b) =
        walkCost ho moves (x a) (x b) (combined a b) := by
    simp only [walkCost, combined, add_mul, mass_add]
  have e : (∑ a, ∑ b, if a = 0 ∧ b = 0 then (theta : ℝ) * cubic ho (x a) (x b) else 0) =
      (theta : ℝ) * cubic ho (x 0) (x 0) := by simp [Fin.sum_univ_three]
  simp_rw [← sum_add_distrib, he, weighted_walk]
  simp only [sum_sub_distrib, sum_add_distrib, e, polynomialForm, evalForm, quad]

end

end Paley.Higher.AnchorTree
