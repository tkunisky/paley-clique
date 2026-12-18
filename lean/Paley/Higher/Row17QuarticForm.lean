/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row17Drift
public import Paley.Higher.Row15QuarticForm

import Mathlib.Tactic

/-!
Collecting the three-color quartics and the alternating cubic
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ExchangeTree

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree Paley.Tree.Cholesky SignedLines
open Row13Tree (embed)
open scoped RealInnerProductSpace

noncomputable section

variable (ho : Rows6To23.OpenWordCancellationStmt)

open PairCert.Row17 Finset

export ResidualTree (alternatingThree nearFour endFour)

def principal (x y : Space ho) :=
  θ17 * cubic ho x y + j17 * nearFour ho x y + l17 * endFour ho x y

def contrast (x y : Space ho) :=
  principal ho x x - (c17*j17+q17+σ₀) * alternatingThree ho x x -
    σ₁ * (alternatingThree ho x y + alternatingThree ho y x)

private theorem filter_add (p : Prop) [Decidable p] (a b : ℝ) :
    (if p then 0 else a + b) = (if p then 0 else a) + (if p then 0 else b) := by
  split <;> simp

private theorem filter_mul (p : Prop) [Decidable p] (a b : ℝ) :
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

end Paley.Higher.ExchangeTree
