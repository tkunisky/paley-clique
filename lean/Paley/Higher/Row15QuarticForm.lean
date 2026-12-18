/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row15Drift

import Mathlib.Tactic

/-!
Collecting the three-color quartics and the alternating cubic
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ResidualTree

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree Paley.Tree.Cholesky SignedLines
open Row13Tree (embed)
open scoped RealInnerProductSpace

noncomputable section

variable (ho : Rows6To23.OpenWordCancellationStmt)

open PairCert.Row15 Finset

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

def contrast (x y : Space ho) :=
  θ15 * cubic ho x y + j15 * nearFour ho x y + l15 * endFour ho x y -
    (c15*j15+q15) * alternatingThree ho x y

private theorem filter_add (p : Prop) [Decidable p] (a b : ℝ) :
    (if p then 0 else a + b) = (if p then 0 else a) + (if p then 0 else b) := by
  split <;> simp

private theorem filter_mul (p : Prop) [Decidable p] (a b : ℝ) :
    (if p then 0 else a * b) = a * (if p then 0 else b) := by
  split <;> simp

theorem weighted_walk (a b : Fin 3) (x y : Space ho) :
    walkCost ho moves x y (combined a b) =
      A a b * ⟪x,y⟫ + B a b * ⟪x,meanStep ho y⟫ +
      C a b * ⟪meanStep ho x,meanStep ho y⟫ -
      if a = 0 ∧ b = 0 then contrast ho x y else 0 := by
  rw [walk_break, base_coefficient, edge_coefficient, meanStep_form, two_step]
  simp_rw [long_pair, cubic_coefficient, quartic_J_coefficient, quartic_L_coefficient]
  simp only [sum_add_distrib, filter_add, filter_mul, ← mul_sum]
  unfold contrast cubic nearFour endFour alternatingThree
  split <;> ring

def polynomialForm (x : TripleVec ho) :=
  quad A x + evalForm ho B (meanStep ho) x +
    quad C (fun i => meanStep ho (x i)) -
      contrast ho (x 0) (x 0)

theorem polynomial_identity (x : TripleVec ho) :
    24 * fullForm ho x + ∑ σ, axisDrift ho x σ = 24 * polynomialForm ho x := by
  rw [drift_sum, ← mul_add, fullForm, ← sum_add_distrib]
  have he (a b : Fin 3) : walkCost ho moves (x a) (x b) (entry a b) +
      walkCost ho moves (x a) (x b) (correction a b) =
        walkCost ho moves (x a) (x b) (combined a b) := by
    simp only [walkCost, combined, add_mul, mass_add]
  have e : (∑ a, ∑ b, if a = 0 ∧ b = 0 then contrast ho (x a) (x b) else 0) =
      contrast ho (x 0) (x 0) := by simp [Fin.sum_univ_three]
  simp_rw [← sum_add_distrib, he, weighted_walk]
  simp only [sum_sub_distrib, sum_add_distrib, e, polynomialForm, evalForm, quad]

end

end Paley.Higher.ResidualTree
