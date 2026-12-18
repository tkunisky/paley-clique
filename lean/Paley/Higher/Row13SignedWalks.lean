/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.SignedLineWaves

import Mathlib.Tactic

/-!
# The signed matrix inequality along each two-color line

Use the Chebyshev coefficients from the integer certificate itself.
The two alternating walks give the two orientations of each term.
The degree-zero term contributes the signed coupling exactly once.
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

def drift (k : Fin 9) := (row13D k).map (Rat.cast : ℚ → ℝ)
def toll (k : Fin 9) := scaled 2 (row13TCoeff k) row13Den

theorem drift_symm (k : Fin 9) : (drift k).IsSymm := by
  have h := (row13_input_symmetry.2.2.2.2.2.2.2 k).1
  exact Matrix.IsSymm.ext fun i j => congrArg (Rat.cast : ℚ → ℝ) (h.apply i j)

theorem toll_symm (k : Fin 9) : (toll k).IsSymm :=
  (row13_input_symmetry.2.2.2.2.2.2.2 k).2

theorem coupling_symm : row13Coupling.IsSymm :=
  Matrix.IsSymm.ext fun i j =>
    congrArg (Rat.cast : ℚ → ℝ) (row13_input_symmetry.2.2.2.1.apply i j)

def frequency (a : Axis) (k : Fin 9) : LinearMap.BilinForm ℝ (Inputs ho) :=
  cross (drift k) 1 + cross (toll k) (axisQ ho a) -
    if k = 0 then cross row13Coupling (lineMean ho a) else 0

theorem frequency_eq (a : Axis) (k : Fin 9) (x y : Inputs ho) :
    frequency ho a k x y =
      cross (drift k) (1 : Op ho) x y + cross (toll k) (axisQ ho a) x y -
      (if k = 0 then cross row13Coupling (lineMean ho a) x y else 0) := by
  by_cases h : k = 0 <;> simp [frequency, h]

theorem frequency_symm (a : Axis) (k : Fin 9) (x y : Inputs ho) :
    frequency ho a k x y = frequency ho a k y x := by
  have h : SymOp (1 : Op ho) := fun _ _ => rfl
  rw [frequency_eq, frequency_eq ho a k y, cross_symm (drift_symm k) h x y,
    cross_symm (toll_symm k) (axisQ_proj ho a).symm x y,
    cross_symm coupling_symm (lineMean_symm ho a) x y]

theorem frequency_advance {a : Axis} {i : Color} (h : Along a i) (k : Fin 9)
    (x y : Inputs ho) :
    frequency ho a k (advance i x) (advance i y) = frequency ho a k x y := by
  rw [frequency_eq, frequency_eq ho a k x, cross_advance _ (Commute.one_left (step ho i)),
    cross_advance _ (axisQ_commutes ho h), cross_advance _ (lineMean_commutes ho h)]

theorem eval_cheb (M : Fin 9 → Square 2) (T : Op ho) (θ : ℝ) (x : Inputs ho) :
    ∑ k : Fin 9, phase k θ * cross (M k) T x x =
      evalForm ho (chebEval 8 M (Real.cos θ)) T x := by
  rw [evalForm, chebEval]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, phase_cheb, sum_mul,
    cross_apply, mul_sum, mul_assoc]
  rw [sum_triple]

theorem frequency_positive (a : Axis) (θ : ℝ) (x : Inputs ho) :
    0 ≤ ∑ k : Fin 9, phase k θ * frequency ho a k x x := by
  simp only [frequency_eq, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, mul_ite, mul_zero,
    sum_ite_eq', mem_univ, ite_true]
  rw [eval_cheb, eval_cheb]
  have e : phase 0 θ = 1 := by simp [phase]
  rw [show (↑(0 : Fin 9) : ℕ) = 0 from rfl, e, one_mul]
  exact sub_nonneg.mpr (pointwise_line ho a _ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩ x)

def axisSeries (i j : Color) (A : Fin 9 → Square 2) (L : Op ho) (x : Inputs ho) :=
  (∑ k : Fin 9, (cross (A k) L x (move (zig i j k) x) +
    cross (A k) L x (move (zig j i k) x))) / 2

theorem signed_alternating {a : Axis} {i j : Color} (hi : Along a i) (hj : Along a j)
    (x : Inputs ho) :
    evalForm ho row13Coupling (lineMean ho a) x ≤
      axisSeries ho i j drift 1 x + axisSeries ho i j toll (axisQ ho a) x := by
  have h := alternating_test (frequency ho a) (frequency_symm ho a) (frequency_positive ho a)
    i j (frequency_advance ho hi) (frequency_advance ho hj) x
  have e (i j : Color) : zig i j (0 : Fin 9) = [] := rfl
  simp only [frequency_eq, sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ,
    ite_true, e, move_nil] at h
  change cross row13Coupling (lineMean ho a) x x ≤ _
  simp only [axisSeries, sum_add_distrib]
  linarith only [h]

end

end Paley.Higher.SignedLines
