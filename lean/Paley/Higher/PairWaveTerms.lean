/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.PairMetricModel

import Mathlib.Tactic

/-!
# Combining the constant and signed parts of a multiplier

The optional scalar in the signed block contributes a linear response only.
It is kept out of the two auxiliary vectors.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.PairCert

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree Paley.Tree.Cholesky SignedLines Finset
open scoped RealInnerProductSpace

noncomputable section

variable (ho : Rows6To23.OpenWordCancellationStmt)

def affine (m : ℕ) (f l : ℕ → ℝ) :=
  (combo f m).add (PairExpr.signed.mul (combo l m))

theorem affine_apply (m : ℕ) (a : Axis) (f l : ℕ → ℝ) (x : Space ho) :
    (affine m f l).lineOp ho a x =
      sideValue ho m a 1 f x + sideValue ho m a (lineMean ho a) l x := rfl

theorem extra_zero (g : ℕ → ℝ) : extra g 0 = g := by
  funext k
  simp [extra, delta]

theorem extra_apply {m : ℕ} (h : 0 < m) (a : Axis) (L : Op ho)
    (g : ℕ → ℝ) (γ : ℝ) (x : Space ho) :
    sideValue ho m a L (extra g γ) x = sideValue ho m a L g x + γ • L x := by
  have e : ∑ k : Fin m, delta 0 k γ • mode ho a k = γ • (1 : Op ho) := by
    rw [sum_eq_single_of_mem (⟨0,h⟩ : Fin m) (mem_univ _)]
    · simp [delta, mode_zero]
    · intro k _ hk
      rw [delta, ite_eq_right (show k.val ≠ 0 from fun e => hk (Fin.ext e)), zero_smul]
  simp only [sideValue, combo_op, extra, add_smul, sum_add_distrib, e, _root_.add_apply,
    _root_.smul_apply, one_apply_eq_self, map_add, map_smul]

theorem zero_apply (m : ℕ) (a : Axis) (L : Op ho) (x : Space ho) :
    sideValue ho m a L 0 x = 0 := by simp [sideValue, combo_op]

theorem weighted_split (m : ℕ) (a : Axis) (D T : ℕ → Square 3) (x : Vec ho 3) :
    weighted ho m a (fun k => D k + T k) 1 x - weighted ho m a T (offLine ho a) x =
      weighted ho m a D 1 x + weighted ho m a T (axisQ ho a) x := by
  simp only [weighted, evalForm, offLine, sub_mul, _root_.sub_apply, inner_sub_right,
    Matrix.add_apply, add_mul, mul_sub, sum_add_distrib, sum_sub_distrib]
  ring

def constant {R : Type} [CommRing R] (U : Mat R 3) (k : ℕ) : Mat R 3 :=
  if k = 0 then -U else 0

theorem weighted_one {m : ℕ} (hm : 0 < m) (a : Axis) (U : Square 3) (x : Vec ho 3) :
    weighted ho m a (constant U) (lineMean ho a) x =
      -evalForm ho U (lineMean ho a) x := by
  rw [weighted, sum_eq_single_of_mem (⟨0,hm⟩ : Fin m) (mem_univ _)]
  · simp [constant, mode_zero, evalForm, neg_mul, sum_neg_distrib]
  · intro k _ hk
    rw [constant, ite_eq_right (show k.val ≠ 0 from fun e => hk (Fin.ext e))]
    simp [evalForm]

def leftTerms (c : ℝ) (a : Axis) (x : Vec ho 3) (u v : Space ho) :=
  2 * (⟪lineAdj ho a (x 0), v⟫ + c * ⟪x 0, v⟫) - 2 * ⟪x 1, u⟫ - 4 * ⟪x 2, v⟫

theorem terms_eq {m : ℕ} (hm : 0 < m) (c γ : ℝ) (a : Axis) (x : Vec ho 3)
    (f g l r : ℕ → ℝ) :
    leftTerms ho c a x (sideValue ho m a 1 f (x 0)) (sideValue ho m a 1 (extra g 0) (x 0)) +
    leftTerms ho c a x (sideValue ho m a (lineMean ho a) l (x 0))
      (sideValue ho m a (lineMean ho a) (extra r γ) (x 0)) =
      -(2 * ⟪x 1, (affine m f l).lineOp ho a (x 0)⟫ +
      2 * response ho c a (affine m g r) x + 2 * γ * response ho c a .signed x) := by
  rw [extra_zero, extra_apply ho hm, response_eq, response_eq, affine_apply, affine_apply]
  have h : PairExpr.signed.lineOp ho a = lineMean ho a := rfl
  simp only [leftTerms, h, inner_add_right, real_inner_smul_right]
  ring

theorem neg_series {d : ℕ} (a : Axis) (A : ℕ → Square 5) (L : Op ho) (x : Vec ho 5) :
    lineSeries (d := d) ho a (fun k => -A k) L x =
      -lineSeries (d := d) ho a (fun k => A k) L x := by
  simp only [lineSeries, series, evalForm, Matrix.neg_apply, neg_mul, sum_neg_distrib]

end

end Paley.Higher.PairCert
