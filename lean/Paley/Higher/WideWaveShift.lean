/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.WidePencilEntries

import Mathlib.Tactic

/-!
# Multiplication of the Chebyshev coefficients by the line variable

The two-step shift requires two extra slots. At frequency zero, the two
neighbors both give frequency one.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.WideCert

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree Paley.Tree.Cholesky SignedLines Finset
open scoped RealInnerProductSpace

noncomputable section

variable (ho : Rows6To23.OpenWordCancellationStmt)

open PairCert (Vec Mat mode mode_zero mode_one scalar sideValue affine
  offLine combo_op cut delta timesShift)

variable {R : Type} [Field R]

def shift (m : ℕ) (v : ℕ → R) (k : ℕ) : R := timesShift m 0 v k / 2

def twice (m : ℕ) (v : ℕ → R) := shift (m + 1) (shift m v)

variable {m n : ℕ} {a : Axis} {L : Op ho}

theorem shift_sum (hm : m < n) (hn : 2 ≤ n) (K v : ℕ → ℝ) :
    ∑ k : Fin n, shift m v k * K k =
      (∑ k : Fin m, v k * (K (k + 1) + K (PairCert.previous k))) / 2 := by
  simp only [shift, div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  simp only [timesShift, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [add_mul, sum_add_distrib]
  rw [PairCert.delta_sum K _ _ (by omega),
    PairCert.delta_sum K _ _ (by unfold PairCert.previous; split <;> omega),
    PairCert.delta_sum K _ _ (by omega)]
  ring

theorem adj_shift (hm : m < n) (hn : 2 ≤ n) (h : Commute L (lineAdj ho a))
    (x y : Space ho) (v : ℕ → ℝ) :
    ∑ k : Fin n, shift m v k * scalar ho a L x y k =
      ∑ k : Fin m, v k * scalar ho a L (lineAdj ho a x) y k := by
  rw [shift_sum hm hn, Finset.sum_div]
  refine sum_congr rfl fun k _ => ?_
  unfold scalar
  rw [← inner_add_right, ← _root_.add_apply, ← mul_add, PairCert.mode_next, mul_smul_comm,
    ← mul_assoc, h.eq, mul_assoc, _root_.smul_apply, real_inner_smul_right,
    mul_apply_eq_comp (lineAdj ho a), ← lineAdj_symm ho a]
  ring

theorem once_eval (h : Commute L (lineAdj ho a)) (x y : Space ho) (v : ℕ → ℝ) :
    ∑ k : Fin (m+2), shift m v k * scalar ho a L x y k =
      ⟪lineAdj ho a x, sideValue ho m a L v y⟫ := by
  rw [adj_shift ho (by omega) (by omega) h, PairCert.scalar_sum]
  rfl

theorem twice_eval (hm : 0 < m) (h : Commute L (lineAdj ho a))
    (x y : Space ho) (v : ℕ → ℝ) :
    ∑ k : Fin (m+2), twice m v k * scalar ho a L x y k =
      ⟪lineAdj ho a (lineAdj ho a x), sideValue ho m a L v y⟫ := by
  rw [twice, adj_shift ho (by omega) (by omega) h, adj_shift ho (by omega) (by omega) h,
    PairCert.scalar_sum]
  rfl

theorem cut_eval (a : Axis) (L : Op ho) (x y : Space ho) (v : ℕ → ℝ) :
    ∑ k : Fin (m+2), cut m v k * scalar ho a L x y k = ⟪x, sideValue ho m a L v y⟫ := by
  rw [PairCert.cut_sum, PairCert.scalar_sum]
  rfl

theorem delta_zero (a : Axis) (L : Op ho) (x y : Space ho) (c : ℝ) :
    ∑ k : Fin (m+2), delta 0 k c * scalar ho a L x y k = c * ⟪x, L y⟫ := by
  rw [PairCert.delta_sum _ _ _ (by omega), scalar, mode_zero, mul_one]

theorem delta_one (h : Commute L (lineAdj ho a)) (x y : Space ho) (c : ℝ) :
    ∑ k : Fin (m+2), delta 1 k c * scalar ho a L x y k = c * ⟪lineAdj ho a x, L y⟫ := by
  rw [PairCert.delta_sum _ _ _ (by omega), scalar, mode_one, h.eq, mul_apply_eq_comp,
    ← lineAdj_symm ho a]

end

end Paley.Higher.WideCert
