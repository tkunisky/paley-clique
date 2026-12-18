/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.PairWaveRecursion

import Mathlib.Tactic

/-!
# Multiplying a Chebyshev series by twice the shifted coordinate

At degree zero both neighbors are degree one. Keeping these as separate
summands accounts for the doubled first coefficient.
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

variable {R : Type} [CommRing R] {m : ℕ}

def delta (j k : ℕ) (v : R) : R := if k = j then v else 0

def cut (m : ℕ) (f : ℕ → R) (k : ℕ) : R := if k < m then f k else 0

def previous (j : ℕ) := if j = 0 then 1 else j - 1

def timesShift (m : ℕ) (c : R) (v : ℕ → R) (k : ℕ) : R :=
  ∑ j : Fin m, (delta (j.val + 1) k (v j) + delta (previous j) k (v j) + delta j k (2 * c * v j))

theorem delta_sum (K : ℕ → ℝ) (j : ℕ) (v : ℝ) (h : j < m) :
    ∑ k : Fin m, delta j k v * K k = v * K j := by
  rw [sum_eq_single_of_mem (⟨j,h⟩ : Fin m) (mem_univ _)]
  · simp [delta]
  · intro k _ hk
    rw [delta, ite_eq_right (fun e => hk (Fin.ext e)), zero_mul]

theorem cut_sum (K v : ℕ → ℝ) :
    ∑ k : Fin (m + 2), cut m v k * K k = ∑ k : Fin m, v k * K k := by
  rw [Fin.sum_univ_eq_sum_range (f := fun k => cut m v k * K k),
    Fin.sum_univ_eq_sum_range (f := fun k => v k * K k)]
  rw [sum_range_succ, sum_range_succ]
  simp only [cut, Nat.lt_irrefl, Nat.not_succ_lt_self, ↓reduceIte, zero_mul, add_zero]
  exact sum_congr rfl fun i hi => by rw [ite_eq_left (mem_range.mp hi)]

theorem shift_sum (K v : ℕ → ℝ) (c : ℝ) :
    ∑ k : Fin (m + 2), timesShift m c v k * K k =
      ∑ k : Fin m, v k * (K (k + 1) + K (previous k) + 2 * c * K k) := by
  simp only [timesShift, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [add_mul, sum_add_distrib]
  rw [delta_sum K _ _ (by omega), delta_sum K _ _ (by unfold previous; split <;> omega),
    delta_sum K _ _ (by omega)]
  ring

theorem mode_next (a : Axis) (k : ℕ) :
    mode ho a (k + 1) + mode ho a (previous k) =
      (2 : ℝ) • (lineAdj ho a * mode ho a k) := by
  cases k with
  | zero =>
    rw [show previous 0 = 1 from rfl, mode_one, mode_zero, mul_one, two_smul]
  | succ k =>
    rw [show previous (k + 1) = k by simp [previous], mode_rec, sub_add_cancel]

def scalar (a : Axis) (L : Op ho) (x y : Space ho) (k : ℕ) :=
  ⟪x,(L * mode ho a k) y⟫

theorem scalar_sum (a : Axis) (L : Op ho) (x y : Space ho) (v : ℕ → ℝ) :
    ∑ k : Fin m, v k * scalar ho a L x y k =
      ⟪x, L ((combo v m).lineOp ho a y)⟫ := by
  rw [combo_op]
  simp only [scalar, mul_apply_eq_comp, _root_.sum_apply, _root_.smul_apply, map_sum,
    map_smul, inner_sum, real_inner_smul_right]

theorem scalar_shift (a : Axis) {L : Op ho} (h : Commute L (lineAdj ho a))
    (x y : Space ho) (v : ℕ → ℝ) (c : ℝ) :
    ∑ k : Fin (m + 2), timesShift m c v k * scalar ho a L x y k =
      2 * (⟪lineAdj ho a x, L ((combo v m).lineOp ho a y)⟫ +
        c * ⟪x, L ((combo v m).lineOp ho a y)⟫) := by
  rw [shift_sum, ← scalar_sum, ← scalar_sum, Finset.mul_sum, ← sum_add_distrib, Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  unfold scalar
  rw [← inner_add_right, ← _root_.add_apply, ← mul_add, mode_next, mul_smul_comm,
    ← mul_assoc, h.eq, mul_assoc, _root_.smul_apply, real_inner_smul_right,
    mul_apply_eq_comp (lineAdj ho a), ← lineAdj_symm ho a]
  ring

end

end Paley.Higher.PairCert
