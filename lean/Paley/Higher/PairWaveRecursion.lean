/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.PairPencilSeries
public import Paley.Higher.PairPenalty
import Mathlib.Tactic

/-!
# Chebyshev recursion for pair adjacency

The two directions of an alternating walk give one polynomial in the
average of its two steps. The signed operator commutes with this average.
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

def mode (a : Axis) (k : ℕ) : Op ho := wave ho (first a) (second a) k

theorem mode_zero (a : Axis) : mode ho a 0 = 1 := wave_zero ho _ _

theorem mode_one (a : Axis) : mode ho a 1 = lineAdj ho a := by
  simp only [mode, wave, zig_cons, show ∀ i j, zig i j 0 = [] from fun _ _ => rfl,
    travel_cons, travel_nil, mul_one, lineAdj]

theorem mode_rec (a : Axis) (n : ℕ) :
    mode ho a (n + 2) = (2 : ℝ) • (lineAdj ho a * mode ho a (n + 1)) - mode ho a n := by
  have h (i j : Color) :
      step ho i * travel ho (zig i j (n + 1)) = travel ho (zig j i n) := by
    rw [zig_cons, travel_cons, ← mul_assoc, step_sq, one_mul]
  have e (i j : Color) :
      travel ho (zig i j (n + 2)) = step ho i * travel ho (zig j i (n + 1)) := by
    rw [zig_cons, travel_cons]
  simp only [mode, wave, lineAdj, e, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, h]
  module

theorem mode_commutes {a : Axis} {P : Op ho} (hp : Commute P (lineAdj ho a)) (n : ℕ) :
    Commute P (mode ho a n) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [mode_zero]; exact Commute.one_right _
  | one => rw [mode_one]; exact hp
  | more n ih jh =>
    rw [mode_rec]
    exact ((hp.mul_right jh).smul_right _).sub_right ih

theorem mode_symm (a : Axis) (n : ℕ) : SymOp (mode ho a n) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [mode_zero]; exact fun _ _ => rfl
  | one => rw [mode_one]; exact lineAdj_symm ho a
  | more n ih jh =>
    intro x y
    rw [mode_rec]
    simp only [_root_.sub_apply, _root_.smul_apply, mul_apply_eq_comp,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [ih x y, lineAdj_symm ho a, jh, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
      (mode_commutes ho (Commute.refl _) _).eq]

theorem mode_pair {a : Axis} {P : Op ho} (hp : Commute P (lineAdj ho a))
    (hs : SymOp P) (n : ℕ) (x y : Space ho) :
    ⟪x,(P * mode ho a n) y⟫ = ⟪y,(P * mode ho a n) x⟫ := by
  rw [mul_apply_eq_comp, ← hs, real_inner_comm, mode_symm ho a n,
    ← mul_apply_eq_comp, (mode_commutes ho hp n).eq]

def harmonic : ℕ → PairExpr
  | 0 => .one
  | 1 => .adj
  | n + 2 => .add (.scale 2 (.mul .adj (harmonic (n + 1)))) (.scale (-1) (harmonic n))

theorem harmonic_op (a : Axis) (n : ℕ) : (harmonic n).lineOp ho a = mode ho a n := by
  induction n using Nat.twoStepInduction with
  | zero => exact (mode_zero ho a).symm
  | one => exact (mode_one ho a).symm
  | more n ih jh =>
    change (2 : ℝ) • (lineAdj ho a * (harmonic (n + 1)).lineOp ho a) +
      (-1 : ℝ) • (harmonic n).lineOp ho a = _
    rw [ih, jh, mode_rec, neg_one_smul, sub_eq_add_neg]

def combo (v : ℕ → ℝ) : ℕ → PairExpr
  | 0 => .scale 0 .one
  | n + 1 => .add (combo v n) (.scale (v n) (harmonic n))

theorem combo_op (a : Axis) (v : ℕ → ℝ) (n : ℕ) :
    (combo v n).lineOp ho a = ∑ k : Fin n, v k • mode ho a k := by
  rw [Fin.sum_univ_eq_sum_range (f := fun k => v k • mode ho a k)]
  induction n with
  | zero =>
    change (0 : ℝ) • (1 : Op ho) = _
    simp
  | succ n ih =>
    change (combo v n).lineOp ho a + v n • (harmonic n).lineOp ho a = _
    rw [ih, harmonic_op, sum_range_succ]

end

end Paley.Higher.PairCert
