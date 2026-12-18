/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.RadialDivisibility
import all Paley.Arithmetic.LocalMonodromyCones
import all Paley.Arithmetic.MonodromyDescent
import all Paley.Arithmetic.StabilizerStripping
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import Mathlib.Tactic

/-!
Cancellation of period-four coefficients on the two half-lines of the cubic grid.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks.Radial

open MonodromyRecord Finset

noncomputable section

open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping
open AppendixAUnified AppendixAPreparation
open AppendixAWeil AppendixAWeil.QuadraticVariation

variable {r s : MonodromyRecord}
variable {d b : ℕ} {M : ℤ} {z y : Test}

def zig (d : ℕ) : ℤ := if d % 2 = 0 then 0 else (-1 : ℤ) ^ (3 * (d / 2))

def signAt (i : Fin 3) : ℤ := if i = 0 then -1 else 1

theorem step_six (w : ℤ) (i : Fin 3) : osc (w + signAt i * 6) = -osc w := by
  by_cases hi : i = 0
  · rw [signAt, ite_eq_left hi, ← osc_add_four (w + -1 * 6),
      ← osc_add_four (w + -1 * 6 + 4), show w + -1 * 6 + 4 + 4 = w + 2 by ring, osc_add_two]
  rw [signAt, ite_eq_right hi, show w + 1 * 6 = w + 2 + 4 by ring, osc_add_four, osc_add_two]

theorem even_grid (m : ℕ) (i : Fin 3) (w : ℤ) :
    ∑ j ∈ range (2 * m), osc (w + signAt i * (6 * j)) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, zero_add]
    rw [show w + signAt i * (6 * ↑(2 * m + 1)) =
      w + signAt i * (6 * (↑(2 * m) : ℤ)) + signAt i * 6 by push_cast; ring,
      step_six, add_neg_cancel]

theorem sum_grid (d : ℕ) (i : Fin 3) (w : ℤ) :
    ∑ j ∈ range d, osc (w + signAt i * (6 * j - 3 * (d - 1 : ℤ))) = zig d * osc w := by
  have e (j : ℕ) : w + signAt i * (6 * j - 3 * ((d : ℤ) - 1)) =
      w - signAt i * (3 * (d - 1 : ℤ)) + signAt i * (6 * j) := by ring
  simp only [e]
  by_cases hd : d % 2 = 0
  · rw [zig, ite_eq_left hd, zero_mul]
    exact (show ∀ n t, n = 2 * (n / 2) →
      ∑ j ∈ range n, osc (t + signAt i * (6 * j)) = 0 by
        intro n t hn; rw [hn]; exact even_grid _ _ _) d _ (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, d = 2 * m + 1 := ⟨d / 2, by omega⟩
  rw [zig, ite_eq_right hd, show (2 * m + 1) / 2 = m by omega, sum_range_succ,
    even_grid, zero_add]
  by_cases hi : i = 0
  · convert AppendixAAdmissible.osc_sub_two_mul w (3 * m) using 2
    simp [signAt, hi]
    ring
  convert osc_add_two_mul w (3 * m) using 2
  simp [signAt, hi]
  ring

def duet (i c : Fin 3) (a t : ℤ) : Test :=
  fun x ↦ a * oscSinTest i c x + t * oscCosTest i c x

theorem duet_weight (i c l : Fin 3) (a t : ℤ) (w : ℤ) (hi : i ≠ 1)
    (hw : 0 < signAt i * w) :
    (weightBlock w).eval (duet l c a t) =
      if i = l ∧ c = 0 then a * osc (signAt i * w) + t * osc (signAt i * w + 1) else 0 := by
  let n := w.natAbs - 1
  have h : signAt i * w = n + 1 := by
    by_cases h : i = 0 <;> simp only [signAt, h, ite_true, ite_false] at hw ⊢ <;> omega
  have hw' : w.natAbs = n + 1 := by
    by_cases e : i = 0 <;> simp only [signAt, e, ite_true, ite_false] at hw <;> omega
  have he : weightBlock w = unit (.block i 0 n) := by
    rcases (show i = 0 ∨ i = 2 by omega) with rfl | rfl
    · rw [weightBlock, ite_eq_left (by change 0 < -1 * w at hw; omega : w < 0),
        hw']
      rfl
    rw [weightBlock, ite_eq_right (by change 0 < 1 * w at hw; omega : ¬ w < 0),
      hw']
    rfl
  rw [he, eval_unit, h]
  simp only [duet, oscSinTest, oscCosTest, eq_comm (a := (0 : Fin 3)), add_assoc,
    one_add_one_eq_two]
  split <;> simp

theorem duet_grid (i c l : Fin 3) (a t : ℤ) (hi : i ≠ 1)
    (n : ℕ) (hn : 3 * d ≤ n) :
    (grid d (signAt i * (n + 1))).eval (duet l c a t) =
      zig d * duet l c a t (.block i 0 n) := by
  rw [grid, Arithmetic.eval_series]
  have e (j : ℕ) (hj : j ∈ range d) :
      signAt i * (signAt i * (n + 1) + 6 * j - 3 * (d - 1 : ℤ)) =
        ↑n + 1 + signAt i * (6 * j - 3 * (d - 1 : ℤ)) ∧
      0 < signAt i * (signAt i * (n + 1) + 6 * j - 3 * (d - 1 : ℤ)) := by
    rw [mem_range] at hj
    by_cases h : i = 0 <;> simp only [signAt, h, ite_true, ite_false] <;> constructor <;> omega
  by_cases h : i = l ∧ c = 0
  · obtain ⟨rfl, rfl⟩ := h
    have e' (j : ℕ) (hj : j ∈ range d) :
        (weightBlock (signAt i * (n + 1) + 6 * j - 3 * (d - 1 : ℤ))).eval (duet i 0 a t) =
          a * osc (↑n + 1 + signAt i * (6 * j - 3 * (d - 1 : ℤ))) +
          t * osc (↑n + 2 + signAt i * (6 * j - 3 * (d - 1 : ℤ))) := by
      rw [duet_weight _ _ _ _ _ _ hi (e j hj).2, (e j hj).1, ite_eq_left ⟨rfl, rfl⟩]
      congr 3
      ring
    rw [sum_congr rfl e', sum_add_distrib, ← mul_sum, ← mul_sum, sum_grid, sum_grid]
    simp [duet, oscSinTest, oscCosTest]
    ring
  have h' : ¬(i = l ∧ 0 = c) := fun e ↦ h ⟨e.1, e.2.symm⟩
  rw [sum_eq_zero (fun j hj ↦ (duet_weight _ _ _ _ _ _ hi (e j hj).2).trans
    (ite_eq_right h))]
  simp [duet, oscSinTest, oscCosTest, h']

end

end Paley.Arithmetic.MellinBlocks.Radial
