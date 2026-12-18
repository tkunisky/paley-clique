/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.RadialTail
import all Paley.Arithmetic.LocalMonodromyCones
import all Paley.Arithmetic.MonodromyDescent
public import Paley.Arithmetic.MellinBlocksStatistics
import Mathlib.Tactic

/-!
The weight grid gives lower bounds for the sum of the endpoint lengths.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks.Radial

open MonodromyRecord Finset

noncomputable section

variable {r : MonodromyRecord}

theorem dim {r : MonodromyRecord} (br : Balanced r) (d : ℕ) :
    D' (op r d) = d * D' r := by
  have e (u : MonodromyRecord) (bu : Balanced u) : D' u = Mellin.euler u := by
    rw [Mellin.euler, bu, D', tt]
  rw [e r br, e _ (balanced r br d), euler_op br]

theorem grid_abs_bound (e : ℕ) (w : ℤ) :
    3 * ((e : ℤ) ^ 2 - (e % 2 : ℕ)) ≤ 2 * ∑ j ∈ range e, |w + 6 * j - 3 * ((e : ℤ) - 1)| := by
  induction e using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more e ih _ =>
    rw [sum_range_succ, sum_range_succ', Nat.add_mod_right]
    have mid (j : ℕ) :
        w + 6 * ↑(j + 1) - 3 * (↑(e + 2) - 1) = w + 6 * j - 3 * ((e : ℤ) - 1) := by
      push_cast
      ring
    simp_rw [mid]
    simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_zero]
    have h := le_abs_self (w + 6 * e - 3 * (e - 1))
    have g := neg_le_abs (w + 6 * 0 - 3 * (e + 2 - 1))
    linarith only [h, g, ih]

private theorem grid_count (e : ℕ) (w : ℤ) :
    (e : ℤ) - 1 ≤ (grid e w).eval (endpoints 0) ∧
      (grid e w).eval (endpoints 0) ≤ e := by
  let f (j : ℕ) : ℤ := w + 6 * j - 3 * ((e : ℤ) - 1)
  have aux (n : ℕ) :
      (n : ℤ) - 1 ≤ ∑ j ∈ range n, (if f j = 0 then (0 : ℤ) else 1) ∧
      (∑ j ∈ range n, (if f j = 0 then (0 : ℤ) else 1)) ≤ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      by_cases hz : f n = 0
      · have h (j : ℕ) (hj : j ∈ range n) :
            (if f j = 0 then (0 : ℤ) else 1) = 1 := by
          rw [mem_range] at hj
          unfold f at hz ⊢
          split <;> omega
        rw [sum_congr rfl h, ite_eq_left hz]
        simp
      · rw [ite_eq_right hz]
        omega
  simp only [grid, Arithmetic.eval_series, weight_count]
  exact aux e

private theorem grid_vanish (e : ℕ) (w : ℤ) (y : Test)
    (h₀ : ∀ n, y (.block 0 0 n) = 0) (h₂ : ∀ n, y (.block 2 0 n) = 0) :
    (grid e w).eval y = 0 := by
  rw [grid, Arithmetic.eval_series]
  apply sum_eq_zero
  intro j _
  generalize w + 6 * j - 3 * ((e : ℤ) - 1) = z
  unfold weightBlock
  split <;> cases z.natAbs <;> simp [shorten, h₀, h₂]

/-! ## Passing from grids to Mellin records -/

theorem evaluate (r : MonodromyRecord) (e : ℕ) (y : Test)
    (hy : y (.block 1 0 0) = 0) :
    (op r e).eval y = r.eval (fun x => (body e x).eval y) +
      r.eval (parabolic (evenSign 0)) * (grid e 0).eval y := by
  simp only [op, MonodromyRecord.bind, ray, raw, eval_add, eval_scale,
    eval_unit, hy, mul_zero, add_zero]
  rw [Arithmetic.plus_eval, Arithmetic.mul_eval]

theorem short_zero {y : Test} (hc : ∀ c n, y (.block 1 c n) = 0) (s : Fin 3) (k : ℕ) :
    (shorten 1 s k).eval y = 0 := by
  cases k <;> simp [shorten, hc]

end

end Paley.Arithmetic.MellinBlocks.Radial
