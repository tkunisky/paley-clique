/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinBlocksFinite
import Mathlib.Tactic

/-!
Separation inequalities on progressions of step four, following notes 0193 and 0202.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks

open MonodromyRecord Finset

noncomputable section

def GridBound (f : ℤ → ℤ) (d : ℕ) (c : ℤ) : Prop :=
  ∀ u : ℤ, c * d ≤ ∑ j ∈ range d, f (u + 4 * j)

variable {d : ℕ} {c : ℤ} {f g : ℤ → ℤ}

theorem GridBound.mono (h : GridBound f d c) (hfg : ∀ u, f u ≤ g u) : GridBound g d c :=
  fun u ↦ le_trans (h u) (sum_le_sum fun _ _ ↦ hfg _)

theorem GridBound.add {n : ℕ} (h : GridBound f d c) (hn : GridBound f n c) :
    GridBound f (d + n) c := by
  intro u
  rw [sum_range_add, Nat.cast_add, mul_add]
  refine add_le_add (h u) ?_
  have e (j : ℕ) : u + 4 * (↑(d + j) : ℤ) = u + 4 * d + 4 * j := by push_cast; ring
  simp only [e]
  exact hn _

theorem abs_bound (a : ℤ) (hd : c ≤ d) (hc : c = 2 ∨ c = 4) :
    GridBound (fun w ↦ |w + a|) d c := by
  intro u
  have h := progression_abs_bound d (u + a + 2 * (d - 1 : ℤ))
  have e (j : ℕ) : u + a + 2 * (d - 1 : ℤ) + 4 * j - 2 * (d - 1 : ℤ) = u + 4 * j + a := by
    ring
  simp only [e] at h
  refine le_trans ?_ h
  rcases eq_or_lt_of_le hd with h' | h'
  · rcases hc with rfl | rfl
    · norm_num [show d = 2 by omega]
    norm_num [show d = 4 by omega]
  have hcd := mul_le_mul_of_nonneg_right (show c + 1 ≤ (d : ℤ) by omega) (Int.natCast_nonneg d)
  linarith only [hcd, show ((d % 2 : ℕ) : ℤ) ≤ d by omega]

theorem abs_two (hd : 2 ≤ d) : GridBound (fun w ↦ |w|) d 2 := by
  simpa using abs_bound 0 (d := d) (c := 2) (by omega) (.inl rfl)

theorem GridBound.sub (h : GridBound f d c) (b : ℤ) :
    GridBound (fun w ↦ f w - b) d (c - b) := by
  intro u
  rw [sum_sub_distrib, sub_mul, sum_const, card_range, nsmul_eq_mul, mul_comm _ b]
  exact sub_le_sub_right (h u) _

theorem tilted_two (hd : 2 ≤ d) : GridBound (fun w ↦ |w + 1| - 1) d 1 :=
  (abs_bound 1 (d := d) (c := 2) (by omega) (.inl rfl)).sub 1

def slope (w : ℤ) := max (-2 * w) w

theorem slope_three : GridBound slope 3 4 := by
  intro u
  simp [sum_range_succ, slope]
  omega

theorem slope_bound (hd : 3 ≤ d) : GridBound slope d 4 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases h6 : 6 ≤ d
    · simpa only [Nat.sub_add_cancel hd] using (ih (d - 3) (by omega) (by omega)).add slope_three
    interval_cases d
    · exact slope_three
    all_goals
      intro u
      simp [sum_range_succ, slope]
      omega

def dist8 (w : ℤ) := min (w % 8) (8 - w % 8)
def nearCost (w : ℤ) := if w < 0 then -w else dist8 w
def farCost (w : ℤ) := if w < 0 then -w else w - dist8 w

theorem near_bound : GridBound nearCost 2 2 := by
  intro u
  simp [sum_range_succ, nearCost, dist8]
  split_ifs <;> omega

theorem far_bound (hd : 4 ≤ d) : GridBound farCost d 2 := by
  refine ((abs_bound (-2) (d := d) (c := 4) (by omega) (.inr rfl)).sub 2).mono ?_
  intro u
  unfold farCost dist8
  rw [abs_eq_max_neg]
  split <;> omega

def theta (w : ℤ) :=
  if w % 8 = 0 ∨ w % 8 = 3 ∨ w % 8 = 6 then (0 : ℤ)
  else if w % 8 = 1 ∨ w % 8 = 5 then 3 else 6

def delta (k : ℕ) : ℤ :=
  if k = 1 then 8 else if k = 2 ∨ k = 8 then -2 else
    if k = 4 then 2 else if k = 5 then -8 else 0

def tripleCost (w : ℤ) : ℤ := if w < 0 then -2 * w else w - theta w
def doubleCost (w : ℤ) : ℤ := if w < 0 then -w + delta (-w).toNat else theta w

theorem theta_pair (w : ℤ) : theta w + theta (w + 4) = 6 := by
  unfold theta
  split_ifs <;> omega

theorem triple_bound : GridBound tripleCost 3 2 := by
  intro u
  by_cases hu : u ≤ -8
  · have h (w : ℤ) (h : w ≤ 0) : tripleCost w = -2 * w := by
      rcases h.eq_or_lt with rfl | hw
      · decide
      exact ite_eq_left hw
    norm_num [sum_range_succ]
    rw [h u (by omega), h (u + 4) (by omega), h (u + 8) (by omega)]
    omega
  by_cases hu' : 2 ≤ u
  · have h (w : ℤ) (h : 0 ≤ w) : tripleCost w = w - theta w :=
      ite_eq_right (by omega)
    norm_num [sum_range_succ]
    rw [h u (by omega), h (u + 4) (by omega), h (u + 8) (by omega)]
    have h8 : theta (u + 8) ≤ 6 := by unfold theta; split_ifs <;> omega
    have := theta_pair u
    omega
  interval_cases u <;> decide

theorem double_bound : GridBound doubleCost 2 3 := by
  intro u
  by_cases hu : 0 ≤ u
  · norm_num [sum_range_succ]
    have h (w : ℤ) (h : 0 ≤ w) : doubleCost w = theta w := ite_eq_right (by omega)
    rw [h u hu, h (u + 4) (by omega), theta_pair]
  by_cases h : u ≤ -10
  · simp [sum_range_succ, doubleCost, delta]
    split_ifs <;> omega
  interval_cases u <;> decide

theorem delta_triple (k : ℕ) :
    ∑ j ∈ range (min k 3), delta (k - 3 + (3 - k) + 2 * j + 1) ≤ 0 := by
  by_cases h : 11 ≤ k
  · refine le_of_eq (sum_eq_zero (fun j _ ↦ ?_))
    unfold delta
    split_ifs <;> omega
  interval_cases k <;> decide

end

end Paley.Arithmetic.MellinBlocks
