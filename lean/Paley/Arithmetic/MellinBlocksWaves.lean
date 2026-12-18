/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinBlocksDeterministic
import Mathlib.Tactic

/-!
The two-sided recurrence for local block counts.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks

open MonodromyRecord Finset

noncomputable section

def wave (n : ℕ) (a : ℤ) (f : ℤ → ℤ) (z : ℤ) :=
  ∑ j ∈ range (n + 1), f (z + a * (2 * j - n))

theorem wave_zero (a : ℤ) (f : ℤ → ℤ) (z : ℤ) : wave 0 a f z = f z := by
  simp [wave]

theorem wave_one (a : ℤ) (f : ℤ → ℤ) (z : ℤ) :
    wave 1 a f z = f (z + a) + f (z - a) := by
  simp [wave, sum_range_succ, sub_eq_add_neg, add_comm]

theorem wave_step (n : ℕ) (a : ℤ) (f : ℤ → ℤ) (z : ℤ) :
    wave (n + 2) a f z + wave n a f z =
      wave (n + 1) a f (z + a) + wave (n + 1) a f (z - a) := by
  unfold wave
  rw [sum_range_succ' _ (n + 2),
    sum_range_succ' (fun j ↦ f (z - a + a * (2 * (j : ℤ) - (↑(n + 1 : ℕ))))) (n + 1)]
  push_cast
  have e1 (j : ℕ) : z + a * (2 * ((j : ℤ) + 1) - (n + 2)) =
      z + a + a * (2 * j - (n + 1)) := by ring
  have e2 (j : ℕ) : z - a + a * (2 * ((j : ℤ) + 1) - (n + 1)) =
      z + a * (2 * j - n) := by ring
  simp only [e1, e2]
  rw [show z + a * ((0 : ℤ) - (n + 2)) =
    z - a + a * (0 - (n + 1)) by ring]
  ring

theorem wave_unique (u : ℕ → ℤ → ℤ) (a : ℤ)
    (h1 : ∀ z, u 1 z = u 0 (z + a) + u 0 (z - a))
    (h : ∀ n z, u (n + 2) z + u n z = u (n + 1) (z + a) + u (n + 1) (z - a))
    (n : ℕ) (z : ℤ) : u n z = wave n a (u 0) z := by
  induction n using Nat.twoStepInduction generalizing z with
  | zero => exact (wave_zero ..).symm
  | one => rw [h1, wave_one]
  | more n ih ih' =>
    apply add_right_cancel (b := wave n a (u 0) z)
    rw [wave_step, ← ih, ← ih', ← ih', h]

theorem wave_const_sub (n : ℕ) (a c : ℤ) (f : ℤ → ℤ) (z : ℤ) :
    wave n a (fun w ↦ c - f w) z = (n + 1 : ℤ) * c - wave n a f z := by
  simp [wave, sum_sub_distrib]

def foldZ (z : ℤ) := if 0 ≤ z then z.toNat else (-z - 1).toNat

theorem foldZ_nat (n : ℕ) : foldZ n = n := by simp [foldZ]

theorem foldZ_lt (z : ℤ) (k : ℕ) : foldZ z < k ↔ -(k : ℤ) ≤ z ∧ z < k := by
  unfold foldZ
  split <;> omega

theorem foldZ_step (z : ℤ) (f : ℕ → ℤ) :
    f (foldZ z + 1) + f (foldZ z - 1) = f (foldZ (z + 1)) + f (foldZ (z - 1)) := by
  by_cases hz : 0 ≤ z
  · congr 2 <;> unfold foldZ <;> split_ifs <;> omega
  rw [add_comm]
  congr 2 <;> unfold foldZ <;> split_ifs <;> omega

theorem foldZ_card (d k n : ℕ) :
    #{j ∈ range d | foldZ (n + (2 * ((j : ℕ) : ℤ) - (d - 1 : ℤ))) < k} =
      #{j ∈ range (min k d) | n ≤ k - d + (d - k) + 2 * j} := by
  have l : {j ∈ range d | foldZ (n + (2 * ((j : ℕ) : ℤ) - (d - 1 : ℤ))) < k} =
      Ico ((d - k - n) / 2) (min d ((d + k - n) / 2)) := by
    ext
    simp only [mem_filter, mem_range, foldZ_lt, mem_Ico]
    omega
  have r : {j ∈ range (min k d) | n ≤ k - d + (d - k) + 2 * j} =
      Ico ((n + 1 - (k - d + (d - k))) / 2) (min k d) := by
    ext
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [l, r, Nat.card_Ico, Nat.card_Ico]
  omega

theorem wave_block (t k n : ℕ) :
    wave t 1 (fun z ↦ if foldZ z < k then 1 else 0) n =
      ∑ j ∈ range (min k (t + 1)),
        if n ≤ k - (t + 1) + (t + 1 - k) + 2 * j then 1 else 0 := by
  simpa [wave, ← sum_filter, sum_const] using
    congrArg (Nat.cast : ℕ → ℤ) (foldZ_card (t + 1) k n)

end

end Paley.Arithmetic.MellinBlocks
