/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic

/-!
A telescoping proof of the recurrence for the alternating sum of cubed binomial coefficients.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Dixon
open Finset

noncomputable section

variable {K : Type*} [Field K]

def term (K : Type*) [Field K] (m k : ℕ) : K :=
  (-1) ^ k * (m.choose k : K) ^ 3

def alt (K : Type*) [Field K] (m : ℕ) : K :=
  ∑ k ∈ range (m + 1), term K m k

/-- A polynomial certificate for the first order recurrence. -/
def cert (n k : K) : K :=
  -4 * n ^ 2 * (4 * n ^ 3 - 12 * n ^ 2 + 18 * n - 5) -
    3 * n * (2 * n + 1) * (4 * n ^ 2 - 16 * n + 5) * k -
    3 * (8 * n ^ 3 + 24 * n ^ 2 - 6 * n - 1) * k ^ 2 +
    6 * (2 * n + 1) * (3 * n - 1) * k ^ 3 - 3 * (3 * n - 1) * k ^ 4

def scale (n : K) := 2 * (2 * n * (2 * n - 1)) ^ 3

theorem certificate (n k : K) :
    -(2 * n - k) ^ 3 * cert n (k + 1) - k ^ 3 * cert n k =
      scale n * n ^ 2 - 6 * (3 * n - 1) * (3 * n - 2) * (k * (2 * n - k)) ^ 3 := by
  unfold scale cert
  ring

def boundary (K : Type*) [Field K] (n k : ℕ) : K :=
  term K (2 * n) k * k ^ 3 * cert (n : K) k

theorem difference (n k : ℕ) (hk : k ≤ 2 * n) :
    boundary K n (k + 1) - boundary K n k =
      scale (n : K) * n ^ 2 * term K (2 * n) k -
        6 * (3 * (n : K) - 1) * (3 * n - 2) * (k * (2 * n - k)) ^ 3 * term K (2 * n) k := by
  have h := congrArg (Nat.cast : ℕ → K) (Nat.choose_succ_right_eq (2 * n) k)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk] at h
  have e : boundary K n (k + 1) =
      term K (2 * n) k * (-(2 * (n : K) - k) ^ 3) * cert (n : K) (k + 1) := by
    rw [boundary, term, pow_succ, Nat.cast_add_one, term]
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add_one] at h
    linear_combination -(-1 : K) ^ k * cert (n : K) (k + 1) *
      congrArg (fun x : K ↦ x ^ 3) h
  rw [e, boundary]
  linear_combination term K (2 * n) k * certificate (n : K) k

theorem reduce (n k : ℕ) (hk : k < 2 * (n + 1)) :
    6 * (3 * ((n : K) + 1) - 1) * (3 * (n + 1) - 2) * ((k + 1) * (2 * (n + 1) - (k + 1))) ^ 3 *
      term K (2 * (n + 1)) (k + 1) =
    -(scale ((n : K) + 1) * (3 * (3 * (n + 1) - 1) * (3 * (n + 1) - 2)) * term K (2 * n) k) := by
  have e := congrArg (Nat.cast : ℕ → K) (Nat.add_one_mul_choose_eq (2 * n + 1) k)
  have h := congrArg (Nat.cast : ℕ → K) (Nat.choose_mul_succ_eq (2 * n) k)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at h
  rw [Nat.cast_mul, Nat.cast_mul] at e
  have u : ((k : K) + 1) * (2 * (n + 1) - (k + 1)) * ((2 * (n + 1)).choose (k + 1) : K) =
      2 * (n + 1) * (2 * (n + 1) - 1) * ((2 * n).choose k : K) := by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    push_cast at e h
    linear_combination -(2 * (n + 1) - (k + 1)) * e - 2 * (n + 1) * h
  rw [term, pow_succ (-1 : K), term, scale]
  linear_combination -6 * (3 * ((n : K) + 1) - 1) * (3 * (n + 1) - 2) * (-1 : K) ^ k *
    congrArg (fun x : K ↦ x ^ 3) u

theorem recurrence (n : ℕ) : scale ((n : K) + 1) *
    (((n : K) + 1) ^ 2 * alt K (2 * (n + 1)) +
      3 * (3 * n + 2) * (3 * n + 1) * alt K (2 * n)) = 0 := by
  let c := 3 * (3 * (n : K) + 2) * (3 * n + 1)
  have h (k : ℕ) (hk : k < 2 * (n + 1)) :
      boundary K (n + 1) (k + 1 + 1) - boundary K (n + 1) (k + 1) =
        scale ((n : K) + 1) * (n + 1) ^ 2 * term K (2 * (n + 1)) (k + 1) +
          scale ((n : K) + 1) * c * term K (2 * n) k := by
    rw [difference _ _ hk, Nat.cast_add_one, Nat.cast_add_one, reduce n k hk]
    unfold c
    ring
  have e := Finset.sum_congr (s₁ := range (2 * (n + 1))) rfl
    (fun k hk ↦ h k (mem_range.mp hk))
  rw [show (∑ k ∈ range (2 * (n + 1)),
      (boundary K (n + 1) (k + 1 + 1) - boundary K (n + 1) (k + 1))) =
      boundary K (n + 1) (2 * (n + 1) + 1) - boundary K (n + 1) 1 from
        sum_range_sub (fun k ↦ boundary K (n + 1) (k + 1)) _,
    Finset.sum_add_distrib, ← mul_sum, ← mul_sum] at e
  have h₁ := difference (K := K) (n + 1) 0 (Nat.zero_le _)
  have h₂ : boundary K (n + 1) (2 * (n + 1) + 1) = 0 := by
    simp [boundary, term]
  have h₃ : (∑ k ∈ range (2 * (n + 1)), term K (2 * n) k) = alt K (2 * n) := by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, sum_range_succ]
    simp [alt, term]
  rw [h₂, h₃] at e
  rw [zero_add, Nat.cast_add_one, show boundary K (n + 1) 0 = 0 by simp [boundary]] at h₁
  rw [alt, sum_range_succ']
  unfold c at e
  simp only [Nat.cast_zero, zero_mul, zero_pow (by decide : 3 ≠ 0), mul_zero] at h₁
  linear_combination -e - h₁

end

end Paley.Arithmetic.MellinByConference.Dixon
