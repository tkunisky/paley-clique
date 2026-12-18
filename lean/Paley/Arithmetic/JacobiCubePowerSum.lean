/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeDigits
public import Paley.Arithmetic.JacobiCube
import Mathlib.Tactic

/-!
The two exponents surviving the power sums over the field.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Dixon
open Finset LegendreSecondMoment

noncomputable section

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
local notation "q" => Fintype.card K
local notation "m" => (q / 2)
variable (hq : Fintype.card K % 4 = 1)

include hq

omit [DecidableEq K] in
theorem power_sum {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    (∑ x : K, x ^ (m + i + j)) = if j = m - i then -1 else 0 := by
  classical
  have : 1 < q := Fintype.one_lt_card
  have h : q - 1 ∣ m + i + j ↔ j = m - i := by
    constructor
    · rintro ⟨k, hk⟩
      have hk' : 1 < k → 2 * (q - 1) ≤ m + i + j := fun h ↦
        hk.symm ▸ (by rw [mul_comm]; exact Nat.mul_le_mul_left _ h)
      by_cases h : 1 < k
      · have := hk' h
        omega
      interval_cases k <;> simp at hk <;> omega
    intro he
    exact ⟨1, by rw [mul_one]; omega⟩
  rw [← Finset.add_sum_erase _ _ (mem_univ (0 : K)), zero_pow (by omega : m + i + j ≠ 0),
    zero_add, ← units_sum, FiniteField.sum_pow_units]
  simp only [h]

def moment (K : Type*) [Field K] [Fintype K] [DecidableEq K] (i : ℕ) :=
  ∑ x : K, chi K x * chi K (1 - x) * x ^ i

theorem moment_eq {i : ℕ} (hi : i ≤ m) :
    moment K i = -((-1 : K) ^ (m - i) * (m).choose i) := by
  have hp : ringChar K ≠ 2 := ringChar_ne_two_of_card_mod_two (K := K) (by omega)
  have h (x : K) : chi K x * chi K (1 - x) * x ^ i =
      ∑ j ∈ range (m + 1), x ^ (m + i + j) * ((-1 : K) ^ j * (m).choose j) := by
    rw [chi, chi, quadraticChar_eq_pow_of_char_ne_two' hp,
      quadraticChar_eq_pow_of_char_ne_two' hp, sub_eq_neg_add, add_pow, Finset.mul_sum, sum_mul]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [neg_pow, pow_add, pow_add, one_pow]
    ring
  rw [moment]
  simp only [h, Finset.sum_comm (s := univ) (t := range _), ← sum_mul]
  refine Eq.trans (Finset.sum_eq_single_of_mem (m - i) (mem_range.mpr (by omega)) ?_) ?_
  · intro j hj hji
    rw [power_sum hq hi (Nat.le_of_lt_succ (mem_range.mp hj)), ite_eq_right hji, zero_mul]
  rw [power_sum hq hi (by omega), ite_eq_left rfl, Nat.choose_symm hi, neg_one_mul]

theorem jacobi_sum :
    cubeSum K (1 : K) = alt K m := by
  have hp : ringChar K ≠ 2 := ringChar_ne_two_of_card_mod_two (K := K) (by omega)
  have ha (y : K) : chi K (1 - y) * chi K y * (legendreTraceSum K y : K) =
      ∑ i ∈ range (m + 1), (chi K y * chi K (1 - y) * y ^ (m - i)) *
        ((-1 : K) ^ (m - i) * (m).choose i * moment K i) := by
    simp only [moment, legendreTraceSum, Int.cast_sum, mul_sum]
    rw [Finset.sum_comm (s := range _) (t := univ)]
    refine sum_congr rfl fun x _ ↦ ?_
    change _ * chi K (x * (x - 1) * (x - y)) = _
    rw [chi_mul, chi_mul, chi_sub hq x 1, show chi K (x - y) = (x - y) ^ m from
      quadraticChar_eq_pow_of_char_ne_two' hp _, sub_eq_add_neg x y, add_pow, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [neg_pow]
    ring
  rw [cubeSum]
  simp only [ha, Finset.sum_comm (s := univ) (t := range _), ← sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have h : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
  change moment K (m - i) * _ = term K m i
  rw [moment_eq hq h, moment_eq hq (Nat.sub_le _ _), Nat.sub_sub_self h, Nat.choose_symm h, term]
  have ht : ((-1 : K) ^ (m - i)) ^ 2 = 1 := by
    rw [pow_right_comm, neg_sq, one_pow, one_pow]
  linear_combination (-1 : K) ^ i * ((m).choose i : K) ^ 3 * ht

theorem jacobi_nonzero (hp : ringChar K % 4 = 1) : cubeSum K (1 : K) ≠ 0 := by
  obtain ⟨d, h, he⟩ := FiniteField.card K (ringChar K)
  have : Fact (ringChar K).Prime := ⟨h⟩
  rw [jacobi_sum hq, show m = (q - 1) / 2 by omega, he]
  exact repeated hp d

end

end Paley.Arithmetic.MellinByConference.Dixon
