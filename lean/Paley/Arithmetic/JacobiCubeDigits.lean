/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeDixon
import Mathlib.Tactic

/-!
Nonvanishing in characteristic congruent to one modulo four, including on extensions.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Dixon
open Finset

noncomputable section

variable {K : Type*} [Field K]

variable {p : ℕ} [CharP K p]

theorem cast_nonzero {n : ℕ} (hn : 0 < n) (hlt : n < p) : (n : K) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff K p]
  exact Nat.not_dvd_of_pos_of_lt hn hlt

theorem prime_digit {n : ℕ} (h : 4 * n < p) : alt K (2 * n) ≠ 0 := by
  induction n with
  | zero => simp [alt, term]
  | succ n ih =>
    have h₁ : (2 : K) ≠ 0 := by
      simpa using cast_nonzero (K := K) (n := 2) (by omega) (p := p) (by omega)
    have h₂ : (3 : K) ≠ 0 := by
      simpa using cast_nonzero (K := K) (n := 3) (by omega) (p := p) (by omega)
    have h₃ : (n : K) + 1 ≠ 0 := by
      simpa using cast_nonzero (K := K) (n := n + 1) (by omega) (p := p) (by omega)
    have h₄ : 2 * ((n : K) + 1) - 1 ≠ 0 := by
      rw [show 2 * ((n : K) + 1) - 1 = ((2 * n + 1 : ℕ) : K) by push_cast; ring]
      exact cast_nonzero (p := p) (by omega) (by omega)
    have h₅ : 3 * (n : K) + 2 ≠ 0 := by
      simpa using cast_nonzero (K := K) (n := 3 * n + 2) (by omega) (p := p) (by omega)
    have h₆ : 3 * (n : K) + 1 ≠ 0 := by
      simpa using cast_nonzero (K := K) (n := 3 * n + 1) (by omega) (p := p) (by omega)
    intro he
    have hrec := recurrence (K := K) n
    rw [he, mul_zero, zero_add] at hrec
    exact (mul_ne_zero (mul_ne_zero h₁ (pow_ne_zero 3 (mul_ne_zero (mul_ne_zero h₁ h₃) h₄)))
      (mul_ne_zero (mul_ne_zero (mul_ne_zero h₂ h₅) h₆) (ih (by omega)))) hrec

theorem longer (K : Type*) [Field K] {n N : ℕ} (hn : n < N) :
    alt K n = ∑ i ∈ range N, term K n i := by
  apply sum_subset (range_mono hn)
  intro i _ hi
  simp [term, Nat.choose_eq_zero_of_lt (show n < i by simp at hi; omega)]

theorem blocks (f : ℕ → K) (a c : ℕ) :
    (∑ i ∈ range (a * c), f i) = ∑ y ∈ range c, ∑ x ∈ range a, f (x + a * y) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
    simp only [add_comm (a * c)]

variable [Fact p.Prime]

theorem split {m n : ℕ} (hm : m < p) (ho : Odd p) :
    alt K (m + p * n) = alt K m * alt K n := by
  have hp : 0 < p := Nat.Prime.pos Fact.out
  rw [longer K (N := p * (n + 1)) (by rw [Nat.mul_succ]; omega), blocks,
    longer K hm, alt, mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [sum_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have h : ((m + p * n).choose (x + p * y) : K) = (m.choose x : K) * n.choose y := by
    rw [← Nat.cast_mul, CharP.cast_eq_iff_mod_eq K p]
    have e := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p)
      (n := m + p * n) (k := x + p * y)
    simpa only [Nat.ModEq, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hp,
      Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt (mem_range.mp hx), Nat.div_eq_of_lt hm,
      Nat.div_eq_of_lt (mem_range.mp hx), zero_add] using e
  rw [term, h, pow_add, pow_mul, ho.neg_one_pow, term, term]
  ring

theorem repeated (hp : p % 4 = 1) (n : ℕ) : alt K ((p ^ n - 1) / 2) ≠ 0 := by
  have h : 1 < p := Nat.Prime.one_lt Fact.out
  have hd : alt K ((p - 1) / 2) ≠ 0 := by
    rw [show (p - 1) / 2 = 2 * (p / 4) by omega]
    exact prime_digit (p := p) (by omega)
  induction n with
  | zero => simp [alt, term]
  | succ n ih =>
    have ho : Odd p := ⟨p / 2, by omega⟩
    have he : (p ^ (n + 1) - 1) / 2 = (p - 1) / 2 + p * ((p ^ n - 1) / 2) := by
      obtain ⟨c, hc⟩ := ho.pow (n := n)
      rw [pow_succ, hc, show 2 * c + 1 - 1 = 2 * c by omega,
        Nat.mul_div_cancel_left _ (by decide : 0 < 2),
        add_mul, one_mul, mul_assoc, mul_comm c p]
      omega
    rw [he, split (by omega) ho]
    exact mul_ne_zero hd ih

end

end Paley.Arithmetic.MellinByConference.Dixon
