/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinBlocksStatistics
import all Paley.Arithmetic.MonodromyDescent
import Mathlib.Tactic

/-!
Rank bounds and periodic tests forced by a positive-degree signed action.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks

open MonodromyRecord Finset

noncomputable section

open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping

structure HasAxis (r : MonodromyRecord) (d : ℕ) : Prop where
  out : Cofactor r
  big : 2 ≤ d
  src : ∃ u, Cofactor u ∧ opMellin u d = r

namespace HasAxis

variable {r : MonodromyRecord} {d : ℕ} (h : HasAxis r d)

include h

theorem linear {a : ℤ} {t : ℤ → ℤ} (ht : GridBound t d a)
    (f g : ℕ → ℤ) (h0 : t 0 = 0)
    (hf : ∀ k : ℕ, 0 < k → f k = t (-k)) (hg : ∀ k : ℕ, 0 < k → g k = t k) :
    a * D' r ≤ tally r 0 0 f + tally r 2 0 g := by
  obtain ⟨u, hu, rfl⟩ := h.src
  exact ht.apply hu f g h0 hf hg

theorem abs : 2 * D' r ≤ part r 0 0 + part r 2 0 :=
  h.linear (abs_two h.big) _ _ (abs_zero)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

theorem tilt : D' r ≤ part r 0 0 - 2 * head r 0 0 + part r 2 0 := by
  have ht := h.linear (tilted_two h.big) (fun n ↦ n - 2 * (1 : ℤ)) (fun n ↦ n) (by decide)
    (fun k hk ↦ by rw [abs_eq_max_neg]; omega) (fun k hk ↦ by rw [abs_eq_max_neg]; omega)
  rw [tally_sub, tally_mul, tally_one, one_mul] at ht
  exact ht

theorem large (hd : 3 ≤ d) : 4 * D' r ≤ 2 * part r 0 0 + part r 2 0 := by
  have ht := h.linear (slope_bound hd) (fun n ↦ 2 * (n : ℤ)) (fun n ↦ n) (by decide)
    (fun _ _ ↦ by unfold slope; omega) (fun _ _ ↦ by unfold slope; omega)
  rw [tally_mul] at ht
  exact ht

theorem far (hd : 4 ≤ d) :
    2 * D' r ≤ part r 0 0 + (part r 2 0 - tally r 2 0 (fun n ↦ dist8 n)) := by
  have ht := h.linear (far_bound hd) (fun n ↦ n) (fun n ↦ n - dist8 n) (by decide)
    (fun _ _ ↦ by unfold farCost; split <;> omega)
    (fun _ _ ↦ by unfold farCost; split <;> omega)
  rw [tally_sub] at ht
  exact ht

theorem near (hd : d = 2) :
    2 * D' r ≤ part r 0 0 + tally r 2 0 (fun n ↦ dist8 n) := by
  subst d
  exact h.linear near_bound _ _ (by decide)
    (fun _ _ ↦ by unfold nearCost; split <;> omega)
    (fun _ _ ↦ by unfold nearCost; split <;> omega)

theorem triple (hd : d = 3) :
    2 * D' r ≤ 2 * part r 0 0 + (part r 2 0 - tally r 2 0 (fun n ↦ theta n)) := by
  subst d
  have ht := h.linear triple_bound (fun n ↦ 2 * (n : ℤ)) (fun n ↦ n - theta n) (by decide)
    (fun _ _ ↦ by unfold tripleCost; split <;> omega)
    (fun _ _ ↦ by unfold tripleCost; split <;> omega)
  rw [tally_mul, tally_sub] at ht
  exact ht

theorem double (hd : d = 2) :
    3 * D' r ≤ (part r 0 0 + tally r 0 0 delta) + tally r 2 0 (fun n ↦ theta n) := by
  subst d
  have ht := h.linear double_bound (fun n ↦ n + delta n) (fun n ↦ theta n) (by decide)
    (fun n hn ↦ by simp [doubleCost, hn]) (fun _ _ ↦ by simp [doubleCost])
  rw [tally_add] at ht
  exact ht

theorem negative {f : ℕ → ℤ}
    (hneg : ∀ k : ℕ, ∑ j ∈ range (min k d), f (k - d + (d - k) + 2 * j + 1) ≤ 0) :
    tally r 1 1 f ≤ 0 := by
  have hp (w : ℤ) : (progression d w).eval (countAt 1 1 f) = 0 := by
    rw [progression, Arithmetic.eval_series]
    apply sum_eq_zero
    intro j _
    unfold weightBlock
    split <;> cases (w + 4 * j - 2 * (d - 1 : ℤ)).natAbs <;> simp [shorten, countAt]
  obtain ⟨u, hu, rfl⟩ := h.src
  rw [tally, Arithmetic.mellin_eval _ _ _ (by simp [countAt]), hp, mul_zero, add_zero,
    ← Arithmetic.zero_eval u]
  apply Arithmetic.eval_le hu.1
  rintro (_ | ⟨i,c,n⟩)
  · simp [mellinLocal, countAt]
  by_cases hi : i = 1
  · subst i
    simp only [mellinLocal, ite_true]
    generalize (if c = 0 then n else n + 1) = k
    generalize (if d % 2 = 0 then flipSector c else c) = a
    by_cases ha : a = 1
    · subst a
      simpa [tensor, Arithmetic.eval_series, countAt] using hneg k
    simp [tensor, Arithmetic.eval_series, countAt, ha]
  by_cases hc : c = 0
  · simp only [mellinLocal, ite_eq_right hi, ite_eq_left hc, hp, le_refl]
  simp [mellinLocal, hi, hc, countAt]

theorem half : 2 * head r 1 1 ≤ part r 1 1 := by
  have hs (m k : ℕ) (hm : 2 ≤ m) :
      ∑ j ∈ range m, (2 * (1 : ℤ) - ↑(k + 2 * j + 1)) ≤ 0 := by
    induction m, hm using Nat.le_induction with
    | base => simp [sum_range_succ]; omega
    | succ n hn ih =>
      rw [sum_range_succ]
      omega
  have hh := h.negative (f := fun n ↦ 2 * (1 : ℤ) - n) (by
    intro k
    have hd := h.big
    by_cases hk : 2 ≤ k
    · exact hs _ _ (by omega)
    interval_cases k
    · simp
    rw [min_eq_left (by omega : 1 ≤ d)]
    simp
    omega)
  rw [tally_sub, tally_mul, tally_one] at hh
  exact sub_nonpos.mp hh

theorem correction (hd : d = 3) : tally r 1 1 delta ≤ 0 := by
  subst d
  exact h.negative delta_triple

theorem sine (hd : d = 2) : tally r 1 1 (fun n ↦ osc n) = 0 := by
  subst d
  have hs (k : ℕ) :
      ∑ j ∈ range (min k 2), osc (↑(k - 2 + (2 - k) + 2 * j + 1 : ℕ)) = 0 := by
    by_cases hk : 2 ≤ k
    · rw [min_eq_right hk, sum_range_succ, sum_range_succ]
      simp only [range_zero, sum_empty, zero_add, mul_zero, add_zero, mul_one]
      rw [show (↑(k - 2 + (2 - k) + 2 + 1 : ℕ) : ℤ) =
        ↑(k - 2 + (2 - k) + 1 : ℕ) + 2 by omega, osc_add_two_sum]
    interval_cases k <;> decide
  have h1 := h.negative (f := fun n ↦ osc n) (fun k ↦ (hs k).le)
  have h2 := h.negative (f := fun n ↦ (-1) * osc n)
    (fun k ↦ by rw [← mul_sum, hs k, mul_zero])
  rw [tally_mul, neg_one_mul] at h2
  omega

end HasAxis

end

end Paley.Arithmetic.MellinBlocks
