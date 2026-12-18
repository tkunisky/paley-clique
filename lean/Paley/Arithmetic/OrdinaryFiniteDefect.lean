/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.OrdinaryPureSections
import Mathlib.Tactic

/-!
A finite sum of local losses cannot have strictly positive weights
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.Ordinary

noncomputable section

local notation "E" => PadicAlgCl 2

open MellinByConference.Curve

def Large (ι : E →+* ℂ) (p : Multiset E) := ∀ z ∈ p, 1 < ‖ι z‖

theorem Large.add {ι : E →+* ℂ} {p q : Multiset E} (hp : Large ι p) (hq : Large ι q) :
    Large ι (p + q) :=
  fun z hz ↦ (Multiset.mem_add.mp hz).elim (hp z) (hq z)

theorem finite_defect {α : Type*} {ι : E →+* ℂ} {P Q : Multiset E}
    (hp : Large ι P) (hq : 0 ∉ Q)
    (s : Finset α) (d : α → ℕ) (hd : ∀ x, d x ≠ 0) (r : α → Multiset E)
    (hr : ∀ x, 0 ∉ r x) (hl : ∀ x, ∀ z ∈ r x, ‖ι z‖ ≤ 1)
    (ht : ∀ n : ℕ, n ≠ 0 → (∀ x ∈ s, d x ∣ n) →
      (∑ x ∈ s, (d x : E) * psum (r x) (n / d x)) + psum Q n = psum P n) :
    ∀ x ∈ s, r x = 0 := by
  classical
  let D := ∏ x ∈ s, d x
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ ↦ hd x
  have hdD (x) (hx : x ∈ s) : d x ∣ D := Finset.dvd_prod_of_mem d hx
  let L (x) := d x • (r x).map (· ^ (D / d x))
  have hn : 0 ∉ (∑ x ∈ s, L x) + Q.map (· ^ D) := by
    intro h
    rcases Multiset.mem_add.mp h with h|h
    · obtain ⟨x, -, hx⟩ := Multiset.mem_sum.mp h
      obtain ⟨z, hz, he⟩ := Multiset.mem_map.mp (Multiset.mem_nsmul.mp hx).2
      exact hr x (eq_zero_of_pow_eq_zero he ▸ hz)
    obtain ⟨z, hz, he⟩ := Multiset.mem_map.mp h
    exact hq (eq_zero_of_pow_eq_zero he ▸ hz)
  have hm : 0 ∉ P.map (· ^ D) := by
    intro h
    obtain ⟨z, hz, he⟩ := Multiset.mem_map.mp h
    have hv := hp z hz
    rw [eq_zero_of_pow_eq_zero he, map_zero, norm_zero] at hv
    exact not_lt.mpr zero_le_one hv
  have he : (∑ x ∈ s, L x) + Q.map (· ^ D) = P.map (· ^ D) := by
    apply psum_ext hn hm
    intro n h
    rw [psum_add]
    have hdil (t : Multiset E) (m : ℕ) : psum (t.map (· ^ m)) n = psum t (m * n) := by
      simp [psum, pow_mul]
    rw [hdil, hdil, ← ht _ (mul_ne_zero hD h) (fun x hx ↦ dvd_mul_of_dvd_left (hdD x hx) _)]
    congr 1
    let f : Multiset E →+ E :=
      ⟨⟨fun t ↦ psum t n, by simp [psum]⟩, by intros; simp⟩
    change f _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [show L x = _ from rfl, map_nsmul, nsmul_eq_mul, Nat.mul_div_right_comm (hdD x hx)]
    exact congrArg ((d x : E) * ·) (hdil _ _)
  intro x hx
  by_contra h
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero h
  have hm : z ^ (D / d x) ∈ P.map (· ^ D) := by
    rw [← he]
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_sum.mpr
      ⟨x, hx, Multiset.mem_nsmul.mpr ⟨hd x, Multiset.mem_map.mpr ⟨z, hz, rfl⟩⟩⟩))
  obtain ⟨w, hw, e⟩ := Multiset.mem_map.mp hm
  have hw' := one_lt_pow₀ (hp w hw) hD
  rw [← norm_pow, ← map_pow, e, map_pow, norm_pow] at hw'
  exact (not_lt.mpr (pow_le_one₀ (norm_nonneg _) (hl x z hz))) hw'

end

end Paley.Arithmetic.Ordinary
