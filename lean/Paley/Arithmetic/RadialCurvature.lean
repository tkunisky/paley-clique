/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.RadialSine
import all Paley.Arithmetic.LocalMonodromyCones
import all Paley.Arithmetic.MonodromyDescent
import all Paley.Arithmetic.StabilizerStripping
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import Mathlib.Tactic

/-!
A grid that is affine modulo M has affine input whenever one input tail is affine.
The modulus may be zero.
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

def curve (f : ℤ → ℤ) (w : ℤ) := f (w + 2) - f (w + 1) - (f (w + 1) - f w)

def swept (d : ℕ) (f : ℤ → ℤ) (w : ℤ) :=
  ∑ j ∈ range d, f (w + 6 * j - 3 * (d - 1 : ℤ))

theorem curve_swept (d : ℕ) (f : ℤ → ℤ) (w : ℤ) :
    swept d (curve f) w = curve (swept d f) w := by
  simp only [curve, swept, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  simp only [show ∀ a : ℤ, w + a + 6 * j - 3 * (d - 1 : ℤ) =
    w + 6 * j - 3 * (d - 1 : ℤ) + a by intro; ring]

theorem swept_down {f : ℤ → ℤ} {a : ℤ} (hd : 1 ≤ d)
    (h : ∀ w, M ∣ swept d f w) (ht : ∀ w, a ≤ w → f w = 0) :
    ∀ w, M ∣ f w := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have aux (n : ℕ) (w : ℤ) (hw : a - n ≤ w) : M ∣ f w := by
    induction n generalizing w with
    | zero => rw [ht w (by omega)]; exact dvd_zero _
    | succ n ih =>
      have h₀ := h (w + 3 * (((d + 1 : ℕ) : ℤ) - 1))
      simp only [swept, sum_range_succ', Nat.cast_zero, mul_zero, add_zero,
        add_sub_cancel_right] at h₀
      refine (dvd_add_right ?_).mp h₀
      apply dvd_sum
      intro j _
      apply ih
      omega
  intro w
  exact aux (a - w).toNat w (by omega)

theorem swept_up {f : ℤ → ℤ} {a : ℤ} (hd : 1 ≤ d)
    (h : ∀ w, M ∣ swept d f w) (ht : ∀ w, w ≤ a → f w = 0) :
    ∀ w, M ∣ f w := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have aux (n : ℕ) (w : ℤ) (hw : w ≤ a + n) : M ∣ f w := by
    induction n generalizing w with
    | zero => rw [ht w (by omega)]; exact dvd_zero _
    | succ n ih =>
      have h₀ := h (w - 3 * (d : ℤ))
      rw [swept, sum_range_succ,
        show w - 3 * (d : ℤ) + 6 * d - 3 * (↑(d + 1) - 1 : ℤ) = w by omega] at h₀
      refine (dvd_add_right ?_).mp h₀
      apply dvd_sum
      intro j hj
      apply ih
      rw [mem_range] at hj
      omega
  intro w
  exact aux (w - a).toNat w (by omega)

theorem flat_dvd {f : ℤ → ℤ} (h : ∀ w, M ∣ curve f w)
    (hz : f 0 = 0) (ho : f 1 = 0) : ∀ w, M ∣ f w := by
  have hf (w : ℤ) : M ∣ f w ∧ M ∣ f (w + 1) := by
    induction w using Int.induction_on with
    | zero => rw [hz, zero_add, ho]; exact ⟨dvd_zero _, dvd_zero _⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have e := dvd_add (dvd_add (h n) (dvd_sub ih.2 ih.1)) ih.2
      simp only [curve, sub_add_cancel] at e
      exact e
    | pred n ih =>
      rw [sub_add_cancel]
      refine ⟨?_, ih.1⟩
      have e := h (-(n : ℤ) - 1)
      rw [curve, sub_add_cancel, show -(n : ℤ) - 1 + 2 = -↑n + 1 by ring] at e
      have t := dvd_sub ih.1 (dvd_sub (dvd_sub ih.2 ih.1) e)
      simpa only [sub_sub_cancel] using t
  exact fun w => (hf w).1

end

end Paley.Arithmetic.MellinBlocks.Radial
