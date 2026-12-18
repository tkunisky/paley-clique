/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceUncertainty
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Commuting the two convolution operators

The Jacobi action commutes with the signed Legendre action exactly on the torus.
The space spanned by the constant and the quadratic character is preserved.
A generic identity for the Jacobi transform of a column can therefore be used
to extend the signed convolution identity through the exceptional set.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference

open Finset

noncomputable section

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {R : Type*} [Field R]

local notation "q" => Fintype.card K

def convolve (g : Kˣ → R) (F : K → R) (t : Kˣ) := ∑ x : Kˣ, F x * g (t * x⁻¹)

theorem convolve_comm {A B : (K → R) → K → R} {a b : Kˣ → R}
    (ha : ∀ F t, A F t.val = convolve a F t)
    (hb : ∀ F t, B F t.val = convolve b F t)
    (F : K → R) (t : Kˣ) : A (B F) t.val = B (A F) t.val := by
  simp only [ha, hb, convolve, sum_mul]
  rw [sum_comm, sum_comm (f := fun x y : Kˣ => F y * a (x * y⁻¹) * b (t * x⁻¹))]
  refine sum_congr rfl fun y _ => ?_
  refine Fintype.sum_equiv ((Equiv.inv Kˣ).trans (Equiv.mulLeft (t * y))) _ _ fun x => ?_
  change F y * b (x * y⁻¹) * a (t * x⁻¹) =
    F y * a (t * y * x⁻¹ * y⁻¹) * b (t * (t * y * x⁻¹)⁻¹)
  rw [show t * y * x⁻¹ * y⁻¹ = t * x⁻¹ by
    rw [mul_right_comm, mul_inv_cancel_right],
    show t * (t * y * x⁻¹)⁻¹ = x * y⁻¹ by
      rw [mul_inv_rev, inv_inv, mul_inv_rev, ← mul_assoc,
        mul_comm t, mul_assoc, mul_left_comm t, mul_inv_cancel, mul_one]]
  ring

theorem J_units (b : R) (F : K → R) (t : Kˣ) :
    J b F t.val = convolve (fun y => -b * chi R (y.val - 1)) F t := by
  rw [J, H, ← add_sum_erase _ _ (mem_univ (0 : K)), mask_self, mul_zero, zero_add,
    ← units_sum, mul_sum, convolve]
  refine sum_congr rfl fun x _ => ?_
  have hx := x.ne_zero
  have e : chi R (↑(t * x⁻¹) - (1 : K)) =
      chi R (t.val - x.val) * chi R x.val := by
    rw [← chi_mul, Units.val_mul, Units.val_inv_eq_inv_val,
      show (t.val - x.val) * x.val = (t.val * x.val⁻¹ - 1) * x.val ^ 2 by
        field_simp, chi_mul, chi, chi, quadraticChar_sq_one' hx, Int.cast_one, mul_one]
  rw [e, mask_zero, sub_zero]
  ring

theorem J_C (b : R) (F : K → R) {t : K} (ht : t ≠ 0) :
    J b (C b F) t = C b (J b F) t :=
  convolve_comm (A := J b) (B := C b)
    (a := fun y : Kˣ => -b * chi R (y.val - 1))
    (b := fun y : Kˣ => b ^ 2 * signed R y.val) (J_units b) (C_units b) F (Units.mk0 t ht)

theorem convolve_shift (g : Kˣ → R) (F G : K → R) {a d : R}
    (he : ∀ x, x ≠ 0 → F x = G x + a + chi R x * d) (t : Kˣ) :
    convolve g F t = convolve g G t + (∑ y, g y) * a +
      chi R t.val * ((∑ y, chi R y.val * g y) * d) := by
  rw [convolve, convolve, add_assoc, ← sub_eq_iff_eq_add']
  simp only [sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine Fintype.sum_equiv ((Equiv.inv Kˣ).trans (Equiv.mulLeft t)) _ _ fun x => ?_
  change F x * g (t * x⁻¹) - G x * g (t * x⁻¹) =
    g (t * x⁻¹) * a + chi R t.val * (chi R (t * x⁻¹).val * g (t * x⁻¹) * d)
  have hm : chi R t.val * chi R (t * x⁻¹).val = chi R x.val := by
    rw [← chi_mul, Units.val_mul, Units.val_inv_eq_inv_val,
      show t.val * (t.val * x.val⁻¹) = x.val * (t.val / x.val) ^ 2 by
        have := x.ne_zero
        field_simp, chi_mul]
    simp [chi, quadraticChar_sq_one' (div_ne_zero t.ne_zero x.ne_zero)]
  rw [he x x.ne_zero]
  linear_combination -(g (t * x⁻¹) * d) * hm


theorem C_shift (b : R) (F G : K → R) {a d : R}
    (he : ∀ x, x ≠ 0 → F x = G x + a + chi R x * d) :
    ∃ a' d' : R, ∀ x, x ≠ 0 → C b F x = C b G x + a' + chi R x * d' := by
  let g (y : Kˣ) := b ^ 2 * signed R y.val
  refine ⟨(∑ y, g y) * a, (∑ y, chi R y.val * g y) * d, fun x hx => ?_⟩
  exact (C_units b F (Units.mk0 x hx)).trans
    ((convolve_shift g F G he (Units.mk0 x hx)).trans (by
      rw [show C b G x = convolve g G (Units.mk0 x hx) from C_units b G (Units.mk0 x hx)]
      rfl))

theorem J_of_H (b : R) (F G : K → R) (u a : R) (he : H b (mask 0 F u) = G + fun _ => a) :
    ∀ x, J b F x = G x + a + chi R x * (b * u) := by
  intro x
  have h := congrFun he x
  rw [H_mask, sub_zero, Pi.add_apply] at h
  rw [J]
  linear_combination h

/-- The two generic comparisons suffice. One can choose a different set of exceptions
for the Jacobi probe, and the two coefficients in its boundary term do not matter. -/
theorem C_J_extend (ι : R →+* ℂ) (hq : q % 4 = 1) {b : R} (hb : b ^ 2 * q = 1)
    (F F' G : K → R) (S T : Finset K) (c a d u v : R)
    (hF : ∀ x, x ≠ 0 → J b F x = F' x + a + chi R x * d)
    (hs : ∀ x ∉ S, x ≠ 0 → C b F x = G x + c)
    (ht : ∀ x ∉ T, x ≠ 0 → C b F' x = J b G x + u + chi R x * v)
    (hsize : (2 * T.card + 3) * (S.card + 2) < q) :
    ∀ x, x ≠ 0 → C b F x = G x + c := by
  obtain ⟨a', d', he⟩ := C_shift b _ _ hF
  refine C_extend ι hq hb F G S T c (u + a') (v + d') hs ?_ hsize
  intro x hx hn
  rw [J_C b F hn, he x hn, ht x hx hn]
  ring


end

end Paley.Arithmetic.MellinByConference
