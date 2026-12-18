/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceJacobi
import Mathlib.Tactic

/-!
# A third Jacobi convolution with a quadratic sign

The unsigned sum is the kernel of the cube on the torus.
The signed sum is symmetric.
We separate the diagonal correction needed for pure traces.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference

open Finset LegendreSecondMoment

noncomputable section

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {R : Type*} [Field R]

local notation "q" => Fintype.card K

/-- Unnormalised third Jacobi sum. -/
def cubeSum (R : Type*) [Field R] (t : K) : R :=
  ∑ y, chi R (t - y) * chi R y * (legendreTraceSum K y : R)

def cubeSign (R : Type*) [Field R] (t : K) : R := chi R (1 - t) * cubeSum R t

/-- Raw convolution with the sign from three negative conference transforms. -/
def cubeRaw (b : R) (F : K → R) (t : K) : R :=
  -(b ^ 3) * ∑ x ∈ univ.erase (0 : K), cubeSign R (t / x) * F x

def cubeAct (b : R) (F : K → R) (t : K) : R := cubeRaw b F t - b * F t

theorem cubeRaw_units (b : R) (F : K → R) (t : Kˣ) :
    cubeRaw b F t.val = convolve (fun y ↦ -(b ^ 3) * cubeSign R y.val) F t := by
  rw [cubeRaw, ← units_sum, mul_sum, convolve]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [Units.val_mul, Units.val_inv_eq_inv_val, div_eq_mul_inv]
  ring

theorem jacobi_legendre (hq : q % 4 = 1) (b : R) (t : K) :
    J b (fun x ↦ -b * chi R (x - 1)) t = b ^ 2 * (legendreTraceSum K t : R) := by
  rw [J, H, legendreTraceSum, Int.cast_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  change _ = _ * chi R (x * (x - 1) * (x - t))
  rw [mask_zero, sub_zero, chi_sub hq t x, chi_mul, chi_mul]
  ring

theorem jacobi_cube (b : R) (t : K) :
    J b (fun x ↦ b ^ 2 * (legendreTraceSum K x : R)) t = -(b ^ 3) * cubeSum R t := by
  rw [J, H, cubeSum, mul_sum, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [mask_zero, sub_zero]
  ring

/-- Composition of two operators expressed as convolutions on the torus. -/
theorem J_convolve (b : R) {F G a : K → R}
    (h : ∀ t : Kˣ, G t = convolve (fun x ↦ a x.val) F t) (t : Kˣ) :
    J b G t = convolve (fun x ↦ J b a x.val) F t := by
  rw [J_units, convolve, convolve]
  simp only [h, convolve, sum_mul, J_units, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  refine Fintype.sum_equiv (Equiv.mulRight x⁻¹) _ _ fun z ↦ ?_
  rw [Equiv.coe_mulRight, mul_inv_rev, inv_inv, ← mul_assoc (t * x⁻¹), inv_mul_cancel_right,
    mul_assoc]

theorem J_three (hq : q % 4 = 1) (b : R) (F : K → R) (t : Kˣ) :
    J b (J b (J b F)) t = convolve (fun y ↦ -(b ^ 3) * cubeSum R y.val) F t := by
  have h (u : Kˣ) : J b (J b F) u =
      convolve (fun y ↦ b ^ 2 * (legendreTraceSum K y.val : R)) F u := by
    rw [J_convolve b (F := F) (a := fun x ↦ -b * chi R (x - 1)) (J_units b F)]
    simp only [jacobi_legendre hq]
  rw [J_convolve b (F := F) (a := fun x ↦ b ^ 2 * (legendreTraceSum K x : R)) h]
  simp only [jacobi_cube]

theorem chi_J_inv (hq : q % 4 = 1) (u : Kˣ) :
    chi R ((u⁻¹).val - 1) = chi R u.val * chi R (u.val - 1) := by
  rw [chi_sub hq, Units.val_inv_eq_inv_val, ← chi_mul,
    show u.val * (u.val - 1) = (1 - u.val⁻¹) * u.val ^ 2 by
      have := u.ne_zero
      field_simp, chi_mul]
  simp [chi, quadraticChar_sq_one' u.ne_zero]

theorem J_inv (hq : q % 4 = 1) {a : K → R}
    (h : ∀ u : Kˣ, a (u⁻¹).val = chi R u.val * a u.val) (b : R) (t : Kˣ) :
    J b a (t⁻¹).val = chi R t.val * J b a t.val := by
  rw [J_units, J_units, convolve, convolve, mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.inv Kˣ) _ _ fun u ↦ ?_
  simp only [Equiv.inv_apply, h, inv_inv, show t⁻¹ * u = (t * u⁻¹)⁻¹ by
    rw [mul_inv_rev, inv_inv, mul_comm], chi_J_inv hq]
  have e : chi R u.val * chi R (t * u⁻¹).val = chi R t.val := by
    rw [← chi_mul, ← Units.val_mul, mul_comm u, inv_mul_cancel_right]
  linear_combination b * a u.val * chi R ((t * u⁻¹).val - 1) * e

theorem cubeSign_inv (hq : q % 4 = 1) (t : Kˣ) :
    cubeSign R (t⁻¹).val = cubeSign R t.val := by
  have h (u : Kˣ) : -(1 : R) * chi R ((u⁻¹).val - 1) =
      chi R u.val * (-1 * chi R (u.val - 1)) := by rw [chi_J_inv hq]; ring
  have e := J_inv hq (J_inv (a := fun x ↦ -(1 : R) * chi R (x - 1)) hq h 1) 1 t
  rw [funext (jacobi_legendre hq (1 : R)), jacobi_cube, jacobi_cube] at e
  simp only [one_pow, neg_one_mul, mul_neg, neg_inj] at e
  rw [cubeSign, cubeSign, chi_sub hq, chi_sub hq 1 t.val, chi_J_inv hq, e, mul_mul_mul_comm,
    ← sq, chi_sq t.ne_zero, one_mul]

end

end Paley.Arithmetic.MellinByConference
