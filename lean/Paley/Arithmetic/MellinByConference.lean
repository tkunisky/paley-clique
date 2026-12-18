/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.LegendreSecondMoment
public import Paley.Frozen.Defs.MellinSignedSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The signed Legendre operator via two quadratic conference sums

We keep the values inserted at each quadratic twist as arbitrary scalars.
This records all boundary terms when the input is a middle extension.
The normalization can be taken in either the complex or the coefficient field.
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

def chi (R : Type*) [Field R] (x : K) : R := (quadraticChar K x : R)

@[simp] theorem chi_zero : chi R (0 : K) = 0 := by simp [chi]

theorem chi_mul (x y : K) : chi R (x * y) = chi R x * chi R y := by
  simp [chi, map_mul]

theorem chi_sq {x : K} (hx : x ≠ 0) : chi R x ^ 2 = 1 := by
  rw [chi, ← Int.cast_pow, quadraticChar_sq_one hx, Int.cast_one]

theorem chi_neg (hq : q % 4 = 1) (x : K) : chi R (-x) = chi R x := by
  have hn : quadraticChar K (-1) = 1 :=
    (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
      (FiniteField.isSquare_neg_one_iff.mpr (by omega))
  rw [← neg_one_mul, chi_mul, chi, hn, Int.cast_one, one_mul]

theorem chi_sub (hq : q % 4 = 1) (x y : K) : chi R (x - y) = chi R (y - x) := by
  rw [← neg_sub, chi_neg hq]

theorem sum_chi (hq : q % 4 = 1) : ∑ x : K, chi R x = 0 := by
  simp only [chi, ← Int.cast_sum, quadraticChar_sum_zero
    (ringChar_ne_two_of_card_mod_two (K := K) (by omega)), Int.cast_zero]

theorem pair (hq : q % 4 = 1) (x y : K) :
    ∑ z, chi R (x - z) * chi R (y - z) =
      (if x = y then (q : R) else 0) - 1 := by
  simp only [← chi_mul]
  simp only [chi, ← Int.cast_sum, sum_quadraticChar_mul_sub_eq
    (ringChar_ne_two_of_card_mod_two (K := K) (by omega))]
  split <;> simp

/-- The conference sum with the minus sign from compact cohomology. -/
def H (b : R) (F : K → R) (t : K) : R := -b * ∑ x, chi R (t - x) * F x

def spike (a : K) (u : R) (x : K) : R := if x = a then u else 0

/-- The value at the branch point is explicit. -/
def mask (a : K) (F : K → R) (u : R) (x : K) : R :=
  chi R (x - a) * F x + spike a u x

@[simp] theorem mask_self (a : K) (F : K → R) (u : R) : mask a F u a = u := by
  simp [mask, spike]

@[simp] theorem mask_zero (a : K) (F : K → R) (x : K) :
    mask a F 0 x = chi R (x - a) * F x := by simp [mask, spike]

theorem H_add (b : R) (F G : K → R) : H b (F + G) = H b F + H b G := by
  funext t
  simp [H, mul_add, sum_add_distrib]

theorem H_const (hq : q % 4 = 1) (b u : R) : H b (fun _ : K => u) = 0 := by
  funext t
  have he : ∑ x : K, chi R (t - x) = 0 :=
    (Equiv.sum_comp (Equiv.subLeft t) (chi R)).trans (sum_chi hq)
  simp [H, ← sum_mul, he]

theorem H_spike (b : R) (a : K) (u : R) (t : K) :
    H b (spike a u) t = -b * chi R (t - a) * u := by
  simp [H, spike, mul_ite, mul_assoc]

theorem H_mask (b : R) (a : K) (F : K → R) (u : R) (t : K) :
    H b (mask a F u) t = H b (mask a F 0) t - b * chi R (t - a) * u := by
  have he : mask a F u = mask a F 0 + spike a u := by
    funext x
    rw [Pi.add_apply, mask_zero]
    rfl
  rw [he, H_add, Pi.add_apply, H_spike]
  ring

theorem H_H (hq : q % 4 = 1) {b : R} (hb : b ^ 2 * q = 1) (F : K → R) (t : K) :
    H b (H b F) t = F t - b ^ 2 * ∑ x, F x := by
  have aux (x : K) : (∑ z, chi R (t - z) * chi R (z - x)) =
      (if x = t then (q : R) else 0) - 1 := by
    simp_rw [chi_sub hq _ x]
    simp only [pair hq, eq_comm (a := t) (b := x)]
  simp only [H, mul_left_comm (chi R _) (-b), ← mul_sum]
  simp only [Finset.mul_sum _ _ (chi R _), ← mul_assoc (chi R _)]
  rw [sum_comm]
  simp only [← sum_mul, aux, sub_mul, ite_mul, zero_mul, one_mul, sum_sub_distrib,
    sum_ite_eq', mem_univ, ↓reduceIte]
  linear_combination F t * hb

theorem H_chi (hq : q % 4 = 1) (b : R) {t : K} (ht : t ≠ 0) :
    H b (chi R) t = b := by
  have he : ∑ z, chi R (t - z) * chi R z = -1 := by
    simpa [ht, chi_neg hq] using pair (R := R) hq t 0
  rw [H, he]
  ring

/-- The unnormalized kernel before deleting the input at zero. -/
def kernel (R : Type*) [Field R] (t x : K) : R :=
  chi R (x - t) * ∑ z, chi R (z * (z - x) * (z - t))

def signed (R : Type*) [Field R] (y : K) : R :=
  chi R (1 - y) * (legendreTraceSum K y : R)

theorem kernel_eq_signed (t : K) {x : K} (hx : x ≠ 0) :
    kernel R t x = signed R (t / x) := by
  rw [kernel, signed, legendreTraceSum, Int.cast_sum,
    ← Equiv.sum_comp (Equiv.mulLeft₀ x hx) (fun z => chi R (z * (z - x) * (z - t))),
    mul_sum, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  change chi R (x - t) * chi R (x * y * (x * y - x) * (x * y - t)) =
    chi R (1 - t / x) * chi R (y * (y - 1) * (y - t / x))
  rw [← chi_mul, ← chi_mul, show (x - t) * (x * y * (x * y - x) * (x * y - t)) =
    (x ^ 2) ^ 2 * ((1 - t / x) * (y * (y - 1) * (y - t / x))) by
      field_simp, chi_mul, chi, quadraticChar_sq_one' (pow_ne_zero 2 hx), Int.cast_one, one_mul]


private theorem complementary (hq : q % 4 = 1) (a : K) :
    ∑ z, chi R z ^ 2 * chi R (z - a) = -chi R a := by
  rw [← add_sum_erase _ _ (mem_univ (0 : K)), chi_zero, zero_pow (by decide : 2 ≠ 0),
    zero_mul, zero_add]
  have e : ∑ z, chi R (z - a) = 0 :=
    (Equiv.sum_comp (Equiv.subRight a) (chi R)).trans (sum_chi hq)
  refine (sum_congr rfl (g := fun x => chi R (x - a)) ?_).trans ?_
  · intro x hx
    rw [chi_sq (mem_erase.mp hx).1, one_mul]
  · rw [sum_erase_eq_sub (mem_univ _), e, zero_sub, zero_sub, chi_neg hq]

theorem kernel_zero (hq : q % 4 = 1) {t : K} (ht : t ≠ 0) : kernel R t 0 = -1 := by
  simp only [kernel, zero_sub, chi_neg hq, sub_zero, chi_mul]
  simp only [← sq, complementary hq, mul_neg, chi_sq ht]

theorem H_second_spike (hq : q % 4 = 1) (b : R) (t : K) (u : R) :
    H b (mask 0 (H b (spike t u)) 0) t = -b ^ 2 * chi R t * u := by
  have he (x : K) : chi R (t - x) * (chi R (x - 0) * (-b * chi R (x - t) * u)) =
      (-b * u) * (chi R (x - t) ^ 2 * chi R x) := by
    rw [chi_sub hq t x, sub_zero]
    ring
  rw [H]
  have hs : ∑ x : K, chi R (x - t) ^ 2 * chi R x = -chi R t := by
    rw [← Equiv.sum_comp (Equiv.addRight t) (fun x => chi R (x - t) ^ 2 * chi R x)]
    simpa [sub_neg_eq_add, chi_neg hq] using complementary (R := R) hq (-t)
  simp only [mask_zero, H_spike, he, ← mul_sum, hs]
  ring

/-- All inputs, before the deletion at zero. -/
theorem H_twice (hq : q % 4 = 1) (b : R) (F : K → R) (t : K) :
    H b (mask 0 (H b (mask t F 0)) 0) t = b ^ 2 * ∑ x, kernel R t x * F x := by
  simp only [H, mask_zero, sub_zero, mul_left_comm (chi R _) (-b), ← mul_sum]
  simp only [Finset.mul_sum _ _ (chi R _)]
  rw [sum_comm]
  have he (x z : K) :
      chi R (t - z) * (chi R z * (chi R (z - x) * (chi R (x - t) * F x))) =
      chi R (x - t) * chi R (z * (z - x) * (z - t)) * F x := by
    rw [chi_sub hq t z, chi_mul, chi_mul]
    ring
  simp only [he, ← sum_mul, ← mul_sum, kernel]
  ring

/-- Signed Legendre convolution. The value of the input at zero is ignored. -/
def C (b : R) (F : K → R) (t : K) :=
  b ^ 2 * ∑ x ∈ univ.erase (0 : K), signed R (t / x) * F x

theorem C_eq_H (hq : q % 4 = 1) (b : R) (F : K → R) {t : K} (ht : t ≠ 0) :
    C b F t = H b (mask 0 (H b (mask t F 0)) 0) t + b ^ 2 * F 0 := by
  rw [C, H_twice hq, ← add_sum_erase _ _ (mem_univ (0 : K)), kernel_zero hq ht]
  have he : ∑ x ∈ univ.erase (0 : K), kernel R t x * F x =
      ∑ x ∈ univ.erase (0 : K), signed R (t / x) * F x :=
    sum_congr rfl fun x hx => by rw [kernel_eq_signed _ (mem_erase.mp hx).1]
  rw [he]
  ring

theorem H_mask_shift (hq : q % 4 = 1) (b : R) (G : K → R) (c : R)
    {t : K} (ht : t ≠ 0) :
    H b (mask 0 (G + fun _ => c) 0) t = H b (mask 0 G 0) t + b * c := by
  have he : mask 0 (G + fun _ => c) 0 = mask 0 G 0 + (fun x => chi R x * c) := by
    funext x
    simp [mul_add]
  rw [he, H_add, Pi.add_apply, add_right_inj]
  have hmul : H b (fun x => chi R x * c) t = H b (chi R) t * c := by
    simp only [H, ← mul_assoc, ← sum_mul]
  rw [hmul, H_chi hq b ht]

/-- The two changes of value and both constant terms, without any asymptotic error.
Here the inner mask has value u at t and the outer mask has value v at zero. -/
theorem C_boundary (hq : q % 4 = 1) {t : K} (ht : t ≠ 0) (b : R) (F G : K → R)
    (u v a d p : R) (h₁ : H b (mask t F u) = G + fun _ => b * a)
    (h₂ : H b (mask 0 G v) t = p + b * d) :
    C b F t = p + b * d + b ^ 2 * a +
      b * chi R t * v + b ^ 2 * F 0 + b ^ 2 * chi R t * u := by
  have he : mask t F u = mask t F 0 + spike t u := by
    funext x
    rw [Pi.add_apply, mask_zero]
    rfl
  have hadd (A B : K → R) : mask 0 (A + B) 0 = mask 0 A 0 + mask 0 B 0 := by
    funext x
    simp [mul_add]
  have h := congrArg (fun f => H b (mask 0 f 0) t) h₁
  simp only [H_mask_shift hq b G _ ht] at h
  simp only [he, H_add, hadd, Pi.add_apply, H_second_spike hq] at h
  rw [H_mask, sub_zero] at h₂
  rw [C_eq_H hq b F ht]
  linear_combination h + h₂



theorem units_sum (f : K → R) :
    ∑ x : Kˣ, f x = ∑ x ∈ univ.erase (0 : K), f x := by
  refine sum_bij (fun x _ => x.val) (fun x _ => mem_erase.mpr ⟨x.ne_zero, mem_univ _⟩)
    (fun _ _ _ _ h => Units.ext h) ?_ (fun _ _ => rfl)
  exact fun x hx => ⟨Units.mk0 x (mem_erase.mp hx).1, mem_univ _, rfl⟩

theorem C_units (b : R) (F : K → R) (t : Kˣ) :
    C b F t = ∑ x : Kˣ, F x * (b ^ 2 * signed R (↑(t * x⁻¹) : K)) := by
  rw [C, ← units_sum, mul_sum]
  apply sum_congr rfl
  intro x _
  rw [Units.val_mul, Units.val_inv_eq_inv_val, div_eq_mul_inv]
  ring

theorem multiplier (hq : q % 4 = 1) (η : MulChar K ℂ) :
    (∑ t : Kˣ, η t * ((q : ℂ)⁻¹ * signed ℂ (t : K))) = mellinSignedSum K hq η := by
  rw [units_sum (fun x => η x * ((q : ℂ)⁻¹ * signed ℂ x)), mellinSignedSum,
    sum_erase_eq_sub (mem_erase.mpr ⟨one_ne_zero, mem_univ _⟩)]
  simp only [sub_self, quadraticChar_zero, Int.cast_zero, mul_zero, zero_mul, sub_zero]
  rw [mul_sum]
  apply sum_congr rfl
  intro t _
  rw [signed, legendreTraceSum, Int.cast_sum, chi]
  ring

/-- The coefficient agrees with the frozen signed sum at every character. -/
theorem C_transform (hq : q % 4 = 1) (η : MulChar K ℂ) {b : ℂ} (hb : b ^ 2 = (q : ℂ)⁻¹)
    (F : K → ℂ) :
    ∑ t : Kˣ, η t * C b F t = (∑ x : Kˣ, η x * F x) * mellinSignedSum K hq η := by
  simp only [C_units, hb, ← multiplier hq η, Finset.mul_sum _ _ (η _)]
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulRight x) _ _ fun y => ?_
  rw [show Equiv.mulRight x y = y * x from rfl, mul_inv_cancel_right, Units.val_mul, map_mul]
  ring


end

end Paley.Arithmetic.MellinByConference
