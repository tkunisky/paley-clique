/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCube
import Mathlib.Tactic

/-!
# All boundary terms of the three transforms

The input at zero is omitted.
A change at the evaluation point contributes the unsigned cubic Jacobi sum at one.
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

theorem J_erase (b : R) (F : K → R) (t : K) :
    J b (fun x ↦ chi R x * F x) t = H b F t + b * chi R t * F 0 := by
  have he : mask 0 (fun x ↦ chi R x * F x) 0 = F - spike 0 (F 0) := by
    funext x
    by_cases hx : x = 0
    · simp [hx, spike]
    simp [spike, hx, ← mul_assoc, ← sq, chi_sq hx]
  rw [J, he, H_sub, Pi.sub_apply, H_spike, sub_zero]
  ring

theorem J_modes (hq : q % 4 = 1) (b : R) (F G : K → R) (a d : R)
    (he : ∀ x, x ≠ 0 → F x = G x + a + chi R x * d) {t : K} (ht : t ≠ 0) :
    J b F t = J b G t + b * a + b * chi R t * d := by
  have e : J b F t = J b ((G + fun _ ↦ a) + fun x ↦ chi R x * d) t := by
    rw [J, J]
    refine congrArg (fun g : K → R ↦ H b g t) ?_
    funext x
    by_cases hx : x = 0
    · simp [hx]
    simp only [mask_zero, he x hx, Pi.add_apply]
  have hadd (X Y : K → R) : J b (X + Y) = J b X + J b Y := by
    have hm : mask 0 (X + Y) 0 = mask 0 X 0 + mask 0 Y 0 := by funext x; simp [mul_add]
    rw [J, hm, H_add]
    rfl
  rw [e, hadd, Pi.add_apply, J_shift hq _ _ _ ht, J_erase b (fun _ ↦ d), H_const hq,
    Pi.zero_apply, zero_add]

theorem cube_at (hq : q % 4 = 1) {t : K} (ht : t ≠ 0) (b : R) (F : K → R) (u : R) :
    J b (J b (J b (fun x ↦ chi R x * mask t F u x))) t =
      cubeRaw b F t - b ^ 3 * cubeSum R (1 : K) * chi R t * u := by
  let a := Units.mk0 t ht
  rw [show t = a.val from rfl]
  rw [J_three hq, convolve, cubeRaw, ← units_sum, mul_sum]
  have e (x : Kˣ) : chi R x.val * mask a.val F u x.val *
      (-(b ^ 3) * cubeSum R (a * x⁻¹).val) =
      -(b ^ 3) * (cubeSign R (a.val / x.val) * F x.val) -
      (if x = a then b ^ 3 * cubeSum R (1 : K) * chi R a.val * u else 0) := by
    rw [cubeSign]
    split
    · subst x
      rw [mask_self, mul_inv_cancel, Units.val_one, div_self a.ne_zero, sub_self, chi_zero]
      ring
    rename_i h
    have hh : x.val ≠ a.val := fun he ↦ h (Units.ext he)
    have hχ : chi R x.val * chi R (x.val - a.val) = chi R (1 - a.val / x.val) := by
      rw [← chi_mul, show x.val * (x.val - a.val) = (1 - a.val / x.val) * x.val ^ 2 by
        have := x.ne_zero
        field_simp, chi_mul, chi, chi]
      simp [quadraticChar_sq_one' x.ne_zero]
    rw [mask, spike, ite_eq_right hh, add_zero, ← mul_assoc (chi R x.val), hχ,
      Units.val_mul,
      Units.val_inv_eq_inv_val, div_eq_mul_inv]
    ring
  simp only [e, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]

theorem cube_boundary (hq : q % 4 = 1) {t : K} (ht : t ≠ 0) (b : R) (F G P : K → R)
    (u v w a d e r : R) (h₁ : H b (mask t F u) = G + fun _ ↦ b * a)
    (h₂ : H b (mask 0 G v) = P + fun _ ↦ b * d)
    (h₃ : H b (mask 0 P w) t = r + b * e) :
    cubeRaw b F t = r + b * e + b ^ 2 * d + b ^ 3 * a +
      b * chi R t * w + b ^ 2 * chi R t * v + b ^ 3 * F 0 +
      b ^ 3 * cubeSum R (1 : K) * chi R t * u := by
  let X := fun x ↦ chi R x * mask t F u x
  have e₁ (x : K) (_ : x ≠ 0) : J b X x =
      G x + b * a + chi R x * (b * (chi R t * F 0)) := by
    have hz : mask t F u 0 = chi R t * F 0 := by
      simp [mask, spike, Ne.symm ht, chi_neg hq]
    rw [J_erase b (mask t F u), h₁, hz, Pi.add_apply, mul_comm b (chi R x), mul_assoc]
  have e₂ (x : K) (hx : x ≠ 0) : J b (J b X) x =
      P x + (b * d + b ^ 2 * a) + chi R x * (b * v + b ^ 2 * chi R t * F 0) := by
    rw [J_modes hq _ _ _ _ _ e₁ hx, J_of_H b G P _ _ h₂]
    ring
  have h := J_modes hq b _ _ _ _ e₂ ht
  unfold X at h
  rw [cube_at hq ht, mul_comm b (chi R t)] at h
  rw [H_mask, sub_zero] at h₃
  change J b P t - _ = _ at h₃
  linear_combination h + h₃ + b ^ 3 * F 0 * chi_sq (R := R) ht

def cubeMultiplier (b : R) (y : Kˣ) : R :=
  -(b ^ 3) * cubeSign R y.val - if y = 1 then b else 0

theorem cubeAct_units (b : R) (F : K → R) (t : Kˣ) :
    cubeAct b F t.val = convolve (cubeMultiplier b) F t := by
  rw [cubeAct, cubeRaw_units, convolve, convolve]
  simp only [cubeMultiplier, mul_sub, sum_sub_distrib, mul_ite, mul_zero,
    mul_inv_eq_one, sum_ite_eq, mem_univ, ite_true, mul_comm (F t.val) b]

theorem J_cubeAct (b : R) (F : K → R) {t : K} (ht : t ≠ 0) :
    J b (cubeAct b F) t = cubeAct b (J b F) t :=
  convolve_comm (A := J b) (B := cubeAct b)
    (a := fun y : Kˣ ↦ -b * chi R (y.val - 1))
    (b := cubeMultiplier b) (J_units b) (cubeAct_units b) F (Units.mk0 t ht)

theorem cubeAct_shift (b : R) (F G : K → R) {a d : R}
    (he : ∀ x, x ≠ 0 → F x = G x + a + chi R x * d) :
    ∃ a' d' : R, ∀ x, x ≠ 0 → cubeAct b F x = cubeAct b G x + a' + chi R x * d' := by
  let g : Kˣ → R := cubeMultiplier b
  refine ⟨(∑ y, g y) * a, (∑ y, chi R y.val * g y) * d, fun x hx ↦ ?_⟩
  exact (cubeAct_units b F (Units.mk0 x hx)).trans
    ((convolve_shift g F G he (Units.mk0 x hx)).trans (by
      rw [show cubeAct b G x = convolve g G (Units.mk0 x hx) from
        cubeAct_units b G (Units.mk0 x hx)]
      rfl))

theorem cubeAct_J_extend (ι : R →+* ℂ) (hq : q % 4 = 1) {b : R} (hb : b ^ 2 * q = 1)
    (F F' G : K → R) (S T : Finset K) (c a d u v : R)
    (hF : ∀ x, x ≠ 0 → J b F x = F' x + a + chi R x * d)
    (hs : ∀ x ∉ S, x ≠ 0 → cubeAct b F x = G x + c)
    (ht : ∀ x ∉ T, x ≠ 0 → cubeAct b F' x = J b G x + u + chi R x * v)
    (hsize : (2 * T.card + 3) * (S.card + 2) < q) :
    ∀ x, x ≠ 0 → cubeAct b F x = G x + c := by
  obtain ⟨a', d', he⟩ := cubeAct_shift b _ _ hF
  refine J_extend ι hq hb (cubeAct b F) (G + fun _ ↦ c) S T (u + a' - b * c)
    (v + d') hs ?_ hsize
  intro x hx hn
  rw [J_shift hq b G c hn, J_cubeAct b F hn, he x hn, ht x hx hn]
  ring

end

end Paley.Arithmetic.MellinByConference
