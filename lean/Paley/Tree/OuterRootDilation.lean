/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cubic Outer-Root Dilation Law and Scalar Resolvent Tests (`thm:linear`–`thm:semi`)

Implements the exact algebraic, trigonometric, and numerical components of Sections 10–13
(the manuscript ):
- `cheb_cubic_T_eq_on_cos`, `cheb_cubic_mul_T_eq_on_cos`: exact Chebyshev-cubic fiber identities
 `2 T_j((t³ - 3 t)/2) = U_{3j}(t/2) - U_{3j-2}(t/2)` and
 `2 t T_j((t³ - 3 t)/2) = U_{3j+1}(t/2) - U_{3j-3}(t/2)` .
- `cubic_outer_root_var_increase`: Vieta identity `(x - r₁)(r₃ - x) = 3(1 - x²)` for the middle
 root `x` of `t³ - 3 t = w`.
- `integral_outer_root_var_increase`: exact integral evaluation giving
 `𝔼[Z²] = 1 + 9 √3 / (4 π)` for the outer-root law `ν` (`thm:dilation`).
- `outer_root_second_moment_lt`: `1 + 9 √3 / (4 π) < 1.497²` (`thm:dilation`, ).
- `bounded_symmetric_resolvent_le_one`, `refined_resolvent_le_one`: exact scalar resolvent tests
 for Corollary 11.3 (`cor:matrix`, ) and Theorem 11.5 (`thm:refined`, ).
- `linear_forcing_margin_gt`, `dilation_forcing_margin_gt`, `semicircle_forcing_margin_gt`: exact
 rational forcing-margin verifications for `thm:linear`, `thm:dilation`, and `thm:semi`.
-/

open MeasureTheory intervalIntegral Polynomial

public section

namespace Paley.Tree

section CubicChebyshevIdentities

/-- Auxiliary trigonometric identity for `w(2 cos θ) = 2 cos (3 θ)`. -/
lemma cubic_two_cos (θ : ℝ) :
    (2 * Real.cos θ) ^ 3 - 3 * (2 * Real.cos θ) = 2 * Real.cos (3 * θ) := by
  have h3 := Real.cos_three_mul θ
  linear_combination -2 * h3

/-- Trigonometric form of the first cubic-fiber Chebyshev identity :
`2 cos(3 j θ) sin θ = sin((3 j + 1) θ) - sin((3 j - 1) θ)`. -/
theorem trig_cubic_T_eq (j : ℕ) (θ : ℝ) :
    2 * Real.cos (3 * (j : ℝ) * θ) * Real.sin θ =
      Real.sin ((3 * (j : ℝ) + 1) * θ) - Real.sin ((3 * (j : ℝ) - 1) * θ) := by
  have h1 := Real.sin_add (3 * (j : ℝ) * θ) θ
  have h2 := Real.sin_sub (3 * (j : ℝ) * θ) θ
  rw [show (3 * (j : ℝ) + 1) * θ = 3 * (j : ℝ) * θ + θ by ring,
    show (3 * (j : ℝ) - 1) * θ = 3 * (j : ℝ) * θ - θ by ring, h1, h2]
  ring

/-- Trigonometric form of the second cubic-fiber Chebyshev identity :
`4 cos θ cos(3 j θ) sin θ = sin((3 j + 2) θ) - sin((3 j - 2) θ)`. -/
theorem trig_cubic_mul_T_eq (j : ℕ) (θ : ℝ) :
    2 * (2 * Real.cos θ) * Real.cos (3 * (j : ℝ) * θ) * Real.sin θ =
      Real.sin ((3 * (j : ℝ) + 2) * θ) - Real.sin ((3 * (j : ℝ) - 2) * θ) := by
  have h1 := Real.sin_add (3 * (j : ℝ) * θ) (2 * θ)
  have h2 := Real.sin_sub (3 * (j : ℝ) * θ) (2 * θ)
  have hs2 := Real.sin_two_mul θ
  rw [show (3 * (j : ℝ) + 2) * θ = 3 * (j : ℝ) * θ + 2 * θ by ring,
    show (3 * (j : ℝ) - 2) * θ = 3 * (j : ℝ) * θ - 2 * θ by ring, h1, h2, hs2]
  ring

private lemma chebT_cos (θ : ℝ) : ∀ k : ℕ,
    (Chebyshev.T ℝ (k : ℤ)).eval (Real.cos θ) = Real.cos ((k : ℝ) * θ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [Chebyshev.T_zero]
    | 1 => simp [Chebyshev.T_one]
    | n + 2 =>
      rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring, Chebyshev.T_add_two]
      simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
      have h1 := ih (n + 1) (by omega)
      have h0 := ih n (by omega)
      rw [show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, h1, h0]
      have hadd := Real.cos_add (((n + 1 : ℕ) : ℝ) * θ) θ
      have hsub := Real.cos_sub (((n + 1 : ℕ) : ℝ) * θ) θ
      have heq1 : ((n + 1 : ℕ) : ℝ) * θ + θ = ((n + 2 : ℕ) : ℝ) * θ := by push_cast; ring
      have heq2 : ((n + 1 : ℕ) : ℝ) * θ - θ = (n : ℝ) * θ := by push_cast; ring
      rw [heq1] at hadd; rw [heq2] at hsub
      linarith

private lemma chebU_cos_mul_sin (θ : ℝ) : ∀ k : ℕ,
    (Chebyshev.U ℝ (k : ℤ)).eval (Real.cos θ) * Real.sin θ =
      Real.sin (((k : ℝ) + 1) * θ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [Chebyshev.U_zero]
    | 1 =>
      simp only [Nat.cast_one, Chebyshev.U_one, eval_mul, eval_ofNat, eval_X]
      rw [show (1 + 1 : ℝ) * θ = 2 * θ by ring, Real.sin_two_mul]; ring
    | n + 2 =>
      rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring, Chebyshev.U_add_two]
      simp only [eval_sub, eval_mul, eval_ofNat, eval_X, sub_mul]
      have h1 := ih (n + 1) (by omega)
      have h0 := ih n (by omega)
      rw [show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring]
      have hmul : 2 * Real.cos θ * (Chebyshev.U ℝ ((n + 1 : ℕ) : ℤ)).eval (Real.cos θ) *
          Real.sin θ = 2 * Real.cos θ * Real.sin ((((n + 1 : ℕ) : ℝ) + 1) * θ) := by
        rw [mul_assoc, h1]
      rw [hmul, h0]
      have hadd := Real.sin_add ((((n + 1 : ℕ) : ℝ) + 1) * θ) θ
      have hsub := Real.sin_sub ((((n + 1 : ℕ) : ℝ) + 1) * θ) θ
      have heq1 : (((n + 1 : ℕ) : ℝ) + 1) * θ + θ = (((n + 2 : ℕ) : ℝ) + 1) * θ := by
        push_cast; ring
      have heq2 : (((n + 1 : ℕ) : ℝ) + 1) * θ - θ = ((n : ℝ) + 1) * θ := by push_cast; ring
      rw [heq1] at hadd; rw [heq2] at hsub
      linarith

/-- Polynomial form of the first cubic-fiber Chebyshev identity :
for all `j ≥ 1`, `2 T_j((t³ - 3 t)/2) = U_{3j}(t/2) - U_{3j-2}(t/2)` on `[-2, 2]`. -/
theorem cheb_cubic_T_eq_on_cos {j : ℕ} (hj : 1 ≤ j) (θ : ℝ) :
    let t := 2 * Real.cos θ
    2 * (Chebyshev.T ℝ (j : ℤ)).eval ((t ^ 3 - 3 * t) / 2) =
      (Chebyshev.U ℝ ((3 * j : ℕ) : ℤ)).eval (t / 2) -
        (Chebyshev.U ℝ ((3 * j - 2 : ℕ) : ℤ)).eval (t / 2) := by
  intro t
  have hw : (t ^ 3 - 3 * t) / 2 = Real.cos (3 * θ) := by
    dsimp only [t]; rw [cubic_two_cos]; ring
  have ht2 : t / 2 = Real.cos θ := by dsimp only [t]; ring
  rw [hw, ht2]
  have hT : (Chebyshev.T ℝ (j : ℤ)).eval (Real.cos (3 * θ)) = Real.cos (3 * (j : ℝ) * θ) := by
    have h := chebT_cos (3 * θ) j
    simpa only [show ((j : ℕ) : ℝ) * (3 * θ) = 3 * (j : ℝ) * θ by ring] using h
  rw [hT]
  by_cases hsin : Real.sin θ = 0
  · have hcos2 : Real.cos θ ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    have hcos_cases : Real.cos θ = 1 ∨ Real.cos θ = -1 := by
      have : (Real.cos θ - 1) * (Real.cos θ + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · left; linarith
      · right; linarith
    have hnegpow : ∀ n : ℕ, (((n : ℤ).negOnePow : ℤ) : ℝ) = (-1 : ℝ) ^ n := fun n => by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ, Int.negOnePow_succ]
        simp only [Units.val_neg, Int.cast_neg, ih, pow_succ]
        ring
    have hT_cos3 : Real.cos (3 * (j : ℝ) * θ) = Real.cos θ ^ (3 * j) := by
      rcases hcos_cases with hc | hc
      · have h3 : Real.cos (3 * θ) = 1 := by
          have := cubic_two_cos θ; rw [hc] at this; linarith
        rw [← hT, h3, hc, Chebyshev.T_eval_one, one_pow]
      · have h3 : Real.cos (3 * θ) = -1 := by
          have := cubic_two_cos θ; rw [hc] at this; linarith
        rw [← hT, h3, hc, Chebyshev.T_eval_neg_one, hnegpow]
        rw [show (3 * j : ℕ) = 2 * j + j by omega, pow_add, pow_mul]
        norm_num
    rw [hT_cos3]
    rcases hcos_cases with hc | hc
    · rw [hc, Chebyshev.U_eval_one, Chebyshev.U_eval_one, one_pow]
      simp only [Int.cast_natCast]
      rw [Nat.cast_sub (by omega : 2 ≤ 3 * j)]; push_cast; ring
    · rw [hc, Chebyshev.U_eval_neg_one, Chebyshev.U_eval_neg_one, hnegpow, hnegpow]
      simp only [Int.cast_natCast]
      have hsub : 3 * j = (3 * j - 2) + 2 := by omega
      have hpow : (-1 : ℝ) ^ (3 * j) = (-1 : ℝ) ^ (3 * j - 2) := by
        conv_lhs => rw [hsub, pow_add]; norm_num
      rw [hpow, Nat.cast_sub (by omega : 2 ≤ 3 * j)]; push_cast; ring
  · have hU1 : (Chebyshev.U ℝ ((3 * j : ℕ) : ℤ)).eval (Real.cos θ) * Real.sin θ =
        Real.sin ((3 * (j : ℝ) + 1) * θ) := by
      have h := chebU_cos_mul_sin θ (3 * j)
      have heq : (((3 * j : ℕ) : ℝ) + 1) * θ = (3 * (j : ℝ) + 1) * θ := by push_cast; ring
      rw [heq] at h; exact h
    have hU2 : (Chebyshev.U ℝ ((3 * j - 2 : ℕ) : ℤ)).eval (Real.cos θ) * Real.sin θ =
        Real.sin ((3 * (j : ℝ) - 1) * θ) := by
      have h := chebU_cos_mul_sin θ (3 * j - 2)
      have heq : (((3 * j - 2 : ℕ) : ℝ) + 1) * θ = (3 * (j : ℝ) - 1) * θ := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [heq] at h; exact h
    apply mul_right_cancel₀ hsin
    rw [sub_mul, hU1, hU2]
    exact trig_cubic_T_eq j θ

/-- Polynomial form of the second cubic-fiber Chebyshev identity :
for all `j ≥ 1`, `2 t T_j((t³ - 3 t)/2) = U_{3j+1}(t/2) - U_{3j-3}(t/2)` on `[-2, 2]`. -/
theorem cheb_cubic_mul_T_eq_on_cos {j : ℕ} (hj : 1 ≤ j) (θ : ℝ) :
    let t := 2 * Real.cos θ
    2 * t * (Chebyshev.T ℝ (j : ℤ)).eval ((t ^ 3 - 3 * t) / 2) =
      (Chebyshev.U ℝ ((3 * j + 1 : ℕ) : ℤ)).eval (t / 2) -
        (Chebyshev.U ℝ ((3 * j - 3 : ℕ) : ℤ)).eval (t / 2) := by
  intro t
  have hw : (t ^ 3 - 3 * t) / 2 = Real.cos (3 * θ) := by
    dsimp only [t]; rw [cubic_two_cos]; ring
  have ht2 : t / 2 = Real.cos θ := by dsimp only [t]; ring
  rw [hw, ht2]
  have hT : (Chebyshev.T ℝ (j : ℤ)).eval (Real.cos (3 * θ)) = Real.cos (3 * (j : ℝ) * θ) := by
    have h := chebT_cos (3 * θ) j
    simpa only [show ((j : ℕ) : ℝ) * (3 * θ) = 3 * (j : ℝ) * θ by ring] using h
  rw [hT]
  by_cases hsin : Real.sin θ = 0
  · have hcos2 : Real.cos θ ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    have hcos_cases : Real.cos θ = 1 ∨ Real.cos θ = -1 := by
      have : (Real.cos θ - 1) * (Real.cos θ + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · left; linarith
      · right; linarith
    have hnegpow : ∀ n : ℕ, (((n : ℤ).negOnePow : ℤ) : ℝ) = (-1 : ℝ) ^ n := fun n => by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ, Int.negOnePow_succ]
        simp only [Units.val_neg, Int.cast_neg, ih, pow_succ]
        ring
    have hT_cos3 : Real.cos (3 * (j : ℝ) * θ) = Real.cos θ ^ (3 * j) := by
      rcases hcos_cases with hc | hc
      · have h3 : Real.cos (3 * θ) = 1 := by
          have := cubic_two_cos θ; rw [hc] at this; linarith
        rw [← hT, h3, hc, Chebyshev.T_eval_one, one_pow]
      · have h3 : Real.cos (3 * θ) = -1 := by
          have := cubic_two_cos θ; rw [hc] at this; linarith
        rw [← hT, h3, hc, Chebyshev.T_eval_neg_one, hnegpow]
        rw [show (3 * j : ℕ) = 2 * j + j by omega, pow_add, pow_mul]
        norm_num
    rw [hT_cos3]
    rcases hcos_cases with hc | hc
    · dsimp only [t]
      rw [hc, Chebyshev.U_eval_one, Chebyshev.U_eval_one, one_pow]
      simp only [Int.cast_natCast]
      rw [Nat.cast_sub (by omega : 3 ≤ 3 * j)]; push_cast; ring
    · dsimp only [t]
      rw [hc, Chebyshev.U_eval_neg_one, Chebyshev.U_eval_neg_one, hnegpow, hnegpow]
      simp only [Int.cast_natCast]
      have hsub : 3 * j + 1 = (3 * j - 3) + 4 := by omega
      have hpow1 : (-1 : ℝ) ^ (3 * j + 1) = (-1 : ℝ) ^ (3 * j - 3) := by
        conv_lhs => rw [hsub, pow_add]; norm_num
      have hpow2 : (-1 : ℝ) * (-1 : ℝ) ^ (3 * j) = (-1 : ℝ) ^ (3 * j + 1) := by
        rw [pow_succ]; ring
      rw [show 2 * (2 * -1) * (-1 : ℝ) ^ (3 * j) = 4 * ((-1 : ℝ) * (-1 : ℝ) ^ (3 * j)) by ring,
        hpow2, hpow1, Nat.cast_sub (by omega : 3 ≤ 3 * j)]
      push_cast; ring
  · have hU1 : (Chebyshev.U ℝ ((3 * j + 1 : ℕ) : ℤ)).eval (Real.cos θ) * Real.sin θ =
        Real.sin ((3 * (j : ℝ) + 2) * θ) := by
      have h := chebU_cos_mul_sin θ (3 * j + 1)
      have heq : (((3 * j + 1 : ℕ) : ℝ) + 1) * θ = (3 * (j : ℝ) + 2) * θ := by push_cast; ring
      rw [heq] at h; exact h
    have hU2 : (Chebyshev.U ℝ ((3 * j - 3 : ℕ) : ℤ)).eval (Real.cos θ) * Real.sin θ =
        Real.sin ((3 * (j : ℝ) - 2) * θ) := by
      have h := chebU_cos_mul_sin θ (3 * j - 3)
      have heq : (((3 * j - 3 : ℕ) : ℝ) + 1) * θ = (3 * (j : ℝ) - 2) * θ := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [heq] at h; exact h
    apply mul_right_cancel₀ hsin
    rw [sub_mul, hU1, hU2]
    exact trig_cubic_mul_T_eq j θ

end CubicChebyshevIdentities

section OuterRootSecondMoment

/-- Vieta's formula for the conditional variance increase `(x - r₁)(r₃ - x) = 3(1 - x²)` at the
middle root `x` of `t³ - 3 t = w` (`thm:dilation`). -/
theorem cubic_outer_root_var_increase {x r₁ r₃ : ℝ}
    (hsum : r₁ + r₃ = -x) (hprod : r₁ * r₃ = x ^ 2 - 3) :
    (x - r₁) * (r₃ - x) = 3 * (1 - x ^ 2) := by
  linear_combination x * hsum - hprod

/-- Exact second-moment excess integral for the cubic outer-root law `ν` (`thm:dilation`):
`∫_{π/3}^{2π/3} ((4 - (2 cos θ)²)/6) * (3 (1 - (2 cos θ)²)) * (3 / π) dθ = 9 √3 / (4 π)`. -/
theorem integral_outer_root_var_increase :
    ∫ θ in (Real.pi / 3)..(2 * Real.pi / 3),
      ((4 - (2 * Real.cos θ) ^ 2) / 6) * (3 * (1 - (2 * Real.cos θ) ^ 2)) * (3 / Real.pi) =
      9 * Real.sqrt 3 / (4 * Real.pi) := by
  have hcongr : ∀ θ : ℝ,
      ((4 - (2 * Real.cos θ) ^ 2) / 6) * (3 * (1 - (2 * Real.cos θ) ^ 2)) * (3 / Real.pi) =
        (3 / Real.pi) * (Real.cos (4 * θ) - Real.cos (2 * θ)) := fun θ => by
    have h2 := Real.cos_two_mul θ
    have h4 : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
      rw [show 4 * θ = 2 * (2 * θ) by ring]; exact Real.cos_two_mul (2 * θ)
    rw [h4, h2]; ring
  simp_rw [hcongr]
  let F : ℝ → ℝ := fun θ => (3 / Real.pi) * (Real.sin (4 * θ) / 4 - Real.sin (2 * θ) / 2)
  have hderiv : ∀ θ ∈ Set.uIcc (Real.pi / 3) (2 * Real.pi / 3),
      HasDerivAt F ((3 / Real.pi) * (Real.cos (4 * θ) - Real.cos (2 * θ))) θ := fun θ _ => by
    have h4 : HasDerivAt (fun t => Real.sin (4 * t) / 4) (Real.cos (4 * θ)) θ := by
      have hc := (Real.hasDerivAt_sin (4 * θ)).comp θ ((hasDerivAt_id θ).const_mul 4)
      have hdiv := hc.div_const 4
      have hfun : (fun t => Real.sin (4 * t) / 4) =
          (fun x => (Real.sin ∘ HMul.hMul 4) x / 4) := rfl
      rw [hfun]
      convert hdiv using 1; ring
    have h2 : HasDerivAt (fun t => Real.sin (2 * t) / 2) (Real.cos (2 * θ)) θ := by
      have hc := (Real.hasDerivAt_sin (2 * θ)).comp θ ((hasDerivAt_id θ).const_mul 2)
      have hdiv := hc.div_const 2
      have hfun : (fun t => Real.sin (2 * t) / 2) =
          (fun x => (Real.sin ∘ HMul.hMul 2) x / 2) := rfl
      rw [hfun]
      convert hdiv using 1; ring
    exact (h4.sub h2).const_mul (3 / Real.pi)
  have hint : IntervalIntegrable (fun θ => (3 / Real.pi) * (Real.cos (4 * θ) - Real.cos (2 * θ)))
      volume (Real.pi / 3) (2 * Real.pi / 3) :=
    Continuous.intervalIntegrable
      (continuous_const.mul
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).sub
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)))) _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hs_2pi3 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hs_4pi3 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_three]
  have hs_8pi3 : Real.sin (8 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 8 * Real.pi / 3 = 2 * Real.pi / 3 + 2 * Real.pi by ring, Real.sin_add_two_pi, hs_2pi3]
  dsimp only [F]
  rw [show 4 * (2 * Real.pi / 3) = 8 * Real.pi / 3 by ring,
    show 2 * (2 * Real.pi / 3) = 4 * Real.pi / 3 by ring,
    show 4 * (Real.pi / 3) = 4 * Real.pi / 3 by ring,
    show 2 * (Real.pi / 3) = 2 * Real.pi / 3 by ring,
    hs_8pi3, hs_4pi3, hs_2pi3]
  ring

/-- Exact second-moment upper bound in `thm:dilation` :
`1 + 9 √3 / (4 π) < 1.497²`, so `Z / 1.497` has variance `< 1` and radius `2 / 1.497 < √2`. -/
theorem outer_root_dilation_scale_valid :
    1 + 9 * Real.sqrt 3 / (4 * Real.pi) < (1497 / 1000 : ℝ) ^ 2 ∧
      (2 / (1497 / 1000 : ℝ)) ^ 2 ≤ 2 := by
  constructor
  · have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hsqrt3 : Real.sqrt 3 < (17321 / 10000 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hdiv : 9 * Real.sqrt 3 / (4 * Real.pi) < 9 * (17321 / 10000 : ℝ) / (4 * 3.1415) := by
      have h1 : 9 * Real.sqrt 3 / (4 * Real.pi) < 9 * (17321 / 10000 : ℝ) / (4 * Real.pi) :=
        div_lt_div_of_pos_right (by linarith) (by positivity)
      have h2 : 9 * (17321 / 10000 : ℝ) / (4 * Real.pi) <
          9 * (17321 / 10000 : ℝ) / (4 * 3.1415) :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
      exact h1.trans h2
    linarith [hdiv, show (1 : ℝ) + 9 * (17321 / 10000 : ℝ) / (4 * 3.1415) < (1497 / 1000 : ℝ) ^ 2 by
      norm_num]
  · norm_num

end OuterRootSecondMoment

section ScalarResolventTests

/-- Scalar resolvent inequality for Corollary 11.3 (`cor:matrix`):
for a symmetric variable of variance `≤ 1` and radius `R ≤ √2`, with `a = 1 + t²`,
`1 / a * (1 + t² / (a² - R² t²)) ≤ 1`. -/
theorem bounded_symmetric_resolvent_le_one {R t : ℝ} (hR : R ^ 2 ≤ 2) :
    let a := 1 + t ^ 2
    0 < a ^ 2 - R ^ 2 * t ^ 2 ∧ (1 / a) * (1 + t ^ 2 / (a ^ 2 - R ^ 2 * t ^ 2)) ≤ 1 := by
  intro a
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have hden : 1 ≤ a ^ 2 - R ^ 2 * t ^ 2 := by
    have hdiff : a ^ 2 - R ^ 2 * t ^ 2 = 1 + (2 - R ^ 2) * t ^ 2 + t ^ 4 := by dsimp only [a]; ring
    rw [hdiff]
    have h1 : 0 ≤ (2 - R ^ 2) * t ^ 2 := mul_nonneg (by linarith) (sq_nonneg t)
    have h2 : 0 ≤ t ^ 4 := by positivity
    linarith
  have hden_pos : 0 < a ^ 2 - R ^ 2 * t ^ 2 := by linarith
  refine ⟨hden_pos, ?_⟩
  rw [one_div, inv_mul_le_iff₀ ha_pos, mul_one]
  have hfrac : t ^ 2 / (a ^ 2 - R ^ 2 * t ^ 2) ≤ t ^ 2 :=
    div_le_self (sq_nonneg t) hden
  dsimp only [a]
  linarith

/-- Refined scalar resolvent inequality for Theorem 11.5 (`thm:refined`):
for `a = 1 + κ² t² > 2 |t|`, `v ≥ 0`, `m₄ ≥ 0`, if `(κ² a² - v) (a² - 4 t²) ≥ m₄ t²`, then
`(1 / a) * (1 + v t² / a² + m₄ t⁴ / (a² (a² - 4 t²))) ≤ 1`. -/
theorem refined_resolvent_le_one {κ t v m₄ : ℝ} (ha2t : 2 * |t| < 1 + κ ^ 2 * t ^ 2)
    (hcond : m₄ * t ^ 2 ≤
      (κ ^ 2 * (1 + κ ^ 2 * t ^ 2) ^ 2 - v) * ((1 + κ ^ 2 * t ^ 2) ^ 2 - 4 * t ^ 2)) :
    let a := 1 + κ ^ 2 * t ^ 2
    0 < a ^ 2 - 4 * t ^ 2 ∧
      (1 / a) * (1 + v * t ^ 2 / a ^ 2 + m₄ * t ^ 4 / (a ^ 2 * (a ^ 2 - 4 * t ^ 2))) ≤ 1 := by
  intro a
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have hden_pos : 0 < a ^ 2 - 4 * t ^ 2 := by
    have h1 : (2 * |t|) ^ 2 < a ^ 2 := by nlinarith [abs_nonneg t]
    rw [mul_pow, sq_abs] at h1
    linarith
  refine ⟨hden_pos, ?_⟩
  rw [one_div, inv_mul_le_iff₀ ha_pos, mul_one]
  have hgoal : v * t ^ 2 / a ^ 2 + m₄ * t ^ 4 / (a ^ 2 * (a ^ 2 - 4 * t ^ 2)) ≤ κ ^ 2 * t ^ 2 := by
    have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos ha_pos
    have hprod_pos : 0 < a ^ 2 * (a ^ 2 - 4 * t ^ 2) := mul_pos ha2_pos hden_pos
    rw [div_add_div _ _ ha2_pos.ne' hprod_pos.ne']
    rw [div_le_iff₀ (mul_pos ha2_pos hprod_pos)]
    have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
    have hmul := mul_le_mul_of_nonneg_left hcond (mul_nonneg ha2_pos.le ht2_nn)
    nlinarith [hmul]
  dsimp only [a]
  linarith

end ScalarResolventTests

section ForcingMargins

/-- Exact forcing margin for Theorem 10.3 (`thm:linear`):
at `c = 0.68030`, `λ = 0.007389505918`, `z = 0.35211`, `3 c² / 4 + λ c - z > 0.00002314`. -/
theorem linear_forcing_margin_gt :
    let c : ℝ := 68030 / 100000
    let lam : ℝ := 7389505918 / 1000000000000
    let z : ℝ := 35211 / 100000
    (2314 / 100000000 : ℝ) < 3 * c ^ 2 / 4 + lam * c - z := by
  norm_num

/-- Exact forcing margin for Theorem 11.4 (`thm:dilation`):
at `c = 0.66605` with `(γ, η)` divided by `1.497`,
`(3/4 + 2 η / 1.497) c² + (λ + γ / 1.497) c - u > 2.60e-6`. -/
theorem dilation_forcing_margin_gt :
    let c : ℝ := 66605 / 100000
    let lam : ℝ := 18185 / 1000000000000
    let gam : ℝ := 13878429826 / 1000000000000
    let eta : ℝ := 92075206593 / 1000000000000
    let u : ℝ := 393460531394 / 1000000000000
    let s : ℝ := 1497 / 1000
    (26 / 10000000 : ℝ) < (3 / 4 + 2 * (eta / s)) * c ^ 2 + (lam + gam / s) * c - u := by
  norm_num

/-- Exact forcing margin for Theorem 13.2 (`thm:semi`):
at `c = 0.64180` with unrescaled `(γ, η)`, `(3/4 + 2 η) c² + (λ + γ) c - u > 0.00022997`. -/
theorem semicircle_forcing_margin_gt :
    let c : ℝ := 64180 / 100000
    let lam : ℝ := 18185 / 1000000000000
    let gam : ℝ := 13878429826 / 1000000000000
    let eta : ℝ := 92075206593 / 1000000000000
    let u : ℝ := 393460531394 / 1000000000000
    (22997 / 100000000 : ℝ) < (3 / 4 + 2 * eta) * c ^ 2 + (lam + gam) * c - u := by
  norm_num

end ForcingMargins

end Paley.Tree

end
