/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Paley.Frozen.Defs.PaleyCliqueConst

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Semicircle Convolution Law and Exact Rational Certificate for `thm:quartet`

Implements the analytic semicircle-convolution moment & Cauchy-transform calculus and the
exact rational supersolution certificate for Theorem 9.3 (`thm:quartet`,
Table 1 Row 5: `c_* ≤ √(4 * 0.35330 / 3) < 0.68634297`):
- `catalan`, `semicircleSumEvenMoment`: exact rational moments
 `m_{2j} = 4^{-j} ∑_i C(2j, 2i) Cat_i Cat_{j-i}` of `h = (h_0 + h_1) / 2` for two independent
 standard semicircle laws.
- `integral_semicircle_pow_even`, `integral_semicircle_pow_odd`: exact moments of the standard
 semicircle law `√(4 - x²) / (2π) dx` on `[-2, 2]`.
- `semicircleCauchy_le_trunc`: exact truncated-series + geometric-tail upper bound for
 `G_{β h}(x)` on `x > 2 β > 0`.
- `quartet_gStar_bound_zero`, `quartet_gStar_bound_one`, `quartet_cauchy_cert_zero`,
 `quartet_cauchy_cert_one`: exact rational supersolution certificate at `(b, w, u, v) =
 (3541/6250, 0.273776, 0.079524, 0.028936)` verifying `G_{β h}(1 / g_hi + d(√t)) < g_hi - 10⁻⁶`
 at both endpoints `t = 0, 1` with `N = 12` and `N = 16`.
- `quartet_const_lt`: `Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < 68634297 / 100000000`.
-/

open MeasureTheory intervalIntegral

public section

namespace Paley.Quartet

section SemicircleMoments

/-- The `n`-th Catalan number `Cat_n = C(2n, n) / (n + 1)`. -/
@[expose] def catalan (n : ℕ) : ℕ := Nat.choose (2 * n) n / (n + 1)

/-- Exact natural-number numerator `4^j * m_{2j} = ∑_{i=0}^j C(2j, 2i) Cat_i Cat_{j - i}`. -/
@[expose] def semicircleSumEvenNum (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (j + 1), Nat.choose (2 * j) (2 * i) * catalan i * catalan (j - i)

/-- The `2j`-th moment of `h = (h₀ + h₁) / 2` for independent standard semicircle laws:
`m_{2j} = 4^{-j} ∑_{i=0}^j C(2j, 2i) Cat_i Cat_{j - i}`. -/
@[expose] def semicircleSumEvenMoment (j : ℕ) : ℚ :=
  (semicircleSumEvenNum j : ℚ) / (4 ^ j : ℚ)

/-- Standard semicircle density `√(4 - x²) / (2π)` on `[-2, 2]`. -/
@[expose] noncomputable def semicircleDensity (x : ℝ) : ℝ :=
  Real.sqrt (4 - x ^ 2) / (2 * Real.pi)

/-- Cauchy transform `G_{β h}(x) = 𝔼[(x - β (h₀ + h₁) / 2)⁻¹]` for two independent standard
semicircle laws. -/
@[expose] noncomputable def semicircleCauchy (β x : ℝ) : ℝ :=
  ∫ u in (-2 : ℝ)..2,
    (∫ v in (-2 : ℝ)..2, (x - β * ((u + v) / 2))⁻¹ * semicircleDensity v) * semicircleDensity u

lemma catalan_zero : catalan 0 = 1 := rfl

lemma catalan_succ_mul (n : ℕ) :
    (n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
  have hmul : ∀ k : ℕ, (k + 1) * catalan k = Nat.choose (2 * k) k := fun k => by
    have h1 := Nat.choose_succ_right_eq (2 * k) k
    have hsub : 2 * k - k = k := by omega
    rw [hsub] at h1
    have hle : Nat.choose (2 * k) (k + 1) ≤ Nat.choose (2 * k) k := by nlinarith
    have hfact : Nat.choose (2 * k) k =
        (k + 1) * (Nat.choose (2 * k) k - Nat.choose (2 * k) (k + 1)) := by
      have : (k + 1) * (Nat.choose (2 * k) k - Nat.choose (2 * k) (k + 1)) +
          (k + 1) * Nat.choose (2 * k) (k + 1) = (k + 1) * Nat.choose (2 * k) k := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hle]
      nlinarith
    unfold catalan
    rw [hfact, Nat.mul_div_cancel_left _ (Nat.succ_pos k)]
  have h1 := Nat.choose_succ_right_eq (2 * n) n
  have hsub1 : 2 * n - n = n := by omega
  rw [hsub1] at h1
  have hstep1 : (n + 1) * Nat.choose (2 * n + 1) (n + 1) = (2 * n + 1) * Nat.choose (2 * n) n := by
    rw [Nat.choose_succ_succ (2 * n) n]
    nlinarith
  have hsym : Nat.choose (2 * n + 1) (n + 1) = Nat.choose (2 * n + 1) n := by
    have h := Nat.choose_symm (show n ≤ 2 * n + 1 by omega)
    have hs : 2 * n + 1 - n = n + 1 := by omega
    rw [hs] at h; exact h
  have hstep2 : Nat.choose (2 * (n + 1)) (n + 1) = 2 * Nat.choose (2 * n + 1) (n + 1) := by
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.choose_succ_succ, hsym]
    omega
  have hcomb : (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) =
      2 * (2 * n + 1) * Nat.choose (2 * n) n := by
    rw [hstep2]; nlinarith
  rw [← hmul (n + 1), ← hmul n] at hcomb
  nlinarith

lemma semicircleDensity_nonneg (x : ℝ) : 0 ≤ semicircleDensity x := by
  unfold semicircleDensity
  exact div_nonneg (Real.sqrt_nonneg _) (by positivity)

lemma semicircleDensity_neg (x : ℝ) : semicircleDensity (-x) = semicircleDensity x := by
  simp [semicircleDensity]

lemma continuous_semicircleDensity : Continuous semicircleDensity := by
  unfold semicircleDensity
  exact (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).div_const _

/-- Odd moments of the standard semicircle law vanish by symmetry. -/
lemma integral_semicircle_pow_odd (k : ℕ) :
    ∫ x in (-2 : ℝ)..2, x ^ (2 * k + 1) * semicircleDensity x = 0 := by
  have hneg := intervalIntegral.integral_comp_neg
    (f := fun x => x ^ (2 * k + 1) * semicircleDensity x) (a := (-2 : ℝ)) (b := 2)
  have heq : ∫ x in (-2 : ℝ)..2, (-x) ^ (2 * k + 1) * semicircleDensity (-x) =
      -(∫ x in (-2 : ℝ)..2, x ^ (2 * k + 1) * semicircleDensity x) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [semicircleDensity_neg, Odd.neg_pow ⟨k, rfl⟩]; ring
  simp only [neg_neg] at hneg
  linarith

/-- Wallis cosine-power recurrence `∫_0^π cos^{2k+2} θ dθ = ((2k+1)/(2k+2)) ∫_0^π cos^{2k} θ dθ`. -/
private lemma integral_cos_pow_two_succ (k : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * k + 2) =
      ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * k) := by
  -- Integration by parts on `u(θ) = cos^{2k+1} θ`, `v'(θ) = cos θ`, `v(θ) = sin θ`!
  let u : ℝ → ℝ := fun θ => Real.cos θ ^ (2 * k + 1)
  let u' : ℝ → ℝ := fun θ => -((2 * (k : ℝ) + 1) * Real.cos θ ^ (2 * k) * Real.sin θ)
  let v : ℝ → ℝ := fun θ => Real.sin θ
  let v' : ℝ → ℝ := fun θ => Real.cos θ
  have hu : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt u (u' θ) θ := fun θ _ => by
    have h1 := (Real.hasDerivAt_cos θ).pow (2 * k + 1)
    convert h1 using 1
    simp only [u', Nat.add_sub_cancel]; push_cast; ring
  have hv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt v (v' θ) θ := fun θ _ =>
    Real.hasDerivAt_sin θ
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (by
      exact (Continuous.intervalIntegrable (by fun_prop) _ _))
    (by
      exact (Continuous.intervalIntegrable (by fun_prop) _ _))
  have hlhs : ∫ θ in (0 : ℝ)..Real.pi, u θ * v' θ =
      ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * k + 2) := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [u, v', pow_succ]
  have hbd : u Real.pi * v Real.pi - u 0 * v 0 = 0 := by simp [v]
  have hrhs : ∫ θ in (0 : ℝ)..Real.pi, u' θ * v θ =
      -(2 * (k : ℝ) + 1) *
        ((∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * k)) -
          (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * k + 2))) := by
    have hsub : ∫ θ in (0 : ℝ)..Real.pi, u' θ * v θ =
        ∫ θ in (0 : ℝ)..Real.pi,
          -(2 * (k : ℝ) + 1) * (Real.cos θ ^ (2 * k) - Real.cos θ ^ (2 * k + 2)) := by
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
      simp only [u', v]
      calc -((2 * (k : ℝ) + 1) * Real.cos θ ^ (2 * k) * Real.sin θ) * Real.sin θ
          = -(2 * (k : ℝ) + 1) * Real.cos θ ^ (2 * k) * Real.sin θ ^ 2 := by ring
        _ = -(2 * (k : ℝ) + 1) * Real.cos θ ^ (2 * k) * (1 - Real.cos θ ^ 2) := by rw [hsc]
        _ = -(2 * (k : ℝ) + 1) * (Real.cos θ ^ (2 * k) - Real.cos θ ^ (2 * k + 2)) := by
            rw [pow_add]; ring
    rw [hsub, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
        (by exact Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [hlhs, hbd, zero_sub, hrhs] at hibp
  have hden : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
  field_simp [hden]
  linarith

/-- Even moments of the standard semicircle law equal the Catalan numbers:
`∫_{-2}^2 x^{2k} √(4 - x²) / (2π) dx = Cat_k`. -/
theorem integral_semicircle_pow_even (k : ℕ) :
    ∫ x in (-2 : ℝ)..2, x ^ (2 * k) * semicircleDensity x = (catalan k : ℝ) := by
  -- Change of variables `x = -2 cos θ`, `θ ∈ [0, π]`!
  let φ : ℝ → ℝ := fun θ => -2 * Real.cos θ
  let φ' : ℝ → ℝ := fun θ => 2 * Real.sin θ
  have hφ : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt φ (φ' θ) θ := fun θ _ => by
    have h := (Real.hasDerivAt_cos θ).const_mul (-2 : ℝ)
    convert h using 1; simp [φ']
  have hsub := intervalIntegral.integral_comp_mul_deriv'' (a := (0 : ℝ)) (b := Real.pi)
    (f := φ) (f' := φ') (g := fun x : ℝ => x ^ (2 * k) * semicircleDensity x)
    (Continuous.continuousOn (continuous_const.mul Real.continuous_cos))
    (fun θ hθ => (hφ θ (Set.Ioo_subset_Icc_self hθ)).hasDerivWithinAt)
    (Continuous.continuousOn (continuous_const.mul Real.continuous_sin))
    (Continuous.continuousOn ((continuous_id.pow (2 * k)).mul continuous_semicircleDensity))
  have hφ0 : φ 0 = -2 := by simp [φ]
  have hφπ : φ Real.pi = 2 := by simp [φ]
  rw [hφ0, hφπ] at hsub
  rw [← hsub]
  simp only [Function.comp_apply]
  have htrig : ∫ θ in (0 : ℝ)..Real.pi,
        (φ θ ^ (2 * k) * semicircleDensity (φ θ)) * φ' θ =
      ((2 : ℝ) ^ (2 * k + 1) / Real.pi) *
        ((∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * k)) -
          (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * k + 2))) := by
    have hcongr : ∫ θ in (0 : ℝ)..Real.pi, (φ θ ^ (2 * k) * semicircleDensity (φ θ)) * φ' θ =
        ∫ θ in (0 : ℝ)..Real.pi,
          ((2 : ℝ) ^ (2 * k + 1) / Real.pi) *
            (Real.cos θ ^ (2 * k) - Real.cos θ ^ (2 * k + 2)) := by
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
      have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
      have hsq : Real.sqrt (4 - (-2 * Real.cos θ) ^ 2) = 2 * Real.sin θ := by
        have h1 : 4 - (-2 * Real.cos θ) ^ 2 = (2 * Real.sin θ) ^ 2 := by
          have := Real.sin_sq_add_cos_sq θ; nlinarith
        rw [h1, Real.sqrt_sq (by linarith)]
      have hneg : (-2 * Real.cos θ) ^ (2 * k) = (2 : ℝ) ^ (2 * k) * Real.cos θ ^ (2 * k) := by
        rw [mul_pow, Even.neg_pow ⟨k, two_mul k⟩]
      simp only [φ, φ', semicircleDensity, hsq, hneg]
      have hsin2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      have hpow1 : (2 : ℝ) ^ (2 * k + 1) = (2 : ℝ) ^ (2 * k) * 2 := pow_succ _ _
      have hpow2 : Real.cos θ ^ (2 * k + 2) = Real.cos θ ^ (2 * k) * Real.cos θ ^ 2 := pow_add _ _ _
      rw [hpow1, hpow2]
      calc (2 : ℝ) ^ (2 * k) * Real.cos θ ^ (2 * k) * (2 * Real.sin θ / (2 * Real.pi)) *
            (2 * Real.sin θ)
          = (2 : ℝ) ^ (2 * k) * 2 / Real.pi * (Real.cos θ ^ (2 * k) * Real.sin θ ^ 2) := by
            field_simp [hpi_ne]
        _ = (2 : ℝ) ^ (2 * k) * 2 / Real.pi *
            (Real.cos θ ^ (2 * k) * (1 - Real.cos θ ^ 2)) := by rw [hsin2]
        _ = (2 : ℝ) ^ (2 * k) * 2 / Real.pi *
            (Real.cos θ ^ (2 * k) - Real.cos θ ^ (2 * k) * Real.cos θ ^ 2) := by ring
    rw [hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
        (by exact Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [htrig]
  -- Now prove by induction on `k` that `((2^(2k+1))/π) * (I_k - I_{k+1}) = catalan k`!
  have hind : ∀ n : ℕ, ((2 : ℝ) ^ (2 * n + 1) / Real.pi) *
      ((∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * n)) -
        (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * n + 2))) = (catalan n : ℝ) := by
    intro n
    induction n with
    | zero =>
      have h0 : ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ 0 = Real.pi := by simp
      have h2 := integral_cos_pow_two_succ 0
      simp only [Nat.cast_zero, mul_zero, zero_add] at h2
      rw [h0] at h2 ⊢
      rw [h2, catalan_zero]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi]; norm_num
    | succ m ih =>
      have hstep1 := integral_cos_pow_two_succ m
      have hstep2 := integral_cos_pow_two_succ (m + 1)
      have hcat : ((m : ℝ) + 2) * (catalan (m + 1) : ℝ) =
          2 * (2 * (m : ℝ) + 1) * (catalan m : ℝ) := by exact_mod_cast catalan_succ_mul m
      have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
      have h2m2 : 2 * (m : ℝ) + 2 ≠ 0 := by positivity
      have h2m4 : 2 * ((m + 1 : ℕ) : ℝ) + 2 ≠ 0 := by positivity
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hsub1 : (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * (m + 1))) -
          (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * (m + 1) + 2)) =
          (1 / (2 * ((m + 1 : ℕ) : ℝ) + 2)) *
            (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * (m + 1))) := by
        rw [hstep2]; field_simp [h2m4]; ring
      have hsub0 : (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * m)) -
          (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * m + 2)) =
          (1 / (2 * (m : ℝ) + 2)) *
            (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * m)) := by
        rw [hstep1]; field_simp [h2m2]; ring
      rw [hsub0] at ih
      rw [hsub1]
      have heq2 : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [heq2, hstep1]
      have hpow : (2 : ℝ) ^ (2 * m + 2 + 1) = 4 * (2 : ℝ) ^ (2 * m + 1) := by
        rw [show 2 * m + 2 + 1 = (2 * m + 1) + 2 by omega, pow_add]; norm_num; ring
      rw [hpow]
      have hratio : ((4 * (2 : ℝ) ^ (2 * m + 1)) / Real.pi) *
          (1 / (2 * ((m + 1 : ℕ) : ℝ) + 2) *
            ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) *
              ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * m))) =
          (2 * (2 * (m : ℝ) + 1) / ((m : ℝ) + 2)) *
            ((2 : ℝ) ^ (2 * m + 1) / Real.pi *
              (1 / (2 * (m : ℝ) + 2) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * m))) := by
        push_cast; field_simp [hpi, hm2, h2m2]; ring
      rw [hratio, ih]
      field_simp [hm2]; linarith
  exact hind k

/-- The double semicircle integral of `((u + v)/2)^{2j}` equals `semicircleSumEvenMoment j`. -/
theorem integral_semicircleSum_even (j : ℕ) :
    ∫ u in (-2 : ℝ)..2,
        (∫ v in (-2 : ℝ)..2, ((u + v) / 2) ^ (2 * j) * semicircleDensity v) *
          semicircleDensity u =
      (semicircleSumEvenMoment j : ℝ) := by
  have hexp : ∀ u v : ℝ, ((u + v) / 2) ^ (2 * j) =
      (1 / (4 : ℝ) ^ j) * ∑ r ∈ Finset.range (2 * j + 1),
        (Nat.choose (2 * j) r : ℝ) * u ^ r * v ^ (2 * j - r) := fun u v => by
    rw [div_pow, add_pow, show (2 : ℝ) ^ (2 * j) = (4 : ℝ) ^ j by
      rw [pow_mul]; norm_num]
    rw [div_eq_mul_inv, mul_comm, one_div]
    congr 1
    refine Finset.sum_congr rfl fun r _ => by ring
  have hinner : ∀ u : ℝ,
      ∫ v in (-2 : ℝ)..2, ((u + v) / 2) ^ (2 * j) * semicircleDensity v =
      (1 / (4 : ℝ) ^ j) * ∑ r ∈ Finset.range (2 * j + 1),
        (Nat.choose (2 * j) r : ℝ) * u ^ r *
          ∫ v in (-2 : ℝ)..2, v ^ (2 * j - r) * semicircleDensity v := fun u => by
    have hcongr : ∫ v in (-2 : ℝ)..2, ((u + v) / 2) ^ (2 * j) * semicircleDensity v =
        ∫ v in (-2 : ℝ)..2, (1 / (4 : ℝ) ^ j) *
          ∑ r ∈ Finset.range (2 * j + 1),
            ((Nat.choose (2 * j) r : ℝ) * u ^ r) * (v ^ (2 * j - r) * semicircleDensity v) := by
      refine intervalIntegral.integral_congr fun v _ => ?_
      rw [hexp u v, mul_assoc, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun r _ => by ring
    rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl fun r _ => by rw [intervalIntegral.integral_const_mul]
    · intro r _
      exact Continuous.intervalIntegrable
        (continuous_const.mul ((continuous_pow _).mul continuous_semicircleDensity)) _ _
  have houter : ∫ u in (-2 : ℝ)..2,
        (∫ v in (-2 : ℝ)..2, ((u + v) / 2) ^ (2 * j) * semicircleDensity v) *
          semicircleDensity u =
      (1 / (4 : ℝ) ^ j) * ∑ r ∈ Finset.range (2 * j + 1),
        (Nat.choose (2 * j) r : ℝ) *
          (∫ u in (-2 : ℝ)..2, u ^ r * semicircleDensity u) *
          (∫ v in (-2 : ℝ)..2, v ^ (2 * j - r) * semicircleDensity v) := by
    have hcongr : ∫ u in (-2 : ℝ)..2,
          (∫ v in (-2 : ℝ)..2, ((u + v) / 2) ^ (2 * j) * semicircleDensity v) *
            semicircleDensity u =
        ∫ u in (-2 : ℝ)..2, (1 / (4 : ℝ) ^ j) *
          ∑ r ∈ Finset.range (2 * j + 1),
            ((Nat.choose (2 * j) r : ℝ) *
              (∫ v in (-2 : ℝ)..2, v ^ (2 * j - r) * semicircleDensity v)) *
              (u ^ r * semicircleDensity u) := by
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [hinner u, mul_assoc, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun r _ => by ring
    rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl fun r _ => by
        rw [intervalIntegral.integral_const_mul]; ring
    · intro r _
      exact Continuous.intervalIntegrable
        (continuous_const.mul ((continuous_pow _).mul continuous_semicircleDensity)) _ _
  rw [houter]
  -- Drop odd `r` (which integrate to `0`) and reindex even `r = 2 * i`!
  have hdrop : ∑ r ∈ Finset.range (2 * j + 1),
        (Nat.choose (2 * j) r : ℝ) *
          (∫ u in (-2 : ℝ)..2, u ^ r * semicircleDensity u) *
          (∫ v in (-2 : ℝ)..2, v ^ (2 * j - r) * semicircleDensity v) =
      ∑ i ∈ Finset.range (j + 1),
        (Nat.choose (2 * j) (2 * i) : ℝ) * (catalan i : ℝ) * (catalan (j - i) : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * j + 1)) (fun r => r % 2 = 0)]
    have hodd : ∑ r ∈ (Finset.range (2 * j + 1)).filter (fun r => ¬ r % 2 = 0),
        (Nat.choose (2 * j) r : ℝ) *
          (∫ u in (-2 : ℝ)..2, u ^ r * semicircleDensity u) *
          (∫ v in (-2 : ℝ)..2, v ^ (2 * j - r) * semicircleDensity v) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have hmod := (Finset.mem_filter.mp hr).2
      have hk : r = 2 * (r / 2) + 1 := by omega
      rw [hk, integral_semicircle_pow_odd, mul_zero, zero_mul]
    rw [hodd, add_zero]
    refine Finset.sum_bij (fun r _ => r / 2) ?_ ?_ ?_ ?_
    · intro r hr
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      exact Finset.mem_range.mpr (by omega)
    · intro r₁ hr₁ r₂ hr₂ h
      have h1 := (Finset.mem_filter.mp hr₁).2
      have h2 := (Finset.mem_filter.mp hr₂).2
      omega
    · intro i hi
      have hi' := Finset.mem_range.mp hi
      exact ⟨2 * i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
    · intro r hr
      have hmod := (Finset.mem_filter.mp hr).2
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      have hr_eq : r = 2 * (r / 2) := by omega
      have hsub_eq : 2 * j - 2 * (r / 2) = 2 * (j - r / 2) := by omega
      conv_lhs => rw [hr_eq, hsub_eq]
      rw [integral_semicircle_pow_even, integral_semicircle_pow_even]
  rw [hdrop]
  simp only [semicircleSumEvenMoment, semicircleSumEvenNum]
  push_cast; ring

/-- Odd moments of `(h₀ + h₁)/2` vanish by simultaneous reflection `(u, v) ↦ (-u, -v)`. -/
lemma integral_semicircleSum_odd (k : ℕ) :
    ∫ u in (-2 : ℝ)..2,
        (∫ v in (-2 : ℝ)..2, ((u + v) / 2) ^ (2 * k + 1) * semicircleDensity v) *
          semicircleDensity u = 0 := by
  have hneg := intervalIntegral.integral_comp_neg
    (f := fun u => (∫ v in (-2 : ℝ)..2, ((u + v) / 2) ^ (2 * k + 1) * semicircleDensity v) *
      semicircleDensity u) (a := (-2 : ℝ)) (b := 2)
  have heq : ∫ u in (-2 : ℝ)..2,
        (∫ v in (-2 : ℝ)..2, ((-u + v) / 2) ^ (2 * k + 1) * semicircleDensity v) *
          semicircleDensity (-u) =
      -(∫ u in (-2 : ℝ)..2,
        (∫ v in (-2 : ℝ)..2, ((u + v) / 2) ^ (2 * k + 1) * semicircleDensity v) *
          semicircleDensity u) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [semicircleDensity_neg]
    have hinner := intervalIntegral.integral_comp_neg
      (f := fun v => ((-u + v) / 2) ^ (2 * k + 1) * semicircleDensity v) (a := (-2 : ℝ)) (b := 2)
    simp only [neg_neg] at hinner
    rw [← hinner]
    have h1 : ∫ v in (-2 : ℝ)..2, ((-u + -v) / 2) ^ (2 * k + 1) * semicircleDensity (-v) =
        -(∫ v in (-2 : ℝ)..2, ((u + v) / 2) ^ (2 * k + 1) * semicircleDensity v) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun v _ => ?_
      rw [semicircleDensity_neg, show (-u + -v) / 2 = -((u + v) / 2) by ring,
        Odd.neg_pow ⟨k, rfl⟩]; ring
    rw [h1]; ring
  simp only [neg_neg] at hneg
  linarith

/-- Support bound `m_{2j+2} ≤ 4 m_{2j}` (since `|u|, |v| ≤ 2 ⟹ ((u + v)/2)² ≤ 4`). -/
lemma semicircleSumEvenMoment_step_le (j : ℕ) :
    (semicircleSumEvenMoment (j + 1) : ℝ) ≤ 4 * (semicircleSumEvenMoment j : ℝ) := by
  rw [← integral_semicircleSum_even (j + 1), ← integral_semicircleSum_even j,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun u hu => ?_
  · exact Continuous.intervalIntegrable
      ((Continuous.mul (by
        have hc : Continuous fun p : ℝ × ℝ =>
            ((p.1 + p.2) / 2) ^ (2 * (j + 1)) * semicircleDensity p.2 :=
          (((continuous_fst.add continuous_snd).div_const 2).pow _).mul
            (continuous_semicircleDensity.comp continuous_snd)
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc (-2) 2)
        continuous_semicircleDensity)) _ _
  · exact Continuous.intervalIntegrable
      (continuous_const.mul (Continuous.mul (by
        have hc : Continuous fun p : ℝ × ℝ => ((p.1 + p.2) / 2) ^ (2 * j) * semicircleDensity p.2 :=
          (((continuous_fst.add continuous_snd).div_const 2).pow _).mul
            (continuous_semicircleDensity.comp continuous_snd)
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc (-2) 2)
        continuous_semicircleDensity)) _ _
  · rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (semicircleDensity_nonneg u)
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun v hv => ?_
    · exact Continuous.intervalIntegrable
        ((((continuous_const.add continuous_id).div_const 2).pow _).mul
          continuous_semicircleDensity) _ _
    · exact Continuous.intervalIntegrable
        (continuous_const.mul
          ((((continuous_const.add continuous_id).div_const 2).pow _).mul
            continuous_semicircleDensity)) _ _
    · have huv : ((u + v) / 2) ^ 2 ≤ 4 := by
        have h1 : -2 ≤ (u + v) / 2 := by linarith [hu.1, hv.1]
        have h2 : (u + v) / 2 ≤ 2 := by linarith [hu.2, hv.2]
        nlinarith
      have hpow : ((u + v) / 2) ^ (2 * (j + 1)) = ((u + v) / 2) ^ (2 * j) * ((u + v) / 2) ^ 2 := by
        rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add]
      rw [hpow]
      have hnn1 : 0 ≤ ((u + v) / 2) ^ (2 * j) := by
        rw [pow_mul]; exact pow_nonneg (sq_nonneg _) j
      have hnn2 : 0 ≤ semicircleDensity v := semicircleDensity_nonneg v
      have hnn : 0 ≤ ((u + v) / 2) ^ (2 * j) * semicircleDensity v := mul_nonneg hnn1 hnn2
      nlinarith

/-- Symmetrized representation of `semicircleCauchy β x` via `(u, v) ↦ (-u, -v)` using a globally
continuous clamped denominator matching `x² - (β (u + v) / 2)²` on `[-2, 2]²`. -/
private lemma semicircleCauchy_eq_sym {β x : ℝ} (hβ : 0 < β) (hx : 2 * β < x) :
    let d : ℝ := x - 2 * β
    semicircleCauchy β x =
      ∫ u in (-2 : ℝ)..2,
        (∫ v in (-2 : ℝ)..2,
          (x / max (d ^ 2) (x ^ 2 - (β * ((u + v) / 2)) ^ 2)) * semicircleDensity v) *
          semicircleDensity u := by
  intro d
  have hd_pos : 0 < d := by dsimp only [d]; linarith
  let kM : ℝ × ℝ → ℝ := fun p => (max d (x - β * ((p.1 + p.2) / 2)))⁻¹ * semicircleDensity p.2
  let kP : ℝ × ℝ → ℝ := fun p => (max d (x + β * ((p.1 + p.2) / 2)))⁻¹ * semicircleDensity p.2
  let kS : ℝ × ℝ → ℝ := fun p =>
    (x / max (d ^ 2) (x ^ 2 - (β * ((p.1 + p.2) / 2)) ^ 2)) * semicircleDensity p.2
  have hkM_cont : Continuous kM := by
    refine Continuous.mul (Continuous.inv₀ ?_ fun p => ?_)
      (continuous_semicircleDensity.comp continuous_snd)
    · exact continuous_const.max
        (continuous_const.sub
          (continuous_const.mul ((continuous_fst.add continuous_snd).div_const 2)))
    · exact (lt_of_lt_of_le hd_pos (le_max_left _ _)).ne'
  have hkP_cont : Continuous kP := by
    refine Continuous.mul (Continuous.inv₀ ?_ fun p => ?_)
      (continuous_semicircleDensity.comp continuous_snd)
    · exact continuous_const.max
        (continuous_const.add
          (continuous_const.mul ((continuous_fst.add continuous_snd).div_const 2)))
    · exact (lt_of_lt_of_le hd_pos (le_max_left _ _)).ne'
  have hmem_bounds : ∀ {u v : ℝ}, u ∈ Set.uIcc (-2 : ℝ) 2 → v ∈ Set.uIcc (-2 : ℝ) 2 →
      d ≤ x - β * ((u + v) / 2) ∧ d ≤ x + β * ((u + v) / 2) ∧
        d ^ 2 ≤ x ^ 2 - (β * ((u + v) / 2)) ^ 2 := by
    intro u v hu hv
    rw [Set.uIcc_of_le (by norm_num : (-2 : ℝ) ≤ 2)] at hu hv
    have habs1 : -2 ≤ (u + v) / 2 := by linarith [hu.1, hv.1]
    have habs2 : (u + v) / 2 ≤ 2 := by linarith [hu.2, hv.2]
    have h1 : d ≤ x - β * ((u + v) / 2) := by dsimp only [d]; nlinarith
    have h2 : d ≤ x + β * ((u + v) / 2) := by dsimp only [d]; nlinarith
    refine ⟨h1, h2, ?_⟩
    have hmul : d * d ≤ (x - β * ((u + v) / 2)) * (x + β * ((u + v) / 2)) :=
      mul_le_mul h1 h2 hd_pos.le (by linarith)
    nlinarith
  have hM_eq : semicircleCauchy β x =
      ∫ u in (-2 : ℝ)..2, (∫ v in (-2 : ℝ)..2, kM (u, v)) * semicircleDensity u := by
    unfold semicircleCauchy
    refine intervalIntegral.integral_congr fun u hu => ?_
    congr 1
    refine intervalIntegral.integral_congr fun v hv => ?_
    simp only [kM, max_eq_right (hmem_bounds hu hv).1]
  have hP_eq : semicircleCauchy β x =
      ∫ u in (-2 : ℝ)..2, (∫ v in (-2 : ℝ)..2, kP (u, v)) * semicircleDensity u := by
    have hneg_eq : semicircleCauchy β x =
        ∫ u in (-2 : ℝ)..2,
          (∫ v in (-2 : ℝ)..2, (x + β * ((u + v) / 2))⁻¹ * semicircleDensity v) *
            semicircleDensity u := by
      unfold semicircleCauchy
      have h1 := intervalIntegral.integral_comp_neg
        (f := fun u => (∫ v in (-2 : ℝ)..2, (x - β * ((u + v) / 2))⁻¹ * semicircleDensity v) *
          semicircleDensity u) (a := (-2 : ℝ)) (b := 2)
      simp only [neg_neg] at h1
      rw [← h1]
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [semicircleDensity_neg]
      congr 1
      have h2 := intervalIntegral.integral_comp_neg
        (f := fun v => (x - β * ((-u + v) / 2))⁻¹ * semicircleDensity v) (a := (-2 : ℝ)) (b := 2)
      simp only [neg_neg] at h2
      rw [← h2]
      refine intervalIntegral.integral_congr fun v _ => ?_
      rw [semicircleDensity_neg]; congr 1; congr 1; ring
    rw [hneg_eq]
    refine intervalIntegral.integral_congr fun u hu => ?_
    congr 1
    refine intervalIntegral.integral_congr fun v hv => ?_
    simp only [kP, max_eq_right (hmem_bounds hu hv).2.1]
  have h2 : 2 * semicircleCauchy β x =
      2 * ∫ u in (-2 : ℝ)..2, (∫ v in (-2 : ℝ)..2, kS (u, v)) * semicircleDensity u := by
    calc 2 * semicircleCauchy β x
        = (∫ u in (-2 : ℝ)..2, (∫ v in (-2 : ℝ)..2, kM (u, v)) * semicircleDensity u) +
          (∫ u in (-2 : ℝ)..2, (∫ v in (-2 : ℝ)..2, kP (u, v)) * semicircleDensity u) := by
            rw [← hM_eq, ← hP_eq]; ring
      _ = ∫ u in (-2 : ℝ)..2,
            ((∫ v in (-2 : ℝ)..2, kM (u, v)) * semicircleDensity u +
              (∫ v in (-2 : ℝ)..2, kP (u, v)) * semicircleDensity u) := by
            rw [← intervalIntegral.integral_add]
            · exact Continuous.intervalIntegrable
                ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
                  hkM_cont (-2) 2).mul continuous_semicircleDensity) _ _
            · exact Continuous.intervalIntegrable
                ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
                  hkP_cont (-2) 2).mul continuous_semicircleDensity) _ _
      _ = ∫ u in (-2 : ℝ)..2, (2 * ∫ v in (-2 : ℝ)..2, kS (u, v)) * semicircleDensity u := by
            refine intervalIntegral.integral_congr fun u hu => ?_
            have hM_int : IntervalIntegrable (fun v => kM (u, v)) volume (-2) 2 :=
              (hkM_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
            have hP_int : IntervalIntegrable (fun v => kP (u, v)) volume (-2) 2 :=
              (hkP_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
            rw [← add_mul, ← intervalIntegral.integral_add hM_int hP_int,
              ← intervalIntegral.integral_const_mul]
            congr 1
            refine intervalIntegral.integral_congr fun v hv => ?_
            rcases hmem_bounds hu hv with ⟨h1, h2, h3⟩
            simp only [kM, kP, kS, max_eq_right h1, max_eq_right h2, max_eq_right h3]
            set t : ℝ := β * ((u + v) / 2)
            have hm_ne : x - t ≠ 0 := (lt_of_lt_of_le hd_pos h1).ne'
            have hp_ne : x + t ≠ 0 := (lt_of_lt_of_le hd_pos h2).ne'
            have hs_ne : x ^ 2 - t ^ 2 ≠ 0 := (lt_of_lt_of_le (sq_pos_of_pos hd_pos) h3).ne'
            field_simp [hm_ne, hp_ne, hs_ne]; ring
      _ = 2 * ∫ u in (-2 : ℝ)..2, (∫ v in (-2 : ℝ)..2, kS (u, v)) * semicircleDensity u := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun u _ => by ring
  linarith

/-- Truncated series + geometric tail upper bound for `G_{β h}(x)` (`x > 2 β > 0`):
`G_{β h}(x) ≤ ∑_{j=0}^N (β^{2j} m_{2j} / x^{2j+1}) + (β^{2N} m_{2N} / x^{2N+1}) * r₀ / (1 - r₀)`
where `r₀ = (2 β / x)² < 1`. -/
theorem semicircleCauchy_le_trunc {β x : ℝ} (hβ : 0 < β) (hx : 2 * β < x) (N : ℕ) :
    let r₀ : ℝ := (2 * β / x) ^ 2
    semicircleCauchy β x ≤
      (∑ j ∈ Finset.range (N + 1),
        β ^ (2 * j) * (semicircleSumEvenMoment j : ℝ) / x ^ (2 * j + 1)) +
        (β ^ (2 * N) * (semicircleSumEvenMoment N : ℝ) / x ^ (2 * N + 1)) * (r₀ / (1 - r₀)) := by
  intro r₀
  have hx_pos : 0 < x := by linarith
  have hd_pos : 0 < x - 2 * β := by linarith
  have hr₀_lt1 : r₀ < 1 := by
    have h1 : 2 * β / x < 1 := (div_lt_one hx_pos).mpr hx
    have h2 : 0 ≤ 2 * β / x := by positivity
    simp only [r₀]; nlinarith
  set d : ℝ := x - 2 * β
  let kS : ℝ × ℝ → ℝ := fun p =>
    (x / max (d ^ 2) (x ^ 2 - (β * ((p.1 + p.2) / 2)) ^ 2)) * semicircleDensity p.2
  have hkS_cont : Continuous kS := by
    refine Continuous.mul (continuous_const.div ?_ fun p => ?_)
      (continuous_semicircleDensity.comp continuous_snd)
    · exact continuous_const.max
        (continuous_const.sub
          ((continuous_const.mul ((continuous_fst.add continuous_snd).div_const 2)).pow 2))
    · exact (lt_of_lt_of_le (sq_pos_of_pos hd_pos) (le_max_left _ _)).ne'
  have hsym : semicircleCauchy β x =
      ∫ u in (-2 : ℝ)..2, (∫ v in (-2 : ℝ)..2, kS (u, v)) * semicircleDensity u :=
    semicircleCauchy_eq_sym hβ hx
  have hmem_d2 : ∀ {u v : ℝ}, u ∈ Set.Icc (-2 : ℝ) 2 → v ∈ Set.Icc (-2 : ℝ) 2 →
      d ^ 2 ≤ x ^ 2 - (β * ((u + v) / 2)) ^ 2 := by
    intro u v hu hv
    have habs1 : -2 ≤ (u + v) / 2 := by linarith [hu.1, hv.1]
    have habs2 : (u + v) / 2 ≤ 2 := by linarith [hu.2, hv.2]
    have h1 : d ≤ x - β * ((u + v) / 2) := by dsimp only [d]; nlinarith
    have h2 : d ≤ x + β * ((u + v) / 2) := by dsimp only [d]; nlinarith
    have hmul := mul_le_mul h1 h2 hd_pos.le (by linarith)
    nlinarith
  -- Pointwise finite geometric upper bound on `[-2, 2]²`:
  have hcont_sum : ∀ {α : Type} [TopologicalSpace α] (s : Finset ℕ) (f : ℕ → α → ℝ),
      (∀ j ∈ s, Continuous (f j)) → Continuous (fun p => ∑ j ∈ s, f j p) := by
    intro α _ s f hf
    induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons a s ha ih =>
      simp_rw [Finset.sum_cons]
      exact (hf a (Finset.mem_cons_self _ _)).add
        (ih fun j hj => hf j (Finset.mem_cons_of_mem hj))
  let coeff : ℕ → ℝ := fun j => β ^ (2 * j) / x ^ (2 * j + 1)
  let tailCoeff : ℝ := (β ^ (2 * N) / x ^ (2 * N + 1)) * (r₀ / (1 - r₀))
  let polyK : ℝ × ℝ → ℝ := fun p =>
    ((∑ j ∈ Finset.range (N + 1), coeff j * ((p.1 + p.2) / 2) ^ (2 * j)) +
      tailCoeff * ((p.1 + p.2) / 2) ^ (2 * N)) * semicircleDensity p.2
  have hpolyK_cont : Continuous polyK := by
    refine Continuous.mul ?_ (continuous_semicircleDensity.comp continuous_snd)
    refine Continuous.add ?_ (continuous_const.mul
      (((continuous_fst.add continuous_snd).div_const 2).pow _))
    exact hcont_sum (Finset.range (N + 1))
      (fun j (p : ℝ × ℝ) => coeff j * ((p.1 + p.2) / 2) ^ (2 * j))
      fun j _ => continuous_const.mul (((continuous_fst.add continuous_snd).div_const 2).pow _)
  have hptwise : ∀ u ∈ Set.Icc (-2 : ℝ) 2, ∀ v ∈ Set.Icc (-2 : ℝ) 2,
      kS (u, v) ≤ polyK (u, v) := by
    intro u hu v hv
    have h3 := hmem_d2 hu hv
    simp only [kS, polyK, max_eq_right h3]
    refine mul_le_mul_of_nonneg_right ?_ (semicircleDensity_nonneg v)
    set s : ℝ := (u + v) / 2
    set t : ℝ := β * s
    set a : ℝ := t ^ 2 / x ^ 2
    have ha_nn : 0 ≤ a := by positivity
    have ha_le : a ≤ r₀ := by
      have hs2 : s ^ 2 ≤ 4 := by
        have h1 : -2 ≤ s := by dsimp only [s]; linarith [hu.1, hv.1]
        have h2 : s ≤ 2 := by dsimp only [s]; linarith [hu.2, hv.2]
        nlinarith
      simp only [a, r₀, t]
      rw [div_pow, mul_pow, mul_pow]
      have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx_pos
      rw [div_le_div_iff_of_pos_right hx2]
      have hβ2 : 0 ≤ β ^ 2 := sq_nonneg β
      nlinarith
    have ha_lt1 : a < 1 := lt_of_le_of_lt ha_le hr₀_lt1
    have hgeom : (1 - a) * (∑ j ∈ Finset.range (N + 1), a ^ j) = 1 - a ^ (N + 1) := by
      have := geom_sum_mul a (N + 1)
      linarith
    have hsplit : x / (x ^ 2 - t ^ 2) =
        (∑ j ∈ Finset.range (N + 1), coeff j * s ^ (2 * j)) +
          (β ^ (2 * N) / x ^ (2 * N + 1)) * s ^ (2 * N) * (a / (1 - a)) := by
      have hden : x ^ 2 - t ^ 2 = x ^ 2 * (1 - a) := by
        simp only [a]; field_simp [hx_pos.ne']
      have h1a : 0 < 1 - a := by linarith
      have hterm : ∀ j, a ^ j / x = coeff j * s ^ (2 * j) := fun j => by
        simp only [coeff, a, t, div_pow, mul_pow, ← pow_mul]
        rw [show 2 * j + 1 = 2 * j + 1 from rfl, pow_succ]
        field_simp [hx_pos.ne']
      have hsum_eq : (∑ j ∈ Finset.range (N + 1), a ^ j) / x =
          ∑ j ∈ Finset.range (N + 1), coeff j * s ^ (2 * j) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => hterm j
      have hrem : a ^ (N + 1) / (x * (1 - a)) =
          (β ^ (2 * N) / x ^ (2 * N + 1)) * s ^ (2 * N) * (a / (1 - a)) := by
        rw [pow_succ, mul_div_mul_comm, hterm N]
      rw [hden, ← hsum_eq, ← hrem]
      have h1 : x / (x ^ 2 * (1 - a)) = 1 / (x * (1 - a)) := by
        field_simp [hx_pos.ne', h1a.ne']
      rw [h1]
      have h2 : (∑ j ∈ Finset.range (N + 1), a ^ j) / x + a ^ (N + 1) / (x * (1 - a)) =
          ((1 - a) * (∑ j ∈ Finset.range (N + 1), a ^ j) + a ^ (N + 1)) / (x * (1 - a)) := by
        field_simp [hx_pos.ne', h1a.ne']
      rw [h2, hgeom]; ring
    rw [hsplit]
    have hfrac : a / (1 - a) ≤ r₀ / (1 - r₀) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hpow_nn : 0 ≤ (β ^ (2 * N) / x ^ (2 * N + 1)) * s ^ (2 * N) := by
      have hs2N : 0 ≤ s ^ (2 * N) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg s) N
      positivity
    have hmul := mul_le_mul_of_nonneg_left hfrac hpow_nn
    simp only [tailCoeff]
    linarith
  -- Integrate `kS ≤ polyK` over `[-2, 2]²` and evaluate the RHS via `integral_semicircleSum_even`.
  have hint_le : semicircleCauchy β x ≤
      ∫ u in (-2 : ℝ)..2, (∫ v in (-2 : ℝ)..2, polyK (u, v)) * semicircleDensity u := by
    rw [hsym]
    refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun u hu => ?_
    · exact Continuous.intervalIntegrable
        ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          hkS_cont (-2) 2).mul continuous_semicircleDensity) _ _
    · exact Continuous.intervalIntegrable
        ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          hpolyK_cont (-2) 2).mul continuous_semicircleDensity) _ _
    · refine mul_le_mul_of_nonneg_right ?_ (semicircleDensity_nonneg u)
      refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun v hv => hptwise u hu v hv
      · exact Continuous.intervalIntegrable
          (hkS_cont.comp (continuous_const.prodMk continuous_id)) _ _
      · exact Continuous.intervalIntegrable
          (hpolyK_cont.comp (continuous_const.prodMk continuous_id)) _ _
  have hpoly_eval :
      ∫ u in (-2 : ℝ)..2, (∫ v in (-2 : ℝ)..2, polyK (u, v)) * semicircleDensity u =
      (∑ j ∈ Finset.range (N + 1),
        β ^ (2 * j) * (semicircleSumEvenMoment j : ℝ) / x ^ (2 * j + 1)) +
        (β ^ (2 * N) * (semicircleSumEvenMoment N : ℝ) / x ^ (2 * N + 1)) * (r₀ / (1 - r₀)) := by
    have hinner : ∀ u : ℝ, ∫ v in (-2 : ℝ)..2, polyK (u, v) =
        (∑ j ∈ Finset.range (N + 1),
          coeff j * ∫ v in (-2 : ℝ)..2, ((u + v) / 2) ^ (2 * j) * semicircleDensity v) +
        tailCoeff * ∫ v in (-2 : ℝ)..2, ((u + v) / 2) ^ (2 * N) * semicircleDensity v := fun u => by
      have hcongr : ∫ v in (-2 : ℝ)..2, polyK (u, v) =
          ∫ v in (-2 : ℝ)..2,
            ((∑ j ∈ Finset.range (N + 1),
              coeff j * (((u + v) / 2) ^ (2 * j) * semicircleDensity v)) +
              tailCoeff * (((u + v) / 2) ^ (2 * N) * semicircleDensity v)) := by
        refine intervalIntegral.integral_congr fun v _ => ?_
        simp only [polyK, add_mul, Finset.sum_mul, mul_assoc]
      rw [hcongr, intervalIntegral.integral_add, intervalIntegral.integral_finsetSum]
      · simp_rw [intervalIntegral.integral_const_mul]
      · intro j _
        exact Continuous.intervalIntegrable
          (continuous_const.mul
            ((((continuous_const.add continuous_id).div_const 2).pow _).mul
              continuous_semicircleDensity)) _ _
      · exact Continuous.intervalIntegrable
          (hcont_sum (Finset.range (N + 1))
            (fun j (v : ℝ) => coeff j * (((u + v) / 2) ^ (2 * j) * semicircleDensity v))
            fun j _ => continuous_const.mul
              ((((continuous_const.add continuous_id).div_const 2).pow _).mul
                continuous_semicircleDensity)) _ _
      · exact Continuous.intervalIntegrable
          (continuous_const.mul
            ((((continuous_const.add continuous_id).div_const 2).pow _).mul
              continuous_semicircleDensity)) _ _
    have houter : ∫ u in (-2 : ℝ)..2, (∫ v in (-2 : ℝ)..2, polyK (u, v)) * semicircleDensity u =
        ∫ u in (-2 : ℝ)..2,
          ((∑ j ∈ Finset.range (N + 1),
            coeff j * ((∫ v in (-2 : ℝ)..2, ((u + v) / 2) ^ (2 * j) * semicircleDensity v) *
              semicircleDensity u)) +
            tailCoeff * ((∫ v in (-2 : ℝ)..2, ((u + v) / 2) ^ (2 * N) * semicircleDensity v) *
              semicircleDensity u)) := by
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [hinner u, add_mul, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => by ring
      · ring
    have hcont_term : ∀ j : ℕ, Continuous fun u : ℝ =>
        (∫ v in (-2 : ℝ)..2, ((u + v) / 2) ^ (2 * j) * semicircleDensity v) *
          semicircleDensity u := fun j =>
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        ((((continuous_fst.add continuous_snd).div_const 2).pow _).mul
          (continuous_semicircleDensity.comp continuous_snd)) (-2) 2).mul
        continuous_semicircleDensity
    rw [houter, intervalIntegral.integral_add, intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul, integral_semicircleSum_even]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => by simp only [coeff]; ring
      · simp only [tailCoeff]; ring
    · intro j _
      exact Continuous.intervalIntegrable (continuous_const.mul (hcont_term j)) _ _
    · exact Continuous.intervalIntegrable
        (hcont_sum (Finset.range (N + 1))
          (fun j (u : ℝ) => coeff j *
            ((∫ v in (-2 : ℝ)..2, ((u + v) / 2) ^ (2 * j) * semicircleDensity v) *
              semicircleDensity u))
          fun j _ => continuous_const.mul (hcont_term j)) _ _
    · exact Continuous.intervalIntegrable (continuous_const.mul (hcont_term N)) _ _
  exact hint_le.trans_eq hpoly_eval

end SemicircleMoments

section QuartetCertificate

/-- Exact parameters from Theorem 9.3 (`thm:quartet`):
`(b, w, u, v) = (3541/6250, 0.273776, 0.079524, 0.028936)`. -/
@[expose] def qParamB : ℚ := 3541 / 6250
@[expose] def qParamW : ℚ := 273776 / 1000000
@[expose] def qParamU : ℚ := 79524 / 1000000
@[expose] def qParamV : ℚ := 28936 / 1000000
@[expose] def qParamBeta : ℚ := 3 * qParamB / 4
@[expose] def qParamA : ℚ := 1 - qParamB + 4 * qParamV / 3

/-- Exact rational lower bounds `r_lo ≤ r`, `y_lo ≤ y` and upper bounds `g₀, g₁`. -/
@[expose] def qRLo : ℚ := 455523787323 / 500000000000
@[expose] def qS4Lo : ℚ := 565712588753 / 1000000000000
@[expose] def qYLo : ℚ := (4 * qRLo + qS4Lo) / 3
@[expose] def qG0Hi : ℚ := 552363839 / 1000000000
@[expose] def qG1Hi : ℚ := 1122249618 / 1000000000

lemma quartet_edge_eq : (qParamW + qParamU : ℝ) = 35330 / 100000 := by
  simp only [qParamW, qParamU]; norm_num

/-- Strict decimal bound in `thm:quartet` :
`√(4 * 0.35330 / 3) < 0.68634297`. -/
theorem quartet_const_lt :
    Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

lemma quartet_r_ge :
    (qRLo : ℝ) ≤ Real.sqrt (1 / 4 + (qParamW : ℝ) / (qParamA : ℝ)) := by
  rw [Real.le_sqrt (by simp [qRLo]; norm_num)
    (by simp [qParamW, qParamA, qParamB, qParamV]; norm_num)]
  simp only [qRLo, qParamW, qParamA, qParamB, qParamV]; norm_num

lemma quartet_y_ge :
    let r := Real.sqrt (1 / 4 + (qParamW : ℝ) / (qParamA : ℝ))
    (qYLo : ℝ) ≤ (4 * r + Real.sqrt (4 * r ^ 2 - 3)) / 3 := by
  intro r
  have hr2 : r ^ 2 = 1 / 4 + (qParamW : ℝ) / (qParamA : ℝ) :=
    Real.sq_sqrt (by simp [qParamW, qParamA, qParamB, qParamV]; norm_num)
  have hs4 : (qS4Lo : ℝ) ≤ Real.sqrt (4 * r ^ 2 - 3) := by
    rw [hr2, Real.le_sqrt (by simp [qS4Lo]; norm_num)
      (by simp [qParamW, qParamA, qParamB, qParamV]; norm_num)]
    simp only [qS4Lo, qParamW, qParamA, qParamB, qParamV]; norm_num
  have hr := quartet_r_ge
  simp only [qYLo, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
  linarith

/-- Monotonicity helper: `y / (r * (y² - t))` decreases in `r > 0` and `y > 1` for `t ∈ [0, 1]`. -/
lemma gStar_le_of_le {a r r' y y' t : ℝ} (ha : 0 < a) (hr : 0 < r) (hrr : r ≤ r')
    (hy : 1 < y) (hyy : y ≤ y') (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    y' / (3 * a * r' * (y' ^ 2 - t)) ≤ y / (3 * a * r * (y ^ 2 - t)) := by
  have hr' : 0 < r' := lt_of_lt_of_le hr hrr
  have hy' : 1 < y' := lt_of_lt_of_le hy hyy
  have hy2 : 0 < y ^ 2 - t := by nlinarith
  have hy'2 : 0 < y' ^ 2 - t := by nlinarith
  have hden1 : 0 < 3 * a * r' * (y' ^ 2 - t) := by positivity
  have hden2 : 0 < 3 * a * r * (y ^ 2 - t) := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  have hy_mono : y' * (y ^ 2 - t) ≤ y * (y' ^ 2 - t) := by
    have hdiff : y * (y' ^ 2 - t) - y' * (y ^ 2 - t) = (y' - y) * (y * y' + t) := by ring
    have hnn : 0 ≤ (y' - y) * (y * y' + t) := mul_nonneg (by linarith) (by nlinarith)
    linarith
  have hscale : 3 * a * r * (y' * (y ^ 2 - t)) ≤ 3 * a * r' * (y * (y' ^ 2 - t)) := by
    calc 3 * a * r * (y' * (y ^ 2 - t))
        ≤ 3 * a * r * (y * (y' ^ 2 - t)) := mul_le_mul_of_nonneg_left hy_mono (by positivity)
      _ ≤ 3 * a * r' * (y * (y' ^ 2 - t)) :=
          mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  linarith

lemma quartet_gStar_le_zero :
    let r := Real.sqrt (1 / 4 + (qParamW : ℝ) / (qParamA : ℝ))
    let y := (4 * r + Real.sqrt (4 * r ^ 2 - 3)) / 3
    y / (3 * (qParamA : ℝ) * r * (y ^ 2 - 0)) ≤ (qG0Hi : ℝ) := by
  intro r y
  have h1 := gStar_le_of_le (a := (qParamA : ℝ))
    (r := (qRLo : ℝ)) (r' := r) (y := (qYLo : ℝ)) (y' := y) (t := 0)
    (by simp [qParamA, qParamB, qParamV]; norm_num)
    (by simp [qRLo]) quartet_r_ge
    (by simp [qYLo, qRLo, qS4Lo]; norm_num) quartet_y_ge
    (by norm_num) (by norm_num)
  refine h1.trans ?_
  simp only [qYLo, qRLo, qS4Lo, qParamA, qParamB, qParamV, qG0Hi]; norm_num

lemma quartet_gStar_le_one :
    let r := Real.sqrt (1 / 4 + (qParamW : ℝ) / (qParamA : ℝ))
    let y := (4 * r + Real.sqrt (4 * r ^ 2 - 3)) / 3
    y / (3 * (qParamA : ℝ) * r * (y ^ 2 - 1)) ≤ (qG1Hi : ℝ) := by
  intro r y
  have h1 := gStar_le_of_le (a := (qParamA : ℝ))
    (r := (qRLo : ℝ)) (r' := r) (y := (qYLo : ℝ)) (y' := y) (t := 1)
    (by simp [qParamA, qParamB, qParamV]; norm_num)
    (by simp [qRLo]) quartet_r_ge
    (by simp [qYLo, qRLo, qS4Lo]; norm_num) quartet_y_ge
    (by norm_num) (by norm_num)
  refine h1.trans ?_
  simp only [qYLo, qRLo, qS4Lo, qParamA, qParamB, qParamV, qG1Hi]; norm_num

private lemma semicircleSumEvenNum_0 : semicircleSumEvenNum 0 = 1 := by decide
private lemma semicircleSumEvenNum_1 : semicircleSumEvenNum 1 = 2 := by decide
private lemma semicircleSumEvenNum_2 : semicircleSumEvenNum 2 = 10 := by decide
private lemma semicircleSumEvenNum_3 : semicircleSumEvenNum 3 = 70 := by decide
private lemma semicircleSumEvenNum_4 : semicircleSumEvenNum 4 = 588 := by decide
private lemma semicircleSumEvenNum_5 : semicircleSumEvenNum 5 = 5544 := by decide
private lemma semicircleSumEvenNum_6 : semicircleSumEvenNum 6 = 56628 := by decide
private lemma semicircleSumEvenNum_7 : semicircleSumEvenNum 7 = 613470 := by decide
private lemma semicircleSumEvenNum_8 : semicircleSumEvenNum 8 = 6952660 := by decide
private lemma semicircleSumEvenNum_9 : semicircleSumEvenNum 9 = 81662152 := by decide
private lemma semicircleSumEvenNum_10 : semicircleSumEvenNum 10 = 987369656 := by decide
private lemma semicircleSumEvenNum_11 : semicircleSumEvenNum 11 = 12228193432 := by decide
private lemma semicircleSumEvenNum_12 : semicircleSumEvenNum 12 = 154532114800 := by decide
private lemma semicircleSumEvenNum_13 : semicircleSumEvenNum 13 = 1986841476000 := by decide
private lemma semicircleSumEvenNum_14 : semicircleSumEvenNum 14 = 25928281261800 := by decide
private lemma semicircleSumEvenNum_15 : semicircleSumEvenNum 15 = 342787130211150 := by decide
private lemma semicircleSumEvenNum_16 : semicircleSumEvenNum 16 = 4583937702039300 := by decide

/-- Exact rational truncation check at `t = 0` (`N = 12`, slack `> 10⁻⁶`). -/
theorem quartet_rational_check_zero :
    let invXHi : ℚ := 268674357 / 500000000
    let qHi : ℚ := 1629209 / 31250000
    let r0Hi : ℚ := 4 * qHi
    (1 / (1 / qG0Hi + (qParamU - qParamV)) ≤ invXHi) ∧
    (qParamBeta ^ 2 / (1 / qG0Hi + (qParamU - qParamV)) ^ 2 ≤ qHi) ∧
    (r0Hi < 1) ∧
    (∑ j ∈ Finset.range 13, invXHi * qHi ^ j * semicircleSumEvenMoment j) +
      invXHi * qHi ^ 12 * semicircleSumEvenMoment 12 * (r0Hi / (1 - r0Hi)) <
      qG0Hi - 1 / 1000000 := by
  simp only [qG0Hi, qParamU, qParamV, qParamBeta, qParamB, semicircleSumEvenMoment,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    semicircleSumEvenNum_0, semicircleSumEvenNum_1, semicircleSumEvenNum_2,
    semicircleSumEvenNum_3, semicircleSumEvenNum_4, semicircleSumEvenNum_5,
    semicircleSumEvenNum_6, semicircleSumEvenNum_7, semicircleSumEvenNum_8,
    semicircleSumEvenNum_9, semicircleSumEvenNum_10, semicircleSumEvenNum_11,
    semicircleSumEvenNum_12]
  norm_num

/-- Exact rational truncation check at `t = 1` (`N = 16`, slack `> 10⁻⁶`). -/
theorem quartet_rational_check_one :
    let invXHi : ℚ := 250118217 / 250000000
    let qHi : ℚ := 90363903 / 500000000
    let r0Hi : ℚ := 4 * qHi
    (1 / (1 / qG1Hi + (qParamU + qParamV)) ≤ invXHi) ∧
    (qParamBeta ^ 2 / (1 / qG1Hi + (qParamU + qParamV)) ^ 2 ≤ qHi) ∧
    (r0Hi < 1) ∧
    (∑ j ∈ Finset.range 17, invXHi * qHi ^ j * semicircleSumEvenMoment j) +
      invXHi * qHi ^ 16 * semicircleSumEvenMoment 16 * (r0Hi / (1 - r0Hi)) <
      qG1Hi - 1 / 1000000 := by
  simp only [qG1Hi, qParamU, qParamV, qParamBeta, qParamB, semicircleSumEvenMoment,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    semicircleSumEvenNum_0, semicircleSumEvenNum_1, semicircleSumEvenNum_2,
    semicircleSumEvenNum_3, semicircleSumEvenNum_4, semicircleSumEvenNum_5,
    semicircleSumEvenNum_6, semicircleSumEvenNum_7, semicircleSumEvenNum_8,
    semicircleSumEvenNum_9, semicircleSumEvenNum_10, semicircleSumEvenNum_11,
    semicircleSumEvenNum_12, semicircleSumEvenNum_13, semicircleSumEvenNum_14,
    semicircleSumEvenNum_15, semicircleSumEvenNum_16]
  norm_num

private lemma semicircleCauchy_lt_of_rational_cert {β x gHi invXHi qHi : ℚ} {N : ℕ}
    (hβ : (0 : ℚ) < β) (hx : (0 : ℚ) < x)
    (hinvX : 1 / x ≤ invXHi) (hq : β ^ 2 / x ^ 2 ≤ qHi) (hr0 : 4 * qHi < 1)
    (hsum : (∑ j ∈ Finset.range (N + 1), invXHi * qHi ^ j * semicircleSumEvenMoment j) +
        invXHi * qHi ^ N * semicircleSumEvenMoment N * ((4 * qHi) / (1 - 4 * qHi)) <
      gHi - 1 / 1000000) :
    semicircleCauchy (β : ℝ) (x : ℝ) < (gHi : ℝ) - 1 / 1000000 := by
  have hβR : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβ
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hinvXR : 1 / (x : ℝ) ≤ (invXHi : ℝ) := by exact_mod_cast hinvX
  have hqR : (β : ℝ) ^ 2 / (x : ℝ) ^ 2 ≤ (qHi : ℝ) := by exact_mod_cast hq
  have hr0R : 4 * (qHi : ℝ) < 1 := by exact_mod_cast hr0
  have hinvX_nn : (0 : ℝ) ≤ (invXHi : ℝ) := le_trans (by positivity) hinvXR
  have hq_nn : (0 : ℝ) ≤ (qHi : ℝ) := le_trans (by positivity) hqR
  have hr₀_eq : (2 * (β : ℝ) / (x : ℝ)) ^ 2 = 4 * ((β : ℝ) ^ 2 / (x : ℝ) ^ 2) := by ring
  have hr₀_le : (2 * (β : ℝ) / (x : ℝ)) ^ 2 ≤ 4 * (qHi : ℝ) := by rw [hr₀_eq]; linarith
  have h2β_lt : 2 * (β : ℝ) < (x : ℝ) := by
    have hsq : (2 * (β : ℝ) / (x : ℝ)) ^ 2 < 1 := lt_of_le_of_lt hr₀_le hr0R
    have hdiv : 2 * (β : ℝ) / (x : ℝ) < 1 := by nlinarith
    exact (div_lt_one hxR).mp hdiv
  have htrunc := semicircleCauchy_le_trunc hβR h2β_lt N
  have hm_nn : ∀ j : ℕ, (0 : ℝ) ≤ (semicircleSumEvenMoment j : ℝ) := fun j => by
    simp only [semicircleSumEvenMoment, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow,
      Rat.cast_ofNat]
    positivity
  have hterm_le : ∀ j : ℕ,
      (β : ℝ) ^ (2 * j) * (semicircleSumEvenMoment j : ℝ) / (x : ℝ) ^ (2 * j + 1) ≤
      (invXHi : ℝ) * (qHi : ℝ) ^ j * (semicircleSumEvenMoment j : ℝ) := fun j => by
    have hrew : (β : ℝ) ^ (2 * j) * (semicircleSumEvenMoment j : ℝ) / (x : ℝ) ^ (2 * j + 1) =
        (1 / (x : ℝ)) * ((β : ℝ) ^ 2 / (x : ℝ) ^ 2) ^ j * (semicircleSumEvenMoment j : ℝ) := by
      rw [div_pow, ← pow_mul, ← pow_mul, pow_succ]
      field_simp [hxR.ne']
    rw [hrew]
    refine mul_le_mul_of_nonneg_right ?_ (hm_nn j)
    exact mul_le_mul hinvXR (pow_le_pow_left₀ (by positivity) hqR j) (by positivity) hinvX_nn
  have hfrac_le : (2 * (β : ℝ) / (x : ℝ)) ^ 2 / (1 - (2 * (β : ℝ) / (x : ℝ)) ^ 2) ≤
      4 * (qHi : ℝ) / (1 - 4 * (qHi : ℝ)) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hsum_le :
      (∑ j ∈ Finset.range (N + 1),
        (β : ℝ) ^ (2 * j) * (semicircleSumEvenMoment j : ℝ) / (x : ℝ) ^ (2 * j + 1)) +
      ((β : ℝ) ^ (2 * N) * (semicircleSumEvenMoment N : ℝ) / (x : ℝ) ^ (2 * N + 1)) *
        ((2 * (β : ℝ) / (x : ℝ)) ^ 2 / (1 - (2 * (β : ℝ) / (x : ℝ)) ^ 2)) ≤
      (∑ j ∈ Finset.range (N + 1),
        (invXHi : ℝ) * (qHi : ℝ) ^ j * (semicircleSumEvenMoment j : ℝ)) +
      (invXHi : ℝ) * (qHi : ℝ) ^ N * (semicircleSumEvenMoment N : ℝ) *
        (4 * (qHi : ℝ) / (1 - 4 * (qHi : ℝ))) := by
    refine add_le_add (Finset.sum_le_sum fun j _ => hterm_le j) ?_
    exact mul_le_mul (hterm_le N) hfrac_le (div_nonneg (sq_nonneg _) (by linarith))
      (mul_nonneg (mul_nonneg hinvX_nn (pow_nonneg hq_nn N)) (hm_nn N))
  have hsumR : (∑ j ∈ Finset.range (N + 1),
        (invXHi : ℝ) * (qHi : ℝ) ^ j * (semicircleSumEvenMoment j : ℝ)) +
      (invXHi : ℝ) * (qHi : ℝ) ^ N * (semicircleSumEvenMoment N : ℝ) *
        (4 * (qHi : ℝ) / (1 - 4 * (qHi : ℝ))) < (gHi : ℝ) - 1 / 1000000 := by
    simpa only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
      Rat.cast_sum, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hsum
  exact lt_of_le_of_lt (htrunc.trans hsum_le) hsumR

/-- Analytic Cauchy-transform supersolution certificate at `t = 0`:
`G_{β h}(1 / g₀ + u - v) < g₀ - 10⁻⁶`. -/
theorem quartet_cauchy_cert_zero :
    semicircleCauchy (qParamBeta : ℝ) (1 / (qG0Hi : ℝ) + ((qParamU : ℝ) - (qParamV : ℝ))) <
      (qG0Hi : ℝ) - 1 / 1000000 := by
  rcases quartet_rational_check_zero with ⟨h1, h2, h3, h4⟩
  have h := semicircleCauchy_lt_of_rational_cert (β := qParamBeta)
    (x := 1 / qG0Hi + (qParamU - qParamV)) (gHi := qG0Hi)
    (invXHi := 268674357 / 500000000) (qHi := 1629209 / 31250000) (N := 12)
    (by simp [qParamBeta, qParamB]) (by simp [qG0Hi, qParamU, qParamV]; norm_num) h1 h2 h3 h4
  simpa only [Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_one] using h

/-- Analytic Cauchy-transform supersolution certificate at `t = 1`:
`G_{β h}(1 / g₁ + u + v) < g₁ - 10⁻⁶`. -/
theorem quartet_cauchy_cert_one :
    semicircleCauchy (qParamBeta : ℝ) (1 / (qG1Hi : ℝ) + ((qParamU : ℝ) + (qParamV : ℝ))) <
      (qG1Hi : ℝ) - 1 / 1000000 := by
  rcases quartet_rational_check_one with ⟨h1, h2, h3, h4⟩
  have h := semicircleCauchy_lt_of_rational_cert (β := qParamBeta)
    (x := 1 / qG1Hi + (qParamU + qParamV)) (gHi := qG1Hi)
    (invXHi := 250118217 / 250000000) (qHi := 90363903 / 500000000) (N := 16)
    (by simp [qParamBeta, qParamB]) (by simp [qG1Hi, qParamU, qParamV]; norm_num) h1 h2 h3 h4
  simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_one] using h

end QuartetCertificate

end Paley.Quartet

end
