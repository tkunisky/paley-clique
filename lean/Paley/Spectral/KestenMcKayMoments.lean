/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Paley.Frozen.Defs.KestenMcKayDensity

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Chebyshev Moments of the Kesten–McKay Density `KM(d)`

Computes the exact Chebyshev moments of `kestenMcKayDensity d hd` (`d ≥ 2`) on
`[-2 √(d - 1), 2 √(d - 1)]`:
- `kestenMcKayDensity_nonneg`: `0 ≤ kestenMcKayDensity d hd x`.
- `integral_kestenMcKay_chebyshev_T`:
 `∫ x in (-2√(d-1))..(2√(d-1)), T_m(x / (2√(d-1))) * kestenMcKayDensity d hd x`
 equals `1` for `m = 0`, `-(d - 2) / (2 * (d - 1)^(m / 2))` for even `m ≥ 2`, and `0` for odd `m`.
- `integral_kestenMcKay_eq_one`: `KM(d)` is a probability density on `[-2√(d-1), 2√(d-1)]`.
-/

open MeasureTheory intervalIntegral

public section

namespace Paley.Spectral

/-- `kestenMcKayDensity d hd x ≥ 0` everywhere. -/
lemma kestenMcKayDensity_nonneg {d : ℝ} (hd : 2 ≤ d) (x : ℝ) :
    0 ≤ kestenMcKayDensity d hd x := by
  unfold kestenMcKayDensity
  split_ifs with h
  · have h1 : 0 < d - 1 := by linarith
    have hlt : x ^ 2 < 4 * (d - 1) := by
      have hsq : |x| ^ 2 < (2 * Real.sqrt (d - 1)) ^ 2 :=
        sq_lt_sq' (by linarith [abs_nonneg x, Real.sqrt_nonneg (d - 1)]) h
      rw [sq_abs, mul_pow, Real.sq_sqrt h1.le] at hsq
      linarith
    have hden : 0 < d ^ 2 - x ^ 2 := by nlinarith [sq_nonneg (d - 2)]
    positivity
  · rfl

/-- Elementary cosine orthogonality: `∫_0^π cos (k θ) dθ = if k = 0 then π else 0`. -/
private lemma integral_cos_nat_zero_pi (k : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ) = if k = 0 then Real.pi else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [ite_eq_right hk]
    have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t => Real.sin ((k : ℝ) * t) / (k : ℝ)) (Real.cos ((k : ℝ) * θ)) θ := by
      intro θ _
      have h1 := ((Real.hasDerivAt_sin ((k : ℝ) * θ)).comp θ
        ((hasDerivAt_id θ).const_mul (k : ℝ))).div_const (k : ℝ)
      simpa [mul_div_cancel_right₀ _ hkR] using h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t => Real.cos ((k : ℝ) * t)).intervalIntegrable 0 Real.pi)]
    simp [Real.sin_nat_mul_pi]

/-- Orthogonality of `cos (m θ)` and `cos (n θ)` on `[0, π]`. -/
private lemma integral_cos_mul_cos_zero_pi (m n : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((m : ℝ) * θ) * Real.cos ((n : ℝ) * θ) =
      if m = n then (if m = 0 then Real.pi else Real.pi / 2) else 0 := by
  have hprod : ∀ θ : ℝ, Real.cos ((m : ℝ) * θ) * Real.cos ((n : ℝ) * θ) =
      (1 / 2 : ℝ) * (Real.cos (((m + n : ℕ) : ℝ) * θ) +
        Real.cos ((((m : ℤ) - (n : ℤ)).natAbs : ℝ) * θ)) := fun θ => by
    have h1 := Real.cos_add ((m : ℝ) * θ) ((n : ℝ) * θ)
    have h2 := Real.cos_sub ((m : ℝ) * θ) ((n : ℝ) * θ)
    have ha : (m : ℝ) * θ + (n : ℝ) * θ = ((m + n : ℕ) : ℝ) * θ := by push_cast; ring
    have hb : Real.cos ((m : ℝ) * θ - (n : ℝ) * θ) =
        Real.cos ((((m : ℤ) - (n : ℤ)).natAbs : ℝ) * θ) := by
      rcases le_or_gt n m with h | h
      · have : (((m : ℤ) - (n : ℤ)).natAbs : ℝ) = (m : ℝ) - (n : ℝ) := by
          have : ((m : ℤ) - (n : ℤ)).natAbs = m - n := by omega
          rw [this, Nat.cast_sub h]
        rw [this]; congr 1; ring
      · have : (((m : ℤ) - (n : ℤ)).natAbs : ℝ) = (n : ℝ) - (m : ℝ) := by
          have : ((m : ℤ) - (n : ℤ)).natAbs = n - m := by omega
          rw [this, Nat.cast_sub h.le]
        rw [this, ← Real.cos_neg]; congr 1; ring
    rw [ha] at h1; rw [hb] at h2; linarith
  simp_rw [hprod]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add
      ((by fun_prop : Continuous fun θ => Real.cos (((m + n : ℕ) : ℝ) * θ)).intervalIntegrable
        0 Real.pi)
      ((by fun_prop : Continuous fun θ =>
        Real.cos ((((m : ℤ) - (n : ℤ)).natAbs : ℝ) * θ)).intervalIntegrable 0 Real.pi),
    integral_cos_nat_zero_pi (m + n), integral_cos_nat_zero_pi ((m : ℤ) - (n : ℤ)).natAbs]
  by_cases hmn : m = n
  · subst hmn
    by_cases hm : m = 0
    · subst hm; simp; ring
    · simp [hm]; ring
  · have hne1 : m + n ≠ 0 := by omega
    have hne2 : ((m : ℤ) - (n : ℤ)).natAbs ≠ 0 := by omega
    rw [ite_eq_right hne1, ite_eq_right hne2, ite_eq_right hmn]; ring

/-- Trigonometric evaluation of `T_m(cos θ) = cos (m θ)`. -/
private lemma chebyshev_T_cos (m : ℕ) (θ : ℝ) :
    (Polynomial.Chebyshev.T ℝ m).eval (Real.cos θ) = Real.cos ((m : ℝ) * θ) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => simp [Polynomial.Chebyshev.T_zero]
    | 1 => simp [Polynomial.Chebyshev.T_one]
    | m + 2 =>
      rw [show ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 by push_cast; rfl, Polynomial.Chebyshev.T_add_two]
      have h1_eq : ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) := by push_cast; rfl
      simp only [h1_eq, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, ih (m + 1) (by omega), ih m (by omega)]
      push_cast
      have h1 := Real.cos_add (((m : ℝ) + 1) * θ) θ
      have h2 := Real.cos_sub (((m : ℝ) + 1) * θ) θ
      rw [show ((m : ℝ) + 1) * θ + θ = ((m : ℝ) + 2) * θ by ring] at h1
      rw [show ((m : ℝ) + 1) * θ - θ = (m : ℝ) * θ by ring] at h2
      linarith

/-- Change of variables `x = 2 √(d - 1) cos θ` for Kesten–McKay integrals. -/
private lemma integral_kestenMcKay_eq_cos {d : ℝ} (hd : 2 ≤ d) (f : ℝ → ℝ) :
    ∫ x in (-2 * Real.sqrt (d - 1))..(2 * Real.sqrt (d - 1)),
        f x * kestenMcKayDensity d hd x =
      (1 / Real.pi) *
        ∫ θ in (0 : ℝ)..Real.pi,
          f (2 * Real.sqrt (d - 1) * Real.cos θ) *
            (2 * d * (d - 1) * Real.sin θ ^ 2 / (d ^ 2 - 4 * (d - 1) * Real.cos θ ^ 2)) := by
  set R : ℝ := 2 * Real.sqrt (d - 1)
  have hd1 : 0 < d - 1 := by linarith
  have hR_pos : 0 < R := by positivity
  rw [show -2 * Real.sqrt (d - 1) = -R by ring,
    intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    intervalIntegral.integral_of_le Real.pi_pos.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  let g : ℝ → ℝ := fun θ => R * Real.cos θ
  have himg : g '' Set.Ioo (0 : ℝ) Real.pi = Set.Ioo (-R) R := by
    ext y; simp only [Set.mem_image, Set.mem_Ioo, g]
    constructor
    · rintro ⟨θ, ⟨h0, hpi⟩, rfl⟩
      have h1 : -1 < Real.cos θ := by
        simpa [Real.cos_pi] using Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨h0.le, hpi.le⟩)
          (Set.mem_Icc.mpr ⟨Real.pi_pos.le, le_rfl⟩) hpi
      have h2 : Real.cos θ < 1 := by
        simpa [Real.cos_zero] using Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_rfl, Real.pi_pos.le⟩)
          (Set.mem_Icc.mpr ⟨h0.le, hpi.le⟩) h0
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      have hdiv1 : -1 < y / R := by rw [lt_div_iff₀ hR_pos]; linarith
      have hdiv2 : y / R < 1 := by rw [div_lt_iff₀ hR_pos]; linarith
      refine ⟨Real.arccos (y / R), ⟨Real.arccos_pos.mpr hdiv2, Real.arccos_lt_pi.mpr hdiv1⟩, ?_⟩
      rw [Real.cos_arccos hdiv1.le hdiv2.le, mul_div_cancel₀ _ hR_pos.ne']
  have hinj : Set.InjOn g (Set.Ioo 0 Real.pi) := fun a ha b hb h =>
    Real.strictAntiOn_cos.injOn (Set.Ioo_subset_Icc_self ha) (Set.Ioo_subset_Icc_self hb)
      (mul_left_cancel₀ hR_pos.ne' h)
  have hderiv : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
      HasDerivWithinAt g (-R * Real.sin θ) (Set.Ioo 0 Real.pi) θ := fun θ _ => by
    simpa [g, mul_neg] using ((Real.hasDerivAt_cos θ).const_mul R).hasDerivWithinAt
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hcos_lt1 : |Real.cos θ| < 1 := by
    rw [abs_lt]
    refine ⟨?_, ?_⟩
    · simpa [Real.cos_pi] using Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨hθ.1.le, hθ.2.le⟩)
        (Set.mem_Icc.mpr ⟨Real.pi_pos.le, le_rfl⟩) hθ.2
    · simpa [Real.cos_zero] using Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_rfl, Real.pi_pos.le⟩)
        (Set.mem_Icc.mpr ⟨hθ.1.le, hθ.2.le⟩) hθ.1
  have habs_lt : |R * Real.cos θ| < 2 * Real.sqrt (d - 1) := by
    rw [abs_mul, abs_of_pos hR_pos]; nlinarith
  have hR2 : R ^ 2 = 4 * (d - 1) := by
    simp only [R]; rw [mul_pow, Real.sq_sqrt hd1.le]; norm_num
  have hsq : Real.sqrt (4 * (d - 1) - (R * Real.cos θ) ^ 2) = R * Real.sin θ := by
    have h1 : 4 * (d - 1) - (R * Real.cos θ) ^ 2 = (R * Real.sin θ) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq θ
      have hRsq : R ^ 2 = 4 * (d - 1) := hR2
      rw [mul_pow, mul_pow]
      nlinarith [hRsq, hsc]
    rw [h1, Real.sqrt_sq (by positivity)]
  have hden : d ^ 2 - (R * Real.cos θ) ^ 2 = d ^ 2 - 4 * (d - 1) * Real.cos θ ^ 2 := by
    rw [mul_pow, hR2]
  simp only [g, kestenMcKayDensity]
  rw [ite_eq_left habs_lt]
  simp only [smul_eq_mul, abs_mul, abs_neg, abs_of_pos hR_pos, abs_of_pos hsin_pos, hsq, hden]
  have hden_ne : d ^ 2 - 4 * (d - 1) * Real.cos θ ^ 2 ≠ 0 := by
    have hcsq : Real.cos θ ^ 2 < 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (Real.cos θ)]
    nlinarith [sq_nonneg (d - 2)]
  have hR_mul : R * R = 4 * (d - 1) := by simpa [sq] using hR2
  set den : ℝ := d ^ 2 - 4 * (d - 1) * Real.cos θ ^ 2
  have hden2 : 2 * Real.pi * den ≠ 0 := by positivity
  apply mul_right_cancel₀ hden2
  calc R * Real.sin θ * (f (R * Real.cos θ) * (d * (R * Real.sin θ) / (2 * Real.pi * den))) *
          (2 * Real.pi * den)
      = R * Real.sin θ * f (R * Real.cos θ) *
          ((d * (R * Real.sin θ) / (2 * Real.pi * den)) * (2 * Real.pi * den)) := by ring
    _ = R * Real.sin θ * f (R * Real.cos θ) * (d * (R * Real.sin θ)) := by
          rw [div_mul_cancel₀ _ hden2]
    _ = (R * R) * (Real.sin θ ^ 2 * d * f (R * Real.cos θ)) := by ring
    _ = (4 * (d - 1)) * (Real.sin θ ^ 2 * d * f (R * Real.cos θ)) := by rw [hR_mul]
    _ = 2 * f (R * Real.cos θ) * ((2 * d * (d - 1) * Real.sin θ ^ 2 / den) * den) := by
          rw [div_mul_cancel₀ _ hden_ne]; ring
    _ = (1 / Real.pi * Real.pi) *
          (2 * f (R * Real.cos θ) * ((2 * d * (d - 1) * Real.sin θ ^ 2 / den) * den)) := by
          rw [one_div_mul_cancel Real.pi_ne_zero, one_mul]
    _ = 1 / Real.pi * (f (R * Real.cos θ) * (2 * d * (d - 1) * Real.sin θ ^ 2 / den)) *
          (2 * Real.pi * den) := by ring

/-- Poisson kernel Fourier series for `0 < r < 1`:
`(1 - r²) / (1 + r² - 2 r cos φ) = 1 + 2 ∑' k : ℕ, r^(k+1) * cos ((k+1) φ)`. -/
private lemma poisson_kernel_tsum {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (φ : ℝ) :
    (1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos φ) =
      1 + 2 * ∑' k : ℕ, r ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * φ) := by
  let z : ℂ := (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
  have hz_norm : ‖z‖ < 1 := by
    have h1 : ‖Complex.exp ((φ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
    simp only [z, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, h1, mul_one, hr1]
  have hgeom : (1 - z)⁻¹ = ∑' k : ℕ, z ^ k := (tsum_geometric_of_norm_lt_one hz_norm).symm
  have h1z : (1 + z) / (1 - z) = 1 + 2 * ∑' k : ℕ, z ^ (k + 1) := by
    have hne : (1 : ℂ) - z ≠ 0 := by
      intro h0; have : z = 1 := (sub_eq_zero.mp h0).symm
      rw [this, norm_one] at hz_norm; exact lt_irrefl 1 hz_norm
    have hsum : Summable (fun k : ℕ => z ^ k) := summable_geometric_of_norm_lt_one hz_norm
    have hshift : (∑' k : ℕ, z ^ k) = 1 + ∑' k : ℕ, z ^ (k + 1) := by
      rw [hsum.tsum_eq_zero_add]; simp
    have halg : (1 + z) / (1 - z) = 2 * (1 - z)⁻¹ - 1 := by field_simp [hne]; ring
    rw [halg, hgeom, hshift]; ring
  -- Take real parts of both sides!
  have hre_lhs : ((1 + z) / (1 - z)).re = (1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos φ) := by
    have hz_re : z.re = r * Real.cos φ := by
      simp [z, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hz_im : z.im = r * Real.sin φ := by
      simp [z, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hnormsq : Complex.normSq (1 - z) = 1 + r ^ 2 - 2 * r * Real.cos φ := by
      rw [Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub,
        hz_re, hz_im]
      nlinarith [Real.sin_sq_add_cos_sq φ]
    rw [Complex.div_re, hnormsq]
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.add_im, Complex.sub_im,
      Complex.one_im, zero_add, zero_sub, hz_re, hz_im]
    have h1 : (1 + r * Real.cos φ) * (1 - r * Real.cos φ) + r * Real.sin φ * -(r * Real.sin φ) =
        1 - r ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq φ]
    rw [← add_div, h1]
  have hsumm : Summable fun k : ℕ => z ^ (k + 1) := by
    have h := summable_geometric_of_norm_lt_one hz_norm
    exact (summable_nat_add_iff 1).mpr h
  have hre_rhs : (1 + 2 * ∑' k : ℕ, z ^ (k + 1)).re =
      1 + 2 * ∑' k : ℕ, r ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * φ) := by
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero]
    congr 2
    rw [Complex.re_tsum hsumm]
    refine tsum_congr fun k => ?_
    have hz_pow : z ^ (k + 1) = ((r ^ (k + 1) : ℝ) : ℂ) *
        Complex.exp (((((k + 1 : ℕ) : ℝ) * φ : ℝ) : ℂ) * Complex.I) := by
      simp only [z, mul_pow, ← Complex.exp_natCast_mul, Complex.ofReal_pow]
      congr 2; push_cast; ring
    rw [hz_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re]; ring
  rw [← hre_lhs, h1z, hre_rhs]

/-- Fourier cosine series of the Kesten–McKay trigonometric weight for `d > 2`. -/
private lemma kestenMcKay_trig_weight {d : ℝ} (hd_gt : 2 < d) (θ : ℝ) :
    2 * d * (d - 1) * Real.sin θ ^ 2 / (d ^ 2 - 4 * (d - 1) * Real.cos θ ^ 2) =
      1 - (d - 2) * ∑' k : ℕ, (1 / (d - 1)) ^ (k + 1) * Real.cos (((2 * (k + 1) : ℕ) : ℝ) * θ) := by
  have hd1 : 0 < d - 1 := by linarith
  set r : ℝ := 1 / (d - 1)
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := (div_lt_one hd1).mpr (by linarith)
  have hpois := poisson_kernel_tsum hr0 hr1 (2 * θ)
  have halg : 2 * d * (d - 1) * Real.sin θ ^ 2 / (d ^ 2 - 4 * (d - 1) * Real.cos θ ^ 2) =
      1 - ((d - 2) / 2) * ((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos (2 * θ)) - 1) := by
    have hcos2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
    have hsin2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
    have hden1 : d ^ 2 - 4 * (d - 1) * Real.cos θ ^ 2 ≠ 0 := by
      have : Real.cos θ ^ 2 ≤ 1 := Real.cos_sq_le_one θ
      nlinarith [sq_nonneg (d - 2)]
    have hden_rel : (d - 1) ^ 2 * (1 + r ^ 2 - 2 * r * (2 * Real.cos θ ^ 2 - 1)) =
        d ^ 2 - 4 * (d - 1) * Real.cos θ ^ 2 := by
      simp only [r]; field_simp [hd1.ne']; ring
    have hnum_rel : (d - 1) ^ 2 * (1 - r ^ 2) = d * (d - 2) := by
      simp only [r]; field_simp [hd1.ne']; ring
    rw [hcos2, hsin2]
    have hfrac : (1 - r ^ 2) / (1 + r ^ 2 - 2 * r * (2 * Real.cos θ ^ 2 - 1)) =
        d * (d - 2) / (d ^ 2 - 4 * (d - 1) * Real.cos θ ^ 2) := by
      rw [← hnum_rel, ← hden_rel, mul_div_mul_left _ _ (pow_ne_zero 2 hd1.ne')]
    rw [hfrac]
    apply mul_right_cancel₀ hden1
    rw [div_mul_cancel₀ _ hden1, sub_mul, one_mul, mul_assoc ((d - 2) / 2), sub_mul, one_mul,
      div_mul_cancel₀ _ hden1]
    ring
  rw [halg, hpois]
  have harg : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * (2 * θ) = ((2 * (k + 1) : ℕ) : ℝ) * θ := fun k => by
    push_cast; ring
  simp_rw [harg]; ring

/-- Exact Chebyshev moments of `kestenMcKayDensity d hd` (`d ≥ 2`):
`∫_{-2√(d-1)}^{2√(d-1)} T_m(x / (2√(d-1))) KM(d)(x) dx` is `1` for `m = 0`,
`-(d - 2) / (2 (d - 1)^(m/2))` for even `m ≥ 2`, and `0` for odd `m`. -/
theorem integral_kestenMcKay_chebyshev_T {d : ℝ} (hd : 2 ≤ d) (m : ℕ) :
    ∫ x in (-2 * Real.sqrt (d - 1))..(2 * Real.sqrt (d - 1)),
        (Polynomial.Chebyshev.T ℝ m).eval (x / (2 * Real.sqrt (d - 1))) *
          kestenMcKayDensity d hd x =
      if m = 0 then 1
      else if Even m then -(d - 2) / (2 * (d - 1) ^ (m / 2))
      else 0 := by
  have hd1 : 0 < d - 1 := by linarith
  have hR_ne : 2 * Real.sqrt (d - 1) ≠ 0 := by positivity
  rw [integral_kestenMcKay_eq_cos hd]
  have hcos : ∀ θ : ℝ,
      (Polynomial.Chebyshev.T ℝ m).eval
          (2 * Real.sqrt (d - 1) * Real.cos θ / (2 * Real.sqrt (d - 1))) =
        Real.cos ((m : ℝ) * θ) := fun θ => by
    rw [mul_div_cancel_left₀ _ hR_ne, chebyshev_T_cos]
  simp_rw [hcos]
  by_cases hd2 : d = 2
  · subst hd2
    have hsimp : ∀ θ : ℝ,
        Real.cos ((m : ℝ) * θ) *
          (2 * 2 * (2 - 1) * Real.sin θ ^ 2 / (2 ^ 2 - 4 * (2 - 1) * Real.cos θ ^ 2)) =
        if Real.sin θ = 0 then 0 else Real.cos ((m : ℝ) * θ) := fun θ => by
      have hden : (2 : ℝ) ^ 2 - 4 * (2 - 1) * Real.cos θ ^ 2 = 4 * Real.sin θ ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq θ]
      rw [hden]
      by_cases hs : Real.sin θ = 0
      · simp [hs]
      · simp only [hs, ↓reduceIte]
        have hs2 : 4 * Real.sin θ ^ 2 ≠ 0 := by positivity
        field_simp [hs2]; ring
    have hae : (fun θ : ℝ => Real.cos ((m : ℝ) * θ) *
          (2 * 2 * (2 - 1) * Real.sin θ ^ 2 / (2 ^ 2 - 4 * (2 - 1) * Real.cos θ ^ 2)))
          =ᶠ[ae (volume.restrict (Set.Ioc 0 Real.pi))]
        fun θ => Real.cos ((m : ℝ) * θ) := by
      change ∀ᵐ θ ∂volume.restrict (Set.Ioc 0 Real.pi),
        Real.cos ((m : ℝ) * θ) *
          (2 * 2 * (2 - 1) * Real.sin θ ^ 2 / (2 ^ 2 - 4 * (2 - 1) * Real.cos θ ^ 2)) =
        Real.cos ((m : ℝ) * θ)
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine ae_iff.mpr ?_
      have hsub : {θ : ℝ | ¬ (θ ∈ Set.Ioc 0 Real.pi →
          Real.cos ((m : ℝ) * θ) *
            (2 * 2 * (2 - 1) * Real.sin θ ^ 2 / (2 ^ 2 - 4 * (2 - 1) * Real.cos θ ^ 2)) =
          Real.cos ((m : ℝ) * θ))} ⊆ {Real.pi} := by
        intro θ hθ
        simp only [Set.mem_ofPred_eq, not_imp] at hθ
        rcases hθ with ⟨⟨h0, hle⟩, hne⟩
        by_contra hpi
        have hlt : θ < Real.pi := lt_of_le_of_ne hle hpi
        have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi h0 hlt).ne'
        exact hne (by rw [hsimp θ, ite_eq_right hsin])
      exact measure_mono_null hsub (measure_singleton _)
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, MeasureTheory.integral_congr_ae hae,
      ← intervalIntegral.integral_of_le Real.pi_pos.le, integral_cos_nat_zero_pi m]
    by_cases hm : m = 0
    · simp [hm, Real.pi_ne_zero]
    · by_cases hev : Even m <;> simp [hm, hev]
  · -- Strict case `d > 2`: apply `kestenMcKay_trig_weight`!
    have hd_gt : 2 < d := lt_of_le_of_ne hd (Ne.symm hd2)
    set r : ℝ := 1 / (d - 1)
    have hr0 : 0 < r := by positivity
    have hr1 : r < 1 := (div_lt_one hd1).mpr (by linarith)
    have hweight : ∀ θ : ℝ,
        2 * d * (d - 1) * Real.sin θ ^ 2 / (d ^ 2 - 4 * (d - 1) * Real.cos θ ^ 2) =
          1 - (d - 2) * ∑' k : ℕ, r ^ (k + 1) * Real.cos (((2 * (k + 1) : ℕ) : ℝ) * θ) :=
      kestenMcKay_trig_weight hd_gt
    simp_rw [hweight, mul_sub, mul_one, ← tsum_mul_left]
    -- Dominated convergence (`intervalIntegral.integral_tsum` via `MeasureTheory.integral_tsum`)!
    have htsum_int :
        ∫ θ in (0 : ℝ)..Real.pi,
          (Real.cos ((m : ℝ) * θ) -
            (d - 2) * ∑' k : ℕ, Real.cos ((m : ℝ) * θ) *
              (r ^ (k + 1) * Real.cos (((2 * (k + 1) : ℕ) : ℝ) * θ))) =
        (∫ θ in (0 : ℝ)..Real.pi, Real.cos ((m : ℝ) * θ)) -
          (d - 2) * ∑' k : ℕ, r ^ (k + 1) *
            ∫ θ in (0 : ℝ)..Real.pi,
              Real.cos ((m : ℝ) * θ) * Real.cos (((2 * (k + 1) : ℕ) : ℝ) * θ) := by
      let u : ℕ → ℝ → ℝ := fun k θ =>
        Real.cos ((m : ℝ) * θ) * (r ^ (k + 1) * Real.cos (((2 * (k + 1) : ℕ) : ℝ) * θ))
      have hu_int : ∀ k : ℕ, IntegrableOn (u k) (Set.Ioc 0 Real.pi) := fun k =>
        (by fun_prop : Continuous (u k)).continuousOn.integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self
      have hu_norm : Summable fun k : ℕ => ∫ θ in Set.Ioc 0 Real.pi, ‖u k θ‖ := by
        have hdom : ∀ k : ℕ, ∫ θ in Set.Ioc 0 Real.pi, ‖u k θ‖ ≤ Real.pi * r ^ (k + 1) := by
          intro k
          calc ∫ θ in Set.Ioc 0 Real.pi, ‖u k θ‖
              ≤ ∫ _θ in Set.Ioc 0 Real.pi, r ^ (k + 1) := by
                refine MeasureTheory.setIntegral_mono_on (hu_int k).norm
                  (integrableOn_const (by simp [Real.volume_Ioc])) measurableSet_Ioc fun θ _ => ?_
                simp only [u, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hr0 (k + 1))]
                have h1 := Real.abs_cos_le_one ((m : ℝ) * θ)
                have h2 := Real.abs_cos_le_one (((2 * (k + 1) : ℕ) : ℝ) * θ)
                calc |Real.cos ((m : ℝ) * θ)| *
                      (r ^ (k + 1) * |Real.cos (((2 * (k + 1) : ℕ) : ℝ) * θ)|)
                    ≤ 1 * (r ^ (k + 1) * 1) :=
                      mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (pow_nonneg hr0.le _))
                        (by positivity) zero_le_one
                  _ = r ^ (k + 1) := by ring
            _ = Real.pi * r ^ (k + 1) := by
                rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
                  Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]; ring
        have hgeom : Summable fun k : ℕ => Real.pi * r ^ (k + 1) :=
          ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr0.le hr1)).mul_left Real.pi
        exact Summable.of_nonneg_of_le (fun k => MeasureTheory.setIntegral_nonneg measurableSet_Ioc
          fun _ _ => norm_nonneg _) hdom hgeom
      have htsum_eq : ∫ θ in (0 : ℝ)..Real.pi, ∑' k : ℕ, u k θ =
          ∑' k : ℕ, ∫ θ in (0 : ℝ)..Real.pi, u k θ := by
        simp only [intervalIntegral.integral_of_le Real.pi_pos.le]
        exact (MeasureTheory.integral_tsum_of_summable_integral_norm hu_int hu_norm).symm
      have hsum_int : IntervalIntegrable (fun θ => ∑' k : ℕ, u k θ) volume 0 Real.pi := by
        have hsum_eq : (fun θ : ℝ => ∑' k : ℕ, u k θ) = fun θ =>
            (d - 2)⁻¹ * (Real.cos ((m : ℝ) * θ) - Real.cos ((m : ℝ) * θ) *
              (2 * d * (d - 1) * Real.sin θ ^ 2 / (d ^ 2 - 4 * (d - 1) * Real.cos θ ^ 2))) := by
          ext θ
          have hw := hweight θ
          have hmul : ∑' k : ℕ, u k θ = Real.cos ((m : ℝ) * θ) *
              ∑' k : ℕ, r ^ (k + 1) * Real.cos (((2 * (k + 1) : ℕ) : ℝ) * θ) := by
            simp only [u, tsum_mul_left]
          have hd2_ne : d - 2 ≠ 0 := by linarith
          have h1 : (d - 2) * ∑' k : ℕ, r ^ (k + 1) *
              Real.cos (((2 * (k + 1) : ℕ) : ℝ) * θ) =
              1 - 2 * d * (d - 1) * Real.sin θ ^ 2 /
                (d ^ 2 - 4 * (d - 1) * Real.cos θ ^ 2) := by linarith
          rw [hmul]
          apply mul_left_cancel₀ hd2_ne
          rw [mul_inv_cancel_left₀ hd2_ne]
          calc (d - 2) * (Real.cos ((m : ℝ) * θ) *
                ∑' k : ℕ, r ^ (k + 1) * Real.cos (((2 * (k + 1) : ℕ) : ℝ) * θ))
              = Real.cos ((m : ℝ) * θ) * ((d - 2) *
                  ∑' k : ℕ, r ^ (k + 1) * Real.cos (((2 * (k + 1) : ℕ) : ℝ) * θ)) := by ring
            _ = Real.cos ((m : ℝ) * θ) * (1 - 2 * d * (d - 1) * Real.sin θ ^ 2 /
                  (d ^ 2 - 4 * (d - 1) * Real.cos θ ^ 2)) := by rw [h1]
            _ = _ := by ring
        rw [hsum_eq]
        have hcont : Continuous fun θ : ℝ => (d - 2)⁻¹ * (Real.cos ((m : ℝ) * θ) -
            Real.cos ((m : ℝ) * θ) * (2 * d * (d - 1) * Real.sin θ ^ 2 /
              (d ^ 2 - 4 * (d - 1) * Real.cos θ ^ 2))) := by
          refine Continuous.mul continuous_const (Continuous.sub (by fun_prop)
            (Continuous.mul (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop) fun θ => ?_)))
          have : Real.cos θ ^ 2 ≤ 1 := Real.cos_sq_le_one θ
          nlinarith [sq_nonneg (d - 2)]
        exact hcont.intervalIntegrable 0 Real.pi
      have hrew : (fun θ : ℝ => Real.cos ((m : ℝ) * θ) -
          (d - 2) * ∑' k : ℕ, Real.cos ((m : ℝ) * θ) *
            (r ^ (k + 1) * Real.cos (((2 * (k + 1) : ℕ) : ℝ) * θ))) =
          fun θ => Real.cos ((m : ℝ) * θ) - (d - 2) * ∑' k : ℕ, u k θ := rfl
      rw [hrew, intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun θ => Real.cos ((m : ℝ) * θ)).intervalIntegrable 0 Real.pi)
        (hsum_int.const_mul (d - 2)), intervalIntegral.integral_const_mul, htsum_eq]
      congr 2
      refine tsum_congr fun k => ?_
      have : (fun θ : ℝ => u k θ) = fun θ => r ^ (k + 1) *
          (Real.cos ((m : ℝ) * θ) * Real.cos (((2 * (k + 1) : ℕ) : ℝ) * θ)) := by
        ext θ; simp [u]; ring
      rw [this, intervalIntegral.integral_const_mul]
    rw [show (fun θ : ℝ => Real.cos ((m : ℝ) * θ) -
          ∑' k : ℕ, Real.cos ((m : ℝ) * θ) *
            ((d - 2) * (r ^ (k + 1) * Real.cos (((2 * (k + 1) : ℕ) : ℝ) * θ)))) =
        fun θ => Real.cos ((m : ℝ) * θ) -
          (d - 2) * ∑' k : ℕ, Real.cos ((m : ℝ) * θ) *
            (r ^ (k + 1) * Real.cos (((2 * (k + 1) : ℕ) : ℝ) * θ)) by
      ext θ; rw [← tsum_mul_left]; congr 2; ext k; ring]
    rw [htsum_int, integral_cos_nat_zero_pi m]
    simp_rw [integral_cos_mul_cos_zero_pi m]
    by_cases hm : m = 0
    · subst hm
      have hts0 : ∑' k : ℕ, r ^ (k + 1) *
          (if 0 = 2 * (k + 1) then (if 0 = 0 then Real.pi else Real.pi / 2) else 0) = 0 := by
        rw [tsum_congr fun k => by rw [ite_eq_right (by omega : (0 : ℕ) ≠ 2 * (k + 1)), mul_zero],
          tsum_zero]
      rw [hts0]; simp [Real.pi_ne_zero]
    · by_cases hev : Even m
      · rcases hev with ⟨j, hj⟩
        have hts : ∑' k : ℕ, r ^ (k + 1) *
            (if m = 2 * (k + 1) then (if m = 0 then Real.pi else Real.pi / 2) else 0) =
            r ^ j * (Real.pi / 2) := by
          rw [tsum_eq_single (j - 1)]
          · rw [show j - 1 + 1 = j by omega, ite_eq_left (by omega : m = 2 * j), ite_eq_right hm]
          · intro k hk; rw [ite_eq_right (by omega : m ≠ 2 * (k + 1)), mul_zero]
        rw [hts, ite_eq_right hm, ite_eq_right hm, ite_eq_left (show Even m from ⟨j, hj⟩),
          show m / 2 = j by omega]
        simp only [r, one_div_pow]; field_simp [Real.pi_ne_zero, pow_ne_zero j hd1.ne']; ring
      · have hts0 : ∑' k : ℕ, r ^ (k + 1) *
            (if m = 2 * (k + 1) then (if m = 0 then Real.pi else Real.pi / 2) else 0) = 0 := by
          rw [tsum_congr fun k => by
            rw [ite_eq_right (fun h : m = 2 * (k + 1) => hev ⟨k + 1, by omega⟩), mul_zero],
            tsum_zero]
        rw [hts0, ite_eq_right hm, ite_eq_right hm, ite_eq_right hev]; ring

/-- `kestenMcKayDensity d hd` integrates to `1` on `[-2√(d-1), 2√(d-1)]`. -/
theorem integral_kestenMcKay_eq_one {d : ℝ} (hd : 2 ≤ d) :
    ∫ x in (-2 * Real.sqrt (d - 1))..(2 * Real.sqrt (d - 1)), kestenMcKayDensity d hd x = 1 := by
  simpa [Polynomial.Chebyshev.T_zero] using integral_kestenMcKay_chebyshev_T hd 0

end Paley.Spectral

end
