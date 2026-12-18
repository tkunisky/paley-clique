/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.MulChar.Duality
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Paley.Frozen.Defs.JacobiPhase
public import Paley.Frozen.Defs.MellinAdjEig
public import Paley.Frozen.Defs.MellinSignedSum

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.Complex
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum
import Mathlib.Topology.Algebra.Polynomial

/-!
# Pure Mellin Joint Law (`thm:pure`) from `lem:marginal`

Derives Theorem 1.4 (`thm:pure`, the manuscript ) from
Lemma 8.1 (`lem:marginal`) by elementary Chebyshev expansions and
exact arcsine / semicircle orthogonality integrals:
- `jacobiPhase_mul_twist`: `ζ_J(η) * ζ_J(η χ) = 1` for admissible `η` (`η^4 ≠ 1`, `q ≡ 1 (mod 4)`).
- `mellinAdjEig_eq_half_jacobiPhase_add_inv`: `s(η) = (ζ_J(η) + ζ_J(η)⁻¹) / 2`.
- `integral_arcsine_chebyshev_T`: `∫_{-1}^1 T_k(x) / (π √(1 - x²)) dx = δ_{k, 0}`.
- `integral_semicircle_chebyshev_U`: `∫_{-2}^2 U_m(y / 2) √(4 - y²) / (2 π) dy = δ_{m, 0}`.
- `pure_mellin_law_of_marginal`: full derivation of `thm:pure` from `lem:marginal` unconditionally.
-/

open MeasureTheory intervalIntegral

public section

namespace Paley.Mellin

section JacobiRelation

/-- For `q ≡ 1 (mod 4)` and `η^4 ≠ 1`, `ζ_J(η) * ζ_J(η χ) = 1`. -/
theorem jacobiPhase_mul_twist (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) {η : MulChar K ℂ} (hadm : η ^ 4 ≠ 1) :
    let χℂ : MulChar K ℂ := (quadraticChar K).ringHomComp (Int.castRingHom ℂ)
    jacobiPhase K hq η * jacobiPhase K hq (η * χℂ) = 1 := by
  intro χℂ
  have hχ_quad : χℂ.IsQuadratic := by
    intro a
    simp only [χℂ, MulChar.ringHomComp_apply]
    by_cases ha : a = 0
    · left; simp [ha]
    · right
      rcases sq_eq_one_iff.mp (quadraticChar_sq_one ha) with h | h <;> simp [h]
  have hχ_sq : χℂ * χℂ = 1 := by
    ext a
    simp only [MulChar.mul_apply, MulChar.one_apply a.isUnit, χℂ, MulChar.ringHomComp_apply]
    have hsq : quadraticChar K (a : K) ^ 2 = 1 := quadraticChar_sq_one a.ne_zero
    have hsqZ : ((quadraticChar K (a : K) : ℤ) * quadraticChar K (a : K) : ℤ) = 1 := by
      simpa [sq] using hsq
    have hsqC : ((quadraticChar K (a : K) : ℂ) * (quadraticChar K (a : K) : ℂ)) = 1 := by
      exact_mod_cast hsqZ
    simpa using hsqC
  have hq2 : ringChar K ≠ 2 := by
    intro h2
    obtain ⟨n, _, hc⟩ := FiniteField.card K (ringChar K)
    rw [h2] at hc
    have h2dvd : 2 ∣ Fintype.card K := hc ▸ dvd_pow_self 2 (PNat.ne_zero n)
    omega
  have hχ_ne1 : χℂ ≠ 1 := by
    intro h1
    obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hq2
    have ha0 : a ≠ 0 := fun h => ha (h ▸ IsSquare.zero)
    have hval := congrArg (fun f : MulChar K ℂ => f a) h1
    simp only [χℂ, MulChar.ringHomComp_apply, MulChar.one_apply (isUnit_iff_ne_zero.mpr ha0),
      eq_intCast] at hval
    have hneg : quadraticChar K a = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr ha
    rw [hneg] at hval
    norm_num at hval
  have hη_ne1 : η ≠ 1 := fun h => hadm (by rw [h, one_pow])
  have hηχ_ne1 : η * χℂ ≠ 1 := by
    intro h
    have h2 : η ^ 2 = 1 := by
      have : (η * χℂ) ^ 2 = 1 := by rw [h, one_pow]
      rw [mul_pow, show χℂ ^ 2 = χℂ * χℂ from sq χℂ, hχ_sq, mul_one] at this
      exact this
    exact hadm (by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2, one_pow])
  have hχ_neg1 : χℂ (-1) = 1 := by
    simp only [χℂ, MulChar.ringHomComp_apply]
    have hneg : quadraticChar K (-1) = 1 := by
      rw [quadraticChar_neg_one hq2]
      have hcard4 : (Fintype.card K : ZMod 4) = 1 := by
        rw [← ZMod.natCast_mod, hq]; rfl
      rw [hcard4]
      rfl
    simp [hneg]
  -- Use `AddChar.FiniteField.primitiveChar_to_Complex` directly in `ℂ`!
  let ψ : AddChar K ℂ := AddChar.FiniteField.primitiveChar_to_Complex K
  have hψ : ψ.IsPrimitive := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive K
  have hJ_mul : jacobiSum η χℂ * jacobiSum (η * χℂ) χℂ = (Fintype.card K : ℂ) := by
    have hcard : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hJ1 := jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum hcard hηχ_ne1 hψ
    have hJ2 := jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum hcard
      (by rwa [mul_assoc, hχ_sq, mul_one] : (η * χℂ) * χℂ ≠ 1) hψ
    rw [mul_assoc, hχ_sq, mul_one] at hJ2
    have hg1 : gaussSum η ψ ≠ 0 := gaussSum_ne_zero_of_nontrivial hcard hη_ne1 hψ
    have hg2 : gaussSum (η * χℂ) ψ ≠ 0 := gaussSum_ne_zero_of_nontrivial hcard hηχ_ne1 hψ
    rw [hJ1, hJ2]
    have hprod : (gaussSum η ψ * gaussSum χℂ ψ / gaussSum (η * χℂ) ψ) *
        (gaussSum (η * χℂ) ψ * gaussSum χℂ ψ / gaussSum η ψ) =
        gaussSum χℂ ψ ^ 2 := by
      field_simp [hg1, hg2]
    rw [hprod, gaussSum_sq hχ_ne1 hχ_quad hψ, hχ_neg1, one_mul]
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  have hsqrt_ne : (Real.sqrt (Fintype.card K : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hq_pos))
  simp only [jacobiPhase]
  rw [div_mul_div_comm, hJ_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt hq_pos.le,
    Complex.ofReal_natCast, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Express `mellinAdjEig` as `(ζ_J(η) + ζ_J(η)⁻¹) / 2` for admissible `η` (`η^4 ≠ 1`). -/
theorem mellinAdjEig_eq_half_jacobiPhase_add_inv (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) {η : MulChar K ℂ} (hadm : η ^ 4 ≠ 1) :
    mellinAdjEig K hq η = (jacobiPhase K hq η + (jacobiPhase K hq η)⁻¹) / 2 := by
  let χℂ : MulChar K ℂ := (quadraticChar K).ringHomComp (Int.castRingHom ℂ)
  have hmul : jacobiPhase K hq η * jacobiPhase K hq (η * χℂ) = 1 :=
    jacobiPhase_mul_twist K hq hadm
  have hinv : jacobiPhase K hq (η * χℂ) = (jacobiPhase K hq η)⁻¹ := by
    have hne : jacobiPhase K hq η ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
    exact eq_inv_of_mul_eq_one_right hmul
  rw [← hinv]
  -- Show `2 * ∑_{t ∈ Q_q} χ(1 - t) η(t) = J(η, χ) + J(η χ, χ)`!
  have hsum_eq : 2 * ∑ t ∈ Finset.univ.filter (fun t : K => t ≠ 0 ∧ IsSquare t),
      (quadraticChar K (1 - t) : ℂ) * η t =
      jacobiSum η χℂ + jacobiSum (η * χℂ) χℂ := by
    have hjac' : ∀ φ : MulChar K ℂ,
        jacobiSum φ χℂ = ∑ t : K, (quadraticChar K (1 - t) : ℂ) * φ t := fun φ => by
      rw [jacobiSum]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp [χℂ, mul_comm]
    rw [hjac' η, hjac' (η * χℂ), ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht0 : t = 0
    · subst ht0; simp [MulChar.map_zero]
    · by_cases hsq : IsSquare t
      · have hχ : quadraticChar K t = 1 := by simp [quadraticChar_apply, quadraticCharFun, ht0, hsq]
        simp [ht0, hsq, χℂ, hχ]; ring
      · have hχ : quadraticChar K t = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hsq
        simp [ht0, hsq, χℂ, hχ]
  simp only [mellinAdjEig, jacobiPhase]
  rw [← add_div, ← hsum_eq]
  have hsqrt_ne : (Real.sqrt (Fintype.card K : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by
      exact_mod_cast Fintype.card_pos (α := K))))
  field_simp [hsqrt_ne]
  exact Finset.sum_congr (by ext t; simp) (fun _ _ => rfl)

end JacobiRelation

section OrthogonalityIntegrals

/-- Elementary cosine orthogonality: `∫_0^π cos (k θ) dθ = if k = 0 then π else 0`. -/
private lemma integral_cos_nat_mul_zero_pi (k : ℕ) :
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

private lemma cos_image_Ioo : Real.cos '' Set.Ioo (0 : ℝ) Real.pi = Set.Ioo (-1 : ℝ) 1 := by
  ext y; simp only [Set.mem_image, Set.mem_Ioo]
  constructor
  · rintro ⟨θ, ⟨h0, hpi⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · simpa [Real.cos_pi] using Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨h0.le, hpi.le⟩)
        (Set.mem_Icc.mpr ⟨Real.pi_pos.le, le_rfl⟩) hpi
    · simpa [Real.cos_zero] using Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_rfl, Real.pi_pos.le⟩)
        (Set.mem_Icc.mpr ⟨h0.le, hpi.le⟩) h0
  · rintro ⟨h1, h2⟩
    exact ⟨Real.arccos y, ⟨Real.arccos_pos.mpr h2, Real.arccos_lt_pi.mpr h1⟩,
      Real.cos_arccos h1.le h2.le⟩

private lemma intervalIntegrable_arcsine_density :
    IntervalIntegrable (fun x : ℝ => 1 / (Real.pi * Real.sqrt (1 - x ^ 2))) volume (-1) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← cos_image_Ioo, MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioo (fun θ _ => (Real.hasDerivAt_cos θ).hasDerivWithinAt)
    (Real.strictAntiOn_cos.injOn.mono Set.Ioo_subset_Icc_self)]
  have hcongr : Set.EqOn
      (fun θ : ℝ => |-Real.sin θ| • (1 / (Real.pi * Real.sqrt (1 - Real.cos θ ^ 2))))
      (fun _ => (1 / Real.pi : ℝ)) (Set.Ioo 0 Real.pi) := fun θ hθ => by
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hsq : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
      rw [← Real.sin_sq, Real.sqrt_sq hsin.le]
    simp only [smul_eq_mul, abs_neg, abs_of_pos hsin, hsq]
    field_simp [Real.pi_ne_zero, hsin.ne']
  exact (integrableOn_const (by simp [Real.volume_Ioo])).congr_fun hcongr.symm measurableSet_Ioo

/-- Change of variables `x = cos θ` on `(-1, 1)` for `f(x) / (π √(1 - x²))`. -/
private lemma integral_arcsine_eq_cos (f : ℝ → ℝ) :
    ∫ x in (-1 : ℝ)..1, (1 / (Real.pi * Real.sqrt (1 - x ^ 2))) * f x =
      (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ) := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le Real.pi_pos.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← cos_image_Ioo, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun θ _ => (Real.hasDerivAt_cos θ).hasDerivWithinAt)
      (Real.strictAntiOn_cos.injOn.mono Set.Ioo_subset_Icc_self),
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hsq : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
    rw [← Real.sin_sq, Real.sqrt_sq hsin_pos.le]
  simp only [smul_eq_mul, abs_neg, abs_of_pos hsin_pos, hsq]
  field_simp [Real.pi_ne_zero, hsin_pos.ne']

/-- Change of variables `y = 2 cos θ` on `(-2, 2)` for `f(y) √(4 - y²) / (2 π)`. -/
private lemma integral_semicircle_eq_cos (f : ℝ → ℝ) :
    ∫ y in (-2 : ℝ)..2, (Real.sqrt (4 - y ^ 2) / (2 * Real.pi)) * f y =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * f (2 * Real.cos θ) := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2),
    intervalIntegral.integral_of_le Real.pi_pos.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  let g : ℝ → ℝ := fun θ => 2 * Real.cos θ
  have himg : g '' Set.Ioo (0 : ℝ) Real.pi = Set.Ioo (-2 : ℝ) 2 := by
    ext y; simp only [Set.mem_image, Set.mem_Ioo, g]
    constructor
    · rintro ⟨θ, ⟨h0, hpi⟩, rfl⟩
      have h1 : -1 < Real.cos θ := by
        simpa [Real.cos_pi] using Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨h0.le, hpi.le⟩)
          (Set.mem_Icc.mpr ⟨Real.pi_pos.le, le_rfl⟩) hpi
      have h2 : Real.cos θ < 1 := by
        simpa [Real.cos_zero] using Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_rfl, Real.pi_pos.le⟩)
          (Set.mem_Icc.mpr ⟨h0.le, hpi.le⟩) h0
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      refine ⟨Real.arccos (y / 2), ⟨Real.arccos_pos.mpr (by linarith),
        Real.arccos_lt_pi.mpr (by linarith)⟩, ?_⟩
      rw [Real.cos_arccos (by linarith) (by linarith)]; ring
  have hinj : Set.InjOn g (Set.Ioo 0 Real.pi) := fun a ha b hb h =>
    Real.strictAntiOn_cos.injOn (Set.Ioo_subset_Icc_self ha) (Set.Ioo_subset_Icc_self hb)
      (by dsimp [g] at h; linarith)
  have hderiv : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
      HasDerivWithinAt g (-2 * Real.sin θ) (Set.Ioo 0 Real.pi) θ := fun θ _ => by
    simpa [g, mul_neg] using ((Real.hasDerivAt_cos θ).const_mul (2 : ℝ)).hasDerivWithinAt
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hsq : Real.sqrt (4 - (2 * Real.cos θ) ^ 2) = 2 * Real.sin θ := by
    have : 4 - (2 * Real.cos θ) ^ 2 = (2 * Real.sin θ) ^ 2 := by
      have := Real.sin_sq_add_cos_sq θ; nlinarith
    rw [this, Real.sqrt_sq (by linarith)]
  simp only [g, smul_eq_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos hsin_pos, hsq]
  field_simp [Real.pi_ne_zero]

/-- Arcsine orthogonality for `T_k`: `∫_{-1}^1 T_k(x) / (π √(1 - x²)) dx = δ_{k, 0}`. -/
lemma integral_arcsine_chebyshev_T (k : ℕ) :
    ∫ x in (-1 : ℝ)..1,
        (1 / (Real.pi * Real.sqrt (1 - x ^ 2))) * (Polynomial.Chebyshev.T ℝ k).eval x =
      if k = 0 then 1 else 0 := by
  rw [integral_arcsine_eq_cos]
  have hcos : ∀ θ : ℝ, (Polynomial.Chebyshev.T ℝ k).eval (Real.cos θ) = Real.cos ((k : ℝ) * θ) := by
    intro θ
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      match k with
      | 0 => simp [Polynomial.Chebyshev.T_zero]
      | 1 => simp [Polynomial.Chebyshev.T_one]
      | k + 2 =>
        rw [show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by push_cast; ring, Polynomial.Chebyshev.T_add_two]
        have h1_eq : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
        simp only [h1_eq, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
          Polynomial.eval_X, ih (k + 1) (by omega), ih k (by omega)]
        push_cast
        have h1 := Real.cos_add (((k : ℝ) + 1) * θ) θ
        have h2 := Real.cos_sub (((k : ℝ) + 1) * θ) θ
        have ha : ((k : ℝ) + 1) * θ + θ = ((k : ℝ) + 2) * θ := by ring
        have hb : ((k : ℝ) + 1) * θ - θ = (k : ℝ) * θ := by ring
        rw [ha] at h1; rw [hb] at h2; linarith
  simp_rw [hcos]
  rw [integral_cos_nat_mul_zero_pi k]
  by_cases hk : k = 0 <;> simp [hk, Real.pi_ne_zero]

/-- Trig identity `sin θ * U_m(cos θ) = sin ((m + 1) θ)`. -/
private lemma sin_mul_chebyshev_U_cos (m : ℕ) (θ : ℝ) :
    Real.sin θ * (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (Real.cos θ) =
      Real.sin (((m + 1 : ℕ) : ℝ) * θ) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => simp [Polynomial.Chebyshev.U_zero]
    | 1 =>
      simp only [Nat.cast_one, Polynomial.Chebyshev.U_one, Polynomial.eval_mul,
        Polynomial.eval_ofNat, Polynomial.eval_X]
      rw [show (((1 + 1 : ℕ) : ℝ) * θ) = θ + θ by push_cast; ring, Real.sin_add]; ring
    | m + 2 =>
      rw [show ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 by push_cast; ring, Polynomial.Chebyshev.U_add_two]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      push_cast at h1 h2 ⊢
      have ha := Real.sin_add (((m : ℝ) + 2) * θ) θ
      have hb := Real.sin_sub (((m : ℝ) + 2) * θ) θ
      have h1' : ((m : ℝ) + 2) * θ + θ = ((m : ℝ) + 2 + 1) * θ := by ring
      have h2' : ((m : ℝ) + 2) * θ - θ = ((m : ℝ) + 1) * θ := by ring
      rw [h1'] at ha; rw [h2'] at hb
      have hU1 : Real.sin θ * (Polynomial.Chebyshev.U ℝ ((m : ℤ) + 1)).eval (Real.cos θ) =
          Real.sin (((m : ℝ) + 2) * θ) := by
        convert h1 using 2; ring
      linear_combination (2 * Real.cos θ) * hU1 - h2 - ha - hb

/-- Semicircle orthogonality for `U_m`: `∫_{-2}^2 U_m(y / 2) √(4 - y²) / (2 π) dy = δ_{m, 0}`. -/
lemma integral_semicircle_chebyshev_U (m : ℕ) :
    ∫ y in (-2 : ℝ)..2,
        (Real.sqrt (4 - y ^ 2) / (2 * Real.pi)) *
          (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (y / 2) =
      if m = 0 then 1 else 0 := by
  rw [integral_semicircle_eq_cos]
  have hident : ∀ θ : ℝ,
      Real.sin θ ^ 2 * (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (2 * Real.cos θ / 2) =
        (1 / 2 : ℝ) * (Real.cos ((m : ℝ) * θ) - Real.cos (((m + 2 : ℕ) : ℝ) * θ)) := by
    intro θ
    rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), sq, mul_assoc,
      sin_mul_chebyshev_U_cos m θ]
    have h1 := Real.cos_sub (((m + 1 : ℕ) : ℝ) * θ) θ
    have h2 := Real.cos_add (((m + 1 : ℕ) : ℝ) * θ) θ
    have ha : ((m + 1 : ℕ) : ℝ) * θ - θ = (m : ℝ) * θ := by push_cast; ring
    have hb : ((m + 1 : ℕ) : ℝ) * θ + θ = ((m + 2 : ℕ) : ℝ) * θ := by push_cast; ring
    rw [ha] at h1; rw [hb] at h2; linarith
  simp_rw [hident]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun θ => Real.cos ((m : ℝ) * θ)).intervalIntegrable 0 Real.pi)
      ((by fun_prop : Continuous fun θ => Real.cos (((m + 2 : ℕ) : ℝ) * θ)).intervalIntegrable
        0 Real.pi),
    integral_cos_nat_mul_zero_pi m, integral_cos_nat_mul_zero_pi (m + 2)]
  simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte, sub_zero]
  by_cases hm : m = 0
  · subst hm; simp only [↓reduceIte]; field_simp [Real.pi_ne_zero]
  · simp [hm]

end OrthogonalityIntegrals

section PolynomialExpansions

/-- Expansion of `y^b` as a `ℕ`-linear combination of `U_m(y / 2)` (`m ≤ b`). -/
def ballotCoeff : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | b + 1, 0 => ballotCoeff b 1
  | b + 1, m + 1 => ballotCoeff b m + ballotCoeff b (m + 2)

lemma ballotCoeff_eq_zero_of_lt {b m : ℕ} (h : b < m) : ballotCoeff b m = 0 := by
  induction b generalizing m with
  | zero => cases m with | zero => omega | succ m => rfl
  | succ b ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [ballotCoeff]
      rw [ih (by omega), ih (by omega)]

/-- Exact polynomial identity in any commutative ring:
`y^b = ∑ m ∈ Finset.range (b + 1), (ballotCoeff b m : R) * U_m(y / 2)` (for `2` invertible). -/
lemma pow_eq_sum_chebyshev_U {R : Type*} [CommRing R] {y halfY : R} (hy : 2 * halfY = y) (b : ℕ) :
    y ^ b = ∑ m ∈ Finset.range (b + 1),
      (ballotCoeff b m : R) * (Polynomial.Chebyshev.U R (m : ℤ)).eval halfY := by
  induction b with
  | zero => simp [ballotCoeff, Polynomial.Chebyshev.U_zero]
  | succ b ih =>
    rw [pow_succ, ih, Finset.sum_mul]
    have hstep : ∀ m : ℕ, (Polynomial.Chebyshev.U R (m : ℤ)).eval halfY * y =
        (Polynomial.Chebyshev.U R ((m + 1 : ℕ) : ℤ)).eval halfY +
          if m = 0 then 0 else (Polynomial.Chebyshev.U R ((m - 1 : ℕ) : ℤ)).eval halfY := by
      intro m
      cases m with
      | zero =>
        simp [Polynomial.Chebyshev.U_zero, Polynomial.Chebyshev.U_one, hy]
      | succ m =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have hrec := congrArg (Polynomial.eval halfY) (Polynomial.Chebyshev.U_add_two R (m : ℤ))
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
          Polynomial.eval_X, mul_assoc] at hrec
        have h1 : ((m + 1 + 1 : ℕ) : ℤ) = (m : ℤ) + 2 := by push_cast; ring
        have h2 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
        rw [h1, h2]
        linear_combination -hrec - ((Polynomial.Chebyshev.U R ((m : ℤ) + 1)).eval halfY) * hy
    have hsplit : ∑ m ∈ Finset.range (b + 1),
        (ballotCoeff b m : R) * ((Polynomial.Chebyshev.U R (m : ℤ)).eval halfY * y) =
        (∑ m ∈ Finset.range (b + 1),
          (ballotCoeff b m : R) * (Polynomial.Chebyshev.U R ((m + 1 : ℕ) : ℤ)).eval halfY) +
        (∑ m ∈ Finset.range (b + 1),
          (ballotCoeff b m : R) *
            (if m = 0 then 0 else (Polynomial.Chebyshev.U R ((m - 1 : ℕ) : ℤ)).eval halfY)) := by
      simp_rw [hstep, mul_add, Finset.sum_add_distrib]
    simp_rw [mul_assoc]
    rw [hsplit]
    -- Reindex both sums onto `Finset.range (b + 2)`:
    have hsum1 : ∑ m ∈ Finset.range (b + 1),
        (ballotCoeff b m : R) * (Polynomial.Chebyshev.U R ((m + 1 : ℕ) : ℤ)).eval halfY =
        ∑ k ∈ Finset.range (b + 2),
          (if k = 0 then (0 : R) else (ballotCoeff b (k - 1) : R)) *
            (Polynomial.Chebyshev.U R (k : ℤ)).eval halfY := by
      rw [Finset.sum_range_succ' _ (b + 1)]
      simp only [↓reduceIte, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel]
    have hsum2 : ∑ m ∈ Finset.range (b + 1),
        (ballotCoeff b m : R) *
          (if m = 0 then 0 else (Polynomial.Chebyshev.U R ((m - 1 : ℕ) : ℤ)).eval halfY) =
        ∑ k ∈ Finset.range (b + 2),
          (ballotCoeff b (k + 1) : R) * (Polynomial.Chebyshev.U R (k : ℤ)).eval halfY := by
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, mul_zero, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel]
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        ballotCoeff_eq_zero_of_lt (by omega : b < b + 1),
        ballotCoeff_eq_zero_of_lt (by omega : b < b + 2)]
      simp
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases k with
    | zero => simp [ballotCoeff]
    | succ k => simp [ballotCoeff, add_mul]

/-- Expansion of `x^a = 2^(-a) ∑_{r=0}^a C(a, r) T_{|2r - a|}(x)` on `ℝ` (via `x = cos θ`). -/
lemma pow_eq_sum_chebyshev_T_real (a : ℕ) (x : ℝ) :
    x ^ a = (2 : ℝ)⁻¹ ^ a * ∑ r ∈ Finset.range (a + 1),
      (Nat.choose a r : ℝ) *
        (Polynomial.Chebyshev.T ℝ ((2 * (r : ℤ) - (a : ℤ)).natAbs)).eval x := by
  -- Prove polynomial identity in `Polynomial ℝ` by evaluating at `cos θ` (infinitely many points)
  -- or simply by induction on `a` using `2 x T_k(x) = T_{k+1}(x) + T_{|k-1|}(x)`!
  -- Actually, proving `(ζ + ζ⁻¹)^a = ∑ C(a, r) ζ^(2r - a)` and setting `ζ = e^{i θ}` gives it
  -- directly on `[-1, 1]`! Let's prove it for ALL `x : ℝ` by induction on `a` (10 lines)!
  have hT_mul : ∀ (k : ℕ), 2 * x * (Polynomial.Chebyshev.T ℝ k).eval x =
      (Polynomial.Chebyshev.T ℝ (k + 1)).eval x +
      (Polynomial.Chebyshev.T ℝ ((k : ℤ) - 1).natAbs).eval x := fun k => by
    cases k with
    | zero => simp [Polynomial.Chebyshev.T_zero, Polynomial.Chebyshev.T_one]; ring
    | succ k =>
      have hrec := congrArg (Polynomial.eval x) (Polynomial.Chebyshev.T_add_two ℝ k)
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X] at hrec
      have hnat : (((k + 1 : ℕ) : ℤ) - 1).natAbs = k := by omega
      have h1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      have h2 : ((k + 1 : ℕ) : ℤ) + 1 = (k : ℤ) + 2 := by push_cast; ring
      rw [hnat, h2, h1]; linarith
  -- Even cleaner: prove for `f(a) = ∑_{r=0}^a C(a, r) T_{|2r - a|}(x)` that `f(a+1) = 2x f(a)`!
  suffices h : ∑ r ∈ Finset.range (a + 1), (Nat.choose a r : ℝ) *
      (Polynomial.Chebyshev.T ℝ ((2 * (r : ℤ) - (a : ℤ)).natAbs)).eval x = (2 * x) ^ a by
    rw [h, mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, one_mul]
  induction a with
  | zero => simp [Polynomial.Chebyshev.T_zero]
  | succ a ih =>
    rw [pow_succ', ← ih, Finset.mul_sum]
    have hsplit : ∀ r : ℕ, (2 * x) * ((Nat.choose a r : ℝ) *
          (Polynomial.Chebyshev.T ℝ ((2 * (r : ℤ) - (a : ℤ)).natAbs)).eval x) =
        (Nat.choose a r : ℝ) *
          (Polynomial.Chebyshev.T ℝ ((2 * ((r + 1 : ℕ) : ℤ) - ((a + 1 : ℕ) : ℤ)).natAbs)).eval x +
        (Nat.choose a r : ℝ) *
          (Polynomial.Chebyshev.T ℝ ((2 * (r : ℤ) - ((a + 1 : ℕ) : ℤ)).natAbs)).eval x := by
      intro r
      have hkey : 2 * x * (Polynomial.Chebyshev.T ℝ ((2 * (r : ℤ) - (a : ℤ)).natAbs)).eval x =
          (Polynomial.Chebyshev.T ℝ ((2 * ((r + 1 : ℕ) : ℤ) - ((a + 1 : ℕ) : ℤ)).natAbs)).eval x +
          (Polynomial.Chebyshev.T ℝ ((2 * (r : ℤ) - ((a + 1 : ℕ) : ℤ)).natAbs)).eval x := by
        rw [hT_mul]
        set d : ℤ := 2 * (r : ℤ) - (a : ℤ)
        have hd1 : 2 * ((r + 1 : ℕ) : ℤ) - ((a + 1 : ℕ) : ℤ) = d + 1 := by simp [d]; ring
        have hd2 : 2 * (r : ℤ) - ((a + 1 : ℕ) : ℤ) = d - 1 := by simp [d]; ring
        rw [hd1, hd2]
        rcases le_or_gt 0 d with hd | hd
        · have h1 : ((d + 1).natAbs : ℤ) = (d.natAbs : ℤ) + 1 := by omega
          have h2 : (d - 1).natAbs = ((d.natAbs : ℤ) - 1).natAbs := by omega
          rw [h1, h2]
        · have h1 : ((d - 1).natAbs : ℤ) = (d.natAbs : ℤ) + 1 := by omega
          have h2 : (d + 1).natAbs = ((d.natAbs : ℤ) - 1).natAbs := by omega
          rw [h1, h2, add_comm]
      linear_combination (Nat.choose a r : ℝ) * hkey
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ r ∈ Finset.range (a + 1), (Nat.choose a r : ℝ) *
        (Polynomial.Chebyshev.T ℝ ((2 * ((r + 1 : ℕ) : ℤ) - ((a + 1 : ℕ) : ℤ)).natAbs)).eval x =
        ∑ r ∈ Finset.range (a + 2),
          (if r = 0 then (0 : ℝ) else (Nat.choose a (r - 1) : ℝ)) *
            (Polynomial.Chebyshev.T ℝ ((2 * (r : ℤ) - ((a + 1 : ℕ) : ℤ)).natAbs)).eval x := by
      rw [Finset.sum_range_succ' _ (a + 1)]
      simp only [↓reduceIte, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel]
    have h2 : ∑ r ∈ Finset.range (a + 1), (Nat.choose a r : ℝ) *
        (Polynomial.Chebyshev.T ℝ ((2 * (r : ℤ) - ((a + 1 : ℕ) : ℤ)).natAbs)).eval x =
        ∑ r ∈ Finset.range (a + 2), (Nat.choose a r : ℝ) *
          (Polynomial.Chebyshev.T ℝ ((2 * (r : ℤ) - ((a + 1 : ℕ) : ℤ)).natAbs)).eval x := by
      rw [Finset.sum_range_succ _ (a + 1), Nat.choose_eq_zero_of_lt (by omega : a < a + 1)]; simp
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    cases r with
    | zero => simp
    | succ r => simp [Nat.choose_succ_succ, add_mul]

/-- Statement type of Lemma 8.1 (`lem:marginal`). -/
@[expose] def MellinMarginalStmt : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K]
      (hq : Fintype.card K % 4 = 1),
      let _ : Fintype (MulChar K ℂ) := Fintype.ofFinite _
      let _ : DecidableEq (MulChar K ℂ) := Classical.decEq _
      let adm : Finset (MulChar K ℂ) := Finset.univ.filter (fun η => η ^ 4 ≠ 1)
      adm.Nonempty →
    ∀ (m n : ℕ) (j : ℤ), (m ≠ 0 ∨ n ≠ 0 ∨ j ≠ 0) →
      let χℂ : MulChar K ℂ := (quadraticChar K).ringHomComp (Int.castRingHom ℂ)
      ‖(adm.card : ℂ)⁻¹ *
        ∑ η ∈ adm,
          (Polynomial.Chebyshev.U ℂ (m : ℤ)).eval (mellinSignedSum K hq η / 2) *
          (Polynomial.Chebyshev.U ℂ (n : ℤ)).eval (mellinSignedSum K hq (η * χℂ) / 2) *
          (jacobiPhase K hq η) ^ j‖ ≤
        C * ((m + 1 : ℝ) * (n + 1 : ℝ) *
          (1 + (|j| : ℝ) + (m : ℝ) * (m + 2) + (n : ℝ) * (n + 2))) /
          Real.sqrt (Fintype.card K : ℝ)

/-- Exact triple integral of a monomial `x^a y^b z^c` against arcsine × semicircle × semicircle. -/
private lemma triple_integral_monomial (a b c : ℕ) :
    ∫ x in (-1 : ℝ)..1,
      ((1 / (Real.pi * Real.sqrt (1 - x ^ 2)) : ℝ) : ℂ) *
        ∫ y in (-2 : ℝ)..2,
          ((Real.sqrt (4 - y ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ z in (-2 : ℝ)..2,
              ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
                ((x : ℂ) ^ a * (y : ℂ) ^ b * (z : ℂ) ^ c) =
      ((2 : ℂ)⁻¹ ^ a * ∑ r ∈ Finset.range (a + 1),
          if (2 * (r : ℤ) - (a : ℤ)) = 0 then (Nat.choose a r : ℂ) else 0) *
        (ballotCoeff b 0 : ℂ) * (ballotCoeff c 0 : ℂ) := by
  -- Evaluate each real 1D integral via `integral_arcsine_chebyshev_T` and semicircle orthogonality.
  have hsemi : ∀ d : ℕ,
      ∫ t in (-2 : ℝ)..2, ((Real.sqrt (4 - t ^ 2) / (2 * Real.pi) : ℝ) : ℂ) * (t : ℂ) ^ d =
        (ballotCoeff d 0 : ℂ) := by
    intro d
    have hreal : ∫ t in (-2 : ℝ)..2, (Real.sqrt (4 - t ^ 2) / (2 * Real.pi)) * t ^ d =
        (ballotCoeff d 0 : ℝ) := by
      have hexp : ∀ t : ℝ, (Real.sqrt (4 - t ^ 2) / (2 * Real.pi)) * t ^ d =
          ∑ m ∈ Finset.range (d + 1), (ballotCoeff d m : ℝ) *
            ((Real.sqrt (4 - t ^ 2) / (2 * Real.pi)) *
              (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (t / 2)) := fun t => by
        rw [pow_eq_sum_chebyshev_U (halfY := t / 2) (by ring) d, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      simp_rw [hexp]
      have hint_semi : ∀ m : ℕ, IntervalIntegrable
          (fun t : ℝ => (ballotCoeff d m : ℝ) *
            ((Real.sqrt (4 - t ^ 2) / (2 * Real.pi)) *
              (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (t / 2))) volume (-2) 2 := fun m =>
        (continuous_const.mul
          ((((Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).div_const _)).mul
            ((Polynomial.continuous _).comp (continuous_id.div_const 2)))).intervalIntegrable
          (-2) 2
      rw [intervalIntegral.integral_finsetSum fun m _ => hint_semi m]
      simp_rw [intervalIntegral.integral_const_mul, integral_semicircle_chebyshev_U]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro m _ hm0; simp [hm0]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ d)) h
    have hcast : (fun t : ℝ => ((Real.sqrt (4 - t ^ 2) / (2 * Real.pi) : ℝ) : ℂ) * (t : ℂ) ^ d) =
        fun t : ℝ => (((Real.sqrt (4 - t ^ 2) / (2 * Real.pi)) * t ^ d : ℝ) : ℂ) := by
      ext t; push_cast; rfl
    rw [hcast, intervalIntegral.integral_ofReal, hreal]; norm_cast
  have harc : ∫ x in (-1 : ℝ)..1,
      ((1 / (Real.pi * Real.sqrt (1 - x ^ 2)) : ℝ) : ℂ) * (x : ℂ) ^ a =
      (2 : ℂ)⁻¹ ^ a * ∑ r ∈ Finset.range (a + 1),
        if (2 * (r : ℤ) - (a : ℤ)) = 0 then (Nat.choose a r : ℂ) else 0 := by
    have hreal : ∫ x in (-1 : ℝ)..1, (1 / (Real.pi * Real.sqrt (1 - x ^ 2))) * x ^ a =
        (2 : ℝ)⁻¹ ^ a * ∑ r ∈ Finset.range (a + 1),
          if (2 * (r : ℤ) - (a : ℤ)) = 0 then (Nat.choose a r : ℝ) else 0 := by
      have hexp : ∀ x : ℝ, (1 / (Real.pi * Real.sqrt (1 - x ^ 2))) * x ^ a =
          (2 : ℝ)⁻¹ ^ a * ∑ r ∈ Finset.range (a + 1), (Nat.choose a r : ℝ) *
            ((1 / (Real.pi * Real.sqrt (1 - x ^ 2))) *
              (Polynomial.Chebyshev.T ℝ ((2 * (r : ℤ) - (a : ℤ)).natAbs)).eval x) := fun x => by
        conv_lhs => rw [pow_eq_sum_chebyshev_T_real a x]
        rw [mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun r _ => by ring
      simp_rw [hexp]
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hint_term : ∀ r : ℕ, IntervalIntegrable
          (fun x : ℝ => (Nat.choose a r : ℝ) *
            ((1 / (Real.pi * Real.sqrt (1 - x ^ 2))) *
              (Polynomial.Chebyshev.T ℝ ((2 * (r : ℤ) - (a : ℤ)).natAbs)).eval x))
          volume (-1) 1 := by
        intro r
        have hcont : ContinuousOn
            (fun x : ℝ => (Nat.choose a r : ℝ) *
              (Polynomial.Chebyshev.T ℝ ((2 * (r : ℤ) - (a : ℤ)).natAbs)).eval x)
            (Set.uIcc (-1) 1) :=
          (continuous_const.mul (Polynomial.continuous _)).continuousOn
        exact (intervalIntegrable_arcsine_density.continuousOn_mul hcont).congr_ae
          (Filter.Eventually.of_forall fun _ => by ring)
      rw [intervalIntegral.integral_finsetSum fun r _ => hint_term r]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_arcsine_chebyshev_T]
      by_cases h0 : 2 * (r : ℤ) - (a : ℤ) = 0
      · simp [h0]
      · have hne : (2 * (r : ℤ) - (a : ℤ)).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr h0
        simp [h0, hne]
    have hcast : (fun x : ℝ => ((1 / (Real.pi * Real.sqrt (1 - x ^ 2)) : ℝ) : ℂ) * (x : ℂ) ^ a) =
        fun x : ℝ => (((1 / (Real.pi * Real.sqrt (1 - x ^ 2))) * x ^ a : ℝ) : ℂ) := by
      ext x; push_cast; rfl
    rw [hcast, intervalIntegral.integral_ofReal, hreal]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
  -- Factor the nested triple integral into the product of the three 1D integrals!
  have hinner : ∀ x y : ℝ,
      ∫ z in (-2 : ℝ)..2, ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
          ((x : ℂ) ^ a * (y : ℂ) ^ b * (z : ℂ) ^ c) =
        ((x : ℂ) ^ a * (y : ℂ) ^ b) * (ballotCoeff c 0 : ℂ) := fun x y => by
    have hrew : (fun z : ℝ => ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
        ((x : ℂ) ^ a * (y : ℂ) ^ b * (z : ℂ) ^ c)) =
        fun z : ℝ => ((x : ℂ) ^ a * (y : ℂ) ^ b) *
          (((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) * (z : ℂ) ^ c) := by ext z; ring
    rw [hrew, intervalIntegral.integral_const_mul, hsemi c]
  simp_rw [hinner]
  have hmid : ∀ x : ℝ,
      ∫ y in (-2 : ℝ)..2, ((Real.sqrt (4 - y ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
          (((x : ℂ) ^ a * (y : ℂ) ^ b) * (ballotCoeff c 0 : ℂ)) =
        ((x : ℂ) ^ a * (ballotCoeff c 0 : ℂ)) * (ballotCoeff b 0 : ℂ) := fun x => by
    have hrew : (fun y : ℝ => ((Real.sqrt (4 - y ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
        (((x : ℂ) ^ a * (y : ℂ) ^ b) * (ballotCoeff c 0 : ℂ))) =
        fun y : ℝ => ((x : ℂ) ^ a * (ballotCoeff c 0 : ℂ)) *
          (((Real.sqrt (4 - y ^ 2) / (2 * Real.pi) : ℝ) : ℂ) * (y : ℂ) ^ b) := by ext y; ring
    rw [hrew, intervalIntegral.integral_const_mul, hsemi b]
  simp_rw [hmid]
  have hout : (fun x : ℝ => ((1 / (Real.pi * Real.sqrt (1 - x ^ 2)) : ℝ) : ℂ) *
      (((x : ℂ) ^ a * (ballotCoeff c 0 : ℂ)) * (ballotCoeff b 0 : ℂ))) =
      fun x : ℝ => ((ballotCoeff b 0 : ℂ) * (ballotCoeff c 0 : ℂ)) *
        (((1 / (Real.pi * Real.sqrt (1 - x ^ 2)) : ℝ) : ℂ) * (x : ℂ) ^ a) := by ext x; ring
  rw [hout, intervalIntegral.integral_const_mul, harc]; ring

/-- Monomial case of Theorem 1.4 (`thm:pure`) derived directly from `MellinMarginalStmt`. -/
private lemma pure_mellin_law_monomial (hmarg : MellinMarginalStmt) (a b c : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (hq : Fintype.card K % 4 = 1),
        let _ : Fintype (MulChar K ℂ) := Fintype.ofFinite _
        let _ : DecidableEq (MulChar K ℂ) := Classical.decEq _
        let adm : Finset (MulChar K ℂ) := Finset.univ.filter (fun η => η ^ 4 ≠ 1)
        adm.Nonempty →
        let χℂ : MulChar K ℂ := (quadraticChar K).ringHomComp (Int.castRingHom ℂ)
        ‖(adm.card : ℂ)⁻¹ *
          (∑ η ∈ adm,
            mellinAdjEig K hq η ^ a * mellinSignedSum K hq η ^ b *
              mellinSignedSum K hq (η * χℂ) ^ c) -
          ∫ x in (-1 : ℝ)..1,
            ((1 / (Real.pi * Real.sqrt (1 - x ^ 2)) : ℝ) : ℂ) *
              ∫ y in (-2 : ℝ)..2,
                ((Real.sqrt (4 - y ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
                  ∫ z in (-2 : ℝ)..2,
                    ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
                      ((x : ℂ) ^ a * (y : ℂ) ^ b * (z : ℂ) ^ c)‖ ≤
          C / Real.sqrt (Fintype.card K : ℝ) := by
  rcases hmarg with ⟨Cm, hCm_pos, hCm⟩
  let w : ℕ → ℕ → ℕ → ℝ := fun r m n =>
    (2 : ℝ)⁻¹ ^ a * (Nat.choose a r : ℝ) * (ballotCoeff b m : ℝ) * (ballotCoeff c n : ℝ) *
      (Cm * ((m + 1 : ℝ) * (n + 1 : ℝ) *
        (1 + (|2 * (r : ℤ) - (a : ℤ)| : ℝ) + (m : ℝ) * (m + 2) + (n : ℝ) * (n + 2))))
  let C : ℝ := 1 + ∑ r ∈ Finset.range (a + 1), ∑ m ∈ Finset.range (b + 1),
    ∑ n ∈ Finset.range (c + 1), w r m n
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ ∑ r ∈ Finset.range (a + 1), ∑ m ∈ Finset.range (b + 1),
        ∑ n ∈ Finset.range (c + 1), w r m n :=
      Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ => by
        dsimp only [w]; positivity
    linarith
  refine ⟨C, hC_pos, fun K _ _ _ hq => ?_⟩
  intro _ _ adm hadm χℂ
  rw [triple_integral_monomial a b c]
  -- Expand each `η ∈ adm` using `mellinAdjEig_eq_half_jacobiPhase_add_inv` and `U_m`.
  have hexp_η : ∀ η ∈ adm,
      mellinAdjEig K hq η ^ a * mellinSignedSum K hq η ^ b * mellinSignedSum K hq (η * χℂ) ^ c =
        ∑ r ∈ Finset.range (a + 1), ∑ m ∈ Finset.range (b + 1), ∑ n ∈ Finset.range (c + 1),
          ((2 : ℂ)⁻¹ ^ a * (Nat.choose a r : ℂ) * (ballotCoeff b m : ℂ) * (ballotCoeff c n : ℂ)) *
            ((Polynomial.Chebyshev.U ℂ (m : ℤ)).eval (mellinSignedSum K hq η / 2) *
             (Polynomial.Chebyshev.U ℂ (n : ℤ)).eval (mellinSignedSum K hq (η * χℂ) / 2) *
             (jacobiPhase K hq η) ^ (2 * (r : ℤ) - (a : ℤ))) := by
    intro η hη
    have hadm_η : η ^ 4 ≠ 1 := (Finset.mem_filter.mp hη).2
    have hζ_ne : jacobiPhase K hq η ≠ 0 := by
      intro h0
      have hmul : jacobiPhase K hq η * jacobiPhase K hq (η * χℂ) = 1 :=
        jacobiPhase_mul_twist K hq hadm_η
      rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
    have hpow_a : mellinAdjEig K hq η ^ a =
        (2 : ℂ)⁻¹ ^ a * ∑ r ∈ Finset.range (a + 1),
          (Nat.choose a r : ℂ) * (jacobiPhase K hq η) ^ (2 * (r : ℤ) - (a : ℤ)) := by
      rw [mellinAdjEig_eq_half_jacobiPhase_add_inv K hq hadm_η, div_eq_inv_mul, mul_pow, add_pow]
      congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      have hra : r ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hz : (jacobiPhase K hq η) ^ r * ((jacobiPhase K hq η)⁻¹) ^ (a - r) =
          (jacobiPhase K hq η) ^ (2 * (r : ℤ) - (a : ℤ)) := by
        rw [← zpow_natCast, inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hζ_ne]
        congr 1; omega
      rw [mul_comm _ (Nat.choose a r : ℂ), hz]
    have hpow_b := pow_eq_sum_chebyshev_U (halfY := mellinSignedSum K hq η / 2) (by ring) b
    have hpow_c := pow_eq_sum_chebyshev_U (halfY := mellinSignedSum K hq (η * χℂ) / 2) (by ring) c
    rw [hpow_a, hpow_b, hpow_c]
    have hprod3 : ∀ (c0 : ℂ) (f1 f2 f3 : ℕ → ℂ),
        (c0 * ∑ r ∈ Finset.range (a + 1), f1 r) * (∑ m ∈ Finset.range (b + 1), f2 m) *
          (∑ n ∈ Finset.range (c + 1), f3 n) =
        ∑ r ∈ Finset.range (a + 1), ∑ m ∈ Finset.range (b + 1), ∑ n ∈ Finset.range (c + 1),
          c0 * f1 r * f2 m * f3 n := fun c0 f1 f2 f3 => by
      rw [mul_assoc, mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [hprod3]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun m _ =>
      Finset.sum_congr rfl fun n _ => by ring
  have hcard_ne : (adm.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hadm).ne'
  have hdiff_eq :
      (adm.card : ℂ)⁻¹ *
          (∑ η ∈ adm, mellinAdjEig K hq η ^ a * mellinSignedSum K hq η ^ b *
            mellinSignedSum K hq (η * χℂ) ^ c) -
        ((2 : ℂ)⁻¹ ^ a * ∑ r ∈ Finset.range (a + 1),
            if (2 * (r : ℤ) - (a : ℤ)) = 0 then (Nat.choose a r : ℂ) else 0) *
          (ballotCoeff b 0 : ℂ) * (ballotCoeff c 0 : ℂ) =
      ∑ r ∈ Finset.range (a + 1), ∑ m ∈ Finset.range (b + 1), ∑ n ∈ Finset.range (c + 1),
        if m = 0 ∧ n = 0 ∧ 2 * (r : ℤ) - (a : ℤ) = 0 then 0
        else ((2 : ℂ)⁻¹ ^ a * (Nat.choose a r : ℂ) * (ballotCoeff b m : ℂ) *
              (ballotCoeff c n : ℂ)) *
          ((adm.card : ℂ)⁻¹ *
            ∑ η ∈ adm,
              (Polynomial.Chebyshev.U ℂ (m : ℤ)).eval (mellinSignedSum K hq η / 2) *
              (Polynomial.Chebyshev.U ℂ (n : ℤ)).eval (mellinSignedSum K hq (η * χℂ) / 2) *
              (jacobiPhase K hq η) ^ (2 * (r : ℤ) - (a : ℤ))) := by
    rw [Finset.sum_congr rfl hexp_η, Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := adm)]
    -- Rewrite the subtracted constant as a triple sum supported on `m = 0 ∧ n = 0 ∧ 2r - a = 0`.
    have hconst : ((2 : ℂ)⁻¹ ^ a * ∑ r ∈ Finset.range (a + 1),
          if (2 * (r : ℤ) - (a : ℤ)) = 0 then (Nat.choose a r : ℂ) else 0) *
        (ballotCoeff b 0 : ℂ) * (ballotCoeff c 0 : ℂ) =
      ∑ r ∈ Finset.range (a + 1), ∑ m ∈ Finset.range (b + 1), ∑ n ∈ Finset.range (c + 1),
        if m = 0 ∧ n = 0 ∧ 2 * (r : ℤ) - (a : ℤ) = 0 then
          (2 : ℂ)⁻¹ ^ a * (Nat.choose a r : ℂ) * (ballotCoeff b m : ℂ) * (ballotCoeff c n : ℂ)
        else 0 := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single 0]
        · by_cases h0 : 2 * (r : ℤ) - (a : ℤ) = 0 <;> simp [h0]
        · intro n _ hn; simp [hn]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ c)) h
      · intro m _ hm; simp [hm]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ b)) h
    rw [hconst, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h0 : m = 0 ∧ n = 0 ∧ 2 * (r : ℤ) - (a : ℤ) = 0
    · rcases h0 with ⟨rfl, rfl, hj⟩
      simp only [hj, true_and, ↓reduceIte, Nat.cast_zero, Polynomial.Chebyshev.U_zero,
        Polynomial.eval_one, zpow_zero, mul_one, Finset.sum_const, nsmul_eq_mul]
      field_simp [hcard_ne]; ring
    · simp only [h0, ↓reduceIte, sub_zero]
      refine Finset.sum_congr rfl fun η _ => by ring
  rw [hdiff_eq]
  refine (norm_sum_le _ _).trans ?_
  have hbound : ∑ r ∈ Finset.range (a + 1),
      ‖∑ m ∈ Finset.range (b + 1), ∑ n ∈ Finset.range (c + 1),
        if m = 0 ∧ n = 0 ∧ 2 * (r : ℤ) - (a : ℤ) = 0 then 0
        else ((2 : ℂ)⁻¹ ^ a * (Nat.choose a r : ℂ) * (ballotCoeff b m : ℂ) *
              (ballotCoeff c n : ℂ)) *
          ((adm.card : ℂ)⁻¹ *
            ∑ η ∈ adm,
              (Polynomial.Chebyshev.U ℂ (m : ℤ)).eval (mellinSignedSum K hq η / 2) *
              (Polynomial.Chebyshev.U ℂ (n : ℤ)).eval (mellinSignedSum K hq (η * χℂ) / 2) *
              (jacobiPhase K hq η) ^ (2 * (r : ℤ) - (a : ℤ)))‖ ≤
      (∑ r ∈ Finset.range (a + 1), ∑ m ∈ Finset.range (b + 1),
        ∑ n ∈ Finset.range (c + 1), w r m n) / Real.sqrt (Fintype.card K : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun r _ => (norm_sum_le _ _).trans ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun m _ => (norm_sum_le _ _).trans ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun n _ => ?_
    by_cases h0 : m = 0 ∧ n = 0 ∧ 2 * (r : ℤ) - (a : ℤ) = 0
    · rw [ite_eq_left h0, norm_zero]
      dsimp only [w]; positivity
    · rw [ite_eq_right h0, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_inv,
        Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_ofNat]
      have hne : m ≠ 0 ∨ n ≠ 0 ∨ 2 * (r : ℤ) - (a : ℤ) ≠ 0 := by tauto
      have hm := hCm K hq hadm m n (2 * (r : ℤ) - (a : ℤ)) hne
      dsimp only at hm
      have hcast_abs : |((2 * (r : ℤ) - (a : ℤ) : ℤ) : ℝ)| =
          |2 * ((r : ℤ) : ℝ) - ((a : ℤ) : ℝ)| := by push_cast; rfl
      rw [hcast_abs] at hm
      calc (2 : ℝ)⁻¹ ^ a * (Nat.choose a r : ℝ) * (ballotCoeff b m : ℝ) * (ballotCoeff c n : ℝ) *
            ‖(adm.card : ℂ)⁻¹ * ∑ η ∈ adm,
              (Polynomial.Chebyshev.U ℂ (m : ℤ)).eval (mellinSignedSum K hq η / 2) *
              (Polynomial.Chebyshev.U ℂ (n : ℤ)).eval (mellinSignedSum K hq (η * χℂ) / 2) *
              (jacobiPhase K hq η) ^ (2 * (r : ℤ) - (a : ℤ))‖
          ≤ (2 : ℝ)⁻¹ ^ a * (Nat.choose a r : ℝ) * (ballotCoeff b m : ℝ) * (ballotCoeff c n : ℝ) *
              (Cm * ((m + 1 : ℝ) * (n + 1 : ℝ) *
                (1 + (|2 * (r : ℤ) - (a : ℤ)| : ℝ) + (m : ℝ) * (m + 2) + (n : ℝ) * (n + 2))) /
                Real.sqrt (Fintype.card K : ℝ)) :=
            mul_le_mul_of_nonneg_left hm (by positivity)
        _ = w r m n / Real.sqrt (Fintype.card K : ℝ) := by simp [w]; ring
  refine hbound.trans ?_
  exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

/-- Theorem 1.4 (`thm:pure`) derived from Lemma 8.1 (`lem:marginal`). -/
theorem pure_mellin_law_of_marginal (hmarg : MellinMarginalStmt) :
    ∀ (f : MvPolynomial (Fin 3) ℂ), ∃ C : ℝ, 0 < C ∧
      ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K]
        (hq : Fintype.card K % 4 = 1),
        let _ : Fintype (MulChar K ℂ) := Fintype.ofFinite _
        let _ : DecidableEq (MulChar K ℂ) := Classical.decEq _
        let adm : Finset (MulChar K ℂ) := Finset.univ.filter (fun η => η ^ 4 ≠ 1)
        adm.Nonempty →
        let χℂ : MulChar K ℂ := (quadraticChar K).ringHomComp (Int.castRingHom ℂ)
        ‖(adm.card : ℂ)⁻¹ *
          (∑ η ∈ adm,
            MvPolynomial.eval
              ![mellinAdjEig K hq η, mellinSignedSum K hq η,
                mellinSignedSum K hq (η * χℂ)] f) -
          ∫ x in (-1 : ℝ)..1,
            ((1 / (Real.pi * Real.sqrt (1 - x ^ 2)) : ℝ) : ℂ) *
              ∫ y in (-2 : ℝ)..2,
                ((Real.sqrt (4 - y ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
                  ∫ z in (-2 : ℝ)..2,
                    ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
                      MvPolynomial.eval ![(x : ℂ), (y : ℂ), (z : ℂ)] f‖ ≤
          C / Real.sqrt (Fintype.card K : ℝ) := by
  classical
  intro f
  have hmono : ∀ d : Fin 3 →₀ ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (hq : Fintype.card K % 4 = 1),
        let _ : Fintype (MulChar K ℂ) := Fintype.ofFinite _
        let _ : DecidableEq (MulChar K ℂ) := Classical.decEq _
        let adm : Finset (MulChar K ℂ) := Finset.univ.filter (fun η => η ^ 4 ≠ 1)
        adm.Nonempty →
        let χℂ : MulChar K ℂ := (quadraticChar K).ringHomComp (Int.castRingHom ℂ)
        ‖(adm.card : ℂ)⁻¹ *
          (∑ η ∈ adm,
            mellinAdjEig K hq η ^ d 0 * mellinSignedSum K hq η ^ d 1 *
              mellinSignedSum K hq (η * χℂ) ^ d 2) -
          ∫ x in (-1 : ℝ)..1,
            ((1 / (Real.pi * Real.sqrt (1 - x ^ 2)) : ℝ) : ℂ) *
              ∫ y in (-2 : ℝ)..2,
                ((Real.sqrt (4 - y ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
                  ∫ z in (-2 : ℝ)..2,
                    ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
                      ((x : ℂ) ^ d 0 * (y : ℂ) ^ d 1 * (z : ℂ) ^ d 2)‖ ≤
          C / Real.sqrt (Fintype.card K : ℝ) := fun d =>
    pure_mellin_law_monomial hmarg (d 0) (d 1) (d 2)
  choose Cd hCd_pos hCd using hmono
  refine ⟨1 + ∑ d ∈ f.support, ‖f.coeff d‖ * Cd d,
    by have : 0 ≤ ∑ d ∈ f.support, ‖f.coeff d‖ * Cd d :=
        Finset.sum_nonneg fun d _ => mul_nonneg (norm_nonneg _) (hCd_pos d).le
       linarith, fun K _ _ _ hq => ?_⟩
  intro _ _ adm hadm χℂ
  -- Expand `MvPolynomial.eval v f` into monomials.
  have heval_eq : ∀ v : Fin 3 → ℂ,
      MvPolynomial.eval v f = ∑ d ∈ f.support, f.coeff d * (v 0 ^ d 0 * v 1 ^ d 1 * v 2 ^ d 2) := by
    intro v
    conv_lhs => rw [f.as_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_three]
  -- Pull `∑ d ∈ f.support` out of both the character average and the triple integral!
  have hsum_avg : (adm.card : ℂ)⁻¹ *
      (∑ η ∈ adm, MvPolynomial.eval ![mellinAdjEig K hq η, mellinSignedSum K hq η,
          mellinSignedSum K hq (η * χℂ)] f) =
      ∑ d ∈ f.support, f.coeff d * ((adm.card : ℂ)⁻¹ * ∑ η ∈ adm,
        mellinAdjEig K hq η ^ d 0 * mellinSignedSum K hq η ^ d 1 *
          mellinSignedSum K hq (η * χℂ) ^ d 2) := by
    simp_rw [heval_eq]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.mul_sum]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    ring
  have hsum_int :
      ∫ x in (-1 : ℝ)..1, ((1 / (Real.pi * Real.sqrt (1 - x ^ 2)) : ℝ) : ℂ) *
        ∫ y in (-2 : ℝ)..2, ((Real.sqrt (4 - y ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ z in (-2 : ℝ)..2, ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
            MvPolynomial.eval ![(x : ℂ), (y : ℂ), (z : ℂ)] f =
      ∑ d ∈ f.support, f.coeff d *
        ∫ x in (-1 : ℝ)..1, ((1 / (Real.pi * Real.sqrt (1 - x ^ 2)) : ℝ) : ℂ) *
          ∫ y in (-2 : ℝ)..2, ((Real.sqrt (4 - y ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ z in (-2 : ℝ)..2, ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
              ((x : ℂ) ^ d 0 * (y : ℂ) ^ d 1 * (z : ℂ) ^ d 2) := by
    have heval3 : ∀ x y z : ℝ,
        MvPolynomial.eval ![(x : ℂ), (y : ℂ), (z : ℂ)] f =
          ∑ d ∈ f.support, f.coeff d * ((x : ℂ) ^ d 0 * (y : ℂ) ^ d 1 * (z : ℂ) ^ d 2) :=
      fun x y z => heval_eq ![(x : ℂ), (y : ℂ), (z : ℂ)]
    simp_rw [heval3]
    have hz_sum : ∀ x y : ℝ,
        ∫ z in (-2 : ℝ)..2, ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
          ∑ d ∈ f.support, f.coeff d * ((x : ℂ) ^ d 0 * (y : ℂ) ^ d 1 * (z : ℂ) ^ d 2) =
        ∑ d ∈ f.support, ∫ z in (-2 : ℝ)..2, ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
          (f.coeff d * ((x : ℂ) ^ d 0 * (y : ℂ) ^ d 1 * (z : ℂ) ^ d 2)) := fun x y => by
      simp_rw [Finset.mul_sum]
      exact intervalIntegral.integral_finsetSum fun d _ =>
        (by fun_prop : Continuous fun z : ℝ =>
          ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
            (f.coeff d * ((x : ℂ) ^ d 0 * (y : ℂ) ^ d 1 * (z : ℂ) ^ d 2))).intervalIntegrable _ _
    simp_rw [hz_sum]
    have hy_sum : ∀ x : ℝ,
        ∫ y in (-2 : ℝ)..2, ((Real.sqrt (4 - y ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
          ∑ d ∈ f.support, ∫ z in (-2 : ℝ)..2, ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
            (f.coeff d * ((x : ℂ) ^ d 0 * (y : ℂ) ^ d 1 * (z : ℂ) ^ d 2)) =
        ∑ d ∈ f.support, ∫ y in (-2 : ℝ)..2, ((Real.sqrt (4 - y ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ z in (-2 : ℝ)..2, ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
            (f.coeff d * ((x : ℂ) ^ d 0 * (y : ℂ) ^ d 1 * (z : ℂ) ^ d 2)) := fun x => by
      simp_rw [Finset.mul_sum]
      refine intervalIntegral.integral_finsetSum fun d _ => ?_
      have hconst_z : ∀ y : ℝ,
          ∫ z in (-2 : ℝ)..2, ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
            (f.coeff d * ((x : ℂ) ^ d 0 * (y : ℂ) ^ d 1 * (z : ℂ) ^ d 2)) =
          (f.coeff d * (x : ℂ) ^ d 0 * (y : ℂ) ^ d 1) *
            ∫ z in (-2 : ℝ)..2, ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) * (z : ℂ) ^ d 2 :=
        fun y => by
          rw [← intervalIntegral.integral_const_mul]
          congr 1; ext z; ring
      simp_rw [hconst_z]
      exact (by fun_prop : Continuous fun y : ℝ =>
        ((Real.sqrt (4 - y ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
          ((f.coeff d * (x : ℂ) ^ d 0 * (y : ℂ) ^ d 1) * _)).intervalIntegrable _ _
    simp_rw [hy_sum]
    have hx_pull : ∀ d : Fin 3 →₀ ℕ, ∀ x : ℝ,
        ∫ y in (-2 : ℝ)..2, ((Real.sqrt (4 - y ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ z in (-2 : ℝ)..2, ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
            (f.coeff d * ((x : ℂ) ^ d 0 * (y : ℂ) ^ d 1 * (z : ℂ) ^ d 2)) =
        f.coeff d *
          ∫ y in (-2 : ℝ)..2, ((Real.sqrt (4 - y ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ z in (-2 : ℝ)..2, ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
              ((x : ℂ) ^ d 0 * (y : ℂ) ^ d 1 * (z : ℂ) ^ d 2) := fun d x => by
      have h1 : ∀ y : ℝ,
          ∫ z in (-2 : ℝ)..2, ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
            (f.coeff d * ((x : ℂ) ^ d 0 * (y : ℂ) ^ d 1 * (z : ℂ) ^ d 2)) =
          f.coeff d * ∫ z in (-2 : ℝ)..2, ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
            ((x : ℂ) ^ d 0 * (y : ℂ) ^ d 1 * (z : ℂ) ^ d 2) := fun y => by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext z; ring
      simp_rw [h1, ← mul_assoc, mul_comm _ (f.coeff d), mul_assoc,
        intervalIntegral.integral_const_mul]
    simp_rw [Finset.mul_sum]
    have hint_x : ∀ d ∈ f.support, IntervalIntegrable
        (fun x : ℝ => ((1 / (Real.pi * Real.sqrt (1 - x ^ 2)) : ℝ) : ℂ) *
          ∫ y in (-2 : ℝ)..2, ((Real.sqrt (4 - y ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ z in (-2 : ℝ)..2, ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
              (f.coeff d * ((x : ℂ) ^ d 0 * (y : ℂ) ^ d 1 * (z : ℂ) ^ d 2)))
        volume (-1) 1 := by
      intro d _
      let Iy : ℂ := ∫ y in (-2 : ℝ)..2,
        ((Real.sqrt (4 - y ^ 2) / (2 * Real.pi) : ℝ) : ℂ) * (y : ℂ) ^ d 1
      let Iz : ℂ := ∫ z in (-2 : ℝ)..2,
        ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) * (z : ℂ) ^ d 2
      have hrew : (fun x : ℝ => ((1 / (Real.pi * Real.sqrt (1 - x ^ 2)) : ℝ) : ℂ) *
          ∫ y in (-2 : ℝ)..2, ((Real.sqrt (4 - y ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ z in (-2 : ℝ)..2, ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
              (f.coeff d * ((x : ℂ) ^ d 0 * (y : ℂ) ^ d 1 * (z : ℂ) ^ d 2))) =
          fun x : ℝ => (f.coeff d * Iy * Iz) *
            (((1 / (Real.pi * Real.sqrt (1 - x ^ 2)) : ℝ) : ℂ) * (x : ℂ) ^ d 0) := by
        ext x
        have h1 : ∀ y : ℝ,
            ∫ z in (-2 : ℝ)..2, ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
              (f.coeff d * ((x : ℂ) ^ d 0 * (y : ℂ) ^ d 1 * (z : ℂ) ^ d 2)) =
            (f.coeff d * (x : ℂ) ^ d 0 * (y : ℂ) ^ d 1) * Iz := fun y => by
          rw [← intervalIntegral.integral_const_mul]; congr 1; ext z; ring
        simp_rw [h1]
        have h2 : ∫ y in (-2 : ℝ)..2, ((Real.sqrt (4 - y ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
            ((f.coeff d * (x : ℂ) ^ d 0 * (y : ℂ) ^ d 1) * Iz) =
            (f.coeff d * (x : ℂ) ^ d 0 * Iz) * Iy := by
          rw [← intervalIntegral.integral_const_mul]; congr 1; ext y; ring
        rw [h2]; ring
      rw [hrew]
      refine IntervalIntegrable.const_mul ?_ _
      have hcont : ContinuousOn (fun x : ℝ => (x : ℂ) ^ d 0) (Set.uIcc (-1) 1) := by fun_prop
      have harcC : IntervalIntegrable
          (fun x : ℝ => ((1 / (Real.pi * Real.sqrt (1 - x ^ 2)) : ℝ) : ℂ)) volume (-1) 1 :=
        ⟨Complex.ofRealCLM.integrable_comp intervalIntegrable_arcsine_density.1,
         Complex.ofRealCLM.integrable_comp intervalIntegrable_arcsine_density.2⟩
      exact (harcC.continuousOn_mul hcont).congr_ae
        (Filter.Eventually.of_forall fun _ => by ring)
    rw [intervalIntegral.integral_finsetSum hint_x]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp_rw [hx_pull d, ← mul_assoc, mul_comm _ (f.coeff d), mul_assoc,
      intervalIntegral.integral_const_mul]
  rw [hsum_avg, hsum_int, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ d ∈ f.support, ‖f.coeff d * _ - f.coeff d * _‖
      = ∑ d ∈ f.support, ‖f.coeff d‖ * ‖_ - _‖ := Finset.sum_congr rfl fun d _ => by
          rw [← mul_sub, norm_mul]
    _ ≤ ∑ d ∈ f.support, ‖f.coeff d‖ * (Cd d / Real.sqrt (Fintype.card K : ℝ)) :=
        Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (hCd d K hq hadm) (norm_nonneg _)
    _ = (∑ d ∈ f.support, ‖f.coeff d‖ * Cd d) / Real.sqrt (Fintype.card K : ℝ) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun d _ => by ring
    _ ≤ (1 + ∑ d ∈ f.support, ‖f.coeff d‖ * Cd d) / Real.sqrt (Fintype.card K : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

end PolynomialExpansions

end Paley.Mellin

end
