/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Quartet.FreeModel

import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Analytic Resolvent Edge and `R`-Transform Comparison for `thm:quartet`

Provides the real-analytic free-model comparison pieces for Theorem 9.3 (`thm:quartet`):
- `semicircleCauchy_ge_inv`: `1 / x ≤ G_{β h}(x)` for `x > 2 β > 0`.
- `semicircleCauchy_strictAnti_gap`: quantitative strict anti-monotonicity
 `G_{β h}(x₂) + (x₂ - x₁) / (x₁ x₂) ≤ G_{β h}(x₁)` for `2 β < x₁ ≤ x₂`.
- `semicircleCauchy_sub_le`: `|G_{β h}(x₁) - G_{β h}(x₂)| ≤ |x₁ - x₂| / ((x₁ - 2 β)(x₂ - 2 β))`,
 yielding `semicircleCauchy_continuousOn`.
- `existsUnique_semicircleCauchy_eq`: for `0 < g < 1 / (2 β)`, `0 < d`, and
 `G_{β h}(1 / g + d) < g`, there exists a unique `x ∈ [1 / g, 1 / g + d)` with `G_{β h}(x) = g`,
 so the `R`-transform value `R(g) = x - 1 / g` satisfies `0 ≤ R(g) < d` (with explicit gap).
- `quartet_rTransform_lt_d_zero`, `quartet_rTransform_lt_d_one`: instantiates the exact endpoint
 certificates `FreeModel.quartet_cauchy_cert_zero` / `quartet_cauchy_cert_one` to obtain
 `R_{β h}(qG0Hi) < d(0)` and `R_{β h}(qG1Hi) < d(1)` with uniform positive slack.
- `quartet_gStar_monoOn`, `quartet_gStar_convexOn`, `quartet_rTransform_lt_d_all`,
 `quartet_rTransform_lt_d_concrete`: combines monotonicity and convexity of `t ↦ g_*(√t)` with
 the certified endpoint bounds to conclude `R(g_*(s)) + δ ≤ d(s)` with an explicit positive slack
 `δ > 0` uniformly on `[-1, 1]` whenever `R` is increasing and convex and agrees with the inverse
 of `G_{β h}` at `qG0Hi` and `qG1Hi`.
- `orderConvex_fixedPoint_unique`: proves the finite-index order-convex fixed-point uniqueness
 step of Lemma 9.1 (`lem:edge`); the infinite-dimensional `L^∞`
 extension remains separate.
-/

open MeasureTheory Set

public section

namespace Paley.Quartet

section CauchyMonotonicity

private lemma integral_semicircleDensity_eq_one :
    ∫ u in (-2 : ℝ)..2, semicircleDensity u = 1 := by
  have h := integral_semicircle_pow_even 0
  simpa [catalan] using h

private lemma continuous_semicircleDensity' : Continuous semicircleDensity := by
  unfold semicircleDensity
  exact (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).div_const _

private lemma semicircleCauchy_sym_formula {β x : ℝ} (hβ : 0 < β) (hx : 2 * β < x) :
    let d : ℝ := x - 2 * β
    let kS : ℝ × ℝ → ℝ := fun p =>
      (x / max (d ^ 2) (x ^ 2 - (β * ((p.1 + p.2) / 2)) ^ 2)) * semicircleDensity p.2
    semicircleCauchy β x =
      ∫ u in (-2 : ℝ)..2, (∫ v in (-2 : ℝ)..2, kS (u, v)) * semicircleDensity u := by
  intro d kS
  have hd_pos : 0 < d := by dsimp only [d]; linarith
  let kM : ℝ × ℝ → ℝ := fun p =>
    (max d (x - β * ((p.1 + p.2) / 2)))⁻¹ * semicircleDensity p.2
  let kP : ℝ × ℝ → ℝ := fun p =>
    (max d (x + β * ((p.1 + p.2) / 2)))⁻¹ * semicircleDensity p.2
  have hkM_cont : Continuous kM :=
    ((continuous_const.max (continuous_const.sub
      (continuous_const.mul ((continuous_fst.add continuous_snd).div_const 2)))).inv₀
      fun p => (lt_of_lt_of_le hd_pos (le_max_left _ _)).ne').mul
      (continuous_semicircleDensity'.comp continuous_snd)
  have hkP_cont : Continuous kP :=
    ((continuous_const.max (continuous_const.add
      (continuous_const.mul ((continuous_fst.add continuous_snd).div_const 2)))).inv₀
      fun p => (lt_of_lt_of_le hd_pos (le_max_left _ _)).ne').mul
      (continuous_semicircleDensity'.comp continuous_snd)
  have hmem : ∀ {u v : ℝ}, u ∈ Set.uIcc (-2 : ℝ) 2 → v ∈ Set.uIcc (-2 : ℝ) 2 →
      d ≤ x - β * ((u + v) / 2) ∧ d ≤ x + β * ((u + v) / 2) ∧
        d ^ 2 ≤ x ^ 2 - (β * ((u + v) / 2)) ^ 2 := by
    intro u v hu hv
    rw [Set.uIcc_of_le (by norm_num : (-2 : ℝ) ≤ 2)] at hu hv
    have h1 : d ≤ x - β * ((u + v) / 2) := by dsimp only [d]; nlinarith [hu.1, hu.2, hv.1, hv.2]
    have h2 : d ≤ x + β * ((u + v) / 2) := by dsimp only [d]; nlinarith [hu.1, hu.2, hv.1, hv.2]
    have hmul := mul_le_mul h1 h2 hd_pos.le (by linarith)
    exact ⟨h1, h2, by nlinarith⟩
  have hM_eq : semicircleCauchy β x =
      ∫ u in (-2 : ℝ)..2, (∫ v in (-2 : ℝ)..2, kM (u, v)) * semicircleDensity u := by
    unfold semicircleCauchy
    refine intervalIntegral.integral_congr fun u hu => ?_
    congr 1
    refine intervalIntegral.integral_congr fun v hv => ?_
    simp only [kM, max_eq_right (hmem hu hv).1]
  have hP_eq : semicircleCauchy β x =
      ∫ u in (-2 : ℝ)..2, (∫ v in (-2 : ℝ)..2, kP (u, v)) * semicircleDensity u := by
    have hneg : semicircleCauchy β x =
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
      have hsd_neg : ∀ t : ℝ, semicircleDensity (-t) = semicircleDensity t := fun t => by
        simp [semicircleDensity]
      rw [hsd_neg]
      congr 1
      have h2 := intervalIntegral.integral_comp_neg
        (f := fun v => (x - β * ((-u + v) / 2))⁻¹ * semicircleDensity v) (a := (-2 : ℝ)) (b := 2)
      simp only [neg_neg] at h2
      rw [← h2]
      refine intervalIntegral.integral_congr fun v _ => ?_
      rw [hsd_neg]; congr 1; congr 1; ring
    rw [hneg]
    refine intervalIntegral.integral_congr fun u hu => ?_
    congr 1
    refine intervalIntegral.integral_congr fun v hv => ?_
    simp only [kP, max_eq_right (hmem hu hv).2.1]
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
                  hkM_cont (-2) 2).mul continuous_semicircleDensity') _ _
            · exact Continuous.intervalIntegrable
                ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
                  hkP_cont (-2) 2).mul continuous_semicircleDensity') _ _
      _ = ∫ u in (-2 : ℝ)..2, (2 * ∫ v in (-2 : ℝ)..2, kS (u, v)) * semicircleDensity u := by
            refine intervalIntegral.integral_congr fun u hu => ?_
            have hMi : IntervalIntegrable (fun v => kM (u, v)) volume (-2) 2 :=
              (hkM_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
            have hPi : IntervalIntegrable (fun v => kP (u, v)) volume (-2) 2 :=
              (hkP_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
            rw [← add_mul, ← intervalIntegral.integral_add hMi hPi,
              ← intervalIntegral.integral_const_mul]
            congr 1
            refine intervalIntegral.integral_congr fun v hv => ?_
            rcases hmem hu hv with ⟨h1, h2, h3⟩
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

private lemma double_semicircle_integral_mono {f g : ℝ × ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ u ∈ Set.Icc (-2 : ℝ) 2, ∀ v ∈ Set.Icc (-2 : ℝ) 2, f (u, v) ≤ g (u, v)) :
    ∫ u in (-2 : ℝ)..2, (∫ v in (-2 : ℝ)..2, f (u, v) * semicircleDensity v) *
        semicircleDensity u ≤
      ∫ u in (-2 : ℝ)..2, (∫ v in (-2 : ℝ)..2, g (u, v) * semicircleDensity v) *
        semicircleDensity u := by
  refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun u hu => ?_
  · exact Continuous.intervalIntegrable
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (hf.mul (continuous_semicircleDensity'.comp continuous_snd)) (-2) 2).mul
        continuous_semicircleDensity') _ _
  · exact Continuous.intervalIntegrable
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (hg.mul (continuous_semicircleDensity'.comp continuous_snd)) (-2) 2).mul
        continuous_semicircleDensity') _ _
  · refine mul_le_mul_of_nonneg_right ?_ (semicircleDensity_nonneg u)
    refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun v hv => ?_
    · exact ((hf.comp (continuous_const.prodMk continuous_id)).mul
        continuous_semicircleDensity').intervalIntegrable _ _
    · exact ((hg.comp (continuous_const.prodMk continuous_id)).mul
        continuous_semicircleDensity').intervalIntegrable _ _
    · exact mul_le_mul_of_nonneg_right (hle u hu v hv) (semicircleDensity_nonneg v)

private lemma double_semicircle_integral_const (c : ℝ) :
    ∫ u in (-2 : ℝ)..2, (∫ v in (-2 : ℝ)..2, c * semicircleDensity v) *
        semicircleDensity u = c := by
  simp_rw [intervalIntegral.integral_const_mul, integral_semicircleDensity_eq_one, mul_one]

/-- Symmetry lower bound `G_{β h}(x) ≥ 1 / x` for `x > 2 β > 0`. -/
theorem semicircleCauchy_ge_inv {β x : ℝ} (hβ : 0 < β) (hx : 2 * β < x) :
    1 / x ≤ semicircleCauchy β x := by
  have hx_pos : 0 < x := by linarith
  have hd_pos : 0 < x - 2 * β := by linarith
  rw [semicircleCauchy_sym_formula hβ hx]
  let d : ℝ := x - 2 * β
  let f : ℝ × ℝ → ℝ := fun _ => 1 / x
  let g : ℝ × ℝ → ℝ := fun p => x / max (d ^ 2) (x ^ 2 - (β * ((p.1 + p.2) / 2)) ^ 2)
  have hg_cont : Continuous g :=
    continuous_const.div
      (continuous_const.max (continuous_const.sub
        ((continuous_const.mul ((continuous_fst.add continuous_snd).div_const 2)).pow 2)))
      fun p => (lt_of_lt_of_le (sq_pos_of_pos hd_pos) (le_max_left _ _)).ne'
  have hle := double_semicircle_integral_mono (f := f) (g := g) continuous_const hg_cont
    fun u hu v hv => by
      have h1 : d ≤ x - β * ((u + v) / 2) := by dsimp only [d]; nlinarith [hu.1, hu.2, hv.1, hv.2]
      have h2 : d ≤ x + β * ((u + v) / 2) := by dsimp only [d]; nlinarith [hu.1, hu.2, hv.1, hv.2]
      have hd2 : d ^ 2 ≤ x ^ 2 - (β * ((u + v) / 2)) ^ 2 := by
        have := mul_le_mul h1 h2 hd_pos.le (by linarith); nlinarith
      simp only [f, g, max_eq_right hd2]
      rw [div_le_div_iff₀ hx_pos (by linarith [sq_pos_of_pos hd_pos])]
      nlinarith [sq_nonneg (β * ((u + v) / 2))]
  dsimp only [f, g, d] at hle
  rwa [double_semicircle_integral_const] at hle

/-- Quantitative strict anti-monotonicity of `G_{β h}(x)` on `(2 β, ∞)`:
`G_{β h}(x₂) + (x₂ - x₁) / (x₁ x₂) ≤ G_{β h}(x₁)` whenever `2 β < x₁ ≤ x₂`. -/
theorem semicircleCauchy_strictAnti_gap {β x₁ x₂ : ℝ} (hβ : 0 < β) (hx₁ : 2 * β < x₁)
    (hle : x₁ ≤ x₂) :
    semicircleCauchy β x₂ + (x₂ - x₁) / (x₁ * x₂) ≤ semicircleCauchy β x₁ := by
  have hx₂ : 2 * β < x₂ := lt_of_lt_of_le hx₁ hle
  have hx₁_pos : 0 < x₁ := by linarith
  have hx₂_pos : 0 < x₂ := by linarith
  have hd₁_pos : 0 < x₁ - 2 * β := by linarith
  have hd₂_pos : 0 < x₂ - 2 * β := by linarith
  rw [semicircleCauchy_sym_formula hβ hx₁, semicircleCauchy_sym_formula hβ hx₂]
  let d₁ : ℝ := x₁ - 2 * β
  let d₂ : ℝ := x₂ - 2 * β
  let g₁ : ℝ × ℝ → ℝ := fun p => x₁ / max (d₁ ^ 2) (x₁ ^ 2 - (β * ((p.1 + p.2) / 2)) ^ 2)
  let g₂ : ℝ × ℝ → ℝ := fun p => x₂ / max (d₂ ^ 2) (x₂ ^ 2 - (β * ((p.1 + p.2) / 2)) ^ 2)
  let c : ℝ := (x₂ - x₁) / (x₁ * x₂)
  have hg₁ : Continuous g₁ :=
    continuous_const.div
      (continuous_const.max (continuous_const.sub
        ((continuous_const.mul ((continuous_fst.add continuous_snd).div_const 2)).pow 2)))
      fun p => (lt_of_lt_of_le (sq_pos_of_pos hd₁_pos) (le_max_left _ _)).ne'
  have hg₂ : Continuous g₂ :=
    continuous_const.div
      (continuous_const.max (continuous_const.sub
        ((continuous_const.mul ((continuous_fst.add continuous_snd).div_const 2)).pow 2)))
      fun p => (lt_of_lt_of_le (sq_pos_of_pos hd₂_pos) (le_max_left _ _)).ne'
  have hmono := double_semicircle_integral_mono (f := fun p => g₂ p + c) (g := g₁)
    (hg₂.add continuous_const) hg₁ fun u hu v hv => by
      set w : ℝ := β * ((u + v) / 2)
      have h1a : d₁ ≤ x₁ - w := by dsimp only [d₁, w]; nlinarith [hu.1, hu.2, hv.1, hv.2]
      have h1b : d₁ ≤ x₁ + w := by dsimp only [d₁, w]; nlinarith [hu.1, hu.2, hv.1, hv.2]
      have h2a : d₂ ≤ x₂ - w := by dsimp only [d₂, w]; nlinarith [hu.1, hu.2, hv.1, hv.2]
      have h2b : d₂ ≤ x₂ + w := by dsimp only [d₂, w]; nlinarith [hu.1, hu.2, hv.1, hv.2]
      have hd1 : d₁ ^ 2 ≤ x₁ ^ 2 - w ^ 2 := by
        have := mul_le_mul h1a h1b hd₁_pos.le (by linarith); nlinarith
      have hd2 : d₂ ^ 2 ≤ x₂ ^ 2 - w ^ 2 := by
        have := mul_le_mul h2a h2b hd₂_pos.le (by linarith); nlinarith
      simp only [g₁, g₂, c, w, max_eq_right hd1, max_eq_right hd2]
      have hden1 : 0 < x₁ ^ 2 - w ^ 2 := lt_of_lt_of_le (sq_pos_of_pos hd₁_pos) hd1
      have hden2 : 0 < x₂ ^ 2 - w ^ 2 := lt_of_lt_of_le (sq_pos_of_pos hd₂_pos) hd2
      have hdiff : x₁ / (x₁ ^ 2 - w ^ 2) - x₂ / (x₂ ^ 2 - w ^ 2) =
          (x₂ - x₁) * (x₁ * x₂ + w ^ 2) / ((x₁ ^ 2 - w ^ 2) * (x₂ ^ 2 - w ^ 2)) := by
        field_simp [hden1.ne', hden2.ne']; ring
      have hlb : (x₂ - x₁) / (x₁ * x₂) ≤
          (x₂ - x₁) * (x₁ * x₂ + w ^ 2) / ((x₁ ^ 2 - w ^ 2) * (x₂ ^ 2 - w ^ 2)) := by
        rw [div_le_div_iff₀ (mul_pos hx₁_pos hx₂_pos) (mul_pos hden1 hden2)]
        have hden_le : (x₁ ^ 2 - w ^ 2) * (x₂ ^ 2 - w ^ 2) ≤ (x₁ * x₂) ^ 2 := by
          have hsq1 : x₁ ^ 2 - w ^ 2 ≤ x₁ ^ 2 := by nlinarith [sq_nonneg w]
          have hsq2 : x₂ ^ 2 - w ^ 2 ≤ x₂ ^ 2 := by nlinarith [sq_nonneg w]
          have hm := mul_le_mul hsq1 hsq2 hden2.le (sq_nonneg x₁)
          nlinarith
        have hnum_ge : (x₁ * x₂) ^ 2 ≤ (x₁ * x₂ + w ^ 2) * (x₁ * x₂) := by
          nlinarith [sq_nonneg w, mul_pos hx₁_pos hx₂_pos]
        nlinarith [sub_nonneg.mpr hle]
      linarith
  have hsplit : ∫ u in (-2 : ℝ)..2,
        (∫ v in (-2 : ℝ)..2, (g₂ (u, v) + c) * semicircleDensity v) * semicircleDensity u =
      (∫ u in (-2 : ℝ)..2, (∫ v in (-2 : ℝ)..2, g₂ (u, v) * semicircleDensity v) *
        semicircleDensity u) + c := by
    have hinner : ∀ u : ℝ,
        (∫ v in (-2 : ℝ)..2, (g₂ (u, v) + c) * semicircleDensity v) * semicircleDensity u =
          (∫ v in (-2 : ℝ)..2, g₂ (u, v) * semicircleDensity v) * semicircleDensity u +
            c * semicircleDensity u := fun u => by
      have hadd : ∫ v in (-2 : ℝ)..2, (g₂ (u, v) + c) * semicircleDensity v =
          (∫ v in (-2 : ℝ)..2, g₂ (u, v) * semicircleDensity v) +
            ∫ v in (-2 : ℝ)..2, c * semicircleDensity v := by
        rw [← intervalIntegral.integral_add]
        · refine intervalIntegral.integral_congr fun v _ => by ring
        · exact ((hg₂.comp (continuous_const.prodMk continuous_id)).mul
            continuous_semicircleDensity').intervalIntegrable _ _
        · exact (continuous_const.mul continuous_semicircleDensity').intervalIntegrable _ _
      rw [hadd, intervalIntegral.integral_const_mul, integral_semicircleDensity_eq_one, mul_one]
      ring
    simp_rw [hinner]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      integral_semicircleDensity_eq_one, mul_one]
    · exact Continuous.intervalIntegrable
        ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (hg₂.mul (continuous_semicircleDensity'.comp continuous_snd)) (-2) 2).mul
          continuous_semicircleDensity') _ _
    · exact (continuous_const.mul continuous_semicircleDensity').intervalIntegrable _ _
  linarith

/-- Strict anti-monotonicity of `semicircleCauchy β` on `(2 β, ∞)`. -/
theorem semicircleCauchy_strictAnti {β : ℝ} (hβ : 0 < β) :
    StrictAntiOn (semicircleCauchy β) (Set.Ioi (2 * β)) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  have hx₁_pos : 0 < x₁ := by linarith [Set.mem_Ioi.mp hx₁]
  have hx₂_pos : 0 < x₂ := by linarith [Set.mem_Ioi.mp hx₂]
  have hgap := semicircleCauchy_strictAnti_gap hβ (Set.mem_Ioi.mp hx₁) hlt.le
  have hpos : 0 < (x₂ - x₁) / (x₁ * x₂) := div_pos (sub_pos.mpr hlt) (mul_pos hx₁_pos hx₂_pos)
  linarith

/-- Quantitative Lipschitz upper bound for `G_{β h}` on `(2 β, ∞)`:
for `2 β < x₁ ≤ x₂`, `G_{β h}(x₁) - G_{β h}(x₂) ≤ (x₂ - x₁) / ((x₁ - 2 β)(x₂ - 2 β))`. -/
theorem semicircleCauchy_sub_le {β x₁ x₂ : ℝ} (hβ : 0 < β) (hx₁ : 2 * β < x₁) (hle : x₁ ≤ x₂) :
    semicircleCauchy β x₁ - semicircleCauchy β x₂ ≤ (x₂ - x₁) / ((x₁ - 2 * β) * (x₂ - 2 * β)) := by
  have hx₂ : 2 * β < x₂ := lt_of_lt_of_le hx₁ hle
  have hd₁_pos : 0 < x₁ - 2 * β := by linarith
  have hd₂_pos : 0 < x₂ - 2 * β := by linarith
  let d₁ : ℝ := x₁ - 2 * β
  let d₂ : ℝ := x₂ - 2 * β
  let f₁ : ℝ × ℝ → ℝ := fun p => (max d₁ (x₁ - β * ((p.1 + p.2) / 2)))⁻¹
  let f₂ : ℝ × ℝ → ℝ := fun p => (max d₂ (x₂ - β * ((p.1 + p.2) / 2)))⁻¹
  let L : ℝ := (x₂ - x₁) / (d₁ * d₂)
  have hf₁ : Continuous f₁ :=
    (continuous_const.max (continuous_const.sub
      (continuous_const.mul ((continuous_fst.add continuous_snd).div_const 2)))).inv₀
      fun p => (lt_of_lt_of_le hd₁_pos (le_max_left _ _)).ne'
  have hf₂ : Continuous f₂ :=
    (continuous_const.max (continuous_const.sub
      (continuous_const.mul ((continuous_fst.add continuous_snd).div_const 2)))).inv₀
      fun p => (lt_of_lt_of_le hd₂_pos (le_max_left _ _)).ne'
  have heq₁ : semicircleCauchy β x₁ =
      ∫ u in (-2 : ℝ)..2, (∫ v in (-2 : ℝ)..2, f₁ (u, v) * semicircleDensity v) *
        semicircleDensity u := by
    unfold semicircleCauchy
    refine intervalIntegral.integral_congr fun u hu => ?_
    congr 1
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le (by norm_num : (-2 : ℝ) ≤ 2)] at hu hv
    have hd : d₁ ≤ x₁ - β * ((u + v) / 2) := by dsimp only [d₁]; nlinarith [hu.1, hu.2, hv.1, hv.2]
    simp only [f₁, max_eq_right hd]
  have heq₂ : semicircleCauchy β x₂ =
      ∫ u in (-2 : ℝ)..2, (∫ v in (-2 : ℝ)..2, f₂ (u, v) * semicircleDensity v) *
        semicircleDensity u := by
    unfold semicircleCauchy
    refine intervalIntegral.integral_congr fun u hu => ?_
    congr 1
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le (by norm_num : (-2 : ℝ) ≤ 2)] at hu hv
    have hd : d₂ ≤ x₂ - β * ((u + v) / 2) := by dsimp only [d₂]; nlinarith [hu.1, hu.2, hv.1, hv.2]
    simp only [f₂, max_eq_right hd]
  rw [heq₁, heq₂]
  have hmono := double_semicircle_integral_mono (f := f₁) (g := fun p => f₂ p + L)
    hf₁ (hf₂.add continuous_const) fun u hu v hv => by
      set w : ℝ := β * ((u + v) / 2)
      have h1 : d₁ ≤ x₁ - w := by dsimp only [d₁, w]; nlinarith [hu.1, hu.2, hv.1, hv.2]
      have h2 : d₂ ≤ x₂ - w := by dsimp only [d₂, w]; nlinarith [hu.1, hu.2, hv.1, hv.2]
      simp only [f₁, f₂, L, w, max_eq_right h1, max_eq_right h2]
      have hp1 : 0 < x₁ - w := lt_of_lt_of_le hd₁_pos h1
      have hp2 : 0 < x₂ - w := lt_of_lt_of_le hd₂_pos h2
      have hdiff : (x₁ - w)⁻¹ - (x₂ - w)⁻¹ = (x₂ - x₁) / ((x₁ - w) * (x₂ - w)) := by
        field_simp [hp1.ne', hp2.ne']; ring
      have hub : (x₂ - x₁) / ((x₁ - w) * (x₂ - w)) ≤ (x₂ - x₁) / (d₁ * d₂) := by
        exact div_le_div_of_nonneg_left (sub_nonneg.mpr hle) (mul_pos hd₁_pos hd₂_pos)
          (mul_le_mul h1 h2 hd₂_pos.le hp1.le)
      linarith
  have hsplit : ∫ u in (-2 : ℝ)..2,
        (∫ v in (-2 : ℝ)..2, (f₂ (u, v) + L) * semicircleDensity v) * semicircleDensity u =
      (∫ u in (-2 : ℝ)..2, (∫ v in (-2 : ℝ)..2, f₂ (u, v) * semicircleDensity v) *
        semicircleDensity u) + L := by
    have hinner : ∀ u : ℝ,
        (∫ v in (-2 : ℝ)..2, (f₂ (u, v) + L) * semicircleDensity v) * semicircleDensity u =
          (∫ v in (-2 : ℝ)..2, f₂ (u, v) * semicircleDensity v) * semicircleDensity u +
            L * semicircleDensity u := fun u => by
      have hadd : ∫ v in (-2 : ℝ)..2, (f₂ (u, v) + L) * semicircleDensity v =
          (∫ v in (-2 : ℝ)..2, f₂ (u, v) * semicircleDensity v) +
            ∫ v in (-2 : ℝ)..2, L * semicircleDensity v := by
        rw [← intervalIntegral.integral_add]
        · refine intervalIntegral.integral_congr fun v _ => by ring
        · exact ((hf₂.comp (continuous_const.prodMk continuous_id)).mul
            continuous_semicircleDensity').intervalIntegrable _ _
        · exact (continuous_const.mul continuous_semicircleDensity').intervalIntegrable _ _
      rw [hadd, intervalIntegral.integral_const_mul, integral_semicircleDensity_eq_one, mul_one]
      ring
    simp_rw [hinner]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      integral_semicircleDensity_eq_one, mul_one]
    · exact Continuous.intervalIntegrable
        ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (hf₂.mul (continuous_semicircleDensity'.comp continuous_snd)) (-2) 2).mul
          continuous_semicircleDensity') _ _
    · exact (continuous_const.mul continuous_semicircleDensity').intervalIntegrable _ _
  linarith

/-- Continuity of `semicircleCauchy β` on `(2 β, ∞)`. -/
theorem semicircleCauchy_continuousOn {β : ℝ} (hβ : 0 < β) :
    ContinuousOn (semicircleCauchy β) (Set.Ioi (2 * β)) := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hd : 0 < x - 2 * β := sub_pos.mpr (Set.mem_Ioi.mp hx)
  let δ : ℝ := min ((x - 2 * β) / 2) (ε * (x - 2 * β) ^ 2 / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ_pos, fun y hy hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hy_sub : (x - 2 * β) / 2 ≤ y - 2 * β := by
    have h1 : |y - x| < (x - 2 * β) / 2 := lt_of_lt_of_le hdist (min_le_left _ _)
    linarith [(abs_lt.mp h1).1]
  have hprod : (x - 2 * β) ^ 2 / 2 ≤ (x - 2 * β) * (y - 2 * β) := by nlinarith
  have hbound : |semicircleCauchy β y - semicircleCauchy β x| ≤
      |y - x| / ((x - 2 * β) * (y - 2 * β)) := by
    rcases le_total x y with hxy | hyx
    · have h1 := semicircleCauchy_strictAnti_gap hβ (Set.mem_Ioi.mp hx) hxy
      have h2 := semicircleCauchy_sub_le hβ (Set.mem_Ioi.mp hx) hxy
      have hnn : 0 ≤ (y - x) / (x * y) :=
        div_nonneg (sub_nonneg.mpr hxy) (mul_nonneg (by linarith) (by linarith))
      rw [abs_of_nonpos (by linarith), abs_of_nonneg (sub_nonneg.mpr hxy)]
      linarith
    · have h1 := semicircleCauchy_strictAnti_gap hβ (Set.mem_Ioi.mp hy) hyx
      have h2 := semicircleCauchy_sub_le hβ (Set.mem_Ioi.mp hy) hyx
      have hnn : 0 ≤ (x - y) / (y * x) :=
        div_nonneg (sub_nonneg.mpr hyx) (mul_nonneg (by linarith) (by linarith))
      rw [abs_of_nonneg (by linarith), abs_of_nonpos (sub_nonpos.mpr hyx), neg_sub]
      simpa [mul_comm] using h2
  have hlt : |y - x| / ((x - 2 * β) * (y - 2 * β)) < ε := by
    have h1 : |y - x| < ε * (x - 2 * β) ^ 2 / 4 := lt_of_lt_of_le hdist (min_le_right _ _)
    have hden_pos : 0 < (x - 2 * β) * (y - 2 * β) := mul_pos hd (by linarith)
    rw [div_lt_iff₀ hden_pos]
    nlinarith
  exact lt_of_le_of_lt hbound hlt

end CauchyMonotonicity

section RTransformInverse

/-- Unique existence of the functional inverse `K_{β h}(g) ∈ [1 / g, 1 / g + d)` and explicit
`R`-transform upper bound `R(g) = K_{β h}(g) - 1 / g < d`:
if `0 < β`, `0 < g`, `2 β g < 1`, `0 ≤ d`, and `G_{β h}(1 / g + d) < g - ε` (with `0 ≤ ε`),
then there exists a unique `x > 2 β` with `G_{β h}(x) = g`, and moreover
`1 / g ≤ x` and `x + ε * ((1 / g - 2 β) * (1 / g + d - 2 β)) < 1 / g + d` when `ε > 0`
(and in any case `x < 1 / g + d`). -/
theorem existsUnique_semicircleCauchy_eq {β g d ε : ℝ} (hβ : 0 < β) (hg : 0 < g)
    (h2βg : 2 * β * g < 1) (hd : 0 ≤ d) (hε : 0 ≤ ε)
    (hcert : semicircleCauchy β (1 / g + d) < g - ε) :
    ∃! x : ℝ, 2 * β < x ∧ semicircleCauchy β x = g ∧
      1 / g ≤ x ∧ x - 1 / g + ε * ((1 / g - 2 * β) * (1 / g + d - 2 * β)) < d := by
  have hxlo_gt : 2 * β < 1 / g := (lt_div_iff₀ hg).mpr h2βg
  have hxlo_le : 1 / g ≤ 1 / g + d := by linarith
  have hlo : g ≤ semicircleCauchy β (1 / g) := by
    have h := semicircleCauchy_ge_inv hβ hxlo_gt
    rwa [one_div_one_div] at h
  have hhi : semicircleCauchy β (1 / g + d) < g := by linarith
  have hcont : ContinuousOn (semicircleCauchy β) (Set.Icc (1 / g) (1 / g + d)) :=
    (semicircleCauchy_continuousOn hβ).mono fun t ht => lt_of_lt_of_le hxlo_gt ht.1
  have hmem : g ∈ Set.Icc (semicircleCauchy β (1 / g + d)) (semicircleCauchy β (1 / g)) :=
    ⟨hhi.le, hlo⟩
  obtain ⟨x, hxIcc, hxg⟩ := intermediate_value_Icc' hxlo_le hcont hmem
  have hx_gt : 2 * β < x := lt_of_lt_of_le hxlo_gt hxIcc.1
  have hgap : x - 1 / g + ε * ((1 / g - 2 * β) * (1 / g + d - 2 * β)) < d := by
    have hlip := semicircleCauchy_sub_le hβ hx_gt hxIcc.2
    rw [hxg] at hlip
    have hεlt : ε < (1 / g + d - x) / ((x - 2 * β) * (1 / g + d - 2 * β)) := by linarith
    have hden_pos : 0 < (x - 2 * β) * (1 / g + d - 2 * β) :=
      mul_pos (by linarith) (by linarith)
    have hmul : ε * ((x - 2 * β) * (1 / g + d - 2 * β)) < 1 / g + d - x :=
      (lt_div_iff₀ hden_pos).mp hεlt
    have hden_le : (1 / g - 2 * β) * (1 / g + d - 2 * β) ≤ (x - 2 * β) * (1 / g + d - 2 * β) :=
      mul_le_mul_of_nonneg_right (by linarith [hxIcc.1]) (by linarith)
    have hprod_le : ε * ((1 / g - 2 * β) * (1 / g + d - 2 * β)) ≤
        ε * ((x - 2 * β) * (1 / g + d - 2 * β)) :=
      mul_le_mul_of_nonneg_left hden_le hε
    linarith
  refine ⟨x, ⟨hx_gt, hxg, hxIcc.1, hgap⟩, fun y hy => ?_⟩
  exact (semicircleCauchy_strictAnti hβ).injOn (Set.mem_Ioi.mpr hy.1) (Set.mem_Ioi.mpr hx_gt)
    (hy.2.1.trans hxg.symm)

/-- Monotonicity of the `R`-transform upper bound: if `g' ≤ g` with `0 < g'`, `2 β g < 1`,
`0 ≤ d`, and `G_{β h}(1 / g + d) < g - ε`, then for the exact inverse `K(g')` (`G(K(g')) = g'`),
we still have `K(g') - 1 / g' < d` (with the same explicit gap at `g`). -/
theorem quartet_rTransform_lt_d_zero :
    let β : ℝ := (qParamBeta : ℝ)
    let g0 : ℝ := (qG0Hi : ℝ)
    let d0 : ℝ := (qParamU : ℝ) - (qParamV : ℝ)
    ∃! x : ℝ, 2 * β < x ∧ semicircleCauchy β x = g0 ∧
      1 / g0 ≤ x ∧ x - 1 / g0 + (1 / 1000000 : ℝ) * ((1 / g0 - 2 * β) * (1 / g0 + d0 - 2 * β)) <
        d0 := by
  refine existsUnique_semicircleCauchy_eq
    (by simp [qParamBeta, qParamB])
    (by simp [qG0Hi])
    (by simp [qParamBeta, qParamB, qG0Hi]; norm_num)
    (by simp [qParamU, qParamV]; norm_num)
    (by norm_num)
    quartet_cauchy_cert_zero

/-- Endpoint `t = 1` `R`-transform certificate for `thm:quartet` . -/
theorem quartet_rTransform_lt_d_one :
    let β : ℝ := (qParamBeta : ℝ)
    let g1 : ℝ := (qG1Hi : ℝ)
    let d1 : ℝ := (qParamU : ℝ) + (qParamV : ℝ)
    ∃! x : ℝ, 2 * β < x ∧ semicircleCauchy β x = g1 ∧
      1 / g1 ≤ x ∧ x - 1 / g1 + (1 / 1000000 : ℝ) * ((1 / g1 - 2 * β) * (1 / g1 + d1 - 2 * β)) <
        d1 := by
  refine existsUnique_semicircleCauchy_eq
    (by simp [qParamBeta, qParamB])
    (by simp [qG1Hi])
    (by simp [qParamBeta, qParamB, qG1Hi]; norm_num)
    (by simp [qParamU, qParamV]; norm_num)
    (by norm_num)
    quartet_cauchy_cert_one

end RTransformInverse

section ConvexityEndpointCheck

/-- For `a > 0`, `r > 0`, `y > 1`, the function `t ↦ y / (3 a r (y² - t))` is increasing on
`[0, 1]`. -/
lemma quartet_gStar_monoOn {a r y : ℝ} (ha : 0 < a) (hr : 0 < r) (hy : 1 < y) :
    MonotoneOn (fun t : ℝ => y / (3 * a * r * (y ^ 2 - t))) (Set.Icc 0 1) := by
  intro t₁ ht₁ t₂ ht₂ hle
  have hy2_1 : 0 < y ^ 2 - t₁ := by nlinarith [ht₁.2]
  have hy2_2 : 0 < y ^ 2 - t₂ := by nlinarith [ht₂.2]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

/-- For `a > 0`, `r > 0`, `y > 1`, the function `t ↦ y / (3 a r (y² - t))` is convex on
`[0, 1]`. -/
lemma quartet_gStar_convexOn {a r y : ℝ} (ha : 0 < a) (hr : 0 < r) (hy : 1 < y) :
    ConvexOn ℝ (Set.Icc 0 1) (fun t : ℝ => y / (3 * a * r * (y ^ 2 - t))) := by
  refine ⟨convex_Icc 0 1, fun t₁ ht₁ t₂ ht₂ p q hp hq hpq => ?_⟩
  have h1 : 0 < y ^ 2 - t₁ := by nlinarith [ht₁.2]
  have h2 : 0 < y ^ 2 - t₂ := by nlinarith [ht₂.2]
  have hmid : y ^ 2 - (p * t₁ + q * t₂) = p * (y ^ 2 - t₁) + q * (y ^ 2 - t₂) := by
    calc y ^ 2 - (p * t₁ + q * t₂)
        = (p + q) * y ^ 2 - (p * t₁ + q * t₂) := by rw [hpq, one_mul]
      _ = p * (y ^ 2 - t₁) + q * (y ^ 2 - t₂) := by ring
  have hpos : 0 < p * (y ^ 2 - t₁) + q * (y ^ 2 - t₂) := by
    have hm : 0 < min (y ^ 2 - t₁) (y ^ 2 - t₂) := lt_min h1 h2
    have hml := min_le_left (y ^ 2 - t₁) (y ^ 2 - t₂)
    have hmr := min_le_right (y ^ 2 - t₁) (y ^ 2 - t₂)
    nlinarith
  have hrecip : (p * (y ^ 2 - t₁) + q * (y ^ 2 - t₂))⁻¹ ≤
      p * (y ^ 2 - t₁)⁻¹ + q * (y ^ 2 - t₂)⁻¹ := by
    have hprod : 0 < (y ^ 2 - t₁) * (y ^ 2 - t₂) * (p * (y ^ 2 - t₁) + q * (y ^ 2 - t₂)) := by
      positivity
    rw [← sub_nonneg]
    have hident : p * (y ^ 2 - t₁)⁻¹ + q * (y ^ 2 - t₂)⁻¹ -
          (p * (y ^ 2 - t₁) + q * (y ^ 2 - t₂))⁻¹ =
        p * q * ((y ^ 2 - t₁) - (y ^ 2 - t₂)) ^ 2 /
          ((y ^ 2 - t₁) * (y ^ 2 - t₂) * (p * (y ^ 2 - t₁) + q * (y ^ 2 - t₂))) := by
      have h1ne : y ^ 2 - t₁ ≠ 0 := h1.ne'
      have h2ne : y ^ 2 - t₂ ≠ 0 := h2.ne'
      have hpne : p * (y ^ 2 - t₁) + q * (y ^ 2 - t₂) ≠ 0 := hpos.ne'
      field_simp [h1ne, h2ne, hpne]
      have hq_eq : q = 1 - p := by linarith
      rw [hq_eq]; ring
    rw [hident]
    positivity
  have hscale : 0 < y / (3 * a * r) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hrecip hscale.le
  simp only [smul_eq_mul]
  rw [hmid]
  have hL : y / (3 * a * r * (p * (y ^ 2 - t₁) + q * (y ^ 2 - t₂))) =
      y / (3 * a * r) * (p * (y ^ 2 - t₁) + q * (y ^ 2 - t₂))⁻¹ := by
    field_simp [(by positivity : 3 * a * r ≠ 0), hpos.ne']
  have hR : p * (y / (3 * a * r * (y ^ 2 - t₁))) + q * (y / (3 * a * r * (y ^ 2 - t₂))) =
      y / (3 * a * r) * (p * (y ^ 2 - t₁)⁻¹ + q * (y ^ 2 - t₂)⁻¹) := by
    field_simp [(by positivity : 3 * a * r ≠ 0), h1.ne', h2.ne']
  rw [hL, hR]
  exact hmul

/-- Endpoint convexity reduction for `thm:quartet` :
if `R` is increasing and convex on `[0, g₁]` (`g₁ ≥ g_*(1)`) and satisfies
`R(g_*(0)) + δ ≤ u - v` and `R(g_*(1)) + δ ≤ u + v`, then for every `s ∈ [-1, 1]`,
`R(g_*(s)) + δ ≤ u + v * (2 * s² - 1)`. -/
theorem quartet_rTransform_lt_d_all {a r y u v g₁ δ : ℝ} {R : ℝ → ℝ}
    (ha : 0 < a) (hr : 0 < r) (hy : 1 < y)
    (hg1 : y / (3 * a * r * (y ^ 2 - 1)) ≤ g₁)
    (hR_mono : MonotoneOn R (Set.Icc 0 g₁))
    (hR_conv : ConvexOn ℝ (Set.Icc 0 g₁) R)
    (h0 : R (y / (3 * a * r * (y ^ 2 - 0))) + δ ≤ u - v)
    (h1 : R (y / (3 * a * r * (y ^ 2 - 1))) + δ ≤ u + v)
    {s : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 1) :
    R (y / (3 * a * r * (y ^ 2 - s ^ 2))) + δ ≤ u + v * (2 * s ^ 2 - 1) := by
  set t : ℝ := s ^ 2
  have ht0 : 0 ≤ t := sq_nonneg s
  have ht1 : t ≤ 1 := by dsimp only [t]; nlinarith
  let g : ℝ → ℝ := fun z => y / (3 * a * r * (y ^ 2 - z))
  have hg_conv := quartet_gStar_convexOn ha hr hy
  have hg_mono := quartet_gStar_monoOn ha hr hy
  have hg0_nn : 0 ≤ g 0 := by
    have : 0 < y ^ 2 - 0 := by nlinarith
    dsimp only [g]; positivity
  have hg1_nn : 0 ≤ g 1 := by
    have : 0 < y ^ 2 - 1 := by nlinarith
    dsimp only [g]; positivity
  have hgt_nn : 0 ≤ g t := by
    have : 0 < y ^ 2 - t := by nlinarith
    dsimp only [g]; positivity
  have hgt_le : g t ≤ (1 - t) * g 0 + t * g 1 := by
    have hc := hg_conv.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (sub_nonneg.mpr ht1) ht0
      (by ring)
    simpa [smul_eq_mul, g] using hc
  have hconv_in : (1 - t) * g 0 + t * g 1 ≤ g₁ := by
    have h01 : g 0 ≤ g 1 := hg_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    nlinarith [ht0, ht1]
  have hgt_in : g t ≤ g₁ := le_trans hgt_le hconv_in
  have hR1 : R (g t) ≤ R ((1 - t) * g 0 + t * g 1) :=
    hR_mono ⟨hgt_nn, hgt_in⟩ ⟨by nlinarith [hg0_nn, hg1_nn, ht0, ht1], hconv_in⟩ hgt_le
  have hR2 : R ((1 - t) * g 0 + t * g 1) ≤ (1 - t) * R (g 0) + t * R (g 1) := by
    have h0_le : g 0 ≤ g₁ := le_trans (hg_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      zero_le_one) hg1
    have hc := hR_conv.2 ⟨hg0_nn, h0_le⟩ ⟨hg1_nn, hg1⟩ (sub_nonneg.mpr ht1) ht0 (by ring)
    simpa [smul_eq_mul] using hc
  have hcomb : (1 - t) * (R (g 0) + δ) + t * (R (g 1) + δ) ≤
      (1 - t) * (u - v) + t * (u + v) :=
    add_le_add (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr ht1))
      (mul_le_mul_of_nonneg_left h1 ht0)
  have hlin : (1 - t) * (u - v) + t * (u + v) = u + v * (2 * t - 1) := by ring
  have hδ : (1 - t) * (R (g 0) + δ) + t * (R (g 1) + δ) =
      (1 - t) * R (g 0) + t * R (g 1) + δ := by ring
  dsimp only [t, g] at hR1 hR2 hcomb hlin hδ ⊢
  linarith

/-- Concrete endpoint assembly for `thm:quartet` : for any increasing,
convex `R` on `[0, qG1Hi]` whose values at `qG0Hi` and `qG1Hi` satisfy the `R`-transform defining
equations `G_{β h}(R(g) + 1/g) = g` with `2 β < R(g) + 1/g`, there exists an explicit uniform
positive slack `δ > 0` such that `R(g_*(s)) + δ ≤ u + v (2 s² - 1)` for all `s ∈ [-1, 1]`. -/
theorem quartet_rTransform_lt_d_concrete {R : ℝ → ℝ}
    (hR_mono : MonotoneOn R (Set.Icc 0 (qG1Hi : ℝ)))
    (hR_conv : ConvexOn ℝ (Set.Icc 0 (qG1Hi : ℝ)) R)
    (hR0_gt : 2 * (qParamBeta : ℝ) < R (qG0Hi : ℝ) + 1 / (qG0Hi : ℝ))
    (hR0_eq : semicircleCauchy (qParamBeta : ℝ) (R (qG0Hi : ℝ) + 1 / (qG0Hi : ℝ)) = (qG0Hi : ℝ))
    (hR1_gt : 2 * (qParamBeta : ℝ) < R (qG1Hi : ℝ) + 1 / (qG1Hi : ℝ))
    (hR1_eq : semicircleCauchy (qParamBeta : ℝ) (R (qG1Hi : ℝ) + 1 / (qG1Hi : ℝ)) = (qG1Hi : ℝ)) :
    let r : ℝ := Real.sqrt (1 / 4 + (qParamW : ℝ) / (qParamA : ℝ))
    let y : ℝ := (4 * r + Real.sqrt (4 * r ^ 2 - 3)) / 3
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, -1 ≤ s → s ≤ 1 →
      R (y / (3 * (qParamA : ℝ) * r * (y ^ 2 - s ^ 2))) + δ ≤
        (qParamU : ℝ) + (qParamV : ℝ) * (2 * s ^ 2 - 1) := by
  intro r y
  have hβ_pos : (0 : ℝ) < (qParamBeta : ℝ) := by simp [qParamBeta, qParamB]
  obtain ⟨x0, ⟨hx0_gt, hx0_eq, _, hx0_gap⟩, _⟩ := quartet_rTransform_lt_d_zero
  obtain ⟨x1, ⟨hx1_gt, hx1_eq, _, hx1_gap⟩, _⟩ := quartet_rTransform_lt_d_one
  have hx0_id : R (qG0Hi : ℝ) + 1 / (qG0Hi : ℝ) = x0 :=
    (semicircleCauchy_strictAnti hβ_pos).injOn (Set.mem_Ioi.mpr hR0_gt)
      (Set.mem_Ioi.mpr hx0_gt) (hR0_eq.trans hx0_eq.symm)
  have hx1_id : R (qG1Hi : ℝ) + 1 / (qG1Hi : ℝ) = x1 :=
    (semicircleCauchy_strictAnti hβ_pos).injOn (Set.mem_Ioi.mpr hR1_gt)
      (Set.mem_Ioi.mpr hx1_gt) (hR1_eq.trans hx1_eq.symm)
  let δ0 : ℝ := (1 / 1000000 : ℝ) *
    ((1 / (qG0Hi : ℝ) - 2 * (qParamBeta : ℝ)) *
      (1 / (qG0Hi : ℝ) + ((qParamU : ℝ) - (qParamV : ℝ)) - 2 * (qParamBeta : ℝ)))
  let δ1 : ℝ := (1 / 1000000 : ℝ) *
    ((1 / (qG1Hi : ℝ) - 2 * (qParamBeta : ℝ)) *
      (1 / (qG1Hi : ℝ) + ((qParamU : ℝ) + (qParamV : ℝ)) - 2 * (qParamBeta : ℝ)))
  have hδ0_pos : 0 < δ0 := by
    dsimp only [δ0, qG0Hi, qParamBeta, qParamB, qParamU, qParamV]; norm_num
  have hδ1_pos : 0 < δ1 := by
    dsimp only [δ1, qG1Hi, qParamBeta, qParamB, qParamU, qParamV]; norm_num
  refine ⟨min δ0 δ1, lt_min hδ0_pos hδ1_pos, fun s hs1 hs2 => ?_⟩
  have ha_pos : (0 : ℝ) < (qParamA : ℝ) := by simp [qParamA, qParamB, qParamV]; norm_num
  have hr_pos : 0 < r := lt_of_lt_of_le (by simp [qRLo]) quartet_r_ge
  have hy_gt : 1 < y := lt_of_lt_of_le (by simp [qYLo, qRLo, qS4Lo]; norm_num) quartet_y_ge
  have hg0_le : y / (3 * (qParamA : ℝ) * r * (y ^ 2 - 0)) ≤ (qG0Hi : ℝ) := quartet_gStar_le_zero
  have hg1_le : y / (3 * (qParamA : ℝ) * r * (y ^ 2 - 1)) ≤ (qG1Hi : ℝ) := quartet_gStar_le_one
  have hg0_hi_le : (qG0Hi : ℝ) ≤ (qG1Hi : ℝ) := by simp [qG0Hi, qG1Hi]; norm_num
  have hg0_nn : 0 ≤ y / (3 * (qParamA : ℝ) * r * (y ^ 2 - 0)) := by
    have : 0 < y ^ 2 - 0 := by nlinarith
    positivity
  have hg1_nn : 0 ≤ y / (3 * (qParamA : ℝ) * r * (y ^ 2 - 1)) := by
    have : 0 < y ^ 2 - 1 := by nlinarith
    positivity
  have hR0_le : R (y / (3 * (qParamA : ℝ) * r * (y ^ 2 - 0))) ≤ R (qG0Hi : ℝ) :=
    hR_mono ⟨hg0_nn, hg0_le.trans hg0_hi_le⟩ ⟨by simp [qG0Hi]; norm_num, hg0_hi_le⟩ hg0_le
  have hR1_le : R (y / (3 * (qParamA : ℝ) * r * (y ^ 2 - 1))) ≤ R (qG1Hi : ℝ) :=
    hR_mono ⟨hg1_nn, hg1_le⟩ ⟨by simp [qG1Hi]; norm_num, le_rfl⟩ hg1_le
  have h0 : R (y / (3 * (qParamA : ℝ) * r * (y ^ 2 - 0))) + min δ0 δ1 ≤
      (qParamU : ℝ) - (qParamV : ℝ) := by
    have hmin : min δ0 δ1 ≤ δ0 := min_le_left _ _
    have hR0_lt : R (qG0Hi : ℝ) + δ0 < (qParamU : ℝ) - (qParamV : ℝ) := by
      dsimp only [δ0]; linarith
    linarith
  have h1 : R (y / (3 * (qParamA : ℝ) * r * (y ^ 2 - 1))) + min δ0 δ1 ≤
      (qParamU : ℝ) + (qParamV : ℝ) := by
    have hmin : min δ0 δ1 ≤ δ1 := min_le_right _ _
    have hR1_lt : R (qG1Hi : ℝ) + δ1 < (qParamU : ℝ) + (qParamV : ℝ) := by
      dsimp only [δ1]; linarith
    linarith
  exact quartet_rTransform_lt_d_all ha_pos hr_pos hy_gt hg1_le hR_mono hR_conv h0 h1 hs1 hs2

end ConvexityEndpointCheck

section OrderConvexFixedPoint

/-- Order-convex fixed-point uniqueness step from Lemma 9.1 (`lem:edge`):
on a finite index set `α`, if `F : (α → ℝ) → (α → ℝ)` is monotone and order-convex on `[g, g_*]`,
`g = F g`, `g i + ε ≤ g_* i` with `0 < ε`, and `F g_* i ≤ g_* i - ε` for all `i`, then `g` is the
only fixed point of `F` in `[g, g_*]`. -/
theorem orderConvex_fixedPoint_unique {α : Type*} [Finite α] [Nonempty α]
    {F : (α → ℝ) → (α → ℝ)} {g gStar g' : α → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hmono : ∀ u v : α → ℝ, (∀ i, g i ≤ u i ∧ u i ≤ gStar i) →
      (∀ i, g i ≤ v i ∧ v i ≤ gStar i) → (∀ i, u i ≤ v i) → ∀ i, F u i ≤ F v i)
    (hconv : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      ∀ i, F (fun j => (1 - θ) * g j + θ * gStar j) i ≤ (1 - θ) * F g i + θ * F gStar i)
    (hfg : F g = g)
    (hsuper : ∀ i, F gStar i ≤ gStar i - ε)
    (hsep : ∀ i, g i + ε ≤ gStar i)
    (hg' : F g' = g')
    (hg'_bounds : ∀ i, g i ≤ g' i ∧ g' i ≤ gStar i) :
    g' = g := by
  let _ := Fintype.ofFinite α
  let h : α → ℝ := fun i => gStar i - g i
  have hh_pos : ∀ i, 0 < h i := fun i => by dsimp only [h]; linarith [hsep i]
  let ratio : α → ℝ := fun i => (g' i - g i) / h i
  obtain ⟨i₀, _, hmax⟩ := Finset.univ.exists_max_image ratio Finset.univ_nonempty
  set θ : ℝ := ratio i₀
  have hθ_nn : 0 ≤ θ :=
    div_nonneg (sub_nonneg.mpr (hg'_bounds i₀).1) (hh_pos i₀).le
  have hθ_le1 : θ ≤ 1 := by
    rw [show θ = (g' i₀ - g i₀) / h i₀ from rfl, div_le_one (hh_pos i₀)]
    dsimp only [h]; linarith [(hg'_bounds i₀).2]
  have hle_comb : ∀ i, g' i ≤ (1 - θ) * g i + θ * gStar i := fun i => by
    have hri : ratio i ≤ θ := hmax i (Finset.mem_univ i)
    have hmul : g' i - g i ≤ θ * h i := (div_le_iff₀ (hh_pos i)).mp hri
    dsimp only [h] at hmul; linarith
  have hcomb_bounds : ∀ i, g i ≤ (1 - θ) * g i + θ * gStar i ∧
      (1 - θ) * g i + θ * gStar i ≤ gStar i := fun i => by
    have hgi : g i ≤ gStar i := by linarith [hsep i]
    constructor <;> nlinarith
  have hstep : g' i₀ ≤ g i₀ + θ * (h i₀ - ε) := by
    have h1 : g' i₀ = F g' i₀ := (congrFun hg' i₀).symm
    have h2 : F g' i₀ ≤ F (fun j => (1 - θ) * g j + θ * gStar j) i₀ :=
      hmono g' _ hg'_bounds hcomb_bounds hle_comb i₀
    have h3 : F (fun j => (1 - θ) * g j + θ * gStar j) i₀ ≤
        (1 - θ) * F g i₀ + θ * F gStar i₀ := hconv θ hθ_nn hθ_le1 i₀
    have h4 : F g i₀ = g i₀ := congrFun hfg i₀
    have h5 : F gStar i₀ ≤ gStar i₀ - ε := hsuper i₀
    dsimp only [h]
    nlinarith
  have hθ_eq : θ * h i₀ = g' i₀ - g i₀ := div_mul_cancel₀ _ (hh_pos i₀).ne'
  have hθ0 : θ = 0 := by nlinarith
  funext i
  have hri : ratio i ≤ 0 := hθ0 ▸ hmax i (Finset.mem_univ i)
  have hle0 : g' i - g i ≤ 0 := by
    have := (div_le_iff₀ (hh_pos i)).mp hri
    linarith
  linarith [(hg'_bounds i).1]

end OrderConvexFixedPoint

end Paley.Quartet

end
