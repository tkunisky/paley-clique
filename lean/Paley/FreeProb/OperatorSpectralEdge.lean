/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Tree.PhysicalResolventComparison
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Tactic

/-!
# Cauchy transforms, real analytic continuation and the GNS representation

Positive Taylor coefficients in the direction of decreasing spectral parameter detect
any mass above a proposed spectral edge. The argument only needs an upper bound on the law.

* `cauchy_spectral_edge` uses the identity theorem and a change of center across the
 essential supremum. The analytic branch need only agree with the transform near infinity.
* `schwinger_dyson_analytic` applies the analytic inverse theorem to the parameter and
 the residual together. Compactness and uniqueness identify the local branches.
* `BoundedPositiveState.gnsRep` acts by left multiplication on the completed quotient.
 The vector moment criterion holds for arbitrary mass. For normalized states the scalar
 criterion holds with a separating vacuum, and in particular for traces.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.FreeProb

open MeasureTheory Filter Set
open scoped Topology ENNReal RealInnerProductSpace

/-- The real Cauchy transform, used off the essential support. -/
def cauchyTransform (μ : Measure ℝ) (z : ℝ) : ℝ := ∫ x, (z - x)⁻¹ ∂μ

/-- Coefficients for expansion to the left of the center. -/
def cauchyCoeff (μ : Measure ℝ) (a : ℝ) (k : ℕ) : ℝ :=
  ∫ x, (a - x)⁻¹ ^ (k + 1) ∂μ

/-- Taylor series in the usual, rightward increment. -/
def cauchySeries (μ : Measure ℝ) (a : ℝ) : FormalMultilinearSeries ℝ ℝ ℝ :=
  .ofScalars ℝ (fun k => (-1 : ℝ) ^ k * cauchyCoeff μ a k)

section Cauchy

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {M a w t : ℝ}

private lemma kernel_bound (ha : M < a) {x : ℝ} (hx : x ≤ M) (k : ℕ) :
    ‖(a - x)⁻¹ ^ (k + 1)‖ ≤ (a - M)⁻¹ ^ (k + 1) := by
  have hp := sub_pos.mpr (hx.trans_lt ha)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (by positivity)
    (inv_anti₀ (sub_pos.mpr ha) (sub_le_sub_left hx a)) _

private lemma kernel_integrable (hm : ∀ᵐ x ∂μ, x ≤ M) (ha : M < a) (k : ℕ) :
    Integrable (fun x => (a - x)⁻¹ ^ (k + 1)) μ :=
  (integrable_const ((a - M)⁻¹ ^ (k + 1))).mono' (by fun_prop)
    (hm.mono fun _ hx => kernel_bound ha hx k)

omit [IsProbabilityMeasure μ] in
theorem cauchyCoeff_nonneg (hm : ∀ᵐ x ∂μ, x ≤ M) (ha : M < a) (k : ℕ) :
    0 ≤ cauchyCoeff μ a k := by
  apply integral_nonneg_of_ae
  filter_upwards [hm] with x hx
  have := sub_pos.mpr (hx.trans_lt ha)
  positivity

theorem cauchyTransform_hasSum (hm : ∀ᵐ x ∂μ, x ≤ M) (ha : M < a)
    (hw : |w| < a - M) :
    HasSum (fun k => (-1 : ℝ) ^ k * cauchyCoeff μ a k * w ^ k)
      (cauchyTransform μ (a + w)) := by
  let F (k : ℕ) (x : ℝ) := (-1 : ℝ) ^ k * (a - x)⁻¹ ^ (k + 1) * w ^ k
  have hd := sub_pos.mpr ha
  have hq : |w| * (a - M)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hd]
    exact hw
  have hs : HasSum (fun k => ∫ x, F k x ∂μ) (cauchyTransform μ (a + w)) := by
    refine hasSum_integral_of_dominated_convergence
      (fun k _ => (|w| * (a - M)⁻¹) ^ k * (a - M)⁻¹)
      (fun k => by unfold F; fun_prop) ?_ ?_ (integrable_const _) ?_
    · intro k
      filter_upwards [hm] with x hx
      simp only [F, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      rw [← norm_pow, Real.norm_eq_abs w, mul_pow, mul_assoc, ← pow_succ, mul_comm (|w| ^ k)]
      exact mul_le_mul_of_nonneg_right (kernel_bound ha hx k) (by positivity)
    · exact Eventually.of_forall fun _ =>
        (summable_geometric_of_lt_one (by positivity) hq).mul_right _
    filter_upwards [hm] with x hx
    have hp := sub_pos.mpr (hx.trans_lt ha)
    have hr : |-w / (a - x)| < 1 := by
      rw [abs_div, abs_neg, abs_of_pos hp, div_lt_one hp]
      exact hw.trans_le (sub_le_sub_left hx _)
    have hh := (hasSum_geometric_of_abs_lt_one hr).mul_right (a - x)⁻¹
    rw [← mul_inv, sub_mul, div_mul_cancel₀ _ hp.ne', one_mul,
      show a - x - -w = a + w - x by ring] at hh
    refine hh.congr_fun fun k => ?_
    simp only [F, div_eq_mul_inv, neg_eq_neg_one_mul w, mul_pow, pow_succ]
    ring
  simpa only [F, integral_mul_const, integral_const_mul, cauchyCoeff] using hs

theorem cauchyTransform_taylor (hm : ∀ᵐ x ∂μ, x ≤ M) (ha : M < a)
    (hw : |w| < a - M) :
    cauchyTransform μ (a + w) =
      ∑' k : ℕ, (-1 : ℝ) ^ k * (∫ x, (a - x)⁻¹ ^ (k + 1) ∂μ) * w ^ k :=
  (cauchyTransform_hasSum hm ha hw).tsum_eq.symm

theorem cauchyTransform_series (hm : ∀ᵐ x ∂μ, x ≤ M) (ha : M < a) :
    HasFPowerSeriesOnBall (cauchyTransform μ) (cauchySeries μ a) a
      (ENNReal.ofReal (a - M)) := by
  have hd := sub_pos.mpr ha
  refine ⟨?_, ENNReal.ofReal_pos.mpr hd, ?_⟩
  · rw [ENNReal.ofReal]
    apply FormalMultilinearSeries.le_radius_of_bound _ (a - M)⁻¹
    intro k
    simp only [cauchySeries, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
      norm_neg, norm_one, one_pow, one_mul, Real.coe_toNNReal _ hd.le]
    have hb : ‖cauchyCoeff μ a k‖ ≤ (a - M)⁻¹ ^ (k + 1) := by
      refine norm_integral_le_of_norm_le_const (C := (a - M)⁻¹ ^ (k + 1)) ?_ |>.trans_eq ?_
      · exact hm.mono fun _ hx => kernel_bound ha hx k
      · simp
    apply (mul_le_mul_of_nonneg_right hb (pow_nonneg hd.le k)).trans_eq
    rw [pow_succ', mul_assoc, ← mul_pow, inv_mul_cancel₀ hd.ne', one_pow, mul_one]
  · intro y hy
    rw [mem_eball_zero_iff, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_ofReal_iff hd] at hy
    simpa only [cauchySeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using
      cauchyTransform_hasSum hm ha hy

theorem cauchyTransform_hasFPowerSeriesAt (hm : ∀ᵐ x ∂μ, x ≤ M) (ha : M < a) :
    HasFPowerSeriesAt (cauchyTransform μ) (cauchySeries μ a) a :=
  (cauchyTransform_series hm ha).hasFPowerSeriesAt

theorem cauchyTransform_analyticAt (hm : ∀ᵐ x ∂μ, x ≤ M) (ha : M < a) :
    AnalyticAt ℝ (cauchyTransform μ) a :=
  (cauchyTransform_series hm ha).analyticAt

/-- Alternating signs of all the derivatives, including order zero. -/
theorem cauchyTransform_alternating (hm : ∀ᵐ x ∂μ, x ≤ M) (ha : M < a) (k : ℕ) :
    0 ≤ (-1 : ℝ) ^ k * iteratedDeriv k (cauchyTransform μ) a := by
  have hp := cauchyTransform_series hm ha
  have he := hp.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hp.hasFPowerSeriesAt
  have hk := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ => p k (fun _ => 1)) he
  simp only [cauchySeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    one_pow, mul_one] at hk
  rw [(div_eq_iff (by positivity : (k.factorial : ℝ) ≠ 0)).mp hk, ← mul_assoc, ← mul_assoc,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  exact mul_nonneg (cauchyCoeff_nonneg hm ha _) (by positivity)

/-- Any mass on a closed upper tail gives a lower bound at every order. -/
theorem cauchyCoeff_ge (hm : ∀ᵐ x ∂μ, x ≤ M) (ha : M < a) (ht : t < a) (k : ℕ) :
    μ.real (Ici t) * (a - t)⁻¹ ^ (k + 1) ≤ cauchyCoeff μ a k := by
  have hi := kernel_integrable hm ha k
  rw [← smul_eq_mul, ← setIntegral_const]
  refine le_trans ?_ (setIntegral_le_integral (s := Ici t) hi ?_)
  · apply integral_mono_ae (integrable_const _) hi.restrict
    filter_upwards [ae_restrict_of_ae hm, ae_restrict_mem measurableSet_Ici] with x hx htx
    exact pow_le_pow_left₀ (inv_nonneg.mpr (sub_nonneg.mpr ht.le))
      (inv_anti₀ (sub_pos.mpr (hx.trans_lt ha)) (sub_le_sub_left htx a)) _
  · filter_upwards [hm] with x hx
    have := sub_pos.mpr (hx.trans_lt ha)
    exact pow_nonneg (inv_nonneg.mpr this.le) _

/-- The terms stay uniformly away from zero even at the boundary. -/
theorem cauchyCoeff_not_summable (hm : ∀ᵐ x ∂μ, x ≤ M) (ha : M < a) (ht : t < a)
    (hc : 0 < μ (Ici t)) {r : ℝ} (hr : a - t ≤ r) :
    ¬ Summable (fun k => cauchyCoeff μ a k * r ^ k) := by
  intro h
  have hd := sub_pos.mpr ht
  have hp : 0 < μ.real (Ici t) := ENNReal.toReal_pos hc.ne' (measure_ne_top _ _)
  have lb (k : ℕ) : μ.real (Ici t) * (a - t)⁻¹ ≤ cauchyCoeff μ a k * r ^ k := by
    calc
      _ = μ.real (Ici t) * (a - t)⁻¹ ^ (k + 1) * (a - t) ^ k := by
        rw [pow_succ', ← mul_assoc, mul_assoc _ (_ ^ k), ← mul_pow,
          inv_mul_cancel₀ hd.ne', one_pow, mul_one]
      _ ≤ _ := mul_le_mul (cauchyCoeff_ge hm ha ht k) (pow_le_pow_left₀ hd.le hr k)
        (pow_nonneg hd.le k) (cauchyCoeff_nonneg hm ha k)
  exact (not_lt_of_ge (ge_of_tendsto h.tendsto_atTop_zero (Eventually.of_forall lb)))
    (mul_pos hp (inv_pos.mpr hd))

/-- A positive open tail supplies a single closed tail for all centers and orders. -/
theorem exists_cauchyCoeff_obstruction {z₀ : ℝ} (hm : ∀ᵐ x ∂μ, x ≤ M)
    (hz : 0 < μ (Ioi z₀)) :
    ∃ δ > 0, 0 < μ (Ici (z₀ + δ)) ∧ ∀ a > M,
      (∀ k : ℕ, μ.real (Ici (z₀ + δ)) * (a - (z₀ + δ))⁻¹ ^ (k + 1) ≤
        cauchyCoeff μ a k) ∧
      ∀ r ≥ a - (z₀ + δ), ¬ Summable (fun k => cauchyCoeff μ a k * r ^ k) := by
  have hs : ∀ᵐ x ∂μ, x ∈ μ.support := Measure.support_mem_ae
  obtain ⟨x, hx, hxm, hxs⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hz.ne'
    (ae_restrict_of_ae (hm.and hs))
  obtain ⟨t, ht, htx⟩ := exists_between (show z₀ < x from hx)
  refine ⟨t - z₀, sub_pos.mpr ht, ?_⟩
  rw [show z₀ + (t - z₀) = t by ring]
  have hp := (Measure.mem_support_iff_forall x).mp hxs (Ici t) (Ici_mem_nhds htx)
  exact ⟨hp, fun _ ha => ⟨cauchyCoeff_ge hm ha (htx.trans (hxm.trans_lt ha)),
    fun _ hr => cauchyCoeff_not_summable hm ha (htx.trans (hxm.trans_lt ha)) hp hr⟩⟩

private lemma edge_obstruction {G : ℝ → ℝ} {e : ℝ}
    (hm : ∀ᵐ x ∂μ, x ≤ e) (hg : AnalyticAt ℝ G e)
    (heq : EqOn G (cauchyTransform μ) (Ioi e))
    (ht : ∀ t < e, 0 < μ (Ici t)) : False := by
  obtain ⟨p, R, hp⟩ := hg
  obtain ⟨r, _, hr, hrR⟩ := ENNReal.lt_iff_exists_real_btwn.mp hp.r_pos
  have h := ENNReal.ofReal_pos.mp hr
  -- Recenter at e + u and sum at e - u, strictly inside the translated ball.
  let u := r / 4
  have hu : 0 < u := by dsimp [u]; positivity
  have hb : ‖u‖ₑ + ‖-(2 * u)‖ₑ < R := by
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_neg, abs_of_pos hu,
      abs_of_pos (by positivity : 0 < 2 * u), ← ENNReal.ofReal_add hu.le (by positivity)]
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by dsimp [u]; linarith)) hrR
  have hp' := hp.changeOrigin (y := u) (lt_of_le_of_lt le_self_add hb)
  have ha : e < e + u := lt_add_of_pos_right _ hu
  have he : G =ᶠ[𝓝 (e + u)] cauchyTransform μ :=
    (lt_mem_nhds ha).mono fun _ hx => heq hx
  have he' := hp'.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
    (cauchyTransform_series hm ha).hasFPowerSeriesAt he
  rw [he'] at hp'
  have hs := hp'.hasSum (y := -(2 * u)) (mem_eball_zero_iff.mpr (by
    by_contra! hle
    exact hb.not_ge (by rw [add_comm]; exact tsub_le_iff_right.mp hle)))
  apply cauchyCoeff_not_summable hm ha (t := e - u) (by linarith)
    (ht _ (by linarith)) (r := 2 * u) (by linarith)
  refine hs.summable.congr fun k => ?_
  rw [cauchySeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    mul_comm _ (cauchyCoeff _ _ _), mul_assoc, ← mul_pow, neg_one_mul, neg_neg]

/-- Real analytic continuation from infinity rules out mass above the endpoint.
Only analyticity on the open ray is needed. -/
theorem support_le_of_analyticOn_cauchy_Ioi {G : ℝ → ℝ} {z₀ : ℝ}
    (hm : ∀ᵐ x ∂μ, x ≤ M) (hg : AnalyticOnNhd ℝ G (Ioi z₀))
    (heq : ∀ᶠ z in atTop, G z = cauchyTransform μ z) :
    ∀ᵐ x ∂μ, x ≤ z₀ := by
  -- Truncation below gives a real essential supremum even for a law unbounded below.
  let f (x : ℝ) := max z₀ x
  let e := essSup f μ
  have hb : IsBoundedUnder (· ≤ ·) (ae μ) f :=
    ⟨max z₀ M, hm.mono fun _ hx => max_le_max_left _ hx⟩
  have hu : ∀ᵐ x ∂μ, x ≤ e :=
    (ae_le_essSup hb).mono fun x hx => (le_max_right z₀ x).trans hx
  by_cases h : e ≤ z₀
  · exact hu.mono fun _ hx => hx.trans h
  have hz := lt_of_not_ge h
  obtain ⟨b, hb'⟩ := eventually_atTop.1 heq
  obtain ⟨a, ha⟩ := exists_gt (max b e)
  have he : EqOn G (cauchyTransform μ) (Ioi e) :=
    (hg.mono (Ioi_subset_Ioi hz.le)).eqOn_of_preconnected_of_eventuallyEq
      (fun _ hx => cauchyTransform_analyticAt hu hx) isPreconnected_Ioi
      (show a ∈ Ioi e from (le_max_right _ _).trans_lt ha)
      ((lt_mem_nhds ((le_max_left _ _).trans_lt ha)).mono fun x hx => hb' x hx.le)
  apply False.elim (edge_obstruction hu (hg e hz) he ?_)
  intro t ht
  by_contra! hc
  have ht' : ∀ᵐ x ∂μ, x ≤ t := by
    filter_upwards [ae_iff.mpr (show μ {x | ¬ x < t} = 0 by
      simpa only [not_lt, Ici] using nonpos_iff_eq_zero.mp hc)] with x hx using hx.le
  exact (max_lt hz ht).not_ge (essSup_le_of_ae_le (f := f) _
    (ht'.mono fun _ hx => max_le_max_left z₀ hx)
    (isCoboundedUnder_le_of_le _ fun _ => le_max_left _ _))

end Cauchy

/-- The closed-ray version for a compactly supported law. -/
theorem support_le_of_analyticOn_cauchy {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {M z₀ : ℝ} {G : ℝ → ℝ} (hm : ∀ᵐ x ∂μ, x ∈ Icc (-M) M)
    (hg : AnalyticOnNhd ℝ G (Ici z₀)) (heq : ∀ᶠ z in atTop, G z = cauchyTransform μ z) :
    ∀ᵐ x ∂μ, x ≤ z₀ :=
  support_le_of_analyticOn_cauchy_Ioi (hm.mono fun _ hx => hx.2)
    (hg.mono Ioi_subset_Ici_self) heq

/-- The topological support and the mass of the open upper tail. -/
theorem cauchy_spectral_edge {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {M z₀ : ℝ} {G : ℝ → ℝ} (hm : ∀ᵐ x ∂μ, x ≤ M)
    (hg : AnalyticOnNhd ℝ G (Ioi z₀)) (heq : ∀ᶠ z in atTop, G z = cauchyTransform μ z) :
    μ.support ⊆ Iic z₀ ∧ μ (Ioi z₀) = 0 := by
  have h := support_le_of_analyticOn_cauchy_Ioi hm hg heq
  exact ⟨Measure.support_subset_of_isClosed isClosed_Iic h,
    by simpa only [not_le, Ioi] using ae_iff.mp h⟩

/-! ## Analytic continuation of the matrix fixed point -/

section MatrixContinuation

open Paley.Tree
open scoped MatrixOrder Matrix.Norms.Elementwise

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

private lemma compact_interval (S : Mat) : IsCompact (Icc 0 S) := by
  have hcl : IsClosed (Icc (0 : Mat) S) := isClosed_Icc
  refine (Metric.isCompact_iff_isClosed_bounded.mpr ⟨hcl,
    isBounded_iff_forall_norm_le.mpr ⟨‖S‖, ?_⟩⟩)
  intro M hM
  apply (Matrix.norm_le_iff (norm_nonneg S)).mpr
  intro i j
  have hd (i : Fin 2) : M i i ≤ ‖S‖ := by
    have h := (Matrix.le_iff.mp hM.2).diag_nonneg (i := i)
    rw [Matrix.sub_apply, sub_nonneg] at h
    exact h.trans ((le_abs_self _).trans ((Matrix.norm_le_iff (norm_nonneg S)).mp le_rfl i i))
  have hp := Matrix.nonneg_iff_posSemidef.mp hM.1
  have he : M j i = M i j := hp.isHermitian.apply i j
  have hu := hp.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  have hl := hp.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  simp [add_dotProduct, dotProduct_add, Matrix.mulVec_add, sub_dotProduct,
    dotProduct_sub, Matrix.mulVec_sub, he] at hu hl
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith only [hu, hl, hd i, hd j]

private lemma local_analytic_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → E} {x : E} (hf : AnalyticAt ℝ f x)
    (hi : Function.Injective (fderiv ℝ f x)) :
    ∃ g : E → E, AnalyticAt ℝ g (f x) ∧ ∀ᶠ y in 𝓝 x, g (f y) = y := by
  let L := (fderiv ℝ f x).toLinearMap
  have hb : Function.Bijective L := ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  let i := (LinearEquiv.ofBijective L hb).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt f i.toContinuousLinearMap x := hf.hasStrictFDerivAt
  let R := hd.toOpenPartialHomeomorph f
  have hx : x ∈ R.source := hd.mem_toOpenPartialHomeomorph_source
  obtain ⟨p, hp⟩ := hf
  have he : p 1 = (continuousMultilinearCurryFin1 ℝ E E).symm i := by
    apply (continuousMultilinearCurryFin1 ℝ E E).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hp.hasFDerivAt.unique hd.hasFDerivAt
  exact ⟨R.symm, (R.hasFPowerSeriesAt_symm hx hp he).analyticAt,
    (eventually_mem_set.mpr (R.open_source.mem_nhds hx)).mono fun _ hy => R.left_inv hy⟩

section Dyson

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {d : DysonData H} {z₀ c ε z : ℝ} {S M : Mat}

private lemma analytic_phi (hu : IsUnit (d.prec z M)) :
    AnalyticAt ℝ (fun p : ℝ × Mat => d.Phi p.1 p.2) (z, M) := by
  have hp : AnalyticAt ℝ (fun p : ℝ × Mat => d.prec p.1 p.2) (z, M) :=
    ((analyticAt_fst.smul analyticAt_const).sub analyticAt_const).sub
      ((sigmaOp d.D₁).analyticAt _ |>.comp analyticAt_snd)
  have hi : AnalyticAt ℝ Ring.inverse (d.prec z M) := analyticAt_inverse hu.unit
  have hres := hi.comp (f := fun p : ℝ × Mat => d.prec p.1 p.2) hp
  exact ((matrixTrace d.τ d.D₁).analyticAt _).comp hres

private def residual (d : DysonData H) (p : ℝ × Mat) : ℝ × Mat :=
  (p.1, p.2 - d.Phi p.1 p.2)

private lemma residual_injective (hu : IsUnit (d.prec z M))
    (hi : IsUnit (1 - (d.derivPhi z M).toLinearMap : Module.End ℝ Mat)) :
    Function.Injective (fderiv ℝ (residual d) (z, M)) := by
  have hd := (analytic_phi hu).differentiableAt.hasFDerivAt
  have hf := (hasFDerivAt_fst (𝕜 := ℝ) (p := (z, M))).prodMk
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := (z, M))).sub hd)
  have he : fderiv ℝ (residual d) (z, M) = _ := hf.fderiv
  -- On vertical increments the second component has derivative I - DΦ.
  have hv := (hd.comp M (hasFDerivAt_prodMk_right z M)).unique
    (DysonData.hasFDerivAt_Phi hu)
  rw [he]
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨u, X⟩ hx
  have hz : u = 0 := congrArg Prod.fst hx
  subst u
  have ht := congrArg Prod.snd hx
  have h : X - d.derivPhi z M X = 0 := by
    rw [← hv]
    exact ht
  have hk := LinearMap.ker_eq_bot'.mp ((LinearMap.isUnit_iff_ker_eq_bot _).mp hi) X h
  exact Prod.ext rfl hk

variable (s : d.StrictSupersolution z₀ S c ε)
include s

private lemma continuous_solution {m : ℝ → Mat}
    (hm : ∀ z ∈ Ici z₀, m z ∈ Icc 0 S ∧ d.Phi z (m z) = m z) :
    ContinuousOn m (Ici z₀) := by
  intro z hz
  apply (compact_interval S).tendsto_nhds_of_unique_mapClusterPt
    (eventually_mem_nhdsWithin.mono fun w hw => (hm w hw).1)
  intro X hx hcl
  refine (s.unique_fixed_point hz).unique ⟨hx, ?_⟩ (hm z hz)
  by_contra hne
  have hc := (analytic_phi ((s.coercive hz hx.2).isUnit s.hc)).continuousAt
  have hn := (hc.ne_iff_eventually_ne continuousAt_snd).mp hne
  obtain ⟨U, hu, V, hv, huv⟩ := mem_nhds_prod_iff.mp hn
  obtain ⟨w, hw, hwU, hwz⟩ := ((mapClusterPt_iff_frequently.mp hcl V hv).and_eventually
    ((eventually_mem_set.mpr (nhdsWithin_le_nhds hu)).and eventually_mem_nhdsWithin)).exists
  exact huv (show (w, m w) ∈ U ×ˢ V from ⟨hwU, hw⟩) (hm w hwz).2

private lemma analytic_solution_germ {m : ℝ → Mat}
    (hm : ∀ z ∈ Ici z₀, m z ∈ Icc 0 S ∧ d.Phi z (m z) = m z) (hz : z ∈ Ici z₀) :
    ∃ g : ℝ → Mat, AnalyticAt ℝ g z ∧ g =ᶠ[𝓝[Ici z₀] z] m := by
  have hu := (s.coercive hz (hm z hz).1.2).isUnit s.hc
  have hf : AnalyticAt ℝ (residual d) (z, m z) :=
    analyticAt_fst.prod (analyticAt_snd.sub (analytic_phi hu))
  obtain ⟨g, hg, hgi⟩ := local_analytic_inverse hf (residual_injective hu
    (s.isUnit_one_sub_deriv hz (hm z hz).1 (hm z hz).2))
  have he (w : ℝ) (hw : w ∈ Ici z₀) : residual d (w, m w) = (w, 0) := by
    simp [residual, (hm w hw).2]
  rw [he z hz] at hg
  refine ⟨fun w => (g (w, 0)).2, ?_, ?_⟩
  · exact analyticAt_snd.comp (hg.comp (f := fun w => (w, 0))
      (analyticAt_id.prod analyticAt_const))
  have ht : Tendsto (fun w => (w, m w)) (𝓝[Ici z₀] z) (𝓝 (z, m z)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id) |>.prodMk_nhds
      (continuous_solution s hm z hz)
  filter_upwards [ht.eventually hgi, eventually_mem_nhdsWithin] with w hw hwz
  rw [he w hwz] at hw
  exact congrArg Prod.snd hw

/-- The unique interval solution extends analytically through the left endpoint. -/
theorem schwinger_dyson_analytic :
    ∃ m : ℝ → Mat, AnalyticOnNhd ℝ m (Ici z₀) ∧
      ∀ z ∈ Ici z₀, m z ∈ Icc 0 S ∧ d.Phi z (m z) = m z := by
  classical
  have hex (z : ℝ) (hz : z ∈ Ici z₀) := (s.unique_fixed_point hz).exists
  choose! m hm using hex
  obtain ⟨g, hg, he⟩ := analytic_solution_germ s hm (show z₀ ∈ Ici z₀ from le_rfl)
  -- The values below the endpoint must come from the same analytic germ.
  let f (z : ℝ) := if z₀ ≤ z then m z else g z
  have hf (z : ℝ) (hz : z ∈ Ici z₀) : f z = m z := ite_eq_left hz
  refine ⟨f, ?_, fun z hz => by rw [hf z hz]; exact hm z hz⟩
  intro z hz
  rcases eq_or_lt_of_le hz with rfl | h
  · apply hg.congr
    filter_upwards [eventually_nhdsWithin_iff.mp he] with w hw
    by_cases h : z₀ ≤ w
    · exact (hw h).trans (hf w h).symm
    · exact (ite_eq_right h).symm
  obtain ⟨g', hg', he'⟩ := analytic_solution_germ s hm hz
  apply hg'.congr
  filter_upwards [eventually_nhdsWithin_iff.mp he', lt_mem_nhds h] with w hw hw'
  exact (hw hw'.le).trans (hf w hw'.le).symm

/-- Identification at infinity suffices. The branch supplied there need only solve
the equation inside the order interval, with no regularity hypothesis. -/
theorem schwinger_dyson_support_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {B : ℝ} (hb : ∀ᵐ x ∂μ, x ≤ B)
    (hinf : ∀ᶠ z in atTop, ∃ X ∈ Icc 0 S, d.Phi z X = X ∧
      X 0 0 = cauchyTransform μ z) : ∀ᵐ x ∂μ, x ≤ z₀ := by
  obtain ⟨m, ha, hm⟩ := schwinger_dyson_analytic s
  let L := (Matrix.entryLinearMap ℝ ℝ (0 : Fin 2) (0 : Fin 2)).toContinuousLinearMap
  apply support_le_of_analyticOn_cauchy_Ioi (G := L ∘ m) hb
  · exact fun z hz => (L.analyticAt _).comp (ha z (le_of_lt hz))
  filter_upwards [hinf, eventually_ge_atTop z₀] with z h hz
  obtain ⟨X, hX, hf, he⟩ := h
  rw [Function.comp_apply, (s.unique_fixed_point hz).unique (hm z hz) ⟨hX, hf⟩]
  exact he

end Dyson

end MatrixContinuation

/-! ## The real GNS quotient and its completion -/

/-- Positivity, reality and boundedness of left multiplication. The functional may
have arbitrary mass. Normalization will only be needed for scalar moments. -/
structure BoundedPositiveState (A : Type*) [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] extends A →ₗ[ℝ] ℝ where
  pos (a : A) : 0 ≤ toLinearMap (star a * a)
  symm (a : A) : toLinearMap (star a) = toLinearMap a
  bounded (a : A) : ∃ C : ℝ, 0 ≤ C ∧ ∀ b : A,
    toLinearMap (star (a * b) * (a * b)) ≤ C * toLinearMap (star b * b)

namespace BoundedPositiveState

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
  (τ : BoundedPositiveState A)

instance : CoeFun (BoundedPositiveState A) (fun _ => A → ℝ) :=
  ⟨fun τ => τ.toLinearMap⟩

theorem pairing_symm (a b : A) : τ (star b * a) = τ (star a * b) := by
  simpa only [star_mul, star_star] using τ.symm (star a * b)

/-- The real bilinear form before passing to the quotient. -/
def pairing : A →ₗ[ℝ] A →ₗ[ℝ] ℝ where
  toFun a := τ.toLinearMap.comp (LinearMap.mul ℝ A (star a))
  map_add' a b := by
    ext x
    simp
  map_smul' r a := by
    ext x
    simp

theorem cauchy_schwarz (a b : A) :
    |τ (star a * b)| ^ 2 ≤ τ (star a * a) * τ (star b * b) := by
  let P : PreInnerProductSpace.Core ℝ A :=
    { inner := fun a b => τ.pairing a b
      conj_inner_symm := fun x y => τ.pairing_symm x y
      re_inner_nonneg := τ.pos
      add_left := fun x y z => by rw [map_add]; rfl
      smul_left := fun x y r => by rw [map_smul]; rfl }
  have h := InnerProductSpace.Core.inner_mul_inner_self_le (c := P) a b
  change |τ (star a * b)| * |τ (star b * a)| ≤ _ at h
  rw [τ.pairing_symm a b, ← sq] at h
  exact h

/-- The null submodule. It is also stable under all left multiplications. -/
def nullSpace : Submodule ℝ A := τ.pairing.ker

theorem mem_nullSpace (a : A) : a ∈ τ.nullSpace ↔ τ (star a * a) = 0 := by
  constructor
  · intro ha
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp ha : τ.pairing a = 0) a
  intro ha
  apply LinearMap.mem_ker.mpr
  ext b
  change τ (star a * b) = 0
  have h := τ.cauchy_schwarz a b
  rw [ha, zero_mul, sq_abs] at h
  exact sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))

theorem mul_mem_nullSpace (a : A) {b : A} (hb : b ∈ τ.nullSpace) :
    a * b ∈ τ.nullSpace := by
  obtain ⟨C, _, hC⟩ := τ.bounded a
  exact (τ.mem_nullSpace _).mpr (le_antisymm
    ((hC b).trans_eq (by rw [(τ.mem_nullSpace b).mp hb, mul_zero])) (τ.pos _))

/-- The left ideal of vectors of zero length. -/
def nullIdeal : Ideal A where
  __ := τ.nullSpace.toAddSubmonoid
  smul_mem' a _ hb := τ.mul_mem_nullSpace a hb

/-- The algebraic quotient by the radical of the state pairing. -/
abbrev GNSPre := A ⧸ τ.nullSpace

/-- The bilinear form descends in both arguments. -/
def quotientPairing : τ.GNSPre →ₗ[ℝ] τ.GNSPre →ₗ[ℝ] ℝ :=
  τ.pairing.liftQ₂ _ _ le_rfl (by
    intro a ha
    apply LinearMap.mem_ker.mpr
    ext b
    exact (τ.pairing_symm a b).trans
      (DFunLike.congr_fun (LinearMap.mem_ker.mp ha : τ.pairing a = 0) b))

/-- Positive definiteness holds after quotienting. -/
abbrev quotientCore : InnerProductSpace.Core ℝ τ.GNSPre where
  inner x y := τ.quotientPairing x y
  conj_inner_symm := by
    rintro x y
    induction x using Submodule.Quotient.induction_on with
    | _ a =>
      induction y using Submodule.Quotient.induction_on with
      | _ b => exact τ.pairing_symm a b
  re_inner_nonneg := by
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ a => exact τ.pos a
  add_left x y z := by rw [map_add]; rfl
  smul_left x y r := by rw [map_smul]; rfl
  definite := by
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ a => exact fun h => Submodule.Quotient.mk_eq_zero _ |>.mpr ((τ.mem_nullSpace a).mpr h)

instance : NormedAddCommGroup τ.GNSPre :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := τ.quotientCore)

instance : InnerProductSpace ℝ τ.GNSPre := InnerProductSpace.ofCore τ.quotientCore.toCore

/-- The Hilbert completion of the positive definite quotient. -/
abbrev GNSHilbert := UniformSpace.Completion τ.GNSPre

open UniformSpace Completion

/-- The canonical map into the algebraic quotient. -/
def toPre : A →ₗ[ℝ] τ.GNSPre := τ.nullSpace.mkQ

theorem toPre_surjective : Function.Surjective τ.toPre := τ.nullSpace.mkQ_surjective

theorem inner_toPre (a b : A) : ⟪τ.toPre a, τ.toPre b⟫ = τ (star a * b) := rfl

theorem norm_toPre_sq (a : A) : ‖τ.toPre a‖ ^ 2 = τ (star a * a) := by
  rw [← real_inner_self_eq_norm_sq]
  exact τ.inner_toPre a a

/-- The dense map from the original algebra into the completion. -/
def vector : A →ₗ[ℝ] τ.GNSHilbert :=
  (toComplL : τ.GNSPre →L[ℝ] τ.GNSHilbert).toLinearMap.comp τ.toPre

theorem dense_vector : DenseRange τ.vector :=
  denseRange_coe.comp τ.toPre_surjective.denseRange (continuous_coe _)

theorem inner_vector (a b : A) : ⟪τ.vector a, τ.vector b⟫ = τ (star a * b) :=
  (inner_coe (𝕜 := ℝ) (τ.toPre a) (τ.toPre b)).trans (τ.inner_toPre a b)

theorem norm_vector_sq (a : A) : ‖τ.vector a‖ ^ 2 = τ (star a * a) := by
  rw [← real_inner_self_eq_norm_sq, inner_vector]

/-- Left multiplication descends to a bounded map on the quotient. -/
def leftPre (a : A) : τ.GNSPre →L[ℝ] τ.GNSPre :=
  let f := τ.nullSpace.mapQ τ.nullSpace (LinearMap.mul ℝ A a)
    (fun _ hb => τ.mul_mem_nullSpace a hb)
  f.mkContinuous (Real.sqrt (τ.bounded a).choose) (by
    intro x
    obtain ⟨b, rfl⟩ := τ.toPre_surjective x
    change ‖τ.toPre (a * b)‖ ≤ _
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
      Real.sq_sqrt (τ.bounded a).choose_spec.1, norm_toPre_sq, norm_toPre_sq]
    exact (τ.bounded a).choose_spec.2 b)

/-- Left multiplication extended to the completion. -/
def left (a : A) : τ.GNSHilbert →L[ℝ] τ.GNSHilbert := (τ.leftPre a).completion

@[simp]
theorem left_vector (a b : A) : τ.left a (τ.vector b) = τ.vector (a * b) :=
  (τ.leftPre a).completion_apply_coe (τ.toPre b)

theorem ext_vector {T U : τ.GNSHilbert →L[ℝ] τ.GNSHilbert}
    (h : ∀ b, T (τ.vector b) = U (τ.vector b)) : T = U := by
  apply ContinuousLinearMap.ext
  exact fun x => τ.dense_vector.induction_on x
    (isClosed_eq T.continuous U.continuous) h

theorem left_star (a : A) : τ.left (star a) = ContinuousLinearMap.adjoint (τ.left a) := by
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  induction x using τ.dense_vector.induction_on with
  | hp => apply isClosed_eq <;> fun_prop
  | ih b =>
    induction y using τ.dense_vector.induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih c => simp only [left_vector, inner_vector, star_mul, star_star, mul_assoc]

/-- The unital real star representation. -/
def gnsRep : A →⋆ₐ[ℝ] (τ.GNSHilbert →L[ℝ] τ.GNSHilbert) where
  toFun := τ.left
  map_one' := τ.ext_vector fun b => by simp
  map_zero' := τ.ext_vector fun b => by simp
  map_add' a b := τ.ext_vector fun x => by simp [add_mul]
  map_mul' a b := τ.ext_vector fun x => by
    simp only [mul_apply_eq_comp, left_vector, mul_assoc]
  commutes' r := τ.ext_vector fun b => by
    rw [left_vector, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul]
    rfl
  map_star' := τ.left_star

theorem gnsRep_mul (a b : A) : τ.gnsRep (a * b) = τ.gnsRep a ∘L τ.gnsRep b :=
  map_mul τ.gnsRep a b

theorem gnsRep_star (a : A) : τ.gnsRep (star a) = ContinuousLinearMap.adjoint (τ.gnsRep a) :=
  τ.left_star a

@[simp]
theorem gnsRep_vector (a b : A) : τ.gnsRep a (τ.vector b) = τ.vector (a * b) :=
  τ.left_vector a b

/-- The class of the algebra unit. -/
def gnsVacuum : τ.GNSHilbert := τ.vector 1

theorem norm_gnsVacuum_sq : ‖τ.gnsVacuum‖ ^ 2 = τ 1 := by
  rw [gnsVacuum, norm_vector_sq, star_one, one_mul]

@[simp]
theorem gnsRep_vacuum (a : A) : τ.gnsRep a τ.gnsVacuum = τ.vector a := by
  rw [gnsVacuum, gnsRep_vector, mul_one]

theorem cyclic : DenseRange (fun a => τ.gnsRep a τ.gnsVacuum) := by
  simp only [gnsRep_vacuum]
  exact τ.dense_vector

theorem gns_state (a : A) : ⟪τ.gnsVacuum, τ.gnsRep a τ.gnsVacuum⟫ = τ a := by
  rw [gnsRep_vacuum, gnsVacuum, inner_vector, star_one, one_mul]

theorem gns_moment (a : A) (n : ℕ) :
    ⟪τ.gnsVacuum, (τ.gnsRep a ^ n) τ.gnsVacuum⟫ = τ (a ^ n) := by
  rw [← map_pow, gns_state]

end BoundedPositiveState

/-! ## From vector moments to the operator norm -/

section Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {T : E →L[ℝ] E} {R : ℝ}

omit [CompleteSpace E] in
private lemma norm_pow_apply_le (h : ‖T‖ ≤ R) (x : E) (k : ℕ) :
    ‖(T ^ k) x‖ ≤ R ^ k * ‖x‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc]
    exact (T.le_opNorm _).trans (mul_le_mul h ih (norm_nonneg _) ((norm_nonneg T).trans h))

/-- Dyadic log convexity, without dividing by the length of a possibly null vector. -/
theorem norm_dyadic_le (hT : IsSelfAdjoint T) (x : E) (n : ℕ) :
    ‖T x‖ ^ (2 ^ n) * ‖x‖ ≤ ‖x‖ ^ (2 ^ n) * ‖(T ^ (2 ^ n)) x‖ := by
  induction n generalizing T with
  | zero => simp [mul_comm]
  | succ n ih =>
    have hs : ‖T x‖ ^ 2 ≤ ‖x‖ * ‖(T ^ 2) x‖ := by
      have he : ContinuousLinearMap.adjoint T = T := hT
      rw [← real_inner_self_eq_norm_sq, sq, mul_apply_eq_comp,
        show ⟪T x, T x⟫ = ⟪x, T (T x)⟫ from by
          simpa only [he] using (ContinuousLinearMap.adjoint_inner_right T x (T x)).symm]
      exact real_inner_le_norm _ _
    rw [pow_succ' (2 : ℕ), pow_mul, pow_mul, pow_mul,
      show (‖x‖ ^ 2) ^ (2 ^ n) = (‖x‖ ^ (2 ^ n)) * (‖x‖ ^ (2 ^ n)) by
        rw [← pow_mul, mul_comm, pow_mul, sq], mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sq_nonneg _) hs (2 ^ n)) (norm_nonneg _)) ?_
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih (hT.pow 2)) (by positivity)

/-- An arbitrary constant in a vector's moment estimates disappears under dyadic roots. -/
theorem norm_apply_le_of_power_bounds (hT : IsSelfAdjoint T) (hR : 0 ≤ R)
    (x : E) (C : ℝ) (hb : ∀ k : ℕ, ‖(T ^ k) x‖ ≤ C * R ^ k) :
    ‖T x‖ ≤ R * ‖x‖ := by
  by_contra! h
  have hp := (mul_nonneg hR (norm_nonneg x)).trans_lt h
  have hx : 0 < ‖x‖ := norm_pos_iff.mpr (by
    rintro rfl
    simp at hp)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (mul_nonneg hR (norm_nonneg x)) hp.le) ((div_lt_one hp).mpr h)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))
  have hlim := ht.mul_const C
  rw [zero_mul] at hlim
  refine hx.not_ge (ge_of_tendsto hlim (Eventually.of_forall fun n => ?_))
  change ‖x‖ ≤ (R * ‖x‖ / ‖T x‖) ^ (2 ^ n) * C
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm ‖x‖, mul_pow]
  refine (norm_dyadic_le hT x n).trans ?_
  exact (mul_le_mul_of_nonneg_left (hb _) (by positivity)).trans_eq (by ring)

end Operator

namespace BoundedPositiveState

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
  (τ : BoundedPositiveState A) {a : A} {R : ℝ}

theorem vector_even_moment (ha : star a = a) (b : A) (k : ℕ) :
    ‖(τ.gnsRep a ^ k) (τ.vector b)‖ ^ 2 = τ (star b * a ^ (2 * k) * b) := by
  rw [← map_pow, gnsRep_vector, norm_vector_sq, star_mul, star_pow, ha, two_mul, pow_add]
  simp only [mul_assoc]

theorem vacuum_even_moment (ha : star a = a) (k : ℕ) :
    ‖(τ.gnsRep a ^ k) τ.gnsVacuum‖ ^ 2 = τ (a ^ (2 * k)) := by
  rw [gnsVacuum, vector_even_moment _ ha, star_one, one_mul, mul_one]

/-- The all-vector criterion requires neither normalization nor faithfulness. -/
theorem norm_gnsRep_le_iff_vector_moments (ha : star a = a) (hR : 0 ≤ R) :
    ‖τ.gnsRep a‖ ≤ R ↔ ∀ (b : A) (k : ℕ),
      τ (star b * a ^ (2 * k) * b) ≤ R ^ (2 * k) * τ (star b * b) := by
  constructor
  · intro h b k
    rw [← τ.vector_even_moment ha, ← τ.norm_vector_sq, mul_comm 2 k, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_pow_apply_le h _ _) _
  intro h
  apply ContinuousLinearMap.opNorm_le_bound _ hR
  intro x
  induction x using τ.dense_vector.induction_on with
  | hp => apply isClosed_le <;> fun_prop
  | ih b =>
    have hb := h b 1
    rw [← τ.vector_even_moment ha, ← τ.norm_vector_sq, pow_one, mul_one, ← mul_pow] at hb
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hb

theorem norm_gnsRep_apply_le (ha : star a = a) (hR : 0 ≤ R)
    (hm : ∀ (b : A) (k : ℕ),
      τ (star b * a ^ (2 * k) * b) ≤ R ^ (2 * k) * τ (star b * b)) (x : τ.GNSHilbert) :
    ‖τ.gnsRep a x‖ ≤ R * ‖x‖ :=
  ((τ.gnsRep a).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right ((τ.norm_gnsRep_le_iff_vector_moments ha hR).mpr hm)
      (norm_nonneg _))

theorem even_moments_of_norm_le (ha : star a = a) (hn : τ 1 = 1) (h : ‖τ.gnsRep a‖ ≤ R)
    (k : ℕ) : τ (a ^ (2 * k)) ≤ R ^ (2 * k) := by
  have hR := (norm_nonneg (τ.gnsRep a)).trans h
  simpa only [star_one, one_mul, mul_one, hn] using
    (τ.norm_gnsRep_le_iff_vector_moments ha hR).mp h 1 k

theorem vacuum_power_le (ha : star a = a) (hR : 0 ≤ R)
    (hm : ∀ k : ℕ, τ (a ^ (2 * k)) ≤ R ^ (2 * k)) (k : ℕ) :
    ‖(τ.gnsRep a ^ k) τ.gnsVacuum‖ ≤ R ^ k := by
  rw [← sq_le_sq₀ (norm_nonneg _) (pow_nonneg hR _), vacuum_even_moment _ ha,
    ← pow_mul, mul_comm k]
  exact hm k

/-- A separating vacuum for the von Neumann algebra generated by the representation.
The two commutation conditions express membership in the bicommutant. -/
def SeparatingVacuum : Prop :=
  ∀ B : τ.GNSHilbert →L[ℝ] τ.GNSHilbert,
    (∀ C : τ.GNSHilbert →L[ℝ] τ.GNSHilbert,
      (∀ b, Commute C (τ.gnsRep b)) → Commute B C) →
    B τ.gnsVacuum = 0 → B = 0

/-- The commutant orbit is already a linear subspace. -/
def commutantOrbit : Submodule ℝ τ.GNSHilbert where
  carrier := {x | ∃ C : τ.GNSHilbert →L[ℝ] τ.GNSHilbert,
    (∀ b, Commute C (τ.gnsRep b)) ∧ C τ.gnsVacuum = x}
  zero_mem' := ⟨0, fun _ => Commute.zero_left _, rfl⟩
  add_mem' := by
    rintro _ _ ⟨C, hC, rfl⟩ ⟨D, hD, rfl⟩
    exact ⟨C + D, fun b => (hC b).add_left (hD b), rfl⟩
  smul_mem' := by
    rintro r _ ⟨C, hC, rfl⟩
    exact ⟨r • C, fun b => (hC b).smul_left r, rfl⟩

private lemma commutant_stable {C : τ.GNSHilbert →L[ℝ] τ.GNSHilbert}
    (hc : ∀ b, Commute C (τ.gnsRep b)) :
    MapsTo C (τ.commutantOrbit : Set τ.GNSHilbert) τ.commutantOrbit := by
  rintro _ ⟨D, hd, rfl⟩
  exact ⟨C * D, fun b => (hc b).mul_left (hd b), rfl⟩

private lemma adjoint_commutes {C : τ.GNSHilbert →L[ℝ] τ.GNSHilbert}
    (hc : ∀ b, Commute C (τ.gnsRep b)) (b : A) :
    Commute (ContinuousLinearMap.adjoint C) (τ.gnsRep b) := by
  have h := congrArg star (hc (star b)).eq.symm
  rw [star_mul, star_mul, ← map_star, star_star, ContinuousLinearMap.star_eq_adjoint] at h
  exact h

/-- The projection onto the closed commutant orbit belongs to the bicommutant. -/
private lemma projection_commutes {C : τ.GNSHilbert →L[ℝ] τ.GNSHilbert}
    (hc : ∀ b, Commute C (τ.gnsRep b)) :
    Commute τ.commutantOrbit.topologicalClosure.starProjection C := by
  let K := τ.commutantOrbit.topologicalClosure
  have h₁ : MapsTo C (K : Set τ.GNSHilbert) K :=
    (τ.commutant_stable hc).closure C.continuous
  have h₂ : MapsTo (ContinuousLinearMap.adjoint C) (K : Set τ.GNSHilbert) K :=
    (τ.commutant_stable (τ.adjoint_commutes hc)).closure (ContinuousLinearMap.adjoint C).continuous
  apply ContinuousLinearMap.ext
  intro x
  change K.starProjection (C x) = C (K.starProjection x)
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (h₁ (K.starProjection_apply_mem x))
  intro y hy
  rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_right]
  exact Submodule.starProjection_inner_eq_zero _ _ (h₂ hy)

/-- A separating vacuum is cyclic for the commutant. -/
theorem dense_commutantOrbit (hsep : τ.SeparatingVacuum) :
    Dense (τ.commutantOrbit : Set τ.GNSHilbert) := by
  let K := τ.commutantOrbit.topologicalClosure
  have hΩ : τ.gnsVacuum ∈ K :=
    τ.commutantOrbit.le_topologicalClosure ⟨1, fun _ => Commute.one_left _, rfl⟩
  have he : K.starProjection - 1 = 0 := by
    apply hsep
    · exact fun C hc => (τ.projection_commutes hc).sub_left (Commute.one_left _)
    · rw [sub_apply, Submodule.starProjection_eq_self_iff.mpr hΩ, one_apply_eq_self, sub_self]
  intro x
  change x ∈ K
  rw [← Submodule.starProjection_eq_self_iff, sub_eq_zero.mp he, one_apply_eq_self]

/-- Scalar moments detect the norm for a normalized state with separating vacuum. -/
theorem norm_gnsRep_le_iff_moments (ha : star a = a) (hR : 0 ≤ R) (hn : τ 1 = 1)
    (hsep : τ.SeparatingVacuum) :
    ‖τ.gnsRep a‖ ≤ R ↔ ∀ k : ℕ, τ (a ^ (2 * k)) ≤ R ^ (2 * k) := by
  refine ⟨τ.even_moments_of_norm_le ha hn, fun hm => ?_⟩
  have hs : IsSelfAdjoint (τ.gnsRep a) := by
    rw [IsSelfAdjoint, ← map_star, ha]
  apply ContinuousLinearMap.opNorm_le_bound _ hR
  have hc : IsClosed {x | ‖τ.gnsRep a x‖ ≤ R * ‖x‖} := isClosed_le (by fun_prop) (by fun_prop)
  intro x
  refine closure_minimal ?_ hc (τ.dense_commutantOrbit hsep x)
  rintro _ ⟨C, hC, rfl⟩
  apply norm_apply_le_of_power_bounds hs hR _ ‖C‖
  intro k
  rw [← mul_apply_eq_comp, ((hC a).pow_right k).eq.symm, mul_apply_eq_comp]
  exact (C.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (τ.vacuum_power_le ha hR hm k) (norm_nonneg _))

/-- For traces, cyclic permutation and Cauchy–Schwarz bound every vector moment.
No separate faithfulness hypothesis is needed. -/
theorem norm_gnsRep_le_iff_moments_of_trace (ha : star a = a) (hR : 0 ≤ R)
    (hn : τ 1 = 1) (htr : ∀ x y : A, τ (x * y) = τ (y * x)) :
    ‖τ.gnsRep a‖ ≤ R ↔ ∀ k : ℕ, τ (a ^ (2 * k)) ≤ R ^ (2 * k) := by
  refine ⟨τ.even_moments_of_norm_le ha hn, fun hm => ?_⟩
  have hs : IsSelfAdjoint (τ.gnsRep a) := by
    rw [IsSelfAdjoint, ← map_star, ha]
  apply ContinuousLinearMap.opNorm_le_bound _ hR
  intro x
  induction x using τ.dense_vector.induction_on with
  | hp => apply isClosed_le <;> fun_prop
  | ih b =>
    let y := τ.vector (b * star b)
    apply norm_apply_le_of_power_bounds hs hR _ (Real.sqrt ‖y‖)
    intro k
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
      Real.sq_sqrt (norm_nonneg _), ← pow_mul, mul_comm k, vector_even_moment _ ha,
      mul_assoc, htr, mul_assoc]
    have he : τ (a ^ (2 * k) * (b * star b)) =
        ⟪(τ.gnsRep a ^ (2 * k)) τ.gnsVacuum, y⟫ := by
      rw [← map_pow, gnsRep_vacuum, inner_vector, star_pow, ha]
    rw [he, mul_comm ‖y‖]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (τ.vacuum_power_le ha hR hm _) (norm_nonneg _))

end BoundedPositiveState

end Paley.FreeProb
