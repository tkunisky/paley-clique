/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.CubicFiberDilation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-!
# Bridge from cubic-fiber dilation stages to the degree-eight outer-root law

This module connects the concrete cubic-fiber Markov stages `CubicFiber.stage m` from
`Paley.FreeProb.CubicFiberDilation` to the unscaled two-branch outer-root law
`Paley.Tree.Realization.cubicLaw` and its rescaled counterpart `Paley.Tree.Degree8.dilationLaw`.

* `semicircleDom` pushes `Paley.Tree.Realization.semicircle` onto `Barycentric.Domain 2`.
* `outerRootLaw` packages `unscaledDilationMeasure`, proves `TwoCompLaw` and `TwoCompFull`,
 identifies its pushforward under division by `Degree8.scale` with `Degree8.dilationLaw`,
 and proves the exact mixture identity
 `∫ x, f x ∂outerRootLaw = ∫ t, (∫ y, f y.val ∂CubicFiber.J t) ∂semicircleDom`.
* `stageLaw m` integrates the cubic-fiber polynomials of `CubicFiber.stage m` against
 `semicircleDom`, establishes positive symmetric masses and `TwoCompLaw`, and proves weak
 convergence `stageLaw → outerRootLaw`.
* Instantiating the two-component quantile coupling gives `L^∞` convergence of quantiles,
 operator-norm convergence of noncommutative polynomials, and iterated limit states for both
 `outerRootLaw` and the rescaled law `Degree8.dilationLaw`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.FreeProb

open Paley.Tree Filter Topology MeasureTheory
open scoped ENNReal

/-! ## Semicircle measure on the closed spectral interval -/

/-- The standard semicircle probability law on `[-2, 2]` pushed onto `Barycentric.Domain 2`. -/
def semicircleDom : Measure (Barycentric.Domain 2) :=
  Realization.semicircle.map Realization.clip

instance : IsProbabilityMeasure semicircleDom := by
  unfold semicircleDom
  infer_instance

theorem semicircleDom_integral {g : Barycentric.Domain 2 → ℝ} (hg : Continuous g) :
    ∫ t, g t ∂semicircleDom =
      ∫ t in (-2 : ℝ)..2, Quartet.semicircleDensity t * g (Realization.clip t) := by
  rw [semicircleDom,
    integral_map Realization.clip_cont.measurable.aemeasurable hg.aestronglyMeasurable,
    Realization.semicircle_integral]
  simp only [smul_eq_mul]

theorem semicircleDom_integral_reflect {g : Barycentric.Domain 2 → ℝ} (hg : Continuous g) :
    ∫ t, g (Barycentric.reflect t) ∂semicircleDom = ∫ t, g t ∂semicircleDom := by
  have hcomp : Continuous fun t => g (Barycentric.reflect t) :=
    hg.comp (by unfold Barycentric.reflect; fun_prop)
  rw [semicircleDom_integral hcomp, semicircleDom_integral hg]
  have hneg := intervalIntegral.integral_comp_neg
    (f := fun t : ℝ => Quartet.semicircleDensity t * g (Realization.clip t))
    (a := (-2 : ℝ)) (b := 2)
  norm_num at hneg
  rw [← hneg]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (by norm_num : (-2 : ℝ) ≤ 2)] at ht
  have hnt : -t ∈ Set.Icc (-2 : ℝ) 2 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  dsimp only
  rw [Quartet.semicircleDensity_neg, Realization.clip_eq ht, Realization.clip_eq hnt]
  rfl

private lemma semicircleDom_integral_trig {g : Barycentric.Domain 2 → ℝ} (hg : Continuous g) :
    ∫ t, g t ∂semicircleDom =
      ∫ θ in (0 : ℝ)..Real.pi,
        (2 / Real.pi) * Real.sin θ ^ 2 * g (Realization.clip (2 * Real.cos θ)) := by
  rw [semicircleDom_integral hg]
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (a := 0) (b := Real.pi) (f := fun θ => 2 * Real.cos θ) (f' := fun θ => 2 * -Real.sin θ)
    (g := fun t => Quartet.semicircleDensity t * g (Realization.clip t))
    (by fun_prop) (fun θ _ => (Real.hasDerivAt_cos θ).const_mul 2) (fun θ hθ => by
      rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at hθ
      linarith [Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le])
  simp only [Real.cos_zero, Real.cos_pi, mul_one, mul_neg] at h
  rw [intervalIntegral.integral_symm, ← h, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro θ hθ
  rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
  have hs : Real.sqrt (4 - (2 * Real.cos θ) ^ 2) = 2 * Real.sin θ := by
    rw [show 4 - (2 * Real.cos θ) ^ 2 = (2 * Real.sin θ) ^ 2 by
      nlinarith [Real.sin_sq_add_cos_sq θ],
      Real.sqrt_sq (by linarith [Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2])]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  simp only [Function.comp_apply, Quartet.semicircleDensity, hs]
  field_simp

/-! ## Unscaled outer-root limiting law -/

/-- The unscaled two-branch outer-root measure on `[-2, -1] ∪ [1, 2]`. -/
def unscaledDilationMeasure : Measure ℝ :=
  Degree8.branchMeasure.map rootRight + Degree8.branchMeasure.map (-rootRight)

theorem unscaledDilationMeasure_eq_cubicLaw :
    unscaledDilationMeasure = Realization.cubicLaw :=
  add_comm _ _

instance : IsProbabilityMeasure unscaledDilationMeasure := by
  rw [unscaledDilationMeasure_eq_cubicLaw]
  infer_instance

/-- The unscaled outer-root limiting law as a `ProbabilityMeasure ℝ`. -/
def outerRootLaw : ProbabilityMeasure ℝ :=
  ⟨unscaledDilationMeasure, inferInstance⟩

theorem outerRootLaw_coe : (outerRootLaw : Measure ℝ) = unscaledDilationMeasure := rfl

theorem outerRootLaw_eq_cubicLaw : (outerRootLaw : Measure ℝ) = Realization.cubicLaw :=
  unscaledDilationMeasure_eq_cubicLaw

theorem outerRootLaw_eq_add :
    (outerRootLaw : Measure ℝ) =
      Degree8.branchMeasure.map rootRight + Degree8.branchMeasure.map (-rootRight) := rfl

private lemma branchMeasure_ae_mem :
    ∀ᵐ x ∂Degree8.branchMeasure, x ∈ Set.Icc (0 : ℝ) 1 := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hx => ⟨hx.1.le, hx.2⟩

private lemma branchMeasure_univ : Degree8.branchMeasure Set.univ = 1 / 2 := by
  have hc := Realization.rootRight_continuous
  have h1 : Realization.cubicLaw Set.univ = 1 := measure_univ
  rw [Realization.cubicLaw, add_apply,
    Measure.map_apply hc.neg.measurable .univ, Measure.map_apply hc.measurable .univ,
    Set.preimage_univ, Set.preimage_univ, ← two_mul] at h1
  have h2 : (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = 1 :=
    ENNReal.mul_div_cancel (by norm_num) (by finiteness)
  exact (ENNReal.mul_right_inj (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by finiteness)).mp
    (h1.trans h2.symm)

theorem branchMeasure_integral (f : ℝ → ℝ) :
    (∫ x, f x ∂Degree8.branchMeasure) =
      6 * Real.sqrt 3 / Real.pi * ∫ x in (0 : ℝ)..1, rootWeight x * f x := by
  have hm : Measurable rootWeight := by
    unfold rootWeight rootProb rootRight rootLeft
    fun_prop
  rw [Degree8.branchMeasure, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), intervalIntegral.integral_of_le zero_le_one,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hw : 0 ≤ rootWeight x :=
    div_nonneg (rootProb_mem ⟨hx.1.le, hx.2⟩).1 (by positivity)
  rw [smul_eq_mul, ENNReal.toReal_ofReal (by positivity), mul_assoc]

private lemma branchMeasure_integrable_of_continuous {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable g Degree8.branchMeasure := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) hg.continuousOn
  exact (integrable_const C).mono' hg.aestronglyMeasurable
    (branchMeasure_ae_mem.mono fun _ hx => hC _ hx)

theorem outerRootLaw_map_div_scale :
    (outerRootLaw : Measure ℝ).map (fun x => x / Degree8.scale) = Degree8.dilationLaw := by
  have hc := Realization.rootRight_continuous
  have hd : Measurable fun x : ℝ => x / Degree8.scale := (continuous_id.div_const _).measurable
  rw [outerRootLaw_eq_add, Measure.map_add _ _ hd,
    Measure.map_map hd hc.measurable, Measure.map_map hd hc.neg.measurable]
  have h1 : (fun x => x / Degree8.scale) ∘ rootRight = Degree8.rightCoord := rfl
  have h2 : (fun x => x / Degree8.scale) ∘ (-rootRight) = -Degree8.rightCoord := by
    funext x
    simp only [Function.comp_apply, Pi.neg_apply, Degree8.rightCoord, neg_div]
  rw [h1, h2]
  rfl

theorem outerRootLaw_twoCompLaw : TwoCompLaw outerRootLaw where
  support := by
    rw [outerRootLaw_eq_cubicLaw]
    filter_upwards [Realization.cubic_support] with x hx
    rcases le_total 0 x with h0 | h0
    · rw [abs_of_nonneg h0] at hx
      exact Or.inr ⟨hx.2, hx.1.2⟩
    · rw [abs_of_nonpos h0] at hx
      exact Or.inl ⟨hx.1.1, by linarith⟩
  left := by
    have hc := Realization.rootRight_continuous
    rw [outerRootLaw_eq_add, add_apply,
      Measure.map_apply hc.measurable measurableSet_Icc,
      Measure.map_apply hc.neg.measurable measurableSet_Icc]
    have h0 : rootRight ⁻¹' Set.Icc (-2 : ℝ) (-1) =ᵐ[Degree8.branchMeasure] (∅ : Set ℝ) := by
      filter_upwards [branchMeasure_ae_mem] with x hx
      simp only [Set.mem_preimage, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
      intro h
      linarith [(rootRight_mem hx).1, h.2]
    have h1 : (-rootRight) ⁻¹' Set.Icc (-2 : ℝ) (-1) =ᵐ[Degree8.branchMeasure] Set.univ := by
      filter_upwards [branchMeasure_ae_mem] with x hx
      simp only [Set.mem_preimage, Pi.neg_apply, Set.mem_Icc, Set.mem_univ, iff_true]
      exact ⟨neg_le_neg (rootRight_mem hx).2, neg_le_neg (rootRight_mem hx).1⟩
    rw [measure_congr h0, measure_empty, zero_add, measure_congr h1, branchMeasure_univ]
  right := by
    have hc := Realization.rootRight_continuous
    rw [outerRootLaw_eq_add, add_apply,
      Measure.map_apply hc.measurable measurableSet_Icc,
      Measure.map_apply hc.neg.measurable measurableSet_Icc]
    have h1 : rootRight ⁻¹' Set.Icc (1 : ℝ) 2 =ᵐ[Degree8.branchMeasure] Set.univ := by
      filter_upwards [branchMeasure_ae_mem] with x hx
      simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      exact rootRight_mem hx
    have h0 : (-rootRight) ⁻¹' Set.Icc (1 : ℝ) 2 =ᵐ[Degree8.branchMeasure] (∅ : Set ℝ) := by
      filter_upwards [branchMeasure_ae_mem] with x hx
      simp only [Set.mem_preimage, Pi.neg_apply, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
      intro h
      linarith [(rootRight_mem hx).1, h.1]
    rw [measure_congr h1, measure_congr h0, measure_empty, add_zero, branchMeasure_univ]

private lemma branchMeasure_map_rootRight_Ioo_ne_zero {c d : ℝ}
    (hc : 1 < c) (hcd : c < d) (hd : d < 2) :
    (Degree8.branchMeasure.map rootRight) (Set.Ioo c d) ≠ 0 := by
  let m : ℝ := (c + d) / 2
  have hm1 : 1 < m := by dsimp [m]; linarith
  have hm2 : m < 2 := by dsimp [m]; linarith
  have hmc : c < m := by dsimp [m]; linarith
  have hmd : m < d := by dsimp [m]; linarith
  let r : ℝ := 3 * (2 - m) / (2 + m)
  have hr_pos : 0 < r := div_pos (by linarith) (by linarith)
  have hr_lt : r < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let x₀ : ℝ := Real.sqrt r
  have hx₀_pos : 0 < x₀ := Real.sqrt_pos.mpr hr_pos
  have hx₀_lt : x₀ < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt hr_pos.le hr_lt
  have hroot : rootRight x₀ = m := by
    unfold rootRight
    have hsq : x₀ ^ 2 = r := Real.sq_sqrt hr_pos.le
    rw [hsq]
    dsimp [r]
    have h2m : (2 : ℝ) + m ≠ 0 := by linarith
    field_simp
    ring
  let U : Set ℝ := Set.Ioo (0 : ℝ) 1 ∩ rootRight ⁻¹' Set.Ioo c d
  have hU_open : IsOpen U :=
    isOpen_Ioo.inter (isOpen_Ioo.preimage Realization.rootRight_continuous)
  have hx₀U : x₀ ∈ U :=
    ⟨⟨hx₀_pos, hx₀_lt⟩, by simp only [Set.mem_preimage, hroot]; exact ⟨hmc, hmd⟩⟩
  have hvol : volume U ≠ 0 := hU_open.measure_ne_zero volume ⟨x₀, hx₀U⟩
  intro hzero
  rw [Measure.map_apply Realization.rootRight_continuous.measurable measurableSet_Ioo] at hzero
  have hU0 : Degree8.branchMeasure U = 0 := measure_mono_null Set.inter_subset_right hzero
  have hmeas_w : Measurable rootWeight := by
    unfold rootWeight rootProb rootRight rootLeft
    fun_prop
  have hmeas_d : Measurable fun x : ℝ =>
      ENNReal.ofReal (6 * Real.sqrt 3 / Real.pi * rootWeight x) :=
    (measurable_const.mul hmeas_w).ennreal_ofReal
  have hU_sub : U ⊆ Set.Ioc (0 : ℝ) 1 := fun _ hx => ⟨hx.1.1, hx.1.2.le⟩
  rw [Degree8.branchMeasure, withDensity_apply _ hU_open.measurableSet,
    Measure.restrict_restrict_of_subset hU_sub, lintegral_eq_zero_iff hmeas_d] at hU0
  have hfalse : ∀ᵐ x ∂volume.restrict U, False := by
    filter_upwards [hU0, ae_restrict_mem hU_open.measurableSet] with x hx0 hxU
    have hpos : 0 < 6 * Real.sqrt 3 / Real.pi * rootWeight x := by
      rw [rootWeight_eq ⟨hxU.1.1.le, hxU.1.2.le⟩]
      have hx1 : 0 < x := hxU.1.1
      have hx2 : 0 < 3 - x ^ 2 + 6 * x := by nlinarith [hxU.1.1, hxU.1.2]
      positivity
    exact (ENNReal.ofReal_pos.mpr hpos).ne' hx0
  have hvol0 : volume U = 0 := by
    rw [ae_iff] at hfalse
    simpa only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] using hfalse
  exact hvol hvol0

theorem outerRootLaw_twoCompFull : TwoCompFull outerRootLaw where
  left c d hc hcd hd := by
    have hne := branchMeasure_map_rootRight_Ioo_ne_zero (c := -d) (d := -c)
      (by linarith) (by linarith) (by linarith)
    have heq : (Degree8.branchMeasure.map (-rootRight)) (Set.Ioo c d) =
        (Degree8.branchMeasure.map rootRight) (Set.Ioo (-d) (-c)) := by
      rw [Measure.map_apply Realization.rootRight_continuous.neg.measurable measurableSet_Ioo,
        Measure.map_apply Realization.rootRight_continuous.measurable measurableSet_Ioo]
      congr 1
      ext x
      simp only [Set.mem_preimage, Pi.neg_apply, Set.mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rw [outerRootLaw_eq_add, add_apply, heq]
    intro h0
    exact hne (add_eq_zero.mp h0).2
  right c d hc hcd hd := by
    have hne := branchMeasure_map_rootRight_Ioo_ne_zero hc hcd hd
    rw [outerRootLaw_eq_add, add_apply]
    intro h0
    exact hne (add_eq_zero.mp h0).1

theorem outerRootLaw_integrable_of_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (outerRootLaw : Measure ℝ) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-2 : ℝ) 2) hf.continuousOn
  exact (integrable_const C).mono' hf.aestronglyMeasurable
    (outerRootLaw_twoCompLaw.bounds.mono fun _ hx => hC _ hx)

theorem integral_outerRootLaw_eq_branch {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂(outerRootLaw : Measure ℝ) =
      6 * Real.sqrt 3 / Real.pi *
        ∫ x in (0 : ℝ)..1, rootWeight x * (f (rootRight x) + f (-rootRight x)) := by
  have hi := outerRootLaw_integrable_of_continuous hf
  rw [outerRootLaw_eq_add, integrable_add_measure] at hi
  have hi₁ : Integrable (fun x => f (rootRight x)) Degree8.branchMeasure :=
    branchMeasure_integrable_of_continuous (hf.comp Realization.rootRight_continuous)
  have hi₂ : Integrable (fun x => f (-rootRight x)) Degree8.branchMeasure :=
    branchMeasure_integrable_of_continuous (hf.comp Realization.rootRight_continuous.neg)
  rw [outerRootLaw_eq_add, integral_add_measure hi.1 hi.2,
    integral_map Realization.rootRight_continuous.measurable.aemeasurable hf.aestronglyMeasurable,
    integral_map Realization.rootRight_continuous.neg.measurable.aemeasurable
      hf.aestronglyMeasurable]
  change (∫ x, f (rootRight x) ∂Degree8.branchMeasure) +
      (∫ x, f (-rootRight x) ∂Degree8.branchMeasure) = _
  rw [← integral_add hi₁ hi₂, branchMeasure_integral]

/-! ## Mixture identity between `outerRootLaw` and `CubicFiber.J` -/

private lemma continuous_fiberValue : Continuous fiberValue := by
  unfold fiberValue
  refine Continuous.subtype_mk ?_ _
  simp_rw [cubicW_eval]
  fun_prop

private lemma continuous_mass : Continuous CubicFiber.mass := by
  have hf := continuous_fiberValue
  have hl := CubicFiber.left_continuous
  have hr := CubicFiber.right_continuous
  unfold CubicFiber.mass
  exact Continuous.div (by fun_prop) (by fun_prop) fun t =>
    (sub_pos.mpr (CubicFiber.separated (fiberValue t))).ne'

private lemma continuous_integral_J {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous fun t : Barycentric.Domain 2 => ∫ y : TwoComp, f y.val ∂CubicFiber.J t := by
  let fTC : C(TwoComp, ℝ) := ⟨fun y => f y.val, hf.comp continuous_subtypeVal⟩
  have heq : (fun t : Barycentric.Domain 2 => ∫ y : TwoComp, f y.val ∂CubicFiber.J t) =
      fun t => fiberBary (CubicFiber.intercept fTC) (CubicFiber.slope fTC) t :=
    funext fun t => (CubicFiber.affine_integral fTC t).symm
  rw [heq]
  have hf' := continuous_fiberValue
  unfold fiberBary
  fun_prop

private lemma integral_J_of_one_le (f : ℝ → ℝ) {t : Barycentric.Domain 2} (ht : 1 ≤ t.val) :
    ∫ y : TwoComp, f y.val ∂CubicFiber.J t = f t.val := by
  have hr : (CubicFiber.rightRoot (fiberValue t)).val = t.val :=
    congrArg Subtype.val
      (CubicFiber.branchEquiv.symm_apply_apply
        (⟨t.val, ht, t.property.2⟩ : CubicFiber.RightInterval))
  have hm0 : CubicFiber.mass (Barycentric.reflect t) = 0 := by
    rw [CubicFiber.mass_reflect, hr, sub_self, zero_div]
  have hm1 : CubicFiber.mass t = 1 := by
    linarith [CubicFiber.mass_sum t, hm0]
  rw [CubicFiber.integral_J, hm0, hm1, zero_mul, zero_add, one_mul, hr]

private lemma integral_J_of_le_neg_one (f : ℝ → ℝ) {t : Barycentric.Domain 2} (ht : t.val ≤ -1) :
    ∫ y : TwoComp, f y.val ∂CubicFiber.J t = f t.val := by
  have hrt : 1 ≤ (Barycentric.reflect t).val := by
    change 1 ≤ -t.val
    linarith
  have hr : (CubicFiber.rightRoot (fiberValue (Barycentric.reflect t))).val = -t.val :=
    congrArg Subtype.val
      (CubicFiber.branchEquiv.symm_apply_apply
        (⟨-t.val, hrt, (Barycentric.reflect t).property.2⟩ : CubicFiber.RightInterval))
  have hl : (CubicFiber.leftRoot (fiberValue t)).val = t.val := by
    change -(CubicFiber.rightRoot (Barycentric.reflect (fiberValue t))).val = t.val
    rw [← CubicFiber.fiber_reflect, hr, neg_neg]
  have hm0 : CubicFiber.mass t = 0 := by
    rw [CubicFiber.mass, hl, sub_self, zero_div]
  have hm1 : CubicFiber.mass (Barycentric.reflect t) = 1 := by
    linarith [CubicFiber.mass_sum t, hm0]
  rw [CubicFiber.integral_J, hm0, hm1, one_mul, zero_mul, add_zero, hl]

private lemma two_cos_mem_dom (θ : ℝ) : 2 * Real.cos θ ∈ Barycentric.Domain 2 := by
  constructor <;> linarith [Real.neg_one_le_cos θ, Real.cos_le_one θ]

private lemma two_cos_mem_right {φ : ℝ} (hφ : φ ∈ Set.Icc (0 : ℝ) (Real.pi / 3)) :
    2 * Real.cos φ ∈ Set.Icc (1 : ℝ) 2 := by
  have hcos : Real.cos (Real.pi / 3) ≤ Real.cos φ :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨hφ.1, by linarith [hφ.2, Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hφ.2
  rw [Real.cos_pi_div_three] at hcos
  exact ⟨by linarith, by linarith [Real.cos_le_one φ]⟩

private lemma rightRoot_two_cos_mid {φ : ℝ} (hφ : φ ∈ Set.Icc (0 : ℝ) (Real.pi / 3)) :
    (CubicFiber.rightRoot (fiberValue (Realization.clip (2 * Real.cos (2 * Real.pi / 3 - φ))))).val
      = 2 * Real.cos φ := by
  let t := Realization.clip (2 * Real.cos (2 * Real.pi / 3 - φ))
  let r : CubicFiber.RightInterval := ⟨2 * Real.cos φ, two_cos_mem_right hφ⟩
  have hbr : CubicFiber.branchEquiv r = fiberValue t := by
    apply Subtype.ext
    change cubicW.eval (2 * Real.cos φ) = cubicW.eval t.val
    have ht : t.val = 2 * Real.cos (2 * Real.pi / 3 - φ) := by
      dsimp [t]
      rw [Realization.clip_eq (two_cos_mem_dom _)]
    rw [ht, cubicW_eval, cubicW_eval, cubic_two_cos, cubic_two_cos,
      show 3 * (2 * Real.pi / 3 - φ) = 2 * Real.pi - 3 * φ by ring, Real.cos_two_pi_sub]
  have hsymm : CubicFiber.branchEquiv.symm (fiberValue t) = r := by
    rw [← hbr]
    exact CubicFiber.branchEquiv.symm_apply_apply r
  exact congrArg Subtype.val hsymm

private lemma leftRoot_two_cos_mid {φ : ℝ} (hφ : φ ∈ Set.Icc (0 : ℝ) (Real.pi / 3)) :
    (CubicFiber.leftRoot (fiberValue (Realization.clip (2 * Real.cos (2 * Real.pi / 3 - φ))))).val
      = 2 * Real.cos (2 * Real.pi / 3 + φ) := by
  let t := Realization.clip (2 * Real.cos (2 * Real.pi / 3 - φ))
  have hφ' : Real.pi / 3 - φ ∈ Set.Icc (0 : ℝ) (Real.pi / 3) :=
    ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
  let r' : CubicFiber.RightInterval := ⟨2 * Real.cos (Real.pi / 3 - φ), two_cos_mem_right hφ'⟩
  have hbr : CubicFiber.branchEquiv r' = Barycentric.reflect (fiberValue t) := by
    apply Subtype.ext
    change cubicW.eval (2 * Real.cos (Real.pi / 3 - φ)) = -cubicW.eval t.val
    have ht : t.val = 2 * Real.cos (2 * Real.pi / 3 - φ) := by
      dsimp [t]
      rw [Realization.clip_eq (two_cos_mem_dom _)]
    rw [ht, cubicW_eval, cubicW_eval, cubic_two_cos, cubic_two_cos,
      show 3 * (Real.pi / 3 - φ) = Real.pi - 3 * φ by ring,
      show 3 * (2 * Real.pi / 3 - φ) = 2 * Real.pi - 3 * φ by ring,
      Real.cos_pi_sub, Real.cos_two_pi_sub]
    ring
  have hsymm : CubicFiber.branchEquiv.symm (Barycentric.reflect (fiberValue t)) = r' := by
    rw [← hbr]
    exact CubicFiber.branchEquiv.symm_apply_apply r'
  change -(CubicFiber.branchEquiv.symm (Barycentric.reflect (fiberValue t))).val = _
  rw [hsymm]
  change -(2 * Real.cos (Real.pi / 3 - φ)) = _
  rw [show 2 * Real.pi / 3 + φ = Real.pi - (Real.pi / 3 - φ) by ring, Real.cos_pi_sub]
  ring

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

private def phi (x : ℝ) : ℝ := 2 * Real.arctan (x / Real.sqrt 3)

private lemma phi_zero : phi 0 = 0 := by simp [phi]

private lemma phi_one : phi 1 = Real.pi / 3 := by
  rw [phi, one_div, Real.arctan_inv_sqrt_three]
  ring

private lemma phi_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    phi x ∈ Set.Icc (0 : ℝ) (Real.pi / 3) := by
  have h1 : 0 ≤ x / Real.sqrt 3 := div_nonneg hx.1 (by positivity)
  have h2 : x / Real.sqrt 3 ≤ 1 / Real.sqrt 3 := div_le_div_of_nonneg_right hx.2 (by positivity)
  have ha1 : 0 ≤ Real.arctan (x / Real.sqrt 3) := by
    simpa only [Real.arctan_zero] using Real.arctan_mono h1
  have ha2 : Real.arctan (x / Real.sqrt 3) ≤ Real.pi / 6 := by
    simpa only [one_div, Real.arctan_inv_sqrt_three] using Real.arctan_mono h2
  exact ⟨by dsimp [phi]; linarith, by dsimp [phi]; linarith⟩

private lemma hasDerivAt_phi (x : ℝ) :
    HasDerivAt phi (2 * Real.sqrt 3 / (3 + x ^ 2)) x := by
  unfold phi
  convert (((hasDerivAt_id' x).div_const (Real.sqrt 3)).arctan).const_mul 2 using 1
  have hsq : (x / Real.sqrt 3) ^ 2 = x ^ 2 / 3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
  rw [hsq]
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hd : (3 : ℝ) + x ^ 2 ≠ 0 := by positivity
  field_simp
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]

private lemma cos_phi (x : ℝ) : Real.cos (phi x) = (3 - x ^ 2) / (3 + x ^ 2) := by
  have hsq : (x / Real.sqrt 3) ^ 2 = x ^ 2 / 3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
  rw [phi, Real.cos_two_mul, Real.cos_sq_arctan, hsq]
  have hd : (3 : ℝ) + x ^ 2 ≠ 0 := by positivity
  field_simp
  ring

private lemma sin_phi (x : ℝ) : Real.sin (phi x) = 2 * Real.sqrt 3 * x / (3 + x ^ 2) := by
  have hsq : (x / Real.sqrt 3) ^ 2 = x ^ 2 / 3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
  have ht : Real.sin (Real.arctan (x / Real.sqrt 3)) =
      (x / Real.sqrt 3) * Real.cos (Real.arctan (x / Real.sqrt 3)) := by
    rw [Real.sin_arctan, Real.cos_arctan]
    ring
  rw [phi, Real.sin_two_mul, ht,
    show 2 * ((x / Real.sqrt 3) * Real.cos (Real.arctan (x / Real.sqrt 3))) *
      Real.cos (Real.arctan (x / Real.sqrt 3)) =
      2 * (x / Real.sqrt 3) * Real.cos (Real.arctan (x / Real.sqrt 3)) ^ 2 by ring,
    Real.cos_sq_arctan, hsq]
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hd : (3 : ℝ) + x ^ 2 ≠ 0 := by positivity
  field_simp
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]

private lemma two_cos_phi (x : ℝ) : 2 * Real.cos (phi x) = rootRight x := by
  rw [cos_phi, rootRight]
  ring

private lemma two_cos_add_phi (x : ℝ) :
    2 * Real.cos (2 * Real.pi / 3 + phi x) = rootLeft x := by
  rw [Real.cos_add, cos_two_pi_div_three, sin_two_pi_div_three, cos_phi, sin_phi, rootLeft]
  have hd : (3 : ℝ) + x ^ 2 ≠ 0 := by positivity
  field_simp
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]
  ring

private lemma two_cos_sub_phi (x : ℝ) :
    2 * Real.cos (2 * Real.pi / 3 - phi x) = (x ^ 2 + 6 * x - 3) / (3 + x ^ 2) := by
  rw [Real.cos_sub, cos_two_pi_div_three, sin_two_pi_div_three, cos_phi, sin_phi]
  have hd : (3 : ℝ) + x ^ 2 ≠ 0 := by positivity
  field_simp
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]
  ring

private lemma sin_sub_phi (x : ℝ) :
    Real.sin (2 * Real.pi / 3 - phi x) =
      Real.sqrt 3 * (3 - x ^ 2 + 2 * x) / (2 * (3 + x ^ 2)) := by
  rw [Real.sin_sub, cos_two_pi_div_three, sin_two_pi_div_three, cos_phi, sin_phi]
  have hd : (3 : ℝ) + x ^ 2 ≠ 0 := by positivity
  field_simp
  ring

private def trigBranchWeight (φ : ℝ) : ℝ :=
  (2 / Real.pi) * (Real.sin φ ^ 2 +
    Real.sin (2 * Real.pi / 3 - φ) ^ 2 *
      CubicFiber.mass (Realization.clip (2 * Real.cos (2 * Real.pi / 3 - φ))))

private lemma trigBranchWeight_phi {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    trigBranchWeight (phi x) * (2 * Real.sqrt 3 / (3 + x ^ 2)) =
      6 * Real.sqrt 3 / Real.pi * rootWeight x := by
  have hφ := phi_mem hx
  have hmass : CubicFiber.mass (Realization.clip (2 * Real.cos (2 * Real.pi / 3 - phi x))) =
      4 * x / (3 - x ^ 2 + 2 * x) := by
    rw [CubicFiber.mass, rightRoot_two_cos_mid hφ, leftRoot_two_cos_mid hφ,
      Realization.clip_eq (two_cos_mem_dom _)]
    dsimp only
    rw [two_cos_phi, two_cos_add_phi, two_cos_sub_phi, root_gap_eq, rootLeft]
    have hd : (3 : ℝ) + x ^ 2 ≠ 0 := by positivity
    have hgap : (3 : ℝ) - x ^ 2 + 2 * x ≠ 0 := by nlinarith [hx.1, hx.2]
    field_simp
    ring
  have hsin1 : Real.sin (phi x) ^ 2 = 12 * x ^ 2 / (3 + x ^ 2) ^ 2 := by
    rw [sin_phi, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hsin2 : Real.sin (2 * Real.pi / 3 - phi x) ^ 2 =
      3 * (3 - x ^ 2 + 2 * x) ^ 2 / (4 * (3 + x ^ 2) ^ 2) := by
    rw [sin_sub_phi, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  rw [trigBranchWeight, hmass, hsin1, hsin2, rootWeight_eq hx]
  have hd : (3 : ℝ) + x ^ 2 ≠ 0 := by positivity
  have hgap : (3 : ℝ) - x ^ 2 + 2 * x ≠ 0 := by nlinarith [hx.1, hx.2]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp
  ring

/-- Exact mixture identity connecting `outerRootLaw` to the cubic-fiber kernel `CubicFiber.J`
integrated against the semicircle law `semicircleDom`. -/
theorem integral_outerRootLaw_eq_semicircle_J {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂(outerRootLaw : Measure ℝ) =
      ∫ t, (∫ y : TwoComp, f y.val ∂CubicFiber.J t) ∂semicircleDom := by
  symm
  let g : Barycentric.Domain 2 → ℝ := fun t => ∫ y : TwoComp, f y.val ∂CubicFiber.J t
  have hg : Continuous g := continuous_integral_J hf
  rw [semicircleDom_integral_trig hg]
  let H : ℝ → ℝ := fun θ =>
    (2 / Real.pi) * Real.sin θ ^ 2 * g (Realization.clip (2 * Real.cos θ))
  have hH : Continuous H := by
    dsimp [H]
    have hcl := Realization.clip_cont
    fun_prop
  change (∫ θ in (0 : ℝ)..Real.pi, H θ) = _
  have hsplit : (∫ θ in (0 : ℝ)..Real.pi, H θ) =
      (∫ θ in (0 : ℝ)..(Real.pi / 3), H θ) +
      (∫ θ in (Real.pi / 3)..(2 * Real.pi / 3), H θ) +
      (∫ θ in (2 * Real.pi / 3)..Real.pi, H θ) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hH.intervalIntegrable _ _)
      (hH.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hH.intervalIntegrable _ _)
        (hH.intervalIntegrable _ _)]
  rw [hsplit]
  have hP1 : (∫ θ in (0 : ℝ)..(Real.pi / 3), H θ) =
      ∫ φ in (0 : ℝ)..(Real.pi / 3), (2 / Real.pi) * Real.sin φ ^ 2 * f (2 * Real.cos φ) := by
    apply intervalIntegral.integral_congr
    intro φ hφ
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hφ
    dsimp [H, g]
    have hmem := two_cos_mem_right hφ
    rw [integral_J_of_one_le f (by rw [Realization.clip_eq (two_cos_mem_dom _)]; exact hmem.1),
      Realization.clip_eq (two_cos_mem_dom _)]
  have hP3 : (∫ θ in (2 * Real.pi / 3)..Real.pi, H θ) =
      ∫ φ in (0 : ℝ)..(Real.pi / 3), (2 / Real.pi) * Real.sin φ ^ 2 * f (-2 * Real.cos φ) := by
    have hsub := intervalIntegral.integral_comp_sub_left (f := H)
      (a := 0) (b := Real.pi / 3) Real.pi
    rw [show Real.pi - Real.pi / 3 = 2 * Real.pi / 3 by ring, sub_zero] at hsub
    rw [← hsub]
    apply intervalIntegral.integral_congr
    intro φ hφ
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hφ
    dsimp [H, g]
    have hmem := two_cos_mem_right hφ
    rw [Real.sin_pi_sub, Real.cos_pi_sub, show 2 * -Real.cos φ = -2 * Real.cos φ by ring]
    have hdom : -2 * Real.cos φ ∈ Barycentric.Domain 2 := by
      constructor <;> linarith [hmem.1, hmem.2]
    rw [integral_J_of_le_neg_one f (by rw [Realization.clip_eq hdom]; linarith [hmem.1]),
      Realization.clip_eq hdom]
  let HL : ℝ → ℝ := fun θ => (2 / Real.pi) * Real.sin θ ^ 2 *
    (CubicFiber.mass (Barycentric.reflect (Realization.clip (2 * Real.cos θ))) *
      f (CubicFiber.leftRoot (fiberValue (Realization.clip (2 * Real.cos θ)))).val)
  let HR : ℝ → ℝ := fun θ => (2 / Real.pi) * Real.sin θ ^ 2 *
    (CubicFiber.mass (Realization.clip (2 * Real.cos θ)) *
      f (CubicFiber.rightRoot (fiberValue (Realization.clip (2 * Real.cos θ)))).val)
  have hHL_cont : Continuous HL := by
    dsimp [HL]
    have hcl := Realization.clip_cont
    have hfv := continuous_fiberValue
    have hm := continuous_mass
    have hl := CubicFiber.left_continuous
    have href : Continuous (Barycentric.reflect (R := 2)) := by unfold Barycentric.reflect; fun_prop
    fun_prop
  have hHR_cont : Continuous HR := by
    dsimp [HR]
    have hcl := Realization.clip_cont
    have hfv := continuous_fiberValue
    have hm := continuous_mass
    have hr := CubicFiber.right_continuous
    fun_prop
  have hP2_split : (∫ θ in (Real.pi / 3)..(2 * Real.pi / 3), H θ) =
      (∫ θ in (Real.pi / 3)..(2 * Real.pi / 3), HL θ) +
      (∫ θ in (Real.pi / 3)..(2 * Real.pi / 3), HR θ) := by
    rw [← intervalIntegral.integral_add (hHL_cont.intervalIntegrable _ _)
      (hHR_cont.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp [H, g, HL, HR]
    rw [CubicFiber.integral_J, mul_add]
  have hP2R : (∫ θ in (Real.pi / 3)..(2 * Real.pi / 3), HR θ) =
      ∫ φ in (0 : ℝ)..(Real.pi / 3), (2 / Real.pi) * Real.sin (2 * Real.pi / 3 - φ) ^ 2 *
        (CubicFiber.mass (Realization.clip (2 * Real.cos (2 * Real.pi / 3 - φ))) *
          f (2 * Real.cos φ)) := by
    have hsub := intervalIntegral.integral_comp_sub_left (f := HR)
      (a := 0) (b := Real.pi / 3) (2 * Real.pi / 3)
    rw [show 2 * Real.pi / 3 - Real.pi / 3 = Real.pi / 3 by ring, sub_zero] at hsub
    rw [← hsub]
    apply intervalIntegral.integral_congr
    intro φ hφ
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hφ
    dsimp [HR]
    rw [rightRoot_two_cos_mid hφ]
  have hP2L : (∫ θ in (Real.pi / 3)..(2 * Real.pi / 3), HL θ) =
      ∫ φ in (0 : ℝ)..(Real.pi / 3), (2 / Real.pi) * Real.sin (2 * Real.pi / 3 - φ) ^ 2 *
        (CubicFiber.mass (Realization.clip (2 * Real.cos (2 * Real.pi / 3 - φ))) *
          f (-2 * Real.cos φ)) := by
    have hadd := intervalIntegral.integral_comp_add_left (f := HL)
      (a := 0) (b := Real.pi / 3) (Real.pi / 3)
    rw [add_zero, show Real.pi / 3 + Real.pi / 3 = 2 * Real.pi / 3 by ring] at hadd
    rw [← hadd]
    apply intervalIntegral.integral_congr
    intro φ hφ
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hφ
    dsimp [HL]
    have hsin : Real.sin (Real.pi / 3 + φ) = Real.sin (2 * Real.pi / 3 - φ) := by
      rw [show Real.pi / 3 + φ = Real.pi - (2 * Real.pi / 3 - φ) by ring, Real.sin_pi_sub]
    have hcos : 2 * Real.cos (Real.pi / 3 + φ) = -(2 * Real.cos (2 * Real.pi / 3 - φ)) := by
      rw [show Real.pi / 3 + φ = Real.pi - (2 * Real.pi / 3 - φ) by ring, Real.cos_pi_sub]
      ring
    have hclip : Realization.clip (2 * Real.cos (Real.pi / 3 + φ)) =
        Barycentric.reflect (Realization.clip (2 * Real.cos (2 * Real.pi / 3 - φ))) := by
      apply Subtype.ext
      rw [Realization.clip_eq (two_cos_mem_dom _)]
      change 2 * Real.cos (Real.pi / 3 + φ) =
        -(Realization.clip (2 * Real.cos (2 * Real.pi / 3 - φ))).val
      rw [Realization.clip_eq (two_cos_mem_dom _)]
      exact hcos
    have hleft : (CubicFiber.leftRoot
        (fiberValue (Realization.clip (2 * Real.cos (Real.pi / 3 + φ))))).val =
        -2 * Real.cos φ := by
      rw [hclip, CubicFiber.fiber_reflect]
      change -(CubicFiber.rightRoot
        (Barycentric.reflect (Barycentric.reflect
          (fiberValue (Realization.clip (2 * Real.cos (2 * Real.pi / 3 - φ))))))).val = _
      rw [Barycentric.reflect_twice, rightRoot_two_cos_mid hφ]
      ring
    rw [hleft, hsin, hclip, Barycentric.reflect_twice]
  rw [hP1, hP2_split, hP2L, hP2R, hP3]
  have hc1 : Continuous fun φ : ℝ => (2 / Real.pi) * Real.sin φ ^ 2 * f (2 * Real.cos φ) := by
    fun_prop
  have hc2 : Continuous fun φ : ℝ => (2 / Real.pi) * Real.sin φ ^ 2 * f (-2 * Real.cos φ) := by
    fun_prop
  have hc3 : Continuous fun φ : ℝ => (2 / Real.pi) * Real.sin (2 * Real.pi / 3 - φ) ^ 2 *
      (CubicFiber.mass (Realization.clip (2 * Real.cos (2 * Real.pi / 3 - φ))) *
        f (-2 * Real.cos φ)) := by
    have hcl := Realization.clip_cont
    have hm := continuous_mass
    fun_prop
  have hc4 : Continuous fun φ : ℝ => (2 / Real.pi) * Real.sin (2 * Real.pi / 3 - φ) ^ 2 *
      (CubicFiber.mass (Realization.clip (2 * Real.cos (2 * Real.pi / 3 - φ))) *
        f (2 * Real.cos φ)) := by
    have hcl := Realization.clip_cont
    have hm := continuous_mass
    fun_prop
  have hcomb :
      (∫ φ in (0 : ℝ)..(Real.pi / 3), (2 / Real.pi) * Real.sin φ ^ 2 * f (2 * Real.cos φ)) +
      ((∫ φ in (0 : ℝ)..(Real.pi / 3), (2 / Real.pi) * Real.sin (2 * Real.pi / 3 - φ) ^ 2 *
          (CubicFiber.mass (Realization.clip (2 * Real.cos (2 * Real.pi / 3 - φ))) *
            f (-2 * Real.cos φ))) +
       (∫ φ in (0 : ℝ)..(Real.pi / 3), (2 / Real.pi) * Real.sin (2 * Real.pi / 3 - φ) ^ 2 *
          (CubicFiber.mass (Realization.clip (2 * Real.cos (2 * Real.pi / 3 - φ))) *
            f (2 * Real.cos φ)))) +
      (∫ φ in (0 : ℝ)..(Real.pi / 3), (2 / Real.pi) * Real.sin φ ^ 2 * f (-2 * Real.cos φ)) =
      ∫ φ in (0 : ℝ)..(Real.pi / 3),
        trigBranchWeight φ * (f (2 * Real.cos φ) + f (-2 * Real.cos φ)) := by
    have h34 := intervalIntegral.integral_add (μ := volume)
      (hc3.intervalIntegrable (0 : ℝ) (Real.pi / 3))
      (hc4.intervalIntegrable (0 : ℝ) (Real.pi / 3))
    have h134 := intervalIntegral.integral_add (μ := volume)
      (hc1.intervalIntegrable (0 : ℝ) (Real.pi / 3))
      ((hc3.add hc4).intervalIntegrable (0 : ℝ) (Real.pi / 3))
    have h1342 := intervalIntegral.integral_add (μ := volume)
      ((hc1.add (hc3.add hc4)).intervalIntegrable (0 : ℝ) (Real.pi / 3))
      (hc2.intervalIntegrable (0 : ℝ) (Real.pi / 3))
    dsimp only [Pi.add_apply] at h134 h1342
    rw [← h34, ← h134, ← h1342]
    apply intervalIntegral.integral_congr
    intro φ _
    dsimp [trigBranchWeight]
    ring
  rw [hcomb]
  have hW_cont : Continuous fun φ : ℝ =>
      trigBranchWeight φ * (f (2 * Real.cos φ) + f (-2 * Real.cos φ)) := by
    unfold trigBranchWeight
    have hcl := Realization.clip_cont
    have hm := continuous_mass
    fun_prop
  have hphi_sub := intervalIntegral.integral_comp_mul_deriv
    (a := (0 : ℝ)) (b := 1) (f := phi) (f' := fun x => 2 * Real.sqrt 3 / (3 + x ^ 2))
    (g := fun φ => trigBranchWeight φ * (f (2 * Real.cos φ) + f (-2 * Real.cos φ)))
    (fun x _ => hasDerivAt_phi x)
    (Continuous.continuousOn (Continuous.div continuous_const (by fun_prop)
      (fun x => by positivity)))
    hW_cont
  rw [phi_zero, phi_one] at hphi_sub
  rw [← hphi_sub, integral_outerRootLaw_eq_branch hf, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le zero_le_one] at hx
  simp only [Function.comp_apply]
  have hneg : -2 * Real.cos (phi x) = -rootRight x := by
    rw [show -2 * Real.cos (phi x) = -(2 * Real.cos (phi x)) by ring, two_cos_phi]
  rw [two_cos_phi, hneg, mul_right_comm, trigBranchWeight_phi hx, mul_assoc]

theorem integral_outerRootLaw_bcf (f : BoundedContinuousFunction ℝ ℝ) :
    ∫ x, f x ∂(outerRootLaw : Measure ℝ) =
      ∫ t, (∫ y : TwoComp, f y.val ∂CubicFiber.J t) ∂semicircleDom :=
  integral_outerRootLaw_eq_semicircle_J f.continuous

/-! ## Concrete cubic-stage alphabet laws -/

open Polynomial

/-- The `i`-th cubic-fiber Markov polynomial at concrete stage `m`. -/
def stagePoly (m : ℕ) (i : Knot m) : ℝ[X] :=
  (CubicFiber.stage m).weights.p (CubicFiber.stage m).degree (CubicFiber.stage m).error i

theorem stagePoly_allowed (m : ℕ) (i : Knot m) : stagePoly m i ∈ allowedCharacters :=
  (CubicFiber.stage m).weights.p_allowed _ _ i

theorem stagePoly_sum (m : ℕ) : ∑ i : Knot m, stagePoly m i = 1 :=
  (CubicFiber.stage m).weights.p_total _ _ (CubicFiber.stage m).positive.le

theorem stagePoly_rev (m : ℕ) (i : Knot m) (t : ℝ) :
    (stagePoly m i.rev).eval (-t) = (stagePoly m i).eval t :=
  (CubicFiber.stage m).weights.p_rev _ _ i t

theorem stagePoly_nonneg (m : ℕ) (i : Knot m) (t : Barycentric.Domain 2) :
    0 ≤ (stagePoly m i).eval t.val :=
  (CubicFiber.stage m).weights.p_nonneg _ _ (CubicFiber.stage m).positive.le
    (CubicFiber.stage m).fits i t

/-- Integrated alphabet weight of knot `i` at stage `m` under the semicircle law. -/
def stageMass (m : ℕ) (i : Knot m) : ℝ :=
  ∫ t, (stagePoly m i).eval t.val ∂semicircleDom

theorem stageMass_pos (m : ℕ) (i : Knot m) : 0 < stageMass m i := by
  let S := CubicFiber.stage m
  have ht₀_mem : S.grid.knots i ∈ Barycentric.Domain 2 := by
    rcases S.grid.knots_mem i with h | h <;> constructor <;> linarith [h.1, h.2]
  let t₀ : Barycentric.Domain 2 := ⟨S.grid.knots i, ht₀_mem⟩
  have hbary : S.weights.bary i t₀ = 1 := by
    rw [CubicFiber.stage_represents m i t₀]
    have hkk : S.grid.compHat i (S.grid.knots i) = 1 := by
      have h := (TwoCompGrid.uniform m).compHat_knot i i
      simp only [↓reduceIte] at h
      exact h
    rcases S.grid.knots_mem i with h | h
    · rw [integral_J_of_le_neg_one (S.grid.compHat i) h.2]
      exact hkk
    · rw [integral_J_of_one_le (S.grid.compHat i) h.1]
      exact hkk
  have h1 : 1 ≤ (S.weights.P S.degree i).eval t₀.val + S.error := by
    have hf := (abs_le.mp (S.fits i t₀)).1
    linarith
  have h2 : 1 ≤ (S.weights.P S.degree i.rev).eval (-t₀.val) + S.error := by
    have hf := (abs_le.mp (S.fits i.rev (Barycentric.reflect t₀))).1
    have hsym : S.weights.bary i.rev (Barycentric.reflect t₀) = S.weights.bary i t₀ :=
      S.weights.symmetry i t₀
    change -S.error ≤ (S.weights.P S.degree i.rev).eval (-t₀.val) -
      S.weights.bary i.rev (Barycentric.reflect t₀) at hf
    linarith
  have hpos₀ : 0 < (stagePoly m i).eval t₀.val := by
    have he := S.positive
    have hsum2 : (0 : ℝ) < ((S.weights.P S.degree i).eval t₀.val + S.error) +
        ((S.weights.P S.degree i.rev).eval (-t₀.val) + S.error) := by
      linarith [add_le_add h1 h2]
    change 0 < ((S.weights.p S.degree S.error i)).eval t₀.val
    simp only [CubicWeights.p, eval_smul, smul_eq_mul, eval_add, eval_C, eval_comp,
      eval_neg, eval_X]
    exact mul_pos (by positivity) hsum2
  let U : Set ℝ := {t : ℝ | 0 < (stagePoly m i).eval t}
  have hU_open : IsOpen U := isOpen_lt continuous_const (stagePoly m i).continuous
  have hcl : t₀.val ∈ closure (Set.Ioo (-2 : ℝ) 2) := by
    rw [closure_Ioo (by norm_num : (-2 : ℝ) ≠ 2)]
    exact t₀.property
  obtain ⟨t₁, ht₁U, ht₁I⟩ := mem_closure_iff.mp hcl U hU_open hpos₀
  have hcont : Continuous fun t : Barycentric.Domain 2 => (stagePoly m i).eval t.val :=
    (stagePoly m i).continuous.comp continuous_subtypeVal
  rw [stageMass, semicircleDom_integral hcont]
  have hcongr :
      (∫ t in (-2 : ℝ)..2, Quartet.semicircleDensity t *
          (stagePoly m i).eval (Realization.clip t).val) =
        ∫ t in (-2 : ℝ)..2, Quartet.semicircleDensity t * (stagePoly m i).eval t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (-2 : ℝ) ≤ 2)] at ht
    dsimp only
    rw [Realization.clip_eq ht]
  rw [hcongr]
  refine intervalIntegral.integral_pos (by norm_num : (-2 : ℝ) < 2)
    (Quartet.continuous_semicircleDensity.mul (stagePoly m i).continuous).continuousOn
    (fun t ht => mul_nonneg (Quartet.semicircleDensity_nonneg t)
      (stagePoly_nonneg m i ⟨t, ht.1.le, ht.2⟩))
    ⟨t₁, ⟨ht₁I.1.le, ht₁I.2.le⟩, mul_pos ?_ ht₁U⟩
  unfold Quartet.semicircleDensity
  exact div_pos (Real.sqrt_pos.mpr (by nlinarith [ht₁I.1, ht₁I.2])) (by positivity)

theorem stageMass_nonneg (m : ℕ) (i : Knot m) : 0 ≤ stageMass m i :=
  (stageMass_pos m i).le

theorem stageMass_sum (m : ℕ) : ∑ i : Knot m, stageMass m i = 1 := by
  simp_rw [stageMass]
  have hint : ∀ i ∈ (Finset.univ : Finset (Knot m)),
      Integrable (fun t : Barycentric.Domain 2 => (stagePoly m i).eval t.val) semicircleDom :=
    fun i _ =>
      ((stagePoly m i).continuous.comp continuous_subtypeVal).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [← integral_finsetSum Finset.univ hint]
  have h1 : ∀ t : Barycentric.Domain 2, ∑ i : Knot m, (stagePoly m i).eval t.val = 1 := by
    intro t
    rw [← eval_finsetSum, stagePoly_sum, eval_one]
  simp_rw [h1]
  simp

theorem stageMass_rev (m : ℕ) (i : Knot m) : stageMass m i.rev = stageMass m i := by
  have hcont : Continuous fun t : Barycentric.Domain 2 => (stagePoly m i.rev).eval t.val :=
    (stagePoly m i.rev).continuous.comp continuous_subtypeVal
  rw [stageMass, ← semicircleDom_integral_reflect hcont]
  simp only [Barycentric.reflect, stagePoly_rev]
  rfl

/-- The finite-alphabet probability measure for cubic stage `m`. -/
def stageMeasure (m : ℕ) : Measure ℝ :=
  ∑ i : Knot m, ENNReal.ofReal (stageMass m i) • Measure.dirac ((CubicFiber.stage m).grid.knots i)

instance (m : ℕ) : IsProbabilityMeasure (stageMeasure m) where
  measure_univ := by
    simp only [stageMeasure, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => stageMass_nonneg m i), stageMass_sum,
      ENNReal.ofReal_one]

/-- The cubic-stage alphabet law as a `ProbabilityMeasure ℝ`. -/
def stageLaw (m : ℕ) : ProbabilityMeasure ℝ :=
  ⟨stageMeasure m, inferInstance⟩

theorem stageLaw_integral (m : ℕ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(stageLaw m : Measure ℝ) =
      ∑ i : Knot m, stageMass m i * f ((CubicFiber.stage m).grid.knots i) := by
  change ∫ x, f x ∂stageMeasure m = _
  rw [stageMeasure, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (stageMass_nonneg m i),
      smul_eq_mul]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem stageLaw_integral_eq_approx (m : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂(stageLaw m : Measure ℝ) =
      ∫ t, (CubicFiber.stage m).approx
        ⟨fun y : TwoComp => f y.val, hf.comp continuous_subtypeVal⟩ t ∂semicircleDom := by
  rw [stageLaw_integral]
  unfold CubicStage.approx CubicStage.apply
  change (∑ i : Knot m, stageMass m i * f ((CubicFiber.stage m).grid.knots i)) =
    ∫ t, ∑ i : Knot m, f ((CubicFiber.stage m).grid.knots i) * (stagePoly m i).eval t.val
      ∂semicircleDom
  have hint : ∀ i ∈ (Finset.univ : Finset (Knot m)),
      Integrable (fun t : Barycentric.Domain 2 =>
        f ((CubicFiber.stage m).grid.knots i) * (stagePoly m i).eval t.val) semicircleDom :=
    fun i _ => (continuous_const.mul ((stagePoly m i).continuous.comp
      continuous_subtypeVal)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum Finset.univ hint]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, mul_comm]
  rfl

private lemma stageMass_half_sums (m : ℕ) :
    (∑ j : Fin (m + 2), stageMass m (TwoCompGrid.left j)) = 1 / 2 ∧
    (∑ j : Fin (m + 2), stageMass m (TwoCompGrid.right j)) = 1 / 2 := by
  have heq : ∑ j : Fin (m + 2), stageMass m (TwoCompGrid.left j) =
      ∑ j : Fin (m + 2), stageMass m (TwoCompGrid.right j) := by
    calc
      ∑ j : Fin (m + 2), stageMass m (TwoCompGrid.left j)
          = ∑ j : Fin (m + 2), stageMass m (TwoCompGrid.left j).rev := by
              refine Finset.sum_congr rfl fun j _ => (stageMass_rev m _).symm
      _ = ∑ j : Fin (m + 2), stageMass m (TwoCompGrid.right j.rev) := by
            simp_rw [TwoCompGrid.rev_left]
      _ = ∑ j : Fin (m + 2), stageMass m (TwoCompGrid.right j) :=
            Equiv.sum_comp Fin.revPerm (fun j => stageMass m (TwoCompGrid.right j))
  have htot : (∑ j : Fin (m + 2), stageMass m (TwoCompGrid.left j)) +
      (∑ j : Fin (m + 2), stageMass m (TwoCompGrid.right j)) = 1 := by
    rw [← stageMass_sum m, ← Fintype.sum_equiv (TwoCompGrid.halves m)
      (fun x => stageMass m (TwoCompGrid.halves m x)) _ (fun _ => rfl),
      Fintype.sum_sum_type]
    rfl
  exact ⟨by linarith, by linarith⟩

theorem stageLaw_twoCompLaw (m : ℕ) : TwoCompLaw (stageLaw m) where
  support := by
    rw [ae_iff]
    change stageMeasure m {x | x ∉ twoCompSet} = 0
    simp only [stageMeasure, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      smul_eq_mul, Measure.dirac_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hm : (CubicFiber.stage m).grid.knots i ∈ twoCompSet :=
      (CubicFiber.stage m).grid.knots_mem i
    have hnm : (CubicFiber.stage m).grid.knots i ∉ {x : ℝ | x ∉ twoCompSet} := fun h => h hm
    rw [Set.indicator_of_notMem hnm, mul_zero]
  left := by
    change stageMeasure m (Set.Icc (-2 : ℝ) (-1)) = 1 / 2
    simp only [stageMeasure, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      smul_eq_mul, Measure.dirac_apply]
    rw [← Fintype.sum_equiv (TwoCompGrid.halves m)
      (fun x => ENNReal.ofReal (stageMass m (TwoCompGrid.halves m x)) *
        (Set.Icc (-2 : ℝ) (-1)).indicator 1
          ((CubicFiber.stage m).grid.knots (TwoCompGrid.halves m x))) _ (fun _ => rfl),
      Fintype.sum_sum_type]
    have hL : ∀ j : Fin (m + 2),
        (Set.Icc (-2 : ℝ) (-1)).indicator (1 : ℝ → ℝ≥0∞)
          ((CubicFiber.stage m).grid.knots (TwoCompGrid.left j)) = 1 := fun j => by
      have hm : (CubicFiber.stage m).grid.knots (TwoCompGrid.left j) ∈ Set.Icc (-2 : ℝ) (-1) := by
        change (TwoCompGrid.uniform m).knots (TwoCompGrid.left j) ∈ _
        rw [TwoCompGrid.knots_left, TwoCompGrid.neg]
        have hp := (TwoCompGrid.uniform m).pos_mem j.rev
        exact ⟨neg_le_neg hp.2, neg_le_neg hp.1⟩
      simp [Set.indicator_of_mem hm]
    have hR : ∀ j : Fin (m + 2),
        (Set.Icc (-2 : ℝ) (-1)).indicator (1 : ℝ → ℝ≥0∞)
          ((CubicFiber.stage m).grid.knots (TwoCompGrid.right j)) = 0 := fun j => by
      have hm : (CubicFiber.stage m).grid.knots (TwoCompGrid.right j) ∉ Set.Icc (-2 : ℝ) (-1) := by
        change (TwoCompGrid.uniform m).knots (TwoCompGrid.right j) ∉ _
        rw [TwoCompGrid.knots_right]
        have hp := (TwoCompGrid.uniform m).pos_mem j
        intro h
        linarith [hp.1, h.2]
      simp [Set.indicator_of_notMem hm]
    have hsumL : (∑ j : Fin (m + 2),
        ENNReal.ofReal (stageMass m (TwoCompGrid.halves m (Sum.inl j))) *
          (Set.Icc (-2 : ℝ) (-1)).indicator 1
            ((CubicFiber.stage m).grid.knots (TwoCompGrid.halves m (Sum.inl j)))) =
        ∑ j : Fin (m + 2), ENNReal.ofReal (stageMass m (TwoCompGrid.left j)) :=
      Finset.sum_congr rfl fun j _ => by
        change ENNReal.ofReal (stageMass m (TwoCompGrid.left j)) *
          (Set.Icc (-2 : ℝ) (-1)).indicator 1
            ((CubicFiber.stage m).grid.knots (TwoCompGrid.left j)) = _
        rw [hL j, mul_one]
    have hsumR : (∑ j : Fin (m + 2),
        ENNReal.ofReal (stageMass m (TwoCompGrid.halves m (Sum.inr j))) *
          (Set.Icc (-2 : ℝ) (-1)).indicator 1
            ((CubicFiber.stage m).grid.knots (TwoCompGrid.halves m (Sum.inr j)))) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        change ENNReal.ofReal (stageMass m (TwoCompGrid.right j)) *
          (Set.Icc (-2 : ℝ) (-1)).indicator 1
            ((CubicFiber.stage m).grid.knots (TwoCompGrid.right j)) = 0
        rw [hR j, mul_zero]
    rw [hsumL, hsumR, add_zero, ← ENNReal.ofReal_sum_of_nonneg (fun j _ => stageMass_nonneg m _),
      (stageMass_half_sums m).1, ENNReal.ofReal_div_of_pos (by norm_num),
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  right := by
    change stageMeasure m (Set.Icc (1 : ℝ) 2) = 1 / 2
    simp only [stageMeasure, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      smul_eq_mul, Measure.dirac_apply]
    rw [← Fintype.sum_equiv (TwoCompGrid.halves m)
      (fun x => ENNReal.ofReal (stageMass m (TwoCompGrid.halves m x)) *
        (Set.Icc (1 : ℝ) 2).indicator 1
          ((CubicFiber.stage m).grid.knots (TwoCompGrid.halves m x))) _ (fun _ => rfl),
      Fintype.sum_sum_type]
    have hL : ∀ j : Fin (m + 2),
        (Set.Icc (1 : ℝ) 2).indicator (1 : ℝ → ℝ≥0∞)
          ((CubicFiber.stage m).grid.knots (TwoCompGrid.left j)) = 0 := fun j => by
      have hm : (CubicFiber.stage m).grid.knots (TwoCompGrid.left j) ∉ Set.Icc (1 : ℝ) 2 := by
        change (TwoCompGrid.uniform m).knots (TwoCompGrid.left j) ∉ _
        rw [TwoCompGrid.knots_left, TwoCompGrid.neg]
        have hp := (TwoCompGrid.uniform m).pos_mem j.rev
        intro h
        linarith [hp.1, h.1]
      simp [Set.indicator_of_notMem hm]
    have hR : ∀ j : Fin (m + 2),
        (Set.Icc (1 : ℝ) 2).indicator (1 : ℝ → ℝ≥0∞)
          ((CubicFiber.stage m).grid.knots (TwoCompGrid.right j)) = 1 := fun j => by
      have hm : (CubicFiber.stage m).grid.knots (TwoCompGrid.right j) ∈ Set.Icc (1 : ℝ) 2 := by
        change (TwoCompGrid.uniform m).knots (TwoCompGrid.right j) ∈ _
        rw [TwoCompGrid.knots_right]
        exact (TwoCompGrid.uniform m).pos_mem j
      simp [Set.indicator_of_mem hm]
    have hsumL : (∑ j : Fin (m + 2),
        ENNReal.ofReal (stageMass m (TwoCompGrid.halves m (Sum.inl j))) *
          (Set.Icc (1 : ℝ) 2).indicator 1
            ((CubicFiber.stage m).grid.knots (TwoCompGrid.halves m (Sum.inl j)))) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        change ENNReal.ofReal (stageMass m (TwoCompGrid.left j)) *
          (Set.Icc (1 : ℝ) 2).indicator 1
            ((CubicFiber.stage m).grid.knots (TwoCompGrid.left j)) = 0
        rw [hL j, mul_zero]
    have hsumR : (∑ j : Fin (m + 2),
        ENNReal.ofReal (stageMass m (TwoCompGrid.halves m (Sum.inr j))) *
          (Set.Icc (1 : ℝ) 2).indicator 1
            ((CubicFiber.stage m).grid.knots (TwoCompGrid.halves m (Sum.inr j)))) =
        ∑ j : Fin (m + 2), ENNReal.ofReal (stageMass m (TwoCompGrid.right j)) :=
      Finset.sum_congr rfl fun j _ => by
        change ENNReal.ofReal (stageMass m (TwoCompGrid.right j)) *
          (Set.Icc (1 : ℝ) 2).indicator 1
            ((CubicFiber.stage m).grid.knots (TwoCompGrid.right j)) = _
        rw [hR j, mul_one]
    rw [hsumL, hsumR, zero_add, ← ENNReal.ofReal_sum_of_nonneg (fun j _ => stageMass_nonneg m _),
      (stageMass_half_sums m).2, ENNReal.ofReal_div_of_pos (by norm_num),
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

/-! ## Weak convergence and concrete two-component quantile coupling -/

/-- The concrete cubic-stage alphabet laws converge weakly to `outerRootLaw`. -/
theorem stageLaw_tendsto_outerRootLaw :
    Tendsto stageLaw atTop (𝓝 outerRootLaw) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  let fTC : C(TwoComp, ℝ) := ⟨fun y => f y.val, f.continuous.comp continuous_subtypeVal⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) (CubicFiber.kernel_sup fTC)
  rw [Real.norm_eq_abs, stageLaw_integral_eq_approx m f.continuous, integral_outerRootLaw_bcf f]
  have hc₁ : Continuous fun t : Barycentric.Domain 2 => (CubicFiber.stage m).approx fTC t := by
    unfold CubicStage.approx CubicStage.apply
    exact continuous_finsetSum Finset.univ fun i _ =>
      continuous_const.mul ((stagePoly m i).continuous.comp continuous_subtypeVal)
  have hc₂ : Continuous fun t : Barycentric.Domain 2 => ∫ y : TwoComp, fTC y ∂CubicFiber.J t :=
    continuous_integral_J f.continuous
  have hi₁ : Integrable (fun t => (CubicFiber.stage m).approx fTC t) semicircleDom :=
    hc₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi₂ : Integrable (fun t => ∫ y : TwoComp, fTC y ∂CubicFiber.J t) semicircleDom :=
    hc₂.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change |∫ t, (CubicFiber.stage m).approx fTC t ∂semicircleDom -
      ∫ t, (∫ y : TwoComp, fTC y ∂CubicFiber.J t) ∂semicircleDom| ≤ _
  rw [← integral_sub hi₁ hi₂, ← Real.norm_eq_abs]
  have hbdd : BddAbove (Set.range fun t : Barycentric.Domain 2 =>
      |(CubicFiber.stage m).approx fTC t - ∫ y : TwoComp, fTC y ∂CubicFiber.J t|) :=
    (isCompact_range (hc₁.sub hc₂).abs).bddAbove
  refine (norm_integral_le_of_norm_le_const (C := ⨆ t : Barycentric.Domain 2,
      |(CubicFiber.stage m).approx fTC t - ∫ y : TwoComp, fTC y ∂CubicFiber.J t|)
    ?_).trans (by simp)
  filter_upwards with t
  rw [Real.norm_eq_abs]
  exact le_ciSup hbdd t

theorem stageLaw_quantile_tendstoUniformlyOn :
    TendstoUniformlyOn (fun m => quantile (stageLaw m)) (quantile outerRootLaw) atTop
      (Set.Ioo 0 (1 / 2) ∪ Set.Ioo (1 / 2) 1) :=
  twoComp_quantile_tendstoUniformlyOn stageLaw_tendsto_outerRootLaw outerRootLaw_twoCompLaw
    stageLaw_twoCompLaw outerRootLaw_twoCompFull

theorem stageLaw_quantileLp_tendsto :
    Tendsto (fun m => quantileLp (stageLaw_twoCompLaw m).bounds) atTop
      (𝓝 (quantileLp outerRootLaw_twoCompLaw.bounds)) :=
  twoComp_quantileLp_tendsto stageLaw_tendsto_outerRootLaw outerRootLaw_twoCompLaw
    stageLaw_twoCompLaw outerRootLaw_twoCompFull

theorem stageLaw_reduced_norm_tendsto {r : ℕ} {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜]
    (A : Fin r → 𝒜) (Z : Lp ℝ ⊤ uniform01 →L[ℝ] 𝒜) (P : NCPoly r) :
    Tendsto (fun m => ‖evalPoly A (Z (quantileLp (stageLaw_twoCompLaw m).bounds)) P‖) atTop
      (𝓝 ‖evalPoly A (Z (quantileLp outerRootLaw_twoCompLaw.bounds)) P‖) :=
  twoComp_weak_reduced_norm_tendsto stageLaw_tendsto_outerRootLaw outerRootLaw_twoCompLaw
    stageLaw_twoCompLaw outerRootLaw_twoCompFull A Z P

theorem stageLaw_exists_iterated_limit_state {r : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {l : Filter ℕ} (A : Fin r → H →L[ℝ] H) (Z : Lp ℝ ⊤ uniform01 →L[ℝ] (H →L[ℝ] H))
    (D : ℕ → MatrixFrames (NCPoly r))
    (h : ∀ m, (D m).MomentBounds l (unitPoly r)
      (evalPoly A (Z (quantileLp (stageLaw_twoCompLaw m).bounds))))
    (hl : l ≤ atTop) {p : ℕ → ℕ} (hp : Tendsto p atTop l) :
    ∃ (σ : ℕ → ℕ → ℕ) (τ : ℕ → ℕ) (val : ℕ → NCPoly r → ℝ) (ρ : (H →L[ℝ] H) →L[ℝ] ℝ),
      (∀ m, StrictMono (σ m)) ∧ StrictMono τ ∧ ρ 1 = 1 ∧ ‖ρ‖ ≤ 1 ∧
      (∀ T : H →L[ℝ] H, Paley.Tree.PosOp T → 0 ≤ ρ T) ∧
      (∀ m x, Tendsto (fun k => (D m).sample (p (σ m k)) x) atTop (𝓝 (val m x))) ∧
      ∀ x, Tendsto (fun k => val (τ k) x) atTop
        (𝓝 (ρ (evalPoly A (Z (quantileLp outerRootLaw_twoCompLaw.bounds)) x))) :=
  exists_iterated_limit_state_twoComp stageLaw_tendsto_outerRootLaw outerRootLaw_twoCompLaw
    stageLaw_twoCompLaw outerRootLaw_twoCompFull A Z D h hl hp

/-! ## Scaled corollaries for `Degree8.dilationLaw` -/

theorem scale_pos : 0 < Degree8.scale := by
  norm_num [Degree8.scale]

/-- Positive rescaling commutes with the generalized inverse `quantile`. -/
theorem quantile_map_div {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 < c) (u : ℝ) :
    quantile (μ.map (fun x => x / c)) u = quantile μ u / c := by
  by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
  · have hle : ∀ x : ℝ, quantile (μ.map (fun y => y / c)) u ≤ x ↔ quantile μ u / c ≤ x := by
      intro x
      rw [quantile_le_iff hu, div_le_iff₀ hc, quantile_le_iff hu, measureReal_def, measureReal_def,
        Measure.map_apply (by fun_prop : Measurable fun y : ℝ => y / c) measurableSet_Iic]
      have hpre : (fun y : ℝ => y / c) ⁻¹' Set.Iic x = Set.Iic (x * c) := by
        ext y
        simp only [Set.mem_preimage, Set.mem_Iic, div_le_iff₀ hc]
      rw [hpre]
    exact le_antisymm ((hle _).mpr le_rfl) ((hle _).mp le_rfl)
  · simp [quantile, hu]

theorem quantile_dilationLaw (u : ℝ) :
    quantile Degree8.dilationLaw u = quantile outerRootLaw u / Degree8.scale := by
  rw [← outerRootLaw_map_div_scale]
  exact quantile_map_div scale_pos u

/-- Rescaled stage-`m` quantile random variable in `L^∞(uniform01)`. -/
def scaledStageQuantileLp (m : ℕ) : Lp ℝ ⊤ uniform01 :=
  Degree8.scale⁻¹ • quantileLp (stageLaw_twoCompLaw m).bounds

/-- Rescaled outer-root quantile random variable in `L^∞(uniform01)`. -/
def scaledOuterRootQuantileLp : Lp ℝ ⊤ uniform01 :=
  Degree8.scale⁻¹ • quantileLp outerRootLaw_twoCompLaw.bounds

theorem scaledOuterRootQuantileLp_eq_quantileLp :
    scaledOuterRootQuantileLp = quantileLp Realization.dilation_interval := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul Degree8.scale⁻¹ (quantileLp outerRootLaw_twoCompLaw.bounds),
    quantileLp_ae outerRootLaw_twoCompLaw.bounds,
    quantileLp_ae Realization.dilation_interval] with u hsmul hq hqd
  unfold scaledOuterRootQuantileLp
  rw [hsmul, Pi.smul_apply, smul_eq_mul, hq, hqd, quantile_dilationLaw, inv_mul_eq_div]

theorem scaledStageQuantileLp_map (m : ℕ) :
    uniform01.map (⇑(scaledStageQuantileLp m)) =
      (stageLaw m : Measure ℝ).map (fun x => x / Degree8.scale) := by
  have hae : (⇑(scaledStageQuantileLp m) : ℝ → ℝ) =ᵐ[uniform01]
      (fun x => x / Degree8.scale) ∘ quantile (stageLaw m) := by
    filter_upwards [Lp.coeFn_smul Degree8.scale⁻¹ (quantileLp (stageLaw_twoCompLaw m).bounds),
      quantileLp_ae (stageLaw_twoCompLaw m).bounds] with u hsmul hq
    unfold scaledStageQuantileLp
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hq, Function.comp_apply, inv_mul_eq_div]
  rw [Measure.map_congr hae,
    ← Measure.map_map (by fun_prop : Measurable fun x : ℝ => x / Degree8.scale)
      (measurable_quantile _),
    quantile_map_eq]

theorem scaledOuterRootQuantileLp_map :
    uniform01.map (⇑scaledOuterRootQuantileLp) = Degree8.dilationLaw := by
  rw [scaledOuterRootQuantileLp_eq_quantileLp,
    Measure.map_congr (quantileLp_ae Realization.dilation_interval), quantile_map_eq]

theorem scaledStageQuantileLp_tendsto :
    Tendsto scaledStageQuantileLp atTop (𝓝 scaledOuterRootQuantileLp) :=
  stageLaw_quantileLp_tendsto.const_smul Degree8.scale⁻¹

theorem scaledStage_evalPoly_tendsto {r : ℕ} {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜]
    (A : Fin r → 𝒜) (Z : Lp ℝ ⊤ uniform01 →L[ℝ] 𝒜) (P : NCPoly r) :
    Tendsto (fun m => evalPoly A (Z (scaledStageQuantileLp m)) P) atTop
      (𝓝 (evalPoly A (Z (quantileLp Realization.dilation_interval)) P)) := by
  rw [← scaledOuterRootQuantileLp_eq_quantileLp]
  exact ((continuous_evalPoly A P).comp Z.continuous).continuousAt.tendsto.comp
    scaledStageQuantileLp_tendsto

theorem scaledStage_reduced_norm_tendsto {r : ℕ} {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜]
    (A : Fin r → 𝒜) (Z : Lp ℝ ⊤ uniform01 →L[ℝ] 𝒜) (P : NCPoly r) :
    Tendsto (fun m => ‖evalPoly A (Z (scaledStageQuantileLp m)) P‖) atTop
      (𝓝 ‖evalPoly A (Z (quantileLp Realization.dilation_interval)) P‖) :=
  (scaledStage_evalPoly_tendsto A Z P).norm

theorem scaledStage_reducedMultiplier_norm_tendsto {r : ℕ}
    (A : Fin r → Realization.H uniform01 →L[ℝ] Realization.H uniform01) (P : NCPoly r) :
    Tendsto (fun m => ‖evalPoly A (reducedMultiplier uniform01 (scaledStageQuantileLp m)) P‖)
      atTop (𝓝 ‖evalPoly A (reducedMultiplier uniform01
        (quantileLp Realization.dilation_interval)) P‖) :=
  scaledStage_reduced_norm_tendsto A (reducedMultiplier uniform01) P

theorem scaledStage_exists_iterated_limit_state {r : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {l : Filter ℕ} (A : Fin r → H →L[ℝ] H) (Z : Lp ℝ ⊤ uniform01 →L[ℝ] (H →L[ℝ] H))
    (D : ℕ → MatrixFrames (NCPoly r))
    (h : ∀ m, (D m).MomentBounds l (unitPoly r)
      (evalPoly A (Z (scaledStageQuantileLp m))))
    (hl : l ≤ atTop) {p : ℕ → ℕ} (hp : Tendsto p atTop l) :
    ∃ (σ : ℕ → ℕ → ℕ) (τ : ℕ → ℕ) (val : ℕ → NCPoly r → ℝ) (ρ : (H →L[ℝ] H) →L[ℝ] ℝ),
      (∀ m, StrictMono (σ m)) ∧ StrictMono τ ∧ ρ 1 = 1 ∧ ‖ρ‖ ≤ 1 ∧
      (∀ T : H →L[ℝ] H, Paley.Tree.PosOp T → 0 ≤ ρ T) ∧
      (∀ m x, Tendsto (fun k => (D m).sample (p (σ m k)) x) atTop (𝓝 (val m x))) ∧
      ∀ x, Tendsto (fun k => val (τ k) x) atTop
        (𝓝 (ρ (evalPoly A (Z (quantileLp Realization.dilation_interval)) x))) := by
  rw [← scaledOuterRootQuantileLp_eq_quantileLp]
  apply exists_iterated_limit_state_of_norm_tendsto A _ D h hl hp
  exact tendsto_iff_norm_sub_tendsto_zero.mp
    (Z.continuous.continuousAt.tendsto.comp scaledStageQuantileLp_tendsto)

end Paley.FreeProb
