/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.CliqueFrameArithmeticBridge
public import Paley.FreeProb.CubicFiberDilation
import Mathlib.Tactic

/-!
# The dilated Row 9 five-face bridge

> **Status (— superseded by `Row9BocaFreeProductRepair`):** The zero-extended
> Stinespring dilation `A ↦ W A Wᵀ` constructed here is mathematically obstructed on the null
> word `(1 + 4 (B₀ - X²)) Z` (`Row9BocaFreeProductRepair.normTrace_fibCompress_null_gram_ge`).
> Retained only for its cubic-kernel utilities (`fiberRoot`, `dilate`, `liftedFiveFaceLaw`) and
> as the formal obstruction witness; use `Row9BocaFreeProductRepair` for the unital Boca UCP
> free-product Row 9 interface.

`CliqueFrameSecondMoment` (Section 5) shows that the undilated `CliqueFrameMatching` against
the cubic comparison space forces the limiting face marginal to integrate every vertex function
vanishing on `{1 ≤ |t| ≤ 2}` to zero, so the undilated Row 9 interface can only be met along
clique sequences whose faces avoid `(-1, 1)`. This module builds the dilated Row 9 (`0.65785`)
bridge of `paper.tex` (`lem:lift`, `thm:faces`), where the comparison runs through the lifted
face law `Z_i ∼ J_{V_i}` and the dilation `Φ_p(a(Z)) = (J a)(V)`.

* Section 1, the kernel. `fiberRoot`, `fiberMass` describe `CubicFiber.J t`, the two-point law
 on the extreme roots of the cubic fiber of `t` with barycenter `t`. `dilate a = J a` is the
 fiber average, continuous for `a` continuous on `[-2, 2]`, with `dilate 1 = 1`,
 `dilate id = id` on `[-2, 2]` and `dilate a = 0` when `a` vanishes on `{1 ≤ |t| ≤ 2}`.
* Section 2, the lifted law. `liftedFiveFaceLaw ν` draws `Z_0, …, Z_4` independently from
 `J_{V_i}` given `V ∼ ν`, as the mixture over the `2^5` root choices. It is a probability
 measure carried by `([-2, -1] ∪ [1, 2])^5` (`liftedFiveFaceLaw_ae_mem_twoComp`), and
 `E[∏ G_i(Z_i)] = E[∏ (J G_i)(V_i)]` (`integral_liftedFiveFaceLaw_prod`).
* Section 3, the lifted faces. One-, two- and three-point tests transfer through `J`
 (`integral_lifted_coord`, `integral_lifted_pair`, `integral_lifted_triple`). The means are
 kept, `E[Z_i] = E[V_i]` (`integral_lifted_coord_id`), and so is the marked test
 `E[a(Z_0) b(Z_1) Z_2] = E[(J a)(V_0) (J b)(V_1) V_2]` (`integral_lifted_marked`). For any
 `ν` with `ExchangeableFaces μ ν` the lifted laws satisfy `ExchangeableFaces μ̃ ν̃`, including
 pair positivity `E[a(Z_0) a(Z_1)] = E[(J a)(V_0) (J a)(V_1)] ≥ 0`
 (`exchangeableFaces_lifted`). `CliqueFaceLaw μ c` gives `CliqueFaceLaw μ̃ c`
 (`cliqueFaceLaw_lifted`).
* Section 4, the interface. `DilatedCliqueFrameMatching` matches `a(Z)` with
 `τ_p(F_p (J a)(V))`. It gives `FaceLimits` for `μ̃, ν̃`
 (`faceLimits_of_dilatedCliqueFrameMatching`), and with moment bounds the Row 9 contradiction
 (`row9_contradiction_of_dilated_matching`). The dilated vertex trace of a function vanishing
 on `{1 ≤ |t| ≤ 2}` is identically zero (`vertexTrace_dilate_eq_zero`), so the obstruction of
 `CliqueFrameSecondMoment` does not arise.
* Section 5, the concrete dilation. On the dilated chart `D × Bool` (the two roots above every
 chart point), vertex letters act diagonally by the selected root, `diagLift a`, and the
 letters `X, B_{β₀}, B_{β₁}` act as `W Y Wᵀ` for the isometry
 `W e_x = ∑_b √(m_b(V_x)) e_{(x, b)}`. Word evaluation `dilWordMat` is an algebra
 homomorphism, and the compression `Φ(A) = Wᵀ A W` is unital, transpose-compatible, positive
 and Schwarz (`compress_schwarz`, `frameCompress_props`). It realizes `lem:lift` exactly:
 `Φ(a(Ẑ)) = (J a)(V)` (`compress_diagLift`) and `Φ(a(Ẑ) Ŷ b(Ẑ)) = (J a)(V) Y (J b)(V)`
 (`compress_sandwich`). Unlike evaluating vertex letters directly as `(J a)(V)`, which sends
 `a·b - (ab)` to `(J a)(J b) - J(ab) ≠ 0` while the comparison space sends it to `0`, the
 dilated chart is consistent with every relation among vertex letters, and a vertex function
 vanishing on `{1 ≤ |t| ≤ 2}` acts as zero (`diagLift_eq_zero_of_eqOn_twoComp`).
* Section 6, Row 9. `dilatedChartFrames` (frame `F_p`, positive map `Φ_p`) satisfies
 `DilatedCliqueFrameMatching` with every difference identically zero
 (`dilatedChartFrames_matching`), and `MatrixFrames.MomentBounds` reduces to
 `DilatedChartMomentBounds`: the frame bound of `lem:frame` and the dilated chart moment
 bounds `eq:dilationmoment` (`dilatedChartFrames_momentBounds`).
 `paleyCliqueConst_lt_65785_of_dilated_frame` concludes Row 9 from
 `Row9DilatedMomentHypothesis` alone.

The frame field of `DilatedChartMomentBounds` is the one discharged unconditionally from
`thm:rich` by `CliqueFrameSecondMoment.chartMomentBounds_frame_of_ratio`, which this module
does not import. The paper proves `eq:dilationmoment` for the finite alphabets `J^{(n)}` with
polynomial weights and passes to the limit in the alphabet. `Row9DilatedMomentHypothesis`
states the moment bounds directly for the limiting kernel `J`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.FreeProb.Row9DilatedFaceBridge

open MeasureTheory Filter Topology TopologicalSpace Set
open Paley.FreeProb Paley.Tree Paley.FreeProb.FiveFaceCliqueBridge
open Paley.FreeProb.CliqueFrameArithmeticBridge
open scoped Matrix ENNReal

/-! ## Section 1: the cubic-fiber kernel on the line -/

section Kernel

open Barycentric CubicFiber

/-- The extreme root of the cubic fiber of `t` selected by `b`: the right root for `true` and
the left root for `false`. -/
def fiberRoot (b : Bool) (t : Domain 2) : ℝ :=
  if b then (rightRoot (fiberValue t)).val else (leftRoot (fiberValue t)).val

/-- The mass that `CubicFiber.J t` puts on `fiberRoot b t`. -/
def fiberMass (b : Bool) (t : Domain 2) : ℝ :=
  if b then mass t else mass (reflect t)

theorem fiberRoot_mem_twoComp (b : Bool) (t : Domain 2) : fiberRoot b t ∈ twoCompSet := by
  cases b
  · exact (leftRoot (fiberValue t)).property
  · exact (rightRoot (fiberValue t)).property

theorem twoCompSet_subset_Icc : twoCompSet ⊆ Icc (-2 : ℝ) 2 := by
  rintro x (hx | hx)
  · exact ⟨hx.1, by linarith [hx.2]⟩
  · exact ⟨by linarith [hx.1], hx.2⟩

theorem fiberRoot_mem_Icc (b : Bool) (t : Domain 2) : fiberRoot b t ∈ Icc (-2 : ℝ) 2 :=
  twoCompSet_subset_Icc (fiberRoot_mem_twoComp b t)

theorem fiberMass_nonneg (b : Bool) (t : Domain 2) : 0 ≤ fiberMass b t := by
  cases b <;> exact mass_nonneg _

theorem sum_fiberMass (t : Domain 2) : ∑ b, fiberMass b t = 1 := by
  rw [Fintype.sum_bool]
  change mass t + mass (reflect t) = 1
  rw [add_comm, mass_sum]

theorem fiberMass_le_one (b : Bool) (t : Domain 2) : fiberMass b t ≤ 1 := by
  have h := sum_fiberMass t
  rw [Fintype.sum_bool] at h
  cases b <;> linarith [fiberMass_nonneg true t, fiberMass_nonneg false t]

/-- The barycenter of `J t` is `t`. -/
theorem sum_fiberMass_mul_fiberRoot (t : Domain 2) :
    ∑ b, fiberMass b t * fiberRoot b t = t.val := by
  rw [Fintype.sum_bool]
  change mass t * (rightRoot (fiberValue t)).val +
    mass (reflect t) * (leftRoot (fiberValue t)).val = t.val
  rw [add_comm]
  exact mass_coord t

theorem continuous_fiberValue : Continuous (fiberValue : Domain 2 → Domain 2) := by
  unfold fiberValue
  simp_rw [cubicW_eval]
  fun_prop

theorem continuous_reflect : Continuous (reflect : Domain 2 → Domain 2) := by
  unfold Barycentric.reflect
  fun_prop

theorem continuous_leftRootVal :
    Continuous fun t : Domain 2 => (leftRoot (fiberValue t)).val :=
  continuous_subtypeVal.comp (left_continuous.comp continuous_fiberValue)

theorem continuous_rightRootVal :
    Continuous fun t : Domain 2 => (rightRoot (fiberValue t)).val :=
  continuous_subtypeVal.comp (right_continuous.comp continuous_fiberValue)

theorem continuous_mass : Continuous (mass : Domain 2 → ℝ) :=
  (continuous_subtypeVal.sub continuous_leftRootVal).div
    (continuous_rightRootVal.sub continuous_leftRootVal)
    fun _ => (sub_pos.mpr (separated _)).ne'

theorem continuous_fiberRoot (b : Bool) : Continuous (fiberRoot b) := by
  cases b
  · exact continuous_leftRootVal
  · exact continuous_rightRootVal

theorem continuous_fiberMass (b : Bool) : Continuous (fiberMass b) := by
  cases b
  · exact continuous_mass.comp continuous_reflect
  · exact continuous_mass

/-- The cubic-fiber average `(J a)(x) = ∫ a dJ_x` of a vertex function `a`, with `x` clipped to
`[-2, 2]`. This is the image `Φ_p(a(Z)) = (J a)(V)` of the vertex letter under the dilation of
`lem:lift`. -/
def dilate (a : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ b, fiberMass b (Realization.clip x) * a (fiberRoot b (Realization.clip x))

theorem dilate_eq_integral_J (a : ℝ → ℝ) (x : ℝ) :
    dilate a x = ∫ y : TwoComp, a y.val ∂J (Realization.clip x) := by
  rw [integral_J, dilate, Fintype.sum_bool, add_comm]
  rfl

theorem continuous_dilate {a : ℝ → ℝ} (ha : ContinuousOn a (Icc (-2 : ℝ) 2)) :
    Continuous (dilate a) := by
  unfold dilate
  refine continuous_finsetSum _ fun b _ => ?_
  exact ((continuous_fiberMass b).comp Realization.clip_cont).mul
    (ha.comp_continuous ((continuous_fiberRoot b).comp Realization.clip_cont)
      fun x => fiberRoot_mem_Icc b _)

theorem continuousOn_dilate {a : ℝ → ℝ} (ha : ContinuousOn a (Icc (-2 : ℝ) 2)) :
    ContinuousOn (dilate a) (Icc (-2 : ℝ) 2) :=
  (continuous_dilate ha).continuousOn

theorem dilate_one : dilate 1 = 1 := by
  funext x
  simp only [dilate, Pi.one_apply, mul_one, sum_fiberMass]

theorem dilate_id_apply (x : ℝ) : dilate id x = (Realization.clip x).val :=
  sum_fiberMass_mul_fiberRoot _

theorem dilate_id_of_mem {x : ℝ} (hx : x ∈ Icc (-2 : ℝ) 2) : dilate (fun y => y) x = x := by
  rw [show (fun y : ℝ => y) = id from rfl, dilate_id_apply, Realization.clip_eq hx]

/-- A vertex function vanishing on the support `{1 ≤ |t| ≤ 2}` of the fibers has zero
dilation. -/
theorem dilate_eq_zero_of_eqOn_twoComp {a : ℝ → ℝ} (h0 : ∀ t ∈ twoCompSet, a t = 0) :
    dilate a = 0 := by
  funext x
  simp only [dilate, h0 _ (fiberRoot_mem_twoComp _ _), mul_zero, Finset.sum_const_zero,
    Pi.zero_apply]

end Kernel

/-! ## Section 2: the lifted five-face law `Z_i ∼ J_{V_i}` -/

section LiftedLaw

/-- The point of `([-2, -1] ∪ [1, 2])^5` selected by the root choices `s` above the faces `v`. -/
def liftMap (s : Fin 5 → Bool) (v : Fin 5 → ℝ) : Fin 5 → ℝ :=
  fun i => fiberRoot (s i) (Realization.clip (v i))

/-- The conditional probability of the root choices `s` given the faces `v`, for independent
lifts `Z_i ∼ J_{V_i}`. -/
def liftWeight (s : Fin 5 → Bool) (v : Fin 5 → ℝ) : ℝ :=
  ∏ i, fiberMass (s i) (Realization.clip (v i))

theorem continuous_liftMap (s : Fin 5 → Bool) : Continuous (liftMap s) :=
  continuous_pi fun i =>
    (continuous_fiberRoot (s i)).comp (Realization.clip_cont.comp (continuous_apply i))

theorem continuous_liftWeight (s : Fin 5 → Bool) : Continuous (liftWeight s) :=
  continuous_finsetProd _ fun i _ =>
    (continuous_fiberMass (s i)).comp (Realization.clip_cont.comp (continuous_apply i))

theorem liftMap_mem_twoComp (s : Fin 5 → Bool) (v : Fin 5 → ℝ) (i : Fin 5) :
    liftMap s v i ∈ twoCompSet := fiberRoot_mem_twoComp _ _

theorem liftMap_mem_cube2 (s : Fin 5 → Bool) (v : Fin 5 → ℝ) : liftMap s v ∈ cube2 :=
  fun _ _ => fiberRoot_mem_Icc _ _

theorem liftWeight_nonneg (s : Fin 5 → Bool) (v : Fin 5 → ℝ) : 0 ≤ liftWeight s v :=
  Finset.prod_nonneg fun _ _ => fiberMass_nonneg _ _

theorem liftWeight_le_one (s : Fin 5 → Bool) (v : Fin 5 → ℝ) : liftWeight s v ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => fiberMass_nonneg _ _) fun _ _ => fiberMass_le_one _ _

/-- Expanding a product of fiber averages over the `2^5` root choices. -/
theorem sum_liftWeight_mul_prod (G : Fin 5 → ℝ → ℝ) (v : Fin 5 → ℝ) :
    ∑ s, liftWeight s v * ∏ i, G i (liftMap s v i) = ∏ i, dilate (G i) (v i) := by
  simp only [liftWeight, liftMap, dilate, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i b =>
    fiberMass b (Realization.clip (v i)) * G i (fiberRoot b (Realization.clip (v i)))).symm

theorem sum_liftWeight (v : Fin 5 → ℝ) : ∑ s, liftWeight s v = 1 := by
  simpa [dilate_one] using sum_liftWeight_mul_prod (fun _ => 1) v

/-- The weight `liftWeight s` as a bounded continuous function. -/
def liftWeightBCF (s : Fin 5 → Bool) : BoundedContinuousFunction (Fin 5 → ℝ) ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (liftWeight s) (continuous_liftWeight s) 1
    fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (liftWeight_nonneg s v)]
      exact liftWeight_le_one s v

/-- The lifted five-face law `ν̃` of `thm:faces`: given faces `V ∼ ν`, draw `Z_0, …, Z_4`
independently from the cubic-fiber kernels `J_{V_i}`. As a measure it is the finite mixture
`∑_s (liftWeight s · ν) ∘ (liftMap s)⁻¹` over the root choices `s`. -/
def liftedFiveFaceLaw (ν : Measure (Fin 5 → ℝ)) : Measure (Fin 5 → ℝ) :=
  ∑ s : Fin 5 → Bool, (ν.withDensity fun v => ENNReal.ofReal (liftWeight s v)).map (liftMap s)

theorem isFiniteMeasure_withDensity_liftWeight (ν : Measure (Fin 5 → ℝ)) [IsFiniteMeasure ν]
    (s : Fin 5 → Bool) :
    IsFiniteMeasure (ν.withDensity fun v => ENNReal.ofReal (liftWeight s v)) :=
  isFiniteMeasure_withDensity_ofReal ((liftWeightBCF s).integrable ν).hasFiniteIntegral

/-- The lifted law lives on `([-2, -1] ∪ [1, 2])^5`. -/
theorem liftedFiveFaceLaw_ae_mem_twoComp (ν : Measure (Fin 5 → ℝ)) :
    ∀ᵐ z ∂liftedFiveFaceLaw ν, ∀ i, z i ∈ twoCompSet := by
  have hc : MeasurableSet {z : Fin 5 → ℝ | ∀ i, z i ∈ twoCompSet} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      measurable_pi_apply i (measurableSet_Icc.union measurableSet_Icc)
  rw [ae_iff, liftedFiveFaceLaw, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  have hc' : MeasurableSet {z : Fin 5 → ℝ | ¬∀ i, z i ∈ twoCompSet} := hc.compl
  rw [Measure.map_apply (continuous_liftMap s).measurable hc']
  have : liftMap s ⁻¹' {z : Fin 5 → ℝ | ¬∀ i, z i ∈ twoCompSet} = ∅ := by
    ext v
    simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false,
      not_not]
    exact fun i => fiberRoot_mem_twoComp _ _
  rw [this, measure_empty]

theorem liftedFiveFaceLaw_ae_mem (ν : Measure (Fin 5 → ℝ)) :
    ∀ᵐ z ∂liftedFiveFaceLaw ν, ∀ i, z i ∈ Icc (-2 : ℝ) 2 := by
  filter_upwards [liftedFiveFaceLaw_ae_mem_twoComp ν] with z hz i
  exact twoCompSet_subset_Icc (hz i)

instance (ν : Measure (Fin 5 → ℝ)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (liftedFiveFaceLaw ν) := by
  constructor
  rw [liftedFiveFaceLaw, FunLike.coe_sum, Finset.sum_apply]
  simp_rw [Measure.map_apply (continuous_liftMap _).measurable MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← lintegral_finsetSum _ fun s _ => (continuous_liftWeight s).measurable.ennreal_ofReal]
  have h : ∀ v, ∑ s, ENNReal.ofReal (liftWeight s v) = 1 := fun v => by
    rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => liftWeight_nonneg s v, sum_liftWeight,
      ENNReal.ofReal_one]
  simp_rw [h, lintegral_const, measure_univ, one_mul]

/-- Integrals against the lifted law of functions continuous on `[-2, 2]^5`: average over the
root choices given the faces, then integrate the faces. -/
theorem integral_liftedFiveFaceLaw (ν : Measure (Fin 5 → ℝ)) [IsFiniteMeasure ν]
    {φ : (Fin 5 → ℝ) → ℝ} (hφ : ContinuousOn φ cube2) :
    ∫ z, φ z ∂liftedFiveFaceLaw ν = ∫ v, ∑ s, liftWeight s v * φ (liftMap s v) ∂ν := by
  have := isFiniteMeasure_withDensity_liftWeight ν
  set ψ := extendOnCube2 φ hφ with hψ
  have hψΨ (s : Fin 5 → Bool) (v : Fin 5 → ℝ) : ψ (liftMap s v) = φ (liftMap s v) := by
    rw [hψ, extendOnCube2_apply, clamp5_eq_self fun i => liftMap_mem_cube2 s v i (mem_univ i)]
  rw [← integral_extendOnCube2_eq (liftedFiveFaceLaw_ae_mem ν) φ hφ, liftedFiveFaceLaw,
    integral_finsetSum_measure fun s _ => ψ.integrable _]
  rw [integral_finsetSum _ fun s _ => ?_]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [integral_map (continuous_liftMap s).aemeasurable ψ.continuous.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul
        (continuous_liftWeight s).measurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [ENNReal.toReal_ofReal (liftWeight_nonneg s v), smul_eq_mul, hψΨ]
  · refine ((liftWeightBCF s * ψ.compContinuous ⟨liftMap s, continuous_liftMap s⟩).integrable
      ν).congr (ae_of_all _ fun v => ?_)
    simp [liftWeightBCF, hψΨ]

/-- Product tests: `E[∏ G_i(Z_i)] = E[∏ (J G_i)(V_i)]`. -/
theorem integral_liftedFiveFaceLaw_prod (ν : Measure (Fin 5 → ℝ)) [IsFiniteMeasure ν]
    (G : Fin 5 → ℝ → ℝ) (hG : ∀ i, ContinuousOn (G i) (Icc (-2 : ℝ) 2)) :
    ∫ z, ∏ i, G i (z i) ∂liftedFiveFaceLaw ν = ∫ v, ∏ i, dilate (G i) (v i) ∂ν := by
  have hφ : ContinuousOn (fun z : Fin 5 → ℝ => ∏ i, G i (z i)) cube2 :=
    continuousOn_finsetProd _ fun i _ =>
      (hG i).comp (continuous_apply i).continuousOn fun _ hz => hz i (mem_univ i)
  rw [integral_liftedFiveFaceLaw ν hφ]
  simp_rw [sum_liftWeight_mul_prod]

end LiftedLaw

/-! ## Section 3: lifted face identities, exchangeability and the clique face law -/

section LiftedFaces

/-- The coordinate test equal to `A` in coordinate `i` and to `1` elsewhere. -/
def sel (i : Fin 5) (A : ℝ → ℝ) (l : Fin 5) : ℝ → ℝ := if l = i then A else 1

theorem prod_sel (i : Fin 5) (A : ℝ → ℝ) (z : Fin 5 → ℝ) :
    ∏ l, sel i A l (z l) = A (z i) := by
  rw [Finset.prod_eq_single i (fun l _ hl => by simp [sel, hl]) (by simp)]
  simp [sel]

theorem continuousOn_sel (i : Fin 5) {A : ℝ → ℝ} (hA : ContinuousOn A (Icc (-2 : ℝ) 2))
    (l : Fin 5) : ContinuousOn (sel i A l) (Icc (-2 : ℝ) 2) := by
  unfold sel
  split_ifs
  exacts [hA, continuousOn_const]

theorem dilate_sel_three {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (A B C : ℝ → ℝ) (l : Fin 5) :
    dilate (sel i A l * sel j B l * sel k C l) =
      sel i (dilate A) l * sel j (dilate B) l * sel k (dilate C) l := by
  by_cases hi : l = i
  · subst hi
    simp [sel, hij, hik]
  · by_cases hj : l = j
    · subst hj
      simp [sel, hi, hjk]
    · by_cases hk : l = k
      · subst hk
        simp [sel, hi, hj]
      · simp [sel, hi, hj, hk, dilate_one]

theorem exists_third (i j : Fin 5) : ∃ k : Fin 5, i ≠ k ∧ j ≠ k := by
  revert i j
  decide

variable (ν : Measure (Fin 5 → ℝ)) [IsFiniteMeasure ν]

/-- Three-point tests: `E[A(Z_i) B(Z_j) C(Z_k)] = E[(J A)(V_i) (J B)(V_j) (J C)(V_k)]`. -/
theorem integral_lifted_triple {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {A B C : ℝ → ℝ} (hA : ContinuousOn A (Icc (-2 : ℝ) 2))
    (hB : ContinuousOn B (Icc (-2 : ℝ) 2)) (hC : ContinuousOn C (Icc (-2 : ℝ) 2)) :
    ∫ z, A (z i) * B (z j) * C (z k) ∂liftedFiveFaceLaw ν =
      ∫ v, dilate A (v i) * dilate B (v j) * dilate C (v k) ∂ν := by
  have h := integral_liftedFiveFaceLaw_prod ν (fun l => sel i A l * sel j B l * sel k C l)
    fun l => ((continuousOn_sel i hA l).mul (continuousOn_sel j hB l)).mul
      (continuousOn_sel k hC l)
  simp only [dilate_sel_three hij hik hjk, Pi.mul_apply, Finset.prod_mul_distrib,
    prod_sel] at h
  exact h

/-- Pair tests: `E[A(Z_i) B(Z_j)] = E[(J A)(V_i) (J B)(V_j)]`. -/
theorem integral_lifted_pair {i j : Fin 5} (hij : i ≠ j) {A B : ℝ → ℝ}
    (hA : ContinuousOn A (Icc (-2 : ℝ) 2)) (hB : ContinuousOn B (Icc (-2 : ℝ) 2)) :
    ∫ z, A (z i) * B (z j) ∂liftedFiveFaceLaw ν =
      ∫ v, dilate A (v i) * dilate B (v j) ∂ν := by
  obtain ⟨k, hik, hjk⟩ := exists_third i j
  have h := integral_lifted_triple ν hij hik hjk hA hB (C := 1) continuousOn_const
  simpa [dilate_one] using h

/-- One-point tests: `E[A(Z_i)] = E[(J A)(V_i)]`. -/
theorem integral_lifted_coord (i : Fin 5) {A : ℝ → ℝ} (hA : ContinuousOn A (Icc (-2 : ℝ) 2)) :
    ∫ z, A (z i) ∂liftedFiveFaceLaw ν = ∫ v, dilate A (v i) ∂ν := by
  obtain ⟨j, hij, -⟩ := exists_third i i
  have h := integral_lifted_pair ν hij hA (B := 1) continuousOn_const
  simpa [dilate_one] using h

/-- Pair positivity is preserved: `E[a(Z_0) a(Z_1)] = E[(J a)(V_0) (J a)(V_1)]`. -/
theorem integral_lifted_pair_self {a : ℝ → ℝ} (ha : ContinuousOn a (Icc (-2 : ℝ) 2)) :
    ∫ z, a (z 0) * a (z 1) ∂liftedFiveFaceLaw ν =
      ∫ v, dilate a (v 0) * dilate a (v 1) ∂ν :=
  integral_lifted_pair ν (by decide) ha ha

variable {ν}

/-- Faces supported on `[-2, 2]^5` keep their means: `E[Z_i] = E[V_i]`, because `J_t` has
barycenter `t`. -/
theorem integral_lifted_coord_id (hs : ∀ᵐ v ∂ν, ∀ i, v i ∈ Icc (-2 : ℝ) 2) (i : Fin 5) :
    ∫ z, z i ∂liftedFiveFaceLaw ν = ∫ v, v i ∂ν := by
  rw [integral_lifted_coord ν i (A := fun x => x) (continuousOn_id' _)]
  refine integral_congr_ae ?_
  filter_upwards [hs] with v hv
  exact dilate_id_of_mem (hv i)

/-- The marked tests: `E[a(Z_0) b(Z_1) Z_2] = E[(J a)(V_0) (J b)(V_1) V_2]`. -/
theorem integral_lifted_marked (hs : ∀ᵐ v ∂ν, ∀ i, v i ∈ Icc (-2 : ℝ) 2) {a b : ℝ → ℝ}
    (ha : ContinuousOn a (Icc (-2 : ℝ) 2)) (hb : ContinuousOn b (Icc (-2 : ℝ) 2)) :
    ∫ z, a (z 0) * b (z 1) * z 2 ∂liftedFiveFaceLaw ν =
      ∫ v, dilate a (v 0) * dilate b (v 1) * v 2 ∂ν := by
  have h := integral_lifted_triple ν (i := 0) (j := 1) (k := 2) (by decide) (by decide)
    (by decide) ha hb (C := fun x => x) (continuousOn_id' _)
  rw [h]
  refine integral_congr_ae ?_
  filter_upwards [hs] with v hv
  rw [dilate_id_of_mem (hv 2)]

/-- Integrals of the coordinate marginals of a law on `[-2, 2]^5`, for tests continuous on
`[-2, 2]`. -/
theorem integral_map_coord_of_continuousOn {ν : Measure (Fin 5 → ℝ)}
    (hs : ∀ᵐ z ∂ν, ∀ i, z i ∈ Icc (-2 : ℝ) 2) {a : ℝ → ℝ}
    (ha : ContinuousOn a (Icc (-2 : ℝ) 2)) (i : Fin 5) :
    ∫ x, a x ∂(ν.map fun z => z i) = ∫ z, a (z i) ∂ν := by
  have hsm : ∀ᵐ x ∂(ν.map fun z => z i), x ∈ Icc (-2 : ℝ) 2 := by
    refine (ae_map_iff (measurable_pi_apply i : Measurable fun z : Fin 5 → ℝ => z i).aemeasurable
      (p := fun x : ℝ => x ∈ Icc (-2 : ℝ) 2)
      (by exact (measurableSet_Icc : MeasurableSet (Icc (-2 : ℝ) 2)))).mpr ?_
    filter_upwards [hs] with z hz using hz i
  rw [← integral_extendOnIcc2_eq hsm a ha, integral_map (measurable_pi_apply i).aemeasurable
    (extendOnIcc2 a ha).continuous.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [hs] with z hz
  rw [extendOnIcc2_apply, clamp2_eq_self (hz i)]

/-- The lifted one-face law `μ̃`, the law of `Z_0`. -/
def liftedOneFaceLaw (ν : Measure (Fin 5 → ℝ)) : Measure ℝ :=
  (liftedFiveFaceLaw ν).map fun z => z 0

instance (ν : Measure (Fin 5 → ℝ)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (liftedOneFaceLaw ν) :=
  isProbabilityMeasure_marginal0 _

theorem liftedOneFaceLaw_ae_mem_twoComp (ν : Measure (Fin 5 → ℝ)) :
    ∀ᵐ x ∂liftedOneFaceLaw ν, x ∈ twoCompSet := by
  refine (ae_map_iff (measurable_pi_apply 0 : Measurable fun z : Fin 5 → ℝ => z 0).aemeasurable
    (p := fun x : ℝ => x ∈ twoCompSet)
    (by exact (measurableSet_Icc.union measurableSet_Icc :
      MeasurableSet twoCompSet))).mpr ?_
  filter_upwards [liftedFiveFaceLaw_ae_mem_twoComp ν] with z hz using hz 0

theorem integral_liftedOneFaceLaw (ν : Measure (Fin 5 → ℝ)) [IsFiniteMeasure ν] {a : ℝ → ℝ}
    (ha : ContinuousOn a (Icc (-2 : ℝ) 2)) :
    ∫ x, a x ∂liftedOneFaceLaw ν = ∫ v, dilate a (v 0) ∂ν := by
  rw [liftedOneFaceLaw, integral_map_coord_of_continuousOn (liftedFiveFaceLaw_ae_mem ν) ha 0,
    integral_lifted_coord ν 0 ha]

/-- The lifted faces are exchangeable with positive pair correlations whenever the faces are:
`Tree.ExchangeableFaces μ ν` gives `Tree.ExchangeableFaces μ̃ ν̃`. -/
theorem exchangeableFaces_lifted {μ : Measure ℝ} (faces : ExchangeableFaces μ ν) :
    ExchangeableFaces (liftedOneFaceLaw ν) (liftedFiveFaceLaw ν) where
  support := liftedFiveFaceLaw_ae_mem ν
  marginal a ha i := by
    rw [integral_liftedOneFaceLaw ν ha, integral_lifted_coord ν i ha,
      faces.marginal _ (continuousOn_dilate ha) i, faces.marginal _ (continuousOn_dilate ha) 0]
  pair a b ha hb i j hij := by
    rw [integral_lifted_pair ν hij ha hb, integral_lifted_pair ν (by decide) ha hb]
    exact faces.pair _ _ (continuousOn_dilate ha) (continuousOn_dilate hb) i j hij
  triple f hf i j k hij hik hjk := by
    have h1 := integral_lifted_triple ν hij hik hjk (A := fun x => x) (continuousOn_id' _) hf hf
    rw [h1, integral_lifted_marked faces.support hf hf]
    calc ∫ v, dilate (fun x => x) (v i) * dilate f (v j) * dilate f (v k) ∂ν
        = ∫ v, v i * dilate f (v j) * dilate f (v k) ∂ν := by
          refine integral_congr_ae ?_
          filter_upwards [faces.support] with v hv
          rw [dilate_id_of_mem (hv i)]
      _ = _ := faces.triple _ (continuousOn_dilate hf) i j k hij hik hjk
  pair_nonneg a ha := by
    rw [integral_lifted_pair_self ν ha]
    exact faces.pair_nonneg _ (continuousOn_dilate ha)

/-- The lifted one-face law keeps the support and the mean bound of `lem:mu`:
`Tree.CliqueFaceLaw μ c` gives `Tree.CliqueFaceLaw μ̃ c`. -/
theorem cliqueFaceLaw_lifted [IsProbabilityMeasure ν] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {c : ℝ}
    (law : CliqueFaceLaw μ c) (faces : ExchangeableFaces μ ν) :
    CliqueFaceLaw (liftedOneFaceLaw ν) c where
  positive := law.positive
  support := by
    filter_upwards [liftedOneFaceLaw_ae_mem_twoComp ν] with x hx
    exact twoCompSet_subset_Icc hx
  mean := by
    rw [integral_liftedOneFaceLaw ν (a := fun x => x) (continuousOn_id' _)]
    calc c ≤ ∫ x, x ∂μ := law.mean
      _ = ∫ v, v 0 ∂ν := (faces.marginal (fun x => x) (continuousOn_id' _) 0).symm
      _ = _ := by
        refine integral_congr_ae ?_
        filter_upwards [faces.support] with v hv
        rw [dilate_id_of_mem (hv 0)]

end LiftedFaces

/-! ## Section 4: the dilated frame matching interface -/

section DilatedMatching

/-- Clique-frame matching through the dilation `Φ_p` of `lem:lift`. The vertex letter `a(Z)` of
the comparison space is matched with the dilated clique-frame trace `τ_p(F_p (J a)(V))`, not
with the undilated `τ_p(F_p a(V))` of `FiveFaceCliqueBridge.CliqueFrameMatching`, and likewise
for the edge and marked-pair tests. -/
structure DilatedCliqueFrameMatching {P H : Type*} [AddCommGroup P] [Module ℝ P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (seq : PrimeCliqueSeq) (F : MatrixFrames P) (L : P →ₗ[ℝ] (H →L[ℝ] H))
    (Z : VertexAlgebra →ₐ[ℝ] (H →L[ℝ] H)) (X B₀ B : H →L[ℝ] H)
    (β₀ β₁ : ℝ) : Prop where
  vertex : ∀ (a : ℝ → ℝ) (ha : ContinuousOn a (Icc (-2 : ℝ) 2)),
    ∃ x : P, L x = Z (vertexFn a ha) ∧
      Tendsto (fun k => F.sample (seq.p k) x - seq.vertexTrace k (dilate a)) atTop (𝓝 0)
  edge : ∀ (a b : ℝ → ℝ) (ha : ContinuousOn a (Icc (-2 : ℝ) 2))
    (hb : ContinuousOn b (Icc (-2 : ℝ) 2)),
    ∃ x : P, L x = Z (vertexFn a ha) * X * Z (vertexFn b hb) ∧
      Tendsto (fun k => F.sample (seq.p k) x - seq.edgeTrace k (dilate a) (dilate b)) atTop
        (𝓝 0)
  marked₀ : ∀ (a b : ℝ → ℝ) (ha : ContinuousOn a (Icc (-2 : ℝ) 2))
    (hb : ContinuousOn b (Icc (-2 : ℝ) 2)),
    ∃ x : P, L x = Z (vertexFn a ha) * B₀ * Z (vertexFn b hb) ∧
      Tendsto (fun k => F.sample (seq.p k) x - seq.markedTrace k β₀ (dilate a) (dilate b))
        atTop (𝓝 0)
  marked₁ : ∀ (a b : ℝ → ℝ) (ha : ContinuousOn a (Icc (-2 : ℝ) 2))
    (hb : ContinuousOn b (Icc (-2 : ℝ) 2)),
    ∃ x : P, L x = Z (vertexFn a ha) * B * Z (vertexFn b hb) ∧
      Tendsto (fun k => F.sample (seq.p k) x - seq.markedTrace k β₁ (dilate a) (dilate b))
        atTop (𝓝 0)

/-- The dilated vertex trace of a vertex function vanishing on `{1 ≤ |t| ≤ 2}` is identically
zero, as is its lifted one-face integral. So the dilated vertex clause is consistent with
`Z (vertexFn a) = 0` on the cubic comparison space whatever mass the faces put on `(-1, 1)`,
unlike the undilated clause (`CliqueFrameSecondMoment`, Section 5). -/
theorem vertexTrace_dilate_eq_zero (seq : PrimeCliqueSeq) {a : ℝ → ℝ}
    (h0 : ∀ t ∈ twoCompSet, a t = 0) (k : ℕ) : seq.vertexTrace k (dilate a) = 0 := by
  rw [seq.vertexTrace_eq, dilate_eq_zero_of_eqOn_twoComp h0]
  simp

theorem integral_liftedOneFaceLaw_eq_zero (ν : Measure (Fin 5 → ℝ)) {a : ℝ → ℝ}
    (h0 : ∀ t ∈ twoCompSet, a t = 0) : ∫ x, a x ∂liftedOneFaceLaw ν = 0 := by
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [liftedOneFaceLaw_ae_mem_twoComp ν] with x hx
  exact h0 x hx

variable {P H : Type*} [AddCommGroup P] [Module ℝ P] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- `DilatedCliqueFrameMatching` gives the scalar face limits of the lifted laws `μ̃, ν̃`. -/
theorem faceLimits_of_dilatedCliqueFrameMatching (seq : PrimeCliqueSeq)
    {ν : Measure (Fin 5 → ℝ)} [IsProbabilityMeasure ν] (hν : seq.WeaklyConvergesTo ν) {c : ℝ}
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c))
    {F : MatrixFrames P} {L : P →ₗ[ℝ] (H →L[ℝ] H)}
    {Z : VertexAlgebra →ₐ[ℝ] (H →L[ℝ] H)} {X B₀ B : H →L[ℝ] H} {β₀ β₁ : ℝ}
    (hmatch : DilatedCliqueFrameMatching seq F L Z X B₀ B β₀ β₁) :
    F.FaceLimits (Filter.map seq.p atTop) L (liftedOneFaceLaw ν) (liftedFiveFaceLaw ν) c
      Z X B₀ B where
  vertex a ha := by
    have : IsProbabilityMeasure (ν.map fun v => v 0) := isProbabilityMeasure_marginal0 ν
    obtain ⟨x, hx, hdiff⟩ := hmatch.vertex a ha
    refine ⟨x, hx, tendsto_map'_iff.mpr ?_⟩
    have hlim := seq.tendsto_vertexTrace hν (integral_marginal0_bcf ν) (continuousOn_dilate ha)
    rw [integral_map_coord_of_continuousOn (limit_fiveFace_support seq hν)
      (continuousOn_dilate ha) 0, ← integral_liftedOneFaceLaw ν ha] at hlim
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using hdiff.add hlim
  edge a b ha hb := by
    obtain ⟨x, hx, hdiff⟩ := hmatch.edge a b ha hb
    refine ⟨x, hx, tendsto_map'_iff.mpr ?_⟩
    have hlim := seq.tendsto_edgeTrace hν hratio (continuousOn_dilate ha) (continuousOn_dilate hb)
    rw [← integral_lifted_pair ν (by decide) ha hb] at hlim
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using hdiff.add hlim
  marked Y hY a b ha hb := by
    have hm (β : ℝ) := seq.tendsto_markedTrace hν hratio β (continuousOn_dilate ha)
      (continuousOn_dilate hb)
    simp only [← integral_lifted_marked (limit_fiveFace_support seq hν) ha hb] at hm
    rcases hY with rfl | rfl
    · obtain ⟨x, hx, hdiff⟩ := hmatch.marked₀ a b ha hb
      refine ⟨x, hx, tendsto_map'_iff.mpr ?_⟩
      simpa only [Function.comp_def, sub_add_cancel, zero_add] using hdiff.add (hm β₀)
    · obtain ⟨x, hx, hdiff⟩ := hmatch.marked₁ a b ha hb
      refine ⟨x, hx, tendsto_map'_iff.mpr ?_⟩
      simpa only [Function.comp_def, sub_add_cancel, zero_add] using hdiff.add (hm β₁)

/-- A positive state with the face identities of `thm:faces` for the lifted laws, from moment
bounds and `DilatedCliqueFrameMatching`. -/
theorem exists_state_with_lifted_face_identities (seq : PrimeCliqueSeq)
    {ν : Measure (Fin 5 → ℝ)} [IsProbabilityMeasure ν] (hν : seq.WeaklyConvergesTo ν) {c : ℝ}
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c))
    {F : MatrixFrames P} {l : Filter ℕ} {u : P} {L : P →ₗ[ℝ] (H →L[ℝ] H)}
    [SeparableSpace (LinearMap.range L)]
    (hM : F.MomentBounds l u L) (hl : l ≤ atTop) (hp : Tendsto seq.p atTop l)
    {Z : VertexAlgebra →ₐ[ℝ] (H →L[ℝ] H)} {X B₀ B : H →L[ℝ] H} {β₀ β₁ : ℝ}
    (hmatch : DilatedCliqueFrameMatching seq F L Z X B₀ B β₀ β₁) :
    ∃ ρ : (H →L[ℝ] H) →L[ℝ] ℝ, ρ 1 = 1 ∧ ‖ρ‖ ≤ 1 ∧
      (∀ T : H →L[ℝ] H, PosOp T → 0 ≤ ρ T) ∧
      FaceIdentities (liftedOneFaceLaw ν) (liftedFiveFaceLaw ν) c ρ.toLinearMap Z X B₀ B := by
  obtain ⟨σ, ρ, hσ, hu, hn, hpos, ht⟩ := MatrixFrames.exists_subseq_state_of_frames hM hl hp
  have hfl := faceLimits_of_dilatedCliqueFrameMatching seq hν hratio hmatch
  have he {T : H →L[ℝ] H} {b : ℝ}
      (hb : F.HasLimit (Filter.map seq.p atTop) L T b) : ρ T = b := by
    obtain ⟨x, rfl, hx⟩ := hb
    exact tendsto_nhds_unique (ht x) ((tendsto_map'_iff.mp hx).comp hσ.tendsto_atTop)
  exact ⟨ρ, hu, hn, hpos, fun a ha => he (hfl.vertex a ha),
    fun a b ha hb => he (hfl.edge a b ha hb),
    fun Y hY a b ha hb => he (hfl.marked Y hY a b ha hb)⟩

open Realization in
/-- Row 9 (`0.65785`) through the dilation: a prime clique sequence of ratio `0.65785` with a
weak-limit five-face law, frames with moment bounds against the cubic comparison space, and
`DilatedCliqueFrameMatching` are contradictory. The contradiction runs on the lifted laws
`μ̃, ν̃`, which are exchangeable, pair-positive and satisfy `CliqueFaceLaw`. -/
theorem row9_contradiction_of_dilated_matching (seq : PrimeCliqueSeq)
    {ν : Measure (Fin 5 → ℝ)} [IsProbabilityMeasure ν] (hν : seq.WeaklyConvergesTo ν)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ))
      atTop (𝓝 (65785 / 100000)))
    {F : MatrixFrames P} {l : Filter ℕ} {u : P}
    {L : P →ₗ[ℝ] (Realization.H cubicLaw →L[ℝ] Realization.H cubicLaw)}
    [SeparableSpace (LinearMap.range L)]
    (hM : F.MomentBounds l u L) (hl : l ≤ atTop) (hp : Tendsto seq.p atTop l)
    {β₀ β₁ : ℝ}
    (hmatch : DilatedCliqueFrameMatching seq F L (Realization.Z cubicLaw)
      (Realization.Xlift cubicLaw) (Realization.B₀lift cubicLaw)
      Realization.weightedB β₀ β₁) : False := by
  have : IsProbabilityMeasure (ν.map (fun v => v 0)) := isProbabilityMeasure_marginal0 ν
  have hfaces := limit_exchangeableFaces seq hν (integral_marginal0_bcf ν)
  have hlaw := limit_cliqueFaceLaw_fourthMoment seq hν (integral_marginal0_bcf ν)
    (by norm_num) hratio
  obtain ⟨ρ, _, _, hpos, hid⟩ :=
    exists_state_with_lifted_face_identities seq hν hratio hM hl hp hmatch
  exact Realization.weighted_two_projections_contradiction (ρ := ρ.toLinearMap) hpos
    (cliqueFaceLaw_lifted hlaw hfaces) (exchangeableFaces_lifted hfaces) hid

end DilatedMatching

/-! ## Section 5: the concrete dilated chart frames -/

section DilatedChart

variable (K : Type*) [Field K] [Fintype K] [DecidableEq K]

/-- The dilated chart: every chart point carries the two extreme roots of its cubic fiber. -/
abbrev DilChart : Type _ := Spectral.localSet K × Bool

/-- Real matrices on the dilated chart. -/
abbrev DilMat : Type _ := Matrix (DilChart K) (DilChart K) ℝ

/-- The vertex value at a chart point, clipped to `[-2, 2]`. -/
def chartClip (x : Spectral.localSet K) : Barycentric.Domain 2 :=
  Realization.clip (Quartet.vertexV K x)

/-- The isometry `W e_x = ∑_b √(m_b(V_x)) e_{(x, b)}` of the chart into the dilated chart. -/
def isoW : Matrix (DilChart K) (Spectral.localSet K) ℝ :=
  fun y x => if y.1 = x then Real.sqrt (fiberMass y.2 (chartClip K x)) else 0

/-- The vertex letter `a(Ẑ)` on the dilated chart: multiplication by `a` at the selected root. -/
def diagLift (a : ℝ → ℝ) : DilMat K :=
  Matrix.diagonal fun y => a (fiberRoot y.2 (chartClip K y.1))

theorem isoW_conj_diagonal (d : DilChart K → ℝ) :
    (isoW K)ᵀ * Matrix.diagonal d * isoW K =
      Matrix.diagonal fun x => ∑ b, fiberMass b (chartClip K x) * d (x, b) := by
  ext x x'
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.diagonal_apply, isoW,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (by simp)]
  by_cases h : x = x'
  · subst h
    simp only [ite_true]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_right_comm, Real.mul_self_sqrt (fiberMass_nonneg _ _)]
  · simp [h]

theorem isoW_transpose_mul_self : (isoW K)ᵀ * isoW K = 1 := by
  have h := isoW_conj_diagonal K fun _ => 1
  simp only [Matrix.diagonal_one, Matrix.mul_one, mul_one, sum_fiberMass] at h
  exact h

/-- `Wᵀ a(Ẑ) W = (J a)(V)`: the dilation of `lem:lift` on vertex letters. -/
theorem isoW_conj_diagLift (a : ℝ → ℝ) :
    (isoW K)ᵀ * diagLift K a * isoW K = diagF K (dilate a) :=
  isoW_conj_diagonal K _

/-- The compression `Φ(A) = Wᵀ A W` of the dilated chart onto the chart. -/
def compress : DilMat K →ₗ[ℝ] ChartMat K where
  toFun A := (isoW K)ᵀ * A * isoW K
  map_add' A B := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' r A := by simp [Matrix.mul_smul, Matrix.smul_mul]

theorem compress_apply (A : DilMat K) : compress K A = (isoW K)ᵀ * A * isoW K := rfl

theorem compress_one : compress K 1 = 1 := by
  rw [compress_apply, Matrix.mul_one, isoW_transpose_mul_self]

theorem compress_transpose (A : DilMat K) : compress K Aᵀ = (compress K A)ᵀ := by
  simp [compress_apply, Matrix.transpose_mul, Matrix.mul_assoc]

theorem compress_posSemidef {A : DilMat K} (hA : A.PosSemidef) : (compress K A).PosSemidef := by
  have h := hA.conjTranspose_mul_mul_same (isoW K)
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h

/-- The Schwarz inequality `Φ(A²) ≥ Φ(A)²` for the compression. -/
theorem compress_schwarz {A : DilMat K} (hA : A.IsHermitian) :
    (compress K (A ^ 2) - compress K A ^ 2).PosSemidef := by
  set W := isoW K
  set P : DilMat K := 1 - W * Wᵀ with hPdef
  have hWW : Wᵀ * W = 1 := isoW_transpose_mul_self K
  have hPt : Pᴴ = P := by
    simp [hPdef, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
  have hPP : Pᴴ * P = P := by
    rw [hPt, hPdef, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc W, ← Matrix.mul_assoc Wᵀ, hWW,
      Matrix.one_mul]
    abel
  have hP : P.PosSemidef := hPP ▸ Matrix.posSemidef_conjTranspose_mul_self P
  have hAt : Aᵀ = A := by
    have h := hA.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have key : compress K (A ^ 2) - compress K A ^ 2 = (A * W)ᴴ * P * (A * W) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hAt]
    simp only [compress_apply, sq, hPdef, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_assoc, W]
  rw [key]
  exact hP.conjTranspose_mul_mul_same _

/-- Letters on the dilated chart: `a ↦ a(Ẑ)`, and `Y ↦ W Y Wᵀ` for `X`, `B_{β₀}`, `B_{β₁}`. -/
def dilLetterMat (β₀ β₁ : ℝ) : ChartLetter → DilMat K :=
  Sum.elim (fun a => diagLift K a.val)
    ![isoW K * Spectral.localX K * (isoW K)ᵀ, isoW K * Quartet.opBb K β₀ * (isoW K)ᵀ,
      isoW K * Quartet.opBb K β₁ * (isoW K)ᵀ]

/-- Evaluation of chart words on the dilated chart, a real algebra homomorphism. -/
def dilWordMat (β₀ β₁ : ℝ) : ChartWord →ₐ[ℝ] DilMat K :=
  FreeAlgebra.lift ℝ (dilLetterMat K β₀ β₁)

variable {K}

@[simp] theorem dilWordMat_vertexWord (β₀ β₁ : ℝ) (a : ℝ → ℝ)
    (ha : ContinuousOn a (Icc (-2 : ℝ) 2)) :
    dilWordMat K β₀ β₁ (vertexWord a ha) = diagLift K a := by
  simp [dilWordMat, vertexWord, dilLetterMat]

@[simp] theorem dilWordMat_edgeLetter (β₀ β₁ : ℝ) :
    dilWordMat K β₀ β₁ edgeLetter = isoW K * Spectral.localX K * (isoW K)ᵀ := by
  simp [dilWordMat, edgeLetter, dilLetterMat]

@[simp] theorem dilWordMat_markedLetter₀ (β₀ β₁ : ℝ) :
    dilWordMat K β₀ β₁ markedLetter₀ = isoW K * Quartet.opBb K β₀ * (isoW K)ᵀ := by
  simp [dilWordMat, markedLetter₀, dilLetterMat]

@[simp] theorem dilWordMat_markedLetter₁ (β₀ β₁ : ℝ) :
    dilWordMat K β₀ β₁ markedLetter₁ = isoW K * Quartet.opBb K β₁ * (isoW K)ᵀ := by
  simp [dilWordMat, markedLetter₁, dilLetterMat]

theorem compress_diagLift (a : ℝ → ℝ) : compress K (diagLift K a) = diagF K (dilate a) :=
  isoW_conj_diagLift K a

/-- Sandwiches compress letter by letter: `Φ(a(Ẑ) (W Y Wᵀ) b(Ẑ)) = (J a)(V) Y (J b)(V)`. -/
theorem compress_sandwich (a b : ℝ → ℝ) (Y : ChartMat K) :
    compress K (diagLift K a * (isoW K * Y * (isoW K)ᵀ) * diagLift K b) =
      diagF K (dilate a) * Y * diagF K (dilate b) := by
  rw [compress_apply, ← isoW_conj_diagLift, ← isoW_conj_diagLift]
  simp only [Matrix.mul_assoc]

/-- A vertex function vanishing on `{1 ≤ |t| ≤ 2}` acts as zero on the dilated chart, as it
does on the cubic comparison space. -/
theorem diagLift_eq_zero_of_eqOn_twoComp {a : ℝ → ℝ} (h0 : ∀ t ∈ twoCompSet, a t = 0) :
    diagLift K a = 0 := by
  simp [diagLift, h0 _ (fiberRoot_mem_twoComp _ _)]

variable (K)

/-- Dilated chart matrices as `Frame.Mat` by the canonical enumeration. -/
def dilToFrame : DilMat K ≃ₐ[ℝ] Frame.Mat (Fintype.card (DilChart K)) :=
  Matrix.reindexAlgEquiv ℝ ℝ (Fintype.equivFin (DilChart K))

/-- The compression as a map of `Frame.Mat`. -/
def frameCompress :
    Frame.Mat (Fintype.card (DilChart K)) →ₗ[ℝ] Frame.Mat (Fintype.card (Spectral.localSet K)) :=
  (toFrameMat K).toLinearMap ∘ₗ compress K ∘ₗ (dilToFrame K).symm.toLinearMap

variable {K}

theorem frameCompress_dilToFrame (A : DilMat K) :
    frameCompress K (dilToFrame K A) = toFrameMat K (compress K A) := by
  simp [frameCompress]

theorem dilToFrame_symm_apply (A : Frame.Mat (Fintype.card (DilChart K))) :
    (dilToFrame K).symm A =
      A.submatrix (Fintype.equivFin (DilChart K)) (Fintype.equivFin (DilChart K)) :=
  rfl

theorem dilToFrame_transpose (A : DilMat K) : dilToFrame K Aᵀ = (dilToFrame K A)ᵀ := by
  simp [dilToFrame]

theorem tau_frameCompress_sample (F : ChartMat K) (M : DilMat K) :
    Frame.τ (toFrameMat K F * frameCompress K (dilToFrame K M)) = normTrace (F * compress K M) :=
  by rw [frameCompress_dilToFrame, tau_toFrameMat_mul]

theorem tau_frameCompress_gram (M : DilMat K) (m : ℕ) :
    Frame.τ (frameCompress K (((dilToFrame K M)ᵀ * dilToFrame K M) ^ m)) =
      normTrace (compress K ((Mᵀ * M) ^ m)) := by
  rw [← dilToFrame_transpose, ← map_mul, ← map_pow, frameCompress_dilToFrame, tau_toFrameMat]

/-- The positive-map conditions of `MatrixFrames.MomentBounds` for the compression. -/
theorem frameCompress_props :
    frameCompress K 1 = 1 ∧
    (∀ A, frameCompress K Aᵀ = (frameCompress K A)ᵀ) ∧
    (∀ A, A.PosSemidef → (frameCompress K A).PosSemidef) ∧
    (∀ A, A.IsHermitian → (frameCompress K (A ^ 2) - (frameCompress K A) ^ 2).PosSemidef) := by
  refine ⟨?_, fun A => ?_, fun A hA => ?_, fun A hA => ?_⟩
  · simp [frameCompress, compress_one]
  · change toFrameMat K (compress K ((dilToFrame K).symm Aᵀ)) =
      (toFrameMat K (compress K ((dilToFrame K).symm A)))ᵀ
    rw [dilToFrame_symm_apply, dilToFrame_symm_apply, ← Matrix.transpose_submatrix,
      compress_transpose, toFrameMat_transpose]
  · simp only [frameCompress, LinearMap.coe_comp, Function.comp_apply,
      AlgEquiv.toLinearMap_apply]
    exact posSemidef_toFrameMat (compress_posSemidef K (by
      rw [dilToFrame_symm_apply]
      exact hA.submatrix _))
  · change (toFrameMat K (compress K ((dilToFrame K).symm (A ^ 2))) -
      toFrameMat K (compress K ((dilToFrame K).symm A)) ^ 2).PosSemidef
    rw [map_pow (dilToFrame K).symm, ← map_pow (toFrameMat K), ← map_sub]
    exact posSemidef_toFrameMat (compress_schwarz K (A := (dilToFrame K).symm A) (by
      rw [dilToFrame_symm_apply]
      exact hA.submatrix _))

end DilatedChart

/-! ## Section 6: the dilated chart frames along a clique sequence, and Row 9 -/

section DilatedFrames

variable (seq : PrimeCliqueSeq)

/-- The dilated chart dimension `2 |D|` at step `k`. -/
def dilDim (k : ℕ) : ℕ :=
  have : Fact (seq.p k).Prime := seq.prime k
  Fintype.card (DilChart (ZMod (seq.p k)))

/-- Evaluation of chart words on the dilated chart at step `k`. -/
def dilWordAt (β₀ β₁ : ℝ) (k : ℕ) : ChartWord →ₐ[ℝ] Frame.Mat (dilDim seq k) :=
  have : Fact (seq.p k).Prime := seq.prime k
  (dilToFrame (ZMod (seq.p k))).toAlgHom.comp (dilWordMat (ZMod (seq.p k)) β₀ β₁)

/-- The compression `Φ_p(A) = Wᵀ A W` at step `k`. -/
def dilCompressAt (k : ℕ) : Frame.Mat (dilDim seq k) →ₗ[ℝ] Frame.Mat (chartDim seq k) :=
  have : Fact (seq.p k).Prime := seq.prime k
  frameCompress (ZMod (seq.p k))

/-- The concrete dilated clique-chart frames: frame `F_k = cliqueFrame (seq.S k)`, the
compression `Φ_p = Wᵀ (·) W` as positive map, and word evaluation on the dilated chart, so that
the sample is `ρ_p(Y) = τ_p(F Φ_p(Y))` as in the proof of `thm:faces`. -/
def dilatedChartFrames (β₀ β₁ : ℝ) : MatrixFrames ChartWord where
  d p := dilDim seq (chartIndex seq p)
  n p := chartDim seq (chartIndex seq p)
  W p := chartFrameAt seq (chartIndex seq p)
  Ψ p := dilCompressAt seq (chartIndex seq p)
  Y p := (dilWordAt seq β₀ β₁ (chartIndex seq p)).toLinearMap

theorem dilatedChartFrames_sample (β₀ β₁ : ℝ) {p k : ℕ} (hk : chartIndex seq p = k)
    [Fact (seq.p k).Prime] (x : ChartWord) :
    (dilatedChartFrames seq β₀ β₁).sample p x =
      normTrace (Spectral.cliqueFrame (seq.S k) *
        compress (ZMod (seq.p k)) (dilWordMat (ZMod (seq.p k)) β₀ β₁ x)) := by
  subst hk
  exact tau_frameCompress_sample _ _

theorem dilatedChartFrames_gram (β₀ β₁ : ℝ) {p k : ℕ} (hk : chartIndex seq p = k)
    (x : ChartWord) (m : ℕ) :
    Frame.τ ((dilatedChartFrames seq β₀ β₁).Ψ p
      ((((dilatedChartFrames seq β₀ β₁).Y p x)ᵀ * (dilatedChartFrames seq β₀ β₁).Y p x) ^ m)) =
      (have : Fact (seq.p k).Prime := seq.prime k
       normTrace (compress (ZMod (seq.p k)) (((dilWordMat (ZMod (seq.p k)) β₀ β₁ x)ᵀ *
         dilWordMat (ZMod (seq.p k)) β₀ β₁ x) ^ m))) := by
  subst hk
  have : Fact (seq.p (chartIndex seq p)).Prime := seq.prime _
  exact tau_frameCompress_gram _ _

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The dilated chart frames satisfy `DilatedCliqueFrameMatching` with every difference
identically zero: `Φ_p(a(Ẑ)) = (J a)(V)` and `Φ_p(a(Ẑ) Ŷ b(Ẑ)) = (J a)(V) Y (J b)(V)`. -/
theorem dilatedChartFrames_matching (hmono : StrictMono seq.p)
    (Z : VertexAlgebra →ₐ[ℝ] (H →L[ℝ] H)) (X B₀ B : H →L[ℝ] H) (β₀ β₁ : ℝ) :
    DilatedCliqueFrameMatching seq (dilatedChartFrames seq β₀ β₁)
      (compWord Z X B₀ B).toLinearMap Z X B₀ B β₀ β₁ where
  vertex a ha := by
    refine ⟨vertexWord a ha, by simp, tendsto_const_nhds.congr fun k => ?_⟩
    have : Fact (seq.p k).Prime := seq.prime k
    rw [dilatedChartFrames_sample seq β₀ β₁ (chartIndex_p seq hmono k), dilWordMat_vertexWord,
      compress_diagLift]
    simp [PrimeCliqueSeq.vertexTrace]
  edge a b ha hb := by
    refine ⟨vertexWord a ha * edgeLetter * vertexWord b hb, by simp,
      tendsto_const_nhds.congr fun k => ?_⟩
    have : Fact (seq.p k).Prime := seq.prime k
    rw [dilatedChartFrames_sample seq β₀ β₁ (chartIndex_p seq hmono k),
      map_mul (dilWordMat (ZMod (seq.p k)) β₀ β₁), map_mul (dilWordMat (ZMod (seq.p k)) β₀ β₁),
      dilWordMat_vertexWord, dilWordMat_vertexWord, dilWordMat_edgeLetter, compress_sandwich]
    simp [PrimeCliqueSeq.edgeTrace, Matrix.mul_assoc]
  marked₀ a b ha hb := by
    refine ⟨vertexWord a ha * markedLetter₀ * vertexWord b hb, by simp,
      tendsto_const_nhds.congr fun k => ?_⟩
    have : Fact (seq.p k).Prime := seq.prime k
    rw [dilatedChartFrames_sample seq β₀ β₁ (chartIndex_p seq hmono k),
      map_mul (dilWordMat (ZMod (seq.p k)) β₀ β₁), map_mul (dilWordMat (ZMod (seq.p k)) β₀ β₁),
      dilWordMat_vertexWord, dilWordMat_vertexWord, dilWordMat_markedLetter₀,
      compress_sandwich]
    simp [PrimeCliqueSeq.markedTrace, Matrix.mul_assoc]
  marked₁ a b ha hb := by
    refine ⟨vertexWord a ha * markedLetter₁ * vertexWord b hb, by simp,
      tendsto_const_nhds.congr fun k => ?_⟩
    have : Fact (seq.p k).Prime := seq.prime k
    rw [dilatedChartFrames_sample seq β₀ β₁ (chartIndex_p seq hmono k),
      map_mul (dilWordMat (ZMod (seq.p k)) β₀ β₁), map_mul (dilWordMat (ZMod (seq.p k)) β₀ β₁),
      dilWordMat_vertexWord, dilWordMat_vertexWord, dilWordMat_markedLetter₁,
      compress_sandwich]
    simp [PrimeCliqueSeq.markedTrace, Matrix.mul_assoc]

/-- The finite-field inputs of `thm:faces` for the dilated chart frames: the frame bound
`τ(F²) = O(log p)` of `lem:frame`, and the moment bounds `eq:dilationmoment` of `lem:lift`,
`τ_p(Φ_p((Y*Y)^{2k})) ≤ ‖Y‖^{4k} + C^{2k}/√p` at `k = ⌊K log log p⌋`, for the limiting
cubic-fiber kernel `J`. -/
structure DilatedChartMomentBounds (L : ChartWord →ₐ[ℝ] (H →L[ℝ] H)) (β₀ β₁ : ℝ) : Prop where
  frame : ∃ C_F : ℝ, ∀ᶠ k in atTop,
    (have : Fact (seq.p k).Prime := seq.prime k
     normTrace (Spectral.cliqueFrame (seq.S k) ^ 2)) ≤ C_F * Real.log (seq.p k)
  trace : ∀ x : ChartWord, ∃ C_B : ℝ, ∀ K : ℝ, 0 < K → ∀ᶠ k in atTop,
    (have : Fact (seq.p k).Prime := seq.prime k
     normTrace (compress (ZMod (seq.p k)) (((dilWordMat (ZMod (seq.p k)) β₀ β₁ x)ᵀ *
       dilWordMat (ZMod (seq.p k)) β₀ β₁ x) ^ (2 * Frame.momentOrder K (seq.p k))))) ≤
      ‖L x‖ ^ (4 * Frame.momentOrder K (seq.p k)) +
        C_B ^ (2 * Frame.momentOrder K (seq.p k)) / Real.sqrt (seq.p k)

/-- The dilated chart frames satisfy `MatrixFrames.MomentBounds` as soon as the dilated chart
moment bounds hold. Normalization, positivity of the frame and every positive-map condition
on the compression (unital, transpose-compatible, positive, Schwarz) are unconditional. -/
theorem dilatedChartFrames_momentBounds (hmono : StrictMono seq.p)
    {L : ChartWord →ₐ[ℝ] (H →L[ℝ] H)} {β₀ β₁ : ℝ} (h : DilatedChartMomentBounds seq L β₀ β₁) :
    (dilatedChartFrames seq β₀ β₁).MomentBounds (Filter.map seq.p atTop) 1 L.toLinearMap where
  unit := map_one L
  eval_unit := Eventually.of_forall fun p => (dilWordAt seq β₀ β₁ (chartIndex seq p)).map_one
  frame := by
    obtain ⟨C, hC⟩ := h.frame
    refine ⟨C, Filter.eventually_map.mpr ?_⟩
    filter_upwards [hC] with k hk
    obtain ⟨h1, h2, h3⟩ := chartFrames_W_props seq β₀ β₁ (chartIndex_p seq hmono k)
    exact ⟨h1, h2, h3.trans_le hk⟩
  positive_map _ := Eventually.of_forall fun p => by
    have : Fact (seq.p (chartIndex seq p)).Prime := seq.prime _
    obtain ⟨h1, h2, h3, h4⟩ := frameCompress_props (K := ZMod (seq.p (chartIndex seq p)))
    exact ⟨h1, h2 _, h3, h4⟩
  trace x := by
    obtain ⟨C, hC⟩ := h.trace x
    refine ⟨C, fun K hK => Filter.eventually_map.mpr ?_⟩
    filter_upwards [hC K hK] with k hk
    change Frame.τ ((dilatedChartFrames seq β₀ β₁).Ψ (seq.p k)
      ((((dilatedChartFrames seq β₀ β₁).Y (seq.p k) x)ᵀ *
        (dilatedChartFrames seq β₀ β₁).Y (seq.p k) x) ^ (2 * Frame.momentOrder K (seq.p k)))) ≤ _
    rw [dilatedChartFrames_gram seq β₀ β₁ (chartIndex_p seq hmono k)]
    exact hk

end DilatedFrames

section Row9

open Realization

/-- Row 9 input through the dilation: along every strictly increasing prime clique sequence of
ratio `0.65785` with weakly convergent five-face laws, the dilated chart frames satisfy the
dilated chart moment bounds against the cubic comparison space for some interpolation
parameters. -/
def Row9DilatedMomentHypothesis : Prop :=
  ∀ (seq : PrimeCliqueSeq) (ν : ProbabilityMeasure (Fin 5 → ℝ)), StrictMono seq.p →
    Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop
      (𝓝 (65785 / 100000)) →
    Tendsto seq.fiveFaceProb atTop (𝓝 ν) →
    ∃ β₀ β₁ : ℝ, DilatedChartMomentBounds seq
      (compWord (Z cubicLaw) (Xlift cubicLaw) (B₀lift cubicLaw) weightedB) β₀ β₁

/-- Row 9 (`0.65785`) through the dilation of `lem:lift`, from the dilated chart moment bounds
alone. Clique extraction, weak limits, the lifted face law `Z_i ∼ J_{V_i}` with its
exchangeability, pair positivity and mean bound, the exact dilated frame matching, the
positive-map conditions on `Φ_p`, separability and the cubic contradiction are proved. -/
theorem paleyCliqueConst_lt_65785_of_dilated_frame (h : Row9DilatedMomentHypothesis) :
    paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) := by
  by_contra! hle
  obtain ⟨seq, ν, hmono, _, hratio, hν, _⟩ :=
    Higher.SignedChainBridge.exists_weakLimit_primeCliqueSeq_of_le_paleyCliqueConst
      (by norm_num) hle
  obtain ⟨β₀, β₁, hb⟩ := h seq ν hmono hratio hν
  have := separableSpace_range_compWord (Z cubicLaw) (Z_symm cubicLaw)
    (Xlift cubicLaw) (B₀lift cubicLaw) weightedB
  exact row9_contradiction_of_dilated_matching seq
    ((seq.weaklyConvergesTo_iff_tendsto ν).mpr hν) hratio
    (dilatedChartFrames_momentBounds seq hmono hb) hmono.tendsto_atTop tendsto_map
    (dilatedChartFrames_matching seq hmono _ _ _ _ β₀ β₁)

end Row9

end Paley.FreeProb.Row9DilatedFaceBridge
