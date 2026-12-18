/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.QuartetConcreteSubordination
public import Paley.Quartet.SpectralTransferBridge
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic

/-!
# Moment bridge from the concrete quartet subordination model to Row 5

This module connects the concrete quartet subordination model (`QuartetConcreteSubordination`,
`QuartetConcreteModel`, `SubordinationEdge`, `OperatorSpectralEdge`) directly to the finite-field
Row 5 (`0.68634297`) spectral transfer pipeline (`Quartet.SpectralTransferBridge`,
`Quartet.AsymptoticForcing`, `Quartet.PairChartMixed`).

* `CauchyMoments`: expands `cauchyTransform μ w` as the Stieltjes moment series
 `∑' k, (∫ x, x ^ k ∂μ) * w⁻¹ ^ (k + 1)` for `K < w` whenever `μ` is supported on `[-K, K]`,
 and identifies any function matching that moment series at infinity with `cauchyTransform μ`.
* `MomentTests`: converts compactly supported probability measures into
 `Quartet.IntervalMomentTests`, and routes both `quartet_concrete_edge` and
 `quartetConcrete_ncResolvent_trace` into `Quartet.IntervalMomentTests (-K) (35330 / 100000)`.
* `EmpiricalSpectralMeasure`: constructs the empirical spectral measure of any finite real
 Hermitian matrix (and specifically `Quartet.signOp`), proves its polynomial and power trace
 identities, and packages the `1/6`-`5/6` zero-atom mixture `mixZeroAtom`.
* `Row5ConcreteBridge`: packages weak-limit moment convergence on `[-K, K]` and delivers the
 end-to-end Row 5 reductions `quartet_signSubspaceMomentApprox_of_ncResolvent`,
 `quartet_signSpaceMomentApprox_of_ncResolvent`,
 `cliqueBound_c68634297_quartet_of_ncResolvent`, and
 `quartet_ncResolvent_moment_series_criterion`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.QuartetMomentBridge

open MeasureTheory Filter Set
open scoped Polynomial ENNReal Topology

local notation "M₆" => quartetConcreteModel
local notation "q₆" => quartetConcreteCorner
local notation "β₆" => (Quartet.qParamBeta : ℝ)

/-! ## Cauchy-transform moment expansion and identification -/

section CauchyMoments

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {K w : ℝ}

/-- Every continuous function is integrable against a probability measure supported on a closed
interval. -/
theorem integrable_of_continuous_of_ae_mem_Icc {a c : ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) (hm : ∀ᵐ x ∂μ, x ∈ Icc a c) :
    Integrable f μ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const C).mono' hf.aestronglyMeasurable (hm.mono hC)

/-- Every monomial `x ^ k` is integrable against a probability measure supported on `[-K, K]`. -/
theorem integrable_pow_of_ae_mem_Icc (hm : ∀ᵐ x ∂μ, x ∈ Icc (-K) K) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) μ := by
  refine (integrable_const (K ^ k)).mono' (continuous_pow k).aestronglyMeasurable ?_
  filter_upwards [hm] with x hx
  rw [norm_pow, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) k

/-- Absolute moment bound `|∫ x^k dμ| ≤ K^k` for a probability measure supported on `[-K, K]`. -/
theorem abs_integral_pow_le_of_ae_mem_Icc (hm : ∀ᵐ x ∂μ, x ∈ Icc (-K) K) (k : ℕ) :
    |∫ x, x ^ k ∂μ| ≤ K ^ k := by
  have h : ‖∫ x, x ^ k ∂μ‖ ≤ K ^ k := by
    refine (norm_integral_le_of_norm_le_const (C := K ^ k) ?_).trans_eq ?_
    · filter_upwards [hm] with x hx
      rw [norm_pow, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) k
    · simp
  simpa only [Real.norm_eq_abs] using h

/-- Every real polynomial is integrable against a probability measure supported on a closed
interval. -/
theorem integrable_eval_of_ae_mem_Icc {a c : ℝ}
    (hm : ∀ᵐ x ∂μ, x ∈ Icc a c) (Q : ℝ[X]) :
    Integrable (fun x : ℝ => Q.eval x) μ :=
  integrable_of_continuous_of_ae_mem_Icc Q.continuous hm

/-- Laurent moment expansion of `cauchyTransform μ w` for `w > K` when `μ` is supported on
`[-K, K]`. -/
theorem cauchyTransform_hasSum_moments (hK : 0 ≤ K)
    (hm : ∀ᵐ x ∂μ, x ∈ Icc (-K) K) (hw : K < w) :
    HasSum (fun k : ℕ => (∫ x, x ^ k ∂μ) * w⁻¹ ^ (k + 1)) (cauchyTransform μ w) := by
  have hw0 : 0 < w := hK.trans_lt hw
  let F (k : ℕ) (x : ℝ) := x ^ k * w⁻¹ ^ (k + 1)
  have hq : K * w⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hw0]
    exact hw
  have hs : HasSum (fun k => ∫ x, F k x ∂μ) (cauchyTransform μ w) := by
    refine hasSum_integral_of_dominated_convergence
      (fun k _ => (K * w⁻¹) ^ k * w⁻¹)
      (fun k => ((continuous_pow k).mul continuous_const).aestronglyMeasurable)
      ?_ ?_ (integrable_const _) ?_
    · intro k
      filter_upwards [hm] with x hx
      simp only [F, norm_mul, norm_pow, Real.norm_eq_abs]
      rw [abs_of_pos (inv_pos.mpr hw0), mul_pow, mul_assoc, ← pow_succ]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) k) (by positivity)
    · exact Eventually.of_forall fun _ =>
        (summable_geometric_of_lt_one (by positivity) hq).mul_right _
    · filter_upwards [hm] with x hx
      have hr : |x / w| < 1 := by
        rw [abs_div, abs_of_pos hw0, div_lt_one hw0]
        exact (abs_le.mpr hx).trans_lt hw
      have hh := (hasSum_geometric_of_abs_lt_one hr).mul_right w⁻¹
      rw [← mul_inv, sub_mul, div_mul_cancel₀ _ hw0.ne', one_mul] at hh
      refine hh.congr_fun fun k => ?_
      simp only [F, div_eq_mul_inv, mul_pow, pow_succ]
      ring
  simpa only [F, integral_mul_const] using hs

/-- Series form of the Cauchy-transform moment expansion for `w > K`. -/
theorem cauchyTransform_eq_tsum_moments (hK : 0 ≤ K)
    (hm : ∀ᵐ x ∂μ, x ∈ Icc (-K) K) (hw : K < w) :
    cauchyTransform μ w = ∑' k : ℕ, (∫ x, x ^ k ∂μ) * w⁻¹ ^ (k + 1) :=
  (cauchyTransform_hasSum_moments hK hm hw).tsum_eq.symm

/-- A function whose Stieltjes series near infinity matches the moments of a compactly supported
probability measure agrees with its Cauchy transform near infinity. -/
theorem cauchyTransform_eventually_eq_of_moments {G : ℝ → ℝ} {M : ℕ → ℝ} (hK : 0 ≤ K)
    (hm : ∀ᵐ x ∂μ, x ∈ Icc (-K) K) (hM : ∀ k : ℕ, ∫ x, x ^ k ∂μ = M k)
    (hG : ∀ᶠ w in atTop, G w = ∑' k : ℕ, M k * w⁻¹ ^ (k + 1)) :
    ∀ᶠ w in atTop, G w = cauchyTransform μ w := by
  filter_upwards [hG, eventually_gt_atTop K] with w hw hKw
  rw [hw, cauchyTransform_eq_tsum_moments hK hm hKw]
  simp only [hM]

end CauchyMoments

/-! ## Compact-support probability measures and `IntervalMomentTests` -/

section MomentTests

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Any probability measure supported on `[a, c] ⊆ [l, e]` satisfies `IntervalMomentTests l e`. -/
theorem intervalMomentTests_of_ae_mem_Icc {a c l e : ℝ} (hle : l < e) (hla : l ≤ a) (hce : c ≤ e)
    (hm : ∀ᵐ x ∂μ, x ∈ Icc a c) :
    Quartet.IntervalMomentTests l e (fun j => ∫ x, x ^ j ∂μ) := by
  let φ : ℝ[X] →ₗ[ℝ] ℝ :=
    { toFun := fun Q => ∫ x, Q.eval x ∂μ
      map_add' := fun P Q => by
        simpa only [Polynomial.eval_add] using
          integral_add (integrable_eval_of_ae_mem_Icc hm P) (integrable_eval_of_ae_mem_Icc hm Q)
      map_smul' := fun r Q => by
        simpa only [Polynomial.eval_smul, smul_eq_mul, RingHom.id_apply] using
          integral_const_mul r (fun x => Q.eval x) }
  have hφ1 : φ 1 = 1 := by
    change ∫ x, (1 : ℝ[X]).eval x ∂μ = 1
    simp
  have hpos : ∀ Q : ℝ[X], (∀ x ∈ Icc a c, 0 ≤ Q.eval x) → 0 ≤ φ Q := fun Q hQ =>
    integral_nonneg_of_ae (hm.mono hQ)
  have h := Quartet.IntervalMomentTests.of_positive hle hla hce φ hφ1 hpos
  simpa only [φ, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.eval_pow, Polynomial.eval_X] using h

/-- Combining `quartet_concrete_edge` with a lower support bound `-K` confines `μ` to
`[-K, 35330 / 100000]`. -/
theorem quartet_ae_mem_Icc_of_cauchy {K : ℝ} (hm : ∀ᵐ x ∂μ, x ∈ Icc (-K) K)
    (he : ∀ᶠ w in atTop, 6 * quartetTau ((q₆).solution w) = cauchyTransform μ w) :
    ∀ᵐ x ∂μ, x ∈ Icc (-K) (35330 / 100000) := by
  have hup : ∀ᵐ x ∂μ, x ≤ 35330 / 100000 := quartet_concrete_edge hm he
  filter_upwards [hm, hup] with x hx hxu
  exact ⟨hx.1, hxu⟩

/-- Direct support confinement to `[-K, 35330 / 100000]` from the concrete noncrossing resolvent
trace `quartetSymTrace (ncResolvent ...)`. -/
theorem quartet_ae_mem_Icc_of_ncResolvent {K : ℝ} (hm : ∀ᵐ x ∂μ, x ∈ Icc (-K) K)
    (he : ∀ᶠ w in atTop,
      6 * quartetSymTrace (ncResolvent (R := (M₆).dom) (avgCumulant β₆) (baseEmbed M₆) (M₆).E
        ((M₆).cornerInverse w 0)) = cauchyTransform μ w) :
    ∀ᵐ x ∂μ, x ∈ Icc (-K) (35330 / 100000) := by
  refine quartet_ae_mem_Icc_of_cauchy hm ?_
  filter_upwards [he, quartetConcrete_ncResolvent_trace] with w hw htr
  rw [← htr]
  exact hw

/-- `IntervalMomentTests (-K) (35330 / 100000)` for any compactly supported law matching the
analytic quartet solution trace at infinity. -/
theorem quartet_intervalMomentTests_of_cauchy {K : ℝ} (hK : 0 ≤ K)
    (hm : ∀ᵐ x ∂μ, x ∈ Icc (-K) K)
    (he : ∀ᶠ w in atTop, 6 * quartetTau ((q₆).solution w) = cauchyTransform μ w) :
    Quartet.IntervalMomentTests (-K) (35330 / 100000) (fun j => ∫ x, x ^ j ∂μ) :=
  intervalMomentTests_of_ae_mem_Icc (by linarith) le_rfl le_rfl
    (quartet_ae_mem_Icc_of_cauchy hm he)

/-- `IntervalMomentTests (-K) (35330 / 100000)` directly from the concrete noncrossing resolvent
trace at infinity. -/
theorem quartet_intervalMomentTests_of_ncResolvent {K : ℝ} (hK : 0 ≤ K)
    (hm : ∀ᵐ x ∂μ, x ∈ Icc (-K) K)
    (he : ∀ᶠ w in atTop,
      6 * quartetSymTrace (ncResolvent (R := (M₆).dom) (avgCumulant β₆) (baseEmbed M₆) (M₆).E
        ((M₆).cornerInverse w 0)) = cauchyTransform μ w) :
    Quartet.IntervalMomentTests (-K) (35330 / 100000) (fun j => ∫ x, x ^ j ∂μ) :=
  intervalMomentTests_of_ae_mem_Icc (by linarith) le_rfl le_rfl
    (quartet_ae_mem_Icc_of_ncResolvent hm he)

/-- `IntervalMomentTests (-K) (35330 / 100000)` for a moment sequence `M` realized by a compactly
supported law whose Stieltjes series agrees with the concrete noncrossing resolvent trace. -/
theorem quartet_intervalMomentTests_of_ncResolvent_moments {K : ℝ} {M : ℕ → ℝ} (hK : 0 ≤ K)
    (hm : ∀ᵐ x ∂μ, x ∈ Icc (-K) K) (hM : ∀ k : ℕ, ∫ x, x ^ k ∂μ = M k)
    (he : ∀ᶠ w in atTop,
      6 * quartetSymTrace (ncResolvent (R := (M₆).dom) (avgCumulant β₆) (baseEmbed M₆) (M₆).E
        ((M₆).cornerInverse w 0)) = ∑' k : ℕ, M k * w⁻¹ ^ (k + 1)) :
    Quartet.IntervalMomentTests (-K) (35330 / 100000) M := by
  have hμ := quartet_intervalMomentTests_of_ncResolvent hK hm
    (cauchyTransform_eventually_eq_of_moments hK hm hM he)
  rwa [show (fun j => ∫ x, x ^ j ∂μ) = M from funext hM] at hμ

end MomentTests

/-! ## Empirical spectral measures of finite Hermitian matrices and zero-atom mixtures -/

section EmpiricalSpectralMeasure

/-- The empirical spectral measure of a finite real Hermitian matrix. -/
def empiricalSpectralMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) : Measure ℝ :=
  ((Fintype.card ι : ℝ≥0∞)⁻¹) • ∑ i : ι, Measure.dirac (hA.eigenvalues i)

/-- The empirical spectral measure on a nonempty finite index type is a probability measure. -/
theorem isProbabilityMeasure_empiricalSpectralMeasure {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    IsProbabilityMeasure (empiricalSpectralMeasure hA) := by
  have hc : Fintype.card ι ≠ 0 := Fintype.card_ne_zero
  constructor
  simp [empiricalSpectralMeasure, ENNReal.inv_mul_cancel, hc]

/-- Integrating any real function against the empirical spectral measure averages its values over
the eigenvalues. -/
theorem integral_empiricalSpectralMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    ∫ x, f x ∂empiricalSpectralMeasure hA =
      (∑ i : ι, f (hA.eigenvalues i)) / Fintype.card ι := by
  rw [empiricalSpectralMeasure, integral_smul_measure,
    integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp)),
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_dirac]

/-- Integrating a polynomial against the empirical spectral measure computes the normalized trace
of `Polynomial.aeval A Q`. -/
theorem integral_eval_empiricalSpectralMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (Q : ℝ[X]) :
    ∫ x, Q.eval x ∂empiricalSpectralMeasure hA =
      (Polynomial.aeval A Q).trace / Fintype.card ι := by
  rw [integral_empiricalSpectralMeasure]
  congr 1
  have hv (i : ι) : Polynomial.aeval hA.eigenvalues Q i = Q.eval (hA.eigenvalues i) := by simp
  have he : A = Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
      (Matrix.diagonalAlgHom ℝ hA.eigenvalues) := by
    simpa using hA.spectral_theorem
  conv_rhs =>
    rw [he, Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply,
      Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
  simp [Matrix.trace_diagonal, hv]

/-- The `k`-th moment of the empirical spectral measure is the normalized trace of `A ^ k`. -/
theorem integral_pow_empiricalSpectralMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (k : ℕ) :
    ∫ x, x ^ k ∂empiricalSpectralMeasure hA = (A ^ k).trace / Fintype.card ι := by
  rw [integral_empiricalSpectralMeasure, Quartet.trace_pow_eq_sum_eigenvalues hA k]

/-- A uniform eigenvalue bound confines the empirical spectral measure to `[-K, K]`. -/
theorem ae_mem_Icc_empiricalSpectralMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {K : ℝ}
    (hK : ∀ i : ι, |hA.eigenvalues i| ≤ K) :
    ∀ᵐ x ∂empiricalSpectralMeasure hA, x ∈ Icc (-K) K := by
  rw [empiricalSpectralMeasure]
  refine Measure.ae_smul_measure (ae_finsetSum_measure_iff.mpr fun i _ => ?_) _
  simpa only [ae_dirac_eq, Filter.eventually_pure, mem_Icc] using abs_le.mp (hK i)

/-- The empirical spectral measure of the finite-field sign compression `Quartet.signOp`. -/
def signOpEmpiricalMeasure (b lam gam eta : ℝ) (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    Measure ℝ :=
  empiricalSpectralMeasure
    (Quartet.signOp_isHermitian (b := b) (lam := lam) (gam := gam) (eta := eta) hp)

/-- For every admissible prime `p ≥ 6`, `signOpEmpiricalMeasure` is a probability measure. -/
theorem isProbabilityMeasure_signOpEmpiricalMeasure (b lam gam eta : ℝ)
    (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp6 : 6 ≤ p) :
    IsProbabilityMeasure (signOpEmpiricalMeasure b lam gam eta p hp) := by
  have h4 := Spectral.four_mul_card_localSet (K := ZMod p) (by simpa [ZMod.card] using hp)
  rw [ZMod.card] at h4
  have hpos : 0 < (Spectral.localSet (ZMod p)).card := by omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  let : Nonempty (Spectral.localSet (ZMod p)) := ⟨⟨x, hx⟩⟩
  exact isProbabilityMeasure_empiricalSpectralMeasure _

/-- The `j`-th moment of `signOpEmpiricalMeasure` equals the normalized trace of
`(Quartet.signOp b lam gam eta p) ^ j`. -/
theorem integral_pow_signOpEmpiricalMeasure (b lam gam eta : ℝ)
    (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (j : ℕ) :
    ∫ x, x ^ j ∂signOpEmpiricalMeasure b lam gam eta p hp =
      ((Quartet.signOp b lam gam eta p) ^ j).trace / (Spectral.localSet (ZMod p)).card := by
  simpa only [signOpEmpiricalMeasure, Fintype.card_coe] using
    integral_pow_empiricalSpectralMeasure
      (Quartet.signOp_isHermitian (b := b) (lam := lam) (gam := gam) (eta := eta) hp) j

/-- The `1/6`-`5/6` mixture of a sign-subspace law with the point mass at zero. -/
def mixZeroAtom (μ : Measure ℝ) : Measure ℝ :=
  (1 / 6 : ℝ≥0∞) • μ + (5 / 6 : ℝ≥0∞) • Measure.dirac 0

private lemma one_sixth_ennreal : ENNReal.ofReal (1 / 6 : ℝ) = (1 / 6 : ℝ≥0∞) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

private lemma five_sixths_ennreal : ENNReal.ofReal (5 / 6 : ℝ) = (5 / 6 : ℝ≥0∞) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]

/-- Mixing a probability measure with `5/6` of `δ₀` produces a probability measure. -/
theorem isProbabilityMeasure_mixZeroAtom (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (mixZeroAtom μ) := by
  constructor
  simp only [mixZeroAtom, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← one_sixth_ennreal, ← five_sixths_ennreal,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    show (1 / 6 : ℝ) + 5 / 6 = 1 by norm_num, ENNReal.ofReal_one]

/-- Integral formula for `mixZeroAtom μ` against any `μ`-integrable function. -/
theorem integral_mixZeroAtom {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Integrable f μ) :
    ∫ x, f x ∂mixZeroAtom μ = (∫ x, f x ∂μ + 5 * f 0) / 6 := by
  have h1 : Integrable f ((1 / 6 : ℝ≥0∞) • μ) :=
    hf.smul_measure (by rw [← one_sixth_ennreal]; exact ENNReal.ofReal_ne_top)
  have h2 : Integrable f ((5 / 6 : ℝ≥0∞) • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure
      (by rw [← five_sixths_ennreal]; exact ENNReal.ofReal_ne_top)
  rw [mixZeroAtom, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, ← one_sixth_ennreal, ← five_sixths_ennreal,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
    smul_eq_mul, smul_eq_mul]
  ring

/-- Moment formula for `mixZeroAtom μ` on any compactly supported probability measure. -/
theorem integral_pow_mixZeroAtom {μ : Measure ℝ} [IsProbabilityMeasure μ] {a c : ℝ}
    (hm : ∀ᵐ x ∂μ, x ∈ Icc a c) (j : ℕ) :
    ∫ x, x ^ j ∂mixZeroAtom μ = (∫ x, x ^ j ∂μ + 5 * (0 : ℝ) ^ j) / 6 :=
  integral_mixZeroAtom (integrable_of_continuous_of_ae_mem_Icc (continuous_pow j) hm)

/-- Mixing with `δ₀` preserves support in `[-K, e]` whenever `0 ≤ K` and `0 ≤ e`. -/
theorem ae_mem_Icc_mixZeroAtom {μ : Measure ℝ} {K e : ℝ} (hK : 0 ≤ K) (he : 0 ≤ e)
    (hm : ∀ᵐ x ∂μ, x ∈ Icc (-K) e) :
    ∀ᵐ x ∂mixZeroAtom μ, x ∈ Icc (-K) e := by
  rw [mixZeroAtom, ae_add_measure_iff]
  refine ⟨Measure.ae_smul_measure hm _, Measure.ae_smul_measure ?_ _⟩
  simp only [ae_dirac_eq, Filter.eventually_pure, mem_Icc]
  exact ⟨by linarith, he⟩

end EmpiricalSpectralMeasure

/-! ## Weak limits and end-to-end Row 5 concrete reductions -/

section Row5ConcreteBridge

/-- The clamped power function `x ↦ (max (-K) (min K x)) ^ k` as a bounded continuous function. -/
def clampPow {K : ℝ} (hK : 0 ≤ K) (k : ℕ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ => (max (-K) (min K x)) ^ k)
    ((continuous_const.max (continuous_const.min continuous_id)).pow k)
    (K ^ k)
    (fun x => by
      rw [norm_pow, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩) k)

/-- On any measure supported in `[-K, K]`, integrating `clampPow hK k` recovers the `k`-th
moment. -/
theorem integral_clampPow_eq_of_ae_mem_Icc {μ : Measure ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hm : ∀ᵐ x ∂μ, x ∈ Icc (-K) K) (k : ℕ) :
    ∫ x, clampPow hK k x ∂μ = ∫ x, x ^ k ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [hm] with x hx
  change (max (-K) (min K x)) ^ k = x ^ k
  rw [min_eq_right hx.2, max_eq_right hx.1]

/-- Weak convergence of probability measures supported on a common interval `[-K, K]` implies
convergence of all polynomial moments. -/
theorem tendsto_integral_pow_of_weak_tendsto {K : ℝ} (hK : 0 ≤ K)
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (ht : Tendsto μs atTop (𝓝 μ))
    (hms : ∀ n, ∀ᵐ x ∂(μs n : Measure ℝ), x ∈ Icc (-K) K)
    (hm : ∀ᵐ x ∂(μ : Measure ℝ), x ∈ Icc (-K) K) (k : ℕ) :
    Tendsto (fun n => ∫ x, x ^ k ∂(μs n : Measure ℝ)) atTop
      (𝓝 (∫ x, x ^ k ∂(μ : Measure ℝ))) := by
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht) (clampPow hK k)
  rw [integral_clampPow_eq_of_ae_mem_Icc hK hm] at h
  exact h.congr fun n => integral_clampPow_eq_of_ae_mem_Icc hK (hms n) k

/-- Any pointwise limit of moments of probability measures supported on `[a, c] ⊆ [l, e]`
satisfies `IntervalMomentTests l e` directly, without invoking Riesz–Markov. -/
theorem intervalMomentTests_of_tendsto_empirical {μs : ℕ → Measure ℝ}
    [∀ n, IsProbabilityMeasure (μs n)] {a c l e : ℝ} {M : ℕ → ℝ}
    (hle : l < e) (hla : l ≤ a) (hce : c ≤ e)
    (hms : ∀ n, ∀ᵐ x ∂(μs n), x ∈ Icc a c)
    (hM : ∀ k : ℕ, Tendsto (fun n => ∫ x, x ^ k ∂(μs n)) atTop (𝓝 (M k))) :
    Quartet.IntervalMomentTests l e M := by
  have htest (n : ℕ) := intervalMomentTests_of_ae_mem_Icc hle hla hce (hms n)
  refine ⟨?_, fun d => ?_⟩
  · have hconst : Tendsto (fun n => ∫ x, x ^ 0 ∂(μs n)) atTop (𝓝 1) :=
      tendsto_const_nhds.congr fun n => ((htest n).1).symm
    exact tendsto_nhds_unique (hM 0) hconst
  · dsimp only
    refine le_of_tendsto' (tendsto_finsetSum _ fun j _ => (hM j).const_mul _) fun n => ?_
    exact (htest n).2 d

/-- Sign-subspace moment approximation at Row 5 directly from a compactly supported probability
law matching the concrete noncrossing resolvent trace at infinity. -/
theorem quartet_signSubspaceMomentApprox_of_ncResolvent
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {K : ℝ} (hK : 0 ≤ K)
    (hm : ∀ᵐ x ∂μ, x ∈ Icc (-K) K)
    (he : ∀ᶠ w in atTop,
      6 * quartetSymTrace (ncResolvent (R := (M₆).dom) (avgCumulant β₆) (baseEmbed M₆) (M₆).E
        ((M₆).cornerInverse w 0)) = cauchyTransform μ w)
    (hconv : ∀ K' : ℝ, 0 < K' → ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 < A ∧
      ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p → p % 4 = 1 →
        ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ K' * Real.log (Real.log p) →
          |6 * (((Quartet.signOp (Quartet.qParamB : ℝ) 0 0 0 p) ^ j).trace /
              (Spectral.localSet (ZMod p)).card) - ∫ x, x ^ j ∂μ| ≤
            (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C * (1 + (j : ℝ)) ^ A)) :
    Quartet.SignSubspaceMomentApprox (Quartet.qParamB : ℝ) 0 0 0 (-K) (35330 / 100000) :=
  ⟨by linarith, fun j => ∫ x, x ^ j ∂μ,
    quartet_intervalMomentTests_of_ncResolvent hK hm he, hconv⟩

/-- Full sign-space moment approximation at Row 5 directly from the concrete noncrossing resolvent
trace, via `SignSubspaceMomentApprox.to_full`. -/
theorem quartet_signSpaceMomentApprox_of_ncResolvent
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {K : ℝ} (hK : 0 ≤ K)
    (hm : ∀ᵐ x ∂μ, x ∈ Icc (-K) K)
    (he : ∀ᶠ w in atTop,
      6 * quartetSymTrace (ncResolvent (R := (M₆).dom) (avgCumulant β₆) (baseEmbed M₆) (M₆).E
        ((M₆).cornerInverse w 0)) = cauchyTransform μ w)
    (hconv : ∀ K' : ℝ, 0 < K' → ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 < A ∧
      ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p → p % 4 = 1 →
        ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ K' * Real.log (Real.log p) →
          |6 * (((Quartet.signOp (Quartet.qParamB : ℝ) 0 0 0 p) ^ j).trace /
              (Spectral.localSet (ZMod p)).card) - ∫ x, x ^ j ∂μ| ≤
            (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C * (1 + (j : ℝ)) ^ A)) :
    Quartet.SignSpaceMomentApprox (Quartet.qParamB : ℝ) 0 0 0 (-K) (35330 / 100000) :=
  (quartet_signSubspaceMomentApprox_of_ncResolvent hK hm he hconv).to_full
    (by linarith) (by norm_num)

/-- Variant of `quartet_signSpaceMomentApprox_of_ncResolvent` stated directly in terms of the
empirical spectral measure `signOpEmpiricalMeasure`. -/
theorem quartet_signSpaceMomentApprox_of_empirical_ncResolvent
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {K : ℝ} (hK : 0 ≤ K)
    (hm : ∀ᵐ x ∂μ, x ∈ Icc (-K) K)
    (he : ∀ᶠ w in atTop,
      6 * quartetSymTrace (ncResolvent (R := (M₆).dom) (avgCumulant β₆) (baseEmbed M₆) (M₆).E
        ((M₆).cornerInverse w 0)) = cauchyTransform μ w)
    (hconv : ∀ K' : ℝ, 0 < K' → ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 < A ∧
      ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p → ∀ (hp : p % 4 = 1),
        ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ K' * Real.log (Real.log p) →
          |6 * ∫ x, x ^ j ∂signOpEmpiricalMeasure (Quartet.qParamB : ℝ) 0 0 0 p hp -
              ∫ x, x ^ j ∂μ| ≤
            (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C * (1 + (j : ℝ)) ^ A)) :
    Quartet.SignSpaceMomentApprox (Quartet.qParamB : ℝ) 0 0 0 (-K) (35330 / 100000) := by
  refine quartet_signSpaceMomentApprox_of_ncResolvent hK hm he fun K' hK' => ?_
  obtain ⟨C, hC, A, hA, N, hN⟩ := hconv K' hK'
  refine ⟨C, hC, A, hA, N, fun p _ hpN hp4 j hj hlog => ?_⟩
  rw [← integral_pow_signOpEmpiricalMeasure (Quartet.qParamB : ℝ) 0 0 0 p hp4 j]
  exact hN p hpN hp4 j hj hlog

/-- End-to-end Row 5 (`0.68634297`) clique bound directly from the concrete noncrossing resolvent
trace, `MellinUniformBound`, and doubly-logarithmic moment convergence on the sign subspace. -/
theorem cliqueBound_c68634297_quartet_of_ncResolvent
    (hmellin : Quartet.MellinUniformBound)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {K : ℝ} (hK : 0 ≤ K)
    (hm : ∀ᵐ x ∂μ, x ∈ Icc (-K) K)
    (he : ∀ᶠ w in atTop,
      6 * quartetSymTrace (ncResolvent (R := (M₆).dom) (avgCumulant β₆) (baseEmbed M₆) (M₆).E
        ((M₆).cornerInverse w 0)) = cauchyTransform μ w)
    (hconv : ∀ K' : ℝ, 0 < K' → ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 < A ∧
      ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p → p % 4 = 1 →
        ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ K' * Real.log (Real.log p) →
          |6 * (((Quartet.signOp (Quartet.qParamB : ℝ) 0 0 0 p) ^ j).trace /
              (Spectral.localSet (ZMod p)).card) - ∫ x, x ^ j ∂μ| ≤
            (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C * (1 + (j : ℝ)) ^ A)) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) :=
  Quartet.cliqueBound_c68634297_quartet_of_edge_mellin hmellin
    (Quartet.signSpaceEdgeAt_of_moment_approx
      (quartet_signSpaceMomentApprox_of_ncResolvent hK hm he hconv))

/-- Strict scalar corollary of `cliqueBound_c68634297_quartet_of_ncResolvent` via
`Quartet.quartet_bound_of_moments`. -/
theorem paleyCliqueConst_lt_c68634297_of_ncResolvent
    (hmellin : Quartet.MellinUniformBound)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {K : ℝ} (hK : 0 ≤ K)
    (hm : ∀ᵐ x ∂μ, x ∈ Icc (-K) K)
    (he : ∀ᶠ w in atTop,
      6 * quartetSymTrace (ncResolvent (R := (M₆).dom) (avgCumulant β₆) (baseEmbed M₆) (M₆).E
        ((M₆).cornerInverse w 0)) = cauchyTransform μ w)
    (hconv : ∀ K' : ℝ, 0 < K' → ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 < A ∧
      ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p → p % 4 = 1 →
        ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ K' * Real.log (Real.log p) →
          |6 * (((Quartet.signOp (Quartet.qParamB : ℝ) 0 0 0 p) ^ j).trace /
              (Spectral.localSet (ZMod p)).card) - ∫ x, x ^ j ∂μ| ≤
            (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C * (1 + (j : ℝ)) ^ A)) :
    paleyCliqueConst < ((68634297 / 100000000 : ℝ) : EReal) :=
  Quartet.quartet_bound_of_moments hmellin
    (quartet_signSpaceMomentApprox_of_ncResolvent hK hm he hconv)

/-- Moment-series criterion for Row 5 (`0.68634297`): any moment sequence `M` realized by a
compactly supported probability measure whose Stieltjes series matches the concrete noncrossing
resolvent trace at infinity yields the Row 5 clique bound once the finite-field sign-subspace
traces converge to `M` at doubly logarithmic degree. -/
theorem quartet_ncResolvent_moment_series_criterion
    (hmellin : Quartet.MellinUniformBound)
    {M : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hreal : ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      (∀ᵐ x ∂μ, x ∈ Icc (-K) K) ∧ ∀ k : ℕ, ∫ x, x ^ k ∂μ = M k)
    (hseries : ∀ᶠ w in atTop,
      6 * quartetSymTrace (ncResolvent (R := (M₆).dom) (avgCumulant β₆) (baseEmbed M₆) (M₆).E
        ((M₆).cornerInverse w 0)) = ∑' k : ℕ, M k * w⁻¹ ^ (k + 1))
    (hconv : ∀ K' : ℝ, 0 < K' → ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 < A ∧
      ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p → p % 4 = 1 →
        ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ K' * Real.log (Real.log p) →
          |6 * (((Quartet.signOp (Quartet.qParamB : ℝ) 0 0 0 p) ^ j).trace /
              (Spectral.localSet (ZMod p)).card) - M j| ≤
            (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C * (1 + (j : ℝ)) ^ A)) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) := by
  obtain ⟨μ, hprob, hm, hM⟩ := hreal
  have : IsProbabilityMeasure μ := hprob
  refine cliqueBound_c68634297_quartet_of_ncResolvent hmellin hK hm
    (cauchyTransform_eventually_eq_of_moments hK hm hM hseries) ?_
  intro K' hK'
  obtain ⟨C, hC, A, hA, N, hN⟩ := hconv K' hK'
  refine ⟨C, hC, A, hA, N, fun p _ hp hp4 j hj hlog => ?_⟩
  rw [hM j]
  exact hN p hp hp4 j hj hlog

end Row5ConcreteBridge

end Paley.FreeProb.QuartetMomentBridge
