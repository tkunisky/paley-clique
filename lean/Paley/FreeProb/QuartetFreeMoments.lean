/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.QuartetMomentBridge
public import Paley.FreeProb.SignChartAndCliqueFaces
public import Paley.Arithmetic.LegendreHasse
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# Free Moments of the Quartet Model and Collapsed Row 5 Reduction

This module removes both the limiting-measure realization hypothesis (`hreal`) and the Stieltjes
series expansion hypothesis (`hseries`) from the Row 5 (`0.68634297`) criterion
`QuartetMomentBridge.quartet_ncResolvent_moment_series_criterion`:

* `SignOpSpectrum`: proves the prime-independent operator-norm and eigenvalue bound
 `|λ_i(signOp)| ≤ signOpRadius b lam gam eta` under `Quartet.MellinUniformBound` (using the
 unconditional Legendre–Hasse bound `Arithmetic.legendre_hasse_bound`), confining
 `QuartetMomentBridge.signOpEmpiricalMeasure` to `[-signOpRadius, signOpRadius]`.
* `ProkhorovDemixing`: proves that infinitely many primes satisfy `p ≡ 1 (mod 4)`, establishes
 `(signProj (ZMod p)).trace / |D_p| → 1/6` and the kernel multiplicity bound
 `|D_p| - tr(signProj) ≤ #{i | λ_i(signOp) = 0}`, extracts a Prokhorov weak limit `ν` on
 `[-R, R]`, proves `ν({0}) ≥ 5/6`, and de-mixes `ν = mixZeroAtom μ` to construct the compactly
 supported sign-subspace probability measure `μ` directly from finite-field moment convergence.
* `NoncrossingMoments`: expands `(M₆).cornerInverse w 0` as a Neumann series in `w⁻¹`, defines
 the explicit recursive noncrossing excess coefficients `ncWordExcess` and the explicit finite
 moment sequence `quartetFreeMoment : ℕ → ℝ` (with `quartetFreeMoment 0 = 1`), and proves via
 triangle-majorant induction and Fubini regrouping that
 `6 * quartetSymTrace (ncResolvent ...) = ∑' k, quartetFreeMoment k * w⁻¹ ^ (k + 1)` near
 infinity.
* `CollapsedRow5`: combines all three sections to collapse Table 1 Row 5 (`0.68634297`) to ONLY
 `Quartet.MellinUniformBound` and doubly-logarithmic convergence of the finite-field sign-subspace
 moments to `quartetFreeMoment`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.QuartetFreeMoments

open MeasureTheory Filter Set
open scoped Matrix ENNReal Topology

local notation "M₆" => quartetConcreteModel
local notation "β₆" => (Quartet.qParamBeta : ℝ)

/-! ## Section 1: Uniform spectral radius and support bound for `Quartet.signOp` -/

section SignOpSpectrum

/-- Any real symmetric idempotent matrix has Euclidean operator norm at most `1`. -/
theorem matOpNormLe_of_isSymm_idempotent {ι : Type*} [Fintype ι]
    {P : Matrix ι ι ℝ} (hP : P.IsSymm) (hid : P * P = P) :
    Quartet.matOpNormLe P 1 := by
  classical
  refine ⟨by norm_num, fun v => ?_⟩
  have h1 : dotProduct (P *ᵥ v) (P *ᵥ v) = dotProduct v (P *ᵥ v) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP.eq,
      Matrix.mulVec_mulVec, hid, dotProduct_comm]
  have h2 : dotProduct ((1 - P) *ᵥ v) ((1 - P) *ᵥ v) =
      dotProduct v v - dotProduct (P *ᵥ v) (P *ᵥ v) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, sub_dotProduct, sub_dotProduct,
      dotProduct_comm (P *ᵥ v) v, h1]
    ring
  have hnn := Quartet.dotProduct_self_nonneg ((1 - P) *ᵥ v)
  linarith

/-- Every eigenvalue of a real Hermitian matrix is bounded in absolute value by any Euclidean
operator-norm bound. -/
theorem abs_eigenvalue_le_of_matOpNormLe {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {R : ℝ} (hR : Quartet.matOpNormLe A R) (i : ι) :
    |hA.eigenvalues i| ≤ R := by
  let u : ι → ℝ := (hA.eigenvectorBasis i).ofLp
  have hnorm : dotProduct u u = 1 := by
    have h1 := orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal i i
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ↓reduceIte] using h1
  have heig : A *ᵥ u = hA.eigenvalues i • u := hA.mulVec_eigenvectorBasis i
  have hdot := hR.abs_dotProduct_mulVec_le u u
  rw [heig, dotProduct_smul, smul_eq_mul, hnorm, mul_one, Real.sqrt_one, mul_one, mul_one] at hdot
  exact hdot

/-- Explicit prime-independent spectral radius bound for `Quartet.signOp`. -/
def signOpRadius (b lam gam eta : ℝ) : ℝ :=
  |1 - b| * 3 + |b| * (3 / 2) + |lam| + |gam| * 2 + |eta| * 4

theorem signOpRadius_nonneg (b lam gam eta : ℝ) : 0 ≤ signOpRadius b lam gam eta := by
  unfold signOpRadius
  positivity

/-- Compression by `signProj` preserves any Euclidean operator-norm bound on `forcingY`. -/
theorem matOpNormLe_signOp_of_forcingY {b lam gam eta R : ℝ}
    {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    (hY : Quartet.matOpNormLe (Quartet.forcingY (ZMod p) b lam gam eta) R) :
    Quartet.matOpNormLe (Quartet.signOp b lam gam eta p) R := by
  have hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp
  have hP : Quartet.matOpNormLe (Quartet.signProj (ZMod p)) 1 :=
    matOpNormLe_of_isSymm_idempotent Quartet.signProj_isSymm (Quartet.signProj_mul_self hq)
  simpa only [Quartet.signOp, one_mul, mul_one] using
    Quartet.matOpNormLe_mul (Quartet.matOpNormLe_mul hP hY) hP

/-- Uniform operator-norm bound on `Quartet.signOp` from `MellinUniformBound` and the
unconditional Legendre–Hasse bound. -/
theorem matOpNormLe_signOp (hmellin : Quartet.MellinUniformBound)
    (b lam gam eta : ℝ) (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    Quartet.matOpNormLe (Quartet.signOp b lam gam eta p) (signOpRadius b lam gam eta) := by
  have hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp
  exact matOpNormLe_signOp_of_forcingY hp
    (Quartet.matOpNormLe_forcingY hq (hmellin p hp) (Arithmetic.legendre_hasse_bound hp)
      b lam gam eta)

/-- Uniform eigenvalue bound for `Quartet.signOp` independent of `p`. -/
theorem abs_eigenvalue_signOp_le (hmellin : Quartet.MellinUniformBound)
    (b lam gam eta : ℝ) (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1)
    (i : Spectral.localSet (ZMod p)) :
    |(Quartet.signOp_isHermitian (b := b) (lam := lam) (gam := gam) (eta := eta) hp).eigenvalues
        i| ≤ signOpRadius b lam gam eta :=
  abs_eigenvalue_le_of_matOpNormLe _ (matOpNormLe_signOp hmellin b lam gam eta p hp) i

/-- Uniform compact-support confinement for `QuartetMomentBridge.signOpEmpiricalMeasure`. -/
theorem signOpEmpiricalMeasure_ae_mem_Icc (hmellin : Quartet.MellinUniformBound)
    (b lam gam eta : ℝ) (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    ∀ᵐ x ∂QuartetMomentBridge.signOpEmpiricalMeasure b lam gam eta p hp,
      x ∈ Set.Icc (-(signOpRadius b lam gam eta)) (signOpRadius b lam gam eta) :=
  QuartetMomentBridge.ae_mem_Icc_empiricalSpectralMeasure _
    (abs_eigenvalue_signOp_le hmellin b lam gam eta p hp)

/-- Prime-independent spectral radius bound at the Row 5 quartet parameters. -/
def quartetSignRadius : ℝ := signOpRadius (Quartet.qParamB : ℝ) 0 0 0

theorem quartetSignRadius_nonneg : 0 ≤ quartetSignRadius :=
  signOpRadius_nonneg _ _ _ _

/-- Specialized eigenvalue bound at the Row 5 quartet parameters. -/
theorem abs_eigenvalue_quartetSignOp_le (hmellin : Quartet.MellinUniformBound)
    (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (i : Spectral.localSet (ZMod p)) :
    |(Quartet.signOp_isHermitian (b := (Quartet.qParamB : ℝ)) (lam := 0) (gam := 0)
        (eta := 0) hp).eigenvalues i| ≤ quartetSignRadius :=
  abs_eigenvalue_signOp_le hmellin (Quartet.qParamB : ℝ) 0 0 0 p hp i

/-- Specialized compact-support confinement at the Row 5 quartet parameters. -/
theorem quartetSignOpEmpiricalMeasure_ae_mem_Icc (hmellin : Quartet.MellinUniformBound)
    (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    ∀ᵐ x ∂QuartetMomentBridge.signOpEmpiricalMeasure (Quartet.qParamB : ℝ) 0 0 0 p hp,
      x ∈ Set.Icc (-quartetSignRadius) quartetSignRadius :=
  signOpEmpiricalMeasure_ae_mem_Icc hmellin (Quartet.qParamB : ℝ) 0 0 0 p hp

end SignOpSpectrum

/-! ## Section 2: Sign-subspace Prokhorov extraction and de-mixing -/

section ProkhorovDemixing

/-- Euclid-style proof that there are arbitrarily large primes `p ≡ 1 (mod 4)`. -/
theorem exists_prime_ge_and_mod_four (N : ℕ) :
    ∃ p : ℕ, N ≤ p ∧ p.Prime ∧ p % 4 = 1 := by
  let m : ℕ := 2 * N.factorial
  let M : ℕ := m ^ 2 + 1
  have hM1 : M ≠ 1 := by
    have hfac : 1 ≤ N.factorial := Nat.succ_le_of_lt (Nat.factorial_pos N)
    have hm : 2 ≤ m := by dsimp only [m]; omega
    have hsq : 4 ≤ m ^ 2 := by nlinarith
    dsimp only [M]; omega
  let p : ℕ := M.minFac
  have hp_prime : p.Prime := Nat.minFac_prime hM1
  have hp_dvd : p ∣ M := Nat.minFac_dvd M
  have hp_ge : N ≤ p := by
    by_contra hlt
    push Not at hlt
    have hd1 : p ∣ N.factorial := Nat.dvd_factorial hp_prime.pos hlt.le
    have hd2 : p ∣ m ^ 2 := dvd_pow (dvd_mul_of_dvd_right hd1 2) (by decide : 2 ≠ 0)
    obtain ⟨a, ha⟩ := hd2
    obtain ⟨b, hb⟩ := hp_dvd
    have h1 : p * (b - a) = 1 := by
      rw [Nat.mul_sub_left_distrib, ← hb, ← ha]
      dsimp only [M]; omega
    exact hp_prime.not_dvd_one ⟨b - a, h1.symm⟩
  have hp_ne2 : p ≠ 2 := by
    intro hp2
    have heven : 2 ∣ m ^ 2 := dvd_pow (dvd_mul_right 2 N.factorial) (by decide : 2 ≠ 0)
    obtain ⟨a, ha⟩ := heven
    rw [hp2] at hp_dvd
    obtain ⟨b, hb⟩ := hp_dvd
    have h1 : 2 * (b - a) = 1 := by
      rw [Nat.mul_sub_left_distrib, ← hb, ← ha]
      dsimp only [M]; omega
    omega
  have hp_mod : p % 4 = 1 := by
    let : Fact p.Prime := ⟨hp_prime⟩
    have hzero : ((M : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff M p).mpr hp_dvd
    have hsq : (m : ZMod p) * (m : ZMod p) = -1 := by
      have h1 : (m : ZMod p) ^ 2 + 1 = 0 := by
        simpa [M] using hzero
      rw [sq] at h1
      exact eq_neg_of_add_eq_zero_left h1
    have hissq : IsSquare (-1 : ZMod p) := ⟨(m : ZMod p), hsq.symm⟩
    have hne3 : Fintype.card (ZMod p) % 4 ≠ 3 := FiniteField.isSquare_neg_one_iff.mp hissq
    rw [ZMod.card] at hne3
    rcases hp_prime.eq_two_or_odd with hp2 | hodd
    · exact (hp_ne2 hp2).elim
    · omega
  exact ⟨p, hp_ge, hp_prime, hp_mod⟩

/-- A strictly increasing sequence of primes `p_n ≥ 13` with `p_n ≡ 1 (mod 4)`. -/
def primeModFourSeq : ℕ → {p : ℕ // p.Prime ∧ p % 4 = 1}
  | 0 => ⟨13, by norm_num, by norm_num⟩
  | n + 1 =>
      let h := exists_prime_ge_and_mod_four ((primeModFourSeq n).val + 1)
      ⟨h.choose, h.choose_spec.2.1, h.choose_spec.2.2⟩

theorem primeModFourSeq_strictMono :
    StrictMono (fun n => (primeModFourSeq n).val) :=
  strictMono_nat_of_lt_succ fun n =>
    Nat.lt_of_succ_le (exists_prime_ge_and_mod_four ((primeModFourSeq n).val + 1)).choose_spec.1

theorem primeModFourSeq_ge_thirteen (n : ℕ) : 13 ≤ (primeModFourSeq n).val := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact le_trans ih (le_of_lt (primeModFourSeq_strictMono (Nat.lt_succ_self n)))

theorem primeModFourSeq_tendsto_atTop :
    Tendsto (fun n => (primeModFourSeq n).val) atTop atTop :=
  primeModFourSeq_strictMono.tendsto_atTop

private lemma permPGL_ne_one {K : Type*} [Field K] {π : Equiv.Perm (Fin 3)} (hπ : π ≠ 1) :
    Quartet.permPGL (K := K) π ≠ 1 := by
  intro h
  apply hπ
  refine Equiv.ext fun i => Quartet.refMark_injective (K := K) ?_
  rw [← Quartet.pgl2Act_permPGL, h, Spectral.pgl2Act_one]
  rfl

private lemma abs_trace_permMat_le_two {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {π : Equiv.Perm (Fin 3)} (hπ : π ≠ 1) :
    |(Quartet.permMat K π).trace| ≤ 2 := by
  have htr : (Quartet.permMat K π).trace =
      ((Finset.univ.filter fun x : Spectral.localSet K =>
        Spectral.pgl2Act (Quartet.permPGL π) (some x.val) = some x.val).card : ℝ) := by
    simp only [Matrix.trace, Matrix.diag, Quartet.permMat, Matrix.of_apply, Finset.sum_boole]
  rw [htr, abs_of_nonneg (Nat.cast_nonneg _)]
  have hcard : (Finset.univ.filter fun x : Spectral.localSet K =>
        Spectral.pgl2Act (Quartet.permPGL π) (some x.val) = some x.val).card ≤
      (Finset.univ.filter fun u : Option K =>
        Spectral.pgl2Act (Quartet.permPGL π) u = u).card := by
    refine Finset.card_le_card_of_injOn (fun x : Spectral.localSet K => some x.val) ?_ ?_
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
    · intro x _ y _ h
      exact Subtype.ext (Option.some_injective _ h)
  have hle2 := hcard.trans (Quartet.card_pgl2Act_fixedPoints_le_two (permPGL_ne_one hπ))
  exact_mod_cast hle2

/-- The relative rank of `signProj K` approaches `1 / 6` with `O(1 / |D|)` error. -/
theorem abs_signProj_trace_div_sub_one_sixth {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hD : 0 < (Spectral.localSet K).card) :
    |(Quartet.signProj K).trace / (Spectral.localSet K).card - 1 / 6| ≤
      5 / (3 * (Spectral.localSet K).card) := by
  have h := signProj_relative_dimension (K := K) hD
    (ε := 2 / (Spectral.localSet K).card) fun π hπ => by
      rw [abs_div, Nat.abs_cast]
      exact div_le_div_of_nonneg_right (abs_trace_permMat_le_two hπ) (Nat.cast_nonneg _)
  refine h.trans (le_of_eq ?_)
  ring

/-- Every vector in `ker(P)` lies in `ker(P Y P)`, so `P Y P` has at least `|ι| - tr(P)` zero
eigenvalues. -/
theorem card_zero_eigenvalues_ge_of_proj_compression {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Y P : Matrix ι ι ℝ} (hP : P.IsHermitian) (hid : P * P = P)
    (hA : (P * Y * P).IsHermitian) :
    (Fintype.card ι : ℝ) - P.trace ≤
      ((Finset.univ.filter fun i : ι => hA.eigenvalues i = 0).card : ℝ) := by
  have hP_eig : ∀ i : ι, hP.eigenvalues i = 0 ∨ hP.eigenvalues i = 1 := by
    intro i
    let u : ι → ℝ := (hP.eigenvectorBasis i).ofLp
    have hnorm : dotProduct u u = 1 := by
      have h1 := orthonormal_iff_ite.mp hP.eigenvectorBasis.orthonormal i i
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ↓reduceIte] using h1
    have heig : P *ᵥ u = hP.eigenvalues i • u := hP.mulVec_eigenvectorBasis i
    have hsq : hP.eigenvalues i ^ 2 = hP.eigenvalues i := by
      have h1 : dotProduct u ((P * P) *ᵥ u) = dotProduct u (P *ᵥ u) := by rw [hid]
      rw [← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, heig, smul_smul,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hnorm,
        mul_one, mul_one, ← sq] at h1
      exact h1
    have hfac : hP.eigenvalues i * (hP.eigenvalues i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hP_trace : (Fintype.card ι : ℝ) - P.trace =
      ((Finset.univ.filter fun i : ι => hP.eigenvalues i = 0).card : ℝ) := by
    rw [Quartet.trace_eq_sum_eigenvalues hP]
    have hsum : ∑ i : ι, (1 - hP.eigenvalues i) =
        ((Finset.univ.filter fun i : ι => hP.eigenvalues i = 0).card : ℝ) := by
      rw [← Finset.sum_boole]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases hP_eig i with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one] at hsum
    exact hsum
  rw [hP_trace]
  norm_cast
  let S := {i : ι // hP.eigenvalues i = 0}
  let T := {i : ι // hA.eigenvalues i = 0}
  rw [← Fintype.card_subtype, ← Fintype.card_subtype,
    ← finrank_span_eq_card (hP.eigenvectorBasis.orthonormal.linearIndependent.comp
      (Subtype.val : S → ι) Subtype.val_injective),
    ← finrank_span_eq_card (hA.eigenvectorBasis.orthonormal.linearIndependent.comp
      (Subtype.val : T → ι) Subtype.val_injective)]
  apply Submodule.finrank_mono
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  let v := hP.eigenvectorBasis i
  have hpv : P *ᵥ ⇑v = 0 := by
    simpa [v, i.property] using hP.mulVec_eigenvectorBasis i
  have hav : (P * Y * P) *ᵥ ⇑v = 0 := by
    rw [← Matrix.mulVec_mulVec, hpv, Matrix.mulVec_zero]
  change v ∈ Submodule.span ℝ (Set.range (⇑hA.eigenvectorBasis ∘ Subtype.val))
  rw [← hA.eigenvectorBasis.sum_repr v]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : hA.eigenvalues j = 0
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
  have hs : (P * Y * P)ᵀ = P * Y * P := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hA.eq
  have he : hA.eigenvalues j * (⇑v ⬝ᵥ ⇑(hA.eigenvectorBasis j)) = 0 := by
    rw [← smul_eq_mul, ← dotProduct_smul, ← hA.mulVec_eigenvectorBasis,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs, hav, zero_dotProduct]
  have hz := (mul_eq_zero.mp he).resolve_left hj
  rw [OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, hz, zero_smul]
  exact Submodule.zero_mem _

private def zeroTent (m : ℕ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ => max (1 - (m : ℝ) * |x|) 0)
    ((continuous_const.sub (continuous_const.mul continuous_abs)).max continuous_const)
    1
    (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by nlinarith [abs_nonneg x, Nat.cast_nonneg (α := ℝ) m]) (by norm_num))

private lemma measure_singleton_zero_ge_of_tent {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {c : ℝ} (htent : ∀ m : ℕ, c ≤ ∫ x, zeroTent m x ∂ν) :
    ENNReal.ofReal c ≤ ν {0} := by
  have hpt : ∀ x : ℝ,
      Tendsto (fun m : ℕ => zeroTent m x) atTop (𝓝 (Set.indicator {0} (fun _ => (1 : ℝ)) x)) := by
    intro x
    by_cases hx : x = 0
    · subst hx
      simp [zeroTent]
    · have h0 : Set.indicator {0} (fun _ => (1 : ℝ)) x = 0 :=
        Set.indicator_of_notMem (by simp [hx]) _
      rw [h0]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈|x|⁻¹⌉₊] with m hm
      have hpos : 0 < |x| := abs_pos.mpr hx
      have hle : |x|⁻¹ ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm)
      have h1 : 1 ≤ (m : ℝ) * |x| := (inv_le_iff_one_le_mul₀ hpos).mp hle
      change 0 = max (1 - (m : ℝ) * |x|) 0
      exact (max_eq_right (by linarith)).symm
  have hlim : Tendsto (fun m : ℕ => ∫ x, zeroTent m x ∂ν) atTop
      (𝓝 (∫ x, Set.indicator {0} (fun _ => (1 : ℝ)) x ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun m => (zeroTent m).continuous.aestronglyMeasurable)
      (integrable_const (1 : ℝ))
      (fun m => Eventually.of_forall fun x => by
        change ‖max (1 - (m : ℝ) * |x|) 0‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (by nlinarith [abs_nonneg x, Nat.cast_nonneg (α := ℝ) m]) (by norm_num))
      (Eventually.of_forall hpt)
  have hind : ∫ x, Set.indicator {0} (fun _ => (1 : ℝ)) x ∂ν = (ν {0}).toReal := by
    rw [integral_indicator (measurableSet_singleton (0 : ℝ)), setIntegral_const, smul_eq_mul,
      mul_one, Measure.real_def]
  rw [hind] at hlim
  have hle : c ≤ (ν {0}).toReal := ge_of_tendsto' hlim htent
  calc ENNReal.ofReal c ≤ ENNReal.ofReal (ν {0}).toReal := ENNReal.ofReal_le_ofReal hle
    _ = ν {0} := ENNReal.ofReal_toReal (measure_ne_top ν {0})

/-- Any probability measure `ν` on `[-K, K]` with mass at least `5/6` at `0` decomposes as
`mixZeroAtom μ` for a probability measure `μ` supported on `[-K, K]`. -/
theorem exists_demixZeroAtom {ν : Measure ℝ} [IsProbabilityMeasure ν] {K : ℝ}
    (hsupp : ∀ᵐ x ∂ν, x ∈ Set.Icc (-K) K) (hatom : (5 / 6 : ℝ≥0∞) ≤ ν {0}) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      (∀ᵐ x ∂μ, x ∈ Set.Icc (-K) K) ∧
      QuartetMomentBridge.mixZeroAtom μ = ν := by
  let ν₀ : Measure ℝ := ν.restrict ({0}ᶜ) + (ν {0} - (5 / 6 : ℝ≥0∞)) • Measure.dirac 0
  let μ : Measure ℝ := (6 : ℝ≥0∞) • ν₀
  have hdirac : ν.restrict {0} = ν {0} • Measure.dirac 0 := by
    ext s hs
    rw [Measure.restrict_apply hs, smul_apply, smul_eq_mul,
      Measure.dirac_apply' (0 : ℝ) hs]
    by_cases h0 : (0 : ℝ) ∈ s
    · have hinter : s ∩ {0} = {0} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ h0, h⟩⟩
      rw [hinter, Set.indicator_of_mem h0, Pi.one_apply, mul_one]
    · have hinter : s ∩ {0} = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]
        rintro ⟨hxs, rfl⟩; exact h0 hxs
      rw [hinter, measure_empty, Set.indicator_of_notMem h0, mul_zero]
  have hdecomp : ν₀ + (5 / 6 : ℝ≥0∞) • Measure.dirac 0 = ν := by
    dsimp only [ν₀]
    rw [add_assoc, ← add_smul, tsub_add_cancel_of_le hatom, ← hdirac, add_comm,
      Measure.restrict_add_restrict_compl (measurableSet_singleton (0 : ℝ))]
  have h16_6 : (1 / 6 : ℝ≥0∞) * (6 : ℝ≥0∞) = 1 := by
    rw [one_div, ENNReal.inv_mul_cancel (by simp) (by simp)]
  have hmix : QuartetMomentBridge.mixZeroAtom μ = ν := by
    rw [QuartetMomentBridge.mixZeroAtom]
    dsimp only [μ]
    rw [smul_smul, h16_6, one_smul, hdecomp]
  have hprob : IsProbabilityMeasure μ := by
    constructor
    have huniv := congrArg (fun m : Measure ℝ => m Set.univ) hmix
    simp only [QuartetMomentBridge.mixZeroAtom, add_apply, smul_apply,
      smul_eq_mul, measure_univ, mul_one] at huniv
    have h56 : (5 / 6 : ℝ≥0∞) = ENNReal.ofReal (5 / 6 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
    have h16 : (1 / 6 : ℝ≥0∞) = ENNReal.ofReal (1 / 6 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    have hmu_ne_top : μ Set.univ ≠ ⊤ := by
      intro htop
      rw [htop, ENNReal.mul_top (by rw [h16]; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'),
        top_add] at huniv
      exact ENNReal.top_ne_one huniv
    have hreal := congrArg ENNReal.toReal huniv
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by rw [h16]; exact ENNReal.ofReal_ne_top)
        hmu_ne_top) (by rw [h56]; exact ENNReal.ofReal_ne_top),
      ENNReal.toReal_mul, h16, h56, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_one] at hreal
    have hmu1 : (μ Set.univ).toReal = 1 := by linarith
    rw [← ENNReal.ofReal_toReal hmu_ne_top, hmu1, ENNReal.ofReal_one]
  have hμsupp : ∀ᵐ x ∂μ, x ∈ Set.Icc (-K) K := by
    rw [← hmix, QuartetMomentBridge.mixZeroAtom, ae_add_measure_iff] at hsupp
    rw [ae_iff]
    have hzero : ((1 / 6 : ℝ≥0∞) • μ) {x | ¬ x ∈ Set.Icc (-K) K} = 0 := ae_iff.mp hsupp.1
    rw [smul_apply, smul_eq_mul] at hzero
    have hne : (1 / 6 : ℝ≥0∞) ≠ 0 := by
      rw [one_div]; exact ENNReal.inv_ne_zero.mpr (by simp)
    exact (mul_eq_zero.mp hzero).resolve_left hne
  exact ⟨μ, hprob, hμsupp, hmix⟩

private lemma tendsto_localSet_card_atTop {p : ℕ → {q : ℕ // q.Prime ∧ q % 4 = 1}}
    (hp_top : Tendsto (fun n => (p n).val) atTop atTop) :
    Tendsto (fun n =>
      letI : Fact (p n).val.Prime := ⟨(p n).property.1⟩
      ((Spectral.localSet (ZMod (p n).val)).card : ℝ)) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun b => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hp_top.eventually (eventually_ge_atTop (4 * ⌈max b 0⌉₊ + 5)))
  refine ⟨N, fun n hn => ?_⟩
  let : Fact (p n).val.Prime := ⟨(p n).property.1⟩
  have h4 := Spectral.four_mul_card_localSet (K := ZMod (p n).val)
    (by simpa [ZMod.card] using (p n).property.2)
  rw [ZMod.card] at h4
  have hge := hN n hn
  have hcard : ⌈max b 0⌉₊ ≤ (Spectral.localSet (ZMod (p n).val)).card := by omega
  exact (le_max_left b 0).trans ((Nat.le_ceil (max b 0)).trans (by exact_mod_cast hcard))

/-- Unconditional Prokhorov extraction of a sign-subspace limiting probability measure `μ` on
`[-signOpRadius, signOpRadius]` directly from pointwise moment convergence along any sequence of
primes `p_n ≡ 1 (mod 4)` with `p_n → ∞`. -/
theorem exists_signSubspace_measure_of_moment_tendsto
    (hmellin : Quartet.MellinUniformBound) (b lam gam eta : ℝ)
    {M : ℕ → ℝ} (hM0 : M 0 = 1)
    {p : ℕ → {q : ℕ // q.Prime ∧ q % 4 = 1}}
    (hp_top : Tendsto (fun n => (p n).val) atTop atTop)
    (hlim : ∀ j : ℕ, 1 ≤ j →
      Tendsto (fun n =>
        letI : Fact (p n).val.Prime := ⟨(p n).property.1⟩
        6 * (((Quartet.signOp b lam gam eta (p n).val) ^ j).trace /
          (Spectral.localSet (ZMod (p n).val)).card)) atTop (𝓝 (M j))) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      (∀ᵐ x ∂μ, x ∈ Set.Icc (-(signOpRadius b lam gam eta)) (signOpRadius b lam gam eta)) ∧
      ∀ k : ℕ, ∫ x, x ^ k ∂μ = M k := by
  let R : ℝ := signOpRadius b lam gam eta
  have hR : 0 ≤ R := signOpRadius_nonneg b lam gam eta
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hp_top.eventually (eventually_ge_atTop 6))
  let q (n : ℕ) := p (n + N₀)
  have hq6 (n : ℕ) : 6 ≤ (q n).val := hN₀ (n + N₀) (Nat.le_add_left N₀ n)
  have hshift : Tendsto (fun n : ℕ => n + N₀) atTop atTop :=
    tendsto_atTop_atTop.mpr fun k => ⟨k, fun n hn => by omega⟩
  have hq_top : Tendsto (fun n => (q n).val) atTop atTop := hp_top.comp hshift
  let νProb (n : ℕ) : ProbabilityMeasure ℝ :=
    letI : Fact (q n).val.Prime := ⟨(q n).property.1⟩
    ⟨QuartetMomentBridge.signOpEmpiricalMeasure b lam gam eta (q n).val (q n).property.2,
      QuartetMomentBridge.isProbabilityMeasure_signOpEmpiricalMeasure b lam gam eta
        (q n).val (q n).property.2 (hq6 n)⟩
  have hsupp_n (n : ℕ) : ∀ᵐ x ∂(νProb n : Measure ℝ), x ∈ Set.Icc (-R) R := by
    let : Fact (q n).val.Prime := ⟨(q n).property.1⟩
    exact signOpEmpiricalMeasure_ae_mem_Icc hmellin b lam gam eta (q n).val (q n).property.2
  let S : Set (ProbabilityMeasure ℝ) := {μ | ∀ _ : ℕ, μ (Set.Icc (-R) R)ᶜ ≤ 0}
  have hcomp : IsCompact S :=
    isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
      (u := fun _ : ℕ => (0 : NNReal))
      (K := fun _ : ℕ => Set.Icc (-R) R)
      tendsto_const_nhds
      (fun _ => isCompact_Icc)
      (Or.inr fun _ _ _ => Set.Subset.rfl)
  have hmem : ∀ n : ℕ, νProb n ∈ S := fun n _ => by
    refine le_of_eq ((ProbabilityMeasure.null_iff_toMeasure_null _ _).mpr ?_)
    exact ae_iff.mp (hsupp_n n)
  obtain ⟨ν, hνS, σ, hσ, htend⟩ := hcomp.isSeqCompact hmem
  have hν_supp : ∀ᵐ x ∂(ν : Measure ℝ), x ∈ Set.Icc (-R) R := by
    have hzero : (ν : Measure ℝ) (Set.Icc (-R) R)ᶜ = 0 :=
      (ProbabilityMeasure.null_iff_toMeasure_null ν (Set.Icc (-R) R)ᶜ).mp
        (le_antisymm (hνS 0) bot_le)
    exact ae_iff.mpr hzero
  have hqσ_top : Tendsto (fun n => (q (σ n)).val) atTop atTop :=
    hq_top.comp hσ.tendsto_atTop
  have hD_top := tendsto_localSet_card_atTop hqσ_top
  have htr_tend : Tendsto (fun n =>
      letI : Fact (q (σ n)).val.Prime := ⟨(q (σ n)).property.1⟩
      (Quartet.signProj (ZMod (q (σ n)).val)).trace /
        (Spectral.localSet (ZMod (q (σ n)).val)).card) atTop (𝓝 (1 / 6 : ℝ)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      ((tendsto_const_nhds (x := (5 : ℝ))).div_atTop
        (hD_top.const_mul_atTop (by norm_num : (0 : ℝ) < 3)))
    let : Fact (q (σ n)).val.Prime := ⟨(q (σ n)).property.1⟩
    have h4 := Spectral.four_mul_card_localSet (K := ZMod (q (σ n)).val)
      (by simpa [ZMod.card] using (q (σ n)).property.2)
    rw [ZMod.card] at h4
    have h6 := hq6 (σ n)
    have hD_pos : 0 < (Spectral.localSet (ZMod (q (σ n)).val)).card := by omega
    simpa only [Real.norm_eq_abs] using abs_signProj_trace_div_sub_one_sixth hD_pos
  have htent : ∀ m : ℕ, (5 / 6 : ℝ) ≤ ∫ x, zeroTent m x ∂(ν : Measure ℝ) := by
    intro m
    have hweak := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend) (zeroTent m)
    have hlow_lim : Tendsto (fun n =>
        letI : Fact (q (σ n)).val.Prime := ⟨(q (σ n)).property.1⟩
        1 - (Quartet.signProj (ZMod (q (σ n)).val)).trace /
          (Spectral.localSet (ZMod (q (σ n)).val)).card) atTop (𝓝 (5 / 6 : ℝ)) := by
      simpa only [show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub htr_tend
    refine le_of_tendsto_of_tendsto hlow_lim hweak (Eventually.of_forall fun n => ?_)
    let : Fact (q (σ n)).val.Prime := ⟨(q (σ n)).property.1⟩
    have hq4 : Fintype.card (ZMod (q (σ n)).val) % 4 = 1 := by
      simpa [ZMod.card] using (q (σ n)).property.2
    have h4 := Spectral.four_mul_card_localSet (K := ZMod (q (σ n)).val) hq4
    rw [ZMod.card] at h4
    have h6 := hq6 (σ n)
    have hD_pos : 0 < (Spectral.localSet (ZMod (q (σ n)).val)).card := by omega
    have hD_posR : (0 : ℝ) < (Spectral.localSet (ZMod (q (σ n)).val)).card := by
      exact_mod_cast hD_pos
    have hP_herm : (Quartet.signProj (ZMod (q (σ n)).val)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Quartet.signProj_isSymm.eq
    have hA_herm := Quartet.signOp_isHermitian (b := b) (lam := lam) (gam := gam) (eta := eta)
      (q (σ n)).property.2
    have hker := card_zero_eigenvalues_ge_of_proj_compression hP_herm
      (Quartet.signProj_mul_self hq4) hA_herm
    rw [Fintype.card_coe] at hker
    have hint : ∫ x, zeroTent m x ∂(νProb (σ n) : Measure ℝ) =
        (∑ i : Spectral.localSet (ZMod (q (σ n)).val), zeroTent m (hA_herm.eigenvalues i)) /
          (Spectral.localSet (ZMod (q (σ n)).val)).card := by
      change ∫ x, zeroTent m x ∂QuartetMomentBridge.empiricalSpectralMeasure hA_herm = _
      rw [QuartetMomentBridge.integral_empiricalSpectralMeasure, Fintype.card_coe]
    dsimp only [Function.comp_apply]
    rw [hint]
    have hsum_ge : ((Finset.univ.filter fun i : Spectral.localSet (ZMod (q (σ n)).val) =>
          hA_herm.eigenvalues i = 0).card : ℝ) ≤
        ∑ i : Spectral.localSet (ZMod (q (σ n)).val), zeroTent m (hA_herm.eigenvalues i) := by
      calc ((Finset.univ.filter fun i => hA_herm.eigenvalues i = 0).card : ℝ)
          = ∑ _i ∈ Finset.univ.filter fun i => hA_herm.eigenvalues i = 0, (1 : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = ∑ i ∈ Finset.univ.filter fun i => hA_herm.eigenvalues i = 0,
              zeroTent m (hA_herm.eigenvalues i) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [(Finset.mem_filter.mp hi).2]
              simp [zeroTent]
        _ ≤ ∑ i : Spectral.localSet (ZMod (q (σ n)).val), zeroTent m (hA_herm.eigenvalues i) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => le_max_right _ _
    have hdiv := div_le_div_of_nonneg_right (hker.trans hsum_ge) hD_posR.le
    rwa [sub_div, div_self hD_posR.ne'] at hdiv
  have hatom : (5 / 6 : ℝ≥0∞) ≤ (ν : Measure ℝ) {0} := by
    have h := measure_singleton_zero_ge_of_tent htent
    rwa [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat] at h
  obtain ⟨μ, hμ_prob, hμ_supp, hmix⟩ := exists_demixZeroAtom hν_supp hatom
  refine ⟨μ, hμ_prob, hμ_supp, fun k => ?_⟩
  cases k with
  | zero =>
    have : IsProbabilityMeasure μ := hμ_prob
    simp [hM0]
  | succ j =>
    have hj : 1 ≤ j + 1 := Nat.succ_pos j
    have hweak_pow := QuartetMomentBridge.tendsto_integral_pow_of_weak_tendsto hR htend
      (fun n => hsupp_n (σ n)) hν_supp (j + 1)
    have hconv_sub : Tendsto (fun n => ∫ x, x ^ (j + 1) ∂(νProb (σ n) : Measure ℝ)) atTop
        (𝓝 (M (j + 1) / 6)) := by
      have h1 := ((hlim (j + 1) hj).comp (hshift.comp hσ.tendsto_atTop)).div_const 6
      refine h1.congr fun n => ?_
      let : Fact (q (σ n)).val.Prime := ⟨(q (σ n)).property.1⟩
      change 6 * (((Quartet.signOp b lam gam eta (q (σ n)).val) ^ (j + 1)).trace /
          (Spectral.localSet (ZMod (q (σ n)).val)).card) / 6 = _
      rw [mul_div_cancel_left₀ _ (by norm_num : (6 : ℝ) ≠ 0)]
      exact (QuartetMomentBridge.integral_pow_signOpEmpiricalMeasure b lam gam eta
        (q (σ n)).val (q (σ n)).property.2 (j + 1)).symm
    have hν_eq : ∫ x, x ^ (j + 1) ∂(ν : Measure ℝ) = M (j + 1) / 6 :=
      tendsto_nhds_unique hweak_pow hconv_sub
    have : IsProbabilityMeasure μ := hμ_prob
    rw [← hmix, QuartetMomentBridge.integral_pow_mixZeroAtom hμ_supp (j + 1),
      zero_pow (Nat.succ_ne_zero j), mul_zero, add_zero] at hν_eq
    linarith

private lemma tendsto_rpow_neg_half_nat :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b => ?_
    refine ⟨⌈max b 0 ^ 2⌉₊, fun n hn => ?_⟩
    have hsq : max b 0 ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    exact (le_max_left b 0).trans (Real.le_sqrt_of_sq_le hsq)
  refine (tendsto_inv_atTop_zero.comp hsqrt).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [Function.comp_apply, Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg n)]

/-- Unconditional Prokhorov extraction of a sign-subspace limiting probability measure `μ` on
`[-signOpRadius, signOpRadius]` directly from doubly-logarithmic moment convergence `hconv`,
completely eliminating any separate measure-realization hypothesis `hreal`. -/
theorem exists_signSubspace_measure_of_logLog_conv
    (hmellin : Quartet.MellinUniformBound) (b lam gam eta : ℝ)
    {M : ℕ → ℝ} (hM0 : M 0 = 1)
    (hconv : ∀ K' : ℝ, 0 < K' → ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 < A ∧
      ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p → p % 4 = 1 →
        ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ K' * Real.log (Real.log p) →
          |6 * (((Quartet.signOp b lam gam eta p) ^ j).trace /
              (Spectral.localSet (ZMod p)).card) - M j| ≤
            (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C * (1 + (j : ℝ)) ^ A)) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      (∀ᵐ x ∂μ, x ∈ Set.Icc (-(signOpRadius b lam gam eta)) (signOpRadius b lam gam eta)) ∧
      ∀ k : ℕ, ∫ x, x ^ k ∂μ = M k := by
  refine exists_signSubspace_measure_of_moment_tendsto hmellin b lam gam eta hM0
    primeModFourSeq_tendsto_atTop fun j hj => ?_
  obtain ⟨C, _, A, _, N, hN⟩ := hconv 1 one_pos
  have hloglog :
      Tendsto (fun n => Real.log (Real.log ((primeModFourSeq n).val : ℝ))) atTop atTop :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp
      (tendsto_natCast_atTop_atTop.comp primeModFourSeq_tendsto_atTop)
  have herr : Tendsto (fun n =>
      ((primeModFourSeq n).val : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C * (1 + (j : ℝ)) ^ A))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, zero_mul] using
      (tendsto_rpow_neg_half_nat.comp primeModFourSeq_tendsto_atTop).mul_const
        (Real.exp (C * (1 + (j : ℝ)) ^ A))
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ herr
  filter_upwards [primeModFourSeq_tendsto_atTop.eventually (eventually_ge_atTop N),
    hloglog.eventually (eventually_ge_atTop (j : ℝ))] with n hn hlog
  let : Fact (primeModFourSeq n).val.Prime := ⟨(primeModFourSeq n).property.1⟩
  have h := hN (primeModFourSeq n).val hn (primeModFourSeq n).property.2 j hj
    (by simpa only [one_mul] using hlog)
  simpa only [Real.norm_eq_abs] using h

end ProkhorovDemixing

/-! ## Section 3: Explicit noncrossing power-series expansion of `ncResolvent` -/

section NoncrossingMoments

section CornerNeumann

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Corner powers `P, A, A², ...` inside `M.dom`. -/
def cornerPow (M : SubordinationModel H) : ℕ → M.dom
  | 0 => M.projection
  | m + 1 => cornerPow M m * ⟨M.A, M.memA⟩

omit [CompleteSpace H] in
theorem cornerPow_zero (M : SubordinationModel H) : cornerPow M 0 = M.projection := rfl

omit [CompleteSpace H] in
theorem cornerPow_succ (M : SubordinationModel H) (m : ℕ) :
    cornerPow M (m + 1) = cornerPow M m * ⟨M.A, M.memA⟩ := rfl

omit [CompleteSpace H] in
theorem projection_mul_cornerPow (M : SubordinationModel H) (m : ℕ) :
    M.projection * cornerPow M m = cornerPow M m := by
  induction m with
  | zero => exact Subtype.ext M.proj
  | succ m ih => rw [cornerPow_succ, ← mul_assoc, ih]

omit [CompleteSpace H] in
theorem mul_A_cornerPow (M : SubordinationModel H) (m : ℕ) :
    (⟨M.A, M.memA⟩ : M.dom) * cornerPow M m = cornerPow M (m + 1) := by
  induction m with
  | zero =>
    rw [cornerPow_succ, cornerPow_zero]
    exact Subtype.ext (M.rightA.trans M.leftA.symm)
  | succ m ih =>
    rw [cornerPow_succ, ← mul_assoc, ih]
    rfl

omit [CompleteSpace H] in
theorem norm_cornerPow_le (M : SubordinationModel H) (m : ℕ) :
    ‖cornerPow M m‖ ≤ ‖M.A‖ ^ m := by
  induction m with
  | zero => simpa only [cornerPow_zero, pow_zero] using M.projection_norm_le_one
  | succ m ih =>
    rw [cornerPow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

omit [CompleteSpace H] in
theorem summable_norm_cornerPow (M : SubordinationModel H) {w : ℝ} (hw : ‖M.A‖ < w) :
    Summable (fun m : ℕ => ‖w⁻¹ ^ (m + 1) • cornerPow M m‖) := by
  have hw0 : 0 < w := (norm_nonneg M.A).trans_lt hw
  have hq : ‖M.A‖ * w⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hw0]
    exact hw
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
    ((summable_geometric_of_lt_one (by positivity) hq).mul_right w⁻¹)
  rw [show ‖w⁻¹ ^ (m + 1) • cornerPow M m‖ =
      ‖w⁻¹ ^ (m + 1) • (cornerPow M m : H →L[ℝ] H)‖ from rfl,
    norm_smul, norm_pow, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw0),
    mul_pow, pow_succ, mul_comm (w⁻¹ ^ m) w⁻¹, mul_assoc, mul_comm w⁻¹]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hw0.le)
  rw [mul_comm (w⁻¹ ^ m)]
  exact mul_le_mul_of_nonneg_right (norm_cornerPow_le M m) (pow_nonneg (inv_nonneg.mpr hw0.le) m)

omit [CompleteSpace H] in
theorem tsum_norm_cornerPow_le (M : SubordinationModel H) {w : ℝ} (hw : ‖M.A‖ < w) :
    (∑' m : ℕ, w⁻¹ ^ (m + 1) * ‖cornerPow M m‖) ≤ (w - ‖M.A‖)⁻¹ := by
  have hw0 : 0 < w := (norm_nonneg M.A).trans_lt hw
  have hq : ‖M.A‖ * w⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hw0]
    exact hw
  have hgeom := (hasSum_geometric_of_lt_one (by positivity) hq).mul_right w⁻¹
  have hs : Summable (fun m : ℕ => w⁻¹ ^ (m + 1) * ‖cornerPow M m‖) := by
    refine (summable_norm_cornerPow M hw).congr fun m => ?_
    rw [show ‖w⁻¹ ^ (m + 1) • cornerPow M m‖ =
        ‖w⁻¹ ^ (m + 1) • (cornerPow M m : H →L[ℝ] H)‖ from rfl,
      norm_smul, norm_pow, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw0)]
    rfl
  have hle : (∑' m : ℕ, w⁻¹ ^ (m + 1) * ‖cornerPow M m‖) ≤
      (1 - ‖M.A‖ * w⁻¹)⁻¹ * w⁻¹ := by
    rw [← hgeom.tsum_eq]
    refine hs.tsum_le_tsum (fun m => ?_) hgeom.summable
    rw [mul_pow, pow_succ, mul_comm (w⁻¹ ^ m) w⁻¹, mul_assoc, mul_comm w⁻¹]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hw0.le)
    rw [mul_comm (w⁻¹ ^ m)]
    exact mul_le_mul_of_nonneg_right (norm_cornerPow_le M m) (pow_nonneg (inv_nonneg.mpr hw0.le) m)
  refine hle.trans (le_of_eq ?_)
  rw [← mul_inv, sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hw0.ne', mul_one]

/-- Neumann expansion of the zero-extended corner inverse `M.cornerInverse w 0` in powers of
`w⁻¹` for `‖M.A‖ + 1 < w`. -/
theorem hasSum_cornerInverse_zero (M : SubordinationModel H) {w : ℝ} (hw : ‖M.A‖ + 1 < w) :
    HasSum (fun m : ℕ => w⁻¹ ^ (m + 1) • cornerPow M m) (M.cornerInverse w 0) := by
  let : CompleteSpace M.dom := M.closed.completeSpace_coe
  have hwA : ‖M.A‖ < w := by linarith
  have hw0 : 0 < w := (norm_nonneg M.A).trans_lt hwA
  have hsn := summable_norm_cornerPow M hwA
  have hs : Summable (fun m : ℕ => w⁻¹ ^ (m + 1) • cornerPow M m) := hsn.of_norm
  obtain ⟨S, hS⟩ := hs
  have hPS : M.projection * S = S := by
    have h1 := (hS.mul_left M.projection).congr_fun fun m => by
      rw [mul_smul_comm, projection_mul_cornerPow]
    exact h1.unique hS
  have hAS : HasSum (fun m : ℕ => w⁻¹ ^ (m + 1) • cornerPow M (m + 1))
      (⟨M.A, M.memA⟩ * S) :=
    (hS.mul_left ⟨M.A, M.memA⟩).congr_fun fun m => by
      rw [mul_smul_comm, mul_A_cornerPow]
  have hwS : HasSum (fun m : ℕ => w⁻¹ ^ m • cornerPow M m) (w • S) :=
    (hS.const_smul w).congr_fun fun m => by
      rw [smul_smul, pow_succ', ← mul_assoc, mul_inv_cancel₀ hw0.ne', one_mul]
  have hshift := (hasSum_nat_add_iff (f := fun m : ℕ => w⁻¹ ^ m • cornerPow M m) 1).mp hAS
  rw [Finset.sum_range_one, pow_zero, one_smul, cornerPow_zero] at hshift
  have hrel : w • S = ⟨M.A, M.memA⟩ * S + M.projection := hwS.unique hshift
  have hWS : (w • M.projection - ⟨M.A, M.memA⟩) * S = M.projection := by
    rw [sub_mul, smul_mul_assoc, hPS, hrel, add_sub_cancel_left]
  let Δ : M.dom := M.cornerInverse w 0 - S
  have hPΔ : M.projection * Δ = Δ := by
    rw [mul_sub, M.projection_cornerInverse, hPS]
  have hWΔ : (w • M.projection - ⟨M.A, M.memA⟩) * Δ = 0 := by
    rw [mul_sub, M.mul_cornerInverse_zero hw, hWS, sub_self]
  have hmulΔ : w • Δ = ⟨M.A, M.memA⟩ * Δ := by
    rw [sub_mul, smul_mul_assoc, hPΔ] at hWΔ
    exact sub_eq_zero.mp hWΔ
  have hnormΔ : w * ‖Δ‖ ≤ ‖M.A‖ * ‖Δ‖ := by
    calc w * ‖Δ‖ = ‖w • (Δ : H →L[ℝ] H)‖ := by rw [norm_smul, Real.norm_of_nonneg hw0.le]; rfl
      _ = ‖w • Δ‖ := rfl
      _ = ‖(⟨M.A, M.memA⟩ : M.dom) * Δ‖ := by rw [hmulΔ]
      _ ≤ ‖M.A‖ * ‖Δ‖ := norm_mul_le _ _
  have hΔ0 : Δ = 0 := by
    rw [← norm_eq_zero]
    nlinarith [norm_nonneg Δ]
  have hSeq : S = M.cornerInverse w 0 := (sub_eq_zero.mp hΔ0).symm
  rwa [hSeq] at hS

end CornerNeumann

section NoncrossingExpansion

/-- Coefficient of `t ^ (n + e + 1)` in `ncWordVal κ ι E D n` when `D = ∑' m, t ^ (m + 1) • a m`.
-/
def ncWordExcess {B R : Type*} [CommRing B] [Ring R] [Algebra ℝ B] [Algebra ℝ R]
    (κ : ℕ → ℝ) (ι : B →ₗ[ℝ] R) (E : R →ₗ[ℝ] B) (a : ℕ → R) : ℕ → ℕ → R
  | 0, e => a e
  | n + 1, e =>
    ∑ j ∈ Finset.range (n + 1),
      ∑ r ∈ (Finset.Nat.antidiagonalTuple (j + 1) (n - j)).attach,
        ∑ d ∈ Finset.Nat.antidiagonalTuple (j + 2) e,
          blockTerm κ ι E (a (d 0)) (fun i : Fin (j + 1) =>
            ncWordExcess κ ι E a (r.val i) (d i.succ))
termination_by n _ => n
decreasing_by exact gap_lt r.property i

theorem ncWordExcess_zero {B R : Type*} [CommRing B] [Ring R] [Algebra ℝ B] [Algebra ℝ R]
    (κ : ℕ → ℝ) (ι : B →ₗ[ℝ] R) (E : R →ₗ[ℝ] B) (a : ℕ → R) (e : ℕ) :
    ncWordExcess κ ι E a 0 e = a e := by
  rw [ncWordExcess]

theorem ncWordExcess_succ {B R : Type*} [CommRing B] [Ring R] [Algebra ℝ B] [Algebra ℝ R]
    (κ : ℕ → ℝ) (ι : B →ₗ[ℝ] R) (E : R →ₗ[ℝ] B) (a : ℕ → R) (n e : ℕ) :
    ncWordExcess κ ι E a (n + 1) e =
      ∑ j ∈ Finset.range (n + 1),
        ∑ r ∈ Finset.Nat.antidiagonalTuple (j + 1) (n - j),
          ∑ d ∈ Finset.Nat.antidiagonalTuple (j + 2) e,
            blockTerm κ ι E (a (d 0)) (fun i : Fin (j + 1) =>
              ncWordExcess κ ι E a (r i) (d i.succ)) := by
  rw [ncWordExcess]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Finset.sum_attach (Finset.Nat.antidiagonalTuple (j + 1) (n - j)) (fun r =>
    ∑ d ∈ Finset.Nat.antidiagonalTuple (j + 2) e,
      blockTerm κ ι E (a (d 0)) (fun i : Fin (j + 1) =>
        ncWordExcess κ ι E a (r i) (d i.succ)))

private lemma blockTerm_smul {B R : Type*} [CommRing B] [Ring R] [Algebra ℝ B] [Algebra ℝ R]
    (κ : ℕ → ℝ) (ι : B →ₗ[ℝ] R) (E : R →ₗ[ℝ] B) {j : ℕ}
    (c₀ : ℝ) (D : R) (c : Fin (j + 1) → ℝ) (v : Fin (j + 1) → R) :
    blockTerm κ ι E (c₀ • D) (fun i => c i • v i) =
      (c₀ * ∏ i : Fin (j + 1), c i) • blockTerm κ ι E D v := by
  have hprod : (∏ i : Fin j, c i.castSucc • E (v i.castSucc)) =
      (∏ i : Fin j, c i.castSucc) • ∏ i : Fin j, E (v i.castSucc) := by
    simp_rw [Algebra.smul_def, Finset.prod_mul_distrib, map_prod]
  simp only [blockTerm, map_smul, hprod, smul_mul_assoc, mul_smul_comm, smul_smul,
    Fin.prod_univ_castSucc]
  congr 1
  ring

private lemma norm_blockTerm_le {B R : Type*} [NormedCommRing B] [NormedRing R]
    [NormedAlgebra ℝ B] [NormedAlgebra ℝ R]
    (κ : ℕ → ℝ) (ι : B →L[ℝ] R) (E : R →L[ℝ] B) (D : R) {j : ℕ} (v : Fin (j + 1) → R) :
    ‖blockTerm κ ι.toLinearMap E.toLinearMap D v‖ ≤
      (‖ι‖ * (1 + ‖(1 : B)‖)) * |κ (j + 1)| * ‖E‖ ^ j * ‖D‖ * ∏ i, ‖v i‖ := by
  let y := fun i : Fin j => E (v i.castSucc)
  have hy : ‖∏ i, y i‖ ≤ (1 + ‖(1 : B)‖) * ∏ i, ‖y i‖ := by
    by_cases h : (Finset.univ : Finset (Fin j)).Nonempty
    · exact (Finset.norm_prod_le' _ h _).trans
        (le_mul_of_one_le_left (by positivity) (by simp))
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.prod_empty, Finset.prod_empty, mul_one]
      exact le_add_of_nonneg_left zero_le_one
  have he : (∏ i, ‖y i‖) ≤ ‖E‖ ^ j * ∏ i : Fin j, ‖v i.castSucc‖ := by
    calc (∏ i, ‖y i‖)
        ≤ ∏ i : Fin j, ‖E‖ * ‖v i.castSucc‖ := by
          gcongr with i
          exact E.le_opNorm _
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  change ‖κ (j + 1) • (D * ι (∏ i, y i) * v (Fin.last j))‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, Fin.prod_univ_castSucc (fun i => ‖v i‖)]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (abs_nonneg _)) ?_
  refine le_trans (b := |κ (j + 1)| * (‖D‖ * (‖ι‖ * ((1 + ‖(1 : B)‖) *
      (‖E‖ ^ j * ∏ i : Fin j, ‖v i.castSucc‖))) * ‖v (Fin.last j)‖)) ?_
    (le_of_eq (by ring))
  gcongr
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
    ((ι.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (hy.trans (mul_le_mul_of_nonneg_left he (by positivity))) (norm_nonneg _)))
    (norm_nonneg _))

private def triFinset (K : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range K ×ˢ Finset.range K).filter fun p => p.1 + p.2 < K

private lemma mem_triFinset {K : ℕ} {p : ℕ × ℕ} : p ∈ triFinset K ↔ p.1 + p.2 < K := by
  simp only [triFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

private lemma triangle_part0_le {B R : Type*} [NormedCommRing B] [NormedRing R]
    [NormedAlgebra ℝ B] [NormedAlgebra ℝ R]
    (κ : ℕ → ℝ) (ι : B →L[ℝ] R) (E : R →L[ℝ] B) (a : ℕ → R)
    {t : ℝ} (ht : 0 ≤ t) (ha : Summable fun e => t ^ (e + 1) * ‖a e‖) (K : ℕ) :
    (∑ p ∈ (triFinset (K + 1)).filter (fun p => p.1 = 0),
      t ^ (p.1 + p.2 + 1) * ‖ncWordExcess κ ι.toLinearMap E.toLinearMap a p.1 p.2‖) ≤
      ∑' e, t ^ (e + 1) * ‖a e‖ := by
  have hbij :
      (∑ p ∈ (triFinset (K + 1)).filter (fun p => p.1 = 0),
        t ^ (p.1 + p.2 + 1) * ‖ncWordExcess κ ι.toLinearMap E.toLinearMap a p.1 p.2‖) =
      ∑ e ∈ Finset.range (K + 1), t ^ (e + 1) * ‖a e‖ := by
    symm
    refine Finset.sum_bij (fun e _ => (0, e)) ?_ ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_filter, mem_triFinset]
      have := Finset.mem_range.mp he
      exact ⟨by omega, rfl⟩
    · intro _ _ _ _ h; exact (Prod.mk.inj h).2
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨htri, hp0⟩
      rw [mem_triFinset] at htri
      exact ⟨p.2, Finset.mem_range.mpr (by omega), Prod.ext hp0.symm rfl⟩
    · intro e _
      rw [zero_add, ncWordExcess_zero]
  rw [hbij]
  exact ha.sum_le_tsum (Finset.range (K + 1)) (fun _ _ => by positivity)

private lemma triangle_part1_eq (K : ℕ) (f : ℕ × ℕ → ℝ) :
    (∑ p ∈ (triFinset (K + 1)).filter (fun p => ¬ p.1 = 0), f p) =
      ∑ q ∈ triFinset K, f (q.1 + 1, q.2) := by
  symm
  refine Finset.sum_bij (fun q _ => (q.1 + 1, q.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro q hq
    rw [Finset.mem_filter, mem_triFinset]
    have := mem_triFinset.mp hq
    exact ⟨by omega, Nat.succ_ne_zero _⟩
  · intro q₁ _ q₂ _ h
    exact Prod.ext (Nat.succ.inj (Prod.mk.inj h).1) (Prod.mk.inj h).2
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨htri, hp0⟩
    rw [mem_triFinset] at htri
    cases h1 : p.1 with
    | zero => exact (hp0 h1).elim
    | succ n =>
      exact ⟨(n, p.2), mem_triFinset.mpr (by omega), Prod.ext h1.symm rfl⟩

private lemma triangle_partial_bound {B R : Type*} [NormedCommRing B] [NormedRing R]
    [NormedAlgebra ℝ B] [NormedAlgebra ℝ R]
    (κ : ℕ → ℝ) (ι : B →L[ℝ] R) (E : R →L[ℝ] B) (a : ℕ → R)
    {t r m : ℝ} (ht : 0 ≤ t) (hm : 0 ≤ m)
    (hs : Summable fun j => |κ (j + 1)| * r ^ j)
    (ha : Summable fun e => t ^ (e + 1) * ‖a e‖)
    (hEm : ‖E‖ * m ≤ r)
    (hA : (∑' e, t ^ (e + 1) * ‖a e‖) +
      (∑' e, t ^ (e + 1) * ‖a e‖) * (‖ι‖ * (1 + ‖(1 : B)‖)) *
        (∑' j, |κ (j + 1)| * r ^ j) * m ≤ m) (K : ℕ) :
    (∑ p ∈ triFinset K,
      t ^ (p.1 + p.2 + 1) * ‖ncWordExcess κ ι.toLinearMap E.toLinearMap a p.1 p.2‖) ≤ m := by
  classical
  let f : ℕ × ℕ → ℝ := fun p =>
    t ^ (p.1 + p.2 + 1) * ‖ncWordExcess κ ι.toLinearMap E.toLinearMap a p.1 p.2‖
  have hf_nn : ∀ p, 0 ≤ f p := fun p => by dsimp only [f]; positivity
  let C : ℝ := ‖ι‖ * (1 + ‖(1 : B)‖)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  change (∑ p ∈ triFinset K, f p) ≤ m
  induction K with
  | zero =>
    have hempty : triFinset 0 = ∅ := by ext p; simp [mem_triFinset]
    rw [hempty, Finset.sum_empty]
    exact hm
  | succ K ih =>
    have hsplit := (Finset.sum_filter_add_sum_filter_not (triFinset (K + 1))
      (fun p : ℕ × ℕ => p.1 = 0) f).symm
    rw [hsplit]
    have hpart0 : (∑ p ∈ (triFinset (K + 1)).filter (fun p => p.1 = 0), f p) ≤
        ∑' e, t ^ (e + 1) * ‖a e‖ :=
      triangle_part0_le κ ι E a ht ha K
    have hpart1_eq : (∑ p ∈ (triFinset (K + 1)).filter (fun p => ¬ p.1 = 0), f p) =
        ∑ q ∈ triFinset K, f (q.1 + 1, q.2) :=
      triangle_part1_eq K f
    let S_K : Finset (Σ q : ℕ × ℕ, Σ j : ℕ, (Fin (j + 1) → ℕ) × (Fin (j + 2) → ℕ)) :=
      (triFinset K).sigma fun q =>
        (Finset.range (q.1 + 1)).sigma fun j =>
          Finset.Nat.antidiagonalTuple (j + 1) (q.1 - j) ×ˢ
            Finset.Nat.antidiagonalTuple (j + 2) q.2
    let term : (Σ q : ℕ × ℕ, Σ j : ℕ, (Fin (j + 1) → ℕ) × (Fin (j + 2) → ℕ)) → ℝ :=
      fun z => C * |κ (z.2.1 + 1)| * ‖E‖ ^ z.2.1 *
        (t ^ (z.2.2.2 0 + 1) * ‖a (z.2.2.2 0)‖) *
        ∏ i : Fin (z.2.1 + 1), f (z.2.2.1 i, z.2.2.2 i.succ)
    have hpart1_le : (∑ q ∈ triFinset K, f (q.1 + 1, q.2)) ≤ ∑ z ∈ S_K, term z := by
      rw [Finset.sum_sigma]
      refine Finset.sum_le_sum fun q _ => ?_
      rw [Finset.sum_sigma]
      dsimp only [f]
      rw [ncWordExcess_succ]
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [Finset.sum_product]
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr => ?_
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      have hj_le : j ≤ q.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hr_sum : ∑ i : Fin (j + 1), r i = q.1 - j := Finset.Nat.mem_antidiagonalTuple.mp hr
      have hd_sum : d 0 + ∑ i : Fin (j + 1), d i.succ = q.2 := by
        rw [← Fin.sum_univ_succ]
        exact Finset.Nat.mem_antidiagonalTuple.mp hd
      have hexp : q.1 + 1 + q.2 + 1 =
          (d 0 + 1) + ∑ i : Fin (j + 1), (r i + d i.succ + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hr_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        omega
      have ht_split : t ^ (q.1 + 1 + q.2 + 1) =
          t ^ (d 0 + 1) * ∏ i : Fin (j + 1), t ^ (r i + d i.succ + 1) := by
        rw [hexp, pow_add, Finset.prod_pow_eq_pow_sum]
      have hnb := norm_blockTerm_le κ ι E (a (d 0))
        (fun i : Fin (j + 1) => ncWordExcess κ ι.toLinearMap E.toLinearMap a (r i) (d i.succ))
      refine (mul_le_mul_of_nonneg_left hnb (by positivity)).trans (le_of_eq ?_)
      rw [ht_split]
      dsimp only [term, f, C]
      rw [Finset.prod_mul_distrib]
      ring
    let Target := Σ j : Fin K, Fin K × (Fin (j.val + 1) → triFinset K)
    let Tval : Target → ℝ := fun y =>
      C * |κ (y.1.val + 1)| * ‖E‖ ^ y.1.val *
        (t ^ (y.2.1.val + 1) * ‖a y.2.1.val‖) *
        ∏ i : Fin (y.1.val + 1), f (y.2.2 i).val
    have hTval_nn : ∀ y : Target, 0 ≤ Tval y := fun y => by
      dsimp only [Tval]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC (abs_nonneg _))
        (by positivity)) (by positivity))
        (Finset.prod_nonneg fun _ _ => hf_nn _)
    let φ : {z // z ∈ S_K} → Target := fun z =>
      have hmem1 := Finset.mem_sigma.mp z.property
      have htri : z.val.1.1 + z.val.1.2 < K := mem_triFinset.mp hmem1.1
      have hmem2 := Finset.mem_sigma.mp hmem1.2
      have hj_lt : z.val.2.1 < z.val.1.1 + 1 := Finset.mem_range.mp hmem2.1
      have hmem3 := Finset.mem_product.mp hmem2.2
      have hr_sum := Finset.Nat.mem_antidiagonalTuple.mp hmem3.1
      have hd_sum := Finset.Nat.mem_antidiagonalTuple.mp hmem3.2
      let j : Fin K := ⟨z.val.2.1, by omega⟩
      let m0 : Fin K := ⟨z.val.2.2.2 0, by
        have h0 : z.val.2.2.2 0 ≤ ∑ l, z.val.2.2.2 l :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
        omega⟩
      let g : Fin (j.val + 1) → triFinset K := fun i =>
        ⟨(z.val.2.2.1 i, z.val.2.2.2 i.succ), mem_triFinset.mpr (by
          have hri : z.val.2.2.1 i ≤ ∑ l, z.val.2.2.1 l :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          have hdi : z.val.2.2.2 i.succ ≤ ∑ l, z.val.2.2.2 l :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i.succ)
          omega)⟩
      ⟨j, m0, g⟩
    have hφ_inj : Function.Injective φ := by
      rintro ⟨⟨⟨n₁, e₁⟩, ⟨j₁, r₁, d₁⟩⟩, hz₁⟩ ⟨⟨⟨n₂, e₂⟩, ⟨j₂, r₂, d₂⟩⟩, hz₂⟩ h
      have hj_eq : j₁ = j₂ := congrArg (fun y : Target => y.1.val) h
      subst hj_eq
      have h2 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
      have hd0 : d₁ 0 = d₂ 0 := congrArg (fun p : Fin K × _ => p.1.val) h2
      have hg : ∀ i : Fin (j₁ + 1), (r₁ i, d₁ i.succ) = (r₂ i, d₂ i.succ) := fun i =>
        congrArg (fun p : Fin K × (Fin (j₁ + 1) → triFinset K) => (p.2 i).val) h2
      have hr_eq : r₁ = r₂ := funext fun i => (Prod.mk.inj (hg i)).1
      have hd_eq : d₁ = d₂ := funext fun l =>
        Fin.cases hd0 (fun i => (Prod.mk.inj (hg i)).2) l
      have h1m := Finset.mem_sigma.mp hz₁
      have h1m2 := Finset.mem_sigma.mp h1m.2
      have h1m3 := Finset.mem_product.mp h1m2.2
      have h2m := Finset.mem_sigma.mp hz₂
      have h2m2 := Finset.mem_sigma.mp h2m.2
      have h2m3 := Finset.mem_product.mp h2m2.2
      have hj1 : j₁ ≤ n₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp h1m2.1)
      have hj2 : j₁ ≤ n₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp h2m2.1)
      have hr1 := Finset.Nat.mem_antidiagonalTuple.mp h1m3.1
      have hr2 := Finset.Nat.mem_antidiagonalTuple.mp h2m3.1
      have hd1 := Finset.Nat.mem_antidiagonalTuple.mp h1m3.2
      have hd2 := Finset.Nat.mem_antidiagonalTuple.mp h2m3.2
      dsimp only at hr1 hr2 hd1 hd2
      have hn_eq : n₁ = n₂ := by rw [hr_eq] at hr1; omega
      have he_eq : e₁ = e₂ := by rw [hd_eq] at hd1; omega
      subst hn_eq; subst he_eq; subst hr_eq; subst hd_eq
      rfl
    have hsum_target : (∑ z ∈ S_K, term z) ≤ ∑ y : Target, Tval y := by
      calc ∑ z ∈ S_K, term z
          = ∑ z ∈ S_K.attach, Tval (φ z) := by
              rw [← Finset.sum_attach S_K term]
        _ = ∑ y ∈ S_K.attach.image φ, Tval y :=
              (Finset.sum_image fun _ _ _ _ h => hφ_inj h).symm
        _ ≤ ∑ y : Target, Tval y := Finset.sum_le_univ_sum_of_nonneg hTval_nn
    have htarget_eval : (∑ y : Target, Tval y) =
        C * (∑ m0 : Fin K, t ^ (m0.val + 1) * ‖a m0.val‖) *
          ∑ j : Fin K, |κ (j.val + 1)| * (‖E‖ * ∑ p ∈ triFinset K, f p) ^ j.val *
            (∑ p ∈ triFinset K, f p) := by
      rw [Fintype.sum_sigma, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_prod_type]
      have hinner : ∀ m0 : Fin K,
          (∑ g : Fin (j.val + 1) → triFinset K, Tval ⟨j, m0, g⟩) =
            C * |κ (j.val + 1)| * ‖E‖ ^ j.val * (t ^ (m0.val + 1) * ‖a m0.val‖) *
              (∑ p ∈ triFinset K, f p) ^ (j.val + 1) := fun m0 => by
        dsimp only [Tval]
        rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (_ : Fin (j.val + 1)) (p : triFinset K) =>
          f p.val), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        congr 1
        rw [Finset.univ_eq_attach, Finset.sum_attach (triFinset K) f]
      simp_rw [hinner, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [pow_succ, mul_pow]
      ring
    have htarget_le : (∑ y : Target, Tval y) ≤
        (∑' e, t ^ (e + 1) * ‖a e‖) * C * (∑' j, |κ (j + 1)| * r ^ j) * m := by
      rw [htarget_eval]
      have hsum_a : (∑ m0 : Fin K, t ^ (m0.val + 1) * ‖a m0.val‖) ≤
          ∑' e, t ^ (e + 1) * ‖a e‖ := by
        rw [Fin.sum_univ_eq_sum_range (fun e => t ^ (e + 1) * ‖a e‖)]
        exact ha.sum_le_tsum (Finset.range K) (fun _ _ => by positivity)
      have hEM : ‖E‖ * ∑ p ∈ triFinset K, f p ≤ r :=
        (mul_le_mul_of_nonneg_left ih (norm_nonneg E)).trans hEm
      have hM_nn : 0 ≤ ∑ p ∈ triFinset K, f p := Finset.sum_nonneg fun p _ => hf_nn p
      have hr_nn : 0 ≤ r := (mul_nonneg (norm_nonneg E) hm).trans hEm
      have hsum_j : (∑ j : Fin K, |κ (j.val + 1)| * (‖E‖ * ∑ p ∈ triFinset K, f p) ^ j.val *
            (∑ p ∈ triFinset K, f p)) ≤ (∑' j, |κ (j + 1)| * r ^ j) * m := by
        rw [← Finset.sum_mul]
        refine mul_le_mul ?_ ih hM_nn
          (tsum_nonneg fun _ => mul_nonneg (abs_nonneg _) (pow_nonneg hr_nn _))
        rw [Fin.sum_univ_eq_sum_range (fun j => |κ (j + 1)| * (‖E‖ * ∑ p ∈ triFinset K, f p) ^ j)]
        refine (Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hEM j) (abs_nonneg _)).trans
            (hs.sum_le_tsum (Finset.range K)
              fun _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hr_nn _))
      have hC_a : C * (∑ m0 : Fin K, t ^ (m0.val + 1) * ‖a m0.val‖) ≤
          (∑' e, t ^ (e + 1) * ‖a e‖) * C := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hsum_a hC
      calc C * (∑ m0 : Fin K, t ^ (m0.val + 1) * ‖a m0.val‖) * _
          ≤ ((∑' e, t ^ (e + 1) * ‖a e‖) * C) * ((∑' j, |κ (j + 1)| * r ^ j) * m) :=
            mul_le_mul hC_a hsum_j
              (Finset.sum_nonneg fun _ _ => by positivity)
              (mul_nonneg (tsum_nonneg fun _ => by positivity) hC)
        _ = _ := by ring
    linarith [hpart0, hpart1_eq, hpart1_le, hsum_target, htarget_le, hA]

private lemma summable_ncWordExcess_double {B R : Type*} [NormedCommRing B] [NormedRing R]
    [NormedAlgebra ℝ B] [NormedAlgebra ℝ R]
    (κ : ℕ → ℝ) (ι : B →L[ℝ] R) (E : R →L[ℝ] B) (a : ℕ → R)
    {t r m : ℝ} (ht : 0 ≤ t) (hm : 0 ≤ m)
    (hs : Summable fun j => |κ (j + 1)| * r ^ j)
    (ha : Summable fun e => t ^ (e + 1) * ‖a e‖)
    (hEm : ‖E‖ * m ≤ r)
    (hA : (∑' e, t ^ (e + 1) * ‖a e‖) +
      (∑' e, t ^ (e + 1) * ‖a e‖) * (‖ι‖ * (1 + ‖(1 : B)‖)) *
        (∑' j, |κ (j + 1)| * r ^ j) * m ≤ m) :
    Summable fun p : ℕ × ℕ =>
      ‖t ^ (p.1 + p.2 + 1) • ncWordExcess κ ι.toLinearMap E.toLinearMap a p.1 p.2‖ := by
  have hnorm : ∀ p : ℕ × ℕ,
      ‖t ^ (p.1 + p.2 + 1) • ncWordExcess κ ι.toLinearMap E.toLinearMap a p.1 p.2‖ =
        t ^ (p.1 + p.2 + 1) * ‖ncWordExcess κ ι.toLinearMap E.toLinearMap a p.1 p.2‖ :=
    fun p => by rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ht _)]
  simp_rw [hnorm]
  refine summable_of_sum_le (c := m) (fun _ => by positivity) fun s => ?_
  let K : ℕ := s.sup fun p : ℕ × ℕ => p.1 + p.2 + 1
  have hsub : s ⊆ triFinset K := fun p hp =>
    mem_triFinset.mpr
      (Nat.lt_of_succ_le (Finset.le_sup (f := fun q : ℕ × ℕ => q.1 + q.2 + 1) hp))
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
    (triangle_partial_bound κ ι E a ht hm hs ha hEm hA K)

private lemma hasSum_finset_sum {ι α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {s : Finset ι} {f : ι → α → M} {g : ι → M}
    (h : ∀ i ∈ s, HasSum (f i) (g i)) :
    HasSum (fun a => ∑ i ∈ s, f i a) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    simpa only [Finset.sum_insert hi] using h1.add h2

private lemma hasSum_mul_of_summable_norm {R α β : Type*} [NormedRing R] [CompleteSpace R]
    {f : α → R} {g : β → R} {u v : R}
    (hf : HasSum f u) (hg : HasSum g v)
    (hfn : Summable fun x => ‖f x‖) (hgn : Summable fun y => ‖g y‖) :
    HasSum (fun p : α × β => f p.1 * g p.2) (u * v) ∧
      Summable (fun p : α × β => ‖f p.1 * g p.2‖) := by
  have hprod : Summable (fun p : α × β => ‖f p.1‖ * ‖g p.2‖) := by
    apply (summable_prod_of_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)).mpr
    refine ⟨fun x => hgn.mul_left ‖f x‖, ?_⟩
    simpa only [tsum_mul_left] using hfn.mul_right (∑' y, ‖g y‖)
  have hnorm : Summable (fun p : α × β => ‖f p.1 * g p.2‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun p => norm_mul_le (f p.1) (g p.2)) hprod
  exact ⟨hf.mul hg hnorm.of_norm, hnorm⟩

private lemma hasSum_fin_prod {B : Type*} [NormedCommRing B] [CompleteSpace B] :
    ∀ {j : ℕ} (f : Fin j → ℕ → B) (v : Fin j → B),
      (∀ i, HasSum (f i) (v i)) → (∀ i, Summable fun m => ‖f i m‖) →
      HasSum (fun a : Fin j → ℕ => ∏ i, f i (a i)) (∏ i, v i) ∧
        Summable (fun a : Fin j → ℕ => ‖∏ i, f i (a i)‖)
  | 0, _, _, _, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, hasSum_unique, true_and]
    exact (hasSum_fintype _).summable
  | j + 1, f, v, hf, hfn => by
    let e := Fin.consEquiv (fun _ : Fin (j + 1) => ℕ)
    obtain ⟨ih1, ih2⟩ := hasSum_fin_prod (fun i : Fin j => f i.succ) (fun i => v i.succ)
      (fun i => hf i.succ) (fun i => hfn i.succ)
    obtain ⟨hm1, hm2⟩ := hasSum_mul_of_summable_norm (hf 0) ih1 (hfn 0) ih2
    rw [Fin.prod_univ_succ, ← e.hasSum_iff, ← e.summable_iff]
    refine ⟨hm1.congr_fun fun x => ?_, hm2.congr fun x => ?_⟩ <;>
      simp [e, Fin.prod_univ_succ, Fin.consEquiv]

private lemma hasSum_blockTerm {B R : Type*} [NormedCommRing B] [NormedRing R]
    [NormedAlgebra ℝ B] [NormedAlgebra ℝ R] [CompleteSpace B] [CompleteSpace R]
    (κ : ℕ → ℝ) (ι : B →L[ℝ] R) (E : R →L[ℝ] B) {j : ℕ}
    {u : ℕ → R} {D : R} {v : Fin (j + 1) → ℕ → R} {V : Fin (j + 1) → R}
    (hu : HasSum u D) (hun : Summable fun m => ‖u m‖)
    (hv : ∀ i, HasSum (v i) (V i)) (hvn : ∀ i, Summable fun m => ‖v i m‖) :
    HasSum (fun d : Fin (j + 2) → ℕ =>
        blockTerm κ ι.toLinearMap E.toLinearMap (u (d 0)) (fun i => v i (d i.succ)))
      (blockTerm κ ι.toLinearMap E.toLinearMap D V) := by
  have hEv : ∀ i : Fin j, HasSum (fun m => E (v i.castSucc m)) (E (V i.castSucc)) :=
    fun i => (hv i.castSucc).map E E.continuous
  have hEvn : ∀ i : Fin j, Summable (fun m => ‖E (v i.castSucc m)‖) := fun i =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => E.le_opNorm _)
      ((hvn i.castSucc).mul_left ‖E‖)
  obtain ⟨hp, hpn⟩ := hasSum_fin_prod (fun i : Fin j => fun m => E (v i.castSucc m))
    (fun i : Fin j => E (V i.castSucc)) hEv hEvn
  have hιp : HasSum (fun a : Fin j → ℕ => ι (∏ i : Fin j, E (v i.castSucc (a i))))
      (ι (∏ i : Fin j, E (V i.castSucc))) := hp.map ι ι.continuous
  have hιpn : Summable (fun a : Fin j → ℕ => ‖ι (∏ i, E (v i.castSucc (a i)))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => ι.le_opNorm _)
      (hpn.mul_left ‖ι‖)
  obtain ⟨h1, h1n⟩ := hasSum_mul_of_summable_norm hu hιp hun hιpn
  obtain ⟨h2, _⟩ := hasSum_mul_of_summable_norm h1 (hv (Fin.last j)) h1n (hvn (Fin.last j))
  let e1 := Fin.consEquiv (fun _ : Fin (j + 2) => ℕ)
  let e2 := Fin.snocEquiv (fun _ : Fin (j + 1) => ℕ)
  let e : (ℕ × (Fin j → ℕ)) × ℕ ≃ (Fin (j + 2) → ℕ) :=
    ((Equiv.prodAssoc _ _ _).trans
      (Equiv.prodCongr (Equiv.refl ℕ) ((Equiv.prodComm _ _).trans e2))).trans e1
  rw [← e.hasSum_iff]
  refine (h2.const_smul (κ (j + 1))).congr_fun fun x => ?_
  simp [blockTerm, e, e1, e2, Fin.consEquiv, Fin.snocEquiv_apply]

private lemma hasSum_ncWordExcess_row {B R : Type*} [NormedCommRing B] [NormedRing R]
    [NormedAlgebra ℝ B] [NormedAlgebra ℝ R] [CompleteSpace B] [CompleteSpace R]
    (κ : ℕ → ℝ) (ι : B →L[ℝ] R) (E : R →L[ℝ] B) (a : ℕ → R) {t : ℝ} {D : R}
    (hD : HasSum (fun e : ℕ => t ^ (e + 1) • a e) D)
    (hs : Summable fun p : ℕ × ℕ =>
      ‖t ^ (p.1 + p.2 + 1) • ncWordExcess κ ι.toLinearMap E.toLinearMap a p.1 p.2‖) :
    ∀ n : ℕ, HasSum (fun e : ℕ =>
        t ^ (n + e + 1) • ncWordExcess κ ι.toLinearMap E.toLinearMap a n e)
      (ncWordVal κ ι.toLinearMap E.toLinearMap D n) := by
  have hslice (k : ℕ) : Summable (fun e : ℕ =>
      ‖t ^ (k + e + 1) • ncWordExcess κ ι.toLinearMap E.toLinearMap a k e‖) := by
    change Summable ((fun p : ℕ × ℕ =>
      ‖t ^ (p.1 + p.2 + 1) • ncWordExcess κ ι.toLinearMap E.toLinearMap a p.1 p.2‖) ∘ Prod.mk k)
    exact hs.comp_injective (Prod.mk_right_injective k)
  have hD_norm : Summable (fun e : ℕ => ‖t ^ (e + 1) • a e‖) := by
    simpa only [zero_add, ncWordExcess_zero] using hslice 0
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      simpa only [zero_add, ncWordExcess_zero, ncWordVal_zero] using hD
    | succ n =>
      rw [ncWordVal_succ]
      have hterm : ∀ j ∈ Finset.range (n + 1),
          ∀ r ∈ Finset.Nat.antidiagonalTuple (j + 1) (n - j),
          HasSum (fun e : ℕ =>
            t ^ (n + 1 + e + 1) • ∑ d ∈ Finset.Nat.antidiagonalTuple (j + 2) e,
              blockTerm κ ι.toLinearMap E.toLinearMap (a (d 0)) (fun i =>
                ncWordExcess κ ι.toLinearMap E.toLinearMap a (r i) (d i.succ)))
            (blockTerm κ ι.toLinearMap E.toLinearMap D (fun i =>
              ncWordVal κ ι.toLinearMap E.toLinearMap D (r i))) := by
        intro j hj r hr
        have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hr_sum : ∑ i : Fin (j + 1), r i = n - j := Finset.Nat.mem_antidiagonalTuple.mp hr
        have hbt := hasSum_blockTerm κ ι E hD hD_norm
          (fun i => ih (r i) (gap_lt hr i)) (fun i => hslice (r i))
        let s : (Fin (j + 2) → ℕ) → ℕ := fun d => ∑ l, d l
        have hfib := ((Equiv.sigmaFiberEquiv s).hasSum_iff.mpr hbt).sigma (fun e => by
          let _ : Fintype {d : Fin (j + 2) → ℕ // s d = e} :=
            Fintype.ofFinset (p := {d | s d = e}) (Finset.Nat.antidiagonalTuple (j + 2) e)
              (fun _ => Finset.Nat.mem_antidiagonalTuple)
          have hfin := hasSum_fintype (fun d : {d // s d = e} =>
            blockTerm κ ι.toLinearMap E.toLinearMap (t ^ (d.val 0 + 1) • a (d.val 0))
              (fun i => t ^ (r i + d.val i.succ + 1) •
                ncWordExcess κ ι.toLinearMap E.toLinearMap a (r i) (d.val i.succ)))
          have hsum_eq :
              (∑ b : {d // s d = e},
                blockTerm κ ι.toLinearMap E.toLinearMap (t ^ (b.val 0 + 1) • a (b.val 0))
                  (fun i => t ^ (r i + b.val i.succ + 1) •
                    ncWordExcess κ ι.toLinearMap E.toLinearMap a (r i) (b.val i.succ))) =
              ∑ d ∈ Finset.Nat.antidiagonalTuple (j + 2) e,
                blockTerm κ ι.toLinearMap E.toLinearMap (t ^ (d 0 + 1) • a (d 0))
                  (fun i => t ^ (r i + d i.succ + 1) •
                    ncWordExcess κ ι.toLinearMap E.toLinearMap a (r i) (d i.succ)) :=
            (Finset.sum_subtype (Finset.Nat.antidiagonalTuple (j + 2) e)
              (p := fun d => s d = e) (fun _ => Finset.Nat.mem_antidiagonalTuple)
              (fun d => blockTerm κ ι.toLinearMap E.toLinearMap (t ^ (d 0 + 1) • a (d 0))
                (fun i => t ^ (r i + d i.succ + 1) •
                  ncWordExcess κ ι.toLinearMap E.toLinearMap a (r i) (d i.succ)))).symm
          rwa [hsum_eq] at hfin)
        refine hfib.congr_fun fun e => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd_sum : d 0 + ∑ i : Fin (j + 1), d i.succ = e := by
          rw [← Fin.sum_univ_succ]
          exact Finset.Nat.mem_antidiagonalTuple.mp hd
        have hexp : (d 0 + 1) + ∑ i : Fin (j + 1), (r i + d i.succ + 1) = n + 1 + e + 1 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hr_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          omega
        rw [blockTerm_smul, Finset.prod_pow_eq_pow_sum, ← pow_add, hexp]
      have htot := hasSum_finset_sum fun j hj => hasSum_finset_sum fun r hr => hterm j hj r hr
      refine htot.congr_fun fun e => ?_
      rw [ncWordExcess_succ, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.smul_sum]

/-- Full power-series expansion of `ncResolvent κ ι E D` in powers of `t` when
`D = ∑' e, t ^ (e + 1) • a e` and `t` is small enough for the triangle majorant to close. -/
theorem hasSum_ncResolvent_pow {B R : Type*} [NormedCommRing B] [NormedRing R]
    [NormedAlgebra ℝ B] [NormedAlgebra ℝ R] [CompleteSpace B] [CompleteSpace R]
    (κ : ℕ → ℝ) (ι : B →L[ℝ] R) (E : R →L[ℝ] B) (a : ℕ → R)
    {t r m : ℝ} {D : R} (ht : 0 ≤ t) (hm : 0 ≤ m)
    (hs : Summable fun j => |κ (j + 1)| * r ^ j)
    (ha : Summable fun e => t ^ (e + 1) * ‖a e‖)
    (hD : HasSum (fun e : ℕ => t ^ (e + 1) • a e) D)
    (hEm : ‖E‖ * m ≤ r)
    (hA : (∑' e, t ^ (e + 1) * ‖a e‖) +
      (∑' e, t ^ (e + 1) * ‖a e‖) * (‖ι‖ * (1 + ‖(1 : B)‖)) *
        (∑' j, |κ (j + 1)| * r ^ j) * m ≤ m) :
    HasSum (fun k : ℕ => t ^ (k + 1) • ∑ n ∈ Finset.range (k + 1),
        ncWordExcess κ ι.toLinearMap E.toLinearMap a n (k - n))
      (ncResolvent κ ι E D) := by
  let g : ℕ × ℕ → R := fun p =>
    t ^ (p.1 + p.2 + 1) • ncWordExcess κ ι.toLinearMap E.toLinearMap a p.1 p.2
  have hsn : Summable fun p : ℕ × ℕ => ‖g p‖ :=
    summable_ncWordExcess_double κ ι E a ht hm hs ha hEm hA
  have hg : HasSum g (∑' p, g p) := hsn.of_norm.hasSum
  have hrow := hasSum_ncWordExcess_row κ ι E a hD hsn
  have hres : HasSum (fun n => ncWordVal κ ι.toLinearMap E.toLinearMap D n) (∑' p, g p) :=
    hg.prod_fiberwise hrow
  have hL : (∑' p, g p) = ncResolvent κ ι E D := hres.tsum_eq.symm
  rw [hL] at hg
  let deg : ℕ × ℕ → ℕ := fun p => p.1 + p.2
  have hdiag : HasSum (fun k : ℕ => ∑ i : Fin (k + 1), g (i.val, k - i.val))
      (ncResolvent κ ι E D) := by
    refine ((Equiv.sigmaFiberEquiv deg).hasSum_iff.mpr hg).sigma fun k => ?_
    let ek : Fin (k + 1) ≃ {p : ℕ × ℕ // deg p = k} :=
      { toFun := fun i => ⟨(i.val, k - i.val), by dsimp only [deg]; omega⟩
        invFun := fun p => ⟨p.val.1, by have := p.property; dsimp only [deg] at this; omega⟩
        left_inv := fun i => Fin.ext rfl
        right_inv := fun p => Subtype.ext (Prod.ext rfl (by
          have hp := p.property; dsimp only [deg] at hp ⊢; omega)) }
    have hfin : HasSum (fun i : Fin (k + 1) => (g ∘ Equiv.sigmaFiberEquiv deg) ⟨k, ek i⟩)
        (∑ i : Fin (k + 1), g (i.val, k - i.val)) :=
      hasSum_fintype _
    exact (ek.hasSum_iff (f := fun c : {p : ℕ × ℕ // deg p = k} =>
      (g ∘ Equiv.sigmaFiberEquiv deg) ⟨k, c⟩)).mp hfin
  refine hdiag.congr_fun fun k => ?_
  rw [Fin.sum_univ_eq_sum_range (fun n => g (n, k - n)), Finset.smul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hnk : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  dsimp only [g]
  rw [Nat.add_sub_of_le hnk]

end NoncrossingExpansion

/-- Concrete element of `M₆.dom` whose symmetrized trace gives `quartetFreeMoment k`. -/
def quartetMomentElem (k : ℕ) : (M₆).dom :=
  ∑ n ∈ Finset.range (k + 1),
    ncWordExcess (avgCumulant β₆) (baseEmbed M₆).toLinearMap (M₆).E.toLinearMap
      (cornerPow M₆) n (k - n)

/-- Explicit finite-sum free moment sequence of the concrete quartet model (`M₆`). -/
def quartetFreeMoment (k : ℕ) : ℝ :=
  6 * quartetSymTrace (quartetMomentElem k)

/-- The zeroth free moment of the concrete quartet model is `1`. -/
theorem quartetFreeMoment_zero : quartetFreeMoment 0 = 1 := by
  have h0 : quartetMomentElem 0 = (M₆).projection := by
    simp [quartetMomentElem, ncWordExcess_zero, cornerPow_zero]
  rw [quartetFreeMoment, h0]
  change 6 * quartetSymTrace ⟨quartetP, quartetP_mem⟩ = 1
  rw [quartetSymTrace_projection.1]
  norm_num

private lemma eventually_hasSum_ncResolvent_cornerInverse
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (M : SubordinationModel H) {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ w : ℝ in atTop,
      HasSum (fun k : ℕ => w⁻¹ ^ (k + 1) • ∑ n ∈ Finset.range (k + 1),
          ncWordExcess (avgCumulant β) (baseEmbed M).toLinearMap M.E.toLinearMap
            (cornerPow M) n (k - n))
        (ncResolvent (R := M.dom) (avgCumulant β) (baseEmbed M) M.E (M.cornerInverse w 0)) := by
  let : CompleteSpace M.dom := M.closed.completeSpace_coe
  let r : ℝ := Quartet.semicircleCauchy β (2 * β + 1)
  have hr : 0 < r := Paley.FreeProb.semicircleCauchy_pos hβ (by linarith)
  have hs : Summable fun j => |avgCumulant β (j + 1)| * r ^ j :=
    avgCumulant_radius hβ (by linarith)
  let m : ℝ := r / (‖M.E‖ + 1)
  have hm : 0 < m := by dsimp only [m]; positivity
  have hEm : ‖M.E‖ * m ≤ r := by
    dsimp only [m]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg M.E]
  let C : ℝ :=
    (‖baseEmbed M‖ * (1 + ‖(1 : ContinuousMap Paley.FreeProb.Base ℝ)‖)) *
      (∑' j, |avgCumulant β (j + 1)| * r ^ j)
  have hC : 0 ≤ C := mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)
  let δ : ℝ := min (m / 2) (1 / 2 / (C + 1))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  filter_upwards [eventually_gt_atTop (‖M.A‖ + 1 + 1 / δ)] with w hw
  have hwA1 : ‖M.A‖ + 1 < w := by linarith [one_div_pos.mpr hδ]
  have hwA : ‖M.A‖ < w := by linarith
  have hw0 : 0 < w := (norm_nonneg M.A).trans_lt hwA
  have hinv_le : (w - ‖M.A‖)⁻¹ ≤ δ := by
    have hdiff : 1 / δ < w - ‖M.A‖ := by linarith
    have hdiff0 : 0 < w - ‖M.A‖ := by linarith
    rw [inv_le_comm₀ hdiff0 hδ, ← one_div]
    exact hdiff.le
  have ha : Summable fun e : ℕ => w⁻¹ ^ (e + 1) * ‖cornerPow M e‖ := by
    refine (summable_norm_cornerPow M hwA).congr fun e => ?_
    rw [show ‖w⁻¹ ^ (e + 1) • cornerPow M e‖ =
        ‖w⁻¹ ^ (e + 1) • (cornerPow M e).val‖ from rfl,
      norm_smul, norm_pow, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw0)]
    rfl
  have hAt_le : (∑' e : ℕ, w⁻¹ ^ (e + 1) * ‖cornerPow M e‖) ≤ δ :=
    (tsum_norm_cornerPow_le M hwA).trans hinv_le
  have hAt_nn : 0 ≤ ∑' e : ℕ, w⁻¹ ^ (e + 1) * ‖cornerPow M e‖ :=
    tsum_nonneg fun _ => by positivity
  have hAt1 : (∑' e : ℕ, w⁻¹ ^ (e + 1) * ‖cornerPow M e‖) ≤ m / 2 :=
    hAt_le.trans (min_le_left _ _)
  have hAt2 : (∑' e : ℕ, w⁻¹ ^ (e + 1) * ‖cornerPow M e‖) * C ≤ 1 / 2 := by
    have hle1 : (∑' e : ℕ, w⁻¹ ^ (e + 1) * ‖cornerPow M e‖) ≤ 1 / 2 / (C + 1) :=
      hAt_le.trans (min_le_right _ _)
    have hmul := mul_le_mul_of_nonneg_right hle1 (by linarith : 0 ≤ C + 1)
    rw [div_mul_cancel₀ _ (by linarith : C + 1 ≠ 0)] at hmul
    nlinarith
  have hA : (∑' e, w⁻¹ ^ (e + 1) * ‖cornerPow M e‖) +
      (∑' e, w⁻¹ ^ (e + 1) * ‖cornerPow M e‖) *
        (‖baseEmbed M‖ * (1 + ‖(1 : ContinuousMap Paley.FreeProb.Base ℝ)‖)) *
        (∑' j, |avgCumulant β (j + 1)| * r ^ j) * m ≤ m := by
    have hrew : (∑' e, w⁻¹ ^ (e + 1) * ‖cornerPow M e‖) *
        (‖baseEmbed M‖ * (1 + ‖(1 : ContinuousMap Paley.FreeProb.Base ℝ)‖)) *
        (∑' j, |avgCumulant β (j + 1)| * r ^ j) =
        (∑' e, w⁻¹ ^ (e + 1) * ‖cornerPow M e‖) * C := by
      dsimp only [C]; ring
    rw [hrew]
    nlinarith
  exact hasSum_ncResolvent_pow (avgCumulant β) (baseEmbed M) M.E (cornerPow M)
    (inv_nonneg.mpr hw0.le) hm.le hs ha (hasSum_cornerInverse_zero M hwA1) hEm hA

/-- Unconditional Stieltjes moment expansion of `6 * quartetSymTrace (ncResolvent ...)` at
infinity in terms of `quartetFreeMoment`. -/
theorem quartetSymTrace_ncResolvent_eq_tsum_pow :
    ∀ᶠ w : ℝ in atTop,
      6 * quartetSymTrace (ncResolvent (R := (M₆).dom) (avgCumulant β₆) (baseEmbed M₆) (M₆).E
        ((M₆).cornerInverse w 0)) = ∑' k : ℕ, quartetFreeMoment k * w⁻¹ ^ (k + 1) := by
  have hβ : 0 < β₆ := by norm_num [Quartet.qParamBeta, Quartet.qParamB]
  filter_upwards [eventually_hasSum_ncResolvent_cornerInverse M₆ hβ] with w hres
  have htr := (hres.map quartetSymTrace quartetSymTrace.continuous).mul_left 6
  refine (htr.congr_fun fun k => ?_).tsum_eq.symm
  have hsmul (x : (M₆).dom) :
      quartetSymTrace (w⁻¹ ^ (k + 1) • x) = w⁻¹ ^ (k + 1) * quartetSymTrace x :=
    quartetSymTrace.map_smul (w⁻¹ ^ (k + 1)) x
  change quartetFreeMoment k * w⁻¹ ^ (k + 1) =
    6 * quartetSymTrace (w⁻¹ ^ (k + 1) • quartetMomentElem k)
  rw [hsmul, quartetFreeMoment]
  ring

end NoncrossingMoments

/-! ## Section 4: Collapsed end-to-end Row 5 (`0.68634297`) bridge -/

section CollapsedRow5

/-- Realization of `quartetFreeMoment` by a probability measure supported on
`[-quartetSignRadius, 35330 / 100000]` whenever finite-field sign-subspace moments converge
pointwise along a sequence of primes `p_n ≡ 1 (mod 4)` tending to infinity. -/
theorem exists_quartetFreeMoment_measure_of_tendsto
    (hmellin : Quartet.MellinUniformBound)
    {p : ℕ → {q : ℕ // q.Prime ∧ q % 4 = 1}}
    (hp_top : Tendsto (fun n => (p n).val) atTop atTop)
    (hlim : ∀ j : ℕ, 1 ≤ j →
      Tendsto (fun n =>
        letI : Fact (p n).val.Prime := ⟨(p n).property.1⟩
        6 * (((Quartet.signOp (Quartet.qParamB : ℝ) 0 0 0 (p n).val) ^ j).trace /
          (Spectral.localSet (ZMod (p n).val)).card)) atTop (𝓝 (quartetFreeMoment j))) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      (∀ᵐ x ∂μ, x ∈ Set.Icc (-quartetSignRadius) (35330 / 100000)) ∧
      ∀ k : ℕ, ∫ x, x ^ k ∂μ = quartetFreeMoment k := by
  obtain ⟨μ, hprob, hsupp, hM⟩ := exists_signSubspace_measure_of_moment_tendsto hmellin
    (Quartet.qParamB : ℝ) 0 0 0 quartetFreeMoment_zero hp_top hlim
  have : IsProbabilityMeasure μ := hprob
  have hcauchy := QuartetMomentBridge.cauchyTransform_eventually_eq_of_moments
    quartetSignRadius_nonneg hsupp hM quartetSymTrace_ncResolvent_eq_tsum_pow
  exact ⟨μ, hprob, QuartetMomentBridge.quartet_ae_mem_Icc_of_ncResolvent hsupp hcauchy, hM⟩

/-- Row 5 (`0.68634297`) clique bound from `MellinUniformBound`, a Stieltjes moment-series
identity for `M` with `M 0 = 1`, and doubly-logarithmic moment convergence `hconv`, with the
measure-realization hypothesis `hreal` completely eliminated via Prokhorov compactness. -/
theorem cliqueBound_c68634297_of_mellin_and_moment_series_conv
    (hmellin : Quartet.MellinUniformBound)
    {M : ℕ → ℝ} (hM0 : M 0 = 1)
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
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) :=
  QuartetMomentBridge.quartet_ncResolvent_moment_series_criterion hmellin quartetSignRadius_nonneg
    (exists_signSubspace_measure_of_logLog_conv hmellin (Quartet.qParamB : ℝ) 0 0 0 hM0 hconv)
    hseries hconv

/-- Collapsed end-to-end Row 5 (`0.68634297`) clique bound: requires ONLY `MellinUniformBound`
and doubly-logarithmic convergence of the finite-field sign-subspace power traces to the explicit
noncrossing moments `quartetFreeMoment`. Both `hreal` and `hseries` are unconditionally
discharged. -/
theorem cliqueBound_c68634297_of_mellin_and_moment_conv
    (hmellin : Quartet.MellinUniformBound)
    (hconv : ∀ K' : ℝ, 0 < K' → ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 < A ∧
      ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p → p % 4 = 1 →
        ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ K' * Real.log (Real.log p) →
          |6 * (((Quartet.signOp (Quartet.qParamB : ℝ) 0 0 0 p) ^ j).trace /
              (Spectral.localSet (ZMod p)).card) - quartetFreeMoment j| ≤
            (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C * (1 + (j : ℝ)) ^ A)) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) :=
  cliqueBound_c68634297_of_mellin_and_moment_series_conv hmellin
    quartetFreeMoment_zero quartetSymTrace_ncResolvent_eq_tsum_pow hconv

/-- Strict scalar corollary of `cliqueBound_c68634297_of_mellin_and_moment_conv`. -/
theorem paleyCliqueConst_lt_c68634297_of_mellin_and_moment_conv
    (hmellin : Quartet.MellinUniformBound)
    (hconv : ∀ K' : ℝ, 0 < K' → ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 < A ∧
      ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p → p % 4 = 1 →
        ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ K' * Real.log (Real.log p) →
          |6 * (((Quartet.signOp (Quartet.qParamB : ℝ) 0 0 0 p) ^ j).trace /
              (Spectral.localSet (ZMod p)).card) - quartetFreeMoment j| ≤
            (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C * (1 + (j : ℝ)) ^ A)) :
    paleyCliqueConst < ((68634297 / 100000000 : ℝ) : EReal) := by
  obtain ⟨hle, hlt⟩ := cliqueBound_c68634297_of_mellin_and_moment_conv hmellin hconv
  exact hle.trans_lt (EReal.coe_lt_coe_iff.mpr hlt)

end CollapsedRow5

end Paley.FreeProb.QuartetFreeMoments
