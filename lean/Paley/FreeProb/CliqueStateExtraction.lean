/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Tree.DilationAndSemiCert
public import Paley.Tree.Rows9And11Unconditional
public import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic

/-!
# Extraction of the clique state

The operator part of the five faces theorem. A real unital contraction is positive
on every operator with nonnegative quadratic form. This keeps the values of
nonsymmetric words through Hahn–Banach extension.

The two subsequence arguments use the same pointwise estimate. In the alphabet
limit it comes from convergence of the norms of the evaluated words. For matrix
frames it comes from the moment estimate of order $4k$.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.FreeProb

open Paley.Tree Filter Topology
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Polarization recovers the operator norm of a real symmetric operator from
its numerical radius. The bound formulation also covers the zero space. -/
theorem opNorm_eq_numerical_radius {T : H →L[ℝ] H} (hs : SymOp T) {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ x, |⟪x, T x⟫| ≤ M * ⟪x, x⟫) : ‖T‖ ≤ M := by
  have polar (x y : H) : 2 * ⟪y, T x⟫ ≤ M * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    have hp := (abs_le.mp (h (x + y))).2
    have hm := (abs_le.mp (h (x - y))).1
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, ← hs x y, real_inner_comm y (T x),
      real_inner_self_eq_norm_sq] at hp hm
    linarith only [hp, hm]
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hM fun x hx => ?_
  rcases (norm_nonneg (T x)).eq_or_lt with hz | hz
  · exact hz ▸ hM
  have hp := polar (‖T x‖ • x) (T x)
  rw [map_smul, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hx, mul_one] at hp
  apply le_of_mul_le_mul_right _ (pow_pos hz 2)
  linarith only [hp]

open NormedSpace in
/-- The unit-sphere formula for the numerical radius. In the zero space the
real supremum of the empty family is zero. -/
theorem opNorm_eq_iSup_abs_inner {T : H →L[ℝ] H} (hs : SymOp T) :
    ‖T‖ = ⨆ x : {x : H // ‖x‖ = 1}, |⟪x.val, T x.val⟫| := by
  let q (x : {x : H // ‖x‖ = 1}) := |⟪x.val, T x.val⟫|
  have hq (x) : q x ≤ ‖T‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [x.property, one_mul]
    simpa only [x.property, mul_one] using T.le_opNorm x.val
  refine le_antisymm ?_ (Real.iSup_le hq (norm_nonneg T))
  refine opNorm_eq_numerical_radius hs (Real.iSup_nonneg fun _ => abs_nonneg _) fun x => ?_
  by_cases hx : x = 0
  · simp [hx]
  have hb : BddAbove (Set.range q) := ⟨‖T‖, Set.forall_mem_range.mpr hq⟩
  have hu : |⟪normalize x, T (normalize x)⟫| ≤ ⨆ i, q i :=
    le_ciSup hb ⟨normalize x, norm_normalize hx⟩
  rw [real_inner_self_eq_norm_sq]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hu (sq_nonneg ‖x‖))
  calc
    _ = |⟪‖x‖ • normalize x, T (‖x‖ • normalize x)⟫| := by rw [norm_smul_normalize]
    _ = |⟪normalize x, T (normalize x)⟫| * ‖x‖ ^ 2 := by
      rw [map_smul, real_inner_smul_left, real_inner_smul_right, abs_mul, abs_mul,
        abs_of_nonneg (norm_nonneg x)]
      ring

/-- On symmetric operators the order estimate follows by evaluating the
contraction on the reflected operator. -/
theorem state_nonneg_of_symmetric {ρ : (H →L[ℝ] H) →L[ℝ] ℝ}
    (h1 : ρ 1 = 1) (hn : ‖ρ‖ ≤ 1) {T : H →L[ℝ] H} (hs : SymOp T)
    (hp : PosOp T) : 0 ≤ ρ T := by
  have hb : ‖‖T‖ • (1 : H →L[ℝ] H) - T‖ ≤ ‖T‖ := by
    refine opNorm_eq_numerical_radius ?_ (norm_nonneg _) ?_
    · intro x y
      simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, hs x y]
    intro x
    have hu := (real_inner_le_norm x (T x)).trans
      (mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg x))
    simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    exact abs_le.mpr ⟨by nlinarith only [hu, mul_nonneg (norm_nonneg T) (sq_nonneg ‖x‖)],
      sub_le_self _ (hp x)⟩
  have he := ρ.le_of_opNorm_le_of_le hn hb
  rw [map_sub, map_smul, h1, smul_eq_mul, mul_one, one_mul, Real.norm_eq_abs] at he
  linarith only [(abs_le.mp he).2]

/-- The linear term in the squared norm is nonpositive, even for a nonsymmetric
operator. The quadratic remainder is uniform on the unit sphere. -/
private theorem norm_one_sub_smul_le {T : H →L[ℝ] H} (hp : PosOp T)
    {t : ℝ} (ht : 0 < t) : ‖1 - t • T‖ ≤ 1 + (t * ‖T‖) ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun x hx => ?_
  change ‖x - t • T x‖ ≤ _
  have htx : ‖T x‖ ≤ ‖T‖ := by simpa only [hx, mul_one] using T.le_opNorm x
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sub_sq_real, hx, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos ht]
  have hs : (t * ‖T x‖) ^ 2 ≤ (t * ‖T‖) ^ 2 := by gcongr
  nlinarith only [hs, mul_nonneg ht.le (hp x), sq_nonneg (t * ‖T‖),
    sq_nonneg ((t * ‖T‖) ^ 2)]

/-- Every unital contraction on real operators is positive on the full
quadratic-form cone. No adjoint or completeness assumption is needed. -/
theorem state_nonneg_of_norm_le_one {ρ : (H →L[ℝ] H) →L[ℝ] ℝ}
    (h1 : ρ 1 = 1) (hn : ‖ρ‖ ≤ 1) (T : H →L[ℝ] H) (hp : PosOp T) : 0 ≤ ρ T := by
  have ht : Tendsto (fun t : ℝ => -(t * ‖T‖ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).mul_const (‖T‖ ^ 2)).neg
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have he := ρ.le_of_opNorm_le_of_le hn (norm_one_sub_smul_le hp ht')
  rw [map_sub, map_smul, h1, smul_eq_mul, one_mul, Real.norm_eq_abs] at he
  apply le_of_mul_le_mul_left _ ht'
  linarith only [(abs_le.mp he).2]

private theorem extend_contraction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Submodule ℝ E) (φ : V →ₗ[ℝ] ℝ) (hb : ∀ x : V, |φ x| ≤ ‖x‖) :
    ∃ ρ : E →L[ℝ] ℝ, ‖ρ‖ ≤ 1 ∧ ∀ x : V, ρ (x : E) = φ x := by
  have h : ∀ x, ‖φ x‖ ≤ 1 * ‖x‖ := by simpa only [one_mul, Real.norm_eq_abs] using hb
  obtain ⟨ρ, he, hn⟩ := exists_extension_norm_eq V (φ.mkContinuous 1 h)
  exact ⟨ρ, hn.le.trans (φ.mkContinuous_norm_le zero_le_one h), he⟩

variable {S : Submodule ℝ (H →L[ℝ] H)}

/-- Extend a contractive unital linear functional by Hahn–Banach. Agreement
holds on the entire subspace, including nonsymmetric products. -/
theorem exists_global_positive_state (h1 : (1 : H →L[ℝ] H) ∈ S)
    (φ : S →ₗ[ℝ] ℝ) (hu : φ ⟨1, h1⟩ = 1) (hb : ∀ x : S, |φ x| ≤ ‖x‖) :
    ∃ ρ : (H →L[ℝ] H) →L[ℝ] ℝ, ρ 1 = 1 ∧ ‖ρ‖ ≤ 1 ∧
      (∀ T : H →L[ℝ] H, PosOp T → 0 ≤ ρ T) ∧ ∀ x : S, ρ (x : H →L[ℝ] H) = φ x := by
  obtain ⟨ρ, hn, he⟩ := extend_contraction S φ hb
  have hu' : ρ 1 = 1 := (he ⟨1, h1⟩).trans hu
  exact ⟨ρ, hu', hn, state_nonneg_of_norm_le_one hu' hn, he⟩

/-! ## A single subsequence for all tests -/

open TopologicalSpace

section Diagonal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Diagonal extraction on a countable family by compactness of a box. -/
private theorem subseq_on_dense (f : ℕ → E →ₗ[ℝ] ℝ)
    (hb : ∀ x C, ‖x‖ < C → ∀ᶠ n in atTop, |f n x| ≤ C) (d : ℕ → E) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ i, CauchySeq (fun k => f (σ k) (d i)) := by
  have h (i : ℕ) : ∃ b : ℝ, ∀ n, |f n (d i)| ≤ b := by
    have h' : IsBoundedUnder (· ≤ ·) atTop (fun n => |f n (d i)|) :=
      isBoundedUnder_of_eventually_le (hb (d i) _ (lt_add_one _))
    obtain ⟨b, hbb⟩ := h'.bddAbove_range
    exact ⟨b, fun n => hbb (Set.mem_range_self n)⟩
  choose b hbound using h
  have hc := isCompact_univ_pi (fun i => isCompact_Icc (a := -b i) (b := b i))
  obtain ⟨v, _, σ, hσ, hv⟩ := hc.tendsto_subseq (x := fun n i => f n (d i))
    (fun n i _ => abs_le.mp (hbound i n))
  exact ⟨σ, hσ, fun i => (tendsto_pi_nhds.mp hv i).cauchySeq⟩

/-- Only pointwise eventual bounds are used. The individual maps can be
discontinuous, and the time at which the bound holds can depend on the test. -/
theorem exists_subseq_contraction [SeparableSpace E] (f : ℕ → E →ₗ[ℝ] ℝ)
    (hb : ∀ x C, ‖x‖ < C → ∀ᶠ n in atTop, |f n x| ≤ C) :
    ∃ (σ : ℕ → ℕ) (φ : E →ₗ[ℝ] ℝ), StrictMono σ ∧ (∀ x, |φ x| ≤ ‖x‖) ∧
      ∀ x, Tendsto (fun k => f (σ k) x) atTop (𝓝 (φ x)) := by
  obtain ⟨σ, hσ, hd⟩ := subseq_on_dense f hb (denseSeq E)
  have hc (x : E) : CauchySeq (fun k => f (σ k) x) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq E) x (ε / 3)
      (by positivity)
    rw [dist_eq_norm] at hi
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hσ.tendsto_atTop.eventually (hb _ _ hi))
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp (hd i) (ε / 3) (by positivity)
    refine ⟨max N M, fun m hm n hn => ?_⟩
    have hm' := hN m (le_of_max_le_left hm)
    have hn' := hN n (le_of_max_le_left hn)
    have hmn := hM m (le_of_max_le_right hm) n (le_of_max_le_right hn)
    simp only [map_sub, Real.dist_eq] at hm' hn' hmn ⊢
    rw [abs_lt] at hmn ⊢
    rw [abs_le] at hm' hn'
    constructor <;> linarith
  choose g hg using fun x => cauchySeq_tendsto_of_complete (hc x)
  let φ : E →ₗ[ℝ] ℝ := {
    toFun := g
    map_add' := fun x y => tendsto_nhds_unique (hg (x + y))
      (by simpa only [map_add] using (hg x).add (hg y))
    map_smul' := fun a x => tendsto_nhds_unique (hg (a • x))
      (by simpa only [map_smul, smul_eq_mul, RingHom.id_apply] using (hg x).const_mul a) }
  refine ⟨σ, φ, hσ, fun x => ?_, hg⟩
  exact le_of_forall_gt_imp_ge_of_dense fun C hC =>
    le_of_tendsto (hg x).abs (hσ.tendsto_atTop.eventually (hb x C hC))

end Diagonal

/-- A common weak-* limit on the separable test space. The state extends to
all operators, but convergence is only asserted on the tests. -/
theorem exists_subseq_state_of_limsup_le [SeparableSpace S] (h1 : (1 : H →L[ℝ] H) ∈ S)
    (f : ℕ → S →ₗ[ℝ] ℝ) (hu : Tendsto (fun n => f n ⟨1, h1⟩) atTop (𝓝 1))
    (hb : ∀ x C, ‖x‖ < C → ∀ᶠ n in atTop, |f n x| ≤ C) :
    ∃ (σ : ℕ → ℕ) (ρ : (H →L[ℝ] H) →L[ℝ] ℝ), StrictMono σ ∧ ρ 1 = 1 ∧ ‖ρ‖ ≤ 1 ∧
      (∀ T : H →L[ℝ] H, PosOp T → 0 ≤ ρ T) ∧
      ∀ x : S, Tendsto (fun k => f (σ k) x) atTop (𝓝 (ρ (x : H →L[ℝ] H))) := by
  have hex := exists_subseq_contraction (E := ↥S) f
  obtain ⟨σ, φ, hσ, hφ, ht⟩ := hex (by exact hb)
  have hφ1 := tendsto_nhds_unique (ht ⟨1, h1⟩) (hu.comp hσ.tendsto_atTop)
  obtain ⟨ρ, hρ, hn, hp, he⟩ := exists_global_positive_state h1 φ hφ1 hφ
  exact ⟨σ, ρ, hσ, hρ, hn, hp, fun x => (he x).symm ▸ ht x⟩

section Words

variable {P : Type*} [AddCommGroup P] [Module ℝ P]

/-- Tests may be formal polynomials. Only the image of their limiting evaluation
must be separable. Relations in the limit need not hold at finite stages. -/
theorem exists_subseq_state_of_evaluation (L : P →ₗ[ℝ] (H →L[ℝ] H))
    [SeparableSpace (LinearMap.range L)] (u : P) (h1 : L u = 1)
    (f : ℕ → P →ₗ[ℝ] ℝ) (hu : Tendsto (fun n => f n u) atTop (𝓝 1))
    (hb : ∀ x C, ‖L x‖ < C → ∀ᶠ n in atTop, |f n x| ≤ C) :
    ∃ (σ : ℕ → ℕ) (ρ : (H →L[ℝ] H) →L[ℝ] ℝ), StrictMono σ ∧ ρ 1 = 1 ∧ ‖ρ‖ ≤ 1 ∧
      (∀ T : H →L[ℝ] H, PosOp T → 0 ≤ ρ T) ∧
      ∀ x, Tendsto (fun k => f (σ k) x) atTop (𝓝 (ρ (L x))) := by
  obtain ⟨g, hg⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  have hsec (y : LinearMap.range L) : L (g y) = y :=
    congrArg Subtype.val (show L.rangeRestrict (g y) = y from LinearMap.congr_fun hg y)
  have hdiff (x y : P) (he : L x = L y) :
      Tendsto (fun n => f n x - f n y) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hb (x - y) (ε / 2) (by rw [map_sub, he, sub_self, norm_zero]; positivity)]
      with n hn
    rw [map_sub] at hn
    rw [Real.dist_eq, sub_zero]
    exact hn.trans_lt (half_lt_self hε)
  have hone : (1 : H →L[ℝ] H) ∈ LinearMap.range L := ⟨u, h1⟩
  let v : LinearMap.range L := ⟨1, hone⟩
  have hv : Tendsto (fun n => f n (g v)) atTop (𝓝 1) := by
    have h := (hdiff (g v) u ((hsec v).trans h1.symm)).add hu
    simpa only [sub_add_cancel, zero_add] using h
  obtain ⟨σ, ρ, hσ, hρ, hn, hp, ht⟩ := exists_subseq_state_of_limsup_le hone
    (fun n => (f n).comp g) hv (fun y C hy => hb (g y) C (by rw [hsec]; exact hy))
  refine ⟨σ, ρ, hσ, hρ, hn, hp, fun x => ?_⟩
  have he : L (g (L.rangeRestrict x)) = L x := hsec _
  have h := ((hdiff x _ he.symm).comp hσ.tendsto_atTop).add (ht (L.rangeRestrict x))
  simp only [Function.comp_apply, LinearMap.comp_apply, sub_add_cancel, zero_add] at h
  exact h

/-- Second extraction, allowing the comparison spaces to vary with the alphabet.
The quantile coupling enters through convergence of the reduced norms on common
polynomials. Null polynomials in the final representation are allowed. -/
theorem exists_limit_state_of_alphabet_family {G : ℕ → Type*}
    [∀ m, NormedAddCommGroup (G m)] [∀ m, InnerProductSpace ℝ (G m)]
    (L : P →ₗ[ℝ] (H →L[ℝ] H)) [SeparableSpace (LinearMap.range L)]
    (A : ∀ m, P →ₗ[ℝ] (G m →L[ℝ] G m)) (u : P) (h1 : L u = 1)
    (ha : ∀ m, A m u = 1) (hlim : ∀ x, Tendsto (fun m => ‖A m x‖) atTop (𝓝 ‖L x‖))
    (ω : ∀ m, (G m →L[ℝ] G m) →L[ℝ] ℝ) (hu : ∀ m, ω m 1 = 1)
    (hn : ∀ m, ‖ω m‖ ≤ 1) :
    ∃ (σ : ℕ → ℕ) (ρ : (H →L[ℝ] H) →L[ℝ] ℝ), StrictMono σ ∧ ρ 1 = 1 ∧ ‖ρ‖ ≤ 1 ∧
      (∀ T : H →L[ℝ] H, PosOp T → 0 ≤ ρ T) ∧
      ∀ x, Tendsto (fun k => ω (σ k) (A (σ k) x)) atTop (𝓝 (ρ (L x))) := by
  refine exists_subseq_state_of_evaluation L u h1
    (fun m => (ω m).toLinearMap.comp (A m)) ?_ ?_
  · simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ha, hu]
    exact tendsto_const_nhds
  intro x C hC
  filter_upwards [(hlim x).eventually (gt_mem_nhds hC)] with m hm
  have h := (ω m).le_of_opNorm_le (hn m) (A m x)
  rw [one_mul, Real.norm_eq_abs] at h
  exact h.trans (le_of_lt hm)

end Words

/-- Fixed-space specialization of the alphabet limit on any separable set of
linear tests containing the identity. -/
theorem exists_subseq_of_states [SeparableSpace S] (h1 : (1 : H →L[ℝ] H) ∈ S)
    (ω : ℕ → (H →L[ℝ] H) →L[ℝ] ℝ) (hu : ∀ m, ω m 1 = 1) (hn : ∀ m, ‖ω m‖ ≤ 1) :
    ∃ (σ : ℕ → ℕ) (ρ : (H →L[ℝ] H) →L[ℝ] ℝ), StrictMono σ ∧ ρ 1 = 1 ∧ ‖ρ‖ ≤ 1 ∧
      (∀ T : H →L[ℝ] H, PosOp T → 0 ≤ ρ T) ∧
      ∀ x : S, Tendsto (fun k => ω (σ k) x.val) atTop (𝓝 (ρ x.val)) := by
  refine exists_subseq_state_of_limsup_le h1
    (fun m => (ω m).toLinearMap.comp S.subtype) ?_ ?_
  · change Tendsto (fun m => ω m 1) atTop (𝓝 1)
    simp only [hu]
    exact tendsto_const_nhds
  intro x C hC
  refine Eventually.of_forall fun m => ?_
  have h := (ω m).le_of_opNorm_le (hn m) x.val
  rw [one_mul, Real.norm_eq_abs] at h
  exact h.trans hC.le

/-! ## Matrix frames -/

/-- The fixed-order estimates imply an eventual bound at every strict upper
threshold, including when the target radius is zero. -/
theorem eventually_le_of_exp_bounds {l : Filter ℕ} {r : ℕ → ℝ} {R C : ℝ}
    (h : ∀ K : ℝ, 0 < K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ p in l, |r p| ≤ Real.exp (1 / (4 * K)) * R + ε) (hC : R < C) :
    ∀ᶠ p in l, |r p| ≤ C := by
  have ht : Tendsto (fun K : ℝ => 1 / (4 * K)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
  have he : Tendsto (fun K : ℝ => Real.exp (1 / (4 * K)) * R) atTop (𝓝 R) := by
    simpa using ht.rexp.mul_const R
  obtain ⟨K, hK, hlt⟩ := ((eventually_gt_atTop 0).and (he.eventually (gt_mem_nhds hC))).exists
  simpa only [add_sub_cancel] using h K hK _ (sub_pos.mpr hlt)

open Matrix

/-- A family of finite matrix evaluations of a common real word space. The
index is the arithmetic parameter used in the logarithmic moment order. -/
structure MatrixFrames (P : Type*) [AddCommGroup P] [Module ℝ P] where
  d : ℕ → ℕ
  n : ℕ → ℕ
  W : ∀ p, Frame.Mat (n p)
  Ψ : ∀ p, Frame.Mat (d p) →ₗ[ℝ] Frame.Mat (n p)
  Y : ∀ p, P →ₗ[ℝ] Frame.Mat (d p)

namespace MatrixFrames

variable {P : Type*} [AddCommGroup P] [Module ℝ P] (F : MatrixFrames P)

/-- The scalar tested against the normalized frame at parameter p. -/
def sample (p : ℕ) : P →ₗ[ℝ] ℝ := (Frame.ρ (F.W p) (F.Ψ p)).comp (F.Y p)

/-- The frame cost is uniform in the test. The trace error constant can depend
on the word, and the eventual threshold can also depend on K. -/
structure MomentBounds (l : Filter ℕ) (u : P) (L : P →ₗ[ℝ] (H →L[ℝ] H)) : Prop where
  unit : L u = 1
  eval_unit : ∀ᶠ p in l, F.Y p u = 1
  frame : ∃ C_F : ℝ, ∀ᶠ p in l, (F.W p).PosSemidef ∧ Frame.τ (F.W p) = 1 ∧
    Frame.τ (F.W p ^ 2) ≤ C_F * Real.log p
  positive_map : ∀ x, ∀ᶠ p in l, F.Ψ p 1 = 1 ∧
    F.Ψ p (F.Y p x)ᵀ = (F.Ψ p (F.Y p x))ᵀ ∧
    (∀ A, A.PosSemidef → (F.Ψ p A).PosSemidef) ∧
    (∀ A, A.IsHermitian → (F.Ψ p (A ^ 2) - (F.Ψ p A) ^ 2).PosSemidef)
  trace : ∀ x, ∃ C_B : ℝ, ∀ K : ℝ, 0 < K → ∀ᶠ p in l,
    let k := Frame.momentOrder K p
    Frame.τ (F.Ψ p (((F.Y p x)ᵀ * F.Y p x) ^ (2 * k))) ≤
      ‖L x‖ ^ (4 * k) + C_B ^ (2 * k) / Real.sqrt p

variable {F} {l : Filter ℕ} {u : P} {L : P →ₗ[ℝ] (H →L[ℝ] H)}

/-- Eventual normalization is enough for the limiting state to be unital. -/
theorem MomentBounds.tendsto_unit (h : F.MomentBounds l u L) :
    Tendsto (fun p => F.sample p u) l (𝓝 1) := by
  obtain ⟨_, hf⟩ := h.frame
  apply tendsto_const_nhds.congr'
  filter_upwards [hf, h.positive_map u, h.eval_unit] with p hw hm hy
  change 1 = Frame.τ (F.W p * F.Ψ p (F.Y p u))
  rw [hy, hm.1, mul_one, hw.2.1]

/-- A single fixed order gives the boundedness required for the real limsup.
The sharp radius uses all orders via `Frame.state_norm_limsup_le`. -/
theorem MomentBounds.eventually_le [l.NeBot] (h : F.MomentBounds l u L) (hl : l ≤ atTop)
    (x : P) (C : ℝ) (hC : ‖L x‖ < C) : ∀ᶠ p in l, |F.sample p x| ≤ C := by
  obtain ⟨_, hf⟩ := h.frame
  obtain ⟨_, ht⟩ := h.trace x
  have hm := h.positive_map x
  have hb := Frame.state_norm_eventually_le (Y := fun p => F.Y p x) hf hm hl
    zero_lt_one (norm_nonneg (L x)) (ht 1 zero_lt_one) zero_lt_one
  have hs := Frame.state_norm_limsup_le (Y := fun p => F.Y p x) hf hm hl
    (norm_nonneg (L x)) ht
  exact (eventually_lt_of_limsup_lt (hs.trans_lt hC)
    (isBoundedUnder_of_eventually_le hb)).mono fun _ hp => hp.le

/-- Extract a state directly from matrix moments along a sequence tending to
the given filter, for example an increasing enumeration of admissible primes. -/
theorem exists_subseq_state_of_frames [SeparableSpace (LinearMap.range L)]
    (h : F.MomentBounds l u L) (hl : l ≤ atTop) {p : ℕ → ℕ} (hp : Tendsto p atTop l) :
    ∃ (σ : ℕ → ℕ) (ρ : (H →L[ℝ] H) →L[ℝ] ℝ), StrictMono σ ∧ ρ 1 = 1 ∧ ‖ρ‖ ≤ 1 ∧
      (∀ T : H →L[ℝ] H, PosOp T → 0 ≤ ρ T) ∧
      ∀ x, Tendsto (fun k => F.sample (p (σ k)) x) atTop (𝓝 (ρ (L x))) := by
  have : l.NeBot := hp.neBot
  exact exists_subseq_state_of_evaluation L u h.unit (fun n => F.sample (p n))
    (h.tendsto_unit.comp hp) fun x C hC => hp.eventually (h.eventually_le hl x C hC)

/-- Both extractions in the five faces argument. The inner subsequence may
depend on the alphabet. The outer subsequence is common to all words. -/
theorem exists_iterated_limit_state {G : ℕ → Type*}
    [∀ m, NormedAddCommGroup (G m)] [∀ m, InnerProductSpace ℝ (G m)]
    (A : ∀ m, P →ₗ[ℝ] (G m →L[ℝ] G m)) [∀ m, SeparableSpace (LinearMap.range (A m))]
    [SeparableSpace (LinearMap.range L)] (h1 : L u = 1)
    (hlim : ∀ x, Tendsto (fun m => ‖A m x‖) atTop (𝓝 ‖L x‖))
    (D : ℕ → MatrixFrames P) (h : ∀ m, (D m).MomentBounds l u (A m))
    (hl : l ≤ atTop) {p : ℕ → ℕ} (hp : Tendsto p atTop l) :
    ∃ (σ : ℕ → ℕ → ℕ) (τ : ℕ → ℕ) (a : ℕ → P → ℝ) (ρ : (H →L[ℝ] H) →L[ℝ] ℝ),
      (∀ m, StrictMono (σ m)) ∧ StrictMono τ ∧ ρ 1 = 1 ∧ ‖ρ‖ ≤ 1 ∧
      (∀ T : H →L[ℝ] H, PosOp T → 0 ≤ ρ T) ∧
      (∀ m x, Tendsto (fun k => (D m).sample (p (σ m k)) x) atTop (𝓝 (a m x))) ∧
      ∀ x, Tendsto (fun k => a (τ k) x) atTop (𝓝 (ρ (L x))) := by
  choose σ ω hσ hu hn _ ht using fun m => exists_subseq_state_of_frames (h m) hl hp
  obtain ⟨τ, ρ, hτ, hρ, hb, hpos, hconv⟩ := exists_limit_state_of_alphabet_family
    L A u h1 (fun m => (h m).unit) hlim ω hu hn
  exact ⟨σ, τ, fun m x => ω m (A m x), ρ, hσ, hτ, hρ, hb, hpos, ht, hconv⟩

/-! ## Scalar face limits and the two projection tests -/

open MeasureTheory

/-- A word representing the desired operator with the prescribed scalar limit.
Different choices of representative give the same value by the moment bound. -/
def HasLimit (F : MatrixFrames P) (l : Filter ℕ) (L : P →ₗ[ℝ] (H →L[ℝ] H))
    (T : H →L[ℝ] H) (b : ℝ) : Prop :=
  ∃ x, L x = T ∧ Tendsto (fun p => F.sample p x) l (𝓝 b)

/-- Arithmetic inputs to the two tests. These are limits of finite trace
expressions, with no state on the comparison space among the hypotheses. -/
structure FaceLimits (F : MatrixFrames P) (l : Filter ℕ) (L : P →ₗ[ℝ] (H →L[ℝ] H))
    (μ : Measure ℝ) (ν : Measure (Fin 5 → ℝ)) (c : ℝ)
    (Z : VertexAlgebra →ₐ[ℝ] (H →L[ℝ] H)) (X B₀ B : H →L[ℝ] H) : Prop where
  vertex : ∀ (a : ℝ → ℝ) ha, F.HasLimit l L (Z (vertexFn a ha)) (∫ x, a x ∂μ)
  edge : ∀ (a b : ℝ → ℝ) ha hb,
    F.HasLimit l L (Z (vertexFn a ha) * X * Z (vertexFn b hb))
      (c * ∫ x, a (x 0) * b (x 1) ∂ν)
  marked : ∀ Y, Y = B₀ ∨ Y = B → ∀ (a b : ℝ → ℝ) ha hb,
    F.HasLimit l L (Z (vertexFn a ha) * Y * Z (vertexFn b hb))
      (3 / 4 * c * ∫ x, a (x 0) * b (x 1) * x 2 ∂ν)

variable {μ : Measure ℝ} {ν : Measure (Fin 5 → ℝ)} {c : ℝ}

/-- Scalar limits identify the extracted state on all three classes of words. -/
theorem exists_state_with_face_identities [l.IsCountablyGenerated] [l.NeBot]
    [SeparableSpace (LinearMap.range L)] {Z : VertexAlgebra →ₐ[ℝ] (H →L[ℝ] H)}
    {X B₀ B : H →L[ℝ] H} (h : F.MomentBounds l u L) (hl : l ≤ atTop)
    (hf : F.FaceLimits l L μ ν c Z X B₀ B) :
    ∃ ρ : (H →L[ℝ] H) →L[ℝ] ℝ, ρ 1 = 1 ∧ ‖ρ‖ ≤ 1 ∧
      (∀ T : H →L[ℝ] H, PosOp T → 0 ≤ ρ T) ∧
      FaceIdentities μ ν c ρ.toLinearMap Z X B₀ B := by
  obtain ⟨p, hp⟩ := exists_seq_tendsto l
  obtain ⟨σ, ρ, hσ, hu, hn, hpos, ht⟩ := exists_subseq_state_of_frames h hl hp
  have he {T : H →L[ℝ] H} {b : ℝ} (hb : F.HasLimit l L T b) : ρ T = b := by
    obtain ⟨x, rfl, hx⟩ := hb
    exact tendsto_nhds_unique (ht x) (hx.comp (hp.comp hσ.tendsto_atTop))
  exact ⟨ρ, hu, hn, hpos, fun a ha => he (hf.vertex a ha),
    fun a b ha hb => he (hf.edge a b ha hb),
    fun Y hY a b ha hb => he (hf.marked Y hY a b ha hb)⟩

open Realization

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [l.IsCountablyGenerated] [l.NeBot]

/-- Row 11 from matrix frames on the semicircle comparison space. -/
theorem semiweight_two_projections_contradiction_of_frames
    {L : P →ₗ[ℝ] (Realization.H semicircle →L[ℝ] Realization.H semicircle)}
    [SeparableSpace (LinearMap.range L)] (h : F.MomentBounds l u L) (hl : l ≤ atTop)
    (law : CliqueFaceLaw μ (63299 / 100000)) (faces : ExchangeableFaces μ ν)
    (hf : F.FaceLimits l L μ ν (63299 / 100000) (Z semicircle) (Xlift semicircle)
      (B₀lift semicircle) semiweightB) : False := by
  obtain ⟨ρ, _, _, hp, he⟩ := exists_state_with_face_identities h hl hf
  exact semiweight_two_projections_contradiction (ρ := ρ.toLinearMap) hp law faces he

/-- Row 9 from matrix frames on the cubic comparison space. -/
theorem weighted_two_projections_contradiction_of_frames
    {L : P →ₗ[ℝ] (Realization.H cubicLaw →L[ℝ] Realization.H cubicLaw)}
    [SeparableSpace (LinearMap.range L)] (h : F.MomentBounds l u L) (hl : l ≤ atTop)
    (law : CliqueFaceLaw μ (65785 / 100000)) (faces : ExchangeableFaces μ ν)
    (hf : F.FaceLimits l L μ ν (65785 / 100000) (Z cubicLaw) (Xlift cubicLaw)
      (B₀lift cubicLaw) weightedB) : False := by
  obtain ⟨ρ, _, _, hp, he⟩ := exists_state_with_face_identities h hl hf
  exact weighted_two_projections_contradiction (ρ := ρ.toLinearMap) hp law faces he

end MatrixFrames

end Paley.FreeProb
