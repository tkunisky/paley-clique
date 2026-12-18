/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Paley.Basic.ConferenceMatrix
public import Paley.Frozen.Defs.IndepLocalization
public import Paley.Frozen.Defs.KestenMcKayDensity
public import Paley.Frozen.Defs.PaleyGraph
public import Paley.Spectral.KestenMcKayMoments
public import Paley.Spectral.OutlierBound

/-!
# Weak Spectral Pseudorandomness (`thm:weak`) from the Necklace Bound (`thm:neck`)

Proves Theorem 1.2 (`thm:weak`, the manuscript , )
conditionally on Theorem 2.1 (`thm:neck`, `Paley.necklace_estimate`):
- `eigenvalues₀_mono_of_le`, `eigenvalues₀_rank_one_interlace`: Loewner monotonicity and Cauchy
 interlacing for a rank-1 positive semidefinite perturbation `B = A + c • v vᵀ` (`c ≥ 0`).
- `chebyshev_trace_general`: exact Chebyshev trace identity for `M_d = U (d P_V - I)` for all
 `d ≥ 2` and all `m ≥ 1` (both even and odd).
- `exists_chebyshev_expansion`: every real polynomial expands in scaled Chebyshev polynomials
 `T_m(x / r)`.
- `card_indepLoc_approx`: `|V| = p / 2^a + O_a(p^{3/4})` from `thm:neck` at `k = 2`.
- `weak_spectral_pseudorandomness_of_necklace`: exact proof of `thm:weak` from `thm:neck`.
-/

open scoped Matrix Polynomial

public section

namespace Paley.Spectral

section EigenvalueInterlacing

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Helper: quadratic form of a real Hermitian matrix in its eigenbasis. -/
private lemma dotProduct_mulVec_eigenbasis {A : Matrix n n ℝ} (hA : A.IsHermitian) (x : n → ℝ) :
    let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm
    let c : Fin (Fintype.card n) → ℝ := fun i =>
      dotProduct (hA.eigenvectorBasis (e.symm i)) x
    dotProduct x (A *ᵥ x) = ∑ i : Fin (Fintype.card n), hA.eigenvalues₀ i * c i ^ 2 ∧
      dotProduct x x = ∑ i : Fin (Fintype.card n), c i ^ 2 := by
  intro e c
  let b := hA.eigenvectorBasis
  let xe : EuclideanSpace ℝ n := (WithLp.equiv 2 (n → ℝ)).symm x
  have hcoord : ∀ j : n, inner ℝ (b j) xe = dotProduct (b j) x := fun j => by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, xe, WithLp.equiv_symm_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hxe : ∑ j : n, inner ℝ (b j) xe • b j = xe := b.sum_repr' xe
  have hnorm : dotProduct x x = ∑ j : n, (dotProduct (b j) x) ^ 2 := by
    have h1 : ‖xe‖ ^ 2 = ∑ j : n, ‖inner ℝ (b j) xe‖ ^ 2 := by
      have := b.sum_sq_norm_inner_right xe
      linarith
    have h2 : ‖xe‖ ^ 2 = dotProduct x x := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, sq, xe]
    rw [← h2, h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.norm_eq_abs, sq_abs, hcoord j]
  have hquad : dotProduct x (A *ᵥ x) = ∑ j : n, hA.eigenvalues j * (dotProduct (b j) x) ^ 2 := by
    have hx_eq : x = ∑ j : n, dotProduct (b j) x • (b j : n → ℝ) := by
      ext k
      have hk := congrArg (fun v : EuclideanSpace ℝ n => v.ofLp k) hxe.symm
      simpa [xe, Finset.sum_apply, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct_comm] using hk
    have hAx : A *ᵥ x = ∑ j : n, (hA.eigenvalues j * dotProduct (b j) x) • (b j : n → ℝ) := by
      conv_lhs => rw [hx_eq]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis j, smul_smul, mul_comm]
    rw [hAx, dotProduct_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
    ring
  constructor
  · rw [hquad]
    refine Fintype.sum_equiv e _ _ fun j => ?_
    simp only [b, c, Matrix.IsHermitian.eigenvalues, e, Equiv.symm_apply_apply]
  · rw [hnorm]
    refine Fintype.sum_equiv e _ _ fun j => ?_
    simp only [b, c, e, Equiv.symm_apply_apply]

private lemma eigenvalues₀_le_add {A B : Matrix n n ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (t : ℝ)
    (hle : ∀ x : n → ℝ, dotProduct x (A *ᵥ x) ≤ dotProduct x (B *ᵥ x) + t * dotProduct x x)
    (k : Fin (Fintype.card n)) : hA.eigenvalues₀ k ≤ hB.eigenvalues₀ k + t := by
  let N := Fintype.card n
  let e := (Fintype.equivOfCardEq (Fintype.card_fin N)).symm
  let bA : Fin N → EuclideanSpace ℝ n := fun i => hA.eigenvectorBasis (e.symm i)
  let bB : Fin N → EuclideanSpace ℝ n := fun i => hB.eigenvectorBasis (e.symm i)
  have hbA : Orthonormal ℝ bA := hA.eigenvectorBasis.orthonormal.comp _ e.symm.injective
  have hbB : Orthonormal ℝ bB := hB.eigenvectorBasis.orthonormal.comp _ e.symm.injective
  let S1 : Finset (Fin N) := Finset.univ.filter fun i => i ≤ k
  let S2 : Finset (Fin N) := Finset.univ.filter fun i => k ≤ i
  let W1 : Submodule ℝ (EuclideanSpace ℝ n) := Submodule.span ℝ (bA '' (S1 : Set (Fin N)))
  let W2 : Submodule ℝ (EuclideanSpace ℝ n) := Submodule.span ℝ (bB '' (S2 : Set (Fin N)))
  have hcard1 : S1.card = k.val + 1 := by
    have : S1 = Finset.Iic k := by ext i; simp [S1]
    rw [this, Fin.card_Iic]
  have hcard2 : S2.card = N - k.val := by
    have : S2 = Finset.Ici k := by ext i; simp [S2]
    rw [this, Fin.card_Ici]
  have hdim1 : Module.finrank ℝ W1 = k.val + 1 := by
    have hli : LinearIndependent ℝ (fun i : S1 => bA i.val) :=
      hbA.linearIndependent.comp _ Subtype.val_injective
    have hrange : Set.range (fun i : S1 => bA i.val) = bA '' (S1 : Set (Fin N)) := by
      ext v; simp
    unfold W1
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_coe, hcard1]
  have hdim2 : Module.finrank ℝ W2 = N - k.val := by
    have hli : LinearIndependent ℝ (fun i : S2 => bB i.val) :=
      hbB.linearIndependent.comp _ Subtype.val_injective
    have hrange : Set.range (fun i : S2 => bB i.val) = bB '' (S2 : Set (Fin N)) := by
      ext v; simp
    unfold W2
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_coe, hcard2]
  have hinf_pos : 0 < Module.finrank ℝ (W1 ⊓ W2 : Submodule ℝ (EuclideanSpace ℝ n)) := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq W1 W2
    have hsup : Module.finrank ℝ (W1 ⊔ W2 : Submodule ℝ (EuclideanSpace ℝ n)) ≤ N := by
      calc Module.finrank ℝ (W1 ⊔ W2 : Submodule ℝ (EuclideanSpace ℝ n))
          ≤ Module.finrank ℝ (EuclideanSpace ℝ n) := Submodule.finrank_le _
        _ = N := finrank_euclideanSpace
    omega
  obtain ⟨⟨v, hv⟩, hv_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hinf_pos
  have hv0 : v ≠ 0 := fun h => hv_ne (Subtype.ext h)
  let x : n → ℝ := v
  have hx_pos : 0 < dotProduct x x := by
    have h1 : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv0) 2
    have h2 : ‖v‖ ^ 2 = dotProduct x x := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq, x]
    linarith
  have hA_ge : hA.eigenvalues₀ k * dotProduct x x ≤ dotProduct x (A *ᵥ x) := by
    obtain ⟨hq, hn⟩ := dotProduct_mulVec_eigenbasis hA x
    rw [hq, hn, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hik : i ≤ k
    · exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone hik) (sq_nonneg _)
    · have hzero : dotProduct (bA i) x = 0 := by
        have horth : ∀ w ∈ bA '' (S1 : Set (Fin N)), inner ℝ (bA i) w = 0 := by
          rintro _ ⟨j, hj, rfl⟩
          have hij : i ≠ j := fun h => hik (h ▸ (Finset.mem_filter.mp hj).2)
          exact (orthonormal_iff_ite.mp hbA i j).trans (ite_eq_right hij)
        have hmem : v ∈ Submodule.span ℝ (bA '' (S1 : Set (Fin N))) := hv.1
        have h0 : inner ℝ (bA i) v = 0 := by
          clear * - hmem horth
          induction hmem using Submodule.span_induction with
          | mem w hw => exact horth w hw
          | zero => simp
          | add u w _ _ hu hw => rw [inner_add_right, hu, hw, add_zero]
          | smul r u _ hu => rw [inner_smul_right, hu, mul_zero]
        rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
        simpa [dotProduct_comm, x] using h0
      simp only [bA, e, Equiv.symm_symm] at hzero
      simp [hzero]
  have hB_le : dotProduct x (B *ᵥ x) ≤ hB.eigenvalues₀ k * dotProduct x x := by
    obtain ⟨hq, hn⟩ := dotProduct_mulVec_eigenbasis hB x
    rw [hq, hn, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hki : k ≤ i
    · exact mul_le_mul_of_nonneg_right (hB.eigenvalues₀_antitone hki) (sq_nonneg _)
    · have hzero : dotProduct (bB i) x = 0 := by
        have horth : ∀ w ∈ bB '' (S2 : Set (Fin N)), inner ℝ (bB i) w = 0 := by
          rintro _ ⟨j, hj, rfl⟩
          have hij : i ≠ j := fun h => hki (h ▸ (Finset.mem_filter.mp hj).2)
          exact (orthonormal_iff_ite.mp hbB i j).trans (ite_eq_right hij)
        have hmem : v ∈ Submodule.span ℝ (bB '' (S2 : Set (Fin N))) := hv.2
        have h0 : inner ℝ (bB i) v = 0 := by
          clear * - hmem horth
          induction hmem using Submodule.span_induction with
          | mem w hw => exact horth w hw
          | zero => simp
          | add u w _ _ hu hw => rw [inner_add_right, hu, hw, add_zero]
          | smul r u _ hu => rw [inner_smul_right, hu, mul_zero]
        rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
        simpa [dotProduct_comm, x] using h0
      simp only [bB, e, Equiv.symm_symm] at hzero
      simp [hzero]
  have hle_x := hle x
  apply le_of_mul_le_mul_right _ hx_pos
  rw [add_mul]
  exact hA_ge.trans (hle_x.trans (add_le_add hB_le le_rfl))

/-- Loewner monotonicity of sorted eigenvalues (`eigenvalues₀`, which are antitone). -/
lemma eigenvalues₀_mono_of_le {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hle : ∀ x : n → ℝ, dotProduct x (A *ᵥ x) ≤ dotProduct x (B *ᵥ x))
    (k : Fin (Fintype.card n)) : hA.eigenvalues₀ k ≤ hB.eigenvalues₀ k := by
  simpa using eigenvalues₀_le_add hA hB 0 (by simpa using hle) k

/-- Rank-1 Cauchy interlacing: if `B = A + c • v vᵀ` with `c ≥ 0`, then
`hA.eigenvalues₀ k ≤ hB.eigenvalues₀ k` and `hB.eigenvalues₀ (k + 1) ≤ hA.eigenvalues₀ k`. -/
lemma eigenvalues₀_rank_one_interlace {A B : Matrix n n ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) {c : ℝ} (hc : 0 ≤ c) (v : n → ℝ)
    (hBA : B = A + c • Matrix.vecMulVec v v) :
    (∀ k : Fin (Fintype.card n), hA.eigenvalues₀ k ≤ hB.eigenvalues₀ k) ∧
    (∀ k : Fin (Fintype.card n), (hk : k.val + 1 < Fintype.card n) →
      hB.eigenvalues₀ ⟨k.val + 1, hk⟩ ≤ hA.eigenvalues₀ k) := by
  have hquad_diff : ∀ x : n → ℝ,
      dotProduct x (B *ᵥ x) = dotProduct x (A *ᵥ x) + c * (dotProduct v x) ^ 2 := fun x => by
    rw [hBA, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    congr 2
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  refine ⟨fun k => eigenvalues₀_mono_of_le hA hB (fun x => by
    rw [hquad_diff x]; linarith [mul_nonneg hc (sq_nonneg (dotProduct v x))]) k, ?_⟩
  intro k hk
  let N := Fintype.card n
  let k1 : Fin N := ⟨k.val + 1, hk⟩
  let e := (Fintype.equivOfCardEq (Fintype.card_fin N)).symm
  let bA : Fin N → EuclideanSpace ℝ n := fun i => hA.eigenvectorBasis (e.symm i)
  let bB : Fin N → EuclideanSpace ℝ n := fun i => hB.eigenvectorBasis (e.symm i)
  have hbA : Orthonormal ℝ bA := hA.eigenvectorBasis.orthonormal.comp _ e.symm.injective
  have hbB : Orthonormal ℝ bB := hB.eigenvectorBasis.orthonormal.comp _ e.symm.injective
  let S1 : Finset (Fin N) := Finset.univ.filter fun i => i ≤ k1
  let S2 : Finset (Fin N) := Finset.univ.filter fun i => k ≤ i
  let W1 : Submodule ℝ (EuclideanSpace ℝ n) := Submodule.span ℝ (bB '' (S1 : Set (Fin N)))
  let W2 : Submodule ℝ (EuclideanSpace ℝ n) := Submodule.span ℝ (bA '' (S2 : Set (Fin N)))
  let φ : EuclideanSpace ℝ n →ₗ[ℝ] ℝ :=
    { toFun := fun w => dotProduct v (w : n → ℝ)
      map_add' := fun x y => by simp [dotProduct_add]
      map_smul' := fun r x => by simp [dotProduct_smul] }
  let H : Submodule ℝ (EuclideanSpace ℝ n) := LinearMap.ker φ
  have hdimH : N - 1 ≤ Module.finrank ℝ H := by
    have hr := LinearMap.finrank_range_add_finrank_ker φ
    have hrg : Module.finrank ℝ (LinearMap.range φ) ≤ 1 := by
      calc Module.finrank ℝ (LinearMap.range φ)
          ≤ Module.finrank ℝ ℝ := Submodule.finrank_le _
        _ = 1 := Module.finrank_self ℝ
    have htot : Module.finrank ℝ (EuclideanSpace ℝ n) = N := finrank_euclideanSpace
    unfold H; omega
  have hdim1 : Module.finrank ℝ W1 = k.val + 2 := by
    have hli : LinearIndependent ℝ (fun i : S1 => bB i.val) :=
      hbB.linearIndependent.comp _ Subtype.val_injective
    have hrange : Set.range (fun i : S1 => bB i.val) = bB '' (S1 : Set (Fin N)) := by
      ext w; simp
    have hcard1 : S1.card = k.val + 2 := by
      have : S1 = Finset.Iic k1 := by ext i; simp [S1]
      rw [this, Fin.card_Iic]
    unfold W1
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_coe, hcard1]
  have hdim2 : Module.finrank ℝ W2 = N - k.val := by
    have hli : LinearIndependent ℝ (fun i : S2 => bA i.val) :=
      hbA.linearIndependent.comp _ Subtype.val_injective
    have hrange : Set.range (fun i : S2 => bA i.val) = bA '' (S2 : Set (Fin N)) := by
      ext w; simp
    have hcard2 : S2.card = N - k.val := by
      have : S2 = Finset.Ici k := by ext i; simp [S2]
      rw [this, Fin.card_Ici]
    unfold W2
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_coe, hcard2]
  have hdim1H : k.val + 1 ≤ Module.finrank ℝ (W1 ⊓ H : Submodule ℝ (EuclideanSpace ℝ n)) := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq W1 H
    have hsup : Module.finrank ℝ (W1 ⊔ H : Submodule ℝ (EuclideanSpace ℝ n)) ≤ N := by
      calc Module.finrank ℝ (W1 ⊔ H : Submodule ℝ (EuclideanSpace ℝ n))
          ≤ Module.finrank ℝ (EuclideanSpace ℝ n) := Submodule.finrank_le _
        _ = N := finrank_euclideanSpace
    omega
  have hinf_pos : 0 < Module.finrank ℝ ((W1 ⊓ H) ⊓ W2 : Submodule ℝ (EuclideanSpace ℝ n)) := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (W1 ⊓ H) W2
    have hsup : Module.finrank ℝ ((W1 ⊓ H) ⊔ W2 : Submodule ℝ (EuclideanSpace ℝ n)) ≤ N := by
      calc Module.finrank ℝ ((W1 ⊓ H) ⊔ W2 : Submodule ℝ (EuclideanSpace ℝ n))
          ≤ Module.finrank ℝ (EuclideanSpace ℝ n) := Submodule.finrank_le _
        _ = N := finrank_euclideanSpace
    omega
  obtain ⟨⟨w, hw⟩, hw_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hinf_pos
  have hw0 : w ≠ 0 := fun h => hw_ne (Subtype.ext h)
  let x : n → ℝ := w
  have hx_pos : 0 < dotProduct x x := by
    have h1 : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.mpr hw0) 2
    have h2 : ‖w‖ ^ 2 = dotProduct x x := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq, x]
    linarith
  have hvx : dotProduct v x = 0 := hw.1.2
  have hBA_eq : dotProduct x (B *ᵥ x) = dotProduct x (A *ᵥ x) := by
    rw [hquad_diff x, hvx]; ring
  have hB_ge : hB.eigenvalues₀ k1 * dotProduct x x ≤ dotProduct x (B *ᵥ x) := by
    obtain ⟨hq, hn⟩ := dotProduct_mulVec_eigenbasis hB x
    rw [hq, hn, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hik : i ≤ k1
    · exact mul_le_mul_of_nonneg_right (hB.eigenvalues₀_antitone hik) (sq_nonneg _)
    · have hzero : dotProduct (bB i) x = 0 := by
        have horth : ∀ u ∈ bB '' (S1 : Set (Fin N)), inner ℝ (bB i) u = 0 := by
          rintro _ ⟨j, hj, rfl⟩
          have hij : i ≠ j := fun h => hik (h ▸ (Finset.mem_filter.mp hj).2)
          exact (orthonormal_iff_ite.mp hbB i j).trans (ite_eq_right hij)
        have hmem : w ∈ Submodule.span ℝ (bB '' (S1 : Set (Fin N))) := hw.1.1
        have h0 : inner ℝ (bB i) w = 0 := by
          clear * - hmem horth
          induction hmem using Submodule.span_induction with
          | mem u hu => exact horth u hu
          | zero => simp
          | add u₁ u₂ _ _ h1 h2 => rw [inner_add_right, h1, h2, add_zero]
          | smul r u _ h1 => rw [inner_smul_right, h1, mul_zero]
        rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
        simpa [dotProduct_comm, x] using h0
      simp only [bB, e, Equiv.symm_symm] at hzero
      simp [hzero]
  have hA_le : dotProduct x (A *ᵥ x) ≤ hA.eigenvalues₀ k * dotProduct x x := by
    obtain ⟨hq, hn⟩ := dotProduct_mulVec_eigenbasis hA x
    rw [hq, hn, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hki : k ≤ i
    · exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone hki) (sq_nonneg _)
    · have hzero : dotProduct (bA i) x = 0 := by
        have horth : ∀ u ∈ bA '' (S2 : Set (Fin N)), inner ℝ (bA i) u = 0 := by
          rintro _ ⟨j, hj, rfl⟩
          have hij : i ≠ j := fun h => hki (h ▸ (Finset.mem_filter.mp hj).2)
          exact (orthonormal_iff_ite.mp hbA i j).trans (ite_eq_right hij)
        have hmem : w ∈ Submodule.span ℝ (bA '' (S2 : Set (Fin N))) := hw.2
        have h0 : inner ℝ (bA i) w = 0 := by
          clear * - hmem horth
          induction hmem using Submodule.span_induction with
          | mem u hu => exact horth u hu
          | zero => simp
          | add u₁ u₂ _ _ h1 h2 => rw [inner_add_right, h1, h2, add_zero]
          | smul r u _ h1 => rw [inner_smul_right, h1, mul_zero]
        rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
        simpa [dotProduct_comm, x] using h0
      simp only [bA, e, Equiv.symm_symm] at hzero
      simp [hzero]
  nlinarith

/-- Explicit Lipschitz constant for a real polynomial on `[-M, M]`. -/
lemma polynomial_lipschitz_on_Icc (Q : ℝ[X]) {M : ℝ} (_hM : 0 ≤ M) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Set.Icc (-M) M, ∀ y ∈ Set.Icc (-M) M,
      |Q.eval x - Q.eval y| ≤ L * |x - y| := by
  refine ⟨∑ k ∈ Finset.range (Q.natDegree + 1),
      |Q.coeff k| * (k : ℝ) * (max M 1) ^ k, ?_, ?_⟩
  · exact Finset.sum_nonneg fun k _ => by positivity
  · intro x hx y hy
    have hM1 : 1 ≤ max M 1 := le_max_right M 1
    have hxM : |x| ≤ max M 1 := (abs_le.mpr hx).trans (le_max_left M 1)
    have hyM : |y| ≤ max M 1 := (abs_le.mpr hy).trans (le_max_left M 1)
    rw [Q.eval_eq_sum_range, Q.eval_eq_sum_range, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [← mul_sub, abs_mul]
    have hpow : |x ^ k - y ^ k| ≤ (k : ℝ) * (max M 1) ^ k * |x - y| := by
      cases k with
      | zero => simp
      | succ m =>
        rw [← geom_sum₂_mul, abs_mul]
        have hsum : |∑ i ∈ Finset.range (m + 1), x ^ i * y ^ (m - i)| ≤
            ((m + 1 : ℕ) : ℝ) * (max M 1) ^ (m + 1) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ i ∈ Finset.range (m + 1), |x ^ i * y ^ (m - i)|
              ≤ ∑ _i ∈ Finset.range (m + 1), (max M 1) ^ (m + 1) := by
                refine Finset.sum_le_sum fun i hi => ?_
                have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                rw [abs_mul, abs_pow, abs_pow]
                calc |x| ^ i * |y| ^ (m - i)
                    ≤ (max M 1) ^ i * (max M 1) ^ (m - i) :=
                      mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hxM i)
                        (pow_le_pow_left₀ (abs_nonneg _) hyM (m - i))
                        (pow_nonneg (abs_nonneg _) _) (pow_nonneg (by linarith) _)
                  _ = (max M 1) ^ m := by rw [← pow_add, Nat.add_sub_cancel' him]
                  _ ≤ (max M 1) ^ (m + 1) :=
                      pow_le_pow_right₀ hM1 (Nat.le_succ m)
            _ = ((m + 1 : ℕ) : ℝ) * (max M 1) ^ (m + 1) := by simp
        exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
    calc |Q.coeff k| * |x ^ k - y ^ k|
        ≤ |Q.coeff k| * ((k : ℝ) * (max M 1) ^ k * |x - y|) :=
          mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
      _ = |Q.coeff k| * (k : ℝ) * (max M 1) ^ k * |x - y| := by ring

/-- Comparing the empirical spectral mean of `B = A - s • 1 + c • v vᵀ` (`c ≥ 0`) on a bounded
continuous `f` with the empirical mean of `A` on an approximating polynomial `Q`. -/
lemma empirical_rank_one_shift_bound {A B : Matrix n n ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hne : Nonempty n) {s c R δ : ℝ} (hc : 0 ≤ c) (_hR : 0 < R)
    (hs : |s| ≤ 1) (hδ : 0 < δ) (v : n → ℝ)
    (hBA : B = A - s • (1 : Matrix n n ℝ) + c • Matrix.vecMulVec v v)
    (hspec : ∀ i : Fin (Fintype.card n), |hA.eigenvalues₀ i| ≤ R)
    (f : BoundedContinuousFunction ℝ ℝ) (Q : ℝ[X])
    (hQ : ∀ x ∈ Set.Icc (-(R + 1)) (R + 1), |Q.eval x - f x| < δ)
    {L : ℝ} (hL0 : 0 ≤ L)
    (hQLip : ∀ x ∈ Set.Icc (-(R + 1)) (R + 1), ∀ y ∈ Set.Icc (-(R + 1)) (R + 1),
      |Q.eval x - Q.eval y| ≤ L * |x - y|) :
    let N : ℝ := (Fintype.card n : ℝ)
    |N⁻¹ * ∑ i : Fin (Fintype.card n), f (hB.eigenvalues₀ i) -
      N⁻¹ * ∑ i : Fin (Fintype.card n), Q.eval (hA.eigenvalues₀ i)| ≤
      δ + (2 * ‖f‖ + δ + 2 * L * (R + 1)) / N + L * |s| := by
  intro N
  have hN_nat : 0 < Fintype.card n := Fintype.card_pos
  have hN_pos : 0 < N := Nat.cast_pos.mpr hN_nat
  let A' : Matrix n n ℝ := A - s • (1 : Matrix n n ℝ)
  have hA' : A'.IsHermitian := by
    unfold A'
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hA.eq]; simp
  have hA'_shift : ∀ i : Fin (Fintype.card n),
      |hA'.eigenvalues₀ i - hA.eigenvalues₀ i| ≤ |s| := by
    intro i
    refine abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr ?_, sub_le_iff_le_add'.mpr ?_⟩
    · apply eigenvalues₀_le_add hA' hA
      intro x
      simp only [A', Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have hxx : 0 ≤ dotProduct x x := Finset.sum_nonneg fun k _ => mul_self_nonneg (x k)
      linarith [mul_le_mul_of_nonneg_right (neg_abs_le s) hxx]
    · apply eigenvalues₀_le_add hA hA'
      intro x
      simp only [A', Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have hxx : 0 ≤ dotProduct x x := Finset.sum_nonneg fun k _ => mul_self_nonneg (x k)
      linarith [mul_le_mul_of_nonneg_right (le_abs_self s) hxx]
  have hA'_in : ∀ i : Fin (Fintype.card n), hA'.eigenvalues₀ i ∈ Set.Icc (-(R + 1)) (R + 1) := by
    intro i
    have h1 := abs_le.mp (hspec i)
    have h2 := abs_le.mp (hA'_shift i)
    exact ⟨by linarith, by linarith⟩
  have hA_in : ∀ i : Fin (Fintype.card n), hA.eigenvalues₀ i ∈ Set.Icc (-(R + 1)) (R + 1) := by
    intro i
    have h1 := abs_le.mp (hspec i)
    exact ⟨by linarith, by linarith⟩
  obtain ⟨hB_ge, hB_le⟩ := eigenvalues₀_rank_one_interlace hA' hB hc v hBA
  -- Split off `i = 0` (`⟨0, hN_nat⟩`) and telescope `i ≥ 1`!
  let i0 : Fin (Fintype.card n) := ⟨0, hN_nat⟩
  rw [← mul_sub, abs_mul, abs_inv, abs_of_pos hN_pos, ← Finset.sum_sub_distrib]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
  have h0_bound : |f (hB.eigenvalues₀ i0) - Q.eval (hA.eigenvalues₀ i0)| ≤
      2 * ‖f‖ + δ := by
    have hf1 : |f (hB.eigenvalues₀ i0)| ≤ ‖f‖ := by
      simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (hB.eigenvalues₀ i0)
    have hf2 : |f (hA.eigenvalues₀ i0)| ≤ ‖f‖ := by
      simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (hA.eigenvalues₀ i0)
    have hq2 := (hQ (hA.eigenvalues₀ i0) (hA_in i0)).le
    have htri : |f (hB.eigenvalues₀ i0) - Q.eval (hA.eigenvalues₀ i0)| ≤
        |f (hB.eigenvalues₀ i0)| + |f (hA.eigenvalues₀ i0)| +
          |Q.eval (hA.eigenvalues₀ i0) - f (hA.eigenvalues₀ i0)| := by
      calc |f (hB.eigenvalues₀ i0) - Q.eval (hA.eigenvalues₀ i0)|
          = |f (hB.eigenvalues₀ i0) - f (hA.eigenvalues₀ i0) -
              (Q.eval (hA.eigenvalues₀ i0) - f (hA.eigenvalues₀ i0))| := by ring_nf
        _ ≤ |f (hB.eigenvalues₀ i0) - f (hA.eigenvalues₀ i0)| +
              |Q.eval (hA.eigenvalues₀ i0) - f (hA.eigenvalues₀ i0)| := abs_sub _ _
        _ ≤ |f (hB.eigenvalues₀ i0)| + |f (hA.eigenvalues₀ i0)| +
              |Q.eval (hA.eigenvalues₀ i0) - f (hA.eigenvalues₀ i0)| := by
            linarith [abs_sub (f (hB.eigenvalues₀ i0)) (f (hA.eigenvalues₀ i0))]
    linarith
  have hrest_bound : |∑ i ∈ Finset.univ.erase i0,
        (f (hB.eigenvalues₀ i) - Q.eval (hA.eigenvalues₀ i))| ≤
      N * (δ + L * |s|) + 2 * L * (R + 1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ i ∈ Finset.univ.erase i0,
        |f (hB.eigenvalues₀ i) - Q.eval (hA.eigenvalues₀ i)| ≤
          δ + L * |s| + L * (hA'.eigenvalues₀ ⟨i.val - 1, by omega⟩ - hA'.eigenvalues₀ i) := by
      intro i hi
      have hi_pos : 0 < i.val := Nat.pos_of_ne_zero (fun h =>
        (Finset.ne_of_mem_erase hi) (Fin.ext h))
      let p : Fin (Fintype.card n) := ⟨i.val - 1, by omega⟩
      have hp1 : p.val + 1 < Fintype.card n := by simp [p]; omega
      have hpi : (⟨p.val + 1, hp1⟩ : Fin (Fintype.card n)) = i := Fin.ext (by simp [p]; omega)
      have hBi_ge : hA'.eigenvalues₀ i ≤ hB.eigenvalues₀ i := hB_ge i
      have hBi_le : hB.eigenvalues₀ i ≤ hA'.eigenvalues₀ p := by
        simpa [hpi] using hB_le p hp1
      have hBi_in : hB.eigenvalues₀ i ∈ Set.Icc (-(R + 1)) (R + 1) :=
        ⟨(hA'_in i).1.trans hBi_ge, hBi_le.trans (hA'_in p).2⟩
      have h1 : |f (hB.eigenvalues₀ i) - Q.eval (hB.eigenvalues₀ i)| ≤ δ := by
        rw [abs_sub_comm]; exact (hQ _ hBi_in).le
      have h2 : |Q.eval (hB.eigenvalues₀ i) - Q.eval (hA'.eigenvalues₀ i)| ≤
          L * (hA'.eigenvalues₀ p - hA'.eigenvalues₀ i) := by
        calc |Q.eval (hB.eigenvalues₀ i) - Q.eval (hA'.eigenvalues₀ i)|
            ≤ L * |hB.eigenvalues₀ i - hA'.eigenvalues₀ i| :=
              hQLip _ hBi_in _ (hA'_in i)
          _ = L * (hB.eigenvalues₀ i - hA'.eigenvalues₀ i) := by
              rw [abs_of_nonneg (sub_nonneg.mpr hBi_ge)]
          _ ≤ L * (hA'.eigenvalues₀ p - hA'.eigenvalues₀ i) :=
              mul_le_mul_of_nonneg_left (by linarith) hL0
      have h3 : |Q.eval (hA'.eigenvalues₀ i) - Q.eval (hA.eigenvalues₀ i)| ≤ L * |s| :=
        (hQLip _ (hA'_in i) _ (hA_in i)).trans
          (mul_le_mul_of_nonneg_left (hA'_shift i) hL0)
      calc |f (hB.eigenvalues₀ i) - Q.eval (hA.eigenvalues₀ i)|
          ≤ |f (hB.eigenvalues₀ i) - Q.eval (hB.eigenvalues₀ i)| +
              |Q.eval (hB.eigenvalues₀ i) - Q.eval (hA'.eigenvalues₀ i)| +
              |Q.eval (hA'.eigenvalues₀ i) - Q.eval (hA.eigenvalues₀ i)| := by
            have htr1 := abs_sub_le (f (hB.eigenvalues₀ i)) (Q.eval (hB.eigenvalues₀ i))
              (Q.eval (hA.eigenvalues₀ i))
            have htr2 := abs_sub_le (Q.eval (hB.eigenvalues₀ i)) (Q.eval (hA'.eigenvalues₀ i))
              (Q.eval (hA.eigenvalues₀ i))
            linarith
        _ ≤ δ + L * |s| + L * (hA'.eigenvalues₀ p - hA'.eigenvalues₀ i) := by linarith
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have hcard_le : ((Finset.univ.erase i0).card : ℝ) ≤ N := by
      apply Nat.cast_le.mpr
      simp
    have htel : ∑ i ∈ Finset.univ.erase i0,
        (hA'.eigenvalues₀ ⟨i.val - 1, by omega⟩ - hA'.eigenvalues₀ i) ≤ 2 * (R + 1) := by
      let b : ℕ → ℝ := fun j => hA'.eigenvalues₀ ⟨j % Fintype.card n, Nat.mod_lt _ hN_nat⟩
      have hbij : ∑ i ∈ Finset.univ.erase i0,
            (hA'.eigenvalues₀ ⟨i.val - 1, by omega⟩ - hA'.eigenvalues₀ i) =
          ∑ k ∈ Finset.range (Fintype.card n - 1),
            (b k - b (k + 1)) := by
        refine Finset.sum_bij (fun i _ => i.val - 1) ?_ ?_ ?_ ?_
        · intro i hi
          have hi_pos : 0 < i.val := Nat.pos_of_ne_zero fun h =>
            (Finset.ne_of_mem_erase hi) (Fin.ext h)
          exact Finset.mem_range.mpr (by omega)
        · intro i₁ hi₁ i₂ hi₂ h
          have h1 : 0 < i₁.val := Nat.pos_of_ne_zero fun he =>
            (Finset.ne_of_mem_erase hi₁) (Fin.ext he)
          have h2 : 0 < i₂.val := Nat.pos_of_ne_zero fun he =>
            (Finset.ne_of_mem_erase hi₂) (Fin.ext he)
          exact Fin.ext (by omega)
        · intro k hk
          have hk' := Finset.mem_range.mp hk
          refine ⟨⟨k + 1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
          intro h; have := congrArg Fin.val h; simp [i0] at this
        · intro i hi
          have hi_pos : 0 < i.val := Nat.pos_of_ne_zero fun h =>
            (Finset.ne_of_mem_erase hi) (Fin.ext h)
          simp only [b, Nat.sub_add_cancel hi_pos, Nat.mod_eq_of_lt i.isLt,
            Nat.mod_eq_of_lt (by omega : i.val - 1 < Fintype.card n)]
      rw [hbij, Finset.sum_range_sub']
      simp only [b, Nat.zero_mod, Nat.mod_eq_of_lt (by omega :
        Fintype.card n - 1 < Fintype.card n)]
      have hhi := (hA'_in ⟨0, hN_nat⟩).2
      have hlo := (hA'_in ⟨Fintype.card n - 1, by omega⟩).1
      linarith
    have hnonneg : 0 ≤ δ + L * |s| := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hcard_le hnonneg,
      mul_le_mul_of_nonneg_left htel hL0]
  calc N⁻¹ * |f (hB.eigenvalues₀ i0) - Q.eval (hA.eigenvalues₀ i0) +
          ∑ i ∈ Finset.univ.erase i0, (f (hB.eigenvalues₀ i) - Q.eval (hA.eigenvalues₀ i))|
      ≤ N⁻¹ * (|f (hB.eigenvalues₀ i0) - Q.eval (hA.eigenvalues₀ i0)| +
          |∑ i ∈ Finset.univ.erase i0,
            (f (hB.eigenvalues₀ i) - Q.eval (hA.eigenvalues₀ i))|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (inv_nonneg.mpr hN_pos.le)
    _ ≤ N⁻¹ * ((2 * ‖f‖ + δ) + (N * (δ + L * |s|) + 2 * L * (R + 1))) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hN_pos.le)
    _ = δ + (2 * ‖f‖ + δ + 2 * L * (R + 1)) / N + L * |s| := by
        field_simp [hN_pos.ne']; ring

end EigenvalueInterlacing

section GeneralTransferTrace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma sum_extend_zero (S : Finset ι) (f : S → ℝ) :
    (∑ u : ι, if hu : u ∈ S then f ⟨u, hu⟩ else 0) = ∑ u : S, f u := by
  rw [← Finset.sum_subset (Finset.subset_univ S) (by
    intro x _ hx; simp [hx]), ← Finset.sum_attach]
  simp

/-- Every eigenvalue of `d • (P_S U P_S)` lies in `[-d, d]` when `U` is a symmetric involution. -/
lemma abs_eigenvalue_compression_le {U : Matrix ι ι ℝ} (hUs : U.IsSymm) (hU2 : U * U = 1)
    (S : Finset ι) {d : ℝ} (hd : 0 ≤ d) :
    let X : Matrix S S ℝ := d • U.submatrix Subtype.val Subtype.val
    have hX : X.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_smul, Matrix.transpose_submatrix, hUs.eq]
    ∀ i : Fin (Fintype.card S), |hX.eigenvalues₀ i| ≤ d := by
  intro X hX i
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card S))).symm
  let v : S → ℝ := hX.eigenvectorBasis (e.symm i)
  have hv_unit : dotProduct v v = 1 := by
    have h1 := (orthonormal_iff_ite.mp hX.eigenvectorBasis.orthonormal) (e.symm i) (e.symm i)
    simp only [↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
    exact h1
  have hv_eig : X *ᵥ v = hX.eigenvalues₀ i • v := by
    simpa [v, Matrix.IsHermitian.eigenvalues, e] using hX.mulVec_eigenvectorBasis (e.symm i)
  let vext : ι → ℝ := fun u => if hu : u ∈ S then v ⟨u, hu⟩ else 0
  have hvext_norm : dotProduct vext vext = 1 := by
    simp only [dotProduct, vext]
    have h1 : ∀ u : ι, (if hu : u ∈ S then v ⟨u, hu⟩ else 0) *
        (if hu : u ∈ S then v ⟨u, hu⟩ else 0) =
        if hu : u ∈ S then v ⟨u, hu⟩ * v ⟨u, hu⟩ else 0 := fun u => by split_ifs <;> ring
    simp_rw [h1]
    exact (sum_extend_zero S (fun x => v x * v x)).trans hv_unit
  have hUv_norm : dotProduct (U *ᵥ vext) (U *ᵥ vext) = 1 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hUs.eq, Matrix.mulVec_mulVec, hU2,
      Matrix.one_mulVec, hvext_norm]
  have hproj_le : dotProduct vext (U *ᵥ vext) ^ 2 ≤ 1 := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ vext (U *ᵥ vext)
    have hcs2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (-vext) (U *ᵥ vext)
    have h1 : ∑ u : ι, vext u ^ 2 = 1 := by simpa [dotProduct, sq] using hvext_norm
    have h2 : ∑ u : ι, (U *ᵥ vext) u ^ 2 = 1 := by simpa [dotProduct, sq] using hUv_norm
    have hneg : ∑ u : ι, (-vext) u ^ 2 = 1 := by simpa [neg_sq] using h1
    rw [h1, h2, Real.sqrt_one, mul_one] at hcs
    rw [hneg, h2, Real.sqrt_one, mul_one] at hcs2
    have hsum1 : dotProduct vext (U *ᵥ vext) ≤ 1 := hcs
    have hsum2 : -dotProduct vext (U *ᵥ vext) ≤ 1 := by
      simpa [dotProduct, Finset.sum_neg_distrib] using hcs2
    nlinarith
  have heq : hX.eigenvalues₀ i = d * dotProduct vext (U *ᵥ vext) := by
    have hdot : dotProduct v (X *ᵥ v) = hX.eigenvalues₀ i := by
      rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_unit, mul_one]
    rw [← hdot]
    simp only [X, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, vext]
    have hinner : ∀ x : S, ∑ y : S, U x.val y.val * v y =
        ∑ y : ι, U x.val y * (if hy : y ∈ S then v ⟨y, hy⟩ else 0) := fun x => by
      have h2 : ∀ y : ι, U x.val y * (if hy : y ∈ S then v ⟨y, hy⟩ else 0) =
          if hy : y ∈ S then U x.val y * v ⟨y, hy⟩ else 0 := fun y => by split_ifs <;> ring
      simp_rw [h2]
      exact (sum_extend_zero S (fun y => U x.val y.val * v y)).symm
    simp_rw [hinner]
    have houter : ∀ x : ι, (if hx : x ∈ S then v ⟨x, hx⟩ else 0) *
          (∑ y : ι, U x y * (if hy : y ∈ S then v ⟨y, hy⟩ else 0)) =
        if hx : x ∈ S then v ⟨x, hx⟩ *
          (∑ y : ι, U x y * (if hy : y ∈ S then v ⟨y, hy⟩ else 0)) else 0 := fun x => by
      split_ifs <;> ring
    simp_rw [houter]
    symm; exact sum_extend_zero S (fun x =>
      v x * ∑ y : ι, U x.val y * (if hy : y ∈ S then v ⟨y, hy⟩ else 0))
  rw [heq, abs_mul, abs_of_nonneg hd]
  have habs : |dotProduct vext (U *ᵥ vext)| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith
  nlinarith

private noncomputable def scaledT (d x : ℝ) (m : ℕ) : ℝ :=
  2 * Real.sqrt (d - 1) ^ m *
    (Polynomial.Chebyshev.T ℝ m).eval (x / (2 * Real.sqrt (d - 1)))

private lemma scaledT_recurrence {d : ℝ} (hd : 2 ≤ d) (x : ℝ) (m : ℕ) :
    scaledT d x (m + 2) = x * scaledT d x (m + 1) - (d - 1) * scaledT d x m := by
  have hp : 0 < d - 1 := by linarith
  have hs := Real.sqrt_pos.mpr hp
  unfold scaledT
  rw [show ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 by push_cast; rfl, Polynomial.Chebyshev.T_add_two]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
    Nat.cast_add, Nat.cast_one, pow_add, pow_one]
  field_simp
  ring_nf
  simp only [show Real.sqrt (-1 + d) ^ 2 = -1 + d from Real.sq_sqrt (by linarith)]
  ring

private lemma scaledT_one {d : ℝ} (hd : 2 ≤ d) (x : ℝ) : scaledT d x 1 = x := by
  have hp : 0 < d - 1 := by linarith
  simp only [scaledT, pow_one, Nat.cast_one, Polynomial.Chebyshev.T_one, Polynomial.eval_X]
  field_simp

-- The two compressed powers have the same recurrence as the Chebyshev polynomials.
private lemma scaledT_diff {d x : ℝ} (hd : 2 ≤ d) (a b : ℕ → ℝ)
    (ha : a 0 = 1) (hb : d * b 0 = x)
    (hs : ∀ m, a (m + 1) = (d - 1) * b m)
    (ht : ∀ m, b (m + 1) = x * b m - a m) (m : ℕ) :
    d * (b (m + 1) - a m) = scaledT d x (m + 2) - scaledT d x m := by
  have h0 : scaledT d x 0 = 2 := by simp [scaledT]
  induction m using Nat.twoStepInduction with
  | zero =>
    rw [scaledT_recurrence hd x 0, scaledT_one hd, h0, ht, ha]
    linear_combination x * hb
  | one =>
    rw [scaledT_recurrence hd x 1, scaledT_recurrence hd x 0, scaledT_one hd, h0,
      ht 1, ht 0, hs 0, ha]
    linear_combination (x ^ 2 - 2 * (d - 1)) * hb
  | more m ih ih' =>
    have hrec : ∀ j, b (j + 2) = x * b (j + 1) - (d - 1) * b j := fun j => by
      rw [ht (j + 1), hs]
    have harec : a (m + 2) = x * a (m + 1) - (d - 1) * a m := by
      rw [hs (m + 1), hs m, ht m]; ring
    rw [show m + 2 + 1 = m + 1 + 2 by omega, hrec (m + 1), harec,
      scaledT_recurrence hd x (m + 2)]
    linear_combination x * ih' - (d - 1) * ih + scaledT_recurrence hd x m

private lemma trace_in_basis {X : Matrix ι ι ℝ} (hX : X.IsHermitian) (A : Matrix ι ι ℝ) :
    A.trace = ∑ i, dotProduct (hX.eigenvectorBasis i) (A *ᵥ hX.eigenvectorBasis i) := by
  let V : Matrix ι ι ℝ := hX.eigenvectorUnitary
  have hv : V * Vᵀ = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_mul_star_self hX.eigenvectorUnitary
  calc A.trace = (Vᵀ * A * V).trace := by
          rw [Matrix.trace_mul_cycle, hv, Matrix.one_mul]
    _ = _ := by
          rw [Matrix.mul_assoc, Matrix.trace]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, V,
            Matrix.IsHermitian.eigenvectorUnitary_apply, dotProduct, Matrix.mulVec]

private lemma compress_mul_diag (S : Finset ι) (A B : Matrix ι ι ℝ) :
    (A * (Matrix.diagonal fun u => if u ∈ S then (1 : ℝ) else 0) * B).submatrix
        (Subtype.val : S → ι) (Subtype.val : S → ι) =
      A.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι) *
        B.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι) := by
  ext i j
  rw [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.submatrix_apply]
  simpa [mul_ite, ite_mul] using sum_extend_zero S (fun k => A i k * B k j)

private lemma trace_mul_proj (S : Finset ι) (A : Matrix ι ι ℝ) :
    (A * (Matrix.diagonal fun u => if u ∈ S then (1 : ℝ) else 0)).trace =
      (A.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)).trace := by
  simpa [Matrix.trace, Matrix.mul_diagonal] using sum_extend_zero S (fun k => A k k)

/-- Exact Chebyshev trace identity for `M_d = U * (d • P_S - 1)` for ALL `d ≥ 2` and ALL `m : ℕ`:
- for even `m`: `Tr(M_d^m) = 2 (√(d-1))^m ∑_j T_m(λ_j / (2√(d-1))) + (|ι| - 2 |S|)`;
- for odd `m`: `Tr(M_d^m) = 2 (√(d-1))^m ∑_j T_m(λ_j / (2√(d-1)))`. -/
theorem chebyshev_trace_general {U : Matrix ι ι ℝ} (hUs : U.IsSymm) (hU2 : U * U = 1)
    (hUtr : U.trace = 0) (S : Finset ι) {d : ℝ} (hd : 2 ≤ d) (m : ℕ) :
    let P : Matrix ι ι ℝ := Matrix.diagonal fun u => if u ∈ S then (1 : ℝ) else 0
    let M : Matrix ι ι ℝ := U * (d • P - 1)
    let X : Matrix S S ℝ := d • U.submatrix Subtype.val Subtype.val
    have hX : X.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_smul, Matrix.transpose_submatrix, hUs.eq]
    (M ^ m).trace =
      2 * (Real.sqrt (d - 1)) ^ m *
          ∑ i : Fin (Fintype.card S),
            (Polynomial.Chebyshev.T ℝ m).eval (hX.eigenvalues₀ i / (2 * Real.sqrt (d - 1))) +
        if Even m then ((Fintype.card ι : ℝ) - 2 * (S.card : ℝ)) else 0 := by
  intro P M X hX
  let C := fun A : Matrix ι ι ℝ => A.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)
  let A := fun j : ℕ => C (M ^ j)
  let B := fun j : ℕ => C (M ^ j * U)
  have hA0 : A 0 = 1 := by
    ext i j
    simp only [A, C, pow_zero, Matrix.submatrix_apply, Matrix.one_apply, Subtype.val_inj]
  have hB0 : d • B 0 = X := by simp [B, C, X]
  have hA : ∀ j, A (j + 1) = (d - 1) • B j := by
    intro j
    have h : M ^ (j + 1) = M ^ j * U * (d • P - 1) := by
      rw [pow_succ, Matrix.mul_assoc]
    unfold A B C
    rw [h, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
    ext i k
    simp [P, Matrix.mul_diagonal, sub_mul]
  have hB : ∀ j, B (j + 1) = B j * X - A j := by
    intro j
    have h : M ^ (j + 1) * U = d • (M ^ j * U * P * U) - M ^ j := by
      rw [pow_succ, show M = U * (d • P - 1) from rfl, ← Matrix.mul_assoc,
        Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_mul, Matrix.smul_mul,
        Matrix.mul_assoc (M ^ j) U U, hU2, Matrix.mul_one]
    unfold A B C
    rw [h, Matrix.submatrix_sub, Matrix.submatrix_smul]
    change d • C (M ^ j * U * P * U) - C (M ^ j) = _
    rw [show C (M ^ j * U * P * U) = B j * C U from compress_mul_diag S _ _,
      show X = d • C U from rfl, Matrix.mul_smul]
  have hdiff : ∀ j, (M ^ (j + 2)).trace - (M ^ j).trace =
      d * ((B (j + 1)).trace - (A j).trace) := by
    intro j
    have h1 : M ^ (j + 2) = d • (M ^ (j + 1) * U * P) - M ^ (j + 1) * U := by
      rw [pow_succ, show M = U * (d • P - 1) from rfl, ← Matrix.mul_assoc,
        Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
    have h2 : (M ^ (j + 1) * U).trace = d * (A j).trace - (M ^ j).trace := by
      have hu : U * M = d • P - 1 := by
        unfold M; rw [← Matrix.mul_assoc, hU2, Matrix.one_mul]
      rw [pow_succ', Matrix.trace_mul_cycle,
        hu, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
        Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm P, trace_mul_proj S]
    rw [h1, Matrix.trace_sub, h2, Matrix.trace_smul, smul_eq_mul, trace_mul_proj S,
      show B (j + 1) = C (M ^ (j + 1) * U) from rfl]
    unfold C
    ring
  have hterm : ∀ j, d * ((B (j + 1)).trace - (A j).trace) =
      (∑ i, scaledT d (hX.eigenvalues i) (j + 2)) - ∑ i, scaledT d (hX.eigenvalues i) j := by
    intro j
    rw [trace_in_basis hX (B _), trace_in_basis hX (A _), ← Finset.sum_sub_distrib,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    let v : S → ℝ := hX.eigenvectorBasis i
    have hv : dotProduct v v = 1 := by
      simpa only [↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
        orthonormal_iff_ite.mp hX.eigenvectorBasis.orthonormal i i
    have he : X *ᵥ v = hX.eigenvalues i • v := hX.mulVec_eigenvectorBasis i
    apply scaledT_diff hd (fun k => dotProduct v (A k *ᵥ v))
      (fun k => dotProduct v (B k *ᵥ v)) _ _ _ _ j
    · rw [hA0, Matrix.one_mulVec, hv]
    · rw [← smul_eq_mul, ← dotProduct_smul, ← Matrix.smul_mulVec, hB0, he,
        dotProduct_smul, smul_eq_mul, hv, mul_one]
    · intro k; rw [hA, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    · intro k
      rw [hB, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hsum : ∀ j, (M ^ j).trace = (∑ i, scaledT d (hX.eigenvalues i) j) +
      if Even j then ((Fintype.card ι : ℝ) - 2 * (S.card : ℝ)) else 0 := by
    intro j
    induction j using Nat.twoStepInduction with
    | zero => simp [scaledT]; ring
    | one =>
      have ht : X.trace = ∑ i, hX.eigenvalues i := by
        simpa using hX.trace_eq_sum_eigenvalues
      simp only [scaledT_one hd, ← ht, pow_one, Nat.not_even_one, ↓reduceIte, add_zero]
      unfold M X
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, hUtr,
        sub_zero, Matrix.trace_smul, trace_mul_proj, Matrix.trace_smul]
    | more j ih _ =>
      simp only [show Even (j + 2) ↔ Even j by rw [Nat.even_add]; simp]
      linarith only [ih, hdiff j, hterm j]
  rw [hsum]
  congr 1
  rw [Finset.mul_sum]
  exact Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun i => rfl

end GeneralTransferTrace

section ChebyshevExpansion

private lemma chebyshev_T_natDegree_and_leadingCoeff :
    ∀ m : ℕ, (Polynomial.Chebyshev.T ℝ m).natDegree = m ∧
      (Polynomial.Chebyshev.T ℝ m).leadingCoeff = if m = 0 then 1 else (2 : ℝ) ^ (m - 1) := by
  intro m
  by_cases h : m = 0 <;>
    simp [Polynomial.Chebyshev.natDegree_T, Polynomial.Chebyshev.leadingCoeff_T, h]

/-- Every real polynomial `Q` expands in scaled Chebyshev polynomials `T_m(x / r)` (`r > 0`). -/
lemma exists_chebyshev_expansion (Q : ℝ[X]) {r : ℝ} (hr : 0 < r) :
    ∃ (D : ℕ) (c : Fin (D + 1) → ℝ),
      ∀ x : ℝ, Q.eval x =
        ∑ m : Fin (D + 1), c m * (Polynomial.Chebyshev.T ℝ m.val).eval (x / r) := by
  suffices h : ∀ D : ℕ, ∀ P : ℝ[X], P.natDegree ≤ D →
      ∃ c : Fin (D + 1) → ℝ,
        ∀ x : ℝ, P.eval x =
          ∑ m : Fin (D + 1), c m * (Polynomial.Chebyshev.T ℝ m.val).eval (x / r) by
    obtain ⟨c, hc⟩ := h Q.natDegree Q le_rfl
    exact ⟨Q.natDegree, c, hc⟩
  intro D
  induction D with
  | zero =>
    intro P hP
    refine ⟨fun _ => P.coeff 0, fun x => ?_⟩
    rw [Fin.sum_univ_one]
    conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hP)]
    simp
  | succ D ih =>
    intro P hP
    let Tm : ℝ[X] := (Polynomial.Chebyshev.T ℝ (D + 1)).comp (Polynomial.C r⁻¹ * Polynomial.X)
    obtain ⟨hdegT, hlcT⟩ := chebyshev_T_natDegree_and_leadingCoeff (D + 1)
    push_cast at hdegT
    have hlcT' : (Polynomial.Chebyshev.T ℝ (D + 1)).leadingCoeff = (2 : ℝ) ^ D := by
      simpa using hlcT
    have hlin_deg : (Polynomial.C r⁻¹ * Polynomial.X : ℝ[X]).natDegree = 1 :=
      Polynomial.natDegree_C_mul_X r⁻¹ (inv_ne_zero hr.ne')
    have hlin_lc : (Polynomial.C r⁻¹ * Polynomial.X : ℝ[X]).leadingCoeff = r⁻¹ :=
      Polynomial.leadingCoeff_C_mul_X r⁻¹
    have hTm_deg : Tm.natDegree = D + 1 := by
      unfold Tm; rw [Polynomial.natDegree_comp, hdegT, hlin_deg, mul_one]
    have hTm_lc : Tm.leadingCoeff = (2 : ℝ) ^ D * (r⁻¹) ^ (D + 1) := by
      unfold Tm
      rw [Polynomial.leadingCoeff_comp (by omega : (Polynomial.C r⁻¹ * Polynomial.X).natDegree ≠ 0),
        hlcT', hlin_lc, hdegT]
    have hTm_lc_ne : Tm.leadingCoeff ≠ 0 := by rw [hTm_lc]; positivity
    let α : ℝ := P.coeff (D + 1) / Tm.leadingCoeff
    let P' : ℝ[X] := P - Polynomial.C α * Tm
    have hP'_deg : P'.natDegree ≤ D := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      simp only [P', Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      by_cases hk1 : k = D + 1
      · subst hk1
        have hTm_c : Tm.coeff (D + 1) = Tm.leadingCoeff := by
          rw [← hTm_deg]; rfl
        rw [hTm_c]; simp only [α]; field_simp [hTm_lc_ne]; ring
      · have hgt : D + 1 < k := by omega
        have h1 : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have h2 : Tm.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [h1, h2]; ring
    obtain ⟨c', hc'⟩ := ih P' hP'_deg
    refine ⟨fun m => if hm : m.val ≤ D then c' ⟨m.val, by omega⟩ else α, fun x => ?_⟩
    rw [Fin.sum_univ_castSucc]
    have hcast : ∑ m : Fin (D + 1),
        (if hm : (m.castSucc : Fin (D + 2)).val ≤ D then c' ⟨m.val, by omega⟩ else α) *
          (Polynomial.Chebyshev.T ℝ m.val).eval (x / r) = P'.eval x := by
      rw [hc' x]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [Nat.le_of_lt_succ m.isLt]
    simp only [Fin.val_castSucc] at hcast ⊢
    rw [hcast]
    have hlast : ¬ (Fin.last (D + 1) : Fin (D + 2)).val ≤ D := by simp
    simp only [hlast, ↓reduceDIte]
    simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]
    have hTm_eval : Tm.eval x = (Polynomial.Chebyshev.T ℝ (D + 1)).eval (x / r) := by
      simp [Tm, Polynomial.eval_comp, div_eq_inv_mul]
    simp only [P', Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hTm_eval]
    ring

end ChebyshevExpansion

section NecklaceTraceBound

/-- Exact statement of `Paley.necklace_estimate` (`thm:neck`) as a Prop hypothesis. -/
@[expose] def NecklaceEstimateHyp : Prop :=
  ∀ (a : ℕ), ∃ C : ℝ, 0 < C ∧
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      Fintype.card K % 4 = 1 →
    ∀ (B : Finset K), B.card ≤ a →
    ∀ (k : ℕ) (hk : 1 ≤ k) (Z : Fin k → Finset K),
      (∀ i, (Z i).Nonempty ∧ Z i ⊆ B) →
      |∑ x : Fin k → K,
          ∏ i : Fin k,
            (∏ z ∈ Z i, (quadraticChar K (x i - z) : ℝ)) *
              (quadraticChar K
                (x ⟨(i.val + 1) % k,
                  Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)⟩ -
                  x i) : ℝ)| ≤
        C * ((a + 1 : ℝ) ^ (k - 2)) * (Fintype.card K : ℝ) ^ (((k : ℝ) + 1) / 2)

noncomputable local instance {K : Type} (G : SimpleGraph K) :
    DecidableRel G.Adj := Classical.decRel _

open Paley.Basic

private lemma necklace_pair_bound {a : ℕ} {C : ℝ}
    (hneck_a : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      Fintype.card K % 4 = 1 →
      ∀ (B : Finset K), B.card ≤ a →
      ∀ (k : ℕ) (hk : 1 ≤ k) (Z : Fin k → Finset K),
        (∀ i, (Z i).Nonempty ∧ Z i ⊆ B) →
        |∑ x : Fin k → K,
            ∏ i : Fin k,
              (∏ z ∈ Z i, (quadraticChar K (x i - z) : ℝ)) *
                (quadraticChar K
                  (x ⟨(i.val + 1) % k,
                    Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)⟩ -
                    x i) : ℝ)| ≤
          C * ((a + 1 : ℝ) ^ (k - 2)) * (Fintype.card K : ℝ) ^ (((k : ℝ) + 1) / 2))
    (K : Type) [Field K] [Fintype K] [DecidableEq K] (hq : Fintype.card K % 4 = 1)
    (I : Finset K) (hI : I.card = a) :
    ∀ Z : Finset K, Z.Nonempty → Z ⊆ I →
      |∑ v : K, ∏ u ∈ Z, (quadraticChar K (v - u) : ℝ)| ≤
      Real.sqrt (C * (Fintype.card K : ℝ) ^ ((3 : ℝ) / 2) + (Fintype.card K : ℝ)) := by
  intro Z hZne hZI
  let fZ : K → ℝ := fun v => ∏ u ∈ Z, (quadraticChar K (v - u) : ℝ)
  have hneck2 := hneck_a K hq I hI.le 2 (by omega) (fun _ => Z) (fun _ => ⟨hZne, hZI⟩)
  have hpow2 : ((a + 1 : ℝ) ^ (2 - 2 : ℕ)) = 1 := by simp
  have hexp2 : (((2 : ℕ) : ℝ) + 1) / 2 = (3 : ℝ) / 2 := by norm_num
  rw [hpow2, mul_one, hexp2] at hneck2
  -- Rewrite the `k = 2` necklace sum as `(∑ fZ)^2 - ∑ fZ^2`!
  have hneck_eq : ∑ x : Fin 2 → K,
        ∏ i : Fin 2,
          (∏ z ∈ Z, (quadraticChar K (x i - z) : ℝ)) *
            (quadraticChar K
              (x ⟨(i.val + 1) % 2, Nat.mod_lt _ (by omega)⟩ - x i) : ℝ) =
      (∑ v : K, fZ v) ^ 2 - ∑ v : K, fZ v ^ 2 := by
    have hbij : ∑ x : Fin 2 → K,
          ∏ i : Fin 2, fZ (x i) *
            (quadraticChar K
              (x ⟨(i.val + 1) % 2, Nat.mod_lt _ (by omega)⟩ - x i) : ℝ) =
        ∑ p : K × K, fZ p.1 * fZ p.2 *
          ((quadraticChar K (p.2 - p.1) : ℝ) * (quadraticChar K (p.1 - p.2) : ℝ)) := by
      refine Fintype.sum_equiv (finTwoArrowEquiv K) _ _ fun x => ?_
      rw [Fin.prod_univ_two]
      change fZ (x 0) * (quadraticChar K (x 1 - x 0) : ℝ) *
        (fZ (x 1) * (quadraticChar K (x 0 - x 1) : ℝ)) = fZ (x 0) * fZ (x 1) *
          ((quadraticChar K (x 1 - x 0) : ℝ) * (quadraticChar K (x 0 - x 1) : ℝ))
      ring
    rw [hbij]
    have hterm : ∀ p : K × K,
        fZ p.1 * fZ p.2 *
          ((quadraticChar K (p.2 - p.1) : ℝ) * (quadraticChar K (p.1 - p.2) : ℝ)) =
        if p.1 = p.2 then 0 else fZ p.1 * fZ p.2 := fun p => by
      by_cases h : p.1 = p.2
      · rw [ite_eq_left h, h, sub_self, quadraticChar_zero]; simp
      · rw [ite_eq_right h]
        have hsym : quadraticChar K (p.1 - p.2) = quadraticChar K (p.2 - p.1) :=
          quadraticChar_sub_comm hq p.1 p.2
        have hsq : (quadraticChar K (p.2 - p.1) : ℝ) ^ 2 = 1 := by
          exact_mod_cast quadraticChar_sq_one (sub_ne_zero.mpr (Ne.symm h))
        rw [hsym, ← sq, hsq, mul_one]
    simp_rw [hterm]
    rw [Fintype.sum_prod_type]
    have hrow : ∀ x : K, ∑ y : K, (if x = y then (0 : ℝ) else fZ x * fZ y) =
        fZ x * (∑ y : K, fZ y) - fZ x ^ 2 := fun x => by
      rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x),
        ← Finset.add_sum_erase Finset.univ (fun y => fZ x * fZ y) (Finset.mem_univ x)]
      simp only [↓reduceIte, zero_add]
      have hrest : ∑ y ∈ Finset.univ.erase x, (if x = y then (0 : ℝ) else fZ x * fZ y) =
          ∑ y ∈ Finset.univ.erase x, fZ x * fZ y :=
        Finset.sum_congr rfl fun y hy => ite_eq_right (Finset.ne_of_mem_erase hy).symm
      rw [hrest]; ring
    simp_rw [hrow, Finset.sum_sub_distrib, ← Finset.sum_mul, sq]
  rw [hneck_eq] at hneck2
  have hfZ_sq : ∑ v : K, fZ v ^ 2 ≤ (Fintype.card K : ℝ) := by
    calc ∑ v : K, fZ v ^ 2 ≤ ∑ _v : K, (1 : ℝ) := by
          refine Finset.sum_le_sum fun v _ => ?_
          simp only [fZ, ← Finset.prod_pow]
          refine Finset.prod_le_one₀ (fun u _ => sq_nonneg _) fun u _ => ?_
          by_cases hvu : v - u = 0
          · rw [hvu, quadraticChar_zero]; norm_num
          · have h1 : (quadraticChar K (v - u) : ℝ) ^ 2 = 1 := by
              exact_mod_cast quadraticChar_sq_one hvu
            linarith
      _ = (Fintype.card K : ℝ) := by simp
  have hsq_le : (∑ v : K, fZ v) ^ 2 ≤
      C * (Fintype.card K : ℝ) ^ ((3 : ℝ) / 2) + (Fintype.card K : ℝ) := by
    have h1 := (abs_le.mp hneck2).2
    linarith
  exact Real.abs_le_sqrt hsq_le

/-- For `|I| = a`, `|V| = p / 2^a + O_a(p^{3/4})` from `thm:neck` at `k = 2`. -/
lemma card_indepLoc_approx {a : ℕ} {C : ℝ} (_hC : 0 < C)
    (hneck_a : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      Fintype.card K % 4 = 1 →
      ∀ (B : Finset K), B.card ≤ a →
      ∀ (k : ℕ) (hk : 1 ≤ k) (Z : Fin k → Finset K),
        (∀ i, (Z i).Nonempty ∧ Z i ⊆ B) →
        |∑ x : Fin k → K,
            ∏ i : Fin k,
              (∏ z ∈ Z i, (quadraticChar K (x i - z) : ℝ)) *
                (quadraticChar K
                  (x ⟨(i.val + 1) % k,
                    Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)⟩ -
                    x i) : ℝ)| ≤
          C * ((a + 1 : ℝ) ^ (k - 2)) * (Fintype.card K : ℝ) ^ (((k : ℝ) + 1) / 2))
    (K : Type) [Field K] [Fintype K] [DecidableEq K] (hq : Fintype.card K % 4 = 1)
    (I : Finset K) (hI : I.card = a) :
    let G := paleyGraph K hq
    let S : Finset K := Finset.univ.filter fun v => v ∉ I ∧ ∀ u ∈ I, ¬ G.Adj v u
    |(S.card : ℝ) - (Fintype.card K : ℝ) / (2 : ℝ) ^ a| ≤
      (a : ℝ) + Real.sqrt (C * (Fintype.card K : ℝ) ^ ((3 : ℝ) / 2) + (Fintype.card K : ℝ)) := by
  classical
  intro G S
  have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
  -- Outside I the product is the localization indicator times 2^a.
  have hmem_iff : ∀ v : K, v ∉ I →
      (v ∈ S ↔ ∀ u ∈ I, quadraticChar K (v - u) = -1) := by
    intro v hvI
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hvI, not_false_eq_true, G,
      paleyGraph]
    constructor
    · intro h u hu
      have hne : v ≠ u := fun he => hvI (he ▸ hu)
      have hnsq : ¬ IsSquare (v - u) := fun hsq => h u hu ⟨hne, hsq⟩
      exact (quadraticChar_neg_one_iff_not_isSquare).mpr hnsq
    · intro h u hu hadj
      have h1 := h u hu
      have h2 := (quadraticChar_one_iff_isSquare (sub_ne_zero.mpr hadj.1)).mpr hadj.2
      omega
  have hind : ∀ v : K, v ∉ I →
      (if v ∈ S then (1 : ℝ) else 0) =
        ((2 : ℝ) ^ a)⁻¹ * ∏ u ∈ I, (1 - (quadraticChar K (v - u) : ℝ)) := by
    intro v hvI
    by_cases hvS : v ∈ S
    · rw [ite_eq_left hvS]
      have hprod : ∏ u ∈ I, (1 - (quadraticChar K (v - u) : ℝ)) = (2 : ℝ) ^ a := by
        have h2 : ∀ u ∈ I, (1 - (quadraticChar K (v - u) : ℝ)) = 2 := fun u hu => by
          rw [(hmem_iff v hvI).mp hvS u hu]; norm_num
        rw [Finset.prod_congr rfl h2, Finset.prod_const, hI]
      rw [hprod, inv_mul_cancel₀ h2a_pos.ne']
    · rw [ite_eq_right hvS]
      have hex : ∃ u ∈ I, quadraticChar K (v - u) ≠ -1 := by
        by_contra hall; push Not at hall
        exact hvS ((hmem_iff v hvI).mpr hall)
      rcases hex with ⟨u, huI, hu_ne⟩
      have hvu : v - u ≠ 0 := sub_ne_zero.mpr (fun he => hvI (he ▸ huI))
      have hχ1 : quadraticChar K (v - u) = 1 := by
        rcases sq_eq_one_iff.mp (quadraticChar_sq_one hvu) with h | h
        · exact h
        · exact absurd h hu_ne
      have hzero : ∏ w ∈ I, (1 - (quadraticChar K (v - w) : ℝ)) = 0 :=
        Finset.prod_eq_zero huI (by rw [hχ1]; norm_num)
      rw [hzero, mul_zero]
  have hsum_Z := necklace_pair_bound hneck_a K hq I hI
  -- Expand the product over subsets of I.
  have hprod_exp : ∀ v : K,
      ∏ u ∈ I, (1 - (quadraticChar K (v - u) : ℝ)) =
        ∑ Z ∈ I.powerset, ((-1 : ℝ) ^ Z.card) * ∏ u ∈ Z, (quadraticChar K (v - u) : ℝ) :=
      fun v => by
    have h1 : ∏ u ∈ I, (1 - (quadraticChar K (v - u) : ℝ)) =
        ∏ u ∈ I, (1 + (-(quadraticChar K (v - u) : ℝ))) :=
      Finset.prod_congr rfl fun u _ => by ring
    rw [h1, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun Z _ => ?_
    rw [Finset.prod_neg]
  have hS_eq : (S.card : ℝ) = ∑ v ∈ Finset.univ \ I,
      ((2 : ℝ) ^ a)⁻¹ * ∏ u ∈ I, (1 - (quadraticChar K (v - u) : ℝ)) := by
    have hsub : S ⊆ Finset.univ \ I := fun v hv =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.1⟩
    calc (S.card : ℝ) = ∑ v ∈ Finset.univ \ I, if v ∈ S then (1 : ℝ) else 0 := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr hsub]; simp
      _ = _ := Finset.sum_congr rfl fun v hv => hind v (Finset.mem_sdiff.mp hv).2
  have hI_err : |∑ v ∈ I, ((2 : ℝ) ^ a)⁻¹ * ∏ u ∈ I, (1 - (quadraticChar K (v - u) : ℝ))| ≤
      (a : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ v ∈ I, |((2 : ℝ) ^ a)⁻¹ * ∏ u ∈ I, (1 - (quadraticChar K (v - u) : ℝ))|
        ≤ ∑ _v ∈ I, (1 : ℝ) := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [abs_mul, abs_inv, abs_of_pos h2a_pos, Finset.abs_prod]
          have hple : ∏ u ∈ I, |1 - (quadraticChar K (v - u) : ℝ)| ≤ (2 : ℝ) ^ a := by
            calc ∏ u ∈ I, |1 - (quadraticChar K (v - u) : ℝ)|
                ≤ ∏ _u ∈ I, (2 : ℝ) := by
                  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun u _ => ?_
                  have hle1 : |(quadraticChar K (v - u) : ℝ)| ≤ 1 := by
                    by_cases h : v - u = 0
                    · rw [h, quadraticChar_zero]; norm_num
                    · have hsq : (quadraticChar K (v - u) : ℝ) ^ 2 = 1 := by
                        exact_mod_cast quadraticChar_sq_one h
                      rw [abs_le]; constructor <;> nlinarith
                  have := abs_sub (1 : ℝ) (quadraticChar K (v - u) : ℝ)
                  rw [abs_one] at this; linarith
              _ = (2 : ℝ) ^ a := by rw [Finset.prod_const, hI]
          calc ((2 : ℝ) ^ a)⁻¹ * ∏ u ∈ I, |1 - (quadraticChar K (v - u) : ℝ)|
              ≤ ((2 : ℝ) ^ a)⁻¹ * (2 : ℝ) ^ a :=
                mul_le_mul_of_nonneg_left hple (inv_nonneg.mpr h2a_pos.le)
            _ = 1 := inv_mul_cancel₀ h2a_pos.ne'
      _ = (a : ℝ) := by simp [hI]
  have hall_eq : ∑ v : K, ((2 : ℝ) ^ a)⁻¹ * ∏ u ∈ I, (1 - (quadraticChar K (v - u) : ℝ)) =
      (Fintype.card K : ℝ) / (2 : ℝ) ^ a +
        ((2 : ℝ) ^ a)⁻¹ * ∑ Z ∈ I.powerset.erase ∅,
          ((-1 : ℝ) ^ Z.card) * ∑ v : K, ∏ u ∈ Z, (quadraticChar K (v - u) : ℝ) := by
    rw [← Finset.mul_sum]
    simp_rw [hprod_exp]
    rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset I)]
    simp only [Finset.card_empty, pow_zero, Finset.prod_empty, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, mul_add]
    congr 1
    · ring
    · congr 1
      refine Finset.sum_congr rfl fun Z _ => by rw [← Finset.mul_sum]
  have hpow_err : |((2 : ℝ) ^ a)⁻¹ * ∑ Z ∈ I.powerset.erase ∅,
        ((-1 : ℝ) ^ Z.card) * ∑ v : K, ∏ u ∈ Z, (quadraticChar K (v - u) : ℝ)| ≤
      Real.sqrt (C * (Fintype.card K : ℝ) ^ ((3 : ℝ) / 2) + (Fintype.card K : ℝ)) := by
    set R := Real.sqrt (C * (Fintype.card K : ℝ) ^ ((3 : ℝ) / 2) + (Fintype.card K : ℝ))
    rw [abs_mul, abs_inv, abs_of_pos h2a_pos]
    have hsum_le : |∑ Z ∈ I.powerset.erase ∅,
          ((-1 : ℝ) ^ Z.card) * ∑ v : K, ∏ u ∈ Z, (quadraticChar K (v - u) : ℝ)| ≤
        (2 : ℝ) ^ a * R := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ Z ∈ I.powerset.erase ∅,
              |((-1 : ℝ) ^ Z.card) * ∑ v : K, ∏ u ∈ Z, (quadraticChar K (v - u) : ℝ)|
          ≤ ∑ _Z ∈ I.powerset.erase ∅, R := by
            refine Finset.sum_le_sum fun Z hZ => ?_
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            exact hsum_Z Z (Finset.ne_empty_iff_nonempty.mp (Finset.ne_of_mem_erase hZ))
              (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hZ))
        _ = ((I.powerset.erase ∅).card : ℝ) * R := by simp
        _ ≤ (2 : ℝ) ^ a * R := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
            have hle : (I.powerset.erase ∅).card ≤ 2 ^ a := by
              calc (I.powerset.erase ∅).card ≤ I.powerset.card := Finset.card_erase_le
                _ = 2 ^ I.card := Finset.card_powerset I
                _ = 2 ^ a := by rw [hI]
            exact_mod_cast hle
    calc ((2 : ℝ) ^ a)⁻¹ * |∑ Z ∈ I.powerset.erase ∅, _|
        ≤ ((2 : ℝ) ^ a)⁻¹ * ((2 : ℝ) ^ a * R) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr h2a_pos.le)
      _ = R := by field_simp [h2a_pos.ne']
  have hsplit : ∑ v : K, ((2 : ℝ) ^ a)⁻¹ * ∏ u ∈ I, (1 - (quadraticChar K (v - u) : ℝ)) =
      (∑ v ∈ I, ((2 : ℝ) ^ a)⁻¹ * ∏ u ∈ I, (1 - (quadraticChar K (v - u) : ℝ))) +
      (∑ v ∈ Finset.univ \ I, ((2 : ℝ) ^ a)⁻¹ * ∏ u ∈ I, (1 - (quadraticChar K (v - u) : ℝ))) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  rw [hS_eq]
  have hdiff : (∑ v ∈ Finset.univ \ I,
        ((2 : ℝ) ^ a)⁻¹ * ∏ u ∈ I, (1 - (quadraticChar K (v - u) : ℝ))) -
      (Fintype.card K : ℝ) / (2 : ℝ) ^ a =
      ((2 : ℝ) ^ a)⁻¹ * ∑ Z ∈ I.powerset.erase ∅,
        ((-1 : ℝ) ^ Z.card) * ∑ v : K, ∏ u ∈ Z, (quadraticChar K (v - u) : ℝ) -
      ∑ v ∈ I, ((2 : ℝ) ^ a)⁻¹ * ∏ u ∈ I, (1 - (quadraticChar K (v - u) : ℝ)) := by
    linarith [hsplit, hall_eq]
  rw [hdiff]
  calc |((2 : ℝ) ^ a)⁻¹ * ∑ Z ∈ I.powerset.erase ∅, _ - ∑ v ∈ I, _|
      ≤ |((2 : ℝ) ^ a)⁻¹ * ∑ Z ∈ I.powerset.erase ∅, _| + |∑ v ∈ I, _| := abs_sub _ _
    _ ≤ _ := by linarith

/-- Euclidean `ℓ²` operator-norm bound for a matrix `M` satisfying `∀ x, ‖M x‖² ≤ B² ‖x‖²`,
applied to telescope `Tr(A^m) - Tr(B^m)` when `A - B` is a sum of rank-1 matrices. -/
private lemma trace_pow_sub_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hA : ∀ x : ι → ℝ, dotProduct (A *ᵥ x) (A *ᵥ x) ≤ R ^ 2 * dotProduct x x)
    (hB : ∀ x : ι → ℝ, dotProduct (Bᵀ *ᵥ x) (Bᵀ *ᵥ x) ≤ R ^ 2 * dotProduct x x)
    {k : ℕ} (u v : Fin k → ι → ℝ) (hdiff : A - B = ∑ r : Fin k, Matrix.vecMulVec (u r) (v r))
    {M : ℝ} (hM : 0 ≤ M)
    (huv : ∀ r : Fin k, dotProduct (u r) (u r) * dotProduct (v r) (v r) ≤ M ^ 2)
    (m : ℕ) :
    |(A ^ m).trace - (B ^ m).trace| ≤ (m : ℝ) * (k : ℝ) * M * R ^ (m - 1) := by
  -- Telescope `A^m - B^m = ∑_{j=0}^{m-1} A^j (A - B) B^{m-1-j}`!
  have htel : ∀ n : ℕ, A ^ n - B ^ n =
      ∑ j ∈ Finset.range n, A ^ j * (A - B) * B ^ (n - 1 - j) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hlast : n + 1 - 1 - n = 0 := by omega
      rw [hlast, pow_zero, Matrix.mul_one]
      have hprev : ∑ j ∈ Finset.range n, A ^ j * (A - B) * B ^ (n + 1 - 1 - j) =
          (∑ j ∈ Finset.range n, A ^ j * (A - B) * B ^ (n - 1 - j)) * B := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjn : j < n := Finset.mem_range.mp hj
        have hexp : n + 1 - 1 - j = (n - 1 - j) + 1 := by omega
        rw [hexp, pow_succ, ← Matrix.mul_assoc]
      rw [hprev, ← ih, pow_succ, pow_succ, Matrix.sub_mul, Matrix.mul_sub]
      abel
  have hpowA : ∀ (j : ℕ) (x : ι → ℝ),
      dotProduct (A ^ j *ᵥ x) (A ^ j *ᵥ x) ≤ (R ^ j) ^ 2 * dotProduct x x := by
    intro j; induction j with
    | zero => intro x; simp
    | succ j ih =>
      intro x
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      calc dotProduct (A *ᵥ (A ^ j *ᵥ x)) (A *ᵥ (A ^ j *ᵥ x))
          ≤ R ^ 2 * dotProduct (A ^ j *ᵥ x) (A ^ j *ᵥ x) := hA _
        _ ≤ R ^ 2 * ((R ^ j) ^ 2 * dotProduct x x) :=
            mul_le_mul_of_nonneg_left (ih x) (sq_nonneg R)
        _ = (R ^ (j + 1)) ^ 2 * dotProduct x x := by rw [pow_succ']; ring
  have hpowB : ∀ (j : ℕ) (x : ι → ℝ),
      dotProduct ((B ^ j)ᵀ *ᵥ x) ((B ^ j)ᵀ *ᵥ x) ≤ (R ^ j) ^ 2 * dotProduct x x := by
    intro j; induction j with
    | zero => intro x; simp
    | succ j ih =>
      intro x
      rw [pow_succ, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
      calc dotProduct (Bᵀ *ᵥ ((B ^ j)ᵀ *ᵥ x)) (Bᵀ *ᵥ ((B ^ j)ᵀ *ᵥ x))
          ≤ R ^ 2 * dotProduct ((B ^ j)ᵀ *ᵥ x) ((B ^ j)ᵀ *ᵥ x) := hB _
        _ ≤ R ^ 2 * ((R ^ j) ^ 2 * dotProduct x x) :=
            mul_le_mul_of_nonneg_left (ih x) (sq_nonneg R)
        _ = (R ^ (j + 1)) ^ 2 * dotProduct x x := by rw [pow_succ']; ring
  cases m with
  | zero => simp
  | succ m =>
    rw [← Matrix.trace_sub, htel (m + 1), Matrix.trace_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ Finset.range (m + 1), |(A ^ j * (A - B) * B ^ (m + 1 - 1 - j)).trace|
        ≤ ∑ _j ∈ Finset.range (m + 1), (k : ℝ) * M * R ^ m := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [hdiff, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ r : Fin k, |(A ^ j * Matrix.vecMulVec (u r) (v r) * B ^ (m + 1 - 1 - j)).trace|
              ≤ ∑ _r : Fin k, M * R ^ m := by
                refine Finset.sum_le_sum fun r _ => ?_
                have htr_r : (A ^ j * Matrix.vecMulVec (u r) (v r) * B ^ (m - j)).trace =
                    dotProduct ((B ^ (m - j))ᵀ *ᵥ v r) (A ^ j *ᵥ u r) := by
                  have hcyc : (A ^ j * Matrix.vecMulVec (u r) (v r) * B ^ (m - j)).trace =
                      (B ^ (m - j) * A ^ j * Matrix.vecMulVec (u r) (v r)).trace := by
                    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
                  rw [hcyc]
                  have hvec : ∀ (C : Matrix ι ι ℝ) (x y : ι → ℝ),
                      (C * Matrix.vecMulVec x y).trace = dotProduct y (C *ᵥ x) := fun C x y => by
                    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
                      dotProduct, Matrix.mulVec]
                    refine Finset.sum_congr rfl fun a _ => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun b _ => by ring
                  rw [hvec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
                    ← Matrix.mulVec_transpose]
                have hexp : m + 1 - 1 - j = m - j := by omega
                rw [hexp, htr_r]
                -- Cauchy-Schwarz!
                have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
                  ((B ^ (m - j))ᵀ *ᵥ v r) (A ^ j *ᵥ u r)
                have hcs2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
                  (-((B ^ (m - j))ᵀ *ᵥ v r)) (A ^ j *ᵥ u r)
                have habs : |dotProduct ((B ^ (m - j))ᵀ *ᵥ v r) (A ^ j *ᵥ u r)| ≤
                    Real.sqrt (dotProduct ((B ^ (m - j))ᵀ *ᵥ v r) ((B ^ (m - j))ᵀ *ᵥ v r)) *
                    Real.sqrt (dotProduct (A ^ j *ᵥ u r) (A ^ j *ᵥ u r)) := by
                  rw [abs_le]; constructor
                  · have hneg : ∑ a : ι, (-((B ^ (m - j))ᵀ *ᵥ v r)) a ^ 2 =
                        ∑ a : ι, ((B ^ (m - j))ᵀ *ᵥ v r) a ^ 2 :=
                      Finset.sum_congr rfl fun a _ => by simp
                    rw [hneg] at hcs2
                    have hsum2 : -dotProduct ((B ^ (m - j))ᵀ *ᵥ v r) (A ^ j *ᵥ u r) =
                        ∑ a : ι, (-((B ^ (m - j))ᵀ *ᵥ v r)) a * (A ^ j *ᵥ u r) a := by
                      simp [dotProduct, Finset.sum_neg_distrib]
                    rw [← hsum2] at hcs2
                    simpa only [dotProduct, sq] using neg_le.mp hcs2
                  · simpa [dotProduct, sq] using hcs
                refine habs.trans ?_
                have h1 := hpowB (m - j) (v r)
                have h2 := hpowA j (u r)
                have hsq1 : Real.sqrt (dotProduct ((B ^ (m - j))ᵀ *ᵥ v r) ((B ^ (m - j))ᵀ *ᵥ v r)) ≤
                    R ^ (m - j) * Real.sqrt (dotProduct (v r) (v r)) := by
                  calc _ ≤ Real.sqrt ((R ^ (m - j)) ^ 2 * dotProduct (v r) (v r)) :=
                        Real.sqrt_le_sqrt h1
                    _ = R ^ (m - j) * Real.sqrt (dotProduct (v r) (v r)) := by
                        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hR _)]
                have hsq2 : Real.sqrt (dotProduct (A ^ j *ᵥ u r) (A ^ j *ᵥ u r)) ≤
                    R ^ j * Real.sqrt (dotProduct (u r) (u r)) := by
                  calc _ ≤ Real.sqrt ((R ^ j) ^ 2 * dotProduct (u r) (u r)) :=
                        Real.sqrt_le_sqrt h2
                    _ = R ^ j * Real.sqrt (dotProduct (u r) (u r)) := by
                        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hR _)]
                have huv_sqrt : Real.sqrt (dotProduct (v r) (v r)) *
                      Real.sqrt (dotProduct (u r) (u r)) ≤ M := by
                  have hnn1 : 0 ≤ dotProduct (u r) (u r) :=
                    Finset.sum_nonneg fun a _ => mul_self_nonneg _
                  have hnn2 : 0 ≤ dotProduct (v r) (v r) :=
                    Finset.sum_nonneg fun a _ => mul_self_nonneg _
                  rw [mul_comm, ← Real.sqrt_mul hnn1]
                  calc Real.sqrt (dotProduct (u r) (u r) * dotProduct (v r) (v r))
                      ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt (huv r)
                    _ = M := Real.sqrt_sq hM
                calc _ ≤ (R ^ (m - j) * Real.sqrt (dotProduct (v r) (v r))) *
                      (R ^ j * Real.sqrt (dotProduct (u r) (u r))) :=
                      mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _)
                        (mul_nonneg (pow_nonneg hR _) (Real.sqrt_nonneg _))
                  _ = (Real.sqrt (dotProduct (v r) (v r)) *
                        Real.sqrt (dotProduct (u r) (u r))) * (R ^ (m - j) * R ^ j) := by ring
                  _ = (Real.sqrt (dotProduct (v r) (v r)) *
                        Real.sqrt (dotProduct (u r) (u r))) * R ^ m := by
                      rw [← pow_add, Nat.sub_add_cancel hjm]
                  _ ≤ M * R ^ m := mul_le_mul_of_nonneg_right huv_sqrt (pow_nonneg hR m)
            _ = (k : ℝ) * M * R ^ m := by simp [mul_assoc]
      _ = ((m + 1 : ℕ) : ℝ) * (k : ℝ) * M * R ^ m := by simp [mul_assoc]

private lemma trace_padded {K : Type} [Fintype K] [DecidableEq K]
    (A : Matrix (Option K) (Option K) ℝ) (h : ∀ u, A none u = 0) (m : ℕ) (hm : 1 ≤ m) :
    (A ^ m).trace = ∑ x : Fin m → K, ∏ i : Fin m,
      A (some (x ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩)) (some (x i)) := by
  let next := fun {k : ℕ} (u : K) (x : Fin k → K) (j : ℕ) =>
    if hj : j < k then x ⟨j, hj⟩ else u
  have hp : ∀ (k : ℕ) (u v : K), (A ^ (k + 1)) (some u) (some v) =
      ∑ x : Fin k → K, A (some (next u x 0)) (some v) *
        ∏ i : Fin k, A (some (next u x (i.val + 1))) (some (x i)) := by
    intro k
    induction k with
    | zero => intro u v; simp [next]
    | succ k ih =>
      intro u v
      rw [pow_succ, Matrix.mul_apply, Fintype.sum_option, h, mul_zero, zero_add]
      simp_rw [ih, Finset.sum_mul]
      rw [← Fintype.sum_prod_type']
      apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => K))
      rintro ⟨w, x⟩
      have hs (j : ℕ) : next u (Fin.cons w x) (j + 1) = next u x j := by
        simp only [next]
        split_ifs with hj hj' <;> first | omega | rfl
      rw [Fin.prod_univ_succ]
      simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, Fin.val_succ, Fin.val_zero,
        hs, show next u (Fin.cons w x) 0 = w by simp [next]]
      ring
  cases m with
  | zero => omega
  | succ k =>
    have hn : (A ^ (k + 1)) none none = 0 := by
      rw [pow_succ', Matrix.mul_apply]; simp [h]
    rw [Matrix.trace, Fintype.sum_option]
    simp only [Matrix.diag_apply, hn, zero_add, hp]
    rw [← Fintype.sum_prod_type']
    apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => K))
    rintro ⟨u, x⟩
    have hs (j : ℕ) (hj : j ≤ k) :
        (Fin.cons u x : Fin (k + 1) → K) ⟨(j + 1) % (k + 1), Nat.mod_lt _ hm⟩ = next u x j := by
      rcases hj.eq_or_lt with he|hl
      · subst j; simp [next]
      · simp only [next, dite_eq_left hl, Nat.mod_eq_of_lt (Nat.succ_lt_succ hl)]
        rfl
    rw [Fin.prod_univ_succ]
    simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, hs 0 (by omega)]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [hs _ (by simp)]; rfl

private lemma row_bound {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (R : ℝ)
    (hA : ∀ x : ι → ℝ, dotProduct (A *ᵥ x) (A *ᵥ x) ≤ R ^ 2 * dotProduct x x)
    (i : ι) : dotProduct (A i) (A i) ≤ R ^ 2 := by
  have h := (Finset.single_le_sum (f := fun j => (A *ᵥ A i) j * (A *ᵥ A i) j)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)).trans (hA (A i))
  change dotProduct (A i) (A i) * dotProduct (A i) (A i) ≤ _ at h
  nlinarith [sq_nonneg R]

private lemma trace_sparse_diff {K : Type} [Fintype K] [DecidableEq K]
    (I : Finset K) {a : ℕ} (hI : I.card = a) (M Maff : Matrix (Option K) (Option K) ℝ)
    {d : ℝ} (hd1_pos : 0 < d - 1)
    (hM_norm : ∀ x, dotProduct (M *ᵥ x) (M *ᵥ x) ≤ (d - 1) ^ 2 * dotProduct x x)
    (hMaffT_norm : ∀ x, dotProduct (Maffᵀ *ᵥ x) (Maffᵀ *ᵥ x) ≤ (d - 1) ^ 2 * dotProduct x x)
    (hn : ∀ x, Maff none x = 0)
    (hoff : ∀ y x, x ∉ I → (M - Maff) (some y) (some x) = 0) (m : ℕ) :
    |(M ^ m).trace - (Maff ^ m).trace| ≤
      (m : ℝ) * ((a + 2 : ℕ) : ℝ) * (2 * (d - 1)) * (d - 1) ^ (m - 1) := by
  let Rmat := M - Maff
  have hR_zero_off : ∀ y x, x ∉ I → Rmat (some y) (some x) = 0 := hoff
  let badCols : Finset (Option K) := insert none (I.image some)
  have hbad_card : badCols.card = a + 1 := by
    unfold badCols
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (Option.some_injective K), hI]
  let eCol : Fin (a + 1) ≃ badCols := (Fintype.equivOfCardEq (by simp [hbad_card])).symm
  -- Use the exceptional row off the exceptional columns, then the columns.
  let uVec : Fin (a + 2) → Option K → ℝ := fun r =>
    if hr : r.val = 0 then Pi.single none 1
    else fun y => Rmat y (eCol ⟨r.val - 1, by omega⟩).val
  let vVec : Fin (a + 2) → Option K → ℝ := fun r =>
    if hr : r.val = 0 then fun x => if x ∈ badCols then 0 else Rmat none x
    else Pi.single (eCol ⟨r.val - 1, by omega⟩).val 1
  have hR_decomp : Rmat = ∑ r : Fin (a + 2), Matrix.vecMulVec (uVec r) (vVec r) := by
    ext y x
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply]
    rw [Fin.sum_univ_succ]
    have h0 : uVec 0 y * vVec 0 x =
        if y = none ∧ x ∉ badCols then Rmat none x else 0 := by
      simp only [uVec, vVec, Fin.val_zero, ↓reduceDIte, Pi.single_apply]
      by_cases hy : y = none <;> by_cases hx : x ∈ badCols <;> simp [hy, hx]
    have hrest : ∑ r : Fin (a + 1), uVec r.succ y * vVec r.succ x =
        if x ∈ badCols then Rmat y x else 0 := by
      have hterm : ∀ r : Fin (a + 1), uVec r.succ y * vVec r.succ x =
          if x = (eCol r).val then Rmat y x else 0 := fun r => by
        simp only [uVec, vVec, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel,
          Pi.single_apply]
        by_cases hx : x = (eCol r).val
        · subst hx; simp
        · simp [hx]
      simp_rw [hterm]
      by_cases hx : x ∈ badCols
      · rw [ite_eq_left hx, Finset.sum_eq_single (eCol.symm ⟨x, hx⟩)]
        · simp
        · intro r _ hr
          have hne : x ≠ (eCol r).val := fun h => hr (by
            apply eCol.injective; rw [Equiv.apply_symm_apply]; exact Subtype.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right hx]
        refine Finset.sum_eq_zero fun r _ => ?_
        have hne : x ≠ (eCol r).val := fun h => hx (h ▸ (eCol r).property)
        simp [hne]
    rw [h0, hrest]
    by_cases hx : x ∈ badCols
    · simp [hx]
    · cases y with
      | none => simp [hx]
      | some y' =>
        simp only [hx, reduceCtorEq, false_and, ↓reduceIte, add_zero]
        cases x with
        | none => exact absurd (Finset.mem_insert_self _ _) hx
        | some x' =>
          have hx'I : x' ∉ I := fun h => hx (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h))
          exact hR_zero_off y' x' hx'I
  have huv_bound : ∀ r : Fin (a + 2),
      dotProduct (uVec r) (uVec r) * dotProduct (vVec r) (vVec r) ≤ (2 * (d - 1)) ^ 2 := by
    intro r
    by_cases hr : r.val = 0
    · simp only [uVec, vVec, hr, ↓reduceDIte]
      have hv : dotProduct (fun x => if x ∈ badCols then 0 else Rmat none x)
          (fun x => if x ∈ badCols then 0 else Rmat none x) ≤ (d - 1) ^ 2 := by
        refine le_trans ?_ (row_bound M _ hM_norm none)
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hx : x ∈ badCols <;> simp [hx, Rmat, hn, mul_self_nonneg]
      simp only [single_dotProduct, Pi.single_eq_same, one_mul]
      linarith [sq_nonneg (d - 1)]
    · simp only [uVec, vVec, hr, ↓reduceDIte]
      let i := (eCol ⟨r.val - 1, by omega⟩).val
      have h1 : dotProduct (Pi.single i (1 : ℝ)) (Pi.single i 1) = 1 := by simp
      rw [h1, mul_one]
      have h2 : dotProduct (Mᵀ i) (Mᵀ i) ≤ (d - 1) ^ 2 := by
        change dotProduct (M.col i) (M.col i) ≤ _
        simpa using hM_norm (Pi.single i 1)
      have h3 := row_bound Maffᵀ _ hMaffT_norm i
      calc _ ≤ 2 * dotProduct (Mᵀ i) (Mᵀ i) + 2 * dotProduct (Maffᵀ i) (Maffᵀ i) := by
            simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun y _ => ?_
            change (M y i - Maff y i) * (M y i - Maff y i) ≤
              2 * (M y i * M y i) + 2 * (Maff y i * Maff y i)
            nlinarith [sq_nonneg (M y i + Maff y i)]
        _ ≤ _ := by linarith
  exact trace_pow_sub_bound M Maff hd1_pos.le hM_norm hMaffT_norm uVec vVec hR_decomp
    (by positivity : 0 ≤ 2 * (d - 1)) huv_bound m

private lemma trace_affine_bound {a : ℕ} {C : ℝ}
    (hneck_a : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      Fintype.card K % 4 = 1 →
      ∀ (B : Finset K), B.card ≤ a →
      ∀ (k : ℕ) (hk : 1 ≤ k) (Z : Fin k → Finset K),
        (∀ i, (Z i).Nonempty ∧ Z i ⊆ B) →
        |∑ x : Fin k → K,
            ∏ i : Fin k,
              (∏ z ∈ Z i, (quadraticChar K (x i - z) : ℝ)) *
                (quadraticChar K
                  (x ⟨(i.val + 1) % k,
                    Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)⟩ -
                    x i) : ℝ)| ≤
          C * ((a + 1 : ℝ) ^ (k - 2)) * (Fintype.card K : ℝ) ^ (((k : ℝ) + 1) / 2))
    (K : Type) [Field K] [Fintype K] [DecidableEq K] (hq : Fintype.card K % 4 = 1)
    (I : Finset K) (hI : I.card = a) (m : ℕ) (hm : 1 ≤ m) :
    let d : ℝ := (2 : ℝ) ^ a
    let wAff : K → ℝ := fun x =>
      ∑ Z ∈ I.powerset.erase ∅, ((-1 : ℝ) ^ Z.card) * ∏ u ∈ Z, (quadraticChar K (x - u) : ℝ)
    let Maff : Matrix (Option K) (Option K) ℝ := fun u v =>
      match u, v with
      | some y, some x => (1 / Real.sqrt (Fintype.card K : ℝ)) *
          (quadraticChar K (y - x) : ℝ) * wAff x
      | _, _ => 0
    |(Maff ^ m).trace| ≤
      (d - 1) ^ m * C * ((a + 1 : ℝ) ^ (m - 2)) * Real.sqrt (Fintype.card K : ℝ) := by
  intro d wAff Maff
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  let P_nonempty : Finset (Finset K) := I.powerset.erase ∅
  have hcard_P : (P_nonempty.card : ℝ) = d - 1 := by
    rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset I), Finset.card_powerset, hI,
      Nat.cast_sub Nat.one_le_two_pow]; simp [d]
  -- Trace of `Maff^m` as sum over `x : Fin m → K`:
  have htr_paths : (Maff ^ m).trace =
      ((Fintype.card K : ℝ) ^ (-((m : ℝ) / 2))) *
        ∑ x : Fin m → K, ∏ i : Fin m,
          wAff (x i) *
            (quadraticChar K
              (x ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ - x i) : ℝ) := by
    rw [trace_padded Maff (by intro u; rfl) m hm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hc : (Fintype.card K : ℝ) ^ (-((m : ℝ) / 2)) =
        (1 / Real.sqrt (Fintype.card K : ℝ)) ^ m := by
      rw [Real.rpow_neg hq_pos.le, one_div, inv_pow, Real.sqrt_eq_rpow,
        ← Real.rpow_mul_natCast hq_pos.le]
      congr 2; ring
    rw [hc, show (1 / Real.sqrt (Fintype.card K : ℝ)) ^ m =
        ∏ _ : Fin m, (1 / Real.sqrt (Fintype.card K : ℝ)) by simp, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by simp only [Maff]; ring
  -- Expand `∏_{i : Fin m} wAff (x i)` over all words `Z : Fin m → P_nonempty`!
  rw [htr_paths]
  have hexp_words : ∑ x : Fin m → K, ∏ i : Fin m,
        wAff (x i) *
          (quadraticChar K (x ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ - x i) : ℝ) =
      ∑ Z : Fin m → P_nonempty,
        (∏ i : Fin m, (-1 : ℝ) ^ (Z i).val.card) *
          ∑ x : Fin m → K, ∏ i : Fin m,
            (∏ z ∈ (Z i).val, (quadraticChar K (x i - z) : ℝ)) *
              (quadraticChar K
                (x ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ - x i) : ℝ) := by
    have hterm : ∀ x : Fin m → K,
        ∏ i : Fin m, wAff (x i) *
          (quadraticChar K (x ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ - x i) : ℝ) =
        ∑ Z : Fin m → P_nonempty,
          (∏ i : Fin m, (-1 : ℝ) ^ (Z i).val.card) *
            ∏ i : Fin m,
              (∏ z ∈ (Z i).val, (quadraticChar K (x i - z) : ℝ)) *
                (quadraticChar K
                  (x ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ - x i) : ℝ) := fun x => by
      have h1 : ∀ i : Fin m,
          wAff (x i) *
            (quadraticChar K (x ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ - x i) : ℝ) =
          ∑ z : P_nonempty, ((-1 : ℝ) ^ z.val.card) *
            ((∏ u ∈ z.val, (quadraticChar K (x i - u) : ℝ)) *
              (quadraticChar K (x ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ - x i) : ℝ)) :=
        fun i => by
          simp only [wAff, Finset.sum_mul]
          rw [← Finset.sum_attach P_nonempty]
          exact Finset.sum_congr rfl fun z _ => by ring
      simp_rw [h1, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun Z _ => by rw [Finset.prod_mul_distrib]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Z _ => by rw [← Finset.mul_sum]
  rw [hexp_words, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hq_pos _)]
  have hsum_le : |∑ Z : Fin m → P_nonempty,
        (∏ i : Fin m, (-1 : ℝ) ^ (Z i).val.card) *
          ∑ x : Fin m → K, ∏ i : Fin m,
            (∏ z ∈ (Z i).val, (quadraticChar K (x i - z) : ℝ)) *
              (quadraticChar K
                (x ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ - x i) : ℝ)| ≤
      (d - 1) ^ m * (C * ((a + 1 : ℝ) ^ (m - 2)) *
        (Fintype.card K : ℝ) ^ (((m : ℝ) + 1) / 2)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ Z : Fin m → P_nonempty, _
        ≤ ∑ _Z : Fin m → P_nonempty,
            (C * ((a + 1 : ℝ) ^ (m - 2)) * (Fintype.card K : ℝ) ^ (((m : ℝ) + 1) / 2)) := by
          refine Finset.sum_le_sum fun Z _ => ?_
          rw [abs_mul, Finset.abs_prod]
          have hsign : ∏ i : Fin m, |(-1 : ℝ) ^ (Z i).val.card| = 1 := by
            refine Finset.prod_eq_one fun i _ => by simp
          rw [hsign, one_mul]
          exact hneck_a K hq I hI.le m hm (fun i => (Z i).val) fun i =>
            ⟨Finset.ne_empty_iff_nonempty.mp (Finset.ne_of_mem_erase (Z i).property),
              Finset.mem_powerset.mp (Finset.mem_of_mem_erase (Z i).property)⟩
      _ = ((Fintype.card (Fin m → P_nonempty) : ℕ) : ℝ) *
            (C * ((a + 1 : ℝ) ^ (m - 2)) * (Fintype.card K : ℝ) ^ (((m : ℝ) + 1) / 2)) := by
          simp
      _ = (d - 1) ^ m * (C * ((a + 1 : ℝ) ^ (m - 2)) *
            (Fintype.card K : ℝ) ^ (((m : ℝ) + 1) / 2)) := by
          simp [Fintype.card_coe, hcard_P]
  calc (Fintype.card K : ℝ) ^ (-((m : ℝ) / 2)) * |∑ Z : Fin m → P_nonempty, _|
      ≤ (Fintype.card K : ℝ) ^ (-((m : ℝ) / 2)) *
          ((d - 1) ^ m * (C * ((a + 1 : ℝ) ^ (m - 2)) *
            (Fintype.card K : ℝ) ^ (((m : ℝ) + 1) / 2))) :=
        mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg hq_pos.le _)
    _ = (d - 1) ^ m * C * ((a + 1 : ℝ) ^ (m - 2)) *
          ((Fintype.card K : ℝ) ^ (-((m : ℝ) / 2)) *
            (Fintype.card K : ℝ) ^ (((m : ℝ) + 1) / 2)) := by ring
    _ = (d - 1) ^ m * C * ((a + 1 : ℝ) ^ (m - 2)) * Real.sqrt (Fintype.card K : ℝ) := by
        rw [← Real.rpow_add hq_pos, Real.sqrt_eq_rpow]
        congr 2; ring

/-- Bound on `|Tr(M_d^m)|` (`d = 2^a`, `m ≥ 1`) from `thm:neck`:
`|Tr(M_d^m)| ≤ 2 m (a + 2) (d - 1)^m + (d - 1)^m * C * (a + 1)^(m - 2) * √q`. -/
lemma trace_transfer_bound {a : ℕ} (ha : 1 ≤ a) {C : ℝ} (_hC : 0 < C)
    (hneck_a : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      Fintype.card K % 4 = 1 →
      ∀ (B : Finset K), B.card ≤ a →
      ∀ (k : ℕ) (hk : 1 ≤ k) (Z : Fin k → Finset K),
        (∀ i, (Z i).Nonempty ∧ Z i ⊆ B) →
        |∑ x : Fin k → K,
            ∏ i : Fin k,
              (∏ z ∈ Z i, (quadraticChar K (x i - z) : ℝ)) *
                (quadraticChar K
                  (x ⟨(i.val + 1) % k,
                    Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)⟩ -
                    x i) : ℝ)| ≤
          C * ((a + 1 : ℝ) ^ (k - 2)) * (Fintype.card K : ℝ) ^ (((k : ℝ) + 1) / 2))
    (K : Type) [Field K] [Fintype K] [DecidableEq K] (hq : Fintype.card K % 4 = 1)
    (I : Finset K) (hI : I.card = a) (m : ℕ) (hm : 1 ≤ m) :
    let G := paleyGraph K hq
    let S : Finset (Option K) :=
      (Finset.univ.filter fun v : K => v ∉ I ∧ ∀ u ∈ I, ¬ G.Adj v u).image some
    let d : ℝ := (2 : ℝ) ^ a
    let P : Matrix (Option K) (Option K) ℝ := Matrix.diagonal fun u => if u ∈ S then 1 else 0
    let M : Matrix (Option K) (Option K) ℝ := projU K * (d • P - 1)
    |(M ^ m).trace| ≤
      (m : ℝ) * ((a + 2 : ℕ) : ℝ) * (2 * (d - 1)) * (d - 1) ^ (m - 1) +
        (d - 1) ^ m * C * ((a + 1 : ℝ) ^ (m - 2)) * Real.sqrt (Fintype.card K : ℝ) := by
  classical
  intro G S d P M
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  have hd2 : 2 ≤ d := le_self_pow₀ (by norm_num) (Nat.one_le_iff_ne_zero.mp ha)
  have hd1_pos : 0 < d - 1 := by linarith
  -- Define the affine padded transfer operator `Maff` on `Option K`!
  let wAff : K → ℝ := fun x =>
    ∑ Z ∈ I.powerset.erase ∅, ((-1 : ℝ) ^ Z.card) * ∏ u ∈ Z, (quadraticChar K (x - u) : ℝ)
  let Maff : Matrix (Option K) (Option K) ℝ := fun u v =>
    match u, v with
    | some y, some x => (1 / Real.sqrt (Fintype.card K : ℝ)) *
        (quadraticChar K (y - x) : ℝ) * wAff x
    | _, _ => 0
  have hwAff_eq : ∀ x : K, x ∉ I →
      wAff x = if (some x : Option K) ∈ S then d - 1 else -1 := by
    intro x hxI
    have hprod : ∏ u ∈ I, (1 - (quadraticChar K (x - u) : ℝ)) = 1 + wAff x := by
      have h1 : ∏ u ∈ I, (1 - (quadraticChar K (x - u) : ℝ)) =
          ∏ u ∈ I, (1 + (-(quadraticChar K (x - u) : ℝ))) :=
        Finset.prod_congr rfl fun u _ => by ring
      rw [h1, Finset.prod_one_add, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset I)]
      simp only [Finset.prod_empty, wAff]
      congr 1; exact Finset.sum_congr rfl fun Z _ => by rw [Finset.prod_neg]
    have hmem : (some x : Option K) ∈ S ↔ ∀ u ∈ I, quadraticChar K (x - u) = -1 := by
      simp only [S, Finset.mem_image, Option.some.injEq, exists_eq_right, Finset.mem_filter,
        Finset.mem_univ, true_and, hxI, not_false_eq_true, G, paleyGraph]
      constructor
      · intro h u hu
        have hne : x ≠ u := fun he => hxI (he ▸ hu)
        exact quadraticChar_neg_one_iff_not_isSquare.mpr fun hsq => h u hu ⟨hne, hsq⟩
      · intro h u hu hadj
        have h1 := h u hu
        have h2 := (quadraticChar_one_iff_isSquare (sub_ne_zero.mpr hadj.1)).mpr hadj.2
        omega
    by_cases hxS : (some x : Option K) ∈ S
    · rw [ite_eq_left hxS]
      have hval : ∏ u ∈ I, (1 - (quadraticChar K (x - u) : ℝ)) = d := by
        have h2 : ∀ u ∈ I, (1 - (quadraticChar K (x - u) : ℝ)) = 2 := fun u hu => by
          rw [hmem.mp hxS u hu]; norm_num
        rw [Finset.prod_congr rfl h2, Finset.prod_const, hI]
      linarith
    · rw [ite_eq_right hxS]
      have hex : ∃ u ∈ I, quadraticChar K (x - u) ≠ -1 := by
        by_contra hall; push Not at hall; exact hxS (hmem.mpr hall)
      rcases hex with ⟨u, huI, hu_ne⟩
      have hxu : x - u ≠ 0 := sub_ne_zero.mpr (fun he => hxI (he ▸ huI))
      have hχ1 : quadraticChar K (x - u) = 1 := by
        rcases sq_eq_one_iff.mp (quadraticChar_sq_one hxu) with h | h
        · exact h
        · exact absurd h hu_ne
      have hval : ∏ w ∈ I, (1 - (quadraticChar K (x - w) : ℝ)) = 0 :=
        Finset.prod_eq_zero huI (by rw [hχ1]; norm_num)
      linarith
  have hwAff_le : ∀ x : K, |wAff x| ≤ d - 1 := fun x => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ Z ∈ I.powerset.erase ∅,
            |((-1 : ℝ) ^ Z.card) * ∏ u ∈ Z, (quadraticChar K (x - u) : ℝ)|
        ≤ ∑ _Z ∈ I.powerset.erase ∅, (1 : ℝ) := by
          refine Finset.sum_le_sum fun Z _ => ?_
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Finset.abs_prod]
          refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun u _ => ?_
          by_cases h : x - u = 0
          · rw [h, quadraticChar_zero]; norm_num
          · have hsq : (quadraticChar K (x - u) : ℝ) ^ 2 = 1 := by
              exact_mod_cast quadraticChar_sq_one h
            rw [abs_le]; constructor <;> nlinarith
      _ = ((I.powerset.erase ∅).card : ℝ) := by simp
      _ = d - 1 := by
          rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset I), Finset.card_powerset, hI,
            Nat.cast_sub (Nat.one_le_two_pow)]
          simp [d]
  -- Operator norm bounds for `M` and `Maffᵀ`: both `≤ d - 1`!
  have hU_orth : ∀ x : Option K → ℝ,
      dotProduct (projU K *ᵥ x) (projU K *ᵥ x) = dotProduct x x := fun x => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (projU_isSymm hq).eq,
      Matrix.mulVec_mulVec, projU_mul_self hq, Matrix.one_mulVec]
  have hM_norm : ∀ x : Option K → ℝ,
      dotProduct (M *ᵥ x) (M *ᵥ x) ≤ (d - 1) ^ 2 * dotProduct x x := fun x => by
    rw [show M = projU K * (d • P - 1) from rfl, ← Matrix.mulVec_mulVec, hU_orth]
    simp only [dotProduct, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, P,
      Matrix.mulVec_diagonal, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases hu : u ∈ S
    · simp only [hu, ↓reduceIte]; nlinarith [mul_self_nonneg (x u)]
    · simp only [hu, ↓reduceIte]
      have h1 : (1 : ℝ) ≤ (d - 1) ^ 2 := by nlinarith
      nlinarith [mul_self_nonneg (x u)]
  have hMaffT_norm : ∀ x : Option K → ℝ,
      dotProduct (Maffᵀ *ᵥ x) (Maffᵀ *ᵥ x) ≤ (d - 1) ^ 2 * dotProduct x x := fun x => by
    let Pfin : Matrix (Option K) (Option K) ℝ :=
      Matrix.diagonal fun u => match u with | some _ => 1 | none => 0
    let Dw : Matrix (Option K) (Option K) ℝ :=
      Matrix.diagonal fun u => match u with | some y => wAff y | none => 0
    have hMaff_fac : Maff = Pfin * projU K * Dw := by
      ext u v; cases u <;> cases v <;>
        simp [Maff, Pfin, Dw, projU, projConfR_some_some hq, Matrix.mul_apply,
          Matrix.diagonal_apply]
    have hMaffT_fac : Maffᵀ = Dw * projU K * Pfin := by
      rw [hMaff_fac, Matrix.transpose_mul, Matrix.transpose_mul, (projU_isSymm hq).eq,
        Matrix.diagonal_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
    rw [hMaffT_fac, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have h1 : dotProduct (Dw *ᵥ (projU K *ᵥ (Pfin *ᵥ x))) (Dw *ᵥ (projU K *ᵥ (Pfin *ᵥ x))) ≤
        (d - 1) ^ 2 * dotProduct (projU K *ᵥ (Pfin *ᵥ x)) (projU K *ᵥ (Pfin *ᵥ x)) := by
      simp only [dotProduct, Dw, Matrix.mulVec_diagonal, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      cases u with
      | none =>
        simp only [zero_mul, mul_zero]
        exact mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
      | some y =>
        have hsq : wAff y ^ 2 ≤ (d - 1) ^ 2 := by
          rw [← sq_abs (wAff y)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hwAff_le y) 2
        nlinarith [mul_self_nonneg ((projU K *ᵥ (Pfin *ᵥ x)) (some y))]
    have h2 : dotProduct (Pfin *ᵥ x) (Pfin *ᵥ x) ≤ dotProduct x x := by
      simp only [dotProduct, Pfin, Matrix.mulVec_diagonal]
      refine Finset.sum_le_sum fun u _ => ?_
      cases u <;> simp [mul_self_nonneg]
    calc _ ≤ (d - 1) ^ 2 * dotProduct (projU K *ᵥ (Pfin *ᵥ x)) (projU K *ᵥ (Pfin *ᵥ x)) := h1
      _ = (d - 1) ^ 2 * dotProduct (Pfin *ᵥ x) (Pfin *ᵥ x) := by rw [hU_orth]
      _ ≤ (d - 1) ^ 2 * dotProduct x x := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  have hR_zero_off : ∀ y x, x ∉ I → (M - Maff) (some y) (some x) = 0 := by
    intro y x hxI
    unfold M
    rw [Matrix.sub_apply, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
    simp only [P, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_diagonal, smul_eq_mul,
      Maff, projU, projConfR_some_some hq, hwAff_eq x hxI]
    split_ifs <;> ring
  have htel_err := trace_sparse_diff I hI M Maff hd1_pos hM_norm hMaffT_norm
    (by intro u; rfl) hR_zero_off m
  have hMaff_tr := trace_affine_bound hneck_a K hq I hI m hm
  calc |(M ^ m).trace| = |(M ^ m).trace - (Maff ^ m).trace + (Maff ^ m).trace| := by ring_nf
    _ ≤ |(M ^ m).trace - (Maff ^ m).trace| + |(Maff ^ m).trace| := abs_add_le _ _
    _ ≤ _ := add_le_add htel_err hMaff_tr

private lemma fourth_root_gt {x p : ℝ} (hx : 0 ≤ x) (hp : x ^ 4 < p) :
    x < p ^ ((1 : ℝ) / 4) := by
  calc x = (x ^ 4) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
    _ < _ := Real.rpow_lt_rpow (by positivity) hp (by norm_num)

private lemma weak_threshold {d Bsz K1 cSum ε : ℝ} (hd : 0 < d) (hBsz_nn : 0 ≤ Bsz)
    (hK1_nn : 0 ≤ K1) (hcSum_nn : 0 ≤ cSum) (hε : 0 < ε) :
    ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p → 1 ≤ (p : ℝ) ∧ d ^ 2 ≤ (p : ℝ) ∧
      2 * d * Bsz < (p : ℝ) ^ ((1 : ℝ) / 4) ∧ K1 / Real.sqrt (p : ℝ) < ε / 4 ∧
      cSum * (2 * d ^ 2 * (Bsz + 1)) / (p : ℝ) ^ ((1 : ℝ) / 4) < ε / 4 := by
  let E := cSum * (2 * d ^ 2 * (Bsz + 1))
  let R0 := max (max 1 (d ^ 2)) (max ((2 * d * Bsz) ^ 4)
    (max ((4 * K1 / ε) ^ 2) ((4 * E / ε) ^ 4)))
  refine ⟨Nat.ceil R0 + 1, ?_⟩
  intro p hP0
  have hp_gt : R0 < (p : ℝ) := by
    have h1 : R0 ≤ (Nat.ceil R0 : ℝ) := Nat.le_ceil R0
    have h2 : (Nat.ceil R0 + 1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hP0
    linarith
  simp only [R0, max_lt_iff] at hp_gt
  obtain ⟨⟨hp1, hpd⟩, hpb, hpk, hpe⟩ := hp_gt
  have hp : 0 < (p : ℝ) := by linarith
  refine ⟨hp1.le, hpd.le, fourth_root_gt (by positivity) hpb, ?_, ?_⟩
  · have h := Real.sqrt_lt_sqrt (by positivity) hpk
    rw [Real.sqrt_sq (by positivity), div_lt_iff₀ hε] at h
    rw [div_lt_iff₀ (by positivity : 0 < Real.sqrt (p : ℝ))]
    linarith
  · have h := fourth_root_gt (by positivity) hpe
    rw [div_lt_iff₀ hε] at h
    change E / _ < _
    rw [div_lt_iff₀ (by positivity : 0 < (p : ℝ) ^ ((1 : ℝ) / 4))]
    linarith

private lemma localization_size {p a : ℕ} {C d N : ℝ} (hp_ge1 : 1 ≤ (p : ℝ))
    (hC : 0 < C) (hd_pos : 0 < d)
    (hsz : |N - (p : ℝ) / d| ≤
      (a : ℝ) + Real.sqrt (C * (p : ℝ) ^ ((3 : ℝ) / 2) + (p : ℝ)))
    (hp14_gt : 2 * d * ((a : ℝ) + Real.sqrt (C + 1)) < (p : ℝ) ^ ((1 : ℝ) / 4)) :
    |N - (p : ℝ) / d| ≤ ((a : ℝ) + Real.sqrt (C + 1)) * (p : ℝ) ^ ((3 : ℝ) / 4) ∧
      (p : ℝ) / (2 * d) < N := by
  have hp_pos : 0 < (p : ℝ) := by linarith
  let Bsz := (a : ℝ) + Real.sqrt (C + 1)
  have hsqrt_le : Real.sqrt (C * (p : ℝ) ^ ((3 : ℝ) / 2) + (p : ℝ)) ≤
      Real.sqrt (C + 1) * (p : ℝ) ^ ((3 : ℝ) / 4) := by
    have hp32 : (p : ℝ) ≤ (p : ℝ) ^ ((3 : ℝ) / 2) := by
      calc (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (p : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hp_ge1 (by norm_num)
    have h1 : C * (p : ℝ) ^ ((3 : ℝ) / 2) + (p : ℝ) ≤ (C + 1) * (p : ℝ) ^ ((3 : ℝ) / 2) := by
      nlinarith
    calc Real.sqrt (C * (p : ℝ) ^ ((3 : ℝ) / 2) + (p : ℝ))
        ≤ Real.sqrt ((C + 1) * (p : ℝ) ^ ((3 : ℝ) / 2)) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (C + 1) * Real.sqrt ((p : ℝ) ^ ((3 : ℝ) / 2)) :=
          Real.sqrt_mul (by positivity) _
      _ = Real.sqrt (C + 1) * (p : ℝ) ^ ((3 : ℝ) / 4) := by
          rw [Real.sqrt_eq_rpow ((p : ℝ) ^ ((3 : ℝ) / 2)), ← Real.rpow_mul hp_pos.le]
          norm_num
  have hp34_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ ((3 : ℝ) / 4) := Real.one_le_rpow hp_ge1 (by norm_num)
  have hsz_err : |N - (p : ℝ) / d| ≤ Bsz * (p : ℝ) ^ ((3 : ℝ) / 4) := by
    calc |N - (p : ℝ) / d|
        ≤ (a : ℝ) + Real.sqrt (C * (p : ℝ) ^ ((3 : ℝ) / 2) + (p : ℝ)) := hsz
      _ ≤ (a : ℝ) * (p : ℝ) ^ ((3 : ℝ) / 4) +
            Real.sqrt (C + 1) * (p : ℝ) ^ ((3 : ℝ) / 4) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) a]
      _ = Bsz * (p : ℝ) ^ ((3 : ℝ) / 4) := by unfold Bsz; ring
  refine ⟨hsz_err, ?_⟩
  have hp_fac : (p : ℝ) ^ ((3 : ℝ) / 4) * (p : ℝ) ^ ((1 : ℝ) / 4) = (p : ℝ) := by
    rw [← Real.rpow_add hp_pos]; norm_num
  have h1 : Bsz * (p : ℝ) ^ ((3 : ℝ) / 4) < (p : ℝ) / (2 * d) := by
    have hmul : (2 * d * Bsz) * (p : ℝ) ^ ((3 : ℝ) / 4) <
        (p : ℝ) ^ ((1 : ℝ) / 4) * (p : ℝ) ^ ((3 : ℝ) / 4) :=
      mul_lt_mul_of_pos_right hp14_gt (Real.rpow_pos_of_pos hp_pos _)
    rw [mul_comm ((p : ℝ) ^ ((1 : ℝ) / 4)), hp_fac] at hmul
    rw [lt_div_iff₀ (by positivity : 0 < 2 * d)]; linarith
  have hlo := (abs_le.mp hsz_err).1
  have hhalf : (p : ℝ) / d - (p : ℝ) / (2 * d) = (p : ℝ) / (2 * d) := by
    field_simp [hd_pos.ne']; ring
  linarith

private lemma moment_error {d N p Bsz t x A B : ℝ} (hd : 2 ≤ d)
    (hp_ge1 : 1 ≤ p) (hBsz : 0 ≤ Bsz) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hN_ge : p / (2 * d) < N) (hsz_err : |N - p / d| ≤ Bsz * p ^ ((3 : ℝ) / 4))
    {m : ℕ} (htr : t = 2 * Real.sqrt (d - 1) ^ m * x +
      if Even m then p + 1 - 2 * N else 0)
    (ht : |t| ≤ A + B * Real.sqrt p) :
    |N⁻¹ * x - (if Even m then -(d - 2) / (2 * (d - 1) ^ (m / 2)) else 0)| ≤
      (A + B) / (2 * Real.sqrt (d - 1) ^ m) * (2 * d / Real.sqrt p) +
        2 * d ^ 2 * (Bsz + 1) / p ^ ((1 : ℝ) / 4) := by
  have hp_pos : 0 < p := by linarith
  have hd_pos : 0 < d := by linarith
  have hd1_pos : 0 < d - 1 := by linarith
  have hN_pos : 0 < N := lt_trans (by positivity) hN_ge
  have hsqrtp_pos := Real.sqrt_pos.mpr hp_pos
  have hden_pos : 0 < 2 * Real.sqrt (d - 1) ^ m := by positivity
  have hinv : Real.sqrt p / N ≤ 2 * d / Real.sqrt p := by
    rw [div_le_div_iff₀ hN_pos hsqrtp_pos, Real.mul_self_sqrt hp_pos.le]
    linarith [(div_lt_iff₀ (by positivity : 0 < 2 * d)).mp hN_ge]
  have hterm1 : |t / (2 * Real.sqrt (d - 1) ^ m * N)| ≤
      (A + B) / (2 * Real.sqrt (d - 1) ^ m) * (2 * d / Real.sqrt p) := by
    have hs : 1 ≤ Real.sqrt p := by simpa using Real.sqrt_le_sqrt hp_ge1
    rw [abs_div, abs_of_pos (mul_pos hden_pos hN_pos)]
    calc _ ≤ ((A + B) * Real.sqrt p) / (2 * Real.sqrt (d - 1) ^ m * N) :=
            div_le_div_of_nonneg_right (ht.trans (by nlinarith)) (by positivity)
      _ = (A + B) / (2 * Real.sqrt (d - 1) ^ m) * (Real.sqrt p / N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hinv (by positivity)
  by_cases hev : Even m
  · simp only [hev, ↓reduceIte] at htr ⊢
    have hsqrt_pow : (Real.sqrt (d - 1)) ^ m = (d - 1) ^ (m / 2) := by
      rcases hev with ⟨j, hj⟩
      have hj2 : m = 2 * j := by omega
      have hdiv : m / 2 = j := by omega
      rw [hdiv, hj2, pow_mul, Real.sq_sqrt hd1_pos.le]
    have hterm2 : |(p + 1 - 2 * N) /
          (2 * (Real.sqrt (d - 1)) ^ m * N) -
        (d - 2) / (2 * (d - 1) ^ (m / 2))| ≤
        (2 * d ^ 2 * (Bsz + 1)) / p ^ ((1 : ℝ) / 4) := by
      rw [hsqrt_pow]
      have hd1_ge1 : (1 : ℝ) ≤ (d - 1) ^ (m / 2) := one_le_pow₀ (by linarith)
      have hden2 : 0 < 2 * (d - 1) ^ (m / 2) := by positivity
      have hrew2 : (p + 1 - 2 * N) /
            (2 * (d - 1) ^ (m / 2) * N) -
          (d - 2) / (2 * (d - 1) ^ (m / 2)) =
          (1 + d * (p / d - N)) /
            (2 * (d - 1) ^ (m / 2) * N) := by
        field_simp [hden2.ne', hN_pos.ne', hd_pos.ne']; ring
      rw [hrew2, abs_div, abs_of_pos (mul_pos hden2 hN_pos)]
      have hnum : |1 + d * (p / d - N)| ≤
          d * (Bsz + 1) * p ^ ((3 : ℝ) / 4) := by
        calc |1 + d * (p / d - N)|
            ≤ |1| + |d * (p / d - N)| := abs_add_le _ _
          _ = 1 + d * |N - p / d| := by
              rw [abs_one, abs_mul, abs_of_pos hd_pos, abs_sub_comm]
          _ ≤ d * p ^ ((3 : ℝ) / 4) + d * (Bsz * p ^ ((3 : ℝ) / 4)) := by
              nlinarith [Real.one_le_rpow hp_ge1 (by norm_num : (0 : ℝ) ≤ 3 / 4),
            mul_le_mul_of_nonneg_left hsz_err hd_pos.le]
          _ = d * (Bsz + 1) * p ^ ((3 : ℝ) / 4) := by ring
      have hden_ge : p / (2 * d) ≤ 2 * (d - 1) ^ (m / 2) * N := by
        nlinarith [hN_ge]
      calc |1 + d * (p / d - N)| /
            (2 * (d - 1) ^ (m / 2) * N)
          ≤ (d * (Bsz + 1) * p ^ ((3 : ℝ) / 4)) / (p / (2 * d)) := by
            refine div_le_div₀ (by positivity) hnum (by positivity) hden_ge
        _ = (2 * d ^ 2 * (Bsz + 1)) / p ^ ((1 : ℝ) / 4) := by
            have hp_fac : p = p ^ ((3 : ℝ) / 4) * p ^ ((1 : ℝ) / 4) := by
              rw [← Real.rpow_add hp_pos]; norm_num
            conv_lhs => rhs; lhs; rw [hp_fac]
            field_simp [hd_pos.ne', (Real.rpow_pos_of_pos hp_pos ((3 : ℝ) / 4)).ne',
              (Real.rpow_pos_of_pos hp_pos ((1 : ℝ) / 4)).ne']
    have he : N⁻¹ * x - -(d - 2) / (2 * (d - 1) ^ (m / 2)) =
        t / (2 * Real.sqrt (d - 1) ^ m * N) -
          ((p + 1 - 2 * N) / (2 * Real.sqrt (d - 1) ^ m * N) -
            (d - 2) / (2 * (d - 1) ^ (m / 2))) := by
      rw [htr]
      field_simp
      ring
    rw [he]
    exact (abs_sub _ _).trans (add_le_add hterm1 hterm2)
  · simp only [hev, ↓reduceIte, add_zero, sub_zero] at htr ⊢
    have he : N⁻¹ * x = t / (2 * Real.sqrt (d - 1) ^ m * N) := by
      rw [htr]; field_simp
    rw [he]
    exact hterm1.trans (le_add_of_nonneg_right (by positivity))

private lemma polynomial_moment_bound {a p D : ℕ} [Fact p.Prime]
    {d C Bsz : ℝ} (hd : 2 ≤ d) (hC : 0 < C) (hBsz : 0 ≤ Bsz)
    (hp_ge1 : 1 ≤ (p : ℝ)) (hq4 : Fintype.card (ZMod p) % 4 = 1)
    (Sfin : Finset (ZMod p)) (hN_ge : (p : ℝ) / (2 * d) < (Sfin.card : ℝ))
    (hsz_err : |(Sfin.card : ℝ) - (p : ℝ) / d| ≤ Bsz * (p : ℝ) ^ ((3 : ℝ) / 4))
    (Q : ℝ[X]) (c : Fin (D + 1) → ℝ) :
    let Sopt : Finset (Option (ZMod p)) := Sfin.image some
    let r := 2 * Real.sqrt (d - 1)
    let Aopt : Matrix Sopt Sopt ℝ := d • (projU (ZMod p)).submatrix Subtype.val Subtype.val
    have hAopt : Aopt.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
        Matrix.transpose_submatrix, (projU_isSymm hq4).eq]
    let cSum : ℝ := ∑ m : Fin (D + 1), |c m|
    let Mtr : ℝ := ∑ m : Fin (D + 1),
      |c m| * (((m.val : ℝ) * ((a + 2 : ℕ) : ℝ) * (2 * (d - 1)) * (d - 1) ^ (m.val - 1) +
        (d - 1) ^ m.val * C * ((a + 1 : ℝ) ^ (m.val - 2))) /
        (2 * (Real.sqrt (d - 1)) ^ m.val))
    (∀ x : ℝ, Q.eval x = ∑ m : Fin (D + 1),
      c m * (Polynomial.Chebyshev.T ℝ m.val).eval (x / r)) →
    (∀ m : ℕ, 1 ≤ m →
      |((projU (ZMod p) *
        (d • Matrix.diagonal (fun u => if u ∈ Sopt then (1 : ℝ) else 0) - 1)) ^ m).trace| ≤
          (m : ℝ) * ((a + 2 : ℕ) : ℝ) * (2 * (d - 1)) * (d - 1) ^ (m - 1) +
          (d - 1) ^ m * C * ((a + 1 : ℝ) ^ (m - 2)) * Real.sqrt (p : ℝ)) →
    |(Sfin.card : ℝ)⁻¹ * ∑ i : Fin (Fintype.card Sopt), Q.eval (hAopt.eigenvalues₀ i) -
      ∫ x in (-r)..r, Q.eval x * kestenMcKayDensity d hd x| ≤
      2 * d * Mtr / Real.sqrt (p : ℝ) +
        cSum * (2 * d ^ 2 * (Bsz + 1)) / (p : ℝ) ^ ((1 : ℝ) / 4) := by
  intro Sopt r Aopt hAopt cSum Mtr hc_exp htr
  have hd1_pos : 0 < d - 1 := by linarith
  have hd_pos : 0 < d := by linarith
  have hp_pos : 0 < (p : ℝ) := by linarith
  have hN_pos : 0 < (Sfin.card : ℝ) := lt_trans (by positivity) hN_ge
  have hkm_int : IntervalIntegrable (kestenMcKayDensity d hd) MeasureTheory.volume (-r) r := by
    by_contra hni
    have h0 := intervalIntegral.integral_undef hni
    have h1 := integral_kestenMcKay_eq_one hd
    rw [neg_mul] at h1
    exact one_ne_zero (h1.symm.trans h0)
  have hint_Q : ∫ x in (-r)..r, Q.eval x * kestenMcKayDensity d hd x =
      ∑ m : Fin (D + 1), c m *
        ∫ x in (-r)..r,
          (Polynomial.Chebyshev.T ℝ m.val).eval (x / r) * kestenMcKayDensity d hd x := by
    have hfun : (fun x => Q.eval x * kestenMcKayDensity d hd x) =
        fun x => ∑ m : Fin (D + 1),
          c m * ((Polynomial.Chebyshev.T ℝ m.val).eval (x / r) * kestenMcKayDensity d hd x) := by
      ext x; rw [hc_exp x, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [hfun, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun m _ => intervalIntegral.integral_const_mul _ _
    · intro m _
      have hcont : Continuous (fun x : ℝ => (Polynomial.Chebyshev.T ℝ m.val).eval (x / r)) :=
        (Polynomial.Chebyshev.T ℝ m.val).continuous.comp (continuous_id.div_const r)
      exact (hkm_int.continuousOn_mul hcont.continuousOn).const_mul (c m)
  have hU_tr : (projU (ZMod p)).trace = 0 := by
    simp [Matrix.trace, Matrix.diag, projU, projConfR_diag hq4]
  have hcardSopt : Sopt.card = Sfin.card :=
    Finset.card_image_of_injective _ (Option.some_injective _)
  have hcheb_diff : ∀ m : Fin (D + 1),
      |(Sfin.card : ℝ)⁻¹ *
          ∑ i : Fin (Fintype.card Sopt),
            (Polynomial.Chebyshev.T ℝ m.val).eval (hAopt.eigenvalues₀ i / r) -
        ∫ x in (-r)..r,
          (Polynomial.Chebyshev.T ℝ m.val).eval (x / r) * kestenMcKayDensity d hd x| ≤
        (((m.val : ℝ) * ((a + 2 : ℕ) : ℝ) * (2 * (d - 1)) * (d - 1) ^ (m.val - 1) +
          (d - 1) ^ m.val * C * ((a + 1 : ℝ) ^ (m.val - 2))) /
          (2 * (Real.sqrt (d - 1)) ^ m.val)) * (2 * d / Real.sqrt (p : ℝ)) +
        (2 * d ^ 2 * (Bsz + 1)) / (p : ℝ) ^ ((1 : ℝ) / 4) := by
    intro m
    have hi := integral_kestenMcKay_chebyshev_T hd m.val
    rw [neg_mul] at hi
    unfold r
    rw [hi]
    by_cases hm0 : m.val = 0
    · simp only [hm0, ↓reduceIte, Nat.cast_zero, Polynomial.Chebyshev.T_zero,
        Polynomial.eval_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Fintype.card_coe, hcardSopt, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hN_pos.ne',
        sub_self, abs_zero]
      positivity
    rw [ite_eq_right hm0]
    have ht := chebyshev_trace_general (projU_isSymm hq4) (projU_mul_self hq4) hU_tr
      Sopt hd m.val
    dsimp only at ht
    rw [hcardSopt, Fintype.card_option, ZMod.card, Nat.cast_add, Nat.cast_one] at ht
    exact moment_error hd hp_ge1 hBsz (by positivity) (by positivity) hN_ge hsz_err
      ht (htr m.val (Nat.pos_of_ne_zero hm0))
  rw [hint_Q]
  have hQ_sum : (Sfin.card : ℝ)⁻¹ *
        ∑ i : Fin (Fintype.card Sopt), Q.eval (hAopt.eigenvalues₀ i) =
      ∑ m : Fin (D + 1), c m * ((Sfin.card : ℝ)⁻¹ *
        ∑ i : Fin (Fintype.card Sopt),
          (Polynomial.Chebyshev.T ℝ m.val).eval (hAopt.eigenvalues₀ i / r)) := by
    simp_rw [hc_exp]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.mul_sum]; ring
  rw [hQ_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ m : Fin (D + 1),
      |c m * ((Sfin.card : ℝ)⁻¹ *
          ∑ i : Fin (Fintype.card Sopt),
            (Polynomial.Chebyshev.T ℝ m.val).eval (hAopt.eigenvalues₀ i / r)) -
        c m * ∫ x in (-r)..r,
          (Polynomial.Chebyshev.T ℝ m.val).eval (x / r) * kestenMcKayDensity d hd x| ≤
      |c m| * ((((m.val : ℝ) * ((a + 2 : ℕ) : ℝ) * (2 * (d - 1)) * (d - 1) ^ (m.val - 1) +
          (d - 1) ^ m.val * C * ((a + 1 : ℝ) ^ (m.val - 2))) /
          (2 * (Real.sqrt (d - 1)) ^ m.val)) * (2 * d / Real.sqrt (p : ℝ))) +
      |c m| * ((2 * d ^ 2 * (Bsz + 1)) / (p : ℝ) ^ ((1 : ℝ) / 4)) := fun m => by
    rw [← mul_sub, abs_mul]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hcheb_diff m) (abs_nonneg _)
  refine (Finset.sum_le_sum fun m _ => hterm m).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  have h1 : ∑ m : Fin (D + 1), |c m| *
        ((((m.val : ℝ) * ((a + 2 : ℕ) : ℝ) * (2 * (d - 1)) * (d - 1) ^ (m.val - 1) +
          (d - 1) ^ m.val * C * ((a + 1 : ℝ) ^ (m.val - 2))) /
          (2 * (Real.sqrt (d - 1)) ^ m.val)) * (2 * d / Real.sqrt (p : ℝ))) =
      2 * d * Mtr / Real.sqrt (p : ℝ) := by
    simp only [Mtr, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [h1]
  simp only [cSum]; exact le_of_eq (by ring)

private lemma integral_approx {d δ : ℝ} (hd : 2 ≤ d)
    (f : BoundedContinuousFunction ℝ ℝ) (Q : ℝ[X])
    (hQ : ∀ x ∈ Set.Icc (-(d + 1)) (d + 1), |Q.eval x - f x| < δ) :
    let r := 2 * Real.sqrt (d - 1)
    |(∫ x in (-r)..r, f x * kestenMcKayDensity d hd x) -
      ∫ x in (-r)..r, Q.eval x * kestenMcKayDensity d hd x| ≤ δ := by
  intro r
  have hd1_pos : 0 < d - 1 := by linarith
  have hr_pos : 0 < r := by positivity
  have hr_le_d : r ≤ d := by
    have h1 : 2 * Real.sqrt (d - 1) ≤ d := by
      have hsq : (2 * Real.sqrt (d - 1)) ^ 2 ≤ d ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hd1_pos.le]; nlinarith
      nlinarith [Real.sqrt_nonneg (d - 1)]
    exact h1
  have hkm_int : IntervalIntegrable (kestenMcKayDensity d hd) MeasureTheory.volume (-r) r := by
    by_contra hni
    have h0 := intervalIntegral.integral_undef hni
    have h1 := integral_kestenMcKay_eq_one hd
    rw [neg_mul] at h1
    exact one_ne_zero (h1.symm.trans h0)
  have hkm_nonneg : ∀ x, 0 ≤ kestenMcKayDensity d hd x := kestenMcKayDensity_nonneg hd
  have hf_int : IntervalIntegrable (fun x => f x * kestenMcKayDensity d hd x)
      MeasureTheory.volume (-r) r :=
    hkm_int.continuousOn_mul f.continuous.continuousOn
  have hQ_int : IntervalIntegrable (fun x => Q.eval x * kestenMcKayDensity d hd x)
      MeasureTheory.volume (-r) r :=
    hkm_int.continuousOn_mul Q.continuous.continuousOn
  rw [← intervalIntegral.integral_sub hf_int hQ_int]
  have hrew : (fun x => f x * kestenMcKayDensity d hd x - Q.eval x * kestenMcKayDensity d hd x) =
      fun x => (f x - Q.eval x) * kestenMcKayDensity d hd x := by ext x; ring
  rw [hrew]
  calc |∫ x in (-r)..r, (f x - Q.eval x) * kestenMcKayDensity d hd x|
      ≤ ∫ x in (-r)..r, |(f x - Q.eval x) * kestenMcKayDensity d hd x| :=
        intervalIntegral.abs_integral_le_integral_abs (by linarith)
    _ ≤ ∫ x in (-r)..r, δ * kestenMcKayDensity d hd x := by
        have hi := hf_int.sub hQ_int
        rw [hrew] at hi
        refine intervalIntegral.integral_mono_on (by linarith) hi.abs
          (hkm_int.const_mul δ) fun x hx => ?_
        rw [abs_mul, abs_of_nonneg (hkm_nonneg x), abs_sub_comm]
        have hx_in : x ∈ Set.Icc (-(d + 1)) (d + 1) :=
          ⟨by linarith [hx.1, hr_le_d], by linarith [hx.2, hr_le_d]⟩
        exact mul_le_mul_of_nonneg_right (hQ x hx_in).le (hkm_nonneg x)
    _ = δ * ∫ x in (-r)..r, kestenMcKayDensity d hd x := intervalIntegral.integral_const_mul _ _
    _ = δ := by simpa [r, neg_mul] using congrArg (δ * ·) (integral_kestenMcKay_eq_one hd)

private lemma abs_sub_chain {x y z w a b c : ℝ} (hxy : |x - y| ≤ a)
    (hyz : |y - z| ≤ b) (hwz : |w - z| ≤ c) : |x - w| ≤ a + b + c := by
  rw [abs_sub_comm w] at hwz
  exact (abs_sub_le x z w).trans (add_le_add
    ((abs_sub_le x y z).trans (add_le_add hxy hyz)) hwz)

/-- Theorem 1.2 (`thm:weak`) proved from Theorem 2.1 (`thm:neck`). -/
theorem weak_spectral_pseudorandomness_of_necklace (hneck : NecklaceEstimateHyp) :
    ∀ (a : ℕ) (ha : 1 ≤ a),
    ∀ (f : BoundedContinuousFunction ℝ ℝ) (ε : ℝ), 0 < ε →
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), P₀ ≤ p →
      let G := paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4)
      ∀ (I : Finset (ZMod p)), G.IsNIndepSet a I →
        let V := {v : ZMod p // v ∉ I ∧ ∀ u ∈ I, ¬ G.Adj v u}
        letI : DecidablePred (fun v : ZMod p => v ∉ I ∧ ∀ u ∈ I, ¬ G.Adj v u) :=
          Classical.decPred _
        letI : DecidableRel (indepLocalization G I).Adj := Classical.decRel _
        let M : Matrix V V ℝ :=
          ((2 : ℝ) ^ (a + 1) / Real.sqrt (p : ℝ)) • (indepLocalization G I).adjMatrix ℝ
        have hM : M.IsHermitian := by
          simp [M, Matrix.IsHermitian]
        have hd : (2 : ℝ) ≤ (2 : ℝ) ^ a :=
          le_self_pow₀ (by norm_num) (Nat.one_le_iff_ne_zero.mp ha)
        Nonempty V ∧
          |(Fintype.card V : ℝ)⁻¹ * ∑ i : Fin (Fintype.card V), f (hM.eigenvalues₀ i) -
            ∫ x in (-2 * Real.sqrt ((2 : ℝ) ^ a - 1))..(2 * Real.sqrt ((2 : ℝ) ^ a - 1)),
              f x * kestenMcKayDensity ((2 : ℝ) ^ a) hd x| < ε := by
  intro a ha f ε hε
  obtain ⟨C, hC, hneck_a⟩ := hneck a
  set d : ℝ := (2 : ℝ) ^ a
  have hd : 2 ≤ d := le_self_pow₀ (by norm_num) (Nat.one_le_iff_ne_zero.mp ha)
  have hd_pos : 0 < d := by linarith
  have hd1_pos : 0 < d - 1 := by linarith
  set r : ℝ := 2 * Real.sqrt (d - 1)
  have hr_pos : 0 < r := by positivity
  set δ : ℝ := ε / 4
  have hδ : 0 < δ := by positivity
  obtain ⟨Q, hQ⟩ := exists_polynomial_near_of_continuousOn (-(d + 1)) (d + 1) f
    f.continuous.continuousOn δ hδ
  obtain ⟨L, hL0, hQLip⟩ := polynomial_lipschitz_on_Icc Q (by linarith : 0 ≤ d + 1)
  obtain ⟨D, c, hc_exp⟩ := exists_chebyshev_expansion Q hr_pos
  have hint_fQ := integral_approx hd f Q hQ
  let cSum : ℝ := ∑ m : Fin (D + 1), |c m|
  let Mtr : ℝ := ∑ m : Fin (D + 1),
    |c m| * (((m.val : ℝ) * ((a + 2 : ℕ) : ℝ) * (2 * (d - 1)) * (d - 1) ^ (m.val - 1) +
      (d - 1) ^ m.val * C * ((a + 1 : ℝ) ^ (m.val - 2))) /
      (2 * (Real.sqrt (d - 1)) ^ m.val))
  have hcSum_nn : 0 ≤ cSum := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hMtr_nn : 0 ≤ Mtr := Finset.sum_nonneg fun m _ => by positivity
  let K1 : ℝ := (2 * ‖f‖ + δ + 2 * L * (d + 1)) * (2 * d) + d * L + 2 * d * Mtr
  have hK1_nn : 0 ≤ K1 := by positivity
  let Bsz : ℝ := (a : ℝ) + Real.sqrt (C + 1)
  have hBsz_nn : 0 ≤ Bsz := by positivity
  obtain ⟨P₀, hP⟩ := weak_threshold hd_pos hBsz_nn hK1_nn hcSum_nn hε
  refine ⟨P₀, ?_⟩
  intro p hp hp4 hP0 G I hI V M hM hd'
  obtain ⟨hp_ge1, hp_sq_ge_d, hp14_gt, hK1_lt, hCsum_lt⟩ := hP p hP0
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hsqrtp_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hq_card : Fintype.card (ZMod p) = p := ZMod.card p
  have hq4 : Fintype.card (ZMod p) % 4 = 1 := by simpa [hq_card] using hp4
  let Sfin : Finset (ZMod p) := Finset.univ.filter fun v => v ∉ I ∧ ∀ u ∈ I, ¬ G.Adj v u
  have hcardV : Fintype.card V = Sfin.card := by
    rw [Fintype.card_subtype]
  -- Size estimate for `Sfin` from `card_indepLoc_approx`:
  have hsz := card_indepLoc_approx hC hneck_a (ZMod p) hq4 I hI.card_eq
  rw [hq_card] at hsz
  obtain ⟨hsz_err, hN_ge⟩ := localization_size hp_ge1 hC hd_pos hsz hp14_gt
  have hSfin_pos : 0 < Sfin.card := by
    have hpos : (0 : ℝ) < (Sfin.card : ℝ) := lt_trans (by positivity) hN_ge
    exact_mod_cast hpos
  have hV_nonempty : Nonempty V := by
    rw [← Fintype.card_pos_iff, hcardV]; exact hSfin_pos
  refine ⟨hV_nonempty, ?_⟩
  have hVinst : @Subtype.fintype (ZMod p) (fun v => v ∉ I ∧ ∀ u ∈ I, ¬ G.Adj v u)
      (Classical.decPred _) _ = (inferInstance : Fintype V) := Subsingleton.elim _ _
  rw [neg_mul, hVinst]
  let Sopt : Finset (Option (ZMod p)) := Sfin.image some
  let A : Matrix V V ℝ := d • (projU (ZMod p)).submatrix (fun v : V => some v.val)
    (fun v : V => some v.val)
  have hA : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
      Matrix.transpose_submatrix, (projU_isSymm hq4).eq]
  set s : ℝ := d / Real.sqrt (p : ℝ)
  have hs_nn : 0 ≤ s := by positivity
  have hs_le1 : |s| ≤ 1 := by
    rw [abs_of_nonneg hs_nn, div_le_one hsqrtp_pos]
    calc d = Real.sqrt (d ^ 2) := (Real.sqrt_sq hd_pos.le).symm
      _ ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt hp_sq_ge_d
  have hM_eq : M = A - s • (1 : Matrix V V ℝ) + s • Matrix.vecMulVec (fun _ => 1) (fun _ => 1) := by
    ext x y
    unfold M
    rw [Matrix.smul_apply, SimpleGraph.adjMatrix_apply]
    simp only [A, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, Matrix.submatrix_apply, smul_eq_mul, projU,
      projConfR_some_some hq4, hq_card, mul_one, s, d]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hne : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
      have hadj : (indepLocalization G I).Adj x y ↔ IsSquare (x.val - y.val) :=
        ⟨fun h => h.2, fun h => ⟨hne, h⟩⟩
      simp only [hxy, ↓reduceIte, mul_zero, sub_zero, hadj]
      by_cases hsq : IsSquare (x.val - y.val)
      · rw [ite_eq_left hsq, (quadraticChar_one_iff_isSquare (sub_ne_zero.mpr hne)).mpr hsq]
        simp only [Int.cast_one, mul_one, pow_succ]
        ring
      · rw [ite_eq_right hsq, quadraticChar_neg_one_iff_not_isSquare.mpr hsq]
        simp only [Int.cast_neg, Int.cast_one]
        ring
  -- Connect eigenvalues of `A` on `V` with eigenvalues of `Aopt` on `Sopt` via `eV : V ≃ Sopt`!
  let Aopt : Matrix Sopt Sopt ℝ := d • (projU (ZMod p)).submatrix Subtype.val Subtype.val
  have hAopt : Aopt.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
      Matrix.transpose_submatrix, (projU_isSymm hq4).eq]
  let eV : V ≃ Sopt :=
    { toFun := fun v => ⟨some v.val, Finset.mem_image.mpr ⟨v.val,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.property⟩, rfl⟩⟩
      invFun := fun u => ⟨Option.get u.val (by
          rcases Finset.mem_image.mp u.property with ⟨x, _, hx⟩; simp [← hx]), by
        rcases Finset.mem_image.mp u.property with ⟨x, hx, hxu⟩
        have hget : Option.get u.val (by simp [← hxu]) = x := by simp [← hxu]
        rw [hget]; exact (Finset.mem_filter.mp hx).2⟩
      left_inv := fun v => Subtype.ext rfl
      right_inv := fun u => by
        rcases Finset.mem_image.mp u.property with ⟨x, _, hxu⟩
        exact Subtype.ext (by simp [← hxu]) }
  have hA_reindex : A = Aopt.submatrix eV eV := by
    ext x y; rfl
  have hcp : A.charpoly = Aopt.charpoly := by
    rw [hA_reindex]
    exact Matrix.charpoly_reindex eV.symm Aopt
  have hvals : (Finset.univ.val.map hA.eigenvalues₀) =
      Finset.univ.val.map hAopt.eigenvalues₀ := by
    simpa [hA.roots_charpoly_eq_eigenvalues₀, hAopt.roots_charpoly_eq_eigenvalues₀] using
      congrArg Polynomial.roots hcp
  have hA_spec : ∀ i : Fin (Fintype.card V), |hA.eigenvalues₀ i| ≤ d := by
    intro i
    have hi : hA.eigenvalues₀ i ∈ Finset.univ.val.map hAopt.eigenvalues₀ := by
      rw [← hvals]; exact Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hi
    rw [← hj]
    exact abs_eigenvalue_compression_le (projU_isSymm hq4) (projU_mul_self hq4) Sopt hd_pos.le j
  have hstep1 := empirical_rank_one_shift_bound hA hM hV_nonempty hs_nn hd_pos hs_le1 hδ
    (fun _ => 1) hM_eq hA_spec f Q hQ hL0 hQLip
  have hpoly_sum_eq : ∀ P : ℝ[X],
      ∑ i : Fin (Fintype.card V), P.eval (hA.eigenvalues₀ i) =
      ∑ i : Fin (Fintype.card Sopt), P.eval (hAopt.eigenvalues₀ i) := by
    intro P
    simpa [Finset.sum, Function.comp_def] using
      congrArg (fun s => (Multiset.map (fun x => P.eval x) s).sum) hvals
  have hN_eq : (Fintype.card V : ℝ) = (Sfin.card : ℝ) := by exact_mod_cast hcardV
  have hN_pos : (0 : ℝ) < (Sfin.card : ℝ) := by exact_mod_cast hSfin_pos
  have hstep2 : |(Fintype.card V : ℝ)⁻¹ * ∑ i : Fin (Fintype.card V), Q.eval (hA.eigenvalues₀ i) -
      ∫ x in (-r)..r, Q.eval x * kestenMcKayDensity d hd x| ≤
      2 * d * Mtr / Real.sqrt (p : ℝ) +
        cSum * (2 * d ^ 2 * (Bsz + 1)) / (p : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [hpoly_sum_eq Q, hN_eq]
    apply polynomial_moment_bound (a := a) hd hC hBsz_nn hp_ge1 hq4 Sfin hN_ge hsz_err Q c hc_exp
    intro m hm
    have ht := trace_transfer_bound ha hC hneck_a (ZMod p) hq4 I hI.card_eq m hm
    rw [hq_card] at ht
    exact ht
  have hN_inv : (Fintype.card V : ℝ)⁻¹ ≤ 2 * d / (p : ℝ) := by
    rw [hN_eq, ← one_div, div_le_div_iff₀ hN_pos hp_pos]
    have := (div_lt_iff₀ (by positivity : 0 < 2 * d)).mp hN_ge
    nlinarith
  have hN_inv_sqrt : (Fintype.card V : ℝ)⁻¹ ≤ 2 * d / Real.sqrt (p : ℝ) := by
    refine hN_inv.trans ?_
    have hsqrt_le_p : Real.sqrt (p : ℝ) ≤ (p : ℝ) := by
      calc Real.sqrt (p : ℝ) ≤ Real.sqrt ((p : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = (p : ℝ) := Real.sqrt_sq hp_pos.le
    exact div_le_div_of_nonneg_left (by positivity) hsqrtp_pos hsqrt_le_p
  have herr1 : (2 * ‖f‖ + δ + 2 * L * (d + 1)) / (Fintype.card V : ℝ) + L * |s| +
      2 * d * Mtr / Real.sqrt (p : ℝ) ≤ K1 / Real.sqrt (p : ℝ) := by
    have h1 : (2 * ‖f‖ + δ + 2 * L * (d + 1)) / (Fintype.card V : ℝ) ≤
        (2 * ‖f‖ + δ + 2 * L * (d + 1)) * (2 * d) / Real.sqrt (p : ℝ) := by
      rw [div_eq_mul_inv, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hN_inv_sqrt (by positivity)
    have h2 : L * |s| = d * L / Real.sqrt (p : ℝ) := by
      rw [abs_of_nonneg hs_nn]; simp only [s]; ring
    rw [h2]
    unfold K1
    conv_rhs => rw [add_div, add_div]
    exact add_le_add (add_le_add h1 le_rfl) le_rfl
  calc |(Fintype.card V : ℝ)⁻¹ * ∑ i : Fin (Fintype.card V), f (hM.eigenvalues₀ i) -
          ∫ x in (-r)..r, f x * kestenMcKayDensity d hd x|
      ≤ (δ + (2 * ‖f‖ + δ + 2 * L * (d + 1)) / (Fintype.card V : ℝ) + L * |s|) +
        (2 * d * Mtr / Real.sqrt (p : ℝ) +
          cSum * (2 * d ^ 2 * (Bsz + 1)) / (p : ℝ) ^ ((1 : ℝ) / 4)) + δ := by
        exact abs_sub_chain hstep1 hstep2 hint_fQ
    _ ≤ 2 * δ + K1 / Real.sqrt (p : ℝ) +
          cSum * (2 * d ^ 2 * (Bsz + 1)) / (p : ℝ) ^ ((1 : ℝ) / 4) := by linarith only [herr1]
    _ < ε := by unfold δ; linarith only [hK1_lt, hCsum_lt]

end NecklaceTraceBound

end Paley.Spectral

end
