/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Paley.Basic.ConferenceMatrix
public import Paley.Spectral.DoublyLogTransfer
public import Paley.Spectral.ProjectiveChart

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Transfer Operator Trace Identity and Outlier Bound (`prop:out`)

Implements Section 4 (`prop:out`, the manuscript ):
- `projU`, `localProj`, `localX`, `transferM`: normalized conference matrix `U = C / √q`,
 coordinate projection `P` onto `localSet K`, compression `X = P U P`, and `M = U (4 P - I)`.
- `abs_eigenvalue_localX_le_one`: every eigenvalue of `X` lies in `[-1, 1]`.
- `chebyshev_trace_M_pow`: exact trace identity
 `Tr(M^(2r)) = 2 * 3^r * ∑_j T_{2r}(2 λ_j / √3) + 2 N + 6`.
- `outlier_count_bound` (`prop:out`): assuming `NecklaceAtTwo`, for `√3/2 < h ≤ 1`,
 `#{j : |λ_j| ≥ h} ≤ C_h * q^(1 - arcosh(2h/√3) / (3 log 3))`.
-/

open scoped Matrix MatrixGroups
open Paley.Basic

public section

namespace Paley.Spectral

section LocalOperator

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Real-valued projective conference matrix `C` on `Option K` (coercion of
`projConferenceMatrix`). -/
@[expose] noncomputable def projConfR (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    Matrix (Option K) (Option K) ℝ :=
  fun u v =>
    let rep : Option K → Fin 2 → K
      | some x => ![x, 1]
      | none => ![1, 0]
    ((quadraticChar K (Matrix.det ![rep u, rep v]) : ℤ) : ℝ)

lemma projConfR_eq (hq : Fintype.card K % 4 = 1) (u v : Option K) :
    projConfR K u v = (projConferenceMatrix K hq u v : ℝ) := rfl

lemma projConfR_symm (hq : Fintype.card K % 4 = 1) (u v : Option K) :
    projConfR K u v = projConfR K v u := by
  simp only [projConfR_eq hq, projConferenceMatrix_symm hq u v]

lemma projConfR_isSymm (hq : Fintype.card K % 4 = 1) : (projConfR K).IsSymm := by
  ext u v; exact projConfR_symm hq v u

lemma projConfR_diag (hq : Fintype.card K % 4 = 1) (u : Option K) : projConfR K u u = 0 := by
  simp [projConfR_eq hq, projConferenceMatrix_diag hq u]

lemma projConfR_sq_eq_one_of_ne (hq : Fintype.card K % 4 = 1) {u v : Option K} (huv : u ≠ v) :
    projConfR K u v ^ 2 = 1 := by
  rw [projConfR_eq hq]
  exact_mod_cast projConferenceMatrix_sq_eq_one_of_ne hq huv

lemma projConfR_mul_self (hq : Fintype.card K % 4 = 1) :
    projConfR K * projConfR K = (Fintype.card K : ℝ) • (1 : Matrix (Option K) (Option K) ℝ) := by
  ext u v
  have h := congrFun (congrFun (projConferenceMatrix_mul_self hq) u) v
  have hR : ((projConferenceMatrix K hq * projConferenceMatrix K hq) u v : ℝ) =
      (((Fintype.card K : ℤ) • (1 : Matrix (Option K) (Option K) ℤ)) u v : ℝ) := by
    exact_mod_cast h
  simpa [Matrix.mul_apply, projConfR_eq hq, Matrix.one_apply] using hR

lemma projConfR_indicator_energy (hq : Fintype.card K % 4 = 1) (S : Finset (Option K)) :
    ∑ u : Option K, (∑ v ∈ S, projConfR K u v) ^ 2 =
      (Fintype.card K : ℝ) * (S.card : ℝ) := by
  have h := projConferenceMatrix_indicator_energy hq S
  have hR : ((∑ u : Option K, (∑ v ∈ S, projConferenceMatrix K hq u v) ^ 2 : ℤ) : ℝ) =
      ((Fintype.card K : ℤ) * (S.card : ℤ) : ℤ) := by
    exact_mod_cast h
  simpa [projConfR_eq hq] using hR

lemma projConfR_none_some (hq : Fintype.card K % 4 = 1) (x : K) :
    projConfR K none (some x) = 1 := by
  simp [projConfR_eq hq, projConferenceMatrix_none_some hq x]

lemma projConfR_some_none (hq : Fintype.card K % 4 = 1) (x : K) :
    projConfR K (some x) none = 1 := by
  simp [projConfR_eq hq, projConferenceMatrix_some_none hq x]

lemma projConfR_some_some (hq : Fintype.card K % 4 = 1) (x y : K) :
    projConfR K (some x) (some y) = (quadraticChar K (x - y) : ℝ) := by
  simp [projConfR_eq hq, projConferenceMatrix_some_some hq x y]

lemma projConfR_switching (hq : Fintype.card K % 4 = 1) (G : GL (Fin 2) K) (u v : Option K) :
    projConfR K (pgl2Act (Matrix.ProjGenLinGroup.mk G) u)
        (pgl2Act (Matrix.ProjGenLinGroup.mk G) v) =
      (quadraticChar K (G : Matrix (Fin 2) (Fin 2) K).det : ℝ) *
        (quadraticChar K (switchScale G u : K) : ℝ) *
        (quadraticChar K (switchScale G v : K) : ℝ) *
        projConfR K u v := by
  rw [projConfR_eq hq, projConfR_eq hq]
  exact_mod_cast projConferenceMatrix_switching hq G u v

/-- Normalized triangle switching: if `g ∈ PGL₂(K)` sends a triangle `(t₀, t₁, t₂)` with
`C_{t_i, t_j} = 1` to `(∞, 0, 1)`, then `C_{gu, gv} = C_{t₀, u} C_{t₀, v} C_{u, v}` for all
`u, v ≠ t₀`. -/
lemma projConfR_chart_switching (hq : Fintype.card K % 4 = 1) {g : PGL(Fin 2, K)}
    {t₀ t₁ t₂ : Option K}
    (hg₀ : pgl2Act g t₀ = none) (hg₁ : pgl2Act g t₁ = some 0) (hg₂ : pgl2Act g t₂ = some 1)
    (h01 : projConfR K t₀ t₁ = 1) (h02 : projConfR K t₀ t₂ = 1) (h12 : projConfR K t₁ t₂ = 1)
    {u v : Option K} (hu₀ : u ≠ t₀) (hv₀ : v ≠ t₀) :
    projConfR K (pgl2Act g u) (pgl2Act g v) =
      projConfR K t₀ u * projConfR K t₀ v * projConfR K u v := by
  obtain ⟨G, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
  have hdet1 : (quadraticChar K (G : Matrix (Fin 2) (Fin 2) K).det : ℝ) = 1 := by
    have htri : projConfR K (pgl2Act (Matrix.ProjGenLinGroup.mk G) t₀)
          (pgl2Act (Matrix.ProjGenLinGroup.mk G) t₁) *
        projConfR K (pgl2Act (Matrix.ProjGenLinGroup.mk G) t₁)
          (pgl2Act (Matrix.ProjGenLinGroup.mk G) t₂) *
        projConfR K (pgl2Act (Matrix.ProjGenLinGroup.mk G) t₂)
          (pgl2Act (Matrix.ProjGenLinGroup.mk G) t₀) =
        (quadraticChar K (G : Matrix (Fin 2) (Fin 2) K).det : ℝ) *
          (projConfR K t₀ t₁ * projConfR K t₁ t₂ * projConfR K t₂ t₀) := by
      simp only [projConfR_eq hq]
      exact_mod_cast projConferenceMatrix_triangle_switching hq G t₀ t₁ t₂
    rw [hg₀, hg₁, hg₂, projConfR_none_some hq 0, projConfR_some_some hq 0 1,
      projConfR_some_none hq 1, h01, h12, projConfR_symm hq t₂ t₀, h02, zero_sub,
      quadraticChar_neg_one_of_card_mod_four hq] at htri
    norm_num at htri
    exact htri.symm
  have hgu : pgl2Act (Matrix.ProjGenLinGroup.mk G) u ≠ none := fun h =>
    hu₀ ((pgl2Act_bijective _).1 (h.trans hg₀.symm))
  have hgv : pgl2Act (Matrix.ProjGenLinGroup.mk G) v ≠ none := fun h =>
    hv₀ ((pgl2Act_bijective _).1 (h.trans hg₀.symm))
  have hCu : projConfR K none (pgl2Act (Matrix.ProjGenLinGroup.mk G) u) = 1 := by
    cases h : pgl2Act (Matrix.ProjGenLinGroup.mk G) u with
    | none => exact absurd h hgu
    | some x => exact projConfR_none_some hq x
  have hCv : projConfR K none (pgl2Act (Matrix.ProjGenLinGroup.mk G) v) = 1 := by
    cases h : pgl2Act (Matrix.ProjGenLinGroup.mk G) v with
    | none => exact absurd h hgv
    | some x => exact projConfR_none_some hq x
  have hsu := projConfR_switching hq G t₀ u
  have hsv := projConfR_switching hq G t₀ v
  have huv := projConfR_switching hq G u v
  rw [hg₀, hCu, hdet1, one_mul] at hsu
  rw [hg₀, hCv, hdet1, one_mul] at hsv
  rw [hdet1, one_mul] at huv
  have hst0 : (quadraticChar K (switchScale G t₀ : K) : ℝ) ^ 2 = 1 := by
    exact_mod_cast quadraticChar_sq_one (switchScale G t₀).ne_zero
  have hprod : (quadraticChar K (switchScale G u : K) : ℝ) *
        (quadraticChar K (switchScale G v : K) : ℝ) =
      projConfR K t₀ u * projConfR K t₀ v := by
    have h1 := congrArg₂ (· * ·) hsu hsv
    have h2 : (quadraticChar K (switchScale G t₀ : K) : ℝ) *
          (quadraticChar K (switchScale G u : K) : ℝ) * projConfR K t₀ u *
        ((quadraticChar K (switchScale G t₀ : K) : ℝ) *
          (quadraticChar K (switchScale G v : K) : ℝ) * projConfR K t₀ v) =
        ((quadraticChar K (switchScale G t₀ : K) : ℝ) ^ 2) *
          ((quadraticChar K (switchScale G u : K) : ℝ) *
            (quadraticChar K (switchScale G v : K) : ℝ)) *
          (projConfR K t₀ u * projConfR K t₀ v) := by ring
    rw [h2, hst0, one_mul, one_mul] at h1
    have hsq : projConfR K t₀ u ^ 2 = 1 := projConfR_sq_eq_one_of_ne hq hu₀.symm
    have hsqv : projConfR K t₀ v ^ 2 = 1 := projConfR_sq_eq_one_of_ne hq hv₀.symm
    have h3 := congrArg (· * (projConfR K t₀ u * projConfR K t₀ v)) h1.symm
    have h4 : (quadraticChar K (switchScale G u : K) : ℝ) *
          (quadraticChar K (switchScale G v : K) : ℝ) *
          (projConfR K t₀ u * projConfR K t₀ v) *
          (projConfR K t₀ u * projConfR K t₀ v) =
        (quadraticChar K (switchScale G u : K) : ℝ) *
          (quadraticChar K (switchScale G v : K) : ℝ) *
          (projConfR K t₀ u ^ 2 * projConfR K t₀ v ^ 2) := by ring
    rw [h4, hsq, hsqv, one_mul, mul_one, one_mul] at h3
    exact h3
  rw [huv, hprod]

/-- Any vertex `u` with `C_{t_i, u} = 1` (`i = 0, 1, 2`) maps into `localSet K` under the chart
sending a triangle `(t₀, t₁, t₂)` (`C_{t_i, t_j} = 1`) to `(∞, 0, 1)`. -/
lemma projConfR_maps_to_localSet (hq : Fintype.card K % 4 = 1) {g : PGL(Fin 2, K)}
    {t₀ t₁ t₂ : Option K}
    (hg₀ : pgl2Act g t₀ = none) (hg₁ : pgl2Act g t₁ = some 0) (hg₂ : pgl2Act g t₂ = some 1)
    (h01 : projConfR K t₀ t₁ = 1) (h02 : projConfR K t₀ t₂ = 1) (h12 : projConfR K t₁ t₂ = 1)
    {u : Option K} (hu0 : projConfR K t₀ u = 1) (hu1 : projConfR K t₁ u = 1)
    (hu2 : projConfR K t₂ u = 1) :
    ∃ x ∈ localSet K, pgl2Act g u = some x := by
  have hne0 : u ≠ t₀ := by
    intro h; subst h; rw [projConfR_diag hq] at hu0; norm_num at hu0
  have hne1 : t₁ ≠ t₀ := by
    intro h; subst h; rw [projConfR_diag hq] at h01; norm_num at h01
  have hne2 : t₂ ≠ t₀ := by
    intro h; subst h; rw [projConfR_diag hq] at h02; norm_num at h02
  have hgu_ne : pgl2Act g u ≠ none := fun h =>
    hne0 ((pgl2Act_bijective g).1 (h.trans hg₀.symm))
  cases hgu : pgl2Act g u with
  | none => exact absurd hgu hgu_ne
  | some x =>
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_, ?_⟩, rfl⟩
    · have h := projConfR_chart_switching hq hg₀ hg₁ hg₂ h01 h02 h12 hne1 hne0
      rw [hg₁, hgu, h01, hu0, hu1, projConfR_some_some hq 0 x, quadraticChar_sub_comm hq 0 x,
        sub_zero] at h
      have h1 : (quadraticChar K x : ℝ) = 1 := by linarith
      exact_mod_cast h1
    · have h := projConfR_chart_switching hq hg₀ hg₁ hg₂ h01 h02 h12 hne2 hne0
      rw [hg₂, hgu, h02, hu0, hu2, projConfR_some_some hq 1 x, quadraticChar_sub_comm hq 1 x] at h
      have h1 : (quadraticChar K (x - 1) : ℝ) = 1 := by linarith
      exact_mod_cast h1

/-- The normalized projective conference operator `U = C / √q` on `Option K`. -/
@[expose] noncomputable def projU (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    Matrix (Option K) (Option K) ℝ :=
  (1 / Real.sqrt (Fintype.card K : ℝ)) • projConfR K

/-- The coordinate projection `P` onto `localSet K ⊆ Option K`. -/
@[expose] noncomputable def localProj (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    Matrix (Option K) (Option K) ℝ :=
  Matrix.diagonal fun u =>
    match u with
    | none => 0
    | some x => if x ∈ localSet K then 1 else 0

/-- The compressed operator `X = P U P` on `D = localSet K`. -/
@[expose] noncomputable def localX (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    Matrix (localSet K) (localSet K) ℝ :=
  Matrix.of fun x y => projU K (some x.val) (some y.val)

/-- The transfer operator `M = U (4 P - I)` on `Option K`. -/
@[expose] noncomputable def transferM (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    Matrix (Option K) (Option K) ℝ :=
  projU K * ((4 : ℝ) • localProj K - 1)

lemma projU_isSymm (hq : Fintype.card K % 4 = 1) : (projU K).IsSymm := by
  rw [projU, Matrix.IsSymm, Matrix.transpose_smul, projConfR_isSymm hq]

lemma projU_mul_self (hq : Fintype.card K % 4 = 1) : projU K * projU K = 1 := by
  have hqpos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  rw [projU, Matrix.smul_mul, Matrix.mul_smul, smul_smul, projConfR_mul_self hq,
    smul_smul]
  have hsq : (1 / Real.sqrt (Fintype.card K : ℝ)) * (1 / Real.sqrt (Fintype.card K : ℝ)) *
      (Fintype.card K : ℝ) = 1 := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt hqpos.le, one_div_mul_cancel hqpos.ne']
  rw [hsq, one_smul]

lemma localProj_isSymm : (localProj K).IsSymm := by
  rw [localProj, Matrix.IsSymm, Matrix.diagonal_transpose]

lemma localProj_mul_self : localProj K * localProj K = localProj K := by
  rw [localProj, Matrix.diagonal_mul_diagonal]
  congr 1; funext u; cases u with
  | none => simp
  | some x => by_cases hx : x ∈ localSet K <;> simp [hx]

lemma localX_isSymm (hq : Fintype.card K % 4 = 1) : (localX K).IsSymm := by
  ext x y
  simp only [Matrix.transpose_apply, localX, Matrix.of_apply, projU, Matrix.smul_apply,
    projConfR_symm hq]

lemma localX_isHermitian (hq : Fintype.card K % 4 = 1) : (localX K).IsHermitian := by
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (localX_isSymm hq).eq

/-- Zero-extension of a vector on `localSet K` to `Option K`. -/
@[expose] def liftVec (v : localSet K → ℝ) : Option K → ℝ := fun u =>
  match u with
  | none => 0
  | some x => if h : x ∈ localSet K then v ⟨x, h⟩ else 0

lemma localProj_mulVec_liftVec (v : localSet K → ℝ) :
    localProj K *ᵥ liftVec v = liftVec v := by
  ext u; cases u with
  | none => simp [localProj, liftVec, Matrix.mulVec_diagonal]
  | some x =>
    simp only [localProj, liftVec, Matrix.mulVec_diagonal]
    by_cases hx : x ∈ localSet K <;> simp [hx]

lemma dotProduct_liftVec (v w : localSet K → ℝ) :
    dotProduct (liftVec v) (liftVec w) = dotProduct v w := by
  simp only [dotProduct, Fintype.sum_option, liftVec, mul_zero, zero_add]
  have h1 : ∑ x : K, (if h : x ∈ localSet K then v ⟨x, h⟩ else 0) *
      (if h : x ∈ localSet K then w ⟨x, h⟩ else 0) =
      ∑ x ∈ localSet K, (if h : x ∈ localSet K then v ⟨x, h⟩ else 0) *
        (if h : x ∈ localSet K then w ⟨x, h⟩ else 0) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
    simp [hx]
  rw [h1, ← Finset.sum_coe_sort (localSet K)]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [x.property]

lemma localProj_mulVec_projU_liftVec (v : localSet K → ℝ) :
    localProj K *ᵥ (projU K *ᵥ liftVec v) = liftVec (localX K *ᵥ v) := by
  ext u; cases u with
  | none => simp [localProj, liftVec, Matrix.mulVec_diagonal]
  | some x =>
    simp only [localProj, liftVec, Matrix.mulVec_diagonal]
    by_cases hx : x ∈ localSet K
    · simp only [hx, ↓reduceIte, ↓reduceDIte, one_mul, Matrix.mulVec, dotProduct,
        Fintype.sum_option, liftVec, mul_zero, zero_add]
      have h1 : ∑ y : K, projU K (some x) (some y) *
          (if h : y ∈ localSet K then v ⟨y, h⟩ else 0) =
          ∑ y ∈ localSet K, projU K (some x) (some y) *
            (if h : y ∈ localSet K then v ⟨y, h⟩ else 0) := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_).symm
        simp [hy]
      rw [h1, ← Finset.sum_coe_sort (localSet K)]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [localX, y.property]
    · simp [hx]

lemma dotProduct_projU_mulVec (hq : Fintype.card K % 4 = 1) (v w : Option K → ℝ) :
    dotProduct (projU K *ᵥ v) (projU K *ᵥ w) = dotProduct v w := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (projU_isSymm hq).eq,
    Matrix.mulVec_mulVec, projU_mul_self hq, Matrix.one_mulVec]

lemma abs_eigenvalue_localX_le_one (hq : Fintype.card K % 4 = 1) (j : localSet K) :
    |(localX_isHermitian hq).eigenvalues j| ≤ 1 := by
  let hX := localX_isHermitian hq
  let v : localSet K → ℝ := ⇑(hX.eigenvectorBasis j)
  let e : Option K → ℝ := liftVec v
  let lam : ℝ := hX.eigenvalues j
  have hnorm_v : dotProduct v v = 1 := by
    have h := hX.eigenvectorBasis.orthonormal.1 j
    rw [EuclideanSpace.norm_eq] at h
    have hsq := congrArg (fun r : ℝ => r ^ 2) h
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), one_pow] at hsq
    simpa [dotProduct, sq, Real.norm_eq_abs, sq_abs] using hsq
  have hnorm_e : dotProduct e e = 1 := by rw [dotProduct_liftVec, hnorm_v]
  have hUe_norm : dotProduct (projU K *ᵥ e) (projU K *ᵥ e) = 1 := by
    rw [dotProduct_projU_mulVec hq, hnorm_e]
  have hPe : localProj K *ᵥ e = e := localProj_mulVec_liftVec v
  have hPUe : localProj K *ᵥ (projU K *ᵥ e) = lam • e := by
    rw [localProj_mulVec_projU_liftVec, hX.mulVec_eigenvectorBasis j]
    ext u; cases u with
    | none => simp [e, liftVec]
    | some x => by_cases hx : x ∈ localSet K <;> simp [e, v, liftVec, hx, lam]
  have heUe : dotProduct e (projU K *ᵥ e) = lam := by
    calc dotProduct e (projU K *ᵥ e)
        = dotProduct (localProj K *ᵥ e) (projU K *ᵥ e) := by rw [hPe]
      _ = dotProduct e (localProj K *ᵥ (projU K *ᵥ e)) := by
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
              localProj_isSymm.eq, dotProduct_comm]
      _ = dotProduct e (lam • e) := by rw [hPUe]
      _ = lam * dotProduct e e := by rw [dotProduct_smul, smul_eq_mul]
      _ = lam := by rw [hnorm_e, mul_one]
  have hdiff_nonneg : 0 ≤ dotProduct (projU K *ᵥ e - lam • e) (projU K *ᵥ e - lam • e) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hdiff_eq : dotProduct (projU K *ᵥ e - lam • e) (projU K *ᵥ e - lam • e) = 1 - lam ^ 2 := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hUe_norm, smul_dotProduct,
      dotProduct_smul, dotProduct_comm (projU K *ᵥ e) e, heUe, smul_dotProduct,
      dotProduct_smul, hnorm_e]
    simp only [smul_eq_mul]; ring
  rw [hdiff_eq] at hdiff_nonneg
  exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [sq lam])

/-- Explicit 2-step recurrence for `2 * 3^(m/2) * T_m(2 lam / √3)` via 2×2 matrix trace. -/
private lemma chebyshev_two_mul_pow_eq_trace (lam : ℝ) (r : ℕ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![3 * lam, -(1 - lam ^ 2); 3, lam]
    Matrix.trace (A ^ (2 * r)) =
      2 * (3 : ℝ) ^ r * (Polynomial.Chebyshev.T ℝ (2 * r)).eval (2 * lam / Real.sqrt 3) := by
  intro A
  suffices h : ∀ m : ℕ, Matrix.trace (A ^ m) =
      2 * (Real.sqrt 3) ^ m * (Polynomial.Chebyshev.T ℝ m).eval (2 * lam / Real.sqrt 3) by
    have h2r := h (2 * r)
    have hsq3 : Real.sqrt 3 ^ (2 * r) = (3 : ℝ) ^ r := by
      rw [pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hcast : ((2 * r : ℕ) : ℤ) = 2 * (r : ℤ) := by push_cast; rfl
    rw [hsq3, hcast] at h2r
    exact h2r
  have hCH : A ^ 2 = (4 * lam) • A - (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, sq, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hrec : ∀ m : ℕ, Matrix.trace (A ^ (m + 2)) =
      4 * lam * Matrix.trace (A ^ (m + 1)) - 3 * Matrix.trace (A ^ m) := by
    intro m
    calc Matrix.trace (A ^ (m + 2))
        = Matrix.trace (A ^ m * A ^ 2) := by rw [pow_add]
      _ = Matrix.trace (A ^ m * ((4 * lam) • A - (3 : ℝ) • 1)) := by rw [hCH]
      _ = 4 * lam * Matrix.trace (A ^ m * A) - 3 * Matrix.trace (A ^ m) := by
            rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
              Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
      _ = 4 * lam * Matrix.trace (A ^ (m + 1)) - 3 * Matrix.trace (A ^ m) := by rw [pow_succ]
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => simp [Polynomial.Chebyshev.T_zero]
    | 1 =>
      have hsqrt3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      simp only [pow_one, Nat.cast_one, Polynomial.Chebyshev.T_one, Polynomial.eval_X,
        Matrix.trace, Matrix.diag, Fin.sum_univ_two, A, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp [hsqrt3]; ring
    | m + 2 =>
      rw [hrec m, ih (m + 1) (by omega), ih m (by omega),
        show ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 by push_cast; rfl, Polynomial.Chebyshev.T_add_two]
      have h1_eq : ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) := by push_cast; rfl
      simp only [h1_eq, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X]
      have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      have hsqrt3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      set c1 := (Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).eval (2 * lam / Real.sqrt 3)
      set c0 := (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval (2 * lam / Real.sqrt 3)
      rw [show Real.sqrt 3 ^ (m + 2) = Real.sqrt 3 ^ m * 3 by rw [pow_add, hsq], pow_succ]
      field_simp [hsqrt3]
      linear_combination (4 * lam * c1) * hsq

/-- Special value at `lam = ±1`: `2 * 3^r * T_{2r}(±2/√3) = 3^(2r) + 1`. -/
private lemma chebyshev_two_mul_pow_at_one {lam : ℝ} (hlam : lam ^ 2 = 1) (r : ℕ) :
    2 * (3 : ℝ) ^ r * (Polynomial.Chebyshev.T ℝ (2 * r)).eval (2 * lam / Real.sqrt 3) =
      (3 : ℝ) ^ (2 * r) + 1 := by
  rw [← chebyshev_two_mul_pow_eq_trace lam r]
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![3 * lam, -(1 - lam ^ 2); 3, lam]
  have hA00 : A 0 0 = 3 * lam := rfl
  have hA01 : A 0 1 = 0 := by simp [A, hlam]
  have hA11 : A 1 1 = lam := rfl
  have hdiag : ∀ m : ℕ, (A ^ m) 0 0 = (3 * lam) ^ m ∧ (A ^ m) 1 1 = lam ^ m ∧ (A ^ m) 0 1 = 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rcases ih with ⟨h00, h11, h01⟩
      rw [pow_succ]
      refine ⟨?_, ?_, ?_⟩
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, h00, h01, hA00, zero_mul, add_zero]
        rw [pow_succ]
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, h11, hA01, hA11, mul_zero, zero_add]
        rw [pow_succ]
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, h01, hA01, hA11, mul_zero, zero_mul,
          add_zero]
  have h2r := hdiag (2 * r)
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  rw [h2r.1, h2r.2.1, mul_pow, pow_mul lam, hlam, one_pow, mul_one]

/-- `localProj K` equals the sum of rank-1 projections onto the lifted eigenbasis of `localX K`. -/
private lemma localProj_eq_sum_eigenvectorProj (hq : Fintype.card K % 4 = 1) :
    let hX := localX_isHermitian hq
    let e : localSet K → (Option K → ℝ) := fun j => liftVec ⇑(hX.eigenvectorBasis j)
    localProj K = ∑ j : localSet K, Matrix.vecMulVec (e j) (e j) := by
  intro hX e
  have h1 : ∀ w : Option K → ℝ,
      localProj K *ᵥ w = (∑ j : localSet K, Matrix.vecMulVec (e j) (e j)) *ᵥ w := by
    intro w
    let wD : localSet K → ℝ := fun x => w (some x.val)
    have hPw : localProj K *ᵥ w = liftVec wD := by
      ext z; cases z with
      | none => simp [localProj, liftVec, Matrix.mulVec_diagonal]
      | some x =>
        simp only [localProj, liftVec, Matrix.mulVec_diagonal, wD]
        by_cases hx : x ∈ localSet K <;> simp [hx]
    have hdot : ∀ j, dotProduct (e j) w = dotProduct (⇑(hX.eigenvectorBasis j)) wD := by
      intro j
      rw [← dotProduct_liftVec, ← hPw, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        localProj_isSymm.eq, localProj_mulVec_liftVec]
    have hQw : (∑ j : localSet K, Matrix.vecMulVec (e j) (e j)) *ᵥ w =
        liftVec (∑ j : localSet K,
          dotProduct (⇑(hX.eigenvectorBasis j)) wD • ⇑(hX.eigenvectorBasis j)) := by
      simp only [Matrix.sum_mulVec, Matrix.vecMulVec_mulVec, hdot]
      ext z; cases z with
      | none => simp [e, liftVec]
      | some x => by_cases hx : x ∈ localSet K <;> simp [e, liftVec, hx, Finset.sum_apply]
    have hbasis : ∑ j : localSet K,
        dotProduct (⇑(hX.eigenvectorBasis j)) wD • ⇑(hX.eigenvectorBasis j) = wD := by
      have h := hX.eigenvectorBasis.sum_repr' (WithLp.toLp 2 wD)
      ext x
      have hx := congrArg (fun v : EuclideanSpace ℝ (localSet K) => v.ofLp x) h
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, Finset.sum_apply] using hx
    rw [hPw, hQw, hbasis]
  ext a b
  have h := congrArg (fun v : Option K → ℝ => v a) (h1 (Pi.single b 1))
  simpa [Matrix.mulVec_single_one] using h

/-- Trace of `M^(2r)` on the 2D invariant plane spanned by `e_j` and `f_j` (`|λ_j| < 1`). -/
private lemma trace_plane_M_pow (hq : Fintype.card K % 4 = 1) (j : localSet K)
    (hlt : |(localX_isHermitian hq).eigenvalues j| < 1) (r : ℕ) :
    let hX := localX_isHermitian hq
    let e := liftVec ⇑(hX.eigenvectorBasis j)
    let lam := hX.eigenvalues j
    let f := (1 / Real.sqrt (1 - lam ^ 2)) • (projU K *ᵥ e - lam • e)
    dotProduct e (transferM K ^ (2 * r) *ᵥ e) + dotProduct f (transferM K ^ (2 * r) *ᵥ f) =
      2 * (3 : ℝ) ^ r * (Polynomial.Chebyshev.T ℝ (2 * r)).eval (2 * lam / Real.sqrt 3) := by
  intro hX e lam f
  have hpos : 0 < 1 - lam ^ 2 := by nlinarith [sq_abs lam, abs_nonneg lam]
  set s := Real.sqrt (1 - lam ^ 2) with hs_def
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  have hs_sq : s ^ 2 = 1 - lam ^ 2 := Real.sq_sqrt hpos.le
  have he_norm : dotProduct e e = 1 := by
    rw [dotProduct_liftVec]
    have h := hX.eigenvectorBasis.orthonormal.1 j
    rw [EuclideanSpace.norm_eq] at h
    have hsq := congrArg (fun t : ℝ => t ^ 2) h
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), one_pow] at hsq
    simpa [dotProduct, sq, Real.norm_eq_abs, sq_abs] using hsq
  have hPe : localProj K *ᵥ e = e := localProj_mulVec_liftVec _
  have hPUe : localProj K *ᵥ (projU K *ᵥ e) = lam • e := by
    rw [localProj_mulVec_projU_liftVec, hX.mulVec_eigenvectorBasis j]
    ext u; cases u with
    | none => simp [e, liftVec]
    | some x => by_cases hx : x ∈ localSet K <;> simp [e, liftVec, hx, lam]
  have hPf : localProj K *ᵥ f = 0 := by
    simp only [f, Matrix.mulVec_smul, Matrix.mulVec_sub, hPUe, hPe, sub_self, smul_zero]
  have heUe : dotProduct e (projU K *ᵥ e) = lam := by
    calc dotProduct e (projU K *ᵥ e)
        = dotProduct (localProj K *ᵥ e) (projU K *ᵥ e) := by rw [hPe]
      _ = dotProduct e (localProj K *ᵥ (projU K *ᵥ e)) := by
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
              localProj_isSymm.eq, dotProduct_comm]
      _ = lam := by rw [hPUe, dotProduct_smul, smul_eq_mul, he_norm, mul_one]
  have hef : dotProduct e f = 0 := by
    calc dotProduct e f = dotProduct (localProj K *ᵥ e) f := by rw [hPe]
      _ = dotProduct e (localProj K *ᵥ f) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, localProj_isSymm.eq]
      _ = 0 := by rw [hPf, dotProduct_zero]
  have hff : dotProduct f f = 1 := by
    have h1 : dotProduct (projU K *ᵥ e - lam • e) (projU K *ᵥ e - lam • e) = 1 - lam ^ 2 := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_projU_mulVec hq,
        smul_dotProduct, dotProduct_smul, dotProduct_comm (projU K *ᵥ e) e, heUe,
        smul_dotProduct, dotProduct_smul, he_norm]
      simp only [smul_eq_mul]; ring
    simp only [f, smul_dotProduct, dotProduct_smul, h1, ← hs_def, smul_eq_mul]
    rw [← mul_assoc, one_div_mul_one_div, ← sq, hs_sq]
    field_simp [ne_of_gt hpos]
  have hMe : transferM K *ᵥ e = (3 : ℝ) • (projU K *ᵥ e) := by
    simp only [transferM, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, hPe]
    rw [show (4 : ℝ) • e - e = (3 : ℝ) • e by ext u; simp; ring, Matrix.mulVec_smul]
  have hMf : transferM K *ᵥ f = -(projU K *ᵥ f) := by
    simp only [transferM, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, hPf, smul_zero, zero_sub, Matrix.mulVec_neg]
  have hUe : projU K *ᵥ e = lam • e + s • f := by
    simp only [f, ← hs_def, smul_smul, mul_one_div_cancel (ne_of_gt hs_pos), one_smul]
    ext u; simp
  have hUf : projU K *ᵥ f = s • e - lam • f := by
    have hU2 : projU K *ᵥ (projU K *ᵥ e) = e := by
      rw [Matrix.mulVec_mulVec, projU_mul_self hq, Matrix.one_mulVec]
    calc projU K *ᵥ f
        = (1 / s) • (e - lam • (projU K *ᵥ e)) := by
          simp only [f, ← hs_def, Matrix.mulVec_smul, Matrix.mulVec_sub, hU2]
      _ = (1 / s) • (e - lam • (lam • e + s • f)) := by rw [hUe]
      _ = s • e - lam • f := by
          ext u; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
          field_simp [ne_of_gt hs_pos]; linear_combination -e u * hs_sq
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![3 * lam, -s; 3 * s, lam]
  have hpow : ∀ m : ℕ,
      transferM K ^ m *ᵥ e = (B ^ m) 0 0 • e + (B ^ m) 1 0 • f ∧
      transferM K ^ m *ᵥ f = (B ^ m) 0 1 • e + (B ^ m) 1 1 • f := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      refine ⟨?_, ?_⟩
      · rw [pow_succ', ← Matrix.mulVec_mulVec, ih.1, Matrix.mulVec_add, Matrix.mulVec_smul,
          Matrix.mulVec_smul, hMe, hMf, hUe, hUf, pow_succ']
        ext u
        simp only [Matrix.mul_apply, Fin.sum_univ_two, B, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.add_apply,
          Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
        ring
      · rw [pow_succ', ← Matrix.mulVec_mulVec, ih.2, Matrix.mulVec_add, Matrix.mulVec_smul,
          Matrix.mulVec_smul, hMe, hMf, hUe, hUf, pow_succ']
        ext u
        simp only [Matrix.mul_apply, Fin.sum_univ_two, B, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.add_apply,
          Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
        ring
  have hdot_eq : dotProduct e (transferM K ^ (2 * r) *ᵥ e) +
      dotProduct f (transferM K ^ (2 * r) *ᵥ f) = Matrix.trace (B ^ (2 * r)) := by
    have h1 : dotProduct e (transferM K ^ (2 * r) *ᵥ e) = (B ^ (2 * r)) 0 0 := by
      rw [(hpow (2 * r)).1, dotProduct_add,
        dotProduct_smul ((B ^ (2 * r)) 0 0) e e,
        dotProduct_smul ((B ^ (2 * r)) 1 0) e f,
        he_norm, hef, smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero]
    have h2 : dotProduct f (transferM K ^ (2 * r) *ᵥ f) = (B ^ (2 * r)) 1 1 := by
      rw [(hpow (2 * r)).2, dotProduct_add,
        dotProduct_smul ((B ^ (2 * r)) 0 1) f e,
        dotProduct_smul ((B ^ (2 * r)) 1 1) f f,
        dotProduct_comm f e, hef, hff, smul_eq_mul, smul_eq_mul, mul_zero, mul_one, zero_add]
    rw [h1, h2]
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![3 * lam, -(1 - lam ^ 2); 3, lam]
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![s, 1]
  let Dinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / s, 1]
  have hDD : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j'; fin_cases i <;> fin_cases j' <;> simp [ne_of_gt hs_pos]
  have hDinvD : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j'; fin_cases i <;> fin_cases j' <;> simp [ne_of_gt hs_pos]
  have hconj : B = Dinv * A * D := by
    have hDB : D * B = A * D := by
      ext i j'
      fin_cases i <;> fin_cases j' <;>
        simp [B, A, D, Matrix.mul_apply, Fin.sum_univ_two, mul_comm, ← sq, hs_sq, neg_sub]
    calc B = (Dinv * D) * B := by rw [hDinvD, Matrix.one_mul]
      _ = Dinv * (D * B) := by rw [Matrix.mul_assoc]
      _ = Dinv * (A * D) := by rw [hDB]
      _ = Dinv * A * D := by rw [← Matrix.mul_assoc]
  have hpow_conj : ∀ m : ℕ, B ^ m = Dinv * A ^ m * D := by
    intro m
    induction m with
    | zero => simp [hDinvD]
    | succ m ih =>
      rw [pow_succ, pow_succ, ih, hconj]
      calc Dinv * A ^ m * D * (Dinv * A * D)
          = Dinv * A ^ m * (D * Dinv) * A * D := by simp [Matrix.mul_assoc]
        _ = Dinv * (A ^ m * A) * D := by rw [hDD, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hdot_eq, hpow_conj (2 * r), Matrix.trace_mul_cycle, hDD, Matrix.one_mul]
  exact chebyshev_two_mul_pow_eq_trace lam r

/-- Helper: on the orthogonal complement `QW = 1 - Qe - Qf`, `M^(2r) * QW = QW`. -/
private lemma transferM_pow_mul_QW (hq : Fintype.card K % 4 = 1) (r : ℕ)
    {e f : localSet K → (Option K → ℝ)} {lam : localSet K → ℝ} {S_lt : Finset (localSet K)}
    (hS : ∀ j, j ∈ S_lt ↔ |lam j| < 1)
    (hf : ∀ j, f j = (1 / Real.sqrt (1 - lam j ^ 2)) • (projU K *ᵥ e j - lam j • e j))
    (he_norm : ∀ j, dotProduct (e j) (e j) = 1)
    (hPe : ∀ j, localProj K *ᵥ e j = e j)
    (hPf : ∀ j, localProj K *ᵥ f j = 0)
    (heUe : ∀ i j, dotProduct (e i) (projU K *ᵥ e j) = if i = j then lam j else 0)
    (hef_orth : ∀ i j, dotProduct (e i) (f j) = 0)
    (hff_dot : ∀ i j, i ∈ S_lt → j ∈ S_lt → dotProduct (f i) (f j) = if i = j then 1 else 0)
    (hPeq : localProj K = ∑ j : localSet K, Matrix.vecMulVec (e j) (e j))
    (hlam_one : ∀ j ∉ S_lt, lam j ^ 2 = 1) :
    let Qe : Matrix (Option K) (Option K) ℝ := ∑ j : localSet K, Matrix.vecMulVec (e j) (e j)
    let Qf : Matrix (Option K) (Option K) ℝ := ∑ j ∈ S_lt, Matrix.vecMulVec (f j) (f j)
    let QW : Matrix (Option K) (Option K) ℝ := 1 - Qe - Qf
    transferM K ^ (2 * r) * QW = QW := by
  intro Qe Qf QW
  let U := projU K
  let P := localProj K
  let M := transferM K
  change P = Qe at hPeq
  change ∀ j, P *ᵥ e j = e j at hPe
  change ∀ j, P *ᵥ f j = 0 at hPf
  change ∀ i j, dotProduct (e i) (U *ᵥ e j) = if i = j then lam j else 0 at heUe
  have hPQW : P * QW = 0 := by
    have hPQf : P * Qf = 0 := by
      rw [Matrix.mul_sum]; refine Finset.sum_eq_zero fun j _ => ?_
      ext a b; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
      calc ∑ k, P a k * (f j k * f j b) = (P *ᵥ f j) a * f j b := by
            rw [Matrix.mulVec, dotProduct, Finset.sum_mul]; simp [mul_assoc]
        _ = 0 := by rw [hPf, Pi.zero_apply, zero_mul]
    calc P * QW = P - P * P := by simp only [QW, Matrix.mul_sub, Matrix.mul_one, hPQf, sub_zero,
            ← hPeq]
      _ = 0 := by simp only [P, localProj_mul_self, sub_self]
  have hPUQW : P * (U * QW) = 0 := by
    have hQW_symm : QW.IsSymm := by
      have h1 : Qe.IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_sum]
        exact Finset.sum_congr rfl fun k _ => by ext a b; simp [Matrix.vecMulVec_apply, mul_comm]
      have h2 : Qf.IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_sum]
        exact Finset.sum_congr rfl fun k _ => by ext a b; simp [Matrix.vecMulVec_apply, mul_comm]
      rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_sub, Matrix.transpose_one,
        h1.eq, h2.eq]
    have hQWe : ∀ i, QW *ᵥ e i = 0 := fun i => by
      have h1 : Qe *ᵥ e i = e i := by rw [← hPeq, hPe]
      have h2 : Qf *ᵥ e i = 0 := by
        simp only [Qf, Matrix.sum_mulVec, Matrix.vecMulVec_mulVec]
        refine Finset.sum_eq_zero fun k _ => by simp [dotProduct_comm, hef_orth i k]
      simp [QW, Matrix.sub_mulVec, h1, h2]
    have hQWf : ∀ i ∈ S_lt, QW *ᵥ f i = 0 := fun i hi => by
      have h1 : Qe *ᵥ f i = 0 := by rw [← hPeq, hPf]
      have h2 : Qf *ᵥ f i = f i := by
        simp only [Qf, Matrix.sum_mulVec, Matrix.vecMulVec_mulVec]
        rw [Finset.sum_eq_single i]
        · simp [hff_dot i i hi hi]
        · intro k hk hki; simp [hff_dot k i hk hi, hki]
        · intro h; exact absurd hi h
      simp [QW, Matrix.sub_mulVec, h1, h2]
    have hUQe : ∀ w : Option K → ℝ, ∀ j : localSet K, dotProduct (e j) (U *ᵥ (QW *ᵥ w)) = 0 := by
      intro w j
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (projU_isSymm hq).eq,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQW_symm.eq]
      by_cases hj : j ∈ S_lt
      · have hpos : 0 < 1 - lam j ^ 2 := by
          have hlt : |lam j| < 1 := (hS j).mp hj
          nlinarith [sq_abs (lam j), abs_nonneg (lam j)]
        have hUe : U *ᵥ e j = lam j • e j + Real.sqrt (1 - lam j ^ 2) • f j := by
          simp only [hf j, smul_smul, mul_one_div_cancel (ne_of_gt (Real.sqrt_pos.mpr hpos)),
            one_smul]
          ext u; simp [U]
        rw [hUe, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hQWe j, hQWf j hj,
          smul_zero, smul_zero, add_zero, zero_dotProduct]
      · have hsq := hlam_one j hj
        have hUe : U *ᵥ e j = lam j • e j := by
          have h0 : dotProduct (U *ᵥ e j - lam j • e j) (U *ᵥ e j - lam j • e j) = 0 := by
            rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_projU_mulVec hq,
              he_norm j, smul_dotProduct, dotProduct_smul, dotProduct_comm (U *ᵥ e j) (e j),
              heUe j j, smul_dotProduct, dotProduct_smul, he_norm j]
            simp only [↓reduceIte, smul_eq_mul]; nlinarith [hsq]
          ext u
          exact sub_eq_zero.mp (mul_self_eq_zero.mp
            ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg _)).mp h0 u
              (Finset.mem_univ u)))
        rw [hUe, Matrix.mulVec_smul, hQWe j, smul_zero, zero_dotProduct]
    ext a b
    have hcol : (P * (U * QW)) *ᵥ Pi.single b 1 = 0 := by
      rw [hPeq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      dsimp only [Qe]
      rw [Matrix.sum_mulVec]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Matrix.vecMulVec_mulVec, hUQe]
      simp
    simpa [Matrix.mulVec_single_one] using congrArg (fun v : Option K → ℝ => v a) hcol
  have hM2QW : M ^ 2 * QW = QW := by
    have hMQW : M * QW = -(U * QW) := by
      calc M * QW = U * ((4 : ℝ) • (P * QW) - QW) := by
            simp only [M, U, P, transferM, Matrix.mul_assoc, Matrix.sub_mul, Matrix.smul_mul,
              Matrix.one_mul]
        _ = -(U * QW) := by rw [hPQW, smul_zero, zero_sub, Matrix.mul_neg]
    calc M ^ 2 * QW = M * (-(U * QW)) := by rw [sq, Matrix.mul_assoc, hMQW]
      _ = -(U * ((4 : ℝ) • (P * (U * QW)) - U * QW)) := by
            rw [Matrix.mul_neg]
            simp only [M, U, P, transferM, Matrix.mul_assoc, Matrix.sub_mul, Matrix.smul_mul,
              Matrix.one_mul]
      _ = QW := by
            rw [hPUQW, smul_zero, zero_sub, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc]
            simp only [U, projU_mul_self hq, Matrix.one_mul]
  rw [pow_mul]
  suffices ∀ k : ℕ, (M ^ 2) ^ k * QW = QW from this r
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Matrix.mul_assoc, ih, hM2QW]

/-- Exact trace identity for even powers of `M = U (4 P - I)` :
`Tr(M^(2r)) = 2 * 3^r * ∑_j T_{2r}(2 λ_j / √3) + 2 N + 6`. -/
theorem chebyshev_trace_M_pow (hq : Fintype.card K % 4 = 1) (hq5 : 5 ≤ Fintype.card K) (r : ℕ) :
    Matrix.trace (transferM K ^ (2 * r)) =
      2 * (3 : ℝ) ^ r *
          (∑ j : localSet K,
            (Polynomial.Chebyshev.T ℝ (2 * r)).eval
              (2 * (localX_isHermitian hq).eigenvalues j / Real.sqrt 3)) +
        2 * ((localSet K).card : ℝ) + 6 := by
  classical
  let hX := localX_isHermitian hq
  let U := projU K
  let P := localProj K
  let M := transferM K
  let e : localSet K → (Option K → ℝ) := fun j => liftVec ⇑(hX.eigenvectorBasis j)
  let lam : localSet K → ℝ := hX.eigenvalues
  let S_lt : Finset (localSet K) := Finset.univ.filter fun j => |lam j| < 1
  let f : localSet K → (Option K → ℝ) := fun j =>
    (1 / Real.sqrt (1 - lam j ^ 2)) • (U *ᵥ e j - lam j • e j)
  have he_norm : ∀ j, dotProduct (e j) (e j) = 1 := fun j => by
    rw [dotProduct_liftVec]
    have h := hX.eigenvectorBasis.orthonormal.1 j
    rw [EuclideanSpace.norm_eq] at h
    have hsq := congrArg (fun t : ℝ => t ^ 2) h
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), one_pow] at hsq
    simpa [dotProduct, sq, Real.norm_eq_abs, sq_abs] using hsq
  have he_orth : ∀ i j, i ≠ j → dotProduct (e i) (e j) = 0 := fun i j hij => by
    rw [dotProduct_liftVec]
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
      hX.eigenvectorBasis.orthonormal.2 hij
  have hPe : ∀ j, P *ᵥ e j = e j := fun j => localProj_mulVec_liftVec _
  have hPUe : ∀ j, P *ᵥ (U *ᵥ e j) = lam j • e j := fun j => by
    rw [localProj_mulVec_projU_liftVec, hX.mulVec_eigenvectorBasis j]
    ext u; cases u with
    | none => simp [e, liftVec]
    | some x => by_cases hx : x ∈ localSet K <;> simp [e, liftVec, hx, lam]
  have hPf : ∀ j, P *ᵥ f j = 0 := fun j => by
    simp only [f, Matrix.mulVec_smul, Matrix.mulVec_sub, hPUe, hPe, sub_self, smul_zero]
  have heUe : ∀ i j, dotProduct (e i) (U *ᵥ e j) = if i = j then lam j else 0 := fun i j => by
    calc dotProduct (e i) (U *ᵥ e j) = dotProduct (P *ᵥ e i) (U *ᵥ e j) := by rw [hPe]
      _ = dotProduct (e i) (P *ᵥ (U *ᵥ e j)) := by
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
              localProj_isSymm.eq, dotProduct_comm]
      _ = lam j * dotProduct (e i) (e j) := by rw [hPUe, dotProduct_smul, smul_eq_mul]
      _ = if i = j then lam j else 0 := by
            by_cases h : i = j
            · subst h; simp [he_norm]
            · simp [h, he_orth i j h]
  have hef_orth : ∀ i j, dotProduct (e i) (f j) = 0 := fun i j => by
    calc dotProduct (e i) (f j) = dotProduct (P *ᵥ e i) (f j) := by rw [hPe]
      _ = dotProduct (e i) (P *ᵥ f j) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, localProj_isSymm.eq]
      _ = 0 := by rw [hPf, dotProduct_zero]
  have hff_dot : ∀ i j, i ∈ S_lt → j ∈ S_lt →
      dotProduct (f i) (f j) = if i = j then 1 else 0 := by
    intro i j hi hj
    have hpos_i : 0 < 1 - lam i ^ 2 := by
      have hlt : |lam i| < 1 := (Finset.mem_filter.mp hi).2
      nlinarith [sq_abs (lam i), abs_nonneg (lam i)]
    have h1 : dotProduct (U *ᵥ e i - lam i • e i) (U *ᵥ e j - lam j • e j) =
        if i = j then 1 - lam i ^ 2 else 0 := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_projU_mulVec hq,
        smul_dotProduct, dotProduct_smul, dotProduct_comm (U *ᵥ e i) (e j), heUe j i, heUe i j,
        smul_dotProduct, dotProduct_smul]
      by_cases h : i = j
      · subst h; simp [he_norm]; ring
      · simp [h, Ne.symm h, he_orth i j h]
    simp only [f, smul_dotProduct, dotProduct_smul, smul_eq_mul, h1]
    by_cases h : i = j
    · subst h; simp only [↓reduceIte]
      have hsq : Real.sqrt (1 - lam i ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos_i)
      have hsq2 : Real.sqrt (1 - lam i ^ 2) * Real.sqrt (1 - lam i ^ 2) = 1 - lam i ^ 2 :=
        Real.mul_self_sqrt hpos_i.le
      rw [← mul_assoc, one_div_mul_one_div, hsq2, one_div_mul_cancel hpos_i.ne']
    · simp [h]
  let Qe : Matrix (Option K) (Option K) ℝ := ∑ j : localSet K, Matrix.vecMulVec (e j) (e j)
  let Qf : Matrix (Option K) (Option K) ℝ := ∑ j ∈ S_lt, Matrix.vecMulVec (f j) (f j)
  let QW : Matrix (Option K) (Option K) ℝ := 1 - Qe - Qf
  have hPeq : P = Qe := localProj_eq_sum_eigenvectorProj hq
  have htrace_line : ∀ j ∉ S_lt,
      dotProduct (e j) (M ^ (2 * r) *ᵥ e j) = (3 : ℝ) ^ (2 * r) ∧ lam j ^ 2 = 1 := by
    intro j hj
    have hsq : lam j ^ 2 = 1 := by
      rw [← sq_abs, le_antisymm (abs_eigenvalue_localX_le_one hq j)
        (not_lt.mp (by simpa [S_lt] using hj)), one_pow]
    have hUe : U *ᵥ e j = lam j • e j := by
      have h0 : dotProduct (U *ᵥ e j - lam j • e j) (U *ᵥ e j - lam j • e j) = 0 := by
        rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_projU_mulVec hq,
          he_norm j, smul_dotProduct, dotProduct_smul, dotProduct_comm (U *ᵥ e j) (e j),
          heUe j j, smul_dotProduct, dotProduct_smul, he_norm j]
        simp only [↓reduceIte, smul_eq_mul]; nlinarith [hsq]
      ext u
      exact sub_eq_zero.mp (mul_self_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg _)).mp h0 u
          (Finset.mem_univ u)))
    have hMe : M *ᵥ e j = (3 * lam j) • e j := by
      have h1 : M *ᵥ e j = U *ᵥ ((4 : ℝ) • (P *ᵥ e j) - e j) := by
        simp only [M, U, P, transferM, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec,
          Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [h1, hPe, show (4 : ℝ) • e j - e j = (3 : ℝ) • e j by ext u; simp; ring,
        Matrix.mulVec_smul, hUe, smul_smul]
    have hpow : ∀ m : ℕ, M ^ m *ᵥ e j = (3 * lam j) ^ m • e j := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hMe, smul_smul,
          mul_comm, ← pow_succ']
    refine ⟨?_, hsq⟩
    rw [hpow (2 * r), dotProduct_smul, smul_eq_mul, he_norm j, mul_one, mul_pow, pow_mul (lam j),
      hsq, one_pow, mul_one]
  have hM2rQW : M ^ (2 * r) * QW = QW :=
    transferM_pow_mul_QW hq r (fun j => by simp [S_lt]) (fun _ => rfl) he_norm hPe hPf heUe
      hef_orth hff_dot hPeq (fun j hj => (htrace_line j hj).2)
  have htr_v : ∀ (A : Matrix (Option K) (Option K) ℝ) (v : Option K → ℝ),
      Matrix.trace (A * Matrix.vecMulVec v v) = dotProduct v (A *ᵥ v) := fun A v => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  have htr_QW : Matrix.trace (M ^ (2 * r) * QW) =
      ((Fintype.card K + 1 : ℕ) : ℝ) - ((localSet K).card : ℝ) - (S_lt.card : ℝ) := by
    rw [hM2rQW]
    have htr_Qe0 : Matrix.trace Qe = ((localSet K).card : ℝ) := by
      dsimp only [Qe]; rw [Matrix.trace_sum]
      calc ∑ j : localSet K, Matrix.trace (Matrix.vecMulVec (e j) (e j))
          = ∑ j : localSet K, dotProduct (e j) (e j) := Finset.sum_congr rfl fun j _ => by simp
        _ = ((localSet K).card : ℝ) := by simp [he_norm]
    have htr_Qf0 : Matrix.trace Qf = (S_lt.card : ℝ) := by
      dsimp only [Qf]; rw [Matrix.trace_sum]
      calc ∑ j ∈ S_lt, Matrix.trace (Matrix.vecMulVec (f j) (f j))
          = ∑ j ∈ S_lt, dotProduct (f j) (f j) := Finset.sum_congr rfl fun j _ => by simp
        _ = (S_lt.card : ℝ) := by
              rw [Finset.sum_congr rfl fun j hj => by simpa using hff_dot j j hj hj]; simp
    simp [QW, Matrix.trace_sub, Fintype.card_option, htr_Qe0, htr_Qf0]
  have htr_Qe : Matrix.trace (M ^ (2 * r) * Qe) =
      ∑ j : localSet K, dotProduct (e j) (M ^ (2 * r) *ᵥ e j) := by
    dsimp only [Qe]; rw [Matrix.mul_sum, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun j _ => htr_v _ _
  have htr_Qf : Matrix.trace (M ^ (2 * r) * Qf) =
      ∑ j ∈ S_lt, dotProduct (f j) (M ^ (2 * r) *ᵥ f j) := by
    dsimp only [Qf]; rw [Matrix.mul_sum, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun j _ => htr_v _ _
  have hsum_all : Matrix.trace (M ^ (2 * r) * Qe) + Matrix.trace (M ^ (2 * r) * Qf) =
      2 * (3 : ℝ) ^ r *
          (∑ j : localSet K,
            (Polynomial.Chebyshev.T ℝ (2 * r)).eval (2 * lam j / Real.sqrt 3)) -
        ((Finset.univ \ S_lt).card : ℝ) := by
    rw [htr_Qe, htr_Qf, Finset.mul_sum]
    have hpart : ∀ g : localSet K → ℝ,
        ∑ j ∈ S_lt ∪ Finset.univ \ S_lt, g j =
          (∑ j ∈ S_lt, g j) + ∑ j ∈ Finset.univ \ S_lt, g j := fun _ =>
      Finset.sum_union Finset.disjoint_sdiff
    have hunion : S_lt ∪ Finset.univ \ S_lt = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hsum_e : ∑ j : localSet K, dotProduct (e j) (M ^ (2 * r) *ᵥ e j) =
        (∑ j ∈ S_lt, dotProduct (e j) (M ^ (2 * r) *ᵥ e j)) +
          ∑ j ∈ Finset.univ \ S_lt, dotProduct (e j) (M ^ (2 * r) *ᵥ e j) := by
      have h := hpart (fun j => dotProduct (e j) (M ^ (2 * r) *ᵥ e j)); rwa [hunion] at h
    have hsum_T : ∑ j : localSet K, 2 * (3 : ℝ) ^ r *
          (Polynomial.Chebyshev.T ℝ (2 * r)).eval (2 * lam j / Real.sqrt 3) =
        (∑ j ∈ S_lt, 2 * (3 : ℝ) ^ r *
          (Polynomial.Chebyshev.T ℝ (2 * r)).eval (2 * lam j / Real.sqrt 3)) +
          ∑ j ∈ Finset.univ \ S_lt, 2 * (3 : ℝ) ^ r *
            (Polynomial.Chebyshev.T ℝ (2 * r)).eval (2 * lam j / Real.sqrt 3) := by
      have h := hpart (fun j => 2 * (3 : ℝ) ^ r *
        (Polynomial.Chebyshev.T ℝ (2 * r)).eval (2 * lam j / Real.sqrt 3)); rwa [hunion] at h
    have h1 : (∑ j ∈ S_lt, dotProduct (e j) (M ^ (2 * r) *ᵥ e j)) +
        (∑ j ∈ S_lt, dotProduct (f j) (M ^ (2 * r) *ᵥ f j)) =
        ∑ j ∈ S_lt, 2 * (3 : ℝ) ^ r *
          (Polynomial.Chebyshev.T ℝ (2 * r)).eval (2 * lam j / Real.sqrt 3) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j hj => trace_plane_M_pow hq j (Finset.mem_filter.mp hj).2 r
    have h2 : ∑ j ∈ Finset.univ \ S_lt,
          2 * (3 : ℝ) ^ r * (Polynomial.Chebyshev.T ℝ (2 * r)).eval (2 * lam j / Real.sqrt 3) =
        (∑ j ∈ Finset.univ \ S_lt, dotProduct (e j) (M ^ (2 * r) *ᵥ e j)) +
          ((Finset.univ \ S_lt).card : ℝ) := by
      calc ∑ j ∈ Finset.univ \ S_lt,
              2 * (3 : ℝ) ^ r * (Polynomial.Chebyshev.T ℝ (2 * r)).eval (2 * lam j / Real.sqrt 3)
          = ∑ j ∈ Finset.univ \ S_lt, (dotProduct (e j) (M ^ (2 * r) *ᵥ e j) + 1) :=
              Finset.sum_congr rfl fun j hj => by
                have hlin := htrace_line j (Finset.mem_sdiff.mp hj).2
                rw [chebyshev_two_mul_pow_at_one hlin.2 r, hlin.1]
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  have hcs : ((Finset.univ \ S_lt).card : ℝ) + (S_lt.card : ℝ) = ((localSet K).card : ℝ) := by
    exact_mod_cast (by
      simpa [Fintype.card_coe] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S_lt))
  have hq_eq : (Fintype.card K : ℝ) = 4 * ((localSet K).card : ℝ) + 5 := by
    have h4 := four_mul_card_localSet hq
    exact_mod_cast (by omega : Fintype.card K = 4 * (localSet K).card + 5)
  have hsplit : (1 : Matrix (Option K) (Option K) ℝ) = Qe + Qf + QW := by simp [QW]
  calc Matrix.trace (M ^ (2 * r))
      = Matrix.trace (M ^ (2 * r) * (Qe + Qf + QW)) := by rw [← hsplit, Matrix.mul_one]
    _ = Matrix.trace (M ^ (2 * r) * Qe) + Matrix.trace (M ^ (2 * r) * Qf) +
          Matrix.trace (M ^ (2 * r) * QW) := by
          rw [Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add]
    _ = 2 * (3 : ℝ) ^ r *
          (∑ j : localSet K,
            (Polynomial.Chebyshev.T ℝ (2 * r)).eval (2 * lam j / Real.sqrt 3)) +
        2 * ((localSet K).card : ℝ) + 6 := by
          rw [hsum_all, htr_QW]; push_cast; linarith [hq_eq, hcs]

end LocalOperator

section OutlierBound

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Euclidean-norm contraction predicate: `‖A *ᵥ v‖₂ ≤ ‖v‖₂`. -/
private def IsL2Contraction {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : Prop :=
  ∀ v : ι → ℝ, dotProduct (A *ᵥ v) (A *ᵥ v) ≤ dotProduct v v

private lemma isL2Contraction_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsL2Contraction (1 : Matrix ι ι ℝ) := fun v => by simp

private lemma isL2Contraction_mul {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (hA : IsL2Contraction A) (hB : IsL2Contraction B) : IsL2Contraction (A * B) := fun v => by
  rw [← Matrix.mulVec_mulVec]; exact (hA (B *ᵥ v)).trans (hB v)

private lemma isL2Contraction_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ)
    (hd : ∀ i, |d i| ≤ 1) : IsL2Contraction (Matrix.diagonal d) := fun v => by
  simp only [Matrix.mulVec_diagonal, dotProduct]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : d i ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hd i, abs_nonneg (d i)]
  nlinarith [sq_nonneg (v i)]

private lemma abs_trace_mul_vecMulVec_mul_le {ι : Type*} [Fintype ι]
    {L R : Matrix ι ι ℝ} (hL : IsL2Contraction L) (hR : IsL2Contraction R)
    (u v : ι → ℝ) :
    |Matrix.trace (L * Matrix.vecMulVec u v * R)| ≤
      Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v) := by
  have htr : Matrix.trace (L * Matrix.vecMulVec u v * R) = dotProduct v (R *ᵥ (L *ᵥ u)) := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec]
    calc ∑ i, ∑ k, (R * L) i k * (u k * v i)
        = ∑ i, v i * ((R * L) *ᵥ u) i := Finset.sum_congr rfl fun i _ => by
            rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
      _ = dotProduct v (R *ᵥ (L *ᵥ u)) := by rw [← Matrix.mulVec_mulVec]; rfl
  rw [htr]
  have hcs : |dotProduct v (R *ᵥ (L *ᵥ u))| ≤
      Real.sqrt (dotProduct v v) * Real.sqrt (dotProduct (R *ᵥ (L *ᵥ u)) (R *ᵥ (L *ᵥ u))) := by
    have h1 := Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (R *ᵥ (L *ᵥ u)))
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _)] at h1
    simpa [dotProduct, sq] using h1
  have hnorm : Real.sqrt (dotProduct (R *ᵥ (L *ᵥ u)) (R *ᵥ (L *ᵥ u))) ≤
      Real.sqrt (dotProduct u u) := Real.sqrt_le_sqrt ((hR (L *ᵥ u)).trans (hL u))
  calc |dotProduct v (R *ᵥ (L *ᵥ u))|
      ≤ Real.sqrt (dotProduct v v) * Real.sqrt (dotProduct u u) :=
          hcs.trans (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _))
    _ = Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v) := mul_comm _ _

/-- The three nonempty quadratic mask sets on `{0, 1} ⊆ K`. -/
@[expose] def maskFinset (K : Type*) [Field K] [DecidableEq K] : Fin 3 → Finset K
  | ⟨0, _⟩ => {0}
  | ⟨1, _⟩ => {1}
  | ⟨2, _⟩ => {0, 1}

/-- Affine quadratic mask on `K` corresponding to `maskFinset K t`. -/
@[expose] noncomputable def affMaskVal (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (t : Fin 3) (x : K) : ℝ :=
  ∏ z ∈ maskFinset K t, (quadraticChar K (x - z) : ℝ)

/-- Projective mask on `Option K` matching `4 P - I` off `{none, some 0, some 1}` and taking
values `-1, -1, 1` at `{none, some 0, some 1}` respectively. -/
@[expose] noncomputable def projMaskVal (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (t : Fin 3) : Option K → ℝ
  | none => match t with | ⟨0, _⟩ => -1 | ⟨1, _⟩ => -1 | ⟨2, _⟩ => 1
  | some x =>
    if x = 0 then (match t with | ⟨0, _⟩ => -1 | ⟨1, _⟩ => -1 | ⟨2, _⟩ => 1)
    else if x = 1 then (match t with | ⟨0, _⟩ => -1 | ⟨1, _⟩ => -1 | ⟨2, _⟩ => 1)
    else affMaskVal K t x

/-- Key mask decomposition: `4 P - I = ∑ t : Fin 3, diag (projMaskVal K t)`. -/
lemma four_localProj_sub_one_eq_sum :
    (4 : ℝ) • localProj K - 1 = ∑ t : Fin 3, Matrix.diagonal (projMaskVal K t) := by
  have h10 : (1 : K) ≠ 0 := one_ne_zero
  ext u v
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.sum_apply,
    Matrix.diagonal_apply, localProj, smul_eq_mul]
  by_cases huv : u = v
  · subst huv
    cases u with
    | none => simp [Fin.sum_univ_three, projMaskVal]
    | some x =>
      by_cases hx0 : x = 0
      · subst hx0
        have hnot : (0 : K) ∉ localSet K := by simp [localSet]
        simp [hnot, Fin.sum_univ_three, projMaskVal]
      · by_cases hx1 : x = 1
        · subst hx1
          have hnot : (1 : K) ∉ localSet K := by simp [localSet]
          simp [hnot, h10, Fin.sum_univ_three, projMaskVal]
        · have hx1' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
          have hχ0 : quadraticChar K x = 1 ∨ quadraticChar K x = -1 := by
            rcases sq_eq_one_iff.mp (quadraticChar_sq_one hx0) with h | h <;> simp [h]
          have hχ1 : quadraticChar K (x - 1) = 1 ∨ quadraticChar K (x - 1) = -1 := by
            rcases sq_eq_one_iff.mp (quadraticChar_sq_one hx1') with h | h <;> simp [h]
          have hmem : x ∈ localSet K ↔ quadraticChar K x = 1 ∧ quadraticChar K (x - 1) = 1 := by
            simp [localSet]
          simp only [Fin.sum_univ_three, projMaskVal, hx0, hx1, ↓reduceIte, affMaskVal,
            maskFinset, Finset.prod_singleton, Finset.prod_pair h10.symm, sub_zero]
          rcases hχ0 with h0 | h0 <;> rcases hχ1 with h1 | h1 <;>
            norm_num [hmem, h0, h1]
  · simp [huv]

/-- Affine conference operator padded by zeros at `none`. -/
@[expose] noncomputable def affU (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    Matrix (Option K) (Option K) ℝ :=
  Matrix.of fun u v =>
    match u, v with
    | some x, some y => (1 / Real.sqrt (Fintype.card K : ℝ)) * (quadraticChar K (y - x) : ℝ)
    | _, _ => 0

/-- Padded affine mask diagonal matrix. -/
@[expose] noncomputable def affMaskDiag (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (t : Fin 3) : Matrix (Option K) (Option K) ℝ :=
  Matrix.diagonal fun u =>
    match u with
    | none => 0
    | some x => affMaskVal K t x

private lemma isL2Contraction_projU (hq : Fintype.card K % 4 = 1) :
    IsL2Contraction (projU K) := fun v => by rw [dotProduct_projU_mulVec hq]

private lemma isL2Contraction_affU (hq : Fintype.card K % 4 = 1) :
    IsL2Contraction (affU K) := fun v => by
  let Paff : Matrix (Option K) (Option K) ℝ :=
    Matrix.diagonal fun u => match u with | none => 0 | some _ => 1
  have hEq : affU K = Paff * projU K * Paff := by
    ext u v; cases u <;> cases v <;>
      simp [affU, Paff, projU, projConfR_eq hq, projConferenceMatrix_some_some hq,
        quadraticChar_sub_comm hq, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [hEq]
  exact isL2Contraction_mul
    (isL2Contraction_mul (isL2Contraction_diagonal _ fun u => by cases u <;> simp)
      (isL2Contraction_projU hq))
    (isL2Contraction_diagonal _ fun u => by cases u <;> simp) v

private lemma abs_affMaskVal_le_one (t : Fin 3) (x : K) : |affMaskVal K t x| ≤ 1 := by
  have hchar : ∀ y : K, |(quadraticChar K y : ℝ)| ≤ 1 := fun y => by
    by_cases h : y = 0
    · simp [h]
    · rcases sq_eq_one_iff.mp (quadraticChar_sq_one h) with h1 | h1 <;> simp [h1]
  fin_cases t
  · simp only [affMaskVal, maskFinset, Finset.prod_singleton]; exact hchar _
  · simp only [affMaskVal, maskFinset, Finset.prod_singleton]; exact hchar _
  · simp only [affMaskVal, maskFinset]
    rw [Finset.prod_pair (zero_ne_one : (0 : K) ≠ 1), abs_mul]
    nlinarith [hchar (x - 0), hchar (x - 1), abs_nonneg (quadraticChar K (x - 0) : ℝ),
      abs_nonneg (quadraticChar K (x - 1) : ℝ)]

private lemma abs_projMaskVal_le_one (t : Fin 3) (u : Option K) : |projMaskVal K t u| ≤ 1 := by
  cases u with
  | none => fin_cases t <;> simp [projMaskVal]
  | some x =>
    by_cases hx0 : x = 0
    · fin_cases t <;> simp [projMaskVal, hx0]
    · by_cases hx1 : x = 1
      · fin_cases t <;> simp [projMaskVal, hx1]
      · simpa [projMaskVal, hx0, hx1] using abs_affMaskVal_le_one t x

/-- Each masked step difference `U D_t - U_aff D_t^aff` has trace-norm at most `8` against
any left/right `L²`-contractions `L, R` . -/
private lemma abs_trace_step_diff_le (hq : Fintype.card K % 4 = 1) (t : Fin 3)
    {L R : Matrix (Option K) (Option K) ℝ} (hL : IsL2Contraction L) (hR : IsL2Contraction R) :
    |Matrix.trace (L * (projU K * Matrix.diagonal (projMaskVal K t) -
        affU K * affMaskDiag K t) * R)| ≤ 8 := by
  let Dp := Matrix.diagonal (projMaskVal K t)
  let Da := affMaskDiag K t
  let rowNone : Option K → ℝ := fun u => if u = none then 1 else 0
  let colNone : Option K → ℝ := fun u => projU K none u
  let colNoneRest : Option K → ℝ := fun u => if u = none then 0 else projU K u none
  have hUdiff : projU K - affU K =
      Matrix.vecMulVec rowNone colNone + Matrix.vecMulVec colNoneRest rowNone := by
    ext u v
    cases u <;> cases v <;>
      simp [projU, affU, projConfR_eq hq, projConferenceMatrix_some_some hq,
        projConferenceMatrix_none_none hq, quadraticChar_sub_comm hq, Matrix.vecMulVec_apply,
        rowNone, colNone, colNoneRest]
  let diffVal : Option K → ℝ := fun u => projMaskVal K t u -
    (match u with | none => 0 | some x => affMaskVal K t x)
  have hDdiff : Dp - Da =
      Matrix.vecMulVec (Pi.single none (diffVal none)) (Pi.single none 1) +
      Matrix.vecMulVec (Pi.single (some 0) (diffVal (some 0))) (Pi.single (some 0) 1) +
      Matrix.vecMulVec (Pi.single (some 1) (diffVal (some 1))) (Pi.single (some 1) 1) := by
    ext u v
    simp only [Dp, Da, affMaskDiag, Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply,
      Matrix.vecMulVec_apply, Pi.single_apply]
    by_cases huv : u = v
    · subst huv
      cases u with
      | none => simp [diffVal]
      | some x =>
        by_cases hx0 : x = 0
        · subst hx0; simp [diffVal, (one_ne_zero : (1 : K) ≠ 0).symm]
        · by_cases hx1 : x = 1
          · subst hx1; simp [diffVal, (one_ne_zero : (1 : K) ≠ 0)]
          · simp [diffVal, projMaskVal, hx0, hx1]
    · by_cases hu : u = none <;> by_cases hv : v = none <;>
        by_cases hu0 : u = some 0 <;> by_cases hv0 : v = some 0 <;>
        by_cases hu1 : u = some 1 <;> by_cases hv1 : v = some 1 <;>
        simp_all
  have hsplit : projU K * Dp - affU K * Da = (projU K - affU K) * Dp + affU K * (Dp - Da) := by
    rw [Matrix.sub_mul, Matrix.mul_sub]; abel
  have hterm : ∀ (a b : Option K → ℝ) (M : Matrix (Option K) (Option K) ℝ),
      Matrix.vecMulVec a b * M = Matrix.vecMulVec a (Mᵀ *ᵥ b) := fun a b M => by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  have htermL : ∀ (M : Matrix (Option K) (Option K) ℝ) (a b : Option K → ℝ),
      M * Matrix.vecMulVec a b = Matrix.vecMulVec (M *ᵥ a) b := fun M a b => by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
  have hDp_con : IsL2Contraction Dp := isL2Contraction_diagonal _ (abs_projMaskVal_le_one t)
  have hAff_con : IsL2Contraction (affU K) := isL2Contraction_affU hq
  have hrow_norm : dotProduct rowNone rowNone = 1 := by
    simp [dotProduct, rowNone]
  have hcol_norm : dotProduct colNone colNone ≤ 1 := by
    have h := isL2Contraction_projU hq rowNone
    have hcol_eq : projU K *ᵥ rowNone = colNone := by
      ext u
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, rowNone, colNone, ↓reduceIte,
        mul_one, reduceCtorEq, mul_zero, Finset.sum_const_zero, add_zero]
      exact (projU_isSymm hq).apply none u
    rw [hcol_eq, hrow_norm] at h; exact h
  have hcolR_norm : dotProduct colNoneRest colNoneRest ≤ 1 := by
    refine le_trans ?_ hcol_norm
    simp only [dotProduct, Fintype.sum_option, colNoneRest, colNone, ↓reduceIte, mul_zero,
      reduceCtorEq, zero_add]
    have hnn : 0 ≤ projU K none none * projU K none none := mul_self_nonneg _
    have hsym : ∀ x : K, projU K (some x) none = projU K none (some x) := fun x =>
      (projU_isSymm hq).apply none (some x)
    simp only [hsym]; linarith
  have hdiff_le : ∀ u, |diffVal u| ≤ 2 := fun u => by
    have h1 := abs_projMaskVal_le_one t u
    have h2 : |(match u with | none => (0 : ℝ) | some x => affMaskVal K t x)| ≤ 1 := by
      cases u with | none => simp | some x => exact abs_affMaskVal_le_one t x
    exact (abs_sub _ _).trans (by linarith)
  have hsingle_norm : ∀ (u : Option K) (c : ℝ),
      Real.sqrt (dotProduct (Pi.single u c) (Pi.single u c)) = |c| := fun u c => by
    rw [dotProduct, Finset.sum_eq_single u]
    · simp [Real.sqrt_mul_self_eq_abs]
    · intro k _ hku; simp [hku]
    · intro h; exact absurd (Finset.mem_univ u) h
  have hB1 : |Matrix.trace (L * Matrix.vecMulVec rowNone (Dpᵀ *ᵥ colNone) * R)| ≤ 1 := by
    refine (abs_trace_mul_vecMulVec_mul_le hL hR _ _).trans ?_
    rw [hrow_norm, Real.sqrt_one, one_mul, Matrix.diagonal_transpose]
    exact (Real.sqrt_le_sqrt ((hDp_con colNone).trans hcol_norm)).trans (by simp)
  have hB2 : |Matrix.trace (L * Matrix.vecMulVec colNoneRest (Dpᵀ *ᵥ rowNone) * R)| ≤ 1 := by
    refine (abs_trace_mul_vecMulVec_mul_le hL hR _ _).trans ?_
    rw [Matrix.diagonal_transpose]
    have h1 : Real.sqrt (dotProduct colNoneRest colNoneRest) ≤ 1 :=
      (Real.sqrt_le_sqrt hcolR_norm).trans (by simp)
    have h2 : Real.sqrt (dotProduct (Dp *ᵥ rowNone) (Dp *ᵥ rowNone)) ≤ 1 :=
      (Real.sqrt_le_sqrt ((hDp_con rowNone).trans (le_of_eq hrow_norm))).trans (by simp)
    nlinarith [Real.sqrt_nonneg (dotProduct colNoneRest colNoneRest),
      Real.sqrt_nonneg (dotProduct (Dp *ᵥ rowNone) (Dp *ᵥ rowNone))]
  have hB_pt : ∀ u : Option K,
      |Matrix.trace (L * Matrix.vecMulVec (affU K *ᵥ Pi.single u (diffVal u)) (Pi.single u 1) * R)|
        ≤ 2 := fun u => by
    refine (abs_trace_mul_vecMulVec_mul_le hL hR _ _).trans ?_
    rw [hsingle_norm u 1, abs_one, mul_one]
    exact (Real.sqrt_le_sqrt (hAff_con _)).trans (by rw [hsingle_norm]; exact hdiff_le u)
  have hstep_eq : projU K * Dp - affU K * Da =
      Matrix.vecMulVec rowNone (Dpᵀ *ᵥ colNone) +
      Matrix.vecMulVec colNoneRest (Dpᵀ *ᵥ rowNone) +
      (Matrix.vecMulVec (affU K *ᵥ Pi.single none (diffVal none)) (Pi.single none 1) +
       Matrix.vecMulVec (affU K *ᵥ Pi.single (some 0) (diffVal (some 0))) (Pi.single (some 0) 1) +
       Matrix.vecMulVec (affU K *ᵥ Pi.single (some 1) (diffVal (some 1)))
         (Pi.single (some 1) 1)) := by
    rw [hsplit, hUdiff, hDdiff, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hterm, hterm,
      htermL, htermL, htermL]
  rw [hstep_eq]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
  have htri := abs_add_le
    (Matrix.trace (L * Matrix.vecMulVec rowNone (Dpᵀ *ᵥ colNone) * R) +
      Matrix.trace (L * Matrix.vecMulVec colNoneRest (Dpᵀ *ᵥ rowNone) * R))
    (Matrix.trace (L * Matrix.vecMulVec (affU K *ᵥ Pi.single none (diffVal none))
        (Pi.single none 1) * R) +
      Matrix.trace (L * Matrix.vecMulVec (affU K *ᵥ Pi.single (some 0) (diffVal (some 0)))
        (Pi.single (some 0) 1) * R) +
      Matrix.trace (L * Matrix.vecMulVec (affU K *ᵥ Pi.single (some 1) (diffVal (some 1)))
        (Pi.single (some 1) 1) * R))
  have htri1 := abs_add_le
    (Matrix.trace (L * Matrix.vecMulVec rowNone (Dpᵀ *ᵥ colNone) * R))
    (Matrix.trace (L * Matrix.vecMulVec colNoneRest (Dpᵀ *ᵥ rowNone) * R))
  have htri2 := abs_add_le
    (Matrix.trace (L * Matrix.vecMulVec (affU K *ᵥ Pi.single none (diffVal none))
        (Pi.single none 1) * R) +
      Matrix.trace (L * Matrix.vecMulVec (affU K *ᵥ Pi.single (some 0) (diffVal (some 0)))
        (Pi.single (some 0) 1) * R))
    (Matrix.trace (L * Matrix.vecMulVec (affU K *ᵥ Pi.single (some 1) (diffVal (some 1)))
        (Pi.single (some 1) 1) * R))
  have htri3 := abs_add_le
    (Matrix.trace (L * Matrix.vecMulVec (affU K *ᵥ Pi.single none (diffVal none))
        (Pi.single none 1) * R))
    (Matrix.trace (L * Matrix.vecMulVec (affU K *ᵥ Pi.single (some 0) (diffVal (some 0)))
        (Pi.single (some 0) 1) * R))
  linarith [hB1, hB2, hB_pt none, hB_pt (some 0), hB_pt (some 1)]

/-- Telescoping product of `m` contractions: `|Tr(∏ A_i) - Tr(∏ B_i)| ≤ 8 * m`. -/
private lemma abs_trace_word_diff_le (hq : Fintype.card K % 4 = 1) (m : ℕ) (w : Fin m → Fin 3) :
    |Matrix.trace ((List.ofFn fun i : Fin m =>
        projU K * Matrix.diagonal (projMaskVal K (w i))).prod) -
      Matrix.trace ((List.ofFn fun i : Fin m => affU K * affMaskDiag K (w i)).prod)| ≤
      8 * (m : ℝ) := by
  suffices ht : ∀ (k : ℕ) (u : Fin k → Fin 3) (L R : Matrix (Option K) (Option K) ℝ),
      IsL2Contraction L → IsL2Contraction R →
      |Matrix.trace (L * (List.ofFn fun i : Fin k =>
          projU K * Matrix.diagonal (projMaskVal K (u i))).prod * R) -
        Matrix.trace (L * (List.ofFn fun i : Fin k =>
          affU K * affMaskDiag K (u i)).prod * R)| ≤ 8 * (k : ℝ) by
    simpa [Matrix.one_mul, Matrix.mul_one] using
      ht m w 1 1 isL2Contraction_one isL2Contraction_one
  intro k
  induction k with
  | zero => intro u L R _ _; simp
  | succ k ih =>
    intro u L R hL hR
    let a0 := projU K * Matrix.diagonal (projMaskVal K (u 0))
    let b0 := affU K * affMaskDiag K (u 0)
    let Pa := (List.ofFn fun i : Fin k => projU K * Matrix.diagonal (projMaskVal K (u i.succ))).prod
    let Pb := (List.ofFn fun i : Fin k => affU K * affMaskDiag K (u i.succ)).prod
    have ha0 : IsL2Contraction a0 :=
      isL2Contraction_mul (isL2Contraction_projU hq)
        (isL2Contraction_diagonal _ (abs_projMaskVal_le_one (u 0)))
    have hPb : IsL2Contraction Pb := by
      have hlist : ∀ (l : List (Matrix (Option K) (Option K) ℝ)),
          (∀ M ∈ l, IsL2Contraction M) → IsL2Contraction l.prod := fun l hl => by
        induction l with
        | nil => exact isL2Contraction_one
        | cons x xs ihxs =>
          exact isL2Contraction_mul (hl x (by simp)) (ihxs fun M hM => hl M (by simp [hM]))
      refine hlist _ fun M hM => ?_
      rw [List.mem_ofFn] at hM; rcases hM with ⟨i, rfl⟩
      exact isL2Contraction_mul (isL2Contraction_affU hq)
        (isL2Contraction_diagonal _ fun z => by
          cases z with | none => simp | some x => exact abs_affMaskVal_le_one (u i.succ) x)
    have h1 := ih (fun i => u i.succ) (L * a0) R (isL2Contraction_mul hL ha0) hR
    have h2 := abs_trace_step_diff_le hq (u 0) hL (isL2Contraction_mul hPb hR)
    have hdiff : Matrix.trace (L * (a0 * Pa) * R) - Matrix.trace (L * (b0 * Pb) * R) =
        (Matrix.trace ((L * a0) * Pa * R) - Matrix.trace ((L * a0) * Pb * R)) +
        Matrix.trace (L * (a0 - b0) * (Pb * R)) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]; simp only [Matrix.mul_assoc]; ring
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    change |Matrix.trace (L * (a0 * Pa) * R) - Matrix.trace (L * (b0 * Pb) * R)| ≤ _
    rw [hdiff]
    have htri := abs_add_le
      (Matrix.trace (L * a0 * Pa * R) - Matrix.trace (L * a0 * Pb * R))
      (Matrix.trace (L * (a0 - b0) * (Pb * R)))
    push_cast; linarith

/-- Matrix entry of a product of `k ≥ 1` affine masked operators as a path sum. -/
private lemma affWord_entry {k : ℕ} (hk : 1 ≤ k) (f : Fin k → Fin 3) (a b : Option K) :
    ((List.ofFn fun i : Fin k => affU K * affMaskDiag K (f i)).prod) a b =
      match a, b with
      | some x0, some xk =>
        (1 / Real.sqrt (Fintype.card K : ℝ)) ^ k *
          ∑ y : Fin (k - 1) → K,
            let pt : Fin (k + 1) → K := fun i =>
              if h0 : i.val = 0 then x0
              else if hk' : i.val = k then xk
              else y ⟨i.val - 1, by omega⟩
            ∏ i : Fin k,
              (quadraticChar K (pt ⟨i.val + 1, by omega⟩ - pt ⟨i.val, by omega⟩) : ℝ) *
                affMaskVal K (f i) (pt ⟨i.val + 1, by omega⟩)
      | _, _ => 0 := by
  induction k generalizing a b with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, Matrix.mul_one]
      cases a <;> cases b <;>
        simp [affU, affMaskDiag, Matrix.mul_diagonal, mul_assoc]
    · rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply, Fintype.sum_option]
      have hnone : (affU K * affMaskDiag K (f 0)) a none = 0 := by
        cases a <;> simp [affU, affMaskDiag, Matrix.mul_diagonal]
      rw [hnone, zero_mul, zero_add]
      cases a with
      | none =>
        exact Finset.sum_eq_zero fun z _ => by simp [affU, affMaskDiag, Matrix.mul_diagonal]
      | some x0 =>
        cases b with
        | none =>
          exact Finset.sum_eq_zero fun z _ => by
            rw [ih (by omega) (fun i => f i.succ) (some z) none, mul_zero]
        | some xk =>
          have hstep : ∀ z : K,
              (affU K * affMaskDiag K (f 0)) (some x0) (some z) =
                (1 / Real.sqrt (Fintype.card K : ℝ)) *
                  (quadraticChar K (z - x0) : ℝ) * affMaskVal K (f 0) z := fun z => by
            simp [affU, affMaskDiag, Matrix.mul_diagonal, mul_assoc]
          simp only [hstep, ih (by omega) (fun i => f i.succ) _ (some xk), Nat.add_sub_cancel]
          let e : (K × (Fin k → K)) ≃ (Fin (k + 1) → K) :=
            Fin.consEquiv (fun _ => K)
          have hrew : ∑ z : K,
              ((1 / Real.sqrt (Fintype.card K : ℝ)) * (quadraticChar K (z - x0) : ℝ) *
                affMaskVal K (f 0) z) *
              ((1 / Real.sqrt (Fintype.card K : ℝ)) ^ (k + 1) *
                ∑ y' : Fin k → K,
                  ∏ i : Fin (k + 1),
                    (quadraticChar K
                      ((if h0 : i.val + 1 = 0 then z
                        else if hk' : i.val + 1 = k + 1 then xk
                        else y' ⟨i.val, by omega⟩) -
                       (if h0 : i.val = 0 then z
                        else if hk' : i.val = k + 1 then xk
                        else y' ⟨i.val - 1, by omega⟩)) : ℝ) *
                    affMaskVal K (f i.succ)
                      (if h0 : i.val + 1 = 0 then z
                        else if hk' : i.val + 1 = k + 1 then xk
                        else y' ⟨i.val, by omega⟩)) =
              (1 / Real.sqrt (Fintype.card K : ℝ)) *
                (1 / Real.sqrt (Fintype.card K : ℝ)) ^ (k + 1) *
                ∑ p : K × (Fin k → K),
                  ((quadraticChar K (p.1 - x0) : ℝ) * affMaskVal K (f 0) p.1) *
                  ∏ i : Fin (k + 1),
                    (quadraticChar K
                      ((if h0 : i.val + 1 = 0 then p.1
                        else if hk' : i.val + 1 = k + 1 then xk
                        else p.2 ⟨i.val, by omega⟩) -
                       (if h0 : i.val = 0 then p.1
                        else if hk' : i.val = k + 1 then xk
                        else p.2 ⟨i.val - 1, by omega⟩)) : ℝ) *
                    affMaskVal K (f i.succ)
                      (if h0 : i.val + 1 = 0 then p.1
                        else if hk' : i.val + 1 = k + 1 then xk
                        else p.2 ⟨i.val, by omega⟩) := by
            rw [Fintype.sum_prod_type, Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => ?_
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y' _ => by ring
          refine hrew.trans ?_
          rw [← pow_succ']
          congr 1
          apply Fintype.sum_equiv e
          rintro ⟨z, y'⟩
          conv_rhs => rw [Fin.prod_univ_succ]
          refine congrArg₂ (· * ·) (by simp [e]) (Finset.prod_congr rfl fun i _ => ?_)
          have hsucc : i.succ.val = i.val + 1 := rfl
          have hpt_next :
              (if h0 : i.val + 1 = 0 then z
               else if hk' : i.val + 1 = k + 1 then xk
               else y' ⟨i.val, by omega⟩) =
              (if h0 : i.succ.val + 1 = 0 then x0
               else if hk' : i.succ.val + 1 = k + 1 + 1 then xk
               else e (z, y') ⟨i.succ.val, by omega⟩) := by
            split_ifs
            all_goals first
              | contradiction
              | omega
              | rfl
          have hpt_prev :
              (if h0 : i.val = 0 then z
               else if hk' : i.val = k + 1 then xk
               else y' ⟨i.val - 1, by omega⟩) =
              (if h0 : i.succ.val = 0 then x0
               else if hk' : i.succ.val = k + 1 + 1 then xk
               else e (z, y') ⟨i.succ.val - 1, by omega⟩) := by
            split_ifs
            all_goals first
              | contradiction
              | omega
              | (have hidx : (⟨i.succ.val - 1, by omega⟩ : Fin (k + 1)) = 0 :=
                    Fin.ext (by dsimp [Fin.succ]; omega)
                 simp only [e, Fin.consEquiv_apply, hidx, Fin.cons_zero])
              | (have hidx : (⟨i.succ.val - 1, by omega⟩ : Fin (k + 1)) =
                    (⟨i.val - 1, by omega⟩ : Fin k).succ :=
                    Fin.ext (by dsimp [Fin.succ]; omega)
                 simp only [e, Fin.consEquiv_apply, hidx, Fin.cons_succ])
          rw [hpt_next, hpt_prev]

/-- Express the trace of a product of `m ≥ 1` affine masked operators as the necklace sum. -/
private lemma trace_affWord_eq_necklace {m : ℕ} (hm : 1 ≤ m) (w : Fin m → Fin 3) :
    Matrix.trace ((List.ofFn fun i : Fin m => affU K * affMaskDiag K (w i)).prod) =
      (1 / Real.sqrt (Fintype.card K : ℝ)) ^ m *
        ∑ x : Fin m → K,
          ∏ i : Fin m,
            affMaskVal K (w i) (x i) *
              (quadraticChar K
                (x ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)⟩ -
                  x i) : ℝ) := by
  rw [Matrix.trace, Fintype.sum_option]
  simp only [Matrix.diag]
  have hnone : ((List.ofFn fun i : Fin m => affU K * affMaskDiag K (w i)).prod) none none = 0 := by
    rw [affWord_entry hm w none none]
  rw [hnone, zero_add]
  simp only [affWord_entry hm w (some _) (some _), ← Finset.mul_sum]
  congr 1
  let e : (K × (Fin (m - 1) → K)) ≃ (Fin m → K) :=
    { toFun := fun ⟨x0, y⟩ i => if h : i.val = m - 1 then x0 else y ⟨i.val, by omega⟩
      invFun := fun x => (x ⟨m - 1, by omega⟩, fun j => x ⟨j.val, by omega⟩)
      left_inv := fun ⟨x0, y⟩ => by
        ext
        · simp
        · rename_i j; simp [show j.val ≠ m - 1 by omega]
      right_inv := fun x => by
        ext i; by_cases h : i.val = m - 1
        · simp only [h, ↓reduceDIte]; congr 1; exact Fin.ext h.symm
        · simp [h] }
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ fun ⟨x0, y⟩ => ?_
  dsimp only
  let pt : Fin (m + 1) → K := fun i =>
    if h0 : i.val = 0 then x0 else if hm' : i.val = m then x0 else y ⟨i.val - 1, by omega⟩
  have hpt_eq : ∀ i : Fin m, pt ⟨i.val + 1, by omega⟩ = e (x0, y) i := fun i => by
    dsimp only [pt, e, Equiv.coe_fn_mk]
    have h0 : i.val + 1 ≠ 0 := by omega
    by_cases hlast : i.val = m - 1
    · rw [dite_eq_right h0, dite_eq_left (by omega), dite_eq_left hlast]
    · rw [dite_eq_right h0, dite_eq_right (by omega), dite_eq_right hlast]
      simp only [Nat.add_sub_cancel]
  have hpt_prev : ∀ i : Fin m,
      pt ⟨i.val, by omega⟩ = e (x0, y) ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩ := fun i => by
    dsimp only [pt, e]
    by_cases h0 : i.val = 0
    · simp [h0, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
    · have hm' : i.val ≠ m := by omega
      have hmod : (i.val + m - 1) % m = i.val - 1 := by
        rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      simp [h0, hm', hmod, show i.val - 1 ≠ m - 1 by omega]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, mul_comm]
  congr 1
  · exact Finset.prod_congr rfl fun i _ => by
      change affMaskVal K (w i) (pt ⟨i.val + 1, by omega⟩) = _
      rw [hpt_eq i]
  · let cyc : Fin m ≃ Fin m :=
      { toFun := fun i => ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
        invFun := fun i => ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
        left_inv := fun i => by
          ext; dsimp only
          by_cases h : i.val + 1 < m
          · rw [Nat.mod_eq_of_lt h, show i.val + 1 + m - 1 = i.val + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
          · have hi : i.val + 1 = m := by omega
            rw [hi, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        right_inv := fun i => by
          ext; dsimp only
          by_cases h0 : i.val = 0
          · rw [h0, zero_add, Nat.mod_eq_of_lt (show m - 1 < m by omega),
              show m - 1 + 1 = m by omega, Nat.mod_self]
          · rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (show i.val - 1 < m by omega),
              show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt] }
    refine (Fintype.prod_equiv cyc _ _ fun i => ?_).symm
    congr 1; congr 1
    change _ = pt ⟨(cyc i).val + 1, by omega⟩ - pt ⟨(cyc i).val, by omega⟩
    rw [hpt_eq (cyc i), hpt_prev (cyc i)]
    have hinv : (⟨((cyc i).val + m - 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i :=
      cyc.left_inv i
    rw [hinv]; rfl

/-- Even Chebyshev polynomials satisfy `T_{2r}(y) = T_{2r}(|y|)`. -/
private lemma chebyshev_T_even_abs (r : ℕ) (y : ℝ) :
    (Polynomial.Chebyshev.T ℝ (2 * r)).eval y = (Polynomial.Chebyshev.T ℝ (2 * r)).eval |y| := by
  have hparity : ∀ m : ℕ, (Polynomial.Chebyshev.T ℝ m).eval (-y) =
      (-1 : ℝ) ^ m * (Polynomial.Chebyshev.T ℝ m).eval y := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      match m with
      | 0 => simp [Polynomial.Chebyshev.T_zero]
      | 1 => simp [Polynomial.Chebyshev.T_one]
      | m + 2 =>
        rw [show ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 by push_cast; rfl,
          Polynomial.Chebyshev.T_add_two]
        have h1 : ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) := by push_cast; rfl
        simp only [h1, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
          Polynomial.eval_X, ih (m + 1) (by omega), ih m (by omega), pow_succ]
        ring
  rcases le_or_gt 0 y with h0 | h0
  · rw [abs_of_nonneg h0]
  · rw [abs_of_neg h0]
    have h2r := hparity (2 * r)
    have hcast : ((2 * r : ℕ) : ℤ) = 2 * (r : ℤ) := by push_cast; rfl
    have hone : ((-1 : ℝ) ^ 2) ^ r = 1 := by norm_num
    rw [hcast, pow_mul, hone, one_mul] at h2r
    exact h2r.symm

/-- Statement type of Theorem 2.1 (`thm:neck`) at `a = 2`. -/
@[expose] def NecklaceAtTwo : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      Fintype.card K % 4 = 1 →
    ∀ (B : Finset K), B.card ≤ 2 →
    ∀ (k : ℕ) (hk : 1 ≤ k) (Z : Fin k → Finset K),
      (∀ i, (Z i).Nonempty ∧ Z i ⊆ B) →
      |∑ x : Fin k → K,
          ∏ i : Fin k,
            (∏ z ∈ Z i, (quadraticChar K (x i - z) : ℝ)) *
              (quadraticChar K
                (x ⟨(i.val + 1) % k,
                  Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)⟩ -
                  x i) : ℝ)| ≤
        C * ((2 + 1 : ℝ) ^ (k - 2)) * (Fintype.card K : ℝ) ^ (((k : ℝ) + 1) / 2)

/-- Expand `M^m` as a sum over `3^m` masked words and bound `Tr(M^m)` from `NecklaceAtTwo`. -/
private lemma trace_transferM_pow_le {Cn : ℝ} (hCn_pos : 0 < Cn)
    (hCn : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K], Fintype.card K % 4 = 1 →
      ∀ (B : Finset K), B.card ≤ 2 → ∀ (k : ℕ) (hk : 1 ≤ k) (Z : Fin k → Finset K),
      (∀ i, (Z i).Nonempty ∧ Z i ⊆ B) →
      |∑ x : Fin k → K, ∏ i : Fin k, (∏ z ∈ Z i, (quadraticChar K (x i - z) : ℝ)) *
        (quadraticChar K (x ⟨(i.val + 1) % k,
          Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)⟩ - x i) : ℝ)| ≤
        Cn * ((2 + 1 : ℝ) ^ (k - 2)) * (Fintype.card K : ℝ) ^ (((k : ℝ) + 1) / 2))
    (K : Type) [Field K] [Fintype K] [DecidableEq K] (hq : Fintype.card K % 4 = 1)
    {m : ℕ} (hm : 1 ≤ m) :
    Matrix.trace (transferM K ^ m) ≤
      (3 : ℝ) ^ m * (Cn * (3 : ℝ) ^ (m - 2) * Real.sqrt (Fintype.card K : ℝ) + 8 * (m : ℝ)) := by
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  have hM_expand : transferM K ^ m =
      ∑ w : Fin m → Fin 3,
        (List.ofFn fun i : Fin m => projU K * Matrix.diagonal (projMaskVal K (w i))).prod := by
    have h1 : transferM K = ∑ t : Fin 3, projU K * Matrix.diagonal (projMaskVal K t) := by
      rw [transferM, four_localProj_sub_one_eq_sum, Matrix.mul_sum]
    rw [h1]; clear h1 hm
    induction m with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ih, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 3) _ _ fun ⟨t, w⟩ => ?_
      rw [List.ofFn_succ, List.prod_cons]; simp
  have hword : ∀ w : Fin m → Fin 3,
      |Matrix.trace ((List.ofFn fun i : Fin m =>
          projU K * Matrix.diagonal (projMaskVal K (w i))).prod)| ≤
        Cn * (3 : ℝ) ^ (m - 2) * Real.sqrt (Fintype.card K : ℝ) + 8 * (m : ℝ) := by
    intro w
    have hdiff := abs_trace_word_diff_le hq m w
    have hneck_w := hCn K hq {0, 1} (by simp) m hm
      (fun i => maskFinset K (w i))
      (fun i => by generalize hwi : w i = t; fin_cases t <;> simp [maskFinset])
    have haff_le : |Matrix.trace ((List.ofFn fun i : Fin m => affU K * affMaskDiag K (w i)).prod)| ≤
        Cn * (3 : ℝ) ^ (m - 2) * Real.sqrt (Fintype.card K : ℝ) := by
      rw [trace_affWord_eq_necklace hm w, abs_mul, abs_of_nonneg (pow_nonneg (by positivity) m)]
      have hprod := mul_le_mul_of_nonneg_left hneck_w
        (pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt (Fintype.card K : ℝ)) m)
      refine hprod.trans_eq ?_
      have hrpow : (Fintype.card K : ℝ) ^ (((m : ℝ) + 1) / 2) =
          (Real.sqrt (Fintype.card K : ℝ)) ^ m * Real.sqrt (Fintype.card K : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le,
          ← Real.rpow_add hq_pos]
        congr 1; ring
      rw [hrpow, show (2 + 1 : ℝ) = 3 by norm_num, one_div_pow]
      have hne : Real.sqrt (Fintype.card K : ℝ) ^ m ≠ 0 :=
        pow_ne_zero m (ne_of_gt (Real.sqrt_pos.mpr hq_pos))
      field_simp [hne]
    have htri := abs_sub_abs_le_abs_sub
      (Matrix.trace ((List.ofFn fun i : Fin m =>
          projU K * Matrix.diagonal (projMaskVal K (w i))).prod))
      (Matrix.trace ((List.ofFn fun i : Fin m => affU K * affMaskDiag K (w i)).prod))
    linarith [hCn_pos]
  refine (le_abs_self _).trans ?_
  rw [hM_expand, Matrix.trace_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ w : Fin m → Fin 3,
        |Matrix.trace ((List.ofFn fun i : Fin m =>
            projU K * Matrix.diagonal (projMaskVal K (w i))).prod)|
      ≤ ∑ _w : Fin m → Fin 3,
          (Cn * (3 : ℝ) ^ (m - 2) * Real.sqrt (Fintype.card K : ℝ) + 8 * (m : ℝ)) :=
        Finset.sum_le_sum fun w _ => hword w
    _ = (3 : ℝ) ^ m * (Cn * (3 : ℝ) ^ (m - 2) * Real.sqrt (Fintype.card K : ℝ) + 8 * (m : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Proposition 4.1 (`prop:out`): assuming `NecklaceAtTwo`,
for every `h ∈ (√3/2, 1]`, there exists `C_h > 0` such that for all `q ≡ 1 (mod 4)`,
`#{j : |λ_j| ≥ h} ≤ C_h * q^(1 - arcosh(2h/√3) / (3 log 3))`. -/
theorem outlier_count_bound (hneck : NecklaceAtTwo) {h : ℝ}
    (hh1 : Real.sqrt 3 / 2 < h) (hh2 : h ≤ 1) :
    ∃ Ch : ℝ, 0 < Ch ∧
      ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (hq : Fintype.card K % 4 = 1),
        ((Finset.univ.filter fun j : localSet K =>
            h ≤ |(localX_isHermitian hq).eigenvalues j|).card : ℝ) ≤
          Ch * (Fintype.card K : ℝ) ^
            (1 - Real.arcosh (2 * h / Real.sqrt 3) / (3 * Real.log 3)) := by
  rcases hneck with ⟨Cn, hCn_pos, hCn⟩
  set θ : ℝ := Real.arcosh (2 * h / Real.sqrt 3)
  have hratio : 1 < 2 * h / Real.sqrt 3 := by
    rw [one_lt_div (Real.sqrt_pos.mpr (by norm_num))]; linarith
  have hθ_pos : 0 < θ := Real.arcosh_pos hratio
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let δ : ℝ := θ / (3 * Real.log 3)
  let C0 : ℝ := 2 * (1 + Cn + 16) * Real.exp (2 * θ)
  let Ch : ℝ := max C0 (729 : ℝ)
  refine ⟨Ch, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro K _ _ _ hq
  set q : ℕ := Fintype.card K
  have hq5 : 5 ≤ q := card_ge_five_of_card_mod_four hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  by_cases hq_small : q < 729
  · have hδ_lt1 : δ < 1 := by
      have hlt : 2 * h / Real.sqrt 3 < Real.cosh (3 * Real.log 3) := by
        have h1 : 2 * h / Real.sqrt 3 ≤ 2 := by
          rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
          have : (1 : ℝ) ≤ Real.sqrt 3 := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
          nlinarith
        have h2 : (2 : ℝ) < Real.cosh (3 * Real.log 3) := by
          rw [Real.cosh_eq, Real.exp_neg,
            show (3 : ℝ) * Real.log 3 = Real.log (3 ^ 3) by rw [Real.log_pow]; ring,
            Real.exp_log (by norm_num)]
          norm_num
        linarith
      exact (div_lt_one (by positivity)).mpr
        (((Real.arcosh_lt_arcosh (by linarith) (by linarith)).mpr hlt).trans_eq
          (Real.arcosh_cosh (by positivity)))
    have hcard_le : ((Finset.univ.filter fun j : localSet K =>
        h ≤ |(localX_isHermitian hq).eigenvalues j|).card : ℝ) ≤ (q : ℝ) := by
      have h1 : (Finset.univ.filter fun j : localSet K =>
          h ≤ |(localX_isHermitian hq).eigenvalues j|).card ≤ (localSet K).card := by
        calc (Finset.univ.filter fun j : localSet K =>
              h ≤ |(localX_isHermitian hq).eigenvalues j|).card
            ≤ (Finset.univ : Finset (localSet K)).card := Finset.card_filter_le _ _
          _ = (localSet K).card := by simp
      have := four_mul_card_localSet hq
      exact_mod_cast h1.trans (by omega : (localSet K).card ≤ q)
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ (1 - δ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ q)) (by linarith)
    calc _ ≤ (q : ℝ) := hcard_le
      _ ≤ 729 := by exact_mod_cast le_of_lt hq_small
      _ ≤ Ch := le_max_right _ _
      _ ≤ Ch * (q : ℝ) ^ (1 - δ) := le_mul_of_one_le_right (by positivity) hq_ge1
  · push Not at hq_small
    set x : ℝ := Real.log (q : ℝ) / (6 * Real.log 3)
    have hx_ge1 : 1 ≤ x := by
      rw [le_div_iff₀ (by positivity), one_mul,
        show 6 * Real.log 3 = Real.log (3 ^ 6) by rw [Real.log_pow]; ring]
      exact Real.log_le_log (by norm_num) (by norm_num; exact_mod_cast hq_small)
    set r : ℕ := Nat.floor x
    have hr_ge1 : 1 ≤ r :=
      Nat.one_le_iff_ne_zero.mpr fun h0 => by linarith [Nat.floor_eq_zero.mp h0]
    have hr_le : (r : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hr_gt : x - 1 < (r : ℝ) := Nat.sub_one_lt_floor x
    let m : ℕ := 2 * r
    have hm_cast : ((m : ℕ) : ℤ) = 2 * (r : ℤ) := by push_cast [m]; rfl
    have hTrM_le := trace_transferM_pow_le hCn_pos hCn K hq (m := m) (by omega)
    have hcheb := chebyshev_trace_M_pow hq hq5 r
    have hsum_pos : ∀ j : localSet K,
        0 ≤ 1 + (Polynomial.Chebyshev.T ℝ m).eval
          (2 * (localX_isHermitian hq).eigenvalues j / Real.sqrt 3) := fun j => by
      set y := 2 * (localX_isHermitian hq).eigenvalues j / Real.sqrt 3
      by_cases hy : |y| ≤ 1
      · linarith [(abs_le.mp (abs_chebyshev_T_eval_le_one m (abs_le.mp hy).1 (abs_le.mp hy).2)).1]
      · push Not at hy
        rw [hm_cast, chebyshev_T_even_abs r y, ← hm_cast, ← Real.cosh_arcosh hy.le,
          chebyshev_T_eval_cosh]
        linarith [Real.one_le_cosh ((m : ℕ) * Real.arcosh |y|)]
    have houtlier_lb : ∀ j : localSet K, h ≤ |(localX_isHermitian hq).eigenvalues j| →
        (1 / 2 : ℝ) * Real.exp ((m : ℝ) * θ) ≤
          1 + (Polynomial.Chebyshev.T ℝ m).eval
            (2 * (localX_isHermitian hq).eigenvalues j / Real.sqrt 3) := fun j hj => by
      set y := 2 * (localX_isHermitian hq).eigenvalues j / Real.sqrt 3
      have hy_ge : Real.cosh θ ≤ |y| := by
        rw [Real.cosh_arcosh hratio.le,
          show |y| = 2 * |(localX_isHermitian hq).eigenvalues j| / Real.sqrt 3 by
            simp [y, abs_div, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))]]
        exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      rw [hm_cast, chebyshev_T_even_abs r y, ← hm_cast]
      linarith [chebyshev_T_eval_ge_half_exp m hθ_pos.le hy_ge]
    set bad := Finset.univ.filter fun j : localSet K =>
      h ≤ |(localX_isHermitian hq).eigenvalues j|
    have hsum_ge : (bad.card : ℝ) * ((1 / 2 : ℝ) * Real.exp ((m : ℝ) * θ)) ≤
        ∑ j : localSet K, (1 + (Polynomial.Chebyshev.T ℝ m).eval
          (2 * (localX_isHermitian hq).eigenvalues j / Real.sqrt 3)) := by
      calc (bad.card : ℝ) * ((1 / 2 : ℝ) * Real.exp ((m : ℝ) * θ))
          = ∑ _j ∈ bad, ((1 / 2 : ℝ) * Real.exp ((m : ℝ) * θ)) := by simp
        _ ≤ ∑ j ∈ bad, (1 + (Polynomial.Chebyshev.T ℝ m).eval
              (2 * (localX_isHermitian hq).eigenvalues j / Real.sqrt 3)) :=
            Finset.sum_le_sum fun j hj => houtlier_lb j (Finset.mem_filter.mp hj).2
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun j _ _ => hsum_pos j)
    have hpow3r : (3 : ℝ) ^ (3 * r) ≤ Real.sqrt (q : ℝ) := by
      have hlog : (3 * r : ℝ) * Real.log 3 ≤ Real.log (Real.sqrt (q : ℝ)) := by
        rw [Real.log_sqrt hq_pos.le]
        linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 6 * Real.log 3)).mp hr_le]
      rw [show (3 : ℝ) ^ (3 * r) = Real.exp ((3 * r : ℝ) * Real.log 3) by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; push_cast; ring_nf]
      exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log (Real.sqrt_pos.mpr hq_pos))
    have hsum_le : ∑ j : localSet K, (1 + (Polynomial.Chebyshev.T ℝ m).eval
        (2 * (localX_isHermitian hq).eigenvalues j / Real.sqrt 3)) ≤ (1 + Cn + 16) * (q : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        nsmul_eq_mul, mul_one]
      have hN_le_q : ((localSet K).card : ℝ) ≤ (q : ℝ) := by
        have := four_mul_card_localSet hq; exact_mod_cast (by omega : (localSet K).card ≤ q)
      have h3r_pos : (0 : ℝ) < 2 * (3 : ℝ) ^ r := by positivity
      have hT_le : ∑ j : localSet K, (Polynomial.Chebyshev.T ℝ m).eval
          (2 * (localX_isHermitian hq).eigenvalues j / Real.sqrt 3) ≤ (Cn + 16) * (q : ℝ) := by
        rw [← mul_le_mul_iff_right₀ h3r_pos]
        have h1 : 2 * (3 : ℝ) ^ r * ∑ j : localSet K, (Polynomial.Chebyshev.T ℝ m).eval
            (2 * (localX_isHermitian hq).eigenvalues j / Real.sqrt 3) ≤
            Matrix.trace (transferM K ^ m) := by
          rw [hm_cast]; linarith [hcheb, Nat.cast_nonneg (α := ℝ) (localSet K).card]
        refine h1.trans (hTrM_le.trans ?_)
        have h3m_le : (3 : ℝ) ^ (m - 2) ≤ (3 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
        have h3pow : (3 : ℝ) ^ m * (3 : ℝ) ^ m = (3 : ℝ) ^ r * (3 : ℝ) ^ (3 * r) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        have hm_le : (m : ℝ) ≤ (3 : ℝ) ^ m := by
          have hnat : m ≤ 3 ^ m := le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 3))
          exact_mod_cast hnat
        have hterm1 : (3 : ℝ) ^ m * (Cn * (3 : ℝ) ^ (m - 2) * Real.sqrt (q : ℝ)) ≤
            2 * (3 : ℝ) ^ r * (Cn * (q : ℝ)) := by
          calc (3 : ℝ) ^ m * (Cn * (3 : ℝ) ^ (m - 2) * Real.sqrt (q : ℝ))
              ≤ Cn * ((3 : ℝ) ^ m * (3 : ℝ) ^ m) * Real.sqrt (q : ℝ) := by
                have := mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3m_le hCn_pos.le)
                    (Real.sqrt_nonneg (q : ℝ))) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) m)
                linarith
            _ = Cn * (3 : ℝ) ^ r * ((3 : ℝ) ^ (3 * r) * Real.sqrt (q : ℝ)) := by rw [h3pow]; ring
            _ ≤ Cn * (3 : ℝ) ^ r * (q : ℝ) := by
                have := mul_le_mul_of_nonneg_right hpow3r (Real.sqrt_nonneg (q : ℝ))
                rw [Real.mul_self_sqrt hq_pos.le] at this
                exact mul_le_mul_of_nonneg_left this (by positivity)
            _ ≤ 2 * (3 : ℝ) ^ r * (Cn * (q : ℝ)) := by
                have hnn : 0 ≤ Cn * (3 : ℝ) ^ r * (q : ℝ) := by positivity
                linarith
        have hterm2 : (3 : ℝ) ^ m * (8 * (m : ℝ)) ≤ 2 * (3 : ℝ) ^ r * (16 * (q : ℝ)) := by
          calc (3 : ℝ) ^ m * (8 * (m : ℝ))
              ≤ 8 * ((3 : ℝ) ^ m * (3 : ℝ) ^ m) := by
                  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) m]
            _ = 8 * (3 : ℝ) ^ r * (3 : ℝ) ^ (3 * r) := by rw [h3pow]; ring
            _ ≤ 8 * (3 : ℝ) ^ r * (q : ℝ) := by
                have hsq_le : Real.sqrt (q : ℝ) ≤ (q : ℝ) := by
                  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
                  exact Real.sqrt_le_iff.mpr ⟨hq_pos.le, by nlinarith⟩
                exact mul_le_mul_of_nonneg_left (hpow3r.trans hsq_le) (by positivity)
            _ ≤ 2 * (3 : ℝ) ^ r * (16 * (q : ℝ)) := by
                have hnn : 0 ≤ (3 : ℝ) ^ r * (q : ℝ) := by positivity
                linarith
        linarith
      linarith
    have hexp_ge : Real.exp (-2 * θ) * (q : ℝ) ^ δ ≤ Real.exp ((m : ℝ) * θ) := by
      rw [Real.rpow_def_of_pos hq_pos, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hm_gt : Real.log (q : ℝ) / (3 * Real.log 3) - 2 < (m : ℝ) := by
        have : (m : ℝ) = 2 * (r : ℝ) := by push_cast [m]; ring
        have hx2 : 2 * x = Real.log (q : ℝ) / (3 * Real.log 3) := by simp [x]; ring
        linarith
      have h1 : Real.log (q : ℝ) * δ = (Real.log (q : ℝ) / (3 * Real.log 3)) * θ := by
        simp [δ]; ring
      nlinarith
    have hq_split : (q : ℝ) = (q : ℝ) ^ (1 - δ) * (q : ℝ) ^ δ := by
      rw [← Real.rpow_add hq_pos, sub_add_cancel, Real.rpow_one]
    have hle1 : (bad.card : ℝ) * ((1 / 2 : ℝ) * (Real.exp (-2 * θ) * (q : ℝ) ^ δ)) ≤
        C0 * (q : ℝ) ^ (1 - δ) * ((1 / 2 : ℝ) * (Real.exp (-2 * θ) * (q : ℝ) ^ δ)) := by
      have he : Real.exp (2 * θ) * Real.exp (-2 * θ) = 1 := by
        rw [← Real.exp_add, show 2 * θ + -2 * θ = 0 by ring, Real.exp_zero]
      have hrew : (1 + Cn + 16) * (q : ℝ) =
          C0 * (q : ℝ) ^ (1 - δ) * ((1 / 2 : ℝ) * (Real.exp (-2 * θ) * (q : ℝ) ^ δ)) := by
        conv_lhs => rw [hq_split]
        simp only [C0]
        calc (1 + Cn + 16) * ((q : ℝ) ^ (1 - δ) * (q : ℝ) ^ δ)
            = (1 + Cn + 16) * (Real.exp (2 * θ) * Real.exp (-2 * θ)) *
                ((q : ℝ) ^ (1 - δ) * (q : ℝ) ^ δ) := by rw [he, mul_one]
          _ = _ := by ring
      rw [← hrew]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_ge (by norm_num))
        (Nat.cast_nonneg _)).trans (hsum_ge.trans hsum_le)
    have hfinal := le_of_mul_le_mul_right hle1
      (by positivity : 0 < (1 / 2 : ℝ) * (Real.exp (-2 * θ) * (q : ℝ) ^ δ))
    exact hfinal.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hq_pos.le _))

end OutlierBound

end Paley.Spectral

end
