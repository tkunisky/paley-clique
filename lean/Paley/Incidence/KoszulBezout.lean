/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Defs

import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Two-Variable Affine and Bihomogeneous Bézout Bounds via Koszul Sequences

Proves both elementary Bézout dimension bounds over an arbitrary field `M` (including imperfect
fields of characteristic `p` such as `L = K(X)`) with zero scheme theory:
- `finite_quot_of_isRelPrime`: `M[x, y] / (F, G)` is finite-dimensional over `M` whenever
 `F, G ∈ M[x, y]` are relatively prime (via `Polynomial.resultant` and Gauss's lemma).
- `bezout_affine_finrank_le`: `Module.finrank M (M[x, y] / (F, G)) ≤ F.totalDegree * G.totalDegree`
 via the exact homogeneous Koszul sequence in `M[x, y, z]`.
- `bezout_bihomog_finrank_le`: `finrank M (M[x, y] / (F, G)) ≤ deg₀ F * deg₁ G + deg₁ F * deg₀ G`
 via the exact bihomogeneous Koszul sequence in `M[x_0, x_1, y_0, y_1]`.
-/

open scoped nonZeroDivisors

public section

namespace Paley.Incidence

section ResultantFiniteDim

variable {M : Type*} [Field M]

/-- If `f, g ∈ (M[X])[Y]` are nonzero and relatively prime in the UFD `(M[X])[Y]`, then their
resultant in `M[X]` is nonzero and lies in `Ideal.span {f, g}` (as a constant polynomial in `Y`). -/
private lemma exists_nonzero_const_mem_ideal_span {f g : Polynomial (Polynomial M)}
    (hf : f ≠ 0) (hg : g ≠ 0) (hrel : IsRelPrime f g) :
    ∃ r : Polynomial M, r ≠ 0 ∧
      Polynomial.C r ∈ Ideal.span ({f, g} : Set (Polynomial (Polynomial M))) := by
  classical
  by_cases hf0 : f.natDegree = 0
  · refine ⟨f.coeff 0, ?_, ?_⟩
    · intro h0
      exact hf (by rw [Polynomial.eq_C_of_natDegree_eq_zero hf0, h0, map_zero])
    · rw [← Polynomial.eq_C_of_natDegree_eq_zero hf0]
      exact Ideal.subset_span (Set.mem_insert f _)
  by_cases hg0 : g.natDegree = 0
  · refine ⟨g.coeff 0, ?_, ?_⟩
    · intro h0
      exact hg (by rw [Polynomial.eq_C_of_natDegree_eq_zero hg0, h0, map_zero])
    · rw [← Polynomial.eq_C_of_natDegree_eq_zero hg0]
      exact Ideal.subset_span (Set.mem_insert_of_mem f (Set.mem_singleton g))
  let R := Polynomial M
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  have hι_inj : Function.Injective ι := IsFractionRing.injective R K
  let fK : Polynomial K := f.map ι
  let gK : Polynomial K := g.map ι
  have hfK_ne : fK ≠ 0 := by
    intro h0
    apply hf
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro n
    apply hι_inj
    have := congrArg (fun p : Polynomial K => p.coeff n) h0
    simpa [fK] using this
  have hcopK : IsCoprime fK gK := by
    let d : Polynomial K := EuclideanDomain.gcd fK gK
    have hd_ne : d ≠ 0 := by
      intro h0
      have hdvd : d ∣ fK := EuclideanDomain.gcd_dvd_left fK gK
      rw [h0, zero_dvd_iff] at hdvd
      exact hfK_ne hdvd
    let pInt : Polynomial R := IsLocalization.integerNormalization R⁰ d
    let q : Polynomial R := pInt.primPart
    have hq_prim : q.IsPrimitive := pInt.isPrimitive_primPart
    have hpInt_ne : pInt ≠ 0 := by
      intro h0
      exact hd_ne ((IsFractionRing.integerNormalization_eq_zero_iff (K := K)).mp h0)
    have hcont_ne : pInt.content ≠ 0 := mt Polynomial.content_eq_zero_iff.mp hpInt_ne
    obtain ⟨c, hc_mem, hc_eq⟩ := IsLocalization.integerNormalization_spec R⁰ d
    have hc_ne : (c : R) ≠ 0 := nonZeroDivisors.ne_zero hc_mem
    have hq_dvd_d : q.map ι ∣ d := by
      have hmap : pInt.map ι = Polynomial.C (ι pInt.content) * q.map ι := by
        conv_lhs => rw [pInt.eq_C_content_mul_primPart]
        rw [Polynomial.map_mul, Polynomial.map_C]
      have hcd : Polynomial.C (ι c) * d = pInt.map ι := by
        have := hc_eq.symm
        rwa [Algebra.smul_def, Polynomial.algebraMap_apply] at this
      have hcK_ne : ι c ≠ 0 := fun h0 => hc_ne (hι_inj (by simpa using h0))
      refine ⟨Polynomial.C ((ι c)⁻¹ * ι pInt.content), ?_⟩
      have h1 : Polynomial.C (ι c) * (q.map ι * Polynomial.C ((ι c)⁻¹ * ι pInt.content)) =
          Polynomial.C (ι c) * d := by
        rw [hcd, hmap]
        calc Polynomial.C (ι c) * (q.map ι * Polynomial.C ((ι c)⁻¹ * ι pInt.content))
            = (Polynomial.C (ι c) * Polynomial.C (ι c)⁻¹) *
                (Polynomial.C (ι pInt.content) * q.map ι) := by
              rw [map_mul]; ring
          _ = Polynomial.C (ι pInt.content) * q.map ι := by
              rw [← map_mul, mul_inv_cancel₀ hcK_ne, map_one, one_mul]
      exact (mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hcK_ne) h1).symm
    have hq_dvd_f : q ∣ f :=
      hq_prim.dvd_of_fraction_map_dvd_fraction_map
        (dvd_trans hq_dvd_d (EuclideanDomain.gcd_dvd_left fK gK))
    have hq_dvd_g : q ∣ g :=
      hq_prim.dvd_of_fraction_map_dvd_fraction_map
        (dvd_trans hq_dvd_d (EuclideanDomain.gcd_dvd_right fK gK))
    have hq_unit : IsUnit q := hrel hq_dvd_f hq_dvd_g
    have hd_unit : IsUnit d :=
      Polynomial.isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart hd_ne hq_unit
    rcases hd_unit with ⟨u, hu⟩
    refine ⟨(↑u⁻¹ : Polynomial K) * EuclideanDomain.gcdA fK gK,
      (↑u⁻¹ : Polynomial K) * EuclideanDomain.gcdB fK gK, ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab fK gK
    calc (↑u⁻¹ : Polynomial K) * EuclideanDomain.gcdA fK gK * fK +
          (↑u⁻¹ : Polynomial K) * EuclideanDomain.gcdB fK gK * gK
        = (↑u⁻¹ : Polynomial K) * (fK * EuclideanDomain.gcdA fK gK +
            gK * EuclideanDomain.gcdB fK gK) := by ring
      _ = (↑u⁻¹ : Polynomial K) * d := by rw [← hbez]
      _ = (↑u⁻¹ : Polynomial K) * (u : Polynomial K) := by rw [← hu]
      _ = 1 := u.inv_mul
  -- Now resultant `f.resultant g` is nonzero in `R` and `C (f.resultant g) ∈ Ideal.span {f, g}`
  have hresK_ne : fK.resultant gK ≠ 0 := Polynomial.resultant_ne_zero fK gK hcopK
  have hdeg_f : fK.natDegree = f.natDegree := Polynomial.natDegree_map_eq_of_injective hι_inj f
  have hdeg_g : gK.natDegree = g.natDegree := Polynomial.natDegree_map_eq_of_injective hι_inj g
  have hres_ne : f.resultant g ≠ 0 := by
    intro h0
    apply hresK_ne
    have hmap : ι (f.resultant g) = fK.resultant gK := by
      rw [Polynomial.resultant, Polynomial.resultant, hdeg_f, hdeg_g]
      exact (Polynomial.resultant_map_map f g f.natDegree g.natDegree ι).symm
    rw [← hmap, h0, map_zero]
  obtain ⟨p, q, _, _, hpq⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (Or.inl hf0)
  refine ⟨f.resultant g, hres_ne, ?_⟩
  rw [← hpq]
  exact Ideal.add_mem _ (Ideal.mul_mem_right p _ (Ideal.subset_span (Set.mem_insert f _)))
    (Ideal.mul_mem_right q _ (Ideal.subset_span (Set.mem_insert_of_mem f (Set.mem_singleton g))))

/-- If `F, G ∈ M[x, y]` are nonzero and relatively prime, then `M[x, y] / (F, G)` is a
finite-dimensional `M`-vector space. -/
theorem finite_quot_of_isRelPrime {F G : MvPolynomial (Fin 2) M}
    (hF : F ≠ 0) (hG : G ≠ 0) (hrel : IsRelPrime F G) :
    Module.Finite M
      (MvPolynomial (Fin 2) M ⧸ Ideal.span ({F, G} : Set (MvPolynomial (Fin 2) M))) := by
  classical
  have hex_uni : ∀ i : Fin 2, ∃ r : Polynomial M, r ≠ 0 ∧
      (Polynomial.aeval (MvPolynomial.X i) r : MvPolynomial (Fin 2) M) ∈
        Ideal.span ({F, G} : Set (MvPolynomial (Fin 2) M)) := by
    intro i
    let sw : Fin 2 ≃ Fin 2 := if i = 0 then Equiv.swap 0 1 else Equiv.refl _
    let toUni : MvPolynomial (Fin 1) M ≃ₐ[M] Polynomial M :=
      (MvPolynomial.finSuccEquiv M 0).trans
        (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv M (Fin 0)))
    let e : MvPolynomial (Fin 2) M ≃ₐ[M] Polynomial (Polynomial M) :=
      (MvPolynomial.renameEquiv M sw).trans
        ((MvPolynomial.finSuccEquiv M 1).trans (Polynomial.mapAlgEquiv toUni))
    have hrel_e : IsRelPrime (e F) (e G) := by
      intro d hdF hdG
      have h1 : e.symm d ∣ F := by
        rcases hdF with ⟨u, hu⟩
        exact ⟨e.symm u, by simpa using congrArg e.symm hu⟩
      have h2 : e.symm d ∣ G := by
        rcases hdG with ⟨u, hu⟩
        exact ⟨e.symm u, by simpa using congrArg e.symm hu⟩
      have hu : IsUnit (e.symm d) := hrel h1 h2
      simpa using hu.map e.toRingHom
    obtain ⟨r, hr_ne, hr_mem⟩ := exists_nonzero_const_mem_ideal_span
      (by simpa using hF) (by simpa using hG) hrel_e
    refine ⟨r, hr_ne, ?_⟩
    have hmem_back : e.symm (Polynomial.C r) ∈
        Ideal.span ({F, G} : Set (MvPolynomial (Fin 2) M)) := by
      rw [Ideal.mem_span_pair] at hr_mem ⊢
      rcases hr_mem with ⟨a, b, hab⟩
      refine ⟨e.symm a, e.symm b, ?_⟩
      simpa [map_add, map_mul] using congrArg e.symm hab
    have hsymm_eq : ∀ q : Polynomial M,
        e.symm (Polynomial.C q) = Polynomial.aeval (MvPolynomial.X i) q := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p q hp hq => simp [map_add, hp, hq]
      | monomial n a =>
        simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
          Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.algebraMap_eq]
        have hC : e.symm (Polynomial.C (Polynomial.C a)) = MvPolynomial.C a := by
          apply e.injective
          rw [AlgEquiv.apply_symm_apply, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
          rfl
        have hX : e.symm (Polynomial.C Polynomial.X) = MvPolynomial.X i := by
          apply e.injective
          have hsw : sw i = 1 := by
            fin_cases i <;> simp [sw]
          rw [AlgEquiv.apply_symm_apply]
          symm
          change (Polynomial.mapAlgEquiv toUni)
            ((MvPolynomial.finSuccEquiv M 1) ((MvPolynomial.renameEquiv M sw) (MvPolynomial.X i))) =
            Polynomial.C Polynomial.X
          rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, hsw]
          have h1 : (1 : Fin 2) = Fin.succ (0 : Fin 1) := rfl
          rw [h1, MvPolynomial.finSuccEquiv_X_succ]
          change Polynomial.map toUni.toRingHom (Polynomial.C (MvPolynomial.X 0)) =
            Polynomial.C Polynomial.X
          rw [Polynomial.map_C]
          congr 1
          change Polynomial.map (MvPolynomial.isEmptyAlgEquiv M (Fin 0)).toRingHom
            ((MvPolynomial.finSuccEquiv M 0) (MvPolynomial.X 0)) = Polynomial.X
          rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]
        rw [hC, hX]
    rwa [← hsymm_eq r]
  obtain ⟨r₀, hr₀_ne, hr₀_mem⟩ := hex_uni 0
  obtain ⟨r₁, hr₁_ne, hr₁_mem⟩ := hex_uni 1
  let I := Ideal.span ({F, G} : Set (MvPolynomial (Fin 2) M))
  -- If either `r₀` or `r₁` is a nonzero constant, then `I = ⊤` and the quotient is subsingleton.
  have hfin_of_deg0 : ∀ (i : Fin 2) (r : Polynomial M), r ≠ 0 → r.natDegree = 0 →
      Polynomial.aeval (MvPolynomial.X i) r ∈ I →
      Module.Finite M (MvPolynomial (Fin 2) M ⧸ I) := by
    intro i r hr_ne hdeg0 hr_mem
    have hrC : r = Polynomial.C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : r.coeff 0 ≠ 0 := fun h0 => hr_ne (by rw [hrC, h0, map_zero])
    have h1 : (1 : MvPolynomial (Fin 2) M) ∈ I := by
      rw [hrC, Polynomial.aeval_C, MvPolynomial.algebraMap_eq] at hr_mem
      have := I.mul_mem_left (MvPolynomial.C (r.coeff 0)⁻¹) hr_mem
      rwa [← map_mul, inv_mul_cancel₀ hc0, map_one] at this
    have hI_top : I = ⊤ := Ideal.eq_top_of_isUnit_mem I h1 isUnit_one
    have hsub : Subsingleton (MvPolynomial (Fin 2) M ⧸ I) := by
      refine ⟨fun a b => ?_⟩
      rcases Ideal.Quotient.mk_surjective a with ⟨P, rfl⟩
      rcases Ideal.Quotient.mk_surjective b with ⟨Q, rfl⟩
      exact Ideal.Quotient.eq.mpr (by rw [hI_top]; trivial)
    exact Module.Finite.of_fg_top (Submodule.fg_def.mpr ⟨∅, Set.finite_empty, by
      rw [eq_top_iff]; intro x _; rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _⟩)
  by_cases hd0 : r₀.natDegree = 0
  · exact hfin_of_deg0 0 r₀ hr₀_ne hd0 hr₀_mem
  by_cases hd1 : r₁.natDegree = 0
  · exact hfin_of_deg0 1 r₁ hr₁_ne hd1 hr₁_mem
  -- Now both `r₀, r₁` have positive degree; monicize and reduce every monomial by `modByMonic`.
  let mkQ : MvPolynomial (Fin 2) M →ₐ[M] MvPolynomial (Fin 2) M ⧸ I := Ideal.Quotient.mkₐ M I
  let S : Finset (MvPolynomial (Fin 2) M ⧸ I) :=
    (Finset.range r₀.natDegree ×ˢ Finset.range r₁.natDegree).image
      (fun ab => mkQ (MvPolynomial.X 0 ^ ab.1 * MvPolynomial.X 1 ^ ab.2))
  have hpow_red : ∀ (i : Fin 2) (r : Polynomial M), r ≠ 0 → r.natDegree ≠ 0 →
      Polynomial.aeval (MvPolynomial.X i) r ∈ I →
      ∀ n : ℕ, ∃ p : Polynomial M, p.natDegree < r.natDegree ∧
        mkQ (MvPolynomial.X i ^ n) = mkQ (Polynomial.aeval (MvPolynomial.X i) p) := by
    intro i r hr_ne hdeg_ne hr_mem n
    let r' : Polynomial M := Polynomial.C r.leadingCoeff⁻¹ * r
    have hlc_ne : r.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hr_ne
    have hr'_monic : r'.Monic := Polynomial.monic_mul_leadingCoeff_inv hr_ne
      |> fun h => by rwa [mul_comm] at h
    have hr'_deg : r'.natDegree = r.natDegree := by
      rw [Polynomial.natDegree_C_mul (inv_ne_zero hlc_ne)]
    have hr'_mem : Polynomial.aeval (MvPolynomial.X i) r' ∈ I := by
      rw [map_mul]
      exact I.mul_mem_left _ hr_mem
    let rem : Polynomial M := Polynomial.X ^ n %ₘ r'
    let quo : Polynomial M := Polynomial.X ^ n /ₘ r'
    have hdiv : rem + r' * quo = Polynomial.X ^ n :=
      Polynomial.modByMonic_add_div (Polynomial.X ^ n) r'
    have hrem_deg : rem.natDegree < r.natDegree := by
      rw [← hr'_deg]
      by_cases hrem0 : rem = 0
      · rw [hrem0, Polynomial.natDegree_zero, hr'_deg]
        exact Nat.pos_of_ne_zero hdeg_ne
      · exact Polynomial.natDegree_lt_natDegree hrem0
          (Polynomial.degree_modByMonic_lt (Polynomial.X ^ n) hr'_monic)
    refine ⟨rem, hrem_deg, ?_⟩
    have hdiff : MvPolynomial.X i ^ n - Polynomial.aeval (MvPolynomial.X i) rem ∈ I := by
      have heq : (Polynomial.aeval (MvPolynomial.X i) rem : MvPolynomial (Fin 2) M) +
          Polynomial.aeval (MvPolynomial.X i) r' * Polynomial.aeval (MvPolynomial.X i) quo =
          MvPolynomial.X i ^ n := by
        simpa [map_add, map_mul, map_pow, Polynomial.aeval_X] using
          congrArg (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin 2) M)) hdiv
      have : (MvPolynomial.X i : MvPolynomial (Fin 2) M) ^ n -
            Polynomial.aeval (MvPolynomial.X i) rem =
          Polynomial.aeval (MvPolynomial.X i) r' * Polynomial.aeval (MvPolynomial.X i) quo := by
        linear_combination -heq
      rw [this]
      exact I.mul_mem_right _ hr'_mem
    exact Ideal.Quotient.eq.mpr hdiff
  have hspan : Submodule.span M (S : Set (MvPolynomial (Fin 2) M ⧸ I)) = ⊤ := by
    rw [eq_top_iff]
    intro q hq
    clear hq
    rcases Ideal.Quotient.mk_surjective q with ⟨P, rfl⟩
    change mkQ P ∈ Submodule.span M (S : Set (MvPolynomial (Fin 2) M ⧸ I))
    induction P using MvPolynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]
      exact Submodule.add_mem _ hp hq
    | monomial s a =>
      have hmon : MvPolynomial.monomial s a =
          MvPolynomial.C a * (MvPolynomial.X 0 ^ s 0 * MvPolynomial.X 1 ^ s 1) := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_two]
      rw [hmon, map_mul, map_mul]
      have hC : mkQ (MvPolynomial.C a) = algebraMap M _ a := rfl
      rw [hC, ← Algebra.smul_def]
      refine Submodule.smul_mem _ a ?_
      obtain ⟨p₀, hp₀_deg, hp₀_eq⟩ := hpow_red 0 r₀ hr₀_ne hd0 hr₀_mem (s 0)
      obtain ⟨p₁, hp₁_deg, hp₁_eq⟩ := hpow_red 1 r₁ hr₁_ne hd1 hr₁_mem (s 1)
      rw [hp₀_eq, hp₁_eq]
      rw [Polynomial.as_sum_range' p₀ r₀.natDegree hp₀_deg,
        Polynomial.as_sum_range' p₁ r₁.natDegree hp₁_deg]
      simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
      refine Submodule.sum_mem _ (fun j₁ hj₁ => Submodule.sum_mem _ (fun j₀ hj₀ => ?_))
      have hterm :
          mkQ (Polynomial.aeval (MvPolynomial.X 0) (Polynomial.monomial j₀ (p₀.coeff j₀))) *
            mkQ (Polynomial.aeval (MvPolynomial.X 1) (Polynomial.monomial j₁ (p₁.coeff j₁))) =
          (p₀.coeff j₀ * p₁.coeff j₁) •
            mkQ (MvPolynomial.X 0 ^ j₀ * MvPolynomial.X 1 ^ j₁) := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
        simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Algebra.smul_def]
        change (algebraMap M (MvPolynomial (Fin 2) M ⧸ I)) (p₀.coeff j₀) *
              mkQ (MvPolynomial.X 0) ^ j₀ *
            ((algebraMap M (MvPolynomial (Fin 2) M ⧸ I)) (p₁.coeff j₁) *
              mkQ (MvPolynomial.X 1) ^ j₁) =
          (algebraMap M (MvPolynomial (Fin 2) M ⧸ I)) (p₀.coeff j₀) *
              (algebraMap M (MvPolynomial (Fin 2) M ⧸ I)) (p₁.coeff j₁) *
            (mkQ (MvPolynomial.X 0) ^ j₀ * mkQ (MvPolynomial.X 1) ^ j₁)
        ring
      rw [hterm]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      simp only [Finset.mem_coe, S, Finset.mem_image, Finset.mem_product]
      exact ⟨(j₀, j₁), ⟨hj₀, hj₁⟩, rfl⟩
  exact Module.Finite.of_fg_top (Submodule.fg_def.mpr ⟨S, Finset.finite_toSet S, hspan⟩)

end ResultantFiniteDim

section WeightedHomogAndKoszul

variable {M : Type*} [Field M]

/-- Weight of a monomial `m : σ →₀ ℕ` under weight vector `w : σ → ℕ`. -/
private def monWeight {σ : Type*} (w : σ → ℕ) (m : σ →₀ ℕ) : ℕ :=
  m.sum (fun i e => w i * e)

private lemma monWeight_add {σ : Type*} (w : σ → ℕ) (m₁ m₂ : σ →₀ ℕ) :
    monWeight w (m₁ + m₂) = monWeight w m₁ + monWeight w m₂ := by
  classical
  simp only [monWeight]
  rw [Finsupp.sum_add_index']
  · intro i; simp
  · intro i a b; ring

/-- Predicate that every monomial in `P.support` has `w`-weight equal to `k`. -/
private def isWeightedHomog {σ : Type*} (w : σ → ℕ) (P : MvPolynomial σ M) (k : ℕ) : Prop :=
  ∀ m ∈ P.support, monWeight w m = k

private lemma isWeightedHomog_zero {σ : Type*} (w : σ → ℕ) (k : ℕ) :
    isWeightedHomog (M := M) w 0 k := by
  intro m hm; simp at hm

private lemma isWeightedHomog_add {σ : Type*} {w : σ → ℕ} {P Q : MvPolynomial σ M} {k : ℕ}
    (hP : isWeightedHomog w P k) (hQ : isWeightedHomog w Q k) :
    isWeightedHomog w (P + Q) k := by
  classical
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hP m h
  · exact hQ m h

private lemma isWeightedHomog_smul {σ : Type*} {w : σ → ℕ} {P : MvPolynomial σ M} {k : ℕ}
    (c : M) (hP : isWeightedHomog w P k) : isWeightedHomog w (c • P) k := by
  intro m hm
  apply hP m
  rw [MvPolynomial.mem_support_iff] at hm ⊢
  intro h0
  apply hm
  simp [h0]

private lemma isWeightedHomog_mul {σ : Type*} {w : σ → ℕ} {P Q : MvPolynomial σ M} {k₁ k₂ : ℕ}
    (hP : isWeightedHomog w P k₁) (hQ : isWeightedHomog w Q k₂) :
    isWeightedHomog w (P * Q) (k₁ + k₂) := by
  classical
  intro m hm
  have hmem := MvPolynomial.support_mul P Q hm
  rw [Finset.mem_add] at hmem
  rcases hmem with ⟨a, ha, b, hb, rfl⟩
  rw [monWeight_add, hP a ha, hQ b hb]

private noncomputable def filterMonomials {σ : Type*} (P : MvPolynomial σ M)
    (p : (σ →₀ ℕ) → Prop) [DecidablePred p] : MvPolynomial σ M :=
  ∑ m ∈ P.support.filter p, MvPolynomial.monomial m (P.coeff m)

private lemma coeff_filterMonomials {σ : Type*} (P : MvPolynomial σ M)
    (p : (σ →₀ ℕ) → Prop) [DecidablePred p] (m : σ →₀ ℕ) :
    (filterMonomials P p).coeff m = if p m then P.coeff m else 0 := by
  classical
  simp only [filterMonomials, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases hp : p m
  · by_cases hm : m ∈ P.support
    · simp [Finset.mem_filter, hm, hp]
    · have h0 : P.coeff m = 0 := Classical.not_not.mp (mt MvPolynomial.mem_support_iff.mpr hm)
      simp [Finset.mem_filter, hm, hp, h0]
  · simp [Finset.mem_filter, hp]

private lemma eq_filterMonomials_add {σ : Type*} (P : MvPolynomial σ M)
    (p : (σ →₀ ℕ) → Prop) [DecidablePred p] :
    P = filterMonomials P p + filterMonomials P (fun m => ¬ p m) := by
  ext m
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, coeff_filterMonomials]
  split_ifs <;> simp

private lemma isWeightedHomog_extreme_sum {σ : Type*} {w : σ → ℕ} {A B : MvPolynomial σ M}
    {k a₀ b₀ : ℕ} (hAB : isWeightedHomog w (A * B) k)
    (ha₀ : ∃ m ∈ A.support, monWeight w m = a₀)
    (hb₀ : ∃ m ∈ B.support, monWeight w m = b₀)
    (hstrict : (∀ x ∈ A.support, monWeight w x ≠ a₀ → a₀ < monWeight w x) ∧
               (∀ y ∈ B.support, monWeight w y ≠ b₀ → b₀ < monWeight w y) ∨
               (∀ x ∈ A.support, monWeight w x ≠ a₀ → monWeight w x < a₀) ∧
               (∀ y ∈ B.support, monWeight w y ≠ b₀ → monWeight w y < b₀)) :
    a₀ + b₀ = k := by
  classical
  let A₀ := filterMonomials A (fun m => monWeight w m = a₀)
  let A₁ := filterMonomials A (fun m => monWeight w m ≠ a₀)
  let B₀ := filterMonomials B (fun m => monWeight w m = b₀)
  let B₁ := filterMonomials B (fun m => monWeight w m ≠ b₀)
  have hA_eq : A = A₀ + A₁ := eq_filterMonomials_add A (fun m => monWeight w m = a₀)
  have hB_eq : B = B₀ + B₁ := eq_filterMonomials_add B (fun m => monWeight w m = b₀)
  have hA₀_ne : A₀ ≠ 0 := by
    rcases ha₀ with ⟨m, hm, hwm⟩
    intro h0
    have hc := congrArg (fun P : MvPolynomial σ M => P.coeff m) h0
    rw [coeff_filterMonomials, ite_eq_left hwm] at hc
    exact (MvPolynomial.mem_support_iff.mp hm) (by simpa using hc)
  have hB₀_ne : B₀ ≠ 0 := by
    rcases hb₀ with ⟨m, hm, hwm⟩
    intro h0
    have hc := congrArg (fun P : MvPolynomial σ M => P.coeff m) h0
    rw [coeff_filterMonomials, ite_eq_left hwm] at hc
    exact (MvPolynomial.mem_support_iff.mp hm) (by simpa using hc)
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr (mul_ne_zero hA₀_ne hB₀_ne)
  have hA₀_hom : isWeightedHomog w A₀ a₀ := by
    intro x hx; rw [MvPolynomial.mem_support_iff, coeff_filterMonomials] at hx
    by_contra hne; simp [hne] at hx
  have hB₀_hom : isWeightedHomog w B₀ b₀ := by
    intro x hx; rw [MvPolynomial.mem_support_iff, coeff_filterMonomials] at hx
    by_contra hne; simp [hne] at hx
  have hwm : monWeight w m = a₀ + b₀ := isWeightedHomog_mul hA₀_hom hB₀_hom m hm
  have hA₁_mem : ∀ x ∈ A₁.support, x ∈ A.support ∧ monWeight w x ≠ a₀ := by
    intro x hx
    rw [MvPolynomial.mem_support_iff, coeff_filterMonomials] at hx
    refine ⟨?_, fun heq => by simp [heq] at hx⟩
    rw [MvPolynomial.mem_support_iff]; intro h0; simp [h0] at hx
  have hB₁_mem : ∀ y ∈ B₁.support, y ∈ B.support ∧ monWeight w y ≠ b₀ := by
    intro y hy
    rw [MvPolynomial.mem_support_iff, coeff_filterMonomials] at hy
    refine ⟨?_, fun heq => by simp [heq] at hy⟩
    rw [MvPolynomial.mem_support_iff]; intro h0; simp [h0] at hy
  have hzero_rest : (A₀ * B₁).coeff m = 0 ∧ (A₁ * B₀).coeff m = 0 ∧ (A₁ * B₁).coeff m = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · by_contra hne
      rcases Finset.mem_add.mp
          (MvPolynomial.support_mul A₀ B₁ (MvPolynomial.mem_support_iff.mpr hne))
        with ⟨x, hx, y, hy, hxy⟩
      have h1 := congrArg (monWeight w) hxy
      rw [monWeight_add, hA₀_hom x hx, hwm] at h1
      have ⟨hyB, hyne⟩ := hB₁_mem y hy
      rcases hstrict with ⟨_, hlt⟩ | ⟨_, hgt⟩
      · have := hlt y hyB hyne; omega
      · have := hgt y hyB hyne; omega
    · by_contra hne
      rcases Finset.mem_add.mp
          (MvPolynomial.support_mul A₁ B₀ (MvPolynomial.mem_support_iff.mpr hne))
        with ⟨x, hx, y, hy, hxy⟩
      have h1 := congrArg (monWeight w) hxy
      rw [monWeight_add, hB₀_hom y hy, hwm] at h1
      have ⟨hxA, hxne⟩ := hA₁_mem x hx
      rcases hstrict with ⟨hlt, _⟩ | ⟨hgt, _⟩
      · have := hlt x hxA hxne; omega
      · have := hgt x hxA hxne; omega
    · by_contra hne
      rcases Finset.mem_add.mp
          (MvPolynomial.support_mul A₁ B₁ (MvPolynomial.mem_support_iff.mpr hne))
        with ⟨x, hx, y, hy, hxy⟩
      have h1 := congrArg (monWeight w) hxy
      rw [monWeight_add, hwm] at h1
      have ⟨hxA, hxne⟩ := hA₁_mem x hx
      have ⟨hyB, hyne⟩ := hB₁_mem y hy
      rcases hstrict with ⟨hltA, hltB⟩ | ⟨hgtA, hgtB⟩
      · have := hltA x hxA hxne; have := hltB y hyB hyne; omega
      · have := hgtA x hxA hxne; have := hgtB y hyB hyne; omega
  have hmAB : m ∈ (A * B).support := by
    rw [MvPolynomial.mem_support_iff]
    have hexp : A * B = A₀ * B₀ + (A₀ * B₁ + (A₁ * B₀ + A₁ * B₁)) := by
      rw [hA_eq, hB_eq]; ring
    rw [hexp]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      hzero_rest.1, hzero_rest.2.1, hzero_rest.2.2, add_zero]
    exact MvPolynomial.mem_support_iff.mp hm
  rw [← hwm]
  exact hAB m hmAB

/-- In a polynomial ring over a field, any factorization of a weighted-homogeneous polynomial
consists of weighted-homogeneous factors whose weights sum to the product's weight. -/
private lemma isWeightedHomog_of_mul {σ : Type*} {w : σ → ℕ} {A B : MvPolynomial σ M} {k : ℕ}
    (hA : A ≠ 0) (hB : B ≠ 0) (hAB : isWeightedHomog w (A * B) k) :
    ∃ kA kB, kA + kB = k ∧ isWeightedHomog w A kA ∧ isWeightedHomog w B kB := by
  classical
  have hA_ne : A.support.Nonempty := MvPolynomial.support_nonempty.mpr hA
  have hB_ne : B.support.Nonempty := MvPolynomial.support_nonempty.mpr hB
  let aMin := A.support.inf' hA_ne (monWeight w)
  let aMax := A.support.sup' hA_ne (monWeight w)
  let bMin := B.support.inf' hB_ne (monWeight w)
  let bMax := B.support.sup' hB_ne (monWeight w)
  have hmin_eq : aMin + bMin = k := isWeightedHomog_extreme_sum hAB
    (by obtain ⟨m, hm, h⟩ := Finset.exists_mem_eq_inf' hA_ne (monWeight w); exact ⟨m, hm, h.symm⟩)
    (by obtain ⟨m, hm, h⟩ := Finset.exists_mem_eq_inf' hB_ne (monWeight w); exact ⟨m, hm, h.symm⟩)
    (Or.inl ⟨fun x hx hne => by have := Finset.inf'_le (monWeight w) hx; omega,
             fun y hy hne => by have := Finset.inf'_le (monWeight w) hy; omega⟩)
  have hmax_eq : aMax + bMax = k := isWeightedHomog_extreme_sum hAB
    (by obtain ⟨m, hm, h⟩ := Finset.exists_mem_eq_sup' hA_ne (monWeight w); exact ⟨m, hm, h.symm⟩)
    (by obtain ⟨m, hm, h⟩ := Finset.exists_mem_eq_sup' hB_ne (monWeight w); exact ⟨m, hm, h.symm⟩)
    (Or.inr ⟨fun x hx hne => by have := Finset.le_sup' (monWeight w) hx; omega,
             fun y hy hne => by have := Finset.le_sup' (monWeight w) hy; omega⟩)
  have ha_le : aMin ≤ aMax := by
    obtain ⟨x, hx⟩ := hA_ne
    exact (Finset.inf'_le (monWeight w) hx).trans (Finset.le_sup' (monWeight w) hx)
  have hb_le : bMin ≤ bMax := by
    obtain ⟨x, hx⟩ := hB_ne
    exact (Finset.inf'_le (monWeight w) hx).trans (Finset.le_sup' (monWeight w) hx)
  refine ⟨aMin, bMin, hmin_eq, ?_, ?_⟩
  · intro m hm
    have h1 : aMin ≤ monWeight w m := Finset.inf'_le (monWeight w) hm
    have h2 : monWeight w m ≤ aMax := Finset.le_sup' (monWeight w) hm
    omega
  · intro m hm
    have h1 : bMin ≤ monWeight w m := Finset.inf'_le (monWeight w) hm
    have h2 : monWeight w m ≤ bMax := Finset.le_sup' (monWeight w) hm
    omega

/-- Abstract exact Koszul sequence dimension bound: given relatively prime nonzero `F, G` in a
decomposition domain `R` over `M`, finite-dimensional `M`-subspaces `V00, V10, V01, V11 ⊆ R`
compatible with multiplication by `F, G`, and a surjection `ψ : V11 →ₗ[M] Q` vanishing on
`V10 * F + V01 * G`, we have `finrank Q + finrank V10 + finrank V01 ≤ finrank V11 + finrank V00`. -/
private lemma koszul_quot_finrank_le {R Q : Type*} [CommRing R] [IsDomain R] [DecompositionMonoid R]
    [Algebra M R] [AddCommGroup Q] [Module M Q]
    {V00 V10 V01 V11 : Submodule M R}
    [Module.Finite M V00] [Module.Finite M V10] [Module.Finite M V01] [Module.Finite M V11]
    {F G : R} (hG : G ≠ 0) (hrel : IsRelPrime F G)
    (hFG_10 : ∀ x ∈ V00, G * x ∈ V10)
    (hFG_01 : ∀ x ∈ V00, -(F * x) ∈ V01)
    (hF_11 : ∀ x ∈ V10, x * F ∈ V11)
    (hG_11 : ∀ x ∈ V01, x * G ∈ V11)
    (hdiv : ∀ A ∈ V10, ∀ H : R, A = G * H → H ∈ V00)
    (ψ : V11 →ₗ[M] Q) (hψ_surj : Function.Surjective ψ)
    (hψ_ker : ∀ (A : V10) (B : V01),
      ψ ⟨A.val * F + B.val * G,
        V11.add_mem (hF_11 A.val A.property) (hG_11 B.val B.property)⟩ = 0) :
    Module.finrank M Q + Module.finrank M V10 + Module.finrank M V01 ≤
      Module.finrank M V11 + Module.finrank M V00 := by
  -- Koszul map `β : V10 × V01 →ₗ[M] V11`, `(A, B) ↦ A * F + B * G`.
  let β : (V10 × V01) →ₗ[M] V11 :=
    { toFun := fun p => ⟨p.1.val * F + p.2.val * G,
        V11.add_mem (hF_11 p.1.val p.1.property) (hG_11 p.2.val p.2.property)⟩
      map_add' := fun p q => by ext; simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; ring
      map_smul' := fun c p => by
        ext
        simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply,
          Algebra.smul_def]
        ring }
  -- Syzygy map `α : V00 →ₗ[M] ker β`, `H ↦ (G * H, -(F * H))`.
  let α : V00 →ₗ[M] LinearMap.ker β :=
    { toFun := fun H =>
        ⟨(⟨G * H.val, hFG_10 H.val H.property⟩, ⟨-(F * H.val), hFG_01 H.val H.property⟩), by
          rw [LinearMap.mem_ker]
          ext
          change (G * H.val) * F + (-(F * H.val)) * G = 0
          ring⟩
      map_add' := fun H₁ H₂ => by
        ext <;> simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add] <;> ring
      map_smul' := fun c H => by
        ext <;> simp only [SetLike.val_smul, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply,
          Algebra.smul_def] <;> ring }
  have hα_bij : Function.Bijective α := by
    constructor
    · intro H₁ H₂ h
      have hfst : G * H₁.val = G * H₂.val :=
        congrArg (fun x : LinearMap.ker β => x.val.1.val) h
      exact Subtype.ext (mul_left_cancel₀ hG hfst)
    · rintro ⟨⟨A, B⟩, hker⟩
      have h0 : A.val * F + B.val * G = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hker)
      have hGdvd : G ∣ A.val * F := ⟨-B.val, by linear_combination h0⟩
      have hGdvdA : G ∣ A.val := IsRelPrime.dvd_of_dvd_mul_right hrel.symm hGdvd
      rcases hGdvdA with ⟨H, hH⟩
      have hHmem : H ∈ V00 := hdiv A.val A.property H hH
      have hB : B.val = -(F * H) := by
        have h1 : G * (H * F + B.val) = 0 := by linear_combination h0 - F * hH
        have h2 : H * F + B.val = 0 := (mul_eq_zero.mp h1).resolve_left hG
        linear_combination h2
      refine ⟨⟨H, hHmem⟩, ?_⟩
      ext
      · exact hH.symm
      · exact hB.symm
  let eKer : V00 ≃ₗ[M] LinearMap.ker β := LinearEquiv.ofBijective α hα_bij
  have hfin_ker : Module.finrank M (LinearMap.ker β) = Module.finrank M V00 :=
    eKer.finrank_eq.symm
  have hrn := Submodule.finrank_quotient_add_finrank (LinearMap.ker β)
  rw [β.quotKerEquivRange.finrank_eq, hfin_ker, Module.finrank_prod] at hrn
  have hrange_le : LinearMap.range β ≤ LinearMap.ker ψ := by
    rintro _ ⟨⟨A, B⟩, rfl⟩
    exact LinearMap.mem_ker.mpr (hψ_ker A B)
  let ψQ : (V11 ⧸ LinearMap.range β) →ₗ[M] Q := Submodule.liftQ (LinearMap.range β) ψ hrange_le
  have hψQ_surj : Function.Surjective ψQ := by
    intro q
    obtain ⟨v, rfl⟩ := hψ_surj q
    exact ⟨Submodule.Quotient.mk v, rfl⟩
  have hQ_le : Module.finrank M Q ≤ Module.finrank M (V11 ⧸ LinearMap.range β) :=
    LinearMap.finrank_le_finrank_of_surjective hψQ_surj
  have hV11_rn := Submodule.finrank_quotient_add_finrank (LinearMap.range β)
  omega

end WeightedHomogAndKoszul

section AffineBezout

variable {M : Type*} [Field M]

/-- Homogenization of `P ∈ M[x, y]` to total degree `d` in `M[x, y, z]`. -/
private noncomputable def homog3 (P : MvPolynomial (Fin 2) M) (d : ℕ) : MvPolynomial (Fin 3) M :=
  ∑ m ∈ P.support,
    MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm ![m 0, m 1, d - (m 0 + m 1)])
      (P.coeff m)

/-- Dehomogenization `M[x, y, z] →ₐ[M] M[x, y]` sending `z ↦ 1`. -/
private noncomputable def dehomog3 : MvPolynomial (Fin 3) M →ₐ[M] MvPolynomial (Fin 2) M :=
  MvPolynomial.aeval (fun i : Fin 3 =>
    match i with
    | ⟨0, _⟩ => MvPolynomial.X 0
    | ⟨1, _⟩ => MvPolynomial.X 1
    | ⟨2, _⟩ => (1 : MvPolynomial (Fin 2) M))

private lemma dehomog3_homog3 {P : MvPolynomial (Fin 2) M} {d : ℕ} :
    dehomog3 (homog3 P d) = P := by
  classical
  rw [homog3, map_sum]
  conv_rhs => rw [P.as_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_three, Fin.prod_univ_two, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
  simp [dehomog3, MvPolynomial.algebraMap_eq]

private lemma coeff_homog3 {P : MvPolynomial (Fin 2) M} {d : ℕ} (m : Fin 2 →₀ ℕ) :
    (homog3 P d).coeff (Finsupp.equivFunOnFinite.symm ![m 0, m 1, d - (m 0 + m 1)]) =
      P.coeff m := by
  classical
  rw [homog3, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  have hinj : ∀ s ∈ P.support,
      Finsupp.equivFunOnFinite.symm ![s 0, s 1, d - (s 0 + s 1)] =
        Finsupp.equivFunOnFinite.symm ![m 0, m 1, d - (m 0 + m 1)] ↔ s = m := by
    intro s _
    constructor
    · intro h
      have h0 := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h
      have h1 := congrArg (fun f : Fin 3 →₀ ℕ => f 1) h
      ext i; fin_cases i
      · simpa using h0
      · simpa using h1
    · rintro rfl; rfl
  rw [Finset.sum_congr rfl (fun s hs => by rw [if_congr (hinj s hs) rfl rfl])]
  rw [Finset.sum_ite_eq']
  by_cases hm : m ∈ P.support
  · simp [hm]
  · simp [hm, Classical.not_not.mp (by rwa [← MvPolynomial.mem_support_iff] : ¬ P.coeff m ≠ 0)]

private lemma isWeightedHomog_homog3 {P : MvPolynomial (Fin 2) M} {d : ℕ} (hP : P.totalDegree ≤ d) :
    isWeightedHomog (fun _ : Fin 3 => 1) (homog3 P d) d := by
  classical
  intro s hs
  rw [homog3, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hs
  have hex : ∃ m ∈ P.support,
      (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![m 0, m 1, d - (m 0 + m 1)])
        (P.coeff m)).coeff s ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hs (Finset.sum_eq_zero hall)
  rcases hex with ⟨m, hm, hne⟩
  rw [MvPolynomial.coeff_monomial] at hne
  have hs_eq : Finsupp.equivFunOnFinite.symm ![m 0, m 1, d - (m 0 + m 1)] = s := by
    by_contra hne'
    exact hne (by simp [hne'])
  subst hs_eq
  have hm_deg : m 0 + m 1 ≤ d := by
    have h1 := (Finset.le_sup (f := fun f : Fin 2 →₀ ℕ => f.sum (fun _ e => e)) hm).trans hP
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h1
    exact h1
  simp only [monWeight]
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_three]
  simp
  omega

private lemma homog3_ne_zero {P : MvPolynomial (Fin 2) M} {d : ℕ} (hP : P ≠ 0) :
    homog3 P d ≠ 0 := by
  intro h0
  exact hP (by rw [← dehomog3_homog3 (P := P) (d := d), h0, map_zero])

private lemma not_X2_dvd_homog3 {P : MvPolynomial (Fin 2) M} (hP : P ≠ 0) :
    ¬ MvPolynomial.X (2 : Fin 3) ∣ homog3 P P.totalDegree := by
  classical
  rintro ⟨Q, hQ⟩
  have hne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup' hne (fun f : Fin 2 →₀ ℕ => f.sum (fun _ e => e))
  have hdeg_eq : P.totalDegree = m 0 + m 1 := by
    have h1 : P.totalDegree = P.support.sup' hne (fun f : Fin 2 →₀ ℕ => f.sum (fun _ e => e)) := by
      rw [MvPolynomial.totalDegree, Finset.sup'_eq_sup]
    rw [h1, hmax, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  let s : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m 0, m 1, 0]
  have hs_coeff : (homog3 P P.totalDegree).coeff s ≠ 0 := by
    have hs_eq : s = Finsupp.equivFunOnFinite.symm ![m 0, m 1, P.totalDegree - (m 0 + m 1)] := by
      simp [s, hdeg_eq]
    rw [hs_eq, coeff_homog3]
    exact MvPolynomial.mem_support_iff.mp hm
  have hs_zero : (MvPolynomial.X (2 : Fin 3) * Q).coeff s = 0 := by
    by_contra hne0
    have hmem := MvPolynomial.support_mul (MvPolynomial.X (2 : Fin 3)) Q
      (MvPolynomial.mem_support_iff.mpr hne0)
    rcases Finset.mem_add.mp hmem with ⟨a, ha, b, _, hab⟩
    have ha_eq : a = Finsupp.single (2 : Fin 3) 1 := by
      rw [MvPolynomial.support_X] at ha
      exact Finset.mem_singleton.mp ha
    have h2 := congrArg (fun f : Fin 3 →₀ ℕ => f 2) hab
    simp [ha_eq, s] at h2
  rw [hQ] at hs_coeff
  exact hs_coeff hs_zero

/-- If `H ∈ M[x, y, z]` is homogeneous of degree `k` and `dehomog3 H = C c`, then
`H = C c * z^k`. -/
private lemma eq_C_mul_X2_pow_of_dehomog3_eq_C {H : MvPolynomial (Fin 3) M} {k : ℕ} {c : M}
    (hH : isWeightedHomog (fun _ : Fin 3 => 1) H k)
    (hde : dehomog3 H = MvPolynomial.C c) :
    H = MvPolynomial.C c * MvPolynomial.X (2 : Fin 3) ^ k := by
  classical
  have hde_coeff : ∀ a b : ℕ, a + b ≤ k →
      (dehomog3 H).coeff (Finsupp.equivFunOnFinite.symm ![a, b]) =
        H.coeff (Finsupp.equivFunOnFinite.symm ![a, b, k - (a + b)]) := by
    intro a b hab
    conv_lhs => rw [H.as_sum, map_sum]
    rw [MvPolynomial.coeff_sum]
    have hterm : ∀ s ∈ H.support,
        (dehomog3 (MvPolynomial.monomial s (H.coeff s))).coeff
            (Finsupp.equivFunOnFinite.symm ![a, b]) =
          if s = Finsupp.equivFunOnFinite.symm ![a, b, k - (a + b)] then H.coeff s else 0 := by
      intro s hs
      have hws : s 0 + s 1 + s 2 = k := by
        have := hH s hs
        simp only [monWeight] at this
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_three] at this
        simpa using this
      have hmon : dehomog3 (MvPolynomial.monomial s (H.coeff s)) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![s 0, s 1]) (H.coeff s) := by
        rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_three, Fin.prod_univ_two, map_mul, map_mul, map_mul, map_pow, map_pow,
          map_pow]
        simp [dehomog3, MvPolynomial.algebraMap_eq]
      rw [hmon, MvPolynomial.coeff_monomial]
      have hiff : Finsupp.equivFunOnFinite.symm ![s 0, s 1] =
            Finsupp.equivFunOnFinite.symm ![a, b] ↔
          s = Finsupp.equivFunOnFinite.symm ![a, b, k - (a + b)] := by
        constructor
        · intro h
          have h0 : s 0 = a := by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
          have h1 : s 1 = b := by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
          ext i; fin_cases i
          · simpa using h0
          · simpa using h1
          · simp; omega
        · intro h
          have h0 := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h
          have h1 := congrArg (fun f : Fin 3 →₀ ℕ => f 1) h
          ext i; fin_cases i
          · simpa using h0
          · simpa using h1
      exact if_congr hiff rfl rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases hm : Finsupp.equivFunOnFinite.symm ![a, b, k - (a + b)] ∈ H.support
    · simp [hm]
    · simp [hm, Classical.not_not.mp (by rwa [← MvPolynomial.mem_support_iff] : ¬ H.coeff _ ≠ 0)]
  ext s
  have hRHS : (MvPolynomial.C c * MvPolynomial.X (2 : Fin 3) ^ k).coeff s =
      if s = Finsupp.equivFunOnFinite.symm ![0, 0, k] then c else 0 := by
    have hmon : MvPolynomial.C c * MvPolynomial.X (2 : Fin 3) ^ k =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![0, 0, k]) c := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_three]
      simp
    rw [hmon, MvPolynomial.coeff_monomial]
    simp only [eq_comm]
  rw [hRHS]
  by_cases hs : s ∈ H.support
  · have hws : s 0 + s 1 + s 2 = k := by
      have := hH s hs
      simp only [monWeight] at this
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_three] at this
      simpa using this
    have hs_eq : s = Finsupp.equivFunOnFinite.symm ![s 0, s 1, k - (s 0 + s 1)] := by
      ext i; fin_cases i <;> simp; omega
    have hcoeff := hde_coeff (s 0) (s 1) (by omega)
    rw [← hs_eq, hde, MvPolynomial.coeff_C] at hcoeff
    by_cases h0 : s = Finsupp.equivFunOnFinite.symm ![0, 0, k]
    · rw [ite_eq_left h0]
      have h00 : (0 : Fin 2 →₀ ℕ) = Finsupp.equivFunOnFinite.symm ![s 0, s 1] := by
        ext i; fin_cases i <;> simp [h0]
      rw [ite_eq_left h00] at hcoeff
      exact hcoeff.symm
    · rw [ite_eq_right h0]
      have h00 : ¬ (0 : Fin 2 →₀ ℕ) = Finsupp.equivFunOnFinite.symm ![s 0, s 1] := by
        intro heq
        apply h0
        have hs0 : s 0 = 0 := by simpa using (congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq).symm
        have hs1 : s 1 = 0 := by simpa using (congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq).symm
        ext i; fin_cases i <;> simp [hs0, hs1]; omega
      rw [ite_eq_right h00] at hcoeff
      exact hcoeff.symm
  · have hH0 : H.coeff s = 0 :=
      Classical.not_not.mp (mt MvPolynomial.mem_support_iff.mpr hs)
    rw [hH0]
    by_cases h0 : s = Finsupp.equivFunOnFinite.symm ![0, 0, k]
    · rw [ite_eq_left h0]
      have hcoeff := hde_coeff 0 0 (Nat.zero_le k)
      have hs0 : Finsupp.equivFunOnFinite.symm ![0, 0, k - (0 + 0)] = s := by
        rw [h0]; simp
      rw [hs0, hH0, hde, MvPolynomial.coeff_C] at hcoeff
      have h00 : (0 : Fin 2 →₀ ℕ) = Finsupp.equivFunOnFinite.symm ![0, 0] := by
        ext i; fin_cases i <;> simp
      rw [ite_eq_left h00] at hcoeff
      exact hcoeff.symm
    · rw [ite_eq_right h0]

/-- Homogenizing relatively prime nonzero polynomials `F, G ∈ M[x, y]` to their exact total
degrees produces relatively prime homogeneous polynomials in `M[x, y, z]`. -/
private lemma isRelPrime_homog3 {F G : MvPolynomial (Fin 2) M}
    (hF : F ≠ 0) (hrel : IsRelPrime F G) :
    IsRelPrime (homog3 F F.totalDegree) (homog3 G G.totalDegree) := by
  intro H hHF hHG
  have hFh_ne : homog3 F F.totalDegree ≠ 0 := homog3_ne_zero hF
  rcases hHF with ⟨Q₁, hQ₁⟩
  rcases hHG with ⟨Q₂, hQ₂⟩
  have hH_ne : H ≠ 0 := fun h0 => hFh_ne (by rw [hQ₁, h0, zero_mul])
  have hQ₁_ne : Q₁ ≠ 0 := fun h0 => hFh_ne (by rw [hQ₁, h0, mul_zero])
  obtain ⟨k, _, _, hH_hom, _⟩ := isWeightedHomog_of_mul hH_ne hQ₁_ne
    (hQ₁ ▸ isWeightedHomog_homog3 (P := F) le_rfl)
  have hdeF : dehomog3 H ∣ F := ⟨dehomog3 Q₁, by
    have := congrArg dehomog3 hQ₁
    rwa [dehomog3_homog3, map_mul] at this⟩
  have hdeG : dehomog3 H ∣ G := ⟨dehomog3 Q₂, by
    have := congrArg dehomog3 hQ₂
    rwa [dehomog3_homog3, map_mul] at this⟩
  have hunit_de : IsUnit (dehomog3 H) := hrel hdeF hdeG
  obtain ⟨c, hc_ne, hc_eq⟩ : ∃ c : M, c ≠ 0 ∧ dehomog3 H = MvPolynomial.C c := by
    rcases hunit_de with ⟨u, hu⟩
    have hmul : dehomog3 H * (↑u⁻¹ : MvPolynomial (Fin 2) M) = 1 := by
      rw [← hu]; exact u.mul_inv
    have hne1 : dehomog3 H ≠ 0 := fun h0 => by simp [h0] at hmul
    have hne2 : (↑u⁻¹ : MvPolynomial (Fin 2) M) ≠ 0 := fun h0 => by simp [h0] at hmul
    have hdeg0 : (dehomog3 H).totalDegree = 0 := by
      have hsum := MvPolynomial.totalDegree_mul_of_isDomain hne1 hne2
      rw [hmul, MvPolynomial.totalDegree_one] at hsum
      omega
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
    refine ⟨(dehomog3 H).coeff 0, ?_, hC⟩
    intro hc0
    exact hne1 (by rw [hC, hc0, map_zero])
  have hH_eq : H = MvPolynomial.C c * MvPolynomial.X (2 : Fin 3) ^ k :=
    eq_C_mul_X2_pow_of_dehomog3_eq_C hH_hom hc_eq
  have hk0 : k = 0 := by
    by_contra hk
    have hdvdZ : MvPolynomial.X (2 : Fin 3) ∣ H := by
      rw [hH_eq]
      refine ⟨MvPolynomial.C c * MvPolynomial.X (2 : Fin 3) ^ (k - 1), ?_⟩
      have : (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) M) ^ k =
          MvPolynomial.X (2 : Fin 3) * MvPolynomial.X (2 : Fin 3) ^ (k - 1) := by
        conv_lhs => rw [← Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hk), pow_succ']
        rfl
      rw [this]; ring
    exact not_X2_dvd_homog3 hF (dvd_trans hdvdZ ⟨Q₁, hQ₁⟩)
  rw [hH_eq, hk0, pow_zero, mul_one]
  exact (isUnit_iff_ne_zero.mpr hc_ne).map MvPolynomial.C

/-- Submodule of homogeneous polynomials of total degree `N` in `M[x, y, z]`. -/
private noncomputable def homogSubmodule3 (M : Type*) [Field M] (N : ℕ) :
    Submodule M (MvPolynomial (Fin 3) M) :=
  (Finsupp.supported M M {m : Fin 3 →₀ ℕ | m 0 + m 1 + m 2 = N}).comap
    (MvPolynomial.basisMonomials (Fin 3) M).repr.toLinearMap

private lemma mem_homogSubmodule3_iff {N : ℕ} {P : MvPolynomial (Fin 3) M} :
    P ∈ homogSubmodule3 M N ↔ isWeightedHomog (fun _ : Fin 3 => 1) P N := by
  have hrepr : ∀ m, (MvPolynomial.basisMonomials (Fin 3) M).repr P m = P.coeff m := fun _ => rfl
  simp only [homogSubmodule3, Submodule.mem_comap, Finsupp.mem_supported, isWeightedHomog,
    monWeight, Set.subset_def, Finset.mem_coe, Set.mem_ofPred_eq, LinearEquiv.coe_toLinearMap]
  constructor
  · intro h m hm
    have hm' : m ∈ ((MvPolynomial.basisMonomials (Fin 3) M).repr P).support := by
      simpa [Finsupp.mem_support_iff, MvPolynomial.mem_support_iff, hrepr] using hm
    have hsum := h m hm'
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_three]
    simpa using hsum
  · intro h m hm
    have hm' : m ∈ P.support := by
      simpa [Finsupp.mem_support_iff, MvPolynomial.mem_support_iff, hrepr] using hm
    have hsum := h m hm'
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_three] at hsum
    simpa using hsum

private lemma card_pair_sum_le' (N : ℕ) :
    ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p => p.1 + p.2 ≤ N)).card =
      (N + 2).choose 2 := by
  induction N with
  | zero => decide
  | succ n ih =>
    have hsplit : ((Finset.range (n + 2) ×ˢ Finset.range (n + 2)).filter
          (fun p => p.1 + p.2 ≤ n + 1)) =
        ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 + p.2 ≤ n)) ∪
          (Finset.range (n + 2)).image (fun i => (i, n + 1 - i)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hi, hj⟩, hsum⟩
        by_cases hle : i + j ≤ n
        · left; exact ⟨⟨by omega, by omega⟩, hle⟩
        · right; exact ⟨i, hi, rfl, by omega⟩
      · rintro (⟨⟨hi, hj⟩, hsum⟩ | ⟨a, ha, rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hdisj : Disjoint
        ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 + p.2 ≤ n))
        ((Finset.range (n + 2)).image (fun i => (i, n + 1 - i))) := by
      rw [Finset.disjoint_left]
      intro ⟨i, j⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at h1 h2
      rcases h2 with ⟨a, _, rfl, rfl⟩
      omega
    have hinj : Set.InjOn (fun i => (i, n + 1 - i)) (Finset.range (n + 2)) := by
      intro a _ b _ h; exact congrArg Prod.fst h
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih, Finset.card_image_of_injOn hinj,
      Finset.card_range]
    have hch : (n + 1 + 2).choose 2 = (n + 2).choose 2 + (n + 2) := by
      rw [show n + 1 + 2 = n + 2 + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    omega

private lemma finite_and_finrank_homogSubmodule3 (N : ℕ) :
    Module.Finite M (homogSubmodule3 M N) ∧
      Module.finrank M (homogSubmodule3 M N) = (N + 2).choose 2 := by
  classical
  let idx := (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p => p.1 + p.2 ≤ N)
  let toExp : ℕ × ℕ → (Fin 3 →₀ ℕ) := fun p =>
    Finsupp.equivFunOnFinite.symm ![p.1, p.2, N - (p.1 + p.2)]
  let S : Set (Fin 3 →₀ ℕ) := {m : Fin 3 →₀ ℕ | m 0 + m 1 + m 2 = N}
  have hset : S = toExp '' (idx : Set (ℕ × ℕ)) := by
    ext m
    simp only [S, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, idx, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range]
    constructor
    · intro h
      refine ⟨(m 0, m 1), ⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩
      ext i; fin_cases i <;> simp [toExp]; omega
    · rintro ⟨⟨a, b⟩, ⟨_, hab⟩, rfl⟩
      simp [toExp]; omega
  have hinj : Function.Injective toExp := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have h0 := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h
    have h1 := congrArg (fun f : Fin 3 →₀ ℕ => f 1) h
    simp only [toExp, Finsupp.equivFunOnFinite, Equiv.coe_fn_symm_mk] at h0 h1
    exact Prod.ext h0 h1
  have hfin : Finite S := by rw [hset]; exact (Finset.finite_toSet idx).image toExp
  let _ : Fintype S := Fintype.ofFinite S
  have hcard : Fintype.card S = (N + 2).choose 2 := by
    rw [← Nat.card_eq_fintype_card, hset, Nat.card_image_of_injective hinj, Nat.card_coe_set_eq,
      Set.ncard_coe_finset, card_pair_sum_le']
  let eEquiv : homogSubmodule3 M N ≃ₗ[M] Finsupp.supported M M S :=
    (MvPolynomial.basisMonomials (Fin 3) M).repr.submoduleMap (homogSubmodule3 M N) ≪≫ₗ
      LinearEquiv.ofEq _ _ (by
        ext f
        simp only [Submodule.mem_map, homogSubmodule3, Submodule.mem_comap,
          LinearEquiv.coe_toLinearMap]
        constructor
        · rintro ⟨p, hp, rfl⟩; exact hp
        · intro hf
          exact ⟨(MvPolynomial.basisMonomials (Fin 3) M).repr.symm f,
            by rwa [LinearEquiv.apply_symm_apply], LinearEquiv.apply_symm_apply _ f⟩)
  let b : Module.Basis S M (Finsupp.supported M M S) :=
    Finsupp.basisSingleOne.map (Finsupp.supportedEquivFinsupp S).symm
  have : Module.Finite M (Finsupp.supported M M S) := Module.Finite.of_basis b
  exact ⟨Module.Finite.equiv eEquiv.symm,
    (eEquiv.finrank_eq.trans (Module.finrank_eq_card_basis b)).trans hcard⟩

/-- Affine Bézout dimension bound over an arbitrary field `M`: if `F, G ∈ M[x, y]` are nonzero
and relatively prime, then `finrank M (M[x, y] / (F, G)) ≤ F.totalDegree * G.totalDegree`. -/
theorem bezout_affine_finrank_le {F G : MvPolynomial (Fin 2) M}
    (hF : F ≠ 0) (hG : G ≠ 0) (hrel : IsRelPrime F G) :
    Module.finrank M
        (MvPolynomial (Fin 2) M ⧸ Ideal.span ({F, G} : Set (MvPolynomial (Fin 2) M))) ≤
      F.totalDegree * G.totalDegree := by
  classical
  let I := Ideal.span ({F, G} : Set (MvPolynomial (Fin 2) M))
  let Q := MvPolynomial (Fin 2) M ⧸ I
  have : Module.Finite M Q := finite_quot_of_isRelPrime hF hG hrel
  -- Lift a finite spanning set of `Q` to polynomials in `M[x, y]` and pick large degree `N`.
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := M) (M := Q)
  let lift : Q → MvPolynomial (Fin 2) M := fun q =>
    Classical.choose (Ideal.Quotient.mk_surjective q)
  have hlift : ∀ q : Q, Ideal.Quotient.mk I (lift q) = q := fun q =>
    Classical.choose_spec (Ideal.Quotient.mk_surjective q)
  let d₁ := F.totalDegree
  let d₂ := G.totalDegree
  let N := max (d₁ + d₂) (S.sup (fun q => (lift q).totalDegree))
  have hN_sum : d₁ + d₂ ≤ N := le_max_left _ _
  have hN_lift : ∀ q ∈ S, (lift q).totalDegree ≤ N := fun q hq =>
    (Finset.le_sup (f := fun x => (lift x).totalDegree) hq).trans (le_max_right _ _)
  let Fh := homog3 F d₁
  let Gh := homog3 G d₂
  have hFh_hom : isWeightedHomog (fun _ : Fin 3 => 1) Fh d₁ := isWeightedHomog_homog3 le_rfl
  have hGh_hom : isWeightedHomog (fun _ : Fin 3 => 1) Gh d₂ := isWeightedHomog_homog3 le_rfl
  have hGh_ne : Gh ≠ 0 := homog3_ne_zero hG
  have hrel_h : IsRelPrime Fh Gh := isRelPrime_homog3 hF hrel
  have : Module.Finite M (homogSubmodule3 M (N - d₁ - d₂)) :=
    (finite_and_finrank_homogSubmodule3 (M := M) (N - d₁ - d₂)).1
  have : Module.Finite M (homogSubmodule3 M (N - d₁)) :=
    (finite_and_finrank_homogSubmodule3 (M := M) (N - d₁)).1
  have : Module.Finite M (homogSubmodule3 M (N - d₂)) :=
    (finite_and_finrank_homogSubmodule3 (M := M) (N - d₂)).1
  have : Module.Finite M (homogSubmodule3 M N) :=
    (finite_and_finrank_homogSubmodule3 (M := M) N).1
  -- Surjective `M`-linear map `ψ : homogSubmodule3 M N →ₗ[M] Q`, `H ↦ mk (dehomog3 H)`.
  let ψ : homogSubmodule3 M N →ₗ[M] Q :=
    ((Ideal.Quotient.mkₐ M I).toLinearMap.comp dehomog3.toLinearMap).comp
      (homogSubmodule3 M N).subtype
  have hψ_surj : Function.Surjective ψ := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hS, Submodule.span_le]
    intro q hq
    refine ⟨⟨homog3 (lift q) N, mem_homogSubmodule3_iff.mpr
      (isWeightedHomog_homog3 (hN_lift q hq))⟩, ?_⟩
    change Ideal.Quotient.mk I (dehomog3 (homog3 (lift q) N)) = q
    rw [dehomog3_homog3, hlift q]
  have hkos := koszul_quot_finrank_le (M := M) (Q := Q)
    (V00 := homogSubmodule3 M (N - d₁ - d₂))
    (V10 := homogSubmodule3 M (N - d₁))
    (V01 := homogSubmodule3 M (N - d₂))
    (V11 := homogSubmodule3 M N)
    hGh_ne hrel_h
    (fun x hx => by
      rw [mem_homogSubmodule3_iff] at hx ⊢
      have := isWeightedHomog_mul hGh_hom hx
      rwa [show d₂ + (N - d₁ - d₂) = N - d₁ by omega] at this)
    (fun x hx => by
      rw [mem_homogSubmodule3_iff] at hx ⊢
      have h1 := isWeightedHomog_mul hFh_hom hx
      rw [show d₁ + (N - d₁ - d₂) = N - d₂ by omega] at h1
      simpa using isWeightedHomog_smul (-1 : M) h1)
    (fun x hx => by
      rw [mem_homogSubmodule3_iff] at hx ⊢
      have := isWeightedHomog_mul hx hFh_hom
      rwa [show N - d₁ + d₁ = N by omega] at this)
    (fun x hx => by
      rw [mem_homogSubmodule3_iff] at hx ⊢
      have := isWeightedHomog_mul hx hGh_hom
      rwa [show N - d₂ + d₂ = N by omega] at this)
    (fun A hA H hAH => by
      rw [mem_homogSubmodule3_iff] at hA ⊢
      by_cases hH0 : H = 0
      · rw [hH0]; exact isWeightedHomog_zero _ _
      · obtain ⟨kG, kH, hsum, hkG, hkH⟩ := isWeightedHomog_of_mul hGh_ne hH0 (hAH ▸ hA)
        obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hGh_ne
        have hkG_eq : kG = d₂ := (hkG m hm).symm.trans (hGh_hom m hm)
        rwa [show kH = N - d₁ - d₂ by omega] at hkH)
    ψ hψ_surj
    (fun A B => by
      change Ideal.Quotient.mk I (dehomog3 (A.val * Fh + B.val * Gh)) = 0
      rw [map_add, map_mul, map_mul, dehomog3_homog3, dehomog3_homog3,
        Ideal.Quotient.eq_zero_iff_mem]
      exact I.add_mem (I.mul_mem_left _ (Ideal.subset_span (Set.mem_insert F _)))
        (I.mul_mem_left _ (Ideal.subset_span (Set.mem_insert_of_mem F (Set.mem_singleton G)))))
  rw [(finite_and_finrank_homogSubmodule3 (M := M) (N - d₁ - d₂)).2,
    (finite_and_finrank_homogSubmodule3 (M := M) (N - d₁)).2,
    (finite_and_finrank_homogSubmodule3 (M := M) (N - d₂)).2,
    (finite_and_finrank_homogSubmodule3 (M := M) N).2] at hkos
  have h2ch : ∀ k : ℕ, 2 * (k + 2).choose 2 = (k + 2) * (k + 1) := by
    intro k
    have := Nat.choose_two_right (k + 2)
    have hmul : 2 * ((k + 2) * (k + 1) / 2) = (k + 2) * (k + 1) := by
      have heven : Even ((k + 2) * (k + 1)) := by
        rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
        · exact ⟨(2 * t + 3) * (t + 1), by ring⟩
      rcases heven with ⟨t, ht⟩
      omega
    simpa [this] using hmul
  have h1 := h2ch (N - d₁ - d₂)
  have h2 := h2ch (N - d₁)
  have h3 := h2ch (N - d₂)
  have h4 := h2ch N
  have hcast : ∀ a b : ℕ, b ≤ a → ((a - b : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) := fun a b h =>
    Int.ofNat_sub h
  zify [hN_sum, show d₁ ≤ N by omega, show d₂ ≤ N by omega,
    show d₂ ≤ N - d₁ by omega] at hkos h1 h2 h3 h4
  nlinarith

end AffineBezout

section BihomogBezout

variable {M : Type*} [Field M]

private def wFirst : Fin 4 → ℕ := ![1, 1, 0, 0]
private def wSecond : Fin 4 → ℕ := ![0, 0, 1, 1]

/-- Bihomogenization of `P ∈ M[x, y]` to bidegree `(a, b)` in `M[x₀, x₁, y₀, y₁]`. -/
private noncomputable def bihomog4 (P : MvPolynomial (Fin 2) M) (a b : ℕ) :
    MvPolynomial (Fin 4) M :=
  ∑ m ∈ P.support,
    MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm ![m 0, a - m 0, m 1, b - m 1])
      (P.coeff m)

/-- Bidehomogenization `M[x₀, x₁, y₀, y₁] →ₐ[M] M[x, y]` sending `x₁, y₁ ↦ 1`. -/
private noncomputable def bidehomog4 : MvPolynomial (Fin 4) M →ₐ[M] MvPolynomial (Fin 2) M :=
  MvPolynomial.aeval (fun i : Fin 4 =>
    match i with
    | ⟨0, _⟩ => MvPolynomial.X 0
    | ⟨1, _⟩ => (1 : MvPolynomial (Fin 2) M)
    | ⟨2, _⟩ => MvPolynomial.X 1
    | ⟨3, _⟩ => (1 : MvPolynomial (Fin 2) M))

private lemma bidehomog4_bihomog4 {P : MvPolynomial (Fin 2) M} {a b : ℕ} :
    bidehomog4 (bihomog4 P a b) = P := by
  classical
  rw [bihomog4, map_sum]
  conv_rhs => rw [P.as_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_four, Fin.prod_univ_two]
  simp [bidehomog4, MvPolynomial.algebraMap_eq]

private lemma coeff_bihomog4 {P : MvPolynomial (Fin 2) M} {a b : ℕ} (m : Fin 2 →₀ ℕ) :
    (bihomog4 P a b).coeff (Finsupp.equivFunOnFinite.symm ![m 0, a - m 0, m 1, b - m 1]) =
      P.coeff m := by
  classical
  rw [bihomog4, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  have hinj : ∀ s ∈ P.support,
      Finsupp.equivFunOnFinite.symm ![s 0, a - s 0, s 1, b - s 1] =
        Finsupp.equivFunOnFinite.symm ![m 0, a - m 0, m 1, b - m 1] ↔ s = m := by
    intro s _
    constructor
    · intro h
      have h0 := congrArg (fun f : Fin 4 →₀ ℕ => f 0) h
      have h2 := congrArg (fun f : Fin 4 →₀ ℕ => f 2) h
      ext i; fin_cases i
      · simpa using h0
      · simpa using h2
    · rintro rfl; rfl
  rw [Finset.sum_congr rfl (fun s hs => by rw [if_congr (hinj s hs) rfl rfl])]
  rw [Finset.sum_ite_eq']
  by_cases hm : m ∈ P.support
  · simp [hm]
  · simp [hm, Classical.not_not.mp (by rwa [← MvPolynomial.mem_support_iff] : ¬ P.coeff m ≠ 0)]

private lemma isWeightedHomog_bihomog4 {P : MvPolynomial (Fin 2) M} {a b : ℕ}
    (ha : MvPolynomial.degreeOf 0 P ≤ a) (hb : MvPolynomial.degreeOf 1 P ≤ b) :
    isWeightedHomog wFirst (bihomog4 P a b) a ∧ isWeightedHomog wSecond (bihomog4 P a b) b := by
  classical
  have hmem : ∀ s ∈ (bihomog4 P a b).support, ∃ m ∈ P.support,
      s = Finsupp.equivFunOnFinite.symm ![m 0, a - m 0, m 1, b - m 1] := by
    intro s hs
    rw [bihomog4, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hs
    have hex : ∃ m ∈ P.support,
        (MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm ![m 0, a - m 0, m 1, b - m 1])
          (P.coeff m)).coeff s ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hs (Finset.sum_eq_zero hall)
    rcases hex with ⟨m, hm, hne⟩
    rw [MvPolynomial.coeff_monomial] at hne
    refine ⟨m, hm, ?_⟩
    by_contra hne'
    exact hne (by simp [Ne.symm hne'])
  constructor
  · intro s hs
    rcases hmem s hs with ⟨m, hm, rfl⟩
    have hm0 : m 0 ≤ a := (MvPolynomial.le_degreeOf_of_mem_support 0 hm).trans ha
    simp only [monWeight]
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four]
    simp [wFirst]
    omega
  · intro s hs
    rcases hmem s hs with ⟨m, hm, rfl⟩
    have hm1 : m 1 ≤ b := (MvPolynomial.le_degreeOf_of_mem_support 1 hm).trans hb
    simp only [monWeight]
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four]
    simp [wSecond]
    omega

private lemma bihomog4_ne_zero {P : MvPolynomial (Fin 2) M} {a b : ℕ} (hP : P ≠ 0) :
    bihomog4 P a b ≠ 0 := by
  intro h0
  exact hP (by rw [← bidehomog4_bihomog4 (P := P) (a := a) (b := b), h0, map_zero])

private lemma not_X1_dvd_bihomog4 {P : MvPolynomial (Fin 2) M} (hP : P ≠ 0) :
    ¬ MvPolynomial.X (1 : Fin 4) ∣
      bihomog4 P (MvPolynomial.degreeOf 0 P) (MvPolynomial.degreeOf 1 P) := by
  classical
  rintro ⟨Q, hQ⟩
  have hne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup' hne (fun f : Fin 2 →₀ ℕ => f 0)
  have hdeg0 : MvPolynomial.degreeOf 0 P = m 0 := by
    rw [MvPolynomial.degreeOf_eq_sup, ← Finset.sup'_eq_sup hne, hmax]
  let s : Fin 4 →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm ![m 0, 0, m 1, MvPolynomial.degreeOf 1 P - m 1]
  have hs_coeff :
      (bihomog4 P (MvPolynomial.degreeOf 0 P) (MvPolynomial.degreeOf 1 P)).coeff s ≠ 0 := by
    have hs_eq : s = Finsupp.equivFunOnFinite.symm
        ![m 0, MvPolynomial.degreeOf 0 P - m 0, m 1, MvPolynomial.degreeOf 1 P - m 1] := by
      simp [s, hdeg0]
    rw [hs_eq, coeff_bihomog4]
    exact MvPolynomial.mem_support_iff.mp hm
  have hs_zero : (MvPolynomial.X (1 : Fin 4) * Q).coeff s = 0 := by
    by_contra hne0
    have hmem := MvPolynomial.support_mul (MvPolynomial.X (1 : Fin 4)) Q
      (MvPolynomial.mem_support_iff.mpr hne0)
    rcases Finset.mem_add.mp hmem with ⟨a, ha, b, _, hab⟩
    have ha_eq : a = Finsupp.single (1 : Fin 4) 1 := by
      rw [MvPolynomial.support_X] at ha; exact Finset.mem_singleton.mp ha
    have h1 := congrArg (fun f : Fin 4 →₀ ℕ => f 1) hab
    simp [ha_eq, s] at h1
  rw [hQ] at hs_coeff
  exact hs_coeff hs_zero

private lemma not_X3_dvd_bihomog4 {P : MvPolynomial (Fin 2) M} (hP : P ≠ 0) :
    ¬ MvPolynomial.X (3 : Fin 4) ∣
      bihomog4 P (MvPolynomial.degreeOf 0 P) (MvPolynomial.degreeOf 1 P) := by
  classical
  rintro ⟨Q, hQ⟩
  have hne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup' hne (fun f : Fin 2 →₀ ℕ => f 1)
  have hdeg1 : MvPolynomial.degreeOf 1 P = m 1 := by
    rw [MvPolynomial.degreeOf_eq_sup, ← Finset.sup'_eq_sup hne, hmax]
  let s : Fin 4 →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm ![m 0, MvPolynomial.degreeOf 0 P - m 0, m 1, 0]
  have hs_coeff :
      (bihomog4 P (MvPolynomial.degreeOf 0 P) (MvPolynomial.degreeOf 1 P)).coeff s ≠ 0 := by
    have hs_eq : s = Finsupp.equivFunOnFinite.symm
        ![m 0, MvPolynomial.degreeOf 0 P - m 0, m 1, MvPolynomial.degreeOf 1 P - m 1] := by
      simp [s, hdeg1]
    rw [hs_eq, coeff_bihomog4]
    exact MvPolynomial.mem_support_iff.mp hm
  have hs_zero : (MvPolynomial.X (3 : Fin 4) * Q).coeff s = 0 := by
    by_contra hne0
    have hmem := MvPolynomial.support_mul (MvPolynomial.X (3 : Fin 4)) Q
      (MvPolynomial.mem_support_iff.mpr hne0)
    rcases Finset.mem_add.mp hmem with ⟨a, ha, b, _, hab⟩
    have ha_eq : a = Finsupp.single (3 : Fin 4) 1 := by
      rw [MvPolynomial.support_X] at ha; exact Finset.mem_singleton.mp ha
    have h3 := congrArg (fun f : Fin 4 →₀ ℕ => f 3) hab
    simp [ha_eq, s] at h3
  rw [hQ] at hs_coeff
  exact hs_coeff hs_zero

/-- If `H ∈ M[x₀, x₁, y₀, y₁]` is bihomogeneous of bidegree `(k₁, k₂)` and `bidehomog4 H = C c`,
then `H = C c * x₁^k₁ * y₁^k₂`. -/
private lemma eq_C_mul_X1_X3_of_bidehomog4_eq_C {H : MvPolynomial (Fin 4) M} {k₁ k₂ : ℕ} {c : M}
    (hH1 : isWeightedHomog wFirst H k₁) (hH2 : isWeightedHomog wSecond H k₂)
    (hde : bidehomog4 H = MvPolynomial.C c) :
    H = MvPolynomial.C c * MvPolynomial.X (1 : Fin 4) ^ k₁ * MvPolynomial.X (3 : Fin 4) ^ k₂ := by
  classical
  have hde_coeff : ∀ a b : ℕ, a ≤ k₁ → b ≤ k₂ →
      (bidehomog4 H).coeff (Finsupp.equivFunOnFinite.symm ![a, b]) =
        H.coeff (Finsupp.equivFunOnFinite.symm ![a, k₁ - a, b, k₂ - b]) := by
    intro a b ha hb
    conv_lhs => rw [H.as_sum, map_sum]
    rw [MvPolynomial.coeff_sum]
    have hterm : ∀ s ∈ H.support,
        (bidehomog4 (MvPolynomial.monomial s (H.coeff s))).coeff
            (Finsupp.equivFunOnFinite.symm ![a, b]) =
          if s = Finsupp.equivFunOnFinite.symm ![a, k₁ - a, b, k₂ - b] then H.coeff s else 0 := by
      intro s hs
      have hws1 : s 0 + s 1 = k₁ := by
        have := hH1 s hs
        simp only [monWeight] at this
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at this
        simpa [wFirst] using this
      have hws2 : s 2 + s 3 = k₂ := by
        have := hH2 s hs
        simp only [monWeight] at this
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at this
        simpa [wSecond] using this
      have hmon : bidehomog4 (MvPolynomial.monomial s (H.coeff s)) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![s 0, s 2]) (H.coeff s) := by
        rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_four, Fin.prod_univ_two]
        simp [bidehomog4, MvPolynomial.algebraMap_eq]
      rw [hmon, MvPolynomial.coeff_monomial]
      have hiff : Finsupp.equivFunOnFinite.symm ![s 0, s 2] =
            Finsupp.equivFunOnFinite.symm ![a, b] ↔
          s = Finsupp.equivFunOnFinite.symm ![a, k₁ - a, b, k₂ - b] := by
        constructor
        · intro h
          have h0 : s 0 = a := by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
          have h2 : s 2 = b := by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
          ext i; fin_cases i
          · simpa using h0
          · simp; omega
          · simpa using h2
          · simp; omega
        · intro h
          have h0 := congrArg (fun f : Fin 4 →₀ ℕ => f 0) h
          have h2 := congrArg (fun f : Fin 4 →₀ ℕ => f 2) h
          ext i; fin_cases i
          · simpa using h0
          · simpa using h2
      exact if_congr hiff rfl rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases hm : Finsupp.equivFunOnFinite.symm ![a, k₁ - a, b, k₂ - b] ∈ H.support
    · simp [hm]
    · simp [hm, Classical.not_not.mp (by rwa [← MvPolynomial.mem_support_iff] : ¬ H.coeff _ ≠ 0)]
  ext s
  have hRHS : (MvPolynomial.C c * MvPolynomial.X (1 : Fin 4) ^ k₁ *
        MvPolynomial.X (3 : Fin 4) ^ k₂).coeff s =
      if s = Finsupp.equivFunOnFinite.symm ![0, k₁, 0, k₂] then c else 0 := by
    have hmon : MvPolynomial.C c * MvPolynomial.X (1 : Fin 4) ^ k₁ *
          MvPolynomial.X (3 : Fin 4) ^ k₂ =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![0, k₁, 0, k₂]) c := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_four]
      simp [mul_assoc]
    rw [hmon, MvPolynomial.coeff_monomial]
    simp only [eq_comm]
  rw [hRHS]
  by_cases hs : s ∈ H.support
  · have hws1 : s 0 + s 1 = k₁ := by
      have := hH1 s hs
      simp only [monWeight] at this
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at this
      simpa [wFirst] using this
    have hws2 : s 2 + s 3 = k₂ := by
      have := hH2 s hs
      simp only [monWeight] at this
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at this
      simpa [wSecond] using this
    have hs_eq : s = Finsupp.equivFunOnFinite.symm ![s 0, k₁ - s 0, s 2, k₂ - s 2] := by
      ext i; fin_cases i <;> simp <;> omega
    have hcoeff := hde_coeff (s 0) (s 2) (by omega) (by omega)
    rw [← hs_eq, hde, MvPolynomial.coeff_C] at hcoeff
    by_cases h0 : s = Finsupp.equivFunOnFinite.symm ![0, k₁, 0, k₂]
    · rw [ite_eq_left h0]
      have h00 : (0 : Fin 2 →₀ ℕ) = Finsupp.equivFunOnFinite.symm ![s 0, s 2] := by
        ext i; fin_cases i <;> simp [h0]
      rw [ite_eq_left h00] at hcoeff
      exact hcoeff.symm
    · rw [ite_eq_right h0]
      have h00 : ¬ (0 : Fin 2 →₀ ℕ) = Finsupp.equivFunOnFinite.symm ![s 0, s 2] := by
        intro heq
        apply h0
        have hs0 : s 0 = 0 := by simpa using (congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq).symm
        have hs2 : s 2 = 0 := by simpa using (congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq).symm
        ext i; fin_cases i <;> simp [hs0, hs2] <;> omega
      rw [ite_eq_right h00] at hcoeff
      exact hcoeff.symm
  · have hH0 : H.coeff s = 0 :=
      Classical.not_not.mp (mt MvPolynomial.mem_support_iff.mpr hs)
    rw [hH0]
    by_cases h0 : s = Finsupp.equivFunOnFinite.symm ![0, k₁, 0, k₂]
    · rw [ite_eq_left h0]
      have hcoeff := hde_coeff 0 0 (Nat.zero_le k₁) (Nat.zero_le k₂)
      have hs0 : Finsupp.equivFunOnFinite.symm ![0, k₁ - 0, 0, k₂ - 0] = s := by
        rw [h0]; simp
      rw [hs0, hH0, hde, MvPolynomial.coeff_C] at hcoeff
      have h00 : (0 : Fin 2 →₀ ℕ) = Finsupp.equivFunOnFinite.symm ![0, 0] := by
        ext i; fin_cases i <;> simp
      rw [ite_eq_left h00] at hcoeff
      exact hcoeff.symm
    · rw [ite_eq_right h0]

private lemma isRelPrime_bihomog4 {F G : MvPolynomial (Fin 2) M}
    (hF : F ≠ 0) (hrel : IsRelPrime F G) :
    IsRelPrime
      (bihomog4 F (MvPolynomial.degreeOf 0 F) (MvPolynomial.degreeOf 1 F))
      (bihomog4 G (MvPolynomial.degreeOf 0 G) (MvPolynomial.degreeOf 1 G)) := by
  intro H hHF hHG
  have hFb_ne := bihomog4_ne_zero (a := MvPolynomial.degreeOf 0 F)
    (b := MvPolynomial.degreeOf 1 F) hF
  rcases hHF with ⟨Q₁, hQ₁⟩
  rcases hHG with ⟨Q₂, hQ₂⟩
  have hH_ne : H ≠ 0 := fun h0 => hFb_ne (by rw [hQ₁, h0, zero_mul])
  have hQ₁_ne : Q₁ ≠ 0 := fun h0 => hFb_ne (by rw [hQ₁, h0, mul_zero])
  have ⟨hF1, hF2⟩ := isWeightedHomog_bihomog4 (P := F) le_rfl le_rfl
  obtain ⟨k₁, _, _, hH1, _⟩ := isWeightedHomog_of_mul hH_ne hQ₁_ne (hQ₁ ▸ hF1)
  obtain ⟨k₂, _, _, hH2, _⟩ := isWeightedHomog_of_mul hH_ne hQ₁_ne (hQ₁ ▸ hF2)
  have hdeF : bidehomog4 H ∣ F := ⟨bidehomog4 Q₁, by
    have := congrArg bidehomog4 hQ₁
    rwa [bidehomog4_bihomog4, map_mul] at this⟩
  have hdeG : bidehomog4 H ∣ G := ⟨bidehomog4 Q₂, by
    have := congrArg bidehomog4 hQ₂
    rwa [bidehomog4_bihomog4, map_mul] at this⟩
  have hunit_de : IsUnit (bidehomog4 H) := hrel hdeF hdeG
  obtain ⟨c, hc_ne, hc_eq⟩ : ∃ c : M, c ≠ 0 ∧ bidehomog4 H = MvPolynomial.C c := by
    rcases hunit_de with ⟨u, hu⟩
    have hmul : bidehomog4 H * (↑u⁻¹ : MvPolynomial (Fin 2) M) = 1 := by
      rw [← hu]; exact u.mul_inv
    have hne1 : bidehomog4 H ≠ 0 := fun h0 => by simp [h0] at hmul
    have hne2 : (↑u⁻¹ : MvPolynomial (Fin 2) M) ≠ 0 := fun h0 => by simp [h0] at hmul
    have hdeg0 : (bidehomog4 H).totalDegree = 0 := by
      have hsum := MvPolynomial.totalDegree_mul_of_isDomain hne1 hne2
      rw [hmul, MvPolynomial.totalDegree_one] at hsum
      omega
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
    refine ⟨(bidehomog4 H).coeff 0, ?_, hC⟩
    intro hc0
    exact hne1 (by rw [hC, hc0, map_zero])
  have hH_eq := eq_C_mul_X1_X3_of_bidehomog4_eq_C hH1 hH2 hc_eq
  have hk₁0 : k₁ = 0 := by
    by_contra hk
    have hdvd : MvPolynomial.X (1 : Fin 4) ∣ H := by
      rw [hH_eq]
      refine ⟨MvPolynomial.C c * MvPolynomial.X (1 : Fin 4) ^ (k₁ - 1) *
        MvPolynomial.X (3 : Fin 4) ^ k₂, ?_⟩
      have : (MvPolynomial.X (1 : Fin 4) : MvPolynomial (Fin 4) M) ^ k₁ =
          MvPolynomial.X (1 : Fin 4) * MvPolynomial.X (1 : Fin 4) ^ (k₁ - 1) := by
        conv_lhs => rw [← Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hk), pow_succ']
        rfl
      rw [this]; ring
    exact not_X1_dvd_bihomog4 hF (dvd_trans hdvd ⟨Q₁, hQ₁⟩)
  have hk₂0 : k₂ = 0 := by
    by_contra hk
    have hdvd : MvPolynomial.X (3 : Fin 4) ∣ H := by
      rw [hH_eq]
      refine ⟨MvPolynomial.C c * MvPolynomial.X (1 : Fin 4) ^ k₁ *
        MvPolynomial.X (3 : Fin 4) ^ (k₂ - 1), ?_⟩
      have : (MvPolynomial.X (3 : Fin 4) : MvPolynomial (Fin 4) M) ^ k₂ =
          MvPolynomial.X (3 : Fin 4) * MvPolynomial.X (3 : Fin 4) ^ (k₂ - 1) := by
        conv_lhs => rw [← Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hk), pow_succ']
        rfl
      rw [this]; ring
    exact not_X3_dvd_bihomog4 hF (dvd_trans hdvd ⟨Q₁, hQ₁⟩)
  rw [hH_eq, hk₁0, hk₂0, pow_zero, pow_zero, mul_one, mul_one]
  exact (isUnit_iff_ne_zero.mpr hc_ne).map MvPolynomial.C

/-- Submodule of bihomogeneous polynomials of bidegree `(N₁, N₂)` in `M[x₀, x₁, y₀, y₁]`. -/
private noncomputable def bihomogSubmodule4 (M : Type*) [Field M] (N₁ N₂ : ℕ) :
    Submodule M (MvPolynomial (Fin 4) M) :=
  (Finsupp.supported M M {m : Fin 4 →₀ ℕ | m 0 + m 1 = N₁ ∧ m 2 + m 3 = N₂}).comap
    (MvPolynomial.basisMonomials (Fin 4) M).repr.toLinearMap

private lemma mem_bihomogSubmodule4_iff {N₁ N₂ : ℕ} {P : MvPolynomial (Fin 4) M} :
    P ∈ bihomogSubmodule4 M N₁ N₂ ↔
      isWeightedHomog wFirst P N₁ ∧ isWeightedHomog wSecond P N₂ := by
  have hrepr : ∀ m, (MvPolynomial.basisMonomials (Fin 4) M).repr P m = P.coeff m := fun _ => rfl
  simp only [bihomogSubmodule4, Submodule.mem_comap, Finsupp.mem_supported, isWeightedHomog,
    monWeight, Set.subset_def, Finset.mem_coe, Set.mem_ofPred_eq, LinearEquiv.coe_toLinearMap]
  constructor
  · intro h
    constructor
    · intro m hm
      have hm' : m ∈ ((MvPolynomial.basisMonomials (Fin 4) M).repr P).support := by
        simpa [Finsupp.mem_support_iff, MvPolynomial.mem_support_iff, hrepr] using hm
      have hsum := (h m hm').1
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four]
      simpa [wFirst] using hsum
    · intro m hm
      have hm' : m ∈ ((MvPolynomial.basisMonomials (Fin 4) M).repr P).support := by
        simpa [Finsupp.mem_support_iff, MvPolynomial.mem_support_iff, hrepr] using hm
      have hsum := (h m hm').2
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four]
      simpa [wSecond] using hsum
  · intro ⟨h1, h2⟩ m hm
    have hm' : m ∈ P.support := by
      simpa [Finsupp.mem_support_iff, MvPolynomial.mem_support_iff, hrepr] using hm
    have hs1 := h1 m hm'
    have hs2 := h2 m hm'
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at hs1 hs2
    exact ⟨by simpa [wFirst] using hs1, by simpa [wSecond] using hs2⟩

private lemma finite_and_finrank_bihomogSubmodule4 (N₁ N₂ : ℕ) :
    Module.Finite M (bihomogSubmodule4 M N₁ N₂) ∧
      Module.finrank M (bihomogSubmodule4 M N₁ N₂) = (N₁ + 1) * (N₂ + 1) := by
  classical
  let idx := Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1)
  let toExp : ℕ × ℕ → (Fin 4 →₀ ℕ) := fun p =>
    Finsupp.equivFunOnFinite.symm ![p.1, N₁ - p.1, p.2, N₂ - p.2]
  let S : Set (Fin 4 →₀ ℕ) := {m : Fin 4 →₀ ℕ | m 0 + m 1 = N₁ ∧ m 2 + m 3 = N₂}
  have hset : S = toExp '' (idx : Set (ℕ × ℕ)) := by
    ext m
    simp only [S, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, idx, Finset.mem_product,
      Finset.mem_range]
    constructor
    · intro ⟨h1, h2⟩
      refine ⟨(m 0, m 2), ⟨by omega, by omega⟩, ?_⟩
      ext i; fin_cases i <;> simp [toExp] <;> omega
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      simp [toExp]; omega
  have hinj : Function.Injective toExp := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have h0 := congrArg (fun f : Fin 4 →₀ ℕ => f 0) h
    have h2 := congrArg (fun f : Fin 4 →₀ ℕ => f 2) h
    simp only [toExp, Finsupp.equivFunOnFinite, Equiv.coe_fn_symm_mk] at h0 h2
    exact Prod.ext h0 h2
  have hfin : Finite S := by rw [hset]; exact (Finset.finite_toSet idx).image toExp
  let _ : Fintype S := Fintype.ofFinite S
  have hcard : Fintype.card S = (N₁ + 1) * (N₂ + 1) := by
    rw [← Nat.card_eq_fintype_card, hset, Nat.card_image_of_injective hinj, Nat.card_coe_set_eq,
      Set.ncard_coe_finset, Finset.card_product, Finset.card_range, Finset.card_range]
  let eEquiv : bihomogSubmodule4 M N₁ N₂ ≃ₗ[M] Finsupp.supported M M S :=
    (MvPolynomial.basisMonomials (Fin 4) M).repr.submoduleMap (bihomogSubmodule4 M N₁ N₂) ≪≫ₗ
      LinearEquiv.ofEq _ _ (by
        ext f
        simp only [Submodule.mem_map, bihomogSubmodule4, Submodule.mem_comap,
          LinearEquiv.coe_toLinearMap]
        constructor
        · rintro ⟨p, hp, rfl⟩; exact hp
        · intro hf
          exact ⟨(MvPolynomial.basisMonomials (Fin 4) M).repr.symm f,
            by rwa [LinearEquiv.apply_symm_apply], LinearEquiv.apply_symm_apply _ f⟩)
  let b : Module.Basis S M (Finsupp.supported M M S) :=
    Finsupp.basisSingleOne.map (Finsupp.supportedEquivFinsupp S).symm
  have : Module.Finite M (Finsupp.supported M M S) := Module.Finite.of_basis b
  exact ⟨Module.Finite.equiv eEquiv.symm,
    (eEquiv.finrank_eq.trans (Module.finrank_eq_card_basis b)).trans hcard⟩

/-- Bihomogeneous Bézout dimension bound over an arbitrary field `M`: if `F, G ∈ M[x, y]` are
nonzero and relatively prime, then
`finrank M (M[x, y] / (F, G)) ≤ deg₀ F * deg₁ G + deg₁ F * deg₀ G`. -/
theorem bezout_bihomog_finrank_le {F G : MvPolynomial (Fin 2) M}
    (hF : F ≠ 0) (hG : G ≠ 0) (hrel : IsRelPrime F G) :
    Module.finrank M
        (MvPolynomial (Fin 2) M ⧸ Ideal.span ({F, G} : Set (MvPolynomial (Fin 2) M))) ≤
      MvPolynomial.degreeOf 0 F * MvPolynomial.degreeOf 1 G +
        MvPolynomial.degreeOf 1 F * MvPolynomial.degreeOf 0 G := by
  classical
  let I := Ideal.span ({F, G} : Set (MvPolynomial (Fin 2) M))
  let Q := MvPolynomial (Fin 2) M ⧸ I
  have : Module.Finite M Q := finite_quot_of_isRelPrime hF hG hrel
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := M) (M := Q)
  let lift : Q → MvPolynomial (Fin 2) M := fun q =>
    Classical.choose (Ideal.Quotient.mk_surjective q)
  have hlift : ∀ q : Q, Ideal.Quotient.mk I (lift q) = q := fun q =>
    Classical.choose_spec (Ideal.Quotient.mk_surjective q)
  let a₁ := MvPolynomial.degreeOf 0 F
  let b₁ := MvPolynomial.degreeOf 1 F
  let a₂ := MvPolynomial.degreeOf 0 G
  let b₂ := MvPolynomial.degreeOf 1 G
  let N₁ := max (a₁ + a₂) (S.sup (fun q => MvPolynomial.degreeOf 0 (lift q)))
  let N₂ := max (b₁ + b₂) (S.sup (fun q => MvPolynomial.degreeOf 1 (lift q)))
  have hN₁_sum : a₁ + a₂ ≤ N₁ := le_max_left _ _
  have hN₂_sum : b₁ + b₂ ≤ N₂ := le_max_left _ _
  have hN₁_lift : ∀ q ∈ S, MvPolynomial.degreeOf 0 (lift q) ≤ N₁ := fun q hq =>
    (Finset.le_sup (f := fun x => MvPolynomial.degreeOf 0 (lift x)) hq).trans (le_max_right _ _)
  have hN₂_lift : ∀ q ∈ S, MvPolynomial.degreeOf 1 (lift q) ≤ N₂ := fun q hq =>
    (Finset.le_sup (f := fun x => MvPolynomial.degreeOf 1 (lift x)) hq).trans (le_max_right _ _)
  let Fb := bihomog4 F a₁ b₁
  let Gb := bihomog4 G a₂ b₂
  have ⟨hFb1, hFb2⟩ := isWeightedHomog_bihomog4 (P := F) le_rfl le_rfl
  have ⟨hGb1, hGb2⟩ := isWeightedHomog_bihomog4 (P := G) le_rfl le_rfl
  have hGb_ne : Gb ≠ 0 := bihomog4_ne_zero hG
  have hrel_b : IsRelPrime Fb Gb := isRelPrime_bihomog4 hF hrel
  have : Module.Finite M (bihomogSubmodule4 M (N₁ - a₁ - a₂) (N₂ - b₁ - b₂)) :=
    (finite_and_finrank_bihomogSubmodule4 (M := M) (N₁ - a₁ - a₂) (N₂ - b₁ - b₂)).1
  have : Module.Finite M (bihomogSubmodule4 M (N₁ - a₁) (N₂ - b₁)) :=
    (finite_and_finrank_bihomogSubmodule4 (M := M) (N₁ - a₁) (N₂ - b₁)).1
  have : Module.Finite M (bihomogSubmodule4 M (N₁ - a₂) (N₂ - b₂)) :=
    (finite_and_finrank_bihomogSubmodule4 (M := M) (N₁ - a₂) (N₂ - b₂)).1
  have : Module.Finite M (bihomogSubmodule4 M N₁ N₂) :=
    (finite_and_finrank_bihomogSubmodule4 (M := M) N₁ N₂).1
  let ψ : bihomogSubmodule4 M N₁ N₂ →ₗ[M] Q :=
    ((Ideal.Quotient.mkₐ M I).toLinearMap.comp bidehomog4.toLinearMap).comp
      (bihomogSubmodule4 M N₁ N₂).subtype
  have hψ_surj : Function.Surjective ψ := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hS, Submodule.span_le]
    intro q hq
    refine ⟨⟨bihomog4 (lift q) N₁ N₂, mem_bihomogSubmodule4_iff.mpr
      (isWeightedHomog_bihomog4 (hN₁_lift q hq) (hN₂_lift q hq))⟩, ?_⟩
    change Ideal.Quotient.mk I (bidehomog4 (bihomog4 (lift q) N₁ N₂)) = q
    rw [bidehomog4_bihomog4, hlift q]
  have hkos := koszul_quot_finrank_le (M := M) (Q := Q)
    (V00 := bihomogSubmodule4 M (N₁ - a₁ - a₂) (N₂ - b₁ - b₂))
    (V10 := bihomogSubmodule4 M (N₁ - a₁) (N₂ - b₁))
    (V01 := bihomogSubmodule4 M (N₁ - a₂) (N₂ - b₂))
    (V11 := bihomogSubmodule4 M N₁ N₂)
    hGb_ne hrel_b
    (fun x hx => by
      rw [mem_bihomogSubmodule4_iff] at hx ⊢
      exact ⟨by
        have := isWeightedHomog_mul hGb1 hx.1
        rwa [show a₂ + (N₁ - a₁ - a₂) = N₁ - a₁ by omega] at this, by
        have := isWeightedHomog_mul hGb2 hx.2
        rwa [show b₂ + (N₂ - b₁ - b₂) = N₂ - b₁ by omega] at this⟩)
    (fun x hx => by
      rw [mem_bihomogSubmodule4_iff] at hx ⊢
      exact ⟨by
        have h1 := isWeightedHomog_mul hFb1 hx.1
        rw [show a₁ + (N₁ - a₁ - a₂) = N₁ - a₂ by omega] at h1
        simpa using isWeightedHomog_smul (-1 : M) h1, by
        have h2 := isWeightedHomog_mul hFb2 hx.2
        rw [show b₁ + (N₂ - b₁ - b₂) = N₂ - b₂ by omega] at h2
        simpa using isWeightedHomog_smul (-1 : M) h2⟩)
    (fun x hx => by
      rw [mem_bihomogSubmodule4_iff] at hx ⊢
      exact ⟨by
        have := isWeightedHomog_mul hx.1 hFb1
        rwa [show N₁ - a₁ + a₁ = N₁ by omega] at this, by
        have := isWeightedHomog_mul hx.2 hFb2
        rwa [show N₂ - b₁ + b₁ = N₂ by omega] at this⟩)
    (fun x hx => by
      rw [mem_bihomogSubmodule4_iff] at hx ⊢
      exact ⟨by
        have := isWeightedHomog_mul hx.1 hGb1
        rwa [show N₁ - a₂ + a₂ = N₁ by omega] at this, by
        have := isWeightedHomog_mul hx.2 hGb2
        rwa [show N₂ - b₂ + b₂ = N₂ by omega] at this⟩)
    (fun A hA H hAH => by
      rw [mem_bihomogSubmodule4_iff] at hA ⊢
      by_cases hH0 : H = 0
      · rw [hH0]; exact ⟨isWeightedHomog_zero _ _, isWeightedHomog_zero _ _⟩
      · obtain ⟨kG1, kH1, hsum1, hkG1, hkH1⟩ := isWeightedHomog_of_mul hGb_ne hH0 (hAH ▸ hA.1)
        obtain ⟨kG2, kH2, hsum2, hkG2, hkH2⟩ := isWeightedHomog_of_mul hGb_ne hH0 (hAH ▸ hA.2)
        obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hGb_ne
        have hkG1_eq : kG1 = a₂ := (hkG1 m hm).symm.trans (hGb1 m hm)
        have hkG2_eq : kG2 = b₂ := (hkG2 m hm).symm.trans (hGb2 m hm)
        exact ⟨by rwa [show kH1 = N₁ - a₁ - a₂ by omega] at hkH1,
          by rwa [show kH2 = N₂ - b₁ - b₂ by omega] at hkH2⟩)
    ψ hψ_surj
    (fun A B => by
      change Ideal.Quotient.mk I (bidehomog4 (A.val * Fb + B.val * Gb)) = 0
      rw [map_add, map_mul, map_mul, bidehomog4_bihomog4, bidehomog4_bihomog4,
        Ideal.Quotient.eq_zero_iff_mem]
      exact I.add_mem (I.mul_mem_left _ (Ideal.subset_span (Set.mem_insert F _)))
        (I.mul_mem_left _ (Ideal.subset_span (Set.mem_insert_of_mem F (Set.mem_singleton G)))))
  rw [(finite_and_finrank_bihomogSubmodule4 (M := M) (N₁ - a₁ - a₂) (N₂ - b₁ - b₂)).2,
    (finite_and_finrank_bihomogSubmodule4 (M := M) (N₁ - a₁) (N₂ - b₁)).2,
    (finite_and_finrank_bihomogSubmodule4 (M := M) (N₁ - a₂) (N₂ - b₂)).2,
    (finite_and_finrank_bihomogSubmodule4 (M := M) N₁ N₂).2] at hkos
  zify [hN₁_sum, hN₂_sum, show a₁ ≤ N₁ by omega, show a₂ ≤ N₁ by omega,
    show a₂ ≤ N₁ - a₁ by omega, show b₁ ≤ N₂ by omega, show b₂ ≤ N₂ by omega,
    show b₂ ≤ N₂ - b₁ by omega] at hkos
  nlinarith

end BihomogBezout

end Paley.Incidence

end
