/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Paley.Incidence.KoszulBezout

/-!
# Curve degrees in the three-variable chart

The coordinates are Y, b and c in that order.
A generic fiber counts each component with its local length and residue field degree.
This gives both bounds in (rich5) and (rich7) over an arbitrary coefficient field.
-/

open scoped nonZeroDivisors
open MvPolynomial IsLocalRing

public section

namespace Paley.Incidence

noncomputable section

variable {L : Type*} [Field L]

/-- Degree in the first coordinate Y. -/
@[expose] def degY3 (P : MvPolynomial (Fin 3) L) : ℕ := degreeOf 0 P

/-- Total degree in b and c, ignoring Y. -/
@[expose] def degBC3 (P : MvPolynomial (Fin 3) L) : ℕ :=
  P.support.sup fun m => m 1 + m 2

/-- The multiplicity of the component p in the scheme cut out by I. -/
@[expose] def localLen (I p : Ideal (MvPolynomial (Fin 3) L)) [p.IsPrime] : ℕ :=
  (Module.length (Localization.AtPrime p)
    (Localization.AtPrime p ⧸ I.map (algebraMap _ (Localization.AtPrime p)))).toNat

/-- At a minimal prime, the quotient of the local ring is Artinian. -/
theorem localLen_ne_top_of_mem_minimalPrimes {I p : Ideal (MvPolynomial (Fin 3) L)}
    [p.IsPrime] (hp : p ∈ I.minimalPrimes) :
    Module.length (Localization.AtPrime p)
      (Localization.AtPrime p ⧸ I.map (algebraMap _ (Localization.AtPrime p))) ≠ ⊤ := by
  let R := Localization.AtPrime p
  let J := I.map (algebraMap _ R)
  have hm : maximalIdeal R ∈ J.minimalPrimes := by
    unfold J
    rw [IsLocalization.minimalPrimes_map p.primeCompl R,
      Set.mem_preimage, IsLocalization.AtPrime.under_maximalIdeal R p]
    exact hp
  have : IsArtinianRing (R ⧸ J) :=
    quotient_artinian_of_mem_minimalPrimes_of_isLocalRing J hm
  rw [Module.length_eq_of_surjective (R := R ⧸ J) Ideal.Quotient.mk_surjective]
  exact Module.length_ne_top

/-- Each component contributes positive multiplicity. -/
theorem one_le_localLen_of_mem_minimalPrimes {I p : Ideal (MvPolynomial (Fin 3) L)}
    [p.IsPrime] (hp : p ∈ I.minimalPrimes) : 1 ≤ localLen I p := by
  let R := Localization.AtPrime p
  have h : I.map (algebraMap _ R) ≤ maximalIdeal R := by
    rw [Ideal.map_le_iff_le_comap, ← Ideal.under_def, IsLocalization.AtPrime.under_maximalIdeal R p]
    exact hp.1.2
  have : Nontrivial (R ⧸ I.map (algebraMap _ R)) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' h)
  exact ENat.toNat_pos Module.length_pos.ne' (localLen_ne_top_of_mem_minimalPrimes hp)

section Artinian

variable (M A : Type*) [Field M] [CommRing A] [Algebra M A] [Module.Finite M A]

private lemma local_finrank [IsLocalRing A] :
    Module.finrank M A =
      (Module.length A A).toNat * Module.finrank M (ResidueField A) := by
  have h : Module.length (ResidueField M) (ResidueField A) =
      Module.length M (ResidueField A) :=
    (Module.length_eq_of_surjective (R := ResidueField M) residue_surjective).symm
  have e := length_restrictScalars M A A
  rw [h, Module.length_eq_finrank M A, Module.length_eq_finrank M (ResidueField A)] at e
  simpa using congrArg ENat.toNat e

private lemma finite_atPrime (m : Ideal A) [m.IsPrime] :
    Module.Finite M (Localization.AtPrime m) := by
  have : IsArtinianRing A := .of_finite M A
  exact Module.Finite.of_surjective (Algebra.algHom M A (Localization.AtPrime m)).toLinearMap
    (IsArtinianRing.localization_surjective m.primeCompl _)

/-- The dimension of a finite algebra counts all its closed points with their lengths
and residue field degrees, including over imperfect fields. -/
theorem finrank_eq_sum_localLen_mul_finrank [Fintype (MaximalSpectrum A)] :
    Module.finrank M A = ∑ m : MaximalSpectrum A,
      (Module.length (Localization.AtPrime m.asIdeal) (Localization.AtPrime m.asIdeal)).toNat *
        Module.finrank M (ResidueField (Localization.AtPrime m.asIdeal)) := by
  have : IsArtinianRing A := .of_finite M A
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_nilradical A
  let e := (IsArtinianRing.quotNilradicalPowEquivPi A n).restrictScalars M
  have h : Module.finrank M A = Module.finrank M (A ⧸ nilradical A ^ n) := by
    rw [hn]
    exact (AlgEquiv.quotientBot M A).symm.toLinearEquiv.finrank_eq
  rw [h, e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun m _ => ?_
  let B := Localization.AtPrime m.asIdeal
  have : Module.Finite M B := finite_atPrime M A _
  have : IsArtinianRing B := .of_finite M B
  have hb : maximalIdeal B ^ n = ⊥ := by
    have hmap : (nilradical A).map (algebraMap A B) = maximalIdeal B := by
      rw [← Ring.KrullDimLE.nilradical_eq_maximalIdeal, nilradical, nilradical,
        IsLocalization.map_radical m.asIdeal.primeCompl, Ideal.zero_eq_bot,
        Ideal.map_bot, Ideal.zero_eq_bot]
    rw [← hmap, ← Ideal.map_pow, hn, Ideal.zero_eq_bot, Ideal.map_bot]
  let f := (IsLocalization.AtPrime.equivQuotMaximalIdealPow m.asIdeal B n).restrictScalars M
  rw [f.toLinearEquiv.finrank_eq, hb, (AlgEquiv.quotientBot M B).toLinearEquiv.finrank_eq]
  exact local_finrank M B

end Artinian

section Transport

variable {R S : Type*} [CommRing R] [CommRing S]

private def multAt (I p : Ideal R) [p.IsPrime] : ℕ :=
  (Module.length (Localization.AtPrime p)
    (Localization.AtPrime p ⧸ I.map (algebraMap R (Localization.AtPrime p)))).toNat

private lemma length_field (B : Type*) [CommRing B] [IsLocalRing B] :
    Module.length B (B ⧸ maximalIdeal B) = 1 := by
  change Module.length B (ResidueField B) = 1
  rw [Module.length_eq_of_surjective (R := ResidueField B) residue_surjective,
    Module.length_eq_finrank, Module.finrank_self, Nat.cast_one]

-- The closed fiber has length one when the extended prime is itself prime.
private lemma multAt_flat [Algebra R S] [Module.Flat R S]
    (I p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime]
    (he : p.map (algebraMap R S) = q) (hc : q.under R = p) :
    multAt (I.map (algebraMap R S)) q = multAt I p := by
  have : q.LiesOver p := (Ideal.liesOver_iff q p).mpr hc.symm
  let := Localization.AtPrime.algebraOfLiesOver p q
  let A := Localization.AtPrime p
  let B := Localization.AtPrime q
  have hm (J : Ideal R) :
      (J.map (algebraMap R S)).map (algebraMap S B) =
        (J.map (algebraMap R A)).map (algebraMap A B) := by
    rw [Ideal.map_map, Ideal.map_map, ← IsScalarTower.algebraMap_eq,
      ← IsScalarTower.algebraMap_eq]
  have hf : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p, ← hm, he,
      IsLocalization.AtPrime.map_eq_maximalIdeal]
  let e := (Ideal.quotientEquivAlgOfEq B (hm I)).trans
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B (I.map (algebraMap R A)))
  unfold multAt
  rw [e.toLinearEquiv.length_eq, length_baseChange, hf, length_field, mul_one]

private lemma multAt_quotient (I : Ideal R) (m : Ideal (R ⧸ I)) [m.IsPrime] :
    multAt I (m.comap (Ideal.Quotient.mk I)) =
      (Module.length (Localization.AtPrime m) (Localization.AtPrime m)).toNat := by
  let p := m.comap (Ideal.Quotient.mk I)
  let B := Localization.AtPrime p
  let D := B ⧸ I.map (algebraMap R B)
  have : IsLocalization m.primeCompl D := by
    rw [← Ideal.map_primeCompl_comap_of_surjective (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective m]
    exact inferInstanceAs (IsLocalization (Algebra.algebraMapSubmonoid (R ⧸ I) p.primeCompl) D)
  let e := IsLocalization.algEquiv m.primeCompl D (Localization.AtPrime m)
  let := e.toRingEquiv.toRingHom.toAlgebra
  let f : D ≃ₐ[D] Localization.AtPrime m := AlgEquiv.ofCommutes e.toRingEquiv
    (fun _ => rfl)
  unfold multAt
  rw [Module.length_eq_of_surjective (R := D) Ideal.Quotient.mk_surjective,
    f.toLinearEquiv.length_eq, Module.length_eq_of_surjective (R := Localization.AtPrime m)
      e.surjective]

private lemma minimal_map {I p : Ideal R} (hp : p ∈ I.minimalPrimes)
    (f : R →+* S) (hq : (p.map f).IsPrime) (hc : (p.map f).comap f = p) :
    p.map f ∈ (I.map f).minimalPrimes := by
  refine ⟨⟨hq, Ideal.map_mono hp.1.2⟩, fun q hq' hle => Ideal.map_le_iff_le_comap.mpr ?_⟩
  exact hp.2 ⟨hq'.1.comap f, Ideal.map_le_iff_le_comap.mp hq'.2⟩
    ((Ideal.comap_mono hle).trans hc.le)

end Transport

section Relative

variable {R S : Type*} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
  [DecompositionMonoid R]

-- Relative primality means that the intersection of the principal ideals is their product.
omit [IsDomain R] in
private lemma rel_map_of_inf (f : R →+* S) (hf : Function.Injective f)
    (hi : ∀ I J : Ideal R, (I ⊓ J).map f = I.map f ⊓ J.map f)
    {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) (h : IsRelPrime a b) :
    IsRelPrime (f a) (f b) := by
  have hle : Ideal.span {a} ⊓ Ideal.span {b} ≤ Ideal.span {a * b} := by
    intro x hx
    exact Ideal.mem_span_singleton.mpr (h.mul_dvd (Ideal.mem_span_singleton.mp hx.1)
      (Ideal.mem_span_singleton.mp hx.2))
  have hle' := Ideal.map_mono (f := f) hle
  rw [hi] at hle'
  simp only [Ideal.map_span, Set.image_singleton, map_mul] at hle'
  have hfa : f a ≠ 0 := (map_ne_zero_iff f hf).mpr ha
  have hfb : f b ≠ 0 := (map_ne_zero_iff f hf).mpr hb
  rintro d ⟨x, hx⟩ ⟨y, hy⟩
  have hd : f a * f b ∣ f a * y := Ideal.mem_span_singleton.mp (hle'
    ⟨Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),
     Ideal.mem_span_singleton.mpr ⟨x, by rw [hx, hy]; ring⟩⟩)
  obtain ⟨z, hz⟩ := hd
  rw [mul_assoc] at hz
  have he := mul_left_cancel₀ hfa hz
  exact isUnit_of_dvd_one ⟨z, mul_left_cancel₀ hfb (by
    calc f b * 1 = d * y := by rw [mul_one, ← hy]
      _ = f b * (d * z) := by rw [he]; ring)⟩

private lemma rel_polynomial {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) (h : IsRelPrime a b) :
    IsRelPrime (Polynomial.C a) (Polynomial.C b) := by
  apply rel_map_of_inf Polynomial.C Polynomial.C_injective _ ha hb h
  intro I J
  ext x
  simp only [Ideal.mem_inf, Ideal.mem_map_C_iff, forall_and]

end Relative

section Extension

/-- Extend the coefficients by a transcendental slope u. -/
@[expose] def ratFuncMapIdeal (p : Ideal (MvPolynomial (Fin 3) L)) :
    Ideal (MvPolynomial (Fin 3) (RatFunc L)) :=
  p.map (MvPolynomial.map (algebraMap L (RatFunc L)))

private def splitFirst (L : Type*) [Field L] (n : ℕ) :
    MvPolynomial (Fin (n + 1)) L ≃ₐ[L] MvPolynomial (Fin n) (Polynomial L) :=
  (renameEquiv L (_root_.finSuccEquiv n)).trans (optionEquivRight L (Fin n))

private lemma splitFirst_zero (n : ℕ) :
    splitFirst L n (X 0) = C Polynomial.X := by
  simp [splitFirst]

private lemma splitFirst_succ {n : ℕ} (i : Fin n) :
    splitFirst L n (X i.succ) = X i := by
  simp [splitFirst]

private lemma splitFirst_C (n : ℕ) (a : L) :
    splitFirst L n (C a) = C (Polynomial.C a) := by
  simp [splitFirst]

private def swapPoly (L : Type*) [Field L] :
    Polynomial (MvPolynomial (Fin 3) L) ≃ₐ[L] MvPolynomial (Fin 3) (Polynomial L) :=
  (MvPolynomial.finSuccEquiv L 3).symm.trans (splitFirst L 3)

private lemma swapPoly_C (P : MvPolynomial (Fin 3) L) :
    swapPoly L (Polynomial.C P) = MvPolynomial.map Polynomial.C P := by
  suffices h : (swapPoly L).toRingHom.comp Polynomial.C = MvPolynomial.map Polynomial.C from
    DFunLike.congr_fun h P
  apply MvPolynomial.ringHom_ext
  · intro r
    change splitFirst L 3 ((MvPolynomial.finSuccEquiv L 3).symm
      (Polynomial.C (C r))) = _
    have he : MvPolynomial.finSuccEquiv L 3 (C r) = Polynomial.C (C r) :=
      (MvPolynomial.finSuccEquiv L 3).commutes r
    rw [← he, AlgEquiv.symm_apply_apply, splitFirst_C, map_C]
  · intro i
    change splitFirst L 3 ((MvPolynomial.finSuccEquiv L 3).symm
      (Polynomial.C (X i))) = _
    rw [← finSuccEquiv_X_succ, AlgEquiv.symm_apply_apply, splitFirst_succ, map_X]

private lemma swapPoly_map (P : Polynomial L) :
    swapPoly L (P.map (C (σ := Fin 3))) = C P := by
  suffices h : (swapPoly L).toRingHom.comp (Polynomial.mapRingHom C) = C from
    DFunLike.congr_fun h P
  apply Polynomial.ringHom_ext
  · intro a
    change swapPoly L ((Polynomial.C a).map C) = _
    rw [Polynomial.map_C, swapPoly_C, map_C]
  · change splitFirst L 3 ((MvPolynomial.finSuccEquiv L 3).symm (Polynomial.X.map C)) = _
    rw [Polynomial.map_X, ← finSuccEquiv_X_zero, AlgEquiv.symm_apply_apply, splitFirst_zero]

private def extendU (L : Type*) [Field L] :
    Polynomial (MvPolynomial (Fin 3) L) →+* MvPolynomial (Fin 3) (RatFunc L) :=
  (MvPolynomial.map (algebraMap (Polynomial L) (RatFunc L))).comp (swapPoly L).toRingHom

private lemma extendU_comp :
    (extendU L).comp Polynomial.C = MvPolynomial.map (algebraMap L (RatFunc L)) := by
  apply RingHom.ext
  intro P
  change MvPolynomial.map (algebraMap (Polynomial L) (RatFunc L))
    (swapPoly L (Polynomial.C P)) = _
  rw [swapPoly_C, map_map]
  rfl

-- Both changes of variables put the parameter in the coefficient ring before localization.
private lemma polyLocalization {R : Type*} [CommRing R] {n : ℕ}
    (e : R ≃+* MvPolynomial (Fin n) (Polynomial L)) (t : Polynomial L →+* R)
    (ht : ∀ P, e (t P) = C P) :
    let _ := ((MvPolynomial.map (algebraMap (Polynomial L) (RatFunc L))).comp
      e.toRingHom).toAlgebra
    IsLocalization ((Polynomial L)⁰.map t) (MvPolynomial (Fin n) (RatFunc L)) := by
  let _ := MvPolynomial.algebraMvPolynomial (σ := Fin n) (R := Polynomial L) (S := RatFunc L)
  let _ := ((MvPolynomial.map (algebraMap (Polynomial L) (RatFunc L))).comp
    e.toRingHom).toAlgebra
  apply IsLocalization.of_ringEquiv_left e
    (M₁ := (Polynomial L)⁰.map (C (σ := Fin n))) _ (fun _ => rfl)
  ext x
  simp only [Submonoid.mem_map]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, (ht y).symm⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, ht y⟩

private def slopeDenoms (L : Type*) [Field L] :
    Submonoid (Polynomial (MvPolynomial (Fin 3) L)) :=
  (Polynomial L)⁰.map (Polynomial.mapRingHom C)

private lemma extendU_loc :
    let _ := (extendU L).toAlgebra
    IsLocalization (slopeDenoms L) (MvPolynomial (Fin 3) (RatFunc L)) :=
  polyLocalization (swapPoly L).toRingEquiv (Polynomial.mapRingHom C) swapPoly_map

private lemma slope_disjoint (p : Ideal (MvPolynomial (Fin 3) L)) [p.IsPrime] :
    Disjoint (slopeDenoms L : Set (Polynomial (MvPolynomial (Fin 3) L))) (p.map Polynomial.C) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨P, hP, rfl⟩ h
  apply nonZeroDivisors.ne_zero hP
  ext n
  have hn := Ideal.mem_map_C_iff.mp h n
  change (P.map C).coeff n ∈ p at hn
  rw [Polynomial.coeff_map] at hn
  rw [Polynomial.coeff_zero]
  by_contra hne
  exact Ideal.IsPrime.ne_top' (p.eq_top_of_isUnit_mem hn ((isUnit_iff_ne_zero.mpr hne).map C))

private lemma map_C_contract {R : Type*} [CommRing R] (p : Ideal R) :
    (p.map Polynomial.C).comap Polynomial.C = p := by
  refine le_antisymm ?_ Ideal.le_comap_map
  intro x hx
  simpa using Ideal.mem_map_C_iff.mp (show Polynomial.C x ∈ p.map Polynomial.C from hx) 0

private lemma slope_prime_contract (p : Ideal (MvPolynomial (Fin 3) L)) [p.IsPrime] :
    (ratFuncMapIdeal p).IsPrime ∧
    (ratFuncMapIdeal p).comap (MvPolynomial.map (algebraMap L (RatFunc L))) = p := by
  let _ := (extendU L).toAlgebra
  have := extendU_loc (L := L)
  unfold ratFuncMapIdeal
  rw [← extendU_comp, ← Ideal.map_map, ← Ideal.comap_comap]
  exact ⟨IsLocalization.isPrime_of_isPrime_disjoint (slopeDenoms L) _ _ inferInstance
    (slope_disjoint p), (congrArg (Ideal.comap Polynomial.C)
      (IsLocalization.under_map_of_isPrime_disjoint (slopeDenoms L)
        (MvPolynomial (Fin 3) (RatFunc L)) inferInstance (slope_disjoint p))).trans
          (map_C_contract p)⟩

/-- A purely transcendental extension preserves prime ideals. -/
instance isPrime_ratFuncMapIdeal (p : Ideal (MvPolynomial (Fin 3) L)) [p.IsPrime] :
    (ratFuncMapIdeal p).IsPrime := (slope_prime_contract p).1

/-- Adjoining a generic slope preserves minimal components and their multiplicities. -/
theorem localLen_ratFuncMapIdeal {I p : Ideal (MvPolynomial (Fin 3) L)}
    [p.IsPrime] (hp : p ∈ I.minimalPrimes) :
    ratFuncMapIdeal p ∈ (ratFuncMapIdeal I).minimalPrimes ∧
    localLen (ratFuncMapIdeal I) (ratFuncMapIdeal p) = localLen I p := by
  refine ⟨minimal_map hp _ (isPrime_ratFuncMapIdeal p) (slope_prime_contract p).2, ?_⟩
  let _ := (extendU L).toAlgebra
  have := extendU_loc (L := L)
  let S := MvPolynomial (Fin 3) (RatFunc L)
  have : Module.Flat (Polynomial (MvPolynomial (Fin 3) L)) S :=
    IsLocalization.flat S (slopeDenoms L)
  have he (J : Ideal (MvPolynomial (Fin 3) L)) :
      (J.map Polynomial.C).map (extendU L) = ratFuncMapIdeal J := by
    rw [Ideal.map_map, extendU_comp]; rfl
  have hc : (ratFuncMapIdeal p).under (Polynomial (MvPolynomial (Fin 3) L)) =
      p.map Polynomial.C := by
    rw [← he]
    exact IsLocalization.under_map_of_isPrime_disjoint (slopeDenoms L) S
      inferInstance (slope_disjoint p)
  change multAt (ratFuncMapIdeal I) (ratFuncMapIdeal p) = multAt I p
  rw [← he I]
  exact (multAt_flat (I.map Polynomial.C) (p.map Polynomial.C) (ratFuncMapIdeal p)
    (he p) hc).trans (multAt_flat I p (p.map Polynomial.C) rfl (map_C_contract p))

private lemma rel_extend {F G : MvPolynomial (Fin 3) L}
    (hF : F ≠ 0) (hG : G ≠ 0) (hrel : IsRelPrime F G) :
    IsRelPrime (MvPolynomial.map (algebraMap L (RatFunc L)) F)
      (MvPolynomial.map (algebraMap L (RatFunc L)) G) := by
  let _ := (extendU L).toAlgebra
  have := extendU_loc (L := L)
  rw [← extendU_comp]
  exact rel_map_of_inf (extendU L)
    ((MvPolynomial.map_injective _ (IsFractionRing.injective (Polynomial L) (RatFunc L))).comp
      (swapPoly L).injective)
    (IsLocalization.map_inf (slopeDenoms L) _)
    (Polynomial.C_ne_zero.mpr hF) (Polynomial.C_ne_zero.mpr hG) (rel_polynomial hF hG hrel)

end Extension

section Degrees

/-- Degree of a projection with parameter t, with degree zero for a nondominant map. -/
@[expose] def projectionDegree {R : Type*} [CommRing R] (t : Polynomial L →+* R)
    (p : Ideal R) [p.IsPrime] : ℕ := by
  classical
  let K := FractionRing (R ⧸ p)
  let φ := (algebraMap (R ⧸ p) K).comp ((Ideal.Quotient.mk p).comp t)
  exact if h : Function.Injective φ then
    let _ := (IsFractionRing.lift (K := RatFunc L) h).toAlgebra
    Module.finrank (RatFunc L) K
  else 0

/-- Degree of projection to Y. -/
@[expose] def degA (p : Ideal (MvPolynomial (Fin 3) L)) [p.IsPrime] : ℕ :=
  projectionDegree (L := L) (Polynomial.aeval (X 0 : MvPolynomial (Fin 3) L)).toRingHom p

/-- Degree of projection to b + u c after adjoining a transcendental slope u. -/
@[expose] def degB (p : Ideal (MvPolynomial (Fin 3) L)) [p.IsPrime] : ℕ :=
  projectionDegree (L := RatFunc L) (Polynomial.aeval
    (X 1 + C (RatFunc.X : RatFunc L) * X 2 : MvPolynomial (Fin 3) (RatFunc L))).toRingHom
    (ratFuncMapIdeal p)

variable {R S : Type*} [CommRing R] [CommRing S] (t : Polynomial L →+* R)

private lemma disjoint_of_degree (p : Ideal R) [p.IsPrime] (hd : projectionDegree t p ≠ 0) :
    Disjoint (↑((Polynomial L)⁰.map t) : Set R) p := by
  classical
  unfold projectionDegree at hd
  dsimp only at hd
  split at hd
  · rename_i h
    apply Set.disjoint_left.mpr
    rintro _ ⟨a, ha, rfl⟩ hx
    apply nonZeroDivisors.ne_zero ha
    apply h
    simp only [RingHom.comp_apply, map_zero, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
  · contradiction

-- Every element of the residue field is the image of a fraction, even inseparably.
private lemma projectionDegree_eq {K : Type*} [Field K] [Algebra (RatFunc L) K]
    (p : Ideal R) [p.IsPrime] (g : R →+* K) (hk : RingHom.ker g = p)
    (ht : ∀ a, g (t a) = algebraMap (RatFunc L) K (algebraMap (Polynomial L) (RatFunc L) a))
    (hs : ∀ x : K, ∃ a b : R, g b ≠ 0 ∧ x * g b = g a) :
    projectionDegree t p = Module.finrank (RatFunc L) K := by
  classical
  let D := R ⧸ p
  let E := FractionRing D
  have hz : ∀ a ∈ p, g a = 0 := fun a ha => RingHom.mem_ker.mp (hk.symm ▸ ha)
  let u := Ideal.Quotient.lift p g hz
  have hu : Function.Injective u := RingHom.lift_injective_of_ker_le_ideal p hz hk.le
  let e : E →+* K := IsFractionRing.lift hu
  have he (a : R) : e (algebraMap D E (Ideal.Quotient.mk p a)) = g a :=
    IsFractionRing.lift_algebraMap hu _
  let φ := (algebraMap D E).comp ((Ideal.Quotient.mk p).comp t)
  have hφ (a) : e (φ a) =
      algebraMap (RatFunc L) K (algebraMap (Polynomial L) (RatFunc L) a) :=
    (he (t a)).trans (ht a)
  have hi : Function.Injective φ := by
    intro a b hab
    apply IsFractionRing.injective (Polynomial L) (RatFunc L)
    apply (algebraMap (RatFunc L) K).injective
    rw [← hφ, ← hφ, hab]
  unfold projectionDegree
  dsimp only
  rw [dite_eq_left hi]
  let _ := (IsFractionRing.lift (K := RatFunc L) hi).toAlgebra
  have hc : e.comp (algebraMap (RatFunc L) E) = algebraMap (RatFunc L) K := by
    apply IsFractionRing.ringHom_ext (A := Polynomial L)
    intro a
    change e (IsFractionRing.lift hi _) = _
    rw [IsFractionRing.lift_algebraMap, hφ]
  let f : E →ₐ[RatFunc L] K := { e with commutes' := DFunLike.congr_fun hc }
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨a, b, hne, h⟩ := hs x
    refine ⟨algebraMap D E (Ideal.Quotient.mk p a) /
      algebraMap D E (Ideal.Quotient.mk p b), ?_⟩
    change e (_ / _) = _
    rw [map_div₀, he, he, div_eq_iff hne, h]
  exact (AlgEquiv.ofBijective f ⟨f.injective, hf⟩).toLinearEquiv.finrank_eq

end Degrees

section Slice

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Algebra (RatFunc L) S]
  (t : Polynomial L →+* R) [IsLocalization ((Polynomial L)⁰.map t) S]

private lemma residue_degree (p : Ideal R) [p.IsPrime] {K : Type*} [Field K]
    [Algebra (RatFunc L) K] (g : S →ₐ[RatFunc L] K)
    (ht : ∀ a, algebraMap R S (t a) =
      algebraMap (RatFunc L) S (algebraMap (Polynomial L) (RatFunc L) a))
    (hk : (RingHom.ker g).under R = p) (hs : Function.Surjective g) :
    projectionDegree t p = Module.finrank (RatFunc L) K := by
  apply projectionDegree_eq t p (g.toRingHom.comp (algebraMap R S))
  · exact hk
  · intro a
    change g (algebraMap R S (t a)) = _
    rw [ht, g.commutes]
  · intro x
    obtain ⟨y, rfl⟩ := hs x
    obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj ((Polynomial L)⁰.map t) y
    exact ⟨a, b.val, ((IsLocalization.map_units S b).map g).ne_zero,
      (map_mul g _ _).symm.trans (congrArg g h)⟩

-- A dominant component gives a maximal ideal of the finite slice algebra.
-- Contracting this ideal recovers the component, so different components cannot collide.
private lemma slice_point (I p : Ideal R) [p.IsPrime] (hp : I ≤ p)
    (ht : ∀ a, algebraMap R S (t a) =
      algebraMap (RatFunc L) S (algebraMap (Polynomial L) (RatFunc L) a))
    (hd : projectionDegree t p ≠ 0)
    [Module.Finite (RatFunc L) (S ⧸ I.map (algebraMap R S))] :
    let J := I.map (algebraMap R S)
    ∃ m : MaximalSpectrum (S ⧸ J),
      (m.asIdeal.comap (Ideal.Quotient.mk J)).under R = p ∧
      multAt I p * projectionDegree t p =
        (Module.length (Localization.AtPrime m.asIdeal) (Localization.AtPrime m.asIdeal)).toNat *
          Module.finrank (RatFunc L) (ResidueField (Localization.AtPrime m.asIdeal)) := by
  let D := (Polynomial L)⁰.map t
  let J := I.map (algebraMap R S)
  let A := S ⧸ J
  let q := p.map (algebraMap R S)
  have hq : q.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint D S p inferInstance (disjoint_of_degree t p hd)
  have hc : q.under R = p :=
    IsLocalization.under_map_of_isPrime_disjoint D S inferInstance (disjoint_of_degree t p hd)
  have hj : J ≤ q := Ideal.map_mono hp
  let m := q.map (Ideal.Quotient.mk J)
  have : m.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact hj)
  have : IsArtinianRing A := .of_finite (RatFunc L) A
  have hm : m.comap (Ideal.Quotient.mk J) = q := Ideal.comap_map_mk hj
  refine ⟨⟨m, inferInstance⟩, (congrArg (Ideal.under R) hm).trans hc, congrArg₂ (· * ·) ?_ ?_⟩
  · have : Module.Flat R S := IsLocalization.flat S D
    calc multAt I p = multAt J q := (multAt_flat I p q rfl hc).symm
      _ = multAt J (m.comap (Ideal.Quotient.mk J)) := by congr 1; exact hm.symm
      _ = _ := multAt_quotient J m
  · let B := Localization.AtPrime m
    let K := ResidueField B
    let g := (Algebra.algHom (RatFunc L) A K).comp (Ideal.Quotient.mkₐ (RatFunc L) J)
    apply residue_degree t p g ht
    · have he : RingHom.ker g = m.comap (Ideal.Quotient.mk J) := by
        ext x
        change residue B (algebraMap A B (Ideal.Quotient.mk J x)) = 0 ↔ _
        rw [residue_eq_zero_iff, IsLocalization.AtPrime.to_map_mem_maximal_iff B m]
        rfl
      rw [he, hm, hc]
    · exact (residue_surjective.comp
        (IsArtinianRing.localization_surjective m.primeCompl B)).comp Ideal.Quotient.mk_surjective

end Slice

-- Only nonzero summands need a point on the generic slice.
private lemma sum_le_of_matching {ι κ α : Type*} [Fintype ι] [Fintype κ]
    (f : ι → ℕ) (g : κ → ℕ) (p : ι → α) (q : κ → α) (hi : Function.Injective p)
    (h : ∀ i, f i ≠ 0 → ∃ m, q m = p i ∧ f i = g m) :
    ∑ i, f i ≤ ∑ m, g m := by
  classical
  let s := Finset.univ.filter fun i => f i ≠ 0
  have he : ∑ i ∈ s, f i = ∑ i, f i := Finset.sum_filter_of_ne fun _ _ hne => hne
  rw [← he, ← Finset.sum_attach s f]
  choose e hq hf using fun i : s => h i.val (Finset.mem_filter.mp i.property).2
  apply Finset.sum_le_sum_of_injOn e _ (Finset.subset_univ _) (fun i _ => (hf i).le)
    (fun _ _ _ => Nat.zero_le _)
  intro i _ j _ hij
  exact Subtype.ext (hi ((hq i).symm.trans ((congrArg q hij).trans (hq j))))

section GenericBound

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Algebra (RatFunc L) S]
  (t : Polynomial L →+* R) [IsLocalization ((Polynomial L)⁰.map t) S]

private lemma sum_projection_le (I : Ideal R)
    (ht : ∀ a, algebraMap R S (t a) =
      algebraMap (RatFunc L) S (algebraMap (Polynomial L) (RatFunc L) a))
    [Module.Finite (RatFunc L) (S ⧸ I.map (algebraMap R S))]
    {ι : Type*} [Fintype ι] (p : ι → Ideal R) [∀ i, (p i).IsPrime]
    (hp : ∀ i, I ≤ p i) (hi : Function.Injective p) :
    ∑ i, multAt I (p i) * projectionDegree t (p i) ≤
      Module.finrank (RatFunc L) (S ⧸ I.map (algebraMap R S)) := by
  let J := I.map (algebraMap R S)
  have : IsArtinianRing (S ⧸ J) := .of_finite (RatFunc L) _
  let _ := Fintype.ofFinite (MaximalSpectrum (S ⧸ J))
  rw [finrank_eq_sum_localLen_mul_finrank]
  apply sum_le_of_matching _ _ p (fun m =>
    (m.asIdeal.comap (Ideal.Quotient.mk J)).under R) hi
  intro i h
  exact slice_point t I (p i) (hp i) ht (right_ne_zero_of_mul h)

end GenericBound

section Plane

private def planeMap (e : MvPolynomial (Fin 3) L ≃ₐ[L] MvPolynomial (Fin 2) (Polynomial L)) :
    MvPolynomial (Fin 3) L →+* MvPolynomial (Fin 2) (RatFunc L) :=
  (MvPolynomial.map (algebraMap (Polynomial L) (RatFunc L))).comp e.toRingHom

private lemma plane_bound (z : MvPolynomial (Fin 3) L)
    (e : MvPolynomial (Fin 3) L ≃ₐ[L] MvPolynomial (Fin 2) (Polynomial L))
    (hz : e z = C Polynomial.X)
    {F G : MvPolynomial (Fin 3) L} (hF : F ≠ 0) (hG : G ≠ 0) (hrel : IsRelPrime F G)
    {ι : Type*} [Fintype ι] (p : ι → Ideal (MvPolynomial (Fin 3) L)) [∀ i, (p i).IsPrime]
    (hp : ∀ i, Ideal.span ({F, G} : Set (MvPolynomial (Fin 3) L)) ≤ p i)
    (hi : Function.Injective p) (N : ℕ)
    (hbound : ∀ U V : MvPolynomial (Fin 2) (RatFunc L),
      U = planeMap e F → V = planeMap e G → U ≠ 0 → V ≠ 0 → IsRelPrime U V →
      Module.finrank (RatFunc L) (MvPolynomial (Fin 2) (RatFunc L) ⧸
        Ideal.span ({U, V} : Set (MvPolynomial (Fin 2) (RatFunc L)))) ≤ N) :
    ∑ i, localLen (Ideal.span {F, G}) (p i) *
      projectionDegree (L := L) (Polynomial.aeval z).toRingHom (p i) ≤ N := by
  let R := MvPolynomial (Fin 3) L
  let S := MvPolynomial (Fin 2) (RatFunc L)
  let t : Polynomial L →+* R := (Polynomial.aeval z).toRingHom
  have he (P : Polynomial L) : e (t P) = C P := by
    suffices h : e.toRingHom.comp t = C from DFunLike.congr_fun h P
    apply Polynomial.ringHom_ext
    · intro a
      change e (Polynomial.aeval z (Polynomial.C a)) = _
      rw [Polynomial.aeval_C, AlgEquiv.commutes]
      rfl
    · change e (Polynomial.aeval z Polynomial.X) = _
      rw [Polynomial.aeval_X, hz]
  let _ := (planeMap e).toAlgebra
  have : IsLocalization ((Polynomial L)⁰.map t) S := polyLocalization e.toRingEquiv t he
  have ht (a : Polynomial L) : algebraMap R S (t a) =
      algebraMap (RatFunc L) S (algebraMap (Polynomial L) (RatFunc L) a) := by
    change MvPolynomial.map (algebraMap (Polynomial L) (RatFunc L)) (e (t a)) = _
    rw [he, map_C]; rfl
  have hinj : Function.Injective (planeMap e) :=
    (MvPolynomial.map_injective _ (IsFractionRing.injective (Polynomial L) (RatFunc L))).comp
      e.injective
  have hU := (map_ne_zero_iff (planeMap e) hinj).mpr hF
  have hV := (map_ne_zero_iff (planeMap e) hinj).mpr hG
  have hr := rel_map_of_inf (planeMap e) hinj
    (IsLocalization.map_inf ((Polynomial L)⁰.map t) S) hF hG hrel
  let I : Ideal R := Ideal.span {F, G}
  have hJ : I.map (algebraMap R S) = Ideal.span {planeMap e F, planeMap e G} := by
    simp only [I, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]; rfl
  have : Module.Finite (RatFunc L) (S ⧸ I.map (algebraMap R S)) := by
    rw [hJ]
    exact finite_quot_of_isRelPrime hU hV hr
  refine (sum_projection_le (S := S) t I ht p hp hi).trans ?_
  rw [hJ]
  exact hbound _ _ rfl rfl hU hV hr

end Plane

section Coordinates

-- Exchange the first two coordinates and write b as z - u c.
private def lineEquiv (u : L) :
    MvPolynomial (Fin 3) L ≃ₐ[L] MvPolynomial (Fin 3) L :=
  AlgEquiv.ofAlgHom (aeval ![X 1, X 0 - C u * X 2, X 2])
    (aeval ![X 1 + C u * X 2, X 0, X 2])
    (by ext i; fin_cases i <;> simp [aeval_X, algebraMap_eq])
    (by ext i; fin_cases i <;> simp [aeval_X, algebraMap_eq])

private def lineSplit (u : L) :
    MvPolynomial (Fin 3) L ≃ₐ[L] MvPolynomial (Fin 2) (Polynomial L) :=
  (lineEquiv u).trans (splitFirst L 2)

private lemma lineSplit_z (u : L) :
    lineSplit u (X 1 + C u * X 2) = C Polynomial.X := by
  change splitFirst L 2 (aeval ![X 1, X 0 - C u * X 2, X 2]
    (X 1 + C u * X 2)) = _
  simp [aeval_X, algebraMap_eq, splitFirst_zero]

private lemma plane_C (e : MvPolynomial (Fin 3) L ≃ₐ[L] MvPolynomial (Fin 2) (Polynomial L))
    (a : L) : planeMap e (C a) = C (algebraMap L (RatFunc L) a) := by
  have h : e (C a) = C (Polynomial.C a) := e.commutes a
  change MvPolynomial.map (algebraMap (Polynomial L) (RatFunc L)) (e (C a)) = _
  rw [h, map_C]
  rfl

private lemma plane_A (P : MvPolynomial (Fin 3) L) :
    (planeMap (splitFirst L 2) P).totalDegree ≤ degBC3 P := by
  let f := planeMap (splitFirst L 2)
  have h0 : f (X 0) = C RatFunc.X := by
    change MvPolynomial.map (algebraMap (Polynomial L) (RatFunc L))
      (splitFirst L 2 (X 0)) = _
    rw [splitFirst_zero, map_C, RatFunc.algebraMap_X]
  have hs (i : Fin 2) : f (X i.succ) = X i := by
    change MvPolynomial.map (algebraMap (Polynomial L) (RatFunc L))
      (splitFirst L 2 (X i.succ)) = _
    rw [splitFirst_succ, map_X]
  have h1 : f (X 1) = X 0 := hs 0
  have h2 : f (X 2) = X 1 := hs 1
  change (f P).totalDegree ≤ _
  conv_lhs => rw [P.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  simp only [map_mul, map_pow, h0, h1, h2, show ∀ a, f (C a) = _ from plane_C _]
  refine le_trans (b := m 1 + m 2) ?_ (Finset.le_sup (f := fun m => m 1 + m 2) hm)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_mul _ _).trans ?_
  apply Nat.add_le_add
  · refine (totalDegree_mul _ _).trans ?_
    rw [← map_pow, totalDegree_C, totalDegree_X_pow, zero_add]
  · exact (totalDegree_X_pow _ _).le

private lemma plane_B (u : L) (P : MvPolynomial (Fin 3) L) :
    degreeOf 0 (planeMap (lineSplit u) P) ≤ degY3 P ∧
    degreeOf 1 (planeMap (lineSplit u) P) ≤ degBC3 P := by
  let f := planeMap (lineSplit u)
  let b : MvPolynomial (Fin 2) (RatFunc L) :=
    C RatFunc.X - C (algebraMap L (RatFunc L) u) * X 1
  have hx (i : Fin 3) : f (X i) =
      MvPolynomial.map (algebraMap (Polynomial L) (RatFunc L))
        (splitFirst L 2 (![X 1, X 0 - C u * X 2, X 2] i)) := by
    change MvPolynomial.map (algebraMap (Polynomial L) (RatFunc L))
      (splitFirst L 2 (aeval ![X 1, X 0 - C u * X 2, X 2] (X i))) = _
    rw [aeval_X]
  have hs (i : Fin 2) : splitFirst L 2 (X i.succ) = X i := splitFirst_succ i
  have hy : splitFirst L 2 (X 1) = X 0 := hs 0
  have hc : splitFirst L 2 (X 2) = X 1 := hs 1
  have h0 : f (X 0) = X 0 := by simp [hx, hy]
  have h1 : f (X 1) = b := by
    simp [hx, b, splitFirst_zero, splitFirst_C, hc, RatFunc.algebraMap_X]
  have h2 : f (X 2) = X 1 := by simp [hx, hc]
  have hb (i : Fin 2) : degreeOf i b ≤ degreeOf i (X 1 : MvPolynomial (Fin 2) (RatFunc L)) :=
    (degreeOf_sub_le _ _ _).trans (max_le (by simp) (degreeOf_C_mul_le _ _ _))
  have hdeg (i : Fin 2) (m : Fin 3 →₀ ℕ) (a : L) :
      degreeOf i (f (monomial m a)) ≤
        m 0 * degreeOf i (X 0 : MvPolynomial (Fin 2) (RatFunc L)) +
        m 1 * degreeOf i (X 1 : MvPolynomial (Fin 2) (RatFunc L)) +
        m 2 * degreeOf i (X 1 : MvPolynomial (Fin 2) (RatFunc L)) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
    simp only [map_mul, map_pow, h0, h1, h2, show f (C a) = _ from plane_C _ a]
    refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_mul_le _ _ _).trans
      (Nat.add_le_add ((degreeOf_mul_le _ _ _).trans (Nat.add_le_add
        (degreeOf_pow_le _ _ _) ?_)) (degreeOf_pow_le _ _ _)))
    exact (degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ (hb i))
  constructor
  · change degreeOf 0 (f P) ≤ _
    conv_lhs => rw [P.as_sum, map_sum]
    refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (hdeg 0 m _).trans ?_
    simpa [degreeOf_X, degY3] using (degreeOf_le_iff.mp (le_refl (degreeOf 0 P)) m hm)
  · change degreeOf 1 (f P) ≤ _
    conv_lhs => rw [P.as_sum, map_sum]
    refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (hdeg 1 m _).trans ?_
    simpa [degreeOf_X, degBC3] using (Finset.le_sup (f := fun m => m 1 + m 2) hm)

end Coordinates

/-- The affine Bézout bound on the generic fiber over Y, counting local lengths. -/
theorem sum_localLen_mul_degA_le {F G : MvPolynomial (Fin 3) L}
    (hF : F ≠ 0) (hG : G ≠ 0) (hrel : IsRelPrime F G) :
    let I : Ideal (MvPolynomial (Fin 3) L) := Ideal.span {F, G}
    let _ := (I.finite_minimalPrimes_of_isNoetherianRing _).fintype
    (∑ p : I.minimalPrimes, let _ := p.property.1.1
      localLen I p.val * degA p.val) ≤ degBC3 F * degBC3 G := by
  intro I inst
  have hp (p : I.minimalPrimes) : p.val.IsPrime := p.property.1.1
  refine plane_bound (X 0) (splitFirst L 2) (splitFirst_zero 2) hF hG hrel
    (fun p : I.minimalPrimes => p.val) (fun p => p.property.1.2) Subtype.val_injective _ ?_
  rintro _ _ rfl rfl hu hv hr
  exact (bezout_affine_finrank_le hu hv hr).trans (Nat.mul_le_mul (plane_A F) (plane_A G))

private lemma extend_degrees (P : MvPolynomial (Fin 3) L) :
    degY3 (MvPolynomial.map (algebraMap L (RatFunc L)) P) = degY3 P ∧
    degBC3 (MvPolynomial.map (algebraMap L (RatFunc L)) P) = degBC3 P := by
  simp only [degY3, degBC3, degreeOf_eq_sup,
    support_map_of_injective P (algebraMap L (RatFunc L)).injective, and_self]

/-- The bihomogeneous Bézout bound on the generic affine line in the (b,c)-plane. -/
theorem sum_localLen_mul_degB_le {F G : MvPolynomial (Fin 3) L}
    (hF : F ≠ 0) (hG : G ≠ 0) (hrel : IsRelPrime F G) :
    let I : Ideal (MvPolynomial (Fin 3) L) := Ideal.span {F, G}
    let _ := (I.finite_minimalPrimes_of_isNoetherianRing _).fintype
    (∑ p : I.minimalPrimes, let _ := p.property.1.1
      localLen I p.val * degB p.val) ≤ degY3 F * degBC3 G + degBC3 F * degY3 G := by
  intro I inst
  let u := (RatFunc.X : RatFunc L)
  let f := MvPolynomial.map (σ := Fin 3) (algebraMap L (RatFunc L))
  have hf : Function.Injective f :=
    MvPolynomial.map_injective _ (algebraMap L (RatFunc L)).injective
  let q := fun p : I.minimalPrimes => ratFuncMapIdeal p.val
  have hp (p : I.minimalPrimes) : p.val.IsPrime := p.property.1.1
  have hq (p : I.minimalPrimes) : (q p).IsPrime := isPrime_ratFuncMapIdeal p.val
  have hi : Function.Injective q := by
    intro a b h
    exact Subtype.ext (((slope_prime_contract a.val).2.symm.trans
      (congrArg (Ideal.comap f) h)).trans (slope_prime_contract b.val).2)
  have hI : ratFuncMapIdeal I = Ideal.span {f F, f G} := by
    simp only [ratFuncMapIdeal, I, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]; rfl
  have hle (p : I.minimalPrimes) : Ideal.span {f F, f G} ≤ q p := by
    rw [← hI]
    exact (localLen_ratFuncMapIdeal p.property).1.1.2
  have hdeg (P : MvPolynomial (Fin 3) L) :
      degreeOf 0 (planeMap (lineSplit u) (f P)) ≤ degY3 P ∧
      degreeOf 1 (planeMap (lineSplit u) (f P)) ≤ degBC3 P := by
    have h := plane_B u (f P)
    exact ⟨h.1.trans_eq (extend_degrees P).1, h.2.trans_eq (extend_degrees P).2⟩
  have H := plane_bound _ (lineSplit u) (lineSplit_z u)
    ((map_ne_zero_iff f hf).mpr hF) ((map_ne_zero_iff f hf).mpr hG) (rel_extend hF hG hrel)
    q hle hi (degY3 F * degBC3 G + degBC3 F * degY3 G) (by
      rintro _ _ rfl rfl hu hv hr
      exact (bezout_bihomog_finrank_le hu hv hr).trans
        (Nat.add_le_add (Nat.mul_le_mul (hdeg F).1 (hdeg G).2)
          (Nat.mul_le_mul (hdeg F).2 (hdeg G).1)))
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_)) H
  exact congrArg (· * degB p.val)
    ((localLen_ratFuncMapIdeal p.property).2.symm.trans (congrArg (localLen · (q p)) hI))

end

end Paley.Incidence

end
