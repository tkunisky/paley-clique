/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.GeneralKummerAndMellinSheaf
public import WeilConjectures.WeilSheaf.BaseChangeField.Cohomology
public import WeilConjectures.WeilSheaf.BaseChangeField.Stalk
public import WeilConjectures.WeilSheaf.CohomologyAdicConstantLattice
public import WeilConjectures.SixFunctors.ProEtale.Adic.FiniteAdicHFinite
public import WeilConjectures.WeilSheaf.GrothendieckLefschetz
public import WeilConjectures.WeilSheaf.TraceTriangleAdditivity
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# The signed Legendre Mellin twist at the coefficient prime two

We compute the Euler characteristic by evaluating a trace identity at exponent zero.
Let `d` be the order of the twisting character. Over every extension of cardinality
`Q = q^n`, summing the traces over the powers of the character replaces the parameter
by `z^d` with `z ≠ 0`. Add `(Q - 1 - d) * (Q - 3)` to this sum. The result is twice
the number of pairs `(z, t)` for which `(1 - z^d) * t * (t - 1) * (t - z^d)` is a
nonsquare. If `2^r` divides `n`, these pairs form orbits of size `2^r` under the
Galois group over the subfield of index `2^r`.

Counting points on the complement of the quadratic cover expresses the same corrected
sum as a finite sum of exponentials whose inverse bases are integral at two. This uses
integral cohomology only for constant coefficients on proper schemes. Eliminating one
exponential at a time propagates divisibility by `2^r` from the positive multiples of
`2^r` to zero. Hence the sum of the Euler characteristics plus `2 * d` vanishes.
Cyclotomic conjugacy and induction on the order then give `-2` for each character.

The section `Reduction` also computes the character values in characteristic two.
The Euler characteristic proof works directly with point counts, so it requires no
comparison between the Legendre sheaf and a sheaf with finite coefficients.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

universe u v

open CategoryTheory Limits AlgebraicGeometry WeilSheaf

namespace Paley.Arithmetic.MellinModTwoEuler

open TameCurveBound QuadraticKummer MellinSheaf LegendreSheaf LegendreSymPower

local notation "E" => PadicAlgCl 2

section Extension

open Scheme.Hom

variable (k K : Type u) [Field k] [Field K] [Algebra k K]

local notation:max "B" k:max => Spec (CommRingCat.of k)
local notation:max "ι₀" k:max => puncturedAffineLineIncl k (punctures k)
local notation "p₀" => Spec.map (CommRingCat.ofHom (algebraMap k K))
local notation "f₀" => AffineSpace.map PUnit p₀

private theorem preimage_base :
    f₀ ⁻¹ᵁ (ι₀ k).opensRange = (ι₀ K).opensRange := by
  change f₀ ⁻¹ᵁ (puncturedAffineLineOpen k (punctures k)).ι.opensRange =
    (puncturedAffineLineOpen K (punctures K)).ι.opensRange
  rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι, puncturedAffineLineOpen,
      Scheme.preimage_basicOpen_top, puncturedAffineLineOpen]
  simp [puncturePolynomial, punctures, Finset.prod_cons]

/-- The parameter map induced by extension of the ground field. -/
def changeBase : legendreBase K ⟶ legendreBase k :=
  IsOpenImmersion.lift (ι₀ k) (ι₀ K ≫ f₀) (by
    rintro _ ⟨x, rfl⟩
    change (ι₀ K) x ∈ f₀ ⁻¹ᵁ (ι₀ k).opensRange
    rw [preimage_base]
    exact ⟨x, rfl⟩)

private lemma changeBase_comp : changeBase k K ≫ ι₀ k = ι₀ K ≫ f₀ :=
  IsOpenImmersion.lift_fac _ _ _

private lemma changeBase_parameter :
    (changeBase k K).appTop (parameter k) = parameter K := by
  rw [parameter, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, changeBase_comp,
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.map_appTop_coord]
  rfl

theorem base_square :
    IsPullback (changeBase k K) (legendreBase K ↘ B K) (legendreBase k ↘ B k) p₀ :=
  (IsOpenImmersion.isPullback _ _ _ _ (changeBase_comp k K).symm
    (preimage_base k K)).paste_vert (AffineSpace.isPullback_map _)

private theorem family_square :
    ∃ g : legendreFamily K ⟶ legendreFamily k,
      IsPullback g (legendreProj K) (legendreProj k) (changeBase k K) := by
  have h := Chart.curve_pullback (parameter k) (changeBase k K).appTop.hom (parameter K)
    (changeBase_parameter k K) (isUnit_parameter k) (isUnit_parameter K)
  refine ⟨Chart.mapCurve (parameter k) (changeBase k K).appTop.hom (parameter K)
    (changeBase_parameter k K) (isUnit_parameter k) (isUnit_parameter K), ?_⟩
  refine h.of_iso (Iso.refl _) (Iso.refl _) (legendreBase K).isoSpec.symm
    (legendreBase k).isoSpec.symm ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.id_comp _).symm
  · exact (Category.id_comp _).symm
  · rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Scheme.isoSpec_hom,
      Scheme.toSpecΓ_naturality, ← Scheme.isoSpec_hom, Iso.inv_hom_id_assoc]
    rfl

variable [Finite k] [Finite K] [Fact (ringChar k ≠ 2)] [Fact (ringChar K ≠ 2)]

/-- Transport of the first higher direct image under extension of finite fields. -/
theorem legendre_transport (r : ℕ) (hr : Nat.card K = Nat.card k ^ r) :
    Nonempty (legendreSheaf K 2 ≅
      (WeilSheaf.transport (geometricFiberBaseChangeIso (base_square k K)) r
        (geometricFiberBaseChangeIso_hom_comp_geometricGaloisFrobenius
          (base_square k K) r hr)).obj (legendreSheaf k 2)) := by
  obtain ⟨g, h⟩ := family_square k K
  have hg : IsPullback g (legendreFamily K ↘ B K) (legendreFamily k ↘ B k) p₀ :=
    h.paste_vert (base_square k K)
  let θ := geometricFiberBaseChangeIso hg
  let θS := geometricFiberBaseChangeIso (base_square k K)
  have hθ := geometricFiberBaseChangeIso_hom_comp_geometricGaloisFrobenius hg r hr
  have hθS := geometricFiberBaseChangeIso_hom_comp_geometricGaloisFrobenius
    (base_square k K) r hr
  have hsq := geometricFiberBaseChangeIso_hom_comp_geometricFiberMap hg (base_square k K)
    (φ := legendreProj k) rfl (φ' := legendreProj K) rfl h.w.symm
  let T := ProEtaleWeilSheaf.transport (l := 2) θ r hθ
  let TS := ProEtaleWeilSheaf.transport (l := 2) θS r hθS
  refine ⟨ObjectProperty.isoMk _ ?_⟩
  exact (DerivedCategory.homologyFunctor _ 1).mapIso
    ((ProEtaleWeilSheaf.lowerStar K 2 (legendreProj K)).rightDerivedFunctor.mapIso
      (eqToIso (by rfl) ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso
        (ProEtaleWeilSheaf.adicConstantTransportIso (l := 2) θ r hθ) ≪≫
        (T.mapDerivedCategorySingleFunctor 0).symm.app _) ≪≫
      (ProEtaleWeilSheaf.transportRightDerivedLowerStarIso θ r hθ θS hθS _ _ hsq).app _) ≪≫
    (TS.mapDerivedCategoryHomologyFunctorIso 1).symm.app _

end Extension

section LocalTrace

open Scheme.Hom

variable (k : Type u) [Field k] [Finite k] [Fact (ringChar k ≠ 2)]

local notation "L" n:max => FiniteField.galoisExtension k n
local notation "Y" k:max => legendreBase k
local notation:max "B" k:max => Spec (CommRingCat.of k)

omit [Fact (ringChar k ≠ 2)] [Finite k] in
private lemma parameter_image {K : Type u} [Field K] [Finite K] [Algebra k K]
    (a : K) (ha : ∀ s ∈ punctures k, a ≠ algebraMap k K s) (h₀ : a ≠ 0) (h₁ : a ≠ 1) :
    ((puncturedAffineLinePointsEquiv k (punctures k) K).symm ⟨a, ha⟩).val =
      baseSection a h₀ h₁ ≫ changeBase k K := by
  let z : (Y k ↘ B k).fieldPoints K :=
    ⟨baseSection a h₀ h₁ ≫ changeBase k K, by
      rw [Category.assoc, (base_square k K).w, ← Category.assoc, comp_over]
      exact Category.id_comp _⟩
  suffices (puncturedAffineLinePointsEquiv k (punctures k) K).symm ⟨a, ha⟩ = z from
    congrArg Subtype.val this
  apply (puncturedAffineLinePointsEquiv k (punctures k) K).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  change a = (Scheme.ΓSpecIso (.of K)).hom.hom (z.val.appTop (parameter k))
  rw [show z.val = _ from rfl, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    changeBase_parameter, section_parameter]

omit [Fact (ringChar k ≠ 2)] in
private theorem point_image {n : ℕ} [Finite (L n)]
    (a : L n) (ha : ∀ s ∈ punctures k, a ≠ algebraMap k (L n) s)
    (h₀ : a ≠ 0) (h₁ : a ≠ 1) :
    (finitePointOfFieldPoint
      ((puncturedAffineLinePointsEquiv k (punctures k) (L n)).symm ⟨a, ha⟩)).val =
        changeBase k (L n) (parameterPoint a h₀ h₁).val := by
  unfold parameterPoint finitePointOfFieldPoint
  simp only [parameter_image k a ha h₀ h₁, ← extensionPoint_one a h₀ h₁, extensionPoint,
    Scheme.Hom.mapFieldPoints_coe]
  exact congrArg (fun x ↦ changeBase k (L n) (baseSection a h₀ h₁ x))
    (Subsingleton.elim (IsLocalRing.closedPoint (L n))
      ((specPoint (L n) 1).val (IsLocalRing.closedPoint _)))

/-- The Legendre trace at an arbitrary extension-valued parameter. -/
theorem trace_legendre {n : ℕ} (hn : n ≠ 0) [Fintype (L n)] [DecidableEq (L n)]
    (a : L n) (ha : ∀ s ∈ punctures k, a ≠ algebraMap k (L n) s) :
    (legendreSheaf k 2).traceFunction n
      ((puncturedAffineLinePointsEquiv k (punctures k) (L n)).symm ⟨a, ha⟩) =
      -∑ t : L n, (quadraticChar _ (t * (t - 1) * (t - a)) : E) := by
  have : Fact (ringChar (L n) ≠ 2) := ⟨by rw [← Algebra.ringChar_eq k (L n)]; exact Fact.out⟩
  have h₀ : a ≠ 0 := by simpa using ha 0 (by simp [punctures])
  have h₁ : a ≠ 1 := by simpa using ha 1 (by simp [punctures])
  let x' := parameterPoint a h₀ h₁
  let y := (puncturedAffineLinePointsEquiv k (punctures k) (L n)).symm ⟨a, ha⟩
  let x := finitePointOfFieldPoint y
  let F := legendreSheaf k 2
  have hc := FiniteField.nat_card_galoisExtension k n hn
  have hθ := geometricFiberBaseChangeIso_hom_comp_geometricGaloisFrobenius
    (base_square k (L n)) n hc
  let θ := geometricFiberBaseChangeIso (base_square k (L n))
  let Θ := specAlgHomAlgebraicClosureIso (algebraicClosureAlgEquiv k (L n)).symm.toAlgHom
  let f := Y k ↘ B k
  let g := Y (L n) ↘ B (L n)
  let s' := g.geometricFiberPointOfFinitePoint x'
  let s := Θ.inv ≫ s' ≫ θ.inv
  have hsq : Θ.hom ≫ s = s' ≫ θ.inv := Iso.hom_inv_id_assoc _ _
  have hs' := geometricFiberPointOfFinitePoint_comp_geometricGaloisFrobenius_pow g x'
  have hs := comp_geometricGaloisFrobenius_pow_mul_of_comp_eq _
    (symm_hom_comp_geometricGaloisFrobenius_pow hθ)
    (FiniteField.finrank_galoisExtension k n hn).symm
    (algebraicClosureAlgEquiv k (L n)).symm.toAlgHom hsq.symm hs'
  have hΘ := specGeometricFrobenius_pow_hom_comp_spec_map_algHom
    (algebraicClosureAlgEquiv k (L n)).symm.toAlgHom (g.degreeOver x'.val)
  rw [FiniteField.finrank_galoisExtension k n hn] at hΘ
  obtain ⟨e⟩ := nonempty_equiv_stalkAt_transport hθ (Nat.one_le_iff_ne_zero.mpr hn)
    F _ hsq hΘ hs' hs
  have hb₀ := geometricFiberPointOfFinitePoint_comp_geometricFiberProj_base f x
  have hb : (f.geometricFiberPointOfFinitePoint x ≫ f.geometricFiberProj).base
      (IsLocalRing.closedPoint _) = (s ≫ f.geometricFiberProj).base
        (IsLocalRing.closedPoint _) := by
    have hp : θ.inv ≫ f.geometricFiberProj = g.geometricFiberProj ≫ changeBase k (L n) :=
      geometricFiberBaseChangeInv_comp_geometricFiberProj (base_square k (L n))
    rw [hb₀, point_image k a ha h₀ h₁, show s = Θ.inv ≫ s' ≫ θ.inv from rfl,
      Category.assoc, Category.assoc, hp, ← Category.assoc s']
    exact congrArg (changeBase k (L n)).base
      ((geometricFiberPointOfFinitePoint_comp_geometricFiberProj_base g x').symm.trans
        (congrArg (s' ≫ g.geometricFiberProj).base
          (Subsingleton.elim _ (Θ.inv (IsLocalRing.closedPoint _)))))
  have hd : g.degreeOver x'.val = 1 := degree_parameterPoint _ _ _
  have hdvd : f.degreeOver x.val ∣ n * g.degreeOver x'.val := by
    rw [hd, mul_one]
    exact degreeOver_finitePointOfFieldPoint_dvd y
  have hp := F.charpoly_frobeniusEnd_stalkAt_of_dvd _ _ hb (hb₀ ▸ x.property) hdvd
    (geometricFiberPointOfFinitePoint_comp_geometricGaloisFrobenius_pow f x) hs
  obtain ⟨i⟩ := legendre_transport k (L n) n hc
  obtain ⟨j⟩ := nonempty_equiv_stalk_of_iso i x'
  have he := j.charpoly_frobeniusEnd.symm.trans (e.charpoly_frobeniusEnd.trans hp)
  rw [hd, mul_one] at he
  rw [← traceFunction_legendreSheaf a h₀ h₁, traceFunction_one, traceFunction_eq_trace,
    LinearMap.trace_eq_neg_charpoly_nextCoeff, LinearMap.trace_eq_neg_charpoly_nextCoeff]
  exact congrArg (fun p : Polynomial E ↦ -p.nextCoeff) he.symm

end LocalTrace

section Mellin

variable (k : Type u) [Field k] [Finite k] [Fact (ringChar k ≠ 2)]
  (η : MulChar k E)

local notation "L" n:max => FiniteField.galoisExtension k n
local notation "B" => Spec (CommRingCat.of k)

private theorem kummer_value {n : ℕ} (hn : n ≠ 0) (x : (gmScheme k ↘ B).fieldPoints (L n)) :
    (kummerSheaf k 2 η).traceFunction n x =
      η (Algebra.norm k (gmPointsEquiv k (L n) x).val) := by
  obtain ⟨a, rfl⟩ := (gmPointsEquiv k (L n)).symm.surjective x
  rw [Equiv.apply_symm_apply]
  exact traceFunction_kummerSheaf_extension k 2 η hn a

/-- The polynomial defining the quadratic cover after adjoining a root of the parameter. -/
def branch {K : Type*} [Field K] (a t : K) : K :=
  (1 - a) * (t * (t - 1) * (t - a))

theorem trace_mellin {n : ℕ} (hn : n ≠ 0) [Fintype (L n)] [DecidableEq (L n)]
    (a : L n) (ha : ∀ s ∈ punctures k, a ≠ algebraMap k (L n) s) :
    (mellinLegendreSheaf k 2 η).traceFunction n
      ((puncturedAffineLinePointsEquiv k (punctures k) (L n)).symm ⟨a, ha⟩) =
      -η (Algebra.norm k a) * ∑ t : L n, (quadraticChar _ (branch a t) : E) := by
  let e := puncturedAffineLinePointsEquiv k (punctures k) (L n)
  have hx : (Scheme.ΓSpecIso (.of (L n))).hom.hom
      ((e.symm ⟨a, ha⟩).val.appTop (parameter k)) = a :=
    congrArg Subtype.val (e.apply_symm_apply ⟨a, ha⟩)
  rw [mellinLegendreSheaf, traceFunction_tensorObj, KatzMC.traceFunction_kummerTwist,
    parameterLine, traceFunction_upperStar, kummer_value k η hn,
    traceFunction_quadraticKummerPullback _ _ hn, trace_legendre k hn, gmPointsEquiv_val,
    gmPointsEquiv_val, Scheme.Hom.mapFieldPoints_coe, Scheme.Hom.mapFieldPoints_coe,
    Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    CommRingCat.comp_apply, parameterMap, complementMap, gmOfUnit_coord, gmOfUnit_coord,
    map_sub, map_one, map_sub, map_one, hx]
  simp only [branch, map_mul, Int.cast_mul, ← Finset.mul_sum]
  ring

end Mellin

section Integral

open ProEtale

private lemma pullback_surj {S : Scheme.{u}} (e : S ≅ S) (i : ℕ) :
    Function.Surjective (integralAdicHPullback e 2 i) := by
  change Function.Surjective (continuousSheafHPullback e ℤ_[2] i)
  exact (Sheaf.H.bijective_map_of_isIso (continuousSheafIsoLowerStar e ℤ_[2]).inv i).2.comp
    (Sheaf.H.mapFunctor_bijective _ (constantIntIsoLowerStar e) _ i).2

private lemma inverse_integral {V : Type*} [AddCommGroup V] [Module E V]
    [Module ℤ_[2] V] [IsScalarTower ℤ_[2] E V]
    [FiniteDimensional E V] (F : Module.End E V)
    {M : Type*} [AddCommGroup M] [Module ℤ_[2] M] [Module.Finite ℤ_[2] M]
    (j : M →ₗ[ℤ_[2]] V) (hj : ∀ f : V →ₗ[E] E, (∀ x, f (j x) = 0) → f = 0)
    (hF : ∀ x, ∃ y, F (j y) = j x) {a : E} (ha : a ≠ 0)
    (he : F.charpoly.IsRoot a) : _root_.IsIntegral ℤ_[2] a⁻¹ := by
  have he' : Module.End.HasEigenvalue F.dualMap a := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, LinearMap.charpoly_dualMap]
    exact he
  obtain ⟨f, hf⟩ := he'.exists_hasEigenvector
  let g := (f.restrictScalars ℤ_[2]).comp j
  have hg : LinearMap.range g ≠ ⊥ := by
    intro h
    apply hf.2
    exact hj f fun x ↦ LinearMap.congr_fun (LinearMap.range_eq_bot.mp h) x
  refine isIntegral_of_smul_mem_submodule _ hg (Submodule.fg_range g) _ ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := hF x
  refine ⟨y, ?_⟩
  have h : f (F (j y)) = a * f (j y) := LinearMap.congr_fun hf.apply_eq_smul (j y)
  rw [hy] at h
  change f (j y) = a⁻¹ * f (j x)
  rw [h, inv_mul_cancel_left₀ ha]

end Integral

section Lattice

open ProEtale

variable (k : Type u) [Field k] [Finite k] [Fact (ringChar k ≠ 2)]
  (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]

/-- On a proper scheme, inverse Frobenius eigenvalues for constant coefficients are integral
at two. Projecting the integral cohomology onto an eigenfunctional gives a finite nonzero
module stable under the inverse eigenvalue, even when integral cohomology has torsion. -/
theorem integral_inverse_frobenius (i : ℕ) {a : E}
    (ha : a ∈ ((adicConstant k 2 X).cohomology i).frobeniusEnd.charpoly.roots) :
    _root_.IsIntegral ℤ_[2] a⁻¹ := by
  let f := X ↘ Spec (.of k)
  let b := f.geometricFiberToAlgebraicClosure
  have : IsProper b :=
    MorphismProperty.of_isPullback (P := @IsProper) (IsPullback.of_hasPullback _ _) ‹_›
  have hl : ((2 : ℕ) : AlgebraicClosure k) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : k) = 0 :=
      (algebraMap k (AlgebraicClosure k)).injective (by simpa only [map_natCast, map_zero] using h)
    exact (Fact.out : ringChar k ≠ 2)
      ((Nat.prime_two.eq_one_or_self_of_dvd _ (ringChar.dvd h')).resolve_left
        CharP.ringChar_ne_one)
  have hfin : ∀ m n, Finite (FiniteAdicH f.geometricFiber 2 m n) :=
    fun m n ↦ finite_finiteAdicH 2 b hl m n
  have := hfin 1 i
  have := module_finite_integralAdicH f.geometricFiber 2 i fun m n _ ↦ hfin m n
  obtain ⟨Θ, hΘ⟩ := exists_linearEquiv_adicConstantH_cohomology_adicConstantHPullback
    (k₀ := k) (l := 2) (Y := X) i
  let H := (adicConstant k 2 X).cohomology i
  let := Module.compHom H.carrier (algebraMap ℤ_[2] E)
  let : IsScalarTower ℤ_[2] E H.carrier := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let j := (Θ.toLinearMap.restrictScalars ℤ_[2]).comp (integralToAdicConstantH 2 f.geometricFiber i)
  refine inverse_integral H.frobeniusEnd j ?_ ?_ ?_
    ((Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).mp ha)
  · intro g hg
    have he := (isBaseChange_integralToAdicConstantH 2 f.geometricFiber i).algHom_ext
      (g.comp Θ.toLinearMap) 0 hg
    ext x
    obtain ⟨y, rfl⟩ := Θ.surjective x
    exact LinearMap.congr_fun he y
  · intro x
    obtain ⟨y, rfl⟩ := pullback_surj f.geometricGaloisFrobenius.asIso i x
    exact ⟨y, (hΘ _).symm.trans (congrArg Θ (adicConstantHPullback_integralToAdicConstantH
      2 f.geometricGaloisFrobenius.asIso i y))⟩
  · rintro rfl
    exact LinearMap.zero_notMem_roots_charpoly (LinearEquiv.isUnit_det' H.frobenius) ha

end Lattice

section Interpolation

/-- A finite combination of exponentials with inverse bases in the indicated ring. -/
private def Series (R : Subring E) (f : ℕ → E) : Prop :=
  ∃ s : Multiset (E × E), (∀ b ∈ s, b.2 ≠ 0 ∧ b.2⁻¹ ∈ R) ∧
    ∀ n, f n = (s.map fun b ↦ b.1 * b.2 ^ n).sum

namespace Series

variable {R : Subring E} {f g : ℕ → E}

private lemma zero : Series R (fun _ ↦ 0) := ⟨0, by simp⟩

private lemma term (c : E) {x : E} (hx : x ≠ 0) (hi : x⁻¹ ∈ R) :
    Series R (fun n ↦ c * x ^ n) :=
  ⟨{(c, x)}, by simp [hx, hi]⟩

private lemma add (hf : Series R f) (hg : Series R g) : Series R (fun n ↦ f n + g n) := by
  obtain ⟨s, hs, es⟩ := hf
  obtain ⟨t, ht, et⟩ := hg
  refine ⟨s + t, fun b hb ↦ ?_, by simp [es, et]⟩
  exact (Multiset.mem_add.mp hb).elim (hs b) (ht b)

private lemma scale (hf : Series R f) (c : E) : Series R (fun n ↦ c * f n) := by
  obtain ⟨s, hs, es⟩ := hf
  refine ⟨s.map (fun b ↦ (c * b.1, b.2)), ?_, ?_⟩
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
    exact hs a ha
  · intro n
    simp only [es, Multiset.map_map, Function.comp_apply, mul_assoc, Multiset.sum_map_mul_left]

private lemma sub (hf : Series R f) (hg : Series R g) : Series R (fun n ↦ f n - g n) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add (hg.scale (-1))

private lemma sum {ι : Type*} (s : Finset ι) (t : ι → ℕ → E)
    (ht : ∀ i, Series R (t i)) : Series R (fun n ↦ ∑ i ∈ s, t i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (R := R))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ht i).add ih

private lemma forget (hf : Series R f) : Series ⊤ f := by
  obtain ⟨s, hs, es⟩ := hf
  exact ⟨s, fun b hb ↦ ⟨(hs b hb).1, trivial⟩, es⟩

private lemma map (hf : Series ⊤ f) (σ : E ≃+* E) : Series ⊤ (fun n ↦ σ (f n)) := by
  obtain ⟨s, hs, es⟩ := hf
  refine ⟨s.map (fun a ↦ (σ a.1, σ a.2)), ?_, ?_⟩
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
    exact ⟨map_ne_zero_of_mem_nonZeroDivisors _ σ.injective
      (mem_nonZeroDivisors_iff_ne_zero.mpr (hs a ha).1), trivial⟩
  · simp [es, map_multiset_sum, Multiset.map_map]

private lemma dilate (hf : Series R f) (d : ℕ) : Series R (fun n ↦ f (d * n)) := by
  obtain ⟨s, hs, es⟩ := hf
  refine ⟨s.map (fun a ↦ (a.1, a.2 ^ d)), ?_, ?_⟩
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
    exact ⟨pow_ne_zero d (hs a ha).1, by rw [← inv_pow]; exact R.pow_mem (hs a ha).2 d⟩
  · simp [es, Multiset.map_map, pow_mul]

/-- Eliminate one exponential by subtracting the next term times its inverse base.
Any additive subgroup stable under those inverses contains the zeroth term if it
contains every positive term. -/
private lemma at_zero (hf : Series R f) (S : AddSubgroup E)
    (hs : ∀ a ∈ R, ∀ x ∈ S, a * x ∈ S) (h : ∀ n, n ≠ 0 → f n ∈ S) : f 0 ∈ S := by
  obtain ⟨s, hr, es⟩ := hf
  induction s using WellFounded.induction (measure Multiset.card).wf generalizing f with
  | h s ih =>
    induction s using Multiset.induction_on with
    | empty => simp [es]
    | cons a s _ =>
      let t := s.map fun b ↦ (b.1 - a.2⁻¹ * b.1 * b.2, b.2)
      have ht : t.card < (a ::ₘ s).card := by simp [t]
      obtain ⟨ha, hu⟩ := hr a (Multiset.mem_cons_self _ _)
      have he := ih t ht (f := fun n ↦ f n - a.2⁻¹ * f (n + 1))
        (fun n hn ↦ S.sub_mem (h n hn) (hs _ hu _ (h _ (Nat.succ_ne_zero n)))) (by
          intro b hb
          obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hb
          exact hr c (Multiset.mem_cons_of_mem hc)) (by
          intro n
          rw [es, es]
          simp only [t, Multiset.map_cons, Multiset.sum_cons, Multiset.map_map,
            Function.comp_apply]
          have aux (b : E × E) :
              (b.1 - a.2⁻¹ * b.1 * b.2) * b.2 ^ n =
              b.1 * b.2 ^ n - a.2⁻¹ * (b.1 * b.2 ^ (n + 1)) := by ring
          simp_rw [aux]
          rw [Multiset.sum_map_sub, Multiset.sum_map_mul_left, pow_succ a.2]
          field_simp
          ring)
      simpa only [sub_add_cancel] using S.add_mem he (hs _ hu _ (h 1 one_ne_zero))

private lemma eq_zero (hf : Series ⊤ f) (hg : Series ⊤ g)
    (h : ∀ n, n ≠ 0 → f n = g n) : f 0 = g 0 := by
  apply sub_eq_zero.mp
  exact (hf.sub hg).at_zero ⊥ (by simp) (fun n hn ↦ by simp [h n hn])

private lemma trace (H : FrobeniusModule.{v} E)
    (hi : ∀ a ∈ H.frobeniusEnd.charpoly.roots, a⁻¹ ∈ R) :
    Series R fun n ↦ LinearMap.trace E _ (H.frobeniusEnd ^ n) := by
  simp_rw [LinearMap.trace_pow_eq_sum_pow_roots_charpoly]
  have h := LinearMap.zero_notMem_roots_charpoly (LinearEquiv.isUnit_det' H.frobenius)
  change 0 ∉ H.frobeniusEnd.charpoly.roots at h
  generalize H.frobeniusEnd.charpoly.roots = s at h hi ⊢
  induction s using Multiset.induction_on with
  | empty => simpa using (zero (R := R))
  | cons a s ih =>
    simp only [Multiset.mem_cons, not_or] at h
    simp only [Multiset.map_cons, Multiset.sum_cons]
    simpa only [one_mul] using (term 1 (Ne.symm h.1) (hi a (Multiset.mem_cons_self _ _))).add
      (ih h.2 (fun b hb ↦ hi _ (Multiset.mem_cons_of_mem hb)))

end Series

end Interpolation

section Counts

private abbrev integers : Subring E := (integralClosure ℤ_[2] E).toSubring

variable {k : Type u} [Field k] [Finite k] [Fact (ringChar k ≠ 2)]
  {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]

/-- The global alternating trace, including the Euler characteristic at exponent zero. -/
def altTrace (F : WeilSheaf k 2 X) (n : ℕ) : E :=
  ∑ᶠ i : ℤ, (i.negOnePow : ℤ) • LinearMap.trace E _
    ((F.compactlySupportedCohomology i).frobeniusEnd ^ n)

theorem altTrace_zero (F : WeilSheaf k 2 X) :
    altTrace F 0 = (compactlySupportedEulerChar F : E) := by
  symm
  refine ((Int.castAddHom E).map_finsum_of_injective Int.cast_injective _).trans
    (finsum_congr fun i ↦ ?_)
  simp only [Int.coe_castAddHom, Int.cast_mul, Int.cast_natCast, pow_zero,
    LinearMap.trace_one, zsmul_eq_mul]

theorem altTrace_pos (F : WeilSheaf k 2 X) {n : ℕ} (hn : n ≠ 0) :
    altTrace F n = ∑ᶠ x, F.traceFunction n x := by
  have h := WeilComplex.sum_trace_compactlySupportedCohomology_eq_sum_traceFunction
    (toComplex.obj F) hn
  simp_rw [WeilComplex.traceFunction_toComplex] at h
  exact h

private lemma series_altTrace (F : WeilSheaf k 2 X) {R : Subring E}
    (hR : ∀ i : ℕ, ∀ a ∈ (F.compactlySupportedCohomology i).frobeniusEnd.charpoly.roots,
      a⁻¹ ∈ R) : Series R (altTrace F) := by
  obtain ⟨s, hs⟩ := WeilComplex.exists_finset_subsingleton_compactlySupportedCohomology
    (toComplex.obj F)
  let t (i : ℤ) (n : ℕ) := (i.negOnePow : ℤ) • LinearMap.trace E _
    ((F.compactlySupportedCohomology i).frobeniusEnd ^ n)
  have eq : altTrace F = fun n ↦ ∑ i ∈ s, t i n := by
    funext n
    refine finsum_eq_sum_of_support_subset _ (fun i hi ↦ ?_)
    by_contra h
    have : Subsingleton (F.compactlySupportedCohomology i).carrier := hs i h
    exact hi (by simp only [LinearMap.trace_eq_zero_of_subsingleton, smul_zero])
  rw [eq]
  refine Series.sum s t fun i ↦ ?_
  rcases lt_or_ge i 0 with hi | hi
  · have := subsingleton_compactlySupportedCohomology_of_neg F hi
    simp only [t, LinearMap.trace_eq_zero_of_subsingleton, smul_zero]
    exact Series.zero
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hi
  simp only [t, zsmul_eq_mul]
  exact (Series.trace _ (hR m)).scale _

private lemma geometric_series (F : WeilSheaf k 2 X) : Series ⊤ (altTrace F) :=
  series_altTrace F (fun _ _ _ ↦ trivial)

variable (k) in
private lemma proper_series (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] :
    Series integers (altTrace (adicConstant k 2 X)) := by
  apply series_altTrace
  intro i a ha
  obtain ⟨e⟩ := WeilComplex.nonempty_equiv_compactlySupportedCohomology_cohomology
    (toComplex.obj (adicConstant k 2 X)) i
  apply integral_inverse_frobenius k X i
  exact (congrArg (fun p : Polynomial E ↦ a ∈ p.roots) e.charpoly_frobeniusEnd).mpr ha

variable (k X) in
private theorem count_series :
    ∃ f : ℕ → E, Series integers f ∧ ∀ n : ℕ, n ≠ 0 →
      f n = ((X ↘ Spec (.of k)).pointCount n : E) := by
  obtain ⟨C, p, j, hp, hj, he, -, -⟩ := exists_dense_compactification (X ↘ Spec (.of k))
  let : C.Over (Spec (.of k)) := ⟨p⟩
  have : IsProper (C ↘ Spec (.of k)) := hp
  have : j.IsOver (Spec (.of k)) := ⟨he⟩
  let D : TopologicalSpace.Closeds C :=
    ⟨(Set.range j.base)ᶜ, j.isOpenEmbedding.isOpen_range.isClosed_compl⟩
  let Z := (Scheme.IdealSheafData.vanishingIdeal D).subscheme
  let i : Z ⟶ C := (Scheme.IdealSheafData.vanishingIdeal D).subschemeι
  have : IsClosedImmersion i :=
    inferInstanceAs (IsClosedImmersion (Scheme.IdealSheafData.vanishingIdeal D).subschemeι)
  have hij : Set.range i.base = (Set.range j.base)ᶜ :=
    (Scheme.IdealSheafData.range_subschemeι _).trans
      (by simp [Scheme.IdealSheafData.coe_support_vanishingIdeal, D])
  let : Z.Over (Spec (.of k)) := ⟨i ≫ p⟩
  have : i.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : IsProper (Z ↘ Spec (.of k)) := inferInstanceAs (IsProper (i ≫ p))
  refine ⟨_, (proper_series k C).sub (proper_series k Z), fun n hn ↦ ?_⟩
  have h := Nat.one_le_iff_ne_zero.mpr hn
  unfold altTrace
  rw [← pointCount_eq_finsum_trace_compactlySupportedCohomology k 2 C h,
    ← pointCount_eq_finsum_trace_compactlySupportedCohomology k 2 Z h, sub_eq_iff_eq_add]
  let K := FiniteField.galoisExtension k n
  have : Finite K := Module.finite_of_finite k
  have := (C ↘ Spec (.of k)).finite_fieldPoints K
  have := (X ↘ Spec (.of k)).finite_fieldPoints K
  have := (Z ↘ Spec (.of k)).finite_fieldPoints K
  have hc (A : Type u) [Finite A] : (∑ᶠ _ : A, (1 : E)) = Nat.card A := by
    let := Fintype.ofFinite A
    rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_one,
      Nat.card_eq_fintype_card]
  have hsum := Scheme.Hom.finsum_fieldPoints_eq_add_of_openClosed (k₀ := k) (K := K)
    j i hij (fun _ ↦ (1 : E))
  simp only [hc] at hsum
  exact hsum

end Counts

section Surface

variable (k : Type u) [Field k] (d : ℕ)

private abbrev Idx := ULift.{u} (Fin 3)

local notation "B" => Spec (CommRingCat.of k)
local notation "A" => 𝔸(Idx; B)

/-- The open set where the root coordinate and the equation of the cover are nonzero. -/
private def surfaceOpen : (A).Opens :=
  let z := AffineSpace.coord B (⟨0⟩ : Idx)
  let t := AffineSpace.coord B (⟨1⟩ : Idx)
  let y := AffineSpace.coord B (⟨2⟩ : Idx)
  (A).basicOpen (z * (y ^ 2 - (1 - z ^ d) * (t * (t - 1) * (t - z ^ d))))

private abbrev surface := (surfaceOpen k d).toScheme

private instance : IsAffine (surface k d) :=
  (isAffineOpen_top (A)).basicOpen _

private instance : QuasiCompact (surface k d ↘ B) :=
  (quasiCompact_iff_compactSpace _).mpr inferInstance

private instance : LocallyOfFiniteType (surface k d ↘ B) :=
  inferInstanceAs (LocallyOfFiniteType ((surfaceOpen k d).ι ≫ (A) ↘ B))

private instance : IsSeparated (surface k d ↘ B) :=
  inferInstanceAs (IsSeparated ((surfaceOpen k d).ι ≫ (A) ↘ B))

variable (K : Type u) [Field K]

private def triples : (Idx.{u} → K) ≃ K × K × K where
  toFun v := (v ⟨0⟩, v ⟨1⟩, v ⟨2⟩)
  invFun x i := ![x.1, x.2.1, x.2.2] i.down
  left_inv v := by
    funext ⟨i⟩
    fin_cases i <;> rfl
  right_inv _ := rfl

private def surfacePoints [Algebra k K] :
    (surface k d ↘ B).fieldPoints K ≃
      {x : K × K × K // x.1 ≠ 0 ∧ x.2.2 ^ 2 ≠ branch (x.1 ^ d) x.2.1} := by
  refine ((A ↘ B).fieldPointsOpensEquiv (surfaceOpen k d) K).trans
    (((AffineSpace.fieldPointsEquivPi Idx k K).trans (triples K)).subtypeEquiv ?_)
  intro x
  let z := AffineSpace.coord B (⟨0⟩ : Idx)
  let t := AffineSpace.coord B (⟨1⟩ : Idx)
  let y := AffineSpace.coord B (⟨2⟩ : Idx)
  let p := z * (y ^ 2 - (1 - z ^ d) * (t * (t - 1) * (t - z ^ d)))
  have h : x.val default ∈ surfaceOpen k d ↔ IsUnit (x.val.appTop p) := by
    rw [← Scheme.Hom.mem_preimage, show surfaceOpen k d = (A).basicOpen p from rfl,
      Scheme.preimage_basicOpen_top]
    refine ⟨fun hx ↦ Scheme.isUnit_of_le_basicOpen ?_, fun hu ↦ ?_⟩
    · intro w _
      rwa [Unique.eq_default w]
    · rw [Scheme.basicOpen_of_isUnit _ hu]
      trivial
  rw [h, ← MulEquiv.isUnit_map (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv]
  change IsUnit ((Scheme.ΓSpecIso (.of K)).hom.hom _) ↔ _
  simp only [isUnit_iff_ne_zero, p, map_mul, map_sub, map_one, map_pow, mul_ne_zero_iff,
    sub_ne_zero]
  rfl

variable [Fintype K] [DecidableEq K]

private lemma sum_indicator {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    (∑ i, if p i then (1 : ℤ) else 0) = Fintype.card (Subtype p) := by
  rw [Finset.sum_boole, Fintype.card_subtype]

private lemma sum_units {M : Type*} [AddCommMonoid M] (f : K → M) :
    ∑ z : K, (if z ≠ 0 then f z else 0) = ∑ z : Kˣ, f z := by
  rw [← Finset.sum_filter, Finset.sum_subtype _ (p := fun z : K ↦ z ≠ 0) (by simp)]
  exact (Equiv.sum_comp (unitsEquivNeZero : Kˣ ≃ {z : K // z ≠ 0}) fun z ↦ f z.val).symm

private def total (d : ℕ) : ℤ :=
  ∑ z : Kˣ, ∑ t : K, quadraticChar K (branch ((z : K) ^ d) t)

private theorem surface_count [Algebra k K] (hk : ringChar K ≠ 2) :
    (Nat.card ((surface k d ↘ B).fieldPoints K) : ℤ) =
      (Fintype.card K - 1 : ℤ) * Fintype.card K * (Fintype.card K - 1) - total K d := by
  rw [Nat.card_congr (surfacePoints k d K), Nat.card_eq_fintype_card, ← sum_indicator,
    Fintype.sum_prod_type]
  have h (v : K) : (∑ y : K, if y ^ 2 ≠ v then (1 : ℤ) else 0) =
      Fintype.card K - 1 - quadraticChar K v := by
    have he : (Fintype.card {s : K // s ^ 2 = v} : ℤ) = quadraticChar K v + 1 := by
      simpa only [Set.toFinset_card] using! quadraticChar_card_sqrts hk v
    rw [sum_indicator, Fintype.card_subtype_compl (fun y : K ↦ y ^ 2 = v), Nat.cast_sub
      (Fintype.card_subtype_le _), he]
    ring
  simp only [Fintype.sum_prod_type, ite_and, ← Finset.ite_sum_zero, h]
  rw [sum_units]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_units, Nat.cast_sub (Fintype.one_lt_card.le), Nat.cast_one, total]
  ring

end Surface

section PowerMap

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K]

private theorem card_kernel {d : ℕ} (hd : d ∣ Fintype.card Kˣ) :
    Fintype.card {x : Kˣ // x ^ d = 1} = d := by
  have : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hd Fintype.card_pos).ne'⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  rw [Nat.card_eq_fintype_card] at hg
  have h := IsPrimitiveRoot.orderOf g
  rw [hg] at h
  have hp := h.pow Fintype.card_pos (Nat.div_mul_cancel hd).symm
  rw [← Nat.card_eq_fintype_card]
  exact (Nat.card_congr (Equiv.subtypeEquivRight fun x ↦
    (mem_rootsOfUnity d x).symm)).trans hp.card_rootsOfUnity'

private lemma card_power_fiber {d : ℕ} (hd : d ∣ Fintype.card Kˣ) (y : Kˣ) :
    Fintype.card {x : Kˣ // x ^ d = y ^ d} = d := by
  refine (Fintype.card_congr ((Equiv.mulRight y⁻¹).subtypeEquiv
    (p := fun x ↦ x ^ d = y ^ d) (q := fun x ↦ x ^ d = 1) ?_)).trans (card_kernel hd)
  intro x
  simp [mul_pow, mul_inv_eq_one]

variable (k : Type u) [Field k] [Finite k] (η : MulChar k E) [Algebra k K]

omit [Finite k] in
private lemma norm_power_iff {K : Type u} [Field K] [Finite K] [Algebra k K]
    (g : Kˣ) (hg : ∀ y, y ∈ Submonoid.powers g) (m : ℕ) :
    η (Algebra.norm k (g : K)) ^ m = 1 ↔ orderOf η ∣ m := by
  rw [orderOf_dvd_iff_pow_eq_one]
  let w := Units.map (Algebra.norm k (S := K)) g
  change η (w : k) ^ m = 1 ↔ _
  rw [← MulChar.pow_apply_coe]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, MulChar.one_apply_coe]⟩
  ext1 x
  obtain ⟨y, rfl⟩ := FiniteField.unitsMap_norm_surjective k K x
  obtain ⟨r, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (hg y)
  rw [MulChar.one_apply_coe, map_pow, Units.val_pow_eq_pow_val, map_pow, h, one_pow]

omit [Finite k] in
private theorem primitive_value {K : Type u} [Field K] [Finite K] [Algebra k K]
    (g : Kˣ) (hg : ∀ y, y ∈ Submonoid.powers g) :
    IsPrimitiveRoot (η (Algebra.norm k (g : K))) (orderOf η) :=
  ⟨(norm_power_iff k η g hg _).mpr dvd_rfl, fun m ↦ (norm_power_iff k η g hg m).mp⟩

omit [Finite k] in
private theorem degree_dvd : orderOf η ∣ Fintype.card Kˣ := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := Kˣ)
  rw [← norm_power_iff k η g hg, ← map_pow, ← map_pow,
    ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one, map_one]

omit [Finite k] in
private theorem card_eq_character_sum (x : Kˣ) :
    (Fintype.card {z : Kˣ // z ^ orderOf η = x} : E) =
      ∑ i ∈ Finset.range (orderOf η), (η ^ i) (Algebra.norm k (x : K)) := by
  let w := Units.map (Algebra.norm k (S := K)) x
  change _ = ∑ i ∈ Finset.range (orderOf η), (η ^ i) (w : k)
  simp only [MulChar.pow_apply_coe]
  by_cases h : η (w : k) = 1
  · simp only [h, one_pow, Finset.sum_const, Finset.card_range, nsmul_one]
    obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := Kˣ)
    obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).mp (hg x)
    change η (Algebra.norm k (x : K)) = 1 at h
    rw [← hm, Units.val_pow_eq_pow_val, map_pow, map_pow, norm_power_iff k η g hg] at h
    obtain ⟨r, rfl⟩ := h
    rw [← hm, mul_comm (orderOf η), pow_mul, card_power_fiber (degree_dvd k η)]
  · have ht : IsEmpty {z : Kˣ // z ^ orderOf η = x} := by
      constructor
      rintro ⟨z, hz⟩
      apply h
      change η (Algebra.norm k (x : K)) = 1
      rw [← hz, Units.val_pow_eq_pow_val, map_pow, map_pow]
      let v := Units.map (Algebra.norm k (S := K)) z
      change η (v : k) ^ orderOf η = 1
      rw [← MulChar.pow_apply_coe, pow_orderOf_eq_one, MulChar.one_apply_coe]
    rw [Fintype.card_eq_zero, Nat.cast_zero, geom_sum_eq h, ← MulChar.pow_apply_coe,
      pow_orderOf_eq_one, MulChar.one_apply_coe, sub_self, zero_div]

omit [Finite k] in
private theorem sum_power (f : K → E) :
    (∑ z : Kˣ, f ((z : K) ^ orderOf η)) =
      ∑ i ∈ Finset.range (orderOf η), ∑ x : Kˣ, (η ^ i) (Algebra.norm k (x : K)) * f x := by
  rw [Finset.sum_comm]
  have h := Fintype.sum_fiberwise (fun z : Kˣ ↦ z ^ orderOf η)
    (fun z ↦ f ((z ^ orderOf η : Kˣ) : K))
  rw [← show (∑ z : Kˣ, f ((z ^ orderOf η : Kˣ) : K)) =
    ∑ z : Kˣ, f ((z : K) ^ orderOf η) by simp, ← h]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_mul, ← card_eq_character_sum]
  simp only [show ∀ z : {z : Kˣ // z ^ orderOf η = x}, z.val ^ orderOf η = x from
    fun z ↦ z.property, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end PowerMap

section Orbits

open Equiv.Perm

private theorem card_multiple {α : Type*} [Fintype α] (σ : Equiv.Perm α) (m : ℕ)
    (h : σ ^ (2 ^ (m + 1)) = 1) (hf : ∀ x, (σ ^ (2 ^ m)) x ≠ x) :
    2 ^ (m + 1) ∣ Fintype.card α := by
  classical
  have he : σ.support = Finset.univ := by
    ext x
    simp only [mem_support, Finset.mem_univ, iff_true]
    exact fun hx ↦ hf x (pow_apply_eq_self_of_apply_eq_self hx _)
  rw [← Finset.card_univ, ← he, ← sum_cycleType]
  apply Multiset.dvd_sum
  intro n hn
  obtain ⟨j, hj, hj'⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    ((dvd_of_mem_cycleType hn).trans (orderOf_dvd_of_pow_eq_one h))
  rcases Nat.eq_or_lt_of_le hj with rfl | hj
  · exact dvd_of_eq hj'.symm
  obtain ⟨c, τ, rfl, hd, hc, rfl⟩ := mem_cycleType_iff.mp hn
  obtain ⟨x, hx⟩ := hc.nonempty_support
  have hτ := (disjoint_iff_eq_or_eq.mp hd x).resolve_left (mem_support.mp hx)
  have ho : c ^ (2 ^ m) = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, hc.orderOf, hj']
    exact pow_dvd_pow _ (by omega)
  exact False.elim (hf x (by rw [hd.commute.mul_pow, ho, one_mul]
                             exact pow_apply_eq_self_of_apply_eq_self hτ _))

variable {K : Type u} [Field K] [Fintype K]

private lemma square_of_fixed (hk : ringChar K ≠ 2) (Q : ℕ)
    (hq : Odd Q) (hc : Fintype.card K = Q ^ 2) {x : K} (hx : x ^ Q = x) :
    IsSquare x := by
  classical
  by_cases h : x = 0
  · simp [h]
  apply (quadraticChar_one_iff_isSquare h).mp
  rw [quadraticChar_eq_pow_of_char_ne_two hk h, hc, ite_eq_left]
  obtain ⟨b, rfl⟩ := hq
  have he : (2 * b + 1) ^ 2 / 2 = (2 * b) * (b + 1) := by
    rw [show (2 * b + 1) ^ 2 = 2 * ((2 * b) * (b + 1)) + 1 by ring]
    omega
  rw [pow_succ] at hx
  rw [he, pow_mul, mul_right_cancel₀ h (hx.trans (one_mul x).symm), one_pow]

private abbrev Bad (K : Type u) [Field K] (d : ℕ) :=
  {x : Kˣ × K // ¬IsSquare (branch ((x.1 : K) ^ d) x.2)}

private def move (d : ℕ) (e : K ≃+* K) : Equiv.Perm (Bad K d) :=
  ((Units.mapEquiv e.toMulEquiv).toEquiv.prodCongr e.toEquiv).subtypeEquiv fun x ↦ by
    change (¬IsSquare (branch ((x.1 : K) ^ d) x.2)) ↔ ¬IsSquare (branch (e (x.1 : K) ^ d) (e x.2))
    rw [show branch (e (x.1 : K) ^ d) (e x.2) =
        e (branch ((x.1 : K) ^ d) x.2) by simp [branch]]
    exact not_congr ⟨IsSquare.map e, fun h ↦ by simpa using h.map e.symm⟩

omit [Fintype K] in
private theorem move_pow (d : ℕ) (e : K ≃+* K) (x : Bad K d) (m : ℕ) :
    (((move d e ^ m) x).val.1 : K) = e^[m] (x.val.1 : K) ∧
      ((move d e ^ m) x).val.2 = e^[m] x.val.2 := by
  induction m with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    rw [pow_succ', Function.iterate_succ']
    exact ⟨congrArg e ih.1, congrArg e ih.2⟩

open FiniteField in
/-- A nonsquare cannot descend to the index-two subfield. Every Frobenius orbit
of a pair giving a nonsquare therefore has the full two-part of the degree. -/
private theorem bad_dvd (k : Type u) [Field k] [Fintype k] [Algebra k K]
    (hk : ringChar k ≠ 2) (d m b : ℕ)
    (h : Fintype.card K = Fintype.card k ^ (b * 2 ^ (m + 1))) :
    2 ^ (m + 1) ∣ Nat.card (Bad K d) := by
  classical
  let e := (frobeniusAlgEquivOfAlgebraic k K).toRingEquiv
  let σ := move d e
  have hs (x : Bad K d) (i : ℕ) :
      (((σ ^ i) x).val.1 : K) = (x.val.1 : K) ^ (Fintype.card k ^ i) ∧
        ((σ ^ i) x).val.2 = x.val.2 ^ (Fintype.card k ^ i) := by
    simpa only [e, AlgEquiv.coe_toRingEquiv, coe_frobeniusAlgEquivOfAlgebraic_iterate]
      using move_pow d e x i
  rw [Nat.card_eq_fintype_card]
  apply card_multiple (σ ^ b) m
  · rw [← pow_mul]
    ext x
    all_goals
      have hh := hs x (b * 2 ^ (m + 1))
      rw [← h, pow_card, pow_card] at hh
      first | exact hh.1 | exact hh.2
  · intro x hx
    rw [← pow_mul] at hx
    let Q := Fintype.card k ^ (b * 2 ^ m)
    have hq : Odd Q := (Nat.odd_iff.mpr (odd_card_of_char_ne_two hk)).pow
    have hc : Fintype.card K = Q ^ 2 := by rw [h, pow_succ, ← mul_assoc, pow_mul]
    have hK : ringChar K ≠ 2 := by rw [← Algebra.ringChar_eq k K]; exact hk
    apply x.property
    apply square_of_fixed hK Q hq hc
    let f := frobeniusAlgEquivOfAlgebraic k K ^ (b * 2 ^ m)
    have hf (a : K) : f a = a ^ Q := by
      have he (j : ℕ) : (frobeniusAlgEquivOfAlgebraic k K ^ j) a =
          a ^ (Fintype.card k ^ j) := by
        induction j with
        | zero => simp
        | succ j ih =>
          rw [pow_succ', AlgEquiv.mul_apply, ih, coe_frobeniusAlgEquivOfAlgebraic,
            pow_succ, pow_mul]
      exact he _
    have hh := hs x (b * 2 ^ m)
    rw [hx] at hh
    have h1 : f (x.val.1 : K) = (x.val.1 : K) := (hf _).trans hh.1.symm
    have h2 : f x.val.2 = x.val.2 := (hf _).trans hh.2.symm
    rw [← hf]
    simp [branch, h1, h2]

end Orbits

section Parity

variable (K : Type u) [Field K] [Fintype K] [DecidableEq K]

open Classical in
private lemma indicator_branch (a : Kˣ) (t : K) :
    quadraticChar K (branch (a : K) t) +
        2 * (if ¬IsSquare (branch (a : K) t) then (1 : ℤ) else 0) =
      if a = 1 then 0 else
        1 - (if t = 0 then 1 else 0) - (if t = 1 then 1 else 0) -
          (if t = (a : K) then 1 else 0) := by
  have h (x : K) :
      quadraticChar K x + 2 * (if ¬IsSquare x then (1 : ℤ) else 0) =
        if x = 0 then 0 else 1 := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hs : IsSquare x
    · simp [hx, hs, (quadraticChar_one_iff_isSquare hx).mpr hs]
    · simp [hx, hs, quadraticChar_neg_one_iff_not_isSquare.mpr hs]
  rw [h]
  by_cases ha : a = 1
  · simp [ha, branch]
  have ha' : (a : K) ≠ 1 := fun e ↦ ha (Units.ext e)
  by_cases ht : t = 0
  · simp [ht, ha, branch, Ne.symm a.ne_zero]
  by_cases hu : t = 1
  · simp [hu, ha, branch, Ne.symm ha']
  by_cases hv : t = (a : K)
  · simp [hv, ha, branch, ha']
  simp [branch, mul_eq_zero, sub_eq_zero, ht, hu, hv, Ne.symm ha', ha]

/-- Replacing every nonzero character value by one introduces twice the
number of nonsquares. The remaining count only uses the three distinct roots. -/
private theorem total_eq (d : ℕ) (hd : d ∣ Fintype.card Kˣ) :
    total K d + 2 * Nat.card (Bad K d) =
      ((Fintype.card K : ℤ) - 1 - d) * (Fintype.card K - 3) := by
  classical
  rw [Nat.card_eq_fintype_card, ← sum_indicator, Fintype.sum_prod_type,
    Finset.mul_sum, total, ← Finset.sum_add_distrib]
  have h (z : Kˣ) :
      (∑ t : K, quadraticChar K (branch ((z : K) ^ d) t)) +
          2 * ∑ t : K, (if ¬IsSquare (branch ((z : K) ^ d) t) then (1 : ℤ) else 0) =
        ((1 : ℤ) - if z ^ d = 1 then 1 else 0) * (Fintype.card K - 3) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Units.val_pow_eq_pow_val]
    simp_rw [indicator_branch]
    by_cases he : z ^ d = 1
    · simp [he]
    simp [he, Finset.sum_sub_distrib]
    ring
  simp_rw [h]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, sum_indicator,
    card_kernel hd, Finset.card_univ, nsmul_one, Fintype.card_units,
    Nat.cast_sub Fintype.one_lt_card.le, Nat.cast_one]

end Parity

section Congruences

private lemma integer_dvd {c : ℤ} (m : ℕ)
    (h : ((2 : E) ^ m)⁻¹ * c ∈ integers) : (2 : ℤ) ^ m ∣ c := by
  let j := IsScalarTower.toAlgHom ℤ_[2] ℚ_[2] E
  have hi : _root_.IsIntegral ℤ_[2] (((2 : ℚ_[2]) ^ m)⁻¹ * c) := by
    apply (isIntegral_algHom_iff j j.injective).mp
    rw [map_mul, map_inv₀, map_pow, map_ofNat, map_intCast]
    exact h
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have hz' : ((2 : ℚ_[2]) ^ m) * z = c := by
    change (2 : ℚ_[2]) ^ m * algebraMap ℤ_[2] ℚ_[2] z = _
    rw [hz, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hle : ‖(c : ℤ_[2])‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
    rw [PadicInt.norm_intCast_eq_padic_norm, ← hz', norm_mul, PadicInt.norm_coe]
    apply (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one z)).trans
    have hp : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using Padic.norm_p (p := 2)
    simp [norm_pow, hp]
  simpa using (PadicInt.norm_int_le_pow_iff_dvd (p := 2) (k := c) (n := m)).mp
    (by simpa using hle)

private lemma zero_by_congruences {f : ℕ → E} (hf : Series integers f) {c : ℤ}
    (hc : f 0 = c)
    (hd : ∀ m b : ℕ, b ≠ 0 → ∃ z : ℤ, f (2 ^ (m + 1) * b) = 2 ^ (m + 1) * (z : E)) :
    c = 0 := by
  have ha (m : ℕ) : (2 : ℤ) ^ (m + 1) ∣ c := by
    let d := 2 ^ (m + 1)
    have hi := (hf.dilate d).scale (((2 : E) ^ (m + 1))⁻¹)
    have he := hi.at_zero integers.toAddSubgroup
      (fun _ ha _ hb ↦ integers.mul_mem ha hb) (by
        intro b hb
        obtain ⟨z, hz⟩ := hd m b hb
        change ((2 : E) ^ (m + 1))⁻¹ * f (2 ^ (m + 1) * b) ∈ integers
        rw [hz, inv_mul_cancel_left₀ (by positivity)]
        exact intCast_mem integers z)
    rw [mul_zero, hc] at he
    exact integer_dvd _ he
  by_contra h
  have hd := Int.natAbs_dvd_natAbs.mpr (ha c.natAbs)
  rw [Int.natAbs_pow, show (2 : ℤ).natAbs = 2 from rfl] at hd
  exact (not_lt_of_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr h) hd))
    ((Nat.lt_succ_self _).trans Nat.lt_two_pow_self)

private lemma inverse_card (q : ℕ) (hq : Odd q) :
    (q : E)⁻¹ ∈ integers := by
  have hu : IsUnit (q : ℤ_[2]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
      (Nat.coprime_two_left.mpr hq))
  have hi := (integralClosure ℤ_[2] E).algebraMap_mem (↑hu.unit⁻¹)
  change algebraMap ℤ_[2] E (↑hu.unit⁻¹) ∈ integers at hi
  convert hi using 1
  have h : (q : E) * algebraMap ℤ_[2] E (↑hu.unit⁻¹) = 1 := by
    rw [← map_natCast (algebraMap ℤ_[2] E) q, ← map_mul, hu.mul_val_inv, map_one]
  exact inv_eq_of_mul_eq_one_right h

private lemma series_card {q : ℕ} (hq : Odd q) (b : ℕ) (c : E) :
    Series integers (fun n ↦ c * ((q : E) ^ n) ^ b) := by
  have hu := inverse_card q hq
  have hn : (q : E) ≠ 0 := Nat.cast_ne_zero.mpr (by obtain ⟨b, rfl⟩ := hq; omega)
  simp_rw [← pow_mul, mul_comm _ b, pow_mul]
  exact Series.term c (pow_ne_zero b hn) (by rw [← inv_pow]; exact integers.pow_mem hu _)

private lemma series_correction {q : ℕ} (hq : Odd q) (d : ℕ) :
    Series integers (fun n ↦
      -(((q : E) ^ n - 1) * (q : E) ^ n * ((q : E) ^ n - 1)) +
        ((q : E) ^ n - 1 - d) * ((q : E) ^ n - 3)) := by
  convert (((series_card hq 3 (-1)).add (series_card hq 2 3)).add
    (series_card hq 1 (-5 - d))).add (series_card hq 0 (3 + 3 * d)) using 1
  funext n
  ring

end Congruences

section Averaging

variable (k : Type u) [Field k] [Finite k] [Fact (ringChar k ≠ 2)] (η : MulChar k E)

local notation "L" n:max => FiniteField.galoisExtension k n
local notation "M" η:max => mellinLegendreSheaf k 2 η
local notation "d" => orderOf η

private theorem altTrace_units {n : ℕ} (hn : n ≠ 0) [Fintype (L n)] [DecidableEq (L n)] :
    altTrace (M η) n = -∑ x : (L n)ˣ, η (Algebra.norm k (x : L n)) *
      ∑ t : L n, (quadraticChar _ (branch (x : L n) t) : E) := by
  classical
  let e := puncturedAffineLinePointsEquiv k (punctures k) (L n)
  let f (x : L n) := η (Algebra.norm k x) * ∑ t : L n, (quadraticChar _ (branch x t) : E)
  rw [altTrace_pos _ hn, ← finsum_comp_equiv e.symm, finsum_eq_sum_of_fintype]
  have he (x : {x : L n // ∀ s ∈ punctures k, x ≠ algebraMap k (L n) s}) :
      (M η).traceFunction n (e.symm x) = -f x.val := by
    rw [trace_mellin k η hn x.val x.property, neg_mul]
  simp_rw [he]
  rw [Finset.sum_neg_distrib, ← Finset.sum_subtype
    (Finset.univ.filter (fun x : L n ↦ ∀ s ∈ punctures k, x ≠ algebraMap k (L n) s))
    (by simp) f, Finset.sum_filter]
  refine congrArg Neg.neg (Eq.trans ?_ (sum_units (L n) f))
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x = 1
  · simp [hx, f, branch, punctures]
  simp [punctures, hx]

private theorem average_pos {n : ℕ} (hn : n ≠ 0) [Fintype (L n)] [DecidableEq (L n)] :
    (∑ i ∈ Finset.range d, altTrace (M (η ^ i)) n) = -(total (L n) d : E) := by
  simp_rw [altTrace_units k _ hn]
  rw [Finset.sum_neg_distrib, total, Int.cast_sum]
  simp_rw [Int.cast_sum]
  exact congrArg Neg.neg (sum_power k η
    (fun a : L n ↦ ∑ t : L n, (quadraticChar _ (branch a t) : E))).symm

private def correction (q r : ℕ) (n : ℕ) : E :=
  -(((q : E) ^ n - 1) * (q : E) ^ n * ((q : E) ^ n - 1)) +
    ((q : E) ^ n - 1 - r) * ((q : E) ^ n - 3)

omit [Finite k] in
private theorem counts_pos [Fintype k] (f : ℕ → E)
    (h : ∀ n : ℕ, n ≠ 0 → f n = ((surface k d ↘ Spec (.of k)).pointCount n : E))
    {n : ℕ} (hn : n ≠ 0) [Fintype (L n)] [DecidableEq (L n)] :
    f n + correction (Fintype.card k) d n =
      -(total (L n) d : E) +
        ((Fintype.card k : E) ^ n - 1 - d) * ((Fintype.card k : E) ^ n - 3) := by
  have hk : ringChar (L n) ≠ 2 := by rw [← Algebra.ringChar_eq k (L n)]; exact Fact.out
  have he := congrArg (Int.cast : ℤ → E) (surface_count k d (L n) hk)
  have hc : Fintype.card (L n) = Fintype.card k ^ n := by
    simpa only [Nat.card_eq_fintype_card] using FiniteField.nat_card_galoisExtension k n hn
  rw [hc] at he
  push_cast at he
  rw [h n hn, Scheme.Hom.pointCount, he, correction]
  ring

/-- The sum of the Euler characteristics over the characters generated by `η`.
After summing the characters, subtract the count with every nonzero quadratic value
replaced by one. The difference is both an integral recurrence and, over extensions
of degree divisible by `2^r`, a multiple of `2^r`. -/
theorem eulerChar_sum_powers :
    (∑ i ∈ Finset.range d, (compactlySupportedEulerChar (M (η ^ i)) + 2)) = 0 := by
  classical
  let := Fintype.ofFinite k
  have hq : Odd (Fintype.card k) := Nat.odd_iff.mpr
    (FiniteField.odd_card_of_char_ne_two (Fact.out : ringChar k ≠ 2))
  obtain ⟨f, hf, he⟩ := count_series k (surface k d)
  let q := Fintype.card k
  let A (n : ℕ) := ∑ i ∈ Finset.range d, altTrace (M (η ^ i)) n
  let G (n : ℕ) := f n + correction q d n
  have hG : Series integers G := hf.add (series_correction hq d)
  have hA : Series ⊤ A := Series.sum _ (fun i ↦ altTrace (M (η ^ i)))
    (fun i ↦ geometric_series _)
  have hP : Series ⊤ (fun n ↦ A n + ((q : E) ^ n - 1 - d) * ((q : E) ^ n - 3)) := by
    apply hA.add
    have h := ((series_card hq 2 1).add (series_card hq 1 (-4 - d))).add
      (series_card hq 0 (3 + 3 * d))
    convert h.forget using 1
    funext n
    dsimp [q]
    ring
  have h₀ := hG.forget.eq_zero hP (by
    intro n hn
    have : Finite (L n) := Module.finite_of_finite k
    let := Fintype.ofFinite (L n)
    unfold G A q
    rw [counts_pos k η f he hn, average_pos k η hn])
  refine zero_by_congruences hG ?_ ?_
  · rw [h₀, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp only [A, altTrace_zero, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
      Int.cast_ofNat, pow_zero]
    ring
  · intro m b hb
    let n := 2 ^ (m + 1) * b
    have hn : n ≠ 0 := by unfold n; positivity
    have : Finite (L n) := Module.finite_of_finite k
    let := Fintype.ofFinite (L n)
    have hc : Fintype.card (L n) = q ^ n := by
      simpa only [Nat.card_eq_fintype_card] using FiniteField.nat_card_galoisExtension k n hn
    obtain ⟨z, hz⟩ := bad_dvd k (K := L n) Fact.out d m b
      (by rw [hc, mul_comm b])
    refine ⟨(2 * z : ℤ), ?_⟩
    have ht := congrArg (Int.cast : ℤ → E) (total_eq (L n) d (degree_dvd k η))
    rw [hc, hz] at ht
    push_cast at ht
    change f n + correction (Fintype.card k) d n = _
    rw [counts_pos k η f he hn]
    change -(total (L n) d : E) + ((q : E) ^ n - 1 - d) * ((q : E) ^ n - 3) = _
    rw [← ht]
    push_cast
    ring

end Averaging

section Conjugates

-- Extend the automorphism on algebraic numbers via a transcendence basis.
private theorem extend_aut {A : Type} [Field A] [Algebra A E]
    (σ : A ≃+* A) : ∃ τ : E ≃+* E, ∀ a, τ (algebraMap A E a) = algebraMap A E (σ a) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis A E
  let v := fun i : s ↦ (i : E)
  let R := Algebra.adjoin A (Set.range v)
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis v hs
  let e := hs.1.aevalEquiv
  let φ := e.symm.toRingEquiv.trans ((MvPolynomial.mapEquiv s σ).trans e.toRingEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv E E φ, fun a ↦ ?_⟩
  have he : φ (algebraMap A R a) = algebraMap A R (σ a) := by
    change e (MvPolynomial.mapEquiv _ σ (e.symm (algebraMap A _ a))) = _
    rw [AlgEquiv.commutes, MvPolynomial.algebraMap_eq, MvPolynomial.mapEquiv_apply,
      MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    rfl
  rw [IsScalarTower.algebraMap_apply A R E a, IsAlgClosure.equivOfEquiv_algebraMap,
    he, ← IsScalarTower.algebraMap_apply]

private theorem conjugate_roots {m : ℕ} (hm : 0 < m) {ζ ξ : E}
    (hζ : IsPrimitiveRoot ζ m) (hξ : IsPrimitiveRoot ξ m) : ∃ σ : E ≃+* E, σ ζ = ξ := by
  let A := algebraicClosure ℚ E
  let z : A := ⟨ζ, mem_algebraicClosure_iff'.mpr ((hζ.isIntegral hm).tower_top)⟩
  let x : A := ⟨ξ, mem_algebraicClosure_iff'.mpr ((hξ.isIntegral hm).tower_top)⟩
  have hz : IsPrimitiveRoot z m :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap A E) hζ (algebraMap A E).injective
  have hx : IsPrimitiveRoot x m :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap A E) hξ (algebraMap A E).injective
  have : NeZero (m : ℚ) := ⟨Nat.cast_ne_zero.mpr hm.ne'⟩
  have hi := Polynomial.cyclotomic.irreducible_rat hm
  have hc : IsConjRoot ℚ x z :=
    (hx.minpoly_eq_cyclotomic_of_irreducible hi).symm.trans
      (hz.minpoly_eq_cyclotomic_of_irreducible hi)
  obtain ⟨σ, hσ⟩ := hc.exists_algEquiv
  obtain ⟨τ, hτ⟩ := extend_aut σ.toRingEquiv
  exact ⟨τ, (hτ z).trans (congrArg (algebraMap A E) hσ)⟩

variable (k : Type u) [Field k] [Finite k] (η ξ : MulChar k E)

private theorem conjugate_chars (h : orderOf ξ = orderOf η) :
    ∃ σ : E ≃+* E, ∀ x : k, σ (η x) = ξ x := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := kˣ)
  have hx := primitive_value k ξ g hg
  rw [h] at hx
  obtain ⟨σ, hσ⟩ := conjugate_roots η.orderOf_pos (primitive_value k η g hg) hx
  refine ⟨σ, fun x ↦ ?_⟩
  by_cases h0 : x = 0
  · simp [h0, MulChar.map_zero]
  obtain ⟨y, hy⟩ := FiniteField.unitsMap_norm_surjective k k (Units.mk0 x h0)
  obtain ⟨r, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (hg y)
  have he : Algebra.norm k ((g ^ r : kˣ) : k) = x := congrArg Units.val hy
  rw [← he, Units.val_pow_eq_pow_val, map_pow, map_pow, map_pow, map_pow, hσ]

variable [Fact (ringChar k ≠ 2)]

/-- Equal orders give equal Euler characteristics by cyclotomic conjugacy of all traces. -/
theorem eulerChar_eq_of_orderOf_eq (h : orderOf ξ = orderOf η) :
    compactlySupportedEulerChar (mellinLegendreSheaf k 2 η) =
      compactlySupportedEulerChar (mellinLegendreSheaf k 2 ξ) := by
  classical
  obtain ⟨σ, hσ⟩ := conjugate_chars k η ξ h
  have he := ((geometric_series (mellinLegendreSheaf k 2 η)).map σ).eq_zero
    (geometric_series (mellinLegendreSheaf k 2 ξ)) (by
      intro n hn
      let K := FiniteField.galoisExtension k n
      have : Finite K := Module.finite_of_finite k
      let := Fintype.ofFinite K
      rw [altTrace_units k η hn, altTrace_units k ξ hn]
      simp only [map_neg, map_sum, map_mul, hσ, map_intCast])
  rw [altTrace_zero, altTrace_zero, map_intCast] at he
  exact Int.cast_injective he

end Conjugates

section Reduction

variable {k : Type u} [Field k] [Finite k] (η : MulChar k E)

/-- Split the twisting character into its two-primary and odd-order parts. -/
theorem exists_twoPrimary_mul_odd :
    ∃ (a m : ℕ) (τ ψ : MulChar k E), Odd m ∧ orderOf η = 2 ^ a * m ∧
      η = τ * ψ ∧ orderOf τ = 2 ^ a ∧ orderOf ψ = m := by
  obtain ⟨a, m, hm, he⟩ := Nat.exists_eq_two_pow_mul_odd η.orderOf_pos.ne'
  have hc := (Nat.coprime_two_left.mpr hm).pow_left a
  have h : (m + 2 ^ a).Coprime (orderOf η) := by
    rw [he]
    exact (Nat.coprime_add_self_left.mpr hc.symm).mul_right (Nat.coprime_self_add_left.mpr hc)
  obtain ⟨r, hr⟩ := exists_pow_eq_self_of_coprime h
  rw [← pow_mul, mul_comm, pow_mul] at hr
  have ho : orderOf (η ^ r) = 2 ^ a * m := by
    refine Eq.trans (Nat.dvd_antisymm (orderOf_pow_dvd r) ?_) he
    have hd := orderOf_pow_dvd (x := η ^ r) (m + 2 ^ a)
    rwa [hr] at hd
  refine ⟨a, m, (η ^ r) ^ m, (η ^ r) ^ (2 ^ a), hm, he, by rw [← pow_add, hr], ?_, ?_⟩
  · rw [orderOf_pow_of_dvd (x := η ^ r) hm.pos.ne' (by rw [ho]; exact dvd_mul_left _ _),
      ho, Nat.mul_div_cancel _ hm.pos]
  · have hd : 2 ^ a ∣ orderOf (η ^ r) := by rw [ho]; exact dvd_mul_right _ _
    rw [orderOf_pow_of_dvd (by positivity) hd, ho, Nat.mul_div_cancel_left _ (by positivity)]

/-- Integral lift of a character value at a unit. -/
def integralValue (x : kˣ) : integralClosure ℤ_[2] E :=
  ⟨η x, IsIntegral.of_pow η.orderOf_pos (by
    rw [← MulChar.pow_apply_coe, pow_orderOf_eq_one, MulChar.one_apply_coe]
    exact isIntegral_one)⟩

variable {F : Type v} [Field F] [CharP F 2]

/-- Every reduction of a two-primary character to characteristic two is trivial on units. -/
theorem reduce_twoPrimary (ρ : integralClosure ℤ_[2] E →+* F)
    {a : ℕ} (h : orderOf η = 2 ^ a) (x : kˣ) : ρ (integralValue η x) = 1 := by
  have he : integralValue η x ^ 2 ^ a = 1 := by
    ext
    change η x ^ 2 ^ a = 1
    rw [← h, ← MulChar.pow_apply_coe, pow_orderOf_eq_one, MulChar.one_apply_coe]
  apply (iterateFrobenius F 2 a).injective
  rw [map_one, iterateFrobenius_def, ← map_pow, he, map_one]

/-- Only the odd-order part contributes to the reduced character. -/
theorem reduce_eq_odd_part (ρ : integralClosure ℤ_[2] E →+* F) :
    ∃ ψ : MulChar k E, Odd (orderOf ψ) ∧ ∀ x : kˣ, ρ (integralValue η x) =
      ρ (integralValue ψ x) := by
  obtain ⟨a, m, τ, ψ, hm, _, he, ht, hp⟩ := exists_twoPrimary_mul_odd η
  refine ⟨ψ, hp.symm ▸ hm, fun x ↦ ?_⟩
  have h : integralValue η x = integralValue τ x * integralValue ψ x := by
    apply Subtype.ext
    change η x = τ x * ψ x
    rw [he, MulChar.mul_apply]
  rw [h, map_mul, reduce_twoPrimary τ ρ ht, one_mul]

omit [Finite k] in
/-- The complementary quadratic twist also disappears on reduction. -/
theorem reduce_quadraticChar [Fintype k] [DecidableEq k] {x : k} (hx : x ≠ 1) :
    (quadraticChar k (1 - x) : F) = 1 := by
  apply (frobenius F 2).injective
  rw [map_one, frobenius_def, ← Int.cast_pow, quadraticChar_sq_one (sub_ne_zero.mpr hx.symm),
    Int.cast_one]

end Reduction

section Conclusion

variable (k₀ : Type u) [Field k₀] [Finite k₀] [Fact (ringChar k₀ ≠ 2)]

/-- The signed Legendre Mellin sheaf has compactly supported Euler characteristic
`-2` for every multiplicative character, including the trivial and quadratic ones. -/
theorem eulerChar_mellinLegendreSheaf_two (η : MulChar k₀ (PadicAlgCl 2)) :
    compactlySupportedEulerChar (mellinLegendreSheaf k₀ 2 η) = -2 := by
  classical
  let D (ξ : MulChar k₀ E) := compactlySupportedEulerChar (mellinLegendreSheaf k₀ 2 ξ) + 2
  suffices D η = 0 by unfold D at this; omega
  have hw : WellFounded (fun a b : MulChar k₀ E ↦ orderOf a < orderOf b) :=
    (measure orderOf).wf
  induction η using hw.induction with
  | h η ih =>
    let s := Finset.range (orderOf η)
    let t := s.filter fun i ↦ orderOf (η ^ i) = orderOf η
    have ht : t.Nonempty := by
      refine ⟨1 % orderOf η, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.mod_lt _ η.orderOf_pos), ?_⟩⟩
      rw [pow_mod_orderOf, pow_one]
    have he : (t.card : ℤ) * D η = 0 := by
      calc
        _ = ∑ _i ∈ t, D η := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ i ∈ t, D (η ^ i) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          unfold D
          rw [eulerChar_eq_of_orderOf_eq k₀ η _ (Finset.mem_filter.mp hi).2]
        _ = ∑ i ∈ s, D (η ^ i) := by
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro i hi hni
          have hne : orderOf (η ^ i) ≠ orderOf η :=
            fun e ↦ hni (Finset.mem_filter.mpr ⟨hi, e⟩)
          exact ih (η ^ i) (lt_of_le_of_ne
            (Nat.le_of_dvd η.orderOf_pos (orderOf_pow_dvd i)) hne)
        _ = 0 := eulerChar_sum_powers k₀ η
    exact (mul_eq_zero.mp he).resolve_left (Int.natCast_ne_zero.mpr ht.card_pos.ne')

/-- The remaining geometric input to the prime-field Mellin estimate is irreducibility. -/
theorem mellinUniformBound_of_legendre_irred
    (hi : ∀ (p : ℕ) [Fact p.Prime] (_ : p % 4 = 1) [Fact (ringChar (ZMod p) ≠ 2)],
      (legendreSheaf (ZMod p) 2).IsGeometricallyIrreducible) :
    Quartet.MellinUniformBound :=
  mellinUniformBound_of_legendre_irred_and_eulerChar hi
    (fun p _ _ _ η ↦ eulerChar_mellinLegendreSheaf_two (ZMod p) η)

end Conclusion

end Paley.Arithmetic.MellinModTwoEuler
