/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.NecklaceKatzInertia
import all Paley.Arithmetic.NecklaceKatzInertia
import all Paley.Arithmetic.NecklaceLocalFourier
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.FourierGeometricIrred
import all Paley.Arithmetic.NecklaceMiddleConvStep
import WeilConjectures.WeilSheaf.FiniteLeray
import WeilConjectures.WeilSheaf.LissePoincarePairing
import WeilConjectures.DeligneLaumon.AffineLine.LocalDuality
import WeilConjectures.DeligneLaumon.Reduction.FibreCohomology

/-!
# Frobenius weights and the twisted Fourier origin

At the second transform the quadratic invariant dimension is zero for an odd
mask and the first mask size for an even mask. The masks may overlap.
This gives `nonempty_necklaceKatzChain_four`.

The key calculation separates the pure weight-one part of an affine sum from
the stalk at infinity by completing the line. At the first output a reverse
quadratic Gauss sum at a branch point computes the infinity rank after one
shift. Pairing that shift with an odd mask preserves the inertia invariants
at infinity. For an even mask we also need a regular point of the next output.
We pass to a finite extension, compare the first convolution there by its trace
formula and recover the generic rank from the leading Frobenius eigenvalues.

At arbitrary positive stages `twisted_switch_balance` measures the error in
the one-sided bound by the lower weights of the normalized output at a rational
puncture. The reverse comparison gives `relative_finite_switch`, including
repeated roots. These are dimension comparisons. The remaining tests for
longer chains are stated in `LaterSwitches`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

open AlgebraicGeometry CategoryTheory Limits WeilSheaf
open scoped ProEtale

universe u

namespace Paley.Arithmetic.NecklaceTwistedOrigin

open TameCurveBound QuadraticGauss QuadraticKummer NecklaceMC FourierGeom
open MellinModTwoEuler NecklaceSealing NecklaceLocalFourier NecklaceKatzInertia

local notation "E" => PadicAlgCl 2

section Leray

open Pretriangulated

variable {K : Type u} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
  {U C : Scheme.{u}} [U.Over (Spec (.of K))] [C.Over (Spec (.of K))]
  [IsSeparated (U ↘ Spec (.of K))] [QuasiCompact (U ↘ Spec (.of K))]
  [LocallyOfFiniteType (U ↘ Spec (.of K))] [IsProper (C ↘ Spec (.of K))]
  (j : U ⟶ C) [IsOpenImmersion j] [j.IsOver (Spec (.of K))] [QuasiCompact j]
  {F : WeilSheaf K 2 U}

private lemma balanced {A : Type*} [Category* A] [Abelian A] : Balanced A := inferInstance

open WeilComplex in
private lemma leray (F : WeilSheaf K 2 U) {α : E}
    (hα : (((directImage j).obj F).cohomology 1).frobeniusEnd.HasEigenvalue α) :
    (F.cohomology 1).frobeniusEnd.HasEigenvalue α := by
  let R := (derivedLowerStar j).obj (toComplex.obj F)
  obtain ⟨A, Z, f, g, h, ht, ha, hz, ha', -⟩ := exists_distTriang_truncLT R 1
  let T := Triangle.mk f g h
  have h₀ (n : ℤ) (hn : n < 1) : IsZero ((homologySheaf n).obj Z) :=
    (isZero_homologySheaf_obj_iff _ _).mpr (DerivedCategory.isZero_of_isGE (hX := hz) _ 1 n hn)
  have : Mono ((homologySheaf 0).map f) :=
    (homologySheaf_exact₁ T (-1) 0 ht (by decide)).mono_g ((h₀ _ (by decide)).eq_of_src _ _)
  have : Epi ((homologySheaf 0).map f) :=
    (homologySheaf_exact₂ T 0 ht).epi_f ((h₀ _ (by decide)).eq_of_tgt _ _)
  have := balanced (A := WeilSheaf K 2 C)
  have := isIso_of_mono_of_epi ((homologySheaf 0).map f)
  have : A.obj.IsGE 0 := ha' 0
    ((ProEtaleWeilSheaf.lowerStar K 2 j).isGE_rightDerivedFunctor_obj_singleFunctor F.obj)
  have : A.obj.IsLE 0 := by simpa using ha
  obtain ⟨G, ⟨e⟩, ⟨d⟩⟩ := exists_iso_singleComplex A 0
  let u : A ≅ toComplex.obj ((directImage j).obj F) :=
    e ≪≫ toComplex.mapIso ((ObjectProperty.isoMk _ d.symm : G ≅ (homologySheaf 0).obj A) ≪≫
      asIso ((homologySheaf 0).map f) ≪≫ homologySheafZeroDerivedLowerStarIso j F)
  let p := C ↘ Spec (.of K)
  let L := derivedLowerStar (k₀ := K) (l := 2) p
  let v : (derivedLowerStar (U ↘ Spec (.of K))).obj (toComplex.obj F) ≅ L.obj R :=
    ObjectProperty.isoMk _
      ((Functor.rightDerivedFunctorNatIso
        (ProEtaleWeilSheaf.lowerStarCongr K 2 (comp_over j _).symm)).app _ ≪≫
        (ProEtaleWeilSheaf.rightDerivedLowerStarCompIso K 2 j p).app _)
  have hs : Subsingleton ((L.obj Z).cohomologyFrobeniusModule 0).carrier :=
    subsingleton_cohomologyFrobeniusModule_of_isGE _
      ((ProEtaleWeilSheaf.lowerStar K 2 p).isGE_rightDerivedFunctor_obj Z.obj 1) zero_lt_one
  have hinj : Function.Injective (cohomologyMap (L.map f) 1) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := (exact_cohomologyδ_right (L.mapTriangle.obj T) 0 1 rfl
      (L.map_distinguished _ ht) x).mp hx
    rw [hs.elim y 0, map_zero]
  exact (cohomologyEquivOfIso v 1).symm.hasEigenvalue
    (FrobeniusModule.hasEigenvalue_of_injective _ (cohomologyMap_frobenius (L.map f) 1) hinj
      ((cohomologyEquivOfIso (L.mapIso u) 1).symm.hasEigenvalue hα))

variable [SmoothOfRelativeDimension 1 (U ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))] [IsDominant j]

private lemma ordinary_lower (hF : F.IsLisse) {ι : E →+* ℂ}
    (hw : F.IsPunctuallyPureOfWeight ι 0) {α : E}
    (hα : (F.cohomology 1).frobeniusEnd.HasEigenvalue α) :
    (Nat.card K : ℝ) ^ ((1 : ℝ) / 2) ≤ ‖ι α‖ := by
  obtain ⟨v⟩ := nonempty_iso_dual_dual F hF
  have e := WeilComplex.cohomologyEquivOfIso
    ((WeilComplex.derivedLowerStar (U ↘ Spec (.of K))).mapIso (toComplex.mapIso v)) 1
  obtain ⟨P, hP, he⟩ := exists_isPerfPair_compactlySupportedCohomology_dual_mul 1
    (F.dual hF) hF.dual 1 1 (by decide)
  have ha := e.hasEigenvalue hα
  change (((F.dual hF).dual hF.dual).cohomology 1).frobeniusEnd.HasEigenvalue α at ha
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, ← Polynomial.mem_roots
    (Polynomial.Monic.ne_zero (LinearMap.charpoly_monic _)),
    LinearMap.charpoly_roots_of_similitude (p := P)
      (F := ((F.dual hF).compactlySupportedCohomology 1).frobeniusEnd)
      (G := (((F.dual hF).dual hF.dual).cohomology 1).frobeniusEnd)
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) he] at ha
  obtain ⟨β, hb, rfl⟩ := Multiset.mem_map.mp ha
  rw [Polynomial.mem_roots (Polynomial.Monic.ne_zero (LinearMap.charpoly_monic _)),
    ← Module.End.hasEigenvalue_iff_isRoot_charpoly] at hb
  have hd : (F.dual hF).IsPunctuallyPureOfWeight ι 0 := fun x ↦ by
    simpa only [neg_zero] using (hw x).dual.of_equiv (nonempty_equiv_stalk_dual hF x).some
  have h := (isMixedOfWeightsAtMost_toComplex_of_isPunctuallyPureOfWeight hd
    ).hasWeightsAtMostOver_compactlySupportedCohomology 1 β hb
  rw [Int.cast_one, zero_add, ← Real.sqrt_eq_rpow] at h
  rw [← Real.sqrt_eq_rpow, pow_one, map_div₀, map_natCast, norm_div, Complex.norm_natCast,
    le_div_iff₀ (norm_pos_iff.mpr ((map_ne_zero ι).mpr
      (FrobeniusModule.ne_zero_of_hasEigenvalue hb)))]
  exact (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt (by positivity))

/-- On a smooth proper curve the first cohomology of the ordinary direct image of a
pure lisse sheaf of weight zero is pure of weight one. -/
theorem pure_middle_h1 (hF : F.IsLisse) {ι : E →+* ℂ}
    (hw : F.IsPunctuallyPureOfWeight ι 0) :
    (((directImage j).obj F).compactlySupportedCohomology 1).IsPureOfWeight ι (Nat.card K) 1 := by
  obtain ⟨Z, _, i, _, _, _, _, hi⟩ :=
    exists_isReduced_isClosedImmersion_range_eq_compl_of_curve (k₀ := K) j
  obtain ⟨⟨_, g, _, hg, _, he⟩, -⟩ :=
    exists_exact_compactlySupportedCohomology_boundary j i hi F hF
  have hu := (isMixedOfWeightsAtMost_toComplex_of_isPunctuallyPureOfWeight hw
    ).hasWeightsAtMostOver_compactlySupportedCohomology 1
  rw [Int.cast_one, zero_add] at hu
  intro α ha
  refine le_antisymm (FrobeniusModule.HasWeightsAtMost.of_surjective g he hg hu α ha) ?_
  obtain ⟨e⟩ := WeilSheaf.nonempty_equiv_compactlySupportedCohomology_cohomology K 2 C
    ((directImage j).obj F) 1
  exact ordinary_lower hF hw (leray j F (e.hasEigenvalue ha))

end Leray

section Completion

open ProEtale Pretriangulated

variable {K : Type u} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
  {U C : Scheme.{u}} [U.Over (Spec (.of K))] [C.Over (Spec (.of K))]
  [IsSeparated (U ↘ Spec (.of K))] [QuasiCompact (U ↘ Spec (.of K))]
  [LocallyOfFiniteType (U ↘ Spec (.of K))] [IsProper (C ↘ Spec (.of K))]
  (j : U ⟶ C) [IsOpenImmersion j] [j.IsOver (Spec (.of K))] [QuasiCompact j]
  {F : WeilSheaf K 2 U}

omit [IsSeparated (U ↘ Spec (.of K))] in
private lemma sections_zero [IrreducibleSpace (U ↘ Spec (.of K)).geometricFiber]
    (hF : F.IsGeometricallyIrreducible)
    (hc : Subsingleton (F.geometricCoinvariants hF.1).carrier) :
    Subsingleton F.globalSections.carrier := by
  let A := AdicSheaf.unit 2 (U ↘ Spec (.of K)).geometricFiber
  let G := F.dual hF.1
  change Subsingleton (Module.Dual E G.globalSections.carrier) at hc
  have hz : Module.finrank E (Module.Dual E G.globalSections.carrier) = 0 :=
    Module.finrank_zero_of_subsingleton
  rw [Subspace.dual_finrank_eq] at hz
  have := Module.finrank_zero_iff.mp hz
  have : Subsingleton (A ⟶ G.obj.carrier) :=
    (bijective_globalSectionOfModHom G.obj.carrier).injective.subsingleton
      (β := G.globalSections.carrier)
  let e : (A ⟶ G.obj.carrier) ≃ (F.obj.carrier ⟶ A) :=
    Mod.transposeEquiv.trans (Iso.homCongr (Iso.refl _) (Mod.ihomRegularIso.app A))
  have hd := e.surjective.subsingleton
  have : Subsingleton (A ⟶ F.obj.carrier) := by
    refine subsingleton_of_forall_eq 0 fun f ↦ ?_
    by_contra hf
    have := isIrreducibleAdicLocalSystem_unit.isIso_of_ne_zero
      (show IsIrreducibleAdicLocalSystem F.obj.carrier from hF) f hf
    exact hF.2.1 (IsZero.of_mono_eq_zero (inv f) (hd.elim _ _))
  exact (bijective_globalSectionOfModHom F.obj.carrier).surjective.subsingleton

variable [SmoothOfRelativeDimension 1 (U ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))] [IsDominant j]
  [IrreducibleSpace (U ↘ Spec (.of K)).geometricFiber]

private lemma zero_middle
    (T : Triangle (WeilComplex K 2 (Spec (.of K)))) (ht : T ∈ distTriang _)
    (r : ℤ) (h₁ : Subsingleton (T.obj₁.cohomologyFrobeniusModule r).carrier)
    (h₃ : Subsingleton (T.obj₃.cohomologyFrobeniusModule r).carrier) :
    Subsingleton (T.obj₂.cohomologyFrobeniusModule r).carrier := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨y, hy⟩ := (WeilComplex.exact_cohomologyMap T r ht x).mp (h₃.elim _ _)
  exact hy.symm.trans ((congrArg _ (h₁.elim y 0)).trans (map_zero _))

omit [IsSeparated (U ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (U ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))] [IsDominant j] in
private lemma degree_zero (hF : F.IsGeometricallyIrreducible)
    (hc : Subsingleton (F.geometricCoinvariants hF.1).carrier) :
    Subsingleton (((directImage j).obj F).compactlySupportedCohomology 0).carrier := by
  have := sections_zero hF hc
  let G := (directImage j).obj F
  obtain ⟨e⟩ := WeilSheaf.nonempty_equiv_compactlySupportedCohomology_cohomology K 2 C G 0
  let t : G.globalSections.Equiv F.globalSections := globalSectionsLowerStarEquiv j F
  exact ((e.trans (cohomologyZeroEquiv G)).trans t).toLinearEquiv.injective.subsingleton

omit [IrreducibleSpace (U ↘ Spec (.of K)).geometricFiber] [QuasiCompact j]
  [SmoothOfRelativeDimension 1 (U ↘ Spec (.of K))] in
private lemma open_closed (A : WeilSheaf K 2 C) (r : ℤ) (h : r ≠ 0)
    (hu : Subsingleton (((upperStar j).obj A).compactlySupportedCohomology r).carrier) :
    Subsingleton (A.compactlySupportedCohomology r).carrier := by
  obtain ⟨Z, _, i, _, _, _, _, hi⟩ :=
    exists_isReduced_isClosedImmersion_range_eq_compl_of_curve (k₀ := K) j
  obtain ⟨a, b, c, ht⟩ := WeilComplex.exists_distTriang_derivedLowerShriek_structure_openClosed
    j i hi (toComplex.obj A)
  let T := Triangle.mk a b c
  let eu := WeilComplex.cohomologyEquivOfIso
    ((WeilComplex.derivedLowerShriek K 2 (U ↘ Spec (.of K))).mapIso
      ((toComplexCompUpperStarIso j).app A)) r
  let ez := WeilComplex.cohomologyEquivOfIso
    ((WeilComplex.derivedLowerShriek K 2 (Z ↘ Spec (.of K))).mapIso
      ((toComplexCompUpperStarIso i).app A)) r
  have hz := subsingleton_compactlySupportedCohomology_of_isFinite ((upperStar i).obj A) h
  refine zero_middle T ht r ?_ ?_
  · exact ⟨fun x y ↦ eu.toLinearEquiv.injective (hu.elim _ _)⟩
  exact ⟨fun x y ↦ ez.toLinearEquiv.injective (hz.elim _ _)⟩

private lemma concentrated (hF : F.IsGeometricallyIrreducible)
    (hc : Subsingleton (F.geometricCoinvariants hF.1).carrier) (r : ℤ) (hr : r ≠ 1) :
    Subsingleton (((directImage j).obj F).compactlySupportedCohomology r).carrier := by
  let A := (directImage j).obj F
  by_cases h : r = 0
  · subst r
    exact degree_zero j hF hc
  rcases lt_or_ge r 0 with hn | hn
  · exact A.subsingleton_compactlySupportedCohomology_of_neg hn
  have hu : Subsingleton (F.compactlySupportedCohomology r).carrier := by
    by_cases ht : r = 2
    · subst r
      exact subsingleton_compactlySupportedCohomology_two_of_subsingleton_coinvariants hF.1 hc
    exact subsingleton_compactlySupportedCohomology_of_isLisse hF.1 (by omega)
  apply open_closed j A r h
  have hA : A = (lowerStar j).obj F := rfl
  rw [hA]
  obtain ⟨e⟩ := nonempty_equiv_compactlySupportedCohomology_of_iso (upperStarDirectImageIso j F) r
  exact ⟨fun x y ↦ e.toLinearEquiv.injective (hu.elim _ _)⟩

end Completion

open FiniteField
attribute [local instance] extensionFintype extensionDecidableEq

section Line

variable {K : Type u} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]

local notation "A" => Spec (CommRingCat.of K)
local notation "C" => ProjectiveLine A
abbrev chart (K : Type u) [Field K] :
    affineLine K ⟶ ProjectiveLine (Spec (.of K)) :=
  ProjectiveLine.affineChart _

local notation "i" => chart K
local notation "L" n:max => galoisExtension K n

def infinity (K : Type u) [Field K] [Finite K] :
    (ProjectiveLine (Spec (.of K))).finitePoints :=
  ⟨_, Scheme.Hom.mem_finitePoints_of_comp_eq_id _ _ ProjectiveLine.infinity_over
    (IsLocalRing.closedPoint K)⟩

omit [Fact (ringChar K ≠ 2)] in
private lemma degree_infinity :
    (C ↘ A).degreeOver (infinity K).val = 1 :=
  Scheme.Hom.degreeOver_eq_one_of_comp_eq_id _ _ ProjectiveLine.infinity_over _

private instance chart_dom : IsDominant i := by
  have : IrreducibleSpace C := GeometricallyIrreducible.irreducibleSpace_of_subsingleton
    (f := C ↘ A)
  exact ⟨(ProjectiveLine.affineChart A).isOpenEmbedding.isOpen_range.dense
    (Set.range_nonempty _)⟩

abbrev completion (D : LisseOnDenseOpen K 2) :=
  (directImage (D.j ≫ i)).obj D.sheaf

abbrev atInfinity (D : LisseOnDenseOpen K 2) :=
  (completion D).stalk (infinity K)

abbrev tr (M : FrobeniusModule.{u} E) (n : ℕ) :=
  LinearMap.trace E _ (M.frobeniusEnd ^ n)

private lemma sum_point {X : Scheme.{u}} [X.Over A] (b : A ⟶ X) [b.IsOver A]
    (F : WeilSheaf K 2 X) (x : X.finitePoints) (hx : b.base (IsLocalRing.closedPoint K) = x.val)
    (hd : (X ↘ A).degreeOver x.val = 1) (n : ℕ) :
    (∑ᶠ t : (A ↘ A).fieldPoints (L n), F.traceFunction n (b.mapFieldPoints (L n) t)) =
      tr (F.stalk x) n := by
  let p : (A ↘ A).fieldPoints (L n) :=
    ⟨Spec.map (CommRingCat.ofHom (algebraMap K (L n))), Category.comp_id _⟩
  rw [finsum_eq_single _ p, traceFunction_eq_trace_frobeniusEnd_stalk_pow
    F n (b.mapFieldPoints (L n) p) x ((congrArg b.base (Subsingleton.elim _ _)).trans hx),
    hd, Nat.div_one]
  intro t ht
  exact (ht (Subtype.ext ((Category.comp_id _).symm.trans t.property))).elim

private lemma split_line (F : WeilSheaf K 2 C) {n : ℕ} (hn : n ≠ 0) :
    altTrace F n = altTrace ((upperStar i).obj F) n + tr (F.stalk (infinity K)) n := by
  let b := ProjectiveLine.infinity A
  have : b.IsOver A := ⟨ProjectiveLine.infinity_over⟩
  have : IsClosedImmersion b := isClosedImmersion_of_comp_eq_id (C ↘ A) b
    ProjectiveLine.infinity_over
  have := (C ↘ A).finite_fieldPoints (L n)
  rw [altTrace_pos _ hn, Scheme.Hom.finsum_fieldPoints_eq_add_of_openClosed
    (k₀ := K) (K := L n) i b (ProjectiveLine.range_infinity _) (F.traceFunction n),
    altTrace_pos _ hn]
  exact congrArg₂ (· + ·) (finsum_congr fun x ↦ (traceFunction_upperStar i F n x).symm)
    (sum_point b F (infinity K) rfl degree_infinity n)

private lemma alt_iso {X : Scheme.{u}} [X.Over A] [IsSeparated (X ↘ A)]
    [LocallyOfFiniteType (X ↘ A)] [QuasiCompact (X ↘ A)] {F G : WeilSheaf K 2 X}
    (e : Nonempty (F ≅ G)) {n : ℕ} (hn : n ≠ 0) :
    altTrace F n = altTrace G n := by
  rw [altTrace_pos F hn, altTrace_pos G hn]
  exact finsum_congr fun x ↦ traceFunction_eq_of_iso e.some n x

private lemma functor_restrict {S T X : Type*} [Category* S] [Category* T] [Category* X]
    {a : S ⥤ T} {b : T ⥤ X} {c : S ⥤ X} (d : X ⥤ T) (e : a ⋙ b ≅ c)
    (f : ∀ G, d.obj (b.obj G) ≅ G) (F : S) :
    Nonempty (d.obj (c.obj F) ≅ a.obj F) :=
  ⟨d.mapIso (e.app F).symm ≪≫ f (a.obj F)⟩

private lemma restrict {U V X : Scheme.{u}} [U.Over A] [V.Over A] [X.Over A]
    [LocallyOfFiniteType (V ↘ A)] [LocallyOfFiniteType (X ↘ A)]
    (j : U ⟶ V) (a : V ⟶ X) [IsOpenImmersion j] [j.IsOver A] [QuasiCompact j]
    [IsOpenImmersion a] [a.IsOver A] [QuasiCompact a]
    [QuasiSeparated j] [QuasiSeparated a] [LocallyOfFiniteType j] [LocallyOfFiniteType a]
    (F : WeilSheaf K 2 U) :
    Nonempty ((upperStar a).obj ((lowerStar (j ≫ a)).obj F) ≅ (lowerStar j).obj F) := by
  exact functor_restrict (upperStar a) (lowerStarCompIso j a) (upperStarDirectImageIso a) F

private lemma alt_lower {U V X : Scheme.{u}} [U.Over A] [V.Over A] [X.Over A]
    [LocallyOfFiniteType (V ↘ A)] [LocallyOfFiniteType (X ↘ A)]
    [IsSeparated (V ↘ A)] [QuasiCompact (V ↘ A)]
    (j : U ⟶ V) (a : V ⟶ X) [IsOpenImmersion j] [j.IsOver A] [QuasiCompact j]
    [IsOpenImmersion a] [a.IsOver A] [QuasiCompact a]
    [QuasiSeparated j] [QuasiSeparated a] [LocallyOfFiniteType j] [LocallyOfFiniteType a]
    (F : WeilSheaf K 2 U) {n : ℕ} (hn : n ≠ 0) :
    altTrace ((upperStar a).obj ((lowerStar (j ≫ a)).obj F)) n =
      altTrace ((lowerStar j).obj F) n :=
  alt_iso (restrict j a F) hn

private lemma alt_direct (D : LisseOnDenseOpen K 2) (n : ℕ) :
    altTrace D.directImage n = altTrace ((lowerStar D.j).obj D.sheaf) n := by
  exact congrArg (fun X ↦ altTrace X n) (show D.directImage =
    (lowerStar D.j).obj D.sheaf from rfl)

private lemma sum_line (D : LisseOnDenseOpen K 2) {n : ℕ} (hn : n ≠ 0) :
    altTrace (completion D) n =
      (∑ x, D.directImage.affineLineTraceFunction n x) + tr (atInfinity D) n := by
  rw [split_line _ hn]
  apply congrArg (· + tr (atInfinity D) n)
  rw [← affine_sum D.directImage hn]
  rw [alt_direct]
  have hX : completion D = (lowerStar (D.j ≫ i)).obj D.sheaf := rfl
  rw [hX]
  exact alt_lower D.j i D.sheaf hn

theorem weight_infinity {D : LisseOnDenseOpen K 2} {ι : E →+* ℂ}
    (hw : D.sheaf.IsPunctuallyPureOfWeight ι 0) :
    (atInfinity D).HasWeightsAtMost ι (Nat.card K) 0 := by
  have : GeometricallyConnected (C ↘ A) := GeometricallyConnected.of_geometricallyIrreducible _
  have h := IsLisse.hasWeightsAtMost_directImage (D.j ≫ i) (D.j ≫ i).denseRange
    D.lisse hw.hasWeightsAtMost (infinity K)
  rwa [Scheme.Hom.residueCard, degree_infinity, pow_one] at h

theorem complete_sum {D : LisseOnDenseOpen K 2} {ι : E →+* ℂ}
    (hD : D.sheaf.IsGeometricallyIrreducible) (hw : D.sheaf.IsPunctuallyPureOfWeight ι 0)
    (hc : Subsingleton (D.sheaf.geometricCoinvariants hD.1).carrier) :
    ∃ H : FrobeniusModule.{u + 1} E, H.IsPureOfWeight ι (Nat.card K) 1 ∧
      ∀ n : ℕ, n ≠ 0 → (∑ x, D.directImage.affineLineTraceFunction n x) +
        tr (atInfinity D) n = -tr H n := by
  have := D.irreducibleSpace_geometricFiber
  refine ⟨_, pure_middle_h1 (D.j ≫ i) hD.1 hw, fun n hn ↦ ?_⟩
  rw [← sum_line D hn, altTrace, finsum_eq_single _ 1]
  · simp [tr, completion]
  intro r hr
  have := concentrated (D.j ≫ i) hD hc r hr
  rw [LinearMap.trace_eq_zero_of_subsingleton, smul_zero]

end Line

section Spectrum

universe v w

private lemma power_sums {s t : Multiset E}
    (h : ∀ n : ℕ, (s.map (· ^ n)).sum = (t.map (· ^ n)).sum) : s = t := by
  classical
  have hp (p : Polynomial E) :
      (s.map (fun x ↦ p.eval x)).sum = (t.map (fun x ↦ p.eval x)).sum := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [Polynomial.eval_add, Multiset.sum_map_add, hp, hq]
    | monomial n a => simp only [Polynomial.eval_monomial, Multiset.sum_map_mul_left, h]
  apply Multiset.ext.mpr
  intro a
  let S := (s + t).toFinset.erase a
  let p := ∏ b ∈ S, (Polynomial.X - Polynomial.C b)
  have hz (x : E) (hx : x ≠ a) (hm : x ∈ s + t) : p.eval x = 0 := by
    unfold p
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hx, Multiset.mem_toFinset.mpr hm⟩)
      (by simp)
  have ha : p.eval a ≠ 0 := by
    unfold p
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun b hb ↦ by
      simpa using sub_ne_zero.mpr (Finset.mem_erase.mp hb).1.symm
  have he := hp p
  rw [Multiset.sum_map_eq_nsmul_single a
        (fun x hx hm ↦ hz x hx (Multiset.mem_add.mpr (.inl hm))),
      Multiset.sum_map_eq_nsmul_single (m := t) a
        (fun x hx hm ↦ hz x hx (Multiset.mem_add.mpr (.inr hm))),
      nsmul_eq_mul, nsmul_eq_mul] at he
  exact Nat.cast_injective (R := E) (mul_right_cancel₀ ha he)

private lemma trace_spectrum {X : FrobeniusModule.{u} E} {Y : FrobeniusModule.{v} E}
    {Z : FrobeniusModule.{w} E} (h : ∀ n : ℕ, n ≠ 0 → tr X n = tr Y n + tr Z n) :
    X.frobeniusEnd.charpoly.roots =
      Y.frobeniusEnd.charpoly.roots + Z.frobeniusEnd.charpoly.roots := by
  have he (n : ℕ) : tr X n = tr Y n + tr Z n := by
    by_cases hn : n = 0
    · subst n
      exact (Series.trace X (R := ⊤) (fun _ _ ↦ trivial)).eq_zero
        ((Series.trace Y (fun _ _ ↦ trivial)).add (Series.trace Z (fun _ _ ↦ trivial))) h
    exact h n hn
  apply power_sums
  intro n
  simpa only [tr, LinearMap.trace_pow_eq_sum_pow_roots_charpoly, Multiset.map_add,
    Multiset.sum_add] using he n

end Spectrum

section Fourier

variable {K : Type u} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
  {D P W : LisseOnDenseOpen K 2} {ψ : AddChar K E} {ι : E →+* ℂ}

/-- The ordinary stalk at the Fourier origin. -/
abbrev origin (P : LisseOnDenseOpen K 2) := P.directImage.stalk (affineLine.origin K)

private lemma coinvariants (hp : D.IsFourierPartner ψ P) :
    Subsingleton (D.sheaf.geometricCoinvariants D.lisse).carrier := by
  have : SmoothOfRelativeDimension 1 (affineLine K ↘ Spec (.of K)) := by
    simpa using AffineSpace.smoothOfRelativeDimension_over PUnit.{u + 1} (Spec (.of K))
  have : GeometricallyConnected (affineLine K ↘ Spec (.of K)) :=
    GeometricallyConnected.of_geometricallyIrreducible _
  obtain ⟨e⟩ :=
    nonempty_equiv_compactlySupportedCohomology_directImage_two D.j D.sheaf D.lisse
  have hz := (D.nonempty_equiv_stalk_origin_of_isFourierPartner ψ P hp).2
  exact ⟨fun x y ↦ e.toLinearEquiv.symm.injective (hz.elim _ _)⟩

private lemma spectrum {M : FrobeniusModule.{u + 1} E} (hp : D.IsFourierPartner ψ P)
    (hg : D.sheaf.IsGeometricallyIrreducible) (hw : D.sheaf.IsPunctuallyPureOfWeight ι 0)
    (he : ∀ n : ℕ, n ≠ 0 → tr M n = P.directImage.affineLineTraceFunction n 0) :
    ∃ H : FrobeniusModule.{u + 1} E, H.IsPureOfWeight ι (Nat.card K) 1 ∧
      M.frobeniusEnd.charpoly.roots =
        H.frobeniusEnd.charpoly.roots + (atInfinity D).frobeniusEnd.charpoly.roots := by
  obtain ⟨H, hH, h⟩ := complete_sum hg hw (coinvariants hp)
  refine ⟨H, hH, trace_spectrum fun n hn ↦ ?_⟩
  rw [he n hn, KatzMC.affineLineTraceFunction_fourierPartner hp hn]
  simp only [FiniteField.fourierTransform, mul_zero, map_zero, AddChar.map_zero_eq_one, mul_one]
  linear_combination -(h n hn)

/-- The origin spectrum consists of a pure weight-one summand and the entire infinity
spectrum of the input, including the multiplicity of every eigenvalue. -/
theorem origin_spectrum (hp : D.IsFourierPartner ψ P)
    (hg : D.sheaf.IsGeometricallyIrreducible) (hw : D.sheaf.IsPunctuallyPureOfWeight ι 0) :
    ∃ H : FrobeniusModule.{u + 1} E, H.IsPureOfWeight ι (Nat.card K) 1 ∧
      (origin P).frobeniusEnd.charpoly.roots =
        H.frobeniusEnd.charpoly.roots + (atInfinity D).frobeniusEnd.charpoly.roots :=
  spectrum (M := origin P) hp hg hw (fun n _ ↦ (origin_trace _ n).symm)

private lemma cancel_twists (Q : LisseOnDenseOpen K 2) (b : Eˣ) (n : ℕ) :
    tr (origin Q) n =
      ((Q.constantTwist (b ^ (-1 : ℤ))).constantTwist b).directImage.affineLineTraceFunction
        n 0 := by
  have aux (G : LisseOnDenseOpen K 2) (c : Eˣ) :
      (G.constantTwist c).directImage.affineLineTraceFunction n 0 =
        (c : E) ^ n * G.directImage.affineLineTraceFunction n 0 := by
    let e : (G.constantTwist c).directImage ≅ G.directImage.constantTwist c :=
      directImageConstantTwistIso G.j G.sheaf c
    rw [affineLineTraceFunction, traceFunction_eq_of_iso e, traceFunction_constantTwist]
    rfl
  rw [aux, aux, ← mul_assoc, ← mul_pow, ← Units.val_mul, zpow_neg_one, mul_inv_cancel,
    Units.val_one, one_pow, one_mul, origin_trace]

private lemma normalized_pure (hψ : ψ ≠ 1) (hg : D.sheaf.IsGeometricallyIrreducible)
    (hw : D.sheaf.IsPunctuallyPureOfWeight ι 0) (hp : D.IsFourierPartner ψ P)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ W) :
    (KatzMC.normalize W).sheaf.IsPunctuallyPureOfWeight ι 0 := by
  have hP := pure_fourierPartner hψ (isIrreducibleLisse_of_geometricallyIrreducible hg) hw hp
  have hW := pure_fourierPartner (inv_ne_one.mpr hψ)
    (isIrreducibleLisse_of_geometricallyIrreducible (isGeometricallyIrreducible_kummerTwist_sheaf
      (isGeometricallyIrreducible_fourierPartner hψ hg hp)))
    (KatzMC.isPunctuallyPureOfWeight_kummerTwist_sheaf P hP) hi
  apply KatzMC.isPunctuallyPureOfWeight_normalize
  simpa only [add_assoc, one_add_one_eq_two] using hW

/-- The twisted origin has the same spectral description in terms of the normalized
inverse output. No rank of the output is assumed. -/
theorem twisted_origin_spectrum (hψ : ψ ≠ 1) (hg : D.sheaf.IsGeometricallyIrreducible)
    (hw : D.sheaf.IsPunctuallyPureOfWeight ι 0) (hp : D.IsFourierPartner ψ P)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ W) :
    ∃ H : FrobeniusModule.{u + 1} E, H.IsPureOfWeight ι (Nat.card K) 1 ∧
      (origin P.kummerTwist).frobeniusEnd.charpoly.roots =
        H.frobeniusEnd.charpoly.roots +
          (atInfinity (KatzMC.normalize W)).frobeniusEnd.charpoly.roots := by
  have h := (isFourierPartner_inverse (inv_ne_one.mpr hψ) hi).constantTwist (cyclotomicUnit K 2)
  exact spectrum (M := origin P.kummerTwist) h
    (isGeometricallyIrreducible_middleConvolution hψ hg ⟨P, hp, hi⟩).2
    (normalized_pure hψ hg hw hp hi) (fun n _ ↦ cancel_twists _ _ n)

end Fourier

section Counts

universe v

variable {K : Type u} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
  {D P W : LisseOnDenseOpen K 2} {ψ : AddChar K E} {ι : E →+* ℂ}

/-- The submultiset of Frobenius eigenvalues of absolute value at most one. -/
def small (ι : E →+* ℂ) (M : FrobeniusModule.{v} E) :=
  M.frobeniusEnd.charpoly.roots.filter (fun α ↦ ‖ι α‖ ≤ 1)

private lemma eigen {M : FrobeniusModule.{v} E} {α : E}
    (ha : α ∈ M.frobeniusEnd.charpoly.roots) : M.frobeniusEnd.HasEigenvalue α :=
  (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
    ((Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).mp ha)

private lemma high {q : ℕ} (hq : 1 < q) {M : FrobeniusModule.{v} E}
    (hm : M.IsPureOfWeight ι q 1) : small ι M = 0 := by
  refine Multiset.filter_eq_nil.mpr fun a ha ↦ ?_
  rw [hm a (eigen ha), ← Real.sqrt_eq_rpow, not_le]
  exact (Real.lt_sqrt zero_le_one).mpr (by rw [one_pow]; exact_mod_cast hq)

private lemma low {M : FrobeniusModule.{u + 1} E}
    (h : ∃ H : FrobeniusModule.{u + 1} E, H.IsPureOfWeight ι (Nat.card K) 1 ∧
      M.frobeniusEnd.charpoly.roots =
        H.frobeniusEnd.charpoly.roots + (atInfinity D).frobeniusEnd.charpoly.roots)
    (hw : D.sheaf.IsPunctuallyPureOfWeight ι 0) :
    small ι M = (atInfinity D).frobeniusEnd.charpoly.roots := by
  obtain ⟨H, hH, he⟩ := h
  have hz := high Finite.one_lt_card hH
  unfold small at hz ⊢
  rw [he, Multiset.filter_add, hz, zero_add]
  exact Multiset.filter_eq_self.mpr fun a ha ↦ by
    simpa using weight_infinity hw a (eigen ha)

/-- The input inertia invariants at infinity account for exactly the eigenvalues of
absolute value at most one at the ordinary Fourier origin. -/
theorem small_origin (hp : D.IsFourierPartner ψ P)
    (hg : D.sheaf.IsGeometricallyIrreducible) (hw : D.sheaf.IsPunctuallyPureOfWeight ι 0) :
    small ι (origin P) = (atInfinity D).frobeniusEnd.charpoly.roots :=
  low (origin_spectrum hp hg hw) hw

/-- The inverse output's infinity stalk recovers the lower weights of the twisted origin. -/
theorem small_twisted (hψ : ψ ≠ 1) (hg : D.sheaf.IsGeometricallyIrreducible)
    (hw : D.sheaf.IsPunctuallyPureOfWeight ι 0) (hp : D.IsFourierPartner ψ P)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ W) :
    small ι (origin P.kummerTwist) =
      (atInfinity (KatzMC.normalize W)).frobeniusEnd.charpoly.roots :=
  low (twisted_origin_spectrum hψ hg hw hp hi) (normalized_pure hψ hg hw hp hi)

private lemma roots_card (M : FrobeniusModule.{v} E) :
    M.frobeniusEnd.charpoly.roots.card = Module.finrank E M.carrier :=
  (IsAlgClosed.splits _).natDegree_eq_card_roots.symm.trans (LinearMap.charpoly_natDegree _)

/-- An exact rank identity for the part of the twisted origin invisible in weight one. -/
theorem small_twisted_rank (hψ : ψ ≠ 1) (hg : D.sheaf.IsGeometricallyIrreducible)
    (hw : D.sheaf.IsPunctuallyPureOfWeight ι 0) (hp : D.IsFourierPartner ψ P)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ W) :
    (small ι (origin P.kummerTwist)).card =
      Module.finrank E (atInfinity (KatzMC.normalize W)).carrier := by
  rw [small_twisted hψ hg hw hp hi, roots_card]

end Counts

section Saturation

-- The duality argument for the two inertia eigenspaces must keep the weight
-- of the Fourier transform. The two bounds are w and -w.
private lemma dual_pairing_weight (A D : FrobeniusModule E) (ι : E →+* ℂ) (q : ℕ)
    {w : ℝ} (hq : 0 < q)
    (ha : A.HasWeightsAtMost ι q w) (hd : D.HasWeightsAtMost ι q (-w))
    (B : D.carrier →ₗ[E] A.carrier →ₗ[E] E)
    (hf : ∀ f x, B (D.frobenius f) (A.frobenius x) = B f x)
    (hn : ∀ v, v ≠ 0 → ∃ f, B f v ≠ 0) : A.IsPureOfWeight ι q w := by
  intro α hα
  have h0 := FrobeniusModule.ne_zero_of_hasEigenvalue hα
  obtain ⟨v, hv, hv'⟩ := hα.exists_hasEigenvector
  have he : A.frobenius v = α • v := Module.End.mem_eigenspace_iff.mp hv
  obtain ⟨f, hfv⟩ := hn v hv'
  have hβ : D.frobeniusEnd.HasEigenvalue α⁻¹ := by
    rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def, Ne, LinearMap.ker_eq_bot,
      LinearMap.injective_iff_surjective]
    intro h
    obtain ⟨g, rfl⟩ := h f
    have hx := hf g v
    rw [he, map_smul, smul_eq_mul] at hx
    apply hfv
    change B (D.frobenius g - α⁻¹ • g) v = 0
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      ← hx, inv_mul_cancel_left₀ h0, sub_self]
  refine le_antisymm (ha α hα) ?_
  have h := hd _ hβ
  rw [map_inv₀, norm_inv, neg_div, Real.rpow_neg (by positivity)] at h
  exact (inv_le_inv₀ (norm_pos_iff.mpr ((map_ne_zero ι).mpr h0)) (by positivity)).mp h

section Stalk

variable {G V W : Type*} [Group G] [AddCommGroup V] [Module E V]
  [AddCommGroup W] [Module E W] {ρ : Representation E G V}
  {σ : Representation E G W} {I : Subgroup G} {Φ : G} {A : FrobeniusModule E}

private lemma realizes_weight {D : FrobeniusModule E} (h : Realizes ρ I Φ A)
    (d : Realizes ρ.dual I Φ D) {ι : E →+* ℂ} {q : ℕ}
    {w : ℝ} (hq : 0 < q)
    (ha : A.HasWeightsAtMost ι q w) (hd : D.HasWeightsAtMost ι q (-w))
    (hn : ∀ v : fixed ρ I, v ≠ 0 → ∃ f : fixed ρ.dual I, f.val v.val ≠ 0) :
    A.IsPureOfWeight ι q w := by
  obtain ⟨a, he⟩ := h
  obtain ⟨b, hf⟩ := d
  let i := (fixed ρ I).subtype.comp a.toLinearMap
  let j := (fixed ρ.dual I).subtype.comp b.toLinearMap
  refine dual_pairing_weight A D ι q hq ha hd ((LinearMap.lcomp E _ i).comp j) ?_ ?_
  · intro f v
    change (b (D.frobenius f)).val (a (A.frobenius v)).val = (b f).val (a v).val
    rw [he, hf]
    change (b f).val (ρ Φ⁻¹ (ρ Φ _)) = _
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  intro v hv
  obtain ⟨f, hf⟩ := hn (a v) (a.map_ne_zero_iff.mpr hv)
  obtain ⟨g, rfl⟩ := b.surjective f
  exact ⟨g, hf⟩

end Stalk

section Boundary

open Scheme Scheme.FiniteEtale ProEtale WeilGroup

variable {K : Type u} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
  {U C : Scheme.{u}} [U.Over (Spec (.of K))] [C.Over (Spec (.of K))]
  [IsCurve (C ↘ Spec (.of K))] [GeometricallyConnected (C ↘ Spec (.of K))]
  [ConnectedSpace C] [IsIntegral C] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
  [Smooth (C ↘ Spec (.of K))]
  [IsCurve (U ↘ Spec (.of K))] [GeometricallyConnected (U ↘ Spec (.of K))]
  [ConnectedSpace U] [Nonempty U] (j : U ⟶ C) [IsOpenImmersion j] [QuasiCompact j]
  [j.IsOver (Spec (.of K))]

set_option maxHeartbeats 300000 in
-- The dual and tensor comparisons share one sheaf–representation equivalence.
private lemma boundary_pure (x : C.finitePoints) (hx : x.val ∉ Set.range j.base)
    (a : U.finitePoints) {L Y F : WeilSheaf K 2 U} (hL : L.IsLisse) (hY : Y.IsLisse)
    (hF : F.IsLisse) (hl : Module.finrank E (L.stalk a).carrier = 1)
    (hy : 0 < Module.finrank E (((directImage j).obj Y).stalk x).carrier)
    (hz : Module.finrank E (((directImage j).obj (L.tensorObj Y hL)).stalk x).carrier = 0) :
    let r := Module.finrank E (((directImage j).obj F).stalk x).carrier +
      Module.finrank E (((directImage j).obj (L.tensorObj F hL)).stalk x).carrier
    r ≤ Module.finrank E (F.stalk a).carrier ∧
      (∀ {ι : E →+* ℂ} {q : ℕ} {t : ℝ}, 0 < q →
        (((directImage j).obj F).stalk x).HasWeightsAtMost ι q t →
        (((directImage j).obj (F.dual hF)).stalk x).HasWeightsAtMost ι q (-t) →
        r = Module.finrank E (F.stalk a).carrier →
        (((directImage j).obj F).stalk x).IsPureOfWeight ι q t) := by
  have hjU : j ≫ C ↘ Spec (.of K) = U ↘ Spec (.of K) := comp_over j _
  have : SmoothOfRelativeDimension 1 (U ↘ Spec (.of K)) :=
    hjU ▸ (zero_add 1) ▸ (inferInstance : SmoothOfRelativeDimension (0 + 1) (j ≫ C ↘ Spec (.of K)))
  have : Smooth (U ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  have : Smooth (U ↘ Spec (.of K)).geometricFiberToAlgebraicClosure :=
    MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback _ _)
      (SmoothOfRelativeDimension.smooth 1 (U ↘ Spec (.of K)))
  have := IsRegular.of_smooth (U ↘ Spec (.of K)).geometricFiberToAlgebraicClosure
  have : ConnectedSpace (U ↘ Spec (.of K)).geometricFiber :=
    GeometricallyConnected.geometrically_connectedSpace (f := U ↘ Spec (.of K))
      (Scheme.specAlgebraicClosure K).hom (U ↘ Spec (.of K)).geometricFiberProj
      (U ↘ Spec (.of K)).geometricFiberToAlgebraicClosure (IsPullback.of_hasPullback _ _)
  obtain ⟨s⟩ := (U ↘ Spec (.of K)).nonempty_algebraicClosure_point
  obtain ⟨GU, _, _⟩ := exists_isFundamentalGroup s
  obtain ⟨GC, _, _⟩ := exists_isFundamentalGroup (s ≫ j)
  obtain ⟨e, I, Φ, dim, dual, tensor, real⟩ := simultaneous j s GU (Iso.refl _) GC x hx a
  let A := ObjectProperty.FullSubcategory (fun F : WeilSheaf K 2 U ↦ F.IsLisse)
  let l : A := ⟨L, hL⟩
  let d : A := ⟨L.dual hL, hL.dual⟩
  let f : A := ⟨F, hF⟩
  let y : A := ⟨Y, hY⟩
  have := (e.functor.obj l).property.1
  have := (e.functor.obj d).property.1
  have := (e.functor.obj f).property.1
  have twist (X : A) := (real _).transport ((tensor l X).some.trans
    (Representation.Equiv.tprodEquivLinHomOfDual (dual l).some))
  have hχ := (dim d).trans
    ((nonempty_equiv_stalk_dual hL a).some.toLinearEquiv.finrank_eq.trans
      (Subspace.dual_finrank_eq.trans hl))
  let χ := (e.functor.obj d).obj.ρ
  have hn := ramified (e.functor.obj y).obj.ρ χ I hχ
    (hy.trans_eq (real y).choose.finrank_eq) (twist y).choose hz
  obtain ⟨hle, heq⟩ := split_fixed (e.functor.obj f).obj.ρ χ I hχ hn
  have eq := congrArg₂ (· + ·) (real f).choose.finrank_eq (twist f).choose.finrank_eq
  refine ⟨eq.trans_le (hle.trans_eq (dim f)), fun hq ha hd h ↦ ?_⟩
  exact realizes_weight (real f) ((real _).transport (dual f).some)
    hq ha hd (heq (eq.symm.trans (h.trans (dim f).symm)))

end Boundary

section Roots

open TameEulerChar

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {B T : Finset K} {y a : K} {ψ : AddChar K E} {k : ℕ}
  {hk : 2 ≤ k} {Z : Fin k → Finset K} {hy : y ∉ B} {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B}
  {F : WeilSheaf K 2 (puncturedAffineLine K (insert y B))}
private lemma mask_pure (hψ : ψ ≠ 1) (hy : y ∉ B) (ht : T ⊆ B) (ha : a ∈ T)
    (hF : F.IsLisse) (w : (puncturedAffineLine K (insert y B)).finitePoints) :
    let D := puncturedDatum _ F hF
    let H := maskedDatum _ _ (ht.trans (Finset.subset_insert y B)) F hF
    let r := Module.finrank E (D.directImage.stalk (linePoint a)).carrier +
      Module.finrank E (H.directImage.stalk (linePoint a)).carrier
    r ≤ Module.finrank E (F.stalk w).carrier ∧
      (∀ {ι : E →+* ℂ} {q : ℕ} {t : ℝ}, 0 < q →
        (D.directImage.stalk (linePoint a)).HasWeightsAtMost ι q t →
        ((puncturedDatum _ _ hF.dual).directImage.stalk (linePoint a)).HasWeightsAtMost ι q (-t) →
        r = Module.finrank E (F.stalk w).carrier →
        (D.directImage.stalk (linePoint a)).IsPureOfWeight ι q t) := by
  let S := insert y B
  let i := puncturedAffineLineIncl K S
  let h := ht.trans (Finset.subset_insert y B)
  let m := Finset.mem_insert_self y B
  let hY := isLisse_shiftKummerOnPunctured K 2 S y m
  let hL := isLisse_maskKummerOnPunctured K 2 S T h
  have hyt : y ∉ T := fun e ↦ hy (ht e)
  have e : a ≠ y := by rintro rfl; exact hyt ha
  have p₀ : Prefix ψ B le_rfl (fun _ ↦ T) y hy (fun _ ↦ ⟨⟨a, ha⟩, ht⟩) 0
      le_rfl (shiftKummerOnPunctured K 2 S y m) := .start
  obtain ⟨P, hp⟩ := exists_first_fourierPartner hψ h m hyt
  obtain ⟨Q, ho, hq, -⟩ := exists_forward p₀ hψ h hp
  have hz := first_finite hψ h ⟨a, ha⟩ m hyt hq ho a
  rw [point_rank, ite_eq_left (Finset.mem_insert_of_mem ha)] at hz
  have : SmoothOfRelativeDimension 1 (affineLine K ↘ Spec (.of K)) := by
    simpa using AffineSpace.smoothOfRelativeDimension_over PUnit.{u + 1} (Spec (.of K))
  have := SmoothOfRelativeDimension.smooth 1 (affineLine K ↘ Spec (.of K))
  have : GeometricallyConnected (affineLine K ↘ Spec (.of K)) :=
    GeometricallyConnected.of_geometricallyIrreducible _
  have : IsCurve (affineLine K ↘ Spec (.of K)) :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension
          (affineLine K ↘ Spec (.of K)) 1 }
  have : IsCurve (puncturedAffineLine K S ↘ Spec (.of K)) :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension
          (puncturedAffineLine K S ↘ Spec (.of K)) 1 }
  have : ConnectedSpace (puncturedAffineLine K S) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (puncturedAffineLine K S ↘ Spec (.of K))
  exact boundary_pure i (linePoint a) (missing (h ha)) w hL hY hF
    (finrank_stalk_maskKummerOnPunctured K 2 S T h w) (shift_positive B e) hz
end Roots

end Saturation

section Split

variable {K : Type u} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
  {ψ : AddChar K E} {P : LisseOnDenseOpen K 2} {ι : E →+* ℂ} {w : ℝ}

private lemma pure_restriction (P : LisseOnDenseOpen K 2) (S : Finset K)
    (h : Set.range (puncturedAffineLineIncl K S).base ⊆ Set.range P.j.base)
    (hp : P.sheaf.IsPunctuallyPureOfWeight ι w) :
    ∃ (G : WeilSheaf K 2 (puncturedAffineLine K S)) (hg : G.IsLisse),
      G.IsPunctuallyPureOfWeight ι w ∧
      Nonempty ((puncturedDatum S G hg).directImage ≅ P.directImage) := by
  let i := puncturedAffineLineIncl K S
  let f := IsOpenImmersion.lift P.j i h
  have he : f ≫ P.j = i := IsOpenImmersion.lift_fac _ _ _
  have : f.IsOver (Spec (.of K)) := ⟨by
    rw [← comp_over P.j (Spec (.of K)), ← Category.assoc, he, comp_over]⟩
  have : QuasiCompact (f ≫ P.j) := by rw [he]; infer_instance
  have : QuasiCompact f := QuasiCompact.of_comp f P.j
  have hd := f.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)
  obtain ⟨e⟩ := recover i P.j f hd he P.lisse (Iso.refl _)
  exact ⟨_, P.lisse.upperStar f, hp.upperStar f, ⟨e.symm⟩⟩

private lemma saturated_mask [DecidableEq K] (hψ : ψ ≠ 1) {B T : Finset K}
    {a y : K} (hy : y ∉ B) (ht : T ⊆ B) (ha : a ∈ T)
    {F : WeilSheaf K 2 (puncturedAffineLine K (insert y B))}
    (hF : F.IsLisse) (hw : F.IsPunctuallyPureOfWeight ι w)
    (z : (puncturedAffineLine K (insert y B)).finitePoints)
    (hr : Module.finrank E ((puncturedDatum _ F hF).directImage.stalk (linePoint a)).carrier +
      Module.finrank E
        ((maskedDatum _ _ (ht.trans (Finset.subset_insert y B)) F hF).directImage.stalk
          (linePoint a)).carrier = Module.finrank E (F.stalk z).carrier) :
    ((puncturedDatum _ F hF).directImage.stalk (linePoint a)).IsPureOfWeight ι (Nat.card K) w := by
  have hd : (F.dual hF).IsPunctuallyPureOfWeight ι (-w) := fun x ↦
    (hw x).dual.of_equiv (nonempty_equiv_stalk_dual hF x).some
  have he := (mask_pure hψ hy ht ha hF z).2
    (by unfold Scheme.Hom.residueCard; exact pow_pos Nat.card_pos _)
    ((puncturedDatum _ F hF).hasWeightsAtMost_directImage hw.hasWeightsAtMost _)
    ((puncturedDatum _ _ hF.dual).hasWeightsAtMost_directImage hd.hasWeightsAtMost _) hr
  have hdeg := Nat.eq_one_of_dvd_one (degreeOver_finitePointOfFieldPoint_dvd
    ((AffineSpace.fieldPointsEquiv K (FiniteField.galoisExtension K 1)).symm (algebraMap K _ a)))
  rwa [Scheme.Hom.residueCard, linePoint, hdeg, pow_one] at he

end Split

section Both

variable {K : Type u} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
  {ψ : AddChar K E} {P : LisseOnDenseOpen K 2} {ι : E →+* ℂ} {w : ℝ}

/-- If the two stalk ranks exhaust the generic rank, both origin stalks are pure. -/
theorem pure_of_saturated (hψ : ψ ≠ 1) (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base)
    (z : P.U.finitePoints) (hp : P.sheaf.IsPunctuallyPureOfWeight ι w)
    (hr : Module.finrank E (origin P).carrier + Module.finrank E (origin P.kummerTwist).carrier =
      Module.finrank E (P.sheaf.stalk z).carrier) :
    (origin P).IsPureOfWeight ι (Nat.card K) w ∧
      (origin P.kummerTwist).IsPureOfWeight ι (Nat.card K) w := by
  classical
  let := Fintype.ofFinite K
  let S := insert 1 ({0} : Finset K)
  have ht : ({0} : Finset K) ⊆ S := Finset.subset_insert _ _
  have hi : Set.range (puncturedAffineLineIncl K S).base ⊆ (gmOpen K : Set _) := by
    rw [← zero_mask ht]
    rintro _ ⟨x, rfl⟩
    exact ((maskToGm K S {0} ht).base x).property
  obtain ⟨G, hG, hpur, ⟨e⟩⟩ := pure_restriction P S (hi.trans ho) hp
  let A := puncturedDatum S G hG
  have hs : Set.range A.j.base ⊆ Set.range P.restrictToGm.j.base := by
    rw [KatzMC.range_restrictToGm, Set.inter_eq_self_of_subset_right ho]
    exact hi
  have he : Nonempty ((maskedDatum S {0} ht G hG).directImage ≅ P.kummerTwist.directImage) :=
    @compare_twists K _ _ _ A P.restrictToGm (maskToGm K S {0} ht) (KatzMC.puncturedCoordinate P)
      (inferInstanceAs ((maskToGm K S {0} ht).IsOver (Spec (.of K))))
      (inferInstanceAs ((KatzMC.puncturedCoordinate P).IsOver (Spec (.of K))))
      (zero_mask ht) (KatzMC.puncturedCoordinate_ι P) hs (e ≪≫ (restrict_image P).some)
  obtain ⟨w, hw⟩ := (A.U ↘ Spec (.of K)).exists_mem_finitePoints
  let t : (puncturedAffineLine K S).finitePoints := ⟨w, hw⟩
  let x := A.j.mapFinitePoints t
  have hg : Module.finrank E (G.stalk t).carrier = Module.finrank E (P.sheaf.stalk z).carrier :=
    (rank_on_open A x ⟨w, rfl⟩ t).symm.trans
      ((nonempty_equiv_stalk_of_iso e x).some.toLinearEquiv.finrank_eq.trans
        (rank_on_open P x (ho (hi ⟨w, rfl⟩)) z))
  have ho' : linePoint (0 : K) = affineLine.origin K := by
    have hx : (linePoint (0 : K)).val ∈ (gmOpen K : Set _)ᶜ :=
      fun hh ↦ (linePoint_mem_gm_iff _).mp hh rfl
    rw [complement_gm] at hx
    exact Subtype.ext hx
  let f := maskToGm K S {0} ht
  let B := maskedDatum S {0} ht G hG
  have hh : Module.finrank E (A.directImage.stalk (linePoint (0 : K))).carrier +
      Module.finrank E (B.directImage.stalk (linePoint (0 : K))).carrier =
        Module.finrank E (G.stalk t).carrier := by
    rw [hg, ho', (nonempty_equiv_stalk_of_iso e _).some.toLinearEquiv.finrank_eq,
      (nonempty_equiv_stalk_of_iso he.some _).some.toLinearEquiv.finrank_eq]
    exact hr
  have hy : (1 : K) ∉ ({0} : Finset K) := by simp
  constructor
  · have h := saturated_mask hψ hy (Finset.Subset.refl _) (Finset.mem_singleton_self _) hG hpur t hh
    rw [ho'] at h
    exact h.of_equiv (nonempty_equiv_stalk_of_iso e.symm _).some
  have hl := KatzMC.isLisse_kummerTwist f hG
  have he' : (maskedDatum S {0} ht _ hl).directImage ≅ A.directImage :=
    (directImage (k₀ := K) (l := 2) (puncturedAffineLineIncl K S)).mapIso
      (KatzMC.kummerTwist_involutive f G).some
  have h := saturated_mask hψ hy (Finset.Subset.refl _) (Finset.mem_singleton_self _)
    hl (KatzMC.isPunctuallyPureOfWeight_kummerTwist f hpur) t (by
      rw [KatzMC.finrank_stalk_kummerTwist f G t,
        (nonempty_equiv_stalk_of_iso he' _).some.toLinearEquiv.finrank_eq, add_comm]
      exact hh)
  rw [ho'] at h
  exact h.of_equiv (nonempty_equiv_stalk_of_iso he.some.symm _).some

end Both

section Step

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {B : Finset K} {y : K} {hy : y ∉ B} {k : ℕ} {hk : 2 ≤ k} {Z : Fin k → Finset K}
  {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B} {ψ : AddChar K E}
  {j : ℕ} {F G : WeilSheaf K 2 (puncturedAffineLine K (insert y B))}
  {hF : F.IsLisse}

/-- Every completed step identifies the actual next infinity spectrum with the
lower weights of the preceding twisted origin. -/
theorem infinity_after {h : j + 3 ≤ k}
    (p : Prefix ψ B hk Z y hy hZ j (by omega) F) (hψ : ψ ≠ 1)
    (s : NecklaceKatzStep ψ (insert y B) _ (nextMask_subset y hZ j (by omega))
      F G hF (necklaceRank B y hy Z hZ j (by omega)))
    (ho : (gmOpen K : Set _) ⊆ Set.range s.dualLine.j.base)
    (hr : ∃ z, Module.finrank E (G.stalk z).carrier = necklaceRank B y hy Z hZ (j + 1) h)
    (ι : E →+* ℂ) :
    (atInfinity (puncturedDatum _ G
      ((p.next s ho hr).geometric hψ).1)).frobeniusEnd.charpoly.roots =
        small ι (origin s.dualLine.kummerTwist) := by
  let D := puncturedDatum _ G ((p.next s ho hr).geometric hψ).1
  let A := puncturedDatum _ s.output s.lisse
  let b := cyclotomicUnit K 2
  let Q := (s.dualLine.kummerTwist.constantTwist (b ^ (-1 : ℤ))).constantTwist b
  have he : D.directImage ≅ (A.constantTwist b).directImage :=
    (directImage (k₀ := K) (l := 2) A.j).mapIso s.normalized.some.symm
  have hp : (A.constantTwist b).IsFourierPartner (ψ⁻¹)⁻¹ Q :=
    (isFourierPartner_inverse (inv_ne_one.mpr hψ) s.inverse).constantTwist b
  have hd : D.IsFourierPartner (ψ⁻¹)⁻¹ Q :=
    ⟨(AlgebraicGeometry.fourierTransform (ψ⁻¹)⁻¹).mapIso (toShiftedComplex.mapIso he) ≪≫ hp.some⟩
  have hw := (p.next s ho hr).pure hψ ι
  exact (low (spectrum (M := origin s.dualLine.kummerTwist) hd
    ((p.next s ho hr).geometric hψ) hw (fun n _ ↦ cancel_twists _ b n)) hw).symm

end Step

section First

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {B : Finset K} {y : K} {hy : y ∉ B} {k : ℕ} {hk : 2 ≤ k} {Z : Fin k → Finset K}
  {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B} {ψ : AddChar K E}
  {j : ℕ} {hj : j + 2 ≤ k} {F : WeilSheaf K 2 (puncturedAffineLine K (insert y B))}
  {P W : LisseOnDenseOpen K 2} {T : Finset K}

/-- Attainment of the upper bound for the twisted rank forces purity on both sides. -/
theorem pure_of_maximal (p : Prefix ψ B hk Z y hy hZ j hj F) (hψ : ψ ≠ 1)
    (ht : T ⊆ insert y B)
    (hp : (maskedDatum _ T ht F (p.geometric hψ).1).IsFourierPartner ψ P)
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base)
    (hr : Module.finrank E (origin P.kummerTwist).carrier = necklaceRank B y hy Z hZ j hj)
    (ι : E →+* ℂ) :
    (origin P).IsPureOfWeight ι (Nat.card K) 1 ∧
      (origin P.kummerTwist).IsPureOfWeight ι (Nat.card K) 1 := by
  obtain ⟨z, hz⟩ := (P.U ↘ Spec (.of K)).exists_mem_finitePoints
  let D := maskedDatum _ T ht F (p.geometric hψ).1
  have hg : D.sheaf.IsGeometricallyIrreducible :=
    isGeometricallyIrreducible_maskTwistOnPunctured _ _ ht (p.geometric hψ)
  have hd : D.sheaf.IsPunctuallyPureOfWeight ι 0 :=
    isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ ht (p.pure hψ ι)
  have hw := pure_fourierPartner (D := D) (P := P) hψ
    (isIrreducibleLisse_of_geometricallyIrreducible hg) hd hp
  rw [zero_add] at hw
  refine pure_of_saturated (P := P) hψ ho ⟨z, hz⟩ hw ?_
  exact (congrArg (_ + ·) hr).trans
    ((add_comm _ _).trans (forward_rank p hψ ht hp ⟨z, hz⟩).symm)

/-- The untwisted first output has no inertia invariants at infinity, for either
parity of the first mask. -/
theorem infinity_first_output {h : 3 ≤ k} (p : Prefix ψ B hk Z y hy hZ 1 h F) (hψ : ψ ≠ 1) :
    Module.finrank E (atInfinity (puncturedDatum _ F (p.geometric hψ).1)).carrier = 0 := by
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  cases p with
  | @next _ _ A G _ prev s ho hr =>
    rw [← roots_card, infinity_after (h := h) prev hψ s ho hr ι]
    cases prev with
    | start =>
      have hk : 2 ≤ k := by omega
      have ht := nextMask_subset y hZ 0 hk
      have hn : y ∉ Z ⟨1, hk⟩ := fun hy' ↦ hy ((hZ _).2 hy')
      have hv := (first_origins hψ ht (hZ _).1 (Finset.mem_insert_self _ _)
        hn s.forward ho).2
      by_cases he : Even (Z ⟨1, hk⟩).card
      · rw [ite_eq_left he] at hv
        have p₀ : Prefix ψ B hk Z y hy hZ 0 hk
            (shiftKummerOnPunctured K 2 (insert y B) y (Finset.mem_insert_self _ _)) := .start
        have hw := (pure_of_maximal p₀ hψ ht s.forward ho hv ι).2
        rw [high Finite.one_lt_card hw, Multiset.card_zero]
      rw [ite_eq_right he] at hv
      apply Nat.eq_zero_of_le_zero
      exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq ((roots_card _).trans hv)

end First

section Reverse

variable {K : Type u} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
  {P D W : LisseOnDenseOpen K 2} {ψ : AddChar K E} {ι : E →+* ℂ}

local notation "L" n:max => galoisExtension K n

omit [Fact (ringChar K ≠ 2)] in
private lemma gauss_test {n : ℕ} (hK : ringChar (L n) ≠ 2) (φ : AddChar K E)
    (f : L n → E) (x : L n) :
    ∑ t, (quadraticChar (L n) (t - x) : E) * FiniteField.fourierTransform φ f t =
      quadGaussSum (φ.compTrace (L n)) *
        FiniteField.fourierTransform φ (fun s ↦ (quadraticChar (L n) s : E) * f s) x := by
  simp only [FiniteField.fourierTransform, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  have h := quadGaussSum_mul_left hK (φ.compTrace (L n)) s
  trans (∑ t, (quadraticChar (L n) t : E) * φ.compTrace (L n) (s * t)) *
    (f s * φ (Algebra.trace K (L n) (s * x)))
  · rw [Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun t ↦ ?_
    change _ = ((quadraticChar (L n) (t - x) : E) * φ.compTrace (L n) (s * (t - x))) * _
    rw [AddChar.compTrace_apply, mul_sub, map_sub (Algebra.trace K (L n)),
      sub_eq_add_neg (Algebra.trace K (L n) (s * t)), AddChar.map_add_eq_mul,
      AddChar.map_neg_eq_inv]
    have hne := (φ.val_isUnit (Algebra.trace K (L n) (x * s))).ne_zero
    field_simp
  rw [h]
  ring

private lemma untwist {n : ℕ} (hn : n ≠ 0) (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base)
    (φ : AddChar K E) (x : L n) :
    FiniteField.fourierTransform φ (fun s ↦ (quadraticChar (L n) s : E) *
      P.kummerTwist.directImage.affineLineTraceFunction n s) x =
    FiniteField.fourierTransform φ (P.directImage.affineLineTraceFunction n) x -
      P.directImage.affineLineTraceFunction n 0 := by
  classical
  let := Fintype.ofFinite K
  rw [FiniteField.fourierTransform, FiniteField.fourierTransform,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : L n)),
    ← Finset.add_sum_erase _ (fun s ↦ P.directImage.affineLineTraceFunction n s *
      φ (Algebra.trace K (L n) (s * x))) (Finset.mem_univ (0 : L n))]
  simp only [quadraticChar_zero, Int.cast_zero, zero_mul, zero_add, map_zero,
    AddChar.map_zero_eq_one, mul_one, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hne := (Finset.mem_erase.mp ht).1
  have hy : KatzMC.boundaryCorrection P n t = 0 := by
    by_contra he
    have hm := KatzMC.support_boundaryCorrection P n he
    change finitePointOfFieldPoint ((AffineSpace.fieldPointsEquiv K (L n)).symm t) ∈
      KatzMC.boundaryPoints P at hm
    rw [boundaryPoints_eq_singleton_origin ho, Set.mem_singleton_iff] at hm
    have hy := (point_gm t).mpr hne
    rw [show point t = affineLine.origin K from hm] at hy
    have hh : (affineLine.origin K).val ∈ (gmOpen K : Set _)ᶜ := by
      rw [complement_gm]; exact Set.mem_singleton _
    exact hh hy
  rw [← KatzMC.affineLineTraceFunction_kummerTwist_sub P hn, sub_eq_zero] at hy
  rw [hy, ← mul_assoc, ← pow_two, ← Int.cast_pow, quadraticChar_sq_one hne,
    Int.cast_one, one_mul]

private lemma reverse_sum (hψ : ψ ≠ 1) (hp : D.IsFourierPartner ψ P)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ W)
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base) {n : ℕ} (hn : n ≠ 0) (x : L n) :
    ∑ t, (quadraticChar (L n) (t - x) : E) * W.directImage.affineLineTraceFunction n t =
      quadGaussSum ((ψ⁻¹).compTrace (L n)) *
        (P.directImage.affineLineTraceFunction n 0 +
          (Fintype.card (L n) : E) * D.directImage.affineLineTraceFunction n x) := by
  have hk : ringChar (L n) ≠ 2 := by rw [← Algebra.ringChar_eq K]; exact Fact.out
  have ep : P.directImage.affineLineTraceFunction n = fun t ↦
      -FiniteField.fourierTransform ψ (D.directImage.affineLineTraceFunction n) t :=
    funext (KatzMC.affineLineTraceFunction_fourierPartner hp hn)
  simp_rw [KatzMC.affineLineTraceFunction_fourierPartner hi hn, mul_neg, Finset.sum_neg_distrib]
  simp only [gauss_test hk, untwist hn ho, ep, FiniteField.fourierTransform_neg,
    fourierTransform_inv_fourierTransform hψ]
  ring

private lemma reverse_bound (hψ : ψ ≠ 1) (hp : D.IsFourierPartner ψ P)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ W)
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base)
    (hw : P.sheaf.IsPunctuallyPureOfWeight ι 1) {n : ℕ} (hn : n ≠ 0)
    (x : L n) (hz : D.directImage.affineLineTraceFunction n x = 0) :
    ‖ι (∑ t, (quadraticChar (L n) (t - x) : E) *
      (KatzMC.normalize W).directImage.affineLineTraceFunction n t)‖ ≤
        Module.finrank E (P.directImage.stalk (affineLine.origin K)).carrier := by
  have hk : ringChar (L n) ≠ 2 := by rw [← Algebra.ringChar_eq K]; exact Fact.out
  have hg := norm_quadGaussSum (ψ := (ψ⁻¹).compTrace (L n)) hk
    (AddChar.compTrace_ne_one (inv_ne_one.mpr hψ)) ι
  rw [← Nat.card_eq_fintype_card, nat_card_galoisExtension K n hn, Nat.cast_pow,
    sqrt_power (by positivity)] at hg
  have hb := norm_map_traceFunction_le (P.hasWeightsAtMost_directImage hw.hasWeightsAtMost)
    n ((AffineSpace.fieldPointsEquiv K (L n)).symm 0)
  rw [zero_point, ← Real.sqrt_eq_rpow] at hb
  simp_rw [KatzMC.affineLineTraceFunction_normalize, mul_left_comm
    (quadraticChar (L n) _ : E) ((Nat.card K : E)⁻¹ ^ n)]
  rw [← Finset.mul_sum, reverse_sum hψ hp hi ho hn, hz, mul_zero, add_zero,
    map_mul, map_mul, norm_mul, norm_mul, hg, map_pow, map_inv₀, map_natCast,
    norm_pow, norm_inv, Complex.norm_natCast, inv_pow, ← div_eq_inv_mul,
    div_le_iff₀ (pow_pos (Nat.cast_pos.mpr Nat.card_pos) n)]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
  rw [mul_left_comm, ← mul_pow, Real.mul_self_sqrt (by positivity)]

end Reverse

section Estimate

variable {K : Type u} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
  {S : Finset K} {a : K} {F : WeilSheaf K 2 (puncturedAffineLine K S)}
  {ι : E →+* ℂ}

local notation "L" n:max => galoisExtension K n

omit [Fintype K] in
private lemma uniform [Finite K] (D : LisseOnDenseOpen K 2)
    (hw : D.sheaf.IsPunctuallyPureOfWeight ι 0)
    (z : D.U.finitePoints) (n : ℕ) (x : L n) :
    ‖ι (D.directImage.affineLineTraceFunction n x)‖ ≤
      Module.finrank E (D.sheaf.stalk z).carrier := by
  have h := norm_map_traceFunction_le (D.hasWeightsAtMost_directImage hw.hasWeightsAtMost)
    n ((AffineSpace.fieldPointsEquiv K _).symm x)
  simp only [zero_div, Real.rpow_zero, one_pow, mul_one] at h
  exact h.trans (Nat.cast_le.mpr (finrank_stalk_directImage_le D z _))

private lemma compare_shift (ht : {a} ⊆ S) (hF : F.IsLisse)
    (hw : F.IsPunctuallyPureOfWeight ι 0) (z : (puncturedAffineLine K S).finitePoints)
    {n : ℕ} (hn : n ≠ 0) :
    let A := maskedDatum S {a} ht F hF
    let D := puncturedDatum S F hF
    ‖ι (∑ x, A.directImage.affineLineTraceFunction n x)‖ ≤
      S.card * (2 * (Module.finrank E (F.stalk z).carrier : ℝ)) +
        ‖ι (∑ x, shift a n x * D.directImage.affineLineTraceFunction n x)‖ := by
  classical
  intro A D
  let f := A.directImage.affineLineTraceFunction n
  let g := D.directImage.affineLineTraceFunction n
  let T := S.image (algebraMap K (L n))
  have he (x : L n) (hx : x ∉ T) : f x = shift a n x * g x := by
    have hv : Good S x := fun b hb e ↦ hx (Finset.mem_image.mpr ⟨b, hb, e.symm⟩)
    let u := (puncturedAffineLinePointsEquiv K S (L n)).symm ⟨x, hv⟩
    have h := direct_trace A.lisse n u
    have hd := direct_trace hF n u
    change f (puncturedAffineLinePointsEquiv K S _ u).val =
      (maskTwistOnPunctured S {a} ht F).traceFunction n u at h
    rw [maskTwistOnPunctured, KatzMC.traceFunction_kummerTwist, ← hd] at h
    change f (puncturedAffineLinePointsEquiv K S _ u).val =
      (maskKummerOnPunctured K 2 S {a} ht).traceFunction n u *
        g (puncturedAffineLinePointsEquiv K S _ u).val at h
    rw [traceFunction_maskKummerOnPunctured_extension K 2 S {a} ht hn u,
      show puncturedAffineLinePointsEquiv K S _ u = _ from Equiv.apply_symm_apply _ _,
      Finset.prod_singleton] at h
    exact h
  have hb (x : L n) : ‖ι (f x - shift a n x * g x)‖ ≤
      2 * (Module.finrank E (F.stalk z).carrier : ℝ) := by
    have h₁ := uniform A (isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ ht hw) z n x
    have hh : Module.finrank E (A.sheaf.stalk z).carrier =
        Module.finrank E (F.stalk z).carrier := finrank_stalk_maskTwistOnPunctured _ _ _ _ z
    rw [hh] at h₁
    have hχ : ‖ι (shift a n x)‖ ≤ 1 := by
      unfold shift signAt
      rcases quadraticChar_isQuadratic (L n) (x - algebraMap K _ a) with h | h | h <;> simp [h]
    rw [map_sub, map_mul, two_mul]
    refine (norm_sub_le _ _).trans (add_le_add h₁ ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hχ).trans (uniform D hw z n x)
  change ‖ι (∑ x, f x)‖ ≤ _ + ‖ι (∑ x, shift a n x * g x)‖
  rw [← sub_le_iff_le_add]
  refine (norm_sub_norm_le _ _).trans ?_
  rw [← map_sub, ← Finset.sum_sub_distrib, map_sum,
    ← Finset.sum_subset (Finset.subset_univ T) (fun x _ hx ↦ by rw [he x hx, sub_self, map_zero])]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun x _ ↦ hb x)).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_image_le) (by positivity)

private lemma mask_error {V : Finset K} (ht : V ⊆ S) (hF : F.IsLisse)
    (hw : F.IsPunctuallyPureOfWeight ι 0) (z : (puncturedAffineLine K S).finitePoints)
    {n : ℕ} (hn : n ≠ 0) (w : L n → E) (hw' : ∀ x, ‖ι (w x)‖ ≤ 1) :
    let A := maskedDatum S V ht F hF
    let D := puncturedDatum S F hF
    |‖ι (∑ x, w x * A.directImage.affineLineTraceFunction n x)‖ -
      ‖ι (∑ x, w x * (mult V n x * D.directImage.affineLineTraceFunction n x))‖| ≤
        S.card * (2 * (Module.finrank E (F.stalk z).carrier : ℝ)) := by
  classical
  intro A D
  let f := A.directImage.affineLineTraceFunction n
  let g := D.directImage.affineLineTraceFunction n
  let T := S.image (algebraMap K (L n))
  have he (x : L n) (hx : x ∉ T) : f x = mult V n x * g x := by
    have hv : Good S x := fun b hb e ↦ hx (Finset.mem_image.mpr ⟨b, hb, e.symm⟩)
    let u := (puncturedAffineLinePointsEquiv K S (L n)).symm ⟨x, hv⟩
    have h := direct_trace A.lisse n u
    have hd := direct_trace hF n u
    change f (puncturedAffineLinePointsEquiv K S _ u).val =
      (maskTwistOnPunctured S V ht F).traceFunction n u at h
    rw [maskTwistOnPunctured, KatzMC.traceFunction_kummerTwist, ← hd] at h
    change f (puncturedAffineLinePointsEquiv K S _ u).val =
      (maskKummerOnPunctured K 2 S V ht).traceFunction n u *
        g (puncturedAffineLinePointsEquiv K S _ u).val at h
    rw [traceFunction_maskKummerOnPunctured_extension K 2 S V ht hn u,
      show puncturedAffineLinePointsEquiv K S _ u = _ from Equiv.apply_symm_apply _ _] at h
    exact h
  have hb (x : L n) : ‖ι (f x - mult V n x * g x)‖ ≤
      2 * (Module.finrank E (F.stalk z).carrier : ℝ) := by
    have h₁ := uniform A (isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ ht hw) z n x
    have hh : Module.finrank E (A.sheaf.stalk z).carrier =
        Module.finrank E (F.stalk z).carrier := finrank_stalk_maskTwistOnPunctured _ _ _ _ z
    rw [hh] at h₁
    have hχ : ‖ι (mult V n x)‖ ≤ 1 := by
      rw [mult, map_prod, norm_prod]
      refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun a _ ↦ ?_
      unfold shift signAt
      rcases quadraticChar_isQuadratic (L n) (x - algebraMap K _ a) with h | h | h <;> simp [h]
    rw [map_sub, map_mul, two_mul]
    refine (norm_sub_le _ _).trans (add_le_add h₁ ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hχ).trans (uniform D hw z n x)
  change |‖ι (∑ x, w x * f x)‖ - ‖ι (∑ x, w x * (mult V n x * g x))‖| ≤ _
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← map_sub, ← Finset.sum_sub_distrib, map_sum,
    ← Finset.sum_subset (Finset.subset_univ T) (fun x _ hx ↦ by rw [he x hx, sub_self, map_zero])]
  have hc (x : L n) : ‖ι (w x * f x - w x * (mult V n x * g x))‖ ≤
      2 * (Module.finrank E (F.stalk z).carrier : ℝ) := by
    rw [← mul_sub, map_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw' x)).trans (hb x)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun x _ ↦ hc x)).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_image_le) (by positivity)

end Estimate

section Bounded

variable {K : Type u} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
  {D : LisseOnDenseOpen K 2} {ι : E →+* ℂ}

/-- A uniformly bounded affine sum leaves no weight-one cohomology on the
projective completion. Its affine Euler characteristic is the negative infinity rank. -/
theorem infinity_of_bounded (hg : D.sheaf.IsGeometricallyIrreducible)
    (hw : D.sheaf.IsPunctuallyPureOfWeight ι 0)
    (hc : Subsingleton (D.sheaf.geometricCoinvariants D.lisse).carrier)
    {C : ℝ} (hb : ∀ n : ℕ, n ≠ 0 → ‖ι (∑ x, D.directImage.affineLineTraceFunction n x)‖ ≤ C) :
    compactlySupportedEulerChar D.directImage = -(Module.finrank E (atInfinity D).carrier : ℤ) := by
  obtain ⟨H, hH, he⟩ := complete_sum hg hw hc
  let R := Real.sqrt (Nat.card K : ℝ)
  have hR : 1 < R :=
    (Real.lt_sqrt zero_le_one).mpr (by rw [one_pow]; exact_mod_cast Finite.one_lt_card)
  have hr := zero_lt_one.trans hR
  have hz : Module.finrank E H.carrier ≤ 0 := by
    apply rank_le ι Nat.card_pos hH (inv_nonneg.mpr hr.le) (inv_lt_one_of_one_lt₀ hR)
      (C := C + Module.finrank E (atInfinity D).carrier) (m := 1)
    intro n hn
    have h := (weight_infinity hw).norm_map_trace_frobeniusEnd_pow_le n
    simp only [zero_div, Real.rpow_zero, one_pow, mul_one] at h
    rw [Nat.cast_zero, zero_add, ← Real.sqrt_eq_rpow, pow_one, inv_pow, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero n hr.ne'), mul_one, one_mul]
    change ‖ι (tr H n)‖ ≤ _
    rw [← norm_neg (ι _), ← map_neg, ← he n hn, map_add]
    exact (norm_add_le _ _).trans (add_le_add (hb n hn) h)
  have := Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero hz)
  have hi := Series.trace (atInfinity D) (R := ⊤) (fun _ _ ↦ trivial)
  have h := ((geometric_series D.directImage).add hi).eq_zero Series.zero (by
    intro n hn
    rw [affine_sum _ hn]
    exact (he n hn).trans (by rw [tr, LinearMap.trace_eq_zero_of_subsingleton, neg_zero]))
  rw [altTrace_zero, pow_zero, LinearMap.trace_one] at h
  exact eq_neg_of_add_eq_zero_left (by exact_mod_cast h)

end Bounded

section Branch

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {B : Finset K} {y a : K} {hy : y ∉ B} {k : ℕ} {hk : 2 ≤ k} {Z : Fin k → Finset K}
  {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B} {ψ : AddChar K E}
  {h : 3 ≤ k} {F : WeilSheaf K 2 (puncturedAffineLine K (insert y B))}

local notation "S" => insert y B

private lemma branch_euler (p : Prefix ψ B hk Z y hy hZ 1 h F) (hψ : ψ ≠ 1)
    (ha : a ∈ Z ⟨1, hk⟩) (ht : {a} ⊆ S) :
    compactlySupportedEulerChar (maskedDatum _ _ ht F (p.geometric hψ).1).directImage =
      -((Z ⟨1, hk⟩).card : ℤ) := by
  let A := maskedDatum _ _ ht F (p.geometric hψ).1
  let r := necklaceRank B y hy Z hZ 1 h
  let U := insert y (Z ⟨1, hk⟩)
  have haB := (hZ _).2 ha
  have hu : U ⊆ S := Finset.insert_subset_insert y (hZ _).2
  have haU : a ∈ U := Finset.mem_insert_of_mem ha
  have eq (b : K) :
      (rationalStalkRank A.directImage b : ℤ) =
        ((if b ∈ U then 0 else 1 : ℕ) : ℤ) + ((r : ℤ) - 1) -
          (if b = a then (r : ℤ) - 1 else 0) := by
    by_cases hb : b = a
    · subst b
      have hz : rationalStalkRank A.directImage a = 0 :=
        switched_one p hψ (Finset.singleton_subset_iff.mpr haB) (Finset.mem_singleton_self _)
      rw [hz, ite_eq_left haU, ite_eq_left rfl]
      simp
    have he : rationalStalkRank A.directImage b =
        rationalStalkRank (puncturedDatum S F (p.geometric hψ).1).directImage b :=
      outside_mask ht (Finset.singleton_nonempty a) _ (by simpa using hb)
    rw [he, ite_eq_right hb, sub_zero]
    have hh := first_drop p hψ b
    unfold U r
    omega
  have he : compactlySupportedEulerChar A.sheaf =
      compactlySupportedEulerChar A.directImage -
        ∑ b ∈ S, (rationalStalkRank A.directImage b : ℤ) :=
    compactlySupportedEulerChar_puncturedAffineLine A.sheaf
  have he' : compactlySupportedEulerChar A.sheaf = -(B.card : ℤ) * r :=
    (p.expansion.masked ht).2.trans (p.euler hψ)
  rw [he', Finset.sum_congr rfl (fun b _ ↦ eq b), Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Nat.cast_sum, sum_indicators, Finset.card_sdiff_of_subset hu,
    Nat.cast_sub (Finset.card_le_card hu), Finset.sum_const, nsmul_eq_mul,
    Finset.sum_ite_eq' _ a, ite_eq_left (hu haU)] at he
  have hy' : y ∉ Z ⟨1, hk⟩ := fun e ↦ hy ((hZ _).2 e)
  unfold U at he
  rw [Finset.card_insert_of_notMem hy', Finset.card_insert_of_notMem hy,
    Nat.cast_add, Nat.cast_add, Nat.cast_one] at he
  change compactlySupportedEulerChar A.directImage = _
  linear_combination -he

omit [Fintype K] [DecidableEq K] in
private lemma vanishes_at_root [Finite K] {D : LisseOnDenseOpen K 2}
    (hz : rationalStalkRank D.directImage a = 0) (n : ℕ) :
    D.directImage.affineLineTraceFunction n (algebraMap K (galoisExtension K n) a) = 0 := by
  let := Fintype.ofFinite K
  rw [point_rank, linePoint] at hz
  have := Module.finrank_zero_iff.mp hz
  rw [affineLineTraceFunction, traceFunction_eq_trace, point_eq]
  exact LinearMap.trace_eq_zero_of_subsingleton _

private lemma branch_bounded (p : Prefix ψ B hk Z y hy hZ 1 h F) (hψ : ψ ≠ 1)
    (ha : a ∈ Z ⟨1, hk⟩) (ht : {a} ⊆ S) (ι : E →+* ℂ) :
    ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 →
      ‖ι (∑ x, (maskedDatum _ _ ht F (p.geometric hψ).1).directImage.affineLineTraceFunction
        n x)‖ ≤ C := by
  obtain ⟨z, hz⟩ := p.rank
  have hw := p.pure hψ ι
  have hF := p.geometric hψ
  cases p with
  | @next _ _ A G _ prev s ho hr =>
    have hP := s.pure_dualLine hψ
      (isIrreducibleLisse_of_geometricallyIrreducible (prev.geometric hψ)) (prev.pure hψ ι)
    rw [zero_add (1 : ℝ)] at hP
    let W := puncturedDatum _ s.output s.lisse
    let D := puncturedDatum _ F hF.1
    have e : D.directImage ≅ (KatzMC.normalize W).directImage :=
      (directImage (k₀ := K) (l := 2) W.j).mapIso s.normalized.some.symm
    refine ⟨(S).card * (2 * (Module.finrank E (F.stalk z).carrier : ℝ)) +
      Module.finrank E (origin s.dualLine).carrier, fun n hn ↦ ?_⟩
    refine (compare_shift ht hF.1 hw z hn).trans (add_le_add le_rfl ?_)
    have eq : D.directImage.affineLineTraceFunction n =
        (KatzMC.normalize W).directImage.affineLineTraceFunction n :=
      funext fun x ↦ traceFunction_eq_of_iso e n _
    change ‖ι (∑ x, shift a n x * D.directImage.affineLineTraceFunction n x)‖ ≤ _
    rw [eq]
    refine reverse_bound hψ s.forward s.inverse ho hP hn
      (algebraMap K (galoisExtension K n) a) (vanishes_at_root (a := a) ?_ n)
    cases prev with
    | start =>
      have hk : 2 ≤ k := by omega
      have hy' : y ∉ Z ⟨1, hk⟩ := fun e ↦ hy ((hZ _).2 e)
      exact (first_finite hψ (nextMask_subset y hZ 0 hk) (hZ _).1
        (Finset.mem_insert_self _ _) hy' s.forward ho a).trans
          (ite_eq_left (Finset.mem_insert_of_mem ha))

/-- At the first output, twisting by a single first-mask root gives exactly the
first mask size in inertia invariants at infinity. -/
theorem infinity_first_singleton (p : Prefix ψ B hk Z y hy hZ 1 h F) (hψ : ψ ≠ 1)
    (ha : a ∈ Z ⟨1, hk⟩) (ht : {a} ⊆ S) :
    Module.finrank E (atInfinity (maskedDatum _ _ ht F (p.geometric hψ).1)).carrier =
      (Z ⟨1, hk⟩).card := by
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  let A := maskedDatum _ _ ht F (p.geometric hψ).1
  have hg : A.sheaf.IsGeometricallyIrreducible :=
    isGeometricallyIrreducible_maskTwistOnPunctured _ _ ht (p.geometric hψ)
  have hw : A.sheaf.IsPunctuallyPureOfWeight ι 0 :=
    isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ ht (p.pure hψ ι)
  obtain ⟨z, hz⟩ := p.rank
  have hr : 2 ≤ Module.finrank E (A.sheaf.stalk z).carrier :=
    (necklaceRank_ge_two B y hy Z hZ (by decide : 1 ≤ 1) h).trans_eq
      (hz.symm.trans (finrank_stalk_maskTwistOnPunctured _ _ _ _ z).symm)
  obtain ⟨C, hc⟩ := branch_bounded p hψ ha ht ι
  have he := infinity_of_bounded (D := A) hg hw
    (subsingleton_geometricCoinvariants_of_geometricallyIrreducible_of_two_le_finrank hg hr) hc
  exact_mod_cast neg_injective (he.symm.trans (branch_euler p hψ ha ht))

end Branch

section Leading

variable {K : Type u} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
  {D : LisseOnDenseOpen K 2} {ι : E →+* ℂ}

/-- A bound on the leading term of the affine sum detects a minimum rank at infinity. -/
theorem euler_le_infinity (hg : D.sheaf.IsGeometricallyIrreducible)
    (hw : D.sheaf.IsPunctuallyPureOfWeight ι 0)
    (hc : Subsingleton (D.sheaf.geometricCoinvariants D.lisse).carrier)
    {b : ℕ} {C : ℝ} (hb : ∀ n : ℕ, n ≠ 0 → ‖ι (∑ x, D.directImage.affineLineTraceFunction n x)‖ ≤
      b * Real.sqrt (Nat.card K : ℝ) ^ n + C) :
    -compactlySupportedEulerChar D.directImage ≤
      (b : ℤ) + Module.finrank E (atInfinity D).carrier := by
  obtain ⟨H, hH, he⟩ := complete_sum hg hw hc
  let R := Real.sqrt (Nat.card K : ℝ)
  have hR : 1 < R :=
    (Real.lt_sqrt zero_le_one).mpr (by rw [one_pow]; exact_mod_cast Finite.one_lt_card)
  have hr := zero_lt_one.trans hR
  have hz : Module.finrank E H.carrier ≤ b := by
    apply rank_le ι Nat.card_pos hH (inv_nonneg.mpr hr.le) (inv_lt_one_of_one_lt₀ hR)
      (C := C + Module.finrank E (atInfinity D).carrier) (m := 1)
    intro n hn
    have h := (weight_infinity hw).norm_map_trace_frobeniusEnd_pow_le n
    simp only [zero_div, Real.rpow_zero, one_pow, mul_one] at h
    rw [← Real.sqrt_eq_rpow, pow_one, inv_pow, add_mul, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero n hr.ne'), mul_one, one_mul, ← add_assoc]
    change ‖ι (tr H n)‖ ≤ _
    rw [← norm_neg (ι _), ← map_neg, ← he n hn, map_add]
    exact (norm_add_le _ _).trans (add_le_add (hb n hn) h)
  have hi := Series.trace (atInfinity D) (R := ⊤) (fun _ _ ↦ trivial)
  have hs := Series.trace H (R := ⊤) (fun _ _ ↦ trivial)
  have h := (((geometric_series D.directImage).add hi).add hs).eq_zero Series.zero (by
    intro n hn
    rw [affine_sum _ hn]
    exact add_eq_zero_iff_eq_neg.mpr (he n hn))
  rw [altTrace_zero, pow_zero, pow_zero, LinearMap.trace_one, LinearMap.trace_one] at h
  have hh : compactlySupportedEulerChar D.directImage +
      (Module.finrank E (atInfinity D).carrier : ℤ) + Module.finrank E H.carrier = 0 := by
    exact_mod_cast h
  omega

end Leading

section Cover

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {S T : Finset K} {y : K} {ψ : AddChar K E}

local notation "L" n:max => galoisExtension K n

private lemma cover_error (ht : T ⊆ S) (hy : y ∈ S) (hn : y ∉ T)
    (ι : E →+* ℂ) {n : ℕ} (h : n ≠ 0) :
    ‖ι (∑ x, (firstInput ht hy).directImage.affineLineTraceFunction n x)‖ ≤
      ‖ι (∑ x, mult (insert y T) n x)‖ + S.card * 2 := by
  let D := firstInput ht hy
  let U := insert y T
  have e (t : L n) : ι (mult U n t) = (mask (U.image (algebraMap K (L n))) t : ℂ) := by
    rw [mask, Finset.prod_image (algebraMap K (L n)).injective.injOn]
    simp only [mult, shift, signAt, map_prod, map_intCast, Complex.ofReal_prod,
      Complex.ofReal_intCast]
  obtain ⟨x, hx⟩ := (D.U ↘ Spec (.of K)).exists_mem_finitePoints
  let z : D.U.finitePoints := ⟨x, hx⟩
  have hr : Module.finrank E (D.sheaf.stalk z).carrier = 1 :=
    (finrank_stalk_maskTwistOnPunctured _ _ _ _ z).trans
      (finrank_stalk_shiftKummerOnPunctured K 2 S y hy z)
  rw [add_comm, ← sub_le_iff_le_add]
  refine (norm_sub_norm_le _ _).trans ?_
  rw [← map_sub, ← Finset.sum_sub_distrib, map_sum,
    ← Finset.sum_subset (Finset.subset_univ (S.image (algebraMap K (L n)))) (by
      intro t _ hv
      rw [map_sub, first_trace ht hy hn ι h t hv, e, sub_self])]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ (2 : ℝ)) ?_).trans ?_)
  · intro t _
    have h₁ := uniform D (first_pure ht hy ι) z n t
    rw [hr, Nat.cast_one] at h₁
    have h₂ : ‖ι (mult U n t)‖ ≤ 1 := by
      rw [e, Complex.norm_real, Real.norm_eq_abs]
      exact abs_mask_le_one _ _
    rw [map_sub]
    exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq one_add_one_eq_two)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_image_le) (by positivity)

omit [DecidableEq K] in
/-- An odd mask together with the separate initial shift has an unramified line
at infinity. The proof uses the genus bound over every extension. -/
theorem first_infinity_pos (hψ : ψ ≠ 1) (ht : T ⊆ S) (hy : y ∈ S) (hn : y ∉ T)
    (ht' : T.Nonempty) (ho : Odd T.card) {P : LisseOnDenseOpen K 2}
    (hp : (firstInput ht hy).IsFourierPartner ψ P)
    (hop : (gmOpen K : Set _) ⊆ Set.range P.j.base) :
    0 < Module.finrank E (atInfinity (firstInput ht hy)).carrier := by
  classical
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  obtain ⟨H, C, hH, hr, hb⟩ := cover_trace ι (Finset.insert_nonempty y T)
  have he := euler_le_infinity (D := firstInput ht hy) (first_geometric ht hy)
    (first_pure ht hy ι) (coinvariants hp) (b := Module.finrank E H.carrier)
    (C := C + S.card * 2) (by
      intro n h
      refine (cover_error ht hy hn ι h).trans ?_
      have hh : tnorm ι H n ≤ Module.finrank E H.carrier * Real.sqrt (Nat.card K : ℝ) ^ n := by
        simpa only [tnorm, ← Real.sqrt_eq_rpow] using
          hH.hasWeightsAtMost.norm_map_trace_frobeniusEnd_pow_le n
      have hi := (abs_le.mp (hb n h)).2
      linarith)
  rw [eulerChar_directImage_fourierPartner hp, (first_origins hψ ht ht' hy hn hp hop).1] at he
  rw [Finset.card_insert_of_notMem hn] at hr
  obtain ⟨b, hb⟩ := ho
  omega

end Cover

section Product

private lemma trivial_factor {G L V : Type*} [Group G] [AddCommGroup L] [Module E L]
    [AddCommGroup V] [Module E V] [FiniteDimensional E L] [FiniteDimensional E V]
    (χ : Representation E G L) (ρ : Representation E G V) (I : Subgroup G)
    (hL : Module.finrank E L = 1) (h : 0 < Module.finrank E (fixed χ I)) :
    Module.finrank E (fixed (χ.dual.linHom ρ) I) = Module.finrank E (fixed ρ I) := by
  have ht : fixed χ I = ⊤ := Submodule.eq_top_of_finrank_eq
    (le_antisymm (Submodule.finrank_le _) (by omega))
  have he (g : I) (x : Module.Dual E L) : χ.dual g x = x := by
    ext v
    change x (χ (g.val)⁻¹ v) = x v
    have hv : v ∈ fixed χ I := ht.symm ▸ Submodule.mem_top
    exact congrArg x (show χ (g.val)⁻¹ v = v from hv g⁻¹)
  let e : fixed (χ.dual.linHom ρ) I ≃ₗ[E] (Module.Dual E L →ₗ[E] fixed ρ I) :=
    { toFun := fun f ↦ f.val.codRestrict _ fun v g ↦ by
        change ρ g (f.val v) = f.val v
        rw [fixed_hom ρ χ.dual I f g v, he]
      invFun := fun f ↦ ⟨(fixed ρ I).subtype.comp f, fun g ↦ by
        ext v
        change ρ g (f (χ.dual (g.val)⁻¹ v)).val = (f v).val
        rw [show χ.dual (g.val)⁻¹ v = v from he g⁻¹ v]
        exact (f v).property g⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_linearMap, Subspace.dual_finrank_eq, hL, one_mul]

end Product

section Boundary

open Scheme Scheme.FiniteEtale ProEtale WeilGroup

variable {K : Type u} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
  {U C : Scheme.{u}} [U.Over (Spec (.of K))] [C.Over (Spec (.of K))]
  [IsCurve (C ↘ Spec (.of K))] [GeometricallyConnected (C ↘ Spec (.of K))]
  [ConnectedSpace C] [IsIntegral C] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
  [Smooth (C ↘ Spec (.of K))]
  [IsCurve (U ↘ Spec (.of K))] [GeometricallyConnected (U ↘ Spec (.of K))]
  [ConnectedSpace U] [Nonempty U] (j : U ⟶ C) [IsOpenImmersion j] [QuasiCompact j]
  [j.IsOver (Spec (.of K))]

private lemma product_rank (x : C.finitePoints) (hx : x.val ∉ Set.range j.base)
    (a : U.finitePoints) {L Y F : WeilSheaf K 2 U} (hL : L.IsLisse)
    (hY : Y.IsLisse) (hF : F.IsLisse)
    (hl : Module.finrank E ((L.tensorObj Y hL).stalk a).carrier = 1)
    (hy : 0 < Module.finrank E (((directImage j).obj (L.tensorObj Y hL)).stalk x).carrier) :
    Module.finrank E (((directImage j).obj (L.tensorObj (Y.tensorObj F hY) hL)).stalk x).carrier =
      Module.finrank E (((directImage j).obj F).stalk x).carrier := by
  have hjU : j ≫ C ↘ Spec (.of K) = U ↘ Spec (.of K) := comp_over j _
  have : SmoothOfRelativeDimension 1 (U ↘ Spec (.of K)) :=
    hjU ▸ (zero_add 1) ▸ (inferInstance : SmoothOfRelativeDimension (0 + 1) (j ≫ C ↘ Spec (.of K)))
  have : Smooth (U ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  have : Smooth (U ↘ Spec (.of K)).geometricFiberToAlgebraicClosure :=
    MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback _ _)
      (SmoothOfRelativeDimension.smooth 1 (U ↘ Spec (.of K)))
  have := IsRegular.of_smooth (U ↘ Spec (.of K)).geometricFiberToAlgebraicClosure
  have : ConnectedSpace (U ↘ Spec (.of K)).geometricFiber :=
    GeometricallyConnected.geometrically_connectedSpace (f := U ↘ Spec (.of K))
      (Scheme.specAlgebraicClosure K).hom (U ↘ Spec (.of K)).geometricFiberProj
      (U ↘ Spec (.of K)).geometricFiberToAlgebraicClosure (IsPullback.of_hasPullback _ _)
  obtain ⟨s⟩ := (U ↘ Spec (.of K)).nonempty_algebraicClosure_point
  obtain ⟨GU, _, _⟩ := exists_isFundamentalGroup s
  obtain ⟨GC, _, _⟩ := exists_isFundamentalGroup (s ≫ j)
  obtain ⟨e, I, Φ, dim, dual, tensor, real⟩ := simultaneous j s GU (Iso.refl _) GC x hx a
  let A := ObjectProperty.FullSubcategory (fun F : WeilSheaf K 2 U ↦ F.IsLisse)
  let l : A := ⟨L, hL⟩
  let f : A := ⟨F, hF⟩
  let y : A := ⟨Y, hY⟩
  let p : A := ⟨L.tensorObj Y hL, hL.tensorObj hY⟩
  let ρ := (e.functor.obj f).obj.ρ
  let χ := (e.functor.obj p).obj.ρ
  have := (e.functor.obj p).property.1
  have := (e.functor.obj f).property.1
  have hu := trivial_factor χ ρ I ((dim p).trans hl) (hy.trans_eq (real p).choose.finrank_eq)
  let d : A := ⟨Y.tensorObj F hY, hY.tensorObj hF⟩
  let t : A := ⟨L.tensorObj d.obj hL, hL.tensorObj d.property⟩
  have h := (real t).transport ((tensor l d).some.trans
    (((Representation.Equiv.refl _).tprodCongr (tensor y f).some).trans
      ((Representation.TensorProduct.assoc _ _ _).symm.trans
        (((tensor l y).some.symm.rTensor ρ).trans
          (Representation.Equiv.tprodEquivLinHomOfDual (Representation.Equiv.refl χ.dual))))))
  exact h.choose.finrank_eq.trans (hu.trans (real f).choose.finrank_eq.symm)

private lemma swap_rank (x : C.finitePoints) (hx : x.val ∉ Set.range j.base)
    (a : U.finitePoints) {L Y F : WeilSheaf K 2 U} (hL : L.IsLisse)
    (hY : Y.IsLisse) (hF : F.IsLisse) :
    Module.finrank E (((directImage j).obj (L.tensorObj (Y.tensorObj F hY) hL)).stalk x).carrier =
    Module.finrank E (((directImage j).obj (Y.tensorObj (L.tensorObj F hL) hY)).stalk
      x).carrier := by
  have hjU : j ≫ C ↘ Spec (.of K) = U ↘ Spec (.of K) := comp_over j _
  have : SmoothOfRelativeDimension 1 (U ↘ Spec (.of K)) :=
    hjU ▸ (zero_add 1) ▸ (inferInstance : SmoothOfRelativeDimension (0 + 1) (j ≫ C ↘ Spec (.of K)))
  have : Smooth (U ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  have : Smooth (U ↘ Spec (.of K)).geometricFiberToAlgebraicClosure :=
    MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback _ _)
      (SmoothOfRelativeDimension.smooth 1 (U ↘ Spec (.of K)))
  have := IsRegular.of_smooth (U ↘ Spec (.of K)).geometricFiberToAlgebraicClosure
  have : ConnectedSpace (U ↘ Spec (.of K)).geometricFiber :=
    GeometricallyConnected.geometrically_connectedSpace (f := U ↘ Spec (.of K))
      (Scheme.specAlgebraicClosure K).hom (U ↘ Spec (.of K)).geometricFiberProj
      (U ↘ Spec (.of K)).geometricFiberToAlgebraicClosure (IsPullback.of_hasPullback _ _)
  obtain ⟨s⟩ := (U ↘ Spec (.of K)).nonempty_algebraicClosure_point
  obtain ⟨GU, _, _⟩ := exists_isFundamentalGroup s
  obtain ⟨GC, _, _⟩ := exists_isFundamentalGroup (s ≫ j)
  obtain ⟨e, I, Φ, dim, _, tensor, real⟩ := simultaneous j s GU (Iso.refl _) GC x hx a
  let A := ObjectProperty.FullSubcategory (fun F : WeilSheaf K 2 U ↦ F.IsLisse)
  let l : A := ⟨L, hL⟩
  let f : A := ⟨F, hF⟩
  let y : A := ⟨Y, hY⟩
  let ρ := (e.functor.obj f).obj.ρ
  have e₁ (u v : A) :=
    (real _).transport ((tensor u ⟨v.obj.tensorObj F v.property,
      v.property.tensorObj hF⟩).some.trans
      (((Representation.Equiv.refl _).tprodCongr (tensor v f).some).trans
        (Representation.TensorProduct.assoc _ _ _).symm))
  have h := (e₁ l y).transport ((Representation.TensorProduct.comm
    (e.functor.obj l).obj.ρ (e.functor.obj y).obj.ρ).tprodCongr (Representation.Equiv.refl ρ))
  exact h.choose.finrank_eq.trans (e₁ y l).choose.finrank_eq.symm

end Boundary

section Odd

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {B T : Finset K} {y : K} {ψ : AddChar K E}
  {F : WeilSheaf K 2 (puncturedAffineLine K (insert y B))}

local notation "S" => insert y B
local notation "C" => ProjectiveLine (Spec (CommRingCat.of K))

omit [Fact (ringChar K ≠ 2)] [Fintype K] in
private lemma single_map (hy : y ∈ S) (ht : {y} ⊆ S) :
    maskToGm K S {y} ht = shiftToGm K S y hy := by
  apply gm_ext K
  · rw [comp_over, comp_over]
  rw [maskToGm_coord, shiftToGm_coord, ← polySection_maskPoly, maskPoly, Finset.prod_singleton]

private lemma product_pos (hψ : ψ ≠ 1) (hy : y ∉ B) (ht : T ⊆ B) (ht' : T.Nonempty)
    (ho : Odd T.card) :
    0 < Module.finrank E (atInfinity (firstInput (ht.trans (Finset.subset_insert y B))
      (Finset.mem_insert_self _ _))).carrier := by
  classical
  have p : Prefix ψ B le_rfl (fun _ ↦ T) y hy (fun _ ↦ ⟨ht', ht⟩) 0 le_rfl
      (shiftKummerOnPunctured K 2 S y (Finset.mem_insert_self _ _)) := .start
  obtain ⟨P, hop, hp, -⟩ := exists_opens p hψ
  exact first_infinity_pos hψ _ _ (fun e ↦ hy (ht e)) ht' ho hp hop

omit [Fact (ringChar K ≠ 2)] [Fintype K] in
private lemma outside_chart [Finite K] :
    (infinity K).val ∉ Set.range (puncturedAffineLineIncl K S ≫ chart K).base := by
  have h : (infinity K).val ∈ Set.range (ProjectiveLine.infinity (Spec (.of K))).base :=
    ⟨_, rfl⟩
  rw [ProjectiveLine.range_infinity] at h
  rintro ⟨x, hx⟩
  exact h ⟨(puncturedAffineLineIncl K S).base x, hx⟩

private lemma swap_infty (ht : T ⊆ B) (hF : F.IsLisse) (t : {y} ⊆ S) :
    Module.finrank E (atInfinity (maskedDatum _ _ t
      (maskTwistOnPunctured S T (ht.trans (Finset.subset_insert y B)) F)
        (isLisse_maskTwistOnPunctured _ _ _ hF))).carrier =
      Module.finrank E (atInfinity (maskedDatum S T (ht.trans (Finset.subset_insert y B))
      (maskTwistOnPunctured S {y} t F) (isLisse_maskTwistOnPunctured _ _ _ hF))).carrier := by
  let j := puncturedAffineLineIncl K S ≫ chart K
  have : GeometricallyConnected (C ↘ Spec (.of K)) :=
    GeometricallyConnected.of_geometricallyIrreducible _
  have := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of K))
  have : IsCurve (C ↘ Spec (.of K)) :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension (C ↘ Spec (.of K)) 1 }
  have : IsCurve (puncturedAffineLine K S ↘ Spec (.of K)) :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension
          (puncturedAffineLine K S ↘ Spec (.of K)) 1 }
  have : ConnectedSpace (puncturedAffineLine K S) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (puncturedAffineLine K S ↘ Spec (.of K))
  let m := ht.trans (Finset.subset_insert y B)
  obtain ⟨a, ha⟩ := (puncturedAffineLine K S ↘ Spec (.of K)).exists_mem_finitePoints
  let z : (puncturedAffineLine K S).finitePoints := ⟨a, ha⟩
  exact swap_rank j (infinity K) outside_chart z
    (isLisse_maskKummerOnPunctured K 2 S {y} t) (isLisse_maskKummerOnPunctured K 2 S T m) hF

private lemma odd_inner (hψ : ψ ≠ 1) (hy : y ∉ B) (ht : T ⊆ B) (ht' : T.Nonempty)
    (ho : Odd T.card) (hF : F.IsLisse) (t : {y} ⊆ S) :
    Module.finrank E (atInfinity (maskedDatum S T (ht.trans (Finset.subset_insert y B))
      (maskTwistOnPunctured S {y} t F) (isLisse_maskTwistOnPunctured _ _ _ hF))).carrier =
      Module.finrank E (atInfinity (puncturedDatum _ F hF)).carrier := by
  let j := puncturedAffineLineIncl K S ≫ chart K
  have : GeometricallyConnected (C ↘ Spec (.of K)) :=
    GeometricallyConnected.of_geometricallyIrreducible _
  have := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of K))
  have : IsCurve (C ↘ Spec (.of K)) :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension (C ↘ Spec (.of K)) 1 }
  have : IsCurve (puncturedAffineLine K S ↘ Spec (.of K)) :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension
          (puncturedAffineLine K S ↘ Spec (.of K)) 1 }
  have : ConnectedSpace (puncturedAffineLine K S) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (puncturedAffineLine K S ↘ Spec (.of K))
  let m := ht.trans (Finset.subset_insert y B)
  let v := Finset.mem_insert_self y B
  obtain ⟨a, ha⟩ := (puncturedAffineLine K S ↘ Spec (.of K)).exists_mem_finitePoints
  let z : (puncturedAffineLine K S).finitePoints := ⟨a, ha⟩
  have hz : Module.finrank E ((firstInput m v).sheaf.stalk z).carrier = 1 :=
    (finrank_stalk_maskTwistOnPunctured _ _ _ _ z).trans
      (finrank_stalk_shiftKummerOnPunctured K 2 S y v z)
  have he := product_rank j (infinity K) outside_chart z
    (isLisse_maskKummerOnPunctured K 2 S T m) (isLisse_shiftKummerOnPunctured K 2 S y v)
    hF hz (product_pos hψ hy ht ht' ho)
  have e : maskTwistOnPunctured S {y} t F = KatzMC.kummerTwist (shiftToGm K S y v) F := by
    have aux (f g : puncturedAffineLine K S ⟶ gmScheme K)
        [f.IsOver (Spec (.of K))] [g.IsOver (Spec (.of K))] (eq : f = g) :
        KatzMC.kummerTwist f F = KatzMC.kummerTwist g F := by subst g; rfl
    exact aux _ _ (single_map v t)
  have hd := isLisse_maskTwistOnPunctured S {y} t hF
  have hd' := KatzMC.isLisse_kummerTwist (shiftToGm K S y v) hF
  have ee : maskedDatum S T m (maskTwistOnPunctured S {y} t F) hd =
      maskedDatum S T m (KatzMC.kummerTwist (shiftToGm K S y v) F) hd' := by
    congr 1
  rw [ee]
  exact he

/-- An odd mask paired with the separate shift preserves the inertia rank at infinity. -/
theorem odd_pair (hψ : ψ ≠ 1) (hy : y ∉ B) (ht : T ⊆ B) (ht' : T.Nonempty)
    (ho : Odd T.card) (hF : F.IsLisse) (t : {y} ⊆ S) :
    Module.finrank E (atInfinity (maskedDatum _ _ t
      (maskTwistOnPunctured S T (ht.trans (Finset.subset_insert y B)) F)
        (isLisse_maskTwistOnPunctured _ _ _ hF))).carrier =
      Module.finrank E (atInfinity (puncturedDatum _ F hF)).carrier := by
  exact (swap_infty ht hF t).trans (odd_inner hψ hy ht ht' ho hF t)

private lemma odd_single (hψ : ψ ≠ 1) (hy : y ∉ B) (ht : T ⊆ B) (ht' : T.Nonempty)
    (ho : Odd T.card) (hF : F.IsLisse) (t : {y} ⊆ S) :
    Module.finrank E (atInfinity (maskedDatum S T (ht.trans (Finset.subset_insert y B))
      F hF)).carrier = Module.finrank E (atInfinity (maskedDatum S {y} t F hF)).carrier := by
  let m := ht.trans (Finset.subset_insert y B)
  let D := maskTwistOnPunctured S {y} t F
  let hd := isLisse_maskTwistOnPunctured S {y} t hF
  let A := maskedDatum S T m (maskTwistOnPunctured S {y} t D)
    (isLisse_maskTwistOnPunctured _ _ _ hd)
  let L := isLisse_maskKummerOnPunctured K 2 S T m
  have e : A.sheaf ≅ (maskedDatum S T m F hF).sheaf :=
    tensorObjIsoOfIso (Iso.refl _) (KatzMC.kummerTwist_involutive (maskToGm K S {y} t) F).some L L
  have v : completion A ≅ completion (maskedDatum S T m F hF) :=
    (directImage (k₀ := K) (l := 2) (puncturedAffineLineIncl K S ≫ chart K)).mapIso e
  exact (nonempty_equiv_stalk_of_iso v.symm (infinity K)).some.toLinearEquiv.finrank_eq.trans
    (odd_inner hψ hy ht ht' ho hd t)

end Odd

section Forward

variable {K : Type u} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
  {D P W : LisseOnDenseOpen K 2} {ψ : AddChar K E} {ι : E →+* ℂ}

local notation "L" n:max => galoisExtension K n

private lemma forward_bound (hψ : ψ ≠ 1) (hp : D.IsFourierPartner ψ P)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ W)
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base)
    (hw : W.sheaf.IsPunctuallyPureOfWeight ι 2)
    (hv : P.sheaf.IsPunctuallyPureOfWeight ι 1) (a : K) {n : ℕ} (hn : n ≠ 0) :
    ‖ι (∑ t, shift a n t * D.directImage.affineLineTraceFunction n t)‖ ≤
      Module.finrank E (W.directImage.stalk (linePoint a)).carrier *
        Real.sqrt (Nat.card K : ℝ) ^ n +
      Module.finrank E (P.kummerTwist.directImage.stalk (affineLine.origin K)).carrier := by
  let x := algebraMap K (L n) a
  let R := Real.sqrt (Nat.card K : ℝ)
  have hk : ringChar (L n) ≠ 2 := by rw [← Algebra.ringChar_eq K]; exact Fact.out
  have hg := norm_quadGaussSum hk (inv_ne_one.mpr (AddChar.compTrace_ne_one hψ)) ι
  rw [← Nat.card_eq_fintype_card, nat_card_galoisExtension K n hn, Nat.cast_pow,
    sqrt_power (by positivity)] at hg
  have hw' := norm_map_traceFunction_le (W.hasWeightsAtMost_directImage hw.hasWeightsAtMost)
    n ((AffineSpace.fieldPointsEquiv K _).symm x)
  dsimp only [x] at hw'
  rw [point_eq, div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one] at hw'
  have hv' := norm_map_traceFunction_le (P.kummerTwist.hasWeightsAtMost_directImage
    (KatzMC.isPunctuallyPureOfWeight_kummerTwist_sheaf P hv).hasWeightsAtMost)
      n ((AffineSpace.fieldPointsEquiv K (L n)).symm 0)
  rw [zero_point, ← Real.sqrt_eq_rpow] at hv'
  have eq : W.directImage.affineLineTraceFunction n x +
      P.kummerTwist.directImage.affineLineTraceFunction n 0 =
      quadGaussSum (ψ.compTrace (L n))⁻¹ * ((quadraticChar (L n) (-1) : E) *
        ∑ t, shift a n t * D.directImage.affineLineTraceFunction n t) := by
    rw [KatzMC.affineLineTraceFunction_middleConvolution_eq_sub hp hi hn,
      fourierTransform_mul_quadraticChar_fourierTransform_galoisExtension Fact.out,
      gm_correction ho _ hn, sub_add_cancel]
    apply congrArg (quadGaussSum (ψ.compTrace (L n))⁻¹ * ·)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [show x - t = -1 * (t - x) by ring, map_mul (quadraticChar (L n)), Int.cast_mul]
    unfold shift signAt
    dsimp only [x]
    ring
  have hχ : ‖ι (quadraticChar (L n) (-1) : E)‖ = 1 := by
    rcases quadraticChar_isQuadratic (L n) (-1) with h | h | h
    · exact (neg_ne_zero.mpr one_ne_zero (quadraticChar_eq_zero_iff.mp h)).elim
    · simp [h]
    · simp [h]
  have hr : 0 < R := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)
  apply (mul_le_mul_iff_left₀ (pow_pos hr n)).mp
  rw [mul_comm _ (R ^ n), show R ^ n = _ from hg.symm,
    ← one_mul (‖ι (∑ t, shift a n t * D.directImage.affineLineTraceFunction n t)‖),
    ← hχ, ← norm_mul, ← map_mul, ← norm_mul, ← map_mul, ← eq, map_add, hg, add_mul]
  refine (norm_add_le _ _).trans ((add_le_add hw' hv').trans_eq ?_)
  rw [mul_assoc, ← mul_pow, Real.mul_self_sqrt (by positivity)]
  rfl

end Forward

section Anchor

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {B T : Finset K} {y : K} {hy : y ∉ B} {k : ℕ} {hk : 2 ≤ k} {Z : Fin k → Finset K}
  {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B} {ψ : AddChar K E}
  {h : 3 ≤ k} {F : WeilSheaf K 2 (puncturedAffineLine K (insert y B))}

local notation "S" => insert y B

omit [DecidableEq K] in
private lemma other_point (hψ : ψ ≠ 1) {U : Finset K} {b : K} (hb : b ∈ U)
    (hm : b ≠ y) (t : {y} ⊆ U) {G : WeilSheaf K 2 (puncturedAffineLine K U)}
    (hG : G.IsLisse) (w : (puncturedAffineLine K U).finitePoints)
    (hd : Module.finrank E ((puncturedDatum U G hG).directImage.stalk (linePoint y)).carrier +
      1 = Module.finrank E (G.stalk w).carrier)
    {ι : E →+* ℂ} (hw : G.IsPunctuallyPureOfWeight ι 0)
    (hn : ¬ ((puncturedDatum U G hG).directImage.stalk (linePoint y)).IsPureOfWeight
      ι (Nat.card K) 0) :
    rationalStalkRank (maskedDatum U _ t G hG).directImage y = 0 := by
  classical
  obtain ⟨V, hv, he⟩ : ∃ V : Finset K, b ∉ V ∧ U = insert b V :=
    ⟨U.erase b, Finset.notMem_erase _ _, (Finset.insert_erase hb).symm⟩
  subst U
  have ht : {y} ⊆ V := Finset.singleton_subset_iff.mpr
    ((Finset.mem_insert.mp (Finset.singleton_subset_iff.mp t)).resolve_left hm.symm)
  have hu := (mask_compare hψ hv ht (Finset.mem_singleton_self _) hG w).1
  have hl := mt (saturated_mask hψ hv ht (Finset.mem_singleton_self _) hG hw w) hn
  rw [point_rank]
  omega

private lemma anchor_zero (p : Prefix ψ B hk Z y hy hZ 1 h F) (hψ : ψ ≠ 1)
    (ht : T ⊆ B) (ht' : T.Nonempty) (t : {y} ⊆ S) :
    rationalStalkRank (maskedDatum _ _ t
      (maskTwistOnPunctured S T (ht.trans (Finset.subset_insert y B)) F)
        (isLisse_maskTwistOnPunctured _ _ _ (p.geometric hψ).1)).directImage y = 0 := by
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  obtain ⟨b, hb⟩ := ht'
  obtain ⟨w, hw⟩ := p.rank
  have hd := first_drop p hψ y
  rw [point_rank, ite_eq_left (Finset.mem_insert_self _ _), zero_add, ← hw] at hd
  have hz := other_point hψ (Finset.mem_insert_of_mem (ht hb))
    (show b ≠ y from fun e ↦ hy (e ▸ ht hb)) t (p.geometric hψ).1 w hd
    (p.pure hψ ι) (impure_one p hψ (Finset.mem_insert_self _ _) ι)
  let m := ht.trans (Finset.subset_insert y B)
  have he := outside_mask m ⟨b, hb⟩
    (isLisse_maskTwistOnPunctured _ _ t (p.geometric hψ).1)
    (show y ∉ T from fun h ↦ hy (ht h))
  rw [point_rank] at hz
  rw [point_rank, point_rank] at he
  rw [point_rank]
  have : SmoothOfRelativeDimension 1 (affineLine K ↘ Spec (.of K)) := by
    simpa using AffineSpace.smoothOfRelativeDimension_over PUnit.{u + 1} (Spec (.of K))
  have := SmoothOfRelativeDimension.smooth 1 (affineLine K ↘ Spec (.of K))
  have : GeometricallyConnected (affineLine K ↘ Spec (.of K)) :=
    GeometricallyConnected.of_geometricallyIrreducible _
  have : IsCurve (affineLine K ↘ Spec (.of K)) :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension
          (affineLine K ↘ Spec (.of K)) 1 }
  have : IsCurve (puncturedAffineLine K S ↘ Spec (.of K)) :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension
          (puncturedAffineLine K S ↘ Spec (.of K)) 1 }
  have : ConnectedSpace (puncturedAffineLine K S) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (puncturedAffineLine K S ↘ Spec (.of K))
  exact (swap_rank (puncturedAffineLineIncl K S) (linePoint y)
    (missing (Finset.mem_insert_self _ _)) w (isLisse_maskKummerOnPunctured K 2 S {y} t)
    (isLisse_maskKummerOnPunctured K 2 S T m) (p.geometric hψ).1).trans (he.trans hz)

end Anchor

section Upper

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {S : Finset K} {y : K} {ψ : AddChar K E} {P W : LisseOnDenseOpen K 2}
  {F : WeilSheaf K 2 (puncturedAffineLine K S)}

omit [DecidableEq K] in
private lemma euler_change (t : {y} ⊆ S) (hF : F.IsLisse) (he : RegularExpansion S F) :
    let A := maskedDatum _ _ t F hF
    let D := puncturedDatum _ F hF
    compactlySupportedEulerChar A.directImage - rationalStalkRank A.directImage y =
      compactlySupportedEulerChar D.directImage - rationalStalkRank D.directImage y := by
  classical
  intro A D
  have ha : compactlySupportedEulerChar A.sheaf =
      compactlySupportedEulerChar A.directImage -
        ∑ b ∈ S, (rationalStalkRank A.directImage b : ℤ) :=
    compactlySupportedEulerChar_puncturedAffineLine A.sheaf
  have hd : compactlySupportedEulerChar D.sheaf =
      compactlySupportedEulerChar D.directImage -
        ∑ b ∈ S, (rationalStalkRank D.directImage b : ℤ) :=
    compactlySupportedEulerChar_puncturedAffineLine D.sheaf
  have eq := ha.symm.trans ((he.masked t).2.trans hd)
  have hy := Finset.singleton_subset_iff.mp t
  rw [← Finset.add_sum_erase S _ hy, ← Finset.add_sum_erase S
    (fun b ↦ (rationalStalkRank D.directImage b : ℤ)) hy,
    Finset.sum_congr (s₁ := S.erase y) rfl (g := fun b ↦ (rationalStalkRank D.directImage b : ℤ))
      (fun b hb ↦ congrArg Nat.cast (outside_mask t (Finset.singleton_nonempty _) hF
        (by simpa using (Finset.mem_erase.mp hb).1)))] at eq
  omega

omit [DecidableEq K] in
private lemma leading_bound (hψ : ψ ≠ 1) (t : {y} ⊆ S) (hF : F.IsGeometricallyIrreducible)
    (z : (puncturedAffineLine K S).finitePoints) (hr : 2 ≤ Module.finrank E (F.stalk z).carrier)
    {ι : E →+* ℂ} (hw : F.IsPunctuallyPureOfWeight ι 0)
    (hp : (puncturedDatum S F hF.1).IsFourierPartner ψ P)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ W)
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base) :
    let A := maskedDatum _ _ t F hF.1
    (-compactlySupportedEulerChar A.directImage) ≤
      (Module.finrank E (W.directImage.stalk (linePoint y)).carrier : ℤ) +
        Module.finrank E (atInfinity A).carrier := by
  intro A
  let D := puncturedDatum S F hF.1
  have hg : A.sheaf.IsGeometricallyIrreducible :=
    isGeometricallyIrreducible_maskTwistOnPunctured _ _ t hF
  have hw' : A.sheaf.IsPunctuallyPureOfWeight ι 0 :=
    isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ t hw
  have hr' : 2 ≤ Module.finrank E (A.sheaf.stalk z).carrier :=
    hr.trans_eq (finrank_stalk_maskTwistOnPunctured _ _ _ _ z).symm
  have hP := pure_fourierPartner (D := D) hψ
    (isIrreducibleLisse_of_geometricallyIrreducible hF) hw hp
  have hW := pure_fourierPartner (inv_ne_one.mpr hψ)
    (isIrreducibleLisse_of_geometricallyIrreducible (isGeometricallyIrreducible_kummerTwist_sheaf
      (isGeometricallyIrreducible_fourierPartner (D := D) hψ hF hp)))
    (KatzMC.isPunctuallyPureOfWeight_kummerTwist_sheaf P hP) hi
  norm_num at hP hW
  refine euler_le_infinity (D := A) hg hw'
    (subsingleton_geometricCoinvariants_of_geometricallyIrreducible_of_two_le_finrank hg hr')
    (C := S.card * (2 * (Module.finrank E (F.stalk z).carrier : ℝ)) +
      Module.finrank E (origin P.kummerTwist).carrier) ?_
  intro n hn
  refine (compare_shift t hF.1 hw z hn).trans ?_
  rw [add_left_comm (_ * Real.sqrt _ ^ n)]
  exact add_le_add le_rfl (forward_bound hψ hp hi ho hW hP y hn)

end Upper

section Switch

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {B T : Finset K} {y : K} {hy : y ∉ B} {k : ℕ} {hk : 2 ≤ k} {Z : Fin k → Finset K}
  {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B} {ψ : AddChar K E}
  {j : ℕ} {hj : j + 2 ≤ k} {F : WeilSheaf K 2 (puncturedAffineLine K (insert y B))}
  {P W : LisseOnDenseOpen K 2}

local notation "S" => insert y B

/-- A one-sided comparison at any rational puncture. The two possible sources
of a lower-weight term in the convolution sum are the extra root and infinity. -/
theorem twisted_le_switch (p : Prefix ψ B hk Z y hy hZ j hj F) (hψ : ψ ≠ 1)
    (hj' : 1 ≤ j) (ht : T ⊆ S)
    (hp : (maskedDatum _ T ht F (p.geometric hψ).1).IsFourierPartner ψ P)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ W)
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base) {a : K} (t : {a} ⊆ S) :
    let A := maskedDatum _ _ t (maskTwistOnPunctured S T ht F)
      (isLisse_maskTwistOnPunctured _ _ _ (p.geometric hψ).1)
    Module.finrank E (origin P.kummerTwist).carrier ≤
      rationalStalkRank A.directImage a + Module.finrank E (atInfinity A).carrier := by
  intro A
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  obtain ⟨z, hz⟩ := p.rank
  let D := maskedDatum _ T ht F (p.geometric hψ).1
  have hg : D.sheaf.IsGeometricallyIrreducible :=
    isGeometricallyIrreducible_maskTwistOnPunctured _ _ ht (p.geometric hψ)
  have hw : D.sheaf.IsPunctuallyPureOfWeight ι 0 :=
    isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ ht (p.pure hψ ι)
  have hr : 2 ≤ Module.finrank E (D.sheaf.stalk z).carrier :=
    (necklaceRank_ge_two B y hy Z hZ hj' hj).trans_eq
      (hz.symm.trans (finrank_stalk_maskTwistOnPunctured _ _ _ _ z).symm)
  have hl : -compactlySupportedEulerChar A.directImage ≤
      (Module.finrank E (W.directImage.stalk (linePoint a)).carrier : ℤ) +
        Module.finrank E (atInfinity A).carrier :=
    leading_bound hψ t hg z hr hw hp hi ho
  have he : compactlySupportedEulerChar A.directImage - rationalStalkRank A.directImage a =
      compactlySupportedEulerChar D.directImage - rationalStalkRank D.directImage a :=
    euler_change t hg.1 (p.expansion.masked ht).1
  rw [eulerChar_directImage_fourierPartner (D := D) hp, point_rank D.directImage] at he
  have hb := p.stalk_balance hψ ht hp hi ho (linePoint a)
  rw [correctionRank_eq_finrank_origin ho] at hb
  unfold origin
  unfold D at he
  omega

private lemma odd_zero {h : 3 ≤ k} (p : Prefix ψ B hk Z y hy hZ 1 h F)
    (hψ : ψ ≠ 1) (ht : T ⊆ B) (ht' : T.Nonempty) (hod : Odd T.card)
    (hp : (maskedDatum _ _ (ht.trans (Finset.subset_insert y B))
      F (p.geometric hψ).1).IsFourierPartner ψ P)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ W)
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base) :
    Module.finrank E (origin P.kummerTwist).carrier = 0 := by
  have t : {y} ⊆ S := Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
  have hu := twisted_le_switch p hψ le_rfl (ht.trans (Finset.subset_insert y B)) hp hi ho t
  dsimp only at hu
  rw [anchor_zero p hψ ht ht' t, odd_pair hψ hy ht ht' hod (p.geometric hψ).1 t,
    infinity_first_output p hψ, zero_add] at hu
  exact Nat.eq_zero_of_le_zero hu

/-- The twisted origin vanishes at the second transform for every odd second mask,
including repeated roots. -/
theorem twisted_origin_one_odd {h : 3 ≤ k} (p : Prefix ψ B hk Z y hy hZ 1 h F)
    (hψ : ψ ≠ 1)
    (hp : (maskedDatum _ _ (nextMask_subset y hZ 1 h) F (p.geometric hψ).1).IsFourierPartner ψ P)
    (hod : Odd (Z ⟨2, h⟩).card) :
    Module.finrank E (origin P.kummerTwist).carrier = 0 := by
  obtain ⟨Q, ho, hq, G, hg, hi⟩ := exists_opens p hψ
  obtain ⟨e⟩ := partner_iso hp hq
  obtain ⟨u⟩ := twist_iso e ho
  exact (nonempty_equiv_stalk_of_iso u _).some.toLinearEquiv.finrank_eq.trans
    (odd_zero p hψ (hZ _).2 (hZ _).1 hod hq hi ho)

end Switch

section Four

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {ψ : AddChar K E}

/-- Length four when the second mask has odd cardinality. -/
theorem nonempty_necklaceKatzChain_four_of_odd (hψ : ψ ≠ 1)
    (B : Finset K) (Z : Fin 4 → Finset K) (y : K) (hy : y ∉ B)
    (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B) (hod : Odd (Z 2).card) :
    Nonempty (NecklaceKatzChain ψ B (by decide) Z y hy hZ) := by
  apply nonempty_necklaceKatzChain_of_local (hψ := hψ)
  intro j hj G p _ _
  have h : j = 0 ∨ j = 1 := by omega
  rcases h with rfl | rfl
  · exact localPresentation_zero p hψ
  obtain ⟨P, _, hp, _⟩ := exists_opens p hψ
  apply (localPresentation_one_iff_twisted p hψ hp).mpr
  exact (twisted_origin_one_odd p hψ hp hod).trans (ite_eq_left hod).symm

end Four

open TameEulerChar

section Model

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {S T : Finset K} {y : K} {ψ : AddChar K E} {P W : LisseOnDenseOpen K 2}

local notation "L" n:max => galoisExtension K n
local notation "R" n:max => Real.sqrt (Nat.card K : ℝ) ^ n

omit [DecidableEq K] [Fintype K] in
private lemma trace_recover [Finite K] {X Y : Scheme.{u}}
    [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
    [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of K))]
    [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    (j : X ⟶ affineLine K) [IsOpenImmersion j] [QuasiCompact j] [j.IsOver (Spec (.of K))]
    (i : Y ⟶ affineLine K) [IsOpenImmersion i] [QuasiCompact i] [i.IsOver (Spec (.of K))]
    (k : X ⟶ Y) [IsOpenImmersion k] [QuasiCompact k] [k.IsOver (Spec (.of K))]
    (hd : Dense (Set.range k.base)) (he : k ≫ i = j) {G : WeilSheaf K 2 Y}
    {F : WeilSheaf K 2 X} (hg : G.IsLisse) (e : (upperStar k).obj G ≅ F)
    (n : ℕ) (x : L n) :
    ((directImage j).obj F).affineLineTraceFunction n x =
      ((directImage i).obj G).affineLineTraceFunction n x := by
  obtain ⟨v⟩ := recover j i k hd he hg e
  exact traceFunction_eq_of_iso v.symm n _

omit [DecidableEq K] [Fact (ringChar K ≠ 2)] [Fintype K] in
private lemma inclusion_dense [Finite K] {U : Finset K} (hu : U ⊆ S) :
    Dense (Set.range (punctureInclusion hu).base) := by
  let f := punctureInclusion hu
  have hs : SmoothOfRelativeDimension 1 (puncturedAffineLine K U ↘ Spec (.of K)) :=
    inferInstance
  have := SmoothOfRelativeDimension.smooth 1 (puncturedAffineLine K U ↘ Spec (.of K))
  have := GeometricallyIrreducible.of_smooth_of_geometricallyConnected
    (puncturedAffineLine K U ↘ Spec (.of K))
  have : IrreducibleSpace (puncturedAffineLine K U) :=
    GeometricallyIrreducible.irreducibleSpace_of_subsingleton
      (f := puncturedAffineLine K U ↘ Spec (.of K))
  have hd := f.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)
  exact hd

omit [DecidableEq K] in
private lemma restrict_values {U : Finset K} (hu : U ⊆ S)
    {G : WeilSheaf K 2 (puncturedAffineLine K U)}
    {F : WeilSheaf K 2 (puncturedAffineLine K S)}
    (hg : G.IsLisse) (hf : F.IsLisse) (e : (upperStar (punctureInclusion hu)).obj G ≅ F)
    (n : ℕ) (x : L n) :
    (puncturedDatum S F hf).directImage.affineLineTraceFunction n x =
      (puncturedDatum U G hg).directImage.affineLineTraceFunction n x := by
  have hf' : (puncturedDatum S F hf).directImage =
      (directImage (puncturedAffineLineIncl K S)).obj F := rfl
  have hg' : (puncturedDatum U G hg).directImage =
      (directImage (puncturedAffineLineIncl K U)).obj G := rfl
  rw [hf', hg']
  exact @trace_recover K _ _ _ (puncturedAffineLine K S) (puncturedAffineLine K U)
    _ _ (inferInstance)
    _ (puncturedAffineLineIncl K S) _ _ _
    (puncturedAffineLineIncl K U) _ _ _ (punctureInclusion hu) _ _ _ (inclusion_dense hu)
    (punctureInclusion_comp hu) G F hg e n x

private lemma first_values (hψ : ψ ≠ 1) (ht : T ⊆ S) (hy : y ∈ S) (hn : y ∉ T)
    (ht' : T.Nonempty) (hp : (firstInput ht hy).IsFourierPartner ψ P)
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base) {n : ℕ} (h : n ≠ 0) :
    (firstInput ht hy).directImage.affineLineTraceFunction n = mult (insert y T) n := by
  let U := insert y T
  have hu : U ⊆ S := Finset.insert_subset hy ht
  have hv : T ⊆ U := Finset.subset_insert _ _
  have hw := Finset.mem_insert_self y T
  have hj := restrict_values hu
    (G := maskTwistOnPunctured U T hv (shiftKummerOnPunctured K 2 U y hw))
    (F := maskTwistOnPunctured S T ht (shiftKummerOnPunctured K 2 S y hy))
    (isLisse_maskTwistOnPunctured _ _ _ (isLisse_shiftKummerOnPunctured K 2 U y hw))
    (isLisse_maskTwistOnPunctured _ _ _ (isLisse_shiftKummerOnPunctured K 2 S y hy))
    (first_restrict hu hv hw).some
  funext x
  by_cases hx : x ∈ U.image (algebraMap K (L n))
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
    rw [mult_bad (S := insert y T) (x := algebraMap K (L n) b) (fun g ↦ g b hb rfl)]
    exact vanishes_at_root (D := firstInput ht hy)
      ((first_finite hψ ht ht' hy hn hp ho b).trans (ite_eq_left hb)) _
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  apply ι.injective
  have he : (firstInput ht hy).directImage.affineLineTraceFunction n x =
      (firstInput hv hw).directImage.affineLineTraceFunction n x := hj n x
  rw [he, first_trace hv hw hn ι h x hx, mask,
    Finset.prod_image (algebraMap K (L n)).injective.injOn]
  simp only [mult, shift, signAt, map_prod, map_intCast, Complex.ofReal_prod,
    Complex.ofReal_intCast]

private def Model {K : Type u} [Field K] [Finite K]
    (ι : E →+* ℂ) (U : Finset K) (f : Family K) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 → ∃ g c : E, ‖ι g‖ = Real.sqrt (Nat.card K : ℝ) ^ n ∧ ‖ι c‖ ≤ C ∧
    ∀ x, g * f n x = conv (mult U) n x - c

private lemma model_normalized (hψ : ψ ≠ 1) (ht : T ⊆ S) (hy : y ∈ S) (hn : y ∉ T)
    (ht' : T.Nonempty) (hp : (firstInput ht hy).IsFourierPartner ψ P)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ W)
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base) (ι : E →+* ℂ) :
    Model ι (insert y T) (KatzMC.normalize W).directImage.affineLineTraceFunction := by
  let Q := P.kummerTwist
  have hw := pure_fourierPartner hψ
    (isIrreducibleLisse_of_geometricallyIrreducible (first_geometric ht hy))
    (first_pure ht hy ι) hp
  rw [zero_add] at hw
  refine ⟨Module.finrank E (Q.directImage.stalk (affineLine.origin K)).carrier, fun n h ↦ ?_⟩
  let G := quadGaussSum (ψ.compTrace (L n))⁻¹
  have hk : ringChar (L n) ≠ 2 := by rw [← Algebra.ringChar_eq K]; exact Fact.out
  have hg := norm_quadGaussSum hk (inv_ne_one.mpr (AddChar.compTrace_ne_one hψ)) ι
  rw [← Nat.card_eq_fintype_card, nat_card_galoisExtension K n h, Nat.cast_pow,
    sqrt_power (by positivity)] at hg
  have hr : 0 < R n := pow_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)) _
  have hg' : G ≠ 0 := (map_ne_zero ι).mp (norm_pos_iff.mp (hg.symm ▸ hr))
  have hb := norm_map_traceFunction_le (Q.hasWeightsAtMost_directImage
    (KatzMC.isPunctuallyPureOfWeight_kummerTwist_sheaf P hw).hasWeightsAtMost)
      n ((AffineSpace.fieldPointsEquiv K (L n)).symm 0)
  rw [zero_point, ← Real.sqrt_eq_rpow] at hb
  refine ⟨(Nat.card K : E) ^ n / G, Q.directImage.affineLineTraceFunction n 0 / G, ?_, ?_, ?_⟩
  · rw [map_div₀, norm_div, map_pow, map_natCast, norm_pow, Complex.norm_natCast, hg,
      div_eq_iff hr.ne', ← mul_pow, Real.mul_self_sqrt (by positivity)]
  · rw [map_div₀, norm_div, hg, div_le_iff₀ hr]
    exact hb
  intro x
  rw [KatzMC.affineLineTraceFunction_normalize,
    KatzMC.affineLineTraceFunction_middleConvolution_eq_sub hp hi h,
    fourierTransform_mul_quadraticChar_fourierTransform_galoisExtension Fact.out,
    gm_correction ho _ h, first_values hψ ht hy hn ht' hp ho h]
  change _ * (_ * (G * conv (mult (insert y T)) n x -
    Q.directImage.affineLineTraceFunction n 0)) = _
  have hq : (Nat.card K : E) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  field_simp
  rw [← mul_pow, one_div, mul_inv_cancel₀ hq, one_pow, one_mul]

end Model

section Extend

variable {K : Type u} [Field K] [Finite K] {ι : E →+* ℂ}
  {U : Finset K} {f : ∀ n, galoisExtension K n → E}

local notation "L" n:max => galoisExtension K n
local notation "R" n:max => Real.sqrt (Nat.card K : ℝ) ^ n

private lemma model_transfer (hf : Model ι U f) {d : ℕ} (hd : d ≠ 0)
    (e : ∀ n : ℕ, n ≠ 0 → L(d * n) ≃+* galoisExtension (L d) n)
    (he : ∀ n hn (t : K), e n hn (algebraMap K _ t) =
      algebraMap (L d) _ (algebraMap K (L d) t)) :
    Model ι (U.image (algebraMap K (L d)))
      (fun n x ↦ if hn : n ≠ 0 then f (d * n) ((e n hn).symm x) else 0) := by
  obtain ⟨C, h⟩ := hf
  refine ⟨C, fun n hn ↦ ?_⟩
  obtain ⟨g, c, hg, hc, heq⟩ := h (d * n) (mul_ne_zero hd hn)
  refine ⟨g, c, ?_, hc, fun x ↦ ?_⟩
  · rw [hg, nat_card_galoisExtension K d hd, Nat.cast_pow, sqrt_power (by positivity), pow_mul]
  dsimp only
  rw [dite_eq_left hn, heq, sub_left_inj]
  unfold conv
  refine Fintype.sum_equiv (e n hn).toEquiv _ _ fun t ↦ ?_
  change _ = mult _ n (e n hn t) * signAt (x - e n hn t)
  rw [mult, mult, Finset.prod_image (algebraMap K (L d)).injective.injOn,
    ← RingEquiv.apply_symm_apply (e n hn) x, ← map_sub, sign_equiv,
    RingEquiv.symm_apply_apply]
  congr 1
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  rw [shift, shift, ← he n hn, ← map_sub, sign_equiv]

private def weighted (T : Finset K) (f : ∀ n, galoisExtension K n → E) (n : ℕ) :=
  ∑ x, mult T n x * f n x

private lemma model_approx [Fact (ringChar K ≠ 2)]
    (hf : Model ι U f) (T : Finset K) (ht : T.Nonempty) :
    ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 →
      |R n * ‖ι (weighted T f n)‖ - ‖ι (weighted T (conv (mult U)) n)‖| ≤ C * R n := by
  obtain ⟨C, h⟩ := hf
  obtain ⟨H, B, hH, _, hb⟩ := cover_trace ι ht
  refine ⟨C * ((Module.finrank E H.carrier : ℝ) + |B|), fun n hn ↦ ?_⟩
  obtain ⟨g, c, hg, hc, he⟩ := h n hn
  have hr : 1 ≤ R n := one_le_pow₀ (Real.one_le_sqrt.mpr (by
    exact_mod_cast (Nat.card_pos (α := K))))
  have hh : tnorm ι H n ≤ Module.finrank E H.carrier * R n := by
    simpa only [tnorm, ← Real.sqrt_eq_rpow] using
      hH.hasWeightsAtMost.norm_map_trace_frobeniusEnd_pow_le n
  have hs : ‖ι (∑ x, mult T n x)‖ ≤ (Module.finrank E H.carrier + |B|) * R n := by
    rw [add_mul]
    linarith [(abs_le.mp (hb n hn)).2, le_abs_self B,
      mul_le_mul_of_nonneg_left hr (abs_nonneg B)]
  have eq : g * weighted T f n =
      weighted T (conv (mult U)) n - (∑ x, mult T n x) * c := by
    rw [weighted, weighted, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [mul_left_comm, he, mul_sub]
  rw [← hg, ← norm_mul, ← map_mul, eq, map_sub]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [sub_right_comm, sub_self, zero_sub, norm_neg, map_mul, norm_mul, hg, mul_assoc]
  exact (mul_le_mul hs hc (norm_nonneg _) ((norm_nonneg _).trans hs)).trans_eq (mul_comm _ _)

private lemma model_compare [Fact (ringChar K ≠ 2)]
    {g : ∀ n, galoisExtension K n → E} (hf : Model ι U f) (hg : Model ι U g)
    (T : Finset K) (ht : T.Nonempty) :
    ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 →
      |‖ι (weighted T f n)‖ - ‖ι (weighted T g n)‖| ≤ C := by
  obtain ⟨A, ha⟩ := model_approx hf T ht
  obtain ⟨B, hb⟩ := model_approx hg T ht
  refine ⟨A + B, fun n hn ↦ ?_⟩
  have hr : 0 < R n := pow_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)) _
  apply (mul_le_mul_iff_right₀ hr).mp
  rw [mul_comm _ (A + B), add_mul]
  conv_lhs => rw [← abs_of_pos hr, ← abs_mul, mul_sub]
  refine (abs_sub_le _ _ _).trans (add_le_add (ha n hn) ?_)
  rw [abs_sub_comm]
  exact hb n hn

end Extend

section Initial

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {B T : Finset K} {y : K} {hy : y ∉ B} {k : ℕ} {hk : 2 ≤ k} {Z : Fin k → Finset K}
  {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B} {ψ : AddChar K E}
  {h : 3 ≤ k} {F : WeilSheaf K 2 (puncturedAffineLine K (insert y B))}

local notation "S" => insert y B

private lemma prefix_model (p : Prefix ψ B hk Z y hy hZ 1 h F) (hψ : ψ ≠ 1)
    (ι : E →+* ℂ) :
    Model ι (insert y (Z ⟨1, hk⟩))
      (puncturedDatum S F (p.geometric hψ).1).directImage.affineLineTraceFunction := by
  have hF := p.geometric hψ
  cases p with
  | @next _ _ A G _ prev s ho hr =>
    let W := puncturedDatum _ s.output s.lisse
    let D := puncturedDatum _ F hF.1
    have e : D.directImage ≅ (KatzMC.normalize W).directImage :=
      (directImage (k₀ := K) (l := 2) W.j).mapIso s.normalized.some.symm
    have eq : D.directImage.affineLineTraceFunction =
        (KatzMC.normalize W).directImage.affineLineTraceFunction :=
      funext fun n ↦ funext fun x ↦ traceFunction_eq_of_iso e n _
    change Model _ _ D.directImage.affineLineTraceFunction
    rw [eq]
    cases prev with
    | start =>
      have hk : 2 ≤ k := by omega
      exact model_normalized hψ (nextMask_subset y hZ 0 hk) (Finset.mem_insert_self _ _)
        (fun e ↦ hy ((hZ _).2 e)) (hZ _).1 s.forward s.inverse ho ι

/-- At the first output all odd twists have the same inertia rank at infinity. -/
theorem infinity_first_odd (p : Prefix ψ B hk Z y hy hZ 1 h F) (hψ : ψ ≠ 1)
    (ht : T ⊆ B) (hn : T.Nonempty) (ho : Odd T.card) :
    Module.finrank E (atInfinity (maskedDatum _ _ (ht.trans (Finset.subset_insert y B))
      F (p.geometric hψ).1)).carrier = (Z ⟨1, hk⟩).card := by
  obtain ⟨a, ha⟩ := (hZ ⟨1, hk⟩).1
  have hs : {a} ⊆ B := Finset.singleton_subset_iff.mpr ((hZ _).2 ha)
  have t : {y} ⊆ S := Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
  refine (odd_single hψ hy ht hn ho (p.geometric hψ).1 t).trans ?_
  refine (odd_single hψ hy hs (Finset.singleton_nonempty _) (by simp)
    (p.geometric hψ).1 t).symm.trans ?_
  exact infinity_first_singleton p hψ ha _

end Initial

section Projective

variable {K : Type u} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
  {D : LisseOnDenseOpen K 2} {ι : E →+* ℂ}

private lemma projective_estimate (hg : D.sheaf.IsGeometricallyIrreducible)
    (hw : D.sheaf.IsPunctuallyPureOfWeight ι 0)
    (hc : Subsingleton (D.sheaf.geometricCoinvariants D.lisse).carrier) :
    ∃ (H : FrobeniusModule.{u + 1} E) (C : ℝ), H.IsPureOfWeight ι (Nat.card K) 1 ∧
      (Module.finrank E H.carrier : ℤ) = -compactlySupportedEulerChar D.directImage -
        Module.finrank E (atInfinity D).carrier ∧
      ∀ n : ℕ, n ≠ 0 → |‖ι (∑ x, D.directImage.affineLineTraceFunction n x)‖ -
        tnorm ι H n| ≤ C := by
  obtain ⟨H, hH, he⟩ := complete_sum hg hw hc
  refine ⟨H, Module.finrank E (atInfinity D).carrier, hH, ?_, fun n hn ↦ ?_⟩
  · have hi := Series.trace (atInfinity D) (R := ⊤) (fun _ _ ↦ trivial)
    have hs := Series.trace H (R := ⊤) (fun _ _ ↦ trivial)
    have h := (((geometric_series D.directImage).add hi).add hs).eq_zero Series.zero (by
      intro n hn
      rw [affine_sum _ hn]
      exact add_eq_zero_iff_eq_neg.mpr (he n hn))
    rw [altTrace_zero, pow_zero, pow_zero, LinearMap.trace_one, LinearMap.trace_one] at h
    have hh : compactlySupportedEulerChar D.directImage +
        (Module.finrank E (atInfinity D).carrier : ℤ) + Module.finrank E H.carrier = 0 := by
      exact_mod_cast h
    omega
  have hb := (weight_infinity hw).norm_map_trace_frobeniusEnd_pow_le n
  simp only [zero_div, Real.rpow_zero, one_pow, mul_one] at hb
  change |‖ι _‖ - ‖ι (tr H n)‖| ≤ _
  rw [← norm_neg (ι (tr H n)), ← map_neg, ← he n hn, map_add]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← sub_sub, sub_self, zero_sub, norm_neg]
  exact hb

end Projective

section Initial

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {B T : Finset K} {y : K} {hy : y ∉ B} {k : ℕ} {hk : 2 ≤ k} {Z : Fin k → Finset K}
  {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B} {ψ : AddChar K E}
  {h : 3 ≤ k} {F : WeilSheaf K 2 (puncturedAffineLine K (insert y B))}

local notation "S" => insert y B

private lemma mask_euler (p : Prefix ψ B hk Z y hy hZ 1 h F) (hψ : ψ ≠ 1)
    (ht : T ⊆ B) (hn : T.Nonempty) :
    -compactlySupportedEulerChar (maskedDatum _ _ (ht.trans (Finset.subset_insert y B))
      F (p.geometric hψ).1).directImage =
        ((T.card : ℤ) - 1) * necklaceRank B y hy Z hZ 1 h +
          ((insert y (Z ⟨1, hk⟩) \ T).card : ℤ) := by
  let m := ht.trans (Finset.subset_insert y B)
  let A := maskedDatum _ _ m F (p.geometric hψ).1
  let r := necklaceRank B y hy Z hZ 1 h
  let U := insert y (Z ⟨1, hk⟩) \ T
  have hu : U ⊆ S := Finset.sdiff_subset.trans (Finset.insert_subset_insert y (hZ _).2)
  have eq (b : K) :
      (rationalStalkRank A.directImage b : ℤ) =
        (r : ℤ) - (if b ∈ T then (r : ℤ) else 0) - (if b ∈ U then (1 : ℤ) else 0) := by
    by_cases hb : b ∈ T
    · have hz : rationalStalkRank A.directImage b = 0 := switched_one p hψ ht hb
      simp [hz, U, hb]
    have he : rationalStalkRank A.directImage b =
        rationalStalkRank (puncturedDatum S F (p.geometric hψ).1).directImage b :=
      outside_mask m hn _ hb
    rw [he, ite_eq_right hb, sub_zero]
    have hh := first_drop p hψ b
    simp only [U, Finset.mem_sdiff, not_false_eq_true, hb, and_true, r]
    split <;> split at hh <;> first | omega | contradiction
  have he : compactlySupportedEulerChar A.sheaf =
      compactlySupportedEulerChar A.directImage -
        ∑ b ∈ S, (rationalStalkRank A.directImage b : ℤ) :=
    compactlySupportedEulerChar_puncturedAffineLine A.sheaf
  have he' : compactlySupportedEulerChar A.sheaf = -(B.card : ℤ) * r :=
    (p.expansion.masked m).2.trans (p.euler hψ)
  rw [he', Finset.sum_congr rfl (fun b _ ↦ eq b), Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr m, Finset.inter_eq_right.mpr hu,
    Finset.sum_const, Finset.sum_const, Finset.sum_const, Finset.card_insert_of_notMem hy,
    nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at he
  change -compactlySupportedEulerChar A.directImage = ((T.card : ℤ) - 1) * r + U.card
  linear_combination he

end Initial

section Initial

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {B T : Finset K} {y : K} {hy : y ∉ B} {k : ℕ} {hk : 2 ≤ k} {Z : Fin k → Finset K}
  {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B} {ψ : AddChar K E}
  {h : 3 ≤ k} {F : WeilSheaf K 2 (puncturedAffineLine K (insert y B))}

local notation "S" => insert y B

private lemma first_prefix (hψ : ψ ≠ 1) (hy : y ∉ B) (ht : T ⊆ B) (hn : T.Nonempty) :
    ∃ F, Prefix ψ B (by decide : 2 ≤ 3) (fun _ ↦ T) y hy (fun _ ↦ ⟨hn, ht⟩) 1 (by decide) F := by
  let v := Finset.mem_insert_self y B
  let m := ht.trans (Finset.subset_insert y B)
  have p : Prefix ψ B (by decide : 2 ≤ 3) (fun _ ↦ T) y hy (fun _ ↦ ⟨hn, ht⟩) 0 (by decide)
      (shiftKummerOnPunctured K 2 S y v) := .start
  obtain ⟨P, ho, hp, G, hg, hi⟩ := exists_opens p hψ
  have hy' : y ∉ T := fun e ↦ hy (ht e)
  have hc := correctionRank_first hψ m hn v hy' hp ho
  let s : NecklaceKatzStep ψ S T m (shiftKummerOnPunctured K 2 S y v)
      (G.constantTwist (cyclotomicUnit K 2)) (isLisse_shiftKummerOnPunctured K 2 S y v) 1 :=
    ⟨P, G, hg, hp, hi, ⟨Iso.refl _⟩, by exact hc.trans (by split <;> decide)⟩
  obtain ⟨z, hz⟩ := (puncturedAffineLine K S ↘ Spec (.of K)).exists_mem_finitePoints
  let w : (puncturedAffineLine K S).finitePoints := ⟨z, hz⟩
  refine ⟨_, p.next s ho ⟨w, ?_⟩⟩
  rw [necklaceRank_one]
  exact (NecklaceSealing.normalized_rank s.normalized.some w).trans
    (finrank_first_middleConvolution hψ m v hy' s.partner w)

end Initial

section Initial

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {B T : Finset K} {y : K} {hy : y ∉ B} {k : ℕ} {hk : 2 ≤ k} {Z : Fin k → Finset K}
  {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B} {ψ : AddChar K E}
  {h : 3 ≤ k} {F : WeilSheaf K 2 (puncturedAffineLine K (insert y B))}

local notation "S" => insert y B

private lemma odd_estimate (p : Prefix ψ B hk Z y hy hZ 1 h F) (hψ : ψ ≠ 1)
    (ht : T ⊆ B) (hn : T.Nonempty) (ho : Odd T.card) (ι : E →+* ℂ) :
    ∃ (H : FrobeniusModule.{u + 1} E) (C : ℝ), H.IsPureOfWeight ι (Nat.card K) 1 ∧
      (Module.finrank E H.carrier : ℤ) =
        ((T.card : ℤ) - 1) * necklaceRank B y hy Z hZ 1 h +
          ((insert y (Z ⟨1, hk⟩) \ T).card : ℤ) - (Z ⟨1, hk⟩).card ∧
      ∀ n : ℕ, n ≠ 0 → |‖ι (weighted T
        (puncturedDatum S F (p.geometric hψ).1).directImage.affineLineTraceFunction n)‖ -
          tnorm ι H n| ≤ C := by
  let m := ht.trans (Finset.subset_insert y B)
  let A := maskedDatum S T m F (p.geometric hψ).1
  have hg : A.sheaf.IsGeometricallyIrreducible :=
    isGeometricallyIrreducible_maskTwistOnPunctured _ _ m (p.geometric hψ)
  have hw : A.sheaf.IsPunctuallyPureOfWeight ι 0 :=
    isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ m (p.pure hψ ι)
  obtain ⟨z, hz⟩ := p.rank
  have hr : 2 ≤ Module.finrank E (A.sheaf.stalk z).carrier :=
    (necklaceRank_ge_two B y hy Z hZ (by decide : 1 ≤ 1) h).trans_eq
      (hz.symm.trans (finrank_stalk_maskTwistOnPunctured _ _ _ _ z).symm)
  obtain ⟨H, C, hH, he, hb⟩ := projective_estimate (D := A) hg hw
    (subsingleton_geometricCoinvariants_of_geometricallyIrreducible_of_two_le_finrank hg hr)
  unfold A m at he
  rw [mask_euler p hψ ht hn, infinity_first_odd p hψ ht hn ho] at he
  refine ⟨H, (S).card * (2 * (Module.finrank E (F.stalk z).carrier : ℝ)) + C,
    hH, he, fun n hn' ↦ ?_⟩
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ (hb n hn'))
  rw [abs_sub_comm]
  simpa only [one_mul, weighted] using mask_error m (p.geometric hψ).1 (p.pure hψ ι)
    z hn' (fun _ ↦ 1) (fun _ ↦ by simp)

omit [Fintype K] in
private lemma model_estimate [Finite K] (hψ : ψ ≠ 1) (hy : y ∉ B) (ht : T ⊆ B) (hn : T.Nonempty)
    (ho : Odd T.card) {V : Finset K} (hv : V ⊆ B) (hv' : V.Nonempty)
    {ι : E →+* ℂ} {f : ∀ n, galoisExtension K n → E} (hf : Model ι (insert y V) f) :
    ∃ (H : FrobeniusModule.{u + 1} E) (C : ℝ), H.IsPureOfWeight ι (Nat.card K) 1 ∧
      (Module.finrank E H.carrier : ℤ) =
        ((T.card : ℤ) - 1) * (↑(V.card + 1 - (if Even V.card then 1 else 0) : ℕ) : ℤ) +
          ((insert y V \ T).card : ℤ) - V.card ∧
      ∀ n : ℕ, n ≠ 0 → |‖ι (weighted T f n)‖ - tnorm ι H n| ≤ C := by
  let := Fintype.ofFinite K
  obtain ⟨G, p⟩ := first_prefix hψ hy hv hv'
  obtain ⟨H, C, hH, he, hb⟩ := odd_estimate p hψ ht hn ho ι
  obtain ⟨C', hc⟩ := model_compare hf (prefix_model p hψ ι) T hn
  rw [necklaceRank_one] at he
  refine ⟨H, C' + C, hH, he, fun n hn' ↦ ?_⟩
  exact (abs_sub_le _ _ _).trans (add_le_add (hc n hn') (hb n hn'))

end Initial

section Generic

variable {K : Type u} [Field K] [Finite K]
local notation "L" n:max => galoisExtension K n
local notation "M" d:max n:max => galoisExtension (L d) n

private lemma change_field (ι : E →+* ℂ) (T : Finset K)
    (f : ∀ n, galoisExtension K n → E)
    {d n : ℕ} (a : L d) (ha : a ∉ T.image (algebraMap K (L d)))
    (e : L(d * n) ≃+* M d n) (he : ∀ t : K, e (algebraMap K _ t) =
      algebraMap (L d) _ (algebraMap K (L d) t)) :
    ‖ι (conv (fun r x ↦ mult T r x * f r x) (d * n) (e.symm (algebraMap (L d) _ a)))‖ =
      ‖ι (∑ x, mult (insert a (T.image (algebraMap K (L d)))) n x * f (d * n) (e.symm x))‖ := by
  have h : ‖ι (signAt (-1 : M d n))‖ = 1 := by
    rcases quadraticChar_dichotomy (F := M d n) (neg_ne_zero.mpr one_ne_zero) with h | h <;>
      simp [signAt, h]
  rw [← one_mul ‖ι (∑ x, mult _ _ x * _)‖, ← h, ← norm_mul, ← map_mul, Finset.mul_sum]
  congr 2
  unfold conv
  refine Fintype.sum_equiv e.toEquiv _ _ fun t ↦ ?_
  change _ = signAt _ * (mult _ n (e t) * f _ (e.symm (e t)))
  rw [RingEquiv.symm_apply_apply, ← mul_assoc, mul_right_comm]
  congr 1
  rw [mult, mult, Finset.prod_insert ha, Finset.prod_image (algebraMap K (L d)).injective.injOn]
  have hm (b : K) : shift (algebraMap K (L d) b) n (e t) = shift b (d * n) t := by
    rw [shift, shift, ← he, ← map_sub, sign_equiv]
  simp_rw [hm]
  rw [← mul_assoc, mul_comm _ (∏ b ∈ T, _), shift, ← NecklaceSealing.sign_mul, neg_one_mul, neg_sub,
    ← RingEquiv.apply_symm_apply e (algebraMap (L d) (M d n) a), ← map_sub, sign_equiv,
    RingEquiv.apply_symm_apply]

end Generic
section Initial

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {B T : Finset K} {y : K} {hy : y ∉ B} {k : ℕ} {hk : 2 ≤ k} {Z : Fin k → Finset K}
  {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B} {ψ : AddChar K E}
  {h : 3 ≤ k} {F : WeilSheaf K 2 (puncturedAffineLine K (insert y B))}

local notation "S" => insert y B

local notation "L" n:max => galoisExtension K n
local notation "M" d:max n:max => galoisExtension (L d) n
local notation "π₀" => (affineLine K ↘ Spec (CommRingCat.of K))

omit [Fintype K] in
private lemma extension_estimate [Finite K] (hψ : ψ ≠ 1) (hy : y ∉ B)
    (ht : T ⊆ B) (ho : Even T.card)
    {V : Finset K} (hv : V ⊆ B) (hv' : V.Nonempty)
    {ι : E →+* ℂ} {f : ∀ n, galoisExtension K n → E} (hf : Model ι (insert y V) f)
    {d : ℕ} (hd : d ≠ 0) (a : L d) (ha : a ∉ (S).image (algebraMap K (L d)))
    (e : ∀ n : ℕ, n ≠ 0 → L(d * n) ≃+* M d n)
    (he : ∀ n hn (t : K), e n hn (algebraMap K _ t) =
      algebraMap (L d) _ (algebraMap K (L d) t)) :
    ∃ (H : FrobeniusModule.{u + 1} E) (C : ℝ), H.IsPureOfWeight ι (Nat.card (L d)) 1 ∧
      (Module.finrank E H.carrier : ℤ) =
        (T.card : ℤ) * (↑(V.card + 1 - (if Even V.card then 1 else 0) : ℕ) : ℤ) +
          ((insert y V \ T).card : ℤ) - V.card ∧
      ∀ n : ℕ, ∀ hn : n ≠ 0, |‖ι (conv (fun r x ↦ mult T r x * f r x) (d * n)
        ((e n hn).symm (algebraMap (L d) _ a)))‖ - tnorm ι H n| ≤ C := by
  let i := algebraMap K (L d)
  have hi := i.injective
  let U := insert a (T.image i)
  have hy' : i y ∉ insert a (B.image i) := by
    have hya : i y ≠ a := fun h ↦ ha (Finset.mem_image.mpr ⟨y, Finset.mem_insert_self _ _, h⟩)
    rw [Finset.mem_insert, or_iff_right hya]
    rintro h
    obtain ⟨b, hb, e⟩ := Finset.mem_image.mp h
    exact hy (hi e ▸ hb)
  have ht' : U ⊆ insert a (B.image i) :=
    Finset.insert_subset_insert _ (Finset.image_subset_image ht)
  have ha' : a ∉ T.image i :=
    fun h ↦ ha (Finset.image_subset_image (ht.trans (Finset.subset_insert y B)) h)
  have hu : U.card = T.card + 1 := by
    rw [show U = _ from rfl, Finset.card_insert_of_notMem ha', Finset.card_image_of_injective _ hi]
  have hu' : Odd U.card := hu.symm ▸ ho.add_one
  have hv'' : V.image i ⊆ insert a (B.image i) :=
    (Finset.image_subset_image hv).trans (Finset.subset_insert _ _)
  have : Fact (ringChar (L d) ≠ 2) := ⟨by rw [← Algebra.ringChar_eq K]; exact Fact.out⟩
  have hf' := model_transfer hf hd e he
  rw [Finset.image_insert] at hf'
  obtain ⟨H, C, hH, hr, hb⟩ := model_estimate (AddChar.compTrace_ne_one hψ) hy' ht'
    (Finset.insert_nonempty _ _) hu' hv'' (hv'.image i) hf'
  have ha'' : a ∉ (insert y V).image i :=
    fun h ↦ ha (Finset.image_subset_image (Finset.insert_subset_insert y hv) h)
  have hs : insert (i y) (V.image i) \ U = (insert y V \ T).image i := by
    rw [← Finset.image_insert, show U = _ from rfl, Finset.sdiff_insert_of_notMem ha'',
      Finset.image_sdiff _ _ hi]
  rw [hs, hu, Finset.card_image_of_injective _ hi, Finset.card_image_of_injective _ hi,
    Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hr
  refine ⟨H, C, hH, hr, fun n hn ↦ ?_⟩
  rw [change_field ι T f a ha' (e n hn) (he n hn)]
  simpa only [weighted, dite_eq_left hn] using hb n hn

end Initial

section Initial

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {B T : Finset K} {y : K} {hy : y ∉ B} {k : ℕ} {hk : 2 ≤ k} {Z : Fin k → Finset K}
  {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B} {ψ : AddChar K E}
  {h : 3 ≤ k} {F : WeilSheaf K 2 (puncturedAffineLine K (insert y B))}

local notation "S" => insert y B

local notation "L" n:max => galoisExtension K n
local notation "M" d:max n:max => galoisExtension (L d) n
local notation "π₀" => (affineLine K ↘ Spec (CommRingCat.of K))

variable {P W : LisseOnDenseOpen K 2}

private lemma compare_second (p : Prefix ψ B hk Z y hy hZ 1 h F) (hψ : ψ ≠ 1)
    (ht : T ⊆ S) (hp : (maskedDatum S T ht F (p.geometric hψ).1).IsFourierPartner ψ P)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ W) (ι : E →+* ℂ) :
    let f := (puncturedDatum S F (p.geometric hψ).1).directImage.affineLineTraceFunction
    ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 → ∀ x : L n,
      |‖ι (W.directImage.affineLineTraceFunction n x)‖ -
        Real.sqrt ((Nat.card K : ℝ) ^ n) * ‖ι (conv (fun r t ↦ mult T r t * f r t) n x)‖| ≤
          C * Real.sqrt ((Nat.card K : ℝ) ^ n) := by
  intro f
  let D := maskedDatum S T ht F (p.geometric hψ).1
  have hg : D.sheaf.IsGeometricallyIrreducible :=
    isGeometricallyIrreducible_maskTwistOnPunctured _ _ ht (p.geometric hψ)
  have hw := pure_fourierPartner hψ (isIrreducibleLisse_of_geometricallyIrreducible hg)
    (isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ ht (p.pure hψ ι)) hp
  rw [zero_add] at hw
  obtain ⟨C, -, hc⟩ := exists_bound_fourierTransform_boundaryCorrection hw
  obtain ⟨z, _⟩ := p.rank
  refine ⟨C + (S).card * (2 * (Module.finrank E (F.stalk z).carrier : ℝ)), fun n hn x ↦ ?_⟩
  have hk : ringChar (L n) ≠ 2 := by rw [← Algebra.ringChar_eq K]; exact Fact.out
  have hg' := norm_quadGaussSum hk (inv_ne_one.mpr (AddChar.compTrace_ne_one hψ)) ι
  rw [← Nat.card_eq_fintype_card, nat_card_galoisExtension K _ hn, Nat.cast_pow] at hg'
  have hb := hc n ψ⁻¹ x
  rw [← Real.sqrt_eq_rpow, ← sqrt_power (by positivity)] at hb
  have hb' := mask_error ht (p.geometric hψ).1 (p.pure hψ ι) z hn (fun t ↦ signAt (x - t))
    (fun t ↦ by
      rcases quadraticChar_isQuadratic (L n) (x - t) with e | e | e <;> simp [signAt, e])
  rw [KatzMC.affineLineTraceFunction_middleConvolution_eq_sub hp hi hn,
    fourierTransform_mul_quadraticChar_fourierTransform_galoisExtension Fact.out,
    map_sub, add_mul]
  refine (abs_sub_le _ ‖ι (quadGaussSum (ψ.compTrace (L n))⁻¹ *
    conv D.directImage.affineLineTraceFunction n x)‖ _).trans (add_le_add ?_ ?_)
  · refine (abs_norm_sub_norm_le _ _).trans ?_
    simp only [conv, signAt, D]
    rw [sub_right_comm, sub_self, zero_sub, norm_neg]
    exact hb
  rw [map_mul, norm_mul, hg', ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  simp only [conv, mul_comm _ (signAt _)]
  exact hb'

end Initial

section Initial

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {B T : Finset K} {y : K} {hy : y ∉ B} {k : ℕ} {hk : 2 ≤ k} {Z : Fin k → Finset K}
  {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B} {ψ : AddChar K E}
  {h : 3 ≤ k} {F : WeilSheaf K 2 (puncturedAffineLine K (insert y B))}

local notation "S" => insert y B

local notation "L" n:max => galoisExtension K n
local notation "M" d:max n:max => galoisExtension (L d) n
local notation "π₀" => (affineLine K ↘ Spec (CommRingCat.of K))

variable {P W : LisseOnDenseOpen K 2}

omit [Fintype K] in
private lemma generic_rank [Finite K] (W : LisseOnDenseOpen K 2) (z : W.U.finitePoints)
    (ι : E →+* ℂ) (hW : W.sheaf.IsPunctuallyPureOfWeight ι 2)
    (g : ∀ n, L n → E) (N : ℤ)
    {C : ℝ} (hc : ∀ n : ℕ, n ≠ 0 → ∀ x : L n,
      |‖ι (W.directImage.affineLineTraceFunction n x)‖ -
        Real.sqrt ((Nat.card K : ℝ) ^ n) * ‖ι (g n x)‖| ≤
          C * Real.sqrt ((Nat.card K : ℝ) ^ n))
    (hcomp : ∀ {d : ℕ} (_ : d ≠ 0) (a : L d) (_ : a ∉ (S).image (algebraMap K (L d)))
      (e : ∀ n : ℕ, n ≠ 0 → L(d * n) ≃+* M d n)
      (_ : ∀ n hn (t : K), e n hn (algebraMap K _ t) =
        algebraMap (L d) _ (algebraMap K (L d) t)),
      ∃ (H : FrobeniusModule.{u + 1} E) (C : ℝ), H.IsPureOfWeight ι (Nat.card (L d)) 1 ∧
        (Module.finrank E H.carrier : ℤ) = N ∧
        ∀ n : ℕ, ∀ hn : n ≠ 0, |‖ι (g (d * n) ((e n hn).symm (algebraMap (L d) _ a)))‖ -
          tnorm ι H n| ≤ C) :
    (Module.finrank E (W.sheaf.stalk z).carrier : ℤ) = N := by
  obtain ⟨d, hd, a, ha, hv⟩ := point_in_open W S
  let u := (AffineSpace.fieldPointsEquiv K (L d)).symm a
  let x := finitePointOfFieldPoint u
  let q := (π₀).residueCard x.val
  let A := W.directImage.stalk x
  have hA : A.IsPureOfWeight ι q 2 :=
    LisseOnDenseOpen.isPureOfWeight_stalk_directImage hW x hv
  have hr : Module.finrank E (W.sheaf.stalk z).carrier = Module.finrank E A.carrier :=
    (rank_on_open W x hv z).symm
  have hq : 1 < q := Nat.one_lt_pow ((π₀).degreeOver_ne_zero x.property) Finite.one_lt_card
  obtain ⟨m, hm⟩ : (π₀).degreeOver x.val ∣ d := (π₀).degreeOver_dvd_of_fieldPoints d u
  have hm' : m ≠ 0 := by rintro rfl; simp [hd] at hm
  have hq' : Nat.card (L d) = q ^ m := by
    rw [nat_card_galoisExtension K d hd, hm, pow_mul]
    rfl
  choose e he using extension_equiv (k := K) hd
  obtain ⟨H, b, hH, heq, hb⟩ := hcomp hd a ha e he
  rw [hq'] at hH
  rw [hr, equal_ranks ι hq hA hH hm' (C := C + b) ?_, heq]
  intro n hn
  let t := (e n hn).symm (algebraMap (L d) (M d n) a)
  have ht : finitePointOfFieldPoint ((AffineSpace.fieldPointsEquiv K _).symm t) = x :=
    image_point a n (e n hn) (he n hn)
  have h := hc (d * n) (mul_ne_zero hd hn) t
  have ht' : W.directImage.affineLineTraceFunction (d * n) t =
      LinearMap.trace E _ (A.frobeniusEnd ^ (m * n)) := by
    rw [affineLineTraceFunction, traceFunction_eq_trace, ht,
      show d * n / (π₀).degreeOver x.val = m * n by
        rw [hm, mul_assoc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero
          ((π₀).degreeOver_ne_zero x.property))]]
  have hcard : (Nat.card K : ℝ) ^ d = (q : ℝ) ^ m := by
    exact_mod_cast (nat_card_galoisExtension K d hd).symm.trans hq'
  rw [ht', pow_mul (Nat.card K : ℝ), hcard, sqrt_power (by positivity)] at h
  rw [add_mul]
  refine (abs_sub_le _ _ _).trans (add_le_add h ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right (hb n hn) (by positivity)

private lemma second_rank (p : Prefix ψ B hk Z y hy hZ 1 h F) (hψ : ψ ≠ 1)
    (ht : T ⊆ B) (ho : Even T.card)
    (hp : (maskedDatum _ _ (ht.trans (Finset.subset_insert y B))
      F (p.geometric hψ).1).IsFourierPartner ψ P)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ W) (z : W.U.finitePoints) :
    (Module.finrank E (W.sheaf.stalk z).carrier : ℤ) =
      (T.card : ℤ) * necklaceRank B y hy Z hZ 1 h +
        ((insert y (Z ⟨1, hk⟩) \ T).card : ℤ) - (Z ⟨1, hk⟩).card := by
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  let v := ht.trans (Finset.subset_insert y B)
  obtain ⟨C, hc⟩ := compare_second p hψ v hp hi ι
  let D := maskedDatum _ _ v F (p.geometric hψ).1
  have hg : D.sheaf.IsGeometricallyIrreducible :=
    isGeometricallyIrreducible_maskTwistOnPunctured _ _ v (p.geometric hψ)
  have hw : D.sheaf.IsPunctuallyPureOfWeight ι 0 :=
    isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ v (p.pure hψ ι)
  have hP := pure_fourierPartner hψ (isIrreducibleLisse_of_geometricallyIrreducible hg)
    hw hp
  have hW := pure_fourierPartner (inv_ne_one.mpr hψ)
    (isIrreducibleLisse_of_geometricallyIrreducible (isGeometricallyIrreducible_kummerTwist_sheaf
      (isGeometricallyIrreducible_fourierPartner hψ hg hp)))
    (KatzMC.isPunctuallyPureOfWeight_kummerTwist_sheaf P hP) hi
  norm_num at hW
  let f := (puncturedDatum S F (p.geometric hψ).1).directImage.affineLineTraceFunction
  let g := conv (fun r t ↦ mult T r t * f r t)
  refine generic_rank (B := B) (y := y) W z ι hW g _ hc ?_
  intro d hd a ha e he
  rw [necklaceRank_one]
  exact extension_estimate hψ hy ht ho (hZ ⟨1, hk⟩).2 (hZ _).1
    (prefix_model p hψ ι) hd a ha e he

private lemma even_rank (p : Prefix ψ B hk Z y hy hZ 1 h F) (hψ : ψ ≠ 1)
    (ht : T ⊆ B) (hn : T.Nonempty) (hev : Even T.card)
    (hp : (maskedDatum _ _ (ht.trans (Finset.subset_insert y B))
      F (p.geometric hψ).1).IsFourierPartner ψ P)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ W)
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base) :
    Module.finrank E (origin P.kummerTwist).carrier = (Z ⟨1, hk⟩).card := by
  obtain ⟨a, ha⟩ := (P.U ↘ Spec (.of K)).exists_mem_finitePoints
  obtain ⟨b, hb⟩ := (W.U ↘ Spec (.of K)).exists_mem_finitePoints
  let r := ht.trans (Finset.subset_insert y B)
  have h₁ := inverse_rank p hψ r hp hi ho ⟨a, ha⟩ ⟨b, hb⟩
  rw [forward_rank p hψ r hp] at h₁
  have h₂ := mask_euler p hψ ht hn
  rw [eulerChar_directImage_fourierPartner hp, neg_neg, sub_mul, one_mul] at h₂
  have h₃ := second_rank p hψ ht hev hp hi ⟨b, hb⟩
  unfold origin
  omega

/-- The twisted Fourier origin at the second step, with no restrictions on overlap. -/
theorem twisted_origin_one (p : Prefix ψ B hk Z y hy hZ 1 h F) (hψ : ψ ≠ 1)
    (hp : (maskedDatum _ _ (nextMask_subset y hZ 1 h) F (p.geometric hψ).1).IsFourierPartner ψ P) :
    Module.finrank E (origin P.kummerTwist).carrier =
      if Odd (Z ⟨2, h⟩).card then 0 else (Z ⟨1, hk⟩).card := by
  split
  next hod => exact twisted_origin_one_odd p hψ hp hod
  next hev =>
    obtain ⟨Q, ho, hq, G, hg, hi⟩ := exists_opens p hψ
    obtain ⟨e⟩ := partner_iso hp hq
    obtain ⟨u⟩ := twist_iso e ho
    exact (nonempty_equiv_stalk_of_iso u _).some.toLinearEquiv.finrank_eq.trans
      (even_rank p hψ (hZ _).2 (hZ _).1 (Nat.not_odd_iff_even.mp hev) hq hi ho)

end Initial

section Four

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {ψ : AddChar K E}

/-- Unconditional Katz chains of length four. -/
theorem nonempty_necklaceKatzChain_four (hψ : ψ ≠ 1)
    (B : Finset K) (Z : Fin 4 → Finset K) (y : K) (hy : y ∉ B)
    (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B) :
    Nonempty (NecklaceKatzChain ψ B (by decide) Z y hy hZ) := by
  apply nonempty_necklaceKatzChain_of_local (hψ := hψ)
  intro j hj G p _ _
  have h : j = 0 ∨ j = 1 := by omega
  rcases h with rfl | rfl
  · exact localPresentation_zero p hψ
  obtain ⟨P, _, hp, _⟩ := exists_opens p hψ
  exact (localPresentation_one_iff_twisted p hψ hp).mpr (twisted_origin_one p hψ hp)

end Four

section LeadingMass

universe v

variable {ι : E →+* ℂ}

/-- Number of eigenvalues below the specified radius, counted with multiplicity. -/
def below (ι : E →+* ℂ) (R : ℝ) (A : FrobeniusModule.{v} E) :=
  (A.frobeniusEnd.charpoly.roots.filter (fun a ↦ ‖ι a‖ < R)).card

private lemma cut_trace (ι : E →+* ℂ) (A : FrobeniusModule.{v} E)
    {R : ℝ} (hr : 0 < R) (hw : ∀ a, A.frobeniusEnd.HasEigenvalue a → ‖ι a‖ ≤ R) :
    ∃ (U : Multiset E) (r : ℝ), U.card + below ι R A = Module.finrank E A.carrier ∧
      (∀ a ∈ U, ‖ι a‖ = R) ∧ 0 ≤ r ∧ r < 1 ∧
      ∀ n : ℕ, |tnorm ι A n - ‖(U.map fun a ↦ ι a ^ n).sum‖| ≤
        below ι R A * r ^ n * R ^ n := by
  classical
  let M := A.frobeniusEnd.charpoly.roots
  let V := M.filter fun a ↦ ‖ι a‖ < R
  let U := M.filter fun a ↦ ¬‖ι a‖ < R
  have he : U + V = M := (add_comm _ _).trans (Multiset.filter_add_not _ _)
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image (insert 0 V.toFinset) (fun a ↦ ‖ι a‖)
    (Finset.insert_nonempty _ _)
  have hb' : ‖ι b‖ < R := by
    rcases Finset.mem_insert.mp hb with rfl | h
    · simpa using hr
    exact (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp h)).2
  refine ⟨U, ‖ι b‖ / R, ?_, ?_, by positivity, (div_lt_one hr).mpr hb', fun n ↦ ?_⟩
  · change U.card + V.card = _
    rw [← Multiset.card_add, he]
    exact roots_card A
  · intro a ha
    obtain ⟨hm, hn⟩ := Multiset.mem_filter.mp ha
    exact le_antisymm (hw a (eigen hm)) (not_lt.mp hn)
  rw [tnorm, LinearMap.trace_pow_eq_sum_pow_roots_charpoly, map_multiset_sum,
    Multiset.map_map, mul_assoc (below _ _ _ : ℝ), ← mul_pow, div_mul_cancel₀ _ hr.ne']
  simp only [Function.comp_def, map_pow]
  change |‖(M.map _).sum‖ - _| ≤ _
  rw [← he, Multiset.map_add, Multiset.sum_add]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [add_sub_cancel_left]
  have eq : ∑ i : V, ι (i : E) ^ n = (V.map fun x ↦ ι x ^ n).sum := by
    rw [← Multiset.map_univ]
    rfl
  rw [← eq]
  refine (norm_sum_le _ _).trans ?_
  have hh := Finset.sum_le_card_nsmul (Finset.univ : Finset V) (fun a ↦ ‖ι (a : E) ^ n‖)
    (‖ι b‖ ^ n) (fun a _ ↦ by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hmax _ (Finset.mem_insert_of_mem
        (Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.zero_lt_of_lt a.snd.isLt))))) _)
  rw [Finset.card_univ, Multiset.card_coe, nsmul_eq_mul] at hh
  exact hh

private lemma leading_mass {A : FrobeniusModule.{v} E} {H : FrobeniusModule.{u} E}
    {q : ℕ} (hq : 1 < q) (hh : H.IsPureOfWeight ι q 1)
    (hw : ∀ a, A.frobeniusEnd.HasEigenvalue a → ‖ι a‖ ≤ 1)
    {C : ℝ} (h : ∀ n : ℕ, n ≠ 0 →
      |tnorm ι H n - Real.sqrt (q : ℝ) ^ n * tnorm ι A n| ≤ C) :
    Module.finrank E H.carrier + below ι 1 A = Module.finrank E A.carrier := by
  classical
  let R := Real.sqrt (q : ℝ)
  have hR : 1 < R :=
    (Real.lt_sqrt zero_le_one).mpr (by rw [one_pow]; exact_mod_cast hq)
  have hr := zero_lt_one.trans hR
  obtain ⟨U, r, hu, ha, h₁, h₂, hb⟩ := cut_trace ι A zero_lt_one hw
  let d := max r R⁻¹
  have hd : 0 ≤ d := h₁.trans (le_max_left _ _)
  have hd' : d < 1 := max_lt h₂ (inv_lt_one_of_one_lt₀ hR)
  let z := fun i : U ↦ ι (i : E)
  have hz (i : U) : ‖z i‖ = 1 :=
    ha _ (Multiset.count_pos.mp (Nat.zero_lt_of_lt i.snd.isLt))
  let b := below ι 1 A
  have he (n : ℕ) (hn : n ≠ 0) :
      |tnorm ι H n / R ^ n - ‖∑ i, z i ^ n‖| ≤ (|C| + b) * d ^ n := by
    have hh' : |tnorm ι H n / R ^ n - tnorm ι A n| ≤ |C| * d ^ n := by
      rw [div_sub' (pow_ne_zero _ hr.ne'),
        abs_div, abs_of_pos (pow_pos hr n), div_eq_mul_inv, ← inv_pow]
      exact mul_le_mul ((h n hn).trans (le_abs_self C))
        (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _) (by positivity) (abs_nonneg _)
    rw [add_mul]
    refine (abs_sub_le _ _ _).trans (add_le_add hh' ?_)
    have eq : ∑ i, z i ^ n = (U.map fun a ↦ ι a ^ n).sum := by
      rw [← Multiset.map_univ]
      rfl
    rw [eq]
    have h' := hb n
    rw [one_pow, mul_one] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ h₁ (le_max_left _ _) _) (by positivity))
  suffices Module.finrank E H.carrier = Fintype.card U by
    rw [this, Multiset.card_coe]
    exact hu
  apply le_antisymm
  · apply rank_le ι (Nat.zero_lt_of_lt hq) hh hd hd' (C := |C| + b) (m := 1)
    intro n hn
    rw [← Real.sqrt_eq_rpow, pow_one, one_mul]
    apply (div_le_iff₀ (pow_pos hr n)).mp
    have hsum : ‖∑ i, z i ^ n‖ ≤ Fintype.card U := by
      refine (norm_sum_le _ _).trans ?_
      simp [norm_pow, hz]
    linarith [(abs_le.mp (he n hn)).2]
  apply card_le_of_powers z zero_lt_one hd hd' hz (C := |C| + b)
  intro n hn
  have hsum : tnorm ι H n / R ^ n ≤ Module.finrank E H.carrier := by
    apply (div_le_iff₀ (pow_pos hr n)).mpr
    simpa only [tnorm, R, ← Real.sqrt_eq_rpow] using
      hh.hasWeightsAtMost.norm_map_trace_frobeniusEnd_pow_le n
  rw [one_pow, mul_one]
  linarith [(abs_le.mp (he n hn)).1]

end LeadingMass

section TraceComparison

variable {K : Type u} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
  {D P W : LisseOnDenseOpen K 2} {ψ : AddChar K E} {ι : E →+* ℂ}

local notation "L" n:max => galoisExtension K n
local notation "R" n:max => Real.sqrt (Nat.card K : ℝ) ^ n

private lemma scaled (n : ℕ) (x : L n) :
    R n * (R n * ‖ι ((KatzMC.normalize W).directImage.affineLineTraceFunction n x)‖) =
      ‖ι (W.directImage.affineLineTraceFunction n x)‖ := by
  have hq : (Nat.card K : ℝ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  rw [KatzMC.affineLineTraceFunction_normalize, map_mul, norm_mul, map_pow, norm_pow, map_inv₀,
    map_natCast, norm_inv, Complex.norm_natCast, ← mul_assoc, ← mul_pow,
    Real.mul_self_sqrt (by positivity), ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hq,
    one_pow, one_mul]

private lemma input_shift (hψ : ψ ≠ 1) (hp : D.IsFourierPartner ψ P)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ W)
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base)
    (hv : P.sheaf.IsPunctuallyPureOfWeight ι 1) (a : K) {n : ℕ} (hn : n ≠ 0) :
    |‖ι (∑ t, shift a n t * D.directImage.affineLineTraceFunction n t)‖ -
      R n * ‖ι ((KatzMC.normalize W).directImage.affineLineTraceFunction n
        (algebraMap K (L n) a))‖| ≤ Module.finrank E (origin P.kummerTwist).carrier := by
  let x := algebraMap K (L n) a
  have hk : ringChar (L n) ≠ 2 := by rw [← Algebra.ringChar_eq K]; exact Fact.out
  have hg := norm_quadGaussSum hk (inv_ne_one.mpr (AddChar.compTrace_ne_one hψ)) ι
  rw [← Nat.card_eq_fintype_card, nat_card_galoisExtension K _ hn, Nat.cast_pow,
    sqrt_power (by positivity)] at hg
  have hv' := norm_map_traceFunction_le (P.kummerTwist.hasWeightsAtMost_directImage
    (KatzMC.isPunctuallyPureOfWeight_kummerTwist_sheaf P hv).hasWeightsAtMost)
      n ((AffineSpace.fieldPointsEquiv K (L n)).symm 0)
  rw [zero_point, ← Real.sqrt_eq_rpow] at hv'
  have eq : W.directImage.affineLineTraceFunction n x +
      P.kummerTwist.directImage.affineLineTraceFunction n 0 =
      quadGaussSum (ψ.compTrace (L n))⁻¹ * ((quadraticChar (L n) (-1) : E) *
        ∑ t, shift a n t * D.directImage.affineLineTraceFunction n t) := by
    rw [KatzMC.affineLineTraceFunction_middleConvolution_eq_sub hp hi hn,
      fourierTransform_mul_quadraticChar_fourierTransform_galoisExtension Fact.out,
      gm_correction ho _ hn, sub_add_cancel]
    apply congrArg (quadGaussSum (ψ.compTrace (L n))⁻¹ * ·)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [show x - t = -1 * (t - x) by ring, map_mul (quadraticChar (L n)), Int.cast_mul]
    unfold shift signAt
    dsimp only [x]
    ring
  have hχ : ‖ι (quadraticChar (L n) (-1) : E)‖ = 1 := by
    rcases quadraticChar_isQuadratic (L n) (-1) with h | h | h
    · exact (neg_ne_zero.mpr one_ne_zero (quadraticChar_eq_zero_iff.mp h)).elim
    · simp [h]
    · simp [h]
  have hr : 0 < R n := pow_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)) _
  apply (mul_le_mul_iff_right₀ hr).mp
  conv_lhs => rw [← abs_of_pos hr, ← abs_mul, abs_of_pos hr, mul_sub, scaled]
  rw [mul_comm _ (Module.finrank _ _ : ℝ)]
  conv_lhs =>
    arg 1
    lhs
    rw [← hg, ← one_mul (‖ι (∑ t, shift a n t * D.directImage.affineLineTraceFunction n t)‖),
      ← hχ, ← norm_mul, ← map_mul, ← norm_mul, ← map_mul, ← eq, map_add]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [add_sub_cancel_left]
  exact hv'

private lemma output_shift (hψ : ψ ≠ 1) (hp : D.IsFourierPartner ψ P)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ W)
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base)
    (hw : P.sheaf.IsPunctuallyPureOfWeight ι 1) (a : K) {n : ℕ} (hn : n ≠ 0) :
    |‖ι (∑ t, shift a n t * (KatzMC.normalize W).directImage.affineLineTraceFunction n t)‖ -
      R n * ‖ι (D.directImage.affineLineTraceFunction n (algebraMap K (L n) a))‖| ≤
        Module.finrank E (origin P).carrier := by
  have hk : ringChar (L n) ≠ 2 := by rw [← Algebra.ringChar_eq K]; exact Fact.out
  have hg := norm_quadGaussSum (ψ := (ψ⁻¹).compTrace (L n)) hk
    (AddChar.compTrace_ne_one (inv_ne_one.mpr hψ)) ι
  rw [← Nat.card_eq_fintype_card, nat_card_galoisExtension K n hn, Nat.cast_pow,
    sqrt_power (by positivity)] at hg
  have hb := norm_map_traceFunction_le (P.hasWeightsAtMost_directImage hw.hasWeightsAtMost)
    n ((AffineSpace.fieldPointsEquiv K (L n)).symm 0)
  rw [zero_point, ← Real.sqrt_eq_rpow] at hb
  have hr : 0 < R n := pow_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)) _
  have hq : 0 < (Nat.card K : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr Nat.card_pos) _
  unfold shift signAt
  simp_rw [KatzMC.affineLineTraceFunction_normalize, mul_left_comm
    (quadraticChar (L n) _ : E) ((Nat.card K : E)⁻¹ ^ n)]
  rw [← Finset.mul_sum, reverse_sum hψ hp hi ho hn, map_mul, map_mul, norm_mul, norm_mul, hg,
    map_pow, map_inv₀, map_natCast, norm_pow, norm_inv, Complex.norm_natCast, inv_pow,
    ← mul_assoc, ← div_eq_inv_mul, show R n / (Nat.card K : ℝ) ^ n = (R n)⁻¹ by
      rw [div_eq_iff hq.ne', ← inv_pow, ← mul_pow,
        show (Real.sqrt (Nat.card K : ℝ))⁻¹ * Nat.card K = Real.sqrt (Nat.card K : ℝ) by
          rw [← div_eq_inv_mul, div_eq_iff
            (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)).ne',
            Real.mul_self_sqrt (by positivity)]]]
  apply (mul_le_mul_iff_right₀ hr).mp
  conv_lhs => rw [← abs_of_pos hr, ← abs_mul, abs_of_pos hr, mul_sub, mul_inv_cancel_left₀ hr.ne',
    ← mul_assoc, ← mul_pow, Real.mul_self_sqrt (by positivity)]
  rw [map_add, map_mul, show (↑(Fintype.card (L n)) : E) = (Nat.card K : E) ^ n by
    rw [← Nat.card_eq_fintype_card, nat_card_galoisExtension K n hn, Nat.cast_pow]]
  rw [map_pow, map_natCast, mul_comm _ (Module.finrank _ _ : ℝ)]
  have h : ‖(Nat.card K : ℂ) ^ n‖ = (Nat.card K : ℝ) ^ n := by
    rw [norm_pow, Complex.norm_natCast]
  rw [← h, ← norm_mul]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [add_sub_cancel_right]
  exact hb

end TraceComparison

section Balance

variable {K : Type u} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
  {S : Finset K} {a : K} {F : WeilSheaf K 2 (puncturedAffineLine K S)}
  {ι : E →+* ℂ} {D : LisseOnDenseOpen K 2}

local notation "L" n:max => galoisExtension K n
local notation "R" n:max => Real.sqrt (Nat.card K : ℝ) ^ n

private lemma mass_balance (t : {a} ⊆ S) (hF : F.IsGeometricallyIrreducible)
    (z : (puncturedAffineLine K S).finitePoints) (hr : 2 ≤ Module.finrank E (F.stalk z).carrier)
    (hw : F.IsPunctuallyPureOfWeight ι 0)
    (hd : D.sheaf.IsPunctuallyPureOfWeight ι 0)
    {C : ℝ} (h : ∀ n : ℕ, n ≠ 0 →
      |‖ι (∑ x, shift a n x * (puncturedDatum S F hF.1).directImage.affineLineTraceFunction n x)‖ -
        R n * ‖ι (D.directImage.affineLineTraceFunction n (algebraMap K (L n) a))‖| ≤ C) :
    let A := maskedDatum S _ t F hF.1
    (-compactlySupportedEulerChar A.directImage) - Module.finrank E (atInfinity A).carrier +
      (below ι 1 (D.directImage.stalk (linePoint a)) : ℤ) =
        rationalStalkRank D.directImage a := by
  intro A
  have hg : A.sheaf.IsGeometricallyIrreducible :=
    isGeometricallyIrreducible_maskTwistOnPunctured _ _ t hF
  have hw' : A.sheaf.IsPunctuallyPureOfWeight ι 0 :=
    isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ t hw
  have hr' : 2 ≤ Module.finrank E (A.sheaf.stalk z).carrier :=
    hr.trans_eq (finrank_stalk_maskTwistOnPunctured _ _ _ _ z).symm
  obtain ⟨H, B, hH, he, hb⟩ := projective_estimate (D := A) hg hw'
    (subsingleton_geometricCoinvariants_of_geometricallyIrreducible_of_two_le_finrank hg hr')
  have hu := D.hasWeightsAtMost_directImage hd.hasWeightsAtMost (linePoint a)
  have heq := leading_mass (A := D.directImage.stalk (linePoint a)) Finite.one_lt_card hH
    (fun b h ↦ by simpa using hu b h)
    (C := B + (S.card * (2 * (Module.finrank E (F.stalk z).carrier : ℝ)) + C))
  rw [← he, point_rank, ← Nat.cast_add]
  refine congrArg Nat.cast (heq fun n hn ↦ ?_)
  have hb' := hb n hn
  rw [abs_sub_comm] at hb'
  refine (abs_sub_le _ _ _).trans (add_le_add hb' ?_)
  have h' := h n hn
  have hdeg := Nat.eq_one_of_dvd_one (degreeOver_finitePointOfFieldPoint_dvd
    ((AffineSpace.fieldPointsEquiv K (galoisExtension K 1)).symm (algebraMap K _ a)))
  have eq : D.directImage.affineLineTraceFunction n (algebraMap K (L n) a) =
      tr (D.directImage.stalk (linePoint a)) n := by
    rw [affineLineTraceFunction, traceFunction_eq_trace, point_eq, hdeg, Nat.div_one]
    rfl
  rw [eq] at h'
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ h')
  simpa only [one_mul, mult, Finset.prod_singleton] using
    mask_error t hF.1 hw z hn (fun _ ↦ 1) (fun _ ↦ by simp)

end Balance

section Normalization

variable {K : Type u} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
  {W : LisseOnDenseOpen K 2}

private lemma normal_rank (a : K) :
    rationalStalkRank (KatzMC.normalize W).directImage a = rationalStalkRank W.directImage a := by
  have e := rational_zero (KatzMC.normalize W).directImage a
  rw [KatzMC.affineLineTraceFunction_normalize, pow_zero, one_mul, rational_zero] at e
  exact Nat.cast_injective e.symm

private lemma normal_euler :
    compactlySupportedEulerChar (KatzMC.normalize W).directImage =
      compactlySupportedEulerChar W.directImage := by
  have e : (KatzMC.normalize W).directImage ≅
      W.directImage.constantTwist (cyclotomicUnit K 2) :=
    directImageConstantTwistIso W.j W.sheaf _
  exact (compactlySupportedEulerChar_congr e).trans (TameEulerChar.eulerChar_constantTwist _ _)

end Normalization

section Switch

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {B T : Finset K} {y : K} {hy : y ∉ B} {k : ℕ} {hk : 2 ≤ k} {Z : Fin k → Finset K}
  {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B} {ψ : AddChar K E}
  {j : ℕ} {hj : j + 2 ≤ k} {F : WeilSheaf K 2 (puncturedAffineLine K (insert y B))}
  {P W : LisseOnDenseOpen K 2}

local notation "S" => insert y B

/-- At any rational puncture, the gap in the switch bound is exactly the number
of lower-weight eigenvalues at that point of the normalized output. -/
theorem twisted_switch_balance (p : Prefix ψ B hk Z y hy hZ j hj F) (hψ : ψ ≠ 1)
    (hj' : 1 ≤ j) (ht : T ⊆ S)
    (hp : (maskedDatum _ T ht F (p.geometric hψ).1).IsFourierPartner ψ P)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ W)
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base) {a : K} (t : {a} ⊆ S) (ι : E →+* ℂ) :
    let A := maskedDatum _ _ t (maskTwistOnPunctured S T ht F)
      (isLisse_maskTwistOnPunctured _ _ _ (p.geometric hψ).1)
    Module.finrank E (origin P.kummerTwist).carrier +
      below ι 1 ((KatzMC.normalize W).directImage.stalk (linePoint a)) =
      rationalStalkRank A.directImage a + Module.finrank E (atInfinity A).carrier := by
  intro A
  obtain ⟨z, hz⟩ := p.rank
  let D := maskedDatum _ T ht F (p.geometric hψ).1
  have hg : D.sheaf.IsGeometricallyIrreducible :=
    isGeometricallyIrreducible_maskTwistOnPunctured _ _ ht (p.geometric hψ)
  have hw : D.sheaf.IsPunctuallyPureOfWeight ι 0 :=
    isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ ht (p.pure hψ ι)
  have hr : 2 ≤ Module.finrank E (D.sheaf.stalk z).carrier :=
    (necklaceRank_ge_two B y hy Z hZ hj' hj).trans_eq
      (hz.symm.trans (finrank_stalk_maskTwistOnPunctured _ _ _ _ z).symm)
  have hv := pure_fourierPartner hψ (isIrreducibleLisse_of_geometricallyIrreducible hg) hw hp
  rw [zero_add] at hv
  have hl := mass_balance (D := KatzMC.normalize W) t hg z hr hw
    (normalized_pure hψ hg hw hp hi) (fun _ hn ↦ input_shift hψ hp hi ho hv a hn)
  change -compactlySupportedEulerChar A.directImage - Module.finrank E (atInfinity A).carrier +
    (below ι 1 ((KatzMC.normalize W).directImage.stalk (linePoint a)) : ℤ) =
      rationalStalkRank (KatzMC.normalize W).directImage a at hl
  rw [normal_rank, point_rank] at hl
  have he : compactlySupportedEulerChar A.directImage - rationalStalkRank A.directImage a =
      compactlySupportedEulerChar D.directImage - rationalStalkRank D.directImage a :=
    euler_change t hg.1 (p.expansion.masked ht).1
  rw [eulerChar_directImage_fourierPartner (D := D) hp, point_rank D.directImage] at he
  have hb := p.stalk_balance hψ ht hp hi ho (linePoint a)
  rw [correctionRank_eq_finrank_origin ho] at hb
  unfold origin
  unfold D at he
  omega

end Switch

section Switch

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {B T : Finset K} {y : K} {hy : y ∉ B} {k : ℕ} {hk : 2 ≤ k} {Z : Fin k → Finset K}
  {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B} {ψ : AddChar K E}
  {j : ℕ} {F G : WeilSheaf K 2 (puncturedAffineLine K (insert y B))}
  {hF : F.IsLisse}

local notation "S" => insert y B

/-- In the reverse direction the ordinary origin controls the sum of the two
quadratic invariant dimensions, including at repeated mask roots. -/
theorem reverse_switch_balance {h : j + 3 ≤ k}
    (p : Prefix ψ B hk Z y hy hZ j (by omega) F) (hψ : ψ ≠ 1)
    (s : NecklaceKatzStep ψ S _ (nextMask_subset y hZ j (by omega))
      F G hF (necklaceRank B y hy Z hZ j (by omega)))
    (ho : (gmOpen K : Set _) ⊆ Set.range s.dualLine.j.base)
    (hr : ∃ z, Module.finrank E (G.stalk z).carrier = necklaceRank B y hy Z hZ (j + 1) h)
    {a : K} (t : {a} ⊆ S) (ι : E →+* ℂ) :
    let A := maskedDatum _ _ t G ((p.next s ho hr).geometric hψ).1
    let D := maskedDatum _ _ (nextMask_subset y hZ j (by omega)) F (p.geometric hψ).1
    Module.finrank E (origin s.dualLine).carrier +
      below ι 1 (D.directImage.stalk (linePoint a)) =
        rationalStalkRank A.directImage a + Module.finrank E (atInfinity A).carrier := by
  intro A D
  let m := nextMask_subset y hZ j (by omega)
  let u := p.next (hj := h) s ho hr
  let W := puncturedDatum _ s.output s.lisse
  let U := puncturedDatum S G (u.geometric hψ).1
  have e : U.directImage ≅ (KatzMC.normalize W).directImage :=
    (directImage (k₀ := K) (l := 2) W.j).mapIso s.normalized.some.symm
  have eq : U.directImage.affineLineTraceFunction =
      (KatzMC.normalize W).directImage.affineLineTraceFunction :=
    funext fun n ↦ funext fun x ↦ traceFunction_eq_of_iso e n _
  have hw : D.sheaf.IsPunctuallyPureOfWeight ι 0 :=
    isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ m (p.pure hψ ι)
  have hv := s.pure_dualLine hψ
    (isIrreducibleLisse_of_geometricallyIrreducible (p.geometric hψ)) (p.pure hψ ι)
  rw [zero_add] at hv
  obtain ⟨z, hz⟩ := u.rank
  have hr' := (necklaceRank_ge_two B y hy Z hZ (by omega : 1 ≤ j + 1) h).trans_eq hz.symm
  have hl := mass_balance (D := D) t (u.geometric hψ) z hr' (u.pure hψ ι) hw
    (C := Module.finrank E (origin s.dualLine).carrier) (fun n hn ↦ by
      unfold U at eq
      rw [eq]
      exact output_shift hψ s.forward s.inverse ho hv a hn)
  have he : compactlySupportedEulerChar A.directImage - rationalStalkRank A.directImage a =
      compactlySupportedEulerChar U.directImage - rationalStalkRank U.directImage a :=
    euler_change t (u.geometric hψ).1 u.expansion
  rw [compactlySupportedEulerChar_congr e, normal_euler,
    eulerChar_directImage_inverse (D := s.dualLine.kummerTwist) (inv_ne_one.mpr hψ) s.inverse,
    point_rank U.directImage,
    (nonempty_equiv_stalk_of_iso e _).some.toLinearEquiv.finrank_eq,
    ← point_rank (KatzMC.normalize W).directImage, normal_rank, point_rank W.directImage] at he
  have hb := p.stalk_balance hψ m s.forward s.inverse ho (linePoint a)
  rw [correctionRank_eq_finrank_origin ho] at hb
  change -compactlySupportedEulerChar A.directImage - Module.finrank E (atInfinity A).carrier +
    (below ι 1 (D.directImage.stalk (linePoint a)) : ℤ) = rationalStalkRank D.directImage a at hl
  rw [point_rank D.directImage] at hl
  change Module.finrank E (W.directImage.stalk (linePoint a)).carrier +
    Module.finrank E (origin s.dualLine.kummerTwist).carrier =
      Module.finrank E (D.directImage.stalk (linePoint a)).carrier +
        Module.finrank E (origin s.dualLine).carrier at hb
  unfold origin at hb ⊢
  omega

/-- Comparing a root to the separate shift eliminates the unknown infinity term.
The difference of switched stalk ranks is exactly the difference of the counts of
lower-weight eigenvalues before the convolution. -/
theorem relative_finite_switch {h : j + 3 ≤ k}
    (p : Prefix ψ B hk Z y hy hZ j (by omega) F) (hψ : ψ ≠ 1)
    (s : NecklaceKatzStep ψ S _ (nextMask_subset y hZ j (by omega))
      F G hF (necklaceRank B y hy Z hZ j (by omega)))
    (ho : (gmOpen K : Set _) ⊆ Set.range s.dualLine.j.base)
    (hr : ∃ z, Module.finrank E (G.stalk z).carrier = necklaceRank B y hy Z hZ (j + 1) h)
    {a : K} (ha : a ∈ B) (t : {a} ⊆ S) (v : {y} ⊆ S) (ι : E →+* ℂ) :
    let A := maskedDatum _ _ t G ((p.next s ho hr).geometric hψ).1
    let Y := maskedDatum _ _ v G ((p.next s ho hr).geometric hψ).1
    let D := maskedDatum _ _ (nextMask_subset y hZ j (by omega)) F (p.geometric hψ).1
    rationalStalkRank A.directImage a + below ι 1 (D.directImage.stalk (linePoint y)) =
      rationalStalkRank Y.directImage y + below ι 1 (D.directImage.stalk (linePoint a)) := by
  intro A Y D
  have h₁ := reverse_switch_balance p hψ s ho hr t ι
  have h₂ := reverse_switch_balance p hψ s ho hr v ι
  have hs := odd_single hψ hy (Finset.singleton_subset_iff.mpr ha)
    (Finset.singleton_nonempty _) (by simp) ((p.next s ho hr).geometric hψ).1 v
  change Module.finrank E (atInfinity A).carrier = Module.finrank E (atInfinity Y).carrier at hs
  change _ + below ι 1 (D.directImage.stalk (linePoint a)) =
    rationalStalkRank A.directImage a + Module.finrank E (atInfinity A).carrier at h₁
  change _ + below ι 1 (D.directImage.stalk (linePoint y)) =
    rationalStalkRank Y.directImage y + Module.finrank E (atInfinity Y).carrier at h₂
  omega

private lemma full_pure {a : K} (hψ : ψ ≠ 1) (hy : y ∉ B) (ha : a ∈ B)
    (v : {a} ⊆ S) (hf : F.IsLisse) {ι : E →+* ℂ} (hw : F.IsPunctuallyPureOfWeight ι 0)
    (z : (puncturedAffineLine K S).finitePoints)
    (hr : rationalStalkRank (puncturedDatum S F hf).directImage a =
      Module.finrank E (F.stalk z).carrier) :
    let A := maskedDatum S _ v F hf
    let D := puncturedDatum S F hf
    rationalStalkRank A.directImage a = 0 ∧ below ι 1 (D.directImage.stalk (linePoint a)) = 0 := by
  intro A D
  have hs : {a} ⊆ B := Finset.singleton_subset_iff.mpr ha
  have hu := (mask_compare hψ hy hs (Finset.mem_singleton_self _) hf z).1
  have he : Module.finrank E (D.directImage.stalk (linePoint a)).carrier +
      Module.finrank E (A.directImage.stalk (linePoint a)).carrier =
        Module.finrank E (F.stalk z).carrier := by
    apply le_antisymm hu
    rw [point_rank] at hr
    exact hr.symm.le.trans (Nat.le_add_right _ _)
  have hp := saturated_mask hψ hy hs (Finset.mem_singleton_self _) hf hw z he
  constructor
  · rw [point_rank] at hr ⊢
    change Module.finrank E (D.directImage.stalk (linePoint a)).carrier = _ at hr
    omega
  unfold below
  rw [Multiset.filter_eq_nil.mpr, Multiset.card_zero]
  intro b hb
  simpa using (hp b (eigen hb)).ge

/-- If the input has full rank at one auxiliary puncture, the two summands in
the reverse comparison are separately determined at every mask root.
The output twist here is by the singleton at that root. -/
theorem switch_of_full {h : j + 3 ≤ k}
    (p : Prefix ψ B hk Z y hy hZ j (by omega) F) (hψ : ψ ≠ 1)
    (s : NecklaceKatzStep ψ S _ (nextMask_subset y hZ j (by omega))
      F G hF (necklaceRank B y hy Z hZ j (by omega)))
    (ho : (gmOpen K : Set _) ⊆ Set.range s.dualLine.j.base)
    (hr : ∃ z, Module.finrank E (G.stalk z).carrier = necklaceRank B y hy Z hZ (j + 1) h)
    {a b : K} (ha : a ∈ B) (hb : b ∈ B) (t : {a} ⊆ S) (ι : E →+* ℂ)
    (hf : rationalStalkRank (maskedDatum _ _ (nextMask_subset y hZ j (by omega))
        F (p.geometric hψ).1).directImage b = necklaceRank B y hy Z hZ j (by omega)) :
    let A := maskedDatum _ _ t G ((p.next s ho hr).geometric hψ).1
    let D := maskedDatum _ _ (nextMask_subset y hZ j (by omega)) F (p.geometric hψ).1
    Module.finrank E (atInfinity A).carrier = Module.finrank E (origin s.dualLine).carrier ∧
      rationalStalkRank A.directImage a = below ι 1 (D.directImage.stalk (linePoint a)) := by
  intro A D
  let u := p.next (hj := h) s ho hr
  let m := nextMask_subset y hZ j (by omega)
  have v : {b} ⊆ S := Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem hb)
  have w : {y} ⊆ S := Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
  obtain ⟨z, hz⟩ := p.rank
  have h₁ : below ι 1 (D.directImage.stalk (linePoint b)) = 0 := by
    have hw : D.sheaf.IsPunctuallyPureOfWeight ι 0 :=
      isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ m (p.pure hψ ι)
    exact (full_pure hψ hy hb v D.lisse hw z
      (hf.trans (hz.symm.trans (finrank_stalk_maskTwistOnPunctured _ _ _ _ z).symm))).2
  have hg := step_finite (hj := h) p hψ s ho hr (u.geometric hψ).1 b
  rw [hf, add_comm (necklaceRank B y hy Z hZ j _)] at hg
  obtain ⟨x, hx⟩ := u.rank
  let V := maskedDatum _ _ v G (u.geometric hψ).1
  have h₂ : rationalStalkRank V.directImage b = 0 :=
    (full_pure hψ hy hb v (u.geometric hψ).1 (u.pure hψ ι) x
      ((Nat.add_right_cancel hg).trans hx.symm)).1
  have e : Module.finrank E (atInfinity A).carrier = Module.finrank E (atInfinity V).carrier :=
    (odd_single hψ hy (Finset.singleton_subset_iff.mpr ha) (Finset.singleton_nonempty _)
      (by simp) (u.geometric hψ).1 w).trans
        (odd_single hψ hy (Finset.singleton_subset_iff.mpr hb) (Finset.singleton_nonempty _)
          (by simp) (u.geometric hψ).1 w).symm
  have h₃ := reverse_switch_balance p hψ s ho hr t ι
  have h₄ := reverse_switch_balance p hψ s ho hr v ι
  change _ + below ι 1 (D.directImage.stalk (linePoint a)) =
    rationalStalkRank A.directImage a + Module.finrank E (atInfinity A).carrier at h₃
  change _ + below ι 1 (D.directImage.stalk (linePoint b)) =
    rationalStalkRank V.directImage b + Module.finrank E (atInfinity V).carrier at h₄
  omega

end Switch

section Switch

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {B T : Finset K} {y : K} {hy : y ∉ B} {k : ℕ} {hk : 2 ≤ k} {Z : Fin k → Finset K}
  {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B} {ψ : AddChar K E}
  {j : ℕ} {hj : j + 2 ≤ k} {F : WeilSheaf K 2 (puncturedAffineLine K (insert y B))}
  {P W : LisseOnDenseOpen K 2}

local notation "S" => insert y B

/-- At a puncture where the masked input has full rank, the twisted origin is
exactly the quadratic invariant rank at infinity. -/
theorem twisted_of_full (p : Prefix ψ B hk Z y hy hZ j hj F) (hψ : ψ ≠ 1)
    (hj' : 1 ≤ j) (ht : T ⊆ S)
    (hp : (maskedDatum _ T ht F (p.geometric hψ).1).IsFourierPartner ψ P)
    {G : WeilSheaf K 2 (puncturedAffineLine K S)} (hg : G.IsLisse)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum S G hg))
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base)
    {a : K} (ha : a ∈ B) (v : {a} ⊆ S)
    (hf : rationalStalkRank (maskedDatum S T ht F (p.geometric hψ).1).directImage a =
      necklaceRank B y hy Z hZ j hj) :
    let A := maskedDatum _ _ v (maskTwistOnPunctured S T ht F)
      (isLisse_maskTwistOnPunctured _ _ _ (p.geometric hψ).1)
    Module.finrank E (origin P.kummerTwist).carrier =
      Module.finrank E (atInfinity A).carrier := by
  intro A
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  obtain ⟨z, hz⟩ := p.rank
  obtain ⟨b, hb⟩ := (P.U ↘ Spec (.of K)).exists_mem_finitePoints
  let W := puncturedDatum S G hg
  let D := maskedDatum _ T ht F (p.geometric hψ).1
  have hd : D.sheaf.IsGeometricallyIrreducible :=
    isGeometricallyIrreducible_maskTwistOnPunctured _ _ ht (p.geometric hψ)
  have hw : D.sheaf.IsPunctuallyPureOfWeight ι 0 :=
    isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ ht (p.pure hψ ι)
  have hf' : rationalStalkRank D.directImage a = Module.finrank E (D.sheaf.stalk z).carrier :=
    hf.trans (hz.symm.trans (finrank_stalk_maskTwistOnPunctured _ _ _ _ z).symm)
  have h₁ : rationalStalkRank A.directImage a = 0 :=
    (full_pure hψ hy ha v hd.1 hw z hf').1
  have hr := inverse_rank p hψ ht hp hi ho ⟨b, hb⟩ z
  rw [forward_rank p hψ ht hp] at hr
  have he := p.stalk_balance hψ ht hp hi ho (linePoint a)
  rw [correctionRank_eq_finrank_origin ho, ← point_rank, ← point_rank, hf] at he
  have hw' : rationalStalkRank (KatzMC.normalize W).directImage a =
      Module.finrank E ((KatzMC.normalize W).sheaf.stalk z).carrier := by
    rw [normal_rank]
    have hn : Module.finrank E ((KatzMC.normalize W).sheaf.stalk z).carrier =
        Module.finrank E (W.sheaf.stalk z).carrier :=
      NecklaceSealing.normalized_rank (A := G) (Iso.refl _) z
    rw [hn]
    unfold W
    omega
  have h₂ : below ι 1 ((KatzMC.normalize W).directImage.stalk (linePoint a)) = 0 :=
    (full_pure hψ hy ha v (KatzMC.normalize W).lisse
      (normalized_pure hψ hd hw hp hi) z hw').2
  have h := twisted_switch_balance p hψ hj' ht hp hi ho v ι
  change _ + below ι 1 ((KatzMC.normalize W).directImage.stalk (linePoint a)) =
    rationalStalkRank A.directImage a + Module.finrank E (atInfinity A).carrier at h
  rwa [h₁, h₂, add_zero, zero_add] at h

/-- With a full auxiliary puncture, an odd mask selects the ordinary infinity
stalk of the input. The Fourier presentation can be chosen arbitrarily for
the next mask in the prefix. -/
theorem twisted_odd_of_full (p : Prefix ψ B hk Z y hy hZ j hj F) (hψ : ψ ≠ 1)
    (hj' : 1 ≤ j)
    (hp : (maskedDatum _ _ (nextMask_subset y hZ j hj)
      F (p.geometric hψ).1).IsFourierPartner ψ P)
    (hod : Odd (Z ⟨j + 1, hj⟩).card)
    {a : K} (ha : a ∈ B)
    (hf : rationalStalkRank (maskedDatum _ _ (nextMask_subset y hZ j hj)
      F (p.geometric hψ).1).directImage a = necklaceRank B y hy Z hZ j hj) :
    Module.finrank E (origin P.kummerTwist).carrier =
      Module.finrank E (atInfinity (puncturedDatum S F (p.geometric hψ).1)).carrier := by
  obtain ⟨Q, ho, hq, G, hg, hi⟩ := exists_opens p hψ
  obtain ⟨e⟩ := partner_iso hp hq
  obtain ⟨u⟩ := twist_iso e ho
  refine (nonempty_equiv_stalk_of_iso u _).some.toLinearEquiv.finrank_eq.trans ?_
  have v : {a} ⊆ S := Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem ha)
  have w : {y} ⊆ S := Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
  let m := nextMask_subset y hZ j hj
  have hd := isLisse_maskTwistOnPunctured _ _ m (p.geometric hψ).1
  refine (twisted_of_full p hψ hj' m hq hg hi ho ha v hf).trans ?_
  refine (odd_single hψ hy (Finset.singleton_subset_iff.mpr ha)
    (Finset.singleton_nonempty _) (by simp) hd w).trans ?_
  exact odd_pair hψ hy (hZ _).2 (hZ _).1 hod (p.geometric hψ).1 w

end Switch

section Switch

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {B T : Finset K} {y : K} {hy : y ∉ B} {k : ℕ} {hk : 2 ≤ k} {Z : Fin k → Finset K}
  {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B} {ψ : AddChar K E}
  {j : ℕ} {F G : WeilSheaf K 2 (puncturedAffineLine K (insert y B))}
  {hF : F.IsLisse}

local notation "S" => insert y B

/-- An odd next mask at a stage with a full auxiliary puncture reads off the
lower weights of the preceding twisted origin. -/
theorem odd_switch_spectrum {h : j + 3 ≤ k}
    (p : Prefix ψ B hk Z y hy hZ j (by omega) F) (hψ : ψ ≠ 1)
    (s : NecklaceKatzStep ψ S _ (nextMask_subset y hZ j (by omega))
      F G hF (necklaceRank B y hy Z hZ j (by omega)))
    (ho : (gmOpen K : Set _) ⊆ Set.range s.dualLine.j.base)
    (hr : ∃ z, Module.finrank E (G.stalk z).carrier = necklaceRank B y hy Z hZ (j + 1) h)
    {P : LisseOnDenseOpen K 2}
    (hp : (maskedDatum _ _ (nextMask_subset y hZ (j + 1) h)
      G ((p.next s ho hr).geometric hψ).1).IsFourierPartner ψ P)
    (hod : Odd (Z ⟨j + 2, h⟩).card) {a : K} (ha : a ∈ B)
    (hf : rationalStalkRank (maskedDatum _ _ (nextMask_subset y hZ (j + 1) h)
      G ((p.next s ho hr).geometric hψ).1).directImage a =
        necklaceRank B y hy Z hZ (j + 1) h) (ι : E →+* ℂ) :
    Module.finrank E (origin P.kummerTwist).carrier =
      (small ι (origin s.dualLine.kummerTwist)).card := by
  rw [twisted_odd_of_full (p.next s ho hr) hψ (by omega) hp hod ha hf,
    ← roots_card, infinity_after (h := h) p hψ s ho hr ι]

end Switch

section Remaining

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {B : Finset K} {y : K} {hy : y ∉ B} {k : ℕ} {hk : 2 ≤ k} {Z : Fin k → Finset K}
  {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B} {ψ : AddChar K E}

/-- Only switches following at least two completed convolutions remain.
The finite part is one equality of sums over repeated roots. -/
def LaterSwitches (hψ : ψ ≠ 1) (B : Finset K) (hk : 2 ≤ k) (Z : Fin k → Finset K)
    (y : K) (hy : y ∉ B) (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B) : Prop :=
  ∀ (j : ℕ) (_ : 1 ≤ j) (h : j + 4 ≤ k)
    (F G : WeilSheaf K 2 (puncturedAffineLine K (insert y B)))
    (hF : F.IsLisse) (p : Prefix ψ B hk Z y hy hZ j (by omega) F)
    (s : NecklaceKatzStep ψ (insert y B) _ (nextMask_subset y hZ j (by omega))
      F G hF (necklaceRank B y hy Z hZ j (by omega)))
    (ho : (gmOpen K : Set _) ⊆ Set.range s.dualLine.j.base)
    (hr : ∃ z, Module.finrank E (G.stalk z).carrier = necklaceRank B y hy Z hZ (j + 1) (by omega)),
    let t := p.next (hj := by omega) s ho hr
    let D := maskedDatum _ _ (nextMask_subset y hZ (j + 1) (by omega)) G (t.geometric hψ).1
    RepeatBalance t hψ ∧
    ∃ P : LisseOnDenseOpen K 2, (gmOpen K : Set _) ⊆ Set.range P.j.base ∧
      D.IsFourierPartner ψ P ∧
      Module.finrank E (P.kummerTwist.directImage.stalk (affineLine.origin K)).carrier =
        if Odd (Z ⟨j + 2, by omega⟩).card then
          (maskedInertia B y hy Z hZ j (by omega)).distLargeCount none
        else Module.finrank E (s.dualLine.directImage.stalk (affineLine.origin K)).carrier

variable {hψ : ψ ≠ 1}

/-- The remaining two comparisons first occur at the third interior mask. -/
theorem originCalculation_iff_later :
    OriginCalculation hψ B hk Z y hy hZ ↔ LaterSwitches hψ B hk Z y hy hZ := by
  rw [originCalculation_iff_switch]
  constructor
  · intro hc j hj h F G hF p s ho hr
    have h' := hc j h F G hF p s ho hr
    exact ⟨h'.1 hj, h'.2⟩
  intro hc j h F G hF p s ho hr t D
  by_cases hj : 1 ≤ j
  · have h' := hc j hj h F G hF p s ho hr
    exact ⟨fun _ ↦ h'.1, h'.2⟩
  have e : j = 0 := by omega
  subst j
  obtain ⟨P, hu, hp, -⟩ := exists_opens t hψ
  refine ⟨fun h' ↦ False.elim (hj h'), P, hu, hp, ?_⟩
  exact (twisted_origin_one t hψ hp).trans ((infinity_one (by omega) hy hZ).symm.trans
    (infinity_update p hψ (by omega) (fits_zero p hψ) s.forward))

/-- Both origin equalities hold throughout every chain of length at most four. -/
theorem originCalculation_of_le_four (h : k ≤ 4) :
    OriginCalculation hψ B hk Z y hy hZ := by
  apply originCalculation_iff_later.mpr
  intro j hj hj'
  omega

end Remaining

end Paley.Arithmetic.NecklaceTwistedOrigin
