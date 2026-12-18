/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.KatzMiddleConvolution
public import Paley.Arithmetic.QuadraticGaussAndConvolution
import WeilConjectures.DeligneLaumon.Reduction.DirectImage
import WeilConjectures.DeligneLaumon.Reduction.MixedLisseOpen
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.BoundaryStalkInvariantsUnconditional
import WeilConjectures.Mathlib.NumberTheory.Padics.Complex
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# Middle convolution along a necklace

The trace of each stage is extended by zero at the punctures. The direct image in the
Fourier formula contributes one boundary sum, and the intermediate twist contributes
another. We keep the Gauss phase separate from the Tate twist.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

open AlgebraicGeometry CategoryTheory Limits
open scoped ProEtale
open Paley.Arithmetic.TameCurveBound Paley.Arithmetic.QuadraticGauss
open Paley.Arithmetic.QuadraticKummer
open WeilSheaf (LisseOnDenseOpen)

universe u

namespace Paley.Arithmetic.NecklaceMC

section Irreducibility

open ProEtale

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]
  {U : Scheme.{u}} [U.Over (Spec (.of k₀))] {F : WeilSheaf k₀ l U}

local notation "Y" => Scheme.Hom.geometricFiber (U ↘ Spec (CommRingCat.of k₀))

theorem isIrreducibleLisse_of_geometricallyIrreducible
    [LocallyOfFiniteType (U ↘ Spec (.of k₀))] (h : F.IsGeometricallyIrreducible) :
    F.IsIrreducibleLisse := by
  refine ⟨h.1, fun hz ↦ h.2.1 (WeilSheaf.isZero_iff_isZero_carrier.mp hz), fun G i _ hG ↦ ?_⟩
  have : Mono i.hom.hom.f := (WeilSheaf.carrierFunctor k₀ l U).map_mono i
  rcases h.2.2 _ i.hom.hom.f this hG with hz | hi
  · exact Or.inl (WeilSheaf.isZero_iff_isZero_carrier.mpr hz)
  · exact Or.inr (WeilSheaf.isIso_of_isIso_hom_hom_f i)

private theorem rank_of_geometric_iso (x : U.finitePoints) {G : AdicSheaf l Y}
    (e : F.obj.carrier ≅ G) :
    Module.finrank (PadicAlgCl l) (F.stalk x).carrier =
      Module.finrank (PadicAlgCl l) ((WeilCoefficients.toModuleCat l).obj
        ((geometricStalkFunctor l
          ((U ↘ Spec (.of k₀)).geometricFiberPointOfFinitePoint x)).obj G)) :=
  ((geometricStalkFunctor l ((U ↘ Spec (.of k₀)).geometricFiberPointOfFinitePoint x) ⋙
    WeilCoefficients.toModuleCat l).mapIso e).toLinearEquiv.finrank_eq

variable [IrreducibleSpace (U ↘ Spec (.of k₀)).geometricFiber] {x : U.finitePoints}

private theorem hom_unit_eq_zero (h : F.IsGeometricallyIrreducible)
    (hr : 2 ≤ Module.finrank (PadicAlgCl l) (F.stalk x).carrier)
    (f : F.obj.carrier ⟶ AdicSheaf.unit l Y) : f = 0 := by
  by_contra hf
  have hF : IsIrreducibleAdicLocalSystem F.obj.carrier := h
  have := hF.isIso_of_ne_zero isIrreducibleAdicLocalSystem_unit f hf
  have he := (rank_of_geometric_iso (F := F) x (asIso f)).trans
    (finrank_geometricStalkFunctor_unit _)
  exact (by decide : ¬ 2 ≤ 1) (hr.trans_eq he)

theorem not_isGeometricallyConstant_of_geometricallyIrreducible_of_two_le_finrank
    (h : F.IsGeometricallyIrreducible)
    (hr : 2 ≤ Module.finrank (PadicAlgCl l) (F.stalk x).carrier) :
    ¬ F.IsGeometricallyConstant := by
  intro hc
  obtain ⟨n, ⟨e⟩⟩ := hc.exists_iso_biproduct_unit
  apply h.2.1
  apply IsZero.of_mono_eq_zero e.hom
  apply biproduct.hom_ext
  intro i
  rw [zero_comp]
  exact hom_unit_eq_zero h hr _

omit [IrreducibleSpace (U ↘ Spec (.of k₀)).geometricFiber] in
private theorem coinvariants_of_hom_unit_eq_zero
    [QuasiCompact (U ↘ Spec (.of k₀))] [LocallyOfFiniteType (U ↘ Spec (.of k₀))]
    (hF : F.IsLisse) (hh : ∀ f : F.obj.carrier ⟶ AdicSheaf.unit l Y, f = 0) :
    Subsingleton (F.geometricCoinvariants hF).carrier := by
  let G := F.dual hF
  let A := AdicSheaf.unit l Y
  have : Subsingleton (F.obj.carrier ⟶ A) :=
    subsingleton_of_forall_eq 0 hh
  have : Subsingleton (A ⟶ G.obj.carrier) := by
    let e : (A ⟶ (Mod.ihom F.obj.carrier).obj A) ≃ (F.obj.carrier ⟶ A) :=
      Mod.transposeEquiv.trans (Iso.homCongr (Iso.refl _) (Mod.ihomRegularIso.app A))
    exact e.injective.subsingleton
  have : Subsingleton G.globalSections.carrier :=
    (bijective_globalSectionOfModHom G.obj.carrier).surjective.subsingleton
  change Subsingleton (Module.Dual (PadicAlgCl l) G.globalSections.carrier)
  infer_instance

theorem subsingleton_geometricCoinvariants_of_geometricallyIrreducible_of_two_le_finrank
    [QuasiCompact (U ↘ Spec (.of k₀))] [LocallyOfFiniteType (U ↘ Spec (.of k₀))]
    (h : F.IsGeometricallyIrreducible)
    (hr : 2 ≤ Module.finrank (PadicAlgCl l) (F.stalk x).carrier) :
    Subsingleton (F.geometricCoinvariants h.1).carrier :=
  coinvariants_of_hom_unit_eq_zero h.1 (hom_unit_eq_zero h hr)

theorem subsingleton_h2_of_geometricallyIrreducible_of_two_le_finrank
    [LocallyOfFiniteType (U ↘ Spec (.of k₀))] [IsSeparated (U ↘ Spec (.of k₀))]
    [QuasiCompact (U ↘ Spec (.of k₀))] [SmoothOfRelativeDimension 1 (U ↘ Spec (.of k₀))]
    (h : F.IsGeometricallyIrreducible)
    (hr : 2 ≤ Module.finrank (PadicAlgCl l) (F.stalk x).carrier) :
    Subsingleton (F.compactlySupportedCohomology 2).carrier :=
  subsingleton_compactlySupportedCohomology_two_of_subsingleton_coinvariants h.1
    (subsingleton_geometricCoinvariants_of_geometricallyIrreducible_of_two_le_finrank h hr)

/-- A linear constituent of an irreducible local system forces rank one, even at a
non-rational closed point. -/
theorem isNonexceptional_of_geometricallyIrreducible_of_two_le_finrank
    {D : LisseOnDenseOpen k₀ l} {x : D.U.finitePoints}
    (h : D.sheaf.IsGeometricallyIrreducible)
    (hr : 2 ≤ Module.finrank (PadicAlgCl l) (D.sheaf.stalk x).carrier)
    (ψ : AddChar k₀ (PadicAlgCl l)) : D.sheaf.IsNonexceptional ψ D.j := by
  have := D.irreducibleSpace_geometricFiber
  rintro a ⟨N, i, p, hN, hi, hp⟩
  have hM : IsIrreducibleAdicLocalSystem D.sheaf.obj.carrier := h
  have hA := D.isIrreducibleAdicLocalSystem_linearCharacter ψ a
  have hp' : p ≠ 0 := fun he ↦ hA.2.1 (IsZero.of_epi_eq_zero p he)
  have := hM.isIso_of_mono hN (fun hz ↦ hp' (hz.eq_of_src _ _)) i
  have := (hM.of_iso (asIso i).symm).isIso_of_ne_zero hA p hp'
  let e : D.sheaf.obj.carrier ≅ D.linearCharacter ψ a := (asIso i).symm ≪≫ asIso p
  have he := (rank_of_geometric_iso (F := D.sheaf) x e).trans
    (finrank_geometricStalkFunctor_upperStar_geometricSMul_artinSchreier ψ a _ _)
  exact (by decide : ¬ 2 ≤ 1) (hr.trans_eq he)

theorem isFourierNonexceptional_of_geometricallyIrreducible_of_two_le_finrank
    {D : LisseOnDenseOpen k₀ l} {x : D.U.finitePoints}
    (h : D.sheaf.IsGeometricallyIrreducible)
    (hr : 2 ≤ Module.finrank (PadicAlgCl l) (D.sheaf.stalk x).carrier)
    (ψ : AddChar k₀ (PadicAlgCl l)) : D.IsFourierNonexceptional ψ :=
  D.isFourierNonexceptional_of_isNonexceptional ψ
    (isIrreducibleLisse_of_geometricallyIrreducible h)
    (isNonexceptional_of_geometricallyIrreducible_of_two_le_finrank (D := D) h hr ψ)

end Irreducibility

section Twists

open ProEtale

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]
  {U : Scheme.{u}} [U.Over (Spec (.of k₀))]

/-- On the geometric fiber tensoring twice with a square-trivial line is the identity.
Here tensoring with a lisse sheaf is implemented as internal Hom from its dual. -/
private def geometricSquareIso {Y : Scheme.{u}} {L : AdicSheaf l Y}
    (h : IsAdicLisseSheaf ((AdicSheaf.ihom L).obj (AdicSheaf.unit l Y)))
    (e : (AdicSheaf.ihom ((AdicSheaf.ihom L).obj (AdicSheaf.unit l Y))).obj L ≅
      AdicSheaf.unit l Y) :
    let T := AdicSheaf.ihom ((AdicSheaf.ihom L).obj (AdicSheaf.unit l Y))
    T ⋙ T ≅ 𝟭 _ := by
  let A := AdicSheaf.unit l Y
  let M := (AdicSheaf.ihom L).obj A
  let d : (AdicSheaf.ihom ((AdicSheaf.ihom M).obj L)).obj A ≅ A :=
    (Mod.ihomMapIso e.symm).app A ≪≫ Mod.ihomRegularIso.app A
  let a : AdicSheaf.ihom ((AdicSheaf.ihom ((AdicSheaf.ihom M).obj L)).obj A) ≅
      AdicSheaf.ihom M ⋙ AdicSheaf.ihom M :=
    NatIso.ofComponents (fun G ↦
      have := h.isIso_ihomIhomComparison L A G
      asIso (Mod.ihomIhomComparison M L A G))
      (fun f ↦ Mod.ihomIhomComparison_naturality_right M L A f)
  exact a.symm ≪≫ Mod.ihomMapIso d.symm ≪≫ Mod.ihomRegularIso

private theorem geometric_irreducible_of_involution {Y : Scheme.{u}}
    (T : AdicSheaf l Y ⥤ AdicSheaf l Y) (e : T ⋙ T ≅ 𝟭 _)
    (hl : ∀ G, IsAdicLisseSheaf G → IsAdicLisseSheaf (T.obj G))
    {G : AdicSheaf l Y} (hG : IsIrreducibleAdicLocalSystem G) :
    IsIrreducibleAdicLocalSystem (T.obj G) := by
  let E := CategoryTheory.Equivalence.mk T T e.symm e
  have : T.IsEquivalence := E.isEquivalence_functor
  refine ⟨hl _ hG.1, fun hz ↦ hG.2.1 ((T.map_isZero hz).of_iso (e.app G).symm), ?_⟩
  intro H i hi hH
  have hm := T.map_mono i
  rcases (hG.of_iso (e.app G).symm).2.2 _ (T.map i) hm (hl _ hH) with hz | hiso
  · exact Or.inl ((T.map_isZero hz).of_iso (e.app H).symm)
  · exact Or.inr (isIso_of_reflects_iso i T)

variable [Fact (ringChar k₀ ≠ 2)]

theorem isGeometricallyIrreducible_kummerTwist [LocallyOfFiniteType (U ↘ Spec (.of k₀))]
    (f : U ⟶ gmScheme k₀) [f.IsOver (Spec (.of k₀))] {F : WeilSheaf k₀ l U}
    (h : F.IsGeometricallyIrreducible) : (KatzMC.kummerTwist f F).IsGeometricallyIrreducible := by
  obtain ⟨e⟩ := KatzMC.nonempty_iso_tensorSquare_quadraticKummerPullback f l
  have hL := (isLisse_quadraticKummerPullback l f).dual
  let a := geometricSquareIso (L := (quadraticKummerPullback l f).obj.carrier) hL
    ((WeilSheaf.carrierFunctor k₀ l U).mapIso e)
  exact geometric_irreducible_of_involution _ a (fun _ hG ↦ IsAdicLisseSheaf.ihom hL hG) h

variable (S Z : Finset k₀) (hZ : Z ⊆ S) {F : WeilSheaf k₀ l (puncturedAffineLine k₀ S)}

/-- Twist by the product of the quadratic factors indexed by the mask. -/
def maskTwistOnPunctured (F : WeilSheaf k₀ l (puncturedAffineLine k₀ S)) :=
  KatzMC.kummerTwist (maskToGm k₀ S Z hZ) F

theorem isLisse_maskTwistOnPunctured (h : F.IsLisse) :
    (maskTwistOnPunctured S Z hZ F).IsLisse :=
  KatzMC.isLisse_kummerTwist _ h

theorem finrank_stalk_maskTwistOnPunctured (F : WeilSheaf k₀ l (puncturedAffineLine k₀ S))
    (x : (puncturedAffineLine k₀ S).finitePoints) :
    Module.finrank (PadicAlgCl l) ((maskTwistOnPunctured S Z hZ F).stalk x).carrier =
      Module.finrank (PadicAlgCl l) (F.stalk x).carrier :=
  KatzMC.finrank_stalk_kummerTwist _ F x

theorem isPunctuallyPureOfWeight_maskTwistOnPunctured {ι : PadicAlgCl l →+* ℂ} {w : ℝ}
    (h : F.IsPunctuallyPureOfWeight ι w) :
    (maskTwistOnPunctured S Z hZ F).IsPunctuallyPureOfWeight ι w :=
  KatzMC.isPunctuallyPureOfWeight_kummerTwist _ h

theorem isIrreducibleLisse_maskTwistOnPunctured (h : F.IsIrreducibleLisse) :
    (maskTwistOnPunctured S Z hZ F).IsIrreducibleLisse :=
  KatzMC.isIrreducibleLisse_kummerTwist _ h

theorem isGeometricallyIrreducible_maskTwistOnPunctured (h : F.IsGeometricallyIrreducible) :
    (maskTwistOnPunctured S Z hZ F).IsGeometricallyIrreducible :=
  isGeometricallyIrreducible_kummerTwist _ h

theorem geometric_of_shift_iso {y : k₀} {S : Finset k₀}
    {F : WeilSheaf k₀ l (puncturedAffineLine k₀ S)}
    (hy : y ∈ S) (e : shiftKummerOnPunctured k₀ l S y hy ≅ F) :
    F.IsGeometricallyIrreducible := by
  have h : ProEtale.IsIrreducibleAdicLocalSystem
      (shiftKummerOnPunctured k₀ l S y hy).obj.carrier :=
    isGeometricallyIrreducible_shiftKummer k₀ l S y hy
  exact h.of_iso ((WeilSheaf.carrierFunctor k₀ l _).mapIso e)

theorem stage_geometric [DecidableEq k₀] {B : Finset k₀} {y : k₀} {k : ℕ} {hk : 2 ≤ k}
    {M : (j : ℕ) → j + 2 ≤ k → WeilSheaf k₀ l (puncturedAffineLine k₀ (insert y B))}
    (hi : Nonempty (shiftKummerOnPunctured k₀ l (insert y B) y (Finset.mem_insert_self _ _) ≅
      M 0 hk))
    (hp : ∀ j hj, 1 ≤ j → (M j hj).IsGeometricallyIrreducible)
    (j : ℕ) (hj : j + 2 ≤ k) : (M j hj).IsGeometricallyIrreducible := by
  by_cases h : j = 0
  · subst j
    exact geometric_of_shift_iso (Finset.mem_insert_self _ _) hi.some
  exact hp j hj (by omega)

end Twists

section Purity

open WeilSheaf

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]
  {ι : PadicAlgCl l →+* ℂ} {w : ℝ} {ψ : AddChar k₀ (PadicAlgCl l)}
  {D P : LisseOnDenseOpen k₀ l}

private theorem pure_of_filtration {U : Scheme.{u}} [U.Over (Spec (.of k₀))]
    [LocallyOfFiniteType (U ↘ Spec (.of k₀))] {F : WeilSheaf k₀ l U}
    (hf : (isLissePunctuallyPure ι).filtrationClosure F) (hi : F.IsIrreducibleLisse) :
    ∃ v, F.IsPunctuallyPureOfWeight ι v := by
  induction hf with
  | of_isZero h => exact (hi.2.1 h).elim
  | of_mono i h hq ih =>
    rcases hi.2.2 _ i inferInstance (IsLisse.of_filtrationClosure_isLissePunctuallyPure h)
      with hz | he
    · have := cokernel.π_of_zero (hz.eq_of_src i 0)
      obtain ⟨v, hv⟩ := hq.2
      exact ⟨v, hv.of_epi (inv (cokernel.π i))⟩
    · obtain ⟨v, hv⟩ := ih (hi.of_iso (asIso i).symm)
      exact ⟨v, hv.of_epi i⟩

private theorem pure_of_mixed (h : P.sheaf.IsMixed ι) (hi : P.sheaf.IsIrreducibleLisse) :
    ∃ v, P.sheaf.IsPunctuallyPureOfWeight ι v := by
  obtain ⟨V, hV, hf⟩ := h.exists_opens_filtrationClosure_isLissePunctuallyPure
  have := P.isDominant_opens_ι V hV
  have := V.locallyOfFiniteType (k₀ := k₀)
  obtain ⟨v, hv⟩ := pure_of_filtration (hf V le_rfl) (hi.upperStar_of_isDominant V.ι)
  exact ⟨v, P.lisse.isPunctuallyPureOfWeight_of_upperStar V.ι hv⟩

private theorem partner_correction (hFT : D.IsFourierPartner ψ P) :
    Nonempty (LisseOnDenseOpen.FourierCorrection ψ D P) := by
  obtain ⟨B, _, ⟨eB⟩⟩ := D.exists_isLisse_iso_fourierTransform_boundarySheaf ψ
  exact ⟨LisseOnDenseOpen.fourierCorrectionOfIso eB hFT.some⟩

private theorem pure_kernel (ψ : AddChar k₀ (PadicAlgCl l))
    {A : WeilSheaf k₀ l (affineLine k₀)} (hw : A.IsPunctuallyPureOfWeight ι w) :
    (fourierKernelTensor ψ A).IsPunctuallyPureOfWeight ι (0 + w) :=
  IsPunctuallyPureOfWeight.tensorObj (isLisse_fourierKernel ψ)
    (isPunctuallyPureOfWeight_fourierKernel ι ψ)
    (hw.upperStar (affinePlane.fst k₀))

private theorem mixed_snd {K : WeilSheaf k₀ l (affinePlane k₀)}
    (hK : K.IsPunctuallyPureOfWeight ι w) :
    ((higherLowerShriek k₀ l (affinePlane.snd k₀) 1).obj K).IsMixedOfWeightsAtMost ι
      (w + (1 : ℕ)) :=
  hasDirectImageWeightBound_over_finiteField ι (affinePlane.snd k₀) w K
    hK.isMixedOfWeightsAtMost 1

/-- The transform of the zero extension surjects onto the direct image of the partner.
Apply the direct-image weight theorem to the kernel before taking this quotient. -/
private theorem mixed_fourierPartner (hw : D.sheaf.IsPunctuallyPureOfWeight ι w)
    (hFT : D.IsFourierPartner ψ P) : P.sheaf.IsMixedOfWeightsAtMost ι (w + 1) := by
  obtain ⟨c⟩ := partner_correction hFT
  have hx : D.extensionByZero.IsPunctuallyPureOfWeight ι w := hw.extensionByZero D.j
  have h := mixed_snd (pure_kernel ψ hx)
  have he := higherLowerShriekFourierKernelTensorIso c.fourierTransformExtensionByZeroIso
  have := c.shortExact.epi_g
  have hP := ((h.of_iso he).of_epi c.seq.g).of_iso c.isoDirectImage
  simpa only [zero_add, Nat.cast_one] using
    (hP.upperStar P.j).of_iso P.nonempty_upperStar_directImage_iso.some

/-- Once a Fourier partner exists, purity and the weight increment follow without
a separate nonexceptionality test, including for rank-one inputs. -/
theorem pure_fourierPartner (hψ : ψ ≠ 1) (hi : D.sheaf.IsIrreducibleLisse)
    (hw : D.sheaf.IsPunctuallyPureOfWeight ι w) (hFT : D.IsFourierPartner ψ P) :
    P.sheaf.IsPunctuallyPureOfWeight ι (w + 1) := by
  obtain ⟨v, hv⟩ := pure_of_mixed (P := P) (mixed_fourierPartner hw hFT).isMixed
    (KatzMC.isIrreducibleLisse_fourierPartner hψ hi hFT)
  rwa [← eq_add_one_of_isFourierPartner ψ ι hψ D P hi.2.1 hw hFT hv]

private theorem weights_along {ι : PadicAlgCl l →+* ℂ} {w : ℝ}
    {U : Scheme.{u}} [U.Over (Spec (.of k₀))] (i : U ⟶ P.U)
    [IsOpenImmersion i] [QuasiCompact i] [IsDominant i] [i.IsOver (Spec (.of k₀))]
    (hw : P.sheaf.HasWeightsAtMost ι w) : (KatzMC.restrictAlong P i).sheaf.HasWeightsAtMost ι w :=
  hw.upperStar i

private theorem weights_restrict {ι : PadicAlgCl l →+* ℂ} {w : ℝ}
    (hw : P.sheaf.HasWeightsAtMost ι w) : P.restrictToGm.sheaf.HasWeightsAtMost ι w :=
  have := KatzMC.isDominant_puncturedOpen P
  weights_along (KatzMC.puncturedOpen P).ι hw

variable [Fact (ringChar k₀ ≠ 2)]

private theorem weights_twist {ι : PadicAlgCl l →+* ℂ} {w : ℝ}
    {U : Scheme.{u}} [U.Over (Spec (.of k₀))] (f : U ⟶ gmScheme k₀)
    [f.IsOver (Spec (.of k₀))] {F : WeilSheaf k₀ l U} (hw : F.HasWeightsAtMost ι w) :
    (KatzMC.kummerTwist f F).HasWeightsAtMost ι w := by
  have hK := (isPunctuallyPureOfWeight_quadraticKummerPullback l f ι).hasWeightsAtMost
  have ht := WeilSheaf.HasWeightsAtMost.tensorObj (isLisse_quadraticKummerPullback l f) hK hw
  rw [zero_add] at ht
  exact ht

private theorem correction_weights {ι : PadicAlgCl l →+* ℂ} {w : ℝ}
    (hw : P.sheaf.HasWeightsAtMost ι w) :
    P.kummerTwist.boundarySheaf.HasWeightsAtMost ι w ∧
      P.boundarySheaf.HasWeightsAtMost ι w :=
  ⟨P.kummerTwist.hasWeightsAtMost_boundarySheaf
    (weights_twist (KatzMC.puncturedCoordinate P) (weights_restrict (P := P) hw)),
    P.hasWeightsAtMost_boundarySheaf hw⟩

end Purity

section BoundaryRank

open Scheme.FiniteEtale

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]

/-- At a missing point the direct image stalk is the subspace fixed by inertia.
At a point of the open it has the full rank. -/
theorem finrank_stalk_directImage_le (D : LisseOnDenseOpen k₀ l)
    (a : D.U.finitePoints) (x : (affineLine k₀).finitePoints) :
    Module.finrank (PadicAlgCl l) (D.directImage.stalk x).carrier ≤
      Module.finrank (PadicAlgCl l) (D.sheaf.stalk a).carrier := by
  have : SmoothOfRelativeDimension 1 (affineLine k₀ ↘ Spec (.of k₀)) := by
    simpa using AffineSpace.smoothOfRelativeDimension_over PUnit.{u + 1} (Spec (.of k₀))
  have := SmoothOfRelativeDimension.smooth 1 (affineLine k₀ ↘ Spec (.of k₀))
  have : GeometricallyConnected (affineLine k₀ ↘ Spec (.of k₀)) :=
    GeometricallyConnected.of_geometricallyIrreducible _
  have : IsCurve (affineLine k₀ ↘ Spec (.of k₀)) :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension
          (affineLine k₀ ↘ Spec (.of k₀)) 1 }
  have : IsCurve (D.U ↘ Spec (.of k₀)) :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension
          (D.U ↘ Spec (.of k₀)) 1 }
  obtain ⟨s⟩ := (D.U ↘ Spec (.of k₀)).nonempty_algebraicClosure_point
  obtain ⟨GU, _, _⟩ := exists_isFundamentalGroup s
  obtain ⟨GC, _, _⟩ := exists_isFundamentalGroup (s ≫ D.j)
  obtain ⟨e, ho, hb⟩ :=
    WeilGroup.exists_equivalence_isLisse_stalk_directImage_boundaryStalk_eq_invariants
      (l := l) D.j s GU (Iso.refl _) GC
  obtain ⟨ea, _⟩ := ho ⟨D.sheaf, D.lisse⟩ a
  have := Module.Finite.equiv ea
  rw [ea.finrank_eq]
  by_cases hx : x.val ∈ Set.range D.j.base
  · obtain ⟨b, he⟩ := hx
    let y : D.U.finitePoints :=
      ⟨b, (Scheme.Hom.mem_finitePoints_iff_of_isIso D.j b).mp (he ▸ x.property)⟩
    obtain ⟨ey, _⟩ := ho ⟨D.sheaf, D.lisse⟩ y
    obtain ⟨f⟩ := WeilSheaf.nonempty_equiv_stalk_directImage D.j D.sheaf y x he
    exact (f.toLinearEquiv.finrank_eq.trans ey.finrank_eq).le
  · obtain ⟨ex, _⟩ := hb ⟨D.sheaf, D.lisse⟩ ⟨x.val, hx⟩ x rfl
    exact ex.finrank_eq.le.trans (Submodule.finrank_le _)

end BoundaryRank

section Initial

/-! If the initial collision twist were geometrically trivial, its trace at each
closed point would be a fixed scalar raised to the degree. Taking norms converts
the character at a root of a monic irreducible polynomial into a character of its
signed evaluation. Multiplicativity extends this identity to every monic polynomial
avoiding the punctures. Interpolating two sets of values in the same degree then
gives opposite signs, even if there are no rational points on the open. -/

open Polynomial

variable {K : Type u} [Field K]

private theorem char_norm [Fintype K] [DecidableEq K] (hK : ringChar K ≠ 2)
    {L : Type u} [Field L] [Fintype L] [DecidableEq L] [Algebra K L] (t : L) :
    quadraticChar K (Algebra.norm K t) = quadraticChar L t := by
  have hL : ringChar L ≠ 2 := (Algebra.ringChar_eq K L) ▸ hK
  apply (quadraticChar_isQuadratic K).eq_of_eq_coe (quadraticChar_isQuadratic L) hL
  rw [← map_intCast (algebraMap K L), quadraticChar_eq_pow_of_char_ne_two' hK,
    quadraticChar_eq_pow_of_char_ne_two' hL, map_pow, FiniteField.algebraMap_norm_eq_pow,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← pow_mul]
  have hd : Fintype.card K - 1 ∣ Fintype.card L - 1 := by
    rw [Module.card_eq_pow_finrank (K := K) (V := L)]
    exact Nat.sub_one_dvd_pow_sub_one _ _
  congr 1
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [mul_left_comm, Nat.two_mul_odd_div_two (FiniteField.odd_card_of_char_ne_two hK),
    Nat.div_mul_cancel hd, Nat.two_mul_odd_div_two (FiniteField.odd_card_of_char_ne_two hL)]

private def signedEval (p : K[X]) (a : K) := (-1) ^ p.natDegree * p.eval a

private theorem norm_root [Finite K] (p : K[X]) (hm : p.Monic) (hi : Irreducible p) :
    ∃ t : FiniteField.galoisExtension K p.natDegree, ∀ a : K,
      Algebra.norm K (t - algebraMap K _ a) = signedEval p a := by
  let L := FiniteField.galoisExtension K p.natDegree
  have : Fact (Irreducible p) := ⟨hi⟩
  have : NeZero p.natDegree := NeZero.of_pos (Irreducible.natDegree_pos hi)
  obtain ⟨c, hc⟩ := CharP.exists K
  have : Fact c.Prime := ⟨CharP.char_is_prime K c⟩
  have hf : Module.finrank K L = p.natDegree :=
    FiniteField.finrank_galoisExtension K _ (NeZero.ne _)
  let e : AdjoinRoot p ≃ₐ[K] L := (FiniteField.algEquivExtension K c _ (AdjoinRoot p)
    (finrank_quotient_span_eq_natDegree (f := p))).trans
      (FiniteField.algEquivExtension K c _ L hf).symm
  let b := AdjoinRoot.powerBasis hi.ne_zero
  have hp : minpoly K b.gen = p := by
    change minpoly K (AdjoinRoot.root p) = _
    rw [AdjoinRoot.minpoly_root hi.ne_zero, hm.leadingCoeff, inv_one, map_one, mul_one]
  refine ⟨e b.gen, fun a ↦ ?_⟩
  have he : e b.gen - algebraMap K L a =
      algebraMap K L (-1) * e (algebraMap K (AdjoinRoot p) a - b.gen) := by
    rw [map_neg, map_one, map_sub, e.commutes, neg_one_mul, neg_sub]
  rw [he, map_mul, Algebra.norm_algebraMap, hf, Algebra.norm_eq_of_algEquiv,
    Algebra.norm_eq_matrix_det b.basis, map_sub, AlgHom.commutes, signedEval]
  have hcp : (Algebra.leftMulMatrix b.basis b.gen).charpoly = p :=
    (charpoly_leftMulMatrix b).trans hp
  exact congrArg ((-1 : K) ^ p.natDegree * ·)
    ((Matrix.eval_charpoly _ _).symm.trans (congrArg (eval a) hcp))

variable [Fintype K] [DecidableEq K] {l : ℕ} [Fact l.Prime]

omit [DecidableEq K] in
private theorem exists_signedEval (f : K → K) :
    ∃ p : K[X], p.Monic ∧ p.natDegree = Fintype.card K ∧ signedEval p = f := by
  classical
  let n := Fintype.card K
  let g := fun a ↦ (-1 : K) ^ n * f a
  let p := Lagrange.interpolate Finset.univ id g
  have hinj : Set.InjOn (id : K → K) (Finset.univ : Finset K) := Function.injective_id.injOn
  have hp : p.degree < n := by
    simpa only [Finset.card_univ] using Lagrange.degree_interpolate_lt g hinj
  have hx : (X : K[X]).degree < (X ^ n : K[X]).degree := by
    rw [degree_X, degree_X_pow]
    exact_mod_cast Fintype.one_lt_card
  have hd : p.degree < (X ^ n - X : K[X]).degree := by
    rwa [degree_sub_eq_left_of_degree_lt hx, degree_X_pow]
  have hn : (X ^ n - X + p).natDegree = n := by
    rw [natDegree_add_eq_left_of_degree_lt hd,
      natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt hx),
      natDegree_X_pow]
  refine ⟨_, ((monic_X_pow n).sub_of_left hx).add_of_left hd, hn, ?_⟩
  funext a
  have he : p.eval a = g a := Lagrange.eval_interpolate_at_node g hinj (Finset.mem_univ a)
  rw [signedEval, hn, eval_add, eval_sub, eval_pow, eval_X, FiniteField.pow_card a, sub_self,
    zero_add, he]
  simp [g, ← mul_assoc, ← mul_pow]

private def signs (l : ℕ) [Fact l.Prime] (x y : K) (Z : Finset K) (f : K → K) : PadicAlgCl l :=
  (quadraticChar K (f x) : PadicAlgCl l) *
    ((∏ z ∈ Z, (quadraticChar K (f z) : PadicAlgCl l)) * quadraticChar K (f y))

private theorem signs_of_monic {x y : K} {Z S : Finset K} {b : PadicAlgCl l}
    (h : ∀ p : K[X], p.Monic → Irreducible p → (∀ z ∈ S, signedEval p z ≠ 0) →
      signs l x y Z (signedEval p) = b ^ p.natDegree)
    (p : K[X]) (hm : p.Monic) (hp : ∀ z ∈ S, signedEval p z ≠ 0) :
    signs l x y Z (signedEval p) = b ^ p.natDegree := by
  by_cases hu : IsUnit p
  · rw [hm.eq_one_of_isUnit hu]
    simp [signs, signedEval]
  obtain ⟨q, hq, hi, r, rfl⟩ := exists_monic_irreducible_factor p hu
  have hr := hq.of_mul_monic_left hm
  have hd := natDegree_mul hi.ne_zero hr.ne_zero
  have he (a : K) : signedEval (q * r) a = signedEval q a * signedEval r a := by
    rw [signedEval, signedEval, signedEval, hd, pow_add, eval_mul, mul_mul_mul_comm]
  simp_rw [he, mul_ne_zero_iff] at hp
  rw [hd, pow_add, ← h q hq hi (fun z hz ↦ (hp z hz).1),
    ← signs_of_monic h r hr (fun z hz ↦ (hp z hz).2)]
  simp only [signs, he, map_mul, Int.cast_mul, Finset.prod_mul_distrib]
  ring
termination_by p.natDegree
decreasing_by
  subst_vars
  have := Irreducible.natDegree_pos hi
  omega

private theorem signs_vary (hK : ringChar K ≠ 2) {x y : K} {Z S : Finset K} (hy : y ∉ Z)
    (hZ : Z.Nonempty) (b : PadicAlgCl l)
    (h : ∀ p : K[X], p.Monic → Irreducible p → (∀ z ∈ S, signedEval p z ≠ 0) →
      signs l x y Z (signedEval p) = b ^ p.natDegree) : False := by
  have hv (f : K → K) (hf : ∀ z, f z ≠ 0) : signs l x y Z f = b ^ Fintype.card K := by
    obtain ⟨p, hm, hd, he⟩ := exists_signedEval f
    rw [← hd, ← he]
    exact signs_of_monic h p hm (by rw [he]; exact fun z _ ↦ hf z)
  have hb := hv (fun _ ↦ 1) (fun _ ↦ one_ne_zero)
  simp only [signs, map_one, Int.cast_one, Finset.prod_const_one, one_mul] at hb
  obtain ⟨v, hv'⟩ := quadraticChar_exists_neg_one hK
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp at hv'
  have hh (a : K) : signs l x y Z (fun z ↦ if z = a then v else 1) = 1 :=
    (hv _ (fun _ ↦ by split <;> simp [hv0])).trans hb.symm
  have hn : (-1 : PadicAlgCl l) ≠ 1 := by norm_num
  by_cases hxy : x = y
  · obtain ⟨a, ha⟩ := hZ
    have hay : y ≠ a := by rintro rfl; contradiction
    have ha' := hh a
    rw [signs, Finset.prod_eq_single_of_mem a ha] at ha'
    · exact hn (by simpa [hxy, hay, hv'] using ha')
    · intro z _ hz
      simp [hz]
  have hprod : ∏ z ∈ Z, (quadraticChar K (if z = y then v else 1) : PadicAlgCl l) = 1 := by
    exact Finset.prod_eq_one fun z hz ↦ by simp [show z ≠ y by rintro rfl; contradiction]
  have hy' := hh y
  rw [signs, hprod] at hy'
  exact hn (by simpa [hxy, hv'] using hy')

end Initial

variable {k₀ : Type u} [Field k₀] [Fintype k₀] [DecidableEq k₀]
  {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]

section Traces

variable [Fact (ringChar k₀ ≠ 2)] (S Z : Finset k₀) (hZ : Z ⊆ S)
  (F : WeilSheaf k₀ l (puncturedAffineLine k₀ S))

/-- The mask in the coefficient field is a product of integer character values. -/
theorem traceFunction_maskTwistOnPunctured (x : k₀) (hx : x ∉ S) :
    (maskTwistOnPunctured S Z hZ F).traceFunction 1 (puncturedAffineLinePoint k₀ S x hx) =
      (∏ z ∈ Z, (quadraticChar k₀ (x - z) : PadicAlgCl l)) *
        F.traceFunction 1 (puncturedAffineLinePoint k₀ S x hx) := by
  rw [maskTwistOnPunctured, KatzMC.traceFunction_kummerTwist,
    ← traceFunction_maskKummerOnPunctured k₀ l S Z hZ x hx]
  rfl

theorem map_traceFunction_maskTwistOnPunctured (ι : PadicAlgCl l →+* ℂ)
    (x : k₀) (hx : x ∉ S) :
    ι ((maskTwistOnPunctured S Z hZ F).traceFunction 1 (puncturedAffineLinePoint k₀ S x hx)) =
      (mask Z x : ℂ) * ι (F.traceFunction 1 (puncturedAffineLinePoint k₀ S x hx)) := by
  simp only [traceFunction_maskTwistOnPunctured, mask, map_mul, map_prod, map_intCast,
    Complex.ofReal_prod, Complex.ofReal_intCast]

end Traces

local notation "L₁" => FiniteField.galoisExtension k₀ 1
local notation "q" => (Fintype.card k₀ : ℝ)

section DegreeOne

/-- A sheaf on the fixed punctured line as a Fourier datum. -/
def puncturedDatum (S : Finset k₀) (F : WeilSheaf k₀ l (puncturedAffineLine k₀ S))
    (hF : F.IsLisse) : LisseOnDenseOpen k₀ l where
  U := puncturedAffineLine k₀ S
  j := puncturedAffineLineIncl k₀ S
  sheaf := F
  lisse := hF

/-- Direct image trace in base field coordinates, including the values at the punctures. -/
def lineValue (D : LisseOnDenseOpen k₀ l) (x : k₀) : PadicAlgCl l :=
  D.directImage.affineLineTraceFunction 1 (algebraMap k₀ L₁ x)

/-- The closed point used for the degree-one trace at a given coordinate. -/
def linePoint (x : k₀) : (affineLine k₀).finitePoints :=
  WeilSheaf.finitePointOfFieldPoint
    ((AffineSpace.fieldPointsEquiv k₀ L₁).symm (algebraMap k₀ L₁ x))

/-- The rank of the direct image at a rational point. -/
def lineRank (D : LisseOnDenseOpen k₀ l) (x : k₀) : ℕ :=
  Module.finrank (PadicAlgCl l) (D.directImage.stalk (linePoint x)).carrier

omit [DecidableEq k₀] in
theorem lineValue_puncturedDatum {S : Finset k₀}
    {F : WeilSheaf k₀ l (puncturedAffineLine k₀ S)} (hF : F.IsLisse)
    (x : k₀) (hx : x ∉ S) :
    lineValue (puncturedDatum S F hF) x =
      F.traceFunction 1 (puncturedAffineLinePoint k₀ S x hx) := by
  rw [lineValue, WeilSheaf.affineLineTraceFunction,
    ← fieldPointsEquiv_puncturedAffineLinePoint k₀ S x hx, Equiv.symm_apply_apply]
  exact WeilSheaf.traceFunction_directImage_mapFieldPoints (puncturedAffineLineIncl k₀ S) F 1 _

omit [DecidableEq k₀] in
theorem norm_lineValue_le {D : LisseOnDenseOpen k₀ l} {ι : PadicAlgCl l →+* ℂ}
    (hw : D.sheaf.IsPunctuallyPureOfWeight ι 0) (x : k₀) :
    ‖ι (lineValue D x)‖ ≤ (lineRank D x : ℝ) := by
  have h := WeilSheaf.norm_map_traceFunction_le
    (D.hasWeightsAtMost_directImage hw.hasWeightsAtMost) 1
    ((AffineSpace.fieldPointsEquiv k₀ L₁).symm (algebraMap k₀ L₁ x))
  rw [zero_div, Real.rpow_zero, one_pow, mul_one] at h
  exact h

variable [Fact (ringChar k₀ ≠ 2)]

omit [DecidableEq k₀] in
/-- The boundary ranks contributing to `correctionValue` at the intermediate Fourier stage,
summed over rational points. The untwisted boundary term at `0` vanishes identically because
`χ(0) = 0`, so only the twisted boundary stalk contributes at `0`. -/
def correctionRank (D : LisseOnDenseOpen k₀ l) : ℕ :=
  ∑ t : k₀, (Module.finrank (PadicAlgCl l)
    (D.kummerTwist.boundarySheaf.stalk (linePoint t)).carrier +
      @ite ℕ (t = 0) (Classical.propDecidable _) 0
        (Module.finrank (PadicAlgCl l) (D.boundarySheaf.stalk (linePoint t)).carrier))

/-- The structure map identifies degree-one coordinates with base field coordinates. -/
def degreeOneEquiv (k₀ : Type u) [Field k₀] [Fintype k₀] :
    k₀ ≃+* FiniteField.galoisExtension k₀ 1 :=
  RingEquiv.ofBijective (algebraMap k₀ (FiniteField.galoisExtension k₀ 1))
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
      (FiniteField.finrank_galoisExtension k₀ 1 one_ne_zero))

omit [Fact (ringChar k₀ ≠ 2)] [Fact (ringChar k₀ ≠ l)] [DecidableEq k₀] in
private theorem fourier_one [Fintype L₁] (ψ : AddChar k₀ (PadicAlgCl l))
    (f : L₁ → PadicAlgCl l) (x : k₀) :
    FiniteField.fourierTransform ψ f (algebraMap k₀ L₁ x) =
      FiniteField.fourierTransform ψ (fun t : k₀ ↦ f (algebraMap k₀ L₁ t)) x := by
  symm
  refine Fintype.sum_equiv (degreeOneEquiv k₀).toEquiv _ _ fun t ↦ ?_
  change f (algebraMap k₀ L₁ t) * ψ (Algebra.trace k₀ k₀ (t * x)) =
    f (algebraMap k₀ L₁ t) * ψ (Algebra.trace k₀ L₁
      (algebraMap k₀ L₁ t * algebraMap k₀ L₁ x))
  rw [Algebra.trace_self_apply, ← map_mul, Algebra.trace_algebraMap,
    FiniteField.finrank_galoisExtension k₀ 1 one_ne_zero, one_smul]

omit [Fact (ringChar k₀ ≠ 2)] in
private theorem quadraticChar_one [Fintype L₁] [DecidableEq L₁] (x : k₀) :
    quadraticChar L₁ (algebraMap k₀ L₁ x) = quadraticChar k₀ x := by
  change quadraticChar L₁ (degreeOneEquiv k₀ x) = _
  simp only [quadraticChar_apply, quadraticCharFun,
    map_eq_zero_iff _ (degreeOneEquiv k₀).injective, IsSquare.map_iff (degreeOneEquiv k₀)]

/-- The degree-one boundary correction in the same coordinates as the necklace. -/
def correctionValue (D : LisseOnDenseOpen k₀ l) (t : k₀) : PadicAlgCl l := by
  classical
  let := Fintype.ofEquiv k₀ (degreeOneEquiv k₀).toEquiv
  exact KatzMC.boundaryCorrection D 1 (algebraMap k₀ L₁ t)

variable {D E P : LisseOnDenseOpen k₀ l} {ψ : AddChar k₀ (PadicAlgCl l)}

/-- Exact inverse-transform formula before applying the complex embedding. -/
theorem lineValue_of_partners (hFT : D.IsFourierPartner ψ P)
    (hInv : P.kummerTwist.IsFourierPartner ψ⁻¹ E) (x : k₀) :
    lineValue E x = quadGaussSum ψ⁻¹ *
      (∑ t, lineValue D t * (quadraticChar k₀ (x - t) : PadicAlgCl l)) -
        FiniteField.fourierTransform ψ⁻¹ (correctionValue P) x := by
  classical
  let := Fintype.ofEquiv k₀ (degreeOneEquiv k₀).toEquiv
  rw [lineValue, KatzMC.affineLineTraceFunction_middleConvolution_eq_sub hFT hInv
    one_ne_zero, fourier_one, fourier_one ψ⁻¹ (KatzMC.boundaryCorrection P 1)]
  simp_rw [quadraticChar_one, fourier_one ψ]
  exact congrArg (· - FiniteField.fourierTransform ψ⁻¹ (correctionValue P) x)
    (fourierTransform_mul_quadraticChar_fourierTransform Fact.out ψ (lineValue D) x)

omit [DecidableEq k₀] in
theorem norm_fourier_correction_le {ι : PadicAlgCl l →+* ℂ}
    (hw : P.sheaf.HasWeightsAtMost ι (0 + 1))
    (ψ : AddChar k₀ (PadicAlgCl l)) (x : k₀) :
    ‖ι (FiniteField.fourierTransform ψ (correctionValue P) x)‖ ≤
      (correctionRank P : ℝ) * Real.sqrt q := by
  classical
  let := Fintype.ofEquiv k₀ (degreeOneEquiv k₀).toEquiv
  rw [FiniteField.fourierTransform, map_sum, correctionRank, Nat.cast_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
  rw [map_mul, norm_mul, AddChar.norm_map_apply_eq_one, mul_one, Nat.cast_add]
  let u := algebraMap k₀ L₁ t
  let y := (AffineSpace.fieldPointsEquiv k₀ L₁).symm u
  obtain ⟨h₁, h₂⟩ := correction_weights (P := P) hw
  have h₁' := WeilSheaf.norm_map_traceFunction_le h₁ 1 y
  have h₂' := WeilSheaf.norm_map_traceFunction_le h₂ 1 y
  rw [Nat.card_eq_fintype_card, zero_add, ← Real.sqrt_eq_rpow, pow_one] at h₁' h₂'
  rw [correctionValue, KatzMC.boundaryCorrection, map_sub, map_mul, add_mul]
  by_cases ht : t = 0
  · have hχ : ι (quadraticChar L₁ u : PadicAlgCl l) = 0 := by simp [u, ht]
    have hite : @ite ℕ (t = 0) (Classical.propDecidable _) 0
        (Module.finrank (PadicAlgCl l) (P.boundarySheaf.stalk (linePoint t)).carrier) = 0 := by
      simp [ht]
    rw [hχ, hite, Nat.cast_zero, zero_mul, zero_mul, add_zero, sub_zero]
    exact h₁'
  · have hite : @ite ℕ (t = 0) (Classical.propDecidable _) 0
        (Module.finrank (PadicAlgCl l) (P.boundarySheaf.stalk (linePoint t)).carrier) =
        Module.finrank (PadicAlgCl l) (P.boundarySheaf.stalk (linePoint t)).carrier := by
      simp [ht]
    rw [hite]
    have hχ : ‖ι (quadraticChar L₁ u : PadicAlgCl l)‖ ≤ 1 := by
      rcases quadraticChar_isQuadratic L₁ u with h | h | h <;> simp [h]
    refine (norm_sub_le _ _).trans (add_le_add h₁' ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hχ).trans h₂'

end DegreeOne

section Regular

variable {S B Z : Finset k₀} {y : k₀} {ι : PadicAlgCl l →+* ℂ}
  {ψ : AddChar k₀ (PadicAlgCl l)} {z : ℂ} {r : ℕ}

/-- Real part of the degree-one trace with an optional scalar phase, extended by zero. -/
def h_raw (ι : PadicAlgCl l →+* ℂ) (F : WeilSheaf k₀ l (puncturedAffineLine k₀ S))
    (x : k₀) (z : ℂ := 1) : ℝ :=
  if hx : x ∉ S then (z * ι (F.traceFunction 1 (puncturedAffineLinePoint k₀ S x hx))).re
  else 0

/-- Divide the inverse-transform output by the Gauss sum and the positive square root.
The optional phase accounts for the preceding stages. -/
def h_mc (ι : PadicAlgCl l →+* ℂ) (ψ : AddChar k₀ (PadicAlgCl l))
    (E : LisseOnDenseOpen k₀ l) (x : k₀) (z : ℂ := 1) : ℝ :=
  (z * (ι (lineValue E x) / ι (quadGaussSum ψ⁻¹))).re / Real.sqrt q

/-- Unit complex factor left over after Tate normalization. -/
def gaussPhase (ι : PadicAlgCl l →+* ℂ) (ψ : AddChar k₀ (PadicAlgCl l)) : ℂ :=
  (Real.sqrt q : ℂ) / ι (quadGaussSum ψ⁻¹)

variable [Fact (ringChar k₀ ≠ 2)]

omit [Fact (ringChar k₀ ≠ l)] in
theorem norm_gaussPhase (hψ : ψ ≠ 1) (ι : PadicAlgCl l →+* ℂ) :
    ‖gaussPhase ι ψ‖ = 1 := by
  rw [gaussPhase, norm_div, norm_quadGaussSum Fact.out (inv_ne_one.mpr hψ), Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), div_self (by positivity)]

omit [Fact (ringChar k₀ ≠ 2)] in
theorem h_mc_eq_normalize (ι : PadicAlgCl l →+* ℂ) (ψ : AddChar k₀ (PadicAlgCl l))
    (E : LisseOnDenseOpen k₀ l) (x : k₀) (z : ℂ) :
    h_mc ι ψ E x z =
      (z * gaussPhase ι ψ * ι (lineValue (KatzMC.normalize E) x)).re := by
  have hs : (Real.sqrt q : ℂ) ≠ 0 := by exact_mod_cast (show Real.sqrt q ≠ 0 by positivity)
  have hq : (Fintype.card k₀ : ℂ) = (Real.sqrt q : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]
  rw [h_mc, ← Complex.div_ofReal_re, gaussPhase, lineValue, lineValue,
    KatzMC.affineLineTraceFunction_normalize, pow_one, Nat.card_eq_fintype_card, map_mul,
    map_inv₀, map_natCast, hq]
  congr 1
  rw [← inv_pow]
  field_simp

/-- The Fourier input associated to a mask on the fixed open. -/
def maskedDatum (S Z : Finset k₀) (hZ : Z ⊆ S)
    (F : WeilSheaf k₀ l (puncturedAffineLine k₀ S)) (hF : F.IsLisse) :
    LisseOnDenseOpen k₀ l :=
  puncturedDatum S _ (isLisse_maskTwistOnPunctured S Z hZ hF)

private def realKernel (ι : PadicAlgCl l →+* ℂ) (z : ℂ) (D : LisseOnDenseOpen k₀ l)
    (x t : k₀) : ℝ :=
  (quadraticChar k₀ (x - t) : ℝ) * (z * ι (lineValue D t)).re

omit [Fact (ringChar k₀ ≠ 2)] in
private theorem boundary_sum_le {D : LisseOnDenseOpen k₀ l}
    (hw : D.sheaf.IsPunctuallyPureOfWeight ι 0)
    (hr : ∀ t ∈ S, lineRank D t ≤ r) (hz : ‖z‖ = 1) (x : k₀) :
    |∑ t ∈ S, realKernel ι z D x t| ≤ (S.card : ℝ) * r := by
  rw [← nsmul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun t ht ↦ ?_)
  rw [realKernel, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (abs_quadraticChar_le_one _)).trans ?_
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, hz, one_mul]
  exact (norm_lineValue_le hw t).trans (Nat.cast_le.mpr (hr t ht))

private theorem split_kernel_sum {F : WeilSheaf k₀ l (puncturedAffineLine k₀ S)}
    (hF : F.IsLisse) (hZ : Z ⊆ S) (ι : PadicAlgCl l →+* ℂ) (z : ℂ) (x : k₀) :
    (∑ t, realKernel ι z (maskedDatum S Z hZ F hF) x t) =
      (∑ t ∈ S, realKernel ι z (maskedDatum S Z hZ F hF) x t) +
        ∑ t, (quadraticChar k₀ (x - t) : ℝ) * (mask Z t * h_raw ι F t z) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S),
    show Finset.univ.filter (· ∈ S) = S by ext; simp]
  congr 1
  refine Eq.trans (Finset.sum_congr rfl ?_) (Finset.sum_filter_of_ne ?_)
  · intro t ht
    have ht' := (Finset.mem_filter.mp ht).2
    rw [realKernel, maskedDatum, lineValue_puncturedDatum _ t ht',
      map_traceFunction_maskTwistOnPunctured, h_raw, dite_eq_left ht', mul_left_comm z]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  · intro t _ ht h
    exact ht (by simp [h_raw, h])

private theorem h_mc_formula {D P E : LisseOnDenseOpen k₀ l} (hψ : ψ ≠ 1)
    (hFT : D.IsFourierPartner ψ P) (hInv : P.kummerTwist.IsFourierPartner ψ⁻¹ E)
    (ι : PadicAlgCl l →+* ℂ) (z : ℂ) (x : k₀) :
    h_mc ι ψ E x z =
      ((∑ t, realKernel ι z D x t) -
        (z * (ι (FiniteField.fourierTransform ψ⁻¹ (correctionValue P) x) /
          ι (quadGaussSum ψ⁻¹))).re) / Real.sqrt q := by
  have hg : ι (quadGaussSum ψ⁻¹) ≠ 0 :=
    (map_ne_zero ι).mpr (quadGaussSum_ne_zero Fact.out (inv_ne_one.mpr hψ))
  rw [h_mc, lineValue_of_partners hFT hInv, map_sub, map_mul, sub_div,
    mul_div_cancel_left₀ _ hg, mul_sub, Complex.sub_re, map_sum, Finset.mul_sum, Complex.re_sum]
  congr 2
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [realKernel, map_mul, map_intCast, ← mul_assoc, mul_comm _ (Int.cast _ : ℂ)]
  simp only [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero]

/-- At a regular step the punctures cost at most `(b + 1)r` before division by `√q`.
The dual-line correction costs at most another `2r`. The direct image formula itself
holds at all points. -/
theorem regular_step_bound_of_partners
    {F : WeilSheaf k₀ l (puncturedAffineLine k₀ (insert y B))} {hF : F.IsLisse}
    {hZ : Z ⊆ insert y B} {P E : LisseOnDenseOpen k₀ l}
    (hψ : ψ ≠ 1) (hw : F.IsPunctuallyPureOfWeight ι 0)
    (hFT : (maskedDatum _ Z hZ F hF).IsFourierPartner ψ P)
    (hInv : P.kummerTwist.IsFourierPartner ψ⁻¹ E)
    {a : (puncturedAffineLine k₀ (insert y B)).finitePoints}
    (hr : Module.finrank (PadicAlgCl l) (F.stalk a).carrier ≤ r)
    (hc : correctionRank P ≤ 2 * r) (hz : ‖z‖ = 1) (x : k₀) :
    |convOp (fun t ↦ mask Z t * h_raw ι F t z) x - h_mc ι ψ E x z| ≤
      ((B.card + 3 : ℝ) * r) / Real.sqrt q := by
  let D := maskedDatum _ Z hZ F hF
  have hwD : D.sheaf.IsPunctuallyPureOfWeight ι 0 :=
    isPunctuallyPureOfWeight_maskTwistOnPunctured _ Z hZ hw
  have hwP := (mixed_fourierPartner hwD hFT).hasWeightsAtMost
  have hb := boundary_sum_le (D := D) (S := insert y B) (r := r) hwD (fun t _ ↦
    (finrank_stalk_directImage_le D a (linePoint t)).trans
      ((finrank_stalk_maskTwistOnPunctured _ Z hZ F a).le.trans hr)) hz x
  have hd : |(z * (ι (FiniteField.fourierTransform ψ⁻¹ (correctionValue P) x) /
      ι (quadGaussSum ψ⁻¹))).re| ≤ 2 * (r : ℝ) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, hz, one_mul, norm_div, norm_quadGaussSum Fact.out (inv_ne_one.mpr hψ)]
    apply (div_le_iff₀ (by positivity : 0 < Real.sqrt q)).mpr
    refine (norm_fourier_correction_le hwP _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Real.sqrt_nonneg _)
  rw [h_mc_formula hψ hFT hInv, split_kernel_sum, convOp, one_div, inv_mul_eq_div,
    ← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
    show ∀ a b c : ℝ, a - (b + a - c) = c - b from fun a b c ↦ by ring]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  refine (abs_sub _ _).trans ((add_le_add hd hb).trans ?_)
  have hcard : ((insert y B).card : ℝ) ≤ B.card + 1 := by
    exact_mod_cast Finset.card_insert_le y B
  nlinarith only [mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg (α := ℝ) r)]

end Regular

section Partner

variable [Fact (ringChar k₀ ≠ 2)] {B Z : Finset k₀} {y : k₀} {ι : PadicAlgCl l →+* ℂ}
  {ψ : AddChar k₀ (PadicAlgCl l)} {z : ℂ} {r : ℕ}

/-- Form for a bundled partner. For a prescribed intermediate open, use
`regular_step_bound_of_partners` with its two Fourier identifications. -/
theorem regular_step_bound_of_mcPartner
    {F : WeilSheaf k₀ l (puncturedAffineLine k₀ (insert y B))} {hF : F.IsLisse}
    {hZ : Z ⊆ insert y B} {E : LisseOnDenseOpen k₀ l}
    (hψ : ψ ≠ 1) (hw : F.IsPunctuallyPureOfWeight ι 0)
    (hP : KatzMC.IsMiddleConvolutionPartner ψ (maskedDatum _ Z hZ F hF) E)
    {a : (puncturedAffineLine k₀ (insert y B)).finitePoints}
    (hr : Module.finrank (PadicAlgCl l) (F.stalk a).carrier ≤ r)
    (hc : correctionRank hP.choose ≤ 2 * r) (hz : ‖z‖ = 1) (x : k₀) :
    |convOp (fun t ↦ mask Z t * h_raw ι F t z) x - h_mc ι ψ E x z| ≤
      ((B.card + 3 : ℝ) * r) / Real.sqrt q := by
  obtain ⟨hFT, hInv⟩ := hP.choose_spec
  exact regular_step_bound_of_partners hψ hw hFT hInv hr hc hz x

end Partner

section Curve

variable [Fact (ringChar k₀ ≠ 2)] {S B Z : Finset k₀} {y x : k₀}
  {ι : PadicAlgCl l →+* ℂ} {z : ℂ} {r : ℕ}

/-- The sheaf for a collision or for the last edge back to the cut point. -/
def collisionTwist (S Z : Finset k₀) (hZ : Z ⊆ S) (x : k₀) (hx : x ∈ S)
    (F : WeilSheaf k₀ l (puncturedAffineLine k₀ S)) :=
  KatzMC.kummerTwist (shiftToGm k₀ S x hx) (maskTwistOnPunctured S Z hZ F)

omit [DecidableEq k₀] in
theorem isLisse_collisionTwist {F : WeilSheaf k₀ l (puncturedAffineLine k₀ S)}
    (hZ : Z ⊆ S) (hx : x ∈ S) (hF : F.IsLisse) :
    (collisionTwist S Z hZ x hx F).IsLisse :=
  KatzMC.isLisse_kummerTwist _ (isLisse_maskTwistOnPunctured _ _ _ hF)

omit [DecidableEq k₀] in
theorem subsingleton_geometricCoinvariants_collisionTwist
    {F : WeilSheaf k₀ l (puncturedAffineLine k₀ S)}
    (hZ : Z ⊆ S) (hx : x ∈ S) (hG : F.IsGeometricallyIrreducible)
    {a : (puncturedAffineLine k₀ S).finitePoints}
    (hr : 2 ≤ Module.finrank (PadicAlgCl l) (F.stalk a).carrier) :
    Subsingleton ((collisionTwist S Z hZ x hx F).geometricCoinvariants
      (isLisse_collisionTwist hZ hx hG.1)).carrier := by
  have : IrreducibleSpace (puncturedAffineLine k₀ S ↘ Spec (.of k₀)).geometricFiber :=
    (puncturedDatum S F hG.1).irreducibleSpace_geometricFiber
  refine subsingleton_geometricCoinvariants_of_geometricallyIrreducible_of_two_le_finrank
    (x := a) (F := collisionTwist S Z hZ x hx F)
    (isGeometricallyIrreducible_kummerTwist _
      (isGeometricallyIrreducible_maskTwistOnPunctured _ _ _ hG)) ?_
  rwa [collisionTwist, KatzMC.finrank_stalk_kummerTwist, finrank_stalk_maskTwistOnPunctured]

omit [DecidableEq k₀] in
/-- The initial twist has an odd multiplicity at the cut point if the two shifts
differ. If they coincide, use any point of the nonempty mask instead. -/
theorem subsingleton_geometricCoinvariants_initial
    {F : WeilSheaf k₀ l (puncturedAffineLine k₀ S)}
    (hZ : Z ⊆ S) (hn : Z.Nonempty) (hy : y ∈ S) (hyZ : y ∉ Z)
    (hx : x ∈ S) (e : shiftKummerOnPunctured k₀ l S y hy ≅ F) :
    Subsingleton ((collisionTwist S Z hZ x hx F).geometricCoinvariants
      (isLisse_collisionTwist hZ hx (geometric_of_shift_iso hy e).1)).carrier := by
  classical
  have hF := geometric_of_shift_iso hy e
  have : IrreducibleSpace (puncturedAffineLine k₀ S ↘ Spec (.of k₀)).geometricFiber :=
    (puncturedDatum S F hF.1).irreducibleSpace_geometricFiber
  let M := collisionTwist S Z hZ x hx F
  have hM : ProEtale.IsIrreducibleAdicLocalSystem M.obj.carrier :=
    isGeometricallyIrreducible_kummerTwist _
      (isGeometricallyIrreducible_maskTwistOnPunctured _ _ _ hF)
  apply coinvariants_of_hom_unit_eq_zero (F := M)
  intro f
  by_contra hf
  have := hM.isIso_of_ne_zero ProEtale.isIrreducibleAdicLocalSystem_unit f hf
  obtain ⟨b, ⟨eb⟩⟩ := WeilSheaf.exists_iso_constantTwist_of_iso_unit (F := M) (asIso f)
  apply signs_vary (x := x) (S := S) Fact.out hyZ hn (b : PadicAlgCl l)
  intro p hm hi hp
  let L := FiniteField.galoisExtension k₀ p.natDegree
  have : Finite L := Module.finite_of_finite k₀
  let := Fintype.ofFinite L
  obtain ⟨t, ht⟩ := norm_root p hm hi
  have ht' (z : k₀) (hz : z ∈ S) : t ≠ algebraMap k₀ L z := by
    intro he
    apply hp z hz
    rw [← ht, he, sub_self, Algebra.norm_zero]
  let pt := (puncturedAffineLinePointsEquiv k₀ S L).symm ⟨t, ht'⟩
  have hn' := (Irreducible.natDegree_pos hi).ne'
  have he : M.traceFunction p.natDegree pt = (b : PadicAlgCl l) ^ p.natDegree := by
    rw [WeilSheaf.traceFunction_eq_of_iso eb, WeilSheaf.traceFunction_constantTwist,
      WeilSheaf.traceFunction_adicConstant, mul_one]
  rw [← he]
  unfold M collisionTwist maskTwistOnPunctured
  rw [KatzMC.traceFunction_kummerTwist, KatzMC.traceFunction_kummerTwist,
    ← WeilSheaf.traceFunction_eq_of_iso e]
  change _ = (shiftKummerOnPunctured k₀ l S x hx).traceFunction _ pt *
    ((maskKummerOnPunctured k₀ l S Z hZ).traceFunction _ pt * _)
  rw [traceFunction_shiftKummerOnPunctured_extension _ _ _ _ _ hn',
    traceFunction_maskKummerOnPunctured_extension _ _ _ _ _ hn',
    traceFunction_shiftKummerOnPunctured_extension _ _ _ _ _ hn']
  have hc (a : k₀) : quadraticChar k₀ (signedEval p a) =
      quadraticChar L (t - algebraMap k₀ L a) := by
    rw [← ht, char_norm Fact.out]
  have hpt : (puncturedAffineLinePointsEquiv k₀ S
      (FiniteField.galoisExtension k₀ p.natDegree) pt).val = t :=
    congrArg Subtype.val (Equiv.apply_symm_apply (puncturedAffineLinePointsEquiv k₀ S L) _)
  simp only [signs, hc, hpt]
  rfl

private theorem collision_trace_re {F : WeilSheaf k₀ l (puncturedAffineLine k₀ S)}
    (hZ : Z ⊆ S) (hx : x ∈ S) (ι : PadicAlgCl l →+* ℂ) (z : ℂ) (t : k₀) (ht : t ∉ S) :
    mask Z t * (quadraticChar k₀ (x - t) : ℝ) * h_raw ι F t z =
      (quadraticChar k₀ (-1) : ℝ) *
        (z * ι ((collisionTwist S Z hZ x hx F).traceFunction 1
          (puncturedAffineLinePoint k₀ S t ht))).re := by
  rw [collisionTwist, KatzMC.traceFunction_kummerTwist, map_mul,
    map_traceFunction_maskTwistOnPunctured]
  have hshift := traceFunction_shiftKummerOnPunctured k₀ l S x hx t ht
  unfold shiftKummerOnPunctured at hshift
  rw [hshift, map_intCast, h_raw, dite_eq_left ht,
    show x - t = -1 * (t - x) by ring, map_mul, Int.cast_mul]
  simp only [Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The unnormalized curve sum. The factor `χ(-1)` accounts for reversing the edge. -/
theorem closing_sum_bound_of_curve (hy : y ∉ B)
    {F : WeilSheaf k₀ l (puncturedAffineLine k₀ (insert y B))}
    (hZ : Z ⊆ insert y B) (hx : x ∈ insert y B)
    (hF : F.IsLisse) (hw : F.IsPunctuallyPureOfWeight ι 0)
    (hcoinv : Subsingleton ((collisionTwist _ Z hZ x hx F).geometricCoinvariants
      (isLisse_collisionTwist hZ hx hF)).carrier)
    (hr : Module.finrank (PadicAlgCl l)
      ((collisionTwist _ Z hZ x hx F).compactlySupportedCohomology 1).carrier ≤ B.card * r)
    (hz : ‖z‖ = 1) :
    |∑ t, mask Z t * (quadraticChar k₀ (x - t) : ℝ) * h_raw ι F t z| ≤
      (B.card : ℝ) * r * Real.sqrt q := by
  let S := insert y B
  let G := collisionTwist S Z hZ x hx F
  have hcard : S.card + 1 - 2 = B.card := by
    rw [show S.card = B.card + 1 from Finset.card_insert_of_notMem hy]
    omega
  have hwG : G.IsPunctuallyPureOfWeight ι 0 :=
    KatzMC.isPunctuallyPureOfWeight_kummerTwist _
      (isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ _ hw)
  have H := norm_sum_puncturedAffineLine_le_of_finrank_le (r := r)
    (isLisse_collisionTwist hZ hx hF) hcoinv hwG (by rwa [hcard])
  rw [hcard, Nat.cast_mul, Nat.card_eq_fintype_card, zero_add, ← Real.sqrt_eq_rpow] at H
  let f (t : k₀) := if ht : t ∉ S then
    ι (G.traceFunction 1 (puncturedAffineLinePoint k₀ S t ht)) else 0
  let s := Finset.univ.filter (· ∉ S)
  have he : (∑ t, mask Z t * (quadraticChar k₀ (x - t) : ℝ) * h_raw ι F t z) =
      (quadraticChar k₀ (-1) : ℝ) * (z * ∑ t ∈ s, f t).re := by
    rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
    refine Eq.trans (Finset.sum_subset (Finset.filter_subset (· ∉ S) _) ?_).symm
      (Finset.sum_congr rfl ?_)
    · intro t _ ht
      have ht' : t ∈ insert y B := by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] using ht
      simp [h_raw, ht']
    · intro t ht
      have ht' := (Finset.mem_filter.mp ht).2
      rw [show f t = _ from dite_eq_left ht']
      exact collision_trace_re hZ hx ι z t ht'
  rw [he, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (abs_quadraticChar_le_one _)).trans ?_
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, hz, one_mul]
  exact H

/-- At a puncture the next trace is zero, so the entire convolution is an error. -/
theorem collision_step_bound_of_curve (hy : y ∉ B)
    {F : WeilSheaf k₀ l (puncturedAffineLine k₀ (insert y B))}
    (hZ : Z ⊆ insert y B) (hx : x ∈ insert y B)
    (hF : F.IsLisse) (hw : F.IsPunctuallyPureOfWeight ι 0)
    (hcoinv : Subsingleton ((collisionTwist _ Z hZ x hx F).geometricCoinvariants
      (isLisse_collisionTwist hZ hx hF)).carrier)
    (hr : Module.finrank (PadicAlgCl l)
      ((collisionTwist _ Z hZ x hx F).compactlySupportedCohomology 1).carrier ≤ B.card * r)
    (hz : ‖z‖ = 1) :
    |convOp (fun t ↦ mask Z t * h_raw ι F t z) x| ≤ (B.card : ℝ) * r := by
  rw [convOp, one_div, inv_mul_eq_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (div_le_iff₀ (by positivity : 0 < Real.sqrt q)).mpr
  simpa only [mul_assoc, mul_left_comm, mul_comm] using
    closing_sum_bound_of_curve hy hZ hx hF hw hcoinv hr hz

end Curve

section Step

variable [Fact (ringChar k₀ ≠ 2)]

/-- One geometric step on the common open. The intermediate open is part of the data,
since removing extra points there changes the two boundary ranks. -/
structure NecklaceKatzStep (ψ : AddChar k₀ (PadicAlgCl l)) (S Z : Finset k₀) (hZ : Z ⊆ S)
    (F G : WeilSheaf k₀ l (puncturedAffineLine k₀ S)) (hF : F.IsLisse) (r : ℕ) where
  /-- Intermediate Fourier transform on the dual line. -/
  dualLine : LisseOnDenseOpen k₀ l
  /-- The unnormalized output is lisse on the prescribed open. -/
  output : WeilSheaf k₀ l (puncturedAffineLine k₀ S)
  lisse : output.IsLisse
  forward : (maskedDatum S Z hZ F hF).IsFourierPartner ψ dualLine
  inverse : dualLine.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum S output lisse)
  normalized : Nonempty (output.constantTwist (WeilSheaf.cyclotomicUnit k₀ l) ≅ G)
  correction : correctionRank dualLine ≤ 2 * r

namespace NecklaceKatzStep

variable {ψ : AddChar k₀ (PadicAlgCl l)} {S Z : Finset k₀} {hZ : Z ⊆ S}
  {F G : WeilSheaf k₀ l (puncturedAffineLine k₀ S)} {hF : F.IsLisse} {r : ℕ}
  (s : NecklaceKatzStep ψ S Z hZ F G hF r) {ι : PadicAlgCl l →+* ℂ}

include s

omit [DecidableEq k₀] in
theorem partner : KatzMC.IsMiddleConvolutionPartner ψ (maskedDatum S Z hZ F hF)
    (puncturedDatum S s.output s.lisse) :=
  ⟨s.dualLine, s.forward, s.inverse⟩

omit [DecidableEq k₀] in
theorem pure_dualLine (hψ : ψ ≠ 1) (hi : F.IsIrreducibleLisse)
    (hw : F.IsPunctuallyPureOfWeight ι 0) :
    s.dualLine.sheaf.IsPunctuallyPureOfWeight ι (0 + 1) :=
  pure_fourierPartner (D := maskedDatum S Z hZ F hF) hψ
    (isIrreducibleLisse_maskTwistOnPunctured _ _ _ hi)
    (isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ _ hw) s.forward

omit [DecidableEq k₀] in
theorem pure (hψ : ψ ≠ 1) (hi : F.IsIrreducibleLisse)
    (hw : F.IsPunctuallyPureOfWeight ι 0) : G.IsPunctuallyPureOfWeight ι 0 := by
  have hi' := KatzMC.isIrreducibleLisse_fourierPartner (D := maskedDatum S Z hZ F hF)
    hψ (isIrreducibleLisse_maskTwistOnPunctured S Z hZ hi) s.forward
  have hout := pure_fourierPartner (inv_ne_one.mpr hψ)
    (KatzMC.isIrreducibleLisse_kummerTwist_sheaf s.dualLine hi')
    (KatzMC.isPunctuallyPureOfWeight_kummerTwist_sheaf s.dualLine (s.pure_dualLine hψ hi hw))
    s.inverse
  rw [add_assoc, one_add_one_eq_two] at hout
  exact (KatzMC.isPunctuallyPureOfWeight_normalize (D := puncturedDatum S s.output s.lisse)
    hout).of_epi s.normalized.some.hom

theorem trace (ι : PadicAlgCl l →+* ℂ) (z : ℂ) (x : k₀) (hx : x ∉ S) :
    h_mc ι ψ (puncturedDatum S s.output s.lisse) x z =
      h_raw ι G x (z * gaussPhase ι ψ) := by
  rw [h_mc_eq_normalize, h_raw, dite_eq_left hx, ← WeilSheaf.traceFunction_eq_of_iso
    s.normalized.some]
  exact congrArg (fun a ↦ (z * gaussPhase ι ψ * ι a).re)
    (lineValue_puncturedDatum (s.lisse.constantTwist (b := WeilSheaf.cyclotomicUnit k₀ l)) x hx)

end NecklaceKatzStep

end Step

section Chain

variable [Fact (ringChar k₀ ≠ 2)]
  {B : Finset k₀} {y : k₀} {k : ℕ} {Z : Fin k → Finset k₀}

omit [Field k₀] [Fintype k₀] [Fact (ringChar k₀ ≠ 2)] in
theorem nextMask_subset (y : k₀) (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B)
    (j : ℕ) (hj : j + 2 ≤ k) : Z ⟨j + 1, by omega⟩ ⊆ insert y B :=
  Finset.Subset.trans (hZ _).2 (Finset.subset_insert _ _)

/-- Geometric data for one cut. The Euler identity is needed only for actual collisions
and the closing edge. All weight bounds and coinvariant vanishings are consequences. -/
structure NecklaceKatzChain (ψ : AddChar k₀ (PadicAlgCl l)) (B : Finset k₀) {k : ℕ}
    (hk : 2 ≤ k) (Z : Fin k → Finset k₀) (y : k₀) (hy : y ∉ B)
    (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B) where
  stage : (j : ℕ) → j + 2 ≤ k → WeilSheaf k₀ l (puncturedAffineLine k₀ (insert y B))
  initial : Nonempty (shiftKummerOnPunctured k₀ l (insert y B) y (Finset.mem_insert_self _ _) ≅
    stage 0 hk)
  geometric_pos : ∀ j hj, 1 ≤ j → (stage j hj).IsGeometricallyIrreducible
  rank : ∀ j hj, 1 ≤ j → ∃ a, Module.finrank (PadicAlgCl l) ((stage j hj).stalk a).carrier =
    necklaceRank B y hy Z hZ j hj
  step : ∀ (j : ℕ) (hj : j + 3 ≤ k),
    NecklaceKatzStep ψ (insert y B) _ (nextMask_subset y hZ j (by omega))
      (stage j (by omega)) (stage (j + 1) hj)
      (stage_geometric initial geometric_pos j (by omega)).1
      (necklaceRank B y hy Z hZ j (by omega))
  euler : ∀ (j : ℕ) (hj : j + 2 ≤ k) (x : k₀) (hx : x ∈ insert y B), j + 3 ≤ k ∨ x = y →
    compactlySupportedEulerChar
      (collisionTwist _ _ (nextMask_subset y hZ j hj) x hx (stage j hj)) =
        -(B.card : ℤ) * necklaceRank B y hy Z hZ j hj

namespace NecklaceKatzChain

variable {ψ : AddChar k₀ (PadicAlgCl l)} {hk : 2 ≤ k} {hy : y ∉ B}
  {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B}
  (C : NecklaceKatzChain ψ B hk Z y hy hZ)

include C

theorem geometric (j : ℕ) (hj : j + 2 ≤ k) : (C.stage j hj).IsGeometricallyIrreducible :=
  stage_geometric C.initial C.geometric_pos j hj

theorem irreducible (j : ℕ) (hj : j + 2 ≤ k) : (C.stage j hj).IsIrreducibleLisse :=
  isIrreducibleLisse_of_geometricallyIrreducible (C.geometric j hj)

theorem pure (hψ : ψ ≠ 1) (ι : PadicAlgCl l →+* ℂ) (j : ℕ) (hj : j + 2 ≤ k) :
    (C.stage j hj).IsPunctuallyPureOfWeight ι 0 := by
  induction j with
  | zero =>
    exact (isPunctuallyPureOfWeight_shiftKummerOnPunctured k₀ l (insert y B) y
      (Finset.mem_insert_self _ _) ι).of_epi C.initial.some.hom
  | succ j ih =>
    exact (C.step j hj).pure hψ (C.irreducible j _) (ih _)

theorem stalk_rank (j : ℕ) (hj : j + 2 ≤ k) :
    ∃ a, Module.finrank (PadicAlgCl l) ((C.stage j hj).stalk a).carrier =
      necklaceRank B y hy Z hZ j hj := by
  by_cases hj0 : j = 0
  · subst j
    obtain ⟨a, _⟩ := (C.stage 0 hk).exists_nontrivial_stalk_of_not_isZero
      (C.irreducible 0 hk).2.1
    obtain ⟨e⟩ := WeilSheaf.nonempty_equiv_stalk_of_iso C.initial.some a
    exact ⟨a, e.toLinearEquiv.finrank_eq.symm.trans
      (finrank_stalk_shiftKummerOnPunctured k₀ l _ y (Finset.mem_insert_self _ _) a)⟩
  exact C.rank j hj (by omega)

theorem rank_ge_two {j : ℕ} (hj : j + 2 ≤ k) (hj1 : 1 ≤ j) :
    ∃ a, 2 ≤ Module.finrank (PadicAlgCl l) ((C.stage j hj).stalk a).carrier := by
  obtain ⟨a, ha⟩ := C.rank j hj hj1
  exact ⟨a, (necklaceRank_ge_two B y hy Z hZ hj1 hj).trans_eq ha.symm⟩

theorem nonexceptional {j : ℕ} (hj : j + 2 ≤ k) (hj1 : 1 ≤ j) :
    (maskTwistOnPunctured _ _ (nextMask_subset y hZ j hj) (C.stage j hj)).IsNonexceptional ψ
      (puncturedAffineLineIncl k₀ (insert y B)) := by
  obtain ⟨a, ha⟩ := C.rank_ge_two hj hj1
  refine isNonexceptional_of_geometricallyIrreducible_of_two_le_finrank
    (D := maskedDatum _ _ (nextMask_subset y hZ j hj) (C.stage j hj) (C.geometric j hj).1)
    (x := a) (isGeometricallyIrreducible_maskTwistOnPunctured _ _ _ (C.geometric j hj)) ?_ ψ
  exact ha.trans_eq (finrank_stalk_maskTwistOnPunctured _ _ _ _ a).symm

theorem coinvariants (j : ℕ) (hj : j + 2 ≤ k) (x : k₀) (hx : x ∈ insert y B) :
    Subsingleton ((collisionTwist _ _ (nextMask_subset y hZ j hj) x hx
      (C.stage j hj)).geometricCoinvariants
        (isLisse_collisionTwist (nextMask_subset y hZ j hj) hx (C.geometric j hj).1)).carrier := by
  by_cases hj0 : j = 0
  · subst j
    exact subsingleton_geometricCoinvariants_initial (nextMask_subset y hZ 0 hk) (hZ _).1
      (Finset.mem_insert_self _ _) (fun hz ↦ hy ((hZ _).2 hz)) hx C.initial.some
  obtain ⟨a, ha⟩ := C.rank_ge_two hj (by omega)
  exact subsingleton_geometricCoinvariants_collisionTwist _ hx (C.geometric j hj) ha

/-- Top cohomology vanishes for each collision twist, including the rank-one stage. -/
theorem subsingleton_h2 (j : ℕ) (hj : j + 2 ≤ k) (x : k₀) (hx : x ∈ insert y B) :
    Subsingleton ((collisionTwist _ _ (nextMask_subset y hZ j hj) x hx
      (C.stage j hj)).compactlySupportedCohomology 2).carrier :=
  subsingleton_compactlySupportedCohomology_two_of_subsingleton_coinvariants
    (isLisse_collisionTwist (nextMask_subset y hZ j hj) hx (C.geometric j hj).1)
    (C.coinvariants j hj x hx)

theorem finrank_h1 (j : ℕ) (hj : j + 2 ≤ k) (x : k₀) (hx : x ∈ insert y B)
    (h : j + 3 ≤ k ∨ x = y) :
    Module.finrank (PadicAlgCl l) ((collisionTwist _ _ (nextMask_subset y hZ j hj) x hx
      (C.stage j hj)).compactlySupportedCohomology 1).carrier =
        B.card * necklaceRank B y hy Z hZ j hj := by
  have he := C.euler j hj x hx h
  have hb : 2 ≤ B.card + 2 := by omega
  have H := finrank_h1_eq_of_eulerChar
    (isLisse_collisionTwist (nextMask_subset y hZ j hj) hx (C.geometric j hj).1)
    (C.coinvariants j hj x hx) (r := necklaceRank B y hy Z hZ j hj) hb
    (by rw [he, show 2 - ((B.card + 2 : ℕ) : ℤ) = -(B.card : ℤ) by omega])
  rwa [Nat.add_sub_cancel] at H

end NecklaceKatzChain

end Chain

section Assembly

variable [Fact (ringChar k₀ ≠ 2)] {ψ : AddChar k₀ (PadicAlgCl l)}
  {B : Finset k₀} {y : k₀} {k : ℕ} {Z : Fin k → Finset k₀} {hk : 2 ≤ k} {hy : y ∉ B}
  {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B}

/-- The phase accumulates multiplicatively. Taking real parts before the next real
convolution is valid because both the mask and the kernel are real. -/
def necklaceSheafTrace_of_katzChain (hψ : ψ ≠ 1) (ι : PadicAlgCl l →+* ℂ)
    (C : NecklaceKatzChain ψ B hk Z y hy hZ) : NecklaceSheafTrace B hk Z y hy hZ where
  traceFn j hj x := h_raw ι (C.stage j hj) x (gaussPhase ι ψ ^ j)
  traceFn_zero_on_sigma j hj x hx := by simp [h_raw, hx]
  traceFn_zero_off_sigma x hx := by
    rw [h_raw, dite_eq_left hx, ← WeilSheaf.traceFunction_eq_of_iso C.initial.some,
      traceFunction_shiftKummerOnPunctured, pow_zero, one_mul, map_intCast, Complex.intCast_re]
  regular_step_bound j hj x hx := by
    let s := C.step j hj
    rw [pow_succ, ← s.trace ι _ x hx]
    obtain ⟨a, ha⟩ := C.stalk_rank j (by omega)
    exact regular_step_bound_of_partners hψ (C.pure hψ ι j _) s.forward s.inverse ha.le
      s.correction
      (by rw [norm_pow, norm_gaussPhase hψ, one_pow]) x
  collision_step_bound j hj x hx := by
    exact collision_step_bound_of_curve hy (nextMask_subset y hZ j (by omega)) hx
      (C.geometric j _).1 (C.pure hψ ι j _) (C.coinvariants j _ x hx)
      (C.finrank_h1 j _ x hx (.inl hj)).le (by rw [norm_pow, norm_gaussPhase hψ, one_pow])
  closing_sum_bound := by
    have hj : k - 2 + 2 ≤ k := by omega
    have hx : y ∈ insert y B := Finset.mem_insert_self _ _
    have he : (⟨k - 1, by omega⟩ : Fin k) = ⟨k - 2 + 1, by omega⟩ := Fin.ext (by
      dsimp
      omega)
    rw [he]
    exact closing_sum_bound_of_curve hy (nextMask_subset y hZ (k - 2) hj) hx
      (C.geometric _ hj).1 (C.pure hψ ι _ hj) (C.coinvariants _ hj y hx)
      (C.finrank_h1 _ hj y hx (.inr rfl)).le (by rw [norm_pow, norm_gaussPhase hψ, one_pow])

end Assembly

/-- The necklace estimate from geometric chains. The coefficient prime and the character
may depend on the field, the cut and the entire tuple of masks. -/
theorem necklace_estimate_of_katzChain
    (hchain : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      Fintype.card K % 4 = 1 → ∀ [Fact (ringChar K ≠ 2)]
      (B : Finset K) (y : K) (hy : y ∉ B) {k : ℕ} (hk : 2 ≤ k) (Z : Fin k → Finset K)
      (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B),
        ∃ (l : ℕ) (_ : Fact l.Prime) (_ : Fact (ringChar K ≠ l)) (ψ : AddChar K (PadicAlgCl l)),
          ψ ≠ 1 ∧ Nonempty (NecklaceKatzChain ψ B hk Z y hy hZ)) :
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
          C * ((a + 1 : ℝ) ^ (k - 2)) * (Fintype.card K : ℝ) ^ (((k : ℝ) + 1) / 2) := by
  apply necklace_estimate_of_sheaf_bounds
  intro K _ _ _ hq B y _
  have : Fact (ringChar K ≠ 2) := ⟨char_ne_two_of_card_mod_four K hq⟩
  constructor
  intro hy k hk Z hZ
  obtain ⟨l, hl, hc, ψ, hψ, ⟨C⟩⟩ := hchain K hq B y hy hk Z hZ
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex l
  exact ⟨necklaceSheafTrace_of_katzChain hψ ι C⟩

end Paley.Arithmetic.NecklaceMC

end
