/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.FourierGeometricIrred
import all Paley.Arithmetic.QuadraticGaussAndConvolution
import all Paley.Arithmetic.MellinModTwoEuler
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.BoundaryStalkInvariantsUnconditional
import WeilConjectures.WeilSheaf.UpperStarLowerStarAdjunctionWeil

/-!
# Lisse loci and boundary ranks in the necklace Fourier calculation

At a missing closed point of full rank the inertia invariants exhaust the generic
stalk. Extend across that point and iterate, keeping the same direct image.
The argument uses the same geometric base point for the invariant calculation
and for descent through the local kernel.

To find the forward lisse locus, sum the Fourier coefficients over each line
defined over the ground field in a finite extension. Orthogonality converts
this into an Artin–Schreier pullback. Interpolation at exponent zero shows
that a quadratic mask preserves equality of the rank sums on different lines.
One line avoids the finite boundary away from zero. The stalk rank bound
then forces equality term by term on every line. Fourier inversion gives
the induction step. This argument uses the trace expansions of the prefixes.

At the first step a collision of two quadratic factors lowers the genus of
the double cover. Purity rules out extending the inverse partner across
such a point with full rank. Excision then gives both origin dimensions.

`localCalculation_iff_origin` isolates the remaining two numerical identities.
The boundary invariant theorem in WeilConjectures gives fixed vectors.
It does not by itself identify how the quadratic eigenspaces change under
middle convolution. The finite quotient formula in Katz, Corollary 3.3.6,
would identify the shortened blocks in `SwitchedRanks`. At infinity the
missing comparison is between the two quotients of a common representation
before and after the quadratic twist, as in the paper's proof of the curve lemma.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

open AlgebraicGeometry CategoryTheory Limits WeilSheaf
open scoped ProEtale

universe u

namespace Paley.Arithmetic.NecklaceLocalFourier

open TameCurveBound QuadraticGauss QuadraticKummer NecklaceMC FourierGeom
open MellinModTwoEuler NecklaceSealing

local notation "E" => PadicAlgCl 2

section Extension

open PreGaloisCategory Scheme Scheme.FiniteEtale ProEtale WeilGroup

variable {K : Type u} [Field K] [Finite K] {C U : Scheme.{u}} [C.Over (Spec (.of K))]
  [U.Over (Spec (.of K))] [IsCurve (C ↘ Spec (.of K))] [GeometricallyConnected (C ↘ Spec (.of K))]
  [ConnectedSpace C] [IsIntegral C] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
  [Smooth (C ↘ Spec (.of K))]
  [IsCurve (U ↘ Spec (.of K))] [GeometricallyConnected (U ↘ Spec (.of K))] [ConnectedSpace U]
  (j : U ⟶ C) [IsOpenImmersion j] [QuasiCompact j] [Nonempty U] [j.IsOver (Spec (.of K))]
  {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)]
  (sU : Spec (.of (AlgebraicClosure K)) ⟶ U)
  (GU : Type u) [Group GU] [TopologicalSpace GU] [IsTopologicalGroup GU] [CompactSpace GU]
  [∀ P, MulAction GU ((fiber sU).obj P)] [IsFundamentalGroup (fiber sU) GU]
  {sC : Spec (.of (AlgebraicClosure K)) ⟶ C} (τ : fiber (sU ≫ j) ≅ fiber sC)
  (GC : Type u) [Group GC] [TopologicalSpace GC] [IsTopologicalGroup GC] [CompactSpace GC]
  [∀ P, MulAction GC ((fiber sC).obj P)] [IsFundamentalGroup (fiber sC) GC]

local notation "M" =>
  universalLisseMonodromy l (Scheme.Hom.geometricFiber (U ↘ Spec (CommRingCat.of K))) K

private lemma all_fixed {G V X Y : Type*} [Group G] [AddCommGroup V]
    [Module (PadicAlgCl l) V] [Module.Finite (PadicAlgCl l) V]
    [AddCommGroup X] [Module (PadicAlgCl l) X] [AddCommGroup Y] [Module (PadicAlgCl l) Y]
    (ρ : Representation (PadicAlgCl l) G V) (H : Subgroup G)
    (i : X ≃ₗ[PadicAlgCl l] Representation.invariants (ρ.comp H.subtype))
    (e : Y ≃ₗ[PadicAlgCl l] V) (h : Module.finrank (PadicAlgCl l) X =
      Module.finrank (PadicAlgCl l) Y) : ∀ g ∈ H, ∀ v, ρ g v = v := by
  have ht := Submodule.eq_top_of_finrank_eq (i.finrank_eq.symm.trans (h.trans e.finrank_eq))
  intro g hg v
  have hv : v ∈ Representation.invariants (ρ.comp H.subtype) := by rw [ht]; exact Submodule.mem_top
  exact (Representation.mem_invariants _ v).1 hv ⟨g, hg⟩

-- Adapted from BoundaryStalkInvariants and UnramifiedBoundary in WeilConjectures.
set_option maxHeartbeats 400000 in
-- Matching the two fundamental representations requires unfolding the chosen base point.
include GU τ GC in
private lemma local_kernel [IsRegular (U ↘ Spec (.of K)).geometricFiber]
    [ConnectedSpace (U ↘ Spec (.of K)).geometricFiber]
    (z : ↥((Set.range j.base)ᶜ)) (x : C.finitePoints)
    (hx : x.val = z.val) (F : WeilSheaf K l U) (hF : F.IsLisse) (a : U.finitePoints)
    (hr : Module.finrank (PadicAlgCl l) (((directImage j).obj F).stalk x).carrier =
      Module.finrank (PadicAlgCl l) (F.stalk a).carrier) :
    ∃ t : Spec (.of (AlgebraicClosure K)) ⟶ (U ↘ Spec (.of K)).geometricFiber,
      ∀ σ : Aut (fiber t), pullbackPathIso (Scheme.Hom.geometricFiberMap
        (toBoundaryOpen (p := C ↘ Spec (.of K)) j z.val)
        (g := (boundaryOpen (p := C ↘ Spec (.of K)) j z.val).ι ≫ C ↘ Spec (.of K))
        (toBoundaryOpen_comp_over j z.val)) σ.asIso = Iso.refl _ →
      ∀ v, (M).rep t ⟨F.obj.carrier, hF⟩ σ v = v := by
  have hjU : j ≫ C ↘ Spec (.of K) = U ↘ Spec (.of K) := comp_over j _
  have : SmoothOfRelativeDimension 1 (U ↘ Spec (.of K)) :=
    hjU ▸ (zero_add 1) ▸ (inferInstance : SmoothOfRelativeDimension (0 + 1) (j ≫ C ↘ Spec (.of K)))
  have : Smooth (U ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  set W := ofFundamentalGroup (U ↘ Spec (.of K)) sU GU
  obtain ⟨B₀⟩ := nonempty_basePointData W
  obtain ⟨ξ, hξ⟩ := exists_comp_eq_of_weaklyEtale_of_surjective (UniversalCover.proj B₀.t)
    (UniversalCover.surjective_proj B₀.t) (genericGeomPoint (U ↘ Spec (.of K)) j)
  set B := BasePointData.ofLift j sU GU B₀ ξ hξ
  obtain ⟨e, h₁, -, -, -, hf⟩ := exists_equivalence_isLisse_of_lisseMonodromy W l M B
    (universalLisseMonodromy_isEquivalenceAt l _ K B.t)
  let A : ObjectProperty.FullSubcategory (fun H : WeilSheaf K l U ↦ H.IsLisse) := ⟨F, hF⟩
  obtain ⟨f, hf⟩ := hf A
  obtain ⟨γ, n, hγ, ⟨N⟩⟩ := exists_boundaryNeighbourhood_conj j sU GU τ GC z x hx
  obtain ⟨L, hL, hLr, hLf⟩ := exists_linearMap_stalk_directImage_fundamentalRep_conj j sU GU τ GC
    B₀ ξ hξ F hF z x hx hγ N
  obtain ⟨eI, -⟩ := Representation.exists_linearEquiv_invariants_of_conj
    (e.functor.obj A).obj.ρ _ f hf
    (boundaryInertia (p := C ↘ Spec (.of K)) (pU := U ↘ Spec (.of K)) j sU GU z)
    (⟨_, hγ⟩ : weilGroup (U ↘ Spec (.of K)) sU GU)
    (boundaryResidueFrobenius j sU GU (comp_over j _) τ GC z) L hL hLr _ hLf
  obtain ⟨ea, -⟩ := h₁ A a
  have := (e.functor.obj A).property.1
  have hI := all_fixed (e.functor.obj A).obj.ρ
    (boundaryInertia (p := C ↘ Spec (.of K)) (pU := U ↘ Spec (.of K)) j sU GU z) eI ea hr
  refine ⟨B.t, fun σ hσ v ↦ ?_⟩
  -- the loop `σ` lies in the local kernel at `z`
  have hmem : (B.geomEquiv σ : W.carrier) ∈
      weilLocalKernel (p := C ↘ Spec (.of K)) (pU := U ↘ Spec (.of K)) j sU GU z.val := by
    refine ⟨?_, (B.geomEquiv σ).property⟩
    have h : B.geomAut σ ∈ fixingSubgroup sU (toBoundaryOpen (p := C ↘ Spec (.of K)) j z.val) GU :=
      BasePointData.geomAut_mem_fixingSubgroup sU GU B _ (toBoundaryOpen_comp_over j z.val) hσ
    have hg := B.weilGroupEquiv_geomHom σ
    refine Subgroup.mem_comap.2 ?_
    have h' : ((MonoidHom.fst _ _).comp (weilGroup (U ↘ Spec (.of K)) sU GU).subtype)
        (B.geomEquiv σ : W.carrier) = B.geomAut σ := congrArg Prod.fst hg
    rw [h']
    exact h
  have hρ := apply_eq_self_of_mem_weilLocalKernel j hjU sU GU τ GC l
    (e.functor.obj A).property.2 z hI hmem
  have key := hf (B.geomEquiv σ) (f.symm v)
  erw [hρ (f.symm v)] at key
  rw [LinearEquiv.apply_symm_apply, fundamentalRep_geometric] at key
  erw [ContinuousMulEquiv.symm_apply_apply] at key
  exact key.symm

end Extension

section Enlarge

open Scheme.FiniteEtale WeilGroup

variable {K : Type u} [Field K] [Finite K] {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)]

private lemma recover {U V C : Scheme.{u}} [U.Over (Spec (.of K))]
    [V.Over (Spec (.of K))] [C.Over (Spec (.of K))]
    [SmoothOfRelativeDimension 1 (V ↘ Spec (.of K))]
    [LocallyOfFiniteType (V ↘ Spec (.of K))] [LocallyOfFiniteType (C ↘ Spec (.of K))]
    (j : U ⟶ C) [IsOpenImmersion j] [QuasiCompact j] [j.IsOver (Spec (.of K))]
    (i : V ⟶ C) [IsOpenImmersion i] [QuasiCompact i] [i.IsOver (Spec (.of K))]
    (k : U ⟶ V) [IsOpenImmersion k] [QuasiCompact k] [k.IsOver (Spec (.of K))]
    (hk : Dense (Set.range k.base)) (he : k ≫ i = j)
    {F : WeilSheaf K l U} {G : WeilSheaf K l V} (hG : G.IsLisse)
    (e : (upperStar k).obj G ≅ F) :
    Nonempty ((directImage i).obj G ≅ (directImage j).obj F) := by
  subst j
  obtain ⟨u⟩ := hG.nonempty_iso_directImage_upperStar k hk
  exact ⟨(directImage i).mapIso (u ≪≫ (directImage k).mapIso e) ≪≫
    (WeilSheaf.lowerStarCompIso k i).app F⟩

private lemma extend_factor {U V C : Scheme.{u}} [U.Over (Spec (.of K))]
    [V.Over (Spec (.of K))] [C.Over (Spec (.of K))]
    [SmoothOfRelativeDimension 1 (V ↘ Spec (.of K))]
    [LocallyOfFiniteType (V ↘ Spec (.of K))] [LocallyOfFiniteType (C ↘ Spec (.of K))]
    [QuasiCompact (V ↘ Spec (.of K))] [GeometricallyConnected (V ↘ Spec (.of K))]
    [IsLocallyNoetherian (U ↘ Spec (.of K)).geometricFiber]
    [CompactSpace (U ↘ Spec (.of K)).geometricFiber]
    [IsRegular (U ↘ Spec (.of K)).geometricFiber]
    [ConnectedSpace (U ↘ Spec (.of K)).geometricFiber]
    (j : U ⟶ C) [IsOpenImmersion j] [QuasiCompact j] [j.IsOver (Spec (.of K))]
    (i : V ⟶ C) [IsOpenImmersion i] [QuasiCompact i] [i.IsOver (Spec (.of K))]
    (k : U ⟶ V) [IsOpenImmersion k] [QuasiCompact k] [k.IsOver (Spec (.of K))]
    (hk : Dense (Set.range k.base)) (he : k ≫ i = j)
    {F : WeilSheaf K l U} (hF : F.IsLisse)
    (t : Spec (.of (AlgebraicClosure K)) ⟶ (U ↘ Spec (.of K)).geometricFiber)
    (h : ∀ σ : Aut (fiber t), pullbackPathIso (Scheme.Hom.geometricFiberMap k
      (comp_over k (Spec (.of K)))) σ.asIso = Iso.refl _ →
      ∀ v, (ProEtale.universalLisseMonodromy l (U ↘ Spec (.of K)).geometricFiber K).rep t
        ⟨F.obj.carrier, hF⟩ σ v = v) :
    ∃ G : WeilSheaf K l V, G.IsLisse ∧
      Nonempty ((directImage i).obj G ≅ (directImage j).obj F) := by
  have := SmoothOfRelativeDimension.smooth 1 (V ↘ Spec (.of K))
  obtain ⟨G, hG, ⟨e⟩⟩ := exists_isLisse_upperStar_iso_of_rep_eq_self k hk hF t
    fun σ hσ v ↦ h σ (congrArg Aut.asIso (MonoidHom.mem_ker.1 hσ)) v
  exact ⟨G, hG, recover j i k hk he hG e⟩

variable {C U : Scheme.{u}} [C.Over (Spec (.of K))]
  [U.Over (Spec (.of K))] [IsCurve (C ↘ Spec (.of K))] [GeometricallyConnected (C ↘ Spec (.of K))]
  [ConnectedSpace C] [IsIntegral C] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
  [Smooth (C ↘ Spec (.of K))]
  [IsCurve (U ↘ Spec (.of K))] [GeometricallyConnected (U ↘ Spec (.of K))] [ConnectedSpace U]
  (j : U ⟶ C) [IsOpenImmersion j] [QuasiCompact j] [Nonempty U] [j.IsOver (Spec (.of K))]

set_option maxHeartbeats 400000 in
-- The open and its geometric fibre have several definitionally equal presentations.
private lemma extend_one [IsLocallyNoetherian C] (z : ↥((Set.range j.base)ᶜ)) (x : C.finitePoints)
    (hx : x.val = z.val) (F : WeilSheaf K l U) (hF : F.IsLisse) (a : U.finitePoints)
    (hr : Module.finrank (PadicAlgCl l) (((directImage j).obj F).stalk x).carrier =
      Module.finrank (PadicAlgCl l) (F.stalk a).carrier) :
    ∃ (V : C.Opens) (G : WeilSheaf K l V), G.IsLisse ∧
      insert z.val (Set.range j.base) ⊆ (V : Set C) ∧
      Nonempty ((directImage V.ι).obj G ≅ (directImage j).obj F) := by
  classical
  set p := C ↘ Spec (.of K)
  set V := boundaryOpen (p := p) j z.val
  set k := toBoundaryOpen (p := p) j z.val
  have hkV : k ≫ V.toScheme ↘ Spec (.of K) = U ↘ Spec (.of K) := toBoundaryOpen_comp_over j z.val
  have hkι : k ≫ V.ι = j := by
    simp only [k, toBoundaryOpen_eq]
    exact IsOpenImmersion.lift_fac _ _ _
  have : k.IsOver (Spec (.of K)) := ⟨hkV⟩
  have : IsOpenImmersion k := inferInstanceAs (IsOpenImmersion (toComplOpens _ _ _ _ _))
  have : V.ι.IsOver (Spec (.of K)) := ⟨rfl⟩
  -- `V₀ = U₀ ∪ {z}` is a smooth geometrically connected curve
  have : SmoothOfRelativeDimension 1 (V.toScheme ↘ Spec (.of K)) :=
    (zero_add 1) ▸ (inferInstance : SmoothOfRelativeDimension (0 + 1) (V.ι ≫ p))
  have : Smooth (V.toScheme ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  have : LocallyOfFiniteType (V.toScheme ↘ Spec (.of K)) :=
    inferInstanceAs (LocallyOfFiniteType (V.ι ≫ p))
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace p
  have : CompactSpace V.toScheme := ProEtale.compactSpace_of_isOpenImmersion V.ι
  have : QuasiCompact (V.toScheme ↘ Spec (.of K)) :=
    (quasiCompact_iff_compactSpace _).mpr inferInstance
  have : QuasiSeparated (V.toScheme ↘ Spec (.of K)) :=
    inferInstanceAs (QuasiSeparated (V.ι ≫ p))
  have : Nonempty V.toScheme := ⟨k.base (Nonempty.some inferInstance)⟩
  have : GeometricallyConnected (V.toScheme ↘ Spec (.of K)) := by
    have := GeometricallyIrreducible.of_smooth_of_geometricallyConnected p
    have := GeometricallyIrreducible.comp_of_isOpenImmersion V.ι p
    exact inferInstanceAs (GeometricallyConnected (V.ι ≫ p))
  have : QuasiCompact k := by
    have : QuasiCompact (k ≫ V.toScheme ↘ Spec (.of K)) := by rw [hkV]; infer_instance
    exact QuasiCompact.of_comp k (V.toScheme ↘ Spec (.of K))
  -- `U₀` is dense in the irreducible `V₀`
  have : IrreducibleSpace C := irreducibleSpace_of_smooth (p := p)
  have : IrreducibleSpace V.toScheme := by
    obtain ⟨c⟩ := (inferInstance : Nonempty V.toScheme)
    have hirr : IsIrreducible (V : Set C) :=
      ⟨⟨_, c.property⟩, (IrreducibleSpace.isIrreducible_univ C).isPreirreducible.open_subset
          V.isOpen
        (Set.subset_univ _)⟩
    exact Subtype.irreducibleSpace hirr
  have hkd : Dense (Set.range k.base) :=
    k.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)
  have : IsDominant k := ⟨hkd⟩
  -- the geometric curve `Ū`
  have : Smooth (U ↘ Spec (.of K)) := by rw [← comp_over j (Spec (.of K))]; infer_instance
  obtain ⟨s⟩ := (U ↘ Spec (.of K)).nonempty_algebraicClosure_point
  obtain ⟨GU, _, _⟩ := exists_isFundamentalGroup s
  obtain ⟨GC, _, _⟩ := exists_isFundamentalGroup (s ≫ j)
  have : ConnectedSpace (U ↘ Spec (.of K)).geometricFiber :=
    GeometricallyConnected.geometrically_connectedSpace (f := U ↘ Spec (.of K))
      (Scheme.specAlgebraicClosure K).hom (U ↘ Spec (.of K)).geometricFiberProj
      (U ↘ Spec (.of K)).geometricFiberToAlgebraicClosure (IsPullback.of_hasPullback _ _)
  have : Smooth (U ↘ Spec (.of K)).geometricFiberToAlgebraicClosure :=
    smooth_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback (U ↘ Spec (.of K)) (Scheme.specAlgebraicClosure K).hom)
      (by infer_instance)
  have := IsRegular.of_smooth (U ↘ Spec (.of K)).geometricFiberToAlgebraicClosure
  obtain ⟨t, hFt⟩ := local_kernel j s GU (Iso.refl _) GC z x hx F hF a hr
  obtain ⟨G, hG, he⟩ := extend_factor j V.ι k hkd hkι hF t hFt
  refine ⟨V, G, hG, ?_, he⟩
  intro w hw
  exact (mem_boundaryOpen_iff (p := p) (z := z.val) (x := w) j).2 (Set.mem_insert_iff.mp hw).symm

end Enlarge

section Presentation

variable {K : Type u} [Field K] [Finite K] {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)]

local notation "π₀" => (affineLine K ↘ Spec (CommRingCat.of K))

private lemma boundary_finite (D : LisseOnDenseOpen K l) {x : affineLine K}
    (hx : x ∉ Set.range D.j.base) : x ∈ (affineLine K).finitePoints := by
  rw [(π₀).finitePoints_eq_closedPoints]
  have : JacobsonSpace (affineLine K) := LocallyOfFiniteType.jacobsonSpace (π₀)
  exact isClosed_singleton_of_mem_of_finite D.j.isOpenEmbedding.isOpen_range.isClosed_compl
    D.finite_compl_range hx

private lemma rank_on_open (D : LisseOnDenseOpen K l) (x : (affineLine K).finitePoints)
    (hx : x.val ∈ Set.range D.j.base) (a : D.U.finitePoints) :
    Module.finrank (PadicAlgCl l) (D.directImage.stalk x).carrier =
      Module.finrank (PadicAlgCl l) (D.sheaf.stalk a).carrier := by
  obtain ⟨b, hb⟩ := hx
  let y : D.U.finitePoints :=
    ⟨b, (Scheme.Hom.mem_finitePoints_iff_of_isIso D.j b).mp (hb ▸ x.property)⟩
  obtain ⟨e⟩ := nonempty_equiv_stalk_directImage D.j D.sheaf y x hb
  obtain ⟨f⟩ := nonempty_equiv_stalk_directImage D.j D.sheaf a (D.j.mapFinitePoints a) rfl
  exact le_antisymm (finrank_stalk_directImage_le D a x)
    (f.toLinearEquiv.finrank_eq.symm.le.trans
      ((finrank_stalk_directImage_le D y _).trans_eq e.toLinearEquiv.finrank_eq.symm))

private lemma enlarge (D : LisseOnDenseOpen K l) (x : (affineLine K).finitePoints)
    (hx : x.val ∉ Set.range D.j.base) (a : D.U.finitePoints)
    (hr : Module.finrank (PadicAlgCl l) (D.directImage.stalk x).carrier =
      Module.finrank (PadicAlgCl l) (D.sheaf.stalk a).carrier) :
    ∃ P : LisseOnDenseOpen K l, insert x.val (Set.range D.j.base) ⊆ Set.range P.j.base ∧
      Nonempty (P.directImage ≅ D.directImage) := by
  have : SmoothOfRelativeDimension 1 (π₀) := by
    simpa using AffineSpace.smoothOfRelativeDimension_over PUnit.{u + 1} (Spec (.of K))
  have := SmoothOfRelativeDimension.smooth 1 (π₀)
  have : GeometricallyConnected (π₀) := GeometricallyConnected.of_geometricallyIrreducible _
  have : IsCurve (π₀) :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension (π₀) 1 }
  have : IsCurve (D.U ↘ Spec (.of K)) :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension
          (D.U ↘ Spec (.of K)) 1 }
  obtain ⟨V, G, hG, hs, e⟩ := extend_one D.j ⟨_, hx⟩ x rfl D.sheaf D.lisse a hr
  have hd : IsDominant V.ι := by
    constructor
    rw [DenseRange, Scheme.Opens.range_ι]
    exact D.j.denseRange.mono ((Set.subset_insert _ _).trans hs)
  refine ⟨{ U := V, j := V.ι, sheaf := G, lisse := hG }, ?_, e⟩
  exact fun w hw ↦ ⟨⟨w, hs hw⟩, rfl⟩

/-- A middle extension admits a lisse presentation containing any set of full-rank
points. It suffices to test the closed points in that set. -/
theorem exists_presentation_of_full_rank (D : LisseOnDenseOpen K l) (T : Set (affineLine K))
    (a : D.U.finitePoints)
    (hr : ∀ x : (affineLine K).finitePoints, x.val ∈ T →
      Module.finrank (PadicAlgCl l) (D.directImage.stalk x).carrier =
        Module.finrank (PadicAlgCl l) (D.sheaf.stalk a).carrier) :
    ∃ P : LisseOnDenseOpen K l, T ⊆ Set.range P.j.base ∧
      Nonempty (P.directImage ≅ D.directImage) := by
  suffices ∀ S : Set (affineLine K), S.Finite → S ⊆ T →
      ∃ P : LisseOnDenseOpen K l, S ∪ Set.range D.j.base ⊆ Set.range P.j.base ∧
        Nonempty (P.directImage ≅ D.directImage) by
    obtain ⟨P, hp, e⟩ := this (T \ Set.range D.j.base)
      (D.finite_compl_range.subset fun _ h ↦ h.2) Set.sdiff_subset
    exact ⟨P, (by grind), e⟩
  intro S hS
  induction S, hS using Set.Finite.induction_on with
  | empty => exact fun _ ↦ ⟨D, by simp, ⟨Iso.refl _⟩⟩
  | @insert x S _ _ ih =>
    intro ht
    obtain ⟨P, hp, ⟨e⟩⟩ := ih ((Set.subset_insert _ _).trans ht)
    by_cases hx : x ∈ Set.range P.j.base
    · exact ⟨P, by grind, ⟨e⟩⟩
    let z : (affineLine K).finitePoints := ⟨x, boundary_finite P hx⟩
    let y := D.j.mapFinitePoints a
    have hy : y.val ∈ Set.range P.j.base := hp (Or.inr ⟨_, rfl⟩)
    obtain ⟨b, hb⟩ := (P.U ↘ Spec (.of K)).exists_mem_finitePoints
    obtain ⟨Q, hq, ⟨f⟩⟩ := enlarge P z hx ⟨b, hb⟩ (by
      exact (nonempty_equiv_stalk_of_iso e z).some.toLinearEquiv.finrank_eq.trans
        ((hr z (ht (Set.mem_insert _ _))).trans
          ((rank_on_open D y ⟨_, rfl⟩ a).symm.trans
            ((nonempty_equiv_stalk_of_iso e y).some.toLinearEquiv.finrank_eq.symm.trans
              (rank_on_open P y hy _)))))
    exact ⟨Q, (by rw [Set.insert_union]; exact (Set.insert_subset_insert hp).trans hq), ⟨f ≪≫ e⟩⟩

end Presentation

section Orthogonality

open FiniteField

variable {K L : Type u} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
  {ψ : AddChar K E}

open scoped Classical in
private lemma orthogonal_sum (hψ : ψ ≠ 1) (y : L) :
    ∑ t : L, ψ⁻¹ (Algebra.trace K L (y * (t ^ Fintype.card K - t))) =
      if y ∈ Set.range (algebraMap K L) then (Fintype.card L : E) else 0 := by
  classical
  let σ := frobeniusAlgEquivOfAlgebraic K L
  have h : ∀ t, Algebra.trace K L (y * (t ^ Fintype.card K - t)) =
      Algebra.trace K L ((σ.symm y - y) * t) := by
    intro t
    rw [mul_sub, sub_mul, map_sub, map_sub, ← Algebra.trace_eq_of_algEquiv σ (σ.symm y * t),
      map_mul σ, AlgEquiv.apply_symm_apply]
    rfl
  have he : σ.symm y = y ↔ y ∈ Set.range (algebraMap K L) := by
    rw [AlgEquiv.symm_apply_eq, eq_comm]
    exact frobeniusAlgEquivOfAlgebraic_apply_eq_self_iff K L
  simp_rw [h]
  simpa only [he, AddChar.compTrace_apply] using
    AddChar.sum_compTrace_sub_mul (inv_ne_one.mpr hψ) (σ.symm y) y

/-- Summing the Fourier transform on a line over the ground field amounts to
pulling the input back by a scaled Artin–Schreier map. -/
theorem sum_fourierTransform_line (hψ : ψ ≠ 1) (f : L → E) (b : L) (hb : b ≠ 0) :
    ∑ a : K, FiniteField.fourierTransform ψ f (algebraMap K L a * b) =
      ∑ t : L, f ((t ^ Fintype.card K - t) / b) := by
  classical
  let g := FiniteField.fourierTransform ψ f
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_pos (α := L)).ne' :
    (Fintype.card L : E) ≠ 0)
  rw [Finset.mul_sum, Finset.mul_sum]
  simp_rw [← fourierTransform_inv_fourierTransform hψ f]
  change _ = ∑ t : L, ∑ y : L, g y * ψ⁻¹ (Algebra.trace K L
    (y * ((t ^ Fintype.card K - t) / b)))
  rw [Finset.sum_comm]
  let m := Equiv.mulRight₀ b hb
  rw [← Equiv.sum_comp m]
  have he (y : L) : (∑ t : L, g (m y) * ψ⁻¹ (Algebra.trace K L
      (m y * ((t ^ Fintype.card K - t) / b)))) =
      if y ∈ Set.range (algebraMap K L) then Fintype.card L * g (y * b) else 0 := by
    change (∑ t : L, g (y * b) * ψ⁻¹ (Algebra.trace K L
      (y * b * ((t ^ Fintype.card K - t) / b)))) = _
    simp_rw [mul_assoc y b, mul_div_cancel₀ _ hb, ← Finset.mul_sum, orthogonal_sum hψ]
    split <;> simp [mul_comm]
  simp_rw [he]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun a _ ↦ algebraMap K L a) (fun a _ ↦ ?_)
    (fun _ _ _ _ h ↦ (algebraMap K L).injective h) ?_ (fun _ _ ↦ rfl)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, rfl⟩
  · intro y hy
    obtain ⟨a, rfl⟩ := (Finset.mem_filter.mp hy).2
    exact ⟨a, Finset.mem_univ _, rfl⟩

end Orthogonality

open FiniteField

attribute [local instance] extensionFintype extensionDecidableEq

section Pullback

open MvPolynomial

variable {K : Type u} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]

local notation "L" n:max => galoisExtension K n

private def arg (q : ℕ) (b : K) (n : ℕ) (x : L n) : L n :=
  (x ^ q - x) / algebraMap K _ b

-- Polynomial substitution in the character-sum expansion.
omit [Fact (ringChar K ≠ 2)] in
private lemma pull_arg {f : Family K} (hf : Expansion f) (q : ℕ) (b : K) :
    Expansion fun n x ↦ f n (arg q b n x) := by
  induction hf with
  | @basic ι _ _ P =>
    let u : Option ι → MvPolynomial (Option ι) K :=
      fun i ↦ match i with
      | none => (X none ^ q - X none) * C b⁻¹
      | some j => X (some j)
    refine (Expansion.basic (aeval u P)).congr ?_
    intro n _ x
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have he : (fun i ↦ aeval (consPoint x v) (u i)) = consPoint (arg q b n x) v := by
      funext i
      cases i with
      | none =>
        simp only [u, map_mul, map_sub, map_pow, aeval_X, aeval_C, map_inv₀]
        exact (div_eq_mul_inv _ _).symm
      | some j => exact aeval_X _ _
    rw [comp_aeval_apply, he]
  | sub _ _ ih ig => exact ih.sub ig
  | scale hb _ ih => exact ih.scale hb
  | congr _ he ih => exact ih.congr fun n hn _ ↦ he n hn _

private lemma sign_difference {f : Family K} (hf : Expansion f) (q : ℕ) (b a : K) :
    Vanishes fun n ↦ ∑ x : L n, (shift a n (arg q b n x) * f n x -
      shift a n (arg q b n x) ^ 2 * f n x) := by
  induction hf with
  | @basic ι _ _ P =>
    let R : MvPolynomial (Option ι) K :=
      (X none ^ q - X none) * C b⁻¹ - C a
    refine ((affine_sign (R * P)).sub (affine_sign (R ^ 2 * P))).congr ?_
    intro n _
    rw [sum_option, sum_option, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    unfold atom
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    let w := consPoint x v
    have he : signAt (aeval w R) = shift a n (arg q b n x) := by
      unfold R
      simp only [map_sub, map_mul, map_pow, aeval_X, aeval_C, map_inv₀]
      rw [arg, div_eq_mul_inv]
      rfl
    change signAt (aeval w (R * P)) - signAt (aeval w (R * P)) ^ 2 -
      (signAt (aeval w (R ^ 2 * P)) - signAt (aeval w (R ^ 2 * P)) ^ 2) = _
    simp only [map_mul, map_pow, pow_two (aeval w R), NecklaceSealing.sign_mul, he]
    by_cases hx : arg q b n x - algebraMap K (L n) a = 0
    · simp [shift, hx, NecklaceSealing.sign_zero]
    have hs : shift a n (arg q b n x) ^ 2 = 1 :=
      sign_square _ hx
    rw [← pow_two, mul_pow, hs, one_mul]
    ring
  | sub _ _ ih ig =>
    refine (ih.sub ig).congr fun n _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  | scale hb _ ih =>
    refine (ih.mul hb).congr fun n _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  | congr _ he ih => exact ih.congr fun n hn ↦ by simp only [he n hn]

private lemma mask_difference {f : Family K} (hf : Expansion f) (q : ℕ) (b : K)
    (Z : Finset K) (hz : ∀ n x, ¬ Good Z x → f n x = 0) :
    Vanishes fun n ↦ ∑ x : L n,
      (mult Z n (arg q b n x) * f n (arg q b n x) - f n (arg q b n x)) := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    refine ⟨_, Series.zero, rfl, fun n _ ↦ ?_⟩
    simp [mult]
  | @insert a Z ha ih =>
    have h₁ := sign_difference (pull_arg (hf.mult_mul Z) q b) q b a
    have h₂ := ih fun n x hx ↦ hz n x fun h ↦ hx fun z h' ↦ h z (Finset.mem_insert_of_mem h')
    have h₀ : Vanishes (fun _ ↦ 0) := ⟨_, Series.zero, rfl, fun _ _ ↦ rfl⟩
    refine (h₁.sub (h₀.sub h₂)).congr fun n _ ↦ ?_
    rw [zero_sub, sub_neg_eq_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    let t := arg q b n x
    have hm : mult (insert a Z) n t = shift a n t * mult Z n t := Finset.prod_insert ha
    rw [hm]
    by_cases he : t = algebraMap K (L n) a
    · have he' := hz n t fun h ↦ h a (Finset.mem_insert_self _ _) he
      rw [he']
      ring
    rw [show shift a n t ^ 2 = 1 from sign_square _ (sub_ne_zero.mpr he)]
    ring

end Pullback

section Lines

variable {K : Type u} [Field K] [Fintype K] {d : ℕ}

local notation "L" n:max => galoisExtension K n
local notation "M" n:max => galoisExtension (galoisExtension K d) n

private def tower (hd : d ≠ 0) (n : ℕ) (hn : n ≠ 0) : L(d * n) ≃+* M n :=
  (extension_equiv (k := K) hd n hn).choose

private lemma tower_base (hd : d ≠ 0) (n : ℕ) (hn : n ≠ 0) (a : K) :
    tower hd n hn (algebraMap K _ a) = algebraMap (L d) (M n) (algebraMap K _ a) :=
  (extension_equiv (k := K) hd n hn).choose_spec a

private def liftPoint (hd : d ≠ 0) (b : L d) (n : ℕ) : L(d * n) :=
  if hn : n ≠ 0 then (tower hd n hn).symm (algebraMap (L d) _ b) else 0

private lemma tower_lift (hd : d ≠ 0) (b : L d) (n : ℕ) (hn : n ≠ 0) :
    tower hd n hn (liftPoint hd b n) = algebraMap (L d) (M n) b := by
  rw [liftPoint, dite_eq_left hn, RingEquiv.apply_symm_apply]

private lemma lift_ne_zero (hd : d ≠ 0) {b : L d} (hb : b ≠ 0) (n : ℕ) (hn : n ≠ 0) :
    liftPoint hd b n ≠ 0 := by
  intro he
  have h := tower_lift hd b n hn
  rw [he, map_zero] at h
  exact hb ((algebraMap (L d) _).injective (h.symm.trans (map_zero _).symm))

private def lineSum (ψ : AddChar K E) (f : Family K) (hd : d ≠ 0) (b : L d) (n : ℕ) :=
  ∑ a : K, FiniteField.fourierTransform ψ (f (d * n)) (algebraMap K _ a * liftPoint hd b n)

private lemma transfer_mask (hd : d ≠ 0) (Z : Finset K) (n : ℕ) (hn : n ≠ 0)
    (x : L(d * n)) :
    mult (Z.image (algebraMap K (L d))) n (tower hd n hn x) = mult Z (d * n) x := by
  unfold mult
  rw [Finset.prod_image (algebraMap K (L d)).injective.injOn]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [shift, shift, ← tower_base hd n hn, ← map_sub, sign_equiv]

private lemma vanish_dilate {f : ℕ → E} (hf : Vanishes f) (m : ℕ) (hm : m ≠ 0) :
    Vanishes fun n ↦ f (m * n) := by
  obtain ⟨g, hg, h0, he⟩ := hf
  exact ⟨_, hg.dilate m, by rw [mul_zero, h0], fun n hn ↦ he _ (mul_ne_zero hm hn)⟩

variable [Fact (ringChar K ≠ 2)] {ψ : AddChar K E}

/-- In the sum of the Fourier coefficients on any line, multiplying by a mask
away from its zeros does not change the interpolated value at exponent zero. -/
private lemma vanish_line (hψ : ψ ≠ 1) {f : Family K} (hf : Expansion f)
    (Z : Finset K) (hz : ∀ n x, ¬ Good Z x → f n x = 0)
    (hd : d ≠ 0) {b : L d} (hb : b ≠ 0) :
    Vanishes fun n ↦ lineSum ψ (fun m x ↦ mult Z m x * f m x) hd b n -
      lineSum ψ f hd b n := by
  obtain ⟨g, hg, he⟩ := hf.transfer hd (tower hd) (tower_base hd)
  have : Fact (ringChar (L d) ≠ 2) := ⟨by rw [← Algebra.ringChar_eq K]; exact Fact.out⟩
  let T := Z.image (algebraMap K (L d))
  let g' : Family (L d) := fun n x ↦ if n = 0 then 0 else g n x
  have hg' : Expansion g' := hg.congr fun n hn _ ↦ (ite_eq_right hn).symm
  have hge (n : ℕ) (hn : n ≠ 0) (x : L(d * n)) :
      g' n (tower hd n hn x) = f (d * n) x := (ite_eq_right hn).trans (he n hn x)
  have hz' (n : ℕ) (x : M n) (hx : ¬ Good T x) : g' n x = 0 := by
    by_cases hn : n = 0
    · exact ite_eq_left hn
    obtain ⟨y, rfl⟩ := (tower hd n hn).surjective x
    rw [hge n hn]
    apply hz
    intro hy
    apply hx
    intro a ha
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha
    rw [← tower_base hd n hn]
    exact (tower hd n hn).injective.ne (hy c hc)
  refine (mask_difference hg' (Fintype.card K) b T hz').congr fun n hn ↦ ?_
  rw [lineSum, lineSum, sum_fourierTransform_line hψ _ _ (lift_ne_zero hd hb n hn),
    sum_fourierTransform_line hψ _ _ (lift_ne_zero hd hb n hn), ← Finset.sum_sub_distrib]
  symm
  refine Fintype.sum_equiv (tower hd n hn).toEquiv _ _ fun x ↦ ?_
  have h : arg (Fintype.card K) b n (tower hd n hn x) =
      tower hd n hn ((x ^ Fintype.card K - x) / liftPoint hd b n) := by
    rw [arg, map_div₀, map_sub, map_pow, tower_lift]
  simp only [RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv, h, hge, T, transfer_mask]

end Lines

section Vary

variable {K : Type u} [Field K] [Fintype K] {d : ℕ} {ψ : AddChar K E}

local notation "L" n:max => galoisExtension K n
local notation "M" n:max => galoisExtension (galoisExtension K d) n
local notation "p" => ringChar K

private lemma char_ne_zero (K : Type u) [Field K] [Finite K] : ringChar K ≠ 0 :=
  (CharP.char_is_prime K (ringChar K)).ne_zero

private lemma phase (hd : d ≠ 0) (b : L d) (a z : K) (n : ℕ) (hn : n ≠ 0) :
    Algebra.trace K (L(d * (p * n))) (algebraMap K _ z *
      (algebraMap K _ a * liftPoint hd b (p * n))) = 0 := by
  let m := p * n
  have hm := mul_ne_zero (char_ne_zero K) hn
  let := Algebra.compHom (M m) (algebraMap K (L d))
  have : IsScalarTower K (L d) (M m) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let e : L(d * m) ≃ₐ[K] M m := { tower hd m hm with
    map_smul' := fun a x ↦ by
      change tower hd m hm (a • x) = a • tower hd m hm x
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, tower_base]
      rfl }
  rw [← Algebra.trace_eq_of_algEquiv e, map_mul e, map_mul e, e.commutes, e.commutes,
    ← Algebra.trace_trace (S := L d)]
  have he : e (liftPoint hd b m) = algebraMap (L d) _ b := tower_lift hd b m hm
  rw [he, IsScalarTower.algebraMap_apply K (L d) (M m) a,
    IsScalarTower.algebraMap_apply K (L d) (M m) z, ← map_mul, ← map_mul,
    Algebra.trace_algebraMap, finrank_galoisExtension _ _ hm, nsmul_eq_mul]
  have h0 : (m : L d) = 0 := by
    rw [show m = p * n from rfl, Nat.cast_mul, Algebra.ringChar_eq K (L d),
      ringChar.Nat.cast_ringChar, zero_mul]
  rw [h0, zero_mul, map_zero]

-- At multiples of the characteristic the additive factors of every rational
-- puncture are one, so such punctures cancel when comparing two lines.
private def flatLines (ψ : AddChar K E) (f : Family K) : Prop :=
  ∀ (d : ℕ) (hd : d ≠ 0) (b c : L d), b ≠ 0 → c ≠ 0 →
    Vanishes fun n ↦ lineSum ψ f hd b (p * n) - lineSum ψ f hd c (p * n)

private lemma flat_congr {f g : Family K} (hf : flatLines ψ f) (S : Finset K)
    (he : ∀ n, n ≠ 0 → ∀ x, Good S x → f n x = g n x) : flatLines ψ g := by
  intro d hd b c hb hc
  refine (hf d hd b c hb hc).congr fun n hn ↦ ?_
  unfold lineSum FiniteField.fourierTransform
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : Good S x
  · rw [he _ (mul_ne_zero hd (mul_ne_zero (char_ne_zero K) hn)) x hx]
  unfold Good at hx
  push Not at hx
  obtain ⟨z, -, rfl⟩ := hx
  rw [phase hd b a z n hn, phase hd c a z n hn, sub_self, sub_self]

private lemma flat_one (hψ : ψ ≠ 1) : flatLines (K := K) ψ fun _ _ ↦ 1 := by
  intro d hd b c hb hc
  refine ⟨_, Series.zero, rfl, fun n hn ↦ ?_⟩
  have hm := mul_ne_zero (char_ne_zero K) hn
  dsimp only
  rw [lineSum, lineSum, sum_fourierTransform_line hψ _ _ (lift_ne_zero hd hb _ hm),
    sum_fourierTransform_line hψ _ _ (lift_ne_zero hd hc _ hm), sub_self]

variable [Fact (ringChar K ≠ 2)]

private lemma flat_mask (hψ : ψ ≠ 1) {f : Family K} (hf : Expansion f)
    (hl : flatLines ψ f) (Z : Finset K) (hz : ∀ n x, ¬ Good Z x → f n x = 0) :
    flatLines ψ (fun n x ↦ mult Z n x * f n x) := by
  intro d hd b c hb hc
  have h₁ := vanish_dilate (vanish_line hψ hf Z hz hd hb) p (char_ne_zero K)
  have h₂ := vanish_dilate (vanish_line hψ hf Z hz hd hc) p (char_ne_zero K)
  exact (h₁.sub (h₂.sub (hl d hd b c hb hc))).congr fun _ _ ↦ by ring

private lemma flat_masked (hψ : ψ ≠ 1) {S Z : Finset K} (hZ : Z ⊆ S)
    {F : WeilSheaf K 2 (puncturedAffineLine K S)} (hF : F.IsLisse)
    (hf : RegularExpansion S F)
    (hl : flatLines ψ (puncturedDatum S F hF).directImage.affineLineTraceFunction) :
    flatLines ψ (maskedDatum S Z hZ F hF).directImage.affineLineTraceFunction := by
  obtain ⟨f, ha, he, hz⟩ := zero_extend hf
  have h : flatLines ψ f := by
    refine flat_congr hl S fun n hn x hx ↦ ?_
    let y := (puncturedAffineLinePointsEquiv K S (L n)).symm ⟨x, hx⟩
    have eq := (direct_trace hF n y).trans (he n hn y)
    rwa [show puncturedAffineLinePointsEquiv K S _ y = _ from Equiv.apply_symm_apply _ _] at eq
  refine flat_congr (flat_mask hψ ha h Z
    (fun n x hx ↦ hz n x fun h ↦ hx fun a ha ↦ h a (hZ ha))) S ?_
  intro n hn x hx
  let y := (puncturedAffineLinePointsEquiv K S (L n)).symm ⟨x, hx⟩
  have ht := direct_trace (F := maskTwistOnPunctured S Z hZ F)
    (isLisse_maskTwistOnPunctured S Z hZ hF) n y
  have eq : (maskTwistOnPunctured S Z hZ F).traceFunction n y =
      mult Z n (puncturedAffineLinePointsEquiv K S _ y).val * f n
        (puncturedAffineLinePointsEquiv K S _ y).val := by
    rw [maskTwistOnPunctured, KatzMC.traceFunction_kummerTwist, he n hn y]
    exact congrArg (· * _) (traceFunction_maskKummerOnPunctured_extension K 2 S Z hZ hn y)
  have res := ht.trans eq
  rw [show puncturedAffineLinePointsEquiv K S _ y = _ from Equiv.apply_symm_apply _ _] at res
  exact res.symm

end Vary

section Ranks

variable {K : Type u} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
  {D P : LisseOnDenseOpen K 2} {ψ : AddChar K E} {d : ℕ}

local notation "L" n:max => galoisExtension K n
local notation "π₀" => (affineLine K ↘ Spec (CommRingCat.of K))

private def point (b : L d) : (affineLine K).finitePoints :=
  finitePointOfFieldPoint ((AffineSpace.fieldPointsEquiv K _).symm b)

omit [Fact (ringChar K ≠ 2)] in
private lemma point_gm (b : L d) : (point b).val ∈ gmOpen K ↔ b ≠ 0 := by
  let y := (AffineSpace.fieldPointsEquiv K (L d)).symm b
  have hopen : gmOpen K = puncturedAffineLineOpen K {0} := by
    simp [gmOpen, puncturedAffineLineOpen, puncturePolynomial]
  change y.val (IsLocalRing.closedPoint (L d)) ∈ gmOpen K ↔ _
  rw [hopen, Subsingleton.elim (IsLocalRing.closedPoint (L d)) (default : Spec (.of (L d)))]
  refine (mem_puncturedAffineLineOpen_iff K {0} (L d) y).trans ?_
  simp [y]

private lemma series_point (hd : d ≠ 0) (b : L d) :
    ∃ s : ℕ → E, Series ⊤ s ∧
      s 0 = Module.finrank E (P.directImage.stalk (point b)).carrier ∧
      ∀ n, n ≠ 0 → s n = P.directImage.affineLineTraceFunction (d * n) (liftPoint hd b n) := by
  let x := point b
  obtain ⟨m, hm⟩ : (π₀).degreeOver x.val ∣ d :=
    degreeOver_finitePointOfFieldPoint_dvd ((AffineSpace.fieldPointsEquiv K _).symm b)
  refine ⟨_, (Series.trace (P.directImage.stalk x) (R := ⊤)
    (fun _ _ ↦ trivial)).dilate m, ?_, fun n hn ↦ ?_⟩
  · rw [mul_zero, pow_zero, LinearMap.trace_one]
  have he : point (liftPoint hd b n) = x := by
    rw [liftPoint, dite_eq_left hn]
    exact image_point b n (tower hd n hn) (tower_base hd n hn)
  have h := P.directImage.traceFunction_eq_trace_frobeniusEnd_stalk_pow (d * n)
    ((AffineSpace.fieldPointsEquiv K _).symm (liftPoint hd b n)) x (congrArg Subtype.val he)
  rw [show d * n / (π₀).degreeOver x.val = m * n by
    rw [hm, mul_assoc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero
      ((π₀).degreeOver_ne_zero x.property))]] at h
  exact h.symm

private def lineRankSum (P : LisseOnDenseOpen K 2) (b : L d) : ℕ :=
  ∑ a : K, Module.finrank E (P.directImage.stalk (point (algebraMap K _ a * b))).carrier

private lemma series_line (hp : D.IsFourierPartner ψ P) (hd : d ≠ 0) (b : L d) :
    ∃ s : ℕ → E, Series ⊤ s ∧ s 0 = (lineRankSum P b : E) ∧
      ∀ n, n ≠ 0 → s n = -lineSum ψ D.directImage.affineLineTraceFunction hd b n := by
  choose s hs h0 he using fun a : K ↦ series_point (P := P) hd (algebraMap K _ a * b)
  refine ⟨_, Series.sum Finset.univ s hs, ?_, fun n hn ↦ ?_⟩
  · simp only [h0, lineRankSum, Nat.cast_sum]
  rw [lineSum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hl : liftPoint hd (algebraMap K _ a * b) n = algebraMap K _ a * liftPoint hd b n := by
    apply (tower hd n hn).injective
    rw [tower_lift, map_mul, map_mul, tower_base, tower_lift]
  rw [he a n hn, hl, KatzMC.affineLineTraceFunction_fourierPartner hp (mul_ne_zero hd hn)]

private lemma flat_iff (hp : D.IsFourierPartner ψ P) :
    flatLines ψ D.directImage.affineLineTraceFunction ↔
      ∀ (d : ℕ), d ≠ 0 → ∀ b c : L d, b ≠ 0 → c ≠ 0 → lineRankSum P b = lineRankSum P c := by
  let p := ringChar K
  have h (d : ℕ) (hd : d ≠ 0) (b c : L d) :
      Vanishes (fun n ↦ lineSum ψ D.directImage.affineLineTraceFunction hd b (p * n) -
        lineSum ψ D.directImage.affineLineTraceFunction hd c (p * n)) ↔
        lineRankSum P b = lineRankSum P c := by
    obtain ⟨s, hs, hs0, es⟩ := series_line hp hd b
    obtain ⟨t, ht, ht0, et⟩ := series_line hp hd c
    have he (n : ℕ) (hn : n ≠ 0) :
        t (p * n) - s (p * n) = lineSum ψ D.directImage.affineLineTraceFunction hd b (p * n) -
          lineSum ψ D.directImage.affineLineTraceFunction hd c (p * n) := by
      have hpn := mul_ne_zero (char_ne_zero K) hn
      rw [et _ hpn, es _ hpn, neg_sub_neg]
    constructor
    · rintro ⟨g, hg, hg0, eg⟩
      have hh := ((ht.sub hs).dilate p).eq_zero hg fun n hn ↦ (he n hn).trans (eg n hn).symm
      rw [mul_zero, hs0, ht0, hg0, sub_eq_zero] at hh
      exact Nat.cast_injective hh.symm
    · intro hbc
      exact ⟨_, (ht.sub hs).dilate p, by rw [mul_zero, hs0, ht0, hbc, sub_self], he⟩
  exact ⟨fun hf d hd b c hb hc ↦ (h d hd b c).mp (hf d hd b c hb hc),
    fun hf d hd b c hb hc ↦ (h d hd b c).mpr (hf d hd b c hb hc)⟩

private lemma flat_of_open (hp : D.IsFourierPartner ψ P)
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base) :
    flatLines ψ D.directImage.affineLineTraceFunction := by
  obtain ⟨z, hz⟩ := (P.U ↘ Spec (.of K)).exists_mem_finitePoints
  refine (flat_iff hp).mpr fun d _ b c hb hc ↦ ?_
  unfold lineRankSum
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a = 0
  · subst a
    rw [map_zero, zero_mul, zero_mul]
  have ha' := (algebraMap K (L d)).injective.ne ha
  rw [map_zero] at ha'
  exact (rank_on_open P _ (ho ((point_gm _).mpr (mul_ne_zero ha' hb))) ⟨z, hz⟩).trans
    (rank_on_open P _ (ho ((point_gm _).mpr (mul_ne_zero ha' hc))) ⟨z, hz⟩).symm

end Ranks

section Generic

variable {K : Type u} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
  {D P : LisseOnDenseOpen K 2} {ψ : AddChar K E}

local notation "L" n:max => galoisExtension K n
local notation "π₀" => (affineLine K ↘ Spec (CommRingCat.of K))

-- Take the degree sufficiently large and divisible by the degree of x.
-- Each missing closed point excludes at most its degree times |K| directions.
private lemma good_line (P : LisseOnDenseOpen K 2) (x : (affineLine K).finitePoints) :
    ∃ (d : ℕ) (_ : d ≠ 0) (b c : L d), point b = x ∧ c ≠ 0 ∧
      ∀ a : K, a ≠ 0 → (point (algebraMap K _ a * c)).val ∈ Set.range P.j.base := by
  classical
  let U := (KatzMC.finite_boundaryPoints P).toFinset
  let m := ∑ z ∈ U, (π₀).degreeOver z.val
  let r := Fintype.card K * m + 1
  let d := (π₀).degreeOver x.val * r
  have hd' : r ≤ d := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero
    ((π₀).degreeOver_ne_zero x.property))
  have hd : d ≠ 0 := by unfold r at hd'; omega
  obtain ⟨v, hv⟩ := (π₀).exists_fieldPoints_base_eq_of_degreeOver_dvd hd x.property
    (dvd_mul_right _ r)
  let T := Finset.univ.filter fun t : L d ↦ point t ∈ U
  have ht : T.card ≤ m := card_above (n := d) U
  let S (a : K) := T.image fun t ↦ t / algebraMap K _ a
  have hs : (Finset.univ.biUnion S).card ≤ Fintype.card K * m :=
    (Finset.card_biUnion_le_card_mul _ S m fun _ _ ↦ Finset.card_image_le.trans ht).trans_eq
      (by rw [Finset.card_univ])
  have hc : (insert 0 (Finset.univ.biUnion S)).card < Fintype.card (L d) := by
    rw [← Nat.card_eq_fintype_card, nat_card_galoisExtension K _ hd]
    exact (Finset.card_insert_le _ _).trans_lt
      (((Nat.add_le_add_right hs 1).trans hd').trans_lt
        (Nat.lt_pow_self (by exact Finite.one_lt_card)))
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card (hc.trans_eq Finset.card_univ.symm)
  refine ⟨d, hd, AffineSpace.fieldPointsEquiv K _ v, c, ?_,
    fun h ↦ hc (Finset.mem_insert.mpr (Or.inl h)), fun a ha ↦ ?_⟩
  · rw [point, Equiv.symm_apply_apply]
    exact Subtype.ext hv
  by_contra he
  apply hc
  refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, ?_⟩)
  refine Finset.mem_image.mpr ⟨algebraMap K _ a * c, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (KatzMC.finite_boundaryPoints P).mem_toFinset.mpr
      (fun h ↦ he h.1)⟩, ?_⟩
  rw [mul_comm, mul_div_cancel_right₀ _ (map_ne_zero_of_mem_nonZeroDivisors _
    (algebraMap K _).injective (mem_nonZeroDivisors_iff_ne_zero.mpr ha))]

private lemma full_of_flat (hp : D.IsFourierPartner ψ P)
    (hf : flatLines ψ D.directImage.affineLineTraceFunction)
    (x : (affineLine K).finitePoints) (hx : x.val ∈ gmOpen K) (z : P.U.finitePoints) :
    Module.finrank E (P.directImage.stalk x).carrier =
      Module.finrank E (P.sheaf.stalk z).carrier := by
  obtain ⟨d, hd, b, c, rfl, hc, h⟩ := good_line P x
  have he := (flat_iff hp).mp hf d hd b c ((point_gm _).mp hx) hc
  unfold lineRankSum at he
  have hle (a : K) (_ : a ∈ Finset.univ) :
      Module.finrank E (P.directImage.stalk (point (algebraMap K _ a * b))).carrier ≤
      Module.finrank E (P.directImage.stalk (point (algebraMap K _ a * c))).carrier := by
    by_cases ha : a = 0
    · subst a
      rw [map_zero, zero_mul, zero_mul]
    rw [rank_on_open P _ (h a ha) z]
    exact finrank_stalk_directImage_le P z _
  have hh := (Finset.sum_eq_sum_iff_of_le hle).mp he 1 (Finset.mem_univ _)
  rw [rank_on_open P _ (h 1 one_ne_zero) z, map_one, one_mul] at hh
  exact hh

end Generic

section Forward

variable {K : Type u} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
  {S : Finset K} {ψ : AddChar K E}

local notation "L" n:max => galoisExtension K n

private lemma flat_start (hψ : ψ ≠ 1) {y : K} (hy : y ∈ S) :
    flatLines ψ (puncturedDatum S _
      (isLisse_shiftKummerOnPunctured K 2 S y hy)).directImage.affineLineTraceFunction := by
  classical
  let f := fun n (x : L n) ↦ mult S n x * (mult S n x * 1)
  have hf : Expansion f := (Expansion.one.mult_mul S).mult_mul S
  have he (n : ℕ) (x : L n) (hx : Good S x) : f n x = 1 := by
    unfold f
    rw [mul_one, ← pow_two, mult_good hx]
  have hl := flat_congr (g := f) (flat_one hψ) S fun n _ x hx ↦ (he n x hx).symm
  have hz (n : ℕ) (x : L n) (hx : ¬ Good {y} x) : f n x = 0 := by
    have hs : ¬ Good S x := fun h ↦ hx fun a ha ↦ h a ((Finset.singleton_subset_iff.mpr hy) ha)
    simp [f, mult_bad hs]
  refine flat_congr (flat_mask hψ hf hl {y} hz) S fun n hn x hx ↦ ?_
  let u := (puncturedAffineLinePointsEquiv K S (L n)).symm ⟨x, hx⟩
  have e := (direct_trace (isLisse_shiftKummerOnPunctured K 2 S y hy) n u).trans
    (traceFunction_shiftKummerOnPunctured_extension K 2 S y hy hn u)
  rw [show puncturedAffineLinePointsEquiv K S _ u = _ from Equiv.apply_symm_apply _ _] at e
  rw [he n x hx, mul_one, mult, Finset.prod_singleton]
  exact e.symm

private lemma flat_next (hψ : ψ ≠ 1) {P : LisseOnDenseOpen K 2}
    {G F : WeilSheaf K 2 (puncturedAffineLine K S)} {hG : G.IsLisse} (hF : F.IsLisse)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum S G hG))
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base)
    (e : G.constantTwist (cyclotomicUnit K 2) ≅ F) :
    flatLines ψ (puncturedDatum S F hF).directImage.affineLineTraceFunction := by
  have h := (isFourierPartner_inverse (inv_ne_one.mpr hψ) hi).constantTwist (cyclotomicUnit K 2)
  rw [inv_inv] at h
  have ht : (gmOpen K : Set _) ⊆ Set.range P.kummerTwist.j.base := by
    change _ ⊆ Set.range P.restrictToGm.j.base
    rw [KatzMC.range_restrictToGm, Set.inter_eq_self_of_subset_right ho]
  have he : (puncturedDatum S F hF).directImage ≅
      ((puncturedDatum S G hG).constantTwist (cyclotomicUnit K 2)).directImage :=
    (directImage (k₀ := K) (l := 2) (puncturedDatum S G hG).j).mapIso e.symm
  exact flat_congr (flat_of_open h ht) S fun n _ _ _ ↦ traceFunction_eq_of_iso he.symm n _

variable [DecidableEq K] {B : Finset K} {y : K} {hy : y ∉ B} {k : ℕ} {hk : 2 ≤ k}
  {Z : Fin k → Finset K} {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B}
  {j : ℕ} {hj : j + 2 ≤ k} {F : WeilSheaf K 2 (puncturedAffineLine K (insert y B))}
  {T : Finset K} {P : LisseOnDenseOpen K 2}

private lemma flat_prefix (p : Prefix ψ B hk Z y hy hZ j hj F) (hψ : ψ ≠ 1) :
    flatLines ψ (puncturedDatum _ F (p.geometric hψ).1).directImage.affineLineTraceFunction := by
  cases p with
  | start => exact flat_start hψ _
  | next _ s ho _ => exact flat_next hψ _ s.inverse ho s.normalized.some

/-- Every nonzero frequency has generic stalk rank, including those omitted from
the given presentation. The mask may be any subset of the punctures. -/
theorem full_rank_forward (p : Prefix ψ B hk Z y hy hZ j hj F) (hψ : ψ ≠ 1)
    (ht : T ⊆ insert y B)
    (hp : (maskedDatum _ T ht F (p.geometric hψ).1).IsFourierPartner ψ P)
    (x : (affineLine K).finitePoints) (hx : x.val ∈ gmOpen K) (z : P.U.finitePoints) :
    Module.finrank E (P.directImage.stalk x).carrier =
      Module.finrank E (P.sheaf.stalk z).carrier :=
  full_of_flat hp (flat_masked hψ ht _ p.expansion (flat_prefix p hψ)) x hx z

end Forward

section Opens

variable {K : Type u} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
  {D P W : LisseOnDenseOpen K 2} {ψ : AddChar K E}

private lemma change_partner {K : Type u} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
    {D P : LisseOnDenseOpen K 2} {ψ : AddChar K E} (hp : D.IsFourierPartner ψ P)
    {Q : LisseOnDenseOpen K 2} (e : Q.directImage ≅ P.directImage) :
    D.IsFourierPartner ψ Q :=
  ⟨hp.some ≪≫ toShiftedComplex.mapIso e.symm⟩

private lemma restrict_open (P : LisseOnDenseOpen K 2) (S : Finset K)
    (h : Set.range (puncturedAffineLineIncl K S).base ⊆ Set.range P.j.base) :
    ∃ (G : WeilSheaf K 2 (puncturedAffineLine K S)) (hg : G.IsLisse),
      Nonempty ((puncturedDatum S G hg).directImage ≅ P.directImage) := by
  let i := puncturedAffineLineIncl K S
  let f := IsOpenImmersion.lift P.j i h
  have he : f ≫ P.j = i := IsOpenImmersion.lift_fac _ _ _
  have : f.IsOver (Spec (.of K)) := ⟨by
    rw [← comp_over P.j (Spec (.of K)), ← Category.assoc, he, comp_over]⟩
  have : QuasiCompact (f ≫ P.j) := by rw [he]; infer_instance
  have : QuasiCompact f := QuasiCompact.of_comp f P.j
  have hd := f.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)
  have hl := P.lisse.upperStar f
  obtain ⟨e⟩ := recover i P.j f hd he P.lisse (Iso.refl _)
  exact ⟨_, hl, ⟨e.symm⟩⟩

/-- A Fourier partner with full ranks on a punctured line can be presented on
that exact open, without changing its middle extension. -/
theorem exists_punctured_partner (hp : D.IsFourierPartner ψ P) (S : Finset K)
    (hr : ∀ (z : (puncturedAffineLine K S).finitePoints) (a : P.U.finitePoints),
      Module.finrank E (P.directImage.stalk
        ((puncturedAffineLineIncl K S).mapFinitePoints z)).carrier =
          Module.finrank E (P.sheaf.stalk a).carrier) :
    ∃ (G : WeilSheaf K 2 (puncturedAffineLine K S)) (hg : G.IsLisse),
      D.IsFourierPartner ψ (puncturedDatum S G hg) := by
  obtain ⟨a, ha⟩ := (P.U ↘ Spec (.of K)).exists_mem_finitePoints
  let i := puncturedAffineLineIncl K S
  obtain ⟨Q, hq, ⟨e⟩⟩ := exists_presentation_of_full_rank P (Set.range i.base) ⟨a, ha⟩ (by
    rintro x ⟨b, hb⟩
    let y : (puncturedAffineLine K S).finitePoints :=
      ⟨b, (Scheme.Hom.mem_finitePoints_iff_of_isIso i b).mp (hb ▸ x.property)⟩
    rw [← show i.mapFinitePoints y = x from Subtype.ext hb]
    exact hr y _)
  obtain ⟨G, hg, ⟨f⟩⟩ := restrict_open Q S hq
  exact ⟨G, hg, change_partner hp (f ≪≫ e)⟩

variable [DecidableEq K] {B : Finset K} {y : K} {hy : y ∉ B} {k : ℕ} {hk : 2 ≤ k}
  {Z : Fin k → Finset K} {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B}
  {j : ℕ} {hj : j + 2 ≤ k} {F : WeilSheaf K 2 (puncturedAffineLine K (insert y B))}
  {T : Finset K}

/-- Present the forward partner on an open containing the multiplicative group. -/
theorem exists_forward (p : Prefix ψ B hk Z y hy hZ j hj F) (hψ : ψ ≠ 1)
    (ht : T ⊆ insert y B)
    (hp : (maskedDatum _ T ht F (p.geometric hψ).1).IsFourierPartner ψ P) :
    ∃ Q : LisseOnDenseOpen K 2, (gmOpen K : Set _) ⊆ Set.range Q.j.base ∧
      (maskedDatum _ T ht F (p.geometric hψ).1).IsFourierPartner ψ Q ∧
      Nonempty (Q.directImage ≅ P.directImage) := by
  obtain ⟨a, ha⟩ := (P.U ↘ Spec (.of K)).exists_mem_finitePoints
  obtain ⟨Q, hq, ⟨e⟩⟩ := exists_presentation_of_full_rank P (gmOpen K) ⟨a, ha⟩
    (fun x hx ↦ full_rank_forward p hψ ht hp x hx _)
  exact ⟨Q, hq, change_partner hp e, ⟨e⟩⟩

/-- The inverse transform on the intended output open. -/
theorem exists_output (p : Prefix ψ B hk Z y hy hZ j hj F) (hψ : ψ ≠ 1)
    (ht : T ⊆ insert y B)
    (hp : (maskedDatum _ T ht F (p.geometric hψ).1).IsFourierPartner ψ P)
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ W) :
    ∃ (G : WeilSheaf K 2 (puncturedAffineLine K (insert y B))) (hg : G.IsLisse),
      P.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum _ G hg) :=
  exists_punctured_partner hi _ (p.full_rank hψ ht hp hi ho)

set_option maxHeartbeats 800000 in
-- The two cases identify the input through several nested mask and twist definitions.
/-- Both prescribed opens exist for every prefix, before computing the inertia counts. -/
theorem exists_opens (p : Prefix ψ B hk Z y hy hZ j hj F) (hψ : ψ ≠ 1) :
    ∃ P : LisseOnDenseOpen K 2, (gmOpen K : Set _) ⊆ Set.range P.j.base ∧
      (maskedDatum _ _ (nextMask_subset y hZ j hj) F (p.geometric hψ).1).IsFourierPartner ψ P ∧
      ∃ (G : WeilSheaf K 2 (puncturedAffineLine K (insert y B))) (hg : G.IsLisse),
        P.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum _ G hg) := by
  obtain ⟨_, Q, hq, -⟩ := p.exists_partner hψ
  obtain ⟨P, ho, hp, -⟩ := exists_forward p hψ _ hq
  refine ⟨P, ho, hp, ?_⟩
  suffices ∃ W, P.kummerTwist.IsFourierPartner ψ⁻¹ W by
    obtain ⟨W, hi⟩ := this
    exact exists_output p hψ _ hp ho hi
  cases j with
  | zero =>
    cases p with
    | start =>
      exact exists_first_inverseFourierPartner hψ (nextMask_subset y hZ 0 hk) (hZ _).1
        (Finset.mem_insert_self _ _) (fun h ↦ hy ((hZ _).2 h)) hp
  | succ j =>
    obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
    obtain ⟨z, hz⟩ := p.rank
    let D := maskedDatum _ _ (nextMask_subset y hZ (j + 1) hj) F (p.geometric hψ).1
    refine exists_inverseFourierPartner_of_two_le_finrank (D := D) hψ
      (isGeometricallyIrreducible_maskTwistOnPunctured _ _ _ (p.geometric hψ)) (x := z) ?_
      (isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ _ (p.pure hψ ι)) hp
    exact (necklaceRank_ge_two B y hy Z hZ (by omega) hj).trans_eq
      (hz.symm.trans (finrank_stalk_maskTwistOnPunctured _ _ _ _ z).symm)

end Opens

section First

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {B : Finset K} {y : K} {hy : y ∉ B} {k : ℕ} {hk : 2 ≤ k} {Z : Fin k → Finset K}
  {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B} {ψ : AddChar K E}
  {F : WeilSheaf K 2 (puncturedAffineLine K (insert y B))}

/-- At the first step the input has rank one. The open conditions suffice. -/
theorem localPresentation_zero (p : Prefix ψ B hk Z y hy hZ 0 hk F) (hψ : ψ ≠ 1) :
    Nonempty (LocalPresentation ψ (insert y B)
      (maskedDatum _ _ (nextMask_subset y hZ 0 hk) F (p.geometric hψ).1)
      (maskedInertia B y hy Z hZ 0 hk)) := by
  obtain ⟨P, ho, hp, G, hg, hi⟩ := exists_opens p hψ
  exact ⟨⟨P, G, hg, hp, hi, ho, fun h ↦ (Nat.not_succ_le_self 1 h).elim,
    fun h ↦ (Nat.not_succ_le_self 1 h).elim⟩⟩

/-- Length three, with no local hypotheses. -/
theorem nonempty_necklaceKatzChain_three (hψ : ψ ≠ 1) (B : Finset K) (Z : Fin 3 → Finset K)
    (y : K) (hy : y ∉ B) (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B) :
    Nonempty (NecklaceKatzChain ψ B (by decide) Z y hy hZ) := by
  apply nonempty_necklaceKatzChain_of_local (hψ := hψ)
  intro j hj
  obtain rfl : j = 0 := by omega
  intro F p _ _
  exact localPresentation_zero p hψ

end First

section Collision

open TameEulerChar

variable {K : Type u} [Field K] [Finite K] {T : Finset K} {a : K}

local notation "L" n:max => galoisExtension K n

/-- At a collision, the two equal factors cancel except at the repeated root. -/
private lemma collision_sum [DecidableEq K] (ι : E →+* ℂ) (ha : a ∈ T) (n : ℕ) :
    |‖ι (conv (mult T) n (algebraMap K (L n) a))‖ -
      ‖ι (∑ x, mult (T.erase a) n x)‖| ≤ 1 := by
  let b := algebraMap K (L n) a
  let c := signAt (-1 : L n)
  have hc : ‖ι c‖ = 1 := by
    rcases quadraticChar_dichotomy (F := L n) (neg_ne_zero.mpr one_ne_zero) with h | h <;>
      simp [c, signAt, h]
  have he : conv (mult T) n b = c * ((∑ x, mult (T.erase a) n x) - mult (T.erase a) n b) := by
    rw [← Finset.sum_erase_eq_sub (Finset.mem_univ b), Finset.mul_sum, conv,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ b), sub_self, NecklaceSealing.sign_zero,
      mul_zero, zero_add]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have h := sign_square _ (sub_ne_zero.mpr (Finset.mem_erase.mp ht).1)
    rw [mult, ← Finset.mul_prod_erase _ _ ha, shift,
      show signAt (b - t) = c * signAt (t - b) by
        rw [← neg_sub t b, ← neg_one_mul (t - b), NecklaceSealing.sign_mul]]
    change signAt (t - b) * mult (T.erase a) n t * _ = _
    linear_combination c * mult (T.erase a) n t * h
  rw [he, map_mul, norm_mul, hc, one_mul, map_sub]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [sub_right_comm, sub_self, zero_sub, norm_neg]
  have hg : Good (T.erase a) b :=
    fun z hz h ↦ (Finset.mem_erase.mp hz).1 ((algebraMap K (L n)).injective h.symm)
  rcases sq_eq_one_iff.mp (mult_good hg) with h | h <;> simp [h]

end Collision

section Boundary

open TameEulerChar

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {S Z : Finset K} {y : K} {ψ : AddChar K E} {P W : LisseOnDenseOpen K 2}

local notation "L" n:max => galoisExtension K n

private lemma collision_rank (hψ : ψ ≠ 1) (hZ : Z ⊆ S) (hn : Z.Nonempty) (hy : y ∈ S)
    (hyZ : y ∉ Z) (hp : (firstInput hZ hy).IsFourierPartner ψ P)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ W) {a : K} (ha : a ∈ insert y Z)
    (hv : (linePoint a).val ∈ Set.range W.j.base) :
    Module.finrank E (W.directImage.stalk (linePoint a)).carrier = 2 * ((Z.card - 1) / 2) := by
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  obtain ⟨C, hc⟩ := compare_conv hZ hy hyZ ι hψ hp hi
  have hg := first_geometric hZ hy
  have hP := pure_fourierPartner hψ (isIrreducibleLisse_of_geometricallyIrreducible hg)
    (first_pure hZ hy ι) hp
  have hW := pure_fourierPartner (inv_ne_one.mpr hψ)
    (isIrreducibleLisse_of_geometricallyIrreducible (isGeometricallyIrreducible_kummerTwist_sheaf
      (isGeometricallyIrreducible_fourierPartner hψ hg hp)))
    (KatzMC.isPunctuallyPureOfWeight_kummerTwist_sheaf P hP) hi
  norm_num at hW
  let A := W.directImage.stalk (linePoint a)
  have hd := Nat.eq_one_of_dvd_one (degreeOver_finitePointOfFieldPoint_dvd
    ((AffineSpace.fieldPointsEquiv K (L 1)).symm (algebraMap K (L 1) a)))
  have hA : A.IsPureOfWeight ι (Nat.card K) 2 := by
    have h := LisseOnDenseOpen.isPureOfWeight_stalk_directImage hW (linePoint a) hv
    rw [Scheme.Hom.residueCard, linePoint, hd, pow_one] at h
    exact h
  let T := (insert y Z).erase a
  have ht : T.card = Z.card := by
    rw [show T = _ from rfl, Finset.card_erase_of_mem ha, Finset.card_insert_of_notMem hyZ,
      Nat.add_sub_cancel]
  obtain ⟨H, B, hH, he, hb⟩ := cover_trace ι
    (show T.Nonempty by rwa [← Finset.card_pos, ht, Finset.card_pos])
  rw [ht] at he
  rw [← pow_one (Nat.card K)] at hH
  rw [equal_ranks ι Finite.one_lt_card hA hH one_ne_zero (C := C + (1 + B)) ?_, he]
  intro n hn'
  have h := hc n hn' (algebraMap K (L n) a)
  rw [affineLineTraceFunction, traceFunction_eq_trace, point_eq, hd, Nat.div_one,
    sqrt_power (by positivity)] at h
  rw [one_mul, pow_one, add_mul]
  refine (abs_sub_le _ (Real.sqrt (Nat.card K : ℝ) ^ n *
    ‖ι (conv (mult (insert y Z)) n (algebraMap K (L n) a))‖) _).trans (add_le_add h ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right ((abs_sub_le _ _ _).trans
    (add_le_add (collision_sum ι ha n) (hb n hn'))) (by positivity)

omit [DecidableEq K] in
private lemma first_upper (hZ : Z ⊆ S) (hy : y ∈ S) (x : (affineLine K).finitePoints) :
    Module.finrank E ((firstInput hZ hy).directImage.stalk x).carrier ≤ 1 := by
  obtain ⟨a, ha⟩ := ((firstInput hZ hy).U ↘ Spec (.of K)).exists_mem_finitePoints
  let z : (firstInput hZ hy).U.finitePoints := ⟨a, ha⟩
  exact (finrank_stalk_directImage_le _ z _).trans_eq
    ((finrank_stalk_maskTwistOnPunctured _ _ _ _ z).trans
      (finrank_stalk_shiftKummerOnPunctured K 2 S y hy z))

/-- Each actual quadratic root contributes zero. All extra punctures have rank one.
A full rank at a root would make the inverse transform pure of generic rank there,
contradicting the smaller double cover obtained by cancelling the repeated root. -/
theorem first_finite (hψ : ψ ≠ 1) (hZ : Z ⊆ S) (hn : Z.Nonempty) (hy : y ∈ S)
    (hyZ : y ∉ Z) (hp : (firstInput hZ hy).IsFourierPartner ψ P)
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base) (a : K) :
    rationalStalkRank (firstInput hZ hy).directImage a = if a ∈ insert y Z then 0 else 1 := by
  rw [point_rank]
  have hu := first_upper hZ hy (linePoint a)
  split
  case isFalse ha =>
    exact le_antisymm hu (first_extra (Finset.insert_subset hy hZ) (Finset.subset_insert _ _)
      (Finset.mem_insert_self _ _) a ha)
  next ha =>
    by_contra hne
    obtain ⟨W, hi⟩ := exists_first_inverseFourierPartner hψ hZ hn hy hyZ hp
    obtain ⟨z, hz⟩ := (W.U ↘ Spec (.of K)).exists_mem_finitePoints
    let t : W.U.finitePoints := ⟨z, hz⟩
    have hb := rank_balance (D := firstInput hZ hy) hψ
      (((RegularExpansion.initial hy).masked hZ).1.direct (firstInput hZ hy).lisse) hp hi ho
    have h₁ := hb (linePoint a)
    have h₂ := hb (W.j.mapFinitePoints t)
    have h₃ := first_upper hZ hy (W.j.mapFinitePoints t)
    rw [rank_on_open W _ ⟨_, rfl⟩ t] at h₂
    obtain ⟨Q, hq, ⟨e⟩⟩ := exists_presentation_of_full_rank W {(linePoint a).val} t (by
      intro x hx
      rw [show x = linePoint a from Subtype.ext hx]
      have := finrank_stalk_directImage_le W t (linePoint a)
      omega)
    have hv := hq (Set.mem_singleton (linePoint a).val)
    have hi' := change_partner (Q := Q) hi e
    have hsmall := collision_rank hψ hZ hn hy hyZ hp hi' ha hv
    obtain ⟨w, hw⟩ := (Q.U ↘ Spec (.of K)).exists_mem_finitePoints
    rw [rank_on_open Q _ hv ⟨w, hw⟩, finrank_first_middleConvolution hψ hZ hy hyZ
      (W := Q) ⟨P, hp, hi'⟩] at hsmall
    have := Finset.card_pos.mpr hn
    split at hsmall <;> omega

private lemma sum_indicators {α : Type*} [DecidableEq α] (S T : Finset α) :
    (∑ a ∈ S, if a ∈ T then 0 else 1 : ℕ) = (S \ T).card := by
  rw [← Finset.sum_subset (Finset.sdiff_subset (s := S) (t := T))
    (f := fun a ↦ if a ∈ T then 0 else (1 : ℕ)) (by
      intro a ha h
      exact ite_eq_left (by by_contra ht; exact h (Finset.mem_sdiff.mpr ⟨ha, ht⟩)))]
  rw [Finset.sum_congr rfl (g := fun _ ↦ 1) fun _ h ↦ ite_eq_right (Finset.mem_sdiff.mp h).2]
  simp

omit [DecidableEq K] in
/-- Both origin dimensions at the first step, without a parity restriction. -/
theorem first_origins (hψ : ψ ≠ 1) (hZ : Z ⊆ S) (hn : Z.Nonempty) (hy : y ∈ S)
    (hyZ : y ∉ Z) (hp : (firstInput hZ hy).IsFourierPartner ψ P)
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base) :
    Module.finrank E (P.directImage.stalk (affineLine.origin K)).carrier = Z.card ∧
    Module.finrank E (P.kummerTwist.directImage.stalk (affineLine.origin K)).carrier =
      if Even Z.card then 1 else 0 := by
  classical
  let D := firstInput hZ hy
  have he : compactlySupportedEulerChar D.sheaf = 1 - (S.card : ℤ) :=
    ((RegularExpansion.initial hy).masked hZ).2.trans
      ((eulerChar_quadraticKummerPullback_at_two (shiftToGm K S y hy)).trans
        (compactlySupportedEulerChar_adicConstant_puncturedAffineLine K 2 S))
  have ht := Finset.insert_subset hy hZ
  have hs : ∑ a ∈ S, rationalStalkRank D.directImage a = (S \ insert y Z).card := by
    simp_rw [show D = firstInput hZ hy from rfl, first_finite hψ hZ hn hy hyZ hp ho]
    exact sum_indicators _ _
  have eq : compactlySupportedEulerChar D.sheaf = -(originRank P : ℤ) -
      ∑ a ∈ S, (rationalStalkRank D.directImage a : ℤ) := by
    rw [show -(originRank P : ℤ) = compactlySupportedEulerChar D.directImage from
      (eulerChar_directImage_fourierPartner hp).symm]
    exact compactlySupportedEulerChar_puncturedAffineLine D.sheaf
  rw [he, ← Nat.cast_sum, hs, Finset.card_sdiff_of_subset ht, Nat.cast_sub
    (Finset.card_le_card ht), Finset.card_insert_of_notMem hyZ] at eq
  have hr : originRank P = Z.card := by omega
  refine ⟨hr, ?_⟩
  obtain ⟨W, hi⟩ := exists_first_inverseFourierPartner hψ hZ hn hy hyZ hp
  obtain ⟨a, ha⟩ := (D.U ↘ Spec (.of K)).exists_mem_finitePoints
  let z : D.U.finitePoints := ⟨a, ha⟩
  obtain ⟨b, hb⟩ := (W.U ↘ Spec (.of K)).exists_mem_finitePoints
  let w : W.U.finitePoints := ⟨b, hb⟩
  have h := rank_balance (D := D) hψ
    (((RegularExpansion.initial hy).masked hZ).1.direct D.lisse) hp hi ho (D.j.mapFinitePoints z)
  have hw := finrank_stalk_directImage_le W w (D.j.mapFinitePoints z)
  have hz : Module.finrank E (D.sheaf.stalk z).carrier = 1 :=
    (finrank_stalk_maskTwistOnPunctured _ _ _ _ z).trans
      (finrank_stalk_shiftKummerOnPunctured K 2 S y hy z)
  rw [rank_on_open D _ ⟨_, rfl⟩ z, hz] at h
  rw [finrank_first_middleConvolution hψ hZ hy hyZ (W := W) ⟨P, hp, hi⟩] at hw
  have hle := correctionRank_first hψ hZ hn hy hyZ hp ho
  rw [correctionRank_eq_finrank_origin ho] at hle
  unfold originRank at hr
  split_ifs at * <;> omega

end Boundary

section Propagate

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {B : Finset K} {y : K} {hy : y ∉ B} {k : ℕ} {hk : 2 ≤ k} {Z : Fin k → Finset K}
  {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B} {ψ : AddChar K E} {j : ℕ} {hj : j + 3 ≤ k}
  {F G : WeilSheaf K 2 (puncturedAffineLine K (insert y B))} {hF : F.IsLisse}

omit [DecidableEq K] in
private lemma normalized_direct {S : Finset K} {A H : WeilSheaf K 2 (puncturedAffineLine K S)}
    (hA : A.IsLisse) (hH : H.IsLisse) (e : A.constantTwist (cyclotomicUnit K 2) ≅ H)
    (x : (affineLine K).finitePoints) :
    Module.finrank E ((puncturedDatum S H hH).directImage.stalk x).carrier =
      Module.finrank E ((puncturedDatum S A hA).directImage.stalk x).carrier := by
  let D := puncturedDatum S A hA
  have he : (puncturedDatum S H hH).directImage ≅
      (D.constantTwist (cyclotomicUnit K 2)).directImage :=
    (directImage (k₀ := K) (l := 2) D.j).mapIso e.symm
  exact (nonempty_equiv_stalk_of_iso he x).some.toLinearEquiv.finrank_eq.trans
    (FourierGeom.rank_twist D _ x)

/-- The finite rank defect is unchanged by a completed middle convolution,
including its normalizing constant twist. -/
theorem step_finite (p : Prefix ψ B hk Z y hy hZ j (by omega) F) (hψ : ψ ≠ 1)
    (s : NecklaceKatzStep ψ (insert y B) _ (nextMask_subset y hZ j (by omega))
      F G hF (necklaceRank B y hy Z hZ j (by omega)))
    (ho : (gmOpen K : Set _) ⊆ Set.range s.dualLine.j.base)
    (hr : ∃ z, Module.finrank E (G.stalk z).carrier = necklaceRank B y hy Z hZ (j + 1) hj)
    (hG : G.IsLisse) (a : K) :
    rationalStalkRank (puncturedDatum _ G hG).directImage a +
        necklaceRank B y hy Z hZ j (by omega) =
      rationalStalkRank (maskedDatum _ _ (nextMask_subset y hZ j (by omega)) F hF).directImage a +
        necklaceRank B y hy Z hZ (j + 1) hj := by
  obtain ⟨z, hz⟩ := p.rank
  obtain ⟨w, hw⟩ := hr
  let W := puncturedDatum _ s.output s.lisse
  have hg := (rank_on_open W (W.j.mapFinitePoints z) ⟨_, rfl⟩ z).symm.trans
    (rank_on_open W _ ⟨_, rfl⟩ w)
  rw [normalized_rank s.normalized.some w] at hw
  have hf := (p.expansion.masked (nextMask_subset y hZ j (by omega))).1
  have he := NecklaceSealing.rank_open hf hψ s.forward s.inverse ho z
  rw [finrank_stalk_maskTwistOnPunctured, hz] at he
  have hb := p.stalk_balance hψ _ s.forward s.inverse ho (linePoint a)
  rw [correctionRank_eq_finrank_origin ho] at hb
  rw [point_rank, point_rank, normalized_direct s.lisse hG s.normalized.some]
  unfold originRank at he
  have hh : Module.finrank E (s.output.stalk z).carrier =
      necklaceRank B y hy Z hZ (j + 1) hj := hg.trans hw
  rw [hh] at he
  omega

omit [Field K] [Fintype K] [Fact (ringChar K ≠ 2)] in
private lemma initial_dist {T : Finset K} (h : y ∉ T) (a : K) :
    (twistStep (switchSet T) (kummerInertia y)).distCount (some a) =
      if a ∈ insert y T then 0 else 1 := by
  have hm : some a ∈ switchSet T ↔ a ∈ T := by
    unfold switchSet
    split <;> simp
  simp only [twistStep_distCount, hm]
  by_cases ha : a = y
  · subst a
    simp [h, kummerInertia, LocalInertia.distCount]
  by_cases ht : a ∈ T <;>
    simp [ht, ha, kummerInertia, LocalInertia.oppCount, LocalInertia.distCount]

/-- The two actual local formulas at index zero, even though the rank-one
case of the chain construction only requires the lisse loci. -/
theorem counts_zero (p : Prefix ψ B hk Z y hy hZ 0 hk F) (hψ : ψ ≠ 1)
    {P : LisseOnDenseOpen K 2}
    (hp : (maskedDatum _ _ (nextMask_subset y hZ 0 hk) F (p.geometric hψ).1).IsFourierPartner ψ P)
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base) :
    (∀ a, rationalStalkRank
      (maskedDatum _ _ (nextMask_subset y hZ 0 hk) F (p.geometric hψ).1).directImage a =
        (maskedInertia B y hy Z hZ 0 hk).distCount (some a)) ∧
    Module.finrank E (P.kummerTwist.directImage.stalk (affineLine.origin K)).carrier =
      (maskedInertia B y hy Z hZ 0 hk).distCount none := by
  cases p with
  | start =>
    let T := Z ⟨1, hk⟩
    have h : y ∉ T := fun h ↦ hy ((hZ _).2 h)
    have hm := nextMask_subset y hZ 0 hk
    have ht := Finset.mem_insert_self y B
    constructor
    · intro a
      exact (first_finite hψ hm (hZ _).1 ht h hp ho a).trans (initial_dist h a).symm
    refine (first_origins hψ hm (hZ _).1 ht h hp ho).2.trans ?_
    change (if Even T.card then 1 else 0) =
      (twistStep (switchSet T) (kummerInertia y)).distCount none
    rw [twistStep_distCount, switchSet]
    by_cases he : Even T.card
    · simp [he, Nat.not_odd_iff_even.mpr he, kummerInertia, LocalInertia.distCount]
    simp [he, Nat.not_even_iff_odd.mp he, kummerInertia, LocalInertia.oppCount]

/-- All finite stalks after one convolution, before the next mask. -/
theorem unmasked_one {h : 3 ≤ k} (p : Prefix ψ B hk Z y hy hZ 1 h G)
    (hψ : ψ ≠ 1) (a : K) :
    rationalStalkRank (puncturedDatum _ G (p.geometric hψ).1).directImage a =
      (necklaceInertia B y hy Z hZ 1 h).distCount (some a) := by
  cases p with
  | @next _ _ F G hF prev s ho hr =>
    have eq := step_finite (hj := h) prev hψ s ho hr
      ((prev.next s ho hr).geometric hψ).1 a
    rw [(counts_zero prev hψ s.forward ho).1 a] at eq
    let I := maskedInertia B y hy Z hZ 0 hk
    have ha : MCAdmissible (insert y B) I :=
      (mcStep_first_rank B y hy _ (hZ _).1 (hZ _).2).2.2
    change _ = (mcStep (insert y B) I ha).distCount (some a)
    rw [mcStep_distCount]
    change _ + I.rank = I.distCount (some a) + rankFun (insert y B) I at eq
    have := ha.2.1
    omega

end Propagate

section Independence

variable {K : Type u} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
  {P Q D : LisseOnDenseOpen K 2} {ψ : AddChar K E}

private lemma restrict_aux (P : LisseOnDenseOpen K 2) {V : Scheme.{u}} [V.Over (Spec (.of K))]
    (i : V ⟶ P.U) [i.IsOver (Spec (.of K))] [IsOpenImmersion i] [QuasiCompact i]
    [IsDominant i] : Nonempty (P.directImage ≅ (KatzMC.restrictAlong P i).directImage) := by
  have : (i ≫ P.j).IsOver (Spec (.of K)) := ⟨by rw [Category.assoc, comp_over, comp_over]⟩
  exact recover (K := K) (l := 2) (U := V) (V := P.U) (C := affineLine K)
    (i ≫ P.j) P.j i i.denseRange rfl (F := (upperStar i).obj P.sheaf)
    (G := P.sheaf) P.lisse (Iso.refl _)

private lemma restrict_image (P : LisseOnDenseOpen K 2) :
    Nonempty (P.directImage ≅ P.restrictToGm.directImage) := by
  have := KatzMC.isDominant_puncturedOpen P
  exact restrict_aux P (KatzMC.puncturedOpen P).ι

private lemma pull_image {U V : Scheme.{u}} [U.Over (Spec (.of K))] [V.Over (Spec (.of K))]
    (j : U ⟶ affineLine K) [j.IsOver (Spec (.of K))] [IsOpenImmersion j] [QuasiCompact j]
    (i : V ⟶ affineLine K) [i.IsOver (Spec (.of K))] [IsOpenImmersion i] [QuasiCompact i]
    (f : U ⟶ V) [f.IsOver (Spec (.of K))] (h : f ≫ i = j)
    (F : WeilSheaf K 2 U) (G : WeilSheaf K 2 V)
    (e : (directImage j).obj F ≅ (directImage i).obj G) :
    Nonempty ((upperStar f).obj G ≅ F) := by
  obtain ⟨d⟩ := nonempty_upperStar_directImage_iso i G
  obtain ⟨a⟩ := nonempty_upperStar_directImage_iso j F
  obtain ⟨c⟩ := nonempty_iso_upperStar_obj_upperStar_obj f i j h ((directImage i).obj G)
  exact ⟨(upperStar f).mapIso d.symm ≪≫ c ≪≫ (upperStar j).mapIso e.symm ≪≫ a⟩

private lemma twist_tensor {U : Scheme.{u}} [U.Over (Spec (.of K))]
    (j : U ⟶ gmScheme K) [j.IsOver (Spec (.of K))] (F : WeilSheaf K 2 U) :
    KatzMC.kummerTwist j F = (quadraticKummerPullback 2 j).tensorObj F
      (isLisse_quadraticKummerPullback 2 j) := rfl

private lemma pull_twist {U V : Scheme.{u}} [U.Over (Spec (.of K))] [V.Over (Spec (.of K))]
    [LocallyOfFiniteType (U ↘ Spec (.of K))] [LocallyOfFiniteType (V ↘ Spec (.of K))]
    (j : U ⟶ gmScheme K) [j.IsOver (Spec (.of K))]
    (i : V ⟶ gmScheme K) [i.IsOver (Spec (.of K))]
    (f : U ⟶ V) [f.IsOver (Spec (.of K))] (h : f ≫ i = j)
    (F : WeilSheaf K 2 U) (G : WeilSheaf K 2 V) (e : Nonempty ((upperStar f).obj G ≅ F)) :
    Nonempty ((upperStar f).obj (KatzMC.kummerTwist i G) ≅ KatzMC.kummerTwist j F) := by
  have d : Nonempty ((upperStar f).obj (quadraticKummerPullback 2 i) ≅
      quadraticKummerPullback 2 j) :=
    iso_pullback_of_comp K 2 f i j h _ _ rfl rfl
  exact pull_tensor (F := quadraticKummerPullback 2 i) (F' := quadraticKummerPullback 2 j)
    (G := G) (G' := F) f (isLisse_quadraticKummerPullback 2 i)
    (isLisse_quadraticKummerPullback 2 j) d e (KatzMC.kummerTwist i G)
    (KatzMC.kummerTwist j F) (twist_tensor i G) (twist_tensor j F)

private lemma recover_datum (P Q : LisseOnDenseOpen K 2) (f : P.U ⟶ Q.U)
    [IsOpenImmersion f] [QuasiCompact f] [f.IsOver (Spec (.of K))]
    (hd : Dense (Set.range f.base)) (he : f ≫ Q.j = P.j)
    (F : WeilSheaf K 2 P.U) (G : WeilSheaf K 2 Q.U) (hG : G.IsLisse)
    (e : (upperStar f).obj G ≅ F) :
    Nonempty ((directImage P.j).obj F ≅ (directImage Q.j).obj G) :=
  ⟨(recover P.j Q.j f hd he hG e).some.symm⟩

private lemma compare_twists (P Q : LisseOnDenseOpen K 2)
    (u : P.U ⟶ gmScheme K) (v : Q.U ⟶ gmScheme K)
    [u.IsOver (Spec (.of K))] [v.IsOver (Spec (.of K))]
    (hu : u ≫ (gmOpen K).ι = P.j) (hv : v ≫ (gmOpen K).ι = Q.j)
    (hs : Set.range P.j.base ⊆ Set.range Q.j.base) (e : P.directImage ≅ Q.directImage) :
    Nonempty ((directImage P.j).obj (KatzMC.kummerTwist u P.sheaf) ≅
      (directImage Q.j).obj (KatzMC.kummerTwist v Q.sheaf)) := by
  let i := Q.j
  let j := P.j
  let f := IsOpenImmersion.lift i j hs
  have he : f ≫ i = j := IsOpenImmersion.lift_fac _ _ _
  have : f.IsOver (Spec (.of K)) := ⟨by
    rw [← comp_over i (Spec (.of K)), ← Category.assoc, he, comp_over]⟩
  have : QuasiCompact (f ≫ i) := by rw [he]; infer_instance
  have : QuasiCompact f := QuasiCompact.of_comp f i
  have hd := f.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)
  have h : f ≫ v = u := by
    rw [← cancel_mono (gmOpen K).ι, Category.assoc, hv, hu]
    exact he
  have a := pull_image j i f he P.sheaf Q.sheaf e
  obtain ⟨b⟩ := pull_twist u v f h P.sheaf Q.sheaf a
  exact recover_datum P Q f hd he (KatzMC.kummerTwist u P.sheaf)
    (KatzMC.kummerTwist v Q.sheaf) (KatzMC.isLisse_kummerTwist v Q.lisse) b

private lemma twist_eq (P : LisseOnDenseOpen K 2) :
    P.kummerTwist.directImage = (directImage P.restrictToGm.j).obj
      (KatzMC.kummerTwist (KatzMC.puncturedCoordinate P) P.restrictToGm.sheaf) := rfl

/-- A presentation on a smaller open gives the same twisted direct image
as a presentation containing the whole multiplicative group. -/
theorem twist_iso (e : P.directImage ≅ Q.directImage)
    (ho : (gmOpen K : Set _) ⊆ Set.range Q.j.base) :
    Nonempty (P.kummerTwist.directImage ≅ Q.kummerTwist.directImage) := by
  let j := P.restrictToGm.j
  let i := Q.restrictToGm.j
  have hs : Set.range j.base ⊆ Set.range i.base := by
    unfold j i
    rw [KatzMC.range_restrictToGm, KatzMC.range_restrictToGm, Set.inter_eq_self_of_subset_right ho]
    exact Set.inter_subset_right
  rw [twist_eq, twist_eq]
  exact compare_twists P.restrictToGm Q.restrictToGm _ _ (KatzMC.puncturedCoordinate_ι P)
    (KatzMC.puncturedCoordinate_ι Q) hs ((restrict_image P).some.symm ≪≫ e ≪≫
      (restrict_image Q).some)

private lemma partner_iso (hp : D.IsFourierPartner ψ P) (hq : D.IsFourierPartner ψ Q) :
    Nonempty (P.directImage ≅ Q.directImage) :=
  ⟨(toShiftedComplex (X := affineLine K) (l := 2) (k₀ := K)).preimageIso
    (hp.some.symm ≪≫ hq.some)⟩

end Independence

section Reduction

open TameEulerChar

variable {K : Type u} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
  {ψ : AddChar K E} {S : Finset K} {P : LisseOnDenseOpen K 2}

private lemma finite_iff {A : WeilSheaf K 2 (puncturedAffineLine K S)} {hA : A.IsLisse}
    (I : LocalInertia K) (hp : (puncturedDatum S A hA).IsFourierPartner ψ P)
    (he : compactlySupportedEulerChar A = (1 - (S.card : ℤ)) * I.rank) :
    (∑ a ∈ S, rationalStalkRank (puncturedDatum S A hA).directImage a =
      ∑ a ∈ S, I.distCount (some a)) ↔
    I.rank + Module.finrank E (P.directImage.stalk (affineLine.origin K)).carrier =
      ∑ a ∈ S, (I.rank - I.distCount (some a)) := by
  have eq : compactlySupportedEulerChar A =
      compactlySupportedEulerChar (puncturedDatum S A hA).directImage -
        ∑ a ∈ S, (rationalStalkRank (puncturedDatum S A hA).directImage a : ℤ) :=
    compactlySupportedEulerChar_puncturedAffineLine A
  rw [he, eulerChar_directImage_fourierPartner hp] at eq
  rw [← Nat.cast_inj (R := ℤ), ← Nat.cast_inj (R := ℤ) (m := I.rank + _),
    sum_rank_sub_distCount_cast, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
  constructor <;> intro h <;> linarith only [eq, h]

variable [DecidableEq K] {B : Finset K} {y : K} {hy : y ∉ B} {k : ℕ} {hk : 2 ≤ k}
  {Z : Fin k → Finset K} {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B}
  {j : ℕ} {hj : j + 2 ≤ k} {F : WeilSheaf K 2 (puncturedAffineLine K (insert y B))}

/-- Excision trades the aggregate of all finite conditions for the untwisted
origin rank. This applies at every stage, including stage zero. -/
theorem finite_sum_iff_origin (p : Prefix ψ B hk Z y hy hZ j hj F) (hψ : ψ ≠ 1)
    (hp : (maskedDatum _ _ (nextMask_subset y hZ j hj) F (p.geometric hψ).1).IsFourierPartner ψ P) :
    let D := maskedDatum _ _ (nextMask_subset y hZ j hj) F (p.geometric hψ).1
    let I := maskedInertia B y hy Z hZ j hj
    (∑ a ∈ insert y B, rationalStalkRank D.directImage a =
      ∑ a ∈ insert y B, I.distCount (some a)) ↔
    I.rank + Module.finrank E (P.directImage.stalk (affineLine.origin K)).carrier =
      ∑ a ∈ insert y B, (I.rank - I.distCount (some a)) := by
  obtain ⟨z, hz⟩ := p.rank
  obtain ⟨-, he⟩ := p.expansion.masked (nextMask_subset y hZ j hj)
  refine finite_iff _ hp ?_
  rw [he, p.euler_at hψ z, hz]
  rfl

/-- The remaining local calculation only concerns the two origin stalks of
a forward transform. The first equality measures the sum of finite drops.
The second measures the quadratic contribution from infinity. -/
def OriginCalculation (hψ : ψ ≠ 1) (B : Finset K) (hk : 2 ≤ k) (Z : Fin k → Finset K)
    (y : K) (hy : y ∉ B) (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B) : Prop :=
  ∀ (j : ℕ) (_ : 1 ≤ j) (hj : j + 3 ≤ k)
    (F : WeilSheaf K 2 (puncturedAffineLine K (insert y B)))
    (p : Prefix ψ B hk Z y hy hZ j (Nat.le_of_succ_le hj) F) (P : LisseOnDenseOpen K 2),
    (maskedDatum _ _ (nextMask_subset y hZ j (Nat.le_of_succ_le hj))
      F (p.geometric hψ).1).IsFourierPartner ψ P →
    let I := maskedInertia B y hy Z hZ j (Nat.le_of_succ_le hj)
    I.rank + Module.finrank E (P.directImage.stalk (affineLine.origin K)).carrier =
      ∑ a ∈ insert y B, (I.rank - I.distCount (some a)) ∧
    Module.finrank E (P.kummerTwist.directImage.stalk (affineLine.origin K)).carrier =
      I.distCount none

variable {hψ : ψ ≠ 1}

/-- Sufficiency of the two stalk dimensions at positive indices. -/
theorem localCalculation_of_origin (h : OriginCalculation hψ B hk Z y hy hZ) :
    LocalCalculation hψ B hk Z y hy hZ := by
  intro j hj F p D _
  by_cases h₀ : j = 0
  · subst j
    exact localPresentation_zero p hψ
  obtain ⟨P, ho, hp, G, hg, hi⟩ := exists_opens p hψ
  obtain ⟨hf, ht⟩ := h j (by omega) hj F p P hp
  exact ⟨⟨P, G, hg, hp, hi, ho, fun _ ↦ (finite_sum_iff_origin p hψ hp).mpr hf, fun _ ↦ ht⟩⟩

/-- Necessity even for a forward partner presented on an arbitrarily small open. -/
theorem localCalculation_iff_origin :
    LocalCalculation hψ B hk Z y hy hZ ↔ OriginCalculation hψ B hk Z y hy hZ := by
  refine ⟨fun h ↦ ?_, localCalculation_of_origin⟩
  intro j hj hlen F p P hp
  obtain ⟨L⟩ := h j hlen F p (p.exists_partner hψ)
  have hr : 2 ≤ (maskedInertia B y hy Z hZ j (by omega)).rank :=
    necklaceRank_ge_two B y hy Z hZ hj (by omega)
  refine ⟨(finite_sum_iff_origin p hψ hp).mp (L.finite_sum hr), ?_⟩
  obtain ⟨e⟩ := twist_iso (partner_iso hp L.forward).some L.open_dual
  exact (nonempty_equiv_stalk_of_iso e (affineLine.origin K)).some.toLinearEquiv.finrank_eq.trans
    (L.origin hr)

end Reduction

section Projection

open TameEulerChar

variable {K : Type u} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]

private lemma lift_square {C D : Type*} [Category* C] [Category* D]
    (P : ObjectProperty C) (Q : ObjectProperty D) (f : C ⥤ D) (g : C ⥤ C) (h : D ⥤ D)
    (hf : ∀ X, P X → Q (f.obj X)) (hg : ∀ X, P ((P.ι ⋙ g).obj X))
    (hh : ∀ X, Q ((Q.ι ⋙ h).obj X)) (e : g ⋙ f ≅ f ⋙ h) :
    Nonempty (ObjectProperty.lift P (P.ι ⋙ g) hg ⋙ P.liftFullSubcategory Q f hf ≅
      P.liftFullSubcategory Q f hf ⋙ ObjectProperty.lift Q (Q.ι ⋙ h) hh) := by
  refine ⟨NatIso.ofComponents (fun G ↦ ObjectProperty.isoMk _ (e.app G.obj)) ?_⟩
  intro A B u
  exact ObjectProperty.hom_ext _ (e.hom.naturality u.hom)

private lemma pull_tensor_functor {X Y : Scheme.{u}} [X.Over (Spec (.of K))]
    [Y.Over (Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [LocallyOfFiniteType (Y ↘ Spec (.of K))] (f : X ⟶ Y) [f.IsOver (Spec (.of K))]
    {L : WeilSheaf K 2 Y} (hL : L.IsLisse) :
    Nonempty (L.tensorLeft hL ⋙ upperStar f ≅
      upperStar f ⋙ ((upperStar f).obj L).tensorLeft (hL.upperStar f)) := by
  unfold upperStar tensorLeft
  exact lift_square _ _ _ _ _ _ _ _ (ProEtaleWeilSheaf.ihomFunctorDualCompUpperStarIso f L hL)

private def selfAdjoint {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : WeilSheaf K 2 X} (hL : L.IsLisse) (h : L.tensorObj L hL ≅ adicConstant K 2 X) :
    L.tensorLeft hL ⊣ L.tensorLeft hL :=
  (KatzMC.tensorLeftEquivalence hL h).toAdjunction

private lemma project_twist {X Y : Scheme.{u}} [X.Over (Spec (.of K))]
    [Y.Over (Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [LocallyOfFiniteType (Y ↘ Spec (.of K))] (f : X ⟶ Y) [f.IsOver (Spec (.of K))]
    [IsOpenImmersion f] [QuasiCompact f] {L : WeilSheaf K 2 Y} (hL : L.IsLisse)
    {M : WeilSheaf K 2 X} (hM : M.IsLisse) (e : (upperStar f).obj L ≅ M)
    (h : L.tensorObj L hL ≅ adicConstant K 2 Y)
    (d : M.tensorObj M hM ≅ adicConstant K 2 X) (F : WeilSheaf K 2 X) :
    Nonempty ((lowerStar f).obj (M.tensorObj F hM) ≅
      L.tensorObj ((lowerStar f).obj F) hL) := by
  let a := upperStarLowerStarAdjunction (k₀ := K) (l := 2) f
  let b := selfAdjoint hL h
  let c := selfAdjoint (hL.upperStar f)
    (tensorObjIsoOfIso e e (hL.upperStar f) hM ≪≫ d)
  let i := conjugateIsoEquiv (a.comp c) (b.comp a) (pull_tensor_functor f hL).some
  exact ⟨(lowerStar f).mapIso (tensorObjIsoOfIso e.symm (Iso.refl F) hM (hL.upperStar f)) ≪≫
    i.app F⟩

private lemma direct_rank_factor {X Y : Scheme.{u}} [X.Over (Spec (.of K))]
    [Y.Over (Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [LocallyOfFiniteType (Y ↘ Spec (.of K))] (f : X ⟶ Y) [f.IsOver (Spec (.of K))]
    [IsOpenImmersion f] [QuasiCompact f]
    (i : Y ⟶ affineLine K) [i.IsOver (Spec (.of K))] [IsOpenImmersion i] [QuasiCompact i]
    (j : X ⟶ affineLine K) [j.IsOver (Spec (.of K))] [IsOpenImmersion j] [QuasiCompact j]
    (he : f ≫ i = j) (z : Y.finitePoints) (x : (affineLine K).finitePoints)
    (hx : i.base z.val = x.val) (F : WeilSheaf K 2 X) :
    Module.finrank E (((directImage j).obj F).stalk x).carrier =
      Module.finrank E (((lowerStar f).obj F).stalk z).carrier := by
  subst j
  obtain ⟨e⟩ := nonempty_equiv_stalk_of_iso ((WeilSheaf.lowerStarCompIso f i).app F) x
  obtain ⟨u⟩ := nonempty_equiv_stalk_directImage i ((lowerStar f).obj F) z x hx
  exact e.toLinearEquiv.finrank_eq.symm.trans u.toLinearEquiv.finrank_eq

private lemma project_rank {X Y : Scheme.{u}} [X.Over (Spec (.of K))]
    [Y.Over (Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [LocallyOfFiniteType (Y ↘ Spec (.of K))] (f : X ⟶ Y) [f.IsOver (Spec (.of K))]
    [IsOpenImmersion f] [QuasiCompact f] {L : WeilSheaf K 2 Y} (hL : L.IsLisse)
    {M : WeilSheaf K 2 X} (hM : M.IsLisse) (e : (upperStar f).obj L ≅ M)
    (h : L.tensorObj L hL ≅ adicConstant K 2 Y)
    (d : M.tensorObj M hM ≅ adicConstant K 2 X) (F : WeilSheaf K 2 X)
    (z : Y.finitePoints) (G : WeilSheaf K 2 X) (he : G = M.tensorObj F hM) :
    Module.finrank E (((lowerStar f).obj G).stalk z).carrier =
      Module.finrank E (((lowerStar f).obj F).stalk z).carrier := by
  subst G
  obtain ⟨u⟩ := nonempty_equiv_stalk_of_iso (project_twist f hL hM e h d F).some z
  rw [u.toLinearEquiv.finrank_eq, KatzMC.finrank_stalk_tensorObj,
    KatzMC.finrank_stalk_of_tensorSquare hL h, one_mul]

private lemma mask_square {S T : Finset K} (h : T ⊆ S) :
    Nonempty ((maskKummerOnPunctured K 2 S T h).tensorObj (maskKummerOnPunctured K 2 S T h)
      (isLisse_maskKummerOnPunctured K 2 S T h) ≅ adicConstant K 2 (puncturedAffineLine K S)) :=
  KatzMC.nonempty_iso_tensorSquare_quadraticKummerPullback (maskToGm K S T h) 2

end Projection

section Outside

open TameEulerChar

variable {K : Type u} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)] {S T : Finset K}

/-- A quadratic mask leaves the boundary rank unchanged away from its roots.
The point may still be a singularity of the original sheaf. -/
theorem outside_mask (h : T ⊆ S) (ht : T.Nonempty)
    {F : WeilSheaf K 2 (puncturedAffineLine K S)} (hF : F.IsLisse) {a : K} (ha : a ∉ T) :
    rationalStalkRank (maskedDatum S T h F hF).directImage a =
      rationalStalkRank (puncturedDatum S F hF).directImage a := by
  let z := finitePointOfFieldPoint (puncturedAffineLinePoint K T a ha)
  have hz : (puncturedAffineLineIncl K T).base z.val = (linePoint a).val := by
    rw [linePoint, ← fieldPointsEquiv_puncturedAffineLinePoint K T a ha, Equiv.symm_apply_apply]
    rfl
  have he := direct_rank_factor (punctureInclusion h) _ _ (punctureInclusion_comp h) z
    (linePoint a) hz
  rw [point_rank, point_rank]
  refine (he (maskTwistOnPunctured S T h F)).trans (Eq.trans ?_ (he F).symm)
  obtain ⟨b, hb⟩ := ht
  have hr : T ⊆ T := Finset.Subset.refl _
  exact project_rank (punctureInclusion h)
    (isLisse_maskKummerOnPunctured K 2 T T hr) (isLisse_maskKummerOnPunctured K 2 S T h)
    (first_mask h hr hb).some (mask_square hr).some (mask_square h).some F z _
    (mask_tensor h F)

end Outside

section Switches

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {B : Finset K} {y : K} {hy : y ∉ B} {k : ℕ} {hk : 2 ≤ k} {Z : Fin k → Finset K}
  {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B} {ψ : AddChar K E}
  {F : WeilSheaf K 2 (puncturedAffineLine K (insert y B))}

private lemma mem_switch {α : Type*} [DecidableEq α] {a : α} {T : Finset α} :
    some a ∈ switchSet T ↔ a ∈ T := by
  unfold switchSet
  split <;> simp

omit [Field K] [Fintype K] [Fact (ringChar K ≠ 2)] in
private lemma admissible (j : ℕ) (hj : j + 2 ≤ k) (hy : y ∉ B)
    (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B) :
    MCAdmissible (insert y B) (maskedInertia B y hy Z hZ j hj) := by
  cases j with
  | zero => exact (mcStep_first_rank B y hy _ (hZ _).1 (hZ _).2).2.2
  | succ j =>
    have h := (necklaceInertiaState B y hy Z hZ (j + 1) hj).property.2 (by omega)
    exact (twist_rank_increase _ _ (switchSet_subset (nextMask_subset y hZ (j + 1) hj))
      (switchSet_card_ge_two (hZ _).1) _ _ h.rankFun_lt h.rankFunInt_eq h.gap_ge).2.2

omit [Field K] [Fintype K] [Fact (ringChar K ≠ 2)] in
private lemma inertia_succ (j : ℕ) (hj : j + 3 ≤ k) (hy : y ∉ B)
    (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B) :
    necklaceInertia B y hy Z hZ (j + 1) hj =
      mcStep (insert y B) _ (admissible j (by omega) hy hZ) := by
  cases j <;> rfl

omit [Field K] [Fintype K] [Fact (ringChar K ≠ 2)] in
private lemma opp_one (h : 3 ≤ k) (hy : y ∉ B) (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B)
    (x : Option K) : (necklaceInertia B y hy Z hZ 1 h).oppCount x = 0 := by
  rw [inertia_succ 0 h hy hZ, mcStep_oppCount]
  change (twistStep _ (kummerInertia y)).distLargeCount x = 0
  simp only [LocalInertia.distLargeCount, twistStep, kummerInertia]
  split_ifs <;> simp

/-- At index one the entire finite sum condition is equivalent to vanishing
at the roots of the new mask. No conditions remain at any other puncture. -/
theorem finite_sum_one_iff {h : 3 ≤ k} (p : Prefix ψ B hk Z y hy hZ 1 h F) (hψ : ψ ≠ 1) :
    let D := maskedDatum _ _ (nextMask_subset y hZ 1 h) F (p.geometric hψ).1
    let I := maskedInertia B y hy Z hZ 1 h
    (∑ a ∈ insert y B, rationalStalkRank D.directImage a =
      ∑ a ∈ insert y B, I.distCount (some a)) ↔
      ∀ a ∈ Z ⟨2, h⟩, rationalStalkRank D.directImage a = 0 := by
  intro D I
  have ht (a : K) (ha : a ∈ Z ⟨2, h⟩) : I.distCount (some a) = 0 := by
    unfold I
    rw [maskedInertia, twistStep_distCount, ite_eq_left (mem_switch.mpr ha)]
    exact opp_one h hy hZ _
  have hu (a : K) (ha : a ∉ Z ⟨2, h⟩) :
      I.distCount (some a) = rationalStalkRank D.directImage a := by
    unfold I
    rw [maskedInertia, twistStep_distCount,
      ite_eq_right (mt mem_switch.mp ha)]
    exact (unmasked_one p hψ a).symm.trans
      (outside_mask (nextMask_subset y hZ 1 h) (hZ _).1 (p.geometric hψ).1 ha).symm
  constructor
  · intro e a ha
    have le : ∀ b ∈ insert y B, I.distCount (some b) ≤ rationalStalkRank D.directImage b := by
      intro b _
      by_cases hb : b ∈ Z ⟨2, h⟩
      · rw [ht b hb]; exact Nat.zero_le _
      exact (hu b hb).le
    exact ((Finset.sum_eq_sum_iff_of_le le).mp e.symm a
      (nextMask_subset y hZ 1 h ha)).symm.trans (ht a ha)
  intro hz
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ Z ⟨2, h⟩
  · exact (hz a ha).trans (ht a ha).symm
  exact (hu a ha).symm

/-- Only the roots of a new mask require opposite invariant dimensions.
The predicted value there counts the preceding input's distinguished blocks
of length at least two. -/
def SwitchedRanks (hψ : ψ ≠ 1) (B : Finset K) (hk : 2 ≤ k) (Z : Fin k → Finset K)
    (y : K) (hy : y ∉ B) (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B) : Prop :=
  ∀ (j : ℕ) (hj : j + 4 ≤ k) (F : WeilSheaf K 2 (puncturedAffineLine K (insert y B)))
    (p : Prefix ψ B hk Z y hy hZ (j + 1) (by omega) F),
    let D := maskedDatum _ _ (nextMask_subset y hZ (j + 1) (by omega)) F (p.geometric hψ).1
    ∀ a ∈ Z ⟨j + 2, by omega⟩, rationalStalkRank D.directImage a =
      (maskedInertia B y hy Z hZ j (by omega)).distLargeCount (some a)

variable {hψ : ψ ≠ 1}

/-- Propagate all finite local data from just the new quadratic roots. -/
theorem finite_of_switched (hs : SwitchedRanks hψ B hk Z y hy hZ)
    {j : ℕ} {hj : j + 2 ≤ k} (p : Prefix ψ B hk Z y hy hZ j hj F) (hlen : j + 3 ≤ k)
    (a : K) :
    rationalStalkRank
      (maskedDatum _ _ (nextMask_subset y hZ j hj) F (p.geometric hψ).1).directImage a =
      (maskedInertia B y hy Z hZ j hj).distCount (some a) := by
  induction p with
  | start =>
    have p : Prefix ψ B hk Z y hy hZ 0 hk
        (shiftKummerOnPunctured K 2 (insert y B) y (Finset.mem_insert_self _ _)) := .start
    obtain ⟨_, ho, hp, -⟩ := exists_opens p hψ
    exact (counts_zero p hψ hp ho).1 a
  | @next j hj F G hF p s ho hr ih =>
    rw [maskedInertia, twistStep_distCount, inertia_succ j hj hy hZ]
    by_cases ha : a ∈ Z ⟨j + 2, hj⟩
    · rw [ite_eq_left (mem_switch.mpr ha), mcStep_oppCount]
      exact hs j hlen G (p.next s ho hr) a ha
    rw [ite_eq_right (mt mem_switch.mp ha), mcStep_distCount]
    refine (outside_mask (nextMask_subset y hZ (j + 1) hj) (hZ _).1
      ((p.next s ho hr).geometric hψ).1 ha).trans ?_
    have e := step_finite (hj := hj) p hψ s ho hr ((p.next s ho hr).geometric hψ).1 a
    rw [ih hj, necklaceRank_succ hj] at e
    have le := (admissible j (by omega) hy hZ).2.1
    change _ + (maskedInertia B y hy Z hZ j (by omega)).rank = _ at e
    omega

omit [Field K] [Fintype K] [Fact (ringChar K ≠ 2)] in
private lemma infinity_one (h : 3 ≤ k) (hy : y ∉ B) (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B) :
    (maskedInertia B y hy Z hZ 1 h).distCount none =
      if Odd (Z ⟨2, h⟩).card then 0 else (Z ⟨1, by omega⟩).card := by
  have hn (T : Finset K) : none ∈ switchSet T ↔ Odd T.card := by
    unfold switchSet
    split <;> simp_all
  simp only [maskedInertia, twistStep_distCount, hn, opp_one h hy hZ]
  split
  · rfl
  rw [inertia_succ 0 h hy hZ, mcStep_distCount, ← necklaceRank_succ h, necklaceRank_one]
  let T := Z ⟨1, by omega⟩
  change (twistStep (switchSet T) (kummerInertia y)).distCount none +
    (T.card + 1 - (if Even T.card then 1 else 0) - 1) = T.card
  simp only [twistStep_distCount, hn]
  have ht : 0 < T.card := Finset.card_pos.mpr (hZ ⟨1, by omega⟩).1
  by_cases he : Even T.card
  · simp only [he, Nat.not_odd_iff_even.mpr he, ↓reduceIte]
    change 1 + (T.card + 1 - 1 - 1) = T.card
    omega
  simp [he, Nat.not_even_iff_odd.mp he, kummerInertia, LocalInertia.oppCount]

/-- Exact remaining test at index one for any forward partner. -/
theorem localPresentation_one_iff {h : 3 ≤ k} (p : Prefix ψ B hk Z y hy hZ 1 h F)
    (hψ : ψ ≠ 1) {P : LisseOnDenseOpen K 2}
    (hp : (maskedDatum _ _ (nextMask_subset y hZ 1 h) F (p.geometric hψ).1).IsFourierPartner ψ P) :
    let D := maskedDatum _ _ (nextMask_subset y hZ 1 h) F (p.geometric hψ).1
    Nonempty (LocalPresentation ψ (insert y B) D (maskedInertia B y hy Z hZ 1 h)) ↔
      (∀ a ∈ Z ⟨2, h⟩, rationalStalkRank D.directImage a = 0) ∧
      Module.finrank E (P.kummerTwist.directImage.stalk (affineLine.origin K)).carrier =
        if Odd (Z ⟨2, h⟩).card then 0 else (Z ⟨1, by omega⟩).card := by
  intro D
  rw [← infinity_one h hy hZ]
  have hr : 2 ≤ (maskedInertia B y hy Z hZ 1 h).rank :=
    necklaceRank_ge_two B y hy Z hZ le_rfl h
  constructor
  · rintro ⟨L⟩
    obtain ⟨e⟩ := twist_iso (partner_iso hp L.forward).some L.open_dual
    exact ⟨(finite_sum_one_iff p hψ).mp (L.finite_sum hr),
      (nonempty_equiv_stalk_of_iso e _).some.toLinearEquiv.finrank_eq.trans (L.origin hr)⟩
  rintro ⟨hf, ht⟩
  obtain ⟨Q, ho, hq, G, hg, hi⟩ := exists_opens p hψ
  obtain ⟨e⟩ := twist_iso (partner_iso hp hq).some ho
  exact ⟨⟨Q, G, hg, hq, hi, ho, fun _ ↦ (finite_sum_one_iff p hψ).mpr hf,
    fun _ ↦ (nonempty_equiv_stalk_of_iso e _).some.toLinearEquiv.finrank_eq.symm.trans ht⟩⟩

end Switches

/-- A single nontrivial character for each cut suffices for the estimate. -/
theorem necklace_estimate_of_origin
    (h : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      Fintype.card K % 4 = 1 → ∀ [Fact (ringChar K ≠ 2)]
      (B : Finset K) (y : K) (hy : y ∉ B) {k : ℕ} (hk : 2 ≤ k) (Z : Fin k → Finset K)
      (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B), ∃ (ψ : AddChar K E) (hψ : ψ ≠ 1),
        OriginCalculation hψ B hk Z y hy hZ) :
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
  apply necklace_estimate_of_katzChain
  intro K _ _ _ hq _ B y hy k hk Z hZ
  obtain ⟨ψ, hψ, hc⟩ := h K hq B y hy hk Z hZ
  exact ⟨2, inferInstance, inferInstance, ψ, hψ,
    nonempty_necklaceKatzChain_of_local (localCalculation_of_origin hc)⟩

end Paley.Arithmetic.NecklaceLocalFourier
