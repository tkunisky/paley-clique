/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.NecklaceLocalFourier
import all Paley.Arithmetic.NecklaceLocalFourier
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.FourierGeometricIrred
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.BoundaryStalkInvariantsUnconditional
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.WeilFundamentalRepresentationTensor

/-!
# Inertia at the roots of a necklace mask

A ramified line and the trivial character have disjoint isotypic subspaces.
If they exhaust the generic stalk, every invariant vector is detected by an
invariant covector. The weight bounds on the direct images of the sheaf and
its dual then force purity at the boundary. At a shared mask root the
collision calculation rules out purity. This proves `switched_one`, hence
`first_origin_one`, even for overlapping masks.

The jump in rank between a nonzero frequency and zero is the input rank.
We interpolate the difference of two trace sums in extension degree.
Subtracting the zero frequency once per summand makes the difference
insensitive to rational punctures. This proves `forward_rank` and gives
the other quotient dimension in `inverse_rank`. These are dimension
formulas. They do not identify the inertia action on the quotients.

`originCalculation_iff_switch` isolates two remaining comparisons. One
concerns the total change at repeated finite roots and the other the
quadratic invariants at the Fourier origin. At length four only the
second comparison survives, as `nonempty_necklaceKatzChain_four_iff` shows.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

open AlgebraicGeometry CategoryTheory Limits WeilSheaf
open scoped ProEtale

universe u

namespace Paley.Arithmetic.NecklaceKatzInertia

open TameCurveBound QuadraticGauss QuadraticKummer NecklaceMC FourierGeom
open MellinModTwoEuler NecklaceSealing NecklaceLocalFourier

local notation "E" => PadicAlgCl 2

section Linear

variable {G V L : Type*} [Group G] [AddCommGroup V] [Module E V]
  [AddCommGroup L] [Module E L]

private abbrev fixed (ρ : Representation E G V) (I : Subgroup G) :=
  Representation.invariants (ρ.comp I.subtype)

private lemma fixed_hom (ρ : Representation E G V) (χ : Representation E G L)
    (I : Subgroup G) (f : fixed (χ.linHom ρ) I) (g : I) (x : L) :
    ρ g (f.val x) = f.val (χ g x) := by
  have h : χ.linHom ρ g f.val = f.val := f.property g
  have he := LinearMap.congr_fun h (χ g x)
  rwa [Representation.linHom_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at he

private lemma ramified {A : FrobeniusModule E} (ρ : Representation E G V)
    (χ : Representation E G L) (I : Subgroup G) (d : Module.finrank E L = 1)
    (hv : 0 < Module.finrank E (fixed ρ I)) (e : A.carrier ≃ₗ[E] fixed (χ.linHom ρ) I)
    (hz : Module.finrank E A.carrier = 0) : ∃ (g : I) (x : L), χ g x ≠ x := by
  by_contra! h
  have := Module.nontrivial_of_finrank_pos hv
  have := Module.nontrivial_of_finrank_pos (d ▸ Nat.one_pos : 0 < Module.finrank E L)
  obtain ⟨v, hv⟩ := exists_ne (0 : fixed ρ I)
  obtain ⟨x, hx⟩ := exists_ne (0 : L)
  obtain ⟨p, hp⟩ := Module.Projective.exists_dual_eq_one E hx
  let f := p.smulRight v.val
  have hf : f ∈ fixed (χ.linHom ρ) I := by
    intro g
    change χ.linHom ρ g f = f
    ext w
    rw [Representation.linHom_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      show χ (g.val)⁻¹ w = w from h g⁻¹ w]
    simp only [f, LinearMap.smulRight_apply, map_smul, show ρ g v.val = v.val from v.property g]
  have := Module.Finite.equiv e
  have hs := Module.finrank_zero_iff.mp (e.finrank_eq.symm.trans hz)
  have ht : f = 0 := congrArg Subtype.val (Subsingleton.elim (⟨f, hf⟩ :
    fixed (χ.linHom ρ) I) 0)
  exact hv (Subtype.ext (by simpa [f, hp] using LinearMap.congr_fun ht x))

private lemma split_fixed [FiniteDimensional E V] [FiniteDimensional E L]
    (ρ : Representation E G V) (χ : Representation E G L) (I : Subgroup G)
    (d : Module.finrank E L = 1) (hne : ∃ (g : I) (x : L), χ g x ≠ x) :
    let r := Module.finrank E (fixed ρ I) + Module.finrank E (fixed (χ.linHom ρ) I)
    r ≤ Module.finrank E V ∧ (r = Module.finrank E V →
      ∀ v : fixed ρ I, v ≠ 0 → ∃ f : fixed ρ.dual I, f.val v.val ≠ 0) := by
  obtain ⟨g, x, hx⟩ := hne
  have hx' : x ≠ 0 := by rintro rfl; exact hx (map_zero _)
  let ev : fixed (χ.linHom ρ) I →ₗ[E] V :=
    (LinearMap.applyₗ x).comp (fixed (χ.linHom ρ) I).subtype
  have inj : Function.Injective ev := by
    intro f h e
    change f.val x = h.val x at e
    apply Subtype.ext
    ext w
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' x hx').mp d w
    rw [map_smul, map_smul, e]
  let W := LinearMap.range ev
  have hd : Disjoint (fixed ρ I) W := by
    rw [Submodule.disjoint_def]
    rintro _ h ⟨f, rfl⟩
    have hz : f.val (χ g x - x) = 0 := by
      rw [map_sub, ← fixed_hom ρ χ I f g x, sub_eq_zero]
      exact h g
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ (sub_ne_zero.mpr hx)).mp d x
    change f.val x = 0
    rw [← hc, map_smul, hz, smul_zero]
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (fixed ρ I) W
  rw [hd.eq_bot, finrank_bot, Nat.add_zero, show Module.finrank E W = _ from
    (LinearEquiv.ofInjective ev inj).finrank_eq.symm] at dim
  refine ⟨dim.ge.trans (Submodule.finrank_le _), fun he v hv ↦ ?_⟩
  have ht := Submodule.eq_top_of_finrank_eq (dim.trans he)
  have hn : v.val ∉ W := fun h ↦ hv (Subtype.ext (Submodule.disjoint_def.mp hd _ v.property h))
  obtain ⟨f, hf, hfW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have hz (w : V) (hw : w ∈ W) : f w = 0 :=
    (Submodule.mem_bot E).mp (hfW ▸ (show f w ∈ W.map f from ⟨w, hw, rfl⟩))
  refine ⟨⟨f, ?_⟩, hf⟩
  intro b
  change ρ.dual b f = f
  ext w
  change f (ρ (b.val)⁻¹ w) = f w
  obtain ⟨u, hu, _, ⟨m, rfl⟩, rfl⟩ := Submodule.mem_sup.mp
    (show w ∈ fixed ρ I ⊔ W by rw [ht]; exact Submodule.mem_top)
  have h : ρ (b.val)⁻¹ (ev m) ∈ W := by
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' x hx').mp d (χ (b.val)⁻¹ x)
    refine ⟨c • m, ?_⟩
    rw [map_smul]
    change c • m.val x = ρ (b.val)⁻¹ (m.val x)
    rw [← map_smul, hc]
    exact (fixed_hom ρ χ I m b⁻¹ x).symm
  rw [map_add, show ρ (b.val)⁻¹ u = u from hu b⁻¹, map_add, map_add, hz _ h,
    hz _ (LinearMap.mem_range_self ev m)]

private lemma dual_weight (A D : FrobeniusModule E) (ι : E →+* ℂ) (q : ℕ)
    (ha : A.HasWeightsAtMost ι q 0) (hd : D.HasWeightsAtMost ι q 0)
    (B : D.carrier →ₗ[E] A.carrier →ₗ[E] E)
    (hf : ∀ f x, B (D.frobenius f) (A.frobenius x) = B f x)
    (hn : ∀ v, v ≠ 0 → ∃ f, B f v ≠ 0) : A.IsPureOfWeight ι q 0 := by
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
  rw [map_inv₀, norm_inv, zero_div, Real.rpow_zero, inv_le_one₀
    (norm_pos_iff.mpr ((map_ne_zero ι).mpr h0))] at h
  simpa using h

end Linear

section Stalk

variable {G V W : Type*} [Group G] [AddCommGroup V] [Module E V]
  [AddCommGroup W] [Module E W] {ρ : Representation E G V}
  {σ : Representation E G W} {I : Subgroup G} {Φ : G} {A : FrobeniusModule E}

private def Realizes (ρ : Representation E G V) (I : Subgroup G) (Φ : G)
    (A : FrobeniusModule E) : Prop :=
  ∃ e : A.carrier ≃ₗ[E] fixed ρ I, ∀ v, (e (A.frobenius v) : V) = ρ Φ (e v)

private lemma Realizes.transport (h : Realizes ρ I Φ A) (e : ρ.Equiv σ) :
    Realizes σ I Φ A := by
  obtain ⟨a, ha⟩ := h
  have he (g : G) (v : V) : e (ρ g v) = σ g (e v) :=
    LinearMap.congr_fun (e.isIntertwining' g) v
  have hh : ∀ v, v ∈ fixed ρ I ↔ e.toLinearEquiv v ∈ fixed σ I := by
    intro v
    constructor
    · intro hv g
      change σ g (e v) = e v
      rw [← he, show ρ g v = v from hv g]
    intro hv g
    apply e.injective
    exact (he g v).trans (hv g)
  refine ⟨a.trans (e.toLinearEquiv.submoduleMap _ |>.trans (LinearEquiv.ofEq _ _ ?_)), ?_⟩
  · ext w
    obtain ⟨v, rfl⟩ := e.toLinearEquiv.surjective w
    rw [← hh]
    constructor
    · rintro ⟨w, hw, h⟩
      rwa [← e.toLinearEquiv.injective h]
    exact fun h ↦ ⟨v, h, rfl⟩
  intro v
  change e (a (A.frobenius v)) = σ Φ (e (a v))
  rw [ha, he]

private lemma Realizes.pure {D : FrobeniusModule E} (h : Realizes ρ I Φ A)
    (d : Realizes ρ.dual I Φ D) {ι : E →+* ℂ} {q : ℕ}
    (ha : A.HasWeightsAtMost ι q 0) (hd : D.HasWeightsAtMost ι q 0)
    (hn : ∀ v : fixed ρ I, v ≠ 0 → ∃ f : fixed ρ.dual I, f.val v.val ≠ 0) :
    A.IsPureOfWeight ι q 0 := by
  obtain ⟨a, he⟩ := h
  obtain ⟨b, hf⟩ := d
  let i := (fixed ρ I).subtype.comp a.toLinearMap
  let j := (fixed ρ.dual I).subtype.comp b.toLinearMap
  refine dual_weight A D ι q ha hd ((LinearMap.lcomp E _ i).comp j) ?_ ?_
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

local notation "M" =>
  universalLisseMonodromy 2 (Scheme.Hom.geometricFiber (U ↘ Spec (CommRingCat.of K))) K

variable (s : Spec (.of (AlgebraicClosure K)) ⟶ U)
  (GU : Type u) [Group GU] [TopologicalSpace GU] [IsTopologicalGroup GU] [CompactSpace GU]
  [∀ P, MulAction GU ((fiber s).obj P)] [PreGaloisCategory.IsFundamentalGroup (fiber s) GU]
  {sC : Spec (.of (AlgebraicClosure K)) ⟶ C} (τ : fiber (s ≫ j) ≅ fiber sC)
  (GC : Type u) [Group GC] [TopologicalSpace GC] [IsTopologicalGroup GC] [CompactSpace GC]
  [∀ P, MulAction GC ((fiber sC).obj P)] [PreGaloisCategory.IsFundamentalGroup (fiber sC) GC]

include τ GC in
-- Use a single path for the tensor, dual and specialization isomorphisms.
private lemma simultaneous [IsRegular (U ↘ Spec (.of K)).geometricFiber]
    [ConnectedSpace (U ↘ Spec (.of K)).geometricFiber]
    (x : C.finitePoints) (hx : x.val ∉ Set.range j.base) (a : U.finitePoints) :
    let W := ofFundamentalGroup (U ↘ Spec (.of K)) s GU
    let A := ObjectProperty.FullSubcategory (fun F : WeilSheaf K 2 U ↦ F.IsLisse)
    ∃ (e : A ≌ ObjectProperty.FullSubcategory (W.isLisseRep 2))
      (I : Subgroup W.carrier) (Φ : W.carrier),
      (∀ F : A, Module.finrank E (e.functor.obj F).obj.V =
        Module.finrank E (F.obj.stalk a).carrier) ∧
      (∀ F : A, Nonempty ((e.functor.obj ⟨F.obj.dual F.property, F.property.dual⟩).obj.ρ.Equiv
        (e.functor.obj F).obj.ρ.dual)) ∧
      (∀ F H : A, Nonempty ((e.functor.obj ⟨F.obj.tensorObj H.obj F.property,
        F.property.tensorObj H.property⟩).obj.ρ.Equiv
          ((e.functor.obj F).obj.ρ.tprod (e.functor.obj H).obj.ρ))) ∧
      ∀ F : A, Realizes (e.functor.obj F).obj.ρ I Φ (((lowerStar j).obj F.obj).stalk x) := by
  have hjU : j ≫ C ↘ Spec (.of K) = U ↘ Spec (.of K) := comp_over j _
  have : SmoothOfRelativeDimension 1 (U ↘ Spec (.of K)) :=
    hjU ▸ (zero_add 1) ▸ (inferInstance : SmoothOfRelativeDimension (0 + 1) (j ≫ C ↘ Spec (.of K)))
  have : Smooth (U ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  intro W A
  obtain ⟨B₀⟩ := nonempty_basePointData W
  obtain ⟨ξ, hξ⟩ := exists_comp_eq_of_weaklyEtale_of_surjective (UniversalCover.proj B₀.t)
    (UniversalCover.surjective_proj B₀.t) (genericGeomPoint (U ↘ Spec (.of K)) j)
  let B := BasePointData.ofLift j s GU B₀ ξ hξ
  let z : ↥((Set.range j.base)ᶜ) := ⟨x.val, hx⟩
  obtain ⟨e, ho, hd, -, ht, hf⟩ := exists_equivalence_isLisse_of_lisseMonodromy W 2 M B
    (universalLisseMonodromy_isEquivalenceAt 2 _ K B.t)
  refine ⟨e, boundaryInertia (p := C ↘ Spec (.of K)) (pU := U ↘ Spec (.of K)) j s GU z,
    boundaryResidueFrobenius j s GU hjU τ GC z, fun F ↦ (ho F a).choose.finrank_eq.symm,
    hd, ht, fun F ↦ ?_⟩
  obtain ⟨f, hf⟩ := hf F
  obtain ⟨γ, n, hγ, ⟨N⟩⟩ := exists_boundaryNeighbourhood_conj j s GU τ GC z x rfl
  obtain ⟨T, hT, hr, he⟩ := exists_linearMap_stalk_directImage_fundamentalRep_conj j s GU τ GC
    B₀ ξ hξ F.obj F.property z x rfl hγ N
  exact Representation.exists_linearEquiv_invariants_of_conj (e.functor.obj F).obj.ρ _ f hf
    (boundaryInertia (p := C ↘ Spec (.of K)) (pU := U ↘ Spec (.of K)) j s GU z)
    (⟨_, hγ⟩ : weilGroup (U ↘ Spec (.of K)) s GU)
    (boundaryResidueFrobenius j s GU hjU τ GC z) T hT hr _ he

set_option maxHeartbeats 300000 in
-- The dual and tensor comparisons share one sheaf–representation equivalence.
private lemma boundary_comparison (x : C.finitePoints) (hx : x.val ∉ Set.range j.base)
    (a : U.finitePoints) {L Y F : WeilSheaf K 2 U} (hL : L.IsLisse) (hY : Y.IsLisse)
    (hF : F.IsLisse) (hl : Module.finrank E (L.stalk a).carrier = 1)
    (hy : 0 < Module.finrank E (((directImage j).obj Y).stalk x).carrier)
    (hz : Module.finrank E (((directImage j).obj (L.tensorObj Y hL)).stalk x).carrier = 0) :
    let r := Module.finrank E (((directImage j).obj F).stalk x).carrier +
      Module.finrank E (((directImage j).obj (L.tensorObj F hL)).stalk x).carrier
    r ≤ Module.finrank E (F.stalk a).carrier ∧
      (∀ {ι : E →+* ℂ} {q : ℕ},
        (((directImage j).obj F).stalk x).HasWeightsAtMost ι q 0 →
        (((directImage j).obj (F.dual hF)).stalk x).HasWeightsAtMost ι q 0 →
        r = Module.finrank E (F.stalk a).carrier →
        (((directImage j).obj F).stalk x).IsPureOfWeight ι q 0) := by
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
  refine ⟨eq.trans_le (hle.trans_eq (dim f)), fun ha hd h ↦ ?_⟩
  exact (real f).pure ((real _).transport (dual f).some)
    ha hd (heq (eq.symm.trans (h.trans (dim f).symm)))

end Boundary

section Roots

open TameEulerChar

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {B T : Finset K} {y a : K} {ψ : AddChar K E} {k : ℕ}
  {hk : 2 ≤ k} {Z : Fin k → Finset K} {hy : y ∉ B} {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B}
  {F : WeilSheaf K 2 (puncturedAffineLine K (insert y B))}

omit [Fact (ringChar K ≠ 2)] [DecidableEq K] in
private lemma missing {S : Finset K} (ha : a ∈ S) :
    (linePoint a).val ∉ Set.range (puncturedAffineLineIncl K S).base := by
  let L := FiniteField.galoisExtension K 1
  let z := (AffineSpace.fieldPointsEquiv K L).symm (algebraMap K L a)
  rw [range_puncturedAffineLineIncl]
  change z.val (IsLocalRing.closedPoint L) ∉ puncturedAffineLineOpen K S
  rw [Subsingleton.elim (IsLocalRing.closedPoint L) (default : Spec (.of L))]
  exact fun h ↦ (mem_puncturedAffineLineOpen_iff K S L z).mp h a ha
    ((AffineSpace.fieldPointsEquiv K L).apply_symm_apply _)

private lemma shift_positive (B : Finset K) (ha : a ≠ y) :
    0 < Module.finrank E (((directImage (puncturedAffineLineIncl K (insert y B))).obj
      (shiftKummerOnPunctured K 2 (insert y B) y (Finset.mem_insert_self _ _))).stalk
        (linePoint a)).carrier := by
  have hy : y ∈ ({y} : Finset K) := Finset.mem_singleton_self _
  have hr : ({y} : Finset K) ⊆ insert y B :=
    Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
  let h := isLisse_shiftKummerOnPunctured K 2 {y} y hy
  refine lt_of_lt_of_le ?_ (restrict_mono hr h
    (isLisse_shiftKummerOnPunctured K 2 _ y (hr hy))
    (first_shift hr (Finset.Subset.refl _) hy) (linePoint a))
  let t := puncturedAffineLinePoint K {y} a (by simpa using ha)
  let z := finitePointOfFieldPoint t
  have he : (puncturedAffineLineIncl K {y}).base z.val = (linePoint a).val := by
    rw [linePoint, ← fieldPointsEquiv_puncturedAffineLinePoint K {y} a (by simpa using ha),
      Equiv.symm_apply_apply]
    rfl
  obtain ⟨e⟩ := nonempty_equiv_stalk_directImage (puncturedAffineLineIncl K {y})
    (shiftKummerOnPunctured K 2 {y} y hy) z (linePoint a) he
  exact lt_of_lt_of_le (by decide : 0 < 1)
    ((finrank_stalk_shiftKummerOnPunctured K 2 _ _ _ z).symm.trans
      e.toLinearEquiv.finrank_eq.symm).le

private lemma mask_compare (hψ : ψ ≠ 1) (hy : y ∉ B) (ht : T ⊆ B) (ha : a ∈ T)
    (hF : F.IsLisse) (w : (puncturedAffineLine K (insert y B)).finitePoints) :
    let D := puncturedDatum _ F hF
    let H := maskedDatum _ _ (ht.trans (Finset.subset_insert y B)) F hF
    let r := Module.finrank E (D.directImage.stalk (linePoint a)).carrier +
      Module.finrank E (H.directImage.stalk (linePoint a)).carrier
    r ≤ Module.finrank E (F.stalk w).carrier ∧
      (∀ {ι : E →+* ℂ} {q : ℕ},
        (D.directImage.stalk (linePoint a)).HasWeightsAtMost ι q 0 →
        ((puncturedDatum _ _ hF.dual).directImage.stalk (linePoint a)).HasWeightsAtMost ι q 0 →
        r = Module.finrank E (F.stalk w).carrier →
        (D.directImage.stalk (linePoint a)).IsPureOfWeight ι q 0) := by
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
  exact boundary_comparison i (linePoint a) (missing (h ha)) w hL hY hF
    (finrank_stalk_maskKummerOnPunctured K 2 S T h w) (shift_positive B e) hz

/-- A mask root contributes at most the previous rank drop. Equality forces
weight zero on the original boundary stalk, even if the root is singular. -/
theorem mask_root_bound {j : ℕ} {hj : j + 2 ≤ k}
    (p : Prefix ψ B hk Z y hy hZ j hj F) (hψ : ψ ≠ 1) (ht : T ⊆ B) (ha : a ∈ T)
    (ι : E →+* ℂ) :
    let D := puncturedDatum _ F (p.geometric hψ).1
    let H := maskedDatum _ _ (ht.trans (Finset.subset_insert y B)) F (p.geometric hψ).1
    let r := rationalStalkRank D.directImage a + rationalStalkRank H.directImage a
    r ≤ necklaceRank B y hy Z hZ j hj ∧ (r = necklaceRank B y hy Z hZ j hj →
      (D.directImage.stalk (linePoint a)).IsPureOfWeight ι (Nat.card K) 0) := by
  let S := insert y B
  let hF : F.IsLisse := (p.geometric hψ).1
  obtain ⟨w, hw⟩ := p.rank
  have hd : (F.dual hF).IsPunctuallyPureOfWeight ι 0 := fun x ↦ by
    obtain ⟨d⟩ := nonempty_equiv_stalk_dual hF x
    simpa only [neg_zero] using (p.pure hψ ι x).dual.of_equiv d
  obtain ⟨hle, he⟩ := mask_compare hψ hy ht ha hF w
  have hh := he
    ((puncturedDatum S F hF).hasWeightsAtMost_directImage (p.pure hψ ι).hasWeightsAtMost _)
    ((puncturedDatum S _ hF.dual).hasWeightsAtMost_directImage hd.hasWeightsAtMost _)
  have hdeg := Nat.eq_one_of_dvd_one (degreeOver_finitePointOfFieldPoint_dvd
    ((AffineSpace.fieldPointsEquiv K (FiniteField.galoisExtension K 1)).symm
      (algebraMap K _ a)))
  rw [hw] at hle
  rw [hw, Scheme.Hom.residueCard, linePoint, hdeg, pow_one] at hh
  dsimp only
  rw [point_rank, point_rank]
  exact ⟨hle, hh⟩

end Roots

section Collision

open TameEulerChar FiniteField

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {S Z : Finset K} {y a : K} {ψ : AddChar K E} {P W : LisseOnDenseOpen K 2}

local notation "L" n:max => galoisExtension K n

-- The collision calculation uses purity only at the specified stalk.
private lemma pure_collision_rank (hψ : ψ ≠ 1) (hZ : Z ⊆ S) (hn : Z.Nonempty) (hy : y ∈ S)
    (hyZ : y ∉ Z) (hp : (firstInput hZ hy).IsFourierPartner ψ P)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ W) (ha : a ∈ insert y Z) {ι : E →+* ℂ}
    (hA : (W.directImage.stalk (linePoint a)).IsPureOfWeight ι (Nat.card K) 2) :
    Module.finrank E (W.directImage.stalk (linePoint a)).carrier = 2 * ((Z.card - 1) / 2) := by
  obtain ⟨C, hc⟩ := compare_conv hZ hy hyZ ι hψ hp hi
  have hd := Nat.eq_one_of_dvd_one (degreeOver_finitePointOfFieldPoint_dvd
    ((AffineSpace.fieldPointsEquiv K (L 1)).symm (algebraMap K (L 1) a)))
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
private lemma pure_unnormalized {A F : WeilSheaf K 2 (puncturedAffineLine K S)}
    (hA : A.IsLisse) (hF : F.IsLisse) (e : A.constantTwist (cyclotomicUnit K 2) ≅ F)
    {ι : E →+* ℂ}
    (hp : ((puncturedDatum S F hF).directImage.stalk (linePoint a)).IsPureOfWeight
      ι (Nat.card K) 0) :
    ((puncturedDatum S A hA).directImage.stalk (linePoint a)).IsPureOfWeight
      ι (Nat.card K) 2 := by
  let j := puncturedAffineLineIncl K S
  let b := cyclotomicUnit K 2
  obtain ⟨u⟩ := nonempty_equiv_stalk_of_iso
    ((directImage j).mapIso e.symm ≪≫ directImageConstantTwistIso j A b) (linePoint a)
  obtain ⟨v⟩ := ((directImage j).obj A).nonempty_equiv_stalk_constantTwist b (linePoint a)
  have hd := Nat.eq_one_of_dvd_one (degreeOver_finitePointOfFieldPoint_dvd
    ((AffineSpace.fieldPointsEquiv K (L 1)).symm (algebraMap K (L 1) a)))
  intro α hα
  have h := hp _ ((u.trans v).symm.hasEigenvalue
    ((FrobeniusModule.hasEigenvalue_frobeniusEnd_rescale_iff (pow_ne_zero _ b.ne_zero) α).mpr hα))
  rw [linePoint, hd, pow_one, map_mul, norm_mul, show (b : E) = _ from cyclotomicUnit_eq K 2,
    map_inv₀, map_natCast, norm_inv, Complex.norm_natCast, zero_div, Real.rpow_zero,
    ← div_eq_inv_mul, div_eq_iff (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul] at h
  simpa using h

end Collision

section First

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {B T : Finset K} {y a : K} {ψ : AddChar K E} {k : ℕ}
  {hk : 2 ≤ k} {Z : Fin k → Finset K} {hy : y ∉ B} {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B}
  {F : WeilSheaf K 2 (puncturedAffineLine K (insert y B))} {h : 3 ≤ k}

private lemma first_drop (p : Prefix ψ B hk Z y hy hZ 1 h F) (hψ : ψ ≠ 1) (a : K) :
    rationalStalkRank (puncturedDatum _ F (p.geometric hψ).1).directImage a + 1 =
      (if a ∈ insert y (Z ⟨1, hk⟩) then 0 else 1) + necklaceRank B y hy Z hZ 1 h := by
  cases p with
  | @next _ _ A _ _ prev s ho hr =>
    have eq := step_finite (hj := h) prev hψ s ho hr ((prev.next s ho hr).geometric hψ).1 a
    rw [(counts_zero prev hψ s.forward ho).1 a, necklaceRank_zero] at eq
    have hn : y ∉ Z ⟨1, hk⟩ := fun h ↦ hy ((hZ _).2 h)
    rw [← initial_dist hn a]
    exact eq

/-- At a branch point of the first input the first output loses precisely
one dimension and cannot be pure. The collision loses two pure dimensions. -/
theorem impure_one (p : Prefix ψ B hk Z y hy hZ 1 h F) (hψ : ψ ≠ 1)
    (ha : a ∈ insert y (Z ⟨1, hk⟩)) (ι : E →+* ℂ) :
    ¬ ((puncturedDatum _ F (p.geometric hψ).1).directImage.stalk (linePoint a)).IsPureOfWeight
      ι (Nat.card K) 0 := by
  have hd := first_drop p hψ a
  rw [ite_eq_left ha, zero_add, necklaceRank_one, point_rank] at hd
  have hF := p.geometric hψ
  have hn : y ∉ Z ⟨1, hk⟩ := fun h ↦ hy ((hZ _).2 h)
  have ht := Finset.card_pos.mpr (hZ ⟨1, hk⟩).1
  cases p with
  | @next _ _ A G _ prev s ho hr =>
    cases prev with
    | start =>
      intro hp
      have hu := pure_unnormalized s.lisse hF.1 s.normalized.some hp
      have e := pure_collision_rank hψ (nextMask_subset y hZ 0 (by omega)) (hZ _).1
        (Finset.mem_insert_self _ _) hn s.forward s.inverse ha hu
      rw [normalized_direct s.lisse hF.1 s.normalized.some, e] at hd
      simp only [even_iff_two_dvd] at hd
      split at hd <;> omega

/-- The first output has no opposite inertia invariants at any anchor.
This includes the roots shared by the two masks. -/
theorem switched_one (p : Prefix ψ B hk Z y hy hZ 1 h F) (hψ : ψ ≠ 1)
    (ht : T ⊆ B) (ha : a ∈ T) :
    rationalStalkRank
      (maskedDatum _ _ (ht.trans (Finset.subset_insert y B)) F (p.geometric hψ).1).directImage a =
      0 := by
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  obtain ⟨hle, he⟩ := mask_root_bound p hψ ht ha ι
  have hd := first_drop p hψ a
  split at hd
  next hmem =>
    have hn := mt he (impure_one p hψ hmem ι)
    omega
  omega

/-- The first origin equality holds at index one without restrictions on the masks. -/
theorem first_origin_one (p : Prefix ψ B hk Z y hy hZ 1 h F) (hψ : ψ ≠ 1)
    {P : LisseOnDenseOpen K 2}
    (hp : (maskedDatum _ _ (nextMask_subset y hZ 1 h) F (p.geometric hψ).1).IsFourierPartner ψ P) :
    let I := maskedInertia B y hy Z hZ 1 h
    I.rank + Module.finrank E (P.directImage.stalk (affineLine.origin K)).carrier =
      ∑ a ∈ insert y B, (I.rank - I.distCount (some a)) := by
  exact (finite_sum_iff_origin p hψ hp).mp ((finite_sum_one_iff p hψ).mpr
    fun _ ha ↦ switched_one p hψ (hZ _).2 ha)

/-- Only the twisted origin test remains in the first live local presentation. -/
theorem localPresentation_one_iff_twisted (p : Prefix ψ B hk Z y hy hZ 1 h F) (hψ : ψ ≠ 1)
    {P : LisseOnDenseOpen K 2}
    (hp : (maskedDatum _ _ (nextMask_subset y hZ 1 h) F (p.geometric hψ).1).IsFourierPartner ψ P) :
    let D := maskedDatum _ _ (nextMask_subset y hZ 1 h) F (p.geometric hψ).1
    Nonempty (LocalPresentation ψ (insert y B) D (maskedInertia B y hy Z hZ 1 h)) ↔
      Module.finrank E (P.kummerTwist.directImage.stalk (affineLine.origin K)).carrier =
        if Odd (Z ⟨2, h⟩).card then 0 else (Z ⟨1, by omega⟩).card :=
  (localPresentation_one_iff p hψ hp).trans
    (and_iff_right fun _ ha ↦ switched_one p hψ (hZ _).2 ha)

end First

open FiniteField
attribute [local instance] extensionFintype extensionDecidableEq

section Jump

variable {K : Type u} [Field K] [Fintype K] {ψ : AddChar K E}
  {f g : (i : ℕ) → galoisExtension K i → E} {r : ℕ}

local notation "L" n:max => galoisExtension K n
local notation "p" => ringChar K
local notation "q" => Fintype.card K

-- Subtract the zero frequency once for each summand. On degrees divisible
-- by the characteristic this expression ignores all rational punctures.
private def Jump (ψ : AddChar K E) (f : (i : ℕ) → galoisExtension K i → E) (r : ℕ) : Prop :=
  Vanishes fun n ↦ lineSum ψ f (d := 1) one_ne_zero 1 (p * n) -
    (q : E) * (∑ x, f (1 * (p * n)) x) + ((q : E) - 1) * r

private lemma Jump.congr (hf : Jump ψ f r) (S : Finset K)
    (he : ∀ n, n ≠ 0 → ∀ x : L n, Good S x → f n x = g n x) : Jump ψ g r := by
  refine Vanishes.congr hf fun n hn ↦ ?_
  have aux (h : (i : ℕ) → galoisExtension K i → E) :
      lineSum ψ h (d := 1) one_ne_zero 1 (p * n) -
      (q : E) * (∑ x, h (1 * (p * n)) x) =
      ∑ a : K, (FiniteField.fourierTransform ψ (h (1 * (p * n)))
        (algebraMap K _ a * liftPoint one_ne_zero 1 (p * n)) - ∑ x, h (1 * (p * n)) x) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rfl
  rw [aux f, aux g]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [FiniteField.fourierTransform, FiniteField.fourierTransform, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : Good S x
  · rw [he _ (mul_ne_zero one_ne_zero (mul_ne_zero (char_ne_zero K) hn)) x hx]
  unfold Good at hx
  push Not at hx
  obtain ⟨z, -, rfl⟩ := hx
  rw [phase one_ne_zero 1 a z n hn, AddChar.map_zero_eq_one, mul_one, mul_one, sub_self, sub_self]

private lemma jump_one (hψ : ψ ≠ 1) : Jump ψ (fun _ _ ↦ 1) 1 := by
  have hq : (q : E) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have h := Series.term (R := ⊤) (1 - q) hq trivial
  have c := Series.term (R := ⊤) ((q : E) - 1) (one_ne_zero : (1 : E) ≠ 0) trivial
  refine ⟨_, (h.dilate (1 * p)).add c, by simp, fun n hn ↦ ?_⟩
  have hm := mul_ne_zero (char_ne_zero K) hn
  dsimp only
  rw [lineSum, sum_fourierTransform_line hψ _ _ (lift_ne_zero one_ne_zero one_ne_zero _ hm)]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_pow,
    ← Nat.card_eq_fintype_card, nat_card_galoisExtension K _ (mul_ne_zero one_ne_zero hm),
    Nat.cast_pow, mul_assoc]
  ring

variable [Fact (ringChar K ≠ 2)]

private lemma mask_sum {k : Type u} [Field k] [Finite k] [Fact (ringChar k ≠ 2)]
    {f : (i : ℕ) → galoisExtension k i → E} (hf : Expansion f) (T : Finset k)
    (hz : ∀ n x, ¬ Good T x → f n x = 0) :
    Vanishes fun n ↦ (∑ x, mult T n x * f n x) - ∑ x, f n x := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨_, Series.zero, rfl, fun n _ ↦ by simp [mult]⟩
  | @insert a T ha ih =>
    have h := (hf.mult_mul T).shift_difference a
    have h' := ih fun n x hx ↦ hz n x fun h ↦ hx fun z h' ↦ h z (Finset.mem_insert_of_mem h')
    have h₀ : Vanishes (fun _ ↦ 0) := ⟨_, Series.zero, rfl, fun n _ ↦ rfl⟩
    refine (h.sub (h₀.sub h')).congr fun n _ ↦ ?_
    rw [zero_sub, sub_neg_eq_add, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hm : mult (insert a T) n x = shift a n x * mult T n x := Finset.prod_insert ha
    rw [hm]
    by_cases he : x = algebraMap k (galoisExtension k n) a
    · rw [hz n x fun h ↦ h a (Finset.mem_insert_self _ _) he]
      ring
    rw [show shift a n x ^ 2 = 1 from sign_square _ (sub_ne_zero.mpr he)]
    ring

private lemma Jump.mask (h : Jump ψ f r) (hψ : ψ ≠ 1) (hf : Expansion f) (T : Finset K)
    (hz : ∀ n x, ¬ Good T x → f n x = 0) :
    Jump ψ (fun n x ↦ mult T n x * f n x) r := by
  have h₁ := vanish_dilate (vanish_line hψ hf T hz one_ne_zero (one_ne_zero : (1 : L 1) ≠ 0))
    p (char_ne_zero K)
  have h₂ := vanish_dilate (vanish_dilate (mask_sum hf T hz) 1 one_ne_zero) p (char_ne_zero K)
  have hc : Series ⊤ (fun _ ↦ (q : E)) := by
    simpa using Series.term (R := ⊤) (q : E) (one_ne_zero : (1 : E) ≠ 0) trivial
  have h₀ : Vanishes (fun _ ↦ 0) := ⟨_, Series.zero, rfl, fun n _ ↦ rfl⟩
  exact (Vanishes.sub h (h₀.sub (h₁.sub (h₂.mul hc)))).congr fun _ _ ↦ by ring

private lemma jump_start (hψ : ψ ≠ 1) {S : Finset K} {y : K} (hy : y ∈ S) :
    Jump ψ (puncturedDatum S _
      (isLisse_shiftKummerOnPunctured K 2 S y hy)).directImage.affineLineTraceFunction 1 := by
  classical
  let f := fun n (x : L n) ↦ mult S n x * (mult S n x * 1)
  have hf : Expansion f := (Expansion.one.mult_mul S).mult_mul S
  have he (n : ℕ) (x : L n) (hx : Good S x) : f n x = 1 := by
    unfold f
    rw [mul_one, ← pow_two, mult_good hx]
  have hl := Jump.congr (g := f) (jump_one hψ) S fun n _ x hx ↦ (he n x hx).symm
  have hz (n : ℕ) (x : L n) (hx : ¬ Good {y} x) : f n x = 0 := by
    have hs : ¬ Good S x := fun h ↦ hx fun a ha ↦ h a ((Finset.singleton_subset_iff.mpr hy) ha)
    simp [f, mult_bad hs]
  refine (hl.mask hψ hf {y} hz).congr S fun n hn x hx ↦ ?_
  let u := (puncturedAffineLinePointsEquiv K S (L n)).symm ⟨x, hx⟩
  have e := (direct_trace (isLisse_shiftKummerOnPunctured K 2 S y hy) n u).trans
    (traceFunction_shiftKummerOnPunctured_extension K 2 S y hy hn u)
  rw [show puncturedAffineLinePointsEquiv K S _ u = _ from Equiv.apply_symm_apply _ _] at e
  rw [he n x hx, mul_one, mult, Finset.prod_singleton]
  exact e.symm

private lemma Jump.masked (hψ : ψ ≠ 1) {S T : Finset K} (ht : T ⊆ S)
    {F : WeilSheaf K 2 (puncturedAffineLine K S)} (hF : F.IsLisse)
    (hf : RegularExpansion S F)
    (hl : Jump ψ (puncturedDatum S F hF).directImage.affineLineTraceFunction r) :
    Jump ψ (maskedDatum S T ht F hF).directImage.affineLineTraceFunction r := by
  obtain ⟨f, ha, he, hz⟩ := zero_extend hf
  have h : Jump ψ f r := by
    refine hl.congr S fun n hn x hx ↦ ?_
    let y := (puncturedAffineLinePointsEquiv K S (L n)).symm ⟨x, hx⟩
    have eq := (direct_trace hF n y).trans (he n hn y)
    rwa [show puncturedAffineLinePointsEquiv K S _ y = _ from Equiv.apply_symm_apply _ _] at eq
  refine (h.mask hψ ha T (fun n x hx ↦ hz n x fun h ↦ hx fun a ha ↦ h a (ht ha))).congr S ?_
  intro n hn x hx
  let y := (puncturedAffineLinePointsEquiv K S (L n)).symm ⟨x, hx⟩
  have e := direct_trace (F := maskTwistOnPunctured S T ht F)
    (isLisse_maskTwistOnPunctured S T ht hF) n y
  have eq : (maskTwistOnPunctured S T ht F).traceFunction n y =
      mult T n (puncturedAffineLinePointsEquiv K S _ y).val * f n
        (puncturedAffineLinePointsEquiv K S _ y).val := by
    rw [maskTwistOnPunctured, KatzMC.traceFunction_kummerTwist, he n hn y]
    exact congrArg (· * _) (traceFunction_maskKummerOnPunctured_extension K 2 S T ht hn y)
  have res := e.trans eq
  rw [show puncturedAffineLinePointsEquiv K S _ y = _ from Equiv.apply_symm_apply _ _] at res
  exact res.symm

end Jump

section RankJump

variable {K : Type u} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
  {ψ : AddChar K E} {D P : LisseOnDenseOpen K 2}

local notation "L" n:max => galoisExtension K n
local notation "q" => Fintype.card K
local notation "p" => ringChar K

private lemma vanishes_iff {f g : ℕ → E} (hf : Series ⊤ f)
    (he : ∀ n, n ≠ 0 → f n = g n) : Vanishes g ↔ f 0 = 0 := by
  constructor
  · rintro ⟨s, hs, hz, h⟩
    exact (hf.eq_zero hs fun n hn ↦ (he n hn).trans (h n hn).symm).trans hz
  exact fun h ↦ ⟨_, hf, h, he⟩

omit [Fact (ringChar K ≠ 2)] in
private lemma point_zero : point (0 : L 1) = affineLine.origin K := by
  have hx : (point (0 : L 1)).val ∈ (gmOpen K : Set _)ᶜ :=
    fun h ↦ (point_gm _).mp h rfl
  rw [complement_gm] at hx
  exact Subtype.ext hx

private lemma sum_rank {m : ℕ}
    (hm : ∀ x : (affineLine K).finitePoints, x.val ∈ gmOpen K →
      Module.finrank E (P.directImage.stalk x).carrier = m) :
    (lineRankSum P (1 : L 1) : E) =
      ((q : E) - 1) * m + originRank P := by
  classical
  rw [lineRankSum, Nat.cast_sum]
  trans ∑ a : K, ((m : E) + if a = 0 then (originRank P : E) - m else 0)
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a = 0
    · subst a
      rw [map_zero, zero_mul, point_zero, ite_eq_left rfl, originRank]
      ring
    rw [hm _ ((point_gm _).mpr (mul_ne_zero
      ((map_ne_zero_iff _ (algebraMap K _).injective).mpr ha) one_ne_zero)),
      ite_eq_right ha, add_zero]
  rw [Finset.sum_add_distrib]
  simp
  ring

private lemma jump_iff (hp : D.IsFourierPartner ψ P) {r m : ℕ}
    (hm : ∀ x : (affineLine K).finitePoints, x.val ∈ gmOpen K →
      Module.finrank E (P.directImage.stalk x).carrier = m) :
    Jump ψ D.directImage.affineLineTraceFunction r ↔ m = r + originRank P := by
  obtain ⟨s, hs, hs0, es⟩ := series_line hp one_ne_zero (1 : L 1)
  obtain ⟨t, ht, ht0, et⟩ := series_point (P := P) one_ne_zero (0 : L 1)
  have hc := Series.term (R := ⊤) (((q : E) - 1) * r) (one_ne_zero : (1 : E) ≠ 0) trivial
  have hu := (((ht.dilate p).scale q).sub (hs.dilate p)).add hc
  unfold Jump
  rw [vanishes_iff hu]
  · rw [mul_zero, hs0, sum_rank hm, ht0, point_zero, pow_zero, mul_one]
    change (q : E) * originRank P - _ + _ = 0 ↔ _
    have hn : (q : E) ≠ 1 := Nat.cast_ne_one.mpr Fintype.one_lt_card.ne'
    rw [show (q : E) * originRank P - (((q : E) - 1) * m + originRank P) +
      ((q : E) - 1) * r = ((q : E) - 1) * ((r : E) + originRank P - m) by ring,
      mul_eq_zero, or_iff_right (sub_ne_zero.mpr hn), sub_eq_zero, eq_comm]
    exact_mod_cast Iff.rfl
  intro n hn
  have hpn := mul_ne_zero (char_ne_zero K) hn
  rw [es _ hpn, et _ hpn, KatzMC.affineLineTraceFunction_fourierPartner hp
    (mul_ne_zero one_ne_zero hpn), liftPoint, dite_eq_left hpn, map_zero]
  simp only [FiniteField.fourierTransform, mul_zero, map_zero, AddChar.map_zero_eq_one,
    mul_one, one_pow]
  ring

end RankJump

section Transfer

variable {K : Type u} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
  {ψ : AddChar K E} {P : LisseOnDenseOpen K 2}

private lemma twisted_rank {k : Type u} [Field k] [Finite k] [Fact (ringChar k ≠ 2)]
    {P : LisseOnDenseOpen k 2} (ho : (gmOpen k : Set _) ⊆ Set.range P.j.base)
    (x : (affineLine k).finitePoints) (hx : x.val ∈ gmOpen k) :
    Module.finrank E (P.kummerTwist.directImage.stalk x).carrier =
      Module.finrank E (P.directImage.stalk x).carrier := by
  have ht : (gmOpen k : Set _) ⊆ Set.range P.restrictToGm.j.base := by
    rw [KatzMC.range_restrictToGm, Set.inter_eq_self_of_subset_right ho]
  obtain ⟨z, hz⟩ := (P.restrictToGm.U ↘ Spec (.of k)).exists_mem_finitePoints
  have he := (nonempty_equiv_stalk_of_iso (restrict_image P).some x).some.toLinearEquiv.finrank_eq
  rw [rank_on_open P.kummerTwist _ (ht hx) ⟨z, hz⟩, he,
    rank_on_open P.restrictToGm _ (ht hx) ⟨z, hz⟩]
  exact KatzMC.finrank_stalk_kummerTwist (KatzMC.puncturedCoordinate P)
    P.restrictToGm.sheaf ⟨z, hz⟩

private lemma jump_next (hψ : ψ ≠ 1) {S : Finset K} {G F : WeilSheaf K 2 (puncturedAffineLine K S)}
    {hG : G.IsLisse} (hF : F.IsLisse)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum S G hG))
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base)
    (e : G.constantTwist (cyclotomicUnit K 2) ≅ F) {r : ℕ}
    (hm : ∀ x : (affineLine K).finitePoints, x.val ∈ gmOpen K →
      Module.finrank E (P.directImage.stalk x).carrier = r + originRank P.kummerTwist) :
    Jump ψ (puncturedDatum S F hF).directImage.affineLineTraceFunction r := by
  have h := (isFourierPartner_inverse (inv_ne_one.mpr hψ) hi).constantTwist (cyclotomicUnit K 2)
  rw [inv_inv] at h
  have he : (puncturedDatum S F hF).directImage ≅
      ((puncturedDatum S G hG).constantTwist (cyclotomicUnit K 2)).directImage :=
    (directImage (k₀ := K) (l := 2) (puncturedDatum S G hG).j).mapIso e.symm
  have hv := jump_iff h (r := r) (m := r + originRank P.kummerTwist) (by
    intro x hx
    rw [rank_twist, rank_twist, twisted_rank ho x hx, hm x hx])
  refine Jump.congr (hv.mpr ?_) S fun n _ _ _ ↦ traceFunction_eq_of_iso he.symm n _
  unfold originRank
  rw [rank_twist, rank_twist]

variable [DecidableEq K] {B T : Finset K} {y : K} {hy : y ∉ B} {k : ℕ} {hk : 2 ≤ k}
  {Z : Fin k → Finset K} {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B}
  {j : ℕ} {hj : j + 2 ≤ k} {F : WeilSheaf K 2 (puncturedAffineLine K (insert y B))}

private lemma jump_prefix (p : Prefix ψ B hk Z y hy hZ j hj F) (hψ : ψ ≠ 1) :
    Jump ψ (puncturedDatum _ F (p.geometric hψ).1).directImage.affineLineTraceFunction
      (necklaceRank B y hy Z hZ j hj) := by
  induction p with
  | start => exact jump_start hψ _
  | @next j hj F G hF p s ho hr ih =>
    obtain ⟨z, hz⟩ := p.rank
    obtain ⟨w, hw⟩ := hr
    let W := puncturedDatum _ s.output s.lisse
    have hg := (rank_on_open W (W.j.mapFinitePoints z) ⟨_, rfl⟩ z).symm.trans
      (rank_on_open W _ ⟨_, rfl⟩ w)
    rw [normalized_rank s.normalized.some w] at hw
    have hf := (p.expansion.masked (nextMask_subset y hZ j (by omega))).1
    have he := NecklaceSealing.rank_open hf hψ s.forward s.inverse ho z
    rw [finrank_stalk_maskTwistOnPunctured, hz, show Module.finrank E (s.output.stalk z).carrier =
      necklaceRank B y hy Z hZ (j + 1) hj from hg.trans hw] at he
    obtain ⟨t, ht⟩ := (s.dualLine.U ↘ Spec (.of K)).exists_mem_finitePoints
    have hm := fun x hx ↦ rank_on_open s.dualLine x (ho hx) ⟨t, ht⟩
    have eq := (jump_iff s.forward hm).mp
      (Jump.masked hψ (nextMask_subset y hZ j (by omega)) hF p.expansion ih)
    exact jump_next hψ _ s.inverse ho s.normalized.some fun x hx ↦
      (hm x hx).trans (eq.trans he.symm)

/-- The generic rank of the common Fourier representation is the input rank
plus the dimension of its invariants at zero. This holds for any mask. -/
theorem forward_rank (p : Prefix ψ B hk Z y hy hZ j hj F) (hψ : ψ ≠ 1)
    (ht : T ⊆ insert y B)
    (hp : (maskedDatum _ T ht F (p.geometric hψ).1).IsFourierPartner ψ P)
    (z : P.U.finitePoints) :
    Module.finrank E (P.sheaf.stalk z).carrier =
      necklaceRank B y hy Z hZ j hj +
        Module.finrank E (P.directImage.stalk (affineLine.origin K)).carrier := by
  exact (jump_iff hp (fun x hx ↦ full_rank_forward p hψ ht hp x hx z)).mp
    (Jump.masked hψ ht _ p.expansion (jump_prefix p hψ))

end Transfer

section Origin

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {ψ : AddChar K E} {P : LisseOnDenseOpen K 2}

omit [Fact (ringChar K ≠ 2)] [DecidableEq K] [Fintype K] in
private lemma zero_mask [Finite K] {S : Finset K} (h : ({0} : Finset K) ⊆ S) :
    maskToGm K S {0} h ≫ (gmOpen K).ι = puncturedAffineLineIncl K S := by
  refine AffineSpace.hom_ext ?_ fun i ↦ ?_
  · rw [Category.assoc, comp_over, comp_over, comp_over]
  cases i
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  change (maskToGm K S {0} h).appTop (gmCoord K) = _
  rw [maskToGm_coord, puncturePolynomial, Finset.prod_singleton, map_zero, map_zero, sub_zero]

omit [DecidableEq K] in
private lemma at_zero (hψ : ψ ≠ 1) (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base)
    (z : P.U.finitePoints) :
    originRank P + originRank P.kummerTwist ≤ Module.finrank E (P.sheaf.stalk z).carrier := by
  classical
  let S := insert 1 ({0} : Finset K)
  have ht : ({0} : Finset K) ⊆ S := Finset.subset_insert _ _
  have hi : Set.range (puncturedAffineLineIncl K S).base ⊆ (gmOpen K : Set _) := by
    rw [← zero_mask ht]
    rintro _ ⟨x, rfl⟩
    exact ((maskToGm K S {0} ht).base x).property
  obtain ⟨G, hG, ⟨e⟩⟩ := restrict_open P S (hi.trans ho)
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
  let t : A.U.finitePoints := ⟨w, hw⟩
  let x := A.j.mapFinitePoints t
  have hg : Module.finrank E (G.stalk t).carrier = Module.finrank E (P.sheaf.stalk z).carrier :=
    (rank_on_open A x ⟨w, rfl⟩ t).symm.trans
      ((nonempty_equiv_stalk_of_iso e x).some.toLinearEquiv.finrank_eq.trans
        (rank_on_open P x (ho (hi ⟨w, rfl⟩)) z))
  have h := (mask_compare hψ (by simp : (1 : K) ∉ ({0} : Finset K)) (Finset.Subset.refl _)
    (Finset.mem_singleton_self _) hG t).1
  have ho' : linePoint (0 : K) = affineLine.origin K := by
    have hx : (linePoint (0 : K)).val ∈ (gmOpen K : Set _)ᶜ :=
      fun hh ↦ (linePoint_mem_gm_iff _).mp hh rfl
    rw [complement_gm] at hx
    exact Subtype.ext hx
  rw [ho', hg] at h
  exact le_trans (le_of_eq (congrArg₂ (· + ·)
    (nonempty_equiv_stalk_of_iso e.symm _).some.toLinearEquiv.finrank_eq
    (nonempty_equiv_stalk_of_iso he.some.symm _).some.toLinearEquiv.finrank_eq)) h

variable {B T : Finset K} {y : K} {hy : y ∉ B} {k : ℕ} {hk : 2 ≤ k}
  {Z : Fin k → Finset K} {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B}
  {j : ℕ} {hj : j + 2 ≤ k} {F : WeilSheaf K 2 (puncturedAffineLine K (insert y B))}

/-- The opposite invariants at the Fourier origin inject into the quotient
by ordinary invariants, whose dimension is the rank of the input. -/
theorem twisted_origin_le (p : Prefix ψ B hk Z y hy hZ j hj F) (hψ : ψ ≠ 1)
    (ht : T ⊆ insert y B)
    (hp : (maskedDatum _ T ht F (p.geometric hψ).1).IsFourierPartner ψ P) :
    Module.finrank E (P.kummerTwist.directImage.stalk (affineLine.origin K)).carrier ≤
      necklaceRank B y hy Z hZ j hj := by
  obtain ⟨Q, ho, hq, ⟨e⟩⟩ := exists_forward p hψ ht hp
  obtain ⟨z, hz⟩ := (Q.U ↘ Spec (.of K)).exists_mem_finitePoints
  obtain ⟨u⟩ := twist_iso e.symm ho
  have h := at_zero hψ ho ⟨z, hz⟩
  rw [forward_rank p hψ ht hq, originRank, originRank, add_comm] at h
  exact (nonempty_equiv_stalk_of_iso u _).some.toLinearEquiv.finrank_eq.trans_le
    (Nat.le_of_add_le_add_right h)

/-- The inverse output is the other quotient in dimension. No rank is
assumed for this output, and no local count for the current mask is used. -/
theorem inverse_rank (p : Prefix ψ B hk Z y hy hZ j hj F) (hψ : ψ ≠ 1)
    (ht : T ⊆ insert y B)
    (hp : (maskedDatum _ T ht F (p.geometric hψ).1).IsFourierPartner ψ P)
    {W : LisseOnDenseOpen K 2} (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ W)
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base)
    (z : P.U.finitePoints) (w : W.U.finitePoints) :
    Module.finrank E (W.sheaf.stalk w).carrier +
      Module.finrank E (P.kummerTwist.directImage.stalk (affineLine.origin K)).carrier =
        Module.finrank E (P.sheaf.stalk z).carrier := by
  obtain ⟨t, ht'⟩ := p.rank
  let D := maskedDatum _ T ht F (p.geometric hψ).1
  have h := p.stalk_balance hψ ht hp hi ho (D.j.mapFinitePoints t)
  have e : Module.finrank E (D.sheaf.stalk t).carrier = necklaceRank B y hy Z hZ j hj :=
    (finrank_stalk_maskTwistOnPunctured _ _ _ _ t).trans ht'
  rw [correctionRank_eq_finrank_origin ho, rank_on_open D _ ⟨_, rfl⟩ t, e] at h
  rw [forward_rank p hψ ht hp z, ← p.full_rank hψ ht hp hi ho t w]
  exact h

end Origin

section Fresh

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {B : Finset K} {y a : K} {hy : y ∉ B} {k : ℕ} {hk : 2 ≤ k} {Z : Fin k → Finset K}
  {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B} {ψ : AddChar K E}
  {j : ℕ} {F : WeilSheaf K 2 (puncturedAffineLine K (insert y B))}

private lemma opp_zero {α : Type*} (I : LocalInertia α) (a : Option α)
    (he : I.distCount a = I.rank) : I.oppCount a = 0 := by
  have := I.distCount_le_sum a
  have := I.oppCount_le_sum a
  have := I.sum_eq_rank a
  omega

/-- An anchor missed by all earlier masks has full invariant dimension,
both for the actual sheaf and for the recursive block data. -/
theorem full_before_first_switch {hj : j + 2 ≤ k}
    (p : Prefix ψ B hk Z y hy hZ j hj F) (hψ : ψ ≠ 1)
    (ha : a ∈ B) (hf : ∀ i : ℕ, ∀ hi : i < j, a ∉ Z ⟨i + 1, by omega⟩) :
    rationalStalkRank (puncturedDatum _ F (p.geometric hψ).1).directImage a =
      necklaceRank B y hy Z hZ j hj ∧
    (necklaceInertia B y hy Z hZ j hj).distCount (some a) = necklaceRank B y hy Z hZ j hj := by
  have hay : a ≠ y := fun e ↦ hy (e ▸ ha)
  induction p with
  | start =>
    have h := shift_positive B hay
    let D := puncturedDatum _ _ (isLisse_shiftKummerOnPunctured K 2 (insert y B) y
      (Finset.mem_insert_self _ _))
    obtain ⟨w, hw⟩ := (D.U ↘ Spec (.of K)).exists_mem_finitePoints
    have le := finrank_stalk_directImage_le D ⟨w, hw⟩ (linePoint a)
    have he : Module.finrank E (D.sheaf.stalk ⟨w, hw⟩).carrier = 1 :=
      finrank_stalk_shiftKummerOnPunctured K 2 _ _ _ _
    rw [point_rank, necklaceRank_zero]
    refine ⟨le_antisymm (le.trans_eq he) h, ?_⟩
    change (kummerInertia y).distCount (some a) = 1
    simp [LocalInertia.distCount, kummerInertia, hay]
  | @next j hj F G hF p s ho hr ih =>
    obtain ⟨hu, hv⟩ := ih fun i hi ↦ hf i (by omega)
    have hn := hf j (by omega)
    have e := step_finite (hj := hj) p hψ s ho hr ((p.next s ho hr).geometric hψ).1 a
    rw [outside_mask (nextMask_subset y hZ j (by omega)) (hZ _).1 hF hn, hu] at e
    refine ⟨by omega, ?_⟩
    rw [inertia_succ j hj hy hZ, mcStep_distCount, ← necklaceRank_succ hj]
    have he : (maskedInertia B y hy Z hZ j (by omega)).distCount (some a) =
        (maskedInertia B y hy Z hZ j (by omega)).rank := by
      rw [maskedInertia, twistStep_distCount, ite_eq_right (mt mem_switch.mp hn)]
      exact hv
    have le := (admissible j (by omega) hy hZ).2.1
    rw [← necklaceRank_succ hj] at le
    omega

/-- At a first occurrence the switched stalk vanishes. The preceding
masked input has no large distinguished block there. -/
theorem switched_fresh {h : j + 3 ≤ k} (p : Prefix ψ B hk Z y hy hZ (j + 1) h F)
    (hψ : ψ ≠ 1) (ha : a ∈ Z ⟨j + 2, h⟩)
    (hf : ∀ i : ℕ, ∀ hi : i ≤ j, a ∉ Z ⟨i + 1, by omega⟩) :
    let D := maskedDatum _ _ (nextMask_subset y hZ (j + 1) h) F (p.geometric hψ).1
    rationalStalkRank D.directImage a = 0 ∧
      (maskedInertia B y hy Z hZ j (by omega)).distLargeCount (some a) = 0 := by
  obtain ⟨hu, hv⟩ := full_before_first_switch p hψ ((hZ _).2 ha)
    (fun i hi ↦ hf i (by omega))
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  have le := (mask_root_bound p hψ (hZ _).2 ha ι).1
  rw [hu] at le
  have e := opp_zero (necklaceInertia B y hy Z hZ (j + 1) h) (some a) hv
  rw [inertia_succ j h hy hZ, mcStep_oppCount] at e
  exact ⟨Nat.le_zero.mp (Nat.le_of_add_le_add_left le), e⟩

end Fresh

section Repeats

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {B : Finset K} {y : K} {hy : y ∉ B} {k : ℕ} {hk : 2 ≤ k} {Z : Fin k → Finset K}
  {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B} {ψ : AddChar K E}

/-- For pointwise finite propagation it suffices to treat repeated
anchors after the first convolution. -/
def RepeatedRanks (hψ : ψ ≠ 1) (B : Finset K) (hk : 2 ≤ k) (Z : Fin k → Finset K)
    (y : K) (hy : y ∉ B) (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B) : Prop :=
  ∀ (j : ℕ) (_ : 1 ≤ j) (hj : j + 4 ≤ k) (F : WeilSheaf K 2 (puncturedAffineLine K (insert y B)))
    (p : Prefix ψ B hk Z y hy hZ (j + 1) (by omega) F),
    let D := maskedDatum _ _ (nextMask_subset y hZ (j + 1) (by omega)) F (p.geometric hψ).1
    ∀ a ∈ Z ⟨j + 2, by omega⟩, (∃ i : ℕ, ∃ hi : i ≤ j, a ∈ Z ⟨i + 1, by omega⟩) →
      rationalStalkRank D.directImage a =
        (maskedInertia B y hy Z hZ j (by omega)).distLargeCount (some a)

variable {hψ : ψ ≠ 1}

/-- The first mask overlap and every first occurrence can be dropped
from the pointwise problem. -/
theorem switchedRanks_iff_repeated :
    SwitchedRanks hψ B hk Z y hy hZ ↔ RepeatedRanks hψ B hk Z y hy hZ := by
  refine ⟨fun h j _ hj F p a ha _ ↦ h j hj F p a ha, ?_⟩
  intro h j hj F p D a ha
  by_cases h0 : j = 0
  · subst j
    have e := opp_one (by omega) hy hZ (some a)
    rw [inertia_succ 0 _ hy hZ, mcStep_oppCount] at e
    exact (switched_one p hψ (hZ _).2 ha).trans e.symm
  by_cases hr : ∃ i : ℕ, ∃ hi : i ≤ j, a ∈ Z ⟨i + 1, by omega⟩
  · exact h j (by omega) hj F p a ha hr
  push Not at hr
  obtain ⟨hu, hv⟩ := switched_fresh p hψ ha hr
  exact hu.trans hv.symm

/-- All finite ranks are correct when later interior masks only introduce
new anchors. The first two interior masks may overlap arbitrarily. -/
theorem switchedRanks_of_disjoint
    (hd : ∀ (j : ℕ) (_ : 1 ≤ j) (hj : j + 4 ≤ k) (i : ℕ) (hi : i ≤ j),
      Disjoint (Z ⟨j + 2, by omega⟩) (Z ⟨i + 1, by omega⟩)) :
    SwitchedRanks hψ B hk Z y hy hZ := by
  apply switchedRanks_iff_repeated.mpr
  rintro j hj hl F p D a ha ⟨i, hi, hb⟩
  exact False.elim (Finset.disjoint_left.mp (hd j hj hl i hi) ha hb)

variable {j : ℕ} {hj : j + 2 ≤ k} {F : WeilSheaf K 2 (puncturedAffineLine K (insert y B))}

/-- In this family the first origin equality holds at every live index. -/
theorem first_origin_of_disjoint (p : Prefix ψ B hk Z y hy hZ j hj F) (hψ : ψ ≠ 1)
    (hl : j + 3 ≤ k)
    (hd : ∀ (j : ℕ) (_ : 1 ≤ j) (hj : j + 4 ≤ k) (i : ℕ) (hi : i ≤ j),
      Disjoint (Z ⟨j + 2, by omega⟩) (Z ⟨i + 1, by omega⟩))
    {P : LisseOnDenseOpen K 2}
    (hp : (maskedDatum _ _ (nextMask_subset y hZ j hj) F (p.geometric hψ).1).IsFourierPartner ψ P) :
    let I := maskedInertia B y hy Z hZ j hj
    I.rank + Module.finrank E (P.directImage.stalk (affineLine.origin K)).carrier =
      ∑ a ∈ insert y B, (I.rank - I.distCount (some a)) :=
  (finite_sum_iff_origin p hψ hp).mp (Finset.sum_congr rfl fun a _ ↦
    finite_of_switched (switchedRanks_of_disjoint (hψ := hψ) hd) p hl a)

end Repeats

section Aggregate

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {B : Finset K} {y : K} {hy : y ∉ B} {k : ℕ} {hk : 2 ≤ k} {Z : Fin k → Finset K}
  {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B} {ψ : AddChar K E}

/-- The anchors in the current mask that have occurred in an earlier
interior mask. The cut mask at index zero does not enter this set. -/
def repeatedRoots {α : Type*} [DecidableEq α] (Z : Fin k → Finset α) (j : ℕ)
    (hj : j + 3 ≤ k) : Finset α :=
  (Z ⟨j + 2, hj⟩).filter fun a ↦ ∃ i : Fin (j + 1), a ∈ Z ⟨i.val + 1, by omega⟩

variable {j : ℕ} {F G : WeilSheaf K 2 (puncturedAffineLine K (insert y B))}

/-- Signed loss of invariants upon twisting, summed over repeated roots.
The sum can agree even if the individual errors cancel. -/
def RepeatBalance {h : j + 3 ≤ k} (p : Prefix ψ B hk Z y hy hZ (j + 1) h F) (hψ : ψ ≠ 1) :
    Prop :=
  let D := puncturedDatum _ F (p.geometric hψ).1
  let H := maskedDatum _ _ (nextMask_subset y hZ (j + 1) h) F (p.geometric hψ).1
  let I := necklaceInertia B y hy Z hZ (j + 1) h
  (∑ a ∈ repeatedRoots Z j h, ((rationalStalkRank D.directImage a : ℤ) -
    rationalStalkRank H.directImage a)) =
  ∑ a ∈ repeatedRoots Z j h, ((I.distCount (some a) : ℤ) - I.oppCount (some a))

private def Fits {hj : j + 2 ≤ k} (p : Prefix ψ B hk Z y hy hZ j hj F) (hψ : ψ ≠ 1) : Prop :=
  let D := maskedDatum _ _ (nextMask_subset y hZ j hj) F (p.geometric hψ).1
  let I := maskedInertia B y hy Z hZ j hj
  ∑ a ∈ insert y B, rationalStalkRank D.directImage a =
    ∑ a ∈ insert y B, I.distCount (some a)

private lemma balance_iff {h : j + 3 ≤ k} (p : Prefix ψ B hk Z y hy hZ (j + 1) h F)
    (hψ : ψ ≠ 1)
    (he : ∑ a ∈ insert y B, rationalStalkRank
      (puncturedDatum _ F (p.geometric hψ).1).directImage a =
      ∑ a ∈ insert y B, (necklaceInertia B y hy Z hZ (j + 1) h).distCount (some a)) :
    RepeatBalance p hψ ↔ Fits p hψ := by
  let D := puncturedDatum _ F (p.geometric hψ).1
  let H := maskedDatum _ _ (nextMask_subset y hZ (j + 1) h) F (p.geometric hψ).1
  let I := necklaceInertia B y hy Z hZ (j + 1) h
  let J := maskedInertia B y hy Z hZ (j + 1) h
  let R := repeatedRoots Z j h
  let f := fun a ↦ ((rationalStalkRank D.directImage a : ℤ) -
    rationalStalkRank H.directImage a) - ((I.distCount (some a) : ℤ) - J.distCount (some a))
  have sub : R ⊆ insert y B :=
    (Finset.filter_subset _ _).trans (nextMask_subset y hZ (j + 1) h)
  have e : ∑ a ∈ R, f a = ∑ a ∈ insert y B, f a := by
    refine Finset.sum_subset sub fun a _ ha ↦ ?_
    dsimp only [f, H, D, J, maskedInertia]
    rw [twistStep_distCount]
    by_cases hm : a ∈ Z ⟨j + 2, h⟩
    · have hf (i : ℕ) (hi : i ≤ j) : a ∉ Z ⟨i + 1, by omega⟩ := fun hh ↦
        ha (Finset.mem_filter.mpr ⟨hm, ⟨⟨i, by omega⟩, hh⟩⟩)
      obtain ⟨hu, hv⟩ := full_before_first_switch p hψ ((hZ _).2 hm)
        (fun i hi ↦ hf i (by omega))
      obtain ⟨hz, -⟩ := switched_fresh p hψ hm hf
      rw [ite_eq_left (mem_switch.mpr hm), hu, hz, opp_zero _ _ hv]
      unfold I
      rw [hv, sub_self]
    unfold I
    rw [ite_eq_right (mt mem_switch.mp hm),
      outside_mask (nextMask_subset y hZ (j + 1) h) (hZ _).1 (p.geometric hψ).1 hm,
      sub_self, sub_self, sub_self]
  have t : RepeatBalance p hψ ↔ ∑ a ∈ R, f a = 0 := by
    unfold RepeatBalance
    dsimp only [f]
    conv_rhs => rw [Finset.sum_sub_distrib, sub_eq_zero]
    refine iff_of_eq (congrArg (_ = ·) ?_)
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hm := (Finset.mem_filter.mp ha).1
    rw [show J.distCount (some a) = I.oppCount (some a) from by
      unfold J I
      rw [maskedInertia, twistStep_distCount, ite_eq_left (mem_switch.mpr hm)]]
  rw [t, e]
  dsimp only [f, D, H, I, J, Fits]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_sum, he]
  omega

private lemma fits_step {h : j + 3 ≤ k} {hF : F.IsLisse}
    (p : Prefix ψ B hk Z y hy hZ j (by omega) F) (hψ : ψ ≠ 1)
    (s : NecklaceKatzStep ψ (insert y B) _ (nextMask_subset y hZ j (by omega))
      F G hF (necklaceRank B y hy Z hZ j (by omega)))
    (ho : (gmOpen K : Set _) ⊆ Set.range s.dualLine.j.base)
    (hr : ∃ z, Module.finrank E (G.stalk z).carrier = necklaceRank B y hy Z hZ (j + 1) h)
    (hf : Fits p hψ) :
    RepeatBalance (p.next s ho hr) hψ ↔ Fits (p.next s ho hr) hψ := by
  apply balance_iff
  have he := Finset.sum_congr (rfl : insert y B = insert y B) fun a _ ↦
    step_finite (hj := h) p hψ s ho hr ((p.next s ho hr).geometric hψ).1 a
  dsimp only [Fits] at hf
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hf] at he
  refine Nat.add_right_cancel (m := ∑ _a ∈ insert y B, necklaceRank B y hy Z hZ j (by omega)) ?_
  rw [he, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [inertia_succ j h hy hZ, mcStep_distCount, ← necklaceRank_succ h]
  have le := (admissible j (by omega) hy hZ).2.1
  rw [← necklaceRank_succ h] at le
  change _ + _ = _ + (maskedInertia B y hy Z hZ j (by omega)).rank
  omega

private lemma fits_zero (p : Prefix ψ B hk Z y hy hZ 0 hk F) (hψ : ψ ≠ 1) : Fits p hψ := by
  obtain ⟨_, ho, hp, -⟩ := exists_opens p hψ
  exact Finset.sum_congr rfl fun a _ ↦ (counts_zero p hψ hp ho).1 a

variable {hψ : ψ ≠ 1}

private lemma fits_of_origin {hj : j + 2 ≤ k} (hc : OriginCalculation hψ B hk Z y hy hZ)
    (p : Prefix ψ B hk Z y hy hZ j hj F) (hl : j + 3 ≤ k) : Fits p hψ := by
  by_cases h : j = 0
  · subst j
    exact fits_zero p hψ
  obtain ⟨P, _, hp, -⟩ := exists_opens p hψ
  exact (finite_sum_iff_origin p hψ hp).mpr (hc j (by omega) hl F p P hp).1

/-- The finite sum at the preceding step determines the even case of
the next infinity test. This uses no rank assertion about the next output. -/
private lemma infinity_update {hj : j + 2 ≤ k}
    (p : Prefix ψ B hk Z y hy hZ j hj F) (hψ : ψ ≠ 1)
    (h : j + 3 ≤ k) (hf : Fits p hψ) {P : LisseOnDenseOpen K 2}
    (hp : (maskedDatum _ _ (nextMask_subset y hZ j hj) F (p.geometric hψ).1).IsFourierPartner ψ P) :
    (maskedInertia B y hy Z hZ (j + 1) h).distCount none =
      if Odd (Z ⟨j + 2, h⟩).card then (maskedInertia B y hy Z hZ j hj).distLargeCount none
      else Module.finrank E (P.directImage.stalk (affineLine.origin K)).carrier := by
  have hn (T : Finset K) : none ∈ switchSet T ↔ Odd T.card := by
    unfold switchSet
    split <;> simp_all
  rw [maskedInertia, twistStep_distCount, inertia_succ j h hy hZ, mcStep_oppCount,
    mcStep_distCount]
  simp only [hn]
  have eq := (finite_sum_iff_origin p hψ hp).mp hf
  have ha := admissible j hj hy hZ
  have he := ha.1
  have hle := ha.2.1
  unfold rankFun at hle ⊢
  split
  · rfl
  omega

end Aggregate

section SwitchCalculation

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {B : Finset K} {y : K} {hy : y ∉ B} {k : ℕ} {hk : 2 ≤ k} {Z : Fin k → Finset K}
  {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B} {ψ : AddChar K E}

/-- Remaining tests for one cut. For the finite test only the total loss
at repeated roots matters, starting with the third interior mask. For the
infinity test an even mask should recover the previous untwisted stalk.
An odd mask should select the large distinguished blocks instead. One
forward presentation containing the multiplicative group suffices. -/
def SwitchCalculation (hψ : ψ ≠ 1) (B : Finset K) (hk : 2 ≤ k) (Z : Fin k → Finset K)
    (y : K) (hy : y ∉ B) (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B) : Prop :=
  ∀ (j : ℕ) (h : j + 4 ≤ k) (F G : WeilSheaf K 2 (puncturedAffineLine K (insert y B)))
    (hF : F.IsLisse) (p : Prefix ψ B hk Z y hy hZ j (by omega) F)
    (s : NecklaceKatzStep ψ (insert y B) _ (nextMask_subset y hZ j (by omega))
      F G hF (necklaceRank B y hy Z hZ j (by omega)))
    (ho : (gmOpen K : Set _) ⊆ Set.range s.dualLine.j.base)
    (hr : ∃ z, Module.finrank E (G.stalk z).carrier = necklaceRank B y hy Z hZ (j + 1) (by omega)),
    let t := p.next (hj := by omega) s ho hr
    let D := maskedDatum _ _ (nextMask_subset y hZ (j + 1) (by omega)) G (t.geometric hψ).1
    (1 ≤ j → RepeatBalance t hψ) ∧
    ∃ P : LisseOnDenseOpen K 2, (gmOpen K : Set _) ⊆ Set.range P.j.base ∧
      D.IsFourierPartner ψ P ∧
      Module.finrank E (P.kummerTwist.directImage.stalk (affineLine.origin K)).carrier =
        if Odd (Z ⟨j + 2, by omega⟩).card then
          (maskedInertia B y hy Z hZ j (by omega)).distLargeCount none
        else Module.finrank E (s.dualLine.directImage.stalk (affineLine.origin K)).carrier

variable {hψ : ψ ≠ 1}

private lemma fits_switch (hc : SwitchCalculation hψ B hk Z y hy hZ)
    {j : ℕ} {hj : j + 2 ≤ k} {F : WeilSheaf K 2 (puncturedAffineLine K (insert y B))}
    (p : Prefix ψ B hk Z y hy hZ j hj F) (hl : j + 3 ≤ k) : Fits p hψ := by
  induction p with
  | start => exact fits_zero .start hψ
  | @next j hj F G hF p s ho hr ih =>
    by_cases e : j = 0
    · subst j
      exact (finite_sum_one_iff (p.next s ho hr) hψ).mpr
        fun _ ha ↦ switched_one (p.next s ho hr) hψ (hZ _).2 ha
    exact (fits_step p hψ s ho hr (ih hj)).mp ((hc j hl F G hF p s ho hr).1 (by omega))

/-- Exact reduction of the two origin equalities. The rank witness in
the switch test belongs to the preceding step of the prefix. -/
theorem originCalculation_iff_switch :
    OriginCalculation hψ B hk Z y hy hZ ↔ SwitchCalculation hψ B hk Z y hy hZ := by
  constructor
  · intro hc j h F G hF p s ho hr t D
    have hf := fits_of_origin hc p (by omega)
    obtain ⟨P, hu, hp, -⟩ := exists_opens t hψ
    refine ⟨fun _ ↦ (fits_step p hψ s ho hr hf).mpr (fits_of_origin hc t h), P, hu, hp, ?_⟩
    exact (hc (j + 1) (by omega) h G t P hp).2.trans
      (infinity_update p hψ (by omega) hf s.forward)
  intro hc j hj hl G t P hp
  refine ⟨(finite_sum_iff_origin t hψ hp).mp (fits_switch hc t hl), ?_⟩
  cases t with
  | start => omega
  | @next i hi F G hF p s ho hr =>
    obtain ⟨-, Q, hu, hq, he⟩ := hc i hl F G hF p s ho hr
    obtain ⟨e⟩ := twist_iso (partner_iso hp hq).some hu
    exact (nonempty_equiv_stalk_of_iso e _).some.toLinearEquiv.finrank_eq.trans
      (he.trans (infinity_update p hψ (by omega) (fits_switch hc p (by omega))
        s.forward).symm)

end SwitchCalculation

section Uniqueness

private lemma partner_congr {K : Type u} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
    {ψ : AddChar K E} {D W P Q : LisseOnDenseOpen K 2}
    (hp : D.IsFourierPartner ψ P) (hq : W.IsFourierPartner ψ Q)
    (e : D.directImage ≅ W.directImage) : Nonempty (P.directImage ≅ Q.directImage) :=
  ⟨(toShiftedComplex (X := affineLine K) (l := 2) (k₀ := K)).preimageIso
    (hp.some.symm ≪≫ (AlgebraicGeometry.fourierTransform ψ).mapIso
      (toShiftedComplex.mapIso e) ≪≫ hq.some)⟩

variable {K : Type u} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
  {ψ : AddChar K E} {S T : Finset K} {ht : T ⊆ S}
  {F G A H : WeilSheaf K 2 (puncturedAffineLine K S)}
  {hF : F.IsLisse} {hG : G.IsLisse} {hA : A.IsLisse} {hH : H.IsLisse}
  {P Q : LisseOnDenseOpen K 2}

private lemma masked_congr
    (hp : (maskedDatum S T ht F hF).IsFourierPartner ψ P)
    (hq : (maskedDatum S T ht G hG).IsFourierPartner ψ Q) (e : F ≅ G) :
    Nonempty (P.directImage ≅ Q.directImage) := by
  have h := isLisse_maskKummerOnPunctured K 2 S T ht
  have u : maskTwistOnPunctured S T ht F ≅ maskTwistOnPunctured S T ht G :=
    tensorObjIsoOfIso (Iso.refl _) e h h
  have v := (directImage (k₀ := K) (l := 2) (puncturedAffineLineIncl K S)).mapIso u
  exact partner_congr hp hq v

private lemma image_reflect {k : Type u} [Field k] [Finite k] [Fact (ringChar k ≠ 2)]
    {U : Scheme.{u}} [U.Over (Spec (.of k))]
    (i : U ⟶ affineLine k) [i.IsOver (Spec (.of k))] [IsOpenImmersion i] [QuasiCompact i]
    (F G : WeilSheaf k 2 U) (e : (directImage i).obj F ≅ (directImage i).obj G) :
    Nonempty (F ≅ G) := by
  obtain ⟨a⟩ := nonempty_upperStar_directImage_iso i F
  obtain ⟨b⟩ := nonempty_upperStar_directImage_iso i G
  exact ⟨a.symm ≪≫ (upperStar i).mapIso e ≪≫ b⟩

private lemma outputs_congr
    (hp : (maskedDatum S T ht F hF).IsFourierPartner ψ P)
    (hq : (maskedDatum S T ht G hG).IsFourierPartner ψ Q)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum S A hA))
    (hj : Q.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum S H hH))
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base) (e : F ≅ G) : Nonempty (A ≅ H) := by
  obtain ⟨u⟩ := masked_congr hp hq e
  obtain ⟨v⟩ := twist_iso u.symm ho
  obtain ⟨w⟩ := partner_congr hi hj v.symm
  exact image_reflect (puncturedAffineLineIncl K S) A H w

private lemma step_congr {r : ℕ}
    (s : NecklaceKatzStep ψ S T ht F A hF r) (t : NecklaceKatzStep ψ S T ht G H hG r)
    (ho : (gmOpen K : Set _) ⊆ Set.range s.dualLine.j.base) (e : F ≅ G) :
    Nonempty (A ≅ H) := by
  obtain ⟨u⟩ := outputs_congr s.forward t.forward s.inverse t.inverse ho e
  let b := cyclotomicUnit K 2
  exact ⟨s.normalized.some.symm ≪≫ constantTwistIsoConstantTwistEquivalenceObj s.output b ≪≫
    (constantTwistEquivalence b).functor.mapIso u ≪≫
    (constantTwistIsoConstantTwistEquivalenceObj t.output b).symm ≪≫ t.normalized.some⟩

end Uniqueness

section Chain

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {B : Finset K} {y : K} {hy : y ∉ B} {k : ℕ} {hk : 2 ≤ k} {Z : Fin k → Finset K}
  {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B} {ψ : AddChar K E}
  {j : ℕ} {hj : j + 2 ≤ k} {F G : WeilSheaf K 2 (puncturedAffineLine K (insert y B))}

/-- A prefix agrees with the corresponding stage of any Katz chain.
The chain need not present its Fourier transforms on the same opens. -/
theorem prefix_iso_stage (p : Prefix ψ B hk Z y hy hZ j hj F)
    (C : NecklaceKatzChain ψ B hk Z y hy hZ) : Nonempty (F ≅ C.stage j hj) := by
  induction p with
  | start => exact C.initial
  | @next j hj F G hF p s ho hr ih => exact step_congr s (C.step j hj) ho ih.some

private lemma first_unique {h : 3 ≤ k} (p : Prefix ψ B hk Z y hy hZ 1 h F)
    (t : Prefix ψ B hk Z y hy hZ 1 h G) : Nonempty (F ≅ G) := by
  cases p with
  | next q s ho _ =>
    cases q
    cases t with
    | next r u _ _ =>
      cases r
      exact step_congr s u ho (Iso.refl _)

private lemma chain_rank (p : Prefix ψ B hk Z y hy hZ j hj F)
    (C : NecklaceKatzChain ψ B hk Z y hy hZ) (hl : j + 3 ≤ k)
    {P : LisseOnDenseOpen K 2} {hF : F.IsLisse} {hG : G.IsLisse}
    (hp : (maskedDatum _ _ (nextMask_subset y hZ j hj) F hF).IsFourierPartner ψ P)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum _ G hG))
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base) :
    ∃ z, Module.finrank E (G.stalk z).carrier = necklaceRank B y hy Z hZ (j + 1) hl := by
  let s := C.step j hl
  obtain ⟨u⟩ := outputs_congr hp s.forward hi s.inverse ho (prefix_iso_stage p C).some
  obtain ⟨z, hz⟩ := C.rank (j + 1) hl (by omega)
  rw [normalized_rank s.normalized.some z] at hz
  exact ⟨z, (nonempty_equiv_stalk_of_iso u z).some.toLinearEquiv.finrank_eq.trans hz⟩

/-- In a chain the two origin equalities are equivalent. The proof uses
the chain's next rank, so it cannot be used to establish that rank. -/
theorem origins_iff_of_chain (p : Prefix ψ B hk Z y hy hZ j hj F) (hψ : ψ ≠ 1)
    (C : NecklaceKatzChain ψ B hk Z y hy hZ) (hl : j + 3 ≤ k)
    {P : LisseOnDenseOpen K 2}
    (hp : (maskedDatum _ _ (nextMask_subset y hZ j hj) F (p.geometric hψ).1).IsFourierPartner ψ P) :
    let I := maskedInertia B y hy Z hZ j hj
    I.rank + Module.finrank E (P.directImage.stalk (affineLine.origin K)).carrier =
      ∑ a ∈ insert y B, (I.rank - I.distCount (some a)) ↔
    Module.finrank E (P.kummerTwist.directImage.stalk (affineLine.origin K)).carrier =
      I.distCount none := by
  obtain ⟨Q, ho, hq, G, hG, hi⟩ := exists_opens p hψ
  obtain ⟨z, hz⟩ := chain_rank p C hl hq hi ho
  obtain ⟨t, ht⟩ := (Q.U ↘ Spec (.of K)).exists_mem_finitePoints
  have h := inverse_rank p hψ _ hq hi ho ⟨t, ht⟩ z
  have e : Module.finrank E ((puncturedDatum _ G hG).sheaf.stalk z).carrier =
      necklaceRank B y hy Z hZ (j + 1) hl := hz
  rw [e, forward_rank p hψ _ hq, necklaceRank_succ hl, rankFun] at h
  have ha := (admissible j hj hy hZ).1
  obtain ⟨u⟩ := partner_iso hp hq
  obtain ⟨v⟩ := twist_iso u ho
  dsimp only
  rw [(nonempty_equiv_stalk_of_iso u _).some.toLinearEquiv.finrank_eq,
    (nonempty_equiv_stalk_of_iso v _).some.toLinearEquiv.finrank_eq]
  change (maskedInertia B y hy Z hZ j hj).rank + _ = _ ↔ _
  change _ + _ = (maskedInertia B y hy Z hZ j hj).rank + _ at h
  omega

end Chain

section Four

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {B : Finset K} {y : K} {hy : y ∉ B} {Z : Fin 4 → Finset K}
  {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B} {ψ : AddChar K E}
  {F : WeilSheaf K 2 (puncturedAffineLine K (insert y B))} {P : LisseOnDenseOpen K 2}

/-- At length four, choose any first prefix and any forward partner.
A single twisted stalk calculation is necessary and sufficient for a chain. -/
theorem nonempty_necklaceKatzChain_four_iff
    (p : Prefix ψ B (by decide) Z y hy hZ 1 (by decide) F) (hψ : ψ ≠ 1)
    (hp : (maskedDatum _ _ (nextMask_subset y hZ 1 (by decide))
      F (p.geometric hψ).1).IsFourierPartner ψ P) :
    Nonempty (NecklaceKatzChain ψ B (by decide) Z y hy hZ) ↔
      Module.finrank E (P.kummerTwist.directImage.stalk (affineLine.origin K)).carrier =
        if Odd (Z 2).card then 0 else (Z 1).card := by
  constructor
  · rintro ⟨C⟩
    exact ((origins_iff_of_chain p hψ C le_rfl hp).mp
      (first_origin_one p hψ hp)).trans (infinity_one (by decide) hy hZ)
  intro he
  apply nonempty_necklaceKatzChain_of_local (hψ := hψ)
  intro j hj G t _ _
  have h : j = 0 ∨ j = 1 := by omega
  rcases h with rfl | rfl
  · exact localPresentation_zero t hψ
  obtain ⟨Q, ho, hq, -⟩ := exists_opens t hψ
  apply (localPresentation_one_iff_twisted t hψ hq).mpr
  obtain ⟨u⟩ := masked_congr hp hq (first_unique p t).some
  obtain ⟨v⟩ := twist_iso u ho
  exact (nonempty_equiv_stalk_of_iso v.symm _).some.toLinearEquiv.finrank_eq.trans he

end Four

end Paley.Arithmetic.NecklaceKatzInertia
