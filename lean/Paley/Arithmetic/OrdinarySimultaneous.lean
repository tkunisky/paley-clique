/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.OrdinaryLocalSequence
public import Paley.Arithmetic.OrdinaryBoundaryInertia
import all Paley.Arithmetic.NecklaceKatzInertia
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.WeilFundamentalRepresentationTensor
import WeilConjectures.RepresentationTheory.Filtration
import Mathlib.Tactic

/-!
# A common representation for tensors and duals at the boundary

This specializes the simultaneous comparison from the project's
`NecklaceKatzInertia` and retains the topological properties of inertia.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.Ordinary

noncomputable section

open AlgebraicGeometry CategoryTheory PreGaloisCategory Scheme Scheme.FiniteEtale
open Filter Topology

open WeilGroup ProEtale WeilSheaf

variable {K : Type} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
  {U C : Scheme} [U.Over (Spec (.of K))] [C.Over (Spec (.of K))]
local notation "pt" => Spec (CommRingCat.of K)
variable [IsCurve (C ↘ Spec (.of K))] [GeometricallyConnected (C ↘ Spec (.of K))]
  [ConnectedSpace C] [IsIntegral C] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
  [Smooth (C ↘ Spec (.of K))] [IsCurve (U ↘ Spec (.of K))]
  [GeometricallyConnected (U ↘ Spec (.of K))]
  [ConnectedSpace U] [Nonempty U] (j : U ⟶ C) [IsOpenImmersion j] [QuasiCompact j]
  [j.IsOver (Spec (.of K))]

variable (s : Spec (.of (AlgebraicClosure K)) ⟶ U)
  (GU : Type) [Group GU] [TopologicalSpace GU] [IsTopologicalGroup GU] [CompactSpace GU]
  [∀ P, MulAction GU ((fiber s).obj P)] [IsFundamentalGroup (fiber s) GU]
  {sC : Spec (.of (AlgebraicClosure K)) ⟶ C} (τ : fiber (s ≫ j) ≅ fiber sC)
  (GC : Type) [Group GC] [TopologicalSpace GC] [IsTopologicalGroup GC] [CompactSpace GC]
  [∀ P, MulAction GC ((fiber sC).obj P)] [IsFundamentalGroup (fiber sC) GC]

local notation "Ω" => SeparableClosure (Scheme.functionField C)
local notation "E" => PadicAlgCl 2

open MellinByConference.Curve

local notation "M" =>
  universalLisseMonodromy 2 (Scheme.Hom.geometricFiber (U ↘ Spec (CommRingCat.of K))) K

include τ GC in
-- Use a single path for the tensor, dual and specialization isomorphisms.
theorem simultaneous [IsRegular (U ↘ Spec (.of K)).geometricFiber]
    [ConnectedSpace (U ↘ Spec (.of K)).geometricFiber]
    (x : C.finitePoints) (hx : x.val ∉ Set.range j.base) (a : U.finitePoints) :
    let W := ofFundamentalGroup (U ↘ Spec (.of K)) s GU
    let A := ObjectProperty.FullSubcategory (fun F : WeilSheaf K 2 U ↦ F.IsLisse)
    ∃ (e : A ≌ ObjectProperty.FullSubcategory (W.isLisseRep 2))
      (I : Subgroup W.carrier) (Φ : W.carrier),
      CompactSpace I ∧ ZeroDimensionalSpace I ∧ SmallInertia I ∧ I ≤ W.geometric ∧
      (∀ F : A, Module.finrank E (e.functor.obj F).obj.V =
        Module.finrank E (F.obj.stalk a).carrier) ∧
      (∀ F : A, Nonempty ((e.functor.obj ⟨F.obj.dual F.property, F.property.dual⟩).obj.ρ.Equiv
        (e.functor.obj F).obj.ρ.dual)) ∧
      (∀ F H : A, Nonempty ((e.functor.obj ⟨F.obj.tensorObj H.obj F.property,
        F.property.tensorObj H.property⟩).obj.ρ.Equiv
          ((e.functor.obj F).obj.ρ.tprod (e.functor.obj H).obj.ρ))) ∧
      ∀ F : A, At (e.functor.obj F).obj.ρ I Φ (((lowerStar j).obj F.obj).stalk x) := by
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
  obtain ⟨h₀, h₁, h₂⟩ := boundary_compact j s GU τ GC z
  refine ⟨e, boundaryInertia (p := C ↘ Spec (.of K)) (pU := U ↘ Spec (.of K)) j s GU z,
    boundaryResidueFrobenius j s GU hjU τ GC z, h₀, h₁, h₂, fun _ h ↦ h.2,
    fun F ↦ (ho F a).choose.finrank_eq.symm,
    hd, ht, fun F ↦ ?_⟩
  obtain ⟨f, hf⟩ := hf F
  obtain ⟨γ, n, hγ, ⟨N⟩⟩ := exists_boundaryNeighbourhood_conj j s GU τ GC z x rfl
  obtain ⟨T, hT, hr, he⟩ := exists_linearMap_stalk_directImage_fundamentalRep_conj j s GU τ GC
    B₀ ξ hξ F.obj F.property z x rfl hγ N
  exact Representation.exists_linearEquiv_invariants_of_conj (e.functor.obj F).obj.ρ _ f hf
    (boundaryInertia (p := C ↘ Spec (.of K)) (pU := U ↘ Spec (.of K)) j s GU z)
    (⟨_, hγ⟩ : weilGroup (U ↘ Spec (.of K)) s GU)
    (boundaryResidueFrobenius j s GU hjU τ GC z) T hT hr _ he

theorem At.transport {G V W : Type*} [Group G] [AddCommGroup V] [Module E V]
    [AddCommGroup W] [Module E W] {ρ : Representation E G V}
    {σ : Representation E G W} {I : Subgroup G} {Φ : G} {A : FrobeniusModule.{1} E}
    (h : At ρ I Φ A) (e : ρ.Equiv σ) : At σ I Φ A :=
  NecklaceKatzInertia.Realizes.transport h e

end

end Paley.Arithmetic.Ordinary
