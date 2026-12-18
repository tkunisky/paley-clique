/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.OrdinaryInertiaCharacters
public import WeilConjectures.AlgebraicGeometry.FundamentalGroup.ExtendOverInertia
public import WeilConjectures.AlgebraicGeometry.FundamentalGroup.GaloisAction
import Mathlib.Tactic

/-!
# Continuity of the generic Galois action

A map from a field spectrum lands in an affine open. For a given element of
its coordinate ring the image is fixed on a neighbourhood in the Krull topology.
There are only finitely many candidate images of a point in an étale fiber,
so pointwise control suffices.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.Ordinary

noncomputable section

open AlgebraicGeometry CategoryTheory PreGaloisCategory Scheme Scheme.FiniteEtale
open Filter Topology

theorem SmallInertia.quotient {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] {f : G →* H}
    (hg : SmallInertia G) (hc : Continuous f) (hs : Function.Surjective f) :
    SmallInertia H := by
  intro U
  let T := U.comap f
  let p : T →* U := (f.comp T.subtype).codRestrict U (fun t ↦ t.property)
  have he : Function.Surjective p := by
    intro u
    obtain ⟨g, h⟩ := hs u.val
    exact ⟨⟨g, show f g ∈ U by rw [h]; exact u.property⟩, Subtype.ext h⟩
  have hp : Continuous p := (hc.comp continuous_subtypeVal).subtype_mk _
  have ht : Tendsto p (𝓝 1) (𝓝 1) := by
    simpa only [ContinuousAt, map_one] using hp.continuousAt (x := 1)
  let pull (d : Binary U) : Binary T :=
    ⟨fun t ↦ d.val (p t), fun x y ↦ by rw [map_mul, d.mul], ht.eventually d.small⟩
  intro d e g hd h₀ h
  obtain ⟨a, rfl⟩ := he g
  obtain ⟨b, rfl⟩ := he h
  exact hg T (pull d) (pull e) a hd h₀ b

variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω]

theorem eventually_fix (F : Type) [Field F] [Algebra F Ω] [Algebra.IsAlgebraic F Ω]
    (z : Ω) : ∀ᶠ σ : Gal(Ω/F) in 𝓝 1, σ z = z := by
  let L := IntermediateField.adjoin F ({z} : Set Ω)
  have : FiniteDimensional F L :=
    IntermediateField.finiteDimensional_adjoin (fun t _ ↦ Algebra.IsIntegral.isIntegral t)
  filter_upwards [L.fixingSubgroup_isOpen.mem_nhds (L.fixingSubgroup.one_mem)] with σ hσ
  exact (IntermediateField.mem_fixingSubgroup_iff L σ).mp hσ z
    (IntermediateField.subset_adjoin F _ (by simp))

theorem spec_persistent {X : Scheme} (t r : Spec (.of Ω) ⟶ X)
    (he : ∃ᶠ σ : Gal(Ω/F) in 𝓝 1, Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ t = r) :
    r = t := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (Spec (.of Ω)))
  obtain ⟨U, hu, hx, -⟩ := exists_isAffineOpen_mem_and_subset (x := t x) (U := ⊤) trivial
  obtain ⟨φ, e⟩ := hu.exists_specMap_comp_fromSpec t (by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x])
  obtain ⟨σ, hσ⟩ := he.exists
  rw [← hσ, ← e, ← Category.assoc, ← Spec.map_comp, cancel_mono]
  congr 1
  ext a
  obtain ⟨τ, hτ, ha⟩ := (he.and_eventually (eventually_fix F (φ.hom a))).exists
  rw [← hσ, ← e, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
    cancel_mono] at hτ
  have eq := RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective hτ)) a
  exact eq.symm.trans ha

variable [IsSepClosed Ω] {Y : Scheme} (y : Spec (.of F) ⟶ Y)

theorem action_eventual (P : Y.FiniteEtale) (t : (fiber (pointOfAlgebra Ω y)).obj P) :
    ∀ᶠ σ : Gal(Ω/F) in 𝓝 1, (galoisToAut y σ).asIso.hom.app P t = t := by
  have he : ∀ᶠ σ : Gal(Ω/F) in 𝓝 1, ∀ r : (fiber (pointOfAlgebra Ω y)).obj P,
      (galoisToAut y σ).asIso.hom.app P t = r → r = t := by
    refine eventually_all.mpr fun r ↦ ?_
    by_cases hr : r = t
    · exact Eventually.of_forall fun _ _ ↦ hr
    refine (not_frequently.mp ?_).mono (fun σ h e ↦ False.elim (h e))
    intro h
    exact hr (fiber_ext _ (spec_persistent t.left r.left (h.mono fun σ hσ ↦
      (galoisToAut_hom_app_left y σ P t).symm.trans (congrArg Over.Hom.left hσ))))
  exact he.mono fun _ h ↦ h _ rfl

variable [ConnectedSpace Y] {Λ : Type} [Field Λ] [IsSepClosed Λ] {s : Spec (.of Λ) ⟶ Y}
  (τ : fiber (pointOfAlgebra Ω y) ≅ fiber s)
  (G : Type) [Group G] [∀ P, MulAction G ((fiber s).obj P)] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [IsFundamentalGroup (fiber s) G]

theorem continuous_galois : Continuous (galoisToFundamentalGroup y τ G) := by
  let f := galoisToFundamentalGroup y τ G
  suffices Continuous ((toAut (fiber s) G).comp f) from
    (toAutHomeo (fiber s) G).isInducing.continuous_iff.mpr this
  apply continuous_of_continuousAt_one
  rw [continuousAt_def, map_one]
  intro A hA
  obtain ⟨X, -, hX⟩ := ((nhds_one_has_basis_stabilizers (fiber s)).mem_iff' A).mp hA
  let t := τ.inv.app _ X.pt
  have ht : τ.hom.app _ t = X.pt := by
    unfold t
    rw [← ConcreteCategory.comp_apply, τ.inv_hom_id_app]
    rfl
  filter_upwards [action_eventual y _ t] with σ hσ
  apply hX
  change (toAut (fiber s) G (f σ)).asIso.hom.app _ X.pt = X.pt
  rw [toAut_hom_app_apply, ← ht]
  exact (galoisToFundamentalGroup_smul y τ G σ _ t).trans (congrArg (τ.hom.app _) hσ)

end

end Paley.Arithmetic.Ordinary
