/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.OrdinarySimultaneous
public import Paley.Arithmetic.OrdinaryUnramified
import all Paley.Arithmetic.NecklaceKatzInertia
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.WeilFundamentalRepresentationTensor
import WeilConjectures.RepresentationTheory.Filtration
import Mathlib.Tactic

/-!
Direct images of a tensor with a rank-two sheaf at a missing point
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

local notation "E" => PadicAlgCl 2

open MellinByConference.Curve NecklaceTwistedOrigin Module

structure Rule (P W A D T : FrobeniusModule.{1} E) : Prop where
  regular : finrank E P.carrier = 2 → finrank E W.carrier = 2 →
    ∀ n, tr T n = tr W n * tr A n
  singular {ι : E →+* ℂ} {β : E} : rootsOf P = {β} → rootsOf W = {β} →
    ‖ι β‖ < 1 → Bounded ι T → Bounded ι D →
    rootsOf T = (rootsOf A).map (β * ·) + (lower ι (rootsOf A)).map (β⁻¹ * ·)

theorem boundary_rule (x : C.finitePoints) (hx : x.val ∉ Set.range j.base) (a : U.finitePoints)
    {L F : WeilSheaf K 2 U} (hL : L.IsLisse) (hF : F.IsLisse)
    (hl : finrank E (L.stalk a).carrier = 2) :
    Rule (((directImage j).obj L).stalk x) (((directImage j).obj (L.dual hL)).stalk x)
      (((directImage j).obj F).stalk x) (((directImage j).obj (F.dual hF)).stalk x)
      (((directImage j).obj ((L.dual hL).tensorObj F hL.dual)).stalk x) := by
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
  obtain ⟨e, I, Φ, h₀, h₁, h₂, hi, dim, dual, tensor, real⟩ :=
    simultaneous j s GU (Iso.refl _) GC x hx a
  let A := ObjectProperty.FullSubcategory (fun F : WeilSheaf K 2 U ↦ F.IsLisse)
  let l : A := ⟨L, hL⟩
  let d : A := ⟨L.dual hL, hL.dual⟩
  let f : A := ⟨F, hF⟩
  have := (e.functor.obj l).property.1
  have := (e.functor.obj f).property.1
  let W := ofFundamentalGroup (U ↘ Spec (.of K)) s GU
  have ct (X : A) : ContinuousAction ((e.functor.obj X).obj.ρ.comp I.subtype) := by
    have := (e.functor.obj X).property.1
    intro p v
    exact ((e.functor.obj X).property.2.continuous_apply p v).comp
      (show Continuous (fun t : I ↦ (⟨t.val, hi t.property⟩ : W.geometric)) from
        continuous_subtypeVal.subtype_mk _)
  have hom := (real _).transport (((tensor d f).some.trans
    ((dual l).some.tprodCongr (Representation.Equiv.refl _))).trans
      (Representation.Equiv.dualTensorHom _ _))
  have hd := (real d).transport (dual l).some
  have hr := (dim l).trans hl
  constructor
  · intro hu hw
    exact At.full (real l) hd (hu.trans hr.symm) (hw.trans hr.symm) (real f) hom
  · intro ι β hu hw hb ht hf
    exact At.bad h₂ (ct l) (ct f) (real l) hd hr hu hw hb (real f)
      ((real _).transport (dual f).some) hom ht hf

end

end Paley.Arithmetic.Ordinary
