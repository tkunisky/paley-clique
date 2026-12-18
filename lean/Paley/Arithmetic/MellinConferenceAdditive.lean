/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceGeometricRank
import all Paley.Arithmetic.MellinPhaseAndMixed
import all Paley.Arithmetic.NecklaceLocalFourier
import all Paley.Arithmetic.NecklaceTwistedOrigin
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.MellinModTwoEuler
import all Paley.Arithmetic.FourierGeometricIrred
import WeilConjectures.WeilSheaf.ExtensionByZeroAdjunction
import WeilConjectures.WeilSheaf.StalkExtensionByZero
import all Paley.Arithmetic.MellinConferenceFourier
import all Paley.Arithmetic.MellinParityAndKatzMonodromy
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.BoundaryStalkInvariantsUnconditional
import WeilConjectures.RepresentationTheory.WeilGroupBoundedExtension
import WeilConjectures.WeilSheaf.RealPurity
import WeilConjectures.WeilSheaf.BaseChangeField.Stalk
import WeilConjectures.WeilSheaf.BaseChangeField.Comparison
import WeilConjectures.WeilSheaf.FrobeniusTwistSubobject
import WeilConjectures.WeilSheaf.GeometricConstituentMono
import WeilConjectures.WeilSheaf.LisseFiltration
import Mathlib.Tactic

/-!
Sum of the traces and ranks of a list of lisse summands.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Curve.Splitting

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField
open QuadraticKummer NecklaceMC NecklaceSealing FourierGeom MellinMultConv
open NecklaceTwistedOrigin MellinModTwoEuler

noncomputable section

attribute [local instance] extensionFintype extensionDecidableEq

local notation "E" => PadicAlgCl 2

open Limits ProEtale
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

variable {k : Type} [Field k] [Finite k] [Fact (ringChar k ≠ 2)]
  {X : Scheme} [X.Over (Spec (.of k))]

local notation "W" => WeilSheaf k 2 X
local notation "p" => (X ↘ Spec (CommRingCat.of k))

section General

variable {M : Type} [AddCommMonoid M]

structure Measure (f : W → M) : Prop where
  zero : ∀ {F}, IsZero F → f F = 0
  add : ∀ F G, f (F ⊞ G) = f F + f G
  iso : ∀ {F G : W}, (F ≅ G) → f F = f G

theorem SumOf.list {F : W} {B : W → Prop} (h : SumOf B F) :
    ∃ l : List (Subtype B), ∀ (M : Type) [AddCommMonoid M] (f : W → M),
      Measure f → f F = (l.map fun A ↦ f A.val).sum := by
  induction h with
  | zero h => exact ⟨[], fun _ _ _ m ↦ m.zero h⟩
  | @atom A h => exact ⟨[⟨A, h⟩], fun _ _ _ _ ↦ by simp⟩
  | add _ _ i j =>
    obtain ⟨s, hs⟩ := i
    obtain ⟨t, ht⟩ := j
    exact ⟨s ++ t, fun M _ f m ↦ by
      rw [m.add, hs M f m, ht M f m, List.map_append, List.sum_append]⟩
  | iso e _ i =>
    obtain ⟨s, hs⟩ := i
    exact ⟨s, fun M _ f m ↦ (m.iso e).symm.trans (hs M f m)⟩

theorem Measure.comp {Y : Scheme} [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] {f : WeilSheaf k 2 Y → M}
    (h : Measure f) (T : W ⥤ WeilSheaf k 2 Y) [T.Additive] :
    Measure (fun A ↦ f (T.obj A)) where
  zero hz := h.zero (T.map_isZero hz)
  add F G := (h.iso (T.mapBiprod F G)).trans (h.add _ _)
  iso e := h.iso (T.mapIso e)

end General

theorem measure_trace (n : ℕ) (x : (p).fieldPoints (galoisExtension k n)) :
    Measure (fun F : W ↦ F.traceFunction n x) where
  zero hz := traceFunction_eq_zero_of_isZero _ hz _ _
  add F G := traceFunction_biprod F G n x
  iso e := traceFunction_eq_of_iso e n x

theorem measure_rank (x : X.finitePoints) :
    Measure (fun F : W ↦ Module.finrank E (F.stalk x).carrier) where
  zero {F} hz := by
    let T := stalkFunctor k 2 ((p).geometricFiberPointOfFinitePoint x)
    have ht := T.map_isZero hz
    exact Module.finrank_zero_iff.mpr (ModuleCat.subsingleton_of_isZero
      ((WeilCoefficients.toModuleCat 2).map_isZero ht))
  add F G := by
    let T := stalkFunctor k 2 ((p).geometricFiberPointOfFinitePoint x)
    let e : ((F ⊞ G).stalk x).carrier ≃ₗ[E]
        (F.stalk x).carrier × (G.stalk x).carrier :=
      WeilCoefficients.linearEquivOfIso (T.mapBiprod F G ≪≫ ModuleCat.biprodIsoProd _ _)
    exact e.finrank_eq.trans Module.finrank_prod
  iso e := (nonempty_equiv_stalk_of_iso e x).some.toLinearEquiv.finrank_eq


theorem via_open {Y : Scheme} [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] (j : X ⟶ Y)
    [IsOpenImmersion j] [QuasiCompact j] [j.IsOver (Spec (.of k))]
    {M : Type} [AddCommMonoid M] {f : WeilSheaf k 2 Y → M}
    (h : Measure f) : Measure (fun A ↦ f ((directImage j).obj A)) := by
  exact h.comp (lowerStar j)

end

end Paley.Arithmetic.MellinByConference.Curve.Splitting
