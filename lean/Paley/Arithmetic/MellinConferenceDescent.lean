/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceComponents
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
import WeilConjectures.WeilSheaf.CondensedModelWeil
import Mathlib.Tactic

/-!
Descent of a lisse subsheaf to a periodic geometric subobject.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Curve.Splitting

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField
open QuadraticKummer NecklaceMC NecklaceSealing FourierGeom MellinMultConv
open NecklaceTwistedOrigin MellinModTwoEuler
open Scheme.Hom

noncomputable section

local notation "E" => PadicAlgCl 2
local notation:max "pt" k:max => Spec (CommRingCat.of k)
local notation:max "pr" k:max L:max => Spec.map (CommRingCat.ofHom (algebraMap k L))

variable {k L : Type} [Field k] [Field L] [Algebra k L] [Finite k] [Finite L]
  [Fact (ringChar k ≠ 2)] [Fact (ringChar L ≠ 2)]

attribute [local instance] extensionFintype extensionDecidableEq

open ProEtale Endofunctor Limits
attribute [local instance] Abelian.hasFiniteBiproducts
open Extension

variable {X X' : Scheme} [X.Over (Spec (.of k))] [X'.Over (Spec (.of L))]
  {g : X' ⟶ X} {F : WeilSheaf k 2 X}

local notation "p" => (X ↘ pt k)
local notation "p'" => (X' ↘ pt L)
local notation "d" => Module.finrank k L

variable (s : IsPullback g (X' ↘ pt L) (X ↘ pt k) (pr k L))
local notation "θ" => geometricFiberBaseChangeIso s
local notation "R" => adicLowerStarEquivalence 2 θ
theorem stable_arrow {U : AdicSheaf 2 (X ↘ Spec (.of k)).geometricFiber}
    (i : U ⟶ F.obj.carrier) [Mono i] {n : ℕ}
    (e : (adicLowerStar 2 ((p).geometricGaloisFrobenius ^ n).asIso.inv).obj U ≅ U)
    (h : (adicLowerStar 2 ((p).geometricGaloisFrobenius ^ n).asIso.inv).map i ≫
      (F.frobeniusPowIso n).hom = e.hom ≫ i) :
    (⇑F.frobeniusTwist)^[n] (Subobject.mk i) = Subobject.mk i := by
  rw [frobeniusTwist_iterate_mk]
  exact Subobject.mk_eq_mk_of_comm _ _ e h.symm

variable [LocallyOfFiniteType (X' ↘ Spec (.of L))]

theorem from_extension {A : WeilSheaf L 2 X'} (i : A ⟶ (change s).obj F) [Mono i] :
    ∃ P : Subobject F.obj.carrier, (⇑F.frobeniusTwist)^[d] P = P ∧
      Nonempty (A.obj.carrier ≅ (R).functor.obj (Subobject.underlying.obj P)) := by
  have hθ := geometricFiberBaseChangeIso_hom_comp_geometricGaloisFrobenius
    s d Module.natCard_eq_pow_finrank
  let T := IsoAlgebra.mapOfNatIso (ProEtaleWeilSheaf.transportCommIso (l := 2) θ d hθ)
  let U := T.objPreimage A.obj
  let e : T.obj U ≅ A.obj := T.objObjPreimageIso _
  have hm : (ProEtaleWeilSheaf.powFunctor k 2 X d).obj F.obj = F.powIsoAlgebra d := by
    unfold WeilSheaf.powIsoAlgebra
    rw [WeilSheaf.frobeniusPowIso_eq]
    rfl
  let u : U ⟶ (ProEtaleWeilSheaf.powFunctor k 2 X d).obj F.obj :=
    T.preimage (e.hom ≫ i.hom)
  let w : U ⟶ F.powIsoAlgebra d := u ≫ eqToHom hm
  have hu : w.hom.f = u.hom.f := by
    have he : (eqToHom hm).hom.f = 𝟙 F.obj.carrier := by
      change (IsoAlgebra.forget _).map (eqToHom hm) = _
      rw [eqToHom_map]
      rfl
    change u.hom.f ≫ (eqToHom hm).hom.f = _
    rw [he]
    exact Category.comp_id _
  let H := IsoAlgebra.forget (frobeniusPullback L 2 X')
  let a : U.carrier ⟶ F.obj.carrier := w.hom.f
  have he : (R).functor.map a = H.map e.hom ≫ H.map i.hom := by
    change (R).functor.map w.hom.f = _
    rw [hu]
    exact congrArg H.map (T.map_preimage (e.hom ≫ i.hom))
  have hi : Mono (H.map i.hom) := (carrierFunctor L 2 X').map_mono i
  have hu' : Mono ((R).functor.map a) := he.symm ▸ inferInstanceAs
    (Mono (H.map e.hom ≫ H.map i.hom))
  have : Mono a := (R).functor.mono_of_mono_map hu'
  exact ⟨Subobject.mk a, stable_arrow a U.str w.hom.h, ⟨(H.mapIso e).symm ≪≫
    (R).functor.mapIso (Subobject.underlyingIso a).symm⟩⟩

theorem orbit_from_subsheaf {A : WeilSheaf L 2 X'} (ha : A.IsLisse)
    (h0 : ¬IsZero A) (i : A ⟶ (change s).obj F) [Mono i] :
    ∃ o : Orbit F, o.period = d ∧ Member s o A := by
  obtain ⟨P, hp, ⟨e⟩⟩ := from_extension s i
  have hl : IsAdicLisseSheaf A.obj.carrier := ha
  have ht : IsAdicLisseSheaf (Subobject.underlying.obj P) :=
    (hl.adicLowerStar_of_iso (θ).symm).of_iso ((R).inverse.mapIso e ≪≫ (R).unitIso.symm.app _)
  have hn : P ≠ ⊥ := by
    intro he
    have hz : IsZero (Subobject.underlying.obj P) := by
      rw [he]
      exact (isZero_zero _).of_iso Subobject.botCoeIsoZero
    exact h0 (isZero_iff_isZero_carrier.mpr (((R).functor.map_isZero hz).of_iso e))
  let o : Orbit F := ⟨P, ht, hn, d, Module.finrank_pos, hp⟩
  exact ⟨o, rfl, ha, ⟨i, inferInstance⟩, ⟨0, o.pos⟩, ⟨e⟩⟩

end

end Paley.Arithmetic.MellinByConference.Curve.Splitting
