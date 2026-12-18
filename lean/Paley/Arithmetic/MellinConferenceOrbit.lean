/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceSpan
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
Realize all Frobenius translates over one finite extension.

The transport of a stable subobject generalizes the argument in this
repository's Paley/Arithmetic/LegendreIrreducibility.lean, section Descent.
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

/-- A nonzero geometric subsheaf with a chosen period for Frobenius. -/
structure Orbit (F : WeilSheaf k 2 X) where
  P : Subobject F.obj.carrier
  lisse : IsAdicLisseSheaf (Subobject.underlying.obj P)
  ne : P ≠ ⊥
  period : ℕ
  pos : 0 < period
  fixed : (⇑F.frobeniusTwist)^[period] P = P

def Orbit.Geometric (o : Orbit F) : Prop :=
  IsIrreducibleAdicLocalSystem (Subobject.underlying.obj o.P)

theorem orbit (D : LisseOnDenseOpen k 2) (h : D.sheaf.IsIrreducibleLisse) :
    ∃ o : Orbit D.sheaf, o.Geometric := by
  have := D.irreducibleSpace_geometricFiber
  let u := D.U ↘ pt k
  have : Smooth u.geometricFiberToAlgebraicClosure :=
    MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback _ _)
      (SmoothOfRelativeDimension.smooth 1 u)
  have := IsRegular.of_smooth u.geometricFiberToAlgebraicClosure
  obtain ⟨P, hP, n, hn, hp⟩ :=
    D.sheaf.exists_isIrreducibleAdicLocalSystem_frobeniusTwist_iterate_eq h.1 h.2.1
  have h0 : P ≠ ⊥ := by
    rintro rfl
    exact hP.2.1 ((isZero_zero _).of_iso Subobject.botCoeIsoZero)
  exact ⟨⟨P, hP.1, h0, n, hn, hp⟩, hP⟩

namespace Orbit

variable (o : Orbit F)

def piece (i : Fin o.period) : Subobject F.obj.carrier := (⇑F.frobeniusTwist)^[i.val] o.P

theorem smooth (i : Fin o.period) :
    IsAdicLisseSheaf (Subobject.underlying.obj (o.piece i)) :=
  F.isAdicLisseSheaf_frobeniusTwist_iterate o.lisse i.val

theorem irreducible (ho : o.Geometric) (i : Fin o.period) :
    IsIrreducibleAdicLocalSystem (Subobject.underlying.obj (o.piece i)) :=
  F.isIrreducibleAdicLocalSystem_frobeniusTwist_iterate ho i.val

theorem spans [LocallyOfFiniteType (X ↘ Spec (.of k))] (h : F.IsIrreducibleLisse) :
    Finset.univ.sup o.piece = ⊤ :=
  F.iSup_frobeniusTwist_iterate_eq_top h o.lisse o.ne o.pos o.fixed

theorem stable (i : Fin o.period) {m : ℕ} (h : o.period ∣ m) :
    (⇑F.frobeniusTwist)^[m] (o.piece i) = o.piece i := by
  obtain ⟨a, rfl⟩ := h
  rw [piece, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply,
    Function.iterate_mul, Function.iterate_fixed o.fixed]

end Orbit

variable (s : IsPullback g (X' ↘ pt L) (X ↘ pt k) (pr k L))

local notation "θ" => geometricFiberBaseChangeIso s
local notation "R" => adicLowerStarEquivalence 2 θ

theorem transport_piece (P : Subobject F.obj.carrier)
    (hP : IsAdicLisseSheaf (Subobject.underlying.obj P))
    (hs : (⇑F.frobeniusTwist)^[d] P = P) :
    ∃ (G : WeilSheaf L 2 X') (j : G ⟶ (change s).obj F)
      (e : G.obj.carrier ≅ (R).functor.obj (Subobject.underlying.obj P)),
      G.IsLisse ∧ Mono j ∧ j.hom.hom.f = e.hom ≫ (R).functor.map P.arrow := by
  let r := Module.finrank k L
  have hθ := geometricFiberBaseChangeIso_hom_comp_geometricGaloisFrobenius
    s r Module.natCard_eq_pow_finrank
  let T := IsoAlgebra.mapOfNatIso (ProEtaleWeilSheaf.transportCommIso (l := 2) θ r hθ)
  let H := adicLowerStarEquivalence 2 θ
  have hi := hP.adicLowerStar_of_iso θ
  let G : WeilSheaf L 2 X' :=
    ⟨T.obj (F.stableIsoAlgebra P hs), hi.isAdicConstructibleSheaf⟩
  have hm : (ProEtaleWeilSheaf.powFunctor k 2 X r).obj F.obj = F.powIsoAlgebra r := by
    unfold WeilSheaf.powIsoAlgebra
    rw [WeilSheaf.frobeniusPowIso_eq]
    rfl
  let u : F.stableIsoAlgebra P hs ⟶ (ProEtaleWeilSheaf.powFunctor k 2 X r).obj F.obj :=
    F.stableIsoAlgebraι P hs ≫ eqToHom hm.symm
  have hu : u.hom.f = P.arrow := by
    have hu' : (eqToHom hm.symm).hom.f = 𝟙 F.obj.carrier := by
      change (IsoAlgebra.forget _).map (eqToHom hm.symm) = _
      rw [eqToHom_map]
      rfl
    change P.arrow ≫ (eqToHom hm.symm).hom.f = P.arrow
    rw [hu']
    exact Category.comp_id _
  let j : G ⟶ (change s).obj F := ObjectProperty.homMk (T.map u)
  have hj : j.hom.hom.f = H.functor.map P.arrow := congrArg H.functor.map hu
  have hjm : Mono j.hom.hom.f := hj.symm ▸ inferInstanceAs (Mono (H.functor.map P.arrow))
  have hj' : Mono j := (WeilSheaf.carrierFunctor L 2 _).mono_of_mono_map hjm
  exact ⟨G, j, Iso.refl _, hi, hj', hj.trans (Category.id_comp _).symm⟩

/-- The summands have an underlying geometric sheaf from this orbit.
They embed in the scalar extension, so inherit any given purity. -/
structure Member (o : Orbit F) (G : WeilSheaf L 2 X') : Prop where
  lisse : G.IsLisse
  mono : ∃ j : G ⟶ (change s).obj F, Mono j
  carrier : ∃ i, Nonempty (G.obj.carrier ≅
    (R).functor.obj (Subobject.underlying.obj (o.piece i)))

theorem Member.geo {o : Orbit F} {G : WeilSheaf L 2 X'} (h : Member s o G)
    (ho : o.Geometric) : G.IsGeometricallyIrreducible := by
  obtain ⟨i, ⟨e⟩⟩ := h.carrier
  exact ((o.irreducible ho i).adicLowerStar_of_iso θ).of_iso e.symm

def Ready (o : Orbit F) : Prop :=
  ∀ G, Member s o G → G.IsIrreducibleLisse

theorem ready_of_geometric [LocallyOfFiniteType (X' ↘ Spec (.of L))]
    {o : Orbit F} (ho : o.Geometric) : Ready s o :=
  fun _ h ↦ isIrreducibleLisse_of_geometricallyIrreducible (h.geo s ho)

theorem split_orbit [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (X' ↘ Spec (.of L))] (o : Orbit F)
    (h : F.IsIrreducibleLisse) (hd : o.period ∣ d) (hr : Ready s o) :
    SumOf (Member s o) ((change s).obj F) := by
  classical
  choose G j e hh using fun i ↦ transport_piece s (o.piece i) (o.smooth i) (o.stable i hd)
  have hb (i) : Member s o (G i) := ⟨(hh i).1, ⟨j i, (hh i).2.1⟩, i, ⟨e i⟩⟩
  refine sum_of_span (lisse s h.1) j (fun i ↦ hr _ (hb i)) ?_ hb
  intro Y f hf
  let C := carrierFunctor L 2 X'
  apply C.map_injective
  rw [Functor.map_zero]
  refine joint_image o.piece (o.spans h) R (G := Y.obj.carrier) (C.map f) fun i ↦ ?_
  apply (cancel_epi (e i).hom).mp
  have hi : C.map (j i) ≫ C.map f = 0 := by rw [← Functor.map_comp, hf, Functor.map_zero]
  have hj : C.map (j i) = (e i).hom ≫ (R).functor.map (o.piece i).arrow := (hh i).2.2
  erw [← Category.assoc, ← hj, hi]
  exact Limits.comp_zero.symm

end

end Paley.Arithmetic.MellinByConference.Curve.Splitting
