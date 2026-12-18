/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceOrbit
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
Geometric stalk ranks at rational punctures are unchanged across an orbit.

Upstream: https://github.com/formal-arithmetic-geometry/weil-conjectures
Revision: 3b6ea4cfeef56283975f17e5f86c245fa04bd2a6 (Apache-2.0)
The stalk comparison uses the transport argument of
WeilConjectures/WeilSheaf/BaseChangeField/Stalk.lean.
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

/-- Dimension of the geometric stalk, with no Weil structure required. -/
def fiberRank {A : Type} [Field A] {Y : Scheme} (t : Spec (.of A) ⟶ Y)
    (M : AdicSheaf 2 Y) : ℕ :=
  Module.finrank E ((WeilCoefficients.toModuleCat 2).obj ((geometricStalkFunctor 2 t).obj M))

theorem fiberRank_iso {A : Type} [Field A] {Y : Scheme} (t : Spec (.of A) ⟶ Y)
    {M N : AdicSheaf 2 Y} (e : M ≅ N) :
    fiberRank t M = fiberRank t N :=
  ((geometricStalkFunctor 2 t ⋙ WeilCoefficients.toModuleCat 2).mapIso e).toLinearEquiv.finrank_eq

theorem fiberRank_move {A B : Type} [Field A] [Field B] {Y Z : Scheme}
    (θ : Y ≅ Z) (Θ : Spec (.of B) ≅ Spec (.of A)) {t : Spec (.of A) ⟶ Y}
    {u : Spec (.of B) ⟶ Z} (hsq : Θ.hom ≫ t = u ≫ θ.inv) (M : AdicSheaf 2 Y) :
    fiberRank u ((adicLowerStar 2 θ.hom).obj M) = fiberRank t M := by
  let ψ := (ProEtale.upperStarIsoLowerStarInv _ θ.symm).hom.app M.X
  have : IsIso (ProEtale.globalSectionsTransport _ hsq ψ) :=
    ProEtale.isIso_globalSectionsTransport _ _ hsq _
  exact (WeilCoefficients.linearEquivOfIso
    (asIso (ProEtale.globalSectionsTransport _ hsq ψ))).finrank_eq.symm

variable (s : IsPullback g (X' ↘ pt L) (X ↘ pt k) (pr k L))

omit [Fact (ringChar k ≠ 2)] in
theorem fixed {x : X.finitePoints} (hx : (p).degreeOver x.val = 1)
    (t : Spec (.of (AlgebraicClosure k)) ⟶ (p).geometricFiber)
    (ht : (t ≫ (p).geometricFiberProj).base (IsLocalRing.closedPoint _) = x.val) (i : ℕ) :
    t ≫ ((p).geometricGaloisFrobenius ^ i).asIso.hom =
      (specGeometricFrobenius k ^ i).asIso.hom ≫ t := by
  let u := (p).geometricFiberPointOfFinitePoint x
  have hu := geometricFiberPointOfFinitePoint_comp_geometricFiberProj_base p x
  obtain ⟨e, j, _, he, hc⟩ := exists_iso_comp_eq_comp_geometricGaloisFrobenius_pow p u t
    (hu.trans ht.symm) (hu ▸ x.property)
  have hi := comp_geometricGaloisFrobenius_pow_mul u
    (geometricFiberPointOfFinitePoint_comp_geometricGaloisFrobenius_pow p x) i
  rw [hx, mul_one] at hi
  apply (cancel_mono ((p).geometricGaloisFrobenius ^ j).asIso.hom).mp
  rw [Category.assoc, Category.assoc, CategoryTheory.Aut.pow_hom_comp_pow_hom, add_comm,
    ← CategoryTheory.Aut.pow_hom_comp_pow_hom, ← Category.assoc, ← he, Category.assoc,
    hi, ← Category.assoc, hc, Category.assoc]

variable {Y Y' : Scheme} [Y.Over (Spec (.of k))] [Y'.Over (Spec (.of L))]
  {f : Y' ⟶ Y} (s' : IsPullback f (Y' ↘ pt L) (Y ↘ pt k) (pr k L))
  (j : X ⟶ Y) [j.IsOver (Spec (.of k))] (j' : X' ⟶ Y') [j'.IsOver (Spec (.of L))]

local notation "a" => Y ↘ pt k
local notation "a'" => Y' ↘ pt L
local notation "J" => geometricFiberMap j (comp_over j _)
local notation "J'" => geometricFiberMap j' (comp_over j' _)

theorem Orbit.rational_rank (o : Orbit F) (i : Fin o.period) {x : Y.finitePoints}
    (hx : (a).degreeOver x.val = 1) (t : Spec (.of (AlgebraicClosure k)) ⟶ (a).geometricFiber)
    (ht : (t ≫ (a).geometricFiberProj).base (IsLocalRing.closedPoint _) = x.val) :
    fiberRank t ((adicLowerStar 2 J).obj (Subobject.underlying.obj (o.piece i))) =
      fiberRank t ((adicLowerStar 2 J).obj (Subobject.underlying.obj o.P)) := by
  let A := ((p).geometricGaloisFrobenius ^ i.val).asIso
  let B := ((a).geometricGaloisFrobenius ^ i.val).asIso
  let σ := (specGeometricFrobenius k ^ i.val).asIso
  have he : A.inv ≫ J = J ≫ B.inv :=
    (geometricFiberMap_comp_geometricGaloisFrobenius_pow_inv j (comp_over j _) i.val).symm
  have hv := F.underlyingFrobeniusTwistIterateIso o.P i.val
  refine (fiberRank_iso t ((adicLowerStar 2 J).mapIso hv)).trans ?_
  let M := Subobject.underlying.obj o.P
  let e := (adicLowerStarComp 2 A.inv J).app M ≪≫ (adicLowerStarCongr 2 he).app M ≪≫
    (adicLowerStarComp 2 J B.inv).symm.app M
  refine (fiberRank_iso t e).trans ?_
  exact fiberRank_move B.symm σ (t := t) (u := t) (Splitting.fixed hx t ht i.val).symm
    ((adicLowerStar 2 J).obj M)

include s' in
/-- Over the larger field, all summands give the same dimension at a point
lying above a rational point of the base. -/
theorem Member.equal {o : Orbit F} {G H : WeilSheaf L 2 X'}
    (hG : Member s o G) (hH : Member s o H) (hc : j' ≫ f = g ≫ j)
    {x : Y.finitePoints} (hx : (a).degreeOver x.val = 1) (y : Y'.finitePoints)
    (hy : f.base y.val = x.val) :
    fiberRank ((a').geometricFiberPointOfFinitePoint y) ((adicLowerStar 2 J').obj G.obj.carrier) =
    fiberRank ((a').geometricFiberPointOfFinitePoint y)
      ((adicLowerStar 2 J').obj H.obj.carrier) := by
  let θ := geometricFiberBaseChangeIso s'
  let φ := geometricFiberBaseChangeIso s
  let Θ := specAlgHomAlgebraicClosureIso (algebraicClosureAlgEquiv k L).symm.toAlgHom
  let t' := (a').geometricFiberPointOfFinitePoint y
  let t := Θ.inv ≫ t' ≫ θ.inv
  have hsq : Θ.hom ≫ t = t' ≫ θ.inv := Iso.hom_inv_id_assoc _ _
  have hs : φ.hom ≫ J' = J ≫ θ.hom := geometricFiberBaseChangeIso_hom_comp_geometricFiberMap s s'
    (φ := j) (comp_over j _) (φ' := j') (comp_over j' _) hc
  have ht : (t ≫ (a).geometricFiberProj).base (IsLocalRing.closedPoint _) = x.val := by
    have hp : θ.inv ≫ (a).geometricFiberProj = (a').geometricFiberProj ≫ f :=
      geometricFiberBaseChangeInv_comp_geometricFiberProj s'
    rw [← hy, show t = Θ.inv ≫ t' ≫ θ.inv from rfl,
      Category.assoc, Category.assoc, hp, ← Category.assoc t']
    exact (congrArg f.base
      ((geometricFiberPointOfFinitePoint_comp_geometricFiberProj_base (a') y).symm.trans
        (congrArg (t' ≫ (a').geometricFiberProj).base
          (Subsingleton.elim _ (Θ.inv (IsLocalRing.closedPoint _)))))).symm
  have hall (V : WeilSheaf L 2 X') (hv : Member s o V) :
      fiberRank t' ((adicLowerStar 2 J').obj V.obj.carrier) =
      fiberRank t ((adicLowerStar 2 J).obj (Subobject.underlying.obj o.P)) := by
    obtain ⟨i, ⟨e⟩⟩ := hv.carrier
    let M := Subobject.underlying.obj (o.piece i)
    let e' := (adicLowerStarComp 2 φ.hom J').app M ≪≫ (adicLowerStarCongr 2 hs).app M ≪≫
      (adicLowerStarComp 2 J θ.hom).symm.app M
    refine (fiberRank_iso t' ((adicLowerStar 2 J').mapIso e)).trans ?_
    refine (fiberRank_iso t' e').trans ?_
    exact (fiberRank_move θ Θ hsq ((adicLowerStar 2 J).obj M)).trans (o.rational_rank j i hx t ht)
  exact (hall G hG).trans (hall H hH).symm

theorem fiberRank_transport {A : Type} [Field A] {U V : Scheme} (φ : U ≅ V)
    (t : Spec (.of A) ⟶ V) (M : AdicSheaf 2 U) :
    fiberRank t ((adicLowerStar 2 φ.hom).obj M) = fiberRank (t ≫ φ.inv) M :=
  fiberRank_move φ (Iso.refl _) (Category.id_comp _) M

theorem Member.generic [IrreducibleSpace (X ↘ Spec (.of k)).geometricFiber]
    {o : Orbit F} {G H : WeilSheaf L 2 X'} (hG : Member s o G) (hH : Member s o H)
    (y : X'.finitePoints) :
    Module.finrank E (G.stalk y).carrier = Module.finrank E (H.stalk y).carrier := by
  let φ := geometricFiberBaseChangeIso s
  let t := (p').geometricFiberPointOfFinitePoint y
  have hall (V : WeilSheaf L 2 X') (hv : Member s o V) :
      fiberRank t V.obj.carrier = fiberRank (t ≫ φ.inv) (Subobject.underlying.obj o.P) := by
    obtain ⟨i, ⟨e⟩⟩ := hv.carrier
    let A := ((p).geometricGaloisFrobenius ^ i.val).asIso.symm
    refine (fiberRank_iso t e).trans ((fiberRank_transport φ t _).trans ?_)
    refine (fiberRank_iso _ (F.underlyingFrobeniusTwistIterateIso o.P i.val)).trans ?_
    exact (fiberRank_transport A _ _).trans (o.lisse.finrank_geometricStalkFunctor_eq _ _)
  exact (hall G hG).trans (hall H hH).symm

end

end Paley.Arithmetic.MellinByConference.Curve.Splitting
