/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceEuler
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
import Mathlib.Tactic

/-!
Extension of constants for the conference calculation

The formulas hold for any cartesian presentation of the scalar extension.
They compare the local characteristic polynomial with a power of Frobenius
at the point below. Ordinary direct image commutes with the transport.

Upstream: https://github.com/formal-arithmetic-geometry/weil-conjectures
Revision: 3b6ea4cfeef56283975f17e5f86c245fa04bd2a6 (Apache-2.0)
Adapted from WeilConjectures/WeilSheaf/BaseChangeField/Stalk.lean
and the local comparison in Paley/Arithmetic/MellinModTwoEuler.lean.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Curve.Extension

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

variable {X X' : Scheme} [X.Over (Spec (.of k))] [X'.Over (Spec (.of L))]
  {g : X' ⟶ X}

local notation "p" => (X ↘ pt k)
local notation "p'" => (X' ↘ pt L)
local notation "r" => Module.finrank k L

variable (s : IsPullback g (X' ↘ pt L) (X ↘ pt k) (pr k L))

/-- Pull a sheaf to the prescribed model over the larger field. -/
def change : WeilSheaf k 2 X ⥤ WeilSheaf L 2 X' :=
  transport (geometricFiberBaseChangeIso s) r
    (geometricFiberBaseChangeIso_hom_comp_geometricGaloisFrobenius s r
      Module.natCard_eq_pow_finrank)

theorem lisse {F : WeilSheaf k 2 X} (h : F.IsLisse) : ((change s).obj F).IsLisse :=
  h.transport

theorem geom {F : WeilSheaf k 2 X} (h : F.IsGeometricallyIrreducible) :
    ((change s).obj F).IsGeometricallyIrreducible :=
  (show ProEtale.IsIrreducibleAdicLocalSystem F.obj.carrier from h).adicLowerStar_of_iso
    (geometricFiberBaseChangeIso s)

omit [Finite k] [Fact (ringChar k ≠ 2)] [Fact (ringChar L ≠ 2)] in
include s in
theorem degree {x : X.finitePoints} {y : X'.finitePoints} (h : g.base y.val = x.val) :
    (p).degreeOver x.val ∣ r * (p').degreeOver y.val := by
  have e := Scheme.Hom.degreeOver_dvd_degreeOver_comp g p y.property
  rw [Scheme.Hom.degreeOver_eq_finrank_mul_degreeOver _ _ s.w.symm y.property, h] at e
  exact e

theorem charpoly (F : WeilSheaf k 2 X) {x : X.finitePoints} {y : X'.finitePoints}
    (h : g.base y.val = x.val) :
    (((change s).obj F).stalk y).frobeniusEnd.charpoly =
      ((F.stalk x).frobeniusEnd ^ (r * (p').degreeOver y.val / (p).degreeOver x.val)).charpoly := by
  let θ := geometricFiberBaseChangeIso s
  have hθ := geometricFiberBaseChangeIso_hom_comp_geometricGaloisFrobenius s r
    Module.natCard_eq_pow_finrank
  let Θ := specAlgHomAlgebraicClosureIso (algebraicClosureAlgEquiv k L).symm.toAlgHom
  let t' := (p').geometricFiberPointOfFinitePoint y
  let t := Θ.inv ≫ t' ≫ θ.inv
  have hsq : Θ.hom ≫ t = t' ≫ θ.inv := Iso.hom_inv_id_assoc _ _
  have ht' := geometricFiberPointOfFinitePoint_comp_geometricGaloisFrobenius_pow p' y
  have ht := comp_geometricGaloisFrobenius_pow_mul_of_comp_eq _
    (symm_hom_comp_geometricGaloisFrobenius_pow hθ) rfl
    (algebraicClosureAlgEquiv k L).symm.toAlgHom hsq.symm ht'
  have hΘ := specGeometricFrobenius_pow_hom_comp_spec_map_algHom
    (algebraicClosureAlgEquiv k L).symm.toAlgHom ((p').degreeOver y.val)
  obtain ⟨e⟩ := nonempty_equiv_stalkAt_transport hθ Module.finrank_pos F _ hsq hΘ ht' ht
  have hb₀ := geometricFiberPointOfFinitePoint_comp_geometricFiberProj_base p x
  have hb : ((p).geometricFiberPointOfFinitePoint x ≫ (p).geometricFiberProj).base
      (IsLocalRing.closedPoint _) = (t ≫ (p).geometricFiberProj).base
        (IsLocalRing.closedPoint _) := by
    have hp : θ.inv ≫ (p).geometricFiberProj = (p').geometricFiberProj ≫ g :=
      geometricFiberBaseChangeInv_comp_geometricFiberProj s
    rw [hb₀, ← h, show t = Θ.inv ≫ t' ≫ θ.inv from rfl,
      Category.assoc, Category.assoc, hp, ← Category.assoc t']
    exact congrArg g.base
      ((geometricFiberPointOfFinitePoint_comp_geometricFiberProj_base p' y).symm.trans
        (congrArg (t' ≫ (p').geometricFiberProj).base
          (Subsingleton.elim _ (Θ.inv (IsLocalRing.closedPoint _)))))
  exact e.charpoly_frobeniusEnd.trans (F.charpoly_frobeniusEnd_stalkAt_of_dvd _ _ hb
    (hb₀ ▸ x.property) (degree s h)
    (geometricFiberPointOfFinitePoint_comp_geometricGaloisFrobenius_pow p x) ht)

theorem pure {F : WeilSheaf k 2 X} {ι : E →+* ℂ} {w : ℝ}
    (hw : F.IsPunctuallyPureOfWeight ι w) :
    ((change s).obj F).IsPunctuallyPureOfWeight ι w := by
  intro y
  let x : X.finitePoints := ⟨_, Scheme.Hom.map_mem_finitePoints g y.property⟩
  have hd := degree s (x := x) (y := y) rfl
  have hpos : 0 < r * (p').degreeOver y.val / (p).degreeOver x.val :=
    Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos Module.finrank_pos
      (Nat.pos_of_ne_zero (Scheme.Hom.degreeOver_ne_zero _ y.property))) hd)
      (Nat.pos_of_ne_zero (Scheme.Hom.degreeOver_ne_zero _ x.property))
  have key := (hw x).of_charpoly_eq_pow hpos (charpoly s F (x := x) (y := y) rfl)
  rw [Scheme.Hom.residueCard, ← pow_mul, Nat.mul_div_cancel' hd, pow_mul,
    ← Module.natCard_eq_pow_finrank] at key
  exact key

theorem trace_power (F : WeilSheaf k 2 X) {x : X.finitePoints} {y : X'.finitePoints}
    (h : g.base y.val = x.val) (n : ℕ) :
    tr (((change s).obj F).stalk y) n =
      tr (F.stalk x) (r * (p').degreeOver y.val / (p).degreeOver x.val * n) := by
  rw [tr, tr, pow_mul, LinearMap.trace_pow_eq_sum_pow_roots_charpoly,
    LinearMap.trace_pow_eq_sum_pow_roots_charpoly, charpoly s F h]

theorem trace (F : WeilSheaf k 2 X) {n : ℕ}
    (z : (p').fieldPoints (galoisExtension L n))
    (t : (p).fieldPoints (galoisExtension k (r * n)))
    (h : g.base (finitePointOfFieldPoint z).val = (finitePointOfFieldPoint t).val) :
    ((change s).obj F).traceFunction n z = F.traceFunction (r * n) t := by
  have hd := degree s h
  have he := degreeOver_finitePointOfFieldPoint_dvd z
  rw [traceFunction_eq_trace, traceFunction_eq_trace]
  refine (trace_power s F h _).trans ?_
  rw [mul_comm (_ / _), ← Nat.mul_div_assoc _ hd, mul_comm (n / _), mul_assoc,
    Nat.mul_div_cancel' he]

theorem rank (F : WeilSheaf k 2 X) {x : X.finitePoints} {y : X'.finitePoints}
    (h : g.base y.val = x.val) :
    Module.finrank E (((change s).obj F).stalk y).carrier =
      Module.finrank E (F.stalk x).carrier := by
  have he := trace_power s F h 0
  simpa [tr] using he

section Image

variable {Z Z' : Scheme} [Z.Over (Spec (.of k))] [Z'.Over (Spec (.of L))]
  {f : Z' ⟶ Z} (t : IsPullback f (Z' ↘ pt L) (Z ↘ pt k) (pr k L))
  (j : X ⟶ Z) (j' : X' ⟶ Z') [j.IsOver (pt k)] [j'.IsOver (pt L)]
  [LocallyOfFiniteType (Z ↘ pt k)] [LocallyOfFiniteType (Z' ↘ pt L)]
  [IsOpenImmersion j] [IsOpenImmersion j'] [QuasiCompact j] [QuasiCompact j']

theorem image (h : j' ≫ f = g ≫ j) (F : WeilSheaf k 2 X) :
    Nonempty ((directImage j').obj ((change s).obj F) ≅
      (change t).obj ((directImage j).obj F)) := by
  have hs := geometricFiberBaseChangeIso_hom_comp_geometricFiberMap s t
    (φ := j) (comp_over j _) (φ' := j') (comp_over j' _) h
  let d := ProEtaleWeilSheaf.transportLowerStarIso (l := 2)
    (geometricFiberBaseChangeIso s) r
    (geometricFiberBaseChangeIso_hom_comp_geometricGaloisFrobenius s r
      Module.natCard_eq_pow_finrank)
    (geometricFiberBaseChangeIso t)
    (geometricFiberBaseChangeIso_hom_comp_geometricGaloisFrobenius t r
      Module.natCard_eq_pow_finrank) j j' hs
  exact ⟨ObjectProperty.isoMk _ (d.app F.obj)⟩

end Image

end

end Paley.Arithmetic.MellinByConference.Curve.Extension
