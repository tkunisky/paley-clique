/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceTransport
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
Changing the ground field on the affine line

Compare points using a specified isomorphism of the two towers.
The immersion over the new line is chosen by pullback.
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

open Limits
local notation:max "proj" k:max L:max => AffineSpace.map PUnit (pr k L)
local notation:max "Y" k:max => affineLine k
local notation:max "W" k:max => LisseOnDenseOpen k 2
local notation:max "A" k:max n:max => galoisExtension k n

variable {D : LisseOnDenseOpen k 2} {ι : E →+* ℂ}

omit [Finite k] [Finite L] [Fact (ringChar k ≠ 2)] [Fact (ringChar L ≠ 2)] in
theorem line_square (k L : Type) [Field k] [Field L] [Algebra k L] :
    IsPullback (proj k L) (Y L ↘ pt L) (Y k ↘ pt k) (pr k L) :=
  AffineSpace.isPullback_map _

/-- An open chart over the larger field. -/
structure Chart (L : Type) [Field L] [Algebra k L] (D : W k) where
  U : Scheme
  [overBase : U.Over (pt L)]
  j : U ⟶ Y L
  [isOver : j.IsOver (pt L)]
  [imm : IsOpenImmersion j]
  [qc : QuasiCompact j]
  [dom : IsDominant j]
  f : U ⟶ D.U
  square : IsPullback f (U ↘ pt L) (D.U ↘ pt k) (pr k L)
  comp : j ≫ proj k L = f ≫ D.j

attribute [instance] Chart.overBase Chart.isOver Chart.imm Chart.qc Chart.dom

omit [Finite L] [Fact (ringChar L ≠ 2)] in
theorem exists_chart (L : Type) [Field L] [Algebra k L] (D : W k) :
    Nonempty (Chart L D) := by
  let X := pullback D.j (proj k L)
  let i : X ⟶ Y L := pullback.snd _ _
  let f : X ⟶ D.U := pullback.fst _ _
  let : X.Over (pt L) := ⟨i ≫ Y L ↘ pt L⟩
  have : i.IsOver (pt L) := ⟨rfl⟩
  have h : IsPullback f i D.j (proj k L) := IsPullback.of_hasPullback _ _
  have hs : IsPullback f (X ↘ pt L) (D.U ↘ pt k) (pr k L) := by
    have hh := h.paste_vert (line_square k L)
    rw [comp_over D.j] at hh
    exact hh
  have : Surjective (pr k L) :=
    ⟨fun _ ↦ ⟨IsLocalRing.closedPoint _, Subsingleton.elim _ _⟩⟩
  have : Surjective f := MorphismProperty.of_isPullback hs.flip ‹_›
  have : Nonempty X := (Set.range_nonempty D.j.base).elim fun _ hx ↦ by
    obtain ⟨y, _⟩ := hx
    exact ⟨(f.surjective y).choose⟩
  have : IsDominant i := ⟨i.isOpenMap.isOpen_range.dense (Set.range_nonempty _)⟩
  exact ⟨{U := X, j := i, f := f, square := hs, comp := h.w.symm}⟩

variable (c : Chart L D)

namespace Chart

def datum : W L where
  U := c.U
  j := c.j
  sheaf := (change c.square).obj D.sheaf
  lisse := lisse _ D.lisse

theorem pure_on_chart (h : D.sheaf.IsPunctuallyPureOfWeight ι 0) :
    c.datum.sheaf.IsPunctuallyPureOfWeight ι 0 :=
  Extension.pure _ h

theorem geometric (h : D.sheaf.IsGeometricallyIrreducible) :
    c.datum.sheaf.IsGeometricallyIrreducible :=
  Extension.geom _ h

theorem image_iso :
    Nonempty (c.datum.directImage ≅ (change (line_square k L)).obj D.directImage) :=
  Extension.image c.square (line_square k L) D.j c.j c.comp D.sheaf

theorem rank_eq : rk c.datum = rk D := by
  let y : c.U.finitePoints := basePoint c.datum
  let x : D.U.finitePoints := ⟨_, Scheme.Hom.map_mem_finitePoints c.f y.property⟩
  rw [rk_eq D x]
  exact Extension.rank c.square D.sheaf (x := x) (y := y) rfl

theorem rank_stalk (y : (Y L).finitePoints) (x : (Y k).finitePoints)
    (h : (proj k L).base y.val = x.val) :
    Module.finrank E (c.datum.directImage.stalk y).carrier =
      Module.finrank E (D.directImage.stalk x).carrier :=
  (nonempty_equiv_stalk_of_iso c.image_iso.some y).some.toLinearEquiv.finrank_eq.trans
    (Extension.rank (line_square k L) D.directImage h)

end Chart

/-- A compatible pair of levels in the two towers of finite fields. -/
structure Levels (k L : Type) [Field k] [Field L] [Algebra k L] [Finite k] [Finite L]
    (m n : ℕ) where
  size : m = Module.finrank k L * n
  e : A k m ≃+* A L n
  base (x : k) : e (algebraMap k _ x) = algebraMap L _ (algebraMap k L x)

variable {m n : ℕ}

omit [Fact (ringChar k ≠ 2)] [Fact (ringChar L ≠ 2)] in
theorem Levels.point (w : Levels k L m n) (x : A k m) :
    (proj k L).base
      (finitePointOfFieldPoint ((AffineSpace.fieldPointsEquiv L _).symm (w.e x))).val =
      (finitePointOfFieldPoint ((AffineSpace.fieldPointsEquiv k _).symm x)).val := by
  let z := (AffineSpace.fieldPointsEquiv L _).symm (w.e x)
  let t := Spec.map (CommRingCat.ofHom w.e.symm.toRingHom)
  have he : w.e.symm.toRingHom.comp ((algebraMap L (A L n)).comp (algebraMap k L)) =
      algebraMap k (A k m) := RingHom.ext fun a ↦ w.e.symm_apply_eq.mpr (w.base a).symm
  let y : (Y k ↘ pt k).fieldPoints (A k m) :=
    ⟨t ≫ z.val ≫ proj k L, by
      rw [Category.assoc, Category.assoc, (line_square k L).w, ← Category.assoc z.val,
        z.property]
      unfold t
      rw [← Spec.map_comp, ← Spec.map_comp]
      exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) he⟩
  have hy : AffineSpace.fieldPointsEquiv k _ y = x := by
    have hz : AffineSpace.fieldPointsEquiv L _ z = w.e x := Equiv.apply_symm_apply _ _
    conv_rhs => rw [← w.e.symm_apply_apply x, ← hz]
    rw [AffineSpace.fieldPointsEquiv_apply, AffineSpace.fieldPointsEquiv_apply]
    change (Scheme.ΓSpecIso _).hom.hom ((t ≫ z.val ≫ proj k L).appTop _) = _
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, AffineSpace.map_appTop_coord]
    unfold t
    rw [← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality, CommRingCat.comp_apply]
    rfl
  have hx : (AffineSpace.fieldPointsEquiv k _).symm x = y := (Equiv.symm_apply_eq _).mpr hy.symm
  rw [hx]
  exact congrArg (fun b ↦ (proj k L).base (z.val.base b))
    (Subsingleton.elim (IsLocalRing.closedPoint (A L n)) (t.base (IsLocalRing.closedPoint _)))

theorem Chart.values_eq (w : Levels k L m n) (x : A k m) :
    values c.datum n (w.e x) = values D m x := by
  rw [values, affineLineTraceFunction, traceFunction_eq_of_iso c.image_iso.some]
  have hx := w.point x
  generalize hz : w.e x = z at hx ⊢
  obtain ⟨rfl, _⟩ := w
  exact Extension.trace (line_square k L) D.directImage _ _ hx

omit [Fact (ringChar k ≠ 2)] [Fact (ringChar L ≠ 2)] in
theorem levels (k L : Type) [Field k] [Field L] [Algebra k L] [Finite k] [Finite L]
    {m n : ℕ} (hn : n ≠ 0) (hm : m = Module.finrank k L * n) :
    Nonempty (Levels k L m n) := by
  let := Algebra.compHom (A L n) (algebraMap k L)
  have : IsScalarTower k L (A L n) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hm' : m ≠ 0 := hm.symm ▸ mul_ne_zero Module.finrank_pos.ne' hn
  obtain ⟨φ⟩ := nonempty_algHom_of_finrank_dvd (F := k) (K := A k m) (L := A L n)
    (by rw [← Module.finrank_mul_finrank k L (A L n),
      finrank_galoisExtension _ _ hn, finrank_galoisExtension _ _ hm', hm])
  have hb : Function.Bijective φ := by
    refine (Fintype.bijective_iff_injective_and_card φ).mpr ⟨φ.injective, ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      nat_card_galoisExtension k _ hm', nat_card_galoisExtension _ _ hn,
      hm, pow_mul, ← Module.natCard_eq_pow_finrank]
  exact ⟨hm, (AlgEquiv.ofBijective φ hb).toRingEquiv, φ.commutes⟩

omit [Fact (ringChar k ≠ 2)] [Fact (ringChar L ≠ 2)] in
theorem project_rational (k L : Type) [Field k] [Field L] [Algebra k L]
    [Fintype k] [Fintype L] (a : k) :
    (proj k L).base (linePoint (algebraMap k L a)).val = (linePoint a).val := by
  obtain ⟨w⟩ := levels k L one_ne_zero rfl
  have h := w.point (algebraMap k _ a)
  rw [w.base, NecklaceSealing.point_eq a] at h
  exact h

theorem Chart.mark {k L : Type} [Field k] [Field L] [Algebra k L] [Fintype k] [Fintype L]
    [Fact (ringChar k ≠ 2)] [Fact (ringChar L ≠ 2)] {D : W k} (c : Chart L D) (a : k) :
    lineRank c.datum (algebraMap k L a) = lineRank D a :=
  c.rank_stalk _ _ (project_rational k L a)

theorem Chart.drop {k L : Type} [Field k] [Field L] [Algebra k L] [Fintype k] [Fintype L]
    [Fact (ringChar k ≠ 2)] [Fact (ringChar L ≠ 2)] {D : W k} (c : Chart L D) {a : k}
    (h : Drop D a) : Drop c.datum (algebraMap k L a) := by
  rwa [Drop, c.mark, c.rank_eq]

theorem Chart.two {k L : Type} [Field k] [Field L] [Algebra k L] [Fintype k] [Fintype L]
    [Fact (ringChar k ≠ 2)] [Fact (ringChar L ≠ 2)] {D : W k} (c : Chart L D) (h : Two D) :
    Two c.datum := by
  obtain ⟨x, y, hxy, hx, hy⟩ := h
  exact ⟨_, _, (algebraMap k L).injective.ne hxy, c.drop hx, c.drop hy⟩

end

end Paley.Arithmetic.MellinByConference.Curve.Extension
