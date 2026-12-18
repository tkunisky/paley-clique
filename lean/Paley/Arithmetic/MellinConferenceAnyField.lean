/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceDescent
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
Split into arithmetic simple traces over any chosen extension.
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

section Minimum

variable [LocallyOfFiniteType (X' ↘ Spec (.of L))]
  [IrreducibleSpace (X' ↘ Spec (.of L)).geometricFiber]

local notation "W" => WeilSheaf L 2 X'

omit [LocallyOfFiniteType (X' ↘ Spec (.of L))] in
theorem rank_ne_zero {G : W} (hG : G.IsLisse) (y : X'.finitePoints) :
    Module.finrank E (G.stalk y).carrier ≠ 0 ↔ ¬IsZero G :=
  (isZero_iff_isZero_carrier.trans
    ((show IsAdicLisseSheaf G.obj.carrier from hG).isZero_iff_finrank_geometricStalkFunctor_eq_zero
      ((p').geometricFiberPointOfFinitePoint y))).symm.not

theorem least {H : W} (hH : H.IsLisse) (h0 : ¬IsZero H) (y : X'.finitePoints) :
    ∃ (A : W) (i : A ⟶ H), Mono i ∧ A.IsLisse ∧ ¬IsZero A ∧
      ∀ (G : W) (j : G ⟶ H), Mono j → G.IsLisse →
        Module.finrank E (G.stalk y).carrier = Module.finrank E (A.stalk y).carrier →
          G.IsIrreducibleLisse := by
  classical
  let B : Set ℕ := {n | ∃ (A : W) (i : A ⟶ H), Mono i ∧ A.IsLisse ∧ ¬IsZero A ∧
    Module.finrank E (A.stalk y).carrier = n}
  have hb : B.Nonempty := ⟨_, H, 𝟙 H, inferInstance, hH, h0, rfl⟩
  obtain ⟨A, i, hi, hA, ha, hr⟩ := Nat.sInf_mem hb
  refine ⟨A, i, hi, hA, ha, ?_⟩
  intro G j hj hl he
  have hn := (rank_ne_zero hA y).mpr ha
  rw [← he] at hn
  refine ⟨hl, (rank_ne_zero hl y).mp hn, ?_⟩
  intro U f hf hu
  by_cases hz : IsZero U
  · exact Or.inl hz
  have hc : sInf B ≤ Module.finrank E (U.stalk y).carrier :=
    Nat.sInf_le (s := B) ⟨U, f ≫ j, inferInstance, hu, hz, rfl⟩
  have ht : Module.finrank E (G.stalk y).carrier ≤ Module.finrank E (U.stalk y).carrier :=
    (he.trans hr).le.trans hc
  have hf' : Mono f.hom.hom.f := (carrierFunctor L 2 X').map_mono f
  have hu' : IsAdicLisseSheaf U.obj.carrier := hu
  have hl' : IsAdicLisseSheaf G.obj.carrier := hl
  let t := (p').geometricFiberPointOfFinitePoint y
  have : IsIso f.hom.hom.f := hu'.isIso_of_mono_of_finrank_eq hl' f.hom.hom.f t
    (le_antisymm (finrank_geometricStalkFunctor_le_of_mono hl' f.hom.hom.f t) ht)
  exact Or.inr (WeilSheaf.isIso_of_isIso_hom_hom_f f)

end Minimum

variable (s : IsPullback g (X' ↘ pt L) (X ↘ pt k) (pr k L))

theorem nonzero (h : ¬IsZero F) : ¬IsZero ((change s).obj F) := by
  let H := adicLowerStarEquivalence 2 (geometricFiberBaseChangeIso s)
  intro hz
  apply h
  apply isZero_iff_isZero_carrier.mpr
  have h0 : IsZero (H.functor.obj F.obj.carrier) := isZero_iff_isZero_carrier.mp hz
  exact (H.inverse.map_isZero h0).of_iso (H.unitIso.app _)

theorem ready [LocallyOfFiniteType (X' ↘ Spec (.of L))]
    [IrreducibleSpace (X' ↘ Spec (.of L)).geometricFiber]
    [IrreducibleSpace (X ↘ Spec (.of k)).geometricFiber]
    (h : F.IsIrreducibleLisse) (y : X'.finitePoints) :
    ∃ o : Orbit F, o.period = d ∧ Ready s o := by
  obtain ⟨A, i, hi, hl, h0, hmin⟩ := least (lisse s h.1) (nonzero s h.2.1) y
  obtain ⟨o, ho, hm⟩ := orbit_from_subsheaf s hl h0 i
  refine ⟨o, ho, ?_⟩
  intro G hg
  obtain ⟨j, hj⟩ := hg.mono
  exact hmin G j hj hg.lisse (Member.generic s hg hm y)

/-- The arithmetic expansion requires no divisibility condition on the field degree. -/
theorem any_field {k : Type} [Field k] [Fintype k] [Fact (ringChar k ≠ 2)]
    (L : Type) [Field L] [Fintype L] [Algebra k L] [Fact (ringChar L ≠ 2)]
    {D : LisseOnDenseOpen k 2} {ι : E →+* ℂ} (hd : SimplePure ι D) :
    Nonempty (Expansion ι L D) := by
  obtain ⟨c⟩ := exists_chart L D
  have := D.irreducibleSpace_geometricFiber
  have : IrreducibleSpace (c.U ↘ Spec (.of L)).geometricFiber :=
    c.datum.irreducibleSpace_geometricFiber
  have : LocallyOfFiniteType (c.U ↘ Spec (.of L)) := by
    rw [← comp_over c.j (Spec (.of L))]
    infer_instance
  obtain ⟨o, ho, hs⟩ := ready c.square hd.simple (basePoint c.datum)
  exact ⟨(expand_with c o hd (dvd_of_eq ho) hs).choose⟩

end

end Paley.Arithmetic.MellinByConference.Curve.Splitting
