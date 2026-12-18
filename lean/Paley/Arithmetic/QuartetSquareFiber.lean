/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareChange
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
The spectrum of the centered-square sum at an arbitrary closed point.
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

variable {k L : Type} [Field k] [Field L] [Algebra k L] [Fintype k] [Fintype L]
  [Fact (ringChar k ≠ 2)] [Fact (ringChar L ≠ 2)]

attribute [local instance] extensionFintype extensionDecidableEq

open Limits
local notation:max "proj" k:max L:max => AffineSpace.map PUnit (pr k L)
local notation:max "Y" k:max => affineLine k
local notation:max "W" k:max => LisseOnDenseOpen k 2
local notation:max "A" k:max n:max => galoisExtension k n

variable {D : LisseOnDenseOpen k 2} {ι : E →+* ℂ}

open Extension TameCurveBound

local notation "d" => Module.finrank k L
local notation "b" => (halfTwist k 2 ι : E)
local notation "b'" => (halfTwist L 2 ι : E)

open LegendreSecondMoment Convolution.Vertex.QuartetSquare

namespace Expansion

variable (e : Expansion ι L D)
include e

theorem square_here (hq : Fintype.card k % 4 = 1) (hd : SimplePure ι D) (hm : Marked D)
    {t : L} (ht : t ≠ 0) :
    let r := slight L ι (pool e.terms (fun G ↦ rootsOf (stalkAt G t)))
    SmallRoots ι r ∧ ∃ s, UnitRoots ι s ∧ ∀ {m n : ℕ} (w : Levels k L m n), n ≠ 0 →
      ∀ x, w.e x = algebraMap L _ t → signedSquare ι D m x = psum s n + psum r n := by
  have hq' : Fintype.card L % 4 = 1 := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := k),
      Nat.card_eq_fintype_card, Nat.pow_mod, hq, one_pow]
    decide
  obtain ⟨hr, s, hu, he⟩ := values_list hq' e.terms e.simple
    (fun _ hG ↦ e.marked hm hG) ht
  obtain ⟨a, _, _, _, _, ha, _⟩ := hm.protected
  refine ⟨hr, s, hu, fun w hn x hx ↦ ?_⟩
  rw [e.square_action hd ha w x, hx]
  exact he _ hn

end Expansion

/-- A pointwise description over all field extensions of the point. -/
structure SquareFiber (ι : E →+* ℂ) (D : W k) {m : ℕ} (x : A k m) where
  top : Multiset E
  rest : Multiset E
  pure : UnitRoots ι top
  small : SmallRoots ι rest
  regular : fullAt D (locus x) → rest = 0
  first : signedSquare ι D m x = psum top 1 + psum rest 1
  powers : ∀ n : ℕ, n ≠ 0 → ∃ y : A k (m * n), y ≠ 0 ∧ locus y = locus x ∧
    signedSquare ι D (m * n) y = psum top n + psum rest n

theorem square_fiber (hq : Fintype.card k % 4 = 1) (hd : SimplePure ι D) (hm : Marked D)
    {m : ℕ} (hdm : m ≠ 0) {x : A k m} (hx : x ≠ 0) :
    Nonempty (SquareFiber ι D x) := by
  let M := A k m
  have hr : Module.finrank k M = m := finrank_galoisExtension k m hdm
  have : Fact (ringChar M ≠ 2) := ⟨by rw [← Algebra.ringChar_eq k]; exact Fact.out⟩
  obtain ⟨e⟩ := any_field M hd
  obtain ⟨w⟩ := levels k M one_ne_zero (show m = _ from by rw [hr, mul_one])
  obtain ⟨t, ht⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
    (finrank_galoisExtension M 1 one_ne_zero)).2 (w.e x)
  have hz : t ≠ 0 := by
    intro h
    rw [h, map_zero] at ht
    exact hx (w.e.injective (ht.symm.trans (map_zero _).symm))
  obtain ⟨hs, u, hu, hv⟩ := e.square_here hq hd hm hz
  have hp : locus x = under k t := point_under w x t ht.symm
  refine ⟨u, _, hu, hs, ?_, hv w one_ne_zero x ht.symm, fun n hn ↦ ?_⟩
  · intro h
    rw [hp] at h
    refine slight_of_full (larger_mod_four M hq) _ e.simple (fun _ hG ↦ e.marked hm hG) _ ?_
    rw [← e.rank, ← e.rank_here]
    exact h
  obtain ⟨v⟩ := levels k M hn (show m * n = _ from by rw [hr])
  let y := v.e.symm (algebraMap M _ t)
  have he : v.e y = algebraMap M _ t := v.e.apply_symm_apply _
  refine ⟨y, ?_, (point_under v y t he).trans hp.symm, hv v hn y he⟩
  intro h
  rw [h, map_zero] at he
  exact hz ((algebraMap M _).injective (he.symm.trans (map_zero _).symm))

end

end Paley.Arithmetic.MellinByConference.Curve.Splitting
