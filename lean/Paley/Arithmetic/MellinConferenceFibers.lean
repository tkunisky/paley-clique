/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceWeights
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
import all Paley.Arithmetic.MellinConferenceGerms
import all Paley.Arithmetic.MellinConferenceSplitting
import Mathlib.Tactic

/-!
Signed sums above a closed point of the punctured line.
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

/-- Projection of a rational point of the larger affine line. -/
def under (k : Type) [Field k] [Fintype k] {L : Type} [Field L] [Fintype L] [Algebra k L]
    (t : L) : (Y k).finitePoints :=
  ⟨_, map_mem_finitePoints (proj k L) (linePoint t).property⟩

def fullAt (D : W k) (x : (Y k).finitePoints) : Prop :=
  Module.finrank E (D.directImage.stalk x).carrier = rk D

theorem full_open (D : W k) (x : (Y k).finitePoints) (hx : x.val ∈ Set.range D.j) :
    fullAt D x :=
  NecklaceLocalFourier.rank_on_open D _ hx (basePoint D)

omit [Fact (ringChar k ≠ 2)] [Fact (ringChar L ≠ 2)] in
theorem point_under {m n : ℕ} (w : Levels k L m n) (x : A k m) (t : L)
    (e : w.e x = algebraMap L _ t) :
    finitePointOfFieldPoint ((AffineSpace.fieldPointsEquiv k _).symm x) = under k t := by
  have he := w.point x
  rw [e, NecklaceSealing.point_eq t] at he
  exact Subtype.ext he.symm

private lemma deficit (l : List (W L)) (t : L) :
    (pool l (fun G ↦ oppositeRoots G t)).card +
      (l.map fun G ↦ lineRank G t).sum ≤ (l.map rk).sum := by
  induction l with
  | nil => simp
  | cons G l ih =>
    simp only [pool_cons, Multiset.card_add, opposite_card, List.map_cons, List.sum_cons]
    have := lineRank_opposite G t
    omega

namespace Expansion

variable (e : Expansion ι L D)
include e

theorem roots_here (c : Chart L D) (t : L) :
    rootsOf (stalkAt c.datum t) = pool e.terms (fun G ↦ rootsOf (stalkAt G t)) := by
  apply psum_ext (roots_nonzero _) (zero_not_pool _ _ fun _ _ ↦ roots_nonzero _)
  intro n hn
  obtain ⟨w⟩ := levels k L hn rfl
  let x := w.e.symm (algebraMap L _ t)
  have he := (c.values_eq w x).trans (e.trace w x)
  have hx : w.e x = algebraMap L _ t := w.e.apply_symm_apply _
  simp only [hx, rational] at he
  rw [psum_pool, psum_roots]
  simpa only [psum_roots] using he

theorem rank_here (t : L) :
    Module.finrank E (D.directImage.stalk (under k t)).carrier =
      (e.terms.map fun G ↦ lineRank G t).sum := by
  obtain ⟨c⟩ := exists_chart L D
  rw [← c.rank_stalk (linePoint t) (under k t) rfl, ← NecklaceTwistedOrigin.roots_card]
  change (rootsOf (stalkAt c.datum t)).card = _
  rw [e.roots_here c, card_pool]
  apply sum_congr
  intro G _
  exact NecklaceTwistedOrigin.roots_card _

theorem full_here (t : L) (hx : fullAt D (under k t)) :
    pool e.terms (fun G ↦ oppositeRoots G t) = 0 := by
  have hd := deficit e.terms t
  rw [← e.rank, ← e.rank_here, show Module.finrank E _ = _ from hx] at hd
  rw [← Multiset.card_eq_zero]
  omega

theorem signed_here (hq : Fintype.card k % 4 = 1) (hd : SimplePure ι D) (hm : Marked D)
    {t : L} (ht : t ≠ 0) :
    let r := moving ι t (pool e.terms (fun G ↦ oppositeRoots G t))
    SmallRoots ι r ∧ ∃ s, UnitRoots ι s ∧ ∀ {m n : ℕ} (w : Levels k L m n), n ≠ 0 →
      ∀ x, w.e x = algebraMap L _ t → signed ι D m x = psum s n + psum r n := by
  have hq' : Fintype.card L % 4 = 1 := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := k),
      Nat.card_eq_fintype_card, Nat.pow_mod, hq, one_pow]
    decide
  obtain ⟨hr, s, hu, he⟩ := signed_list hq' e.terms e.simple
    (fun _ hG ↦ e.marked hm hG) ht
  obtain ⟨a, _, _, _, _, ha, _⟩ := hm.protected
  refine ⟨hr, s, hu, fun w hn x hx ↦ ?_⟩
  rw [e.convolution hd ha w hn x, hx]
  exact he _ hn

end Expansion

/-- A pointwise description over all field extensions of the point. -/
structure Fiber (ι : E →+* ℂ) (D : W k) {m : ℕ} (x : A k m) where
  top : Multiset E
  rest : Multiset E
  pure : UnitRoots ι top
  small : SmallRoots ι rest
  regular : fullAt D (locus x) → rest = 0
  first : signed ι D m x = psum top 1 + psum rest 1
  powers : ∀ n : ℕ, n ≠ 0 → ∃ y : A k (m * n), y ≠ 0 ∧ locus y = locus x ∧
    signed ι D (m * n) y = psum top n + psum rest n

theorem fiber (hq : Fintype.card k % 4 = 1) (hd : SimplePure ι D) (hm : Marked D)
    {m : ℕ} (hdm : m ≠ 0) {x : A k m} (hx : x ≠ 0) :
    Nonempty (Fiber ι D x) := by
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
  obtain ⟨hs, u, hu, hv⟩ := e.signed_here hq hd hm hz
  have hp : locus x = under k t := point_under w x t ht.symm
  refine ⟨u, _, hu, hs, ?_, hv w one_ne_zero x ht.symm, fun n hn ↦ ?_⟩
  · intro h
    rw [hp] at h
    rw [e.full_here t h, moving_zero]
  obtain ⟨v⟩ := levels k M hn (show m * n = _ from by rw [hr])
  let y := v.e.symm (algebraMap M _ t)
  have he : v.e y = algebraMap M _ t := v.e.apply_symm_apply _
  refine ⟨y, ?_, (point_under v y t he).trans hp.symm, hv v hn y he⟩
  intro h
  rw [h, map_zero] at he
  exact hz ((algebraMap M _).injective (he.symm.trans (map_zero _).symm))

end

end Paley.Arithmetic.MellinByConference.Curve.Splitting
