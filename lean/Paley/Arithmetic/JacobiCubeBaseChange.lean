/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeChange
public import Paley.Arithmetic.JacobiCubeRoots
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
# Transporting the endpoint correction to an extension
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

open LegendreSecondMoment

omit [Fact (ringChar k ≠ 2)] [Fact (ringChar L ≠ 2)] in
theorem cube_dilate (k L : Type) [Field k] [Field L] [Fintype k] [Fintype L]
    [Algebra k L] (ι : E →+* ℂ) (s : Multiset E) :
    (cubeExtraRoots k ι s).map (· ^ Module.finrank k L) =
      cubeExtraRoots L ι (s.map (· ^ Module.finrank k L)) := by
  have hm (a : E) (s : Multiset E) :
      (s.map (a * ·)).map (· ^ Module.finrank k L) =
        (s.map (· ^ Module.finrank k L)).map (a ^ Module.finrank k L * ·) := by
    simp only [Multiset.map_map, Function.comp_def, mul_pow]
  have hd : Module.finrank k L ≠ 0 := Module.finrank_pos.ne'
  rw [cubeExtraRoots, cubeExtraRoots, Multiset.map_add, Multiset.map_add, hm, hm,
    ← lower_power _ hd, ← lower_power _ hd, hm, extension_half k L ι, inv_pow, pow_right_comm,
    ← lower_power _ hd]

omit [Fact (ringChar L ≠ 2)] [Fact (ringChar k ≠ 2)] [Algebra k L] in
theorem cube_pool {I : Type*} (l : List I) (f : I → Multiset E) :
    cubeExtraRoots L ι (pool l f) = pool l (fun i ↦ cubeExtraRoots L ι (f i)) := by
  induction l with
  | nil => simp [cubeExtraRoots, lower]
  | cons i l ih =>
    rw [pool_cons, pool_cons, ← ih]
    simp only [cubeExtraRoots, lower_sum, Multiset.map_add]
    abel

namespace Expansion

variable (e : Expansion ι L D)
include e

theorem cubic_ends (hd : SimplePure ι D) {a : k} (hx : Drop D a)
    {m n : ℕ} (w : Levels k L m n) :
    cubeEnds ι D m = (e.terms.map fun G ↦ cubeEnds ι G n).sum := by
  have hi := e.infinity hd hx
  have hz := e.stalk 0
  simp only [map_zero] at hz
  have hu := power_pool e.terms (atInfinity D) atInfinity («d» := d) (fun n _ ↦ hi n)
  have hv := power_pool e.terms (stalkAt D 0) (fun G ↦ stalkAt G 0) hz
  rw [w.size, cubeEnds, ← psum_dilate, ← psum_dilate, cube_dilate k L, cube_dilate k L,
    hu, hv, cube_pool, cube_pool, psum_pool, psum_pool]
  simp only [cubeEnds, sum_add]

theorem cubic_action (hd : SimplePure ι D) {a : k} (hx : Drop D a)
    {m n : ℕ} (w : Levels k L m n) (x : A k m) :
    signedCube ι D m x = (e.terms.map fun G ↦ signedCube ι G n (w.e x)).sum := by
  have hm := raw_change w ι (values D m) (fun y ↦ (e.terms.map fun G ↦ values G n y).sum)
    (e.trace w) x
  have hb : (halfTwist k 2 ι : E) ^ m = (halfTwist L 2 ι : E) ^ n := by
    rw [extension_half k L ι, ← pow_mul, w.size]
  rw [signedCube, cubeAct, hm, e.cubic_ends hd hx w, raw_sum, hb, e.trace w]
  have hn (f : W L → E) : (e.terms.map fun G ↦ -f G).sum = -(e.terms.map f).sum := by
    simpa only [neg_one_mul] using (sum_scale e.terms (-1) f)
  simp only [signedCube, cubeAct, sub_eq_add_neg, sum_add, hn, sum_scale]

end Expansion

omit [Fact (ringChar k ≠ 2)] [Fact (ringChar L ≠ 2)] in
theorem larger_mod_four (L : Type) [Field L] [Fintype L] [Algebra k L]
    (hq : Fintype.card k % 4 = 1) : Fintype.card L % 4 = 1 := by
  rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := k),
    Nat.card_eq_fintype_card, Nat.pow_mod, hq, one_pow]
  decide

open Convolution.Cube

namespace Expansion

variable (e : Expansion ι L D)
include e

theorem cubic_here (hq : Fintype.card k % 4 = 1) (hd : SimplePure ι D) (hm : Marked D)
    {t : L} (ht : t ≠ 0) :
    let r := localRoots (larger_mod_four L hq) ι t (pool e.terms (fun G ↦ oppositeRoots G t))
    SmallRoots ι r ∧ ∃ s, UnitRoots ι s ∧ ∀ {m n : ℕ} (w : Levels k L m n), n ≠ 0 →
      ∀ x, w.e x = algebraMap L _ t → signedCube ι D m x = psum s n + psum r n := by
  have hq' : Fintype.card L % 4 = 1 := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := k),
      Nat.card_eq_fintype_card, Nat.pow_mod, hq, one_pow]
    decide
  obtain ⟨hr, s, hu, he⟩ := values_list hq' e.terms e.simple
    (fun _ hG ↦ e.marked hm hG) ht
  obtain ⟨a, _, _, _, _, ha, _⟩ := hm.protected
  refine ⟨hr, s, hu, fun w hn x hx ↦ ?_⟩
  rw [e.cubic_action hd ha w x, hx]
  exact he _ hn

end Expansion

/-- A pointwise description over all field extensions of the point. -/
structure CubeFiber (ι : E →+* ℂ) (D : W k) {m : ℕ} (x : A k m) where
  top : Multiset E
  rest : Multiset E
  pure : UnitRoots ι top
  small : SmallRoots ι rest
  regular : fullAt D (locus x) → rest = 0
  first : signedCube ι D m x = psum top 1 + psum rest 1
  powers : ∀ n : ℕ, n ≠ 0 → ∃ y : A k (m * n), y ≠ 0 ∧ locus y = locus x ∧
    signedCube ι D (m * n) y = psum top n + psum rest n

theorem cube_fiber (hq : Fintype.card k % 4 = 1) (hd : SimplePure ι D) (hm : Marked D)
    {m : ℕ} (hdm : m ≠ 0) {x : A k m} (hx : x ≠ 0) :
    Nonempty (CubeFiber ι D x) := by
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
  obtain ⟨hs, u, hu, hv⟩ := e.cubic_here hq hd hm hz
  have hp : locus x = under k t := point_under w x t ht.symm
  refine ⟨u, _, hu, hs, ?_, hv w one_ne_zero x ht.symm, fun n hn ↦ ?_⟩
  · intro h
    rw [hp] at h
    rw [e.full_here t h, local_zero]
  obtain ⟨v⟩ := levels k M hn (show m * n = _ from by rw [hr])
  let y := v.e.symm (algebraMap M _ t)
  have he : v.e y = algebraMap M _ t := v.e.apply_symm_apply _
  refine ⟨y, ?_, (point_under v y t he).trans hp.symm, hv v hn y he⟩
  intro h
  rw [h, map_zero] at he
  exact hz ((algebraMap M _).injective (he.symm.trans (map_zero _).symm))

end

end Paley.Arithmetic.MellinByConference.Curve.Splitting
