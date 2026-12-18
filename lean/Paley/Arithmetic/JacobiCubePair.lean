/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.OrdinaryLegendreStalks
public import Paley.Arithmetic.JacobiCubeEnds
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
import all Paley.Arithmetic.MellinMixedMiddle
import all Paley.Arithmetic.MellinUniformRankBounds
import all Paley.Arithmetic.MellinRawCurvePerversity
import all Paley.Arithmetic.MellinMultConv
import all Paley.Arithmetic.LegendreIrreducibility
import WeilConjectures.DeligneLaumon.Reduction.QuasiFiniteMixed
import WeilConjectures.DeligneLaumon.AffineLine.CurvePunctualPart
import WeilConjectures.DeligneLaumon.Reduction.MixedLisseOpen
import Mathlib.Tactic
import all Paley.Arithmetic.LegendreSymPower
import all Paley.Arithmetic.MellinConferenceSpectrum

/-!
# Conference transforms with drops at zero and one

The coordinate exchange also needs two finite drops.
One can check the drop at zero on the exchanged input at infinity on the original.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Curve.Convolution

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField
open QuadraticKummer NecklaceMC NecklaceSealing FourierGeom MellinMultConv
open NecklaceTwistedOrigin MellinModTwoEuler

noncomputable section

variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
attribute [local instance] extensionFintype extensionDecidableEq

local notation "E" => PadicAlgCl 2
local notation "L" n:max => galoisExtension K n
local notation "W" => LisseOnDenseOpen K 2
local notation "pt" => Spec (CommRingCat.of K)
local notation "Y" => affineLine K
local notation "i∞" => ProjectiveLine.infinityChart pt

open Limits LegendreSymPower MellinSheaf
local notation "T" => gmScheme K
local notation "π₀" => T ↘ pt
attribute [local instance 1100] CategoryTheory.instOverClass

variable {ι : E →+* ℂ}

open Splitting

local notation "q" => Fintype.card K
variable {D : LisseOnDenseOpen K 2}

open Recurrence Filter Topology Scheme.Hom Extension TameCurveBound

variable {u : Eˣ}

local notation "Q" => (Nat.card K : ℝ)
local notation "ρ" => (Q ^ ((1 : ℝ) / 2))
open scoped ComplexConjugate

variable {G : LisseOnDenseOpen K 2}

namespace Vertex

local notation "V" => Vertex K ι
local notation "b" => (halfTwist K 2 ι : E)
variable (hq : Fintype.card K % 4 = 1)

open Ordinary

open LegendreSheaf LegendreSecondMoment NecklaceLocalFourier

structure CorePair (ι : E →+* ℂ) (D G : W) : Prop where
  mod4 : q % 4 = 1
  left : SimplePure ι D
  right : SimplePure ι G
  points : Two D
  forward : Exact ι D G
  reverse : Exact ι G D

theorem rank_swap_zero (D : W) : lineRank (swap D) 0 = infRank D.kummerTwist := by
  have e := swap_zero D 0
  rw [← map_zero (algebraMap K (L 0)), rational, zero_tr, zero_tr, Nat.cast_inj] at e
  exact e

include hq in
theorem core_pair (hd : SimplePure ι D) (h0 : Drop D 0) (h1 : Drop D 1)
    (hi : infRank D.kummerTwist < rk D) : ∃ G, CorePair ι D G := by
  have h : Two D := ⟨0,1,zero_ne_one,h0,h1⟩
  have h' : Two (swap D) := by
    refine ⟨0,1,zero_ne_one,?_,by simpa using h1.swap one_ne_zero⟩
    rwa [Drop, rank_swap_zero, rk_swap]
  obtain ⟨G, hg, _, he⟩ := h.conference hq hd
  obtain ⟨Q₀, ht, _, ht'⟩ := h'.conference hq hd.swap
  obtain ⟨a,b'⟩ := he.exact_pair hq hd hg ht ht'
  exact ⟨G,hq,hd,hg,h,a,b'⟩

namespace CorePair

variable (h : CorePair ι D G)
include h

theorem flip : CorePair ι G D := by
  obtain ⟨x,y,hxy,hx,hy⟩ := h.points
  have hd {z : K} : Drop D z → Drop G z :=
    h.forward.drop h.reverse h.mod4 h.left.simple h.right.simple
  exact ⟨h.mod4,h.right,h.left,⟨x,y,hxy,hd hx,hd hy⟩,h.reverse,h.forward⟩

theorem finite (t : K) :
    LocalLaw K ι (stalkAt G t) (middle (twistAt t D)) (stalkAt (twistAt t D) t) :=
  h.forward.at_finite h.mod4 h.left h.points t

theorem infinity : LocalLaw K ι (atInfinity G.kummerTwist) (middle D) (atInfinity D) :=
  h.forward.at_infty h.reverse h.mod4 h.left (h.points.other 0).choose_spec.2

theorem rank : rk G + infRank D.kummerTwist = rk D + infRank G.kummerTwist :=
  h.forward.rank h.reverse h.mod4 h.left.simple h.right.simple

theorem defect (t : K) : lineRank G t + rk D = lineRank D t + rk G := by
  have ht := h.forward.rank_change h.reverse h.mod4 h.left h.points t
  have hr := h.rank
  omega

theorem near_zero (t : K) (ht : lineRank D t = 0) : lineRank (twistAt t G) t = 0 := by
  have e : lineRank D t = middleRank (twistAt t G) + lineRank (twistAt t G) t :=
    (h.flip.finite t).rank
  omega

theorem far_zero (ht : infRank D.kummerTwist = 0) :
    middleRank G = 0 ∧ infRank G = 0 := by
  have e : infRank D.kummerTwist = middleRank G + infRank G := h.flip.infinity.rank
  omega

end CorePair

structure LegInput (ι : E →+* ℂ) (D : W) : Prop extends Leg ι D where
  origin : lineRank (twistAt 0 D) 0 = 0
  branch : lineRank (twistAt 1 D) 1 = 0
  far : infRank D = 0
  mid : middleRank D = 0

include hq in
theorem leg_input (ι : E →+* ℂ) : ∃ D : LisseOnDenseOpen K 2, LegInput ι D := by
  obtain ⟨F, hf⟩ := exists_blank (K := K) ι
  let D := twistAt 0 (twistAt 1 F)
  have h : Cut ι D [0, 1] 1 0 := (hf.cut hq 1).cons (by simp)
  have hz : infRank D.kummerTwist = 0 := by
    change Module.finrank E (atInfinity _).carrier = 0
    exact (roots_card _).symm.trans (Multiset.card_eq_zero.mpr (roots_empty _ h.flip))
  obtain ⟨G,hg⟩ := core_pair hq h.pure (h.drop (by simp)) (h.drop (by simp))
    (by rw [hz,h.rank]; decide)
  have hi : infRank G.kummerTwist = middleRank D + infRank D := hg.infinity.rank
  have hd := h.count
  have hr := hg.rank
  rw [h.rank] at hr
  change middleRank D + infRank D + 1 = 2 at hd
  refine ⟨G, ⟨hg.right, by omega, ?_⟩, hg.near_zero 0 (h.zero _ (by simp)),
    hg.near_zero 1 (h.zero _ (by simp)), (hg.far_zero hz).2, (hg.far_zero hz).1⟩
  intro n hn t
  have e := congrFun (hg.forward n hn) t
  rw [show values D n = characterProduct [0,1] n from funext (h.val n hn),
    Pi.add_apply, h.flip n hn, mul_zero, add_zero] at e
  rw [← e, H, legTrace, cubicSum]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [characterProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, map_zero, map_one, sub_zero, chi_mul]
  rw [chi_sub (extension_card hq hn) t x, mul_comm]

include hq in
theorem LegInput.at_mark (h : LegInput ι D) {a : K} (ha : a = 0 ∨ a = 1) :
    lineRank D a = 1 := by
  have e := h.toLeg.mark hq ha
  exact (roots_card _).symm.trans ((congrArg Multiset.card e).trans (Multiset.card_singleton _))

theorem LegInput.twice (h : LegInput ι D) :
    infRank (twistAt 0 D).kummerTwist = 0 := by
  have e := h.pure.twice_infty 0 0
  simp only [zero_tr, Nat.cast_inj] at e
  exact e.trans h.far

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
