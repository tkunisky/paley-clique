/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeTrace
public import Paley.Arithmetic.MellinConferenceSeed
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
# Canonical diagonal for the signed rank-three kernel

The sign twist has a single invariant at one.
Its Frobenius eigenvalue is one, which fixes the sign of the correction.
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

structure SignedCubic (ι : E →+* ℂ) (G : W) : Prop where
  pure : SimplePure ι G
  rank : rk G = 3
  branch : rootsOf (stalkAt G 1) = {1}
  val : ∀ n, n ≠ 0 → ∀ t, values G n t =
    ((halfTwist K 2 ι : E) ^ n) ^ 2 * cubeSign E t + if t = 1 then 1 else 0
  full : ∀ x, x ≠ linePoint 0 → x ≠ linePoint 1 →
    Module.finrank E (G.directImage.stalk x).carrier = 3

theorem SignedCubic.drop (h : SignedCubic ι D) : Drop D 1 := by
  have he : lineRank D 1 = 1 :=
    (roots_card _).symm.trans ((congrArg Multiset.card h.branch).trans (Multiset.card_singleton _))
  rw [Drop, he, h.rank]
  decide

include hq in
theorem LegInput.single (h : LegInput ι D) (e : CorePair ι (twistAt 0 D) G) :
    rootsOf (stalkAt (twistAt 1 G) 1) = {1} := by
  classical
  apply roots_single _ one_ne_zero
  intro n hn
  have he := (e.flip.finite 1).low_trace n
  have hl : lower ι {b} = {b} := by
    apply Multiset.filter_eq_self.mpr
    intro x hx
    rw [Multiset.mem_singleton.mp hx]
    exact half_lt_one K ι
  rw [other_low one_ne_zero, sub_zero, low, h.toLeg.mark hq (Or.inr rfl), hl] at he
  simpa [chi, psum] using he

include hq in
theorem Cubic.single (h : Cubic ι D) : rootsOf (stalkAt (twistAt 1 D) 1) = {1} := by
  obtain ⟨B,hb⟩ := leg_input hq ι
  have ho := hb.at_mark hq (a := 1) (Or.inr rfl)
  have hd : Drop B 1 := by rw [Drop, ho, hb.rank]; decide
  obtain ⟨G,hg⟩ := core_pair hq (hb.pure.atRoot 0)
    (by rw [Drop, hb.origin, rk_twistAt, hb.rank]; decide) (hd.mask one_ne_zero)
    (by rw [hb.twice, rk_twistAt, hb.rank]; decide)
  have he : values (twistAt 1 D) = values (twistAt 1 G) := by
    refine ((h.pure.atRoot 1).same (hg.right.atRoot 1) ⟨1, ?_⟩).1
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine ⟨{1}, by simp, fun x hx ↦ ?_⟩
    have hu : x ≠ algebraMap K (L n) 1 := by simpa using hx
    rw [values_twistAt _ _ hn.ne' hu, values_twistAt _ _ hn.ne' hu, h.val _ hn.ne',
      hb.next_val hg hn.ne', sub_self]
  rw [roots_congr he, hb.single hq hg]

theorem closed_rank_mask (D : W) (a : K) (x : (Y).finitePoints) (hx : x ≠ linePoint a) :
    Module.finrank E ((twistAt a D).directImage.stalk x).carrier =
      Module.finrank E (D.directImage.stalk x).carrier := by
  let d := ((Y) ↘ pt).degreeOver x.val
  have hd : d ≠ 0 := ((Y) ↘ pt).degreeOver_ne_zero x.property
  obtain ⟨t, ht⟩ := coord_exists x hd (dvd_refl _)
  have hu : t ≠ algebraMap K (L d) a := by
    intro h
    exact hx (ht.symm.trans (by rw [h, locus_base]))
  obtain ⟨s, hs, hs₀, es⟩ := series_point (P := twistAt a D) hd t
  obtain ⟨v, hv, hv₀, ev⟩ := series_point (P := D) hd t
  have he := (hs.dilate 2).eq_zero (hv.dilate 2)
  have h₂ : ringChar (L d) ≠ 2 := by rw [← Algebra.ringChar_eq K]; exact Fact.out
  have eq : s 0 = v 0 := by
    apply he
    intro n hn
    have hp := mul_ne_zero two_ne_zero hn
    rw [es _ hp, ev _ hp]
    change values (twistAt a D) _ _ = values D _ _
    let w := tower (K := K) hd (2*n) hp
    have g := tower_lift hd t (2*n) hp
    have e : w (algebraMap K _ a) = algebraMap (L d) _ (algebraMap K (L d) a) := by
      exact tower_base hd (2*n) hp a
    have ht' : liftPoint hd t (2*n) ≠ algebraMap K _ a :=
      fun h ↦ hu ((algebraMap (L d) _).injective (g.symm.trans ((congrArg w h).trans e)))
    have sign (x : L (d * (2*n))) : chi E (w x) = chi E x := sign_equiv _ _
    rw [values_twistAt _ _ (mul_ne_zero hd hp) ht', ← sign, map_sub, e]
    rw [show w (liftPoint hd t (2*n)) = _ from g, ← map_sub, chi_base hp h₂, pow_mul,
      chi_sq (sub_ne_zero.mpr hu), one_pow, one_mul]
  rw [hs₀, hv₀] at eq
  rw [← ht]
  exact Nat.cast_injective (R := E) eq

include hq in
theorem signed_cubic (ι : E →+* ℂ) : ∃ G : LisseOnDenseOpen K 2, SignedCubic ι G := by
  obtain ⟨D,h⟩ := cubic hq ι
  refine ⟨twistAt 1 D,h.pure.atRoot 1, (rk_twistAt _ _).trans h.rank,h.single hq,?_,
    fun x hx hy ↦ (closed_rank_mask D 1 x hy).trans (h.full hq x hx hy)⟩
  intro n hn t
  by_cases ht : t = 1
  · subst t
    have eq : values (twistAt 1 D) n 1 = 1 := by
      rw [← map_one (algebraMap K (L n)), rational, ← psum_roots, h.single hq]
      simp [psum]
    simp [eq, cubeSign]
  rw [values_twistAt _ _ hn (by simpa), map_one, chi_sub (extension_card hq hn), h.val n hn,
    cubeSign, ite_eq_right ht]
  ring

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
