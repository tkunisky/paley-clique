/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceMoves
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

/-!
Twisting at an auxiliary rational point leaves all finite profiles at other points unchanged.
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
variable (hq : Fintype.card K % 4 = 1)

open MellinBlocks
open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping

variable {x y : Vertex K ι} {a t : K}

def Paint (x : V) (a : K) (y : V) := values y.rep = values (twistAt a x.rep)

theorem paint (x : V) (a : K) (h : Three (fun t ↦ t ≠ a ∧ Drop x.rep t)) :
    ∃ y : V, Paint x a y ∧ y.Stable := by
  have ha : Three (Drop (twistAt a x.rep)) := h.mono fun _ _ he ↦ he.2.mask he.1
  exact ⟨_, rep_make (x.pure.atRoot a) ha.marked, stable_make _ ha⟩

theorem Paint.symm (h : x.Paint a y) : y.Paint a x :=
  (x.pure.double a).1.symm.trans (twistAt_congr y.pure (x.pure.atRoot a) h a).symm

theorem Paint.twist (h : x.Paint a y) : x.twist.Paint a y.twist := by
  have e (v : V) := v.twist_value.trans v.pure.at_zero.1.symm
  unfold Paint
  rw [e y, twistAt_congr y.pure (x.pure.atRoot a) h, (x.pure.commute 0 a).1,
    twistAt_congr x.twist.pure (x.pure.atRoot 0) (e x)]

theorem Paint.size (h : x.Paint a y) : y.size = x.size := by
  have hi := values_iso y.pure (x.pure.atRoot a) h
  rw [Vertex.size, Vertex.size, iso_rank hi.some, rk_twistAt]

theorem Paint.atPoint (h : x.Paint a y) (t : K) :
    y.fixedAt t = lineRank (twistAt a x.rep) t := by
  have hi := values_iso y.pure (x.pure.atRoot a) h
  exact congrArg Nat.cast
    (nonempty_equiv_stalk_of_iso hi.some (linePoint t)).some.toLinearEquiv.finrank_eq

theorem Paint.fixed (h : x.Paint a y) (ht : t ≠ a) : y.fixedAt t = x.fixedAt t := by
  rw [h.atPoint, lineRank_mask ht]; rfl

theorem Paint.defect (h : x.Paint a y) (ht : t ≠ a) : y.defect t = x.defect t := by
  rw [Vertex.defect, Vertex.defect, h.size, h.fixed ht]

theorem Paint.inf (h : x.Paint a y) : y.atInf = x.twist.atInf := by
  unfold atInf
  refine psum_ext (roots_nonzero _) (roots_nonzero _) fun n _ ↦ ?_
  rw [psum_roots, psum_roots, eq_inf y.pure (x.pure.atRoot a) h, x.pure.infinity]
  exact (x.far_twist n).symm

theorem Paint.middle (h : x.Paint a y) : y.p = middleRank (twistAt a x.rep) := by
  have he : rootsOf (Curve.middle y.rep) = rootsOf (Curve.middle (twistAt a x.rep)) := by
    refine psum_ext (roots_nonzero _) (roots_nonzero _) fun n hn ↦ ?_
    rw [psum_roots, psum_roots]
    exact eq_mid y.pure (x.pure.atRoot a) h y.marked.protected (x.marked.mask a) hn
  have hf := congrArg Multiset.card he
  simp only [NecklaceTwistedOrigin.roots_card] at hf
  exact congrArg Nat.cast hf

theorem Paint.off (h : x.Paint a y) (ha : away a) :
    y.off = x.off + x.fixedAt a - y.fixedAt a := by
  obtain ⟨t, _, _, _, _, ht, _, hd, _⟩ := x.marked a
  have he := hd.euler ht x.pure.simple
  have hi : y.i = infRank (twistAt a x.rep) := by
    apply Int.cast_injective (α := E)
    rw [cast_far, far, eq_inf y.pure (x.pure.atRoot a) h, zero_tr, Int.cast_natCast]
    rfl
  rw [Vertex.off, Vertex.off, h.defect ha.2.symm, mass, mass, hi, h.middle,
    z, h.fixed ha.1.symm, h.atPoint]
  unfold z fixedAt p i
  omega

theorem Paint.fresh (h : x.Paint a y) (ht : x.defect a = 0) : y.fixedAt a = 0 := by
  have he := lineRank_opposite x.rep a
  rw [h.atPoint]
  unfold Vertex.defect Vertex.size fixedAt at ht
  omega

theorem Paint.off_fresh (h : x.Paint a y) (ha : away a) (ht : x.defect a = 0) :
    y.off = x.off + x.size := by
  rw [h.off ha, h.fresh ht]
  unfold Vertex.defect at ht
  omega

omit [Fact (ringChar K ≠ 2)] in
theorem height_mul_unit (s : Multiset E) (u : E) (hu : ‖ι u‖ = 1) :
    height K ι (s.map (u * ·)) = height K ι s := by
  funext n
  cases n with
  | zero => simp [height]
  | succ n =>
    rw [height, height, Multiset.filter_map, Multiset.card_map]
    simp [map_mul, hu]

theorem height_mask (ht : t ≠ a) (he : values G = values (twistAt a D)) :
    height K ι (rootsOf (stalkAt G t)) = height K ι (rootsOf (stalkAt D t)) := by
  classical
  have hn := sub_ne_zero.mpr ht
  have h : rootsOf (stalkAt G t) =
      (rootsOf (stalkAt D t)).map (chi E (t - a) * ·) := by
    refine psum_ext (roots_nonzero _)
      (scaled_ne_zero (by intro hh; have := norm_chi_eq_one ι hn; simp [hh] at this)
        (roots_nonzero _)) fun n h' ↦ ?_
    rw [psum_roots, psum_mul, psum_roots]
    change tr (G.directImage.stalk _) _ = _ * tr (D.directImage.stalk _) _
    rw [← rational, ← rational, he, values_twistAt _ _ h' ((algebraMap K (L n)).injective.ne ht),
      ← map_sub, chi_base h' Fact.out]
  rw [h, height_mul_unit _ _ (norm_chi_eq_one ι hn)]

theorem Paint.first (h : x.Paint a y) (ha : a ≠ 0) : y.first = x.first :=
  height_mask ha.symm h

theorem Paint.center (h : x.Paint a y) (ha : a ≠ 1) : y.atCenter = x.atCenter :=
  height_mask ha.symm h

theorem Paint.negative (h : x.Paint a y) (ha : a ≠ 1) : y.negative = x.negative := by
  apply height_mask ha.symm
  rw [twistAt_congr y.pure (x.pure.atRoot a) h, (x.pure.commute 1 a).1]

theorem Paint.last (h : x.Paint a y) : y.last = x.twist.last := by
  rw [Vertex.last, Vertex.last, h.inf]

theorem Paint.quad (h : x.Paint a y) (ha : away a) (hx : x.Quadratic) : y.Quadratic := by
  intro m
  rw [← hx m]
  fin_cases m
  · change y.gap 0 = x.gap 0
    rw [gap_zero, gap_zero, h.size, h.first ha.1, h.twist.first ha.1]
  · have hp : y.positive = x.positive := by
      funext n
      rw [← atCenter_succ, h.center ha.2, atCenter_succ]
    change y.gap 1 = x.gap 1
    rw [gap_one, gap_one, hp, h.negative ha.2, h.defect ha.2.symm]
  change y.gap 2 = x.gap 2
  rw [gap_two, gap_two, h.size, h.last, h.twist.last, twist_twist, add_comm]

open MonodromyRecord AppendixAPreparation

theorem size_pos (x : V) : 0 < x.size := by
  unfold size
  exact_mod_cast rank_positive x.rep x.pure.simple

theorem Paint.good (h : x.Paint a y) (ha : away a) (ht : x.defect a = 0)
    (hx : x.Good) (hy : y.Stable) : y.Good := by
  refine ⟨hy, h.quad ha hx.quad, ?_⟩
  rw [h.off_fresh ha ht]
  exact add_pos hx.extra x.size_pos

theorem Paint.pair_data {z : Vertex K ι} (h : x.Paint a y) (g : y.Paint t z)
    (ha : away a) (ht : away t) (hx : x.defect a = 0) (hy : y.defect t = 0) :
    z.data = x.data + natMul (2 * x.size.toNat) (unit .defect) := by
  have e : z.profiles = x.profiles := by
    rw [profiles, profiles, g.first ht.1, h.first ha.1, g.twist.first ht.1,
      h.twist.first ha.1, g.center ht.2, h.center ha.2, g.negative ht.2, h.negative ha.2,
      g.last, h.twist.last, g.twist.last, twist_twist, twist_twist, h.last]
  apply MellinBlocks.ext
  · rw [eval_add, eval_natMul, eval_unit, data_extra, data_extra,
      g.off_fresh ht hy, h.off_fresh ha hx, h.size]
    have := x.size_pos
    simp only [Arithmetic.extra, mul_one, Nat.cast_mul, Nat.cast_ofNat]
    omega
  intro m c n
  rw [eval_add, eval_natMul, eval_unit, data_high, data_high, e]
  simp [MellinBlocks.high]

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
