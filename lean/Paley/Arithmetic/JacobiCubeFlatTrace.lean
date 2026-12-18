/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeFinalMask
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
Recover the canonical trace at all points when the last mask is constant.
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

open MellinConstituents

namespace Third

omit [Fintype K] in
theorem Flat.values_all [Finite K] {D : LisseOnDenseOpen K 2}
    (hd : SimplePure ι D) (h : Flat ι D D.sheaf) :
    ∃ u : Eˣ, ∀ n, n ≠ 0 → ∀ t, values D n t = (u : E) ^ n := by
  let := Fintype.ofFinite K
  obtain ⟨u, hu, hv⟩ := h
  obtain ⟨G, hg⟩ := exists_blank (K := K) ι
  suffices he : values D = values (G.constantTwist u) from
    ⟨u, fun n hn x ↦ by rw [he, Correlation.phase_value, hg.val _ hn, mul_one]⟩
  apply (hd.same (Correlation.simple_phase hg.pure hu) ?_).1
  let U := D.j.opensRange
  have hdU : Dense (U : Set Y) := D.j.denseRange
  have hi : (U : Set Y) ⊆ Set.range D.j := Set.Subset.rfl
  obtain ⟨d, hS⟩ := off_open U hdU
  refine ⟨d, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨S, hc, he⟩ := hS n
  refine ⟨S, hc, fun t ht ↦ ?_⟩
  obtain ⟨y, rfl⟩ := (he t).mp ht
  rw [Correlation.phase_value, hg.val _ hn.ne', mul_one, coord, ← onOpen_values D hi, onOpen,
    traceFunction_upperStar, hv, sub_self]

omit [Fintype K] in
theorem interchange [Finite K] {D : LisseOnDenseOpen K 2} (hd : SimplePure ι D) (a c : K) :
    values (twistAt a (twistAt c D)) = values (twistAt c (twistAt a D)) := by
  classical
  refine (((hd.atRoot c).atRoot a).same ((hd.atRoot a).atRoot c) ?_).1
  refine ⟨2, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine ⟨{algebraMap K (L n) a, algebraMap K (L n) c}, by grw [Finset.card_insert_le]; simp,
    fun t ht ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  rw [values_twistAt _ _ hn.ne' ht.1, values_twistAt _ _ hn.ne' ht.2,
    values_twistAt _ _ hn.ne' ht.2, values_twistAt _ _ hn.ne' ht.1, mul_left_comm, sub_self]

theorem line_interchange (hd : SimplePure ι D) {a c : K} (hc : c ≠ a) :
    lineRank (twistAt c (twistAt a D)) c = lineRank (twistAt c D) c := by
  rw [← lineRank_mask (D := twistAt c D) hc]
  apply Nat.cast_injective (R := E)
  rw [← rational_rank, ← rational_rank, interchange hd]

theorem three_mask (hd : SimplePure ι D) {a c d : K} (ha : a ≠ c) (hb : a ≠ d) (hc : c ≠ d)
    (hr : rk D = 1) (hi : middleRank D + infRank D = 2)
    (h1 : lineRank (twistAt a D) a = 1) (h2 : lineRank (twistAt c D) c = 1)
    (h3 : lineRank (twistAt d D) d = 1) :
    ∃ u : Eˣ, ∀ n, n ≠ 0 → ∀ t,
      values (twistAt d (twistAt c (twistAt a D))) n t = (u : E) ^ n := by
  have h0 (t : K) (h : lineRank (twistAt t D) t = 1) : lineRank D t = 0 := by
    have := lineRank_opposite D t
    omega
  have he : Drop D d := by rw [Drop, h0 d h3, hr]; decide
  have h4 := he.euler hb.symm hd.simple
  rw [h1, h0 a h1] at h4
  have h5 := (he.mask hb.symm).euler hc.symm (hd.atRoot a).simple
  rw [line_interchange hd ha.symm, lineRank_mask ha.symm, h2, h0 c h2] at h5
  have h6 := (he.mask hb.symm).mask hc.symm
  apply Flat.values_all (((hd.atRoot a).atRoot c).atRoot d)
  apply final_mask h6 ((hd.atRoot a).atRoot c)
  · rw [lineRank_mask hc.symm, lineRank_mask hb.symm, h0 d h3]
    omega
  rw [line_interchange (hd.atRoot a) hc.symm, line_interchange hd hb.symm, h3]

omit [Fintype K] in
theorem unmask [Finite K] {D G : LisseOnDenseOpen K 2}
    (hd : SimplePure ι D) (hg : SimplePure ι G) {t : K}
    (e : values (twistAt t D) = values (twistAt t G)) : values D = values G := by
  rw [← (hd.double t).1, ← (hg.double t).1, twistAt_congr (hd.atRoot t) (hg.atRoot t) e]

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
