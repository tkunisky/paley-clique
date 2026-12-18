/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeInterior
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
Recover the second pair of endpoint counts from the lower weights.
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

theorem outer_counts (x : V) {G P : W} (h : Double ι x.rep 1 G P) :
    (lineRank (twistAt 0 P) 0 : ℤ) = (ji hq (ji hq x)).z ∧
    (infRank P : ℤ) = (j hq (j hq x)).i ∧ middleRank P + infRank P = infRank G := by
  classical
  have h₀ : low ι (stalkAt (twistAt 0 G) 0) = low ι (stalkAt (ji hq x).rep 0) := by
    apply low_ext
    intro n _
    have he := h.at_zero one_ne_zero n
    rw [low_near hq] at he
    simp only [chi, map_one (quadraticChar K), Int.cast_one, one_pow, mul_one] at he
    exact mul_left_cancel₀ (pow_ne_zero _ (Units.ne_zero _)) he
  have hInf : low ι (atInfinity G) = low ι (atInfinity (j hq x).rep) := by
    apply low_ext
    intro n _
    have he := h.inside.flip.infinity.low_trace n
    rw [x.pure.twice_low, low_far hq] at he
    exact (mul_left_cancel₀ (pow_ne_zero _ (Units.ne_zero _)) he).symm
  have hz := (h.outside.flip.finite 0).low_trace 0
  rw [h₀, low_near hq, pow_zero, one_mul, one_mul, ← cast_near, zero_tr] at hz
  have hi := h.outside.flip.infinity.low_trace 0
  rw [h.inside.right.twice_low, hInf, low_far hq, pow_zero, one_mul, one_mul, ← cast_far,
    zero_tr] at hi
  have hh : infRank (twistAt 0 G).kummerTwist = middleRank P + infRank P :=
    h.outside.flip.infinity.rank
  have ht := h.inside.right.twice_infty 0 0
  simp only [zero_tr, Nat.cast_inj] at ht
  refine ⟨?_, ?_, hh.symm.trans ht⟩
  · apply Int.cast_injective (α := E)
    rw [Int.cast_natCast]
    exact hz.symm
  apply Int.cast_injective (α := E)
  rw [Int.cast_natCast]
  exact hi.symm

theorem last_count (x : V) {G P R : W} (h : Curve.Triple ι x.rep 1 G P R) :
    lineRank R 1 = middleRank (twistAt 1 (twistAt 0 P)) + lineRank x.rep 1 := by
  have he : rootsOf (stalkAt (twistAt 1 (twistAt 0 P)) 1) = rootsOf (stalkAt x.rep 1) := by
    apply psum_ext (roots_nonzero _) (roots_nonzero _)
    intro n hn
    have ht := h.low_at x.pure one_ne_zero hn
    rw [(h.last.finite 1).low_trace] at ht
    rw [psum_roots, psum_roots]
    exact mul_left_cancel₀ (pow_ne_zero _ (Units.ne_zero _)) ht
  have hc := congrArg Multiset.card he
  rw [NecklaceTwistedOrigin.roots_card, NecklaceTwistedOrigin.roots_card] at hc
  exact (h.last.finite 1).rank.trans (congrArg (_ + ·) hc)

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
