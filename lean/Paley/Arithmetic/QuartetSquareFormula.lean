/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareAction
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
Exact trace formula for the centered square at one.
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

namespace QuartetSquare

open Finset

namespace Reduction

variable {a : K} (r : Reduction ι D a)

def central := pool r.terms fun G ↦ (rootsOf (middle G)).map (b * ·)

theorem pure : UnitRoots ι r.central := by
  intro x hx
  obtain ⟨G,hG,he⟩ := (mem_pool _ _ _).mp hx
  exact unit_middle (r.simple _ hG) x he

include r

theorem central_trace {n : ℕ} (hn : n ≠ 0) :
    psum r.central n = -(b ^ n) * ((∑ t, traceList r.terms n t) +
      (r.terms.map fun G ↦ tr (atInfinity G) n).sum) := by
  simp only [central, psum_pool, psum_mul, psum_roots, sum_scale, traceList]
  rw [← sum_exchange, ← Curve.sum_add, neg_mul, ← mul_neg, ← neg_one_mul,
    ← sum_scale r.terms (-1)]
  congr 1
  refine Curve.sum_congr fun G hG ↦ ?_
  rw [(r.drop G hG).sum (r.simple G hG).simple hn]
  ring

theorem difference {n : ℕ} (hn : n ≠ 0) :
    (∑ t : (L n)ˣ, traceList r.terms n t.val) -
      (∑ t : (L n)ˣ, signal (b ^ n) t.val * values D n t.val) =
      traceList r.terms n 1 - (b ^ n) ^ 2 * values D n 1 := by
  rw [← sum_sub_distrib, sum_eq_single 1]
  · rw [Units.val_one, signal_one (by rw [← Algebra.ringChar_eq K]; exact Fact.out)]
  · intro t _ ht
    have ht' : t.val ≠ 1 := fun h ↦ ht (Units.ext h)
    rw [r.trace hn _ t.ne_zero ht', signal_trace, ite_eq_right ht', add_zero, sub_self]
  simp

include hq in
theorem formula (ha : away a) (hd : SimplePure ι D) (hx : Drop D a) {n : ℕ} (hn : n ≠ 0) :
    signedSquare ι D n 1 = psum r.central n +
      psum (slight K ι (rootsOf (stalkAt D 1))) n := by
  have hz := r.mark 0 (.inl rfl) n hn
  have hu := r.mark 1 (.inr rfl) n hn
  have hv : values D n 1 = tr (stalkAt D 1) n := by rw [← rational, map_one]
  rw [map_zero] at hz
  rw [map_one, extra_eq, psum_add, psum_mul, pow_right_comm, psum_roots, ← hv] at hu
  have hi := r.infinite hq ha hd hx hn
  rw [signedSquare, squareAct, cubeEnds, r.central_trace hn, sum_split (traceList r.terms n)]
  simp only [one_mul]
  linear_combination (b ^ n) * r.difference hn + hz + hu + hi

end Reduction

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
