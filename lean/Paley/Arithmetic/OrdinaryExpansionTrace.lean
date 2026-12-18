/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.OrdinaryExpansion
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
Trace multiplication and doubling of every ordinary rank drop away from the marks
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

omit [Fact (ringChar K ≠ 2)] in
theorem not_mark {n : ℕ} {x : L n} {a : K} (h : x ≠ algebraMap K (L n) a) :
    locus x ≠ linePoint a := by
  classical
  intro he
  have hd : (Y ↘ pt).degreeOver (linePoint a).val = 1 :=
    Nat.eq_one_of_dvd_one (degreeOver_finitePointOfFieldPoint_dvd
      ((AffineSpace.fieldPointsEquiv K (L 1)).symm (algebraMap K _ a)))
  have hle := (above_le (linePoint a) n).trans hd.le
  exact h (Finset.card_le_one.mp hle x ((above_mem _ _).mpr he) _
    ((above_mem _ _).mpr (locus_base a n)))

theorem spectrum_value (D : W) (n : ℕ) (x : L n) :
    psum (spectrumAt D (locus x)) (n / (Y ↘ pt).degreeOver (locus x).val) = values D n x := by
  rw [spectrumAt, psum_roots, values, affineLineTraceFunction, traceFunction_eq_trace]
  rfl

variable (o : OrdinaryExpansion ι D)

namespace OrdinaryExpansion

include o

theorem regular (z : (Y).finitePoints) (hz : z ≠ linePoint 0) (hy : z ≠ linePoint 1) (n : ℕ) :
    psum (pool o.terms fun F ↦ spectrumAt F z) n =
      psum (spectrumAt o.kernel z) n * psum (spectrumAt D z) n :=
  (o.law z).regular ((size_roots _).trans (o.leg.regular z hz hy)) n

include hq in
theorem marked_spectrum {a : K} (ha : a = 0 ∨ a = 1) :
    (pool o.terms fun F ↦ rootsOf (stalkAt F a)) =
    (rootsOf (stalkAt D a)).map (b * ·) +
      (lower ι (rootsOf (stalkAt D a))).map (b⁻¹ * ·) :=
  (o.law (linePoint a)).singular (o.leg.mark hq ha) (half_lt_one K ι)

theorem trace {n : ℕ} (hn : n ≠ 0) {t : L n} (ht : t ≠ 0) (hu : t ≠ 1) :
    traceList o.terms n t = legTrace ι n t * values D n t := by
  have h := o.regular (locus t) (not_mark (by rwa [map_zero])) (not_mark (by rwa [map_one]))
    (n / (Y ↘ pt).degreeOver (locus t).val)
  simp only [psum_pool, spectrum_value, o.leg.val _ hn] at h
  exact h

theorem rank_regular {a : K} (ha : a ≠ 0) (hb : a ≠ 1) :
    (o.terms.map fun F ↦ lineRank F a).sum = 2 * lineRank D a := by
  have h₀ := linePoint_injective.ne ha
  have h₁ := linePoint_injective.ne hb
  have e := o.regular _ h₀ h₁ 0
  simp only [psum_zero, card_pool, spectrumAt, size_roots, o.leg.regular _ h₀ h₁] at e
  exact Nat.cast_injective (R := E) (e.trans (Nat.cast_mul _ _).symm)

theorem deficit_regular {a : K} (ha : a ≠ 0) (hb : a ≠ 1) :
    (o.terms.map fun F ↦ deficit F a).sum = 2 * deficit D a := by
  have h : (o.terms.map fun F ↦ deficit F a + lineRank F a).sum = (o.terms.map rk).sum :=
    sum_congr fun F _ ↦ deficit_plus F a
  rw [sum_add, o.rank, o.rank_regular ha hb] at h
  have := deficit_plus D a
  omega

end OrdinaryExpansion

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
