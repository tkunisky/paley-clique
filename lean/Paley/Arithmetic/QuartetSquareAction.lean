/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareReduction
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
Convolution by the centered square, including the value at one.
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

open Finset LegendreSecondMoment

section Functions

variable [DecidableEq K] {R : Type*} [Field R]
omit [Fact (ringChar K ≠ 2)]

def squareAct (a : R) (F : K → R) (t : K) : R :=
  -a * ∑ x : Kˣ, signal a x.val * F (t * x.val)

def squareRaw (a : R) (F : K → R) (t : K) : R := squareAct a F t + a ^ 3 * F t

theorem squareAct_units (a : R) (F : K → R) (t : Kˣ) :
    squareAct a F t.val = convolve (fun x ↦ -a * signal a x.val) F t := by
  rw [squareAct, convolve, mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft t) _ _ fun x ↦ ?_
  rw [Equiv.coe_mulLeft, mul_inv_rev, mul_left_comm t, mul_inv_cancel, mul_one, Units.val_mul,
    Units.val_inv_eq_inv_val, signal_inv _ x.ne_zero]
  ring

theorem squareAct_div (a : R) (F : K → R) (t : K) :
    squareAct a F t = -a * ∑ x : Kˣ, signal a x.val * F (t / x.val) := by
  rw [squareAct]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun x ↦ ?_
  rw [Equiv.inv_apply, Units.val_inv_eq_inv_val, signal_inv _ x.ne_zero, div_inv_eq_mul]

theorem squareRaw_units (a : R) (F : K → R) (t : Kˣ) :
    squareRaw a F t.val = convolve
      (fun x ↦ -a * signal a x.val + if x = 1 then a ^ 3 else 0) F t := by
  rw [squareRaw, squareAct_units, convolve, convolve]
  simp only [mul_add, sum_add_distrib, mul_ite, mul_zero, mul_inv_eq_one]
  simp [mul_comm]

theorem scaled (a : R) (F : K → R) (t : K) :
    squareAct a F t = squareAct a (fun x ↦ F (t * x)) 1 := by simp [squareAct]

end Functions

def signedSquare (ι : E →+* ℂ) (D : W) (n : ℕ) (t : L n) :=
  squareAct ((halfTwist K 2 ι : E) ^ n) (values D n) t - cubeEnds ι D n

omit [Fact (ringChar K ≠ 2)] in
theorem signal_trace (ι : E →+* ℂ) (n : ℕ) (t : L n) :
    signal ((halfTwist K 2 ι : E) ^ n) t =
      legTrace ι n t ^ 2 - 1 + if t = 1 then 1 else 0 := by
  simp only [signal, legTrace, cubicSum, legendreTraceSum, Int.cast_sum, chi, mul_pow, neg_sq]

omit [Fact (ringChar K ≠ 2)] in
theorem signal_one [DecidableEq K] (h : ringChar K ≠ 2) (a : E) :
    signal a (1 : K) = a ^ 2 := by
  have : Fact (ringChar K ≠ 2) := ⟨h⟩
  have e : (legendreTraceSum K 1 : E) = -1 := by
    simpa only [legendreTraceSum, cubicSum, Int.cast_sum, chi] using (cubic_one (K := K))
  simp [signal, e]

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
