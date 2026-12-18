/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareBessel
public import Paley.Arithmetic.JacobiCubeCommuting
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
The centered square and its twist commute with each other and with the earlier actions.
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

namespace QuartetSquare

theorem right_act (f : V → ℤ) (x : V) :
    (right hq).act f x = (left hq).act (f ∘ twist) x.twist := by
  simp only [Action.act, right, left, rstep, List.map_map]

theorem right_cheb (n : ℕ) (f : V → ℤ) (x : V) :
    (right hq).cheb n f x = (left hq).cheb n (f ∘ twist) x.twist := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero => simp [Action.cheb, twist_twist]
  | one => exact right_act hq f x
  | more n ih ih' =>
    simp only [Action.cheb, Pi.sub_apply, right_act, ih]
    congr 2
    funext y
    simp only [Function.comp_apply, ih', twist_twist]

theorem bessel_right : (right (ι := ι) hq).Bessel := by
  intro x
  obtain ⟨C, hc⟩ := bessel hq x.twist
  have he : Action.point x ∘ twist = Action.point x.twist := by
    have h (y : V) : y.twist = x ↔ y = x.twist :=
      ⟨fun e ↦ by rw [← e, twist_twist], fun e ↦ by rw [e, twist_twist]⟩
    funext y
    simp only [Function.comp_apply, Action.point]
    split_ifs <;> simp_all
  exact ⟨C, fun y n ↦ by simpa only [right_cheb, he] using hc y.twist n⟩

theorem adjacent : (left (ι := ι) hq).Commuting (right hq) :=
  ⟨bessel hq, bessel_right hq, (model_left hq).commute (model_right hq)⟩

theorem cross_left : (left (ι := ι) hq).Commuting (Vertex.left hq) :=
  ⟨bessel hq, (Correlation.joint hq).left, (model_left hq).commute (Third.model_two hq)⟩

theorem cross_right : (left (ι := ι) hq).Commuting (Vertex.right hq) :=
  ⟨bessel hq, (Correlation.joint hq).right, (model_left hq).commute (Third.model_two_right hq)⟩

variable (hp : ringChar K % 4 = 1)
include hp

theorem cross_cube : (left (ι := ι) hq).Commuting (Third.left hq) :=
  ⟨bessel hq, Third.bessel hq hp, (model_left hq).commute (Third.model hq)⟩

theorem cross_cube_right : (left (ι := ι) hq).Commuting (Third.right hq) :=
  ⟨bessel hq, Third.bessel_right hq hp, (model_left hq).commute (Third.model_right hq)⟩

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
