/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeCounts
public import Paley.Arithmetic.MellinConferenceLengths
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
Translation by three on every layer of the endpoint filtrations.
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

theorem first_step (x : V) (n : ℕ) :
    ((step hq x).map fun y ↦ y.first n).sum =
      (j hq (j hq (j hq x))).first n + (ji hq (ji hq (ji hq x))).first n := by
  induction n generalizing x with
  | zero => simpa only [first_zero] using z_step hq x
  | succ n ih =>
    have h := ((ji_perm hq x).map (fun y ↦ y.first n)).sum_eq
    rw [ih, j_ji] at h
    simp only [List.map_map, Function.comp_def, first_ji] at h
    rw [h, first_j, first_ji, first_ji, first_ji]

theorem last_step (x : V) (n : ℕ) :
    ((step hq x).map fun y ↦ y.last n).sum =
      (ji hq (ji hq (ji hq x))).last n + (j hq (j hq (j hq x))).last n := by
  have h := ((rev_perm hq x).map (fun y ↦ y.first n)).sum_eq
  simpa only [List.map_map, Function.comp_def, first_step hq, j_rev, ji_rev, first_rev] using h

theorem first_twist_step (x : V) (n : ℕ) :
    ((step hq x).map fun y ↦ y.twist.first n).sum = 2 * x.twist.first n := by
  induction n generalizing x with
  | zero => simpa only [first_zero] using z_twist_step hq x
  | succ n ih =>
    have h := ((j_perm hq x).map (fun y ↦ y.twist.first n)).sum_eq
    rw [ih] at h
    simpa only [List.map_map, Function.comp_def, twist_j, first_ji] using h

theorem last_twist_step (x : V) (n : ℕ) :
    ((step hq x).map fun y ↦ y.twist.last n).sum = 2 * x.twist.last n := by
  have h := ((rev_perm hq x).map (fun y ↦ y.twist.first n)).sum_eq
  simpa only [List.map_map, Function.comp_def, first_twist_step hq, ← rev_twist, first_rev] using h

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
