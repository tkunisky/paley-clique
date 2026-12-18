/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeCommutation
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
The threefold Jacobi shifts at infinity and on middle cohomology.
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

theorem ends_trace (x : V) (n : ℕ) :
    cubeEnds ι x.rep n =
      ((b ^ n) ^ 3 * x.near n + (b ^ n) ^ 2 * (ji hq x).near n +
        b ^ n * (ji hq (ji hq x)).near n) +
      ((b ^ n) ^ 3 * x.far n + (b ^ n) ^ 2 * (j hq x).far n +
        b ^ n * (j hq (j hq x)).far n) := by
  have e := cubeExtra_trace (ι := ι) (K := K) (u := 1)
    (X := stalkAt x.rep 0) (Z := stalkAt (ji hq x).rep 0) (by simp)
    (fun m ↦ by simpa only [one_pow, mul_one, near] using (low_near hq x m).symm) n
  have f := cubeExtra_trace (ι := ι) (K := K) (u := 1)
    (X := atInfinity x.rep) (Z := atInfinity (j hq x).rep) (by simp)
    (fun m ↦ by simpa only [one_pow, mul_one, far] using (low_far hq x m).symm) n
  simp only [cubeEnds, e, f, one_pow, mul_one, one_mul, low_near hq, low_far hq]
  rfl

theorem far_step (x : V) {n : ℕ} (hn : n ≠ 0) :
    ((step hq x).map fun y ↦ y.far n).sum =
      (ji hq (ji hq (ji hq x))).far n + (j hq (j hq (j hq x))).far n := by
  have he := (boundary_eq hq x hn).2
  simp only [endDiff, ends_trace hq, ji_j, endSum, List.sum_map_mul_left] at he
  have h₁ := near_j hq (ji hq x) hn
  have h₂ := near_j hq (ji hq (ji hq x)) hn
  rw [j_ji] at h₁ h₂
  rw [far_ji hq _ hn, far_ji hq _ hn, far_ji hq _ hn]
  apply mul_left_cancel₀ (pow_ne_zero n (Units.ne_zero (halfTwist K 2 ι)))
  linear_combination -he + (b ^ n) ^ 3 * near_j hq x hn +
    (b ^ n) ^ 2 * h₁ + b ^ n * h₂

theorem center_step (x : V) {n : ℕ} (hn : n ≠ 0) :
    ((step hq x).map fun y ↦ y.center n).sum =
      (ji hq (ji hq (ji hq x))).center n + (j hq (j hq (j hq x))).center n := by
  have he := ((ji_perm hq x).map (fun y ↦ y.far n)).sum_eq
  simp only [List.map_map, Function.comp_def, far_ji hq _ hn, List.sum_map_mul_left,
    List.sum_map_add, far_step hq _ hn, j_ji] at he
  apply mul_left_cancel₀ (pow_ne_zero n (Units.ne_zero (halfTwist K 2 ι)))
  have h := far_ji hq (j hq (j hq (j hq x))) hn
  rw [ji_j] at h
  linear_combination he + h

theorem center_twist_step (x : V) {n : ℕ} (hn : n ≠ 0) :
    ((step hq x).map fun y ↦ y.twist.center n).sum =
      psum (modes hq ι).roots n * x.twist.center n := by
  have he := ((ji_perm hq x).map (fun y ↦ y.twist.near n)).sum_eq
  simp only [List.map_map, Function.comp_def, near_twist_ji hq _ hn, List.sum_map_mul_left,
    List.sum_map_add, start_trace hq _ hn] at he
  apply mul_left_cancel₀ (pow_ne_zero n (Units.ne_zero (halfTwist K 2 ι)))
  linear_combination he

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
