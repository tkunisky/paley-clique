/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeBranches
public import Paley.Arithmetic.RadialTail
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
The local record of a cubic ray is the explicit radial operator.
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

open MellinBlocks

variable (hp : ringChar K % 4 = 1) {x : Vertex K ι}

theorem cum_ray (hx : tip hq x) (n : ℕ) (z : ℤ) :
    (ray hq hp x n).cumulative z = MellinBlocks.wave n (-3) x.cumulative z := by
  apply wave_unique (fun k ↦ (ray hq hp x k).cumulative) (-3) _ _ n z
  · intro w
    exact (start_at hq hp hx (fun y ↦ y.cumulative w)).symm.trans (cum_step hq x w)
  intro k w
  exact (inside hq hp x k (fun y ↦ y.cumulative w)).symm.trans (cum_step hq (ray hq hp x (k + 1)) w)

theorem blocks_step (x : V) (c : Fin 3) (z : ℤ) :
    ((step hq x).map fun y ↦ y.blocks c z).sum =
      x.blocks (flipSector c) z + x.blocks (flipSector c) z := by
  rcases three_cases c with rfl | rfl | rfl
  · simp only [blocks_zero, pos_step, show flipSector 0 = 1 by decide, blocks_one, two_mul]
  · simp only [blocks_one, neg_step, show flipSector 1 = 0 by decide, blocks_zero, two_mul]
  simp [blocks_two, show flipSector 2 = 2 by decide]

theorem blocks_ray (hx : tip hq x) (n : ℕ) (c : Fin 3) (z : ℤ) :
    (ray hq hp x n).blocks (turn n c) z = MellinBlocks.wave n 0 (x.blocks c) z := by
  have f (a : Fin 3) : flipSector (flipSector a) = a := by revert a; decide
  apply wave_unique (fun k ↦ (ray hq hp x k).blocks (turn k c)) 0 _ _ n z
  · intro w
    have h := (start_at hq hp hx (fun y ↦ y.blocks (turn 1 c) w)).symm.trans
      (blocks_step hq x (turn 1 c) w)
    simpa only [turn_succ, turn_zero, f, ray_zero, add_zero, sub_zero] using h
  intro k w
  have h := (inside hq hp x k (fun y ↦ y.blocks (turn k c) w)).symm.trans
    (blocks_step hq (ray hq hp x (k + 1)) (turn k c) w)
  simp only [turn_succ, f, add_zero, sub_zero]
  exact h

theorem data_ray (hx : tip hq x) (h : x.Quadratic) (n : ℕ) :
    (ray hq hp x n).data = Radial.op x.data (n + 1) := by
  have hy := (quadratic_ray hq hp hx n).mpr h
  apply Radial.eq_op h.balanced hy.balanced
  · rw [data_extra, data_extra, off_ray hq hp hx]
  · rw [hy.euler, h.euler, mass_ray hq hp hx]
  · intro z
    rw [hy.cdf, h.cdf, cum_ray hq hp hx]
  · intro c k
    have H := blocks_ray hq hp hx n (turn n c) k
    rw [turn_twice, blocks, foldZ_nat] at H
    simpa [MellinBlocks.wave, foldZ_nat, blocks] using H
  intro i hi c hc k
  rw [data_high, data_high]
  have h1 : i = 0 ∨ i = 2 := by omega
  have h2 : c = 1 ∨ c = 2 := by omega
  rcases h2 with rfl | rfl
  · rcases h1 with rfl | rfl
    · rw [profile1, profile1]
      exact along hq hp hx (f := fun y ↦ y.twist.first k) (fun y ↦ first_twist_step hq y k) n
    rw [profile5, profile5]
    exact along hq hp hx (f := fun y ↦ y.twist.last k) (fun y ↦ last_twist_step hq y k) n
  simp only [profile_other, Pi.zero_apply, mul_zero]

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
