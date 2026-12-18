/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferencePhysical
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
public import Paley.Arithmetic.MellinBlocksWeights

/-!
The endpoint profiles along an entire ray.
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

open MellinBlocks

variable {x : Vertex K ι}

theorem Quadratic.euler (h : x.Quadratic) : Mellin.euler x.data = x.mass := by
  rw [Mellin.euler, h.rank, data_extra, data_head, profile2, atCenter_zero, off, defect]
  ring

def cumulative (x : V) : ℤ → ℤ
  | .negSucc n => x.first n
  | .ofNat n => x.mass - x.last n

theorem Quadratic.cdf (h : x.Quadratic) : MellinBlocks.cdf x.data = x.cumulative := by
  funext z
  cases z with
  | negSucc n =>
    change MellinBlocks.cdf x.data (-(n + 1 : ℤ)) = x.first n
    rw [cdf_first, data_high, profile0]
  | ofNat n =>
    change MellinBlocks.cdf x.data n = x.mass - x.last n
    rw [cdf_last, h.euler, data_high, profile4]

theorem cum_j (x : V) (z : ℤ) : (j hq x).cumulative z = x.cumulative (z + 1) := by
  cases z with
  | negSucc n =>
    cases n with
    | zero =>
      change (j hq x).first 0 = x.mass - x.last 0
      rw [first_zero, last_zero, z_j, mass]
      ring
    | succ n => exact first_j hq x n
  | ofNat n =>
    change (j hq x).mass - (j hq x).last n = x.mass - x.last (n + 1)
    rw [last_j, mass_j]

theorem cum_ji (x : V) (z : ℤ) : (ji hq x).cumulative z = x.cumulative (z - 1) := by
  simpa only [j_ji, sub_add_cancel] using (cum_j hq (ji hq x) (z - 1)).symm

theorem cum_step (x : V) (z : ℤ) :
    ((step hq x).map fun y ↦ y.cumulative z).sum =
      x.cumulative (z + -2) + x.cumulative (z - -2) := by
  suffices h : ((step hq x).map fun y ↦ y.cumulative z).sum =
      (ji hq (ji hq x)).cumulative z + (j hq (j hq x)).cumulative z by
    rw [h, cum_ji, cum_ji, cum_j, cum_j, show z - 1 - 1 = z + -2 by ring,
      show z + 1 + 1 = z - -2 by ring]
  cases z with
  | negSucc n => exact (first_step hq x n).trans (add_comm ..)
  | ofNat n =>
    simp only [cumulative, sum_sub, mass_step, last_step, mass_ji, mass_j]
    ring

theorem cum_ray (hx : tip hq x) (n : ℕ) (z : ℤ) :
    (ray hq x n).cumulative z = wave n (-2) x.cumulative z := by
  apply wave_unique (fun k ↦ (ray hq x k).cumulative) (-2) _ _ n z
  · intro w
    exact (start_at hq hx (fun y ↦ y.cumulative w)).symm.trans (cum_step hq x w)
  intro k w
  exact (inside hq x k (fun y ↦ y.cumulative w)).symm.trans (cum_step hq (ray hq x (k + 1)) w)

def blocks (x : V) (c : Fin 3) (z : ℤ) := x.data.eval (central c (foldZ z))

theorem blocks_zero (x : V) (z : ℤ) : x.blocks 0 z = x.positive (foldZ z) := by
  rw [blocks, central, data_high, profile2]
  rfl

theorem blocks_one (x : V) (z : ℤ) : x.blocks 1 z = x.negative (foldZ z) := by
  rw [blocks, central, data_high, profile3]
  rfl

theorem blocks_two (x : V) (z : ℤ) : x.blocks 2 z = 0 := by
  rw [blocks, central, data_high, profile_other]
  rfl

theorem blocks_step (x : V) (c : Fin 3) (z : ℤ) :
    ((step hq x).map fun y ↦ y.blocks c z).sum =
      x.blocks (flipSector c) (z + 1) + x.blocks (flipSector c) (z - 1) := by
  rcases three_cases c with rfl | rfl | rfl
  · simp only [blocks_zero, pos_step, foldZ_step, show flipSector 0 = 1 by decide, blocks_one]
  · simp only [blocks_one, neg_step, foldZ_step, show flipSector 1 = 0 by decide, blocks_zero]
  simp [blocks_two, show flipSector 2 = 2 by decide]

theorem blocks_ray (hx : tip hq x) (n : ℕ) (c : Fin 3) (z : ℤ) :
    (ray hq x n).blocks (turn n c) z = wave n 1 (x.blocks c) z := by
  have f (a : Fin 3) : flipSector (flipSector a) = a := by revert a; decide
  apply wave_unique (fun k ↦ (ray hq x k).blocks (turn k c)) 1 _ _ n z
  · intro w
    have h := (start_at hq hx (fun y ↦ y.blocks (turn 1 c) w)).symm.trans
      (blocks_step hq x (turn 1 c) w)
    simpa only [turn_succ, turn_zero, f, ray_zero] using h
  intro k w
  have h := (inside hq x k (fun y ↦ y.blocks (turn k c) w)).symm.trans
    (blocks_step hq (ray hq x (k + 1)) (turn k c) w)
  simp only [turn_succ, f]
  exact h

theorem data_ray (hx : tip hq x) (h : x.Quadratic) (n : ℕ) :
    (ray hq x n).data = opMellin x.data (n + 1) := by
  have hy := (quadratic_ray hq hx n).mpr h
  apply eq_op h.balanced hy.balanced
  · rw [data_extra, data_extra, off_ray hq hx]
  · rw [hy.euler, h.euler, mass_ray hq hx]
  · intro z
    rw [hy.cdf, h.cdf, cum_ray hq hx]
  · intro c k
    have H := blocks_ray hq hx n (turn n c) k
    rw [turn_twice, blocks, foldZ_nat] at H
    exact H
  intro i hi c hc k
  rw [data_high, data_high]
  have h1 : i = 0 ∨ i = 2 := by omega
  have h2 : c = 1 ∨ c = 2 := by omega
  rcases h2 with rfl | rfl
  · rcases h1 with rfl | rfl
    · rw [profile1, profile1]
      exact along hq hx (f := fun y ↦ y.twist.first k) (fun y ↦ first_twist_step hq y k) n
    rw [profile5, profile5]
    exact along hq hx (f := fun y ↦ y.twist.last k) (fun y ↦ last_twist_step hq y k) n
  simp only [profile_other, Pi.zero_apply, mul_zero]

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
