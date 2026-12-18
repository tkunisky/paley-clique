/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceReflection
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
public import Paley.Arithmetic.MellinBlocksTotals

/-!
The quadratic part of the local records and its rank discrepancies.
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

def atCenter (x : V) := height K ι x.atOne

theorem atCenter_zero (x : V) : x.atCenter 0 = x.fixedAt 1 := by
  rw [atCenter, height, atOne, NecklaceTwistedOrigin.roots_card]; rfl

theorem atCenter_succ (x : V) (n : ℕ) : x.atCenter (n + 1) = x.positive n := rfl

theorem finite_first (x : V) : FiniteRow x.first := height_zero K (roots_nonzero _) ι
theorem finite_last (x : V) : FiniteRow x.last := height_zero K (roots_nonzero _) ι
theorem finite_center (x : V) : FiniteRow x.atCenter := height_zero K (roots_nonzero _) ι
theorem finite_neg (x : V) : FiniteRow x.negative := height_zero K (roots_nonzero _) ι
theorem finite_pos (x : V) : FiniteRow x.positive := x.finite_center.succ

def profiles (x : V) : Profiles :=
  ![![x.first, x.twist.first, 0], ![x.atCenter, x.negative, 0], ![x.last, x.twist.last, 0]]

theorem finite_profiles (x : V) (m c : Fin 3) : FiniteRow (x.profiles m c) := by
  fin_cases m <;> fin_cases c
  · exact x.finite_first
  · exact x.twist.finite_first
  · exact Eventually.of_forall (fun _ ↦ rfl)
  · exact x.finite_center
  · exact x.finite_neg
  · exact Eventually.of_forall (fun _ ↦ rfl)
  · exact x.finite_last
  · exact x.twist.finite_last
  · exact Eventually.of_forall (fun _ ↦ rfl)

theorem monotone_profiles (x : V) (m c : Fin 3) (n : ℕ) :
    x.profiles m c (n + 1) ≤ x.profiles m c n := by
  fin_cases m <;> fin_cases c
  · exact height_le x.atZero n
  · exact height_le x.twist.atZero n
  · exact le_rfl
  · exact height_le x.atOne n
  · exact height_le x.atMinus n
  · exact le_rfl
  · exact height_le x.atInf n
  · exact height_le x.twist.atInf n
  · exact le_rfl

def data (x : V) := fromProfiles x.off x.profiles x.finite_profiles

theorem data_high (x : V) (m c : Fin 3) (n : ℕ) :
    x.data.eval (high m c n) = x.profiles m c n := from_high _ _ _ _ _ _

theorem data_point (x : V) (m c : Fin 3) (n : ℕ) :
    x.data.eval (point m c n) = x.profiles m c n - x.profiles m c (n + 1) := by
  rw [point_eval, data_high, data_high]

theorem data_extra (x : V) : x.data.eval Arithmetic.extra = x.off := from_extra _ _ _

theorem data_head (x : V) (m c : Fin 3) : head x.data m c = x.profiles m c 0 := by
  rw [head, ← high_zero, data_high]

theorem data_nonnegative {x : V} (he : 0 ≤ x.off) : x.data.Nonnegative :=
  nn_record he x.monotone_profiles _

theorem data_rank (x : V) (m : Fin 3) : Arithmetic.rk x.data m =
    total (x.profiles m 0) + total (x.profiles m 1) := by
  rw [data, from_rank, Fin.sum_univ_three]
  have h : x.profiles m 2 = 0 := by fin_cases m <;> rfl
  rw [h, show total 0 = 0 by simp [MellinBlocks.total], add_zero]

/-- A signed discrepancy. Its sign is not used. -/
def gap (x : V) (m : Fin 3) := x.size - Arithmetic.rk x.data m

def Quadratic (x : V) : Prop := ∀ m, x.gap m = 0

theorem gap_zero (x : V) : x.gap 0 = x.size - (total x.first + total x.twist.first) := by
  rw [gap, data_rank]; rfl

theorem gap_two (x : V) : x.gap 2 = x.size - (total x.last + total x.twist.last) := by
  rw [gap, data_rank]; rfl

theorem gap_one (x : V) : x.gap 1 = x.defect 1 - (total x.positive + total x.negative) := by
  have h : total x.positive + x.fixedAt 1 = total x.atCenter := by
    rw [← atCenter_zero]
    exact x.finite_center.total_succ
  rw [gap, data_rank, defect]
  change x.size - (total x.atCenter + total x.negative) = _
  omega

variable {x : Vertex K ι}

theorem Quadratic.rank (h : x.Quadratic) (m : Fin 3) : Arithmetic.rk x.data m = x.size :=
  (sub_eq_zero.mp (h m)).symm

theorem Quadratic.balanced (h : x.Quadratic) : Balanced x.data :=
  fun m ↦ (h.rank m).trans (h.rank 0).symm

theorem Quadratic.tt (h : x.Quadratic) : Arithmetic.tt x.data = x.mass + x.fixedAt 1 := by
  rw [Arithmetic.tt, h.rank, data_extra, off, defect]
  ring

theorem Quadratic.parabolic (h : x.Quadratic) :
    x.data.eval (Arithmetic.parabolic (evenSign 0)) = x.p := by
  rw [eval_parabolic, h.tt, data_head, data_head, data_head]
  change x.mass + x.fixedAt 1 - (x.first 0 + x.atCenter 0 + x.last 0) = _
  rw [first_zero, atCenter_zero, last_zero, mass]
  ring

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
