/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareOrdinary
public import Paley.Arithmetic.JacobiCubePreservation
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
The two end shifts agree with those of the signed cube.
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

open Third (profile Shift shift_two shift_two_right cum_neg)

theorem cum_step (x : V) (z : ℤ) :
    ((step hq x).map fun y ↦ y.cumulative z).sum =
      x.cumulative (z - 3) + x.cumulative (z + 3) := by
  suffices h : ((step hq x).map fun y ↦ y.cumulative z).sum =
      (ji hq (ji hq (ji hq x))).cumulative z + (j hq (j hq (j hq x))).cumulative z by
    rw [h, cum_ji, cum_ji, cum_ji, cum_j, cum_j, cum_j,
      show z - 1 - 1 - 1 = z - 3 by ring, show z + 1 + 1 + 1 = z + 3 by ring]
  cases z with
  | negSucc n => exact (first_step hq x n).trans (add_comm ..)
  | ofNat n =>
    simp only [cumulative, sum_sub, mass_step, last_step, mass_ji, mass_j]
    ring
theorem shift_left : Shift (left (ι := ι) hq) 3 := fun z ↦ funext fun x ↦ cum_step hq x z

theorem shift_right : Shift (right (ι := ι) hq) 0 := by
  intro z
  funext x
  simp only [sub_zero, add_zero, Pi.add_apply, Action.act, right, rstep,
    List.map_map, Function.comp_def, profile]
  cases z with
  | negSucc n =>
    simp only [cumulative, first_twist_step, twist_twist, two_mul]
  | ofNat n =>
    simp only [cumulative, sum_sub, mass_twist, mass_step, last_twist_step, twist_twist]
    ring

theorem distinguish {A : Action (Vertex K ι)} {d : ℤ} {x : V}
    (hx : x.Good) (hd : Shift A d) (hl : -3 < d) (hr : d < 3) :
    ∃ f, (left hq).act ((left hq).act f) x ≠ A.act (A.act f) x := by
  have h : ∃ z, x.cumulative z ≠ 0 := by
    obtain ⟨n, hn⟩ := eventually_atTop.1 x.finite_last
    refine ⟨.ofNat n, ?_⟩
    rw [cumulative, hn n le_rfl, sub_zero]
    exact (lt_of_lt_of_le hx.extra (sub_le_self x.mass (Third.nonneg x 1))).ne'
  obtain ⟨R, hR⟩ := cum_neg x
  obtain ⟨k, hk, hm⟩ := Int.exists_least_of_bdd
    (P := fun t ↦ x.cumulative t ≠ 0)
    ⟨-R, fun z hz ↦ le_of_not_gt fun hl ↦ hz (hR z hl)⟩ h
  have h0 (u : ℤ) (hu : u < k) : x.cumulative u = 0 :=
    by_contra fun hn ↦ hu.not_ge (hm u hn)
  refine ⟨profile (k - 6), ?_⟩
  rw [(shift_left hq).twice, hd.twice, show k - 6 + 2 * 3 = k by omega,
    h0 (k - 6 - 2 * 3) (by omega), h0 (k - 6) (by omega),
    h0 (k - 6 - 2 * d) (by omega), h0 (k - 6 + 2 * d) (by omega)]
  simpa using hk

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
