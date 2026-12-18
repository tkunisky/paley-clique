/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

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
Cumulative profiles distinguish the two convolutions and their twists in degree two.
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

def profile (z : ℤ) (x : V) := x.cumulative z

def Shift (A : Action V) (d : ℤ) : Prop :=
  ∀ z, A.act (profile z) = profile (z - d) + profile (z + d)

theorem shift_left : Shift (left (ι := ι) hq) 3 := fun z ↦ funext fun x ↦ cum_step hq x z

theorem shift_two : Shift (Vertex.left (ι := ι) hq) 2 := by
  intro z
  funext x
  have h := Vertex.cum_step hq x z
  simp only [sub_eq_add_neg, neg_neg] at h ⊢
  exact h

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

theorem shift_two_right : Shift (Vertex.right (ι := ι) hq) 0 := by
  intro z
  funext x
  simp only [sub_zero, add_zero, Pi.add_apply, Action.act, Vertex.right, Vertex.rstep,
    List.map_map, Function.comp_def, profile]
  cases z with
  | negSucc n =>
    simp only [cumulative, Vertex.first_twist_step, twist_twist, two_mul]
  | ofNat n =>
    simp only [cumulative, sum_sub, mass_twist, Vertex.mass_step, Vertex.last_twist_step,
      twist_twist]
    ring

theorem Shift.twice {A : Action (Vertex K ι)} {d : ℤ} (h : Shift A d) (z : ℤ) (x : V) :
    A.act (A.act (profile z)) x =
      x.cumulative (z - 2 * d) + x.cumulative z + (x.cumulative z + x.cumulative (z + 2 * d)) := by
  rw [h, Action.act_add, h, h]
  simp only [Pi.add_apply, profile, sub_add_cancel, add_sub_cancel_right,
    show z - d - d = z - 2 * d by ring, show z + d + d = z + 2 * d by ring]

theorem distinguish {A : Action (Vertex K ι)} {d : ℤ} {x : V}
    (hx : x.Good) (hd : Shift A d) (hl : -3 < d) (hr : d < 3) :
    ∃ f, (left hq).act ((left hq).act f) x ≠ A.act (A.act f) x := by
  have h : ∃ z, x.cumulative z ≠ 0 := by
    obtain ⟨n, hn⟩ := eventually_atTop.1 x.finite_last
    refine ⟨.ofNat n, ?_⟩
    rw [cumulative, hn n le_rfl, sub_zero]
    exact (lt_of_lt_of_le hx.extra (sub_le_self x.mass (nonneg x 1))).ne'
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

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
