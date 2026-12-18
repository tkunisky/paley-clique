/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceDiscrepancy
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
public import Paley.Arithmetic.MellinConferenceEnergy

/-!
Translation of the doubling identities to the rays of the actual two-generator graph.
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

open MellinConstituents

abbrev tip (x : V) := (left hq).Endpoint x
abbrev ready (x : V) := tip hq x ∧ tip hq x.twist

abbrev transient : (left (ι := ι) hq).Transient := (Correlation.joint hq).left.transient

def ray (x : V) (n : ℕ) := (left hq).ray (transient hq) x n

variable {x y : Vertex K ι}

theorem ray_zero (x : V) : ray hq x 0 = x := rfl

theorem ray_mem (x : V) (n : ℕ) : ray hq x (n + 1) ∈ step hq (ray hq x n) := by
  unfold ray
  rw [MellinConstituents.Action.ray_succ]
  exact (left hq).up_mem _ _

theorem start (hx : tip hq x) : step hq x = [ray hq x 1] :=
  (left hq).endpoint_step (transient hq) hx

theorem interior (x : V) (n : ℕ) :
    (step hq (ray hq x (n + 1))).Perm [ray hq x (n + 2), ray hq x n] := by
  unfold ray
  rw [MellinConstituents.Action.ray_succ _ _ _ (n + 1),
    MellinConstituents.Action.ray_succ _ _ _ n]
  exact (left hq).step_up _ _

theorem start_at (hx : tip hq x) (f : V → ℤ) :
    ((step hq x).map f).sum = f (ray hq x 1) := by simp [start hq hx]

theorem inside (x : V) (n : ℕ) (f : V → ℤ) :
    ((step hq (ray hq x (n + 1))).map f).sum =
      f (ray hq x (n + 2)) + f (ray hq x n) := by
  rw [((interior hq x n).map f).sum_eq]
  simp

theorem along (hx : tip hq x) {f : V → ℤ}
    (h : ∀ v, ((step hq v).map f).sum = 2 * f v) (n : ℕ) :
    f (ray hq x n) = (n + 1 : ℤ) * f x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [ray_zero]
  | one => rw [← start_at hq hx f, h]; norm_num
  | more n ih ih' =>
    have e := h (ray hq x (n + 1))
    rw [inside, ih, ih'] at e
    push_cast at e ⊢
    linear_combination e

theorem off_ray (hx : tip hq x) (n : ℕ) :
    (ray hq x n).off = (n + 1 : ℤ) * x.off := along hq hx (off_step hq) n

theorem mass_ray (hx : tip hq x) (n : ℕ) :
    (ray hq x n).mass = (n + 1 : ℤ) * x.mass := along hq hx (mass_step hq) n

theorem gap_ray (hx : tip hq x) (n : ℕ) (m : Fin 3) :
    (ray hq x n).gap m = (n + 1 : ℤ) * x.gap m :=
  along hq hx (f := fun y ↦ y.gap m) (fun y ↦ gap_step hq y m) n

theorem defect_ray (hx : tip hq x) (n : ℕ) {t : K} (ht : t ≠ 0) :
    (ray hq x n).defect t = (n + 1 : ℤ) * x.defect t :=
  along hq hx (f := fun y ↦ y.defect t) (fun y ↦ defect_step hq y ht) n

theorem stable_step_iff (hy : y ∈ step hq x) : y.Stable ↔ x.Stable :=
  ⟨fun h ↦ h.step hq (step_back hq hy), fun h ↦ h.step hq hy⟩

theorem stable_ray (x : V) (n : ℕ) : (ray hq x n).Stable ↔ x.Stable := by
  induction n with
  | zero => rfl
  | succ n ih => exact (stable_step_iff hq (ray_mem hq x n)).trans ih

theorem quadratic_ray (hx : tip hq x) (n : ℕ) :
    (ray hq x n).Quadratic ↔ x.Quadratic := by
  have h : (n + 1 : ℤ) ≠ 0 := by positivity
  simp only [Quadratic, gap_ray hq hx, mul_eq_zero, h, false_or]

structure Good (x : V) : Prop where
  stable : x.Stable
  quad : x.Quadratic
  extra : 0 < x.off

theorem good_ray (hx : tip hq x) (n : ℕ) : (ray hq x n).Good ↔ x.Good := by
  have h : (0 : ℤ) < n + 1 := by positivity
  have he : 0 < (ray hq x n).off ↔ 0 < x.off := by
    rw [off_ray hq hx, mul_pos_iff_of_pos_left h]
  exact ⟨fun hz ↦ ⟨(stable_ray hq x n).mp hz.stable, (quadratic_ray hq hx n).mp hz.quad,
    he.mp hz.extra⟩,
    fun hz ↦ ⟨(stable_ray hq x n).mpr hz.stable, (quadratic_ray hq hx n).mpr hz.quad,
    he.mpr hz.extra⟩⟩

theorem Good.twist (h : x.Good) : x.twist.Good :=
  ⟨h.stable.twist, h.quad.twist, by rw [off_twist]; exact h.extra⟩

include hq in
theorem Good.rev (h : x.Good) : x.rev.Good :=
  ⟨h.stable.rev, h.quad.rev hq, by rw [off_rev hq]; exact h.extra⟩

include hq in
theorem Good.mirror (h : x.Good) : x.mirror.Good :=
  ⟨h.stable.mirror, h.quad.mirror hq h.stable, by rw [h.stable.off_mirror hq]; exact h.extra⟩

theorem Good.conf (h : x.Good) : (conf hq x).Good :=
  ⟨h.stable.conf hq, h.quad.conf hq, by rw [off_conf]; exact h.extra⟩

theorem predecessor (hx : ¬tip hq x) :
    ∃ e n, tip hq e ∧ 0 < n ∧ ray hq e n = x := by
  obtain ⟨e, n, he, h⟩ := (left hq).exists_ray (transient hq) x
  refine ⟨e, n, he, ?_, h⟩
  by_contra! h'
  have h0 : n = 0 := by omega
  rw [h0, MellinConstituents.Action.ray_zero] at h
  exact hx (h ▸ he)

theorem right_tip : (right hq).Endpoint x ↔ tip hq x.twist := by
  change (∃ y, (step hq x.twist).map twist = [y]) ↔ (∃ y, step hq x.twist = [y])
  constructor
  · rintro ⟨y, e⟩
    have h := congrArg (List.map twist) e
    exact ⟨y.twist, by simpa [Function.comp_def, twist_twist] using h⟩
  rintro ⟨y, e⟩
  exact ⟨y.twist, by rw [e, List.map_singleton]⟩

theorem tip_twist_ray (hx : tip hq x.twist) (n : ℕ) : tip hq (ray hq x n).twist :=
  (right_tip hq).mp ((Correlation.joint hq).symm.preserves_ray ((right_tip hq).mpr hx) n)

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
