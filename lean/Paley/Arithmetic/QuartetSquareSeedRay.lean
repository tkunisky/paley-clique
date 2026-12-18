/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareSeed
public import Paley.Arithmetic.JacobiCubeAhead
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
At each step, two roots of negative weight account for the predecessor and one successor.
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

variable {x y : Vertex K ι} {a c d : K}

structure Link (a : K) (x y : V) : Prop where
  mem : y ∈ step hq x
  rise : y.defect a = x.defect a + 1
  low : (lowest hq x a).card = 1
  high : (lowest hq y a).card = 1

theorem Link.continue_on (ha : a ≠ 0) (h : Link hq a x y) :
    ∃ z, Link hq a y z ∧ (step hq y).Perm [x, z] := by
  have hs : ((step hq y).map fun z ↦ (lowest hq z a).card).sum ≤ 2 := by
    rw [← card_pool, sum_lowest hq y ha, slight, Multiset.card_add, Multiset.card_map]
    have hf := Multiset.card_le_card
      (Multiset.filter_le (fun u ↦ ‖ι u‖ < 1) ((lowest hq y a).map (b⁻¹ * ·)))
    rw [Multiset.card_map, h.high] at hf
    change (lowest hq y a).card + _ ≤ _
    rw [h.high]
    exact Nat.add_le_add_left hf 1
  have hn : lowest hq y a ≠ 0 := Multiset.card_pos.mp (by rw [h.high]; decide)
  have hu (z : V) (hz : z ∈ step hq y) : 0 < (lowest hq z a).card :=
    Multiset.card_pos.mpr (low_preserved hq ha hn hz)
  obtain ⟨r, hr⟩ := Third.split (step_back hq h.mem)
  have hd := defect_step hq y ha
  rw [(hr.map _).sum_eq, List.map_cons, List.sum_cons, h.low] at hs
  rw [(hr.map _).sum_eq, List.map_cons, List.sum_cons, h.rise] at hd
  cases r with
  | nil =>
    simp at hd
    have := Third.nonneg x a
    omega
  | cons z l =>
    have hz : z ∈ step hq y := hr.mem_iff.mpr (by simp)
    have hv := hu z hz
    cases l with
    | nil =>
      simp only [List.map_singleton, List.sum_singleton] at hs hd
      exact ⟨z, ⟨hz, by rw [h.rise]; omega, h.high, by omega⟩, hr⟩
    | cons w l =>
      have hw := hu w (hr.mem_iff.mpr (by simp))
      simp only [List.map_cons, List.sum_cons] at hs
      omega

structure Branch (a : K) (x : V) where
  v : ℕ → V
  root : v 0 = x
  start : step hq x = [v 1]
  along : ∀ n, (step hq (v (n + 1))).Perm [v n, v (n + 2)]
  rise : ∀ n, (v n).defect a = n + (1 : ℤ)
theorem branch (h : x.Seed a c d) (h0 : a ≠ 0)
    (ha : a ≠ c) (hb : a ≠ d) (hc : c ≠ d) : Nonempty (Branch hq a x) := by
  obtain ⟨y, hy⟩ := seed_single hq h h0 ha hb hc
  have hx := h.unit a (by simp)
  have hl : Link hq a x y := by
    have he := defect_step hq x h0
    rw [hy, List.map_singleton, List.sum_singleton, hx] at he
    have ht := seed_count hq h h0 ha hb hc
    refine ⟨by simp [hy], by omega, ?_, ?_⟩
    · rwa [low_unique hq x a ht, Multiset.card_map] at ht
    rwa [← sum_lowest hq x h0, hy, card_pool, List.map_singleton, List.sum_singleton] at ht
  let S := {p : V × V // Link hq a p.1 p.2}
  let f (p : S) : S := ⟨(p.val.2, (p.property.continue_on hq h0).choose),
    (p.property.continue_on hq h0).choose_spec.1⟩
  let s (n : ℕ) := f^[n] (⟨(x, y), hl⟩ : S)
  have hf (n : ℕ) : s (n + 1) = f (s n) := Function.iterate_succ_apply' _ _ _
  let v (n : ℕ) : V := (s n).val.1
  have hh (n : ℕ) : v (n + 1) = (s n).val.2 := by
    unfold v
    rw [hf]
  refine ⟨v, rfl, hy, ?_, ?_⟩
  · intro n
    rw [hh (n + 1), hh n, hf]
    exact ((s n).property.continue_on hq h0).choose_spec.2
  intro n
  induction n with
  | zero => rw [Nat.cast_zero, zero_add]; exact hx
  | succ n ih =>
    rw [hh, (s n).property.rise]
    change (v n).defect a + 1 = _
    rw [ih, Nat.cast_succ]

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
