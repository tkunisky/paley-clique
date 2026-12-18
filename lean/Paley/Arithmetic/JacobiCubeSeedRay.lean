/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeFork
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
A simple return makes the entire component a ray.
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

variable {x y z : Vertex K ι} {a c d : K}

structure Link (a : K) (x y : V) : Prop where
  mem : y ∈ step hq x
  ahead : Ahead x y
  low : 2 ≤ x.defect a
  rise : y.defect a = x.defect a + 1

theorem Link.continue_on (ha : a ≠ 0) (h : Link hq a x y) :
    ∃ z, Link hq a y z ∧ (step hq y).Perm [x, z] := by
  obtain ⟨hy, hd, hl, he⟩ := h
  obtain ⟨z, hz, _, hs⟩ := fork hq ha (by omega : 1 ≤ x.defect a) hy he hd
  have hp := hs.resolve_right (by rintro ⟨e, -⟩; omega)
  have e := step_sum hq hp ha
  rw [List.map_singleton, List.sum_singleton] at e
  exact ⟨_, ⟨hp.mem_iff.mpr (by simp), hz, by omega, by omega⟩, hp⟩

structure Branch (a : K) (x : V) where
  v : ℕ → V
  root : v 0 = x
  start : step hq x = [v 1]
  along : ∀ n, (step hq (v (n + 1))).Perm [v n, v (n + 2)]
  rise : ∀ n, (v n).defect a = n + (1 : ℤ)

theorem branch (ha : a ≠ 0) (hx : x.defect a = 1) (hy : step hq x = [y])
    (he : y.defect a = 2) (hd : Ahead y z) (hp : (step hq y).Perm [x, z]) :
    Nonempty (Branch hq a x) := by
  have ez := step_sum hq hp ha
  rw [List.map_singleton, List.sum_singleton] at ez
  have hl : Link hq a y z := ⟨hp.mem_iff.mpr (by simp), hd, he.ge, by omega⟩
  let S := {p : V × V // Link hq a p.1 p.2}
  let f (p : S) : S := ⟨(p.val.2, (p.property.continue_on hq ha).choose),
    (p.property.continue_on hq ha).choose_spec.1⟩
  let s (n : ℕ) := f^[n] (⟨(y, z), hl⟩ : S)
  have hc (n : ℕ) : s (n + 1) = f (s n) := Function.iterate_succ_apply' _ _ _
  let v : ℕ → V
    | 0 => x
    | n + 1 => (s n).val.1
  have hh (n : ℕ) : v (n + 2) = (s n).val.2 := by
    change (s (n + 1)).val.1 = _
    rw [hc]
  refine ⟨v, rfl, hy, ?_, ?_⟩
  · rintro (_ | n)
    · rw [hh]
      exact hp
    rw [hh (n + 1), hh n, hc]
    exact ((s n).property.continue_on hq ha).choose_spec.2
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simpa only [Nat.cast_zero, zero_add] using hx
  | one => exact he
  | more n _ ih =>
    rw [hh, (s n).property.rise]
    change (v (n + 1)).defect a + 1 = _
    rw [ih]
    push_cast
    ring

theorem alternative (hp : ringChar K % 4 = 1) (h : x.Seed a c d)
    (h0 : a ≠ 0) (h1 : c ≠ 0) (h2 : d ≠ 0) (ha : a ≠ c) (hb : a ≠ d) (hc : c ≠ d) :
    Nonempty (Branch hq a x) ∨
      ∃ y z, step hq x = [y] ∧ (step hq y).Perm [x, z, x] ∧ z.defect a = 2 := by
  obtain ⟨y, z, hy, he, hd, hs⟩ := seed_start hq hp h h0 h1 h2 ha hb hc
  rcases hs with he' | ⟨hz, hw⟩
  · exact Or.inl (branch hq h0 (h.unit a (by simp)) hy he hd he')
  exact Or.inr ⟨_, _, hy, hw, hz⟩

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
