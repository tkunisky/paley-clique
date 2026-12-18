/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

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
There is at most one fork on the outward path, and it can occur only at defect two.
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

theorem no_more {l : List V} (ha : a ≠ 0) (hx : 0 < x.defect a)
    (e : (step hq x).Perm (y :: l)) (he : 2 * x.defect a = y.defect a) : l = [] := by
  have h := step_sum hq e ha
  cases l with
  | nil => rfl
  | cons z l =>
    rw [List.map_cons, List.sum_cons] at h
    have := pos hq ha hx (show z ∈ step hq x from e.mem_iff.mpr (by simp))
    have := sum_nonneg l a
    omega

theorem singleton (ha : a ≠ 0) (hx : 0 < x.defect a) (hy : y ∈ step hq x)
    (he : 2 * x.defect a = y.defect a) : step hq x = [y] := by
  obtain ⟨l, hl⟩ := split hy
  rw [no_more hq ha hx hl he] at hl
  exact List.perm_singleton.mp hl

theorem fork (ha : a ≠ 0) (hx : 1 ≤ x.defect a) (hy : y ∈ step hq x)
    (he : y.defect a = x.defect a + 1) (hd : Ahead x y) :
    ∃ z, Ahead y z ∧ y.defect a ≤ z.defect a ∧
      ((step hq y).Perm [x, z] ∨
        (y.defect a = 2 ∧ z.defect a = 2 ∧
          ∃ w, (step hq y).Perm [x, z, w] ∧ step hq w = [y])) := by
  obtain ⟨z, l, hg, hl⟩ := split_back hq hy hd
  have hz := Ahead.monotone hq ha (hl.mem_iff.mpr (by simp)) hg
  refine ⟨z, hg, hz, ?_⟩
  have e := step_sum hq hl ha
  cases l with
  | nil => exact Or.inl hl
  | cons w l =>
    simp only [List.map_cons, List.sum_cons] at e
    have hw : w ∈ step hq y := hl.mem_iff.mpr (by simp)
    have h1 := half hq ha hw
    have h2 := sum_nonneg l a
    have h3 : l = [] := by
      cases l with
      | nil => rfl
      | cons v l =>
        rw [List.map_cons, List.sum_cons] at h2 e
        have := half hq ha (show v ∈ step hq y from hl.mem_iff.mpr (by simp))
        have := sum_nonneg l a
        omega
    subst l
    exact Or.inr ⟨by omega, by omega, w, hl, singleton hq ha (by omega) (step_back hq hw)
      (by omega)⟩

theorem seed_start (hp : ringChar K % 4 = 1) (h : x.Seed a c d)
    (h0 : a ≠ 0) (h1 : c ≠ 0) (h2 : d ≠ 0) (ha : a ≠ c) (hb : a ≠ d) (hc : c ≠ d) :
    ∃ y z, step hq x = [y] ∧ y.defect a = 2 ∧ Ahead y z ∧
      ((step hq y).Perm [x, z] ∨ (z.defect a = 2 ∧ (step hq y).Perm [x, z, x])) := by
  obtain ⟨y, hy⟩ := seed_single hq hp h h0 ha hb hc
  have hx := h.unit a (by simp)
  have e := defect_step hq x h0
  simp only [hy, hx, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    mul_one] at e
  have hn : x.cumulative (-1) ≠ 0 := by
    rw [← h.good.quad.cdf, h.data]
    rw [show (-1 : ℤ) = -((0 : ℕ) + 1 : ℤ) by norm_num, MellinBlocks.cdf_first]
    decide
  obtain ⟨v, hv, hd⟩ := ahead hq (x := x) ⟨_, hn⟩
  rw [hy, List.mem_singleton] at hv
  subst v
  obtain ⟨z, hz, _, hg⟩ := fork hq h0 (by omega : 1 ≤ x.defect a)
    (show y ∈ step hq x by simp [hy]) (by omega) hd
  refine ⟨y, z, hy, e, hz, hg.imp_right ?_⟩
  rintro ⟨-, he, w, hw, hw'⟩
  rw [seed_inj hq hp h h0 h1 h2 ha hb hc (hw'.trans hy.symm)] at hw
  exact ⟨he, hw⟩

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
