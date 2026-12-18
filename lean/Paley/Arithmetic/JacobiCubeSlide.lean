/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeSymmetry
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
Transport across a stabilizing conference move and selection of the last active axis.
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

open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping

variable {x y z : Vertex K ι}

structure Start (x : V) : Prop where
  char : ringChar K % 4 = 1
  good : x.Good
  base : tip hq x

theorem Start.by_j (h : Start hq x) : Start hq (Vertex.j hq x) :=
  ⟨h.char, h.good.j hq, tip_j hq h.char h.base⟩

theorem Start.by_ji (h : Start hq x) : Start hq (Vertex.ji hq x) :=
  ⟨h.char, h.good.ji hq, tip_ji hq h.char h.base⟩

theorem Start.by_rev (h : Start hq x) : Start hq x.rev :=
  ⟨h.char, h.good.rev hq, tip_rev hq h.char h.base⟩

def edge (x : V) (n : ℕ) := Radial.op x.data (n + 1)

theorem Start.actual (h : Start hq x) (n : ℕ) : (ray hq h.char x n).data = edge x n :=
  data_ray hq h.char h.base h.good.quad n

include hq in
theorem Start.cof (h : Start hq x) : Cofactor x.data := h.good.cofactor hq

include hq in
theorem Start.edge_cof (h : Start hq x) (n : ℕ) : Cofactor (edge x n) := by
  rw [← h.actual hq]
  exact ((good_ray hq h.char h.base n).mpr h.good).cofactor hq

theorem Start.turned (h : Start hq x) (n : ℕ) :
    edge x.rev n = (Frame.spin true).put (edge x n) := by
  rw [← (h.by_rev hq).actual hq, ← h.actual hq, ← rev_ray hq h.char h.base, data_rev hq]
  exact (Frame.swap_put _).symm

theorem Start.edge_ji (h : Start hq x) (n : ℕ) :
    edge (ji hq x) n = opMask (Arithmetic.step (edge x n) 0) true false := by
  rw [← (h.by_ji hq).actual hq, ← h.actual hq, ← ji_ray hq h.char h.base, ji, data_twist,
    ((good_ray hq h.char h.base n).mpr h.good).quad.data_conf hq]

theorem Start.shift_ji (h : Start hq x) (n : ℕ) :
    (Frame.axis true).put (edge (ji hq x) n) = Arithmetic.step (edge x n) 0 := by
  rw [Frame.axis_put, h.edge_ji hq]
  simp only [ite_true, opMask_eq_opMaskF, opMaskF_involutive]

theorem Start.shift_j (h : Start hq x) (n : ℕ) :
    (Frame.axis true).put (edge (j hq x) n) = Arithmetic.step (edge x n) 2 := by
  have e := (h.by_j hq).shift_ji hq n
  rw [ji_j, Frame.axis_put, ite_eq_left rfl, opMask_eq_opMaskF] at e
  rw [Frame.axis_put, ite_eq_left rfl, opMask_eq_opMaskF]
  change opMaskF (edge x n) 2 = _ at e
  have g := congrArg (fun r ↦ Arithmetic.step r 0) e
  simp only [step_opMaskF, xorFin4_zero_right, conferenceStep_involutive] at g
  change opMaskF (edge (j hq x) n) 2 = _
  rw [← g, opMaskF_involutive]

theorem Start.slide (h : Start hq x) (n : ℕ) {P : Frame} {a : Fin 4} (ha : P.fixes a) :
    ∃ z : V, (z = j hq x ∨ z = ji hq x) ∧ Start hq z ∧
      Arithmetic.step (P.put (edge x n)) a = ((Frame.axis true).thenDo P).put (edge z n) := by
  obtain ⟨u', he, hf, -⟩ := P.step_put (h.edge_cof hq n).2.1 a
  have hb := hf.mp ha
  rcases (show ∀ u', oddSign u' 1 = 0 → u' = 0 ∨ u' = 2 by decide) u' hb with rfl | rfl
  · exact ⟨ji hq x, Or.inr rfl, h.by_ji hq, by rw [he, Frame.put_then, h.shift_ji hq]⟩
  exact ⟨j hq x, Or.inl rfl, h.by_j hq, by rw [he, Frame.put_then, h.shift_j hq]⟩

theorem Start.turnOver (hx : Start hq x) (a : Bool) : Start hq (x.turnOver a) := by
  cases a
  · exact hx
  exact hx.by_rev hq

theorem Start.edge_turn (hx : Start hq x) (a : Bool) (n : ℕ) :
    edge (x.turnOver a) n = (Frame.spin a).put (edge x n) := by
  cases a
  · simp [Vertex.turnOver, Frame.spin, Frame.axis_put]
  exact hx.turned hq n

variable (hp : ringChar K % 4 = 1)

def lastBase (x : V) (a u' : ℕ) := if 0 < u' then (ray hq hp x a).twist else x

theorem start_last (h : x.Good) (hx : ready hq x) (a u' : ℕ) :
    Start hq (lastBase hq hp x a u') := by
  unfold lastBase
  split
  · exact ⟨hp, ((good_ray hq hp hx.1 a).mpr h).twist, tip_twist_ray hq hp hx.1 h hx.2 a⟩
  exact ⟨hp, h, hx.1⟩

theorem last_eq (h : x.Good) (hx : ready hq x) (a u' : ℕ) :
    (insertBoth hq hp x a u').data =
      (Frame.axis (decide (0 < u'))).put (edge (lastBase hq hp x a u') (lastDegree a u')) := by
  rw [← (start_last hq hp h hx a u').actual hq, Frame.axis_put]
  cases u'
  · simp [insertBoth, lastBase, lastDegree, ray_zero, twist_twist]
  · simp [insertBoth, lastBase, lastDegree, data_twist]

include hp in
theorem first_tip {t : K} (ht : t ≠ 0) (hx : x.defect t = 1) : tip hq x := by
  by_contra h
  obtain ⟨z, n, hz, hn, rfl⟩ := predecessor hq hp h
  rw [defect_ray hq hp hz n ht] at hx
  have e : (n + 1 : ℤ) ∣ 1 := ⟨_, hx.symm⟩
  have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) e
  omega

include hp in
theorem first_ready {t : K} (ht : t ≠ 0) (hx : x.defect t = 1) : ready hq x :=
  ⟨first_tip hq hp ht hx, first_tip hq hp ht ((defect_twist x ht).trans hx)⟩

theorem defect_insertBoth (h : x.Good) (hx : ready hq x) (a u' : ℕ) {t : K} (ht : t ≠ 0) :
    (insertBoth hq hp x a u').defect t = (u' + 1 : ℤ) * ((a + 1 : ℤ) * x.defect t) := by
  rw [insertBoth, defect_twist _ ht, defect_ray hq hp (tip_twist_ray hq hp hx.1 h hx.2 a) u' ht,
    defect_twist _ ht, defect_ray hq hp hx.1 a ht]

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
