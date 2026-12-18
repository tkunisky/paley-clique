/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceSymmetry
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
public import Paley.Arithmetic.MellinBlocksFinite

/-!
Removing one stabilizing conference involution on actual constituents.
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
variable (hq : Fintype.card K % 4 = 1)

open MellinBlocks

open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping

variable {x y z : Vertex K ι}

structure Start (x : V) : Prop where
  good : x.Good
  base : tip hq x

theorem Start.by_j (h : Start hq x) : Start hq (Vertex.j hq x) :=
  ⟨h.good.j hq, tip_j hq h.base⟩

theorem Start.by_ji (h : Start hq x) : Start hq (Vertex.ji hq x) :=
  ⟨h.good.ji hq, tip_ji hq h.base⟩

theorem Start.by_rev (h : Start hq x) : Start hq x.rev :=
  ⟨h.good.rev hq, tip_rev hq h.base⟩

def edge (x : V) (n : ℕ) := opMellin x.data (n + 1)

theorem Start.actual (h : Start hq x) (n : ℕ) : (ray hq x n).data = x.edge n :=
  data_ray hq h.base h.good.quad n

include hq in
theorem Start.cof (h : Start hq x) : Cofactor x.data := h.good.cofactor hq

include hq in
theorem Start.edge_cof (h : Start hq x) (n : ℕ) : Cofactor (x.edge n) := by
  rw [← h.actual hq]
  exact ((good_ray hq h.base n).mpr h.good).cofactor hq

theorem Start.turned (h : Start hq x) (n : ℕ) :
    x.rev.edge n = (Frame.spin true).put (x.edge n) := by
  rw [← (h.by_rev hq).actual hq, ← h.actual hq, ← rev_ray hq h.base, data_rev hq]
  exact (Frame.swap_put _).symm

theorem Start.edge_ji (h : Start hq x) (n : ℕ) :
    (ji hq x).edge n = opMask (Arithmetic.step (x.edge n) 0) true false := by
  rw [← (h.by_ji hq).actual hq, ← h.actual hq, ← ji_ray hq h.base, ji, data_twist,
    ((good_ray hq h.base n).mpr h.good).quad.data_conf hq]

theorem Start.shift_ji (h : Start hq x) (n : ℕ) :
    (Frame.axis true).put ((ji hq x).edge n) = Arithmetic.step (x.edge n) 0 := by
  rw [Frame.axis_put, h.edge_ji hq]
  simp only [ite_true, opMask_eq_opMaskF, opMaskF_involutive]

theorem Start.shift_j (h : Start hq x) (n : ℕ) :
    (Frame.axis true).put ((j hq x).edge n) = Arithmetic.step (x.edge n) 2 := by
  have e := (h.by_j hq).shift_ji hq n
  rw [ji_j, Frame.axis_put, ite_eq_left rfl, opMask_eq_opMaskF] at e
  rw [Frame.axis_put, ite_eq_left rfl, opMask_eq_opMaskF]
  change opMaskF (x.edge n) 2 = _ at e
  have g := congrArg (fun r ↦ Arithmetic.step r 0) e
  simp only [step_opMaskF, xorFin4_zero_right, conferenceStep_involutive] at g
  change opMaskF ((j hq x).edge n) 2 = _
  rw [← g, opMaskF_involutive]

theorem Start.slide (h : Start hq x) (n : ℕ) {P : Frame} {a : Fin 4} (ha : P.fixes a) :
    ∃ z : V, (z = j hq x ∨ z = ji hq x) ∧ Start hq z ∧
      Arithmetic.step (P.put (x.edge n)) a = ((Frame.axis true).thenDo P).put (z.edge n) := by
  obtain ⟨b, he, hf, -⟩ := P.step_put (h.edge_cof hq n).2.1 a
  have hb := hf.mp ha
  rcases (show ∀ b, oddSign b 1 = 0 → b = 0 ∨ b = 2 by decide) b hb with rfl | rfl
  · exact ⟨ji hq x, Or.inr rfl, h.by_ji hq, by rw [he, Frame.put_then, h.shift_ji hq]⟩
  exact ⟨j hq x, Or.inl rfl, h.by_j hq, by rw [he, Frame.put_then, h.shift_j hq]⟩

/-- At most n Jacobi moves, with inverse moves canceled. -/
def reach (x : V) (n : ℕ) (z : V) : Prop :=
  ∃ i ≤ n, z = (j hq)^[i] x ∨ z = (ji hq)^[i] x

theorem reach_self (x : V) : reach hq x 0 x := ⟨0, le_rfl, Or.inl rfl⟩

theorem reach_mono {m n : ℕ} (h : reach hq x m y) (hm : m ≤ n) : reach hq x n y := by
  obtain ⟨i, hi, hv⟩ := h
  exact ⟨i, hi.trans hm, hv⟩

theorem reach_step {n : ℕ} (h : reach hq x n y) (hz : z = j hq y ∨ z = ji hq y) :
    reach hq x (n + 1) z := by
  obtain ⟨i, hi, hv⟩ := h
  rcases hv with rfl | rfl <;> rcases hz with rfl | rfl
  · exact ⟨i + 1, by omega, Or.inl (Function.iterate_succ_apply' ..).symm⟩
  · cases i with
    | zero => exact ⟨1, by omega, Or.inr rfl⟩
    | succ i =>
      exact ⟨i, by omega, Or.inl (by rw [Function.iterate_succ_apply', ji_j])⟩
  · cases i with
    | zero => exact ⟨1, by omega, Or.inl rfl⟩
    | succ i =>
      exact ⟨i, by omega, Or.inr (by rw [Function.iterate_succ_apply', j_ji])⟩
  exact ⟨i + 1, by omega, Or.inr (Function.iterate_succ_apply' ..).symm⟩

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
