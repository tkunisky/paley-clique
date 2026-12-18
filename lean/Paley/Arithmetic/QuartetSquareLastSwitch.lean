/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareQuadraticSwitch
public import Paley.Arithmetic.JacobiCubeLastSwitch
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
Check the last ordinary switch test along all reachable translations.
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

open MellinConstituents

namespace QuartetSquare

open MellinBlocks
open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping

variable {x y : Vertex K ι} {P R : Frame} {m n : ℕ} {w : List (Fin 4)}
variable {r s : MonodromyRecord}
local notation "S" => StableVertex K ι
variable {v : StableVertex K ι} {a b c d : ℕ} {g : List DetLetter} {word : OpenPath}
open Radial (Typical)

def beforeLast (r : MonodromyRecord) (a b : ℕ) :=
  if 0 < b then opMask (if 0 < a then SquareAxis.op r (a + 1) else r) true false else r

def LastTests (r : MonodromyRecord) (a b m : ℕ) :=
  ∀ n ∈ List.range (m + 1), ∀ inv,
    (applyOpenPath (beforeLast r a b) ((drift inv n).map .det)).eval SquareAxis.lastTest ≠ 0

theorem typical_mask {U : MonodromyRecord → Prop} (h : Typical U) :
    Typical (fun r ↦ U (opMask r true false)) :=
  h.path (valid_det [.mask true false])

theorem typical_lead {U : MonodromyRecord → Prop} (h : Typical U) (a b : ℕ) :
    Typical (fun r ↦ U (beforeLast r a b)) := by
  unfold beforeLast
  by_cases hb : 0 < b
  · simp only [ite_eq_left hb]
    by_cases ha : 0 < a
    · simp only [ite_eq_left ha]; exact (typical_mask h).square (Nat.succ_pos _)
    simp only [ite_eq_right ha]; exact typical_mask h
  simpa only [ite_eq_right hb]

theorem typical_insert {U : MonodromyRecord → Prop} (h : Typical U) (a b : ℕ) :
    Typical (fun r ↦ U (insertRecord r a b)) := by
  by_cases hb : 0 < b
  · have e (r : MonodromyRecord) : insertRecord r a b =
        opMask (SquareAxis.op (beforeLast r a b) (b + 1)) true false := by
      simp [insertRecord, beforeLast, hb]
    simp only [e]
    exact typical_lead ((typical_mask h).square (Nat.succ_pos _)) _ _
  simp only [insertRecord, ite_eq_right hb]
  by_cases ha : 0 < a
  · simp only [ite_eq_left ha]; exact h.square (Nat.succ_pos _)
  simpa only [ite_eq_right ha]

theorem typical_last (a b m : ℕ) : Typical (fun r ↦ LastTests r a b m) := by
  apply Radial.Typical.all
  intro n _
  apply Radial.Typical.every
  intro inv
  exact typical_lead ((Radial.Typical.test .squared).path (valid_det (drift inv n))) a b

theorem data_before (h : x.Good) (hx : ready hq x) (a b : ℕ) :
    beforeLast x.data a b = (lastBase hq x a b).data := by
  cases b with
  | zero => rfl
  | succ b =>
    cases a with
    | zero => exact (data_twist x).symm
    | succ a =>
      change opMask (SquareAxis.op x.data (a + 1 + 1)) true false =
        (ray hq x (a + 1)).twist.data
      rw [data_twist, data_ray hq hx.1 h.quad]

theorem test_last (h : x.Good) (hx : ready hq x) (hh : LastTests x.data a b m)
    (hu : reach hq (lastBase hq x a b) m y) : y.data.eval SquareAxis.lastTest ≠ 0 := by
  obtain ⟨i, hi, he⟩ := hu
  obtain ⟨inv, rfl⟩ : ∃ inv, y = (translate hq inv)^[i] (lastBase hq x a b) := by
    rcases he with e|e
    · exact ⟨false, e⟩
    exact ⟨true, e⟩
  have t := hh i (List.mem_range.mpr (by omega)) inv
  rw [data_before hq h hx, (translate_many hq (start_last hq h hx a b).good inv i).2] at t
  exact t

theorem square_ord (h : x.Good) (hx : ready hq x) (hab : 0 < a + b)
    (ht : LastTests x.data a b m) (hg : g.length ≤ m) :
    oready hq (run hq (insertBoth hq x a b) g) := by
  by_contra hy
  have hi := insert_good hq h hx a b
  obtain ⟨s, n, hs, -, hn, he, -⟩ := (hi.run hq g).good.ord_factor hq hy
  have seg := hi.segment hq g
  rw [last_eq hq h hx, ← Frame.put_then, he] at seg
  have hb := start_last hq h hx a b
  have he' : opOrdinary s.val.data (n + 1) =
      (Frame.axis false).put (opOrdinary s.val.data (n + 1)) := by simp [Frame.axis_put]
  rw [he'] at seg
  obtain ⟨u, F, hu, hr, heq⟩ :=
    hb.bare_length hq (last_pos hab) (hs.cofactor hq) (by omega : 2 ≤ n + 1) seg
  have htest := test_last hq h hx ht (reach_mono hq hr ((Frame.letters_bound _).trans hg))
  obtain ⟨h₁, h₂⟩ := SquareAxis.ordinary_match (hu.cof hq) (F.cof (hs.cofactor hq))
    (Nat.succ_le_succ (last_pos hab)) (by omega : 2 ≤ n + 1) (hu.edge_cof hq _) heq
  rw [edge, show lastDegree a b + 1 = 2 from h₁, h₂] at heq
  exact SquareAxis.last_ne htest _ heq

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
