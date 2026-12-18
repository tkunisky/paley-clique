/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareChecks
public import Paley.Arithmetic.JacobiCubeLocalTests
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
Count the additional checks for a centered-square pair.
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
variable {v : StableVertex K ι} {a b c d e f : ℕ} {g : List DetLetter} {word : OpenPath}
variable (hp : ringChar K % 4 = 1)
open Radial (Typical)
open SquareAxis (Token Script project mark)
open AppendixAPreparation
variable {w' : Script}
open Radial (Limited)
open AppendixAUnified AppendixAWeil AppendixAWeil.QuadraticVariation

variable {U : MonodromyRecord → Prop} {t : ℕ}

theorem limited_mask (h : Limited m t U) :
    Limited m (t+2) (fun r ↦ U (opMask r true false)) :=
  h.path (valid_det [.mask true false])

theorem limited_lead (h : Limited m t U) (a b : ℕ) :
    Limited m (t + 6 + 3 * a) (fun r ↦ U (beforeLast r a b)) := by
  unfold beforeLast
  by_cases hb : 0 < b
  · simp only [ite_eq_left hb]
    by_cases ha : 0 < a
    · simp only [ite_eq_left ha]
      exact ((limited_mask h).square (Nat.succ_pos _)).weaken le_rfl (by omega)
    simp only [ite_eq_right ha]
    exact (limited_mask h).weaken le_rfl (by omega)
  simp only [ite_eq_right hb]
  exact h.weaken le_rfl (by omega)

theorem limited_insert (h : Limited m t U) (a b : ℕ) :
    Limited m (t + 15 * (a+b)) (fun r ↦ U (insertRecord r a b)) := by
  by_cases hb : 0 < b
  · have e (r : MonodromyRecord) : insertRecord r a b =
        opMask (SquareAxis.op (beforeLast r a b) (b + 1)) true false := by
      simp [insertRecord, beforeLast, hb]
    simp only [e]
    exact (limited_lead ((limited_mask h).square (Nat.succ_pos _)) a b).weaken le_rfl (by omega)
  simp only [insertRecord, ite_eq_right hb]
  by_cases ha : 0 < a
  · simp only [ite_eq_left ha]
    exact (h.square (Nat.succ_pos _)).weaken le_rfl (by omega)
  simp only [ite_eq_right ha]
  exact h.weaken le_rfl (by omega)

theorem limited_last (a b m : ℕ) :
    Limited (2 * (m+1)) (14 + 4*m + 3*a) (fun r ↦ LastTests r a b m) := by
  have h : Limited ((List.range (m+1)).length * (Fintype.card Bool * 1)) (14 + 4*m + 3*a)
      (fun r ↦ LastTests r a b m) := by
    apply Radial.Limited.all
    intro n hn
    apply Radial.Limited.every
    intro inv
    have hv := limited_lead (Radial.Limited.squared.path (valid_det (drift inv n))) a b
    rw [cost_det, drift_length] at hv
    exact hv.weaken le_rfl (by have := List.mem_range.mp hn; omega)
  simpa [mul_comm] using h

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
