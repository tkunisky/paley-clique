/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareDistinct
public import Paley.Arithmetic.SquareAxisPreparation
public import Paley.Arithmetic.SquareAxisPredecessors
public import Paley.Arithmetic.JacobiCubeSegment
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
Reduce an ordinary endpoint facing a square axis to equality of two records.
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

variable {d : ℕ}

theorem Start.bare (hx : Start hq x) (hm : 0 < m) (hr : Cofactor r) (hd : 2 ≤ d)
    (h : Frame.Segment (P.put (edge x m)) (R.put (opOrdinary r d)) w)
    {x₀ : Vertex K ι} {k budget : ℕ} (hk : reach hq x₀ k x) (hc : k + w.length ≤ budget) :
    ∃ u : V, ∃ F : Frame, Start hq u ∧ reach hq x₀ budget u ∧
       opOrdinary (F.put r) d = edge u m := by
  induction w generalizing x P k with
  | nil =>
    refine ⟨x, (R.thenDo P.inv).beforeOrd d, hx, reach_mono hq hk (by omega), ?_⟩
    have he : P.put (edge x m) = R.put (opOrdinary r d) := h.eqn
    rw [← Frame.put_ord, Frame.put_then, ← he, Frame.inv_put]
  | cons a w ih =>
    have ha : P.fixes a := by
      by_contra hn
      obtain ⟨b, hb⟩ : ∃ b, (a :: w).getLast? = some b := by
        cases e : (a :: w).getLast? with
        | none => simp at e
        | some b => exact ⟨b, rfl⟩
      have ht := R.gain_ord hr hd b
      rw [← h.eqn] at ht
      exact reversal_gain_contradiction h.red h.legal rfl hb
        ((hx.active hq hm).gain_frame hn) ht
    obtain ⟨z, hz, hs, he⟩ := hx.slide hq m ha
    rw [List.length_cons] at hc
    exact ih hs (h.tail he) (reach_step hq hk hz) (by omega)

theorem Start.bare_length (hx : Start hq x) (hm : 0 < m) (hr : Cofactor r) (hd : 2 ≤ d)
    (h : Frame.Segment (P.put (edge x m)) (R.put (opOrdinary r d)) w) :
    ∃ u : V, ∃ F : Frame, Start hq u ∧ reach hq x w.length u ∧
       opOrdinary (F.put r) d = edge u m :=
  hx.bare hq hm hr hd h (reach_self hq x) (by simp)

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
