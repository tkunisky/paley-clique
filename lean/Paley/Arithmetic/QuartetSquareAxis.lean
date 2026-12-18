/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareSlide
public import Paley.Arithmetic.SquareAxisFinite
public import Paley.Arithmetic.JacobiCubeAxis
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
Three kinds of Mellin insertion, with either choice of twist.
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

namespace QuartetSquare

open MellinBlocks
open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping

variable {x y : Vertex K ι} {P R : Frame} {m n : ℕ} {w : List (Fin 4)}
variable {r s : MonodromyRecord}

def NewAxis (ι : E →+* ℂ) (r : MonodromyRecord) :=
  ∃ x : Vertex K ι, ∃ n, Start hq x ∧ 0 < n ∧ edge x n = r

def Axis (ι : E →+* ℂ) (r : MonodromyRecord) :=
  NewAxis hq ι r ∨ Third.Axis hq ι r

theorem Start.active (hx : Start hq x) (hm : 0 < m) : SquareAxis.Active (edge x m) (m+1) :=
  ⟨hx.edge_cof hq _, by omega, x.data, hx.cof hq, rfl⟩

theorem NewAxis.active (h : NewAxis hq ι r) : ∃ d, SquareAxis.Active r d := by
  obtain ⟨u,d,hu,hd,rfl⟩ := h
  exact ⟨_, hu.active hq hd⟩

theorem Axis.other (h : Axis hq ι r) : ∃ e, SquareAxis.Other r e := by
  rcases h with h|h
  · obtain ⟨d,hd⟩ := h.active hq
    exact ⟨_,.inr (.inr hd)⟩
  obtain ⟨d,hd⟩ := h.other hq
  exact ⟨d,hd.elim Or.inl (fun h ↦ .inr (.inl h))⟩

theorem NewAxis.spin (h : NewAxis hq ι r) (a : Bool) :
    NewAxis hq ι ((Frame.spin a).put r) := by
  obtain ⟨x,m,hx,hm,rfl⟩ := h
  exact ⟨_,_,hx.turnOver hq a,hm,hx.edge_turn hq a _⟩

theorem Axis.spin (h : Axis hq ι r) (a : Bool) : Axis hq ι ((Frame.spin a).put r) := by
  rcases h with h|h
  · exact .inl (h.spin hq a)
  exact .inr (h.spin hq a)

def slideRecord (r : MonodromyRecord) := opMask (Arithmetic.step r 0) true false

theorem NewAxis.translate (h : NewAxis hq ι r) : NewAxis hq ι (slideRecord r) := by
  obtain ⟨x,m,hx,hm,rfl⟩ := h
  exact ⟨_,_,hx.by_ji hq,hm,hx.edge_ji hq _⟩

theorem Axis.translate (h : Axis hq ι r) : Axis hq ι (slideRecord r) := by
  rcases h with h|h
  · exact .inl (h.translate hq)
  exact .inr (h.translate hq)

theorem NewAxis.slide (h : NewAxis hq ι r) {a : Fin 4} (ha : P.fixes a) :
    ∃ t, NewAxis hq ι t ∧
      Arithmetic.step (P.put r) a = ((Frame.axis true).thenDo P).put t := by
  obtain ⟨x,m,hx,hm,rfl⟩ := h
  obtain ⟨z,-,hz,hs⟩ := hx.slide hq m ha
  exact ⟨_, ⟨_,_,hz,hm,rfl⟩, hs⟩

theorem Axis.slide (h : Axis hq ι r) {a : Fin 4} (ha : P.fixes a) :
    ∃ t, Axis hq ι t ∧
      Arithmetic.step (P.put r) a = ((Frame.axis true).thenDo P).put t := by
  rcases h with h|h
  · obtain ⟨u,hu,he⟩ := h.slide hq ha
    exact ⟨u,.inl hu,he⟩
  obtain ⟨u,hu,he⟩ := h.slide hq ha
  exact ⟨u,.inr hu,he⟩

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
