/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubePrior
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
Retain the cubic predecessor through an arbitrary deterministic gap.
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

namespace Third

open MellinBlocks
open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping

variable {x y : Vertex K ι} {P R : Frame} {m n : ℕ} {w : List (Fin 4)}
variable {r s : MonodromyRecord}
local notation "S" => StableVertex K ι
variable {v : StableVertex K ι} {a b c d : ℕ} {g : List DetLetter} {word : OpenPath}

def History (r : MonodromyRecord) :=
  ∀ g : List DetLetter, Radial.Earlier (applyOpenPath r (g.map .det))

def Source (x : V) (req : Bool) := x.Origin req ∨ History x.data

theorem History.move (h : History r) (g : List DetLetter) :
    History (applyOpenPath r (g.map .det)) := by
  intro v
  rw [← applyOpenPath_append, ← List.map_append]
  exact h _

theorem History.frame (h : History r) (F : Frame) : Radial.Earlier (F.put r) := by
  obtain ⟨g, he, -⟩ := F.relabel
  rw [← he]
  exact h _

theorem History.reached (hx : x.Good) (h : History x.data) (hr : reach hq x m y) :
    Radial.Earlier y.data := by
  obtain ⟨n, -, hn⟩ := hr
  have ht (inv : Bool) := h (drift inv n)
  simp only [(translate_many hq hx _ _).2] at ht
  rcases hn with rfl|rfl
  · exact ht false
  exact ht true

theorem history_after (hp : ringChar K % 4 = 1)
    (h : x.Good) (hx : ready hq x) (hab : 0 < a + b) (g : List DetLetter) :
    History (run hq (insertBoth hq hp x a b) g).data := by
  intro v
  have hy := insert_good hq hp h hx a b
  rw [(hy.run hq g).data, ← applyOpenPath_append, ← List.map_append,
    ← (hy.run hq (g ++ v)).data]
  have hs := hy.segment hq (g ++ v)
  rw [last_eq hq hp h hx, ← Frame.put_then] at hs
  exact (start_last hq hp h hx a b).prior hq (last_pos hab) hs

theorem source_last (h : x.Good) (hx : Vertex.ready hq x) (ho : Source x false) (a b : ℕ) :
    Source (Vertex.lastBase hq x a b) false := by
  rcases ho with h₀|h₀
  · exact .inl (origin_last hq h hx h₀ a b)
  cases b with
  | zero => exact .inr h₀
  | succ b =>
    cases a with
    | zero =>
      right
      change History x.twist.data
      rw [data_twist]
      exact h₀.move [.mask true false]
    | succ a =>
      have hs : Vertex.Start hq x := ⟨h, hx.1⟩
      refine .inl (.inr (hs.after_mellin hq (Nat.succ_pos a)
        ((Vertex.good_ray hq hx.1 (a + 1)).mpr h).twist (P := Frame.axis true) ?_ [] false))
      rw [data_twist, hs.actual hq]
      exact (Frame.axis_put true _).symm

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
