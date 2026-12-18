/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceMixedSegment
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

/-!
Predecessors at both kinds of insertion and the alternative of a unit defect.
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

variable {x y : Vertex K ι} {r : MonodromyRecord} {m d a b : ℕ} {g : List DetLetter}

def HasOne (x : V) := ∃ P, Region P ∧ x.Has P 1

def Prior (r : MonodromyRecord) (req : Bool) :=
  PrecededByOrdinary r req ∨ PrecededByMellin r

/-- Before an ordinary insertion we must retain a conference letter in the
previous ordinary gap. Before a Mellin insertion we may translate the cofactor. -/
def Past (r : MonodromyRecord) (req : Bool) :=
  ∀ h : List DetLetter, (req = true → ∀ g, (recordNF (g ++ h)).confWord =
    (recordNF g).confWord) → Prior (applyOpenPath r (h.map .det)) req

def Origin (x : V) (req : Bool) := x.HasOne ∨ Past x.data req

theorem Past.frame (h : Past r true) (F : Frame) : Prior (F.put r) true := by
  obtain ⟨g, he, hg⟩ := F.relabel
  rw [← he]
  exact h g fun _ ↦ hg

theorem Past.move (h : Past r false) (g : List DetLetter) :
    Past (applyOpenPath r (g.map .det)) false := by
  intro w _
  rw [← applyOpenPath_append, ← List.map_append]
  exact h _ (by simp)

theorem Past.here (h : Past r false) : Prior r false := h [] (by simp)

theorem Past.reached (hx : x.Good) (h : Past x.data false) (hr : reach hq x m y) :
    Prior y.data false := by
  obtain ⟨n, -, hn⟩ := hr
  have ht (inv : Bool) := (h.move (drift inv n)).here
  simp only [(translate_many hq hx _ _).2] at ht
  rcases hn with rfl|rfl
  · exact ht false
  exact ht true

theorem Good.after_ordinary (h : x.Good) (hr : Cofactor r) (hd : 2 ≤ d)
    (he : x.data = opOrdinary r d) (g : List DetLetter) (req : Bool)
    (hg : req = true → (recordNF g).confWord ≠ []) :
    Past (Vertex.run hq x g).data req := by
  intro w hw
  rw [(h.run hq g).data, ← applyOpenPath_append, ← List.map_append,
    ← (h.run hq (g ++ w)).data]
  have hs := h.segment hq (g ++ w)
  rw [he] at hs
  refine .inl (hs.ordinary hr hd _ fun hreq ↦ Frame.letters_ne ?_)
  rw [hw hreq]
  exact hg hreq

theorem Start.after_mellin (hx : Start hq x) (hm : 0 < m) (hy : y.Good)
    {P : Frame} (he : y.data = P.put (x.edge m)) (g : List DetLetter) (req : Bool) :
    Past (Vertex.run hq y g).data req := by
  intro w _
  rw [(hy.run hq g).data, ← applyOpenPath_append, ← List.map_append,
    ← (hy.run hq (g ++ w)).data]
  have hs := hy.segment hq (g ++ w)
  rw [he, ← Frame.put_then] at hs
  exact .inr (hx.prior hq hm hs)

theorem past_insertBoth (h : x.Good) (hx : ready hq x) (hab : 0 < a + b)
    (g : List DetLetter) (req : Bool) :
    Past (run hq (insertBoth hq x a b) g).data req :=
  (start_last hq h hx a b).after_mellin hq (last_pos hab) (h.insertBoth hq hx a b)
    (last_eq hq h hx a b) g req

theorem origin_last (h : x.Good) (hx : ready hq x) (ho : x.Origin false) (a b : ℕ) :
    (lastBase hq x a b).Origin false := by
  cases b with
  | zero => exact ho
  | succ b =>
    cases a with
    | zero =>
      change x.twist.Origin false
      rcases ho with ⟨P, hp, he⟩|ht
      · exact .inl ⟨P, hp, ((h.byTwist).moves hp 1).mpr he⟩
      right
      rw [data_twist]
      exact ht.move [.mask true false]
    | succ a =>
      have hs : Start hq x := ⟨h, hx.1⟩
      refine .inr (hs.after_mellin hq (Nat.succ_pos a)
        ((good_ray hq hx.1 (a + 1)).mpr h).twist (P := Frame.axis true) ?_ [] false)
      rw [data_twist, hs.actual hq]
      exact (Frame.axis_put true _).symm

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
