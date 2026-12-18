/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceMoves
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
public import Paley.Arithmetic.MellinBlocksOrdinaryFrames

/-!
Strip conference letters at the Mellin end of a gap with an ordinary end.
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

variable {x y z : Vertex K ι} {P R : Frame} {m d : ℕ} {w : List (Fin 4)}
variable {r s : MonodromyRecord}

theorem Good.segment (h : x.Good) (g : List DetLetter) :
    Frame.Segment ((Frame.source g).put x.data) (Vertex.run hq x g).data (Frame.letters g) := by
  apply Frame.segment_gap (h.cofactor hq).2.1 _ (h.run hq g).data.symm
  intro i _
  rw [← (h.run hq (g.take i)).data]
  exact ((h.run hq (g.take i)).good.cofactor hq).2.2.2

/-- Stabilizing letters slide to the input of the ray. This keeps a genuine
vertex as cofactor even if every letter in the gap stabilizes its axis. -/
theorem Start.prior (hx : Start hq x) (hm : 0 < m)
    (h : Frame.Segment (P.put (x.edge m)) s w) : PrecededByMellin s := by
  induction w generalizing x P with
  | nil => exact h.mellin (hx.cof hq) (by omega) (by simp)
  | cons a w ih =>
    by_cases ha : P.fixes a
    · obtain ⟨z, -, hz, he⟩ := hx.slide hq m ha
      exact ih hz (h.tail he)
    exact h.mellin (hx.cof hq) (by omega) (by simpa using ha)

/-- If an ordinary output coincides with a transported Mellin output, every
letter on the Mellin side must stabilize the current axis. -/
theorem Start.bare (hx : Start hq x) (hm : 0 < m) (hr : Cofactor r) (hd : 2 ≤ d)
    (h : Frame.Segment (P.put (x.edge m)) (R.put (opOrdinary r d)) w)
    {x₀ : Vertex K ι} {k budget : ℕ} (hk : reach hq x₀ k x) (hc : k + w.length ≤ budget) :
    ∃ u : V, ∃ F : Frame, Start hq u ∧ reach hq x₀ budget u ∧
       opOrdinary (F.put r) d = u.edge m := by
  induction w generalizing x P k with
  | nil =>
    refine ⟨x, (R.thenDo P.inv).beforeOrd d, hx, reach_mono hq hk (by omega), ?_⟩
    have he : P.put (x.edge m) = R.put (opOrdinary r d) := h.eqn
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
        (P.gain (hx.cof hq) (by omega : 2 ≤ m + 1) hn) ht
    obtain ⟨z, hz, hs, he⟩ := hx.slide hq m ha
    rw [List.length_cons] at hc
    exact ih hs (h.tail he) (reach_step hq hk hz) (by omega)

theorem Start.bare_length (hx : Start hq x) (hm : 0 < m) (hr : Cofactor r) (hd : 2 ≤ d)
    (h : Frame.Segment (P.put (x.edge m)) (R.put (opOrdinary r d)) w) :
    ∃ u : V, ∃ F : Frame, Start hq u ∧ reach hq x w.length u ∧
       opOrdinary (F.put r) d = u.edge m :=
  hx.bare hq hm hr hd h (reach_self hq x) (by simp)

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
