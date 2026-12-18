/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareAxis
public import Paley.Arithmetic.JacobiCubeDistinct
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
A gap outside the stabilizer separates the centered square from all six directions.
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

theorem NewAxis.distinct (hr : NewAxis hq ι r) (hs : Axis hq ι s) (hn : P.Normal)
    (he : P.put r = s) : False := by
  obtain ⟨_,h⟩ := hr.active hq
  obtain ⟨_,h'⟩ := hs.other hq
  obtain ⟨_,ht⟩ := (hr.translate hq).active hq
  obtain ⟨_,ht'⟩ := (hs.translate hq).other hq
  exact SquareAxis.reflect ht ht' (Frame.reflect_flip h.out.2.1 (SquareAxis.finite h h' hn he))

theorem NewAxis.no_bridge (hr : NewAxis hq ι r) (hs : Axis hq ι s)
    (h : Frame.Bridge P R r s w) : False := by
  suffices ∀ l : ℕ, w.length ≤ l → False by exact this _ le_rfl
  intro l hl
  induction l generalizing r s P R w with
  | zero =>
    have e : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    obtain ⟨a,c,_,hT,he⟩ := Frame.normal h
    exact (hr.spin hq a).distinct hq (hs.spin hq c) hT he
  | succ l ih =>
    cases w with
    | nil => exact ih hr hs h (by simp)
    | cons a w =>
      by_cases h1 : P.fixes a
      · obtain ⟨z,hz,he⟩ := hr.slide hq h1
        exact ih hz hs (h.cut h1 (Frame.same_axis _ _) he) (by simp at hl; omega)
      obtain ⟨c, v, he⟩ : ∃ c v, (a :: w).reverse = c :: v := by
        cases h' : (a :: w).reverse with
        | nil => simp at h'
        | cons c v => exact ⟨c, v, rfl⟩
      have hb : (a :: w).getLast? = some c := by rw [← List.head?_reverse, he]; rfl
      have h2 : R.fixes c := by
        by_contra hn
        obtain ⟨_,hz⟩ := hr.active hq
        obtain ⟨_,hu⟩ := hs.other hq
        have ht := (SquareAxis.Other.gain hu hn).le
        rw [← h.eqn] at ht
        exact reversal_gain_contradiction h.red h.legal rfl hb (hz.gain_frame h1) ht
      have hv := congrArg List.length he
      simp only [List.length_cons, List.length_reverse] at hl hv
      have ht := h.reverse
      rw [he] at ht
      obtain ⟨z, hz, hstep⟩ := hs.slide hq h2
      exact ih hr hz (ht.cut h2 (Frame.same_axis _ _) hstep).reverse
        (by rw [List.length_reverse]; omega)

theorem NewAxis.separate (hr : NewAxis hq ι r) (hs : Axis hq ι s)
    (h : Frame.Bridge P R s r w) : False := hr.no_bridge hq hs h.reverse

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
