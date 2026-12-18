/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareLocalTests
public import Paley.Arithmetic.JacobiCubeLinearPreparation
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
A linear bound for preparing all six directions.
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
open SquareAxis (extent)
open AppendixAUnified AppendixAWeil AppendixAWeil.QuadraticVariation

theorem limited_checks (hw : ValidDegrees (project w')) :
    Limited (34 * (w'.length - span (project w'))) (8 + 21 * extent w')
      (fun r ↦ Checks r w') := by
  induction w' with
  | nil => exact Radial.Limited.trivial fun _ ↦ trivial
  | cons l w ih =>
    have h : ValidDegrees (mark l :: project w) := hw
    obtain ⟨hl, hv⟩ := valid_cons.mp h
    specialize ih hv
    have hs := SquareAxis.span_length w
    have hw' := SquareAxis.length_extent hv
    rw [SquareAxis.extent_cons, List.length_cons,
      show project (l :: w) = mark l :: project w from rfl]
    cases l with
    | det l =>
      simp only [SquareAxis.mark, MellinBlocks.span, SquareAxis.length]
      have hp := ih.path hl
      rw [wordComplexity_cons, wordComplexity_nil, SquareAxis.mark, OpenLetter.complexity] at hp
      exact hp.weaken (by omega) (by omega)
    | ordinary n =>
      have hz : ValidDegrees [.ordinary n] := hl
      have ht := ((Radial.Limited.old hz).and Radial.Limited.beforeOrd).and (ih.path hz)
      simp only [wordComplexity_cons, wordComplexity_nil, OpenLetter.complexity,
        List.length_cons, List.length_nil] at ht
      simp only [SquareAxis.mark, MellinBlocks.span, SquareAxis.length]
      exact ht.weaken (by omega) (by omega)
    | mellin a b c d e f =>
      have hab := hl.2 (a+c+e) (b+d+f) List.mem_cons_self
      have ht := (Radial.Limited.old_if a b (project w)).and
        (((Third.limited_last c d (span (project w))).and
          (Third.limited_insert ((limited_last e f (span (project w))).and
            (limited_insert ih e f)) c d)).mellin a b)
      simp only [SquareAxis.mark, MellinBlocks.span, SquareAxis.length]
      exact ht.weaken (by omega) (by omega)

theorem linear (hw : AdmissibleChronological (project w')) (r : MonodromyRecord) :
    ∃ s, Route r s (2200 * extent w' + 2000) ∧ Checks s w' := by
  have h := validDegrees_of_chronological hw
  obtain ⟨s, hr, hs⟩ := (limited_checks h).prepare r
  have := SquareAxis.length_extent h
  exact ⟨s, hr.weaken (by omega), hs⟩

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
