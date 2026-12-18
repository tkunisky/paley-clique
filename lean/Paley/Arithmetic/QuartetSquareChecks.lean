/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareLastSwitch
public import Paley.Arithmetic.SquareAxisExtent
public import Paley.Arithmetic.JacobiCubePrepare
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
Preparation before a word with six Mellin directions.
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

def Checks (r : MonodromyRecord) : Script → Prop
  | [] => True
  | .det l :: w => Checks (applyDetLetter r l) w
  | .ordinary n :: w =>
    (PreparedAll r [.ordinary n] ∧ Third.Before r) ∧ Checks (opOrdinary r n) w
  | .mellin a b c d e f :: w =>
    (0 < a + b → PreparedAll r (.mellin a b :: Radial.trim (project w))) ∧
      (Third.LastTests (applyOpenLetter r (.mellin a b)) c d (MellinBlocks.span (project w)) ∧
        (LastTests (Third.insertRecord (applyOpenLetter r (.mellin a b)) c d)
          e f (MellinBlocks.span (project w)) ∧
          Checks (insertRecord (Third.insertRecord (applyOpenLetter r (.mellin a b)) c d) e f) w))

theorem typical_checks (hw : ValidDegrees (project w')) : Typical (fun r ↦ Checks r w') := by
  induction w' with
  | nil => exact Radial.Typical.trivial fun _ ↦ trivial
  | cons l w ih =>
    have h : ValidDegrees (mark l :: project w) := hw
    obtain ⟨hl, hv⟩ := valid_cons.mp h
    specialize ih hv
    cases l with
    | det l => exact ih.path hl
    | ordinary n =>
      exact ((Radial.Typical.old hl).and Radial.Typical.beforeOrd).and (ih.path hl)
    | mellin a b c d e f =>
      exact (Radial.Typical.old_if (Radial.valid_trim _)).and
        (((Third.typical_last c d (MellinBlocks.span (project w))).and
          (Third.typical_insert ((typical_last e f (MellinBlocks.span (project w))).and
            (typical_insert ih e f)) c d)).mellin a b)

theorem prepare (hw : AdmissibleChronological (project w')) :
    ∃ B : ℕ, ∀ r, ∃ s, Route r s B ∧ Checks s w' :=
  (typical_checks (validDegrees_of_chronological hw)).prepare

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
