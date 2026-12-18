/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareWordAverage
public import Paley.Arithmetic.QuartetSquareLinearPreparation
public import Paley.Arithmetic.JacobiCubeWordCancellation
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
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
Open-word cancellation with all three commuting Mellin pairs.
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

open MellinBlocks AppendixAAdmissible AppendixAMellinStep AppendixAL2 AppendixAColumnL2
open SquareAxis (Token Script project mark amplification extent)
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics
  (vecNorm vecNorm_nonneg vecNorm_neg vecNorm_mulVec_le)
open scoped Matrix

variable [DecidableEq K]
local notation "δ" => Real.sqrt (q : ℝ)
local notation "M" => Matrix Kˣ Kˣ ℝ
local notation "nK" => (Fintype.card Kˣ : ℝ)
variable {x y z : Vertex K ι} {w : Script}

theorem estimate (hp : ringChar K % 4 = 1) {N : ℕ}
    (ha : AdmissibleChronological (project w)) (hprep : ∀ r, ∃ s, Route r s N ∧ Checks s w) :
    |(eval hq w.reverse).trace / nK| * δ ≤ Third.budget N (extent w) := by
  obtain hs | hs := lt_or_ge q (12 * N + 4)
  · have hpos : 0 < nK := by positivity
    have h : |(eval hq w.reverse).trace / nK| ≤ 100 ^ extent w := by
      rw [← product_trace, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, mul_comm]
      exact AppendixAAdmissible.abs_trace_le_card_mul_of_matOpNormLe (product_norm hq w)
    have hr : (q : ℝ) < 12 * (N : ℝ) + 4 := by exact_mod_cast hs
    have hd : δ ≤ 32 * (N : ℝ) + 14 := sqrt_le_card.trans (by linarith)
    unfold Third.budget
    rw [mul_comm]
    exact (mul_le_mul hd h (abs_nonneg _) (by positivity)).trans (le_add_of_nonneg_right
      (by positivity))
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  obtain ⟨h⟩ := comparison hq hp ι ha hprep hs
  exact h.estimate

/-- The constant may depend on the word. It is independent of the field. -/
theorem open_word (w : Script) (h : SquareAxis.Valid w) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (hf : Fintype.card F % 4 = 1),
        ringChar F % 4 = 1 →
        |(eval hf w).trace / (Fintype.card Fˣ : ℝ)| ≤ C / Real.sqrt (Fintype.card F : ℝ) := by
  have ha := (SquareAxis.reverse_valid w).mpr h
  obtain ⟨N, hr⟩ := prepare ha
  refine ⟨Third.budget N (extent w.reverse), by unfold Third.budget; positivity, ?_⟩
  intro F _ _ _ hf hp
  let : Fact (ringChar F ≠ 2) := ⟨by omega⟩
  rw [le_div_iff₀ (by positivity)]
  simpa only [List.reverse_reverse] using estimate hf hp ha hr

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
