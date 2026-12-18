/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeWordCancellation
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
Uniform exponential cancellation in the total degree for the four Mellin axes.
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

open MellinBlocks AppendixAAdmissible AppendixAMellinStep AppendixAL2 AppendixAColumnL2
open Radial (Token Script project mark amplification extent)
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics
  (vecNorm vecNorm_nonneg vecNorm_neg vecNorm_mulVec_le)
open scoped Matrix

variable [DecidableEq K]
local notation "δ" => Real.sqrt (q : ℝ)
local notation "M" => Matrix Kˣ Kˣ ℝ
local notation "nK" => (Fintype.card Kˣ : ℝ)
variable {x y z : Vertex K ι} {w : Script}

theorem budget_le (n d : ℕ) :
    budget n d ≤ 41 * 100 ^ (4 * n + d + 1) := by
  have hs : (n : ℝ) + 1 ≤ 100 ^ n := by
    have h : n + 1 ≤ 100 ^ n :=
      (Nat.lt_two_pow_self (n := n)).trans_le (Nat.pow_le_pow_left (by decide) n)
    exact_mod_cast h
  have h₁ : (32 * (n : ℝ) + 14) * 100 ^ d ≤ (100 : ℝ) ^ (4 * n + d + 1) := by
    calc
      (32 * (n : ℝ) + 14) * 100 ^ d ≤ (100 ^ n * 100) * 100 ^ d :=
        mul_le_mul (by linarith) le_rfl
          (by positivity) (by positivity)
      _ = 100 ^ (n + 1 + d) := by rw [pow_add _ (n+1), pow_succ]
      _ ≤ 100 ^ (4 * n + d + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h₂ : (100 : ℝ) ^ (4 * n + d) ≤ 100 ^ (4 * n + d + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  unfold budget
  linarith
theorem budget_word (w : Script) :
    budget (2200 * extent w + 2000) (extent w) ≤
      41 * 100 ^ 8001 * (100 ^ 8801) ^ extent w := by
  refine (budget_le _ _).trans (le_of_eq ?_)
  rw [mul_assoc, ← pow_mul, ← pow_add]
  congr 2
  omega

/-- The prime-field application uses both congruences. The second ensures that the
quadratic constituent and its conjugate are distinct at every extension degree. -/
theorem uniform :
    ∃ C B : ℝ, 0 < C ∧ 1 ≤ B ∧
      ∀ (w : Script), Radial.Valid w →
        ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (hf : Fintype.card F % 4 = 1),
          ringChar F % 4 = 1 →
          |(eval hf w).trace / (Fintype.card Fˣ : ℝ)| ≤
            C * B ^ extent w / Real.sqrt (Fintype.card F : ℝ) := by
  refine ⟨41 * 100 ^ 8001, 100 ^ 8801, by positivity, one_le_pow₀ (by norm_num), ?_⟩
  intro w hw F _ _ _ hf hp
  let : Fact (ringChar F ≠ 2) := ⟨by omega⟩
  have ha := (Radial.reverse_valid w).mpr hw
  have he := (estimate hf hp ha (linear ha)).trans (budget_word w.reverse)
  rw [List.reverse_reverse, Radial.extent_reverse] at he
  exact (le_div_iff₀ (by positivity)).mpr he

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
