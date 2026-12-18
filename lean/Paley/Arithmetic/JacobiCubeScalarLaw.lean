/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeColumnAverage
public import Paley.Arithmetic.MellinConferenceAveraging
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
All positive Chebyshev moments vanish at the square-root rate.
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

namespace Third

open MellinBlocks AppendixAAdmissible AppendixAMellinStep AppendixAL2 AppendixAColumnL2
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics
  (vecNorm vecNorm_nonneg vecNorm_neg vecNorm_mulVec_le)
open Paley.FreeProb.AmalgamatedCentering Finset
open scoped Matrix

variable [DecidableEq K]
local notation "δ" => Real.sqrt (q : ℝ)
local notation "A₁" => algebraMap K (L 1)
local notation "M" => Matrix Kˣ Kˣ ℝ
local notation "nK" => (Fintype.card Kˣ : ℝ)
variable {x y z : Vertex K ι} {a c d : K}

omit [Fact (ringChar K ≠ 2)] [DecidableEq K] in
theorem two_points (hq : q % 4 = 1) : ∃ c d : K, away c ∧ away d ∧ c ≠ d := by
  classical
  have hq' := Fintype.one_lt_card (α := K)
  obtain ⟨c, -, he⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({0, 1} : Finset K).card < (Finset.univ : Finset K).card by
      grw [Finset.card_insert_le]; rw [Finset.card_singleton, Finset.card_univ]; omega)
  obtain ⟨d, -, hf⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({0, 1, c} : Finset K).card < (Finset.univ : Finset K).card by
      grw [Finset.card_insert_le, Finset.card_insert_le]
      rw [Finset.card_singleton, Finset.card_univ]
      omega)
  simp only [mem_insert, mem_singleton, not_or] at he hf
  exact ⟨c, d, he, ⟨hf.1, hf.2.1⟩, Ne.symm hf.2.2⟩

include hq in
theorem scalar (hp : ringChar K % 4 = 1) {n : ℕ} (hn : 0 < n) :
    |kernel K n 1| ≤ 100 ^ n * 540056 / δ := by
  obtain ⟨c, d, h1, h2, hc⟩ := two_points hq
  have he := obs_sum hq hp h1 h2 hc hn
  rw [op, trace_convMat, abs_mul, abs_of_nonneg (by positivity : 0 ≤ nK)] at he
  refine le_of_mul_le_mul_left (he.trans ?_) (by positivity : 0 < nK)
  have hs := sqrt_units (K := K)
  have ht : 70008 ≤ nK * (140016 / δ) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 100 ^ n)]

include hq in
omit [Fact (ringChar K ≠ 2)] in
theorem character_mean [Fintype (MulChar K ℂ)] (n : ℕ) :
    (Fintype.card (MulChar K ℂ) : ℝ)⁻¹ * ∑ η : MulChar K ℂ, chebUHalf n (Cube.multiplier η).re =
      kernel K n 1 := by
  have e := sum_mellinTransform (fun t ↦ (kernel K n t : ℂ))
  simp_rw [eigen hq] at e
  have h := congrArg Complex.re e
  simp only [Complex.re_sum, Complex.ofReal_re, Complex.mul_re, Complex.natCast_im,
    Complex.natCast_re, zero_mul, sub_zero] at h
  rw [h, inv_mul_cancel_left₀ (by positivity)]

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
