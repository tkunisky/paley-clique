/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareKernel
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
A uniform bound after restricting the convolution kernel off the identity.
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

open Ordinary

namespace QuartetSquare

open Finset LegendreSecondMoment

local notation "δ" => Real.sqrt (q : ℝ)
local notation "β" => δ⁻¹

include hq

theorem raw_bound [DecidableEq K] (η : MulChar K ℂ) :
    ‖mellinTransform (fun x : Kˣ ↦
      -((entry x : ℂ) + if x = 1 then (β : ℂ) ^ 3 else 0)) η‖ ≤ 3 := by
  have he : mellinTransform (fun x : Kˣ ↦
      -((entry x : ℂ) + if x = 1 then (β : ℂ) ^ 3 else 0)) η =
      -(multiplier η + (β : ℂ) ^ 3) := by
    simp only [multiplier, mellinTransform, mul_neg, mul_add, mul_ite, mul_zero,
      sum_add_distrib, sum_neg_distrib]
    simp
  rw [he, norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hs : 1 ≤ δ := Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos (α := K))
  linarith [bound hq η, pow_le_one₀ (show 0 ≤ β by positivity) (inv_le_one_of_one_le₀ hs) (n := 3)]

theorem kernel_bound (ι : E →+* ℂ) (n : ℕ) (hn : n ≠ 0) (η : MulChar (L n) ℂ) :
    ‖mellinTransform (fun x ↦ ι ((kernel hq ι).extend.traceFunction n (gmPoint K n x))) η‖ ≤
      3 := by
  have hc := extension_card hq hn
  have : Fact (ringChar (L n) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hc⟩
  refine le_trans (le_of_eq ?_) (raw_bound hc η)
  congr 2
  funext x
  have hsq : Real.sqrt ((q : ℝ) ^ n) = Real.sqrt q ^ n := by
    rw [← Real.sqrt_sq (show 0 ≤ Real.sqrt q ^ n by positivity), ← pow_mul,
      mul_comm n, pow_mul, Real.sq_sqrt (by positivity)]
  have hu : Fintype.card (L n) = q ^ n := by
    rw [← Nat.card_eq_fintype_card, nat_card_galoisExtension _ _ hn, Nat.card_eq_fintype_card]
  rw [kernel_trace hq ι hn, map_neg, map_add, map_mul, map_neg, map_pow, map_halfTwist,
    entry, hu, Nat.cast_pow, hsq]
  simp only [signal, map_add, map_sub, map_mul, map_one, map_pow, map_halfTwist, map_intCast,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_inv, Complex.ofReal_one, Complex.ofReal_intCast,
    inv_pow]
  split_ifs <;> simp only [map_one, map_zero, Complex.ofReal_one, Complex.ofReal_zero,
    map_pow, map_halfTwist, inv_pow]

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
