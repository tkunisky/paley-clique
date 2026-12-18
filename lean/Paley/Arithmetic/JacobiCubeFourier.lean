/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeOrthogonality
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
Mellin transform of the action on arithmetic constituents.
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

open Paley.FreeProb.AmalgamatedCentering Finset
local notation "M" i:max => MulChar (L(i + 1)) ℂ

def root (K : Type) [Field K] [Fintype K] (i : ℕ)
    (η : MulChar (galoisExtension K (i + 1)) ℂ) := (Cube.multiplier η).re

def action (ι : E →+* ℂ) (D : W) (n : ℕ) (x : (L n)ˣ) :=
  cubeAct ((halfTwist K 2 ι : E) ^ n) (values D n) x.val

omit [Fact (ringChar K ≠ 2)] in
theorem map_entry {n : ℕ} (hn : n ≠ 0) (t : (L n)ˣ) :
    ι (cubeMultiplier (b ^ n) t) = (Cube.entry t : ℂ) := by
  have hb : ι (b ^ n) = ((Real.sqrt (Fintype.card (L n) : ℝ))⁻¹ : ℂ) := by
    have he := extension_half K (L n) ι
    rw [finrank_galoisExtension K n hn] at he
    rw [← he, map_halfTwist]
  simp only [cubeMultiplier, map_sub, map_neg, map_pow ι (_ ^ n) 3, hb, map_mul, Cube.entry,
    cubeSign, cubeSum, chi, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_intCast, Complex.ofReal_sum,
    map_intCast, map_sum, apply_ite ι, apply_ite Complex.ofReal, map_zero, Complex.ofReal_zero]

omit [Fact (ringChar K ≠ 2)] in
include hq in
theorem root_bound (i : ℕ) (η : M i) : |root K i η| ≤ 2 := by
  have : Fact (ringChar (L(i + 1)) ≠ 2) :=
    ⟨Basic.ringChar_ne_two_of_card_mod_four (Tower.card hq i)⟩
  exact (Complex.abs_re_le_norm _).trans (Cube.bound (Tower.card hq i) _)

include hq in
theorem fourier_act (x : V) (i : ℕ) (η : M i) :
    fourier ι (i + 1) (action ι x.rep (i + 1)) η =
      (root K i η : ℂ) * fourier ι (i + 1) (tor x.rep (i + 1)) η := by
  rw [root, Complex.conj_eq_iff_re.mp (Cube.real (Tower.card hq i) η), mul_comm,
    fourier, fourier, Cube.multiplier, ← mellinTransform_conv]
  apply congrArg (fun f ↦ mellinTransform f η)
  funext t
  simp only [action, cubeAct_units, convolve, map_sum, map_mul,
    map_entry (ι := ι) (Nat.succ_ne_zero i),
    MellinMultConv.conv, tor]

def residual (x y : V) (i : ℕ) : M i → ℝ :=
  cross ι (i + 1) (fun _ ↦ cubeEnds ι y.rep (i + 1)) (tor x.rep (i + 1))

theorem residual_zero (x y : V) (i : ℕ) {η : M i} (hη : η ≠ 1) :
    residual x y i η = 0 := by
  have he : (∑ t : (L(i + 1))ˣ, η t.val) = 0 := by
    rw [units_sum, sum_erase_eq_sub (mem_univ _), MulChar.sum_eq_zero_of_ne_one hη,
      MulChar.map_zero, sub_zero]
  simp only [residual, cross, fourier, mellinTransform, ← sum_mul, he, zero_mul, Complex.zero_re,
    zero_div]

include hq in
theorem test_step (x y : V) (i : ℕ) (η : M i) :
    root K i η * test x y i η =
      ((step hq y).map fun z ↦ test x z i η).sum + residual x y i η := by
  have he : action ι y.rep (i + 1) =
      (fun t ↦ ((step hq y).map fun z ↦ tor z.rep (i + 1) t).sum) +
      (fun _ ↦ cubeEnds ι y.rep (i + 1)) := by
    funext t
    simp only [Pi.add_apply, tor, step_trace hq y (Nat.succ_ne_zero i) t.ne_zero,
      signedCube, sub_add_cancel]
    rfl
  unfold residual
  rw [← cross_list, ← cross_add, ← he, test_symm]
  rw [test, cross, cross, fourier_act hq, mul_assoc, Complex.re_ofReal_mul, mul_div_assoc]

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
