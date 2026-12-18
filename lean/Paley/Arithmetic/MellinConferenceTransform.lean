/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceVertices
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
# The test functions and Parseval's identity
The two factors of the inverse square root normalization are kept together.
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

open MellinConstituents

open Finset Paley.FreeProb.AmalgamatedCentering
local notation "M" i:max => MulChar (L(i + 1)) ℂ
local notation "V" => Vertex K ι

omit [Fact (ringChar K ≠ 2)] in
theorem mellin_inner [DecidableEq K] [Fintype (MulChar K ℂ)] (f g : Kˣ → ℂ) :
    ∑ η, (mellinTransform f η * conj (mellinTransform g η)).re =
      Fintype.card (MulChar K ℂ) * ∑ x, (f x * conj (g x)).re := by
  let r (x : Kˣ) := star (g x⁻¹)
  have hr (η : MulChar K ℂ) : mellinTransform r η = star (mellinTransform g η) := by
    rw [mellinTransform, mellinTransform, star_sum]
    refine Fintype.sum_equiv (Equiv.inv _) _ _ fun x ↦ ?_
    rw [Equiv.inv_apply, star_mul, ← MulChar.star_apply, MulChar.star_eq_inv, MulChar.inv_apply',
      Units.val_inv_eq_inv_val, inv_inv, mul_comm]
  have h := sum_mellinTransform (MellinMultConv.conv f r)
  simp_rw [mellinTransform_conv, hr, Complex.star_def] at h
  simpa only [MellinMultConv.conv, r, one_mul, inv_inv, Complex.star_def, Complex.re_sum,
    Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] using
    congrArg Complex.re h

def fourier (ι : E →+* ℂ) (n : ℕ) (F : (L n)ˣ → E) (η : MulChar (L n) ℂ) :=
  mellinTransform (fun x ↦ ι (F x)) η

def cross (ι : E →+* ℂ) (n : ℕ) (F G : (L n)ˣ → E) (η : MulChar (L n) ℂ) :=
  (fourier ι n F η * conj (fourier ι n G η)).re / Q ^ n

def test (x y : V) (i : ℕ) : M i → ℝ := cross ι (i + 1) (tor x.rep (i + 1)) (tor y.rep (i + 1))

omit [Fact (ringChar K ≠ 2)] in
theorem cross_mean (ι : E →+* ℂ) (i : ℕ) (F G : (L(i + 1))ˣ → E) :
    Tower.mean K i (cross ι (i + 1) F G) = dot ι (i + 1) F G := by
  classical
  let := Fintype.ofFinite (M i)
  have hp : (Fintype.card (M i) : ℝ) ≠ 0 := by positivity
  simp only [Tower.mean, LinearMap.coe_mk, AddHom.coe_mk, cross, fourier, ← sum_div,
    mellin_inner, mul_div_assoc, inv_mul_cancel_left₀ hp, dot, innerValue]

theorem test_symm (x y : V) : test x y = test y x := by
  funext i η
  simp only [test, cross, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem test_mean (x y : V) (i : ℕ) : Tower.mean K i (test x y i) =
    dot ι (i + 1) (tor x.rep (i + 1)) (tor y.rep (i + 1)) := cross_mean _ _ _ _

theorem mean_succ {f : ℕ → ℝ} {a : ℝ} (hf : Mean f a) :
    Mean (fun n ↦ f (n + 1)) a := by
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  unfold Mean at *
  have he := ((ht.const_add 1).mul (hf.comp (tendsto_add_atTop_nat 1))).sub (ht.mul_const (f 0))
  rw [add_zero, one_mul, zero_mul, sub_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, sum_range_succ', Nat.cast_add, Nat.cast_one]
  field_simp
  ring

def weight (x : V) : ℝ := (dot_self x.pure).choose

theorem weight_pos (x : V) : 0 < weight x :=
  Nat.cast_pos.mpr (dot_self x.pure).choose_spec.1

theorem test_base (x y : V) :
    Mean (fun i ↦ Tower.mean K i (test x y i)) (weight x * (Action.point x y : ℝ)) := by
  simp_rw [test_mean]
  apply mean_succ (f := fun n ↦ dot ι n (tor x.rep n) (tor y.rep n))
  by_cases h : y = x
  · subst y
    rw [Action.point_self, Int.cast_one, mul_one]
    exact (dot_self x.pure).choose_spec.2
  rw [Action.point_ne h, Int.cast_zero, mul_zero]
  exact dot_distinct x.pure y.pure fun e ↦ h (Vertex.ext e.symm)

def energy (ι : E →+* ℂ) (D : W) (n : ℕ) :=
  let f (x : (L n)ˣ) := ι (tor D n x)
  ∑ t, ‖MellinMultConv.conv f f t‖ ^ 2

theorem test_square (x : V) (i : ℕ) :
    Tower.mean K i (test x x i * test x x i) =
      energy ι x.rep (i + 1) / (Q ^ (i + 1)) ^ 2 := by
  classical
  let := Fintype.ofFinite (M i)
  have hp : (Fintype.card (M i) : ℝ) ≠ 0 := by positivity
  let f (z : (L(i + 1))ˣ) := ι (tor x.rep (i + 1) z)
  have he (η : M i) : test x x i η * test x x i η =
      ‖mellinTransform (MellinMultConv.conv f f) η‖ ^ 2 / (Q ^ (i + 1)) ^ 2 := by
    rw [mellinTransform_conv, norm_mul, mul_pow]
    simp only [test, cross, fourier, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re, f]
    ring
  simp only [Tower.mean, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply, he, ← sum_div,
    MellinMultConv.parseval, mul_div_assoc, inv_mul_cancel_left₀ hp, energy, f]

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
