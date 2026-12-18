/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceTransform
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
# Multiplication by the signed Legendre sum
The correction in the first generator is supported at the trivial character.
Twisting both inputs swaps the two generators.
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

variable (hq : Fintype.card K % 4 = 1)

theorem fourier_act (x : V) (i : ℕ) (η : M i) :
    fourier ι (i + 1) (act ι x.rep (i + 1)) η =
      (Tower.signed hq i η : ℂ) * fourier ι (i + 1) (tor x.rep (i + 1)) η := by
  let b := (halfTwist K 2 ι : E) ^ (i + 1)
  have hb : (ι b) ^ 2 = (Fintype.card (L(i + 1)) : ℂ)⁻¹ := by
    have he := congrArg ι (half_pow_sq (K := K) ι (Nat.succ_ne_zero i))
    rw [map_mul, map_pow, map_natCast, map_one] at he
    exact eq_inv_of_mul_eq_one_left he
  rw [Tower.signed, Complex.conj_eq_iff_re.mp
    (mellinSignedSum_real_of_quad (Tower.card hq i) η), mul_comm,
    fourier, fourier, mellinTransform, mellinTransform]
  refine Eq.trans ?_ (C_transform (Tower.card hq i) η hb (fun t ↦ ι (values x.rep (i + 1) t)))
  refine Finset.sum_congr rfl fun t _ ↦ congrArg (η t * ·) ?_
  simp only [act, C_units, map_sum, map_mul, map_pow, MellinByConference.signed, chi,
    map_intCast, b]

omit [Fact (ringChar K ≠ 2)] in
theorem cross_add (ι : E →+* ℂ) (n : ℕ) (F G H : (L n)ˣ → E) (η : MulChar (L n) ℂ) :
    cross ι n (F + G) H η = cross ι n F H η + cross ι n G H η := by
  simp only [cross, fourier, mellinTransform, Pi.add_apply, map_add, mul_add, sum_add_distrib,
    add_mul, Complex.add_re, add_div]

def residual (x y : V) (i : ℕ) : M i → ℝ :=
  cross ι (i + 1) (fun _ ↦ ends ι y.rep (i + 1)) (tor x.rep (i + 1))

theorem residual_zero (x y : V) (i : ℕ) {η : M i} (hη : η ≠ 1) :
    residual x y i η = 0 := by
  have he : (∑ t : (L(i + 1))ˣ, η t.val) = 0 := by
    rw [units_sum, sum_erase_eq_sub (mem_univ _), MulChar.sum_eq_zero_of_ne_one hη,
      MulChar.map_zero, sub_zero]
  simp only [residual, cross, fourier, mellinTransform, ← sum_mul, he, zero_mul, Complex.zero_re,
    zero_div]

theorem cross_list (x : V) (s : List V) (i : ℕ) (η : M i) :
    cross ι (i + 1) (fun t ↦ (s.map fun y ↦ tor y.rep (i + 1) t).sum)
      (tor x.rep (i + 1)) η = (s.map fun y ↦ test x y i η).sum := by
  induction s with
  | nil => simp [cross, fourier, mellinTransform]
  | cons z s ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [show (fun t ↦ tor z.rep (i + 1) t + (s.map fun y ↦ tor y.rep (i + 1) t).sum) =
      tor z.rep (i + 1) + (fun t ↦ (s.map fun y ↦ tor y.rep (i + 1) t).sum) from rfl,
      cross_add, ih, test_symm x z]
    rfl

theorem test_step (x y : V) (i : ℕ) (η : M i) :
    Tower.signed hq i η * test x y i η =
      ((Vertex.step hq y).map fun z ↦ test x z i η).sum + residual x y i η := by
  have he : act ι y.rep (i + 1) =
      (fun t ↦ ((Vertex.step hq y).map fun z ↦ tor z.rep (i + 1) t).sum) +
      (fun _ ↦ ends ι y.rep (i + 1)) := by
    funext t
    simp only [Pi.add_apply, tor, Vertex.step_trace hq y (Nat.succ_ne_zero i) t.ne_zero,
      signed, sub_add_cancel]
    rfl
  unfold residual
  rw [← cross_list, ← cross_add, ← he, test_symm]
  rw [test, cross, cross, fourier_act hq, mul_assoc, Complex.re_ofReal_mul, mul_div_assoc]

omit [Fact (ringChar K ≠ 2)] in
theorem twist_pair (i : ℕ) (η : M i) :
    η * Tower.twist K i * Tower.twist K i = η := by
  refine MulChar.ext fun z ↦ ?_
  rw [MulChar.mul_apply, MulChar.mul_apply, mul_assoc, Tower.twist,
    MulChar.ringHomComp_apply, ← sq, ← map_pow, quadraticChar_sq_one z.ne_zero, map_one, mul_one]

theorem fourier_twist (x : V) (i : ℕ) (η : M i) :
    fourier ι (i + 1) (tor x.twist.rep (i + 1)) η =
      fourier ι (i + 1) (tor x.rep (i + 1)) (η * Tower.twist K i) := by
  rw [fourier, fourier, mellinTransform, mellinTransform]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [tor, Vertex.twist_value, values_twist _ (Nat.succ_ne_zero i) z.ne_zero,
    chi, map_mul, map_intCast, MulChar.mul_apply, Tower.twist,
    MulChar.ringHomComp_apply, Int.coe_castRingHom, mul_assoc]
  rfl

def coeff (x y : V) (a b i : ℕ) :=
  Tower.mean K i (Tower.axis hq (a, b) i * test x y i)

theorem coeff_twist (x y : V) (a b i : ℕ) :
    coeff hq x.twist y.twist a b i = coeff hq x y b a i := by
  classical
  let := Fintype.ofFinite (M i)
  simp only [coeff, Tower.mean, LinearMap.coe_mk, AddHom.coe_mk]
  refine congrArg (_ * ·) (Fintype.sum_equiv (Equiv.mulRight (Tower.twist K i)) _ _ ?_)
  intro η
  simp only [show Equiv.mulRight (Tower.twist K i) η = η * Tower.twist K i from rfl,
    Pi.mul_apply, test, cross, fourier_twist, Tower.axis,
    twist_pair]
  rw [mul_comm (chebUHalf _ _)]

theorem u_zero (t : ℝ) : chebUHalf 0 t = 1 := by simp [chebUHalf]

theorem u_one (t : ℝ) : chebUHalf 1 t = t := by
  simp [chebUHalf, Polynomial.Chebyshev.U_one]
  ring

theorem u_succ (a : ℕ) (t : ℝ) :
    chebUHalf (a + 2) t + chebUHalf a t = chebUHalf (a + 1) t * t := by
  have he := chebUHalf_mul_eq_sum (a + 1) 1 t
  rw [show min (a + 1) 1 = 1 by omega, sum_range_succ, sum_range_one, u_one] at he
  simpa using he.symm

omit [Fact (ringChar K ≠ 2)] in
theorem axis_mul (a b i : ℕ) (f : M i → ℝ) :
    Samples.next (fun k ↦ Tower.mean K i (Tower.axis hq (k, b) i * f)) a =
      Tower.mean K i (Tower.axis hq (a, b) i * (Tower.signed hq i * f)) := by
  cases a with
  | zero =>
    rw [Samples.next]
    apply congrArg (Tower.mean K i)
    funext η
    simp only [Pi.mul_apply, Tower.axis, u_one, u_zero]
    ring
  | succ a =>
    rw [Samples.next, ← map_add]
    apply congrArg (Tower.mean K i)
    funext η
    simp only [Pi.add_apply, Pi.mul_apply, Tower.axis, ← add_mul, u_succ]
    ring

theorem coeff_list (x : V) (s : List V) (a b i : ℕ) :
    Tower.mean K i (Tower.axis hq (a, b) i * (fun η ↦ (s.map fun z ↦ test x z i η).sum)) =
      (s.map fun z ↦ coeff hq x z a b i).sum := by
  induction s with
  | nil =>
    change Tower.mean K i (Tower.axis hq (a, b) i * 0) = 0
    rw [mul_zero, map_zero]
  | cons z s ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [show (fun η ↦ test x z i η + (s.map fun w ↦ test x w i η).sum) =
      test x z i + (fun η ↦ (s.map fun w ↦ test x w i η).sum) from rfl, mul_add, map_add, ih]
    rfl

theorem coeff_step (x y : V) (a b i : ℕ) :
    Samples.next (fun k ↦ coeff hq x y k b i) a -
      ((Vertex.step hq y).map fun z ↦ coeff hq x z a b i).sum =
      Tower.axis hq (a, b) i 1 * dot ι (i + 1)
        (fun _ ↦ ends ι y.rep (i + 1)) (tor x.rep (i + 1)) := by
  have he : Tower.signed hq i * test x y i =
      (fun η ↦ ((Vertex.step hq y).map fun z ↦ test x z i η).sum) + residual x y i :=
    funext fun η ↦ test_step hq x y i η
  rw [← coeff_list]
  unfold coeff
  rw [axis_mul, he, mul_add, map_add, add_sub_cancel_left]
  have ht : Tower.axis hq (a, b) i * residual x y i =
      Tower.axis hq (a, b) i 1 • residual x y i := by
    funext η
    by_cases h : η = 1
    · subst η; rfl
    simp [residual_zero x y i h]
  rw [ht, map_smul, residual, cross_mean, smul_eq_mul]

private theorem bounded_u (a : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, |t| ≤ 2 → ‖chebUHalf a t‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).bddAbove_image
    (continuous_chebUHalf a).norm.continuousOn
  exact ⟨C, fun t ht ↦ hC ⟨t, abs_le.mp ht, rfl⟩⟩

omit [Fact (ringChar K ≠ 2)] in
theorem axis_bound (a b : ℕ) :
    ∃ C : ℝ, ∀ i η, ‖Tower.axis hq (a, b) i η‖ ≤ C := by
  obtain ⟨C, hC⟩ := bounded_u a
  obtain ⟨D, hD⟩ := bounded_u b
  have ht (i : ℕ) (η : M i) : |Tower.signed hq i η| ≤ 2 :=
    (Complex.abs_re_le_norm _).trans (norm_mellinSignedSum_le_two (Tower.card hq i) η)
  refine ⟨C * D, fun i η ↦ ?_⟩
  rw [Tower.axis, norm_mul]
  exact mul_le_mul (hC _ (ht _ _)) (hD _ (ht _ _)) (norm_nonneg _)
    ((norm_nonneg _).trans (hC 0 (by norm_num)))

theorem coeff_left (x y : V) (a b : ℕ) :
    Tendsto (fun i ↦ Samples.next (fun k ↦ coeff hq x y k b i) a -
      ((Vertex.step hq y).map fun z ↦ coeff hq x z a b i).sum) atTop (𝓝 0) := by
  simp_rw [coeff_step]
  obtain ⟨C, hC⟩ := axis_bound hq a b
  have ht := (((dot_ends y.pure x.pure).comp (tendsto_add_atTop_nat 1)).norm).const_mul C
  rw [norm_zero, mul_zero] at ht
  refine squeeze_zero_norm (fun i ↦ ?_) ht
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC _ _) (norm_nonneg _)

theorem coeff_right (x y : V) (a b : ℕ) :
    Tendsto (fun i ↦ Samples.next (fun k ↦ coeff hq x y a k i) b -
      ((Vertex.rstep hq y).map fun z ↦ coeff hq x z a b i).sum) atTop (𝓝 0) := by
  have ht := coeff_left hq x.twist y.twist b a
  simp only [coeff_twist] at ht
  have he (z : V) (i : ℕ) : coeff hq x.twist z b a i = coeff hq x z.twist a b i := by
    simpa only [Vertex.twist_twist] using coeff_twist hq x z.twist b a i
  simpa only [Vertex.rstep, List.map_map, Function.comp_def, he] using ht

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
