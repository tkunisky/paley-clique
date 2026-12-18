/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeVertices
public import Paley.Arithmetic.OrdinaryLegendreStalks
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
The exact constant term after subtracting the scalar diagonal.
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

open LegendreSecondMoment Finset

omit [Fact (ringChar K ≠ 2)] in
include hq in
theorem sum_H [DecidableEq K] (c : E) (F : K → E) :
    ∑ t : K, H c F t = 0 := by
  simp only [H, ← mul_sum]
  rw [sum_comm]
  have h (x : K) : ∑ t, chi E (t - x) = 0 :=
    (Equiv.sum_comp (Equiv.subRight x) (chi E)).trans (sum_chi hq)
  simp [← sum_mul, h]

include hq in
theorem sum_trivial [DecidableEq K] {c : E} (hc : c ^ 2 * q = 1) :
    (∑ x : Kˣ, cubeMultiplier c x) = c ^ 3 * 2 := by
  have cn : c ≠ 0 := by intro h; simp [h] at hc
  let f (x : K) := -c * chi E (x - 1)
  let g := J c f
  have hg (t : K) : g t = c ^ 2 * cubicSum K t := by
    rw [show g t = _ from jacobi_legendre hq c t, legendreTraceSum, Int.cast_sum]
    rfl
  have h₀ : g 0 = -(c ^ 2) := by rw [hg, cubic_zero hq, mul_neg_one]
  have h₁ : g 1 = -(c ^ 2) := by rw [hg, cubic_one, mul_neg_one]
  have hinv (u : Kˣ) : f (u⁻¹).val = chi E u.val * f u.val := by
    unfold f
    rw [chi_J_inv hq]
    ring
  have hs : (∑ t : Kˣ, g t.val) = c ^ 2 := by
    have he := sum_H hq c (mask 0 f 0)
    change (∑ t, g t) = 0 at he
    rw [sum_split, h₀] at he
    linear_combination he
  have ht : (∑ t, mask 0 g 0 t) = c ^ 2 := by
    rw [sum_split, mask_self, zero_add, ← hs]
    simpa only [mask_zero, sub_zero, Equiv.inv_apply, J_inv hq hinv c, g] using
      (Equiv.sum_comp (Equiv.inv Kˣ) (fun t ↦ g t.val))
  have hz : J c g 0 = -(c ^ 3) := by
    rw [J, H, sum_split]
    simp only [mask_zero, sub_zero, chi_zero, zero_mul, zero_add, zero_sub, chi_neg hq]
    simp only [← mul_assoc, ← sq, show ∀ u : Kˣ, chi E u.val ^ 2 = 1 from
      fun u ↦ chi_sq u.ne_zero, one_mul, hs]
    ring
  have hu := H_H hq hc (mask 0 g 0) 1
  rw [mask_zero, sub_zero, show chi E (1 : K) = 1 by simp [chi], one_mul, h₁, ht] at hu
  change H c (J c g) 1 = _ at hu
  rw [H, sum_split, sub_zero, show chi E (1 : K) = 1 by simp [chi], one_mul, hz] at hu
  have hg' : g = fun x ↦ c ^ 2 * (legendreTraceSum K x : E) := funext (jacobi_legendre hq c)
  have hsum : (∑ x : Kˣ, cubeMultiplier c x) =
      (∑ x : Kˣ, chi E (1 - x.val) * J c g x.val) - c := by
    simp only [cubeMultiplier, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hg', jacobi_cube, cubeSign]
    ring
  rw [hsum]
  apply mul_left_cancel₀ cn
  linear_combination -hu

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
