/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubePairing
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
An upper bound for the second moment, using only the conference contraction.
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

omit [Fact (ringChar K ≠ 2)] in
theorem J_energy (hq : q % 4 = 1) (f : K → ℝ) :
    ∑ t : Kˣ, (J δ⁻¹ f t.val) ^ 2 ≤ ∑ t : Kˣ, (f t.val) ^ 2 := by
  let v (t : Kˣ) := chi ℝ t.val * f t.val
  have he (t : Kˣ) : J δ⁻¹ f t.val = -((confTorusOp K *ᵥ v) t) := by
    rw [J, H, neg_mul, Matrix.mulVec, dotProduct, ← sum_erase_add _ _ (mem_univ (0 : K)),
      ← units_sum, mask_zero, sub_zero, sub_self, chi_zero, zero_mul, mul_zero, add_zero, mul_sum]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun s _ ↦ ?_)
    rw [AppendixASheaf.confTorusOp_apply hq, mask_zero, sub_zero]
    simp only [v, chi, mul_assoc]
  simp only [he, neg_sq]
  have h := (matOpNormLe_confTorusOp hq).2 v
  rw [one_pow, one_mul, dotProduct, dotProduct] at h
  simp only [← sq] at h
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun t _ ↦ ?_))
  rw [show v t = _ from rfl, mul_pow, chi_sq t.ne_zero, one_mul]

omit [Fact (ringChar K ≠ 2)] in
theorem B_energy (hq : q % 4 = 1) :
    ∑ t : Kˣ, (-(δ⁻¹ ^ 3) * cubeSum ℝ t.val) ^ 2 ≤ 1 := by
  let f (t : K) : ℝ := if t = 1 then 1 else 0
  have he (t : Kˣ) : J δ⁻¹ (J δ⁻¹ (J δ⁻¹ f)) t = -(δ⁻¹ ^ 3) * cubeSum ℝ t.val := by
    rw [J_three hq, convolve]
    simp [f, show ∀ x : Kˣ, x.val = 1 ↔ x = 1 from fun x ↦
      ⟨fun h ↦ Units.ext h, fun h ↦ by simp [h]⟩, ite_mul]
  simp_rw [← he]
  refine (J_energy hq _).trans ((J_energy hq _).trans ((J_energy hq _).trans ?_))
  simp [f, show ∀ x : Kˣ, x.val = 1 ↔ x = 1 from fun x ↦
    ⟨fun h ↦ Units.ext h, fun h ↦ by simp [h]⟩]

include hq in
omit [Fact (ringChar K ≠ 2)] in
theorem entry_energy :
    ∑ t : Kˣ, Cube.entry t ^ 2 ≤ 1 + (q : ℝ)⁻¹ := by
  have he (t : Kˣ) : Cube.entry t ^ 2 ≤
      (-(δ⁻¹ ^ 3) * cubeSum ℝ t.val) ^ 2 + if t = 1 then (q : ℝ)⁻¹ else 0 := by
    by_cases ht : t = 1
    · subst t
      simp only [Cube.entry, cubeSign, Units.val_one, sub_self, chi_zero, zero_mul, mul_zero,
        ite_true, zero_sub, neg_sq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q)]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have hn : (1 : K) - t.val ≠ 0 := sub_ne_zero.mpr fun h ↦ ht (Units.ext h.symm)
    rw [Cube.entry, cubeSign, ite_eq_right ht, ite_eq_right ht, sub_zero, add_zero,
      ← mul_assoc, mul_pow, mul_pow, chi_sq hn, mul_one, mul_pow]
  refine (sum_le_sum fun t _ ↦ he t).trans ?_
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _)]
  exact add_le_add_left (B_energy hq) _

include hq in
omit [Fact (ringChar K ≠ 2)] in
theorem trace_two : (op K 2).trace ≤ 1 := by
  have h : kernel K 2 1 ≤ (q : ℝ)⁻¹ := by
    rw [kernel, Pi.sub_apply, kernel, kernel, mconv, unitDelta, ite_eq_left rfl]
    simp only [one_mul, entry_inv hq, ← sq]
    linarith [entry_energy hq]
  rw [op, trace_convMat]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  rw [← div_eq_mul_inv, div_le_one (by positivity), Fintype.card_units]
  exact_mod_cast Nat.sub_le _ _

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
