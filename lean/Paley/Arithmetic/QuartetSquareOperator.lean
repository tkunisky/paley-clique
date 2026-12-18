/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareSeedRay
public import Paley.Arithmetic.JacobiCubeOperator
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
Chebyshev recurrence and the norm of the centered square.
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

namespace QuartetSquare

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
theorem entry_inv (t : Kˣ) : QuartetSquare.entry t⁻¹ = QuartetSquare.entry t := by
  rw [entry, entry, Units.val_inv_eq_inv_val, signal_inv _ t.ne_zero]

def chebKernel (K : Type) [Field K] [Fintype K] [DecidableEq K] : ℕ → Kˣ → ℝ
  | 0 => unitDelta
  | 1 => QuartetSquare.entry
  | n + 2 => mconv QuartetSquare.entry (chebKernel K (n + 1)) - chebKernel K n

def op (K : Type) [Field K] [Fintype K] [DecidableEq K] (n : ℕ) := convMat (chebKernel K n)

section
omit [Fact (ringChar K ≠ 2)]

theorem op_zero : op K 0 = 1 := by rw [op, chebKernel, convMat_unitDelta]
theorem op_one : op K 1 = convMat QuartetSquare.entry := by rw [op, chebKernel]

theorem op_rec (n : ℕ) : op K (n + 2) = op K 1 * op K (n + 1) - op K n := by
  rw [op, chebKernel, convMat_sub, ← convMat_mul, op_one, op, op]

theorem op_apply (s t : Kˣ) : op K 1 s t = QuartetSquare.entry (s * t⁻¹) := by
  rw [op_one, convMat_apply, ← entry_inv, mul_inv_rev, inv_inv]

theorem eigen (η : MulChar K ℂ) (n : ℕ) :
    mellinTransform (fun t ↦ (chebKernel K n t : ℂ)) η =
      (chebUHalf n (QuartetSquare.multiplier η).re : ℂ) := by
  have e : ((QuartetSquare.multiplier η).re : ℂ) = QuartetSquare.multiplier η := by
    exact Complex.conj_eq_iff_re.mp (QuartetSquare.real η)
  induction n using Nat.twoStepInduction with
  | zero => rw [chebKernel, u_zero, Complex.ofReal_one]; exact sum_mulChar_unitDelta _
  | one => rw [chebKernel, u_one, e]; rfl
  | more n ih ih' =>
    have h := sum_mulChar_mconv (QuartetSquare.entry (K := K)) (chebKernel K (n + 1)) η
    rw [chebKernel, eq_sub_of_add_eq (u_succ _ _), Complex.ofReal_sub, Complex.ofReal_mul,
      e, ← ih, ← ih', mul_comm _ (QuartetSquare.multiplier η)]
    simp only [mellinTransform, Pi.sub_apply, Complex.ofReal_sub, mul_sub, sum_sub_distrib, h,
      QuartetSquare.multiplier]

theorem energy [Fintype (MulChar K ℂ)] (v : Kˣ → ℝ) :
    (∑ η, ‖mellinTransform (fun t ↦ (v t : ℂ)) η‖ ^ 2) =
      (Fintype.card (MulChar K ℂ) : ℝ) * (v ⬝ᵥ v) := by
  simpa only [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, ← sq, dotProduct] using
    mellin_inner (fun x ↦ (v x : ℂ)) (fun x ↦ (v x : ℂ))

theorem op_mul (v : Kˣ → ℝ) : op K 1 *ᵥ v = mconv v QuartetSquare.entry := by
  funext t
  simp only [Matrix.mulVec, dotProduct, op_apply, mconv, mul_comm (v _)]

end

include hq in
theorem op_bound : Quartet.matOpNormLe (op K 1) 2 := by
  let := Fintype.ofFinite (MulChar K ℂ)
  refine ⟨by norm_num, fun v ↦ ?_⟩
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < Fintype.card (MulChar K ℂ))
  rw [← energy, mul_left_comm, ← energy, Finset.mul_sum, op_mul]
  refine sum_le_sum fun η _ ↦ ?_
  rw [mellinTransform, sum_mulChar_mconv, norm_mul, mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (QuartetSquare.bound hq η) _) (sq_nonneg _)

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
