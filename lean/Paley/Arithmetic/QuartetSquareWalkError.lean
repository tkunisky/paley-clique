/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareAmplification
public import Paley.Arithmetic.QuartetSquareWordMatrix
public import Paley.Arithmetic.QuartetSquareRayError
public import Paley.Arithmetic.JacobiCubeWalkError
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
Accumulate operator errors along the six-direction walk.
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

variable (hp : ringChar K % 4 = 1)

theorem loss_ray (hx : tip hq x) (n : ℕ) (v : Kˣ → ℝ) :
    (ray hq x n).loss (op K n *ᵥ v) ≤ 100 ^ n * x.loss v := by
  induction n using Nat.twoStepInduction with
  | zero => rw [op_zero, Matrix.one_mulVec, ray_zero, pow_zero, one_mul]
  | one =>
    rw [pow_one]
    exact (loss_first hq (start hq hx) v).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (x.loss_pos v).le)
  | more n h₀ h₁ =>
    have he : ((step hq (ray hq x (n + 1))).map vector).sum =
        (ray hq x (n + 2)).vector + (ray hq x n).vector := by
      rw [((interior hq x n).map vector).sum_eq]
      simp
    rw [op_rec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
    refine (loss_next hq he (ray_mem hq x (n + 1)) _ _).trans ?_
    rw [pow_succ] at h₁
    rw [pow_succ, pow_succ]
    linarith [mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 100) n) (x.loss_pos v).le,
      (ray hq x n).loss_norm (op K n *ᵥ v)]

theorem loss_both (h : x.Good) (hx : ready hq x) (a b : ℕ) (v : Kˣ → ℝ) :
    (insertBoth hq x a b).loss (both K a b *ᵥ v) ≤ 100 ^ (a + b) * x.loss v := by
  rw [both, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    insertBoth, add_comm a, pow_add, mul_assoc]
  refine (loss_twist _ _).trans
    ((loss_ray hq (tip_twist_ray hq hx.1 h hx.2 a) _ _).trans ?_)
  exact mul_le_mul_of_nonneg_left ((loss_twist _ _).trans (loss_ray hq hx.1 _ _))
    (by positivity)

theorem loss_six (h : x.Good) (hx : AllReady hq x) (hw : Visible x)
    (a b c d e f : ℕ) (v : Kˣ → ℝ) :
    (insertSix hq hp x a b c d e f).loss (six hq a b c d e f *ᵥ v) ≤
      100 ^ (a + b + (c + d) + (e + f)) * x.loss v := by
  rw [six, ← Matrix.mulVec_mulVec, insertSix, add_comm _ (e + f), pow_add, mul_assoc]
  exact (loss_both hq (Third.four_good hq hp h hx.1 a b c d)
    (intermediate hq hp h hx hw a b c d) e f _).trans (mul_le_mul_of_nonneg_left
      (Third.loss_four hq hp h hx.1 a b c d v) (by positivity))

variable {hq : Fintype.card K % 4 = 1} {hp : ringChar K % 4 = 1}

theorem Walk.loss (p : Walk hq hp x w y) (v : Kˣ → ℝ) :
    y.loss (product hq w *ᵥ v) ≤ 100 ^ extent w * x.loss v := by
  induction p generalizing v with
  | nil =>
    rw [product, Matrix.one_mulVec, show extent [] = 0 from rfl, pow_zero, one_mul]
  | @det x y d w h _ ih =>
    rw [product, ← Matrix.mulVec_mulVec, SquareAxis.extent_cons, SquareAxis.length, add_comm,
      pow_succ, mul_assoc]
    refine (ih _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (h.stable.loss_det hq d v).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (x.loss_pos v).le)
  | @ord x y n w h hx _ ih =>
    rw [product, ← Matrix.mulVec_mulVec, SquareAxis.extent_cons, add_comm _ (extent w),
      pow_add, mul_assoc, SquareAxis.length, signed]
    refine (ih _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (loss_ordinary hq hx n v).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (x.loss_pos v).le)
  | @six x y a b c d e f w h hx hw _ ih =>
    rw [product, ← Matrix.mulVec_mulVec, SquareAxis.extent_cons, add_comm, pow_add, mul_assoc]
    exact (ih _).trans (mul_le_mul_of_nonneg_left (loss_six hq hp h hx hw a b c d e f v)
      (by positivity))

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
