/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceAxis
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
Quantitative comparison on each Mellin ray and on both axes together.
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

open MellinBlocks
open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping

local notation "δ" => Real.sqrt (q : ℝ)
local notation "A₁" => algebraMap K (L 1)

open AppendixAAdmissible AppendixAMellinStep AppendixAL2 AppendixAColumnL2
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics
  (vecNorm vecNorm_nonneg vecNorm_neg vecNorm_mulVec_le)
open scoped Matrix

variable [DecidableEq K]
local notation "β" => (halfTwist K 2 ι : E)
local notation "M" => Matrix Kˣ Kˣ ℝ
variable {x y : Vertex K ι}

/-- Include the size of the current sheaf in the error estimate. -/
def loss (x : V) (v : Kˣ → ℝ) := vecNorm (v - x.vector) + x.weight

theorem loss_pos (x : V) (v : Kˣ → ℝ) : 0 < x.loss v :=
  add_pos_of_nonneg_of_pos (vecNorm_nonneg _) x.weight_pos

theorem loss_self (x : V) : x.loss x.vector = x.weight := by simp [loss, vecNorm]

theorem loss_norm (x : V) (v : Kˣ → ℝ) : vecNorm (v - x.vector) ≤ x.loss v :=
  le_add_of_nonneg_right x.weight_pos.le

theorem loss_size (x : V) (v : Kˣ → ℝ) : x.weight ≤ x.loss v :=
  le_add_of_nonneg_left (vecNorm_nonneg _)

theorem loss_step {A : M} {c : ℝ} (ha : Quartet.matOpNormLe A c)
    (x : V) (v g : Kˣ → ℝ) :
    vecNorm (A *ᵥ v - g) ≤ c * vecNorm (v - x.vector) + vecNorm (A *ᵥ x.vector - g) := by
  have ht := vecNorm_add_le (A *ᵥ (v - x.vector)) (A *ᵥ x.vector - g)
  refine le_trans ?_ (add_le_add_left (vecNorm_mulVec_le ha _) _)
  rw [Matrix.mulVec_sub, sub_add_sub_cancel] at ht
  rwa [Matrix.mulVec_sub]

theorem loss_axis (x : V) (v : Kˣ → ℝ) :
    vecNorm (mellinOp K hq 1 0 *ᵥ v - ((step hq x).map vector).sum) ≤ 8 * x.loss v := by
  refine (loss_step (MellinBlocks.axis_bound hq) x v _).trans ?_
  unfold loss
  linarith [axis_error hq x, vecNorm_nonneg (v - x.vector)]

theorem loss_start (hx : tip hq x) (v : Kˣ → ℝ) :
    (ray hq x 1).loss (mellinOp K hq 1 0 *ᵥ v) ≤ 26 * x.loss v := by
  have he := loss_axis hq x v
  rw [start hq hx, List.map_singleton, List.sum_singleton] at he
  have ht := weight_neighbor hq _ (ray_mem hq x 0)
  rw [ray_zero] at ht
  rw [loss]
  linarith [x.loss_size v]

theorem loss_inside (x : V) (n : ℕ) (v w : Kˣ → ℝ) :
    (ray hq x (n + 2)).loss (mellinOp K hq 1 0 *ᵥ v - w) ≤
      26 * (ray hq x (n + 1)).loss v + (ray hq x n).loss w := by
  have he := loss_axis hq (ray hq x (n + 1)) v
  rw [((interior hq x n).map vector).sum_eq, List.map_cons, List.map_singleton, List.sum_cons,
    List.sum_singleton] at he
  have ht := weight_neighbor hq _ (ray_mem hq x (n + 1))
  have hl := vecNorm_sub (mellinOp K hq 1 0 *ᵥ v -
    ((ray hq x (n + 2)).vector + (ray hq x n).vector)) (w - (ray hq x n).vector)
  rw [show mellinOp K hq 1 0 *ᵥ v - ((ray hq x (n + 2)).vector + (ray hq x n).vector) -
      (w - (ray hq x n).vector) = mellinOp K hq 1 0 *ᵥ v - w - (ray hq x (n + 2)).vector
      from by abel] at hl
  rw [loss]
  linarith [(ray hq x (n + 1)).loss_size v, (ray hq x n).loss_norm w]

theorem loss_ray (hx : tip hq x) (n : ℕ) (v : Kˣ → ℝ) :
    (ray hq x n).loss (mellinOp K hq n 0 *ᵥ v) ≤ 32 ^ n * x.loss v := by
  induction n using Nat.twoStepInduction with
  | zero => rw [zero_axis, Matrix.one_mulVec, ray_zero, pow_zero, one_mul]
  | one =>
    rw [pow_one]
    exact (loss_start hq hx v).trans (mul_le_mul_of_nonneg_right (by norm_num) (x.loss_pos v).le)
  | more n h₀ h₁ =>
    rw [axis_step, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
    refine (loss_inside hq x n _ _).trans ?_
    rw [pow_succ] at h₁
    rw [pow_succ, pow_succ]
    linarith [mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 32) n) (x.loss_pos v).le]

theorem sample_zero_mask (x : V) {t : K} (ht : t ≠ 0) :
    sample ι x.twist.rep t = chi ℝ t * sample ι x.rep t := by
  unfold sample
  rw [twist_value, values_twist _ one_ne_zero ((map_ne_zero (A₁)).mpr ht),
    map_mul, map_base_chi, Complex.re_ofReal_mul]

theorem vector_twist (x : V) : x.twist.vector = maskMat K true false *ᵥ x.vector := by
  funext t
  rw [vector, sample_zero_mask _ t.ne_zero, maskMat, Matrix.mulVec_diagonal]
  simp [vector, maskVal, chi]

theorem loss_twist (x : V) (v : Kˣ → ℝ) :
    x.twist.loss (maskMat K true false *ᵥ v) ≤ x.loss v := by
  rw [loss, loss, weight_twist, vector_twist, ← Matrix.mulVec_sub]
  refine add_le_add_left ?_ _
  simpa using vecNorm_mulVec_le (matOpNormLe_maskMat K true false) (v - x.vector)

theorem loss_both (hx : ready hq x) (a b : ℕ) (v : Kˣ → ℝ) :
    (insertBoth hq x a b).loss (mellinOp K hq a b *ᵥ v) ≤ 32 ^ (a + b) * x.loss v := by
  rw [both_axes, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    insertBoth, add_comm a, pow_add, mul_assoc]
  refine (loss_twist _ _).trans ((loss_ray hq (tip_twist_ray hq hx.2 a) _ _).trans ?_)
  exact mul_le_mul_of_nonneg_left ((loss_twist _ _).trans (loss_ray hq hx.1 _ _)) (by positivity)

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
