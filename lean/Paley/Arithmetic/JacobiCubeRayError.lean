/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeColumn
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
Uniform approximation on every ray. A double return contributes one extra copy of the column.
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

theorem loss_first (hy : step hq x = [y]) (v : Kˣ → ℝ) :
    y.loss (op K 1 *ᵥ v) ≤ 96 * x.loss v := by
  have he := loss_axis hq x v
  rw [hy, List.map_singleton, List.sum_singleton] at he
  have ht := weight_neighbor hq x (show y ∈ step hq x by simp [hy])
  rw [loss]
  linarith [x.loss_size v]

theorem loss_next {f : Kˣ → ℝ}
    (he : ((step hq y).map vector).sum = z.vector + f)
    (hz : z ∈ step hq y) (v w : Kˣ → ℝ) :
    z.loss (op K 1 *ᵥ v - w) ≤ 96 * y.loss v + vecNorm (w - f) := by
  have h := loss_axis hq y v
  rw [he] at h
  have ht := weight_neighbor hq _ hz
  have hl := vecNorm_sub (op K 1 *ᵥ v - (z.vector + f)) (w - f)
  rw [show op K 1 *ᵥ v - (z.vector + f) - (w - f) = op K 1 *ᵥ v - w - z.vector
      from by abel] at hl
  rw [loss]
  linarith [y.loss_size v]

theorem Branch.loss_bound (h : Branch hq a x) (n : ℕ) (v : Kˣ → ℝ) :
    (h.v n).loss (op K n *ᵥ v) ≤ 100 ^ n * x.loss v := by
  induction n using Nat.twoStepInduction with
  | zero => rw [op_zero, Matrix.one_mulVec, h.root, pow_zero, one_mul]
  | one =>
    rw [pow_one]
    exact (loss_first hq h.start v).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (x.loss_pos v).le)
  | more n h₀ h₁ =>
    have he : ((step hq (h.v (n + 1))).map vector).sum =
        (h.v (n + 2)).vector + (h.v n).vector := by
      rw [((h.along n).map vector).sum_eq]
      simp [add_comm]
    rw [op_rec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
    refine (loss_next hq he ((h.along n).mem_iff.mpr (by simp)) _ _).trans ?_
    rw [pow_succ] at h₁
    rw [pow_succ, pow_succ]
    linarith [mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 100) n) (x.loss_pos v).le,
      (h.v n).loss_norm (op K n *ᵥ v)]

theorem double_return (hy : step hq x = [y]) (hz : (step hq y).Perm [x, z, x]) :
    z.loss (op K 2 *ᵥ x.vector - x.vector) ≤ 100 ^ 2 * x.weight := by
  have he : ((step hq y).map vector).sum = z.vector + (x.vector + x.vector) := by
    rw [(hz.map vector).sum_eq]
    simp [add_left_comm]
  have ht := loss_next hq he (hz.mem_iff.mpr (by simp))
    (op K 1 *ᵥ x.vector) (x.vector + x.vector)
  have hi := loss_first hq hy x.vector
  rw [loss_self] at hi
  rw [op_rec 0, op_zero, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, sub_sub]
  rw [sub_self, show vecNorm (0 : Kˣ → ℝ) = 0 by simp [vecNorm]] at ht
  linarith [x.weight_pos]

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
