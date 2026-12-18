/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeGrowth
public import Paley.Arithmetic.MellinConferenceDiagonal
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
Action on a column over the base field, including the identity correction at the diagonal.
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

include hq in
theorem map_axis (x : V) (t : Kˣ) :
    (ι (cubeAct b (values x.rep 1) (A₁ t.val))).re = (op K 1 *ᵥ x.vector) t := by
  rw [cubeAct, cubeRaw, base_nonzero (fun u ↦ cubeSign E (A₁ t.val / u) * values x.rep 1 u),
    map_sub, map_mul, map_neg, map_pow, map_halfTwist, map_sum, map_mul, map_halfTwist,
    Complex.sub_re, Finset.mul_sum, Complex.re_sum, Matrix.mulVec, dotProduct]
  have he (s : Kˣ) : op K 1 t s =
      -(δ⁻¹ ^ 3) * cubeSign ℝ (t.val / s.val) - if s = t then δ⁻¹ else 0 := by
    simp only [op_apply hq, Cube.entry, mul_inv_eq_one,
      Units.val_mul, Units.val_inv_eq_inv_val, div_eq_mul_inv, eq_comm]
  simp only [he, sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  congr 1
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_mul, ← map_div₀, Cube.base_cube, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
      ← Complex.ofReal_neg, Complex.re_ofReal_mul, Complex.re_ofReal_mul, mul_assoc]
    rfl
  rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
  rfl

include hq

theorem axis_formula (x : V) (t : Kˣ) :
    (op K 1 *ᵥ x.vector) t =
      ((step hq x).map vector).sum t + (ι (cubeEnds ι x.rep 1)).re := by
  have he := step_trace hq x one_ne_zero ((map_ne_zero (A₁)).mpr t.ne_zero)
  rw [signedCube, pow_one] at he
  rw [← map_axis hq, (sub_eq_iff_eq_add.mp he.symm), map_add, Complex.add_re]
  congr 1
  generalize step hq x = l
  induction l with
  | nil => simp
  | cons y l ih =>
    rw [List.map_cons, List.sum_cons, map_add, Complex.add_re, ih, List.map_cons, List.sum_cons]
    rfl

theorem axis_error (x : V) :
    vecNorm (op K 1 *ᵥ x.vector - ((step hq x).map vector).sum) ≤ 26 * x.weight := by
  refine uniform_error (mul_nonneg (by norm_num) x.weight_pos.le) fun t ↦ ?_
  rw [Pi.sub_apply, axis_formula hq, add_sub_cancel_left]
  exact (Complex.abs_re_le_norm _).trans (ends_bound hq x)

theorem loss_axis (x : V) (v : Kˣ → ℝ) :
    vecNorm (op K 1 *ᵥ v - ((step hq x).map vector).sum) ≤ 26 * x.loss v := by
  refine (loss_step (op_bound hq) x v _).trans ?_
  unfold loss
  linarith [axis_error hq x, vecNorm_nonneg (v - x.vector)]

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
