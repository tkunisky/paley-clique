/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareGrowth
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
The convolution of a column differs from its successors by a constant vector.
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

theorem map_axis (x : V) (t : Kˣ) :
    (ι (squareAct b (values x.rep 1) (A₁ t.val))).re = (op K 1 *ᵥ x.vector) t := by
  rw [squareAct,
    map_mul, map_neg, map_sum, Finset.mul_sum, Complex.re_sum, Matrix.mulVec,
    dotProduct]
  symm
  refine Fintype.sum_equiv ((Equiv.mulLeft t⁻¹).trans
    (Units.mapEquiv (degreeOneEquiv K).toMulEquiv).toEquiv) _ _ fun u ↦ ?_
  obtain ⟨s, rfl⟩ := (Equiv.mulLeft t).surjective u
  simp only [Equiv.trans_apply, Equiv.coe_mulLeft, inv_mul_cancel_left]
  change op K 1 t (t * s) * x.vector (t * s) =
    (-ι b * ι (signal b (A₁ s.val) * values x.rep 1 (A₁ t.val * A₁ s.val))).re
  rw [op_apply, mul_inv_rev, mul_left_comm t, mul_inv_cancel, mul_one,
    entry, Units.val_inv_eq_inv_val, signal_inv _ s.ne_zero, map_mul, base_signal,
    map_halfTwist, ← Complex.ofReal_inv, ← Complex.ofReal_neg,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    mul_assoc, vector, Units.val_mul, ← map_mul]
  rfl

include hq

theorem axis_formula (x : V) (t : Kˣ) :
    (op K 1 *ᵥ x.vector) t =
      ((step hq x).map vector).sum t + (ι (cubeEnds ι x.rep 1)).re := by
  have he := step_trace hq x one_ne_zero ((map_ne_zero (A₁)).mpr t.ne_zero)
  rw [signedSquare, pow_one] at he
  rw [← map_axis, (sub_eq_iff_eq_add.mp he.symm), map_add, Complex.add_re]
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
  exact (Complex.abs_re_le_norm _).trans (Third.ends_bound hq x)

theorem loss_axis (x : V) (v : Kˣ → ℝ) :
    vecNorm (op K 1 *ᵥ v - ((step hq x).map vector).sum) ≤ 26 * x.loss v := by
  refine (loss_step (op_bound hq) x v _).trans ?_
  unfold loss
  linarith [axis_error hq x, vecNorm_nonneg (v - x.vector)]

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
