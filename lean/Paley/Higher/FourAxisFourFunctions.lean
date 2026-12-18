/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisVertexCompression
public import Paley.Higher.VertexReduction
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Tree.FreeProductRealization
import all Paley.Tree.FreeProductProjection
import all Paley.Tree.CliqueStateFaces
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import all Paley.FreeProb.Rows7To12ModelComparisons
import all Paley.FreeProb.Rows7To12UnconditionalComparison
import Mathlib.Tactic

/-!
Act on four coordinates by matrices of continuous functions.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.FourAxis

open Paley.Arithmetic AppendixAAdmissible AppendixAL2
open MellinByConference.Curve.Convolution.Vertex
open MellinBlocks.Radial (Token Script project extent)
open Paley.FreeProb Row5PunctureAndRuleCombinatorics Row5DetAndAltOpenPaths Row5SineDiagonalization
open AmalgamatedCentering Row10AndRow7OpenWordBridge ChartToOpenPathComparison
open Rows6And8And10ChartBridge QuartetFreeMoments
open Rows9And11And12OutlierSectorBridge CliqueFrameArithmeticBridge
open Paley.Tree Paley.Quartet Filter Topology Matrix
open scoped RealInnerProductSpace Matrix
open Rows7To12FromOpenWordCascadePush (comboWord VWeight)
open Rows7To12ModelComparisonsPush (coordinate vfun extend_eq meanV Box Four FourV atBox box_ext
  box_mul constantFour)
open Row12FromOpenWordBridge Row12AndRows911BulkMomentsPush
open Row12TwoCopyOperatorBridge WeightedInverse Row12IndependentMarkBridge
open Realization MeasureTheory
open SignedLines (quad quad_inner)
open scoped Matrix.Norms.Elementwise

noncomputable section

attribute [local instance] instPrime
open UniformSpace

variable (ho : Rate)

theorem V_chart (f : VertexAlgebra) : chart ho * V ho f = V ho f * chart ho := by
  obtain ⟨g, x, hx, _, ht⟩ := spec ho f
  refine (isClosed_eq (f := fun A : Op ho => (chart ho).comp A) (g := fun A => A.comp (chart ho))
    (continuous_const.clm_comp continuous_id)
    (continuous_id.clm_comp continuous_const)).mem_of_tendsto ht (Eventually.of_forall fun i => ?_)
  change chart ho * rep ho (x i) = rep ho (x i) * chart ho
  rw [chart, op, ← map_mul, ← map_mul]
  apply congrArg (rep ho)
  apply Subtype.ext
  funext n
  simp only [Subalgebra.coe_mul, Pi.mul_apply, elt, ev, run_promote, evalCombo_dPlusCombo, hx i n,
    Matrix.diagonal_mul_diagonal, mul_comm]

def fourAct (M : FourV) (x : Column 4 (Space ho)) : Column 4 (Space ho) :=
  WithLp.toLp 2 fun i => ∑ j, V ho (M i j) (x j)

theorem four_mul (M N : FourV) (x : Column 4 (Space ho)) :
    fourAct ho (M * N) x = fourAct ho M (fourAct ho N x) := by
  ext i
  simp only [fourAct, WithLp.ofLp_toLp, Matrix.mul_apply, map_sum, map_mul,
    _root_.sum_apply, mul_apply_eq_comp]
  rw [Finset.sum_comm]

theorem four_symmetric (M : FourV) (h : ∀ z, (atBox M z).IsHermitian) :
    SymOp (fourAct ho M) := by
  have he (i j) : M i j = M j i := by
    ext z
    exact congrArg (fun A => A i j) (Matrix.isHermitian_iff_isSymm.mp (h z)).symm
  intro x y
  simp only [PiLp.inner_apply, fourAct, sum_inner, inner_sum, V_symm ho _ _ _]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [he i j]

theorem constantFour_act (M : Four) (x : Column 4 (Space ho)) :
    fourAct ho (constantFour M) x = matrixLift M x := by
  ext i
  change (∑ j, V ho (algebraMap ℝ VertexAlgebra (M i j)) (x j)) = ∑ j, M i j • x j
  simp [Algebra.algebraMap_eq_smul_one]

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem amplifyV_pos (D : FourV) (h : ∀ z, (atBox D z).PosSemidef) :
    PosOp (fourAct ho D) := by
  have hc : Continuous (atBox D) := continuous_matrix fun i k => (D i k).continuous
  have hp (z : Box) : 0 ≤ atBox D z := Matrix.nonneg_iff_posSemidef.mpr (h z)
  let S := Rows7To12ModelComparisonsPush.entries (fun z => CFC.sqrt (atBox D z))
    (CFC.continuousOn_sqrt.comp_continuous hc hp)
  have hs := four_symmetric ho S fun z =>
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (atBox D z))).isHermitian
  have he : S * S = D := by
    apply box_ext
    intro z
    rw [box_mul]
    exact CFC.sqrt_mul_sqrt_self _ (hp z)
  intro x
  rw [← he, four_mul, ← hs]
  exact real_inner_self_nonneg

end

end Paley.Higher.FourAxis
