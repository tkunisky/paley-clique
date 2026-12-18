/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisVertex
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Tree.FreeProductRealization
import all Paley.Tree.FreeProductProjection
import all Paley.Tree.CliqueStateFaces
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import all Paley.FreeProb.Rows7To12ModelComparisons
import all Paley.FreeProb.Rows7To12UnconditionalComparison
import all Paley.Higher.FourAxisSymbols
import Mathlib.Tactic

/-!
The semicircle compression of continuous functions and evaluation of chart tests.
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
open Rows7To12FromOpenWordCascadePush (compileWord poly Approx VWeight comboWord approx_combo
  symmetrize sym_eval pieceWord)
open Row12FromOpenWordBridge Row12AndRows911BulkMomentsPush
open Row12TwoCopyOperatorBridge WeightedInverse Row12IndependentMarkBridge
open Rows7To12ModelComparisonsPush (coordinate vfun chebFun coeffs approx_fun extend extend_eq
  meanV meanV_limit mean_cons)
open Realization MeasureTheory Polynomial.Chebyshev

noncomputable section

attribute [local instance] instPrime
open UniformSpace

variable (ho : Rate)

variable {ι : Type} [Fintype ι]

theorem cheb_compression (l : List (ℝ × ℕ)) (x y : Space ho) :
    ⟪away ho x, rep ho (chebElt l) (away ho y)⟫ =
      meanV (chebFun l) * ⟪away ho x, away ho y⟫ := by
  induction l with
  | nil =>
    have h : meanV (chebFun []) = 0 := integral_zero _ _
    simp [h, chebElt]
  | cons a l ih =>
    have hh : ⟪away ho x, ordinary ho a.2 (away ho y)⟫ =
        (if a.2 - 1 = 0 then 1 else 0) * ⟪away ho x, away ho y⟫ := by
      split
      · have he : ordinary ho a.2 = Uop ho 0 := by
          have ha : a.2 = 0 ∨ a.2 = 1 := by omega
          rcases ha with h|h <;> rw [h]
          · change rep ho (elt (promote (ordCombo 0))) = rep ho (elt (promote (ordCombo 1)))
            apply congrArg (rep ho)
            apply Subtype.ext
            funext n
            change ev (promote (ordCombo 0)) n = ev (promote (ordCombo 1)) n
            rw [ev, ev, run_promote, run_promote, evalCombo_ordCombo, evalCombo_ordCombo]
            rfl
          · rfl
        rw [he, Uop_zero, one_mul]
        rfl
      · rw [zero_mul]
        exact ordinary_compression ho (by omega) _ _
    rw [show chebElt (a :: l) = a.1 • elt (promote (ordCombo a.2)) + chebElt l from rfl,
      map_add, map_smul, _root_.add_apply, _root_.smul_apply, inner_add_right,
      real_inner_smul_right, ih, mean_cons]
    change a.1 * ⟪away ho x, ordinary ho a.2 (away ho y)⟫ + _ = _
    rw [hh, add_mul, mul_assoc]

theorem V_compression (f : VertexAlgebra) (x y : Space ho) :
    ⟪away ho x, V ho f (away ho y)⟫ = meanV f * ⟪away ho x, away ho y⟫ := by
  have h := V_limit ho (extend f)
  have g := meanV_limit (approx_fun (extend f))
  rw [Rows7To12ModelComparisonsPush.extend_eq] at h g
  have hc : Continuous fun T : Op ho => ⟪away ho x, T (away ho y)⟫ := by fun_prop
  refine tendsto_nhds_unique (hc.continuousAt.tendsto.comp h)
    ((g.mul_const _).congr fun j => (cheb_compression ho _ x y).symm)

open scoped Matrix.Norms.Elementwise in
theorem vertexCompression : VertexCompression (V ho) (away ho) Set.univ semicircleTrace := by
  refine ⟨V_symm ho, fun f hf => V_pos ho f fun z => hf z (Set.mem_univ _),
    fun f g he => congrArg (V ho) (ContinuousMap.ext fun z => he (Set.mem_univ z)), ?_⟩
  intro N L h v w
  have he : semicircleTrace L = ∫ t, vertexMatrixAt N (clip t) ∂semicircle := by
    rw [semicircleTrace, ← semicircle_integral]
    apply integral_congr_ae
    filter_upwards [semicircle_interval] with t ht
    rw [h _ (Set.mem_univ _), clip_eq ht]
  rw [he]
  simp only [PiLp.inner_apply, vertexAction, matrixLift,
    inner_sum, real_inner_smul_right, matrix_entry]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    V_compression ho (N i j) (v i) (v j)

/-! ## Exact evaluation of continuous face words -/

theorem cheb_op (b : ℝ) (l : List (ℝ × ℕ)) :
    symbolOp ho b (chebComboWord l) = chart ho * rep ho (chebElt l) * chart ho := by
  induction l with
  | nil => simp [chebComboWord, const_op, chebElt]
  | cons a l ih =>
    have he : symbolOp ho b (.cheb a.2) = chart ho * ordinary ho a.2 * chart ho := by
      change op ho (promote (comboMul (comboMul dPlusCombo (ordCombo a.2)) dPlusCombo)) = _
      rw [promote_mul, promote_mul]
      rfl
    rw [chebComboWord, add_op, ← show polyWordSmul a.1 (.cheb a.2) =
      .mul (.const a.1) (.cheb a.2) from rfl, smul_op, he, ih,
      show chebElt (a :: l) = a.1 • elt (promote (ordCombo a.2)) + chebElt l from rfl,
      map_add,
      map_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    rfl

theorem vertex_limit (b : ℝ) (a : VWeight) :
    Tendsto (fun j => symbolOp ho b (Rows7To12FromOpenWordCascadePush.vertexWord a j))
      atTop (𝓝 (chart ho * V ho (vfun a) * chart ho)) := by
  change Tendsto (fun j => symbolOp ho b (chebComboWord (coeffs a j))) _ _
  simp only [cheb_op]
  exact mul_limit (E := Op ho) (mul_limit (E := Op ho) tendsto_const_nhds (V_limit ho a))
    tendsto_const_nhds

def action (b : ℝ) : Piece VWeight → Op ho
  | .diag a => V ho (vfun a)
  | .edge a c => V ho (vfun a) * X ho * V ho (vfun c)
  | .mark a c => V ho (vfun a) * B ho b * V ho (vfun c)
  | .two a t c => V ho (vfun a) * X ho * V ho (vfun t) * X ho * V ho (vfun c)

theorem op_product {u v : ℕ → Op ho} {A C : Op ho}
    (hu : Tendsto u atTop (𝓝 A)) (hv : Tendsto v atTop (𝓝 C)) :
    Tendsto (fun j => u j * v j) atTop (𝓝 (A * C)) := mul_limit (E := Op ho) hu hv

theorem piece_limit (b : ℝ) (p : Piece VWeight) :
    Tendsto (fun j => symbolOp ho b (pieceWord j p)) atTop
      (𝓝 (chart ho * action ho b p * chart ho)) := by
  have hx : chart ho * X ho = X ho := chart_left ho (realizes_poly 0 .edge)
  have hy : X ho * chart ho = X ho := chart_right ho (realizes_poly 0 .edge)
  have ha : chart ho * B ho b = B ho b := chart_left ho (realizes_poly b .marked₀)
  have hb : B ho b * chart ho = B ho b := chart_right ho (realizes_poly b .marked₀)
  have he : Tendsto (fun _ : ℕ => symbolOp ho b .edge) atTop (𝓝 (X ho)) :=
    tendsto_const_nhds
  have hm : Tendsto (fun _ : ℕ => symbolOp ho b .marked₀) atTop (𝓝 (B ho b)) :=
    tendsto_const_nhds
  have hc (A C : Op ho) (h : A * chart ho = A) : A * (chart ho * C) = A * C := by
    rw [← mul_assoc, h]
  have hd (A C : Op ho) (h : chart ho * A = A) : chart ho * (A * C) = A * C := by
    rw [← mul_assoc, h]
  cases p with
  | diag a => exact vertex_limit ho b a
  | edge a c =>
    have h := op_product ho (op_product ho (vertex_limit ho b a) he) (vertex_limit ho b c)
    simpa only [pieceWord, action, mul_op, mul_assoc, hc _ _ hy, hd _ _ hx] using h
  | mark a c =>
    have h := op_product ho (op_product ho (vertex_limit ho b a) hm) (vertex_limit ho b c)
    simpa only [pieceWord, action, mul_op, mul_assoc, hc _ _ hb, hd _ _ ha] using h
  | two a t c =>
    have h := op_product ho (op_product ho (op_product ho
      (op_product ho (vertex_limit ho b a) he) (vertex_limit ho b t)) he) (vertex_limit ho b c)
    simpa only [pieceWord, action, mul_op, mul_assoc, hc _ _ hy, hd _ _ hx] using h

theorem combo_eq (b : ℝ) (w : ι → ℝ × Piece VWeight) :
    limitOp ho b (comboWord w) = chart ho * (∑ i, (w i).1 • action ho b (w i).2) * chart ho := by
  have h (l : List ι) :
      Tendsto (fun j => symbolOp ho b (polyWordSum
        (l.map fun i => polyWordSmul (w i).1 (pieceWord j (w i).2)))) atTop
        (𝓝 (chart ho * (l.map fun i => (w i).1 • action ho b (w i).2).sum * chart ho)) := by
    induction l with
    | nil =>
      simp only [List.map_nil, List.sum_nil, polyWordSum, const_op, zero_smul, mul_zero, zero_mul]
      exact tendsto_const_nhds
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, polyWordSum, add_op, smul_op, mul_add, add_mul,
        mul_smul_comm, smul_mul_assoc]
      exact ((piece_limit ho b (w a).2).const_smul (w a).1).add ih
  apply tendsto_nhds_unique (combo_limit ho b w)
  simpa only [comboWord, Finset.sum_map_toList] using h Finset.univ.toList

end

end Paley.Higher.FourAxis
