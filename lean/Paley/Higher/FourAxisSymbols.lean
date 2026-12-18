/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisChart
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Tree.FreeProductRealization
import all Paley.Tree.FreeProductProjection
import all Paley.Tree.CliqueStateFaces
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

import Mathlib.Tactic

/-!
The original chart polynomials in the enlarged representation.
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

noncomputable section

attribute [local instance] instPrime
open UniformSpace

variable (ho : Rate)

theorem promote_mul (L N : OpenCombo) :
    op ho (promote (comboMul L N)) = op ho (promote L) * op ho (promote N) := by
  unfold op
  rw [← map_mul]
  apply congrArg (rep ho)
  apply Subtype.ext
  funext n
  simp only [Subalgebra.coe_mul, Pi.mul_apply, elt, ev, run_promote, evalCombo_comboMul]

theorem promote_add (L N : OpenCombo) :
    op ho (promote (L ++ N)) = op ho (promote L) + op ho (promote N) := by
  rw [promote, List.map_append]
  exact op_append ho _ _

theorem promote_scale (r : ℝ) (L : OpenCombo) :
    op ho (promote (scaleCombo r L)) = r • op ho (promote L) := by
  rw [← op_scale]
  simp [promote, scaleCombo, List.map_map, Function.comp_def]

open Row12FromOpenWordBridge Row12AndRows911BulkMomentsPush
open Row12TwoCopyOperatorBridge WeightedInverse Row12IndependentMarkBridge

private theorem approx_dist {b : ℝ} {v w : PolyWord} {c : ℝ}
    (h : ∀ p [Fact p.Prime], p % 4 = 1 →
      matOpNormLe (poly b v p - poly b w p) c) :
    ‖symbolOp ho b v - symbolOp ho b w‖ ≤ c := by
  exact ((symbol_view ho b v).sub (symbol_view ho b w)).bound h

private theorem cauchy_norm {E : Type*} [NormedAddCommGroup E] (u : ℕ → E)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N, ‖u i - u j‖ < ε) :
    CauchySeq u := by
  simpa only [Metric.cauchySeq_iff, dist_eq_norm] using h

theorem near_norm {E : Type*} [NormedAddCommGroup E] {u : ℕ → E} {x : E}
    (ht : Tendsto u atTop (𝓝 x)) {ε : ℝ} (h : 0 < ε) : ∀ᶠ i in atTop, ‖u i - x‖ < ε := by
  simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp ht ε h

def limitOp (b : ℝ) (w : ℕ → PolyWord) : Op ho := limUnder atTop (fun j => symbolOp ho b (w j))

private theorem approx_limit {b : ℝ} {w : ℕ → PolyWord} {A : Family}
    (h : Approx b w A) :
    Tendsto (fun j => symbolOp ho b (w j)) atTop (𝓝 (limitOp ho b w)) := by
  obtain ⟨R, e, he, hw⟩ := h
  suffices CauchySeq (fun j => symbolOp ho b (w j)) by
    obtain ⟨T, ht⟩ := cauchySeq_tendsto_of_complete this
    unfold limitOp
    rw [ht.limUnder_eq]
    exact ht
  refine cauchy_norm (fun j => symbolOp ho b (w j)) fun ε hε => ?_
  obtain ⟨N, hn⟩ := eventually_atTop.mp (he.eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2)))
  refine ⟨N, fun i hi j hj => lt_of_le_of_lt (approx_dist ho (c := e i + e j) ?_) ?_⟩
  rotate_left
  · have hi' : e i < ε / 2 := hn i hi
    have hj' : e j < ε / 2 := hn j hj
    linarith
  intro p _ hp
  have hm := matOpNormLe_add (hw i p hp).2 (matOpNormLe_smul (hw j p hp).2 (-1))
  simpa only [abs_neg, abs_one, one_mul, neg_one_smul, ← sub_eq_add_neg,
    sub_sub_sub_cancel_right] using hm

variable {ι : Type} [Fintype ι]

theorem combo_limit (b : ℝ) (w : ι → ℝ × Piece VWeight) :
    Tendsto (fun j => symbolOp ho b (comboWord w j)) atTop
      (𝓝 (limitOp ho b (comboWord w))) :=
  approx_limit ho (approx_combo b w)

theorem const_op (b r : ℝ) : symbolOp ho b (.const r) = r • chart ho :=
  promote_scale ho r dPlusCombo

theorem smul_op (b r : ℝ) (v : PolyWord) :
    symbolOp ho b (polyWordSmul r v) = r • symbolOp ho b v := by
  change op ho (promote (comboMul (scaleCombo r dPlusCombo) (compileWord b v))) = _
  rw [promote_mul, promote_scale, smul_mul_assoc]
  exact congrArg (r • ·) (chart_left ho (realizes_poly b v))

theorem add_op (b : ℝ) (v w : PolyWord) :
    symbolOp ho b (.add v w) = symbolOp ho b v + symbolOp ho b w :=
  promote_add ho _ _

theorem mul_op (b : ℝ) (v w : PolyWord) :
    symbolOp ho b (.mul v w) = symbolOp ho b v * symbolOp ho b w :=
  promote_mul ho _ _

theorem symmetrize_form (b : ℝ) (w : PolyWord) (x : Space ho) :
    ⟪x, symbolOp ho b (symmetrize w) x⟫ = ⟪x, symbolOp ho b w x⟫ := by
  refine (dense ho).induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro u
  refine tendsto_nhds_unique (symbol_view ho b (symmetrize w) u u)
    ((symbol_view ho b w u u).congr ?_)
  intro n
  rw [sym_eval (good n), localTorusExt_smul, localTorusExt_add]
  have he (B : ChartMat (FieldAt n)) :
      ((u.val n)ᵀ * localTorusExt B * u.val n).trace =
      ((u.val n)ᵀ * localTorusExt Bᵀ * u.val n).trace := by
    rw [← trace_transpose]
    simp only [localTorusExt, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  simp only [normTrace, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    trace_smul, smul_eq_mul, trace_add]
  rw [← he]
  ring

end

end Paley.Higher.FourAxis
