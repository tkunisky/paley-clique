/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisStarts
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
The deterministic conference involutions on the enlarged space.
Their average is the ordinary local chart operator on the chart.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.FourAxis

open Paley.Arithmetic AppendixAAdmissible AppendixAL2
open MellinByConference.Curve.Convolution.Vertex
open MellinBlocks.SquareAxis (Token Script project extent)
open Paley.FreeProb Row5PunctureAndRuleCombinatorics Row5DetAndAltOpenPaths Row5SineDiagonalization
open AmalgamatedCentering Row10AndRow7OpenWordBridge ChartToOpenPathComparison
open Rows6And8And10ChartBridge QuartetFreeMoments
open Rows9And11And12OutlierSectorBridge CliqueFrameArithmeticBridge
open Paley.Tree Paley.Quartet Filter Topology Matrix
open scoped RealInnerProductSpace Matrix
open AppendixACofactor MonodromyRecord Row5PureCovariantMarginalClosure
open Row5DetRuleAndCenterComplete
open scoped Matrix.Norms.Elementwise

noncomputable section

attribute [local instance] instPrime
open UniformSpace

variable (ho : Rate)

def X : Op ho := op ho (promote localXCombo)
def B (b : ℝ) : Op ho := op ho (promote (Rows7To12FromOpenWordCascadePush.mark b))

theorem X_symm : SymOp (X ho) := by
  apply (symbol_view ho 0 .edge).symm
  intro p _ hp
  simpa [Rows7To12FromOpenWordCascadePush.poly, PolyWord.toChartWord] using
    Spectral.localX_isSymm (card_zmod_mod_four p hp)

def maskPath : Fin 4 → List DetLetter :=
  ![[], [.mask false true], [.mask true false], [.mask true true]]

def stepPath (i : Fin 4) : List DetLetter :=
  maskPath i ++ [.confStep] ++ maskPath i

def steps : List (Fin 4) → List DetLetter
  | [] => []
  | i :: w => stepPath i ++ steps w

def S (i : Fin 4) := path ho (dets (stepPath i))

def walk (w : List (Fin 4)) := path ho (dets (steps w))

theorem walk_empty : walk ho [] = 1 := path_id ho

theorem walk_cons (i : Fin 4) (w : List (Fin 4)) :
    walk ho (i :: w) = S ho i * walk ho w := by
  rw [walk, steps, dets, List.map_append, path_append]
  rfl

theorem step_nf (i : Fin 4) :
    detNormalForm (stepPath i) = ⟨[i], 0, 1⟩ := by
  fin_cases i <;> rfl

theorem walk_nf {w : List (Fin 4)} (h : Arithmetic.ReducedWord w) :
    detNormalForm (steps w) = ⟨w, 0, 1⟩ := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [steps, detNormalForm_append, step_nf, ih h.2]
    have he : (fun x : Fin 4 => x) = id := rfl
    simp only [detNormalFormMul, actConf_one, xorFin4_zero_left, actMask_one, he,
      List.map_id, List.singleton_append, one_mul, reduceWord_eq_of_reduced h]

theorem S_sq (i : Fin 4) : S ho i * S ho i = 1 := by
  rw [S, ← path_append, dets, ← List.map_append, ← path_id ho]
  apply det_eq ho (g := [])
  rw [detNormalForm_append, step_nf]
  simp [detNormalFormMul, detNormalForm, detNormalFormOne, actConf_one,
    actMask_one, xorFin4_zero_left, reduceWord, reduceStep]

theorem S_symm (i : Fin 4) : SymOp (S ho i) := by
  intro x y
  rw [S, path_dual]
  have he : adj (dets (stepPath i)) = dets (stepPath i) := by fin_cases i <;> rfl
  rw [he]

theorem S_norm (i : Fin 4) (x : Space ho) : ‖S ho i x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, S_symm ho i, ← mul_apply_eq_comp, S_sq, one_apply_eq_self]

theorem walk_norm (w : List (Fin 4)) (x : Space ho) : ‖walk ho w x‖ = ‖x‖ := by
  induction w with
  | nil => rw [walk_empty, one_apply_eq_self]
  | cons i w ih => rw [walk_cons, mul_apply_eq_comp, S_norm, ih]

theorem walk_zero {i : Fin 4} {w : List (Fin 4)} (hw : Arithmetic.ReducedWord (i :: w))
    (x : Space ho) : starts ho (walk ho (i :: w) (starts ho x)) = 0 := by
  apply shift_starts
  rw [isOutsideMaskPermGap, walk_nf hw]
  exact List.cons_ne_nil _ _

def T : Op ho := (1 / 4 : ℝ) • ∑ i, S ho i

theorem T_symm : SymOp (T ho) := by
  intro x y
  simp only [T, _root_.smul_apply, _root_.sum_apply, real_inner_smul_left,
    real_inner_smul_right, sum_inner, inner_sum, S_symm ho _ _ _]

def maskOp (i : Fin 4) := path ho (dets (maskPath i))

theorem mask_sum : chart ho = (1 / 4 : ℝ) • ∑ i, maskOp ho i := by
  rw [Fin.sum_univ_four, chart, dPlusCombo]
  have eq (r : ℝ) (w : Script) (l : Combo) :
      op ho ((r, w) :: l) = r • path ho w + op ho l := by
    rw [path, ← op_scale, ← op_append]
    simp [scaleCombo, single]
  have hz : op ho [] = 0 := by
    have he : elt [] = 0 := Subtype.ext (funext fun n =>
      runCombo_nil (hq := card_zmod_mod_four _ (good n)))
    simp [op, he]
  simp only [promote, List.map_cons, List.map_nil, eq, hz, add_zero, smul_add]
  change (1 / 4 : ℝ) • maskOp ho 0 + ((1 / 4 : ℝ) • maskOp ho 2 +
    ((1 / 4 : ℝ) • maskOp ho 1 + (1 / 4 : ℝ) • maskOp ho 3)) = _
  abel

theorem mask_chart (i : Fin 4) : maskOp ho i * chart ho = chart ho := by
  have he (j : Fin 4) : maskOp ho i * maskOp ho j = maskOp ho (xorFin4 i j) := by
    rw [maskOp, maskOp, maskOp, ← path_append, dets, dets, ← List.map_append]
    apply det_eq
    fin_cases i <;> fin_cases j <;> rfl
  rw [mask_sum, mul_smul_comm, Finset.mul_sum]
  apply congrArg ((1 / 4 : ℝ) • ·)
  simp_rw [he]
  exact Fintype.sum_bijective _ (Finite.injective_iff_bijective.mp (xorFin4_injective i))
    _ _ (fun _ => rfl)

theorem T_chart (x : Space ho) (hx : chart ho x = x) : T ho x = X ho x := by
  have he (i : Fin 4) : S ho i x = maskOp ho i (path ho [.det .confStep] x) := by
    have hu : maskOp ho i x = x := by
      conv_lhs => rw [← hx, ← mul_apply_eq_comp, mask_chart, hx]
    rw [S, stepPath, dets, List.map_append, List.map_append, path_append, path_append,
      mul_apply_eq_comp, mul_apply_eq_comp]
    change maskOp ho i (path ho [.det .confStep] (maskOp ho i x)) = _
    rw [hu]
  rw [X, localXCombo, promote_mul, promote_mul]
  change T ho x = (chart ho * path ho [.det .confStep] * chart ho) x
  rw [mul_apply_eq_comp, hx, mul_apply_eq_comp, mask_sum, T]
  simp only [_root_.smul_apply, _root_.sum_apply, he]

end

end Paley.Higher.FourAxis
