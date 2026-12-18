/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisSymbols
public import Paley.FreeProb.Rows7To12UnconditionalComparison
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
The projection away from an ordinary insertion.
Admissibility and duality are checked after projecting the four degrees to two.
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

noncomputable section

attribute [local instance] instPrime
open UniformSpace

variable (ho : Rate)

def path (w : Script) : Op ho := op ho (single w)

def ket (w : Script) := path ho w (vacuum ho)

theorem path_append (u v : Script) : path ho (u ++ v) = path ho u * path ho v := by
  rw [path, path, path, ← op_mul]
  apply congrArg (rep ho)
  apply Subtype.ext
  funext n
  change ev (single _) n = ev (times _ _) n
  rw [ev_single, eval_append, ev, runCombo_times]
  rw [← ev_single, ← ev_single]
  rfl

theorem path_dual (u : Script) (x y : Space ho) :
    ⟪path ho u x, y⟫ = ⟪x, path ho (adj u) y⟫ := by
  refine (dense ho).induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro a
  refine (dense ho).induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro b
  rw [path, path, op_vec, op_vec]
  refine tendsto_nhds_unique (inner_limit ho _ _) ((inner_limit ho _ _).congr ?_)
  intro n
  simp only [Subalgebra.coe_mul, Pi.mul_apply, elt, ev_single, transpose_mul,
    eval_transpose, Matrix.mul_assoc]

theorem path_gram (u v w : Script) :
    ⟪ket ho u, path ho w (ket ho v)⟫ = modelTrace ((adj u) ++ w ++ v) := by
  rw [ket, ket, path_dual, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
    ← path_append, ← path_append]
  exact vacuum_path ho _

def dets (g : List DetLetter) : Script := g.map .det

theorem project_dets (g : List DetLetter) : project (g.map .det) = g.map .det := by
  simp [project, List.map_map, Function.comp_def, MellinBlocks.SquareAxis.mark]

theorem project_add (u v : Script) : project (u ++ v) = project u ++ project v := List.map_append

abbrev adm (t : Option Bool) (g : List DetLetter) (w : Script) : Prop :=
  AdmissibleFrom t g (project w)

theorem adm_det (t : Option Bool) (g f : List DetLetter) (w : Script) :
    adm t g (f.map .det ++ w) ↔ adm t (g ++ f) w := by
  rw [adm, project_add, project_dets, admissibleFrom_append_det]

theorem adj_dets (g : List DetLetter) : adj (g.map .det) = dets (detPathAdj g) := by
  have e : flip ∘ Token.det = Token.det ∘ DetLetter.adj := by funext d; cases d <;> rfl
  simp [adj, List.map_map, e, dets, detPathAdj]

def Tail (u : Script) := adm (some true) [] u

theorem insert_between {u v : Script} (hu : Tail u) (hv : Tail v)
    {d : ℕ} (hd : 2 ≤ d) : MellinBlocks.SquareAxis.Valid (adj u ++ [.ordinary d] ++ v) := by
  rw [MellinBlocks.SquareAxis.Valid, project_add, project_add, project_adj]
  exact Rows7To12ModelComparisonsPush.insert_between hu hv hd

def tails : Submodule ℝ (Space ho) :=
  (Submodule.span ℝ (ket ho '' {u | Tail u})).topologicalClosure

instance : CompleteSpace (tails ho) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

def away : Op ho := (tails ho).starProjection

def starts : Op ho := 1 - away ho

theorem away_proj : OrthoProj (away ho) :=
  ⟨(tails ho).inner_starProjection_left_eq_right, fun x =>
    (tails ho).starProjection_eq_self_iff.mpr ((tails ho).starProjection_apply_mem x)⟩

theorem starts_proj : OrthoProj (starts ho) := by
  constructor
  · intro x y
    simp only [starts, _root_.sub_apply, one_apply_eq_self, inner_sub_left, inner_sub_right,
      (away_proj ho).symm _ _]
  · intro x
    simp [starts, (away_proj ho).idem]

theorem on_tails (f : Space ho →ₗ[ℝ] ℝ) (hf : Continuous f)
    (h : ∀ u, Tail u → f (ket ho u) = 0) (x : Space ho) : f (away ho x) = 0 := by
  have hc : tails ho ≤ LinearMap.ker f := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (isClosed_eq hf continuous_const)
    rintro _ ⟨u, hu, rfl⟩
    exact h u hu
  exact hc ((tails ho).starProjection_apply_mem x)

def ordinary (d : ℕ) : Op ho := path ho [.ordinary d]

theorem ordinary_compression {d : ℕ} (hd : 2 ≤ d) (x y : Space ho) :
    ⟪away ho x, ordinary ho d (away ho y)⟫ = 0 := by
  rw [real_inner_comm]
  refine on_tails ho (innerₗ (Space ho) (ordinary ho d (away ho y)))
    (continuous_const.inner continuous_id) ?_ x
  intro u hu
  change ⟪ordinary ho d (away ho y), ket ho u⟫ = 0
  rw [real_inner_comm]
  let f := (innerₗ (Space ho) (ket ho u)).comp (ordinary ho d).toLinearMap
  refine on_tails ho f ?_ (fun v hv => ?_) y
  · change Continuous fun z => ⟪ket ho u, ordinary ho d z⟫
    fun_prop
  change ⟪ket ho u, path ho [.ordinary d] (ket ho v)⟫ = 0
  rw [path_gram]
  exact modelTrace_admissible (insert_between hu hv hd)

/-! ## The semicircle estimate from the recurrence -/

open Polynomial.Chebyshev

def Uop (k : ℕ) := ordinary ho (k + 1)

def vertex := Uop ho 1

theorem Uop_norm (k : ℕ) : ‖Uop ho k‖ ≤ (k : ℝ) + 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  refine (dense ho).induction_on x (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro y
  unfold Uop ordinary path
  rw [op_vec]
  apply mul_le
  intro n
  change matOpNormLe (ev (single _) n) _
  rw [ev_single]
  simpa [weight, tokenWeight] using
    eval_bound (card_zmod_mod_four _ (good n)) [.ordinary (k + 1)]

theorem vertex_symm : SymOp (vertex ho) := fun x y => path_dual ho [.ordinary 2] x y

theorem Uop_zero : Uop ho 0 = 1 := by
  change rep ho (elt (single [.ordinary 1])) = _
  rw [← map_one (rep ho)]
  apply congrArg (rep ho)
  apply Subtype.ext
  funext n
  change ev (single _) n = (1 : Mat n)
  rw [ev_single]
  simp [QuartetSquare.eval, QuartetSquare.matrix, ordinaryOp, Matrix.diagonal_one]

theorem Uop_rec (k : ℕ) :
    vertex ho * Uop ho (k + 1) = Uop ho (k + 2) + Uop ho k := by
  unfold vertex Uop ordinary path op
  rw [← map_mul, ← map_add]
  apply congrArg (rep ho)
  apply Subtype.ext
  funext n
  simp only [Subalgebra.coe_mul, Pi.mul_apply, Subalgebra.coe_add, Pi.add_apply, elt,
    ev_single, QuartetSquare.eval, QuartetSquare.matrix, Matrix.mul_one, ordinaryOp,
    Matrix.diagonal_mul_diagonal, Nat.add_sub_cancel, Nat.cast_add,
    Nat.cast_one, Nat.cast_ofNat, U_add_two]
  funext z
  simp [U_one]

end

end Paley.Higher.FourAxis
