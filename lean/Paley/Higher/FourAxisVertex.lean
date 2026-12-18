/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisInvolutions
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
Continuous functions of the ordinary axis in the four-axis space.
The approximation and semicircle integrals are the ones in Rows7To12ModelComparisonsPush.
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

def DiagonalWord (f : VertexAlgebra) (x : words) : Prop :=
  ∀ n, x.val n = Matrix.diagonal fun i => f (coordinate n i)

theorem rep_bound {x : words} {c : ℝ} (h : ∀ n, matOpNormLe (x.val n) c) :
    ‖rep ho x‖ ≤ c := by
  apply ContinuousLinearMap.opNorm_le_bound _ (h 0).1
  intro y
  refine (dense ho).induction_on y (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro z
  change ‖act ho x (vec ho z)‖ ≤ _
  rw [act_vec]
  exact mul_le ho _ z h

theorem diag_dist {f g : VertexAlgebra} {x y : words}
    (a : DiagonalWord f x) (b : DiagonalWord g y) :
    ‖rep ho x - rep ho y‖ ≤ ‖f - g‖ := by
  rw [← map_sub]
  apply rep_bound
  intro n
  simp only [Subalgebra.coe_sub, Pi.sub_apply, a n, b n, Matrix.diagonal_sub]
  exact matOpNormLe_diagonal (norm_nonneg _) fun i =>
    ContinuousMap.norm_coe_le_norm (f - g) (coordinate n i)

def chebElt (l : List (ℝ × ℕ)) : words :=
  (l.map fun a => a.1 • elt (promote (ordCombo a.2))).sum

theorem cheb_diag (l : List (ℝ × ℕ)) : DiagonalWord (chebFun l) (chebElt l) := by
  intro n
  induction l with
  | nil =>
    simp only [chebElt, List.map_nil, List.sum_nil, Subalgebra.coe_zero, Pi.zero_apply]
    exact Matrix.diagonal_zero.symm
  | cons a l ih =>
    rw [chebElt, List.map_cons, List.sum_cons]
    change (a.1 • ev (promote (ordCombo a.2)) n) + (chebElt l).val n = _
    rw [ih, ev, run_promote, evalCombo_ordCombo, ordinaryOp, ← diagonal_smul, diagonal_add]
    rfl

def graph (f : VertexAlgebra) (T : Op ho) : Prop :=
  ∃ (g : ℕ → VertexAlgebra) (x : ℕ → ↥words), (∀ j, DiagonalWord (g j) (x j)) ∧
    Tendsto g atTop (𝓝 f) ∧ Tendsto (fun j => rep ho (x j)) atTop (𝓝 T)

theorem norm_diff {E : Type*} [NormedAddCommGroup E] {u v : ℕ → E} {x y : E}
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y)) :
    Tendsto (fun i => ‖u i - v i‖) atTop (𝓝 ‖x - y‖) := (hu.sub hv).norm

theorem graph_unique {f : VertexAlgebra} {T U : Op ho}
    (a : graph ho f T) (b : graph ho f U) : T = U := by
  obtain ⟨g, x, hx, hg, ht⟩ := a
  obtain ⟨k, y, hy, hk, hu⟩ := b
  have h := le_of_tendsto_of_tendsto' (norm_diff (E := Op ho) (u := fun j => rep ho (x j))
    (v := fun j => rep ho (y j)) (x := T) (y := U) ht hu) (hg.sub hk).norm
    fun i => diag_dist ho (hx i) (hy i)
  have hh : ‖T - U‖ ≤ 0 := by simpa using h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)

theorem diag_seq {g : ℕ → VertexAlgebra} {f : VertexAlgebra}
    (hg : Tendsto g atTop (𝓝 f)) (x : ℕ → ↥words) (hx : ∀ i, DiagonalWord (g i) (x i)) :
    ∃ T, Tendsto (fun j => rep ho (x j)) atTop (𝓝 T) := by
  apply cauchySeq_tendsto_of_complete
  refine cauchy_norm (fun j => rep ho (x j)) fun ε hε => ?_
  obtain ⟨N, hn⟩ := Metric.cauchySeq_iff.mp hg.cauchySeq ε hε
  refine ⟨N, fun i hi j hj => (diag_dist ho (hx i) (hx j)).trans_lt ?_⟩
  simpa only [dist_eq_norm] using hn i hi j hj

theorem has_graph (f : VertexAlgebra) : ∃ T, graph ho f T := by
  have h := approx_fun (extend f)
  rw [Rows7To12ModelComparisonsPush.extend_eq] at h
  obtain ⟨T, ht⟩ := diag_seq ho h _ fun i => cheb_diag _
  exact ⟨T, _, _, fun i => cheb_diag _, h, ht⟩

def functional (f : VertexAlgebra) : Op ho := (has_graph ho f).choose

theorem spec (f : VertexAlgebra) : graph ho f (functional ho f) :=
  (has_graph ho f).choose_spec

theorem functional_diag {f : VertexAlgebra} {x : words} (hx : DiagonalWord f x) :
    functional ho f = rep ho x :=
  graph_unique ho (spec ho f)
    ⟨fun _ => f, fun _ => x, fun _ => hx, tendsto_const_nhds, tendsto_const_nhds⟩

local instance space_ne : Nontrivial (Space ho) := by
  refine ⟨chartVac ho, 0, fun h => ?_⟩
  have hh := chartVac_unit ho
  simp [h] at hh

theorem mul_limit {E : Type*} [NormedRing E] {u v : ℕ → E} {x y : E}
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y)) :
    Tendsto (fun i => u i * v i) atTop (𝓝 (x * y)) := hu.mul hv

def V : VertexAlgebra →ₐ[ℝ] Op ho where
  toFun := functional ho
  map_one' := by
    rw [← map_one (rep ho)]
    exact functional_diag ho fun n => Matrix.diagonal_one.symm
  map_zero' := by
    rw [← map_zero (rep ho)]
    exact functional_diag ho fun n => Matrix.diagonal_zero.symm
  map_add' f g := by
    obtain ⟨a, x, hx, ha, ht⟩ := spec ho f
    obtain ⟨b, y, hy, hb, hu⟩ := spec ho g
    refine graph_unique ho (spec ho _) ⟨_, fun j => x j + y j, ?_, ha.add hb, ?_⟩
    · intro j n
      simp only [Subalgebra.coe_add, Pi.add_apply, hx j n, hy j n, _root_.add_apply,
        Matrix.diagonal_add]
    · simpa only [map_add] using ht.add hu
  map_mul' f g := by
    obtain ⟨a, x, hx, ha, ht⟩ := spec ho f
    obtain ⟨b, y, hy, hb, hu⟩ := spec ho g
    refine graph_unique ho (spec ho _) ⟨_, fun j => x j * y j, ?_, ha.mul hb, ?_⟩
    · intro j n
      simp only [Subalgebra.coe_mul, Pi.mul_apply, hx j n, hy j n, _root_.mul_apply,
        Matrix.diagonal_mul_diagonal]
    · simp only [map_mul]
      exact mul_limit (E := Op ho) ht hu
  commutes' r := by
    rw [← (rep ho).commutes]
    apply functional_diag
    intro n
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change r • (1 : Mat n) = Matrix.diagonal fun _ => r * 1
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    rfl

theorem V_limit (w : VWeight) :
    Tendsto (fun j => rep ho (chebElt (coeffs w j))) atTop (𝓝 (V ho (vfun w))) := by
  obtain ⟨T, ht⟩ := diag_seq ho (approx_fun w) _ fun j => cheb_diag _
  have h : V ho (vfun w) = T :=
    graph_unique ho (spec ho _) ⟨_, _, fun _ => cheb_diag _, approx_fun w, ht⟩
  rw [h]
  exact ht

theorem V_symm (f : VertexAlgebra) : SymOp (V ho f) := by
  obtain ⟨g, x, hx, _, ht⟩ := spec ho f
  intro v w
  refine (isClosed_eq (f := fun A : Op ho => ⟪A v, w⟫) (g := fun A => ⟪v, A w⟫)
    (by fun_prop) (by fun_prop)).mem_of_tendsto ht (Eventually.of_forall fun i => ?_)
  change ⟪act ho (x i) v, w⟫ = ⟪v, act ho (x i) w⟫
  refine (dense ho).induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro a
  refine (dense ho).induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro b
  rw [act_vec, act_vec]
  refine tendsto_nhds_unique (inner_limit ho _ _) ((inner_limit ho _ _).congr ?_)
  intro n
  simp only [Subalgebra.coe_mul, Pi.mul_apply, hx i n, transpose_mul,
    diagonal_transpose, Matrix.mul_assoc]

theorem V_pos (f : VertexAlgebra) (hf : ∀ z, 0 ≤ f z) : PosOp (V ho f) := by
  let r : VertexAlgebra := ⟨fun z => Real.sqrt (f z), f.continuous.sqrt⟩
  have hr : f = r * r := by
    ext z
    exact (Real.mul_self_sqrt (hf z)).symm
  intro x
  rw [hr, map_mul, mul_apply_eq_comp, ← V_symm]
  exact real_inner_self_nonneg

end

end Paley.Higher.FourAxis
