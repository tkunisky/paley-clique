/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Rows7To12ModelComparisons
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Tactic

/-!
# Matrices of continuous vertex functions in the open-word Hilbert space

Provides `amplifyV` and its positivity (`amplifyV_pos`) and integrability (`clipped_integrable`)
for matrices of continuous functions on the vertex algebra `VertexAlgebra`, used by
`Row13Vertex` and `VertexComparison`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Higher.FinalTreeComparisonFromFreeProbPush

open Matrix Filter Topology MeasureTheory
open scoped RealInnerProductSpace
open Paley.Tree Paley.Tree.Realization
open Paley.FreeProb Paley.FreeProb.ChartToOpenPathComparison
open Paley.FreeProb.Row12AndRows911BulkMomentsPush
open Paley.FreeProb.Rows7To12FromOpenWordCascadePush
open Paley.FreeProb.Rows7To12ModelComparisonsPush

variable (ho : Rows6To23.OpenWordCancellationStmt) {n : ℕ}

/-! ## Matrices of continuous vertex functions -/

abbrev Functions (n : ℕ) := Matrix (Fin n) (Fin n) VertexAlgebra

def bundle (f : Box → Square n) (h : Continuous f) : Functions n :=
  Matrix.of fun i k => ⟨fun z => f z i k, (continuous_apply k).comp
    ((continuous_apply i).comp h)⟩

def fiber (D : Functions n) (z : Box) : Square n := Matrix.of fun i k => D i k z

theorem fiber_ext {C D : Functions n} (h : ∀ z, fiber C z = fiber D z) : C = D := by
  ext i k z
  exact congrArg (fun M => M i k) (h z)

theorem fiber_mul (C D : Functions n) (z : Box) :
    fiber (C * D) z = fiber C z * fiber D z := by
  ext
  simp [fiber, Matrix.mul_apply]

def amplifyV (D : Functions n) : Column n (Space ho) →L[ℝ] Column n (Space ho) where
  toFun x := WithLp.toLp 2 fun i => ∑ k, V ho (D i k) (x k)
  map_add' x y := by ext; simp [Finset.sum_add_distrib]
  map_smul' a x := by ext; simp [Finset.smul_sum]
  cont := by fun_prop

theorem amplifyV_mul (C D : Functions n) (x : Column n (Space ho)) :
    amplifyV ho (C * D) x = amplifyV ho C (amplifyV ho D x) := by
  ext i
  change (∑ k, V ho ((C * D) i k) (x k)) =
    ∑ k, V ho (C i k) (∑ l, V ho (D k l) (x l))
  simp only [Matrix.mul_apply, map_sum, map_mul, _root_.sum_apply, mul_apply_eq_comp]
  rw [Finset.sum_comm]

theorem amplifyV_symm (D : Functions n) (h : ∀ z, (fiber D z).IsHermitian) :
    SymOp (amplifyV ho D) := by
  have e (i k) : D i k = D k i := by
    ext z
    exact congrArg (fun A => A i k) (isHermitian_iff_isSymm.mp (h z)).symm
  intro x y
  simp only [PiLp.inner_apply, amplifyV, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, sum_inner, inner_sum, V_symm ho _ _ _]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [e i k]

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem amplifyV_pos (D : Functions n) (h : ∀ z, (fiber D z).PosSemidef) :
    PosOp (amplifyV ho D) := by
  have hc : Continuous (fiber D) := continuous_matrix fun i k => (D i k).continuous
  have hp (z : Box) : 0 ≤ fiber D z := Matrix.nonneg_iff_posSemidef.mpr (h z)
  let S := bundle (fun z => CFC.sqrt (fiber D z)) (CFC.continuousOn_sqrt.comp_continuous hc hp)
  have hs := amplifyV_symm ho S fun z =>
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (fiber D z))).isHermitian
  have he : S * S = D := by
    apply fiber_ext
    intro z
    rw [fiber_mul]
    exact CFC.sqrt_mul_sqrt_self _ (hp z)
  intro x
  rw [← he, amplifyV_mul, ← hs]
  exact real_inner_self_nonneg

def constant (M : Square n) := bundle (fun _ => M) continuous_const

theorem amplifyV_constant (M : Square n) (x : Column n (Space ho)) :
    amplifyV ho (constant M) x = matrixLift M x := by
  ext i
  change (∑ k, V ho (algebraMap ℝ VertexAlgebra (M i k)) (x k)) = ∑ k, M i k • x k
  simp [Algebra.algebraMap_eq_smul_one]

theorem clipped_integrable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Box → E} (hc : Continuous f) : Integrable (fun t => f (clip t)) semicircle := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact Integrable.of_bound (hc.comp clip_cont).aestronglyMeasurable C
    (ae_of_all _ fun t => hC (clip t) (Set.mem_univ _))

end Paley.Higher.FinalTreeComparisonFromFreeProbPush

end
