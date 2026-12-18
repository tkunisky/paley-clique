/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisProductPencil
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Tree.FreeProductRealization
import all Paley.Tree.FreeProductProjection
import all Paley.Tree.CliqueStateFaces
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

import Mathlib.Tactic

/-!
A finite matrix test for the separate charges at the quadrature nodes.
The numerical check can rescale the blocks by nonzero factors.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.FourAxis.ProductRule

open Paley.Arithmetic AppendixAAdmissible AppendixAL2
open MellinByConference.Curve.Convolution.Vertex
open MellinBlocks.Radial (Token Script project extent)
open Paley.FreeProb Row5PunctureAndRuleCombinatorics Row5DetAndAltOpenPaths Row5SineDiagonalization
open AmalgamatedCentering Row10AndRow7OpenWordBridge ChartToOpenPathComparison
open Rows6And8And10ChartBridge QuartetFreeMoments
open Rows9And11And12OutlierSectorBridge CliqueFrameArithmeticBridge
open Paley.Tree Paley.Quartet Filter Topology Matrix
open scoped RealInnerProductSpace Matrix
open Cholesky Row13Tree Finset
open Polynomial hiding degree
open scoped Kronecker Matrix.Norms.Elementwise

noncomputable section

variable {n d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
local notation "V" => Column d H
local notation "ι" => Fin n × Fin d
local notation "idx" => (finProdFinEquiv : ι ≃ Fin (n * d))

def blend (w : Fin n → ℝ) (x : Fin n → V) : V :=
  WithLp.toLp 2 fun j => ∑ i, w i • x i j

def weave (f : Fin n → ℝ) (x : Fin n → V) : Column (n * d) H :=
  WithLp.toLp 2 fun i => f ((idx).symm i).1 • x ((idx).symm i).1 ((idx).symm i).2

theorem weave_at (f : Fin n → ℝ) (x : Fin n → V) (i : Fin n) (j : Fin d) :
    weave f x (idx (i,j)) = f i • x i j := by
  simp only [weave, WithLp.ofLp_toLp, Equiv.symm_apply_apply]

def nodes (w u : Fin n → ℝ) (M : Fin n → Square d) : Square (n * d) :=
  of fun i j =>
    let a := (idx).symm i
    let b := (idx).symm j
    if a.1 = b.1 then u a.1 ^ 2 / w a.1 * M a.1 a.2 b.2 else 0

def common (u : Fin n → ℝ) (T : Square d) : Square (n * d) :=
  of fun i j =>
    let a := (idx).symm i
    let b := (idx).symm j
    u a.1 * u b.1 * T a.2 b.2

def ledger (w u : Fin n → ℝ) (M : Fin n → Square d) (T : Square d) :=
  nodes w u M - common u T

theorem addUp (f : Fin n → ℝ) (x : Fin n → V) (A : Square (n * d)) :
    ⟪weave f x, matrixLift A (weave f x)⟫ =
    ∑ i, ∑ j, ∑ k, ∑ l, A (idx (i,j)) (idx (k,l)) * (f i * (f k * ⟪x i j,x k l⟫)) := by
  have he (g : Fin (n * d) → ℝ) :
      ∑ i, g i = ∑ i, ∑ j, g (idx (i,j)) := by
    rw [← Equiv.sum_comp idx g, Fintype.sum_prod_type]
  rw [PiLp.inner_apply, he]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change ⟪weave f x _, ∑ k, A _ k • weave f x k⟫ = _
  rw [inner_sum, he]
  simp only [weave_at, real_inner_smul_left, real_inner_smul_right, mul_left_comm]

theorem amplify (w u : Fin n → ℝ) (hw : ∀ i, w i ≠ 0) (hu : ∀ i, u i ≠ 0)
    {M : Fin n → Square d} {T : Square d} (hp : (ledger w u M T).PosDef) (x : Fin n → V) :
    ⟪blend w x, matrixLift T (blend w x)⟫ ≤
      ∑ i, w i * ⟪x i, matrixLift (M i) (x i)⟫ := by
  have h := matrixLift_le hp.posSemidef (weave (fun i => w i / u i) x)
  rw [addUp, addUp] at h
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · simp only [PiLp.inner_apply, matrixLift, blend, inner_sum, sum_inner,
      real_inner_smul_left, real_inner_smul_right, common, of_apply, Equiv.symm_apply_apply,
      mul_sum]
    conv_lhs => enter [2,j]; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    field_simp [hu]
  · simp only [PiLp.inner_apply, matrixLift, inner_sum, real_inner_smul_right,
      nodes, of_apply, Equiv.symm_apply_apply, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · refine sum_congr rfl fun l _ => ?_
      rw [ite_eq_left rfl]
      field_simp [hu, hw]
    intro k _ hi
    simp [Ne.symm hi]

end

end Paley.Higher.FourAxis.ProductRule
