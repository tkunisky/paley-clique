/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisPencil
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Tree.FreeProductRealization
import all Paley.Tree.FreeProductProjection
import all Paley.Tree.CliqueStateFaces
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

import Mathlib.Tactic

/-!
Orthogonal splitting along the old signed subspace.
The two scalar prices apply only to the first coordinate of the twelve inputs.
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
open SignedLines (discreteValue)
open Cholesky Row13Tree Finset
open WideCert (chain)
open scoped Kronecker Matrix.Norms.Elementwise

noncomputable section

variable (ho : Rate)
local notation "P" => oldProjection ho
local notation "R" => diagAct (k := 12) (oldProjection ho)
local notation "S" => diagAct (k := 12) (signedMean ho)
local notation "L" => diagAct (k := 12) (lineAway ho)
local notation "V" => Column 12 (Space ho)

def fee (p : ℝ) : Square 12 := Matrix.of fun i j => if i = 0 ∧ j = 0 then p else 0

theorem fee_form (p : ℝ) (x : V) :
    ⟪x, matrixLift (fee p) x⟫ = p * ⟪x 0,x 0⟫ := by
  rw [PiLp.inner_apply, sum_eq_single (0 : Fin 12)]
  · simp [matrixLift, fee, ite_smul, real_inner_smul_right]
  · intro i _ hi; simp [matrixLift, fee, hi]
  simp

theorem subtract_fee (A : Square 12) (p : ℝ) (x : V) :
    ⟪x, matrixLift (A - fee p) x⟫ = ⟪x, matrixLift A x⟫ - p * ⟪x 0,x 0⟫ := by
  have e : matrixLift (A - fee p) x = matrixLift A x - matrixLift (fee p) x := by
    ext
    simp [matrixLift, sub_smul, Finset.sum_sub_distrib]
  rw [e, inner_sub_right, fee_form]

theorem split (A : Square 12) (x y : V) :
    ⟪x, matrixLift A y⟫ = ⟪R x, matrixLift A (R y)⟫ +
      ⟪x - R x, matrixLift A (y - R y)⟫ := by
  have h : matrixLift A (y - R y) = matrixLift A y - matrixLift A (R y) := by
    ext
    simp [matrixLift, smul_sub, Finset.sum_sub_distrib]
  rw [h, inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [diagAct_symm (oldProjection_proj ho).symm _ _, matrixLift_comm,
    diagAct_idem (oldProjection_proj ho)]
  ring

theorem split_signed (B : Square 12) (x : V) :
    ⟪x, matrixLift B (S x)⟫ = ⟪R x, matrixLift B (S (R x))⟫ +
      ⟪x - R x, matrixLift B (S (x - R x))⟫ := by
  have hc : R (S x) = S (R x) := by
    ext i
    exact DFunLike.congr_fun (oldProjection_mean ho).eq (x i)
  have hs : S (x - R x) = S x - S (R x) := by ext i; exact map_sub _ _ _
  rw [split ho B x, hc, hs]

theorem keep_line (T : Square 12) (x : V) :
    ⟪R x, matrixLift T (L (R x))⟫ = ⟪x, matrixLift T (L x)⟫ := by
  have h : L (R x) = L x := by ext i; exact line_oldProjection ho _
  have g : R (L x) = L x := by ext i; exact oldProjection_line ho _
  rw [h, diagAct_symm (oldProjection_proj ho).symm, matrixLift_comm, g]

end

end Paley.Higher.FourAxis
