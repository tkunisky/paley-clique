/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisProductInterpolate
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Tree.FreeProductRealization
import all Paley.Tree.FreeProductProjection
import all Paley.Tree.CliqueStateFaces
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

import Mathlib.Tactic

/-!
Apply the scalar inequality to a simultaneous diagonalization by congruence.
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

namespace Rule

variable {n : ℕ} (r : Rule n) (ho : Rate)

local notation "P" => oldProjection ho
local notation "Y" => r.operator ho
local notation "S" => signedMean ho
local notation "J" => aeval (r.operator ho)
local notation "V" => Space ho

variable {d : ℕ}

local notation "F" => factor r ho
local notation "W" => Column d (Space ho)

def score (A B : Square d) (x : W) :=
  ⟪x,matrixLift A x⟫ - ⟪x,matrixLift B (diagAct S x)⟫

def cut (b : ℝ) (A B : Square d) (x : W) :=
  ⟪x,matrixLift A (diagAct (F b) x)⟫ - ⟪x,matrixLift B (diagAct (F b * S) x)⟫

theorem cut_diagonal (t : Fin d → ℝ) (b : ℝ) (x : W) :
    cut r ho b 1 (diagonal t) x = ∑ j, ⟪x j,energy r ho b (t j) (x j)⟫ := by
  rw [cut, matrixLift_one, lift_diag, PiLp.inner_apply, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  change ⟪x j,F b (x j)⟫ - t j * ⟪x j,F b (S (x j))⟫ = _
  rw [energy, mul_apply_eq_comp]
  change _ = ⟪x j,F b (x j - t j • S (x j))⟫
  rw [map_sub, map_smul, inner_sub_right, real_inner_smul_right]

theorem score_diagonal (t : Fin d → ℝ) (x : W) :
    score ho 1 (diagonal t) x =
      ∑ j, ⟪x j,linePencil ho false (t j) (x j)⟫ := by
  rw [score, matrixLift_one, lift_diag, PiLp.inner_apply, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  change ⟪x j,x j⟫ - t j * ⟪x j,S (x j)⟫ = ⟪x j,x j - t j • S (x j)⟫
  rw [inner_sub_right, real_inner_smul_right]

theorem cut_congr (b : ℝ) (A B U : Square d) (x : W) :
    cut r ho b A B (matrixLift U x) = cut r ho b (Uᴴ * A * U) (Uᴴ * B * U) x := by
  rw [cut, cut, matrixLift_comm, matrixLift_comm, lift_congr, lift_congr]

theorem score_congr (A B U : Square d) (x : W) :
    score ho A B (matrixLift U x) = score ho (Uᴴ * A * U) (Uᴴ * B * U) x := by
  rw [score, score, matrixLift_comm, lift_congr, lift_congr]

theorem endpoint_bound {k : Fin n} {b : ℝ} (hb : b * r.z k = 1)
    (h : |b| * r.radius ≤ 1) {A B : Square d}
    (hm : (A - (2 : ℝ) • B).PosDef) (hp : (A + (2 : ℝ) • B).PosDef) (x : W) :
    (∑ i, r.w i * (1 - b * r.z i) * score ho A B (diagAct (r.sample ho i) x)) ≤
      cut r ho b A B x := by
  obtain ⟨U,t,hu,ha,hb',ht⟩ := lobatto_pencil_basis hm hp
  obtain ⟨v,rfl⟩ : ∃ v, x = matrixLift U v := ⟨_, (matrixLift_inv hu x).symm⟩
  simp_rw [matrixLift_comm, score_congr, cut_congr, ha, hb', cut_diagonal, score_diagonal,
    mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun j _ => r.endpoint_scalar ho hb h (ht j).le (v j)

end Rule

end

end Paley.Higher.FourAxis.ProductRule
