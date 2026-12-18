/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ProductPairRatio
public import Paley.Higher.FourAxisCubeEntries

import Mathlib.Tactic

/-!
Transport of the signed third Jacobi kernel to the coordinates of an ordered pair.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ProductPairs

open Paley.FreeProb Paley.Quartet Paley.Spectral Paley.Tree
open CliqueFrameArithmeticBridge Row12TwoCopyOperatorBridge Row12FromOpenWordBridge
open Row12AndRows911BulkMomentsPush FiveFaceCliqueBridge
open Paley.Arithmetic Row5SineDiagonalization ChartToOpenPathComparison
open Filter Topology Matrix Finset
open SignedLines
open scoped BigOperators
open Paley.Arithmetic AppendixAAdmissible AppendixAL2 AppendixAMellinStep
open MellinByConference MellinByConference.Curve.Convolution
open MellinByConference.Curve.Convolution.Vertex
open Row5RuleAndCenterClosing
open scoped Matrix

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {S : Finset (Option K)} {T : Option K × Option K × Option K}

open Row12IndependentMarkBridge Row12SpectralTailAndAnchorBridge AppendixAAdmissible

local notation "C" => projConfR K
local notation "U" => projU K

variable (hq : Fintype.card K % 4 = 1)
variable (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1)
variable (ht : T ∈ orderedTriples S)

open Row5DetAndAltOpenPaths Row5FiniteFieldChart

def value (x : K) : ℝ := if h : x ≠ 0 then Cube.entry (Units.mk0 x h) else 0

theorem value_unit (x : Kˣ) : value x.val = Cube.entry x := by
  rw [value, dite_eq_left x.ne_zero, Units.mk0_val]

def unsym (i j : Option K) : Matrix (Option K) (Option K) ℝ :=
  of fun z x => C i z * C i x * value (ratio i j z x)

def cubeSq (K : Type) [Field K] [Fintype K] [DecidableEq K] := torusRestrict (Third.op K 1)

def cubePair (i j : Option K) :=
  pairProj i j * ((1/2 : ℝ) • (unsym i j + (unsym i j)ᵀ)) * pairProj i j

theorem cubePair_symm (i j : Option K) : (cubePair i j)ᵀ = cubePair i j := by
  rw [cubePair, transpose_mul, transpose_mul, transpose_smul, transpose_add,
    transpose_transpose, add_comm, Matrix.mul_assoc]
  simp [pairProj]

include hq

theorem cubeSq_symm : (cubeSq K)ᵀ = cubeSq K := by
  rw [cubeSq, ← sqEmb_mul_mul_transpose, transpose_mul, transpose_mul,
    transpose_transpose, FourAxis.cube_symm hq, Matrix.mul_assoc]

theorem cubeSq_norm : matOpNormLe (cubeSq K) 2 := by
  have h := matOpNormLe_submatrix (FourAxis.cube_bound hq 1) sqToUnit sqToUnit_injective
  norm_num at h
  exact h

theorem entry_unsym : (pairEmb ht)ᵀ * unsym T.1 T.2.1 * pairEmb ht = cubeSq K := by
  ext a b
  rw [pairEmb_entry, unsym, of_apply, sqPoint, sqPoint, ratio_point, value_unit,
    cubeSq, torusRestrict, submatrix_apply, Third.op_one, convMat_apply]
  rw [show ∀ x y z : ℝ, x * y * (x * y * z) = (x * x) * (y * y) * z from by intros; ring,
    projConfR_sq_of_ne hq (Ne.symm (point_ne ht _).1),
    projConfR_sq_of_ne hq (Ne.symm (point_ne ht _).1), one_mul, one_mul]

include hc in
theorem cubePair_transport :
    pairEmb ht * cubeSq K * (pairEmb ht)ᵀ = cubePair T.1 T.2.1 := by
  have h := entry_unsym hq ht
  have h' := congrArg Matrix.transpose h
  rw [transpose_mul, transpose_mul, transpose_transpose, cubeSq_symm hq,
    ← Matrix.mul_assoc] at h'
  have he : (pairEmb ht)ᵀ *
      ((1/2 : ℝ) • (unsym T.1 T.2.1 + (unsym T.1 T.2.1)ᵀ)) * pairEmb ht = cubeSq K := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, h, h',
      ← two_smul ℝ, smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
      one_smul]
  rw [cubePair, ← pairEmb_range hq hc ht, ← he]
  simp only [Matrix.mul_assoc]

end

end Paley.Higher.ProductPairs
