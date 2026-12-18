/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ProductPairCubic
public import Paley.Higher.SixAxisSquare

import Mathlib.Tactic

/-!
Transport of the centered quartet square to the coordinates of an ordered pair.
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

def squareValue (x : K) : ℝ := if h : x ≠ 0 then QuartetSquare.entry (Units.mk0 x h) else 0

theorem squareValue_unit (x : Kˣ) : squareValue x.val = QuartetSquare.entry x := by
  rw [squareValue, dite_eq_left x.ne_zero, Units.mk0_val]

def rawSquare (i j : Option K) : Matrix (Option K) (Option K) ℝ :=
  of fun z x => C i z * C i x * squareValue (ratio i j z x)

def squareSq (K : Type) [Field K] [Fintype K] [DecidableEq K] :=
  torusRestrict (QuartetSquare.op K 1)

def squarePair (i j : Option K) :=
  pairProj i j * ((1/2 : ℝ) • (rawSquare i j + (rawSquare i j)ᵀ)) * pairProj i j

theorem squarePair_symm (i j : Option K) : (squarePair i j)ᵀ = squarePair i j := by
  rw [squarePair, transpose_mul, transpose_mul, transpose_smul, transpose_add,
    transpose_transpose, add_comm, Matrix.mul_assoc]
  simp [pairProj]

theorem squareSq_symm : (squareSq K)ᵀ = squareSq K := by
  rw [squareSq, ← sqEmb_mul_mul_transpose, transpose_mul, transpose_mul,
    transpose_transpose, FourAxis.square_symm 1, Matrix.mul_assoc]

include hq

theorem squareSq_norm : matOpNormLe (squareSq K) 2 := by
  have h := matOpNormLe_submatrix (FourAxis.square_bound hq 1) sqToUnit sqToUnit_injective
  norm_num at h
  exact h

theorem entry_rawSquare : (pairEmb ht)ᵀ * rawSquare T.1 T.2.1 * pairEmb ht = squareSq K := by
  ext a b
  rw [pairEmb_entry, rawSquare, of_apply, sqPoint, sqPoint, ratio_point, squareValue_unit,
    squareSq, torusRestrict, submatrix_apply, QuartetSquare.op_one, convMat_apply]
  rw [show ∀ x y z : ℝ, x * y * (x * y * z) = (x * x) * (y * y) * z from by intros; ring,
    projConfR_sq_of_ne hq (Ne.symm (point_ne ht _).1),
    projConfR_sq_of_ne hq (Ne.symm (point_ne ht _).1), one_mul, one_mul]

include hc in
theorem squarePair_transport :
    pairEmb ht * squareSq K * (pairEmb ht)ᵀ = squarePair T.1 T.2.1 := by
  have h := entry_rawSquare hq ht
  have h' := congrArg Matrix.transpose h
  rw [transpose_mul, transpose_mul, transpose_transpose, squareSq_symm,
    ← Matrix.mul_assoc] at h'
  have he : (pairEmb ht)ᵀ *
      ((1/2 : ℝ) • (rawSquare T.1 T.2.1 + (rawSquare T.1 T.2.1)ᵀ)) * pairEmb ht = squareSq K := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, h, h',
      ← two_smul ℝ, smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
      one_smul]
  rw [squarePair, ← pairEmb_range hq hc ht, ← he]
  simp only [Matrix.mul_assoc]

end

end Paley.Higher.ProductPairs
