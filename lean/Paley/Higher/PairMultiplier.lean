/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.PairChartCoordinates

import Mathlib.Tactic

/-!
Polynomials in the two pair operators.

Multiplication here takes place on the square chart. The same expression
on the projective line has the pair projection as its identity element.
Both descriptions retain all the intermediate rows.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.SignedLines

open Paley.FreeProb Paley.Quartet Paley.Spectral Paley.Tree
open CliqueFrameArithmeticBridge Row12TwoCopyOperatorBridge Row12FromOpenWordBridge
open Row12AndRows911BulkMomentsPush FiveFaceCliqueBridge
open Paley.Arithmetic Row5SineDiagonalization ChartToOpenPathComparison
open Filter Topology Matrix Finset
open scoped BigOperators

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

open AmalgamatedCentering

inductive PairExpr
  | one
  | adj
  | signed
  | scale (r : ℝ) (a : PairExpr)
  | add (a b : PairExpr)
  | mul (a b : PairExpr)

namespace PairExpr

def eval {R : Type*} [Add R] [Mul R] [SMul ℝ R] (q s h : R) : PairExpr → R
  | .one => q
  | .adj => s
  | .signed => h
  | .scale r a => r • a.eval q s h
  | .add a b => a.eval q s h + b.eval q s h
  | .mul a b => a.eval q s h * b.eval q s h

def square (K : Type) [Field K] [Fintype K] [DecidableEq K] (a : PairExpr) :=
  a.eval 1 (sqChartU K) ((4 : ℝ) • signedPairKernel K)

def proj (i j : Option K) (a : PairExpr) :=
  a.eval (pairProj i j) (pairAdj i j) (pairSigned i j)

def combo : PairExpr → OpenCombo
  | .one => qPlusCombo
  | .adj => compressCombo confCombo
  | .signed => scaleCombo 2 (compressCombo (phiCombo 1 0))
  | .scale r a => scaleCombo r a.combo
  | .add a b => a.combo ++ b.combo
  | .mul a b => comboMul a.combo b.combo

def bound : PairExpr → ℝ
  | .one | .adj => 1
  | .signed => 2
  | .scale r a => |r| * a.bound
  | .add a b => a.bound + b.bound
  | .mul a b => a.bound * b.bound

include hq hc in
theorem transport (a : PairExpr) :
    pairEmb ht * a.square K * (pairEmb ht)ᵀ = a.proj T.1 T.2.1 := by
  unfold square proj
  induction a with
  | one => simpa only [eval, Matrix.mul_one] using pairEmb_range hq hc ht
  | adj => exact pairAdj_transport hq hc ht
  | signed => exact pairSigned_transport hq hc ht
  | scale r a ih => rw [eval, eval, Matrix.mul_smul, Matrix.smul_mul, ih]
  | add a b ha hb => rw [eval, eval, Matrix.mul_add, Matrix.add_mul, ha, hb]
  | mul a b ha hb =>
    rw [eval, eval, ← ha, ← hb, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_assoc (pairEmb ht * _) (pairEmb ht)ᵀ (pairEmb ht), pairEmb_isometry hq ht,
      Matrix.mul_one]

include hq in
theorem lift (a : PairExpr) :
    torusExt (a.square K) = evalCombo K hq a.combo := by
  unfold square
  induction a with
  | one => rw [eval, torusExt_one, combo, evalCombo_qPlusCombo hq]
  | adj => rw [eval, sqChartU_eq_torusRestrict_combo hq, torusExt_torusRestrict_evalCombo, combo]
  | signed =>
    rw [eval, combo, evalCombo_scaleCombo, ← torusExt_torusRestrict_evalCombo hq,
      ← charKernel_phiMult, charKernel_phiMult_one_zero, torusExt_smul, torusExt_smul,
      smul_smul, show (2 : ℝ) * 2 = 4 by norm_num]
  | scale r a ih => rw [eval, torusExt_smul, ih, combo, evalCombo_scaleCombo]
  | add a b ha hb => rw [eval, torusExt_add, ha, hb, combo, evalCombo_append]
  | mul a b ha hb => rw [eval, torusExt_mul, ha, hb, combo, evalCombo_comboMul]

include hq in
theorem norm_square (a : PairExpr) : matOpNormLe (a.square K) a.bound := by
  unfold square
  induction a with
  | one => exact matOpNormLe_one
  | adj =>
    exact matOpNormLe_submatrix (matOpNormLe_projU hq) (fun x : squareSet K => some x.val)
      (fun _ _ e => Subtype.ext (Option.some.inj e))
  | signed =>
    have h := matOpNormLe_smul (matOpNormLe_signedPairKernel hq
      (Paley.Arithmetic.MellinMultConv.norm_mellinSignedSum_le_two hq)) 4
    norm_num at h
    exact h
  | scale r a ih => exact matOpNormLe_smul ih r
  | add a b ha hb => exact matOpNormLe_add ha hb
  | mul a b ha hb => exact matOpNormLe_mul ha hb

theorem embedded_dot {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {E : Matrix ι κ ℝ} (he : Eᵀ * E = 1) (x y : κ → ℝ) :
    (E *ᵥ x) ⬝ᵥ (E *ᵥ y) = x ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, he,
    Matrix.one_mulVec]

theorem norm_embed {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {E : Matrix ι κ ℝ} (he : Eᵀ * E = 1) {M : Matrix κ κ ℝ} {b : ℝ} (hm : matOpNormLe M b) :
    matOpNormLe (E * M * Eᵀ) b := by
  refine ⟨hm.1, fun v => ?_⟩
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, embedded_dot he]
  refine (hm.2 _).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  have h := Quartet.dotProduct_self_nonneg (v - E *ᵥ (Eᵀ *ᵥ v))
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, embedded_dot he,
    dotProduct_comm (E *ᵥ _) v, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at h
  linarith

include hq hc ht in
theorem norm_proj (a : PairExpr) : matOpNormLe (a.proj T.1 T.2.1) a.bound := by
  rw [← a.transport hq hc ht]
  exact norm_embed (pairEmb_isometry hq ht) (a.norm_square hq)

include hq in
theorem norm_combo (a : PairExpr) : matOpNormLe (evalCombo K hq a.combo) a.bound := by
  rw [← a.lift hq, torusExt]
  have h : ((sqEmb K)ᵀ)ᵀ * (sqEmb K)ᵀ = 1 := by
    rw [transpose_transpose, sqEmb_mul_transpose]
  simpa only [transpose_transpose] using norm_embed h (a.norm_square hq)

include hq hc ht in
theorem supported (a : PairExpr) :
    pairProj T.1 T.2.1 * a.proj T.1 T.2.1 = a.proj T.1 T.2.1 ∧
    a.proj T.1 T.2.1 * pairProj T.1 T.2.1 = a.proj T.1 T.2.1 := by
  rw [← a.transport hq hc ht, ← pairEmb_range hq hc ht]
  constructor
  · simp only [← Matrix.mul_assoc, Matrix.mul_assoc (pairEmb ht) (pairEmb ht)ᵀ (pairEmb ht),
      pairEmb_isometry hq ht, Matrix.mul_one]
  · simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (pairEmb ht)ᵀ (pairEmb ht) (pairEmb ht)ᵀ,
      pairEmb_isometry hq ht, Matrix.one_mul]

end PairExpr

end

end Paley.Higher.SignedLines
