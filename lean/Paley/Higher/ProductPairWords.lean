/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.SixAxisPairSquare
public import Paley.Higher.PairConditionalAdjacency
public import Paley.Higher.PairProducts
public import Paley.Higher.FourAxisGapLift

import Mathlib.Tactic

/-!
Expressions in the pair adjacency and both signed operators. Products keep the square chart.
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
open AmalgamatedCentering Row10AndRow7OpenWordBridge Row5PunctureAndRuleCombinatorics
open FourAxis (Combo times promote runCombo)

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

inductive PairWord
  | basic (p : PairExpr)
  | cube
  | centered
  | scale (r : ℝ) (p : PairWord)
  | add (p q : PairWord)
  | mul (p q : PairWord)

namespace PairWord

def adj := basic .adj
def signed := basic .signed

def eval {R : Type*} [Add R] [Mul R] [SMul ℝ R] (f : PairExpr → R) (Y Z : R) : PairWord → R
  | .basic p => f p
  | .cube => Y
  | .centered => Z
  | .scale r p => r • p.eval f Y Z
  | .add p q => p.eval f Y Z + q.eval f Y Z
  | .mul p q => p.eval f Y Z * q.eval f Y Z

def square (K : Type) [Field K] [Fintype K] [DecidableEq K] :=
  eval (PairExpr.square K) (cubeSq K) (squareSq K)

def proj (i j : Option K) :=
  eval (PairExpr.proj i j) (cubePair i j) (squarePair i j)

def combo : PairWord → Combo
  | .basic p => promote p.combo
  | .cube => times (times (promote qPlusCombo)
      (FourAxis.single [.mellin 0 0 1 0 0 0])) (promote qPlusCombo)
  | .centered => times (times (promote qPlusCombo)
      (FourAxis.single [.mellin 0 0 0 0 1 0])) (promote qPlusCombo)
  | .scale r p => scaleCombo r p.combo
  | .add p q => p.combo ++ q.combo
  | .mul p q => times p.combo q.combo

def bound : PairWord → ℝ
  | .basic p => p.bound
  | .cube => 2
  | .centered => 2
  | .scale r p => |r| * p.bound
  | .add p q => p.bound + q.bound
  | .mul p q => p.bound * q.bound

theorem bound_nonneg (p : PairWord) : 0 ≤ p.bound := by
  induction p with
  | basic p => exact p.bound_nonneg
  | _ => simp only [bound]; positivity

include hq hc in
theorem transport (a : PairWord) :
    pairEmb ht * a.square K * (pairEmb ht)ᵀ = a.proj T.1 T.2.1 := by
  unfold square proj
  induction a with
  | basic p => exact p.transport hq hc ht
  | cube => exact cubePair_transport hq hc ht
  | centered => exact squarePair_transport hq hc ht
  | scale r a ih => rw [eval, eval, Matrix.mul_smul, Matrix.smul_mul, ih]
  | add a b ha hb => rw [eval, eval, Matrix.mul_add, Matrix.add_mul, ha, hb]
  | mul a b ha hb =>
    rw [eval, eval, ← ha, ← hb, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_assoc (pairEmb ht * _) (pairEmb ht)ᵀ (pairEmb ht), pairEmb_isometry hq ht,
      Matrix.mul_one]

include hq in
theorem lift (a : PairWord) : torusExt (a.square K) = runCombo K hq a.combo := by
  unfold square
  induction a with
  | basic p => rw [eval, combo, FourAxis.run_promote, p.lift hq]
  | cube =>
    rw [eval, cubeSq, torusExt_torusRestrict, combo, FourAxis.runCombo_times,
      FourAxis.runCombo_times, FourAxis.run_promote, evalCombo_qPlusCombo]
    simp only [FourAxis.single, FourAxis.runCombo_cons, FourAxis.runCombo_nil,
      add_zero, one_smul, QuartetSquare.eval, QuartetSquare.matrix, Matrix.mul_one,
      FourAxis.six_old, FourAxis.four_new hq, FourAxis.both_left]
  | centered =>
    rw [eval, squareSq, torusExt_torusRestrict, combo, FourAxis.runCombo_times,
      FourAxis.runCombo_times, FourAxis.run_promote, evalCombo_qPlusCombo]
    simp only [FourAxis.single, FourAxis.runCombo_cons, FourAxis.runCombo_nil,
      add_zero, one_smul, QuartetSquare.eval, QuartetSquare.matrix, Matrix.mul_one,
      FourAxis.six_new hq, FourAxis.sqpair_left]
  | scale r a ih => rw [eval, torusExt_smul, ih, combo, FourAxis.runCombo_scaleCombo]
  | add a b ha hb => rw [eval, torusExt_add, ha, hb, combo, FourAxis.runCombo_append]
  | mul a b ha hb => rw [eval, torusExt_mul, ha, hb, combo, FourAxis.runCombo_times]

include hq in
theorem norm_square (a : PairWord) : matOpNormLe (a.square K) a.bound := by
  unfold square
  induction a with
  | basic p => exact p.norm_square hq
  | cube => exact cubeSq_norm hq
  | centered => exact squareSq_norm hq
  | scale r a ih => exact matOpNormLe_smul ih r
  | add a b ha hb => exact matOpNormLe_add ha hb
  | mul a b ha hb => exact matOpNormLe_mul ha hb

end PairWord

end

end Paley.Higher.ProductPairs
