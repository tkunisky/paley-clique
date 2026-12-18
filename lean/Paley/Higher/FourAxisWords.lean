/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.SixAxisFusion
import all Paley.Arithmetic.Row5MellinCommutationCollapse
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import Mathlib.Tactic

/-!
Evaluation and norms for words with six-axis insertions.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.FourAxis

open Paley.Arithmetic AppendixAAdmissible AppendixAL2 AppendixAMellinStep
open MellinByConference.Curve.Convolution MellinBlocks
open MellinByConference.Curve.Convolution.Vertex
open SquareAxis (Token Script project extent)
open Paley.FreeProb Row5PureCovariantMarginalClosure
open Row5MellinCommutationCollapsePush Row5CycleWitnessAndBalancedCovClosure
open Row5PunctureAndRuleCombinatorics Row5DetRuleAndCenterComplete
open Row5RuleAndCenterClosing Row5DetAndAltOpenPaths Row5SineDiagonalization
open AmalgamatedCentering NonRetainedDetSheafPush TwistedNonRetainedClosing
open Finset Polynomial.Chebyshev
open scoped Matrix

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable (hq : Fintype.card K % 4 = 1)
local notation "M" => Matrix Kˣ Kˣ ℝ
local notation "D" => maskMat K true false

def ds (g : List DetLetter) : Script := g.map .det

def flip : Token → Token
  | .det (.perm π) => .det (.perm π⁻¹)
  | s => s

def adj (w : Script) : Script := (w.map flip).reverse

theorem project_adj (w : Script) : project (adj w) = (project w).adj := by
  have h : SquareAxis.mark ∘ flip = OpenLetter.adj ∘ SquareAxis.mark := by
    funext s
    cases s with
    | ordinary | mellin => rfl
    | det l => cases l <;> rfl
  simp only [project, adj, List.map_reverse, List.map_map, h, OpenPath.adj]

theorem adj_cons (l : Token) (w : Script) : adj (l :: w) = adj w ++ [flip l] := by
  simp [adj]

theorem eval_ds (g : List DetLetter) :
    QuartetSquare.eval hq (ds g) = evalOpenPath K hq (g.map .det) := by
  induction g with
  | nil => rfl
  | cons l g ih =>
    change evalDetLetter K l * QuartetSquare.eval hq (ds g) = _
    rw [ih]
    rfl

theorem eval_append (u v : Script) :
    QuartetSquare.eval hq (u ++ v) = QuartetSquare.eval hq u * QuartetSquare.eval hq v := by
  induction u with
  | nil => simp [QuartetSquare.eval]
  | cons l u ih =>
    rw [List.cons_append, QuartetSquare.eval, QuartetSquare.eval, ih, Matrix.mul_assoc]

theorem matrix_transpose (s : Token) :
    (QuartetSquare.matrix hq s)ᵀ = QuartetSquare.matrix hq (flip s) := by
  cases s with
  | det l =>
    have h := evalOpenLetter_transpose hq (.det l)
    cases l <;> exact h
  | ordinary n => exact evalOpenLetter_transpose hq (.ordinary n)
  | mellin a b c d e f => exact six_symm hq a b c d e f

theorem eval_transpose (w : Script) :
    (QuartetSquare.eval hq w)ᵀ = QuartetSquare.eval hq (adj w) := by
  induction w with
  | nil => exact Matrix.transpose_one
  | cons l w ih =>
    rw [QuartetSquare.eval, Matrix.transpose_mul, ih, matrix_transpose, adj_cons, eval_append,
      QuartetSquare.eval, show QuartetSquare.eval hq [] = 1 from rfl, Matrix.mul_one]

def cost : Token → ℕ
  | .det _ => 1
  | .ordinary d => d - 1 + 9
  | .mellin a b c d e f => a + b + (c + d) + (e + f) + 9

def size (w : Script) := (w.map cost).sum

theorem size_add (x y : Script) : size (x ++ y) = size x + size y := by
  simp [size]

theorem size_cons (s : Token) (x : Script) : size (s :: x) = cost s + size x := rfl

theorem size_ds (g : List DetLetter) : size (ds g) = g.length := by
  induction g <;> simp_all [ds, cost, size, Nat.add_comm]

theorem size_bound (w : Script) : extent w ≤ size w := by
  induction w with
  | nil => exact le_rfl
  | cons s w ih =>
    rw [SquareAxis.extent_cons, size_cons]
    refine Nat.add_le_add ?_ ih
    cases s <;> simp only [SquareAxis.length, cost] <;> omega

def tokenWeight : Token → ℝ
  | .det _ => 1
  | .ordinary d => ((max d 1 : ℕ) : ℝ)
  | .mellin a b c d e f =>
    ((a:ℝ)+1)*((b:ℝ)+1) * (((c:ℝ)+1)*((d:ℝ)+1)) * (((e:ℝ)+1)*((f:ℝ)+1))

def weight (w : Script) := (w.map tokenWeight).prod

theorem wt_add (x y : Script) : weight (x ++ y) = weight x * weight y := by simp [weight]

theorem wt_ds (g : List DetLetter) : weight (ds g) = 1 := by
  induction g <;> simp_all [ds, tokenWeight, weight]

theorem wt_cons (s : Token) (x : Script) : weight (s :: x) = tokenWeight s * weight x := rfl

theorem wt_one (x : Script) : 1 ≤ weight x := by
  induction x with
  | nil => exact le_rfl
  | cons s x ih =>
    apply one_le_mul_of_one_le_of_one_le _ ih
    cases s with
    | mellin =>
      refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ?_ ?_) ?_ <;>
        exact one_le_mul_of_one_le_of_one_le (by simp) (by simp)
    | _ => simp [tokenWeight]

theorem wt_nonneg (x : Script) : 0 ≤ weight x := zero_le_one.trans (wt_one x)

theorem eval_bound (w : Script) : Quartet.matOpNormLe (QuartetSquare.eval hq w) (weight w) := by
  induction w with
  | nil => exact Quartet.matOpNormLe_one
  | cons l w ih =>
    refine Quartet.matOpNormLe_mul ?_ ih
    cases l with
    | det d => exact AppendixAColumnL2.matOpNormLe_evalDetLetter hq d
    | ordinary n => exact matOpNormLe_ordinaryOp (abs_torusVertexV_le_two hq) n
    | mellin a b c d e f => exact six_bound hq a b c d e f

theorem wt_pow (w : Script) : weight w ≤ (2 : ℝ) ^ extent w := by
  have h (d : ℕ) : (d:ℝ) + 1 ≤ 2 ^ d := by exact_mod_cast Nat.lt_two_pow_self (n := d)
  induction w with
  | nil => exact le_rfl
  | cons l w ih =>
    rw [wt_cons, SquareAxis.extent_cons, pow_add]
    refine mul_le_mul ?_ ih (wt_nonneg _) (by positivity)
    cases l with
    | det => norm_num [tokenWeight, SquareAxis.length]
    | ordinary n =>
      exact le_trans (Nat.cast_le.mpr (by omega) :
        (↑(max n 1) : ℝ) ≤ ↑(n+1)) (by push_cast; exact h _)
    | mellin a b c d e f =>
      simp only [tokenWeight, SquareAxis.length, pow_add]
      gcongr <;> exact h _

def traceWord (K : Type) [Field K] [Fintype K] [DecidableEq K] (h : Fintype.card K % 4 = 1)
    (w : Script) : ℝ :=
  (QuartetSquare.eval h w).trace / (Fintype.card Kˣ : ℝ)

theorem trace_bound (w : Script) : |traceWord K hq w| ≤ weight w := by
  have h : 0 < (Fintype.card Kˣ : ℝ) := by positivity
  rw [traceWord, abs_div, abs_of_pos h, div_le_iff₀ h, mul_comm]
  exact abs_trace_le_card_mul_of_matOpNormLe (eval_bound hq w)

end

end Paley.Higher.FourAxis
