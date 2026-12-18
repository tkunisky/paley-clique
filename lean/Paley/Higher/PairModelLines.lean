/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.PairModelBase
import all Paley.FreeProb.Rows7To12UnconditionalComparison
import all Paley.FreeProb.Rows7To12ModelComparisons
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Row5MellinCommutationCollapse
import Mathlib.Tactic

/-!
Average of a pair multiplier over the three choices of distinguished pair.

The corresponding model average runs over six lines. Each line has one
adjacency symbol and one commuting signed symbol.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.SignedLines

open Paley.FreeProb Rows7To12ModelComparisonsPush Rows7To12UnconditionalComparisonPush
open Rows7To12FromOpenWordCascadePush
open Paley.Arithmetic hiding Tail
open AppendixAAdmissible Row5PunctureAndRuleCombinatorics Row5DetAndAltOpenPaths
open AmalgamatedCentering Paley.Tree
open scoped RealInnerProductSpace

noncomputable section

variable (ho : Rows6To23.OpenWordCancellationStmt)

open ChartToOpenPathComparison Finset

def lineAdj (a : Axis) : Op ho :=
  (1/2 : ℝ) • (step ho (first a) + step ho (second a))

theorem lineAdj_symm (a : Axis) : SymOp (lineAdj ho a) := by
  intro x y
  simp only [lineAdj, _root_.smul_apply, _root_.add_apply, real_inner_smul_left,
    real_inner_smul_right, inner_add_left, inner_add_right, step_symm ho _ _ _]

theorem lineAdj_commutes (a : Axis) : Commute (lineMean ho a) (lineAdj ho a) := by
  have he := (lineMean_commutes ho ((along_iff a _).mpr (.inl rfl))).eq
  have hf := (lineMean_commutes ho ((along_iff a _).mpr (.inr rfl))).eq
  unfold Commute SemiconjBy lineAdj
  rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, he, hf]

private def frameWord (a : Axis) (i : Color) := frame a ++ edge i ++ detPathAdj (frame a)

private def key (f : List DetLetter) :=
  ((detNormalForm f).confWord, (detNormalForm f).mask, (detNormalForm f).perm)

private theorem frame_steps (a : Axis) :
    reindex ho (frame a) (step ho 0) + reindex ho (frame a) (step ho 2) =
      step ho (first a) + step ho (second a) := by
  have hs : ∀ b, (key (frameWord b 0) = key (edge (first b)) ∧
      key (frameWord b 2) = key (edge (second b))) ∨
      (key (frameWord b 0) = key (edge (second b)) ∧
      key (frameWord b 2) = key (edge (first b))) := by decide +kernel
  have he (i j : Color) (h : key (frameWord a i) = key (edge j)) :
      reindex ho (frame a) (step ho i) = step ho j := by
    rw [reindex, step, ← act_append, ← act_append]
    apply act_normal
    change detNormalForm (frameWord a i) = detNormalForm (edge j)
    exact congrArg (fun k : List Color × Color × Marks => DetNormalForm.mk k.1 k.2.1 k.2.2) h
  rcases hs a with h|h
  · rw [he _ _ h.1, he _ _ h.2]
  · rw [he _ _ h.1, he _ _ h.2, add_comm]

theorem lineAdj_reindex (a : Axis) : reindex ho (frame a) (baseAdj ho) = lineAdj ho a := by
  rw [lineAdj, ← frame_steps, reindex, reindex, reindex, baseAdj, mul_smul_comm,
    smul_mul_assoc, mul_add, add_mul]

def PairExpr.lineOp (a : Axis) (p : PairExpr) : Op ho := p.eval 1 (lineAdj ho a) (lineMean ho a)

theorem PairExpr.line_frame (a : Axis) (p : PairExpr) :
    reindex ho (frame a) (p.base ho) = p.lineOp ho a := by
  unfold base lineOp
  induction p with
  | one => rw [eval, eval, reindex, mul_one, act_cancel]
  | adj => exact lineAdj_reindex ho a
  | signed => rfl
  | scale r p ih => rw [eval, eval, ← ih, reindex, reindex, mul_smul_comm, smul_mul_assoc]
  | add p q hp hq =>
    rw [eval, eval, ← hp, ← hq, reindex, reindex, reindex, mul_add, add_mul]
  | mul p q hp hq =>
    rw [eval, eval, ← hp, ← hq, reindex, reindex, reindex]
    simp only [← mul_assoc]
    rw [mul_assoc _ (act ho (detPathAdj _)) (act ho _), act_back, mul_one]

theorem PairExpr.line_inner (a : Axis) (p : PairExpr) (x y : Space ho)
    (hy : chart ho y = y) :
    ⟪x,p.lineOp ho a y⟫ = ⟪act ho (detPathAdj (frame a)) x,
      op ho p.combo (act ho (detPathAdj (frame a)) y)⟫ := by
  rw [← line_frame, reindex_inner, (p.on_base ho _ (pairMask_framed ho a y hy)).1]

theorem PairExpr.sum_lines (p : PairExpr) (x y : Space ho) :
    (∑ i, ⟪x,op ho (p.framed (rot i)) y⟫) / 3 =
      (∑ a, ⟪chart ho x,p.lineOp ho a (chart ho y)⟫) / 6 := by
  have h (z : Space ho) : chart ho (chart ho z) = chart ho z := by
    exact (chart_projection ho).idem z
  have he (f : Axis → ℝ) : ∑ a, f a = ∑ i, (f (evenLine i) + f (oddLine i)) := by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty]
    simp [evenLine, oddLine, add_assoc]
  rw [he]
  simp_rw [p.line_inner ho _ _ _ (h y), frame_on_chart ho _ _ (h x),
    frame_on_chart ho _ _ (h y), ← p.framed_form ho, sum_add_distrib]
  ring

open Rows9And11And12OutlierSectorBridge Matrix

def PairExpr.mixed (A B : Family) (p : PairExpr) : Family := fun l =>
  (1/3 : ℝ) • ∑ i, selfPart ((A l)ᵀ * (p.family (rot i) l * B l))

theorem PairExpr.mixed_link {A B : Family} {L N : OpenCombo} (ha : Represents A L)
    (hb : Represents B N) (p : PairExpr) :
    Link ho (p.mixed A B) (fun x =>
      (∑ a, ⟪chart ho (op ho L x),p.lineOp ho a (chart ho (op ho N x))⟫) / 6) := by
  have h := (Link.sum univ (fun i =>
    rep_cross ho ha (rep_mul (p.represented (rot i)) hb))).scale (1/3)
  have he (x : Space ho) :
      (1/3 : ℝ) * ∑ i, ⟪op ho L x, op ho (comboMul (p.framed (rot i)) N) x⟫ =
        (∑ a, ⟪chart ho (op ho L x),p.lineOp ho a (chart ho (op ho N x))⟫) / 6 := by
    simp_rw [op_mul, mul_apply_eq_comp]
    rw [← p.sum_lines]
    ring
  simp_rw [he] at h
  exact h

theorem PairExpr.mixed_dot (A B : Family) (p : PairExpr) {l : ℕ} [Fact l.Prime]
    (hp : l % 4 = 1) (v : Paley.Spectral.localSet (ZMod l) → ℝ) :
    v ⬝ᵥ (p.mixed A B l *ᵥ v) = (∑ i, (A l *ᵥ v) ⬝ᵥ
      (p.rotated (Row5SineDiagonalization.card_zmod_mod_four l hp) (rot i) *ᵥ (B l *ᵥ v))) / 3 := by
  rw [mixed, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec,
    dotProduct_sum]
  simp_rw [selfPart_dot, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v (A l)ᵀ,
    ← Matrix.mulVec_transpose, transpose_transpose, PairExpr.family, dite_eq_left hp]
  ring

end

end Paley.Higher.SignedLines
