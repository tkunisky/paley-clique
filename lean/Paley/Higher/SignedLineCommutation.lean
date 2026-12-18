/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.CosineTest
import all Paley.FreeProb.Rows7To12UnconditionalComparison
import all Paley.FreeProb.Rows7To12ModelComparisons
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Row5MellinCommutationCollapse
import Mathlib.Tactic

/-!
# Transport of the mean of the two signed variables

An element stabilizing a line takes each degree-one Mellin operator to
one of the two. Invertibility suffices to show their sum is fixed.
Conjugation transports both the mean and the first-letter projection.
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

open Row5PureCovariantMarginalClosure Row5MellinCommutationCollapsePush
open ChartToOpenPathComparison Row5SineDiagonalization

attribute [local instance] Rows7To12ModelComparisonsPush.instPrime

private theorem degree_one {g : List DetLetter} (hg : inPairStabGap g)
    (a b : ℕ) (hab : a + b = 1) :
    act ho g * signedCheb ho a b = signedCheb ho 1 0 * act ho g ∨
    act ho g * signedCheb ho a b = signedCheb ho 0 1 * act ho g := by
  obtain ⟨r, _, hr, h⟩ := slide_mel g hg (a,b)
  have he : act ho g * signedCheb ho a b = signedCheb ho r.1 r.2 * act ho g := by
    rw [act, signedCheb, signedCheb, ← path_append, ← path_append]
    apply op_eq ho (A := fun n => ev (single (melPath r ++ dets g)) n)
      (R := debt g * dim (a,b)) (S := 0)
    · intro n
      rw [ev_single, ev_single, evalOpenPath_append, evalOpenPath_append, melPath,
        evalOpenPath_singleton, evalOpenPath_singleton]
      exact (h _ (card_zmod_mod_four _ (good n))).symm
    · intro n
      rw [show melPath r = [.mellin r.1 r.2] from rfl, sub_self]
      exact remBound_zero
  change r.1 + r.2 = a + b at hr
  rcases (show (r.1 = 1 ∧ r.2 = 0) ∨ (r.1 = 0 ∧ r.2 = 1) from by omega) with h|h
  · exact .inl (by rwa [h.1,h.2] at he)
  · exact .inr (by rwa [h.1,h.2] at he)

theorem mean_stabilizer {g : List DetLetter} (hg : inPairStabGap g) :
    Commute (signedMean ho) (act ho g) := by
  let U := act ho g
  let A := signedCheb ho 1 0
  let B := signedCheb ho 0 1
  have cancel (h : U * A = U * B) : A = B := by
    have e := congrArg (fun x => act ho (detPathAdj g) * x) h
    change act ho (detPathAdj g) * (act ho g * A) =
      act ho (detPathAdj g) * (act ho g * B) at e
    simpa only [← mul_assoc, act_back, one_mul] using e
  suffices U * (A+B) = (A+B) * U by
    change ((1 / 2 : ℝ) • (A+B)) * U = U * ((1 / 2 : ℝ) • (A+B))
    rw [smul_mul_assoc, mul_smul_comm, this]
  rw [mul_add, add_mul]
  rcases degree_one ho hg 1 0 rfl with ha|ha <;>
    rcases degree_one ho hg 0 1 rfl with hb|hb
  · have e := cancel (ha.trans hb.symm)
    change U * A = A * U at ha
    rw [← e, ha]
  · exact congrArg₂ (· + ·) ha hb
  · exact (congrArg₂ (· + ·) ha hb).trans (add_comm _ _)
  · have e := cancel (ha.trans hb.symm)
    change U * B = B * U at hb
    rw [e, hb]

def lineMean (a : Axis) : Op ho := reindex ho (frame a) (signedMean ho)

theorem lineMean_symm (a : Axis) : SymOp (lineMean ho a) :=
  reindex_symm ho _ (signedMean_symm ho)

theorem lineMean_commutes {a : Axis} {i : Color} (h : Along a i) :
    Commute (lineMean ho a) (step ho i) := by
  have e := (mean_stabilizer ho (edge_stabilizer h)).eq
  rw [act_append, act_append] at e
  have t := congrArg (fun A => act ho (frame a) * A * act ho (detPathAdj (frame a))) e
  simp only [mul_assoc, act_cancel, mul_one] at t
  rw [← mul_assoc (act ho (frame a)) (act ho (detPathAdj (frame a))), act_cancel, one_mul] at t
  change lineMean ho a * step ho i = step ho i * lineMean ho a
  simpa only [lineMean, reindex, step, mul_assoc] using t

theorem reindex_inner (f : List DetLetter) (T : Op ho) (x y : Space ho) :
    ⟪x, reindex ho f T y⟫ = ⟪act ho (detPathAdj f) x, T (act ho (detPathAdj f) y)⟫ := by
  rw [act_adjoint, detPathAdj_involutive]
  rfl

theorem evalForm_reindex (f : List DetLetter) (M : Square 2) (T : Op ho) (x : Inputs ho) :
    evalForm ho M (reindex ho f T) x =
      evalForm ho M T (fun i => act ho (detPathAdj f) (x i)) := by
  simp only [evalForm, reindex_inner]

theorem pointwise_line (a : Axis) (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) (x : Inputs ho) :
    evalForm ho row13Coupling (lineMean ho a) x ≤
      evalForm ho (row13DEval s) 1 x + evalForm ho (row13T s) (axisQ ho a) x := by
  have e : reindex ho (frame a) 1 = 1 := by rw [reindex, mul_one, act_cancel]
  rw [lineMean, axisQ, evalForm_reindex, evalForm_reindex,
    ← e, evalForm_reindex]
  exact signed_pointwise ho s hs _

end

end Paley.Higher.SignedLines
