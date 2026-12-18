/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisTrace

import Mathlib.Tactic

/-!
Linear combinations and products of six-axis words.
We use the operations from Row5DetAndAltOpenPaths on the enlarged alphabet.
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
open Row10AndRow7OpenWordBridge ChartToOpenPathComparison CliqueFrameArithmeticBridge
open Rows6And8And10ChartBridge Rows9And11And12OutlierSectorBridge

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

abbrev Combo := List (ℝ × Script)

/-- Full-torus evaluation `∑ c • QuartetSquare.eval w` of an open-path combination. -/
def runCombo (K : Type) [Field K] [Fintype K] [DecidableEq K] (hq : Fintype.card K % 4 = 1)
    (L : Combo) : Matrix Kˣ Kˣ ℝ :=
  evalLin (QuartetSquare.eval hq) L

/-- Concatenation product of open-path combinations. -/
def times (L M : Combo) : Combo :=
  L.flatMap fun t => M.map fun u => (t.1 * u.1, t.2 ++ u.2)

@[simp] theorem runCombo_nil (hq : Fintype.card K % 4 = 1) : runCombo K hq [] = 0 := rfl

theorem runCombo_cons (hq : Fintype.card K % 4 = 1) (t : ℝ × Script) (L : Combo) :
    runCombo K hq (t :: L) = t.1 • QuartetSquare.eval hq t.2 + runCombo K hq L := rfl

theorem runCombo_append (hq : Fintype.card K % 4 = 1) (L M : Combo) :
    runCombo K hq (L ++ M) = runCombo K hq L + runCombo K hq M :=
  evalLin_append _ L M

theorem runCombo_scaleCombo (hq : Fintype.card K % 4 = 1) (r : ℝ) (L : Combo) :
    runCombo K hq (scaleCombo r L) = r • runCombo K hq L :=
  evalLin_scaleCombo _ r L

theorem eval_singleton (hq : Fintype.card K % 4 = 1) (s : Token) :
    QuartetSquare.eval hq [s] = QuartetSquare.matrix hq s := by
  simp [QuartetSquare.eval]

private theorem runCombo_map_concat (hq : Fintype.card K % 4 = 1) (c : ℝ) (w : Script)
    (M : Combo) :
    runCombo K hq (M.map fun u => (c * u.1, w ++ u.2)) =
      (c • QuartetSquare.eval hq w) * runCombo K hq M := by
  induction M with
  | nil => simp [runCombo]
  | cons u M ih =>
    rw [List.map_cons, runCombo_cons, runCombo_cons, ih, eval_append]
    simp only [Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_comm u.1 c]

theorem runCombo_times (hq : Fintype.card K % 4 = 1) (L M : Combo) :
    runCombo K hq (times L M) = runCombo K hq L * runCombo K hq M := by
  induction L with
  | nil => simp [times, runCombo]
  | cons t L ih =>
    unfold times at ih ⊢
    rw [List.flatMap_cons, runCombo_append, runCombo_map_concat, ih, runCombo_cons,
      Matrix.add_mul]

def CostBound (P : Script → Prop) (L : Combo) (W : ℝ) (Lc : ℕ) : Prop :=
  l1Weight L ≤ W ∧ ∀ t ∈ L, P t.2 ∧ size t.2 ≤ Lc

theorem l1Weight_map_concat (c : ℝ) (w : Script) (M : Combo) :
    l1Weight (M.map fun u => (c * u.1, w ++ u.2)) = |c| * l1Weight M := by
  induction M with
  | nil => simp
  | cons u M ih => simp only [List.map_cons, l1Weight_cons, ih, abs_mul, mul_add]

theorem l1Weight_times_le (L M : Combo) :
    l1Weight (times L M) ≤ l1Weight L * l1Weight M :=
  l1Weight_flatMap_le L _ _ fun _ _ => (l1Weight_map_concat _ _ _).le

theorem mem_times {L M : Combo} {v : ℝ × Script} (hv : v ∈ times L M) :
    ∃ t ∈ L, ∃ u ∈ M, v = (t.1 * u.1, t.2 ++ u.2) := by
  simp only [times, List.mem_flatMap, List.mem_map] at hv
  obtain ⟨t, ht, u, hu, rfl⟩ := hv
  exact ⟨t, ht, u, hu, rfl⟩

theorem CostBound.mono {P : Script → Prop} {L : Combo} {W W' : ℝ} {Lc Lc' : ℕ}
    (h : CostBound P L W Lc) (hW : W ≤ W') (hL : Lc ≤ Lc') : CostBound P L W' Lc' :=
  ⟨h.1.trans hW, fun t ht => ⟨(h.2 t ht).1, (h.2 t ht).2.trans hL⟩⟩

theorem CostBound.mul {P Q R : Script → Prop} (hPQ : ∀ u v, P u → Q v → R (u ++ v))
    {L M : Combo} {W W' : ℝ} {Lc Lc' : ℕ}
    (hL : CostBound P L W Lc) (hM : CostBound Q M W' Lc') :
    CostBound R (times L M) (W * W') (Lc + Lc') := by
  refine ⟨(l1Weight_times_le L M).trans
    (mul_le_mul hL.1 hM.1 (l1Weight_nonneg _) ((l1Weight_nonneg _).trans hL.1)), fun v hv => ?_⟩
  obtain ⟨t, ht, u, hu, rfl⟩ := mem_times hv
  refine ⟨hPQ _ _ (hL.2 t ht).1 (hM.2 u hu).1, ?_⟩
  rw [size_add]
  exact Nat.add_le_add (hL.2 t ht).2 (hM.2 u hu).2

theorem trace_runCombo_div {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (L : Combo) :
    (runCombo K hq L).trace / (Fintype.card Kˣ : ℝ) = evalLin (traceWord K hq) L := by
  induction L with
  | nil => simp [runCombo]
  | cons t L ih =>
    rw [runCombo_cons, Matrix.trace_add, Matrix.trace_smul, add_div, ih, evalLin_cons,
      smul_eq_mul, smul_eq_mul, traceWord, mul_div_assoc]

end

end Paley.Higher.FourAxis
