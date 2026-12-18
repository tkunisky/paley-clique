/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Row12GrowingShiftedMomentsBridge
import all Paley.FreeProb.Row12GrowingShiftedMomentsBridge
import all Paley.FreeProb.Row12SecondMoment
import Mathlib.Tactic

/-!
# Semicircle centering for the second moment of Row 12

Removing a scalar diagonal joins its two incident operators. In particular a pair
of distinct marks can survive even when both diagonal factors are constant.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Row12CenteredCycleExpansionPush

open Row12FromOpenWordBridge Row12SecondMomentPush
open Finset Filter Matrix Topology
open Paley.Tree Paley.FreeProb.FiveFaceCliqueBridge Paley.FreeProb.TwoCopiesRowLimitBridge
open Paley.FreeProb.Row12TwoCopyOperatorBridge Paley.FreeProb.Row12SpectralTailAndAnchorBridge
open Paley.FreeProb.Row12IndependentMarkBridge Paley.FreeProb.Row12DistinctTripleRepair
open Paley.FreeProb.CliqueFrameArithmeticBridge Paley.FreeProb.ChartToOpenPathComparison
open Paley.FreeProb.Row10AndRow7OpenWordBridge Paley.FreeProb.AmalgamatedCentering
open Paley.FreeProb.Row5DetAndAltOpenPaths Paley.FreeProb.Row5PunctureAndRuleCombinatorics
open Paley.Arithmetic.AppendixAAdmissible

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

open Polynomial Row12GrowingShiftedMomentsBridge QuartetFreeMoments

theorem D_add (p r : ℝ[X]) : D K (p + r) = D K p + D K r := by
  ext i j
  by_cases h : i = j <;> simp [D, h]

theorem D_smul (c : ℝ) (p : ℝ[X]) : D K (c • p) = c • D K p := by
  ext i j
  by_cases h : i = j <;> simp [D, h, Polynomial.smul_eq_C_mul]

theorem D_C (c : ℝ) : D K (C c) = c • (1 : ChartMat K) := by
  simpa only [Polynomial.smul_eq_C_mul, mul_one, D_one] using D_smul (K := K) c 1

private abbrev P (n : ℕ) := ZMod (primeModFourSeq n).val

private instance primeFact (n : ℕ) : Fact (primeModFourSeq n).val.Prime :=
  ⟨(primeModFourSeq n).property.1⟩

private theorem sizes (n : ℕ) : Fintype.card (P n) % 4 = 1 ∧ 13 ≤ Fintype.card (P n) := by
  unfold P
  rw [ZMod.card]
  exact ⟨(primeModFourSeq n).property.2, primeModFourSeq_ge_thirteen n⟩

private theorem trace_limit (p : ℝ[X]) :
    Tendsto (fun n => normTrace (D (P n) p)) atTop (𝓝 (mean p)) := by
  have ht : Tendsto (fun n : ℕ => Real.sqrt (Fintype.card (P n))) atTop atTop := by
    simp only [P, ZMod.card]
    exact Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp primeModFourSeq_tendsto_atTop)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [(ht.const_div_atTop (err p)).eventually (gt_mem_nhds hε)] with n hn
  rw [Real.dist_eq]
  exact (abs_trace_D (sizes n).1 (sizes n).2 p).trans_lt hn

theorem mean_C (c : ℝ) : mean (C c) = c := by
  apply tendsto_nhds_unique (trace_limit _)
  have h (n : ℕ) : normTrace (D (P n) (C c)) = c := by
    rw [D_C, normTrace_smul', normTrace_one' (sizes n).1 (sizes n).2, mul_one]
  simp only [h]
  exact tendsto_const_nhds

theorem mean_add (p r : ℝ[X]) : mean (p + r) = mean p + mean r := by
  apply tendsto_nhds_unique (trace_limit _)
  simp only [D_add, normTrace_add']
  exact (trace_limit p).add (trace_limit r)

def centerPoly (p : ℝ[X]) := p - C (mean p)

theorem centerPoly_add_mean (p : ℝ[X]) : centerPoly p + C (mean p) = p :=
  sub_add_cancel _ _

theorem mean_centerPoly (p : ℝ[X]) : mean (centerPoly p) = 0 := by
  have h := mean_add (centerPoly p) (C (mean p))
  rw [centerPoly_add_mean, mean_C] at h
  linarith

theorem centerPoly_C (c : ℝ) : centerPoly (C c) = 0 := by
  rw [centerPoly, mean_C, sub_self]

theorem centerPoly_one : centerPoly 1 = 0 := by
  simpa using centerPoly_C 1

theorem mean_one : mean 1 = 1 := by
  simpa using mean_C 1

theorem split_slot {f : ℝ[X] → ℝ} (h : IsLinearMap ℝ f) (p : ℝ[X]) :
    f p = f (centerPoly p) + mean p * f 1 := by
  have e := h.map_add (centerPoly p) (mean p • (1 : ℝ[X]))
  rw [h.map_smul, Polynomial.smul_eq_C_mul, mul_one, centerPoly_add_mean] at e
  exact e


local macro "solve_slot" : tactic => `(tactic|
  (constructor <;> intros <;>
    simp only [value, pairing, sandwich, D_add, D_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, normTrace_add', normTrace_smul', smul_eq_mul]))

theorem marked_p (b : ℝ) (r : ℝ[X]) :
    IsLinearMap ℝ (fun x => value K b (.marked x r)) := by
  solve_slot

theorem marked_r (b : ℝ) (p : ℝ[X]) :
    IsLinearMap ℝ (fun x => value K b (.marked p x)) := by
  solve_slot

theorem triangle_p (b : ℝ) (r s : ℝ[X]) :
    IsLinearMap ℝ (fun x => value K b (.triangle x r s)) := by
  solve_slot

theorem triangle_r (b : ℝ) (p s : ℝ[X]) :
    IsLinearMap ℝ (fun x => value K b (.triangle p x s)) := by
  solve_slot

theorem triangle_s (b : ℝ) (p r : ℝ[X]) :
    IsLinearMap ℝ (fun x => value K b (.triangle p r x)) := by
  solve_slot

theorem markedTwo_p (b : ℝ) (r s : ℝ[X]) :
    IsLinearMap ℝ (fun x => value K b (.markedTwo x r s)) := by
  solve_slot

theorem markedTwo_r (b : ℝ) (p s : ℝ[X]) :
    IsLinearMap ℝ (fun x => value K b (.markedTwo p x s)) := by
  solve_slot

theorem markedTwo_s (b : ℝ) (p r : ℝ[X]) :
    IsLinearMap ℝ (fun x => value K b (.markedTwo p r x)) := by
  solve_slot

theorem four_p (b : ℝ) (t r s : ℝ[X]) :
    IsLinearMap ℝ (fun x => value K b (.four x t r s)) := by
  solve_slot

theorem four_t (b : ℝ) (p r s : ℝ[X]) :
    IsLinearMap ℝ (fun x => value K b (.four p x r s)) := by
  solve_slot

theorem four_r (b : ℝ) (p t s : ℝ[X]) :
    IsLinearMap ℝ (fun x => value K b (.four p t x s)) := by
  solve_slot

theorem four_s (b : ℝ) (p t r : ℝ[X]) :
    IsLinearMap ℝ (fun x => value K b (.four p t r x)) := by
  solve_slot

theorem markedTwo_rotate (b : ℝ) (r s : ℝ[X]) :
    value K b (.markedTwo 1 r s) =
      normTrace (D K r * sandwich K s * Quartet.opBb K b) := by
  rw [value, pairing, D_one, Matrix.one_mul, Matrix.mul_assoc,
    Row12GrowingShiftedMomentsBridge.rotate]

theorem markRest_centered (hq : Fintype.card K % 4 = 1) (b : ℝ) (p r : ℝ[X]) :
    markRest K b b (centerPoly p) (centerPoly r) =
      value K b (.marked (centerPoly p) (centerPoly r)) -
        sameWeight b b * scalarPart (centerPoly p) (centerPoly r) *
          normTrace (Quartet.opB0 K ^ 2) := by
  rw [value, marks hq, markRest]
  ring

/-- A missing diagonal is absorbed into the adjacent operators. -/
abbrev Centered := {p : ℝ[X] // mean p = 0}

def centered (p : ℝ[X]) : Centered := ⟨centerPoly p, mean_centerPoly p⟩

/-- The last three marked cases distinguish a fused pair, a fused edge and
a signed product with no remaining diagonal. -/
inductive CenteredWord where
  | triangle (p r s : Centered)
  | four (p t r s : Centered)
  | marked (b c : ℝ) (p r : Centered)
  | singleMarkPair (b c : ℝ) (p : Centered)
  | signedPair
  | markedTwo (b : ℝ) (p r s : Centered)
  | leftEdge (b : ℝ) (r s : Centered)
  | rightEdge (b : ℝ) (p s : Centered)
  | bothEdges (b : ℝ) (s : Centered)

def evaluate (K : Type) [Field K] [Fintype K] [DecidableEq K] : CenteredWord → ℝ
  | .triangle p r s => value K 0 (.triangle p r s)
  | .four p t r s => value K 0 (.four p t r s)
  | .marked b c p r => pairing p (Quartet.opBb K b) r (Quartet.opBb K c)
  | .singleMarkPair b c p => normTrace (D K p * Quartet.opBb K b * Quartet.opBb K c)
  | .signedPair => normTrace (Quartet.opB0 K * Quartet.opB1 K)
  | .markedTwo b p r s => value K b (.markedTwo p r s)
  | .leftEdge b r s => normTrace (D K r * sandwich K s * Quartet.opBb K b)
  | .rightEdge b p s => normTrace (D K p * Quartet.opBb K b * sandwich K s)
  | .bothEdges b s => normTrace (Quartet.opBb K b * sandwich K s)

/-- A finite linear combination with centered polynomial arguments by construction. -/
inductive CenteredCycleList where
  | nil
  | atom (w : CenteredWord)
  | add (u v : CenteredCycleList)
  | scale (c : ℝ) (u : CenteredCycleList)

def total (K : Type) [Field K] [Fintype K] [DecidableEq K] : CenteredCycleList → ℝ
  | .nil => 0
  | .atom w => evaluate K w
  | .add u v => total K u + total K v
  | .scale c u => c * total K u

structure Expansion where
  main : ℝ
  cost : ℝ
  words : CenteredCycleList

def Expansion.estimate (E : Expansion) : Estimate := ⟨E.main, E.cost, fun F => total F E.words⟩

def plus (E H : Expansion) : Expansion :=
  ⟨E.main + H.main, E.cost + H.cost, .add E.words H.words⟩

def times (a : ℝ) (E : Expansion) : Expansion :=
  ⟨a * E.main, |a| * E.cost, .scale a E.words⟩

def scalar (a c : ℝ) : Expansion := ⟨a, c, .nil⟩

def keep (w : CenteredWord) : Expansion := ⟨0, 0, .atom w⟩

private theorem plus_valid {E H : Expansion} {x y : ℝ} (h : E.estimate.Valid K x)
    (g : H.estimate.Valid K y) : (plus E H).estimate.Valid K (x + y) := by
  simp only [Estimate.Valid, Expansion.estimate, plus, total, add_div] at *
  refine le_trans ?_ (add_le_add h g)
  refine le_trans ?_ (abs_add_le _ _)
  exact le_of_eq (congrArg _ (by ring))

private theorem times_valid (a : ℝ) {E : Expansion} {x : ℝ} (h : E.estimate.Valid K x) :
    (times a E).estimate.Valid K (a * x) := by
  simp only [Estimate.Valid, Expansion.estimate, times, total, ← mul_sub, abs_mul,
    mul_div_assoc] at *
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

private theorem keep_valid (w : CenteredWord) : (keep w).estimate.Valid K (evaluate K w) := by
  simp [Estimate.Valid, Expansion.estimate, keep, total]


def branch (p : ℝ[X]) (E H : Expansion) := plus E (times (mean p) H)

private theorem branch_valid {f : ℝ[X] → ℝ} (h : IsLinearMap ℝ f) (p : ℝ[X])
    {E H : Expansion} (he : E.estimate.Valid K (f (centerPoly p)))
    (hh : H.estimate.Valid K (f 1)) : (branch p E H).estimate.Valid K (f p) := by
  rw [split_slot h p]
  exact plus_valid he (times_valid _ hh)

def gap (p r s : ℝ[X]) := scalar 0 (triangleCost p r s)

private theorem gap_valid (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (p r s : ℝ[X]) (h : p = 1 ∨ r = 1 ∨ s = 1) :
    (gap p r s).estimate.Valid K (value K 0 (.triangle p r s)) := by
  simpa only [gap, scalar, Expansion.estimate, Estimate.Valid, total, sub_zero] using
    triangle_bound hq h13 p r s h

def tri (p r s : ℝ[X]) :=
  branch p (branch r (branch s (keep (.triangle (centered p) (centered r) (centered s)))
    (gap (centerPoly p) (centerPoly r) 1)) (gap (centerPoly p) 1 s)) (gap 1 r s)

theorem tri_valid (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (p r s : ℝ[X]) : (tri p r s).estimate.Valid K (value K 0 (.triangle p r s)) := by
  refine branch_valid (triangle_p 0 r s) p ?_ (gap_valid hq h13 _ _ _ (.inl rfl))
  refine branch_valid (triangle_r 0 _ s) r ?_ (gap_valid hq h13 _ _ _ (.inr (.inl rfl)))
  refine branch_valid (triangle_s 0 _ _) s ?_ (gap_valid hq h13 _ _ _ (.inr (.inr rfl)))
  exact keep_valid (.triangle (centered p) (centered r) (centered s))

theorem centered_triangle_estimate (hq : Fintype.card K % 4 = 1)
    (h13 : 13 ≤ Fintype.card K) (b : ℝ) (p r s : ℝ[X]) :
    (Estimate.mk 0 (tri p r s).cost (fun F =>
      value F b (.triangle (centerPoly p) (centerPoly r) (centerPoly s)))).Valid K
        (value K b (.triangle p r s)) := by
  simpa only [tri, branch, plus, times, gap, scalar, keep, Expansion.estimate, Estimate.Valid,
    total, evaluate, centered, mul_zero, add_zero, value] using tri_valid hq h13 p r s

def bare (b c : ℝ) : Expansion :=
  ⟨markMain b c 1 1, markCost b c 1 1, .scale (crossWeight b c) (.atom .signedPair)⟩

def mark (b c : ℝ) (p r : ℝ[X]) :=
  branch p (branch r (keep (.marked b c (centered p) (centered r)))
    (keep (.singleMarkPair b c (centered p))))
    (branch r (keep (.singleMarkPair c b (centered r))) (bare b c))

private theorem pair_p (A B : ChartMat K) (r : ℝ[X]) :
    IsLinearMap ℝ (fun x => pairing x A r B) := by
  solve_slot

private theorem pair_r (A B : ChartMat K) (p : ℝ[X]) :
    IsLinearMap ℝ (fun x => pairing p A x B) := by
  solve_slot

theorem mark_valid (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (b c : ℝ) (p r : ℝ[X]) :
    (mark b c p r).estimate.Valid K (pairing p (Quartet.opBb K b) r (Quartet.opBb K c)) := by
  refine branch_valid (pair_p _ _ r) p (branch_valid (pair_r _ _ _) r ?_ ?_)
    (branch_valid (pair_r _ _ 1) r ?_ ?_)
  · exact keep_valid (.marked b c (centered p) (centered r))
  · rw [pairing, D_one, Matrix.mul_one]
    exact keep_valid (.singleMarkPair b c (centered p))
  · rw [pairing, D_one, Matrix.one_mul, Matrix.mul_assoc,
      Row12GrowingShiftedMomentsBridge.rotate]
    exact keep_valid (.singleMarkPair c b (centered r))
  · simpa only [Estimate.Valid, Expansion.estimate, bare, total, evaluate, markRest_one] using
      mark_estimate hq h13 b c 1 1

theorem mark_main (b c : ℝ) (p r : ℝ[X]) :
    (mark b c p r).main = mean p * mean r * sameWeight b c * (3 / 64) := by
  simp [mark, branch, plus, times, keep, bare, markMain, scalarPart]
  ring

/-- Compose with an estimate for the retained trace. -/
private theorem compose {a x y c : ℝ} {E : Expansion}
    (h : |x - a - y| ≤ c / Real.sqrt (Fintype.card K)) (g : E.estimate.Valid K y) :
    (plus (scalar a c) E).estimate.Valid K x := by
  simp only [Estimate.Valid, Expansion.estimate, plus, scalar, total, zero_add, add_div] at *
  refine le_trans ?_ (add_le_add h g)
  refine le_trans ?_ (abs_add_le _ _)
  exact le_of_eq (congrArg _ (by ring))


def cutMark (b : ℝ) (p r : ℝ[X]) :=
  plus (scalar 0 (markCost b 0 p r + 2 * markedNorm b * pairScale p r + markCost b 0 p r))
    (mark b 0 p r)

private theorem cutMark_valid (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (b : ℝ) (p r : ℝ[X]) :
    (cutMark b p r).estimate.Valid K (value K b (.markedTwo p r 1)) := by
  refine compose ?_ (mark_valid hq h13 b 0 p r)
  rw [add_div]
  refine le_trans ?_ (add_le_add (mark_two_estimate hq h13 b p r) (mark_estimate hq h13 b 0 p r))
  refine le_trans ?_ (abs_sub _ _)
  exact le_of_eq (congrArg _ (by ring))

def doubleMark (b : ℝ) (p r s : ℝ[X]) :=
  branch s
    (branch p
      (branch r (keep (.markedTwo b (centered p) (centered r) (centered s)))
        (keep (.rightEdge b (centered p) (centered s))))
      (branch r (keep (.leftEdge b (centered r) (centered s)))
        (keep (.bothEdges b (centered s)))))
    (cutMark b p r)

theorem doubleMark_valid (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (b : ℝ) (p r s : ℝ[X]) :
    (doubleMark b p r s).estimate.Valid K (value K b (.markedTwo p r s)) := by
  refine branch_valid (markedTwo_s b p r) s ?_ (cutMark_valid hq h13 b p r)
  refine branch_valid (markedTwo_p b r _) p (branch_valid (markedTwo_r b _ _) r ?_ ?_)
    (branch_valid (markedTwo_r b 1 _) r ?_ ?_)
  · exact keep_valid (.markedTwo b (centered p) (centered r) (centered s))
  · rw [value, pairing, D_one, Matrix.mul_one]
    exact keep_valid (.rightEdge b (centered p) (centered s))
  · rw [markedTwo_rotate]
    exact keep_valid (.leftEdge b (centered r) (centered s))
  · rw [value, pairing, D_one, Matrix.one_mul, Matrix.mul_one]
    exact keep_valid (.bothEdges b (centered s))

theorem doubleMark_main (b : ℝ) (p r s : ℝ[X]) :
    (doubleMark b p r s).main = mean s * (mean p * mean r * sameWeight b 0 * (3 / 64)) := by
  simp only [doubleMark, branch, plus, times, keep, cutMark, scalar, mark_main,
    mul_zero, zero_add]

def cut (p t r : ℝ[X]) :=
  plus (scalar (1 / 4 * twoMean p t r) (fourCost p t r)) (doubleMark 0 p r t)

private theorem cut_ok (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (p t r : ℝ[X]) : (cut p t r).estimate.Valid K (value K 0 (.four p t r 1)) :=
  compose (four_estimate hq h13 p t r) (doubleMark_valid hq h13 0 p r t)

/-- Partition the fifteen scalar slices by the first scalar gap in cyclic order. -/
def quad (p t r s : ℝ[X]) :=
  branch s (branch p (branch t (branch r
    (keep (.four (centered p) (centered t) (centered r) (centered s)))
    (cut (centerPoly s) (centerPoly p) (centerPoly t)))
    (cut r (centerPoly s) (centerPoly p)))
    (cut t r (centerPoly s))) (cut p t r)

theorem quad_valid (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (p t r s : ℝ[X]) : (quad p t r s).estimate.Valid K (value K 0 (.four p t r s)) := by
  refine branch_valid (four_s 0 p t r) s ?_ (cut_ok hq h13 p t r)
  refine branch_valid (four_p 0 t r _) p ?_ ?_
  · refine branch_valid (four_t 0 _ r _) t ?_ ?_
    · refine branch_valid (four_r 0 _ _ _) r ?_ ?_
      · exact keep_valid (.four (centered p) (centered t) (centered r) (centered s))
      · rw [four_rotate, four_rotate, four_rotate]
        exact cut_ok hq h13 _ _ _
    · rw [four_rotate, four_rotate]
      exact cut_ok hq h13 _ _ _
  · rw [four_rotate]
    exact cut_ok hq h13 _ _ _

theorem mean_C_mul (a : ℝ) (p : ℝ[X]) : mean (C a * p) = a * mean p := by
  apply tendsto_nhds_unique (trace_limit _)
  simp only [← Polynomial.smul_eq_C_mul, D_smul, normTrace_smul']
  exact (trace_limit p).const_mul a

theorem mean_centerPoly_mul (p t : ℝ[X]) :
    mean (centerPoly p * t) = mean (p * t) - mean p * mean t := by
  rw [eq_sub_iff_add_eq, ← mean_C_mul, ← mean_add, ← add_mul, centerPoly_add_mean]

/-- Two noncrossing pairings and the fourth cumulant of the local operator. -/
theorem quad_main (p t r s : ℝ[X]) :
    (quad p t r s).main =
      (mean (r * p) * mean t * mean s + mean (s * t) * mean p * mean r) / 16 -
        mean p * mean t * mean r * mean s / 64 := by
  simp only [quad, branch, plus, times, keep, cut, scalar, doubleMark_main, twoMean,
    mean_centerPoly, mean_centerPoly_mul, sameWeight]
  ring

theorem quad_one : (quad 1 1 1 1).main = 7 / 64 := by
  rw [quad_main, mul_one, mean_one]
  norm_num

theorem quad_centered (p t r s : Centered) : (quad p t r s).main = 0 := by
  simp [quad_main, p.property, t.property]


def expand (b : ℝ) : Cycle → Expansion
  | .zero => scalar 0 0
  | .mixed p r => scalar 0 (markedNorm (1 - b) * pairScale p r)
  | .triangle p r s => tri p r s
  | .marked p r => mark b b p r
  | .markedTwo p r s => doubleMark b p r s
  | .four p t r s => quad p t r s

def centeredReduceCycle (b : ℝ) (w : Cycle) := (expand b w).estimate

theorem centeredReduceCycle_valid (hq : Fintype.card K % 4 = 1)
    (h13 : 13 ≤ Fintype.card K) (b : ℝ) (w : Cycle) :
    (centeredReduceCycle b w).Valid K (value K b w) := by
  cases w with
  | zero => exact reduceCycle_valid hq h13 b .zero
  | mixed p r => exact reduceCycle_valid hq h13 b (.mixed p r)
  | triangle p r s => exact tri_valid hq h13 p r s
  | marked p r => exact mark_valid hq h13 b b p r
  | markedTwo p r s => exact doubleMark_valid hq h13 b p r s
  | four p t r s => exact quad_valid hq h13 p t r s

def centeredContribution (b : ℝ) (G : ChebMat4) (i j : Index) :=
  centeredReduceCycle b (cycle (term G i).2 (term G j).2)

def centeredCorrection (b : ℝ) (G : ChebMat4) :=
  ∑ i : Index, ∑ j : Index, (term G i).1 * (term G j).1 * (centeredContribution b G i j).main

def centeredExtraCost (b : ℝ) (G : ChebMat4) :=
  ∑ i : Index, ∑ j : Index, |(term G i).1 * (term G j).1| * (centeredContribution b G i j).cost

def centeredRemainder (K : Type) [Field K] [Fintype K] [DecidableEq K] (b : ℝ) (G : ChebMat4) :=
  ∑ i : Index, ∑ j : Index, (term G i).1 * (term G j).1 * (centeredContribution b G i j).rest K

theorem centered_remainder_estimate (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (b : ℝ) (G : ChebMat4) :
    |remainder K b G - centeredCorrection b G - centeredRemainder K b G| ≤
      centeredExtraCost b G / Real.sqrt (Fintype.card K) := by
  simp only [remainder, centeredCorrection, centeredRemainder, centeredExtraCost,
    ← Finset.sum_sub_distrib,
    Finset.sum_div, cycle_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← mul_sub, ← mul_sub, abs_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (centeredReduceCycle_valid hq h13 b _) (abs_nonneg _)

theorem centered_poly_estimate (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (b : ℝ) (G : ChebMat4) :
    |normTrace (row12PolyOp K b G ^ 2) - (knownSquare G + centeredCorrection b G) -
      centeredRemainder K b G| ≤
        (squareErr G + centeredExtraCost b G) / Real.sqrt (Fintype.card K) := by
  rw [add_div]
  refine le_trans ?_ (add_le_add (poly_square_bound hq h13 b G)
    (centered_remainder_estimate hq h13 b G))
  refine le_trans ?_ (abs_add_le _ _)
  exact le_of_eq (congrArg _ (by ring))

/-- Uniform approximation error for the true square, independent of the Chebyshev list. -/
theorem centered_true_estimate (b : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
      Fintype.card F % 4 = 1 → 13 ≤ Fintype.card F →
      ∀ (G : ChebMat4) (δ : ℝ), 0 ≤ δ → δ ≤ 1 → Approximates G δ → (∀ i j, G i j = G j i) →
      |normTrace (chartCompressed (K := F) chartShift b ^ 2) -
        (knownSquare G + centeredCorrection b G) -
        centeredRemainder F b G| ≤ 2 * R * (64 * δ) +
          (squareErr G + centeredExtraCost b G) / Real.sqrt (Fintype.card F) := by
  obtain ⟨R, hr, hn⟩ := exists_uniform_radius b
  refine ⟨R + 64, by positivity, ?_⟩
  intro F _ _ _ hq h13 G δ hd hd' hg hs
  have h := hn F hq G δ hd' hg
  have he : |normTrace (chartCompressed (K := F) chartShift b ^ 2) -
      normTrace (row12PolyOp F b G ^ 2)| ≤ 2 * (R + 64) * (64 * δ) := by
    refine squareStability (chartCompressed_isHermitian hq chartShift b)
      (row12PolyOp_isHermitian hq b hs) (by positivity) (by positivity) ?_
      (quadError hq b hd hg)
    intro v
    rw [show chartCompressed chartShift b + row12PolyOp F b G =
      (chartCompressed chartShift b - row12PolyOp F b G) +
        (row12PolyOp F b G + row12PolyOp F b G) by abel, add_mulVec, dotProduct_add]
    refine (abs_add_le _ _).trans ((add_le_add (quadError hq b hd hg v)
      (quadOfNorm (Quartet.matOpNormLe_add h h) v)).trans ?_)
    nlinarith [Quartet.dotProduct_self_nonneg v]
  refine le_trans ?_ (add_le_add he (centered_poly_estimate hq h13 b G))
  refine le_trans ?_ (abs_add_le _ _)
  exact le_of_eq (congrArg _ (by ring))

section Limits

variable (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]

/-- This includes products of adjacent marks, in particular the signed cross trace. -/
def Cancellation : Prop :=
  ∀ w : CenteredWord, Tendsto (fun n => evaluate (F n) w) atTop (𝓝 0)

theorem total_limit (h : Cancellation F) (u : CenteredCycleList) :
    Tendsto (fun n => total (F n) u) atTop (𝓝 0) := by
  induction u with
  | nil => exact tendsto_const_nhds
  | atom w => exact h w
  | add u v hu hv => simpa only [total, add_zero] using hu.add hv
  | scale a u hu => simpa only [total, mul_zero] using hu.const_mul a

theorem remainder_limit (h : Cancellation F) (b : ℝ) (G : ChebMat4) :
    Tendsto (fun n => centeredRemainder (F n) b G) atTop (𝓝 0) := by
  have ht (i j : Index) := (total_limit F h
    (expand b (cycle (term G i).2 (term G j).2)).words).const_mul ((term G i).1 * (term G j).1)
  simpa only [mul_zero, Finset.sum_const_zero, centeredRemainder, centeredContribution,
    centeredReduceCycle, Expansion.estimate] using
    tendsto_finsetSum univ (fun i _ => tendsto_finsetSum univ (fun j _ => ht i j))

theorem centered_limsup (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hgrow : Tendsto (fun n => Fintype.card (F n)) atTop atTop)
    (h : Cancellation F) (b : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (G : ChebMat4) (δ : ℝ), 0 ≤ δ → δ ≤ 1 → Approximates G δ →
      (∀ i j, G i j = G j i) →
      limsup (fun n => |normTrace (chartCompressed (K := F n) chartShift b ^ 2) -
        (knownSquare G + centeredCorrection b G)|) atTop ≤ 2 * R * (64 * δ) := by
  obtain ⟨R, hr, he⟩ := centered_true_estimate b
  refine ⟨R, hr, fun G δ hd hd' hg hs => ?_⟩
  have ht : Tendsto (fun n => Real.sqrt (Fintype.card (F n))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hgrow)
  have hz := (ht.const_div_atTop (squareErr G + centeredExtraCost b G)).add
    (remainder_limit F h b G).abs
  rw [abs_zero, add_zero] at hz
  apply le_of_forall_pos_le_add
  intro ε hε
  apply limsup_le_of_le (isCoboundedUnder_le_of_le _ (fun _ => abs_nonneg _))
  filter_upwards [hgrow.eventually (eventually_ge_atTop 13),
    hz.eventually (gt_mem_nhds hε)] with n hn hn'
  have hbound := he (F n) (hq n) hn G δ hd hd' hg hs
  refine (abs_sub_le _ (knownSquare G + centeredCorrection b G + centeredRemainder (F n) b G)
    _).trans ?_
  rw [← sub_sub, add_sub_cancel_left]
  exact (add_le_add_left hbound _).trans (by rw [add_assoc]; exact add_le_add_right hn'.le _)

end Limits

theorem constant_mark_rest (b c a d : ℝ) :
    total K (mark b c (C a) (C d)).words =
      a * d * crossWeight b c * normTrace (Quartet.opB0 K * Quartet.opB1 K) := by
  simp [mark, branch, plus, times, keep, bare, total, evaluate, centered, centerPoly_C,
    mean_C, pairing, D, normTrace]
  ring

theorem constant_quad_rest (a b c d : ℝ) :
    (centeredReduceCycle 0 (.four (C a) (C b) (C c) (C d))).rest K = 0 := by
  have hzero : centerPoly 0 = 0 := by simpa using centerPoly_C 0
  have hm : mean 0 = 0 := by simpa using mean_C 0
  simp [centeredReduceCycle, expand, Expansion.estimate, quad, branch, plus, times, keep,
    cut, doubleMark, cutMark, mark, bare, scalar, total, evaluate, centered, centerPoly_C,
    mean_C, hzero, hm, value, pairing, sandwich, D, normTrace, crossWeight]

/-- In a chart of size two the signed product cannot cancel. -/
theorem signedPair_thirteen (hc : Fintype.card K = 13) :
    |evaluate K .signedPair| = 9 / 676 := by
  have hq : Fintype.card K % 4 = 1 := by rw [hc]
  have hd : Fintype.card (Spectral.localSet K) = 2 := by
    rw [Fintype.card_coe]
    have h := Spectral.four_mul_card_localSet hq
    omega
  obtain ⟨x, y, hxy, hu⟩ := Finset.card_eq_two.mp
    (show (univ : Finset (Spectral.localSet K)).card = 2 by rw [card_univ, hd])
  have hz (i : Spectral.localSet K) : Spectral.localX K i i = 0 :=
    sq_eq_zero_iff.mp (by simpa using localX_apply_sq hq i i)
  have hb : Quartet.opB0 K x y = 3 / 26 := by
    rw [opB0_eq_localX_sq hq]
    norm_num [Matrix.mul_apply, hu, hxy, hz, Matrix.one_apply, hc,
      ChartToOpenPathComparison.chartOnes]
  have hb' : Quartet.opB0 K y x = 3 / 26 := by
    rw [← hb]
    exact congrFun (congrFun (Quartet.opB0_isSymm hq).eq x) y
  have hs : |Spectral.projConfR K (some x.val) (some y.val)| = 1 :=
    by
      have hn : some x.val ≠ some y.val := fun e => hxy (Subtype.ext (Option.some.inj e))
      rcases sq_eq_one_iff.mp (Spectral.projConfR_sq_eq_one_of_ne hq hn) with e | e <;>
        simp [e]
  have diag (i : Spectral.localSet K) : Quartet.opB0 K i i = 0 := by
    simp [Quartet.opB0]
  simp only [evaluate, normTrace, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hu,
    Finset.sum_pair hxy, Quartet.opB1, of_apply, diag, hb, hb', hd,
    Spectral.projConfR_symm hq (some y.val) (some x.val)]
  convert congrArg (fun a : ℝ => 9 / 676 * a) hs using 1
  · dsimp
    rw [← abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 676), ← abs_mul]
    congr 1
    ring
  · ring

theorem constant_mark_nonzero (hc : Fintype.card K = 13) :
    (centeredReduceCycle (1 / 2) (.marked 1 1)).rest K ≠ 0 := by
  have h := constant_mark_rest (K := K) (1 / 2) (1 / 2) 1 1
  rw [map_one] at h
  change total K (mark (1 / 2) (1 / 2) 1 1).words ≠ 0
  rw [h]
  have hn : evaluate K .signedPair ≠ 0 := by
    intro he
    have ht := signedPair_thirteen hc
    rw [he, abs_zero] at ht
    norm_num at ht
  exact mul_ne_zero (by norm_num [crossWeight]) hn

/-- No cancellation hypothesis is needed for a constant four-cycle. -/
theorem constant_four_estimate (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (a b c d : ℝ) :
    |value K 0 (.four (C a) (C b) (C c) (C d)) - 7 / 64 * a * b * c * d| ≤
      (quad (C a) (C b) (C c) (C d)).cost / Real.sqrt (Fintype.card K) := by
  have h := centeredReduceCycle_valid hq h13 0 (.four (C a) (C b) (C c) (C d))
  rw [Estimate.Valid, constant_quad_rest, sub_zero] at h
  have hm : (quad (C a) (C b) (C c) (C d)).main = 7 / 64 * a * b * c * d := by
    rw [quad_main, ← map_mul, ← map_mul, mean_C, mean_C, mean_C, mean_C, mean_C, mean_C]
    ring
  rw [← hm]
  exact h

end Paley.FreeProb.Row12CenteredCycleExpansionPush

end
