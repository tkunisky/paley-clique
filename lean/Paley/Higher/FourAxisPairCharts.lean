/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisPairModel
public import Paley.Higher.PairInputs
public import Paley.Higher.Row23LineComparison
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Tree.FreeProductRealization
import all Paley.Tree.FreeProductProjection
import all Paley.Tree.CliqueStateFaces
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import all Paley.FreeProb.Rows7To12ModelComparisons
import all Paley.FreeProb.Rows7To12UnconditionalComparison

import Mathlib.Tactic

/-!
Rotate pair expressions and transfer all three original input families.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.FourAxis

open Paley.Arithmetic AppendixAAdmissible AppendixAL2
open MellinByConference.Curve.Convolution.Vertex
open MellinBlocks.Radial (Token Script project extent)
open Paley.FreeProb Row5PunctureAndRuleCombinatorics Row5DetAndAltOpenPaths Row5SineDiagonalization
open AmalgamatedCentering Row10AndRow7OpenWordBridge ChartToOpenPathComparison
open Rows6And8And10ChartBridge QuartetFreeMoments
open Rows9And11And12OutlierSectorBridge CliqueFrameArithmeticBridge
open Paley.Tree Paley.Quartet Filter Topology Matrix
open scoped RealInnerProductSpace Matrix
open AppendixACofactor MonodromyRecord Row5PureCovariantMarginalClosure
open Row5DetRuleAndCenterComplete
open scoped Matrix.Norms.Elementwise
open SignedLines (Color Axis Marks maskLetters rot frame edge edges edge_nf edges_nf frame_gap
  frames_separate frame_cover pull Along axis_stabilizer edge_stabilizer frame_mask Tracks Position
  Outward first second pairAxis along_iff along_pair first_ne axis_ext Label relabel relabel_along
  relabel_pair relabel_mul onLines axis axis_along axis_mul axis_surjective labels_card
  label_sum scalar_sum sum_branch sum_axis site sum_positions)
open Rows7To12FromOpenWordCascadePush (Represents)
open SignedLines (localDet localDet_rep localDet_transpose symmetricDet wordCombo
  adjCombo adj_eval selfPart rep_mul rep_adj fieldCubic PairExpr)
open Finset
open SignedLines (evenLine oddLine)
open SignedLines.PairExpr

noncomputable section

attribute [local instance] instPrime
open UniformSpace

variable (ho : Rate)

theorem pair_framed_form (a : PairExpr) (i : Fin 3)
    (x y : Space ho) :
    ⟪x, old ho (a.framed (rot i)) y⟫ =
      ⟪shiftBy ho (detPathAdj (frame (evenLine i))) (chart ho x),
        old ho a.combo (shiftBy ho (detPathAdj (frame (evenLine i))) (chart ho y))⟫ := by
  have f : frame (evenLine i) = [.perm (rot i)⁻¹] := by fin_cases i <;> rfl
  have g : detPathAdj (frame (evenLine i)) = [.perm (rot i)] := by
    rw [f]
    change [DetLetter.perm ((rot i)⁻¹)⁻¹] = _
    rw [inv_inv]
  rw [framed, turned, old_mul, old_mul, old_mul, old_mul, mul_apply_eq_comp, mul_apply_eq_comp,
    show old ho dPlusCombo = chart ho from rfl, ← chart_symm, mul_apply_eq_comp, mul_apply_eq_comp,
    act_adjoint,
    detPathAdj_involutive, g, f]
  rfl

def frameWord (a : Axis) (i : Color) := frame a ++ edge i ++ detPathAdj (frame a)

def key (f : List DetLetter) :=
  ((detNormalForm f).confWord, (detNormalForm f).mask, (detNormalForm f).perm)

theorem frame_steps (a : Axis) :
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

theorem pair_line_frame (a : Axis) (p : PairExpr) :
    reindex ho (frame a) (pairBase ho p) = p.radialOp ho a := by
  unfold pairBase radialOp
  induction p with
  | one => rw [PairExpr.eval, PairExpr.eval, reindex, mul_one, act_cancel]
  | adj => exact lineAdj_reindex ho a
  | signed => rfl
  | scale r p ih =>
    rw [PairExpr.eval, PairExpr.eval, ← ih, reindex, reindex, mul_smul_comm, smul_mul_assoc]
  | add p q hp hq =>
    rw [PairExpr.eval, PairExpr.eval, ← hp, ← hq, reindex, reindex, reindex, mul_add, add_mul]
  | mul p q hp hq =>
    rw [PairExpr.eval, PairExpr.eval, ← hp, ← hq, reindex, reindex, reindex]
    simp only [← mul_assoc]
    rw [mul_assoc _ (shiftBy ho (detPathAdj _)) (shiftBy ho _), act_back, mul_one]

theorem pair_line_inner (p : PairExpr) (a : Axis) (x y : Space ho)
    (hy : chart ho y = y) :
    ⟪x,p.radialOp ho a y⟫ = ⟪shiftBy ho (detPathAdj (frame a)) x,
      old ho p.combo (shiftBy ho (detPathAdj (frame a)) y)⟫ := by
  rw [← pair_line_frame, reindex_inner, (pair_on_base ho p _ (pairMask_framed ho a y hy)).1]

theorem pair_sum_lines (p : PairExpr) (x y : Space ho) :
    (∑ i, ⟪x,old ho (p.framed (rot i)) y⟫) / 3 =
      (∑ a, ⟪chart ho x,p.radialOp ho a (chart ho y)⟫) / 6 := by
  have h (z : Space ho) : chart ho (chart ho z) = chart ho z := by
    exact (chart_projection ho).idem z
  have he (f : Axis → ℝ) : ∑ a, f a = ∑ i, (f (evenLine i) + f (oddLine i)) := by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty]
    simp [evenLine, oddLine, add_assoc]
  rw [he]
  simp_rw [pair_line_inner ho p _ _ _ (h y), frame_on_chart ho _ _ (h x),
    frame_on_chart ho _ _ (h y), ← pair_framed_form ho p, sum_add_distrib]
  ring

open Rows9And11And12OutlierSectorBridge Matrix

theorem pair_mixed_link {A B : Family} {L N : OpenCombo} (ha : Represents A L)
    (hb : Represents B N) (p : PairExpr) :
    Link ho (p.mixed A B) (fun x =>
      (∑ a, ⟪chart ho (old ho L x),p.radialOp ho a (chart ho (old ho N x))⟫) / 6) := by
  have h := (Link.sum univ (fun i =>
    rep_cross ho ha (rep_mul (p.represented (rot i)) hb))).scale (1/3)
  have he (x : Space ho) :
      (1/3 : ℝ) * ∑ i, ⟪old ho L x, old ho (comboMul (p.framed (rot i)) N) x⟫ =
        (∑ a, ⟪chart ho (old ho L x),p.radialOp ho a (chart ho (old ho N x))⟫) / 6 := by
    simp_rw [old_mul, mul_apply_eq_comp]
    rw [← pair_sum_lines]
    ring
  simp_rw [he] at h
  exact h

open SignedLines (PairInput)
open SignedLines.PairInput (unit)

theorem test_link (c : ℝ)
    (p : PairExpr) (a : PairInput) :
    Link ho (a.test c p) (fun x =>
      (∑ b, ⟪chart ho (old ho (a.words c) x),p.radialOp ho b (chart ho x)⟫) / 6) := by
  have h := pair_mixed_link ho (p := p) (a.represented c) (unit.represented c)
  have he : old ho (unit.words c) = chart ho := rfl
  simp_rw [he, (chart_projection ho).idem] at h
  exact h

end

end Paley.Higher.FourAxis
