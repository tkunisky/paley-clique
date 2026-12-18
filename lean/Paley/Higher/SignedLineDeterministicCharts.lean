/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.SignedLineFrameTransfer
public import Paley.Higher.Row13ChartWeights
import Mathlib.Tactic

/-!
Representing deterministic walks in clique charts

A matrix and its transpose give the same clique state.
Their average represents the quadratic form of one deterministic walk.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.SignedLines

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree
open scoped RealInnerProductSpace

noncomputable section

variable (ho : Rows6To23.OpenWordCancellationStmt)

open Paley.Arithmetic AppendixAAdmissible Row5PunctureAndRuleCombinatorics
open Row5DetAndAltOpenPaths Row5SineDiagonalization AmalgamatedCentering
open Rows7To12FromOpenWordCascadePush ChartToOpenPathComparison
open Rows9And11And12OutlierSectorBridge Row12SpectralTailAndAnchorBridge
open FiveFaceCliqueBridge Paley.Quartet Paley.Spectral QuartetFreeMoments
open Filter Topology Matrix

variable {A C : Family} {L N : OpenCombo}

open CliqueFrameArithmeticBridge Row12TwoCopyOperatorBridge
open Row12AndRows911BulkMomentsPush Row10AndRow7OpenWordBridge
open scoped BigOperators

open Rows7To12UnconditionalComparisonPush (dets)
open Finset

variable (K : Type) [Field K] [Fintype K] [DecidableEq K]

def evalDet (g : List DetLetter) := (g.map (evalDetLetter K)).prod

theorem evalDet_append (g f : List DetLetter) :
    evalDet K (g ++ f) = evalDet K g * evalDet K f := by
  rw [evalDet, List.map_append, List.prod_append]; rfl

variable {K}

theorem evalDet_eq (hq : Fintype.card K % 4 = 1) (g : List DetLetter) :
    evalOpenPath K hq (dets g) = evalDet K g := by
  induction g with
  | nil => rfl
  | cons a g ih =>
    change evalDetLetter K a * evalOpenPath K hq (dets g) = _
    rw [ih]; rfl

theorem evalDet_transpose (hq : Fintype.card K % 4 = 1) (g : List DetLetter) :
    (evalDet K g)ᵀ = evalDet K (detPathAdj g) := by
  rw [← evalDet_eq hq, evalOpenPath_transpose, dets, OpenPath.adj_map_det]
  exact evalDet_eq hq _

def localDet (g : List DetLetter) : Family := fun p => localRestrict (evalDet (ZMod p) g)

def wordCombo (g : List DetLetter) :=
  comboMul (comboMul dPlusCombo (Rows7To12ModelComparisonsPush.single (dets g))) dPlusCombo

theorem localDet_rep (g : List DetLetter) : Represents (localDet g) (wordCombo g) := by
  refine ⟨1,1,1,zero_le_one,le_rfl,le_rfl,?_⟩
  intro p _ hp
  have hq := card_zmod_mod_four _ hp
  have hn := matOpNormLe_evalDetPath hq g
  rw [← show dets g = g.map .det from rfl, evalDet_eq] at hn
  refine ⟨localOpenLift_localRestrict hq ?_ hn, matOpNormLe_localRestrict hn⟩
  simp [evalCombo, Rows7To12ModelComparisonsPush.single, evalDet_eq hq]

theorem word_form (g : List DetLetter) (x : Space ho) :
    ⟪x, op ho (wordCombo g) x⟫ = ⟪chart ho x, act ho g (chart ho x)⟫ := by
  rw [wordCombo, op_mul, op_mul, mul_apply_eq_comp, mul_apply_eq_comp, chart_symm]
  rfl

def Link (A : Family) (q : Space ho → ℝ) : Prop :=
  RealSymmetric A ∧ ∃ L, Represents A L ∧ ∀ x, ⟪x, op ho L x⟫ = q x

def symmetricDet (g : List DetLetter) : Family := fun p =>
  (1 / 2 : ℝ) • (localDet g p + localDet (detPathAdj g) p)

theorem localDet_transpose {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) (g : List DetLetter) :
    (localDet g p)ᵀ = localDet (detPathAdj g) p := by
  rw [localDet, localDet, localRestrict, localRestrict, transpose_mul, transpose_mul,
    transpose_transpose, evalDet_transpose (card_zmod_mod_four _ hp), Matrix.mul_assoc]

theorem symmetricDet_link (g : List DetLetter) :
    Link ho (symmetricDet g) (fun x => ⟪chart ho x, act ho g (chart ho x)⟫) := by
  refine ⟨?_,_,rep_scale (1/2) (rep_add (localDet_rep g) (localDet_rep (detPathAdj g))),?_⟩
  · intro p _ hp
    rw [symmetricDet, ← localDet_transpose hp, isHermitian_iff_isSymm, IsSymm,
      transpose_smul, transpose_add, transpose_transpose, add_comm]
  · intro x
    rw [op_scale, op_append, _root_.smul_apply, _root_.add_apply, real_inner_smul_right,
      inner_add_right, word_form, word_form, ← act_adjoint,
      real_inner_comm (chart ho x) (act ho g _)]
    ring

variable {ho} {q r : Space ho → ℝ}

theorem Link.add (ha : Link ho A q) (hc : Link ho C r) :
    Link ho (fun p => A p + C p) (fun x => q x + r x) := by
  obtain ⟨hs,_,ha,he⟩ := ha
  obtain ⟨ht,_,hc,hf⟩ := hc
  refine ⟨fun p _ h => (hs p h).add (ht p h),_,rep_add ha hc,?_⟩
  intro x
  rw [op_append, _root_.add_apply, inner_add_right, he, hf]

theorem Link.scale (ha : Link ho A q) (s : ℝ) :
    Link ho (fun p => s • A p) (fun x => s * q x) := by
  obtain ⟨hs,_,ha,he⟩ := ha
  refine ⟨fun p _ h => isHermitian_iff_isSymm.mpr
    ((isHermitian_iff_isSymm.mp (hs p h)).smul s),_,rep_scale s ha,?_⟩
  intro x
  rw [op_scale, _root_.smul_apply, real_inner_smul_right, he]

theorem Link.zero : Link ho (fun _ => 0) (fun _ => 0) := by
  simpa only [zero_smul, zero_mul] using (symmetricDet_link ho []).scale 0

theorem Link.sum {ι : Type} (s : Finset ι) {B : ι → Family} {f : ι → Space ho → ℝ}
    (h : ∀ i, Link ho (B i) (f i)) :
    Link ho (fun p => ∑ i ∈ s, B i p) (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Link.zero
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

end

end Paley.Higher.SignedLines
