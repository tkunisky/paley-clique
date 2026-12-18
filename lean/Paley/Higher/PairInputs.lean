/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.PairConditionalVertex

import Mathlib.Tactic

/-!
A common comparison for the three initial columns.

The first coordinate is the unweighted clique indicator. The other two are
obtained by a centered vertex weight and by a conference step.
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

open Row5SineSpaceModel AmalgamatedCentering Row5PunctureAndRuleCombinatorics
open Rows7To12FromOpenWordCascadePush Rows9And11And12OutlierSectorBridge
open Rows7To12ModelComparisonsPush
open scoped RealInnerProductSpace

inductive PairInput
  | unit
  | weight
  | step

namespace PairInput

def mat (K : Type) [Field K] [Fintype K] [DecidableEq K] (c : ℝ) : PairInput → ChartMat K
  | .unit => 1
  | .weight => centerV K c
  | .step => localX K

def fam (c : ℝ) (a : PairInput) : Family := fun l => a.mat (ZMod l) c

def words (c : ℝ) : PairInput → OpenCombo
  | .unit => dPlusCombo
  | .weight => centerCombo c
  | .step => localXCombo

theorem represented (c : ℝ) (a : PairInput) : Represents (a.fam c) (a.words c) := by
  cases a
  · exact rep_id
  · exact rep_center c
  · exact rep_x

include hq in
theorem equivariant (c : ℝ) (a : PairInput) : Equivariant K (a.mat K c) := by
  cases a
  · exact equivariant_one K
  · exact equivariant_center hq c
  · exact equivariant_x hq

def cut (c : ℝ) (S : Finset (Option K)) (T : Option K × Option K × Option K) :
    PairInput → Option K → ℝ
  | .unit => cliqueVec (rest S T)
  | .weight => cutD c S T
  | .step => cutX S T

def full (c : ℝ) (S : Finset (Option K)) (T : Option K × Option K × Option K) :
    PairInput → Option K → ℝ
  | .unit => cliqueVec S
  | .weight => fullD c S T
  | .step => fullX S T

include hq hc in
theorem embed (hn : 4 ≤ S.card) (c : ℝ) (a : PairInput) :
    tripleEmb ht *ᵥ (a.mat K c *ᵥ cliqueChartVec S T) = a.cut c S T := by
  cases a
  · rw [mat, Matrix.one_mulVec, tripleEmb_clique hq hc ht, cut]
  · exact tripleEmb_center hq hc ht c
  · exact tripleEmb_adjacency hq hc ht hn

variable {c : ℝ} (habs : |c| ≤ 1) (hv : FaceBound S)

include hq hc ht habs hv in
theorem cut_bound (hn : 4 ≤ S.card) (a : PairInput) :
    a.cut c S T ⬝ᵥ a.cut c S T ≤ 9 := by
  cases a
  · rw [cut, dotProduct_cliqueVec_self (rest_nonempty ht hn)]
    norm_num
  · exact cutD_bound ht habs hv hn
  · exact (cutX_bound hq hc ht hn).trans (by norm_num)

include hq hc habs hv in
theorem full_bound (hs : S.Nonempty) (ha : T ∈ S ×ˢ S ×ˢ S) (a : PairInput) :
    a.full c S T ⬝ᵥ a.full c S T ≤ 9 := by
  cases a
  · rw [full, dotProduct_cliqueVec_self hs]
    norm_num
  · exact fullD_bound habs hv hs T
  · exact (fullX_bound hq hc hs ha).trans (by norm_num)

include hq hc ht habs hv in
theorem gap (hn : 4 ≤ S.card) (a : PairInput) :
    let d := a.full c S T - a.cut c S T
    d ⬝ᵥ d ≤ 9 * deleteSize S.card := by
  have hp : 0 ≤ deleteSize S.card := by unfold deleteSize; positivity
  cases a
  · exact (clique_gap ht hn).trans (by linarith)
  · exact cutD_gap ht habs hv hn
  · exact (cutX_gap hq hc ht hn).trans (by linarith)

def test (c : ℝ) (p : PairExpr) (a : PairInput) : Family :=
  p.mixed (a.fam c) (unit.fam c)

def exactMean (c : ℝ) (S : Finset (Option K)) (p : PairExpr) (a : PairInput) :=
  𝔼 t ∈ orderedTriples S, a.cut c S t ⬝ᵥ (p.proj t.1 t.2.1 *ᵥ cliqueVec (rest S t))

def restoredMean (c : ℝ) (S : Finset (Option K)) (p : PairExpr) (a : PairInput) :=
  𝔼 t ∈ S ×ˢ S ×ˢ S, a.full c S t ⬝ᵥ pairImage S t.1 t.2.1 p

theorem test_link (ho : Rows6To23.OpenWordCancellationStmt) (c : ℝ)
    (p : PairExpr) (a : PairInput) :
    Link ho (a.test c p) (fun x =>
      (∑ b, ⟪chart ho (op ho (a.words c) x),p.lineOp ho b (chart ho x)⟫) / 6) := by
  have h := p.mixed_link ho (a.represented c) (unit.represented c)
  have he : op ho (unit.words c) = chart ho := rfl
  simp_rw [he, (chart_projection ho).idem] at h
  exact h

theorem test_state {l : ℕ} [Fact l.Prime] (hp : l % 4 = 1)
    {A : Finset (Option (ZMod l))} (hA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → projConfR (ZMod l) x y = 1)
    (hn : 4 ≤ A.card) (c : ℝ) (p : PairExpr) (a : PairInput) :
    state A (a.test c p l) = a.exactMean c A p := by
  have hq := card_zmod_mod_four l hp
  rw [test, mixed_state p hp A (a.equivariant hq c) (unit.equivariant hq c), exactMean]
  refine expect_congr rfl fun t ht => ?_
  rw [tripleEmb_dot hq hA ht]
  exact congrArg₂ (· ⬝ᵥ ·) (a.embed hq hA ht hn c)
    (congrArg (p.proj t.1 t.2.1 *ᵥ ·) (unit.embed hq hA ht hn c))

theorem sqrt_nine {r : ℝ} (h : r ≤ 9) : Real.sqrt r ≤ 3 :=
  Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩

include hq hc ht habs hv in
theorem gap_dot (hn : 4 ≤ S.card) (p : PairExpr) (a : PairInput) :
    |a.full c S T ⬝ᵥ pairImage S T.1 T.2.1 p -
      a.cut c S T ⬝ᵥ (p.proj T.1 T.2.1 *ᵥ cliqueVec (rest S T))| ≤
      p.bound * Real.sqrt (9 * deleteSize S.card) +
        p.bound * 3 * Real.sqrt (deleteSize S.card) := by
  have hs : S.Nonempty := card_pos.mp (by omega)
  let u := a.full c S T
  let v := a.cut c S T
  let P := p.proj T.1 T.2.1
  let b := cliqueVec S
  let d := cliqueVec (rest S T)
  have hp : matOpNormLe P p.bound := p.norm_proj hq hc ht
  have hg : (u - v) ⬝ᵥ (u - v) ≤ 9 * deleteSize S.card := a.gap hq hc ht habs hv hn
  have ha : |(u - v) ⬝ᵥ P *ᵥ b| ≤ p.bound * Real.sqrt (9 * deleteSize S.card) := by
    refine (hp.abs_dotProduct_mulVec_le _ _).trans ?_
    rw [show b ⬝ᵥ b = 1 from dotProduct_cliqueVec_self hs, Real.sqrt_one, mul_one]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg) hp.1
  have hb : |v ⬝ᵥ P *ᵥ (b - d)| ≤ p.bound * 3 * Real.sqrt (deleteSize S.card) := by
    refine (hp.abs_dotProduct_mulVec_le _ _).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_nine (a.cut_bound hq hc ht habs hv hn)) hp.1)
      (Real.sqrt_le_sqrt (clique_gap ht hn)) (Real.sqrt_nonneg _) (by have := hp.1; positivity)
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add ha hb))
  rw [sub_dotProduct, mulVec_sub, dotProduct_sub]
  change |u ⬝ᵥ P *ᵥ b - v ⬝ᵥ P *ᵥ d| = _
  congr 1
  ring

def sampleCost (p : PairExpr) (n : ℝ) :=
  3 / n * (3 * p.bound + 3 * p.bound) +
    (p.bound * Real.sqrt (9 * deleteSize n) + p.bound * 3 * Real.sqrt (deleteSize n))

theorem sampleCost_limit (p : PairExpr) : Tendsto (sampleCost p) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℝ => 3 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  unfold sampleCost
  simpa using (hn.mul_const (3 * p.bound + 3 * p.bound)).add
    ((((deleteSize_limit.const_mul 9).sqrt).const_mul p.bound).add
      (deleteSize_limit.sqrt.const_mul (p.bound * 3)))

include hq hc habs hv in
theorem sample_bound (hn : 4 ≤ S.card) (p : PairExpr) (a : PairInput) :
    |a.restoredMean c S p - a.exactMean c S p| ≤ sampleCost p S.card := by
  have hs : S.Nonempty := card_pos.mp (by omega)
  have hn' : 3 ≤ S.card := by omega
  have hp := p.bound_nonneg
  let f := fun t : Option K × Option K × Option K =>
    a.full c S t ⬝ᵥ pairImage S t.1 t.2.1 p
  have hf : ∀ t ∈ S ×ˢ S ×ˢ S, |f t| ≤ 3 * p.bound := by
    intro t ht
    obtain ⟨hi,hj,_⟩ : t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S := by
      simpa only [mem_product] using ht
    exact (abs_dotProduct_le_sqrt _ _).trans
      (mul_le_mul (sqrt_nine (a.full_bound hq hc habs hv hs ht))
        (pairImage_bound hq hc hi hj hn' p) (Real.sqrt_nonneg _) (by norm_num))
  have h := repeat_cost hn' f (by positivity) hf
  rw [restoredMean, exactMean, sampleCost, ← sub_add_sub_cancel _
    (𝔼 t ∈ orderedTriples S, f t)]
  refine (abs_add_le _ _).trans (add_le_add h ?_)
  rw [← expect_sub_distrib]
  exact abs_expect_le (fun _ ht => a.gap_dot hq hc ht habs hv hn p) (by positivity)

end PairInput

end

end Paley.Higher.SignedLines
