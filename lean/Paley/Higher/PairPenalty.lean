/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.PairLinearResponse

import Mathlib.Tactic

/-!
Finite pair inequality with an explicit vanishing error.

The two residual vectors pay for the mixed terms. Their orthogonality
removes the off-diagonal term of the penalty matrix.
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

open PairInput

structure PairTest where
  m : PairMetric
  f : PairExpr
  g : PairExpr

namespace PairTest

def matrix (c : ℝ) (w : PairTest) : Family := fun l =>
  unit.test c (w.m.cost w.f w.g) l + (2 : ℝ) • weight.test c w.f l +
    (2 : ℝ) • w.g.response c l

def error (c n r : ℝ) (w : PairTest) :=
  sampleCost (w.m.cost w.f w.g) n + 2 * sampleCost w.f n + 2 * w.g.responseError c n r

theorem error_limit {ι : Type*} {l : Filter ι} {n r : ι → ℝ} {c : ℝ}
    (hn : Tendsto n l atTop) (hr : Tendsto r l (𝓝 c)) (w : PairTest) :
    Tendsto (fun i => w.error c (n i) (r i)) l (𝓝 0) := by
  have hs := (sampleCost_limit (w.m.cost w.f w.g)).comp hn
  have ht := (sampleCost_limit w.f).comp hn
  have h := (hs.add (ht.const_mul 2)).add ((w.g.responseError_limit hn hr).const_mul 2)
  simpa [Function.comp_def, error] using h

def firstCol (S : Finset (Option K)) (i j : Option K) (w : PairTest) :=
  pairImage S i j (w.m.first w.f w.g)

def secondCol (S : Finset (Option K)) (i j : Option K) (w : PairTest) :=
  pairImage S i j (w.m.second w.f w.g)

theorem solve (S : Finset (Option K)) (i j : Option K) {w : PairTest} (hm : w.m.Positive) :
    w.m.a • w.firstCol S i j + w.m.b • w.secondCol S i j = pairImage S i j w.f ∧
    w.m.b • w.firstCol S i j + w.m.d • w.secondCol S i j = pairImage S i j w.g := by
  simp only [firstCol, secondCol, pairImage, PairExpr.proj, PairMetric.first, PairMetric.second,
    PairExpr.eval, Matrix.add_mulVec, Matrix.smul_mulVec]
  exact PairMetric.solve hm _ _

include hq in
theorem cost_eq (S : Finset (Option K)) (i j : Option K) (w : PairTest) :
    cliqueVec S ⬝ᵥ pairImage S i j (w.m.cost w.f w.g) =
      pairImage S i j w.f ⬝ᵥ w.firstCol S i j + pairImage S i j w.g ⬝ᵥ w.secondCol S i j := by
  change cliqueVec S ⬝ᵥ (((w.f.cross (w.m.first w.f w.g)).proj i j +
    (w.g.cross (w.m.second w.f w.g)).proj i j) *ᵥ cliqueVec S) = _
  rw [Matrix.add_mulVec, dotProduct_add, PairExpr.cross_dot hq, PairExpr.cross_dot hq]
  rfl

include hq hc in
theorem per_pair (c : ℝ) {i : Option K} (hi : i ∈ S) (j : Option K) {w : PairTest}
    (hm : w.m.Positive) :
    0 ≤ cliqueVec S ⬝ᵥ pairImage S i j (w.m.cost w.f w.g) +
      2 * (conditionalD c S i j ⬝ᵥ pairImage S i j w.f) +
      2 * (pairImage S i j w.g ⬝ᵥ pairResid S i j) +
      w.m.a * (conditionalD c S i j ⬝ᵥ conditionalD c S i j) +
      w.m.d * fourthBias S := by
  obtain ⟨h₁,h₂⟩ := solve S i j hm
  rw [cost_eq hq]
  exact (PairMetric.complete hm _ _ _ _ _ _ h₁ h₂ (conditionalD_orthogonal hq hc c i j)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (pairResid_bound hq hc hi j) hm.last.le))

include hq hc in
theorem restored (c : ℝ) (hn : 4 ≤ S.card) {w : PairTest} (hm : w.m.Positive) :
    0 ≤ unit.restoredMean c S (w.m.cost w.f w.g) + 2 * weight.restoredMean c S w.f +
      2 * w.g.responseMean S + w.m.a * pairJ c S + w.m.d * fourthBias S := by
  have hs : S.Nonempty := card_pos.mp (by omega)
  have hp := expect_nonneg (s := S) fun i hi =>
    expect_nonneg (s := S) fun j _ => per_pair hq hc c hi j hm
  simp only [expect_add_distrib, ← mul_expect, expect_const hs] at hp
  rw [unit_restored hs, weight_restored, PairExpr.responseMean]
  exact hp.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (conditionalD_bound c hn) hm.1.le)) le_rfl)

theorem finite {l : ℕ} [Fact l.Prime] (hp : l % 4 = 1)
    {A : Finset (Option (ZMod l))} (ha : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → projConfR (ZMod l) x y = 1)
    (hn : 4 ≤ A.card) {c : ℝ} (habs : |c| ≤ 1) {w : PairTest} (hm : w.m.Positive) :
    0 ≤ state A (w.matrix c l) + w.m.a * pairJ c A + w.m.d * fourthBias A +
      w.error c A.card (cliqueCp A) := by
  have hq := card_zmod_mod_four l hp
  have hv : FaceBound A := fun _ h => rest_hasse hp h
  have h := restored hq ha c hn hm
  have h₁ := (abs_le.mp (unit.sample_bound hq ha habs hv hn (w.m.cost w.f w.g))).2
  have h₂ := (abs_le.mp (weight.sample_bound hq ha habs hv hn w.f)).2
  have h₃ := (abs_le.mp (w.g.response_bound hp ha hn habs)).1
  rw [matrix, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    test_state hp ha hn, test_state hp ha hn, error]
  linarith only [h,h₁,h₂,h₃]

end PairTest

end

end Paley.Higher.SignedLines
