/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.PairEmbeddedTriple

import Mathlib.Tactic

/-!
Recover the triple adjacency from two signed columns.

The two masks vanish on the anchors. On every remaining row of the pair
projection their mean selects exactly the triple chart.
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

def pairHalf (i j : Option K) (f g : Option K → ℝ) :=
  (1/2 : ℝ) • (pairProj i j *ᵥ (f + g))

def cutX (S : Finset (Option K)) (T : Option K × Option K × Option K) :=
  selectTriple T (U *ᵥ cliqueVec (rest S T))

def fullX (S : Finset (Option K)) (T : Option K × Option K × Option K) :=
  pairHalf T.1 T.2.1 (fullColumn S T 2) (fullColumn S T 1)

theorem pairHalf_bound {r : ℝ} (i j : Option K) {f g : Option K → ℝ}
    (hf : f ⬝ᵥ f ≤ r) (hg : g ⬝ᵥ g ≤ r) :
    pairHalf i j f g ⬝ᵥ pairHalf i j f g ≤ r := by
  have h : (f ⬝ᵥ f + g ⬝ᵥ g) / 2 ≤ r := by linarith
  refine le_trans ?_ h
  unfold dotProduct
  rw [← sum_add_distrib, Finset.sum_div]
  refine sum_le_sum fun z _ => ?_
  simp only [pairHalf, pairProj, Pi.smul_apply, smul_eq_mul, mulVec_diagonal, Pi.add_apply,
    qPair]
  split <;> nlinarith [sq_nonneg (f z - g z), sq_nonneg (f z), sq_nonneg (g z)]

theorem pairProj_contracts (i j : Option K) : matOpNormLe (pairProj i j) 1 := by
  refine ⟨zero_le_one,fun v => ?_⟩
  rw [one_pow, one_mul]
  refine sum_le_sum fun z _ => ?_
  simp only [pairProj, mulVec_diagonal, qPair]
  split <;> simp [mul_self_nonneg]

include hq hc ht in
theorem triple_mask (z : Option K) :
    qPair T.1 T.2.1 z * (anchorMask T 2 z + anchorMask T 1 z) =
      if inTriple T z then 2 else 0 := by
  by_cases ha : z ≠ T.1 ∧ z ≠ T.2.1 ∧ z ≠ T.2.2
  · have e0 := projConfR_sq_of_ne hq (Ne.symm ha.1)
    have e2 := projConfR_sq_eq_one_of_ne hq (Ne.symm ha.2.2)
    have e : C T.1 z * C T.2.1 z = 1 ↔ C T.2.1 z = C T.1 z := by
      constructor
      · intro h
        linear_combination C T.1 z * h - C T.2.1 z * e0
      · intro h; rwa [h]
    have hd : C T.2.2 z = C T.1 z ∨ C T.2.2 z = -C T.1 z :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (e2.trans (projConfR_sq_eq_one_of_ne hq ha.1.symm).symm)
    rw [(mask_away hq ha.1 ha.2.1 ha.2.2 2).1, (mask_away hq ha.1 ha.2.1 ha.2.2 1).1]
    simp only [qPair, ne_eq, not_false_eq_true, (anchors_mem ht).2.1, true_and, e, inTriple, ha.1,
      SignsAgree, projConfR_symm hq z, pairSign, Matrix.cons_val]
    by_cases h : C T.2.1 z = C T.1 z
    · rw [ite_eq_left h, h, e0, one_mul]
      rcases hd with he|he
      · rw [he, e0, ite_eq_left ⟨rfl,rfl⟩]; norm_num
      · have hne : C T.2.2 z ≠ C T.1 z := by intro eq; rw [eq] at he; nlinarith
        rw [ite_eq_right (fun h => hne h.2), he, mul_neg, e0]; ring
    · simp [h]
  have hz : ¬inTriple T z := by
    rw [inTriple_iff hq hc ht]
    rintro ⟨x,rfl⟩
    exact ha (chartInv_ne_anchors ht x)
  rw [ite_eq_right hz]
  push Not at ha
  by_cases h : z = T.1
  · simp [h, anchorMask, projConfR_diag hq]
  by_cases g : z = T.2.1
  · simp [g, anchorMask, projConfR_diag hq]
  simp [ha h g, anchorMask, projConfR_diag hq]

include hq hc ht in
theorem cutX_pairHalf :
    cutX S T = pairHalf T.1 T.2.1 (outsideColumn S T 2) (outsideColumn S T 1) := by
  funext z
  simp only [cutX, selectTriple, pairHalf, Pi.smul_apply, smul_eq_mul, pairProj,
    mulVec_diagonal, Pi.add_apply, outsideColumn, ← add_mul, ← mul_assoc (qPair _ _ _),
    triple_mask hq hc ht]
  split <;> ring

include hq hc ht in
theorem cutX_bound (hn : 4 ≤ S.card) : cutX S T ⬝ᵥ cutX S T ≤ 1 := by
  rw [cutX_pairHalf hq hc ht]
  exact pairHalf_bound _ _ (column_small hq hn ht _) (column_small hq hn ht _)

include hq hc in
theorem fullX_bound (hs : S.Nonempty) (ha : T ∈ S ×ˢ S ×ˢ S) : fullX S T ⬝ᵥ fullX S T ≤ 1 :=
  pairHalf_bound _ _ (full_norm hq hc hs ha 2).le (full_norm hq hc hs ha 1).le

include hq hc ht in
theorem cutX_gap (hn : 4 ≤ S.card) :
    (fullX S T - cutX S T) ⬝ᵥ (fullX S T - cutX S T) ≤ 2 * deleteSize S.card := by
  have h : fullX S T - cutX S T = pairHalf T.1 T.2.1
      (fullColumn S T 2 - outsideColumn S T 2) (fullColumn S T 1 - outsideColumn S T 1) := by
    rw [fullX, cutX_pairHalf hq hc ht]
    simp only [pairHalf, Matrix.mulVec_add, Matrix.mulVec_sub]
    module
  rw [h]
  exact pairHalf_bound _ _ (column_gap hq hc ht hn 2) (column_gap hq hc ht hn 1)

end

end Paley.Higher.SignedLines
