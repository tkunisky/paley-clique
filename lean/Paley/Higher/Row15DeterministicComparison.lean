/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row15TreeBlocks
public import Paley.Higher.Row15TreeCert
public import Paley.Higher.Row15TreeCompression
import Mathlib.Tactic

/-!
# The tree comparison on three vectors

Add the root, line, and branch inequalities at a common generation. Strict
positive drift would violate the uniform bound on the separator.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ResidualTree

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree Paley.Tree.Cholesky SignedLines
open Row13Tree (embed)
open scoped RealInnerProductSpace

noncomputable section

variable {ho : Rows6To23.OpenWordCancellationStmt}

open Finset

theorem root_bound (x : TripleVec ho) :
    (∑ σ, rootPrice x σ) ≤
      (∑ σ, qform 555 (mix (diag 4)) (atNodes ho 4 σ x)) +
        average (children 4 (initial ho 4)) (separator x) := by
  have ht (σ : Label) := qform_pos (n := 555) (A := rootInt)
    (pullback_pos root_pullback root_positive) (atNodes ho 4 σ x)
  simp_rw [root_eq] at ht
  rw [average_children, average_initial, show copies 4 = 1 from rfl, one_mul, ← sum_add_distrib]
  exact sum_le_sum fun σ _ => sub_nonneg.mp (ht σ)

theorem line_bound (x : TripleVec ho) :
    0 ≤ 6 * (∑ σ, qform 417 (mix axisCode) (atLine ho σ x)) +
        average (children 2 (initial ho 2)) (separator x) := by
  have ht := sum_nonneg (s := univ) fun σ _ => qform_pos (n := 417) (A := axisInt)
    (pullback_pos axis_pullback axis_positive) (atLine ho σ x)
  simp only [line_eq, sum_add_distrib, sum_sub_distrib, history_cancel, add_sub_cancel_right] at ht
  rw [average_children, average_initial, show copies 2 = 6 from rfl, ← mul_add]
  exact mul_nonneg (by norm_num) ht

theorem branch_bound (x : TripleVec ho) {l : Samples ho} (hl : Covers 3 l) :
    average l (separator x) ≤
      4 * (∑ σ, qform 417 (mix (diag 3)) (atNodes ho 3 σ x)) +
        average (children 3 l) (separator x) := by
  have ht := average_nonneg l (f := fun z => qform 417 branchInt (readBranch x z))
    fun z => qform_pos (n := 417) (A := branchInt)
      (pullback_pos branch_pullback branch_positive) (readBranch x z)
  simp_rw [branch_eq] at ht
  rw [average_sub, average_add, distance_unchanged x hl] at ht
  rw [average_children]
  exact sub_nonneg.mp ht

theorem transfer (x : TripleVec ho) (l : Samples ho) (hl : Covers 3 l) :
    average l (separator x) + ((∑ σ, rootPrice x σ) + 6 * ∑ σ, axisForm ho x σ -
      24 * fullForm ho x) ≤ average (propagate l) (separator x) := by
  rw [propagate, average_append, average_append]
  linarith only [distance_balance ho x, root_bound x, line_bound x, branch_bound x hl]

/-- The root and axis costs are paid at the same time.
The factor 24 sums over all color permutations. -/
theorem deterministic_comparison (x : TripleVec ho) :
    (∑ σ, rootPrice x σ) + 6 * ∑ σ, axisForm ho x σ ≤ 24 * fullForm ho x :=
  sub_nonpos.mp (no_growth x _ (transfer x))

end

end Paley.Higher.ResidualTree
