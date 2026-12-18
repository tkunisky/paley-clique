/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row13SeparatorBlocks

import Mathlib.Tactic

/-!
# A deterministic operator comparison for Row 13

The tree certificate controls arbitrary pairs of vectors in the full
tracial representation. The root subtraction and all six line subtractions
are simultaneous. The argument needs neither a symmetry of the separator
nor a limit of inverses on truncated trees.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.SignedLines

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree
open scoped RealInnerProductSpace

noncomputable section

variable {ho : Rows6To23.OpenWordCancellationStmt}

open Cholesky Row13Tree Finset

theorem root_positive (x : Inputs ho) :
    (∑ σ, rootPrice x σ) ≤
      (∑ σ, qform 226 (mix (diag 4)) (atNodes ho 4 σ x)) +
        average (children 4 (initial ho 4)) (separator x) := by
  have ht (σ : Label) := qform_pos (n := 226) (A := row13RootInt)
    row13_root_posDef (atNodes ho 4 σ x)
  simp_rw [root_eq] at ht
  rw [average_children, average_initial, show copies 4 = 1 from rfl, one_mul, ← sum_add_distrib]
  exact sum_le_sum fun σ _ => sub_nonneg.mp (ht σ)

theorem line_positive (x : Inputs ho) :
    0 ≤ 6 * (∑ σ, qform 170 (mix axisCode) (atLine ho σ x)) +
        average (children 2 (initial ho 2)) (separator x) := by
  have ht := sum_nonneg (s := univ) fun σ _ => qform_pos (n := 170) (A := row13AxisInt)
    row13_axis_posDef (atLine ho σ x)
  simp only [line_eq, sum_add_distrib, sum_sub_distrib, history_cancel, add_sub_cancel_right] at ht
  rw [average_children, average_initial, show copies 2 = 6 from rfl, ← mul_add]
  exact mul_nonneg (by norm_num) ht

theorem branch_positive (x : Inputs ho) {l : Samples ho} (hl : Covers 3 l) :
    average l (separator x) ≤
      4 * (∑ σ, qform 170 (mix (diag 3)) (atNodes ho 3 σ x)) +
        average (children 3 l) (separator x) := by
  have ht := average_nonneg l (f := fun z => qform 170 row13BranchInt (readBranch x z))
    fun z => qform_pos (n := 170) (A := row13BranchInt) row13_branch_posDef (readBranch x z)
  simp_rw [branch_eq] at ht
  rw [average_sub, average_add, distance_unchanged x hl] at ht
  rw [average_children]
  exact sub_nonneg.mp ht

theorem transfer (x : Inputs ho) (l : Samples ho) (hl : Covers 3 l) :
    average l (separator x) + ((∑ σ, rootPrice x σ) + 6 * ∑ σ, axisForm ho x σ -
      24 * fullForm ho x) ≤ average (propagate l) (separator x) := by
  rw [propagate, average_append, average_append]
  linarith only [distance_balance ho x, root_positive x, line_positive x, branch_positive x hl]

/-- The root and axis costs are paid at the same time.
The factor 24 sums over all color permutations. -/
theorem deterministic_comparison (x : Inputs ho) :
    (∑ σ, rootPrice x σ) + 6 * ∑ σ, axisForm ho x σ ≤ 24 * fullForm ho x :=
  sub_nonpos.mp (no_growth x _ (transfer x))

end

end Paley.Higher.SignedLines
