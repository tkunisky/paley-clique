/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row23TreeBlocks
public import Paley.Higher.Row23TreeCert
public import Paley.Higher.Row23TreeCompression

import Mathlib.Tactic

/-!
Combine the three tree inequalities.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.RadialTree

open Paley.FreeProb Paley.Tree Paley.Tree.Cholesky
open scoped RealInnerProductSpace
open SignedLines (Color Axis Marks maskLetters rot frame edge edges edge_nf edges_nf frame_gap
  frames_separate frame_cover pull Along axis_stabilizer edge_stabilizer frame_mask Tracks Position
  Outward first second pairAxis along_iff along_pair first_ne axis_ext Label relabel relabel_along
  relabel_pair relabel_mul onLines axis axis_along axis_mul axis_surjective labels_card
  label_sum scalar_sum sum_branch sum_axis site sum_positions)
open SignedLines (mass mass_nil mass_cons mass_append mass_map mass_flat mass_filter mass_congr
  mass_perm mass_fin mass_range mass_add mass_scale mass_sum mass_comm Walk Cut cuts forward
  incoming keep Item Entry shade paint IdentityUnderLabels localList local_permute zig zig_map
  fromPair sum_triple)
open SignedLines (alternate_fix zig_on_line zig_back)
open ResidualTree (moves moves_invariant moves_reduced cell axisWord axisCut diagList axisList
  distanceCode lineCharges root_paths branch_paths axis_paths charge_paths charge)
open SignedLines (copies visible visible_two visible_three visible_four)
open FourAxis Finset
open Row13Tree (embed)
open SignedLines (colors flip01 flip_fix squareList)

noncomputable section

variable {ho : Rate}

open Finset

theorem root_bound (x : FourVec ho) :
    (∑ σ, rootPrice x σ) ≤
      (∑ σ, qform 740 (mix (diag 4)) (atNodes ho 4 σ x)) +
        average (children 4 (initial ho 4)) (separator x) := by
  have ht (σ : Label) := qform_pos (n := 740) (A := rootInt)
    (pullback_pos root_pullback root_positive) (atNodes ho 4 σ x)
  simp_rw [root_eq] at ht
  rw [average_children, average_initial, show copies 4 = 1 from rfl, one_mul, ← sum_add_distrib]
  exact sum_le_sum fun σ _ => sub_nonneg.mp (ht σ)

theorem line_bound (x : FourVec ho) :
    0 ≤ 6 * (∑ σ, qform 556 (mix axisCode) (atLine ho σ x)) +
        average (children 2 (initial ho 2)) (separator x) := by
  have ht := sum_nonneg (s := univ) fun σ _ => qform_pos (n := 556) (A := axisInt)
    (pullback_pos axis_pullback axis_positive) (atLine ho σ x)
  simp only [line_eq, sum_add_distrib, sum_sub_distrib, history_cancel, add_sub_cancel_right] at ht
  rw [average_children, average_initial, show copies 2 = 6 from rfl, ← mul_add]
  exact mul_nonneg (by norm_num) ht

theorem branch_bound (x : FourVec ho) {l : Samples ho} (hl : Covers 3 l) :
    average l (separator x) ≤
      4 * (∑ σ, qform 556 (mix (diag 3)) (atNodes ho 3 σ x)) +
        average (children 3 l) (separator x) := by
  have ht := average_nonneg l (f := fun z => qform 556 branchInt (readBranch x z))
    fun z => qform_pos (n := 556) (A := branchInt)
      (pullback_pos branch_pullback branch_positive) (readBranch x z)
  simp_rw [branch_eq] at ht
  rw [average_sub, average_add, distance_unchanged x hl] at ht
  rw [average_children]
  exact sub_nonneg.mp ht

theorem transfer (x : FourVec ho) (l : Samples ho) (hl : Covers 3 l) :
    average l (separator x) + ((∑ σ, rootPrice x σ) + 6 * ∑ σ, axisForm ho x σ -
      24 * fullForm ho x) ≤ average (propagate l) (separator x) := by
  rw [propagate, average_append, average_append]
  linarith only [distance_balance ho x, root_bound x, line_bound x, branch_bound x hl]

/-- The root and axis costs are paid at the same time.
The factor 24 sums over all color permutations. -/
theorem deterministic_comparison (x : FourVec ho) :
    (∑ σ, rootPrice x σ) + 6 * ∑ σ, axisForm ho x σ ≤ 24 * fullForm ho x :=
  sub_nonpos.mp (no_growth x _ (transfer x))

end

end Paley.Higher.RadialTree
