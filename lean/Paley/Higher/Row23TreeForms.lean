/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row23TreeGeometry
public import Paley.Higher.Row17TreeForms
public import Paley.Higher.FourAxisHistory
public import Paley.Higher.Row13LineCharges

import Mathlib.Tactic

/-!
Reuse the degree-six tree and its quadratic forms with the new separator and state.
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
open SignedLines (Selects colors flip01 flip_fix squareList line_entry)

noncomputable section

export ExchangeTree (qform qform_eq qform_pos qform_congr qform_add qform_sub qform_embed
  prevIndex selects_root selects_past selects_sep paired_sum qform_pair)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem selects_keep : Selects 184 556 (slot keepNodes) (slot keepInv) := by decide +kernel
theorem selects_next : Selects 184 556 (slot nextNodes) (slot nextInv) := by decide +kernel

theorem qform_sep {n k : ℕ} (h : 4 + 184 * k + 184 ≤ n) (x : ℕ → H) :
    qform n (sep k) x = qform 184 sepNum (fun i => x (start k i)) :=
  qform_embed (selects_sep h) _ _

end

end Paley.Higher.RadialTree
