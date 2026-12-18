/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ProductTreeBranches

import Mathlib.Tactic

/-!
Transport of separator costs and cancellation of the line history.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ProductTree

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
open SignedLines (colors flip01 flip_fix squareList line_entry)

noncomputable section

variable {ho : Rate}

open Finset

def blockWords (k : ℕ) : ℕ → Walk := if k = 2 then axisWord else cell k

def blockRow (k : ℕ) (i : Color) := i.val - (4 - k)

theorem block_order {k : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 4)
    (i : Color) (hi : 4 - k ≤ i.val) (j : Fin 184) :
    let r := start (blockRow k i) j
    coord r = coord j ∧ blockWords k (r / 4) =
      i :: (coreWord (j / 4)).map (Equiv.swap 0 i) := by
  have h : ∀ n : Fin 5, 2 ≤ n.val → ∀ a : Color, 4 - n.val ≤ a.val → ∀ b : Fin 184,
      let r := start (blockRow n a) b
      coord r = coord b ∧ blockWords n (r / 4) =
        a :: (coreWord (b / 4)).map (Equiv.swap 0 a) := by
    decide +kernel
  exact h ⟨k, by omega⟩ hk i hi j

theorem keep_order (j : Fin 184) :
    let r := slot keepNodes j
    coord r = coord j ∧ cell 3 (r / 4) = coreWord (j / 4) := by
  revert j
  decide +kernel

theorem cell_order (j : Fin 184) :
    let r := slot nextNodes j
    coord (prevIndex j) = coord r ∧
      axisWord (prevIndex j / 4) = 1 :: (axisWord (r / 4)).map flip01 := by
  revert j
  decide +kernel

theorem block_read (x : FourVec ho) (z : Sample ho) {k : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 4)
    (i : Color) (hi : 4 - k ≤ i.val) (j : Fin 184) :
    readPacket (blockWords k) x z (start (blockRow k i) j) =
      readPacket coreWord x (child z i) j := by
  obtain ⟨he, hw⟩ := block_order hk hk' i hi j
  rw [readPacket, he, hw, reading, List.map_cons, travel_cons, mul_apply_eq_comp, List.map_map]
  rfl

theorem block_form {n k : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 4)
    (i : Color) (hi : 4 - k ≤ i.val) (hn : 4 + 184 * blockRow k i + 184 ≤ n)
    (x : FourVec ho) (z : Sample ho) :
    qform n (sep (blockRow k i)) (readPacket (blockWords k) x z) =
      separator x (child z i) := by
  rw [qform_sep hn, separator]
  apply qform_congr
  intro a b
  rw [block_read x z hk hk' i hi a, block_read x z hk hk' i hi b]

theorem keep_form (x : FourVec ho) (z : Sample ho) :
    qform 556 (embed 184 (slot keepInv) sepNum) (readBranch x z) = separator x z := by
  rw [qform_embed selects_keep, separator]
  have e (i : Fin 184) : readBranch x z (slot keepNodes i) = readPacket coreWord x z i := by
    obtain ⟨he, hw⟩ := keep_order i
    rw [readBranch, readPacket, he, hw]
    rfl
  apply qform_congr
  intro i j
  rw [e, e]

theorem marked_step (x : Space ho) (σ : Label) (w : Walk) :
    marked ho 2 σ x (1 :: w.map flip01) =
      step ho (σ 1) (marked ho 2 (σ * flip01) x w) := by
  have ha : Along (axis σ) (σ 1) := (axis_along σ 1).mpr (.inr rfl)
  have hq (τ : Label) : proj ho (site 2 τ) = axisQ ho (axis τ) := proj_axis ho _
  rw [marked, hq, List.map_cons, travel_cons, mul_apply_eq_comp, ← mul_apply_eq_comp,
    (axisQ_commutes ho ha).eq, marked, hq, flip_fix, List.map_map]
  rfl

theorem history_read (x : FourVec ho) (σ : Label) (i : Fin 184) :
    atLine ho σ x (prevIndex i) =
      step ho (σ 1) (atLine ho (σ * flip01) x (slot nextNodes i)) := by
  obtain ⟨he, hw⟩ := cell_order i
  rw [atLine, packet, he, hw, marked_step]
  rfl

theorem history_eq (x : FourVec ho) (σ : Label) :
    qform 556 (embed 184 pastIndex stateNum) (atLine ho σ x) =
      qform 556 (embed 184 (slot nextInv) stateNum) (atLine ho (σ * flip01) x) := by
  rw [qform_embed selects_past, qform_embed selects_next]
  apply qform_congr
  intro i j
  rw [history_read, history_read, step_inner]

theorem history_cancel (x : FourVec ho) :
    (∑ σ, qform 556 (embed 184 pastIndex stateNum) (atLine ho σ x)) =
      ∑ σ, qform 556 (embed 184 (slot nextInv) stateNum) (atLine ho σ x) := by
  simp_rw [history_eq]
  exact label_sum flip01 (fun σ => qform 556 (embed 184 (slot nextInv) stateNum) (atLine ho σ x))

def offspring (k : ℕ) (x : FourVec ho) (z : Sample ho) :=
  mass (visible k) (fun i => separator x (child z i))

def rootPrice (x : FourVec ho) (σ : Label) :=
  qform 20 rootR (fun i => atNodes ho 4 σ x (rootIndex i))

theorem branch_eq (x : FourVec ho) (z : Sample ho) :
    qform 556 branchInt (readBranch x z) =
      branchDistance x z + offspring 3 x z - separator x z := by
  have h (i : Color) (hi : 1 ≤ i.val) :
      qform 556 (sep (blockRow 3 i)) (readBranch x z) = separator x (child z i) :=
    block_form (k := 3) (by decide) (by decide) i hi (by unfold blockRow; omega) x z
  rw [branchInt, qform_sub, qform_add, qform_add, qform_add, keep_form,
    offspring, visible_three]
  simp only [mass_cons, mass_nil, ← h 1 (by decide), ← h 2 (by decide), ← h 3 (by decide)]
  change _ = qform 556 (mix (diag 3)) (readBranch x z) +
    (qform 556 (sep 0) (readBranch x z) + (qform 556 (sep 1) (readBranch x z) +
      (qform 556 (sep 2) (readBranch x z) + 0))) - separator x z
  ring

theorem root_eq (x : FourVec ho) (σ : Label) :
    qform 740 rootInt (atNodes ho 4 σ x) =
      qform 740 (mix (diag 4)) (atNodes ho 4 σ x) + offspring 4 x (projSample ho 4 σ) -
        rootPrice x σ := by
  have h (i : Color) :
      qform 740 (sep (blockRow 4 i)) (atNodes ho 4 σ x) =
        separator x (child (projSample ho 4 σ) i) :=
    block_form (k := 4) (by decide) (by decide) i (by omega)
      (by unfold blockRow; omega) x (projSample ho 4 σ)
  rw [rootInt, qform_sub, qform_add, qform_add, qform_add, qform_add,
    qform_embed selects_root, offspring, visible_four, rootPrice]
  simp only [mass_cons, mass_nil, ← h 0, ← h 1, ← h 2, ← h 3, add_zero, add_assoc]
  rfl

theorem line_eq (x : FourVec ho) (σ : Label) :
    qform 556 axisInt (atLine ho σ x) =
      qform 556 (mix axisCode) (atLine ho σ x) + offspring 2 x (projSample ho 2 σ) +
        qform 556 (embed 184 pastIndex stateNum) (atLine ho σ x) -
        qform 556 (embed 184 (slot nextInv) stateNum) (atLine ho σ x) := by
  have h (i : Color) (hi : 2 ≤ i.val) :
      qform 556 (sep (blockRow 2 i)) (atLine ho σ x) =
        separator x (child (projSample ho 2 σ) i) :=
    block_form (k := 2) (by decide) (by decide) i hi
      (by unfold blockRow; omega) x (projSample ho 2 σ)
  rw [axisInt, qform_sub, qform_add, qform_add, qform_add, offspring, visible_two]
  simp only [mass_cons, mass_nil, ← h 2 (by decide), ← h 3 (by decide), add_zero, add_assoc]
  rfl

end

end Paley.Higher.ProductTree
