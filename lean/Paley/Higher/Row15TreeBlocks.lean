/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row15TreeBranches

import Mathlib.Tactic

/-!
# The three block identities

Each child inherits an ordering from its parent. Read the retained coordinates
in that order, and cancel lag matrices by flipping the two colors of the line.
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

def blockWords (k : ℕ) : ℕ → Walk := if k = 2 then axisWord else cell k

def blockRow (k : ℕ) (i : Color) := i.val - (4 - k)

theorem block_order {k : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 4)
    (i : Color) (hi : 4 - k ≤ i.val) (j : Fin 138) :
    let r := start (blockRow k i) j
    coord r = coord j ∧ blockWords k (r / 3) =
      i :: (coreWord (j / 3)).map (Equiv.swap 0 i) := by
  have h : ∀ n : Fin 5, 2 ≤ n.val → ∀ a : Color, 4 - n.val ≤ a.val → ∀ b : Fin 138,
      let r := start (blockRow n a) b
      coord r = coord b ∧ blockWords n (r / 3) =
        a :: (coreWord (b / 3)).map (Equiv.swap 0 a) := by
    decide +kernel
  exact h ⟨k, by omega⟩ hk i hi j

theorem keep_order (j : Fin 138) :
    let r := slot keepNodes j
    coord r = coord j ∧ cell 3 (r / 3) = coreWord (j / 3) := by
  revert j
  decide +kernel

theorem cell_order (j : Fin 138) :
    let r := slot nextNodes j
    coord (prevIndex j) = coord r ∧
      axisWord (prevIndex j / 3) = 1 :: (axisWord (r / 3)).map flip01 := by
  revert j
  decide +kernel

theorem block_read (x : TripleVec ho) (z : Sample ho) {k : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 4)
    (i : Color) (hi : 4 - k ≤ i.val) (j : Fin 138) :
    readPacket (blockWords k) x z (start (blockRow k i) j) =
      readPacket coreWord x (child z i) j := by
  obtain ⟨he, hw⟩ := block_order hk hk' i hi j
  rw [readPacket, he, hw, reading, List.map_cons, travel_cons, mul_apply_eq_comp, List.map_map]
  rfl

theorem block_form {n k : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 4)
    (i : Color) (hi : 4 - k ≤ i.val) (hn : 3 + 138 * blockRow k i + 138 ≤ n)
    (x : TripleVec ho) (z : Sample ho) :
    qform n (sep (blockRow k i)) (readPacket (blockWords k) x z) =
      separator x (child z i) := by
  rw [qform_sep hn, separator]
  apply qform_congr
  intro a b
  rw [block_read x z hk hk' i hi a, block_read x z hk hk' i hi b]

theorem keep_form (x : TripleVec ho) (z : Sample ho) :
    qform 417 (embed 138 (slot keepInv) sepNum) (readBranch x z) = separator x z := by
  rw [qform_embed selects_keep, separator]
  have e (i : Fin 138) : readBranch x z (slot keepNodes i) = readPacket coreWord x z i := by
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

theorem history_read (x : TripleVec ho) (σ : Label) (i : Fin 138) :
    atLine ho σ x (prevIndex i) =
      step ho (σ 1) (atLine ho (σ * flip01) x (slot nextNodes i)) := by
  obtain ⟨he, hw⟩ := cell_order i
  rw [atLine, packet, he, hw, marked_step]
  rfl

theorem history_eq (x : TripleVec ho) (σ : Label) :
    qform 417 (embed 138 pastIndex stateNum) (atLine ho σ x) =
      qform 417 (embed 138 (slot nextInv) stateNum) (atLine ho (σ * flip01) x) := by
  rw [qform_embed selects_past, qform_embed selects_next]
  apply qform_congr
  intro i j
  rw [history_read, history_read, step_inner]

theorem history_cancel (x : TripleVec ho) :
    (∑ σ, qform 417 (embed 138 pastIndex stateNum) (atLine ho σ x)) =
      ∑ σ, qform 417 (embed 138 (slot nextInv) stateNum) (atLine ho σ x) := by
  simp_rw [history_eq]
  exact label_sum flip01 (fun σ => qform 417 (embed 138 (slot nextInv) stateNum) (atLine ho σ x))

def offspring (k : ℕ) (x : TripleVec ho) (z : Sample ho) :=
  mass (visible k) (fun i => separator x (child z i))

def rootPrice (x : TripleVec ho) (σ : Label) :=
  qform 15 rootR (fun i => atNodes ho 4 σ x (rootIndex i))

theorem branch_eq (x : TripleVec ho) (z : Sample ho) :
    qform 417 branchInt (readBranch x z) =
      branchDistance x z + offspring 3 x z - separator x z := by
  have h (i : Color) (hi : 1 ≤ i.val) :
      qform 417 (sep (blockRow 3 i)) (readBranch x z) = separator x (child z i) :=
    block_form (k := 3) (by decide) (by decide) i hi (by unfold blockRow; omega) x z
  rw [branchInt, qform_sub, qform_add, qform_add, qform_add, keep_form,
    offspring, visible_three]
  simp only [mass_cons, mass_nil, ← h 1 (by decide), ← h 2 (by decide), ← h 3 (by decide)]
  change _ = qform 417 (mix (diag 3)) (readBranch x z) +
    (qform 417 (sep 0) (readBranch x z) + (qform 417 (sep 1) (readBranch x z) +
      (qform 417 (sep 2) (readBranch x z) + 0))) - separator x z
  ring

theorem root_eq (x : TripleVec ho) (σ : Label) :
    qform 555 rootInt (atNodes ho 4 σ x) =
      qform 555 (mix (diag 4)) (atNodes ho 4 σ x) + offspring 4 x (projSample ho 4 σ) -
        rootPrice x σ := by
  have h (i : Color) :
      qform 555 (sep (blockRow 4 i)) (atNodes ho 4 σ x) =
        separator x (child (projSample ho 4 σ) i) :=
    block_form (k := 4) (by decide) (by decide) i (by omega)
      (by unfold blockRow; omega) x (projSample ho 4 σ)
  rw [rootInt, qform_sub, qform_add, qform_add, qform_add, qform_add,
    qform_embed selects_root, offspring, visible_four, rootPrice]
  simp only [mass_cons, mass_nil, ← h 0, ← h 1, ← h 2, ← h 3, add_zero, add_assoc]
  rfl

theorem line_eq (x : TripleVec ho) (σ : Label) :
    qform 417 axisInt (atLine ho σ x) =
      qform 417 (mix axisCode) (atLine ho σ x) + offspring 2 x (projSample ho 2 σ) +
        qform 417 (embed 138 pastIndex stateNum) (atLine ho σ x) -
        qform 417 (embed 138 (slot nextInv) stateNum) (atLine ho σ x) := by
  have h (i : Color) (hi : 2 ≤ i.val) :
      qform 417 (sep (blockRow 2 i)) (atLine ho σ x) =
        separator x (child (projSample ho 2 σ) i) :=
    block_form (k := 2) (by decide) (by decide) i hi
      (by unfold blockRow; omega) x (projSample ho 2 σ)
  rw [axisInt, qform_sub, qform_add, qform_add, qform_add, offspring, visible_two]
  simp only [mass_cons, mass_nil, ← h 2 (by decide), ← h 3 (by decide), add_zero, add_assoc]
  rfl

end

end Paley.Higher.ResidualTree
