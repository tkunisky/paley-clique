/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ProductTreeGeometry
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
open Finset
open SignedLines (quad quad_pos)
open Row13Tree (embed)
open SignedLines (Selects colors flip01 flip_fix squareList line_entry)

noncomputable section

export ExchangeTree (prevIndex selects_root selects_past selects_sep paired_sum)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def qform (n : ℕ) (A : Table) (x : ℕ → H) :=
  ∑ i ∈ range n, ∑ j ∈ range n, ((A i j : ℝ) / treeDen) * ⟪x i, x j⟫

theorem qform_eq (n : ℕ) (A : Table) (x : ℕ → H) :
    qform n A x = quad (scaled n A treeDen) (fun i => x i) := by
  simp only [qform, sum_range, quad, scaled, Matrix.of_apply]

theorem qform_pos {n : ℕ} {A : Table} (h : (scaled n A treeDen).PosSemidef) (x : ℕ → H) :
    0 ≤ qform n A x := by rw [qform_eq]; exact quad_pos h _

theorem qform_congr {n : ℕ} (A : Table) {x y : ℕ → H}
    (h : ∀ i : Fin n, ∀ j : Fin n, ⟪x i, x j⟫ = ⟪y i, y j⟫) :
    qform n A x = qform n A y := by
  simp only [qform, sum_range, h]

theorem qform_add (n : ℕ) (A B : Table) (x : ℕ → H) :
    qform n (A + B) x = qform n A x + qform n B x := by
  simp only [qform, Pi.add_apply, Int.cast_add, add_div, add_mul, sum_add_distrib]

theorem qform_sub (n : ℕ) (A B : Table) (x : ℕ → H) :
    qform n (A - B) x = qform n A x - qform n B x := by
  simp only [qform, Pi.sub_apply, Int.cast_sub, sub_div, sub_mul, sum_sub_distrib]

theorem qform_embed {m n : ℕ} {f g : ℕ → ℕ} (h : Selects m n f g)
    (A : Table) (x : ℕ → H) :
    qform n (embed m g A) x = qform m A (fun i => x (f i)) := by
  let F (i a j b : ℕ) := (A a b : ℝ) / treeDen * ⟪x i, x j⟫
  calc
    _ = ∑ i ∈ range n, if g i < m then ∑ j ∈ range n,
          if g j < m then F i (g i) j (g j) else 0 else 0 := by
          apply sum_congr rfl
          intro i _
          split <;> rename_i hi
          · apply sum_congr rfl
            intro j _
            by_cases hj : g j < m <;> simp [embed, hi, hj, F]
          · simp [embed, hi]
    _ = _ := by
      rw [h.sum (fun i a => ∑ j ∈ range n, if g j < m then F i a j (g j) else 0)]
      exact sum_congr rfl fun i _ => h.sum (F (f i) i)

theorem qform_pair (n : ℕ) (A : Table) (x : ℕ → H) :
    qform (n * 4) A x =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ i : Fin n, ∑ j : Fin n,
        ((A (4 * i + a) (4 * j + b) : ℝ) / treeDen) *
          ⟪x (4 * i + a), x (4 * j + b)⟫ := by
  simp only [qform, paired_sum]
  exact sum_congr rfl fun _ _ => Finset.sum_comm

theorem selects_keep : Selects 184 556 (slot keepNodes) (slot keepInv) := by decide +kernel
theorem selects_next : Selects 184 556 (slot nextNodes) (slot nextInv) := by decide +kernel

theorem qform_sep {n k : ℕ} (h : 4 + 184 * k + 184 ≤ n) (x : ℕ → H) :
    qform n (sep k) x = qform 184 sepNum (fun i => x (start k i)) :=
  qform_embed (selects_sep h) _ _

end

end Paley.Higher.ProductTree
