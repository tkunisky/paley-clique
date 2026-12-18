/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row23TreeForms
public import Paley.Higher.FourAxisFixedAverages

import Mathlib.Tactic

/-!
The three tree forms partition the cost of all reduced walks.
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
open SignedLines (colors flip01 flip_fix squareList line_entry)

noncomputable section

variable (ho : Rate)

abbrev FourVec := Fin 4 → Space ho

def coord (j : ℕ) : Fin 4 := ⟨j % 4, by omega⟩

def entry (a b : Fin 4) (c : ℕ) : ℝ := (power c a b : ℝ) / treeDen

theorem entry_zero (a b : Fin 4) : entry a b 0 = 0 := by
  have h : ∀ i j : Fin 4, power 0 i j = 0 := by decide +kernel
  rw [entry, h a b, Int.cast_zero, zero_div]

def packet (k : ℕ) (σ : Label) (x : FourVec ho) (w : ℕ → Walk) (i : ℕ) :=
  marked ho k σ (x (coord i)) (w (i / 4))

theorem packet_pair (k : ℕ) (σ : Label) (x : FourVec ho) (w : ℕ → Walk)
    (i : ℕ) (a : Fin 4) :
    packet ho k σ x w (4 * i + a) = marked ho k σ (x a) (w i) := by
  have ha : coord (4 * i + a) = a := Fin.ext (by unfold coord; dsimp; omega)
  rw [packet, ha, show (4 * i + a.val) / 4 = i from by omega]

theorem mix_pair (f : Row13Tree.Words) (i j : ℕ) (a b : Fin 4) :
    (mix f (4 * i + a) (4 * j + b) : ℝ) / ExchangeTree.treeDen = entry a b (f i j) := by
  rw [mix, show (4 * i + a.val) / 4 = i from by omega, show (4 * j + b.val) / 4 = j from by omega,
    show (4 * i + a.val) % 4 = a.val from by omega,
    show (4 * j + b.val) % 4 = b.val from by omega]
  rfl

theorem mix_form (k n : ℕ) (σ : Label) (x : FourVec ho) (w : ℕ → Walk) (f : Row13Tree.Words) :
    qform (n * 4) (mix f) (packet ho k σ x w) =
      ∑ a, ∑ b, ∑ i : Fin n, ∑ j : Fin n, entry a b (f i j) *
        inFrame ho k σ (x a) (x b) (w i) (w j) := by
  rw [qform_pair]
  simp only [mix_pair, packet_pair, marked_inner]

def localForm (k : ℕ) (x : FourVec ho) (σ : Label) :=
  ∑ a, ∑ b, localCost ho moves (x a) (x b) (entry a b) k σ

def axisForm (x : FourVec ho) (σ : Label) :=
  ∑ a, ∑ b, axisCost ho (entry a b) (x a) (x b) σ

def fullForm (x : FourVec ho) := ∑ a, ∑ b, walkCost ho moves (x a) (x b) (entry a b)

def atNodes (k : ℕ) (σ : Label) (x : FourVec ho) := packet ho k σ x (cell k)
def atLine (σ : Label) (x : FourVec ho) := packet ho 2 σ x axisWord

theorem diag_form {k : ℕ} (h : k = 3 ∨ k = 4) (x : FourVec ho) (σ : Label) :
    qform ((1 + 46 * k) * 4) (mix (diag k)) (atNodes ho k σ x) = localForm ho k x σ := by
  rw [atNodes, mix_form, localForm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    diag_cost ho h _ _ _ (entry_zero a b) _

theorem signed_form (x : FourVec ho) :
    (∑ σ, qform 556 (mix axisCode) (atLine ho σ x)) =
      ∑ σ, (localForm ho 2 x σ - axisForm ho x σ) := by
  simp only [atLine, show 556 = 139 * 4 from rfl, mix_form, localForm, axisForm,
    ← sum_sub_distrib]
  rw [sum_triple, sum_triple (ι := Label)]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    axis_cost ho _ _ _ (entry_zero a b)

theorem local_balance (x : FourVec ho) :
    ∑ σ, (localForm ho 4 x σ + 4 * localForm ho 3 x σ + 6 * localForm ho 2 x σ) =
      24 * fullForm ho x := by
  simp only [localForm, fullForm, mul_sum, ← sum_add_distrib]
  rw [sum_triple]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => moves_cost ho _ _ _

theorem distance_balance (x : FourVec ho) :
    (∑ σ, qform 740 (mix (diag 4)) (atNodes ho 4 σ x)) +
      4 * (∑ σ, qform 556 (mix (diag 3)) (atNodes ho 3 σ x)) +
      6 * (∑ σ, qform 556 (mix axisCode) (atLine ho σ x)) =
      24 * fullForm ho x - 6 * ∑ σ, axisForm ho x σ := by
  have h := local_balance ho x
  simp only [sum_add_distrib, ← mul_sum] at h
  rw [signed_form, sum_sub_distrib]
  have hr (σ : Label) : qform 740 (mix (diag 4)) (atNodes ho 4 σ x) = localForm ho 4 x σ :=
    diag_form ho (.inr rfl) _ _
  have hb (σ : Label) : qform 556 (mix (diag 3)) (atNodes ho 3 σ x) = localForm ho 3 x σ :=
    diag_form ho (.inl rfl) _ _
  simp_rw [hr, hb]
  rw [← h]
  ring

end

end Paley.Higher.RadialTree
