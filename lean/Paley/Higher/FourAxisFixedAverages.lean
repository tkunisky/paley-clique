/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisOrderedBranches

import Mathlib.Tactic

/-!
Bounds that are fixed by the propagation of samples.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.FourAxis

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
open Finset

noncomputable section

variable (ho : Rate)

variable {ho}

def Fixed (f : Sample ho → ℝ) : Prop :=
  ∀ l : Samples ho, Covers 3 l → average l f = average (initial ho 3) f

theorem Fixed.sum {α : Type*} [Fintype α] {f : α → Sample ho → ℝ}
    (h : ∀ i, Fixed (f i)) : Fixed (fun z => ∑ i, f i z) := by
  intro l hl
  rw [average_sum, average_sum]
  exact sum_congr rfl fun i _ => h i l hl

theorem Fixed.list {α : Type*} (r : List α) {f : α → Sample ho → ℝ}
    (h : ∀ i, Fixed (f i)) : Fixed (fun z => mass r (fun i => f i z)) := by
  intro l hl
  rw [average_mass, average_mass]
  exact mass_congr fun i _ => h i l hl

theorem fixed_cov (f : Position → ℝ) (x y : Space ho) : Fixed (covariance 3 f x y) := by
  intro l hl
  rw [hl, initial_covers ho 3 f x y]

def reading (x : Space ho) (w : Walk) (z : Sample ho) :=
  z.test (travel ho (w.map z.label) x)

def pairMajor (c : ℝ) (u v : Space ho) (z : Sample ho) :=
  covariance 3 (fun _ => |c|) u u z + covariance 3 (fun _ => |c|) v v z

theorem Fixed.add {f g : Sample ho → ℝ} (h : Fixed f) (h' : Fixed g) :
    Fixed (fun z => f z + g z) := by
  intro l hl
  rw [average_add, average_add, h l hl, h' l hl]

theorem fixed_major (c : ℝ) (u v : Space ho) : Fixed (pairMajor c u v) :=
  (fixed_cov _ _ _).add (fixed_cov _ _ _)

theorem pairMajor_bound (c : ℝ) (u v : Space ho) (z : Sample ho) :
    c * ⟪z.test u,z.test v⟫ ≤ pairMajor c u v z := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul, pairMajor, covariance, covariance, ← mul_add]
  refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg (‖z.test u‖ - ‖z.test v‖)]

end

end Paley.Higher.FourAxis
