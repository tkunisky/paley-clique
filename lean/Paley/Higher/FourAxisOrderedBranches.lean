/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisWalkCosts
public import Paley.Higher.Row13OrderedBranches

import Mathlib.Tactic

/-!
Propagate weighted samples down the ordered branches of the tree.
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
open SignedLines (forward_permute copies visible visible_two visible_three visible_four)
open Finset

noncomputable section

variable (ho : Rate)

structure Sample where
  label : Label
  test : Space ho → Space ho
  weight : ℝ
  positive : 0 ≤ weight

abbrev Samples := List (Sample ho)

variable {ho}

def average (l : Samples ho) (f : Sample ho → ℝ) :=
  mass l (fun z => z.weight * f z)

theorem average_add (l : Samples ho) (f g : Sample ho → ℝ) :
    average l (fun z => f z + g z) = average l f + average l g := by
  simp only [average, mul_add, mass_add]

theorem average_sub (l : Samples ho) (f g : Sample ho → ℝ) :
    average l (fun z => f z - g z) = average l f - average l g := by
  induction l <;> simp_all [average, mul_sub]
  ring

theorem average_sum {α : Type*} [Fintype α] (l : Samples ho) (f : α → Sample ho → ℝ) :
    average l (fun z => ∑ i, f i z) = ∑ i, average l (f i) := by
  simp only [average, mul_sum, mass_sum]

theorem average_mass {α : Type*} (l : Samples ho) (r : List α) (f : α → Sample ho → ℝ) :
    average l (fun z => mass r (fun i => f i z)) = mass r (fun i => average l (f i)) := by
  simp only [average, ← mass_scale]
  exact mass_comm _ _ _

theorem average_append (l r : Samples ho) (f : Sample ho → ℝ) :
    average (l ++ r) f = average l f + average r f := mass_append _ _ _

theorem average_mono (l : Samples ho) {f g : Sample ho → ℝ} (h : ∀ z, f z ≤ g z) :
    average l f ≤ average l g := by
  induction l with
  | nil => exact le_rfl
  | cons z l ih => exact add_le_add (mul_le_mul_of_nonneg_left (h z) z.positive) ih

theorem average_nonneg (l : Samples ho) {f : Sample ho → ℝ} (h : ∀ z, 0 ≤ f z) :
    0 ≤ average l f := by
  simpa [average, mass] using average_mono l (f := fun _ => 0) h

def projSample (ho : Rate) (k : ℕ) (σ : Label) :
    Sample ho := ⟨σ, proj ho (site k σ), copies k, by unfold copies; split_ifs <;> norm_num⟩

def initial (ho : Rate) (k : ℕ) : Samples ho :=
  univ.toList.map (projSample ho k)

theorem average_initial (ho : Rate) (k : ℕ) (f : Sample ho → ℝ) :
    average (initial ho k) f = copies k * ∑ σ, f (projSample ho k σ) := by
  rw [average, initial, mass_map, mass, ← List.sum_toFinset _ (nodup_toList _),
    toList_toFinset, mul_sum]
  rfl

def covariance (k : ℕ) (f : Position → ℝ) (x y : Space ho) (z : Sample ho) :=
  f (site k z.label) * ⟪z.test x, z.test y⟫

def Covers (k : ℕ) (l : Samples ho) : Prop :=
  ∀ f x y, average l (covariance k f x y) =
    copies k * ∑ σ, f (site k σ) * ⟪proj ho (site k σ) x, y⟫

theorem initial_covers (ho : Rate) (k : ℕ) :
    Covers k (initial ho k) := by
  intro f x y
  rw [average_initial]
  congr 1
  apply sum_congr rfl
  intro σ _
  change f (site k σ) * ⟪proj ho (site k σ) x, proj ho (site k σ) y⟫ = _
  rw [← (proj_ortho ho _).symm, (proj_ortho ho _).idem]

def child (z : Sample ho) (i : Color) : Sample ho :=
  ⟨z.label * Equiv.swap 0 i, fun x => z.test (step ho (z.label i) x), z.weight, z.positive⟩

def children (k : ℕ) (l : Samples ho) : Samples ho :=
  l.flatMap fun z => (visible k).map (child z)

theorem average_children (k : ℕ) (l : Samples ho) (f : Sample ho → ℝ) :
    average (children k l) f =
      average l (fun z => mass (visible k) (fun i => f (child z i))) := by
  rw [average, children, mass_flat, average]
  apply mass_congr
  intro z _
  rw [mass_map, ← mass_scale]
  rfl

def propagate (l : Samples ho) : Samples ho :=
  children 4 (initial ho 4) ++ children 3 l ++ children 2 (initial ho 2)

theorem push_single (k : ℕ) (f : Position → ℝ) (x y : Space ho) (z : Sample ho) :
    mass (visible k) (fun i => covariance 3 f x y (child z i)) =
      ∑ i : Color, covariance k (fun p => if Outward p i then f (.inr i) else 0)
        (step ho i x) (step ho i y) z := by
  rw [visible, mass_filter, mass_fin]
  refine Fintype.sum_equiv z.label _ _ fun i => ?_
  have e : Outward (site k z.label) (z.label i) ↔ Outward (site k 1) i := by
    simpa only [List.map_cons, forward, decide_eq_true_eq, eq_iff_iff] using
      congrArg (· = true) (forward_permute k z.label [i])
  have he : site 3 (child z i).label = .inr (z.label i) := by
    simp [site, child, Equiv.Perm.mul_apply]
  simp only [covariance, he, decide_eq_true_eq, e]
  split
  · rfl
  · simp

theorem covers_sum {l : Samples ho} (h : Covers 3 l) (f : Position → ℝ) (x y : Space ho) :
    average (initial ho 4) (covariance 4 f x y) + average l (covariance 3 f x y) +
      average (initial ho 2) (covariance 2 f x y) =
      24 * ∑ p, f p * ⟪proj ho p x, y⟫ := by
  rw [initial_covers ho 4 f x y, h, initial_covers ho 2 f x y,
    ← sum_positions (fun p => f p * ⟪proj ho p x, y⟫)]
  simp [copies, sum_add_distrib, ← mul_sum]

theorem push_covariance (i : Color) (f : Position → ℝ) (x y : Space ho) :
    (∑ p, (if Outward p i then f (.inr i) else 0) *
      ⟪proj ho p (step ho i x), step ho i y⟫) = f (.inr i) * ⟪proj ho (.inr i) x, y⟫ := by
  have he : (step ho i) (outwardQ ho i (step ho i x)) = proj ho (.inr i) x := by
    rw [← mul_apply_eq_comp (step ho i) _, ← step_branch, mul_apply_eq_comp, step_twice]
  rw [← he, step_symm, outwardQ, _root_.sum_apply, sum_inner, mul_sum]
  apply sum_congr rfl
  intro p _
  split <;> simp

theorem propagate_covers {l : Samples ho} (h : Covers 3 l) : Covers 3 (propagate l) := by
  intro f x y
  rw [propagate, average_append, average_append, average_children, average_children,
    average_children]
  simp_rw [push_single, average_sum, ← sum_add_distrib, covers_sum h, push_covariance]
  change (∑ i, (24 : ℝ) * (f (.inr i) * ⟪proj ho (.inr i) x, y⟫)) =
    4 * ∑ σ : Label, f (.inr (σ 0)) * ⟪proj ho (.inr (σ 0)) x, y⟫
  rw [← mul_sum, sum_branch (fun i => f (.inr i) * ⟪proj ho (.inr i) x, y⟫)]

end

end Paley.Higher.FourAxis
