/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisWalkCosts

import Mathlib.Tactic

/-!
Reorder the 139 positions of the line calculation and account for the past.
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
open SignedLines (alternate_fix zig_on_line zig_back)
open ResidualTree (moves moves_invariant moves_reduced cell axisWord axisCut diagList axisList
  distanceCode lineCharges root_paths branch_paths axis_paths charge_paths charge)
open SignedLines (flip01 alternate back ahead squareList)
open ResidualTree (axisCode lagOf diag)

noncomputable section

variable (ho : Rate)

theorem travel_append (u v : Walk) :
    travel ho (u ++ v) = travel ho u * travel ho v := by
  induction u with
  | nil => rw [List.nil_append, travel_nil, one_mul]
  | cons i u ih => rw [List.cons_append, travel_cons, ih, travel_cons, mul_assoc]

theorem bend_along (a : Axis) (x y : Space ho) (u v w : Walk)
    (h : ∀ i ∈ w, Along a i) :
    bend ho (.inl (some a)) x y (w ++ u) v =
      bend ho (.inl (some a)) x y u (w.reverse ++ v) := by
  induction w generalizing v with
  | nil => rfl
  | cons i w ih =>
    have hi := h i List.mem_cons_self
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, ← ih (i :: v)
      (fun j hj => h j (List.mem_cons_of_mem _ hj))]
    simp only [bend, List.cons_append, travel_cons, proj_axis]
    rw [mul_apply_eq_comp, ← mul_apply_eq_comp (axisQ ho a) _, (axisQ_commutes ho hi).eq,
      mul_apply_eq_comp, step_symm, mul_apply_eq_comp]

theorem inFrame_back (σ : Label) (x y : Space ho) (u v : Walk) (d : ℕ) (hd : d ≤ 8) :
    inFrame ho 2 σ x y (back d u) v =
      inFrame ho 2 (σ * alternate d) x y u (ahead d v) := by
  have he (z : Walk) : (z.map (alternate d)).map (σ * alternate d) = z.map σ := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, Equiv.Perm.mul_apply]
    rw [alternate]
    split <;> simp [flip01]
  change bend ho (.inl (some (axis σ))) _ _ _ _ =
    bend ho (.inl (some (axis (σ * alternate d)))) _ _ _ _
  rw [alternate_fix, back, List.map_append, bend_along ho _ _ _ _ _ _ (zig_on_line σ d),
    ← List.map_reverse, zig_back d hd, ahead, List.map_append, he, List.map_map, List.map_map]
  rfl

theorem mass_squareList (n k : ℕ) (f : ℕ → ℕ → ℕ) (c : ℕ → ℕ → Cut)
    (x y : Space ho) (g : ℕ → ℝ) (hg : g 0 = 0) (σ : Label) :
    mass (squareList n f c) (atEntry ho x y g k σ) =
      ∑ i : Fin n, ∑ j : Fin n,
        g (f i j) * inFrame ho k σ x y (c i j).1 (c i j).2 := by
  simp only [squareList, mass_flat, mass_range]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : f i j = 0 <;> simp [h, hg, atEntry]

theorem moves_cost (x y : Space ho) (a : ℕ → ℝ) :
    ∑ σ : Label, (localCost ho moves x y a 4 σ + 4 * localCost ho moves x y a 3 σ +
      6 * localCost ho moves x y a 2 σ) = 24 * walkCost ho moves x y a :=
  walkCost_local ho moves_invariant moves_reduced x y a

theorem sum_history (x y : Space ho) (i j : Fin 139) (h : axisCode i j ≠ 0) :
    (∑ σ, inFrame ho 2 σ x y (axisWord i) (axisWord j)) =
      ∑ σ, inFrame ho 2 σ x y (axisCut i j).1 (axisCut i j).2 := by
  by_cases hi : i.val < 93
  · simp only [axisCut, hi, ite_true, axisWord]
  have hj : j.val < 93 := by
    by_contra hh
    exact h (by simp [axisCode, hi, hh])
  have hd : lagOf (i.val - 93) ≤ 8 := by
    have hlag : ∀ n : Fin 46, lagOf n ≤ 8 := by decide +kernel
    exact hlag ⟨_, by omega⟩
  simp only [axisCut, axisWord, hi, hj, ite_true, ite_false]
  simp_rw [inFrame_back ho _ _ _ _ _ _ hd]
  exact label_sum (alternate _) (fun σ => inFrame ho 2 σ x y _ _)

theorem diag_cost {k : ℕ} (hk : k = 3 ∨ k = 4) (x y : Space ho)
    (g : ℕ → ℝ) (hg : g 0 = 0) (σ : Label) :
    (∑ i : Fin (1 + 46 * k), ∑ j : Fin (1 + 46 * k),
      g (diag k i j) * inFrame ho k σ x y (cell k i) (cell k j)) =
        localCost ho moves x y g k σ := by
  have h : (diagList k).Perm (localList moves k) := by
    rcases hk with rfl|rfl
    · exact branch_paths
    · exact root_paths
  rw [localCost, ← mass_perm h, diagList, mass_squareList ho _ _ _ _ _ _ g hg]

def axisCost (g : ℕ → ℝ) (x y : Space ho) (σ : Label) :=
  mass lineCharges (atEntry ho x y (charge g) 2 σ)

theorem line_mass (x y : Space ho) (g : ℕ → ℝ) (σ : Label) :
    mass axisList (atEntry ho x y g 2 σ) =
      localCost ho moves x y g 2 σ - axisCost ho g x y σ := by
  rw [localCost, axisCost, ← mass_perm axis_paths, ← mass_perm charge_paths, mass_map, mass_filter,
    eq_sub_iff_add_eq, ← mass_add]
  apply mass_congr
  intro t _
  dsimp only [atEntry, charge]
  split
  · ring
  · rename_i h
    have hl : t.1 < 12 := by simpa using h
    simp [distanceCode, hl]

theorem axis_cost (x y : Space ho) (g : ℕ → ℝ) (hg : g 0 = 0) :
    (∑ σ, ∑ i : Fin 139, ∑ j : Fin 139,
      g (axisCode i j) * inFrame ho 2 σ x y (axisWord i) (axisWord j)) =
        ∑ σ, (localCost ho moves x y g 2 σ - axisCost ho g x y σ) := by
  simp_rw [← line_mass, axisList, mass_squareList ho _ _ _ _ _ _ g hg]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Label))
    (t := Finset.univ (α := Fin 139))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Label))
    (t := Finset.univ (α := Fin 139))]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : axisCode i j = 0
  · simp [h, hg]
  · rw [← Finset.mul_sum, ← Finset.mul_sum, sum_history ho x y i j h]

end

end Paley.Higher.FourAxis
