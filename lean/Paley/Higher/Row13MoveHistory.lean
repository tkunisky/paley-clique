/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row13PathTables

import Mathlib.Tactic

/-!
# Moving a stored row back to its own cell

The projection on a signed line commutes with both of its generators.
Move a stored vector on the left of the inner product through the
projection. Reversing the steps along the line changes the labeling by
a transposition exactly when the lag is odd.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.SignedLines

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree
open scoped RealInnerProductSpace

noncomputable section

variable (ho : Rows6To23.OpenWordCancellationStmt)

open Row13Tree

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

theorem flip_fix (σ : Label) : axis (σ * flip01) = axis σ := by
  rw [axis_mul]
  rfl

theorem alternate_fix (σ : Label) (d : ℕ) : axis (σ * alternate d) = axis σ := by
  rw [alternate]
  split
  · exact flip_fix σ
  · rw [mul_one]

theorem zig_on_line (σ : Label) (d : ℕ) :
    ∀ i ∈ (zig 1 0 d).map σ, Along (axis σ) i := by
  simp only [zig, List.forall_mem_map, axis_along]
  intro j _
  split <;> simp

theorem zig_back (d : ℕ) (hd : d ≤ 8) :
    (zig 1 0 d).reverse = (zig 0 1 d).map (alternate d) := by
  have h : ∀ j : Fin 9, (zig 1 0 j).reverse = (zig 0 1 j).map (alternate j) := by
    decide +kernel
  exact h ⟨d, by omega⟩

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

theorem sum_history (x y : Space ho) (i j : Fin 85) (h : axisCode i j ≠ 0) :
    (∑ σ, inFrame ho 2 σ x y (axisWord i) (axisWord j)) =
      ∑ σ, inFrame ho 2 σ x y (axisCut i j).1 (axisCut i j).2 := by
  by_cases hi : i.val < 57
  · simp only [axisCut, hi, ite_true, axisWord]
  have hj : j.val < 57 := by
    by_contra hh
    exact h (by simp [axisCode, hi, hh])
  have hd : lagOf (i.val - 57) ≤ 8 := by unfold lagOf; split_ifs <;> omega
  simp only [axisCut, axisWord, hi, hj, ite_true, ite_false]
  simp_rw [inFrame_back ho _ _ _ _ _ _ hd]
  exact label_sum (alternate _) (fun σ => inFrame ho 2 σ x y _ _)

theorem mass_squareList (n k : ℕ) (f : ℕ → ℕ → ℕ) (c : ℕ → ℕ → Cut)
    (x y : Space ho) (g : ℕ → ℝ) (hg : g 0 = 0) (σ : Label) :
    mass (squareList n f c) (atEntry ho x y g k σ) =
      ∑ i : Fin n, ∑ j : Fin n,
        g (f i j) * inFrame ho k σ x y (c i j).1 (c i j).2 := by
  simp only [squareList, mass_flat, mass_range]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : f i j = 0 <;> simp [h, hg, atEntry]

theorem diag_cost {k : ℕ} (hk : k = 3 ∨ k = 4) (x y : Space ho)
    (g : ℕ → ℝ) (hg : g 0 = 0) (σ : Label) :
    (∑ i : Fin (1 + 28 * k), ∑ j : Fin (1 + 28 * k),
      g (diag k i j) * inFrame ho k σ x y (cell k i) (cell k j)) =
        localCost ho support x y g k σ := by
  have h : (diagList k).Perm (localList support k) := by
    rcases hk with rfl|rfl
    · exact branch_paths
    · exact root_paths
  rw [localCost, ← mass_perm h, diagList, mass_squareList ho _ _ _ _ _ _ g hg]

def charge (g : ℕ → ℝ) (n : ℕ) : ℝ := g (distanceCode n) - g n

def axisCost (g : ℕ → ℝ) (x y : Space ho) (σ : Label) :=
  mass lineCharges (atEntry ho x y (charge g) 2 σ)

theorem line_mass (x y : Space ho) (g : ℕ → ℝ) (σ : Label) :
    mass axisList (atEntry ho x y g 2 σ) =
      localCost ho support x y g 2 σ - axisCost ho g x y σ := by
  rw [localCost, axisCost, ← mass_perm axis_paths, ← mass_perm charge_paths, mass_map, mass_filter,
    eq_sub_iff_add_eq, ← mass_add]
  apply mass_congr
  intro t _
  dsimp only [atEntry, charge]
  split
  · ring
  · rename_i h
    have hl : t.1 < 11 := by simpa using h
    simp [distanceCode, hl]

theorem axis_cost (x y : Space ho) (g : ℕ → ℝ) (hg : g 0 = 0) :
    (∑ σ, ∑ i : Fin 85, ∑ j : Fin 85,
      g (axisCode i j) * inFrame ho 2 σ x y (axisWord i) (axisWord j)) =
        ∑ σ, (localCost ho support x y g 2 σ - axisCost ho g x y σ) := by
  simp_rw [← line_mass, axisList, mass_squareList ho _ _ _ _ _ _ g hg]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Label))
    (t := Finset.univ (α := Fin 85))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Label))
    (t := Finset.univ (α := Fin 85))]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : axisCode i j = 0
  · simp [h, hg]
  · rw [← Finset.mul_sum, ← Finset.mul_sum, sum_history ho x y i j h]

end

end Paley.Higher.SignedLines
