/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row15TreePaths

import Mathlib.Tactic

/-!
# Lagged rows and the line charge

Move the origin one lag at a time. The change of frame permutes the labels
and leaves the line projection fixed.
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

variable (ho : Rows6To23.OpenWordCancellationStmt)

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

def charge (g : ℕ → ℝ) (n : ℕ) : ℝ := g (distanceCode n) - g n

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

end Paley.Higher.ResidualTree
