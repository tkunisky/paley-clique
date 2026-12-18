/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row13SignedWalks

import Mathlib.Tactic

/-!
# Cancellation of the line charges

The code for a diagonal charge subtracts one sixth of the coefficient.
At each positive lag the two directions subtract one twelfth each.
These are exactly the costs produced by the signed walk inequality.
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

open Cholesky Row13Tree Finset

theorem entry_power (a b : Fin 2) (k : Fin 10) :
    entry a b (k.val + 1) = row13Powers k a b := by
  have h : k.val + 1 < 11 := by omega
  simp [entry, mixNum, h, row13Powers, scaled]

theorem charge_toll (a b : Fin 2) (k : Fin 9) :
    charge (entry a b) (11 + k.val) =
      toll k a b / (if k.val = 0 then (6 : ℝ) else 12) := by
  have he : distanceCode (11 + k.val) = k.val + 1 := by unfold distanceCode; split <;> omega
  rw [charge, he, entry_power _ _ ⟨k, by omega⟩]
  unfold entry
  rw [mix_T_eq]
  unfold toll
  ring

def dualEntry (i j : Color) (L : Op ho) (x y : Space ho) (k : Fin 9) :=
  (⟪x,L (travel ho (zig i j k) y)⟫ + ⟪x,L (travel ho (zig j i k) y)⟫) / 2

theorem series_double (i j : Color) (A : Fin 9 → Square 2) (L : Op ho) (x : Inputs ho) :
    axisSeries ho i j A L x = ∑ a, ∑ b, ∑ k, A k a b * dualEntry ho i j L (x a) (x b) k := by
  simp only [axisSeries, cross_apply, move, ← sum_add_distrib]
  rw [sum_triple]
  simp only [sum_div, dualEntry, ← mul_div_assoc, mul_add]

theorem line_entry (σ : Label) (x y : Space ho) (w : Walk) :
    inFrame ho 2 σ x y [] w = ⟪x, axisQ ho (axis σ) (travel ho (w.map σ) y)⟫ := by
  rw [inFrame, bend, List.map_nil, travel_nil, one_apply_eq_self,
    show proj ho (site 2 σ) = axisQ ho (axis σ) from proj_axis ho _, (axisQ_proj ho _).symm]

theorem axisCost_eq (σ : Label) (x y : Space ho) (a b : Fin 2) :
    6 * axisCost ho (entry a b) x y σ =
      ∑ k, toll k a b * dualEntry ho (σ 0) (σ 1) (axisQ ho (axis σ)) x y k := by
  rw [axisCost, lineCharges, mass_cons, mass_flat, mass_range, mul_add, mul_sum]
  conv_rhs => rw [Fin.sum_univ_succ]
  congr 1
  · have ht := charge_toll a b 0
    change charge (entry a b) 11 = toll 0 a b / 6 at ht
    simp only [atEntry, ht, line_entry, List.map_nil, dualEntry, Fin.val_zero,
      show ∀ i j, zig i j 0 = [] from fun _ _ => rfl]
    ring
  · apply sum_congr rfl
    intro r _
    have ht := charge_toll a b r.succ
    rw [Fin.val_succ, show 11 + (r.val + 1) = 12 + r.val from by omega] at ht
    simp only [Nat.succ_ne_zero, ite_false] at ht
    simp only [mass_cons, mass_nil, add_zero, atEntry, line_entry, ht, dualEntry,
      Fin.val_succ, zig_map]
    ring

theorem axisForm_eq (x : Inputs ho) (σ : Label) :
    6 * axisForm ho x σ = axisSeries ho (σ 0) (σ 1) toll (axisQ ho (axis σ)) x := by
  simp only [axisForm, mul_sum, axisCost_eq, series_double]

def axisDrift (x : Inputs ho) (σ : Label) := axisSeries ho (σ 0) (σ 1) drift 1 x

def signedCost (x : Inputs ho) (a : Axis) := evalForm ho row13Coupling (lineMean ho a) x

theorem line_comparison (x : Inputs ho) (σ : Label) :
    signedCost ho x (axis σ) ≤ axisDrift ho x σ + 6 * axisForm ho x σ := by
  rw [axisForm_eq]
  exact signed_alternating ho ((axis_along σ 0).mpr (.inl rfl))
    ((axis_along σ 1).mpr (.inr rfl)) x

theorem simultaneous (x : Inputs ho) :
    (∑ σ, rootPrice x σ) + (∑ σ : Label, signedCost ho x (axis σ)) ≤
      24 * fullForm ho x + ∑ σ, axisDrift ho x σ := by
  have ht := deterministic_comparison x
  have hs := sum_le_sum (s := univ) (fun σ _ => line_comparison ho x σ)
  rw [sum_add_distrib, ← mul_sum] at hs
  linarith only [ht, hs]

end

end Paley.Higher.SignedLines
