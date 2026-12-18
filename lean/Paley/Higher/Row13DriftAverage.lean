/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row13LineCharges

import Mathlib.Tactic

/-!
# Averaging the drift over the color pairs

Each ordered pair occurs twice among the 24 labelings.
For degree one there are only four different words, and degree zero
has just one. These multiplicities recover the drift coefficients in
the deterministic distance blocks.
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

theorem transitive_pair (i j : Color) (h : i ≠ j) :
    ∃ τ : Label, τ 0 = i ∧ τ 1 = j := by
  refine ⟨Equiv.swap i 0 * Equiv.swap 1 (Equiv.swap i 0 j), ?_⟩
  revert i j; decide +kernel

def distinctPairs (f : Color → Color → ℝ) :=
  ∑ i, ∑ j, if i = j then 0 else f i j

theorem pairs_relabel (f : Color → Color → ℝ) (σ : Label) :
    distinctPairs (fun i j => f (σ i) (σ j)) = distinctPairs f := by
  unfold distinctPairs
  refine Fintype.sum_equiv σ _ _ fun i => Fintype.sum_equiv σ _ _ fun j => ?_
  simp

theorem sum_pair (f : Color → Color → ℝ) :
    ∑ σ : Label, f (σ 0) (σ 1) = 2 * distinctPairs f := by
  have he (i j : Color) :
      (∑ σ : Label, if i = j then 0 else f (σ i) (σ j)) =
        if i = j then 0 else ∑ σ : Label, f (σ 0) (σ 1) := by
    by_cases h : i = j
    · simp [h]
    obtain ⟨τ, ht, hu⟩ := transitive_pair i j h
    simpa only [h, ite_false, Equiv.Perm.mul_apply, ht, hu] using
      label_sum τ (fun σ => f (σ 0) (σ 1))
  have h := sum_triple (fun (σ : Label) (i j : Color) => if i = j then 0 else f (σ i) (σ j))
  have hw (a : ℝ) : (∑ i : Color, ∑ j : Color, if i = j then (0 : ℝ) else a) = 12 * a := by
    simp [Fin.sum_univ_four]; ring
  simp_rw [he, hw] at h
  change (∑ σ : Label, distinctPairs (fun i j => f (σ i) (σ j))) = _ at h
  simp_rw [pairs_relabel, scalar_sum] at h
  linarith only [h]

theorem sum_reverse (f : Color → Color → ℝ) :
    (∑ σ : Label, f (σ 1) (σ 0)) = ∑ σ : Label, f (σ 0) (σ 1) := by
  simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] using
    label_sum (Equiv.swap (0 : Color) 1) (fun σ => f (σ 0) (σ 1))

def matrixCoeff (a b : Fin 2) (n : ℕ) := drift ⟨n % 9, by omega⟩ a b

def correction (a b : Fin 2) (c : ℕ) :=
  if c = 1 then matrixCoeff a b 0 else if c = 2 then matrixCoeff a b 1 / 4
  else if c = 10 then 0 else matrixCoeff a b (c-1) / 12

theorem correction_length (a b : Fin 2) (r : Fin 7) :
    correction a b (r.val + 3) = drift r.succ.succ a b / 12 := by
  simp only [correction, show ¬r.val + 3 = 1 from by omega, show ¬r.val + 3 = 2 from by omega,
    show ¬r.val + 3 = 10 from by omega, ite_false, matrixCoeff]
  have he : (⟨(r.val + 3 - 1) % 9, by omega⟩ : Fin 9) = r.succ.succ := by
    apply Fin.ext; simp only [Fin.val_succ]; omega
  rw [he]

def angle (a b : Fin 2) (x y : Space ho) (k : Fin 9) (i j : Color) :=
  drift k a b * ⟪x,travel ho (zig i j k) y⟫

theorem drift_angle (a b : Fin 2) (x y : Space ho) (k : Fin 9) :
    (∑ σ : Label, drift k a b * dualEntry ho (σ 0) (σ 1) 1 x y k) =
      ∑ σ : Label, angle ho a b x y k (σ 0) (σ 1) := by
  simp only [dualEntry, one_apply_eq_self, ← mul_div_assoc, mul_add, ← sum_div, sum_add_distrib]
  have he := sum_reverse (angle ho a b x y k)
  unfold angle at he ⊢
  rw [he]; ring

theorem walk_break (g : ℕ → ℝ) (x y : Space ho) :
    walkCost ho support x y g =
      g 1 * ⟪x,y⟫ + ∑ i, (g 2 * ⟪x,step ho i y⟫ +
        ∑ j, if i = j then 0 else
          (∑ r : Fin 7, g (r.val + 3) * ⟪x,travel ho (zig i j (r.val + 2)) y⟫) +
          ∑ q : Color, if i = q ∨ j = q then 0 else
            g 10 * ⟪x,travel ho [i,j,q] y⟫) := by
  simp only [walkCost, support, mass_cons, mass_flat, mass_fin, travel_nil, one_apply_eq_self]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [travel_cons, travel_nil, mul_one]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [fromPair]
  split
  · rfl
  rw [mass_append, mass_map, mass_range, mass_flat, mass_fin]
  congr 1
  apply sum_congr rfl
  intro q _
  split <;> simp

theorem average_correction (a b : Fin 2) (x y : Space ho) :
    (∑ σ : Label, ∑ k : Fin 9, drift k a b * dualEntry ho (σ 0) (σ 1) 1 x y k) =
      24 * walkCost ho support x y (correction a b) := by
  rw [sum_comm]
  simp_rw [drift_angle]
  rw [Fin.sum_univ_succ]
  conv_lhs => rhs; rw [Fin.sum_univ_succ]
  let v := angle ho a b x y
  have h0 : (∑ σ : Label, v 0 (σ 0) (σ 1)) =
      24 * (correction a b 1 * ⟪x,y⟫) := by
    have he (σ : Label) : v 0 (σ 0) (σ 1) = correction a b 1 * ⟪x,y⟫ := by
      change drift 0 a b * ⟪x, travel ho [] y⟫ = _
      rw [travel_nil, one_apply_eq_self]; rfl
    simp_rw [he, scalar_sum]
  have h1 : (∑ σ : Label, v (Fin.succ 0) (σ 0) (σ 1)) =
      24 * ∑ i, correction a b 2 * ⟪x,step ho i y⟫ := by
    have he (σ : Label) : v (Fin.succ 0) (σ 0) (σ 1) =
        drift 1 a b * ⟪x,step ho (σ 0) y⟫ := by
      change drift 1 a b * ⟪x, travel ho [σ 0] y⟫ = _
      rw [travel_cons, travel_nil, mul_one]
    simp_rw [he]
    have hh := sum_branch (fun i => drift 1 a b * ⟪x,step ho i y⟫)
    rw [show correction a b 2 = drift 1 a b / 4 from rfl, ← mul_sum]
    rw [← mul_sum, ← mul_sum] at hh
    rw [← mul_sum]
    linarith only [hh]
  have hl : (∑ r : Fin 7, ∑ σ : Label, v r.succ.succ (σ 0) (σ 1)) =
      24 * ∑ i, ∑ j, if i = j then 0 else
        ∑ r : Fin 7, correction a b (r.val + 3) * ⟪x,travel ho (zig i j (r.val + 2)) y⟫ := by
    simp_rw [sum_pair, distinctPairs]
    simp only [mul_sum]
    rw [sum_triple]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases e : i = j
    · simp [e]
    simp only [e, ite_false, mul_sum, correction_length]
    apply sum_congr rfl
    intro r _
    simp only [v, angle, Fin.val_succ]
    ring
  rw [h0, h1, hl, walk_break]
  simp only [show correction a b 10 = 0 from rfl, zero_mul, ite_self, sum_const_zero, add_zero,
    sum_add_distrib]
  ring

theorem drift_sum (x : Inputs ho) :
    ∑ σ, axisDrift ho x σ =
      24 * ∑ a, ∑ b, walkCost ho support (x a) (x b) (correction a b) := by
  simp only [axisDrift, series_double]
  rw [sum_triple]
  simp only [mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => average_correction ho a b _ _

def combined (a b : Fin 2) (n : ℕ) := entry a b n + correction a b n

theorem base_coefficient (a b : Fin 2) :
    combined a b 1 = Row13Tree.row13A a b + Row13Tree.row13C a b / 4 := by
  change entry a b (0+1) + drift 0 a b = _
  rw [entry_power _ _ ⟨0, by decide⟩, row13_powers_eq]
  change Row13Tree.row13A a b + Row13Tree.row13C a b / 4 - drift 0 a b + drift 0 a b = _
  rw [sub_add_cancel]

theorem edge_coefficient (a b : Fin 2) : combined a b 2 = Row13Tree.row13B a b / 4 := by
  change entry a b (1+1) + drift 1 a b / 4 = _
  rw [entry_power _ _ ⟨1, by decide⟩, row13_powers_eq]
  change (Row13Tree.row13B a b - drift 1 a b) / 4 + drift 1 a b / 4 = _
  ring

theorem long_coefficient (a b : Fin 2) (r : Fin 7) :
    combined a b (r.val + 3) = if r = 0 then Row13Tree.row13C a b / 16 else 0 := by
  rw [combined, correction_length, show r.val + 3 = (r.val+2)+1 from rfl,
    entry_power _ _ ⟨r.val+2, by omega⟩, row13_powers_eq]
  by_cases h : r = 0
  · subst r
    change Row13Tree.row13C a b / 16 - drift 2 a b / 12 + drift 2 a b / 12 =
      Row13Tree.row13C a b / 16
    rw [sub_add_cancel]
  have e : (⟨(r.val + 2) % 9, by omega⟩ : Fin 9) = r.succ.succ := by
    apply Fin.ext; simp only [Fin.val_succ]; omega
  simp only [show r.val + 2 ≠ 0 from by omega, show r.val + 2 ≠ 1 from by omega,
    show r.val + 2 ≠ 2 from by omega, show r.val + 2 ≠ 9 from by omega,
    ite_false, h, e, drift, Matrix.map_apply]
  ring

theorem cubic_coefficient (a b : Fin 2) :
    combined a b 10 = if a = 0 ∧ b = 0 then -row13Theta / 4 else 0 := by
  change entry a b (9+1) + 0 = _
  rw [entry_power _ _ ⟨9, by decide⟩, row13_powers_eq, add_zero]
  rfl

end

end Paley.Higher.SignedLines
