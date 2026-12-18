/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.PairWaveShift

import Mathlib.Tactic

/-!
# The entries of the signed pencil

Separate the three inputs from the two vectors used to complete the square.
The second multiplier in the leading block may include a constant correction.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.PairCert

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree Paley.Tree.Cholesky SignedLines Finset
open scoped RealInnerProductSpace

noncomputable section

variable (ho : Rows6To23.OpenWordCancellationStmt)

abbrev Mat (R : Type) (n : ℕ) := Matrix (Fin n) (Fin n) R

variable {R : Type} [CommRing R]

def extra (g : ℕ → R) (γ : R) (k : ℕ) := g k + delta 0 k γ

def slab (C : Mat R 3) (M : Mat R 2) (e f g u : R) : Mat R 5 :=
  !![C 0 0 + e, C 0 1 - f, C 0 2 - 2 * u, f, g;
    C 1 0 - f, C 1 1, C 1 2, 0, 0;
    C 2 0 - 2 * u, C 2 1, C 2 2, 0, 0;
    f, 0, 0, M 0 0, M 0 1;
    g, 0, 0, M 1 0, M 1 1]

def side (m : ℕ) (c : R) (C : ℕ → Mat R 3) (M : Mat R 2)
    (f g : ℕ → R) (γ : R) (k : ℕ) : Mat R 5 :=
  slab (if k < m then C k else 0) (if k = 0 then M else 0)
    (timesShift m c (extra g γ) k) (cut m f k) (cut m g k) (cut m (extra g γ) k)

variable {ho}

def pack (x : Vec ho 3) (y : Vec ho 2) : Vec ho 5 :=
  ![x 0, x 1, x 2, y 0, y 1]

theorem slab_eval (C : Square 3) (M : Square 2) (e f g u : ℝ) {P : Op ho}
    (hs : ∀ x y, ⟪x, P y⟫ = ⟪y, P x⟫) (x : Vec ho 3) (y : Vec ho 2) :
    evalForm ho (slab C M e f g u) P (pack x y) =
      evalForm ho C P x + evalForm ho M P y + e * ⟪x 0, P (x 0)⟫ -
        2 * (f * ⟪x 1, P (x 0)⟫) - 4 * (u * ⟪x 2, P (x 0)⟫) +
        2 * (f * ⟪y 0, P (x 0)⟫) + 2 * (g * ⟪y 1, P (x 0)⟫) := by
  simp only [evalForm, slab, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_fin_one, pack, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    univ_unique, Fin.default_eq_zero, sum_const, card_singleton, one_smul, zero_mul, add_zero,
    zero_add, smul_add, Fin.succ_zero_eq_one, sum_singleton, Fin.succ_one_eq_two]
  rw [hs (x 0) (x 1), hs (x 0) (x 2), hs (x 0) (y 0), hs (x 0) (y 1)]
  ring

variable (ho)

def weighted (m : ℕ) (a : Axis) (C : ℕ → Square 3) (L : Op ho) (x : Vec ho 3) :=
  ∑ k : Fin m, evalForm ho (C k) (L * mode ho a k) x

theorem weighted_pad (m : ℕ) (a : Axis) (C : ℕ → Square 3) (L : Op ho) (x : Vec ho 3) :
    ∑ k : Fin (m + 2), evalForm ho (if k.val < m then C k else 0) (L * mode ho a k) x =
      weighted ho m a C L x := by
  let v := fun k => evalForm ho (C k) (L * mode ho a k) x
  change _ = ∑ k : Fin m, v k
  rw [Fin.sum_univ_eq_sum_range
      (f := fun k => evalForm ho (if k < m then C k else 0) (L * mode ho a k) x),
    Fin.sum_univ_eq_sum_range (f := v), sum_range_succ, sum_range_succ]
  have he (P : Op ho) : evalForm ho 0 P x = 0 := by simp [evalForm]
  simp only [Nat.lt_irrefl, Nat.not_succ_lt_self, ↓reduceIte, he, add_zero]
  exact sum_congr rfl fun k hk => by rw [ite_eq_left (mem_range.mp hk)]

theorem metric_sum (m : ℕ) (a : Axis) (M : Square 2) (L : Op ho) (y : Vec ho 2) :
    ∑ k : Fin (m + 2), evalForm ho (if k.val = 0 then M else 0) (L * mode ho a k) y =
      evalForm ho M L y := by
  rw [sum_eq_single_of_mem 0 (mem_univ _)]
  · simp only [Fin.val_zero, ↓reduceIte, mode_zero, mul_one]
  · intro k _ hk
    rw [ite_eq_right (show k.val ≠ 0 from fun e => hk (Fin.ext e))]
    simp [evalForm]

def sideValue (m : ℕ) (a : Axis) (L : Op ho) (v : ℕ → ℝ) (x : Space ho) :=
  L ((combo v m).lineOp ho a x)

theorem side_eval (m : ℕ) (c : ℝ) (a : Axis) {L : Op ho} (hc : Commute L (lineAdj ho a))
    (hs : SymOp L) (C : ℕ → Square 3) (M : Square 2) (f g : ℕ → ℝ) (γ : ℝ)
    (x : Vec ho 3) (y : Vec ho 2) :
    lineSeries ho a (d := m + 1) (fun k => side m c C M f g γ k) L (pack x y) =
      weighted ho m a C L x + evalForm ho M L y +
      2 * (⟪lineAdj ho a (x 0), sideValue ho m a L (extra g γ) (x 0)⟫ +
        c * ⟪x 0, sideValue ho m a L (extra g γ) (x 0)⟫) -
      2 * ⟪x 1, sideValue ho m a L f (x 0)⟫ -
      4 * ⟪x 2, sideValue ho m a L (extra g γ) (x 0)⟫ +
      2 * ⟪y 0, sideValue ho m a L f (x 0)⟫ +
      2 * ⟪y 1, sideValue ho m a L g (x 0)⟫ := by
  change (∑ k : Fin (m + 2), evalForm ho (side m c C M f g γ k)
    (L * mode ho a k) (pack x y)) = _
  simp only [side, slab_eval _ _ _ _ _ _ (mode_pair ho hc hs _), ← scalar.eq_def,
    sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum]
  rw [weighted_pad, metric_sum, scalar_shift ho a hc]
  simp only [cut_sum, scalar_sum, sideValue]

end

end Paley.Higher.PairCert
