/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row15OuterParameters

import Mathlib.Tactic

/-!
# Identifying the outer polynomial by its three blocks

The leading block carries all twelve frequencies. The remaining blocks have
degree at most two and are recovered from their first three coefficients.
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

open PairCert.Row15 Finset

open Matrix

abbrev Pattern (q : ℤ) (P : ℕ → Table) :=
  0 < q ∧
  (∀ k : Fin 13, ∀ i j : Fin 4, P k i j * den = coeffNum k i j * q) ∧
  (∀ k : Fin 13, ∀ i j : Fin 6, P k i j = P k j i) ∧
  (∀ k : Fin 10, ∀ i : Fin 6, ∀ j : Fin 2, P (3 + k.val) i (4 + j.val) = 0)

theorem inner_pattern : Pattern innerDen innerCheb := by unfold Pattern; decide +kernel
theorem outer_pattern : Pattern outerDen outerCheb := by unfold Pattern; decide +kernel

def flat : Fin 4 ⊕ Fin 2 ≃ Fin 6 := finSumFinEquiv

def low (q : ℤ) (P : ℕ → Table) (s : ℝ) (i j : ℕ) : ℝ :=
  ((P 0 i j : ℝ) + s * P 1 i j + (2*s*s-1) * P 2 i j) / q

variable {q : ℤ} {P : ℕ → Table}

theorem head_entry (h : Pattern q P) (s : ℝ) (i j : Fin 4) :
    PairCert.poly 6 12 q P s (flat (.inl i)) (flat (.inl j)) = V s i j := by
  simp only [PairCert.poly, V, chebEval, Matrix.sum_apply, Matrix.smul_apply, scaled, of_apply,
    smul_eq_mul]
  refine sum_congr rfl fun k _ => congrArg (chebHalf k (2*s) * ·) ?_
  change (P k i j : ℝ) / q = (coeffNum k i j : ℝ) / den
  apply (div_eq_div_iff (by exact_mod_cast h.1.ne') (by exact_mod_cast
    (show den ≠ 0 by decide +kernel))).mpr
  exact_mod_cast h.2.1 k i j

theorem low_entry (h : Pattern q P) (s : ℝ) (i : Fin 6) (j : Fin 2) :
    PairCert.poly 6 12 q P s i (flat (.inr j)) = low q P s i (4 + j.val) := by
  have e : (flat (.inr j)).val = 4 + j.val := rfl
  simp only [PairCert.poly, chebEval, Matrix.sum_apply, Matrix.smul_apply, scaled, of_apply,
    smul_eq_mul, e]
  rw [Fin.sum_univ_eq_sum_range
    (fun k => chebHalf k (2*s) * ((P k i (4 + j.val) : ℝ) / q)),
    show 12 + 1 = 3 + 10 by rfl, sum_range_add]
  have hh (k : Fin 10) := h.2.2.2 k i j
  rw [sum_range (n := 10)]
  simp only [hh, Int.cast_zero, zero_div, mul_zero, sum_const_zero, add_zero]
  norm_num [sum_range_succ, chebHalf, low]
  ring

theorem bordered (h : Pattern q P) (s : ℝ) (J : Matrix (Fin 4) (Fin 2) ℝ)
    (K : Square 2) (hx : ∀ i : Fin 4, ∀ j : Fin 2, low q P s i (4 + j.val) = (R * J) i j)
    (hy : ∀ i j : Fin 2, low q P s (4 + i.val) (4 + j.val) =
      (Jᵀ * (R - H) * J + K) i j) :
    (PairCert.poly 6 12 q P s).submatrix flat flat = twoCopiesOuter (V s) R H J K := by
  have hr : (R * J)ᵀ = Jᵀ * R := by
    rw [transpose_mul, (isHermitian_iff_isSymm.mp R_posDef.isHermitian).eq]
  have hs (i j : Fin 6) : PairCert.poly 6 12 q P s i j = PairCert.poly 6 12 q P s j i := by
    simp only [PairCert.poly, chebEval, Matrix.sum_apply, Matrix.smul_apply, scaled, of_apply,
      h.2.2.1 _ i j]
  ext (i|i) (j|j)
  · exact head_entry h s _ _
  · exact (low_entry h s _ _).trans (hx i j)
  · rw [submatrix_apply, hs, low_entry h, twoCopiesOuter, fromBlocks_apply₂₁, ← hr,
      transpose_apply]
    exact hx j i
  · exact (low_entry h s _ _).trans (hy i j)

end

end Paley.Higher.ResidualTree
