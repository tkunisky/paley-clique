/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row15OuterBlocks

import Mathlib.Tactic

/-!
Strict positivity of the two outer tests, including the endpoints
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

set_option maxHeartbeats 4000000 in
-- Normalize the entries over the common denominator.
private theorem inner_cross (s : ℝ) :
    ∀ i : Fin 4, ∀ j : Fin 2, low innerDen innerCheb s i (4 + j.val) =
      (R * (twoCopiesW c15 (2*s))) i j := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [low, innerDen, innerCheb, innerCheb0, innerCheb1, innerCheb2, Matrix.mul_apply,
      Fin.sum_univ_four, R, scaled, RNum, den, Degree8.readTable, twoCopiesW, c15, centerC] <;> ring

set_option maxHeartbeats 4000000 in
-- Normalize the entries over the common denominator.
private theorem inner_bottom (s : ℝ) :
    ∀ i : Fin 2, ∀ j : Fin 2, low innerDen innerCheb s (4 + i.val) (4 + j.val) =
      ((twoCopiesW c15 (2*s))ᵀ * (R - H) * (twoCopiesW c15 (2*s)) + k15 (2*s)) i j := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [low, innerDen, innerCheb, innerCheb0, innerCheb1, innerCheb2, Matrix.mul_apply,
      Fin.sum_univ_four, R, scaled, RNum, den, Degree8.readTable, twoCopiesW, c15, centerC,
      H, HNum, ANum, BNum, CNum, UNum, a15, PairCert.Row15.ext, x15, xcoef,
      k15, p15, twoCopiesK, twoCopiesKScalar, am, dm, MNum, α15, α, θ15, theta,
      pen15, pen, u15, ucoef, v15, vcoef, a₀, b₁, N, NNum, γ15, shiftG] <;> ring

theorem interior_posDef (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (interior s).PosDef := by
  rw [interior, ← bordered inner_pattern s _ _ (inner_cross s) (inner_bottom s)]
  exact (Inner.positive hs).submatrix flat.injective

set_option maxHeartbeats 4000000 in
-- Normalize the entries over the common denominator.
private theorem outer_cross (s : ℝ) :
    ∀ i : Fin 4, ∀ j : Fin 2, low outerDen outerCheb s i (4 + j.val) =
      (R * (twoCopiesY)) i j := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [low, outerDen, outerCheb, outerCheb0, outerCheb1, outerCheb2, Matrix.mul_apply,
      Fin.sum_univ_four, R, scaled, RNum, den, Degree8.readTable, twoCopiesY]

set_option maxHeartbeats 4000000 in
-- Normalize the entries over the common denominator.
private theorem outer_bottom (s : ℝ) :
    ∀ i : Fin 2, ∀ j : Fin 2, low outerDen outerCheb s (4 + i.val) (4 + j.val) =
      ((twoCopiesY)ᵀ * (R - H) * (twoCopiesY) + -b15 (2*s)) i j := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [low, outerDen, outerCheb, outerCheb0, outerCheb1, outerCheb2, Matrix.mul_apply,
      Fin.sum_univ_four, R, scaled, RNum, den, Degree8.readTable, twoCopiesY,
      H, HNum, ANum, BNum, CNum, UNum, a15, PairCert.Row15.ext, x15, xcoef, b15,
      twoCopiesB, β15, β]
  ring

theorem exterior_posDef (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (exterior s).PosDef := by
  rw [exterior, ← bordered outer_pattern s _ _ (outer_cross s) (outer_bottom s)]
  exact (Outer.positive hs).submatrix flat.injective

theorem V_posDef (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) : (V s).PosDef :=
  (exterior_posDef s hs).submatrix Sum.inl_injective

end

end Paley.Higher.ResidualTree
