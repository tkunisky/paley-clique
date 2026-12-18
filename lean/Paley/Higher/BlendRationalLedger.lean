/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisProductResiduals
public import Paley.Higher.SixAxisRule
public import Paley.Higher.SixAxisLines
public import Paley.Higher.FourAxisRationalCost

import Mathlib.Tactic

/-!
Match the common charge to one integer polynomial by comparing the scalar entries.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.FourAxis.BlendRule

open Matrix Finset Paley.Tree Paley.Tree.Cholesky
open WideCert (Matches lift_matches realMat poly Spec chain)
open WideCert.Spec (real_leading real_coupling real_charge)

noncomputable section

open ProductRule (scale ledger nodes common Grid)

def grid : Grid where
  rule := four
  node := loc ℝ
  frac := fraction
  fractions := fractions
  combination := combination
  swapped := swapped
  mass_rev := by intro i; fin_cases i <;> rfl
  loc_rev := by intro i; fin_cases i <;> norm_num [loc, Fin.rev]
  lo := rfl
  hi := rfl
  along := fun ho _ _ => blendLine_commutes ho

def rationalLedger (M : Fin 4 → PairCert.Mat ℚ 12) (T : PairCert.Mat ℚ 12) :
    PairCert.Mat ℚ 48 :=
  of fun i j =>
    let a := (finProdFinEquiv (m := 4) (n := 12)).symm i
    let b := (finProdFinEquiv (m := 4) (n := 12)).symm j
    (if a.1 = b.1 then scale ℚ a.1 ^ 2 / mass ℚ a.1 * M a.1 a.2 b.2 else 0) -
      scale ℚ a.1 * scale ℚ b.1 * T a.2 b.2

theorem real_mass (i : Fin 4) : (mass ℚ i : ℝ) = four.w i := by
  fin_cases i <;> simp [four, mass]

theorem real_scale (i : Fin 4) : (scale ℚ i : ℝ) = scale ℝ i := by
  fin_cases i <;> simp [scale]

theorem real_loc (i : Fin 4) : (loc ℚ i : ℝ) = loc ℝ i := by
  fin_cases i <;> simp [loc]

theorem lift_ledger (M : Fin 4 → PairCert.Mat ℚ 12) (T : PairCert.Mat ℚ 12) :
    realMat (rationalLedger M T) =
      ledger four.w (scale ℝ) (fun i => realMat (M i)) (realMat T) := by
  ext i j
  simp only [realMat, rationalLedger, ledger, nodes, common, Matrix.map_apply, Matrix.sub_apply,
    of_apply, Rat.cast_sub, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_zero, Rat.cast_mul,
    Rat.cast_div, Rat.cast_pow, real_scale, real_mass]

theorem sum_ledger {d : ℕ} (M : Fin 4 → Fin (d + 1) → Square 12) (T : Fin (d + 1) → Square 12)
    (s : ℝ) :
    chebEval d (fun k => ledger four.w (scale ℝ) (fun i => M i k) (T k)) s =
      ledger four.w (scale ℝ) (fun i => chebEval d (M i) s) (chebEval d T s) := by
  ext i j
  simp only [chebEval, Matrix.sum_apply, Matrix.smul_apply, ledger, nodes, common, of_apply,
    Matrix.sub_apply, smul_eq_mul]
  split <;> simp only [mul_sub, mul_zero, sum_sub_distrib, mul_sum, mul_left_comm, sum_const_zero]

theorem ledger_poly {m : ℕ} {q : ℤ} {w : Spec ℚ} {D : ℕ → Table}
    {M : Fin 4 → ℕ → PairCert.Mat ℚ 12}
    (h : ∀ k : Fin (m+2), ∀ i j : Fin 48,
      rationalLedger (fun b => M b k) (w.charge m k) i j = (D k i j : ℚ) / q)
    (s : ℝ) :
    poly 48 (m+1) q D s =
      ledger four.w (scale ℝ)
        (fun i => chebEval (m+1) (fun k => realMat (M i k)) s)
        (chebEval (m+1) (fun k => w.real.charge m k) s) := by
  rw [← sum_ledger]
  unfold poly
  congr 1
  funext k
  rw [real_charge, ← lift_ledger]
  ext i j
  simp only [realMat, Matrix.map_apply, h, Rat.cast_div, Rat.cast_intCast, scaled, of_apply]

end

end Paley.Higher.FourAxis.BlendRule
