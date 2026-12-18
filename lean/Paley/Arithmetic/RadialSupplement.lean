/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.RadialCosine
import all Paley.Arithmetic.LocalMonodromyCones
import all Paley.Arithmetic.MonodromyDescent
import all Paley.Arithmetic.StabilizerStripping
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import Mathlib.Tactic

/-!
Pullback preserves linear coefficients on the third sector.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks.Radial

open MonodromyRecord Finset

noncomputable section

open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping
open AppendixAUnified AppendixAPreparation
open AppendixAWeil AppendixAWeil.QuadraticVariation

variable {r s : MonodromyRecord}

theorem other_body (d : ℕ) (i : Fin 3) (n : ℕ) :
    body d (.block i 2 n) = (d : ℤ) • unit (.block i 2 n) := by
  have h : (if d % 2 = 0 then flipSector 2 else 2) = 2 := by split <;> rfl
  fin_cases i <;> simp [body, h, shorten]

theorem other {y : Test} (hy : LengthOnly y) (d : ℕ) : LengthOnly (pull d y) := by
  intro i n
  simp only [pull, ray, rk, raw, eval_add, eval_scale, eval_unit, other_body, hy i n]
  simp [rankTest, parabolic, evenSign, heads, extra]
  split_ifs <;> ring

theorem grid_zero (w : ℤ) (d : ℕ) {y : Test} (h : ∀ i n, i ≠ 1 → y (.block i 0 n) = 0) :
    (grid d w).eval y = 0 := by
  rw [grid, Arithmetic.eval_series]
  apply sum_eq_zero
  intro j _
  unfold weightBlock
  split <;> cases (w + 6 * j - 3 * (d - 1 : ℤ)).natAbs <;>
    simp [shorten, h 0 _ (by decide), h 2 _ (by decide)]

theorem supp (a : Fin 3 → ℤ) (d : ℕ) :
    pull d (supplement a) = supplement (fun i ↦ d * a i) := by
  funext x
  have h : (supplement a) (.block 1 0 0) = 0 := by simp [supplement]
  have hg (w : ℤ) : (grid d w).eval (supplement a) = 0 :=
    grid_zero _ _ (by intros; simp [supplement])
  simp only [pull, ray, raw, eval_add, eval_scale, eval_unit, h, hg, mul_zero, add_zero]
  cases x with
  | defect => simp [body, supplement]
  | block i c n =>
    by_cases hc : c = 2
    · subst c
      simp [other_body, supplement]
      ring
    by_cases hi : i = 1
    · subst i
      have hb (b : Fin 3) (hb : b ≠ 2) (k : ℕ) :
          (shorten 1 b k).eval (supplement a) = 0 := by
        cases k <;> simp [shorten, supplement, hb]
      have hn : (if d % 2 = 0 then flipSector c else c) ≠ 2 := by
        fin_cases c <;> split <;> simp_all [flipSector]
      simp [body, hb _ hn, supplement, hc]
    by_cases ht : c = 0 <;> simp [body, hi, ht, hg, supplement, hc]

end

end Paley.Arithmetic.MellinBlocks.Radial
