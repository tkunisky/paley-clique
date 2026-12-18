/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.SquareAxisRank
public import Paley.Arithmetic.RadialSupplement
import all Paley.Arithmetic.LocalMonodromyCones
import all Paley.Arithmetic.MonodromyDescent
import all Paley.Arithmetic.StabilizerStripping
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import Mathlib.Tactic

/-!
Centered squares preserve linear tests in sector two.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks.SquareAxis

open MonodromyRecord Finset
open Radial (grid grid_zero)

noncomputable section

open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping
open AppendixAUnified AppendixAPreparation
open AppendixAWeil AppendixAWeil.QuadraticVariation

variable {r s : MonodromyRecord}

theorem other {y : Test} (hy : LengthOnly y) (d : ℕ) : LengthOnly (pull d y) := by
  intro i n
  fin_cases i <;> simp [pull, ray, rk, raw, body, hy.tensor, hy 0 n, hy 2 n, rankTest, parabolic,
    evenSign, heads, extra, tensor_rank_self, tensor_rank_ne] <;> ring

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
    by_cases hi : i = 1
    · subst i
      simp only [body, ite_true, supplement_tensor]
      fin_cases c <;> norm_num [supplement]
      ring
    by_cases hc : c = 0 <;> simp [body, hi, hc, hg, supplement]
    split <;> ring

end

end Paley.Arithmetic.MellinBlocks.SquareAxis
