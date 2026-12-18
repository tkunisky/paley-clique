/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.SquareAxisDivisibility
public import Paley.Arithmetic.RadialOscillations
import all Paley.Arithmetic.LocalMonodromyCones
import all Paley.Arithmetic.MonodromyDescent
import all Paley.Arithmetic.StabilizerStripping
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import Mathlib.Tactic

/-!
Transfer the period-four part of a test through a square block.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks.SquareAxis

open MonodromyRecord Finset
open Radial (zig duet signAt duet_grid)

noncomputable section

open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping
open AppendixAUnified AppendixAPreparation
open AppendixAWeil AppendixAWeil.QuadraticVariation

variable {r s : MonodromyRecord}
variable {d b : ℕ} {M : ℤ} {z y : Test}

def factor (d : ℕ) (i c : Fin 3) : ℤ := if i = 1 ∨ c = 0 then zig d else d

def waveIn (d : ℕ) (i c : Fin 3) (a t : ℤ) :=
  duet i c (factor d i c * a) (factor d i c * t)

private theorem center_shift (c j : Fin 3) (w : ℤ) (n : ℕ) (hn : d ≤ n) :
    (body d (.block 1 j n)).eval (oscShiftTest 1 c w) =
      zig d * oscShiftTest 1 c w (.block 1 j n) := by
  by_cases hj : j = c
  · subst j
    have hm : min (if c = 0 then n else n + 1) d = d := by split <;> omega
    simp only [body, ite_true, tensor, Arithmetic.eval_series, hm, eval_unit,
      oscShiftTest, and_self]
    have hsum : (∑ r ∈ range d, osc ((((if c = 0 then n else n + 1) - d +
          (d - (if c = 0 then n else n + 1)) + 2 * r + (if c = 0 then 1 else 0) : ℕ) : ℤ) + w)) =
        ∑ r ∈ range d, osc ((n + w) + 1 - (d : ℤ) + 2 * r) := by
      apply sum_congr rfl
      intro r _
      congr 1
      split <;> omega
    rw [hsum, zig]
    split
    · set m := d / 2
      have h : d = 2 * m := by omega
      rw [zero_mul, h]
      exact osc_symmetric_sum_even _ _
    set m := d / 2
    have h : d = 2 * m + 1 := by omega
    rw [pow_mul, show (-1 : ℤ) ^ 3 = -1 by decide, h]
    exact osc_symmetric_sum_odd _ _
  simp [body, tensor, Arithmetic.eval_series, oscShiftTest, hj]

theorem body_one (c j : Fin 3) (a t : ℤ) (n : ℕ) (hn : d ≤ n) :
    (body d (.block 1 j n)).eval (duet 1 c a t) = waveIn d 1 c a t (.block 1 j n) := by
  unfold waveIn duet
  rw [MonodromyRecord.linear, oscSinTest_eq_oscShiftTest, oscCosTest_eq_oscShiftTest,
    center_shift _ _ _ _ hn, center_shift _ _ _ _ hn, factor, ite_eq_left (Or.inl rfl)]
  ring

theorem body_duet (l c i j : Fin 3) (a t : ℤ) (n : ℕ) (hn : 1 + 3 * d ≤ n) :
    (body d (.block i j n)).eval (duet l c a t) =
      waveIn d l c a t (.block i j n) := by
  by_cases hi : i = 1
  · subst i
    by_cases hl : l = 1
    · subst l
      exact body_one _ _ _ _ _ (by omega)
    rw [body, ite_eq_left rfl, tensor_zero (by
      intro c n; simp [duet, oscSinTest, oscCosTest, Ne.symm hl])]
    simp [waveIn, duet, oscSinTest, oscCosTest, Ne.symm hl]
  by_cases hj : j = 0
  · subst j
    have h : (if i = 0 then -((n : ℤ) + 1) else (n : ℤ) + 1) = signAt i * (n + 1) := by
      unfold signAt; split <;> simp
    rw [body, ite_eq_right hi, ite_eq_left rfl, h, duet_grid _ _ _ _ _ hi _ (by omega)]
    by_cases hl : i = l
    · subst l
      by_cases hc : c = 0 <;> simp [waveIn, duet, factor,
        oscSinTest, oscCosTest, hi, hc, Ne.symm]
      ring
    simp [waveIn, duet, oscSinTest, oscCosTest, hl]
  rw [body, ite_eq_right hi, ite_eq_right hj, eval_scale, eval_unit]
  by_cases hl : i = l
  · subst l
    by_cases hc : j = c
    · subst c
      simp [waveIn, duet, factor, oscSinTest, oscCosTest, hi, hj]
      ring
    simp [waveIn, duet, hc, oscSinTest, oscCosTest]
  simp [waveIn, duet, oscSinTest, oscCosTest, hl]

end

end Paley.Arithmetic.MellinBlocks.SquareAxis
