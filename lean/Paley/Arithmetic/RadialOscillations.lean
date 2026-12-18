/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.RadialAlternating
import all Paley.Arithmetic.LocalMonodromyCones
import all Paley.Arithmetic.MonodromyDescent
import all Paley.Arithmetic.StabilizerStripping
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import Mathlib.Tactic

/-!
Effects of the central change of length and of the endpoint grids on a pair of amplitudes.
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
variable {d b : ℕ} {M : ℤ} {z y : Test}

def partner (d : ℕ) (i c : Fin 3) := if i = 1 ∧ d % 2 = 0 then flipSector c else c

def factor (d : ℕ) (i c : Fin 3) : ℤ := if i ≠ 1 ∧ c = 0 then zig d else d

def sine (d : ℕ) (i c : Fin 3) (a t : ℤ) :=
  factor d i c *
    (if i = 1 ∧ d % 2 = 0 then (if c = 0 then -t else if c = 1 then t else a) else a)

def cosine (d : ℕ) (i c : Fin 3) (a t : ℤ) :=
  factor d i c *
    (if i = 1 ∧ d % 2 = 0 then (if c = 0 then a else if c = 1 then -a else t) else t)

def waveIn (d : ℕ) (i c : Fin 3) (a t : ℤ) :=
  duet i (partner d i c) (sine d i c a t) (cosine d i c a t)

theorem body_one (c j : Fin 3) (a t : ℤ) (n : ℕ) (hn : 1 ≤ n) :
    (body d (.block 1 j n)).eval (duet 1 c a t) = waveIn d 1 c a t (.block 1 j n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have e : osc ((n : ℤ) + 1 + 2) = -osc (n + 1) := osc_add_two _
  have f : osc ((n : ℤ) + 2 + 2) = -osc (n + 2) := osc_add_two _
  have g : osc ((n : ℤ) + 2 + 1) = -osc (n + 1) := by
    rw [show (n : ℤ) + 2 + 1 = n + 1 + 2 by ring, e]
  by_cases h : d % 2 = 0 <;> fin_cases j <;> fin_cases c <;>
    simp [body, waveIn, duet, partner, sine, cosine, factor, h, flipSector, shorten,
      oscSinTest, oscCosTest, e, f, g, show (n : ℤ) + 1 + 1 = n + 2 by ring] <;> ring1

theorem body_duet (l c i j : Fin 3) (a t : ℤ) (n : ℕ) (hn : 1 + 3 * d ≤ n) :
    (body d (.block i j n)).eval (duet l c a t) =
      waveIn d l c a t (.block i j n) := by
  by_cases hi : i = 1
  · subst i
    by_cases hl : l = 1
    · subst l
      exact body_one _ _ _ _ _ (by omega)
    rw [body, ite_eq_left rfl, eval_scale, short_zero (by
      intro c n; simp [duet, oscSinTest, oscCosTest, Ne.symm hl])]
    simp [waveIn, duet, oscSinTest, oscCosTest, Ne.symm hl]
  by_cases hj : j = 0
  · subst j
    have h : (if i = 0 then -((n : ℤ) + 1) else (n : ℤ) + 1) = signAt i * (n + 1) := by
      unfold signAt; split <;> simp
    rw [body, ite_eq_right hi, ite_eq_left rfl, h, duet_grid _ _ _ _ _ hi _ (by omega)]
    by_cases hl : i = l
    · subst l
      by_cases hc : c = 0 <;> simp [waveIn, duet, partner, sine, cosine, factor,
        oscSinTest, oscCosTest, hi, hc, Ne.symm]
      ring
    simp [waveIn, duet, oscSinTest, oscCosTest, hl]
  rw [body, ite_eq_right hi, ite_eq_right hj, eval_scale, eval_unit]
  by_cases hl : i = l
  · subst l
    by_cases hc : j = c
    · subst c
      simp [waveIn, duet, partner, sine, cosine, factor, oscSinTest, oscCosTest, hi, hj]
      ring
    simp [waveIn, duet, partner, hi, hc, oscSinTest, oscCosTest]
  simp [waveIn, duet, oscSinTest, oscCosTest, hl]

end

end Paley.Arithmetic.MellinBlocks.Radial
