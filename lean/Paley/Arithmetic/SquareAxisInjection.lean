/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.SquareAxisSine
public import Paley.Arithmetic.RadialInjection
import all Paley.Arithmetic.LocalMonodromyCones
import all Paley.Arithmetic.MonodromyDescent
import all Paley.Arithmetic.StabilizerStripping
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import Mathlib.Tactic

/-!
Divisibility on balanced records forces divisibility on individual weights and tensor blocks.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks.SquareAxis

open MonodromyRecord Finset
open Radial (grid OneSide weights grid_dvd curve)

noncomputable section

open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping
open AppendixAUnified AppendixAPreparation
open AppendixAWeil AppendixAWeil.QuadraticVariation

variable {r s : MonodromyRecord}
variable {d b : ℕ} {M : ℤ} {z y : Test}

theorem center_zero (hz : z (.block 1 0 0) = 0) (d : ℕ) :
    pull d z (.block 1 0 0) = -(grid d 0).eval z := by
  simp [pull, ray, raw, body, hz, parabolic, rankTest, extra, heads, evenSign, tensor, series]

theorem right_zero (hz : z (.block 1 0 0) = 0) (d : ℕ) :
    pull d z (.block 2 0 0) = (grid d 1).eval z - (grid d 0).eval z := by
  simp [pull, ray, raw, body, hz, parabolic, rankTest, extra, heads, evenSign, sub_eq_add_neg]

theorem grid_rel (hz : z (.block 1 0 0) = 0)
    (h : ∀ x, M ∣ balancedTest (pull d z) x) (w : ℤ) :
    M ∣ (grid d w).eval z - (grid d 0).eval z - w * pull d z (.block 2 0 0) := by
  rcases lt_trichotomy w 0 with hn | rfl | hp
  · let n := (-w - 1).toNat
    rw [show w = -((n : ℤ) + 1) by omega]
    specialize h (.block 0 0 n)
    rw [balancedTest, center_zero hz, pull, ray, raw, eval_add, eval_scale, eval_unit, hz,
      body] at h
    convert h using 1
    simp [parabolic, rankTest, extra, heads, evenSign]
    ring
  · simp
  let n := (w - 1).toNat
  rw [show w = (n : ℤ) + 1 by omega]
  specialize h (.block 2 0 n)
  rw [balancedTest, center_zero hz, pull, ray, raw, eval_add, eval_scale, eval_unit, hz,
    body] at h
  convert h using 1
  simp [parabolic, rankTest, extra, heads, evenSign]
  ring

theorem weights_dvd (hd : 1 ≤ d) (hs : OneSide b z)
    (hz : z (.block 1 0 0) = 0) (ho : z (.block 2 0 0) = 0)
    (h : ∀ x, M ∣ balancedTest (pull d z) x) : ∀ w, M ∣ weights z w := by
  apply grid_dvd hd hs ho
  intro w
  have e := grid_rel hz h
  have ht := dvd_sub (dvd_sub (e (w + 2)) (e (w + 1))) (dvd_sub (e (w + 1)) (e w))
  unfold curve
  convert ht using 1
  ring

theorem body_dvd (hz : z (.block 1 0 0) = 0)
    (h : ∀ x, M ∣ balancedTest (pull d z) x)
    (hw : ∀ w, M ∣ weights z w) (x : Atom) : M ∣ (body d x).eval z := by
  have hg (w : ℤ) : M ∣ (grid d w).eval z := by
    rw [grid, Arithmetic.eval_series]
    exact dvd_sum fun j _ ↦ hw _
  specialize h x
  rw [balancedTest, center_zero hz, right_zero hz] at h
  simp only [pull, ray, raw, eval_add, eval_scale, eval_unit, hz, mul_zero, add_zero] at h
  exact (dvd_add_left (dvd_mul_of_dvd_right (hg 0) _)).mp
    ((dvd_add_left (dvd_mul_of_dvd_right (dvd_neg.mpr (hg 0)) _)).mp
      ((dvd_add_left (dvd_mul_of_dvd_right (dvd_sub (hg 1) (hg 0)) _)).mp h))

end

end Paley.Arithmetic.MellinBlocks.SquareAxis
