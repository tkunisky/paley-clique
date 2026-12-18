/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.SquareAxisInjection
public import Paley.Arithmetic.RadialDivisibility
import all Paley.Arithmetic.LocalMonodromyCones
import all Paley.Arithmetic.MonodromyDescent
import all Paley.Arithmetic.StabilizerStripping
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import Mathlib.Tactic

/-!
A modulus dividing every balanced square pullback divides every Mellin pullback too.
At the center the tensor blocks coincide up to sector and indexing. At the ends the
six-step progression already forced divisibility on each individual weight.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks.SquareAxis

open MonodromyRecord Finset
open Radial (OneSide weights oneSide)

noncomputable section

open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping
open AppendixAUnified AppendixAPreparation
open AppendixAWeil AppendixAWeil.QuadraticVariation

variable {r s : MonodromyRecord}
variable {d b : ℕ} {M : ℤ} {z y : Test}

theorem to_mellin (hz : z (.block 1 0 0) = 0)
    (hw : ∀ w, M ∣ weights z w) (h : ∀ x, M ∣ (body d x).eval z)
    (x : Atom) : M ∣ mellinPullback d z x := by
  have hp (w : ℤ) : M ∣ (progression d w).eval z := by
    rw [progression, Arithmetic.eval_series]
    exact dvd_sum fun _ _ ↦ hw _
  simp only [mellinPullback, mellinRay, rawMellin, eval_add, eval_scale, eval_unit,
    hz, mul_zero, add_zero]
  refine dvd_add ?_ (dvd_mul_of_dvd_right (hp 0) _)
  cases x with
  | defect => exact h .defect
  | block i c n =>
    by_cases hi : i = 1
    · subst i
      by_cases he : d % 2 = 0
      · fin_cases c
        · cases n with
          | zero => simp [mellinLocal, he, tensor, series]
          | succ n => simpa [mellinLocal, he, flipSector, body] using h (.block 1 1 n)
        · simpa [mellinLocal, he, flipSector, body] using h (.block 1 0 (n + 1))
        · simpa [mellinLocal, he, flipSector, body] using h (.block 1 2 n)
      simpa [mellinLocal, he, body] using h (.block 1 c n)
    by_cases hc : c = 0
    · rw [mellinLocal, ite_eq_right hi, ite_eq_left hc]
      apply hp
    simpa [mellinLocal, body, hi, hc] using h (.block i c n)

theorem descent (hd : 1 ≤ d) (hs : OneSide b y)
    (h : ∀ r : MonodromyRecord, Balanced r → M ∣ r.eval (pull d y))
    (hr : Balanced r) : M ∣ r.eval (mellinPullback d y) := by
  let z := balancedTest y
  have hz : z (.block 1 0 0) = 0 := by simp [z, balancedTest, rankTest]
  have ho : z (.block 2 0 0) = 0 := by simp [z, balancedTest, rankTest]
  have he : ∀ x, M ∣ balancedTest (pull d z) x := by
    apply AppendixAAdmissible.dvd_balancedTest_of_balanced_dvd
    intro u hu
    rw [← eval_op, show z = balancedTest y from rfl,
      eval_balancedTest_of_balanced (balanced u hu d)]
    exact h u hu
  have hw := weights_dvd hd hs.balance hz ho he
  change M ∣ (opMellin r d).eval y
  rw [← eval_balancedTest_of_balanced (balanced_mellin r hr d)]
  exact AppendixAAdmissible.eval_dvd_of_atom_dvd (to_mellin hz hw (body_dvd hz he hw)) r

theorem lift_gap (hd : 1 ≤ d) (hs : OneSide b y)
    (h : ∃ r : MonodromyRecord, Balanced r ∧ ¬ M ∣ r.eval (mellinPullback d y)) :
    ∃ r : MonodromyRecord, Balanced r ∧ ¬ M ∣ r.eval (pull d y) := by
  obtain ⟨r, hr, hn⟩ := h
  by_contra! hg
  exact hn (descent hd hs hg hr)

theorem preserve (hd : 1 ≤ d) (hy : OscillatoryOrAffineTail b y) :
    ∃ r : MonodromyRecord, Balanced r ∧ r.eval (pull d y) ≠ 0 := by
  simpa using lift_gap (M := 0) hd (oneSide hy)
    (by simpa using (mellinPullback_nonvanishing_oscOrAffine hd hy).2)

end

end Paley.Arithmetic.MellinBlocks.SquareAxis
