/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.RadialInjection
import all Paley.Arithmetic.LocalMonodromyCones
import all Paley.Arithmetic.MonodromyDescent
import all Paley.Arithmetic.StabilizerStripping
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import Mathlib.Tactic

/-!
Descent of divisibility from the balanced image. The only possible loss divides the length.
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

theorem scaled_dvd (hz : z (.block 1 0 0) = 0)
    (hw : ∀ w, M ∣ weights z w) (h : ∀ x, M ∣ (body d x).eval z)
    (x : Atom) : M ∣ d * z x := by
  cases x with
  | defect => exact h .defect
  | block i c n =>
    by_cases hi : i = 1
    · subst i
      by_cases he : d % 2 = 0
      · fin_cases c
        · cases n with
          | zero => simp [hz]
          | succ n => simpa [body, he, flipSector, shorten] using h (.block 1 1 n)
        · simpa [body, he, flipSector, shorten] using h (.block 1 0 (n + 1))
        · simpa [body, he, flipSector, shorten] using h (.block 1 2 n)
      by_cases hc : c = 0 <;> simpa [body, he, hc, shorten] using h (.block 1 c n)
    by_cases hc : c = 0
    · subst c
      apply dvd_mul_of_dvd_right
      rcases (show i = 0 ∨ i = 2 by omega) with rfl | rfl
      · rw [← left_weight z]; apply hw
      rw [← right_weight z]; apply hw
    simpa [body, hi, hc] using h (.block i c n)

theorem descent (hd : 1 ≤ d) (hs : OneSide b y)
    (h : ∀ r : MonodromyRecord, Balanced r → M ∣ r.eval (pull d y))
    (hr : Balanced r) : M ∣ d * r.eval y := by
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
  have hf := scaled_dvd hz hw (body_dvd hz he hw)
  rw [← eval_balancedTest_of_balanced hr, mul_comm, ← Arithmetic.mul_eval]
  apply AppendixAAdmissible.eval_dvd_of_atom_dvd
  intro x
  rw [mul_comm]
  exact hf x

theorem preserve (hd : 1 ≤ d) (hs : OneSide b y) (hr : Balanced r) (hn : r.eval y ≠ 0) :
    ∃ s : MonodromyRecord, Balanced s ∧ s.eval (pull d y) ≠ 0 := by
  by_contra! h
  have he := descent (M := 0) hd hs (by simpa using h) hr
  exact mul_ne_zero (by positivity) hn (zero_dvd_iff.mp he)

theorem gap {k m e : ℕ} (hd : 1 ≤ d) (hs : OneSide b y)
    (hr : Balanced r) (hn : ¬ (2 : ℤ) ^ k ∣ r.eval y)
    (he : d = 2 ^ m * e) (ho : e % 2 = 1) :
    ∃ s : MonodromyRecord, Balanced s ∧ ¬ (2 : ℤ) ^ (m + k) ∣ s.eval (pull d y) := by
  by_contra! h
  have hp := descent hd hs h hr
  rw [he, pow_add] at hp
  push_cast at hp
  rw [mul_assoc, mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ m ≠ 0)] at hp
  exact hn (AppendixAAdmissible.pow_two_dvd_of_mul_odd ho hp)

end

end Paley.Arithmetic.MellinBlocks.Radial
