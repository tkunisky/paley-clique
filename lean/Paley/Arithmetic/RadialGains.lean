/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.RadialActive
import all Paley.Arithmetic.LocalMonodromyCones
import all Paley.Arithmetic.MonodromyDescent
import Mathlib.Tactic

/-!
Integer certificates for affine tests and strict growth outside the radial stabilizer.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks.Radial

open MonodromyRecord Finset

noncomputable section

variable {r : MonodromyRecord} {y : Test} {b : ℕ}

def verify (b : ℕ) (w : Weights) (y : Test) :=
  checkTest (fun x ↦ baseTest w x + (penalty (w.guards.getD 0 []) x + y x)) (max 1 b)

theorem sound {w : Weights} (hr : Cofactor r) (hy : Tail b y)
    (h : verify b w y = true) : (w.strict : ℤ) ≤ r.eval y := by
  have ht : Tail (max 1 b) (baseTest w) :=
    ((((tail_rank _).sub (tail_rank _)).mul _).add
      (((tail_rank _).sub (tail_rank _)).mul _)).sub (tail_extra.mul _)
  have hs := ht.add (((Arithmetic.tail_penalty (w.guards.getD 0 [])).mono
    (le_max_left 1 b)).add (hy.mono (le_max_right 1 b)))
  have g := eval_nonneg hr.1 (checkTest_sound hs h)
  have hb : r.eval (baseTest w) = -(r.eval extra * w.strict) := by
    have h₁ : r.eval (rankTest 1) = r.eval (rankTest 0) := hr.2.1 1
    have h₂ : r.eval (rankTest 2) = r.eval (rankTest 0) := hr.2.1 2
    unfold baseTest
    simp only [Arithmetic.minus_eval, Arithmetic.plus_eval, Arithmetic.mul_eval, h₁, h₂,
      sub_self, zero_mul, zero_add, zero_sub]
  rw [Arithmetic.plus_eval, Arithmetic.plus_eval, hb] at g
  have e : (w.strict : ℤ) ≤ r.eval extra * w.strict := by
    simpa using mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt hr.2.2.1)
      (Int.natCast_nonneg w.strict)
  have hn := Arithmetic.penalty_nonpos r hr.2.2.2 (w.guards.getD 0 [])
  omega

def startPlan (a : Fin 4) : Plan := .guard 1 (.step a true 0 .stop)

def startCheck (a : Fin 4) (w : Weights) :=
  verify ((startPlan a).bound 0 + 3 * 2) w
    (pull 2 ((startPlan a).fast w (fun _ ↦ 0)))

theorem start_sound {a : Fin 4} {w : Weights} (h : startCheck a w = true)
    (hw : 0 < w.strict) (hr : Cofactor r) (ho : physical (op r 2)) :
    0 < transportGain (op r 2) a := by
  rw [startCheck, Arithmetic.fast_eq] at h
  have hy : Tail 0 (fun _ ↦ 0) := by intro i c n _; rfl
  have hle := sound hr (tail ((startPlan a).tail w hy) 2) h
  rw [← eval_op] at hle
  by_contra! he
  rw [transportGain_eq_conference] at he
  have hv : (startPlan a).valid (op r 2) := ⟨ho, fun _ ↦ he, trivial⟩
  have hu := hle.trans ((startPlan a).pull_le w _ hv _)
  change (w.strict : ℤ) ≤ 0 at hu
  omega

theorem Active.gain {d : ℕ} (hr : Active r d) {a : Fin 4}
    (ha : oddSign a 1 = 1) : 0 < transportGain r a := by
  rcases hr.big.eq_or_lt with rfl | hd
  · obtain ⟨u, hu, rfl⟩ := hr.src
    rcases (show ∀ a, oddSign a 1 = 1 → a = 1 ∨ a = 3 by decide) a ha with rfl | rfl
    · exact start_sound (w := ⟨4,2,1,[[(0,2)]],[2],[]⟩) (by decide +kernel)
        (by decide) hu hr.out.2.2.2
    exact start_sound (w := ⟨8,6,2,[[],[(2,1)]],[2],[]⟩) (by decide +kernel)
      (by decide) hu hr.out.2.2.2
  exact hr.gain_large hd ha

theorem Active.gain_frame {d : ℕ} (hr : Active r d) {a : Fin 4} {P : Frame}
    (ha : ¬P.fixes a) : 0 < transportGain (P.put r) a := by
  obtain ⟨j, -, h1, h2⟩ := P.step_put hr.out.2.1 a
  rw [h2]
  exact hr.gain (((show ∀ j, oddSign j 1 = 0 ∨ oddSign j 1 = 1 by decide) j).resolve_left
    (mt h1.mpr ha))

end

end Paley.Arithmetic.MellinBlocks.Radial
