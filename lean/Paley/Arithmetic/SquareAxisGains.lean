/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.SquareAxisActive
public import Paley.Arithmetic.RadialGains
import all Paley.Arithmetic.LocalMonodromyCones
import all Paley.Arithmetic.MonodromyDescent
import Mathlib.Tactic

/-!
Strict gain on leaving the stabilizer.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks.SquareAxis

open MonodromyRecord Finset
open Radial (verify sound startPlan)

noncomputable section

variable {r : MonodromyRecord}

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

end Paley.Arithmetic.MellinBlocks.SquareAxis
