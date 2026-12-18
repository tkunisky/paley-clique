/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.RadialLimited
import all Paley.Arithmetic.LocalMonodromyCones

import Mathlib.Tactic

/-!
A fixed cost per ordinary letter and a cost proportional to the following gap per Mellin letter.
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
variable {d b m n t : ℕ} {z y : Test}
variable {P Q : MonodromyRecord → Prop}

namespace Limited

theorem visible (h : Visible y) : Limited 1 2 (fun r ↦ r.eval y ≠ 0) :=
  test (.visible h) (.inl ⟨h.tail, by
    obtain ⟨r, h₁, h₂, -⟩ := h.witness
    exact ⟨r, h₁, h₂⟩⟩)

theorem last : Limited 1 8 (fun r ↦ r.eval lastTest ≠ 0) := by
  have e : (fun x ↦ (1 : ℕ) * lastTest x - supplement (fun _ ↦ 0) x) = lastTest := by
    funext x
    cases x <;> simp [supplement]
  exact test .cubic (by rw [← e]; exact last_gap 1 (by decide) _)

theorem beforeOrd : Limited 24 2 (fun r ↦ ∀ a i c, r.eval (firstTest a i c) ≠ 0) := by
  have h := every fun a ↦ every fun i ↦ every fun c ↦ visible (first_visible a i c)
  simpa using h

theorem old {w : OpenPath} (hw : ValidDegrees w) :
    Limited (10 * w.length) (8 + 4 * wordComplexity w) (fun r ↦ PreparedAll r w) := by
  have h₁ : Limited ((trials w).length * 1) (8 + 4 * wordComplexity w)
      (fun r ↦ Prepared r w) := by
    apply all
    intro v hv
    obtain ⟨h, hl⟩ := trial_spec hw v hv
    exact ((test .signed sine_gap).path h).weaken le_rfl (by omega)
  have h₂ : Limited ((checks w).length * 1) (8 + 4 * wordComplexity w)
      (fun r ↦ ∀ p ∈ checks w, (applyOpenPath r p.1).eval p.2 ≠ 0) := by
    apply all
    intro p hp
    obtain ⟨hv, hy, hl⟩ := checks_spec hw p hp
    exact ((visible hy).path hv).weaken le_rfl (by omega)
  have := count_all w
  exact ((h₁.and h₂).weaken (by omega) (by omega)).mono fun _ hr ↦ ⟨hr.1, hr.2⟩

theorem mellin_cost (a b : ℕ) : (OpenLetter.mellin a b).complexity ≤ 2 * (a+b) := by
  rw [OpenLetter.complexity]
  split_ifs <;> omega

theorem old_if (a b : ℕ) (w : OpenPath) :
    Limited (10 * (span w + 1)) (8 + 8 * (a+b) + 4 * span w)
      (fun r ↦ 0 < a + b → PreparedAll r (.mellin a b :: trim w)) := by
  by_cases ha : 0 < a + b
  · have h := old (valid_cons.mpr ⟨valid_axis ha, valid_trim w⟩)
    rw [List.length_cons, wordComplexity_cons, trim, cost_det, List.length_map, leading_span] at h
    have := mellin_cost a b
    exact (h.weaken le_rfl (by omega)).mono fun _ hr _ ↦ hr
  exact trivial (by simp [ha])

theorem mellin (h : Limited m t P) (a b : ℕ) :
    Limited m (t + 4*(a+b)) (fun r ↦ P (applyOpenLetter r (.mellin a b))) := by
  by_cases ha : 0 < a + b
  · have hv := h.path (valid_axis ha)
    rw [wordComplexity_cons, wordComplexity_nil] at hv
    have := mellin_cost a b
    exact hv.weaken le_rfl (by omega)
  rw [show a = 0 by omega, show b = 0 by omega, add_zero, mul_zero, add_zero]
  exact h

end Limited

end

end Paley.Arithmetic.MellinBlocks.Radial
