/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.RadialPullback
import all Paley.Arithmetic.LocalMonodromyCones
import all Paley.Arithmetic.MonodromyDescent
import all Paley.Arithmetic.StabilizerStripping
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
public import Paley.Arithmetic.MellinBlocksMixedTests
import Mathlib.Tactic

/-!
Tests that can be detected after any valid prefix. A common multiple lets us pull back
subtractions on the unused sector without dividing integer coefficients.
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

structure Robust (y : Test) : Prop where
  linear : LengthOnly y
  wave : ∃ b, OscillatoryOrAffineTail b y
  subtract : ∀ (m : ℕ), 0 < m → ∀ a : Fin 3 → ℤ, ∃ (k b : ℕ),
    OscillatoryOrAffineTail b (fun x ↦ k * (m * y x - supplement a x))

namespace Robust

theorem of_adjusted (hl : LengthOnly y)
    (hs : ∀ m : ℕ, 0 < m → ∀ a : Fin 3 → ℤ,
      ∃ b, OscillatoryOrAffineTail b (fun x ↦ m * y x - supplement a x)) : Robust y := by
  refine ⟨hl, ?_, fun m hm a ↦ ?_⟩
  · have e : (fun x ↦ (1 : ℕ) * y x - supplement (fun _ ↦ 0) x) = y := by
      funext x
      cases x <;> simp [supplement]
    simpa only [e] using hs 1 (by decide) (fun _ ↦ 0)
  exact ⟨1, by simpa using hs m hm a⟩

theorem visible (h : Visible y) : Robust y :=
  of_adjusted h.other fun m hm a ↦ ⟨2, .inl (h.adjust m hm a)⟩

theorem signed : Robust sineTest :=
  of_adjusted sine_other fun m hm a ↦ ⟨1, adjusted_gap m hm a⟩

theorem cubic : Robust lastTest :=
  of_adjusted last_other fun m hm a ↦ ⟨8, last_gap m hm a⟩

theorem seen (h : Robust y) : ¬ Invisible y := by
  rintro ⟨he, hb⟩
  let a := fun i ↦ balancedTest y (.block i 2 0)
  have hbal : balancedTest y = supplement a := by
    funext x
    cases x with
    | defect => exact he
    | block i c n =>
      by_cases hc : c = 2
      · subst c
        exact h.linear.balanced i n
      rw [supplement, ite_eq_right hc]
      exact hb _ _ _ hc
  obtain ⟨k, _, ht⟩ := h.subtract 1 (by decide) a
  obtain ⟨r, hr, hn⟩ := ht.exists_balanced_ne_zero
  apply hn
  simp only [Nat.cast_one, one_mul, mul_comm (k : ℤ), Arithmetic.mul_eval, Arithmetic.minus_eval]
  rw [← hbal, eval_balancedTest_of_balanced hr]
  ring

theorem back (h : Robust y) (R : MonodromyRecord → MonodromyRecord) (g : Test → Test)
    (he : ∀ r z, r.eval (g z) = (R r).eval z)
    (ht : ∀ {z b}, OscillatoryOrAffineTail b z → ∃ n, OscillatoryOrAffineTail n (g z))
    (hl : LengthOnly (g y)) (d : ℕ) (hd : 0 < d) (σ : Equiv.Perm (Fin 3))
    (hs : ∀ a, g (supplement a) = supplement (fun i ↦ d * a (σ i))) : Robust (g y) := by
  obtain ⟨_, hw⟩ := h.wave
  refine ⟨hl, ht hw, ?_⟩
  intro m hm a
  obtain ⟨k, _, hv⟩ := h.subtract (d * m) (by positivity) (a ∘ σ.symm)
  obtain ⟨n, hn⟩ := ht hv
  refine ⟨k * d, n, ?_⟩
  suffices h₀ : g (fun x ↦ k * (↑(d * m) * y x - supplement (a ∘ σ.symm) x)) =
      (fun x ↦ ↑(k * d) * (m * g y x - supplement a x)) by rwa [h₀] at hn
  have h₁ : g (supplement (a ∘ σ.symm)) = fun x ↦ d * supplement a x := by
    rw [hs]
    funext x
    cases x with
    | defect => simp [supplement]
    | block i c n =>
      simp only [supplement, Function.comp_apply, Equiv.symm_apply_apply]
      split <;> ring
  funext x
  rw [← eval_unit x (g _), he]
  simp only [mul_comm (k : ℤ), mul_comm (↑(d * m) : ℤ), Arithmetic.mul_eval,
    Arithmetic.minus_eval]
  simp only [← he, h₁, eval_unit]
  push_cast
  ring

theorem path (h : Robust y) {w : OpenPath} (hw : ValidDegrees w) :
    Robust (pullbackOpenPath w y) := by
  obtain ⟨d, hd, σ, hs⟩ := supplement_path hw
  exact h.back (applyOpenPath · w) _ (fun r z ↦ eval_pullbackOpenPath r w z)
    (fun ht ↦ ⟨_, pullbackOpenPath_oscOrAffine_of_valid ht hw⟩) (h.linear.path _) d hd σ hs

theorem radial (h : Robust y) (hd : 1 ≤ d) : Robust (pull d y) :=
  h.back (op · d) _ (fun _ _ ↦ rfl) (fun ht ↦ ⟨_, oscillatory hd ht⟩)
    (other h.linear d) d hd 1 (fun a ↦ supp a d)

end Robust

end

end Paley.Arithmetic.MellinBlocks.Radial
