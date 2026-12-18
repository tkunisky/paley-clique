/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.SquareAxisOscillations
public import Paley.Arithmetic.RadialPullback
import all Paley.Arithmetic.LocalMonodromyCones
import all Paley.Arithmetic.MonodromyDescent
import all Paley.Arithmetic.StabilizerStripping
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import Mathlib.Tactic

/-!
Preserve oscillation or an affine tail with a nonzero balanced witness.
An even tensor at the center annihilates the distant oscillation.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks.SquareAxis

open MonodromyRecord Finset
open Radial (zig duet grid oneSide)

noncomputable section

open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping
open AppendixAUnified AppendixAPreparation
open AppendixAWeil AppendixAWeil.QuadraticVariation

variable {r s : MonodromyRecord}
variable {d b : ℕ} {M : ℤ} {z y : Test}

variable {a t : ℤ} {i c : Fin 3}

theorem rest_tail (d : ℕ) (ht : Tail b z)
    (he : ∀ x, y x = z x + a * oscSinTest i c x + t * oscCosTest i c x) :
    Tail (b + 1 + 3 * d) (fun x ↦ pull d y x - waveIn d i c a t x) := by
  have hb : Tail (b + 1 + 3 * d)
      (fun x ↦ (body d x).eval y - waveIn d i c a t x) := by
    have hv : Tail (b + 1 + 3 * d) (fun x ↦
        ((body d x).eval y - waveIn d i c a t x) - (body d x).eval z) := by
      apply AppendixAAdmissible.tail_of_eq_zero_ge
      intro l j n hn
      rw [← body_duet _ _ _ _ _ _ _ (by omega), AppendixAAdmissible.eval_decomp _ he]
      unfold duet
      rw [MonodromyRecord.linear]
      ring
    simpa only [sub_add_cancel] using hv.add (tail_body (ht.mono (Nat.le_succ _)) d)
  have h₀ := hb.add ((tail_parabolic (evenSign 0)).mul ((grid d 0).eval y))
  have h₁ := h₀.add (((tail_raw (tail_rank 0) d).sub
    (tail_raw (tail_rank 1) d)).mono (by omega : 0 + 3 * d ≤ b + 1 + 3 * d)
    |>.mul (y (.block 1 0 0)))
  convert h₁ using 1
  funext x
  simp only [pull, ray, raw, rk, eval_add, eval_scale, eval_unit]
  ring

theorem factor_dvd {m e : ℕ} (he : d = 2 ^ m * e) (i c : Fin 3) :
    (2 : ℤ) ^ m ∣ factor d i c := by
  unfold factor
  split
  · by_cases hm : m = 0
    · simp [hm]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have hd : d % 2 = 0 := by rw [he, pow_succ', mul_assoc]; omega
    simp [zig, hd]
  exact ⟨e, by exact_mod_cast he⟩

theorem oscillatory (hd : 1 ≤ d) (hy : OscillatoryOrAffineTail b y) :
    OscillatoryOrAffineTail (b + 1 + 3 * d) (pull d y) := by
  have hs := oneSide hy
  have hnz := preserve hd hy
  rcases hy with ⟨ht, _⟩ | ⟨z, i, c, a, t, k, r, ht, he, ha, hc, hr, hn⟩
  · exact Or.inl ⟨(tail ht d).mono (by omega), hnz⟩
  have htail := rest_tail d ht he
  by_cases hi : i = 1
  · subst i
    by_cases hp : d % 2 = 0
    · exact Or.inl ⟨by simpa [waveIn, duet, factor, zig, hp] using htail, hnz⟩
    have h₀ : ¬ (2 : ℤ) ^ k ∣ r.eval z := by
      intro h
      apply hn
      rw [AppendixAAdmissible.eval_decomp r he]
      exact dvd_add (dvd_add h (dvd_mul_of_dvd_left ha _)) (dvd_mul_of_dvd_left hc _)
    have hz : OscillatoryOrAffineTail b z :=
      .inl ⟨ht, r, hr, fun e ↦ h₀ (e ▸ dvd_zero _)⟩
    obtain ⟨s, hb, hn⟩ := lift_gap (M := (2 : ℤ) ^ (k + 0)) hd (oneSide hz)
      (AppendixAAdmissible.mellinPullback_endpoint_osc_mod_pow_two_preserved
        (s := 0) (e_odd := d) (i₀ := 0) (c₀ := 0) (α₁ := 0) (α₂ := 0)
        hd (by simp) (by omega) (by decide) ht (fun x ↦ by simp) (dvd_zero _) (dvd_zero _) hr h₀)
    refine Or.inr ⟨_, 1, c, factor d 1 c * a, factor d 1 c * t, k, s, htail, ?_,
      dvd_mul_of_dvd_right ha _, dvd_mul_of_dvd_right hc _, hb, ?_⟩
    · intro x; unfold waveIn duet; ring
    rw [← eval_op, AppendixAAdmissible.eval_decomp _ he]
    rw [← eval_op, Nat.add_zero] at hn
    exact fun h ↦ hn ((dvd_add_left (dvd_mul_of_dvd_left ha _)).mp
      ((dvd_add_left (dvd_mul_of_dvd_left hc _)).mp h))
  obtain ⟨m, e, hm, ho⟩ := AppendixAAdmissible.exists_pow_two_mul_odd d hd
  obtain ⟨s, hb, hn⟩ := lift_gap hd hs
    (AppendixAAdmissible.mellinPullback_endpoint_osc_mod_pow_two_preserved
      hd hm ho hi ht he ha hc hr hn)
  refine Or.inr ⟨_, i, c, factor d i c * a, factor d i c * t, k + m, s, htail, ?_, ?_, ?_, hb, hn⟩
  · intro x; unfold waveIn duet; ring
  · rw [add_comm, pow_add]
    exact mul_dvd_mul (factor_dvd hm i c) ha
  rw [add_comm, pow_add]
  exact mul_dvd_mul (factor_dvd hm i c) hc

end

end Paley.Arithmetic.MellinBlocks.SquareAxis
