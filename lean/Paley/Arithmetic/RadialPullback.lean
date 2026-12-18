/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.RadialOscillations
import all Paley.Arithmetic.LocalMonodromyCones
import all Paley.Arithmetic.MonodromyDescent
import all Paley.Arithmetic.StabilizerStripping
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import Mathlib.Tactic

/-!
Cubic pullback of a test with an affine tail or a strict dyadic gap.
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
  rcases hy with ⟨ht, r, hr, hn⟩ | ⟨z, i, c, a, t, k, r, ht, he, ha, hc, hr, hn⟩
  · exact Or.inl ⟨(tail ht d).mono (by omega), preserve hd hs hr hn⟩
  obtain ⟨m, e, hm, ho⟩ := AppendixAAdmissible.exists_pow_two_mul_odd d hd
  obtain ⟨s, hb, hn⟩ := gap hd hs hr hn hm ho
  refine Or.inr ⟨_, i, partner d i c, sine d i c a t, cosine d i c a t, m + k, s,
    rest_tail d ht he, ?_, ?_, ?_, hb, hn⟩
  · intro x; unfold waveIn duet; ring
  · rw [sine, pow_add]
    apply mul_dvd_mul (factor_dvd hm i c)
    split_ifs <;> first | assumption | apply dvd_neg.mpr; assumption
  rw [cosine, pow_add]
  apply mul_dvd_mul (factor_dvd hm i c)
  split_ifs <;> first | assumption | apply dvd_neg.mpr; assumption

end

end Paley.Arithmetic.MellinBlocks.Radial
