/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinBlocksOther
import all Paley.Arithmetic.MonodromyDescent
import Mathlib.Tactic
import all Paley.Arithmetic.Toolkit.AdmissiblePaths

/-!
Computing the fixed period-four obstruction before the last active axis.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks

open MonodromyRecord Finset

noncomputable section

open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping
open AppendixAUnified AppendixAPreparation

def sineTest := mellinPullback 2 (oscSinTest 0 0)
def border : Test := fun x ↦ point 0 0 0 x + point 2 0 0 x

theorem osc_neg_weight (k : ℕ) :
    (weightBlock (-k)).eval (oscSinTest 0 0) = osc k := by
  rw [weightBlock_neg_nat]
  cases k <;> simp [shorten, oscSinTest]

theorem osc_pos_weight (k : ℕ) :
    (weightBlock k).eval (oscSinTest 0 0) = 0 := by
  rw [weightBlock_nat]
  cases k <;> simp [shorten, oscSinTest]

theorem osc_pair (w : ℤ) :
    (progression 2 w).eval (oscSinTest 0 0) =
      (weightBlock (w - 2)).eval (oscSinTest 0 0) +
      (weightBlock (w + 2)).eval (oscSinTest 0 0) := by
  norm_num [progression, series]
  rw [show w + 4 - 2 = w + 2 by ring]

theorem osc_pos_pair (n : ℕ) :
    (progression 2 (n + 1)).eval (oscSinTest 0 0) = if 0 = n then 1 else 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [osc_pair, show (↑(n + 1) + 1 - 2 : ℤ) = ↑n by omega, osc_pos_weight,
      show (↑(n + 1) + 1 + 2 : ℤ) = ↑(n + 4) by omega, osc_pos_weight]
    simp

theorem osc_neg_pair (n : ℕ) :
    (progression 2 (-(n + 1))).eval (oscSinTest 0 0) =
      (if 0 = n then 1 else 0) - 2 * osc (n + 1) := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [osc_pair, show (-(↑(n + 1) + 1) - 2 : ℤ) = -↑(n + 4) by omega, osc_neg_weight,
      show (-(↑(n + 1) + 1) + 2 : ℤ) = -↑n by omega, osc_neg_weight]
    push_cast
    rw [osc_add_four, show (n + 1 + 1 : ℤ) = n + 2 by ring, osc_add_two]
    ring

theorem sine_value (x : Atom) : sineTest x = border x - 2 * oscSinTest 0 0 x := by
  have hp : (progression 2 0).eval (oscSinTest 0 0) = 0 := by decide
  have ht : oscSinTest 0 0 t1 = 0 := rfl
  unfold sineTest mellinPullback
  cases x with
  | defect => rw [mel_defect, hp, ht]; simp [oscSinTest, border, point]
  | block i c n =>
    by_cases hc : c = 0
    · subst c
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · rw [mel_b00, hp, ht, osc_neg_pair]
        simp [border, point, oscSinTest]
      · rw [mel_b10, hp, ht, Arithmetic.tensor_const _ _ _ _ _ _ 0 (by intro; rfl)]
        simp [border, point, oscSinTest]
      rw [mel_b20, hp, ht, osc_pos_pair]
      simp [border, point, oscSinTest]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · rw [mel_b0 _ _ hc, hp, ht]
      simp [border, point, oscSinTest, hc]
    · rw [mel_b1 _ _ hc, ht, Arithmetic.tensor_const _ _ _ _ _ _ 0 (by intro; rfl)]
      simp [border, point, oscSinTest]
    rw [mel_b2 _ _ hc]
    simp [border, point, oscSinTest, hc]

theorem sine_other : LengthOnly sineTest := by
  intro i n
  simp [sine_value, border, point, oscSinTest]

def witness := unit t0 + unit t1 + unit t2

theorem witness_balanced : Balanced witness := by intro i; fin_cases i <;> rfl

def adjusted (d : ℕ) (a : Fin 3 → ℤ) : Test := fun x ↦ d * sineTest x - supplement a x

theorem adjusted_value (d : ℕ) (a : Fin 3 → ℤ) : witness.eval (adjusted d a) = d := by
  simp [witness, adjusted, sine_value, border, point, oscSinTest, supplement, t0, t1, t2]

theorem adjusted_gap (d : ℕ) (hd : 0 < d) (a : Fin 3 → ℤ) :
    OscillatoryOrAffineTail 1 (adjusted d a) := by
  obtain ⟨s, e, hde, he⟩ := AppendixAAdmissible.exists_pow_two_mul_odd d hd
  let rest : Test := fun x ↦ d * border x - supplement a x
  refine Or.inr ⟨rest, 0, 0, -(2 * (d : ℤ)), 0, s + 1, witness, ?_, ?_, ?_, dvd_zero _,
    witness_balanced, ?_⟩
  · intro i c k hk
    have h := supplement_tail a i c k (by omega)
    have hz (j : ℕ) (hj : 0 < j) : border (.block i c j) = 0 := by
      simp [border, point, (Nat.ne_of_lt hj)]
    simp only [Flat, rest, hz _ (show 0 < k by omega), hz _ (Nat.succ_pos _),
      mul_zero, zero_sub]
    simp only [Flat] at h
    linear_combination -h
  · intro x
    simp only [adjusted, rest, sine_value]; ring
  · refine ⟨-(e : ℤ), ?_⟩
    rw [hde, pow_succ]
    push_cast
    ring
  rw [adjusted_value, hde]
  push_cast
  rw [pow_succ, mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ s ≠ 0)]
  omega

theorem sine_gap : OscillatoryOrAffineTail 1 sineTest := by
  have h : adjusted 1 (fun _ ↦ 0) = sineTest := by
    funext x
    cases x <;> simp [adjusted, supplement]
  rw [← h]
  exact adjusted_gap _ (by decide) _

theorem LengthOnly.balanced {y : Test} (hy : LengthOnly y) : LengthOnly (balancedTest y) := by
  intro i n
  unfold balancedTest
  rw [hy i n]
  simp only [rankTest, Nat.cast_zero, zero_add]
  split_ifs <;> ring

theorem detected {w : OpenPath} (hw : ValidDegrees w) :
    ¬ (balancedTest (pullbackOpenPath w sineTest) .defect = 0 ∧
      ∀ i c n, c ≠ 2 → balancedTest (pullbackOpenPath w sineTest) (.block i c n) = 0) := by
  rintro ⟨he, hb⟩
  let y := pullbackOpenPath w sineTest
  let a := fun i ↦ balancedTest y (.block i 2 0)
  have hbal : balancedTest y = supplement a := by
    funext x
    cases x with
    | defect => exact he
    | block i c n =>
      by_cases hc : c = 2
      · subst c
        exact (sine_other.path w).balanced i n
      rw [supplement, ite_eq_right hc]
      exact hb _ _ _ hc
  obtain ⟨d, hd, σ, hσ⟩ := supplement_path hw
  let a' := a ∘ σ.symm
  obtain ⟨r, hr, hn⟩ := pullbackOpenPath_nonvanishing_oscOrAffine_of_valid
    (adjusted_gap d hd a') hw
  apply hn
  rw [eval_pullbackOpenPath]
  have h := hσ a'
  have eh : supplement (fun i ↦ d * a' (σ i)) = fun x ↦ d * supplement a x := by
    funext x
    cases x with
    | defect => simp [supplement]
    | block i c n =>
      simp only [a', Function.comp_apply, Equiv.symm_apply_apply, supplement]
      split <;> ring
  rw [eh] at h
  have hy : r.eval y = r.eval (supplement a) := by
    rw [← hbal, eval_balancedTest_of_balanced hr]
  have h1 := (applyOpenPath r w).linear sineTest (supplement a') d (-1)
  have ht : (applyOpenPath r w).eval (supplement a') = d * r.eval (supplement a) := by
    rw [← eval_pullbackOpenPath, h, mul_comm (d : ℤ), ← Arithmetic.mul_eval]
    congr 1
    funext x
    ring
  have hy' : (applyOpenPath r w).eval sineTest = r.eval (supplement a) :=
    (eval_pullbackOpenPath ..).symm.trans hy
  rw [ht, hy'] at h1
  unfold adjusted
  simpa only [neg_one_mul, sub_eq_add_neg, add_neg_cancel] using h1

end

end Paley.Arithmetic.MellinBlocks
