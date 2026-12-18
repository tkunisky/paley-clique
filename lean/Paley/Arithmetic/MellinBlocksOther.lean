/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinBlocksExclusions
public import Paley.Arithmetic.Toolkit.UnifiedCombinatorics
import all Paley.Arithmetic.MonodromyDescent
import Mathlib.Tactic

/-!
The third sector has coefficients proportional to block length on every prefix.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks

open MonodromyRecord Finset

noncomputable section

open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping
open AppendixAUnified AppendixAPreparation

/-- Coefficients at the third sector depend linearly on the length and have zero intercept. -/
def LengthOnly (y : Test) : Prop :=
  ∀ i n, y (.block i 2 n) = ((n : ℤ) + 1) * y (.block i 2 0)

def supplement (a : Fin 3 → ℤ) : Test
  | .defect => 0
  | .block i c n => if c = 2 then ((n : ℤ) + 1) * a i else 0

theorem supplement_tail (a : Fin 3 → ℤ) : Tail 0 (supplement a) := by
  intro i c n _
  simp only [Flat, supplement]
  split <;> push_cast
  ring

variable {y : Test} {d : ℕ}

theorem LengthOnly.tensor (hy : LengthOnly y) (i : Fin 3) (k d : ℕ) :
    (Arithmetic.tensor i 2 k d 0).eval y = k * (d : ℤ) * y (.block i 2 0) := by
  have e := tensor_rank_self i 2 k d 0
  simp only [Nat.cast_zero, zero_mul, add_zero] at e
  rw [← e, Arithmetic.tensor, Arithmetic.eval_series, Arithmetic.eval_series, sum_mul]
  apply sum_congr rfl
  intro j _
  rw [eval_unit, eval_unit, hy, rankTest, ite_eq_left rfl]

theorem LengthOnly.ordinary (hy : LengthOnly y) (d : ℕ) : LengthOnly (ordinaryPullback d y) := by
  intro i n
  have h : (if i = 2 ∧ d % 2 = 0 then flipSector 2 else 2) = 2 := by split <;> rfl
  simp only [ordinaryPullback, ordinaryRay, h, hy.tensor]
  push_cast
  ring

theorem LengthOnly.mellin (hy : LengthOnly y) (d : ℕ) : LengthOnly (mellinPullback d y) := by
  intro i n
  unfold mellinPullback
  have h := hy i n
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · rw [mel_b0 _ _ (by decide), mel_b0 _ 0 (by decide), h]
    push_cast
    ring
  · simp only [mel_b1 _ _ (by decide : (2 : Fin 3) ≠ 0), tsec_two, toff_two, hy.tensor,
      tensor_rank_self]
    push_cast
    ring
  rw [mel_b2 _ _ (by decide), mel_b2 _ 0 (by decide), h]
  ring

theorem mask_two (i : Fin 3) (a b : Bool) (n : ℕ) (y : Test) :
    maskPullback a b y (.block i 2 n) = y (.block i 2 n) := by
  change (opMask (unit (.block i 2 n)) a b).eval y = _
  rw [opMask_eq_opTwist, eval_opTwist, eval_unit, twistAtom]
  simp [fl, flipSector]

theorem LengthOnly.det (hy : LengthOnly y) (l : DetLetter) :
    LengthOnly (pullbackDetLetter y l) := by
  intro i n
  cases l with
  | perm π => exact hy (permToLM π i) n
  | mask a b => rw [pullbackDetLetter, mask_two, mask_two, hy i n]
  | confStep =>
    have h := hy i n
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      simp only [pullbackDetLetter, conferenceStepPullback, conferenceRay, eval_add,
        eval_scale, eval_unit, move, ite_true, parabolic, heads, rankTest, extra, h] <;>
      norm_num [oddSign, flipSector]
    ring

theorem LengthOnly.mask (hy : LengthOnly y) (a b : Bool) :
    LengthOnly (maskPullback a b y) := hy.det (.mask a b)

theorem LengthOnly.letter (hy : LengthOnly y) (l : OpenLetter) :
    LengthOnly (pullbackOpenLetter y l) := by
  cases l with
  | det l => exact hy.det l
  | ordinary d => exact hy.ordinary d
  | mellin a b =>
    simp only [pullbackOpenLetter]
    split_ifs
    · exact ((((hy.mask _ _).mellin _).mask _ _).mellin _)
    · exact hy.mellin _
    · exact ((hy.mask _ _).mellin _).mask _ _
    exact hy

theorem LengthOnly.path (hy : LengthOnly y) (w : OpenPath) :
    LengthOnly (pullbackOpenPath w y) := by
  induction w with
  | nil => exact hy
  | cons s w ih => exact ih.letter s

theorem supplement_tensor (a : Fin 3 → ℤ) (i c : Fin 3) (k d o : ℕ) :
    (tensor i c k d o).eval (supplement a) =
      if c = 2 then (k * (d : ℤ) + o * min k d) * a i else 0 := by
  rw [← tensor_rank_self i c k d o]
  rw [tensor, Arithmetic.eval_series, Arithmetic.eval_series]
  by_cases h : c = 2
  · simp [supplement, h, rankTest, sum_mul]
  simp [supplement, h]

theorem supplement_prog (a : Fin 3 → ℤ) (d : ℕ) (w : ℤ) :
    (progression d w).eval (supplement a) = 0 := by
  rw [progression, Arithmetic.eval_series]
  apply sum_eq_zero
  intro j _
  unfold weightBlock
  split <;> cases (w + 4 * j - 2 * (d - 1 : ℤ)).natAbs <;> simp [shorten, supplement]

theorem supplement_mellin (a : Fin 3 → ℤ) (d : ℕ) :
    mellinPullback d (supplement a) = supplement (fun i ↦ d * a i) := by
  funext x
  have h : (supplement a) (.block 1 0 0) = 0 := by simp [supplement]
  simp only [mellinPullback, mellinRay, rawMellin, eval_add, eval_scale,
    eval_unit, h, supplement_prog, mul_zero, add_zero]
  cases x with
  | defect => simp [mellinLocal, supplement]
  | block i c n =>
    by_cases hi : i = 1
    · subst i
      simp only [mellinLocal, ite_true, supplement_tensor]
      fin_cases c <;> split_ifs <;> norm_num [supplement, flipSector] at * <;> ring
    by_cases hc : c = 0
    · subst c
      simp [mellinLocal, hi, supplement_prog, supplement]
    simp only [mellinLocal, ite_eq_right hi, ite_eq_right hc, eval_scale, eval_unit, supplement]
    split <;> ring

theorem supplement_ordinary (a : Fin 3 → ℤ) (d : ℕ) :
    ordinaryPullback d (supplement a) = supplement (fun i ↦ d * a i) := by
  funext x
  cases x with
  | defect => simp [ordinaryPullback, ordinaryRay, supplement]
  | block i c n =>
    have hf : (if i = 2 ∧ d % 2 = 0 then flipSector c else c) = 2 ↔ c = 2 := by
      split
      · revert c; decide
      rfl
    simp only [ordinaryPullback, ordinaryRay, supplement_tensor, supplement, hf]
    split
    · push_cast
      ring
    rfl

theorem supplement_det (a : Fin 3 → ℤ) (l : DetLetter) :
    pullbackDetLetter (supplement a) l = supplement
      (match l with | .perm π => a ∘ permToLM π | _ => a) := by
  cases l with
  | perm π => funext x; cases x <;> rfl
  | mask b c =>
    funext x
    change (opMask (unit x) b c).eval (supplement a) = supplement a x
    rw [opMask_eq_opTwist, eval_opTwist, eval_unit]
    cases x <;> simp [twistAtom, supplement, fl_eq_two]
  | confStep =>
    funext x
    cases x with
    | defect =>
      simp [pullbackDetLetter, conferenceStepPullback, conferenceRay, move, supplement, oddSign]
    | block i c n =>
      by_cases hc : c = 2
      · subst c
        simp [pullbackDetLetter, conferenceStepPullback, conferenceRay, move, supplement, oddSign]
      simp only [pullbackDetLetter, conferenceStepPullback, conferenceRay, eval_add, eval_scale,
        eval_unit, move, ite_eq_right hc]
      have h : flipSector c ≠ 2 := by fin_cases c <;> first | decide | contradiction
      split <;> cases n <;> simp [shorten, supplement, hc, h, oddSign]

theorem supplement_letter (l : OpenLetter)
    (hd : ∀ n, l = .ordinary n → 2 ≤ n) :
    ∃ d : ℕ, 0 < d ∧ ∃ σ : Equiv.Perm (Fin 3), ∀ a : Fin 3 → ℤ,
      pullbackOpenLetter (supplement a) l = supplement (fun i ↦ d * a (σ i)) := by
  cases l with
  | det l =>
    refine ⟨1, by decide, match l with | .perm π => permToLM π | _ => 1, ?_⟩
    intro a
    rw [pullbackOpenLetter, supplement_det]
    cases l <;> simp only [Nat.cast_one, one_mul] <;> rfl
  | ordinary d => exact ⟨d, lt_of_lt_of_le (by decide : 0 < 2) (hd d rfl),
      1, fun a ↦ supplement_ordinary a d⟩
  | mellin m n =>
    have sm (a : Fin 3 → ℤ) : maskPullback true false (supplement a) = supplement a :=
      supplement_det a (.mask true false)
    refine ⟨(m + 1) * (n + 1), by positivity, 1, ?_⟩
    intro a
    cases m <;> cases n <;>
      simp [pullbackOpenLetter, sm, supplement_mellin, mul_assoc]

theorem supplement_path {w : OpenPath} (hw : ValidDegrees w) :
    ∃ d : ℕ, 0 < d ∧ ∃ σ : Equiv.Perm (Fin 3), ∀ a : Fin 3 → ℤ,
      pullbackOpenPath w (supplement a) = supplement (fun i ↦ d * a (σ i)) := by
  induction w with
  | nil => exact ⟨1, by decide, 1, fun a ↦ by simp [pullbackOpenPath]⟩
  | cons l w ih =>
    obtain ⟨e, he, τ, ht⟩ := ih (hw.of_sublist (List.sublist_cons_self _ _))
    obtain ⟨d, hd, σ, hs⟩ := supplement_letter l
      (fun n h ↦ hw.1 n (List.mem_cons.mpr (.inl h.symm)))
    refine ⟨d * e, by positivity, σ.trans τ, fun a ↦ ?_⟩
    rw [pullbackOpenPath, ht, hs]
    simp only [Nat.cast_mul, Equiv.trans_apply, mul_assoc]

end

end Paley.Arithmetic.MellinBlocks
