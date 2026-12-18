/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinBlocksWaves
public import Paley.Arithmetic.Toolkit.MellinConvolutionAlgebra
import all Paley.Arithmetic.Toolkit.MellinConvolutionAlgebra
import Mathlib.Tactic

/-!
Vanishing blocks at one for an arbitrary Mellin insertion.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks

open MonodromyRecord Finset

noncomputable section

def central (c : Fin 3) (n : ℕ) := high 1 c (n + if c = 0 then 1 else 0)

def turn (t : ℕ) (c : Fin 3) := if (t + 1) % 2 = 0 then flipSector c else c

theorem turn_zero (c : Fin 3) : turn 0 c = c := rfl

theorem turn_twice (t : ℕ) (c : Fin 3) : turn t (turn t c) = c := by
  unfold turn
  split
  · exact (show ∀ i : Fin 3, flipSector (flipSector i) = i by decide) _
  rfl

theorem turn_succ (t : ℕ) (c : Fin 3) : turn (t + 1) c = flipSector (turn t c) := by
  have h : (t + 1 + 1) % 2 = 0 ↔ (t + 1) % 2 ≠ 0 := by omega
  unfold turn
  simp only [h]
  split_ifs <;> first | rfl | exact (turn_twice 1 c).symm | contradiction

theorem central_prog (c : Fin 3) (n d : ℕ) (w : ℤ) :
    (progression d w).eval (central c n) = 0 := by
  rw [progression, Mellin.eval_series]
  apply sum_eq_zero
  intro j _
  unfold weightBlock
  split <;> cases (w + 4 * j - 2 * (d - 1 : ℤ)).natAbs <;>
    simp [shorten, central, high]

theorem central_tensor (c a : Fin 3) (n t k : ℕ) :
    (tensor 1 a k (t + 1) (if a = 0 then 1 else 0)).eval (central c n) =
    if a = c then wave t 1 (fun z ↦ if foldZ z < k then 1 else 0) n else 0 := by
  rw [tensor, Mellin.eval_series]
  by_cases h : a = c
  · subst a
    simp [central, high, wave_block]
  simp [central, high, h]

theorem central_ray (c : Fin 3) (n t : ℕ) (x : Atom) :
    (mellinRay (t + 1) x).eval (central c n) =
      wave t 1 (fun z ↦ central (turn t c) (foldZ z) x) n := by
  have e : central c n (.block 1 0 0) = 0 := by
    by_cases h : c = 0
    · subst c; simp [central, high]
    simp [central, high, Ne.symm h]
  simp only [mellinRay, eval_add, eval_scale, eval_unit, e, mul_zero, add_zero,
    rawMellin, central_prog]
  cases x with
  | defect => simp [mellinLocal, central, high, wave]
  | block i a m =>
    by_cases hi : i = 1
    · subst i
      change (tensor 1 (turn t a) (if a = 0 then m else m + 1) (t + 1)
        (if turn t a = 0 then 1 else 0)).eval _ = _
      rw [central_tensor]
      have ht : turn t a = c ↔ a = turn t c :=
        ⟨fun h ↦ by rw [← h, turn_twice], fun h ↦ by rw [h, turn_twice]⟩
      simp only [ht]
      by_cases h : a = turn t c
      · rw [ite_eq_left h, h]
        unfold wave
        apply sum_congr rfl
        intro j _
        simp only [central, high, true_and]
        split_ifs <;> omega
      simp [central, high, wave, h]
    by_cases ha : a = 0
    · simp only [mellinLocal, ite_eq_right hi, ite_eq_left ha, central_prog]
      simp [wave, central, high, hi]
    simp [mellinLocal, hi, ha, central, high, wave]

theorem central_op (r : MonodromyRecord) (c : Fin 3) (n t : ℕ) :
    (opMellin r (t + 1)).eval (central c n) =
      wave t 1 (fun z ↦ r.eval (central (turn t c) (foldZ z))) n := by
  induction r using MonodromyRecord.induction with
  | hz => simp [opMellin, MonodromyRecord.bind, wave]
  | hu x => exact central_ray c n t x
  | ha _ _ h k =>
    rw [opMellin_add, eval_add, h, k]
    simp only [wave, eval_add, sum_add_distrib]
  | hs a r h =>
    change a * (opMellin r _).eval _ = _
    rw [h]
    simp only [wave, eval_scale, mul_sum]

theorem side_op (r : MonodromyRecord) {i c : Fin 3} (hi : i ≠ 1) (hc : c ≠ 0) (n d : ℕ) :
    (opMellin r d).eval (high i c n) = d * r.eval (high i c n) := by
  have ho : Mellin.other (high i c n) = high i c n := by
    funext x
    cases x with
    | defect => rfl
    | block m a k =>
      simp only [Mellin.other]
      split
      · rename_i h
        rcases h with rfl | rfl
        · simp [high, Ne.symm hi]
        simp [high, Ne.symm hc]
      rfl
  simpa only [ho] using Mellin.other_opMellin r d (high i c n)

theorem ext_balanced {r s : MonodromyRecord} (br : Balanced r) (bs : Balanced s)
    (he : r.eval extra = s.eval extra)
    (hs : ∀ i : Fin 3, i ≠ 1 → ∀ c n, r.eval (high i c n) = s.eval (high i c n))
    (hc : ∀ c n, r.eval (central c n) = s.eval (central c n)) : r = s := by
  obtain ⟨m, hm⟩ := rank_sum r
  obtain ⟨k, hk⟩ := rank_sum s
  have mr : m ≤ max m k + 1 := by omega
  have ms : k ≤ max m k + 1 := by omega
  have h0 : rk r 1 = rk s 1 := by
    rw [br, bs, hm _ mr, hk _ ms]
    simp only [hs 0 (by decide)]
  rw [hm _ mr, hk _ ms] at h0
  have h1 (c : Fin 3) (h : c ≠ 0) (n : ℕ) :
      r.eval (high 1 c n) = s.eval (high 1 c n) := by
    simpa only [central, ite_eq_right h, add_zero] using hc c n
  have h2 (n : ℕ) : r.eval (high 1 0 (n + 1)) = s.eval (high 1 0 (n + 1)) := hc 0 n
  apply MellinBlocks.ext he
  intro i c n
  by_cases hi : i = 1
  · subst i
    by_cases ha : c = 0
    · subst c
      cases n with
      | succ n => exact h2 n
      | zero =>
        simp only [Fin.sum_univ_three, h1 1 (by decide), h1 2 (by decide)] at h0
        rw [add_left_inj, add_left_inj, sum_range_succ', sum_range_succ'] at h0
        simpa only [h2, add_right_inj] using h0
    exact h1 c ha n
  exact hs i hi c n

end

end Paley.Arithmetic.MellinBlocks
