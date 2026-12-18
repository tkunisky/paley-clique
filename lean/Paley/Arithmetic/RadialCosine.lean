/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.RadialRank
import all Paley.Arithmetic.LocalMonodromyCones
import all Paley.Arithmetic.MonodromyDescent
public import Paley.Arithmetic.MellinBlocksOrdinaryFrames
import all Paley.Arithmetic.StabilizerStripping
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
public import Paley.Arithmetic.MellinBlocksVisible
import Mathlib.Tactic

/-!
At length two the sum of the two endpoint cosine tests determines the Euler defect.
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

def cost : Test
  | .defect => 0
  | .block i c n => if i ≠ 1 ∧ c = 0 then 1 - osc (n + 2) else 0

theorem cost_weight (w : ℤ) :
    (weightBlock w).eval cost = 1 - osc (w + 1) := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k : ℕ, w = k ∨ w = -k := by
    exact ⟨w.natAbs, by omega⟩
  · rw [weightBlock_nat]
    cases k <;> simp [shorten, cost, add_assoc]
  rw [weightBlock_neg_nat, show -(k : ℤ) + 1 = -((k : ℤ) + 1) + 2 by ring,
    osc_add_two, osc_neg, neg_neg]
  cases k <;> simp [shorten, cost, add_assoc]

theorem cost_grid (w : ℤ) : (grid 2 w).eval cost = 2 := by
  norm_num [grid, series, cost_weight]
  rw [show w + 6 - 3 + 1 = w + 4 by ring, osc_add_four,
    show w - 3 + 1 = w + 2 - 4 by ring, ← osc_add_four (w + 2 - 4),
    sub_add_cancel, osc_add_two]
  ring

theorem cost_op (hr : Balanced r) : (op r 2).eval cost = D' (op r 2) := by
  have he : (fun x ↦ (body 2 x).eval cost) = fun x ↦ 2 * Arithmetic.endpoints 0 x := by
    funext x
    cases x with
    | defect => simp [body, cost, Arithmetic.endpoints, heads]
    | block i c n =>
      by_cases hi : i = 1
      · subst i
        rw [body, ite_eq_left rfl, eval_scale, short_zero (by intro c n; simp [cost])]
        simp [Arithmetic.endpoints, heads]
      fin_cases i <;> by_cases hc : c = 0 <;>
        simp_all [body, cost_grid, cost, Arithmetic.endpoints, heads]
  rw [evaluate _ _ _ rfl, he, cost_grid, dim hr, Arithmetic.dim_split]
  rw [show r.eval (fun x ↦ 2 * Arithmetic.endpoints 0 x) =
    2 * r.eval (Arithmetic.endpoints 0) by
      simpa only [mul_comm _ (2 : ℤ)] using Arithmetic.mul_eval r (Arithmetic.endpoints 0) 2]
  push_cast
  ring

theorem cost_ord (r : MonodromyRecord) :
    D' (opOrdinary r 2) - (opOrdinary r 2).eval cost =
      2 * transportGain r 0 + r.eval centralTrivialSingleton := by
  let g := fun x ↦ heads 0 0 x + heads 1 0 x + heads 2 1 x
  have he : (fun x ↦ (ordinaryRay 2 x).eval (heads 1 0) + (ordinaryRay 2 x).eval cost) =
      fun x ↦ 2 * g x - centralTrivialSingleton x := by
    funext x
    cases x with
    | defect => rfl
    | block i c n =>
      cases n with
      | zero => fin_cases i <;> fin_cases c <;> rfl
      | succ n =>
        simp only [ordinaryRay, StabilizerStripping.tensor_two_eval _ _ (n + 2) 0 (by omega),
          Nat.add_zero, Nat.add_sub_cancel]
        have e : osc ((n : ℤ) + 2 + 2) = -osc (n + 2) := osc_add_two _
        fin_cases i <;> fin_cases c <;>
          simp [g, heads, cost, centralTrivialSingleton, flipSector, e]
  have h₂ : r.eval g = head r 0 0 + head r 1 0 + head r 2 1 := by
    unfold g head
    rw [Arithmetic.plus_eval, Arithmetic.plus_eval]
  have h₁ : head (opOrdinary r 2) 1 0 + (opOrdinary r 2).eval cost =
      2 * r.eval g - r.eval centralTrivialSingleton := by
    change r.eval (fun x ↦ (ordinaryRay 2 x).eval (heads 1 0)) +
      r.eval (fun x ↦ (ordinaryRay 2 x).eval cost) = _
    rw [← Arithmetic.plus_eval, he]
    simpa only [neg_one_mul, ← sub_eq_add_neg] using r.linear g centralTrivialSingleton 2 (-1)
  rw [h₂] at h₁
  rw [D', transportGain_eq, tt, tt, rk_ordinary, extra_ordinary]
  change _ = 2 * (_ - (head r 0 0 + head r 1 0 + head r 2 1)) + _
  push_cast
  linarith

theorem cos_match (hr : Balanced r) (h : opOrdinary s 2 = op r 2) :
    2 * transportGain s 0 + s.eval centralTrivialSingleton = 0 := by
  rw [← cost_ord, h, cost_op hr, sub_self]

def firstTest (a : Fin 4) (i : Fin 3) (c : Bool) : Test :=
  fun x ↦ 2 * parabolic (oddSign a) x + point i (sector c) 0 x

theorem first_visible (a : Fin 4) (i : Fin 3) (c : Bool) : Visible (firstTest a i c) := by
  have ha := visible_gain a
  have hb := visible_head i (sector c) (by cases c <;> decide)
  apply visible_defect _ _ (by simp [firstTest, parabolic, heads, extra, rankTest, point])
  · intro m b n hn
    have e := ha.tail m b n hn
    have f := hb.tail m b n hn
    simp only [Flat, firstTest] at *
    linear_combination 2 * e + f
  intro m n
  unfold firstTest
  rw [ha.other m n, hb.other m n]
  ring

theorem first_ne (hr : Balanced r) (hs : Balanced s) (F : Frame)
    (h : ∀ a i c, s.eval (firstTest a i c) ≠ 0) :
    opOrdinary (F.put s) 2 ≠ op r 2 := by
  intro he
  obtain ⟨a, -, -, ha⟩ := F.step_put hs 0
  have hf := cos_match hr he
  rw [ha, Frame.singleton, transportGain_eq_conference] at hf
  apply h a (F.perm.symm 1) (F.bits (F.perm.symm 1))
  unfold firstTest
  rw [Arithmetic.plus_eval]
  rw [show s.eval (fun x ↦ 2 * parabolic (oddSign a) x) =
    2 * s.eval (parabolic (oddSign a)) by
      simpa only [mul_comm _ (2 : ℤ)] using Arithmetic.mul_eval s (parabolic (oddSign a)) 2]
  exact hf

end

end Paley.Arithmetic.MellinBlocks.Radial
