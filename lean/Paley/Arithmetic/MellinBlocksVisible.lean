/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinBlocksDetection
public import Paley.Arithmetic.MellinBlocksTrials
import all Paley.Arithmetic.MonodromyDescent
import Mathlib.Tactic

/-!
Affine tests detected on quadratic block records
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks

open MonodromyRecord Finset

noncomputable section

open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping
open AppendixAUnified AppendixAPreparation
open AppendixAWeil AppendixAWeil.QuadraticVariation

/-- A balanced witness supported on the two quadratic sectors survives arbitrary
valid prefixes. The third sector can contribute only a multiple of its rank. -/
structure Visible (y : Test) : Prop where
  tail : Tail 2 y
  other : LengthOnly y
  witness : ∃ r : MonodromyRecord, Balanced r ∧ r.eval y ≠ 0 ∧
    ∀ a, r.eval (supplement a) = 0

variable {y : Test}

theorem Visible.adjust (h : Visible y) (d : ℕ) (hd : 0 < d) (a : Fin 3 → ℤ) :
    Tail 2 (fun x ↦ d * y x - supplement a x) ∧
      ∃ r : MonodromyRecord, Balanced r ∧ r.eval (fun x ↦ d * y x - supplement a x) ≠ 0 := by
  obtain ⟨r, hr, hv, hs⟩ := h.witness
  refine ⟨?_, r, hr, ?_⟩
  · have ht := (h.tail.mul d).sub ((supplement_tail a).mono (by decide : 0 ≤ 2))
    simpa only [mul_comm _ (d : ℤ)] using ht
  have he := r.linear y (supplement a) d (-1)
  rw [hs, mul_zero, add_zero] at he
  simp only [neg_one_mul, ← sub_eq_add_neg] at he
  rw [he]
  exact mul_ne_zero (by positivity) hv

theorem Visible.detected (h : Visible y) {w : OpenPath} (hw : ValidDegrees w) :
    ¬ Invisible (pullbackOpenPath w y) := by
  rintro ⟨he, hb⟩
  let z := pullbackOpenPath w y
  let a := fun i ↦ balancedTest z (.block i 2 0)
  have hbal : balancedTest z = supplement a := by
    funext x
    cases x with
    | defect => exact he
    | block i c n =>
      by_cases hc : c = 2
      · subst c
        exact (h.other.path w).balanced i n
      rw [supplement, ite_eq_right hc]
      exact hb _ _ _ hc
  obtain ⟨d, hd, σ, hσ⟩ := supplement_path hw
  let a' := a ∘ σ.symm
  obtain ⟨ht, p, hp, hv⟩ := h.adjust d hd a'
  obtain ⟨r, hr, hn⟩ := pullbackOpenPath_nonvanishing_of_valid ht hw hp hv
  apply hn
  rw [eval_pullbackOpenPath]
  have hs := hσ a'
  have eh : supplement (fun i ↦ d * a' (σ i)) = fun x ↦ d * supplement a x := by
    funext x
    cases x with
    | defect => simp [supplement]
    | block i c n =>
      simp only [a', Function.comp_apply, Equiv.symm_apply_apply, supplement]
      split <;> ring
  rw [eh] at hs
  have hy : r.eval z = r.eval (supplement a) := by
    rw [← hbal, eval_balancedTest_of_balanced hr]
  have h1 := (applyOpenPath r w).linear y (supplement a') d (-1)
  have h2 : (applyOpenPath r w).eval (supplement a') = d * r.eval (supplement a) := by
    rw [← eval_pullbackOpenPath, hs, mul_comm (d : ℤ), ← Arithmetic.mul_eval]
    congr 1
    funext x
    ring
  have hy' : (applyOpenPath r w).eval y = r.eval (supplement a) :=
    (eval_pullbackOpenPath ..).symm.trans hy
  rw [h2, hy'] at h1
  simpa only [neg_one_mul, sub_eq_add_neg, add_neg_cancel] using h1

theorem Visible.detect (h : Visible y) {w : OpenPath} (hw : ValidDegrees w)
    {n : ℕ} (hle : wordComplexity w < n) :
    ∃ g ∈ suite n, g.ray.eval (pullbackOpenPath w y) ≠ 0 :=
  detects_periodic ((pullbackOpenPath_oscOrAffine_of_valid (.inl
    ⟨h.tail, by obtain ⟨r, h₁, h₂, -⟩ := h.witness; exact ⟨r, h₁, h₂⟩⟩) hw).mono
    (by omega : 2 + 2 * wordComplexity w ≤ 1 + 2 * n)) (h.detected hw)

theorem visible_defect (ht : Tail 2 y) (ho : LengthOnly y) (hv : y .defect ≠ 0) : Visible y :=
  ⟨ht, ho, unit .defect, by intro i; fin_cases i <;> rfl, hv, fun _ ↦ rfl⟩

theorem visible_mixed : Visible (mellinPullback 2 r2DivAtomTest) := by
  have h : LengthOnly r2DivAtomTest := by
    intro i n
    fin_cases i <;> simp [r2DivAtomTest]
  exact visible_defect tail_mellinRay_two_r2DivAtomTest (h.mellin 2)
    (by unfold mellinPullback; rw [mellinRay_two_defect_r2DivAtomTest]; decide)

theorem visible_gain (a : Fin 4) : Visible (parabolic (oddSign a)) := by
  refine visible_defect (tail_parabolic _) ?_ (by simp [parabolic, rankTest, heads, extra])
  intro i n
  have he (m : Fin 3) : (2 : Fin 3) ≠ oddSign a m := by unfold oddSign; split <;> decide
  simp [parabolic, rankTest, extra, heads, he]

theorem visible_head (i c : Fin 3) (hc : c ≠ 2) : Visible (point i c 0) := by
  refine ⟨?_, ?_, unit (.block 0 c 0) + unit (.block 1 c 0) + unit (.block 2 c 0), ?_, ?_, ?_⟩
  · intro m a n hn
    simp [Flat, point, show (0 : ℕ) ≠ n by omega]
  · intro m n
    simp [point, Ne.symm hc]
  · intro m
    fin_cases m <;> rfl
  · fin_cases i <;> simp [point]
  intro a
  simp [supplement, hc]

end

end Paley.Arithmetic.MellinBlocks
