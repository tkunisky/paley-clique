/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinBlocksDispersion
import all Paley.Arithmetic.MonodromyDescent
import Mathlib.Tactic

/-!
Length sums at a mark and their transformation under a change of coordinates.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks

open MonodromyRecord Finset

noncomputable section

open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping

def countAt (i c : Fin 3) (f : ℕ → ℤ) : Test
  | .defect => 0
  | .block j a n => if j = i ∧ a = c then f (n + 1) else 0

def tally (r : MonodromyRecord) (i c : Fin 3) (f : ℕ → ℤ) := r.eval (countAt i c f)
def part (r : MonodromyRecord) (i c : Fin 3) := tally r i c (fun n ↦ n)

theorem tally_one (r : MonodromyRecord) (i c : Fin 3) :
    tally r i c (fun _ ↦ 1) = head r i c := rfl

theorem tally_linear (r : MonodromyRecord) (i c : Fin 3) (f g : ℕ → ℤ) (a b : ℤ) :
    tally r i c (fun n ↦ a * f n + b * g n) = a * tally r i c f + b * tally r i c g := by
  unfold tally
  rw [← r.linear]
  congr 1
  funext x
  cases x <;> simp only [countAt, mul_zero, add_zero]
  split <;> ring

theorem tally_sub (r : MonodromyRecord) (i c : Fin 3) (f g : ℕ → ℤ) :
    tally r i c (fun n ↦ f n - g n) = tally r i c f - tally r i c g := by
  simpa only [one_mul, neg_one_mul, sub_eq_add_neg] using tally_linear r i c f g 1 (-1)

theorem tally_add (r : MonodromyRecord) (i c : Fin 3) (f g : ℕ → ℤ) :
    tally r i c (fun n ↦ f n + g n) = tally r i c f + tally r i c g := by
  simpa only [one_mul] using tally_linear r i c f g 1 1

theorem tally_mul (r : MonodromyRecord) (i c : Fin 3) (f : ℕ → ℤ) (a : ℤ) :
    tally r i c (fun n ↦ a * f n) = a * tally r i c f := by
  simpa only [zero_mul, add_zero] using tally_linear r i c f f a 0

theorem tally_ext (r : MonodromyRecord) (i c : Fin 3) {f g : ℕ → ℤ}
    (h : ∀ n, 0 < n → f n = g n) : tally r i c f = tally r i c g := by
  unfold tally
  congr 1
  funext x
  cases x with
  | defect => rfl
  | block j a n => simp only [countAt, h _ (Nat.succ_pos n)]

variable {r s : MonodromyRecord} {i c : Fin 3}

theorem head_part (hr : r.Nonnegative) (i c : Fin 3) : head r i c ≤ part r i c := by
  apply Arithmetic.eval_le hr
  rintro (_ | ⟨j,a,n⟩)
  · exact le_rfl
  simp only [heads, countAt]
  split <;> omega

theorem part_nonneg (hr : r.Nonnegative) (i c : Fin 3) : 0 ≤ part r i c := by
  apply eval_nonneg hr
  rintro (_ | ⟨j,a,n⟩)
  · exact le_rfl
  simp only [countAt]
  split <;> omega

theorem part_sum (hr : r.Nonnegative) (i : Fin 3) : part r i 0 + part r i 1 ≤ rk r i := by
  unfold part tally
  rw [← Arithmetic.plus_eval]
  apply Arithmetic.eval_le hr
  rintro (_ | ⟨j,a,n⟩)
  · exact le_rfl
  simp only [countAt, rankTest]
  split_ifs <;> omega

theorem part_le (hr : r.Nonnegative) (i c : Fin 3) : part r i c ≤ rk r i := by
  apply Arithmetic.eval_le hr
  rintro (_ | ⟨j,a,n⟩)
  · exact le_rfl
  simp only [countAt, rankTest]
  split_ifs <;> omega

theorem parabolic_heads (hr : physical r) :
    head r 0 0 + head r 2 0 ≤ D' r := by
  have h := Arithmetic.physical_even hr 0
  rw [eval_parabolic] at h
  change 0 ≤ tt r - (head r 0 0 + head r 1 0 + head r 2 0) at h
  unfold D'
  omega

theorem first_le (hr : Cofactor r) : head r 0 0 ≤ D' r := by
  have h : 0 ≤ head r 2 0 := by
    apply eval_nonneg hr.1
    rintro (_ | ⟨j,a,n⟩)
    · exact le_rfl
    simp only [heads]
    split <;> decide
  exact le_trans (le_add_of_nonneg_right h) (parabolic_heads hr.2.2.2)

theorem Frame.tally_put (P : Frame) (r : MonodromyRecord) (i c : Fin 3) (f : ℕ → ℤ) :
    tally (P.put r) (P.perm i) (fl (P.bits i) c) f = tally r i c f := by
  rw [tally, put, eval_opTwist, tally]
  congr 1
  funext x
  cases x with
  | defect => rfl
  | block j a n =>
    simp only [twistAtom, countAt, EmbeddingLike.apply_eq_iff_eq]
    by_cases h : j = i
    · subst j
      simp [fl_inj]
    simp [h]

theorem Frame.part_put (P : Frame) (r : MonodromyRecord) (i c : Fin 3) :
    part (P.put r) (P.perm i) (fl (P.bits i) c) = part r i c := P.tally_put r i c _

theorem Frame.head_put (P : Frame) (r : MonodromyRecord) (i c : Fin 3) :
    head (P.put r) (P.perm i) (fl (P.bits i) c) = head r i c := by
  rw [← tally_one, ← tally_one, tally_put]

theorem Frame.size_put (P : Frame) (hr : Balanced r) : rk (P.put r) 0 = rk r 0 := by
  rw [put, rk_opTwist, hr]

def sides (f g : ℕ → ℤ) : Test := fun x ↦ countAt 0 0 f x + countAt 2 0 g x

theorem sides_weight (f g : ℕ → ℤ) (t : ℤ → ℤ) (ht : t 0 = 0)
    (hf : ∀ k : ℕ, 0 < k → f k = t (-k)) (hg : ∀ k : ℕ, 0 < k → g k = t k) (w : ℤ) :
    (weightBlock w).eval (sides f g) = t w := by
  unfold weightBlock
  split <;> cases h : w.natAbs <;>
    norm_num [shorten, sides, countAt, hf _ (Nat.succ_pos _), hg _ (Nat.succ_pos _)] <;>
    first | rw [show w = 0 by omega, ht] | congr 1; omega

theorem GridBound.apply {d : ℕ} {a : ℤ} {t : ℤ → ℤ} (h : GridBound t d a)
    (hr : Cofactor r) (f g : ℕ → ℤ) (ht : t 0 = 0)
    (hf : ∀ k : ℕ, 0 < k → f k = t (-k)) (hg : ∀ k : ℕ, 0 < k → g k = t k) :
    a * D' (opMellin r d) ≤ tally (opMellin r d) 0 0 f + tally (opMellin r d) 2 0 g := by
  have hw (w : ℤ) : a * d ≤ (progression d w).eval (sides f g) := by
    rw [progression, Arithmetic.eval_series]
    refine (h (w - 2 * (d - 1 : ℤ))).trans (le_of_eq ?_)
    apply sum_congr rfl
    intro j _
    rw [sides_weight f g t ht hf hg]
    congr 1
    ring
  have hc (c : Fin 3) (n : ℕ) : sides f g (.block 1 c n) = 0 := by simp [sides, countAt]
  rw [tally, tally, ← Arithmetic.plus_eval]
  change _ ≤ (opMellin r d).eval (sides f g)
  rw [mellin_dim hr.2.1, ← mul_assoc, Arithmetic.mellin_eval r d _ (hc 0 0),
    Arithmetic.dim_split, mul_comm (a * d), add_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (hw 0) (Arithmetic.physical_even hr.2.2.2 0))
  rw [← Arithmetic.mul_eval]
  apply Arithmetic.eval_le hr.1
  rintro (_ | ⟨m,c,n⟩)
  · simp [Arithmetic.endpoints, heads, mellinLocal, sides, countAt]
  by_cases hm : m = 1
  · subst m
    simp [mellinLocal, Arithmetic.tensor_const _ _ _ _ _ _ 0 (hc _), Arithmetic.endpoints, heads]
  by_cases h0 : c = 0
  · subst c
    have he : Arithmetic.endpoints 0 (.block m 0 n) = 1 := by
      fin_cases m <;> first | rfl | contradiction
    rw [he, one_mul, mellinLocal, ite_eq_right hm, ite_eq_left rfl]
    exact hw _
  simp [mellinLocal, hm, h0, sides, countAt, Arithmetic.endpoints, heads]

end

end Paley.Arithmetic.MellinBlocks
