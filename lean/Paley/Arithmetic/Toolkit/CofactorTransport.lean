/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.LocalMonodromyAllCases
public import Paley.Arithmetic.LocalMonodromyCones
public import Paley.Arithmetic.MonodromyDescent
public import Paley.Arithmetic.SmallPairCones
public import Paley.Arithmetic.StabilizerStripping
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Appendix C cofactor transport, balanced pullback assembly, and `thm:open` interface

This file connects `Paley.Arithmetic.StabilizerStripping`, `Paley.Arithmetic.MonodromyDescent`,
`Paley.Arithmetic.SmallPairCones`, and `Paley.Arithmetic.LocalMonodromyAllCases` into the next
layer of Appendix C (`lem:descent`, `lem:pull`, and `thm:open` in `paper.tex`):

1. **Cofactor and amplitude transport (`CofactorTransport`):** word reduction and involution
 conjugation on `List (Fin 4)` (preserving length parity and shortening matching boundary
 letters), suffix stabilizer stripping, cumulative gain and `2 ^ L` total-dimension bounds
 along conference words, conference-word pullback preserving affine tails and strict 2-adic
 valuation gaps, full-generality oriented Mellin first-gain positivity (`e ≥ 2`), general
 Mellin-to-Mellin reversal exclusion, and unified mixed-switch exclusion combining all
 `412 = 409 + 3` kernel-verified local-monodromy cones with `(2, 2)` separation.
2. **Balanced-rank corrections and `lem:pull` assembly (`BalancedPullback`):** the singleton
 balancing projection `balanceRecord` and balanced test extension `balancedTest`, exact
 characterization of the balanced-lattice kernel as rank corrections, the odd-extension
 symmetric-sum identity for `tensor`, complete ordinary pullback nonvanishing and odd-`d`
 modulo-2 value preservation , exact `opMellin` vs. `opRawMellin`
 balanced-rank correction and quadratic `d ^ 2` rank bound, and composite Appendix C word
 bookkeeping proving the `2 * L` linear cutoff bound (, ), strict
 extra-defect growth , and exponential `4 ^ L` total-dimension growth
 .
3. **Abstract sheaf-to-trace interface for `thm:open` (`OpenWordBound`):** the exhaustive
 `LocalObstruction` refutation `no_localObstruction`, the minimal moving-point specialization
 structure `AppendixASheafData`, and the end-to-end conditional trace-cancellation theorem
 `open_word_cancellation_of_sheafData` giving an explicit `C * 32 ^ L / √q` bound.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.AppendixACofactor

open Paley.Arithmetic MonodromyRecord StabilizerStripping

/-! ## Basic linear evaluation helpers -/

private theorem plus_eval (r : MonodromyRecord) (f g : Test) :
    r.eval (fun x => f x + g x) = r.eval f + r.eval g := by
  simpa only [one_mul] using r.linear f g 1 1

private theorem minus_eval (r : MonodromyRecord) (f g : Test) :
    r.eval (fun x => f x - g x) = r.eval f - r.eval g := by
  simpa only [one_mul, neg_one_mul, sub_eq_add_neg] using r.linear f g 1 (-1)

private theorem mul_eval (r : MonodromyRecord) (f : Test) (z : ℤ) :
    r.eval (fun x => f x * z) = r.eval f * z := by
  simpa only [mul_comm z, zero_mul, add_zero] using r.linear f extra z 0

private theorem left_mul_eval (r : MonodromyRecord) (z : ℤ) (f : Test) :
    r.eval (fun x => z * f x) = z * r.eval f := by
  simpa only [zero_mul, add_zero] using r.linear f extra z 0

private theorem zero_eval (r : MonodromyRecord) : r.eval (fun _ => 0) = 0 := by
  simpa only [zero_mul, add_zero] using r.linear extra extra 0 0

private theorem eval_le {r : MonodromyRecord} (hr : r.Nonnegative) {f g : Test}
    (h : ∀ x, f x ≤ g x) : r.eval f ≤ r.eval g := by
  induction hr with
  | zero => exact le_rfl
  | cons x _ ih => exact add_le_add (h x) ih

private theorem eval_series (f : ℕ → MonodromyRecord) (n : ℕ) (y : Test) :
    (series f n).eval y = ∑ j ∈ Finset.range n, (f j).eval y := by
  induction n with
  | zero => simp [series]
  | succ n ih => rw [series, eval_add, ih, Finset.sum_range_succ]

private theorem tensor_eval_eq_zero {i c : Fin 3} (k d o : ℕ) {y : Test}
    (hy : ∀ n, y (.block i c n) = 0) :
    (tensor i c k d o).eval y = 0 := by
  rw [tensor, eval_series]
  exact Finset.sum_eq_zero fun _ _ => hy _

private theorem progression_eval_eq_zero (d : ℕ) (w : ℤ) {y : Test}
    (h₀ : ∀ n, y (.block 0 0 n) = 0) (h₂ : ∀ n, y (.block 2 0 n) = 0) :
    (progression d w).eval y = 0 := by
  rw [progression, eval_series]
  apply Finset.sum_eq_zero
  intro j _
  generalize w + 4 * (j : ℤ) - 2 * ((d : ℤ) - 1) = z
  unfold weightBlock
  split_ifs <;> cases z.natAbs <;> simp [shorten, h₀, h₂]

private theorem rank_nonneg {r : MonodromyRecord} (hr : r.Nonnegative) (i : Fin 3) :
    0 ≤ rk r i := by
  apply eval_nonneg hr
  rintro (_ | ⟨m, _, n⟩)
  · exact le_rfl
  · simp only [rankTest]
    split_ifs <;> omega

private theorem head_nonneg {r : MonodromyRecord} (hr : r.Nonnegative) (i c : Fin 3) :
    0 ≤ head r i c := by
  apply eval_nonneg hr
  rintro (_ | ⟨m, b, _⟩)
  · exact le_rfl
  · simp only [heads]
    split_ifs <;> omega

private theorem physical_even_apply {r : MonodromyRecord} (hp : physical r) (a : Fin 4) :
    0 ≤ r.eval (parabolic (evenSign a)) := by
  have h := hp a.val
  rw [physTest] at h
  split_ifs at h with hlt
  · exact h
  · exact absurd a.isLt hlt

/-! ## Part 1: Cofactor, word-reduction, and amplitude transport (`CofactorTransport`) -/

section CofactorTransport

/-! ### Involution-word reversal, reduction, and conjugation -/

/-- Reversing a chronological conference word inverts `runWord`. -/
theorem runWord_reverse_involution (r : MonodromyRecord) (w : List (Fin 4)) :
    runWord (runWord r w) w.reverse = r := by
  induction w generalizing r with
  | nil => rfl
  | cons a w ih =>
    rw [runWord, List.reverse_cons, runWord_append, ih (step r a), runWord, runWord,
      conferenceStep_involutive]

theorem step_injective (a : Fin 4) : Function.Injective (fun r : MonodromyRecord => step r a) := by
  intro r s h
  have h2 := congrArg (fun t => step t a) h
  simpa only [conferenceStep_involutive] using h2

theorem runWord_injective (w : List (Fin 4)) :
    Function.Injective (fun r : MonodromyRecord => runWord r w) := by
  intro r s h
  have h2 := congrArg (fun t => runWord t w.reverse) h
  simpa only [runWord_reverse_involution] using h2

theorem runWord_eq_iff_eq_runWord_reverse (r s : MonodromyRecord) (w : List (Fin 4)) :
    runWord r w = s ↔ r = runWord s w.reverse := by
  constructor
  · rintro rfl
    exact (runWord_reverse_involution r w).symm
  · rintro rfl
    simpa only [List.reverse_reverse] using runWord_reverse_involution s w.reverse

/-- Prepend a conference letter `a` to a reduced word, canceling `a :: a` if present. -/
def reduceStep (a : Fin 4) : List (Fin 4) → List (Fin 4)
  | [] => [a]
  | b :: w => if a = b then w else a :: b :: w

/-- Free-involution reduction of a conference word . -/
def reduceWord : List (Fin 4) → List (Fin 4)
  | [] => []
  | a :: w => reduceStep a (reduceWord w)

/-- Reduced conjugate of a conference word `w` by an involution letter `a`. -/
def conjWord (a : Fin 4) (w : List (Fin 4)) : List (Fin 4) :=
  reduceWord (a :: (w ++ [a]))

theorem reduceStep_reduced {a : Fin 4} {w : List (Fin 4)} (hw : ReducedWord w) :
    ReducedWord (reduceStep a w) := by
  cases w with
  | nil => simp [reduceStep, ReducedWord]
  | cons b rest =>
    simp only [reduceStep]
    split_ifs with h
    · exact hw.2
    · exact ⟨by simpa using Ne.symm h, hw⟩

theorem reduceWord_reduced (w : List (Fin 4)) : ReducedWord (reduceWord w) := by
  induction w with
  | nil => trivial
  | cons a w ih => exact reduceStep_reduced ih

theorem runWord_reduceStep (r : MonodromyRecord) (a : Fin 4) (w : List (Fin 4)) :
    runWord r (reduceStep a w) = runWord (step r a) w := by
  cases w with
  | nil => rfl
  | cons b rest =>
    simp only [reduceStep]
    split_ifs with h
    · subst h
      rw [runWord, conferenceStep_involutive]
    · rfl

theorem runWord_reduceWord (r : MonodromyRecord) (w : List (Fin 4)) :
    runWord r (reduceWord w) = runWord r w := by
  induction w generalizing r with
  | nil => rfl
  | cons a w ih =>
    rw [reduceWord, runWord_reduceStep, ih, runWord]

theorem reduceStep_length_le (a : Fin 4) (w : List (Fin 4)) :
    (reduceStep a w).length ≤ w.length + 1 := by
  cases w with
  | nil => simp [reduceStep]
  | cons b rest =>
    simp only [reduceStep]
    split_ifs
    · simp; omega
    · simp

theorem reduceStep_length_mod_two (a : Fin 4) (w : List (Fin 4)) :
    (reduceStep a w).length % 2 = (w.length + 1) % 2 := by
  cases w with
  | nil => simp [reduceStep]
  | cons b rest =>
    simp only [reduceStep]
    split_ifs
    · simp; omega
    · simp

theorem reduceWord_length_le (w : List (Fin 4)) : (reduceWord w).length ≤ w.length := by
  induction w with
  | nil => exact le_rfl
  | cons a w ih =>
    rw [reduceWord]
    exact (reduceStep_length_le a (reduceWord w)).trans (Nat.add_le_add_right ih 1)

/-- Canceling consecutive duplicate involutions preserves word-length parity. -/
theorem reduceWord_length_mod_two (w : List (Fin 4)) :
    (reduceWord w).length % 2 = w.length % 2 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [reduceWord, reduceStep_length_mod_two, List.length_cons]
    omega

theorem reduceWord_eq_of_reduced {w : List (Fin 4)} (hw : ReducedWord w) :
    reduceWord w = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [reduceWord, ih hw.2]
    cases w with
    | nil => rfl
    | cons b rest =>
      have hne : a ≠ b := by
        intro h
        subst h
        exact hw.1 rfl
      simp [reduceStep, hne]

theorem reduceWord_cons_self (a : Fin 4) (w : List (Fin 4)) :
    reduceWord (a :: a :: w) = reduceWord w := by
  have hred := reduceWord_reduced w
  cases hw : reduceWord w with
  | nil => simp [reduceWord, hw, reduceStep]
  | cons b rest =>
    simp only [reduceWord, hw, reduceStep]
    split_ifs with h
    · subst h
      rw [hw] at hred
      cases rest with
      | nil => simp
      | cons c rest' =>
        have hne : a ≠ c := by
          intro hc
          subst hc
          exact hred.1 rfl
        simp [hne]
    · simp

theorem reduceWord_append_singleton_self (w : List (Fin 4)) (a : Fin 4) :
    reduceWord ((w ++ [a]) ++ [a]) = reduceWord w := by
  induction w with
  | nil => simp [reduceWord, reduceStep]
  | cons b w ih =>
    simp only [List.cons_append, reduceWord]
    rw [ih]

theorem runWord_conjWord (r : MonodromyRecord) (a : Fin 4) (w : List (Fin 4)) :
    runWord r (conjWord a w) = step (runWord (step r a) w) a := by
  rw [conjWord, runWord_reduceWord, runWord, runWord_append, runWord, runWord]

theorem conjWord_reduced (a : Fin 4) (w : List (Fin 4)) : ReducedWord (conjWord a w) :=
  reduceWord_reduced _

theorem conjWord_length_mod_two (a : Fin 4) (w : List (Fin 4)) :
    (conjWord a w).length % 2 = w.length % 2 := by
  rw [conjWord, reduceWord_length_mod_two]
  simp only [List.length_cons, List.length_append, List.length_nil]
  omega

theorem conjWord_length_le (a : Fin 4) (w : List (Fin 4)) :
    (conjWord a w).length ≤ w.length + 2 := by
  unfold conjWord
  have h := reduceWord_length_le (a :: (w ++ [a]))
  simp only [List.length_cons, List.length_append, List.length_nil] at h
  omega

/-- Conjugating a word whose first and last letters both equal `a` strictly shortens it by at
least two letters. -/
theorem conjWord_length_lt_of_matching_ends (a : Fin 4) (mid : List (Fin 4)) :
    (conjWord a (a :: (mid ++ [a]))).length < (a :: (mid ++ [a])).length := by
  have h1 : conjWord a (a :: (mid ++ [a])) = reduceWord mid := by
    rw [conjWord, List.cons_append, reduceWord_cons_self, reduceWord_append_singleton_self]
  rw [h1]
  have hle := reduceWord_length_le mid
  simp only [List.length_cons, List.length_append, List.length_nil]
  omega

theorem ReducedWord.append_singleton {w : List (Fin 4)} {a : Fin 4}
    (hw : ReducedWord w) (hlast : w.getLast? ≠ some a) :
    ReducedWord (w ++ [a]) := by
  induction w with
  | nil => simp [ReducedWord]
  | cons b rest ih =>
    cases rest with
    | nil =>
      have hne : b ≠ a := by
        intro h
        subst h
        exact hlast rfl
      simpa [ReducedWord] using Ne.symm hne
    | cons c rest' =>
      simp only [List.cons_append, ReducedWord] at hw ⊢
      refine ⟨hw.1, ih hw.2 ?_⟩
      simpa using hlast

/-- Reversing a reduced conference word preserves reducedness. -/
theorem ReducedWord.reverse {w : List (Fin 4)} (hw : ReducedWord w) :
    ReducedWord w.reverse := by
  induction w with
  | nil => trivial
  | cons a w ih =>
    rw [List.reverse_cons]
    exact ReducedWord.append_singleton (ih hw.2) (by rw [List.getLast?_reverse]; exact hw.1)

/-! ### Prefix and suffix stabilizer stripping length accounting -/

theorem stripStabilizer_length_add (i c : Fin 3) (w : List (Fin 4)) :
    (stabilizerPrefix i c w).length + (stripStabilizer i c w).length = w.length := by
  have h := congrArg List.length (stabilizerPrefix_append_stripStabilizer i c w)
  simpa only [List.length_append] using h

theorem stripStabilizer_length_lt_of_head_eq (i c : Fin 3) (a : Fin 4) (rest : List (Fin 4))
    (ha : letterSign a i = c) :
    (stripStabilizer i c (a :: rest)).length < (a :: rest).length := by
  rw [stripStabilizer, ite_eq_left_iff.mpr (fun h => absurd ha h)]
  exact Nat.lt_succ_of_le (stripStabilizer_length_le i c rest)

/-- Strip trailing chronological conference letters stabilizing the axis `(i, c)`. -/
def stripStabilizerSuffix (i c : Fin 3) (w : List (Fin 4)) : List (Fin 4) :=
  (stripStabilizer i c w.reverse).reverse

/-- Trailing suffix of stabilizer letters removed by `stripStabilizerSuffix`. -/
def stabilizerSuffix (i c : Fin 3) (w : List (Fin 4)) : List (Fin 4) :=
  (stabilizerPrefix i c w.reverse).reverse

theorem stripStabilizerSuffix_append (i c : Fin 3) (w : List (Fin 4)) :
    stripStabilizerSuffix i c w ++ stabilizerSuffix i c w = w := by
  unfold stripStabilizerSuffix stabilizerSuffix
  rw [← List.reverse_append, stabilizerPrefix_append_stripStabilizer, List.reverse_reverse]

theorem stabilizerSuffix_mem (i c : Fin 3) (w : List (Fin 4)) :
    ∀ a ∈ stabilizerSuffix i c w, letterSign a i = c := by
  intro a ha
  unfold stabilizerSuffix at ha
  rw [List.mem_reverse] at ha
  exact stabilizerPrefix_mem i c w.reverse a ha

theorem stripStabilizerSuffix_getLast?_ne (i c : Fin 3) (w : List (Fin 4)) (a : Fin 4)
    (h : (stripStabilizerSuffix i c w).getLast? = some a) :
    oddSign a i ≠ c := by
  unfold stripStabilizerSuffix at h
  rw [List.getLast?_reverse] at h
  exact stripStabilizer_head?_ne i c w.reverse a h

theorem stripStabilizerSuffix_reduced {i c : Fin 3} {w : List (Fin 4)} (hw : ReducedWord w) :
    ReducedWord (stripStabilizerSuffix i c w) :=
  ReducedWord.reverse (stripStabilizer_reduced (ReducedWord.reverse hw)).2

theorem stripStabilizerSuffix_length_le (i c : Fin 3) (w : List (Fin 4)) :
    (stripStabilizerSuffix i c w).length ≤ w.length := by
  unfold stripStabilizerSuffix
  rw [List.length_reverse]
  simpa only [List.length_reverse] using stripStabilizer_length_le i c w.reverse

/-! ### Cofactor, rank, defect, and cumulative gain transport along words -/

theorem extra_step (r : MonodromyRecord) (a : Fin 4) :
    (step r a).eval extra = r.eval extra := by
  change r.eval (fun x => (conferenceRay a x).eval extra) = r.eval extra
  congr 1
  funext x
  cases x with
  | defect => rfl
  | block m c n =>
    simp only [conferenceRay, eval_add, eval_scale, eval_unit, extra, mul_zero, add_zero]
    cases n <;> simp only [move] <;> split_ifs <;> rfl

theorem extra_runWord (r : MonodromyRecord) (w : List (Fin 4)) :
    (runWord r w).eval extra = r.eval extra := by
  induction w generalizing r with
  | nil => rfl
  | cons a w ih => rw [runWord, ih, extra_step]

theorem balanced_runWord {r : MonodromyRecord} (br : Balanced r) (w : List (Fin 4)) :
    Balanced (runWord r w) := by
  induction w generalizing r with
  | nil => exact br
  | cons a w ih => exact ih (balanced_conference br a)

theorem extra_orient (r : MonodromyRecord) (i : Fin 3) (c f : Bool) :
    (orient r i c f).eval extra = r.eval extra := by
  simp only [orient, opTransport, MonodromyRecord.bind]
  congr 1
  funext x
  cases x <;> rfl

theorem balanced_orient {r : MonodromyRecord} (br : Balanced r) (i : Fin 3) (c f : Bool) :
    Balanced (orient r i c f) :=
  balanced_transport br i c f

theorem rk_orient {r : MonodromyRecord} (br : Balanced r) (i j : Fin 3) (c f : Bool) :
    rk (orient r i c f) j = rk r 0 :=
  (rk_transport r i j c f).trans (br (exchange i j))

theorem tt_orient {r : MonodromyRecord} (br : Balanced r) (i : Fin 3) (c f : Bool) :
    tt (orient r i c f) = tt r := by
  rw [tt, tt, rk_orient br, extra_orient]

theorem rk_step (r : MonodromyRecord) (a : Fin 4) (i : Fin 3) :
    rk (step r a) i = rk r i + transportGain r a := by
  rw [step, rk_conference, transportGain_eq_conference]

theorem tt_step (r : MonodromyRecord) (a : Fin 4) :
    tt (step r a) = tt r + transportGain r a := by
  unfold transportGain
  omega

/-- Cumulative rank/dimension gain along a chronological conference word `w`. -/
def wordGain (r : MonodromyRecord) : List (Fin 4) → ℤ
  | [] => 0
  | a :: w => transportGain r a + wordGain (step r a) w

theorem tt_runWord (r : MonodromyRecord) (w : List (Fin 4)) :
    tt (runWord r w) = tt r + wordGain r w := by
  induction w generalizing r with
  | nil => simp [runWord, wordGain]
  | cons a w ih =>
    rw [runWord, wordGain, ih, tt_step]
    ring

theorem rk_runWord (r : MonodromyRecord) (w : List (Fin 4)) (i : Fin 3) :
    rk (runWord r w) i = rk r i + wordGain r w := by
  induction w generalizing r with
  | nil => simp [runWord, wordGain]
  | cons a w ih =>
    rw [runWord, wordGain, ih, rk_step]
    ring

theorem wordGain_append (r : MonodromyRecord) (p q : List (Fin 4)) :
    wordGain r (p ++ q) = wordGain r p + wordGain (runWord r p) q := by
  induction p generalizing r with
  | nil => simp [wordGain, runWord]
  | cons a p ih =>
    simp only [List.cons_append, wordGain, runWord, ih]
    ring

theorem wordGain_reverse (r : MonodromyRecord) (w : List (Fin 4)) :
    wordGain (runWord r w) w.reverse = -wordGain r w := by
  have h1 := tt_runWord (runWord r w) w.reverse
  rw [runWord_reverse_involution, tt_runWord] at h1
  omega

/-- A single conference step on a nonnegative record has gain at most `tt r` and therefore
at most doubles `r + E` . -/
theorem transportGain_le_tt {r : MonodromyRecord} (hr : r.Nonnegative) (a : Fin 4) :
    transportGain r a ≤ tt r := by
  rw [transportGain_eq]
  have h0 := head_nonneg hr 0 (oddSign a 0)
  have h1 := head_nonneg hr 1 (oddSign a 1)
  have h2 := head_nonneg hr 2 (oddSign a 2)
  omega

theorem tt_step_le_two_mul {r : MonodromyRecord} (hr : r.Nonnegative) (a : Fin 4) :
    tt (step r a) ≤ 2 * tt r := by
  rw [tt_step]
  have h := transportGain_le_tt hr a
  omega

/-- Every intermediate record along a chronological conference word is nonnegative. -/
def NonnegativeChain (r : MonodromyRecord) : List (Fin 4) → Prop
  | [] => r.Nonnegative
  | a :: w => r.Nonnegative ∧ NonnegativeChain (step r a) w

theorem tt_runWord_le_two_pow {r : MonodromyRecord} {w : List (Fin 4)}
    (hr : NonnegativeChain r w) :
    tt (runWord r w) ≤ (2 : ℤ) ^ w.length * tt r := by
  induction w generalizing r with
  | nil => simp [runWord]
  | cons a w ih =>
    rw [runWord, List.length_cons, pow_succ]
    have h1 := ih hr.2
    have h2 := tt_step_le_two_mul hr.1 a
    have hpow : (0 : ℤ) ≤ (2 : ℤ) ^ w.length := by positivity
    calc tt (runWord (step r a) w)
        ≤ (2 : ℤ) ^ w.length * tt (step r a) := h1
      _ ≤ (2 : ℤ) ^ w.length * (2 * tt r) := mul_le_mul_of_nonneg_left h2 hpow
      _ = (2 : ℤ) ^ w.length * 2 * tt r := by ring

/-! ### Pullback of tests and 2-adic valuation gaps across conference words -/

/-- Pull back a `Test` across a chronological conference word `w`. -/
def wordPullback : List (Fin 4) → Test → Test
  | [], y => y
  | a :: w, y => conferenceStepPullback a (wordPullback w y)

theorem eval_wordPullback (r : MonodromyRecord) (w : List (Fin 4)) (y : Test) :
    r.eval (wordPullback w y) = (runWord r w).eval y := by
  induction w generalizing r with
  | nil => rfl
  | cons a w ih =>
    rw [wordPullback, eval_conferenceStepPullback, ih, runWord]

theorem wordPullback_append (p q : List (Fin 4)) (y : Test) :
    wordPullback (p ++ q) y = wordPullback p (wordPullback q y) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [List.cons_append, wordPullback, ih]

theorem eval_wordPullback_reverse (r : MonodromyRecord) (w : List (Fin 4)) (y : Test) :
    (runWord r w).eval (wordPullback w.reverse y) = r.eval y := by
  rw [eval_wordPullback, runWord_reverse_involution]

theorem tail_wordPullback {b : ℕ} {y : Test} (hy : Tail b y) (w : List (Fin 4)) :
    Tail (b + w.length) (wordPullback w y) := by
  induction w with
  | nil => simpa [wordPullback] using hy
  | cons a w ih =>
    have hfun : wordPullback (a :: w) y =
        fun x => (conferenceRay a x).eval (wordPullback w y) := by
      funext x
      simp only [wordPullback, conferenceStepPullback]
    rw [hfun, List.length_cons, ← Nat.add_assoc]
    exact ih.conference a

/-- Pulling back across any deterministic conference word `w` preserves the balanced lattice
and any strict 2-adic valuation gap witness . -/
theorem balanced_wordPullback_preserves_twoAdicGap (w : List (Fin 4)) (y : Test) (α₁ α₂ : ℤ)
    (v : MonodromyRecord) (bv : Balanced v)
    (hgap : v.eval y ≠ 0 ∧
      (α₁ = 0 ∨ padicValInt 2 (v.eval y) < padicValInt 2 α₁) ∧
      (α₂ = 0 ∨ padicValInt 2 (v.eval y) < padicValInt 2 α₂)) :
    ∃ v' : MonodromyRecord, Balanced v' ∧
      v'.eval (wordPullback w y) = v.eval y ∧
      v'.eval (wordPullback w y) ≠ 0 ∧
      (α₁ = 0 ∨ padicValInt 2 (v'.eval (wordPullback w y)) < padicValInt 2 α₁) ∧
      (α₂ = 0 ∨ padicValInt 2 (v'.eval (wordPullback w y)) < padicValInt 2 α₂) := by
  refine ⟨runWord v w.reverse, balanced_runWord bv w.reverse, ?_, ?_, ?_, ?_⟩
  · rw [eval_wordPullback, show runWord (runWord v w.reverse) w = v by
      simpa only [List.reverse_reverse] using runWord_reverse_involution v w.reverse]
  · rw [eval_wordPullback, show runWord (runWord v w.reverse) w = v by
      simpa only [List.reverse_reverse] using runWord_reverse_involution v w.reverse]
    exact hgap.1
  · rw [eval_wordPullback, show runWord (runWord v w.reverse) w = v by
      simpa only [List.reverse_reverse] using runWord_reverse_involution v w.reverse]
    exact hgap.2.1
  · rw [eval_wordPullback, show runWord (runWord v w.reverse) w = v by
      simpa only [List.reverse_reverse] using runWord_reverse_involution v w.reverse]
    exact hgap.2.2

/-! ### Full-generality oriented Mellin first-gain positivity and reversal exclusion -/

private def orientPullSign (c flip : Bool) (m t : Fin 3) : Fin 3 :=
  if (if m = 0 then flip else if m = 1 then c else flip ^^ c) then flipSector t else t

private theorem head_orient_eq_diag (c f : Bool) (j b t : Fin 3) :
    (if (if (if j = 0 then f else if j = 1 then c else f ^^ c) then flipSector b else b) = t
      then (1 : ℤ) else 0) =
    (if b = orientPullSign c f j t then (1 : ℤ) else 0) := by
  revert c f j b t
  decide

private theorem head_orient_eq (r : MonodromyRecord) (i : Fin 3) (c f : Bool) (m t : Fin 3) :
    head (orient r i c f) (exchange i m) t = head r m (orientPullSign c f m t) := by
  simp only [head, orient, opTransport, MonodromyRecord.bind]
  congr 1
  funext x
  cases x with
  | defect => rfl
  | block j b n =>
    by_cases hj : j = m
    · subst hj
      simp only [eval_unit, heads]
      simpa using head_orient_eq_diag c f j b t
    · have hne : exchange i j ≠ exchange i m := by
        revert i j m hj
        decide
      simp [heads, hne, hj]

/-- Orientation transport conjugates any non-stabilizing conference gain to a standard
non-stabilizing gain (`oddSign b 1 = 1`). -/
theorem orient_gain_exists {r : MonodromyRecord} (br : Balanced r) (i : Fin 3) (c f : Bool)
    (a : Fin 4) (ha : oddSign a i ≠ sector c) :
    ∃ b : Fin 4, oddSign b 1 = 1 ∧ transportGain (orient r i c f) a = transportGain r b := by
  obtain ⟨b, hb, h⟩ : ∃ b : Fin 4, oddSign b 1 = 1 ∧
      ∀ j, orientPullSign c f j (oddSign a (exchange i j)) = oddSign b j := by
    revert ha i c f a
    decide
  refine ⟨b, hb, ?_⟩
  let g : Fin 3 → ℤ := fun j => head (orient r i c f) j (oddSign a j)
  have hg (j : Fin 3) : g (exchange i j) = head r j (oddSign b j) := by
    dsimp only [g]
    rw [head_orient_eq, h]
  rw [transportGain_eq, transportGain_eq, tt_orient br, ← hg 0, ← hg 1, ← hg 2]
  change tt r - (g 0 + g 1 + g 2) = _
  generalize g = k
  fin_cases i <;> simp [exchange] <;> ring

private theorem mellin_eval_of_center_zero (r : MonodromyRecord) (e : ℕ) (y : Test)
    (hy : y (.block 1 0 0) = 0) :
    (opMellin r e).eval y =
      r.eval (fun x => (mellinLocal e x).eval y) +
        r.eval (parabolic (evenSign 0)) * (progression e 0).eval y := by
  simp only [opMellin, MonodromyRecord.bind, mellinRay, rawMellin, eval_add, eval_scale,
    eval_unit, hy, mul_zero, add_zero]
  rw [plus_eval, mul_eval]

private theorem dim_eq_endpoints_add_parabolic (r : MonodromyRecord) :
    D' r = head r 0 0 + head r 2 0 + r.eval (parabolic (evenSign 0)) := by
  rw [eval_parabolic]
  change tt r - head r 1 0 = head r 0 0 + head r 2 0 +
    (tt r - (head r 0 0 + head r 1 0 + head r 2 0))
  omega

private theorem dim_nonneg_of_cofactor {r : MonodromyRecord} (hr : Cofactor r) :
    0 ≤ D' r := by
  rw [dim_eq_endpoints_add_parabolic]
  have h0 := head_nonneg hr.1 0 0
  have h2 := head_nonneg hr.1 2 0
  have hp := physical_even_apply hr.2.2.2 0
  omega

private theorem mellin_endpoint_zero_le {u : MonodromyRecord} (hu : Cofactor u) (e : ℕ) :
    head (opMellin u e) 0 0 + head (opMellin u e) 2 0 ≤ (e : ℤ) * D' u := by
  let y : Test := fun x => heads 0 0 x + heads 2 0 x
  have hy_eval (r : MonodromyRecord) : r.eval y = head r 0 0 + head r 2 0 := plus_eval r _ _
  have hprog (w : ℤ) : (progression e w).eval y ≤ (e : ℤ) := by
    rw [hy_eval]
    exact (progression_head_bounds e w).2
  rw [← hy_eval, mellin_eval_of_center_zero u e y rfl, dim_eq_endpoints_add_parabolic, mul_add]
  have hpar : u.eval (parabolic (evenSign 0)) * (progression e 0).eval y ≤
      (e : ℤ) * u.eval (parabolic (evenSign 0)) :=
    (mul_le_mul_of_nonneg_left (hprog 0) (physical_even_apply hu.2.2.2 0)).trans_eq (mul_comm _ _)
  refine add_le_add ?_ hpar
  rw [← hy_eval, ← left_mul_eval]
  apply eval_le hu.1
  rintro (_ | ⟨m, c, n⟩)
  · simp [mellinLocal, y, heads]
  · by_cases hm : m = 1
    · subst hm
      rw [mellinLocal, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      rw [tensor_eval_eq_zero _ _ _ (fun _ => rfl)]
      simp [y, heads]
    · by_cases hc : c = 0
      · subst hc
        have hy1 : y (.block m 0 n) = 1 := by
          fin_cases m <;> first | contradiction | rfl
        rw [hy1, mul_one, mellinLocal, ite_eq_right_iff.mpr (fun h => absurd h hm),
          ite_eq_left_iff.mpr (fun h => absurd rfl h)]
        exact hprog _
      · simp [mellinLocal, hm, hc, y, heads]

private theorem mellin_endpoint_one_le {u : MonodromyRecord} (hu : Cofactor u) (e : ℕ) :
    head (opMellin u e) 0 1 + head (opMellin u e) 2 1 ≤ (e : ℤ) * D' u := by
  let y : Test := fun x => heads 0 1 x + heads 2 1 x
  have hy_eval (r : MonodromyRecord) : r.eval y = head r 0 1 + head r 2 1 := plus_eval r _ _
  have hprog (w : ℤ) : (progression e w).eval y = 0 :=
    progression_eval_eq_zero e w (fun _ => rfl) (fun _ => rfl)
  have hloc (x : Atom) : (mellinLocal e x).eval y = (e : ℤ) * y x := by
    cases x with
    | defect => simp [mellinLocal, y, heads]
    | block m c n =>
      by_cases hm : m = 1
      · subst hm
        rw [mellinLocal, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
        rw [tensor_eval_eq_zero _ _ _ (fun _ => rfl)]
        simp [y, heads]
      · by_cases hc : c = 0
        · subst hc
          rw [mellinLocal, ite_eq_right_iff.mpr (fun h => absurd h hm),
            ite_eq_left_iff.mpr (fun h => absurd rfl h), hprog]
          simp [y, heads]
        · rw [mellinLocal, ite_eq_right_iff.mpr (fun h => absurd h hm),
            ite_eq_right_iff.mpr (fun h => absurd h hc), eval_scale, eval_unit]
  rw [← hy_eval, mellin_eval_of_center_zero u e y rfl, hprog 0, mul_zero, add_zero]
  simp_rw [hloc]
  rw [left_mul_eval, hy_eval]
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg e)
  have hp2 := physical_even_apply hu.2.2.2 2
  rw [eval_parabolic] at hp2
  change 0 ≤ tt u - (head u 0 1 + head u 1 0 + head u 2 1) at hp2
  unfold D'
  omega

private theorem tensor_eval_heads_le (i c : Fin 3) (k e o : ℕ) (m b : Fin 3) :
    (tensor i c k e o).eval (heads m b) ≤ (k : ℤ) := by
  rw [tensor, eval_series]
  have hle : ∑ _j ∈ Finset.range (min k e),
      (if i = m ∧ c = b then (1 : ℤ) else 0) ≤ (min k e : ℤ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    split_ifs <;> omega
  have hterm : ∀ j ∈ Finset.range (min k e),
      (unit (.block i c (k - e + (e - k) + 2 * j + o))).eval (heads m b) =
        if i = m ∧ c = b then (1 : ℤ) else 0 := by
    intro j _
    rfl
  rw [Finset.sum_congr rfl hterm]
  exact hle.trans (by exact_mod_cast Nat.min_le_left k e)

private theorem mellin_center_one_le {u : MonodromyRecord} (hu : Cofactor u) (e : ℕ) :
    head (opMellin u e) 1 1 ≤ D' u := by
  have hprog (w : ℤ) : (progression e w).eval (heads 1 1) = 0 :=
    progression_eval_eq_zero e w (fun _ => rfl) (fun _ => rfl)
  have hcent : head (opMellin u e) 1 1 ≤ rk u 1 - head u 1 0 := by
    rw [head, mellin_eval_of_center_zero u e (heads 1 1) rfl, hprog 0, mul_zero, add_zero]
    rw [rk, head, ← minus_eval]
    apply eval_le hu.1
    rintro (_ | ⟨m, c, n⟩)
    · simp [mellinLocal, heads, rankTest]
    · by_cases hm : m = 1
      · subst hm
        by_cases hc : c = 0
        · subst hc
          have ht := tensor_eval_heads_le 1 (if e % 2 = 0 then flipSector 0 else 0) n e
            (if (if e % 2 = 0 then flipSector 0 else 0) = 0 then 1 else 0) 1 1
          simp only [mellinLocal, rankTest, heads, ↓reduceIte]
          omega
        · have ht := tensor_eval_heads_le 1 (if e % 2 = 0 then flipSector c else c) (n + 1) e
            (if (if e % 2 = 0 then flipSector c else c) = 0 then 1 else 0) 1 1
          simp [mellinLocal, rankTest, heads, hc]
          omega
      · by_cases hc : c = 0
        · subst hc
          rw [mellinLocal, ite_eq_right_iff.mpr (fun h => absurd h hm),
            ite_eq_left_iff.mpr (fun h => absurd rfl h), hprog]
          simp [rankTest, heads, hm]
        · rw [mellinLocal, ite_eq_right_iff.mpr (fun h => absurd h hm),
            ite_eq_right_iff.mpr (fun h => absurd h hc), eval_scale, eval_unit]
          simp [rankTest, heads, hm]
  rw [hu.2.1 1] at hcent
  have he := hu.2.2.1
  unfold D' tt
  omega

/-- For EVERY `e ≥ 2` and every cofactor `u`, any non-stabilizing first conference step after
`opMellin u e` has strictly positive gain . -/
theorem mellin_first_gain_pos {u : MonodromyRecord} {e : ℕ} (hu : Cofactor u) (he : 2 ≤ e)
    (a : Fin 4) (ha : oddSign a 1 = 1) :
    0 < transportGain (opMellin u e) a := by
  rcases he.eq_or_lt with rfl | hgt
  · exact mellin_two_gain_pos hu.1 hu.2.1 hu.2.2.2 hu.2.2.1 a ha
  · have he3 : (3 : ℤ) ≤ (e : ℤ) := by omega
    have hmod : ((e % 2 : ℕ) : ℤ) ≤ 1 := by omega
    have hl : 2 * ((e : ℤ) + 1) ≤ (e : ℤ) ^ 2 - (e % 2 : ℕ) := by nlinarith
    have hr := mul_le_mul_of_nonneg_right hl (dim_nonneg_of_cofactor hu)
    have hrank := mellin_rank_lower hu.1 hu.2.1 hu.2.2.2 e
    have hrk : (e : ℤ) * D' u + D' u ≤ rk (opMellin u e) 0 := by
      have h2 : 2 * ((e : ℤ) * D' u + D' u) ≤ 2 * rk (opMellin u e) 0 := by
        calc 2 * ((e : ℤ) * D' u + D' u)
            = 2 * ((e : ℤ) + 1) * D' u := by ring
          _ ≤ ((e : ℤ) ^ 2 - (e % 2 : ℕ)) * D' u := hr
          _ ≤ 2 * rk (opMellin u e) 0 := hrank
      omega
    have hcent := mellin_center_one_le hu e
    have hend : head (opMellin u e) 0 (oddSign a 0) + head (opMellin u e) 2 (oddSign a 2) ≤
        (e : ℤ) * D' u := by
      have ha_cases : a = 1 ∨ a = 3 := by
        revert ha
        fin_cases a <;> decide
      rcases ha_cases with rfl | rfl
      · exact mellin_endpoint_zero_le hu e
      · exact mellin_endpoint_one_le hu e
    have hextra : 0 < (e : ℤ) * u.eval extra := mul_pos (by omega) hu.2.2.1
    rw [transportGain_eq, ha, tt, extra_mellin]
    linarith

/-- Oriented form of `mellin_first_gain_pos` for every `e ≥ 2` and every orientation `(i, c, f)`. -/
theorem orient_mellin_first_gain_pos {u : MonodromyRecord} {e : ℕ} (hu : Cofactor u) (he : 2 ≤ e)
    (i : Fin 3) (c f : Bool) (a : Fin 4) (ha : oddSign a i ≠ sector c) :
    0 < transportGain (orient (opMellin u e) i c f) a := by
  obtain ⟨b, hb, hgain⟩ := orient_gain_exists (balanced_mellin u hu.2.1 e) i c f a ha
  rw [hgain]
  exact mellin_first_gain_pos hu he b hb

/-- Full-generality Mellin-to-Mellin reversal exclusion : no nonempty
reduced physical conference word (stripped at both ends) can connect two oriented Mellin
insertions of arbitrary dimensions `e, e' ≥ 2`. -/
theorem mellin_to_mellin_reversal_impossible_all {u u' : MonodromyRecord} {e e' : ℕ}
    {i i' : Fin 3} {c f c' f' : Bool} {w : List (Fin 4)} {a b : Fin 4}
    (hu : Cofactor u) (hu' : Cofactor u') (he : 2 ≤ e) (he' : 2 ≤ e')
    (hred : ReducedWord w) (hchain : PhysicalChain (orient (opMellin u e) i c f) w)
    (hhead : w.head? = some a) (hlast : w.getLast? = some b)
    (ha : oddSign a i ≠ sector c) (hb : oddSign b i' ≠ sector c')
    (heq : runWord (orient (opMellin u e) i c f) w = orient (opMellin u' e') i' c' f') :
    False := by
  have hfwd : 0 < transportGain (orient (opMellin u e) i c f) a :=
    orient_mellin_first_gain_pos hu he i c f a ha
  have hrev : 0 ≤ transportGain (runWord (orient (opMellin u e) i c f) w) b := by
    rw [heq]
    exact orient_mellin_first_gain_nonneg hu'.1 hu'.2.1 hu'.2.2.2 hu'.2.2.1 he' i' c' f' b hb
  exact reversal_gain_contradiction hred hchain hhead hlast hfwd hrev

/-! ### Connecting stabilizer stripping directly to `PrecededByMellin` and the `412` cones -/

/-- If a stabilizer prefix `p = stabilizerPrefix i (sector c) w` transports an oriented Mellin
insertion `(u, e, i, c, f)` to an oriented Mellin insertion `(u', e, i, c, f')` on a cofactor `u'`,
then stripping `p` yields a normalized `PrecededByMellin` witness for the output of `w`
. -/
theorem precededByMellin_of_stabilizer_transport {u u' : MonodromyRecord} {e : ℕ}
    {i : Fin 3} {c f f' : Bool} {w : List (Fin 4)}
    (hu' : Cofactor u') (he : 2 ≤ e)
    (hred : ReducedWord w) (hchain : PhysicalChain (orient (opMellin u e) i c f) w)
    (htrans : runWord (orient (opMellin u e) i c f) (stabilizerPrefix i (sector c) w) =
      orient (opMellin u' e) i c f') :
    PrecededByMellin (runWord (orient (opMellin u e) i c f) w) := by
  refine ⟨u', e, i, c, f', stripStabilizer i (sector c) w, hu', he, ?_, ?_, ?_, ?_⟩
  · exact stripStabilizer_head?_ne i (sector c) w
  · exact (stripStabilizer_reduced hred).2
  · have hch := stripStabilizer_physicalChain (i := i) (c := sector c) hchain
    rwa [htrans] at hch
  · rw [← htrans, ← stripStabilizer_runWord i (sector c)]

/-- **Unified mixed-category switch exclusion:** combines the analytic dimension filter, all `3`
kernel-verified `smallPairs` cones, exact `(2, 2)` separation, and all `409` kernel-verified
`appendixCases` descent cones (`412/412` total cones). -/
theorem mixed_switch_impossible_of_prior_or_two_two {v s : MonodromyRecord} {d e : ℕ}
    (hv : Cofactor v) (hs : Cofactor s) (hd : 2 ≤ d) (he : 2 ≤ e)
    (heq : opOrdinary v d = opMellin s e)
    (h22 : d = 2 → e = 2 →
      v.eval centralTrivialSingleton ≠ 0 ∨ (opMellin s 2).eval r2DivAtomTest ≠ 0)
    (h32 : d = 3 → e = 2 →
      (PrecededByOrdinary v ∨ PrecededByMellin v) ∨
        (PrecededByOrdinary s false ∨ PrecededByMellin s)) :
    False := by
  have hred := dimension_pair_reduction hv.1 hs.1 hv.2.1 hs.2.1 hv.2.2.2 hs.2.2.2
    (Or.inl hv.2.2.1) hd he heq
  simp only [Prod.mk.injEq] at hred
  rcases hred with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases h22 rfl rfl with hsing | hr2
    · exact opOrdinary_two_ne_opMellin_two_of_singleton v s hsing heq
    · exact opOrdinary_two_ne_opMellin_two_of_r2DivAtomTest v s hr2 heq
  · exact monodromy_descent_no_match hv hs heq (h32 rfl rfl)

end CofactorTransport

/-! ## Part 2: Balanced-rank corrections, `lem:pull` assembly, and `O(L)` cutoff bookkeeping -/

section BalancedPullback

/-! ### Singleton balancing projection and balanced-kernel theorem -/

/-- Balance an arbitrary signed `MonodromyRecord` by correcting the rank differences at marks `1`
and `2` with trivial singletons . -/
def balanceRecord (r : MonodromyRecord) : MonodromyRecord :=
  r + (rk r 0 - rk r 1) • unit (.block 1 0 0) + (rk r 0 - rk r 2) • unit (.block 2 0 0)

/-- Balanced extension of an arbitrary `Test` to unbalanced records via singleton rank
corrections. -/
def balancedTest (y : Test) (x : Atom) : ℤ :=
  y x + (rankTest 0 x - rankTest 1 x) * y (.block 1 0 0) +
    (rankTest 0 x - rankTest 2 x) * y (.block 2 0 0)

theorem balanced_balanceRecord (r : MonodromyRecord) : Balanced (balanceRecord r) := by
  intro i
  fin_cases i
  · rfl
  · simp [balanceRecord, rk, rankTest]
  · simp [balanceRecord, rk, rankTest]

theorem balanceRecord_of_balanced {r : MonodromyRecord} (br : Balanced r) :
    balanceRecord r = r := by
  apply MonodromyRecord.ext
  funext y
  simp only [balanceRecord, eval_add, eval_scale, eval_unit, br 1, br 2, sub_self, zero_mul,
    add_zero]

theorem eval_balancedTest (r : MonodromyRecord) (y : Test) :
    r.eval (balancedTest y) = (balanceRecord r).eval y := by
  change r.eval (fun x => (y x + (rankTest 0 x - rankTest 1 x) * y (.block 1 0 0)) +
    (rankTest 0 x - rankTest 2 x) * y (.block 2 0 0)) = _
  simp only [balanceRecord, eval_add, eval_scale, eval_unit, plus_eval, mul_eval,
    minus_eval, rk]

theorem eval_balancedTest_of_balanced {r : MonodromyRecord} (br : Balanced r) (y : Test) :
    r.eval (balancedTest y) = r.eval y := by
  rw [eval_balancedTest, balanceRecord_of_balanced br]

/-- **Balanced-kernel characterization :** a `Test` vanishes on every
balanced record if and only if it is a pure rank correction
`c₁ (rk₁ - rk₀) + c₂ (rk₂ - rk₀)`. -/
theorem eq_rankCorrection_of_balanced_eval_eq_zero {y : Test}
    (hvan : ∀ r : MonodromyRecord, Balanced r → r.eval y = 0) (x : Atom) :
    y x = (rankTest 1 x - rankTest 0 x) * y (.block 1 0 0) +
      (rankTest 2 x - rankTest 0 x) * y (.block 2 0 0) := by
  have h0 : balancedTest y x = 0 := by
    have he := eval_balancedTest (unit x) y
    rw [eval_unit] at he
    rw [he]
    exact hvan (balanceRecord (unit x)) (balanced_balanceRecord (unit x))
  unfold balancedTest at h0
  linarith

/-- Modulo-2 version of the balanced-kernel characterization: a `Test` takes even values on every
balanced record if and only if its balanced extension is everywhere even. -/
theorem two_dvd_balancedTest_of_balanced_even {y : Test}
    (heven : ∀ r : MonodromyRecord, Balanced r → (2 : ℤ) ∣ r.eval y) (x : Atom) :
    (2 : ℤ) ∣ balancedTest y x := by
  have he := eval_balancedTest (unit x) y
  rw [eval_unit] at he
  rw [he]
  exact heven (balanceRecord (unit x)) (balanced_balanceRecord (unit x))

/-! ### Pullback operators for `opOrdinary`, `opMellin`, `opRawMellin`, and `orient` -/

/-- Adjoint pullback of a `Test` across `opOrdinary · d`. -/
def ordinaryPullback (d : ℕ) (y : Test) : Test :=
  fun x => (ordinaryRay d x).eval y

/-- Adjoint pullback of a `Test` across `orient · i c f`. -/
def orientPullback (i : Fin 3) (c f : Bool) (y : Test) : Test :=
  fun x => (orient (unit x) i c f).eval y

/-- Unbalanced raw Mellin operator `r.bind (rawMellin d)` before adding the central singleton
rank-balancing correction. -/
def opRawMellin (r : MonodromyRecord) (d : ℕ) : MonodromyRecord :=
  r.bind (rawMellin d)

/-- Adjoint pullback of a `Test` across `opRawMellin · d`. -/
def rawMellinPullback (d : ℕ) (y : Test) : Test :=
  fun x => (rawMellin d x).eval y

/-- Adjoint pullback of a `Test` across `opMellin · d`. -/
def mellinPullback (d : ℕ) (y : Test) : Test :=
  fun x => (mellinRay d x).eval y

theorem eval_ordinaryPullback (r : MonodromyRecord) (d : ℕ) (y : Test) :
    r.eval (ordinaryPullback d y) = (opOrdinary r d).eval y := rfl

theorem eval_orientPullback (r : MonodromyRecord) (i : Fin 3) (c f : Bool) (y : Test) :
    r.eval (orientPullback i c f y) = (orient r i c f).eval y := rfl

theorem eval_rawMellinPullback (r : MonodromyRecord) (d : ℕ) (y : Test) :
    r.eval (rawMellinPullback d y) = (opRawMellin r d).eval y := rfl

theorem eval_mellinPullback (r : MonodromyRecord) (d : ℕ) (y : Test) :
    r.eval (mellinPullback d y) = (opMellin r d).eval y := rfl

theorem tail_ordinaryPullback {b : ℕ} {y : Test} (hy : Tail b y) (d : ℕ) :
    Tail (b + (d - 1)) (ordinaryPullback d y) :=
  hy.ordinary d

theorem tail_orientPullback {b : ℕ} {y : Test} (hy : Tail b y) (i : Fin 3) (c f : Bool) :
    Tail b (orientPullback i c f y) :=
  hy.transport i c f

theorem tail_mellinPullback {b : ℕ} {y : Test} (hy : Tail b y) (d : ℕ) :
    Tail (b + shift d) (mellinPullback d y) :=
  hy.mellin d

/-! ### Exact `lem:pull` ordinary pullback nonvanishing and modulo-2 preservation -/

/-- Odd integer extension of a `Test` along the ray `(i, c)`: `0` at `0`, `z (.block i c (k-1))`
for `k ≥ 1`, and `-z (.block i c (-k-1))` for `k ≤ -1` . -/
def rayOddExt (z : Test) (i c : Fin 3) (k : ℤ) : ℤ :=
  if k = 0 then 0
  else if 0 < k then z (.block i c (k.toNat - 1))
  else -z (.block i c ((-k).toNat - 1))

theorem rayOddExt_odd (z : Test) (i c : Fin 3) (k : ℤ) :
    rayOddExt z i c (-k) = -rayOddExt z i c k := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have h1 : -k ≠ 0 := by omega
    have h2 : 0 < -k := by omega
    have h3 : k ≠ 0 := by omega
    have h4 : ¬ (0 < k) := by omega
    simp only [rayOddExt, h1, h2, h3, h4, ite_false, ite_true, neg_neg]
  · simp [rayOddExt]
  · have h1 : -k ≠ 0 := by omega
    have h2 : ¬ (0 < -k) := by omega
    have h3 : k ≠ 0 := by omega
    simp only [rayOddExt, h1, h2, h3, hk, ite_false, ite_true, neg_neg]

theorem rayOddExt_pos (z : Test) (i c : Fin 3) (n : ℕ) :
    rayOddExt z i c ((n : ℤ) + 1) = z (.block i c n) := by
  have h1 : (n : ℤ) + 1 ≠ 0 := by omega
  have h2 : 0 < (n : ℤ) + 1 := by omega
  have h3 : ((n : ℤ) + 1).toNat - 1 = n := by omega
  simp only [rayOddExt, h1, h2, h3, ite_false, ite_true]

theorem rayOddExt_eventuallyAffine {b : ℕ} {z : Test} (hz : Tail b z) (i c : Fin 3) :
    ∃ N : ℕ, ∃ a₀ b₀ : ℤ, ∀ k : ℤ, (N : ℤ) ≤ k → rayOddExt z i c k = a₀ * k + b₀ := by
  let a₀ : ℤ := z (.block i c (b + 1)) - z (.block i c b)
  let b₀ : ℤ := z (.block i c b) - a₀ * ((b : ℤ) + 1)
  refine ⟨b + 1, a₀, b₀, fun k hk => ?_⟩
  have hkn : b + 1 ≤ k.toNat := by omega
  set n : ℕ := k.toNat - (b + 1)
  have hk_eq : k = ((b + n : ℕ) : ℤ) + 1 := by omega
  rw [hk_eq, rayOddExt_pos, hz.expand i c n]
  dsimp only [a₀, b₀]
  push_cast
  ring

private theorem sum_range_odd_cancel (u : ℤ → ℤ) (hodd : ∀ x, u (-x) = -u x) (m : ℕ) :
    ∑ j ∈ Finset.range m, u (1 - (m : ℤ) + 2 * (j : ℤ)) = 0 := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have hu0 : u 0 = 0 := by
      have h0 := hodd 0
      simp only [neg_zero] at h0
      omega
    simpa [Finset.sum_range_one] using hu0
  | more m ih _ =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have hmid :
        ∑ j ∈ Finset.range m,
          u (1 - ((m + 2 : ℕ) : ℤ) + 2 * ((j + 1 : ℕ) : ℤ)) = 0 := by
      have hcongr : ∀ j ∈ Finset.range m,
          u (1 - ((m + 2 : ℕ) : ℤ) + 2 * ((j + 1 : ℕ) : ℤ)) =
            u (1 - (m : ℤ) + 2 * (j : ℤ)) := by
        intro j _
        congr 1
        push_cast
        ring
      rw [Finset.sum_congr rfl hcongr]
      exact ih
    have hlo : 1 - ((m + 2 : ℕ) : ℤ) + 2 * ((0 : ℕ) : ℤ) = -((m : ℤ) + 1) := by
      push_cast
      ring
    have hhi : 1 - ((m + 2 : ℕ) : ℤ) + 2 * ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by
      push_cast
      ring
    rw [hmid, zero_add, hlo, hhi, hodd]
    ring

/-- Exact identification of the symmetric length-`d` sum of `rayOddExt` with the Clebsch–Gordan
tensor evaluation `(tensor i c k d 0).eval z` for all `k, d : ℕ` . -/
theorem sum_rayOddExt_eq_tensor_eval (z : Test) (i c : Fin 3) (k d : ℕ) :
    ∑ j ∈ Finset.range d, rayOddExt z i c ((k : ℤ) + 1 - (d : ℤ) + 2 * (j : ℤ)) =
      (tensor i c k d 0).eval z := by
  by_cases hdk : d ≤ k
  · rw [tensor, eval_series, min_eq_right hdk]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hidx : (k : ℤ) + 1 - (d : ℤ) + 2 * (j : ℤ) =
        ((k - d + (d - k) + 2 * j + 0 : ℕ) : ℤ) + 1 := by omega
    rw [hidx, rayOddExt_pos, eval_unit]
  · have hkd : k ≤ d := by omega
    set m : ℕ := d - k
    have hdm : d = m + k := by omega
    rw [hdm, Finset.sum_range_add]
    have hfirst :
        ∑ j ∈ Finset.range m,
          rayOddExt z i c ((k : ℤ) + 1 - ((m + k : ℕ) : ℤ) + 2 * (j : ℤ)) = 0 := by
      have hcongr : ∀ j ∈ Finset.range m,
          rayOddExt z i c ((k : ℤ) + 1 - ((m + k : ℕ) : ℤ) + 2 * (j : ℤ)) =
            rayOddExt z i c (1 - (m : ℤ) + 2 * (j : ℤ)) := by
        intro j _
        congr 1
        push_cast
        ring
      rw [Finset.sum_congr rfl hcongr]
      exact sum_range_odd_cancel (rayOddExt z i c) (rayOddExt_odd z i c) m
    rw [hfirst, zero_add, tensor, eval_series, ← hdm, min_eq_left hkd]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hidx : (k : ℤ) + 1 - (d : ℤ) + 2 * ((m + t : ℕ) : ℤ) =
        ((k - d + (d - k) + 2 * t + 0 : ℕ) : ℤ) + 1 := by omega
    rw [hidx, rayOddExt_pos, eval_unit]

private theorem flipSector_involutive (c : Fin 3) : flipSector (flipSector c) = c := by
  fin_cases c <;> decide

private theorem rk_ordinaryRay (d : ℕ) (x : Atom) (i : Fin 3) :
    rk (ordinaryRay d x) i = (d : ℤ) * rankTest i x := by
  have h := rk_ordinary (unit x) d i
  simpa [opOrdinary, MonodromyRecord.bind, rk] using h

/-- **Lemma A.6 (`lem:pull`, ordinary pullback nonvanishing):**
an eventually affine `Test` vanishes on the balanced lattice if and only if its pullback across
`opOrdinary · d` (`d ≥ 1`) vanishes on the balanced lattice. -/
theorem ordinaryPullback_eq_zero_on_balanced_iff {b d : ℕ} {y : Test} (hd : 1 ≤ d)
    (hy : Tail b y) :
    (∀ r : MonodromyRecord, Balanced r → (opOrdinary r d).eval y = 0) ↔
      (∀ r : MonodromyRecord, Balanced r → r.eval y = 0) := by
  constructor
  · intro hvan
    let py : Test := ordinaryPullback d y
    let c₁ : ℤ := py (.block 1 0 0)
    let c₂ : ℤ := py (.block 2 0 0)
    have hpy : ∀ x : Atom,
        py x = (rankTest 1 x - rankTest 0 x) * c₁ + (rankTest 2 x - rankTest 0 x) * c₂ :=
      eq_rankCorrection_of_balanced_eval_eq_zero hvan
    let z : Test := fun x =>
      y x * (d : ℤ) - (rankTest 1 x - rankTest 0 x) * c₁ -
        (rankTest 2 x - rankTest 0 x) * c₂
    have hz_tail : Tail b z := by
      have h1 : Tail b (fun x => y x * (d : ℤ)) := hy.mul (d : ℤ)
      have h2 : Tail b (fun x => (rankTest 1 x - rankTest 0 x) * c₁) :=
        ((tail_rank 1).sub (tail_rank 0)).mul c₁
      have h3 : Tail b (fun x => (rankTest 2 x - rankTest 0 x) * c₂) :=
        ((tail_rank 2).sub (tail_rank 0)).mul c₂
      exact (h1.sub h2).sub h3
    have hord_z : ∀ x : Atom, (ordinaryRay d x).eval z = 0 := by
      intro x
      change (ordinaryRay d x).eval (fun t =>
        (y t * (d : ℤ) - (rankTest 1 t - rankTest 0 t) * c₁) -
          (rankTest 2 t - rankTest 0 t) * c₂) = 0
      rw [minus_eval, minus_eval, mul_eval, mul_eval, mul_eval, minus_eval, minus_eval]
      change py x * (d : ℤ) - (rk (ordinaryRay d x) 1 - rk (ordinaryRay d x) 0) * c₁ -
        (rk (ordinaryRay d x) 2 - rk (ordinaryRay d x) 0) * c₂ = 0
      rw [rk_ordinaryRay, rk_ordinaryRay, rk_ordinaryRay, hpy x]
      ring
    have hz_def : z .defect = 0 := by
      have h0 := hord_z .defect
      simp only [ordinaryRay, eval_scale, eval_unit] at h0
      have hd0 : (d : ℤ) ≠ 0 := by omega
      exact (mul_eq_zero.mp h0).resolve_left hd0
    have hz_block : ∀ (i c : Fin 3) (n : ℕ), z (.block i c n) = 0 := by
      intro i c n
      let c₀ : Fin 3 := if i = 2 ∧ d % 2 = 0 then flipSector c else c
      have hc₀ : (if i = 2 ∧ d % 2 = 0 then flipSector c₀ else c₀) = c := by
        dsimp only [c₀]
        split_ifs
        · exact flipSector_involutive c
        · rfl
      have hall := odd_eventuallyAffine_int_sum_eq_zero (u := rayOddExt z i c) hd
        (rayOddExt_odd z i c) (rayOddExt_eventuallyAffine hz_tail i c) (by
          intro k hk
          have hk_eq : k = ((k.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
          rw [hk_eq, sum_rayOddExt_eq_tensor_eval z i c k.toNat d]
          have h0 := hord_z (.block i c₀ (k.toNat - 1))
          simp only [ordinaryRay, hc₀, show k.toNat - 1 + 1 = k.toNat by omega] at h0
          exact h0)
      have hkn := hall ((n : ℤ) + 1)
      rwa [rayOddExt_pos] at hkn
    have hz_all : ∀ x : Atom, z x = 0 := by
      rintro (_ | ⟨i, c, n⟩)
      · exact hz_def
      · exact hz_block i c n
    intro r br
    have hrz : r.eval z = 0 := by
      have hz_fun : z = fun _ => 0 := funext hz_all
      rw [hz_fun]
      exact zero_eval r
    have hreval : r.eval z = r.eval y * (d : ℤ) := by
      change r.eval (fun t =>
        (y t * (d : ℤ) - (rankTest 1 t - rankTest 0 t) * c₁) -
          (rankTest 2 t - rankTest 0 t) * c₂) = _
      rw [minus_eval, minus_eval, mul_eval, mul_eval, mul_eval, minus_eval, minus_eval]
      change r.eval y * (d : ℤ) - (rk r 1 - rk r 0) * c₁ - (rk r 2 - rk r 0) * c₂ = _
      rw [br 1, br 2]
      ring
    rw [hreval] at hrz
    have hd0 : (d : ℤ) ≠ 0 := by omega
    exact (mul_eq_zero.mp hrz).resolve_right hd0
  · intro hvan r br
    exact hvan (opOrdinary r d) (balanced_ordinary br d)

/-- Contrapositive form of `ordinaryPullback_eq_zero_on_balanced_iff`: every eventually affine
`Test` that is nonzero on the balanced lattice remains nonzero after pulling back across
`opOrdinary · d` (`d ≥ 1`). -/
theorem ordinaryPullback_nonvanishing {b d : ℕ} {y : Test} (hd : 1 ≤ d) (hy : Tail b y)
    {r : MonodromyRecord} (br : Balanced r) (hne : r.eval y ≠ 0) :
    ∃ r' : MonodromyRecord, Balanced r' ∧ r'.eval (ordinaryPullback d y) ≠ 0 := by
  by_contra hall
  push Not at hall
  exact hne ((ordinaryPullback_eq_zero_on_balanced_iff hd hy).mp hall r br)

/-- **Lemma A.6 (`lem:pull`, modulo-2 preservation for odd `d`):**
if `d` is odd and an eventually affine `Test` takes an odd value on the balanced lattice, then
its pullback across `opOrdinary · d` also takes an odd value on the balanced lattice. -/
theorem ordinaryPullback_odd_value_preserved {b d : ℕ} {y : Test} (hd : d % 2 = 1)
    (hy : Tail b y) {r : MonodromyRecord} (br : Balanced r) (hodd : ¬ ((2 : ℤ) ∣ r.eval y)) :
    ∃ r' : MonodromyRecord, Balanced r' ∧ ¬ ((2 : ℤ) ∣ r'.eval (ordinaryPullback d y)) := by
  by_contra hall
  push Not at hall
  apply hodd
  let py : Test := ordinaryPullback d y
  let c₁ : ℤ := py (.block 1 0 0)
  let c₂ : ℤ := py (.block 2 0 0)
  have hpy_even : ∀ x : Atom,
      (2 : ℤ) ∣ py x - (rankTest 1 x - rankTest 0 x) * c₁ -
        (rankTest 2 x - rankTest 0 x) * c₂ := by
    intro x
    have h2 := two_dvd_balancedTest_of_balanced_even hall x
    have hrew : balancedTest py x =
        py x - (rankTest 1 x - rankTest 0 x) * c₁ - (rankTest 2 x - rankTest 0 x) * c₂ := by
      unfold balancedTest
      dsimp only [c₁, c₂]
      ring
    rwa [hrew] at h2
  let z : Test := fun x =>
    y x * (d : ℤ) - (rankTest 1 x - rankTest 0 x) * c₁ -
      (rankTest 2 x - rankTest 0 x) * c₂
  have hz_tail : Tail b z := by
    have h1 : Tail b (fun x => y x * (d : ℤ)) := hy.mul (d : ℤ)
    have h2 : Tail b (fun x => (rankTest 1 x - rankTest 0 x) * c₁) :=
      ((tail_rank 1).sub (tail_rank 0)).mul c₁
    have h3 : Tail b (fun x => (rankTest 2 x - rankTest 0 x) * c₂) :=
      ((tail_rank 2).sub (tail_rank 0)).mul c₂
    exact (h1.sub h2).sub h3
  have hord_z_even : ∀ x : Atom, (2 : ℤ) ∣ (ordinaryRay d x).eval z := by
    intro x
    have heq : (ordinaryRay d x).eval z =
        (d : ℤ) * (py x - (rankTest 1 x - rankTest 0 x) * c₁ -
          (rankTest 2 x - rankTest 0 x) * c₂) := by
      change (ordinaryRay d x).eval (fun t =>
        (y t * (d : ℤ) - (rankTest 1 t - rankTest 0 t) * c₁) -
          (rankTest 2 t - rankTest 0 t) * c₂) = _
      rw [minus_eval, minus_eval, mul_eval, mul_eval, mul_eval, minus_eval, minus_eval]
      change py x * (d : ℤ) - (rk (ordinaryRay d x) 1 - rk (ordinaryRay d x) 0) * c₁ -
        (rk (ordinaryRay d x) 2 - rk (ordinaryRay d x) 0) * c₂ = _
      rw [rk_ordinaryRay, rk_ordinaryRay, rk_ordinaryRay]
      ring
    rw [heq]
    exact dvd_mul_of_dvd_right (hpy_even x) (d : ℤ)
  have hodd_dvd : ∀ t : ℤ, (2 : ℤ) ∣ (d : ℤ) * t → (2 : ℤ) ∣ t := by
    intro t ⟨q, hq⟩
    have hmod : (d : ℤ) * t % 2 = 0 := by omega
    have hdm : (d : ℤ) % 2 = 1 := by omega
    have hmul := Int.mul_emod (d : ℤ) t 2
    rw [hmod, hdm, one_mul] at hmul
    omega
  have hz_def : (2 : ℤ) ∣ z .defect := by
    have h0 := hord_z_even .defect
    simp only [ordinaryRay, eval_scale, eval_unit] at h0
    exact hodd_dvd _ h0
  have hz_block : ∀ (i c : Fin 3) (n : ℕ), (2 : ℤ) ∣ z (.block i c n) := by
    intro i c n
    let c₀ : Fin 3 := if i = 2 ∧ d % 2 = 0 then flipSector c else c
    have hc₀ : (if i = 2 ∧ d % 2 = 0 then flipSector c₀ else c₀) = c := by
      dsimp only [c₀]
      split_ifs
      · exact flipSector_involutive c
      · rfl
    have hall2 := odd_eventuallyAffine_mod_two_sum_eq_zero (u := rayOddExt z i c) hd
      (rayOddExt_odd z i c) (rayOddExt_eventuallyAffine hz_tail i c) (by
        intro k hk
        have hk_eq : k = ((k.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
        rw [hk_eq, sum_rayOddExt_eq_tensor_eval z i c k.toNat d]
        have h0 := hord_z_even (.block i c₀ (k.toNat - 1))
        simp only [ordinaryRay, hc₀, show k.toNat - 1 + 1 = k.toNat by omega] at h0
        exact h0)
    have hkn := hall2 ((n : ℤ) + 1)
    rwa [rayOddExt_pos] at hkn
  have hz_all : ∀ x : Atom, (2 : ℤ) ∣ z x := by
    rintro (_ | ⟨i, c, n⟩)
    · exact hz_def
    · exact hz_block i c n
  have hrz_even_all : ∀ r' : MonodromyRecord, (2 : ℤ) ∣ r'.eval z := by
    intro r'
    induction r' using MonodromyRecord.induction with
    | hz => exact dvd_zero 2
    | hu x => exact hz_all x
    | ha _s _t hs ht => rw [eval_add]; exact dvd_add hs ht
    | hs k _s hk => rw [eval_scale]; exact dvd_mul_of_dvd_right hk k
  have hrz_even : (2 : ℤ) ∣ r.eval z := hrz_even_all r
  have hreval : r.eval z = (d : ℤ) * r.eval y := by
    change r.eval (fun t =>
      (y t * (d : ℤ) - (rankTest 1 t - rankTest 0 t) * c₁) -
        (rankTest 2 t - rankTest 0 t) * c₂) = _
    rw [minus_eval, minus_eval, mul_eval, mul_eval, mul_eval, minus_eval, minus_eval]
    change r.eval y * (d : ℤ) - (rk r 1 - rk r 0) * c₁ - (rk r 2 - rk r 0) * c₂ = _
    rw [br 1, br 2]
    ring
  rw [hreval] at hrz_even
  exact hodd_dvd _ hrz_even

/-! ### Exact Mellin balanced-rank correction and quadratic `d ^ 2` rank bound -/

/-- Exact decomposition of `opMellin r d` into `opRawMellin r d` plus the central-singleton
rank-balancing correction. -/
theorem opMellin_eq_opRawMellin_add_correction (r : MonodromyRecord) (d : ℕ) :
    opMellin r d = opRawMellin r d +
      (rk (opRawMellin r d) 0 - rk (opRawMellin r d) 1) • unit (.block 1 0 0) := by
  apply MonodromyRecord.ext
  funext y
  simp only [opMellin, opRawMellin, MonodromyRecord.bind, mellinRay, eval_add, eval_scale,
    eval_unit, plus_eval, mul_eval, minus_eval, rk]

theorem rk_opMellin_zero_eq_raw (r : MonodromyRecord) (d : ℕ) :
    rk (opMellin r d) 0 = rk (opRawMellin r d) 0 := by
  rw [opMellin_eq_opRawMellin_add_correction]
  simp [rk, rankTest]

theorem rk_opMellin_two_eq_raw (r : MonodromyRecord) (d : ℕ) :
    rk (opMellin r d) 2 = rk (opRawMellin r d) 2 := by
  rw [opMellin_eq_opRawMellin_add_correction]
  simp [rk, rankTest]

/-- On every balanced input `r`, `opMellin r d` equals the exact singleton balancing projection
`balanceRecord (opRawMellin r d)` of the raw Mellin output. -/
theorem opMellin_eq_balanceRecord_opRawMellin {r : MonodromyRecord} (br : Balanced r) (d : ℕ) :
    opMellin r d = balanceRecord (opRawMellin r d) := by
  have h2 : rk (opRawMellin r d) 2 = rk (opRawMellin r d) 0 := by
    rw [← rk_opMellin_two_eq_raw, ← rk_opMellin_zero_eq_raw]
    exact balanced_mellin r br d 2
  rw [opMellin_eq_opRawMellin_add_correction, balanceRecord, h2, sub_self]
  apply MonodromyRecord.ext
  funext y
  simp

/-- Exact Mellin pullback decomposition isolating the rank-balancing singleton correction. -/
theorem mellinPullback_eq_rawMellinPullback_add (d : ℕ) (y : Test) (x : Atom) :
    mellinPullback d y x = rawMellinPullback d y x +
      (rk (rawMellin d x) 0 - rk (rawMellin d x) 1) * y (.block 1 0 0) := by
  simp [mellinPullback, rawMellinPullback, mellinRay]

theorem mellinPullback_eq_rawMellinPullback_of_singleton_zero (d : ℕ) {y : Test}
    (hy : y (.block 1 0 0) = 0) :
    mellinPullback d y = rawMellinPullback d y := by
  funext x
  rw [mellinPullback_eq_rawMellinPullback_add, hy, mul_zero, add_zero]

private def endpointMass : Test := fun x => rankTest 0 x + rankTest 2 x

private theorem weightBlock_eval_endpointMass (w : ℤ) :
    (weightBlock w).eval endpointMass = |w| := by
  rw [← Int.natCast_natAbs]
  unfold weightBlock
  split_ifs <;> cases h : w.natAbs <;> simp [shorten, endpointMass, rankTest]

private theorem progression_eval_endpointMass_le (d : ℕ) (_hd : 1 ≤ d) (w : ℤ) :
    (progression d w).eval endpointMass ≤ (d : ℤ) * |w| + 2 * (d : ℤ) * ((d : ℤ) - 1) := by
  rw [progression, eval_series]
  have hterm : ∀ j ∈ Finset.range d,
      (weightBlock (w + 4 * (j : ℤ) - 2 * ((d : ℤ) - 1))).eval endpointMass ≤
        |w| + 2 * ((d : ℤ) - 1) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [weightBlock_eval_endpointMass]
    have hshift : |4 * (j : ℤ) - 2 * ((d : ℤ) - 1)| ≤ 2 * ((d : ℤ) - 1) := by
      rw [abs_le]
      omega
    have htri := abs_add_le w (4 * (j : ℤ) - 2 * ((d : ℤ) - 1))
    rw [← add_sub_assoc] at htri
    omega
  calc ∑ j ∈ Finset.range d,
          (weightBlock (w + 4 * (j : ℤ) - 2 * ((d : ℤ) - 1))).eval endpointMass
      ≤ ∑ _j ∈ Finset.range d, (|w| + 2 * ((d : ℤ) - 1)) := Finset.sum_le_sum hterm
    _ = (d : ℤ) * (|w| + 2 * ((d : ℤ) - 1)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (d : ℤ) * |w| + 2 * (d : ℤ) * ((d : ℤ) - 1) := by ring

/-- Exact quadratic rank/total-dimension bound for `opMellin` :
for any cofactor `r` and `d ≥ 1`, `tt (opMellin r d) ≤ d ^ 2 * tt r`. -/
theorem tt_mellin_le_sq {r : MonodromyRecord} (hr : Cofactor r) {d : ℕ} (hd : 1 ≤ d) :
    tt (opMellin r d) ≤ (d : ℤ) ^ 2 * tt r := by
  have hmass_lhs : (opMellin r d).eval endpointMass = 2 * rk (opMellin r d) 0 := by
    unfold endpointMass
    rw [plus_eval, two_mul]
    exact congrArg (rk (opMellin r d) 0 + ·) (balanced_mellin r hr.2.1 d 2)
  have hprog0 : (progression d 0).eval endpointMass ≤ 2 * (d : ℤ) * ((d : ℤ) - 1) := by
    simpa only [abs_zero, mul_zero, zero_add] using progression_eval_endpointMass_le d hd 0
  have hloc : r.eval (fun x => (mellinLocal d x).eval endpointMass) ≤
      (d : ℤ) * r.eval endpointMass +
        2 * (d : ℤ) * ((d : ℤ) - 1) * (head r 0 0 + head r 2 0) := by
    have hrhs : (d : ℤ) * r.eval endpointMass +
        2 * (d : ℤ) * ((d : ℤ) - 1) * (head r 0 0 + head r 2 0) =
        r.eval (fun x => (d : ℤ) * endpointMass x +
          2 * (d : ℤ) * ((d : ℤ) - 1) * (heads 0 0 x + heads 2 0 x)) := by
      rw [plus_eval, left_mul_eval, left_mul_eval, plus_eval]
      rfl
    rw [hrhs]
    apply eval_le hr.1
    rintro (_ | ⟨i, c, n⟩)
    · simp [mellinLocal, endpointMass, rankTest, heads]
    · fin_cases i
      · by_cases hc : c = 0
        · subst hc
          have hprog := progression_eval_endpointMass_le d hd (-((n : ℤ) + 1))
          have habs : |-((n : ℤ) + 1)| = (n : ℤ) + 1 := by
            rw [abs_neg, abs_of_nonneg (by omega)]
          rw [habs] at hprog
          simpa [mellinLocal, endpointMass, rankTest, heads] using hprog
        · simp [mellinLocal, hc, endpointMass, rankTest, heads]
      · change (mellinLocal d (.block 1 c n)).eval endpointMass ≤ _
        rw [mellinLocal, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
        rw [tensor_eval_eq_zero _ _ _ (fun _ => rfl)]
        simp [endpointMass, rankTest, heads]
      · by_cases hc : c = 0
        · subst hc
          have hprog := progression_eval_endpointMass_le d hd ((n : ℤ) + 1)
          have habs : |(n : ℤ) + 1| = (n : ℤ) + 1 := abs_of_nonneg (by omega)
          rw [habs] at hprog
          simpa [mellinLocal, endpointMass, rankTest, heads] using hprog
        · simp [mellinLocal, hc, endpointMass, rankTest, heads]
  have hmeval := mellin_eval_of_center_zero r d endpointMass rfl
  rw [hmass_lhs] at hmeval
  have hrmass : r.eval endpointMass = 2 * rk r 0 := by
    unfold endpointMass
    rw [plus_eval, two_mul]
    exact congrArg (rk r 0 + ·) (hr.2.1 2)
  have hpar := mul_le_mul_of_nonneg_left hprog0 (physical_even_apply hr.2.2.2 0)
  have hsum : 2 * rk (opMellin r d) 0 ≤
      2 * (d : ℤ) * rk r 0 + 2 * (d : ℤ) * ((d : ℤ) - 1) * D' r := by
    rw [hrmass] at hloc
    calc 2 * rk (opMellin r d) 0
        = r.eval (fun x => (mellinLocal d x).eval endpointMass) +
            r.eval (parabolic (evenSign 0)) * (progression d 0).eval endpointMass := hmeval
      _ ≤ ((d : ℤ) * (2 * rk r 0) +
              2 * (d : ℤ) * ((d : ℤ) - 1) * (head r 0 0 + head r 2 0)) +
            r.eval (parabolic (evenSign 0)) * (2 * (d : ℤ) * ((d : ℤ) - 1)) :=
          add_le_add hloc hpar
      _ = 2 * (d : ℤ) * rk r 0 + 2 * (d : ℤ) * ((d : ℤ) - 1) * D' r := by
          rw [dim_eq_endpoints_add_parabolic]
          ring
  have hrk : rk (opMellin r d) 0 ≤ (d : ℤ) * rk r 0 + (d : ℤ) * ((d : ℤ) - 1) * D' r := by
    linarith
  have hD : D' r ≤ tt r := by
    unfold D'
    have h1 := head_nonneg hr.1 1 0
    omega
  have hd_nonneg : 0 ≤ (d : ℤ) * ((d : ℤ) - 1) :=
    mul_nonneg (by omega) (by omega)
  have hDmul := mul_le_mul_of_nonneg_left hD hd_nonneg
  rw [tt, extra_mellin]
  calc rk (opMellin r d) 0 + (d : ℤ) * r.eval extra
      ≤ ((d : ℤ) * rk r 0 + (d : ℤ) * ((d : ℤ) - 1) * D' r) + (d : ℤ) * r.eval extra :=
        add_le_add hrk le_rfl
    _ ≤ ((d : ℤ) * rk r 0 + (d : ℤ) * ((d : ℤ) - 1) * tt r) + (d : ℤ) * r.eval extra :=
        add_le_add (add_le_add le_rfl hDmul) le_rfl
    _ = (d : ℤ) ^ 2 * tt r := by
        unfold tt
        ring

theorem tt_orient_mellin_le_sq {r : MonodromyRecord} (hr : Cofactor r) {d : ℕ} (hd : 1 ≤ d)
    (i : Fin 3) (c f : Bool) :
    tt (orient (opMellin r d) i c f) ≤ (d : ℤ) ^ 2 * tt r := by
  rw [tt_orient (balanced_mellin r hr.2.1 d)]
  exact tt_mellin_le_sq hr hd

/-! ### Composite Appendix C words, `O(L)` cutoff, and `4 ^ L` rank bookkeeping -/

/-- Elementary local-monodromy step in an Appendix C open path. -/
inductive AppendixStep
  | conference (a : Fin 4)
  | transport (i : Fin 3) (c f : Bool)
  | ordinary (d : ℕ)
  | mellin (d : ℕ) (i : Fin 3) (c f : Bool)
  deriving DecidableEq

/-- Contribution of a step to the path complexity `L` (counting deterministic letters and
representation degrees). -/
def AppendixStep.cost : AppendixStep → ℕ
  | .conference _ => 1
  | .transport _ _ _ => 1
  | .ordinary d => d
  | .mellin d _ _ _ => d

/-- Exact affine-tail cutoff shift incurred when pulling a `Test` back across a step. -/
def AppendixStep.cutoffShift : AppendixStep → ℕ
  | .conference _ => 1
  | .transport _ _ _ => 0
  | .ordinary d => d - 1
  | .mellin d _ _ _ => shift d

/-- Multiplicative factor on extra inertia defect . -/
def AppendixStep.defectFactor : AppendixStep → ℕ
  | .conference _ => 1
  | .transport _ _ _ => 1
  | .ordinary d => d
  | .mellin d _ _ _ => d

/-- Forward action of an `AppendixStep` on a `MonodromyRecord`. -/
def AppendixStep.apply (r : MonodromyRecord) : AppendixStep → MonodromyRecord
  | .conference a => step r a
  | .transport i c f => orient r i c f
  | .ordinary d => opOrdinary r d
  | .mellin d i c f => orient (opMellin r d) i c f

/-- Adjoint pullback of a `Test` across an `AppendixStep`. -/
def AppendixStep.pullback (y : Test) : AppendixStep → Test
  | .conference a => conferenceStepPullback a y
  | .transport i c f => orientPullback i c f y
  | .ordinary d => ordinaryPullback d y
  | .mellin d i c f => mellinPullback d (orientPullback i c f y)

/-- Total path complexity `L = ∑ s ∈ W, s.cost`. -/
def wordCost (W : List AppendixStep) : ℕ :=
  (W.map AppendixStep.cost).sum

/-- Total affine-tail cutoff shift along `W`. -/
def wordCutoffShift (W : List AppendixStep) : ℕ :=
  (W.map AppendixStep.cutoffShift).sum

/-- Total multiplicative extra-defect factor `∏ s ∈ W, s.defectFactor`. -/
def wordDefectFactor (W : List AppendixStep) : ℕ :=
  (W.map AppendixStep.defectFactor).prod

/-- Forward action of a composite Appendix C word `W` on a `MonodromyRecord`. -/
def applyWord (r : MonodromyRecord) : List AppendixStep → MonodromyRecord
  | [] => r
  | s :: W => applyWord (s.apply r) W

/-- Adjoint pullback of a `Test` across a composite Appendix C word `W`. -/
def pullbackWord : List AppendixStep → Test → Test
  | [], y => y
  | s :: W, y => s.pullback (pullbackWord W y)

theorem eval_step_pullback (r : MonodromyRecord) (s : AppendixStep) (y : Test) :
    r.eval (s.pullback y) = (s.apply r).eval y := by
  cases s with
  | conference a => rfl
  | transport i c f => rfl
  | ordinary d => rfl
  | mellin d i c f => rfl

theorem eval_pullbackWord (r : MonodromyRecord) (W : List AppendixStep) (y : Test) :
    r.eval (pullbackWord W y) = (applyWord r W).eval y := by
  induction W generalizing r with
  | nil => rfl
  | cons s W ih =>
    rw [pullbackWord, eval_step_pullback, ih, applyWord]

theorem applyWord_append (r : MonodromyRecord) (W₁ W₂ : List AppendixStep) :
    applyWord r (W₁ ++ W₂) = applyWord (applyWord r W₁) W₂ := by
  induction W₁ generalizing r with
  | nil => rfl
  | cons s W₁ ih => exact ih (s.apply r)

theorem balanced_step_apply {r : MonodromyRecord} (br : Balanced r) (s : AppendixStep) :
    Balanced (s.apply r) := by
  cases s with
  | conference a => exact balanced_conference br a
  | transport i c f => exact balanced_orient br i c f
  | ordinary d => exact balanced_ordinary br d
  | mellin d i c f => exact balanced_orient (balanced_mellin r br d) i c f

theorem balanced_applyWord {r : MonodromyRecord} (br : Balanced r) (W : List AppendixStep) :
    Balanced (applyWord r W) := by
  induction W generalizing r with
  | nil => exact br
  | cons s W ih => exact ih (balanced_step_apply br s)

theorem extra_step_apply (r : MonodromyRecord) (s : AppendixStep) :
    (s.apply r).eval extra = (s.defectFactor : ℤ) * r.eval extra := by
  cases s with
  | conference a =>
    simp [AppendixStep.apply, AppendixStep.defectFactor, extra_step]
  | transport i c f =>
    simp [AppendixStep.apply, AppendixStep.defectFactor, extra_orient]
  | ordinary d =>
    exact extra_ordinary r d
  | mellin d i c f =>
    simp [AppendixStep.apply, AppendixStep.defectFactor, extra_orient, extra_mellin]

theorem extra_applyWord (r : MonodromyRecord) (W : List AppendixStep) :
    (applyWord r W).eval extra = (wordDefectFactor W : ℤ) * r.eval extra := by
  induction W generalizing r with
  | nil => simp [applyWord, wordDefectFactor]
  | cons s W ih =>
    rw [applyWord, ih, extra_step_apply]
    simp only [wordDefectFactor, List.map_cons, List.prod_cons]
    push_cast
    ring

theorem cutoffShift_le_two_mul_cost (s : AppendixStep) :
    s.cutoffShift ≤ 2 * s.cost := by
  cases s with
  | conference _ => simp [AppendixStep.cutoffShift, AppendixStep.cost]
  | transport _ _ _ => simp [AppendixStep.cutoffShift, AppendixStep.cost]
  | ordinary d =>
    simp only [AppendixStep.cutoffShift, AppendixStep.cost]
    omega
  | mellin d _ _ _ =>
    simp only [AppendixStep.cutoffShift, AppendixStep.cost, shift]
    omega

theorem wordCutoffShift_le_two_mul_wordCost (W : List AppendixStep) :
    wordCutoffShift W ≤ 2 * wordCost W := by
  induction W with
  | nil => simp [wordCutoffShift, wordCost]
  | cons s W ih =>
    simp only [wordCutoffShift, wordCost, List.map_cons, List.sum_cons] at ih ⊢
    have hs := cutoffShift_le_two_mul_cost s
    omega

theorem tail_step_pullback {b : ℕ} {y : Test} (hy : Tail b y) (s : AppendixStep) :
    Tail (b + s.cutoffShift) (s.pullback y) := by
  cases s with
  | conference a => exact hy.conference a
  | transport i c f =>
    have hfun : (AppendixStep.transport i c f).pullback y =
        fun x => (opTransport (unit x) i c f).eval y := rfl
    rw [hfun, AppendixStep.cutoffShift, Nat.add_zero]
    exact hy.transport i c f
  | ordinary d => exact hy.ordinary d
  | mellin d i c f => exact (hy.transport i c f).mellin d

/-- Exact affine-tail cutoff tracking along an arbitrary composite Appendix C word. -/
theorem tail_pullbackWord {b : ℕ} {y : Test} (hy : Tail b y) (W : List AppendixStep) :
    Tail (b + wordCutoffShift W) (pullbackWord W y) := by
  induction W with
  | nil => simpa [wordCutoffShift, pullbackWord] using hy
  | cons s W ih =>
    have h1 := tail_step_pullback ih s
    have hshift : b + wordCutoffShift W + s.cutoffShift = b + wordCutoffShift (s :: W) := by
      simp only [wordCutoffShift, List.map_cons, List.sum_cons]
      omega
    rwa [hshift] at h1

/-- **Explicit `O(L)` cutoff bound (, ):** pulling any `Tail b` test back
across a composite Appendix C word `W` of complexity `L = wordCost W` produces a `Tail (b + 2L)`
test. -/
theorem tail_pullbackWord_linear {b : ℕ} {y : Test} (hy : Tail b y) (W : List AppendixStep) :
    Tail (b + 2 * wordCost W) (pullbackWord W y) :=
  (tail_pullbackWord hy W).mono (Nat.add_le_add_left (wordCutoffShift_le_two_mul_wordCost W) b)

/-- Validity condition on an `AppendixStep`: every ordinary or Mellin insertion has dimension
`d ≥ 2` . -/
def ValidStep : AppendixStep → Prop
  | .conference _ => True
  | .transport _ _ _ => True
  | .ordinary d => 2 ≤ d
  | .mellin d _ _ _ => 2 ≤ d

/-- Every step in `W` is valid (all insertions have dimension `≥ 2`). -/
def ValidWord (W : List AppendixStep) : Prop :=
  ∀ s ∈ W, ValidStep s

/-- `W` contains at least one nontrivial insertion (`d ≥ 2`). -/
def HasInsertion (W : List AppendixStep) : Prop :=
  ∃ s ∈ W, 2 ≤ s.defectFactor

/-- Every intermediate record along `W` starting from `r` is a physical cofactor. -/
def CofactorChain (r : MonodromyRecord) : List AppendixStep → Prop
  | [] => Cofactor r
  | s :: W => Cofactor r ∧ CofactorChain (s.apply r) W

theorem cofactor_applyWord_of_cofactorChain {r : MonodromyRecord} {W : List AppendixStep}
    (hchain : CofactorChain r W) : Cofactor (applyWord r W) := by
  induction W generalizing r with
  | nil => exact hchain
  | cons _ W ih => exact ih hchain.2

theorem cofactorChain_take {r : MonodromyRecord} {W : List AppendixStep}
    (hchain : CofactorChain r W) (j : ℕ) :
    CofactorChain r (W.take j) := by
  induction W generalizing r j with
  | nil => simpa using hchain
  | cons s W ih =>
    cases j with
    | zero => exact hchain.1
    | succ j => exact ⟨hchain.1, ih hchain.2 j⟩

theorem validWord_take {W : List AppendixStep} (hvalid : ValidWord W) (j : ℕ) :
    ValidWord (W.take j) := by
  intro s hs
  exact hvalid s (List.mem_of_mem_take hs)

theorem wordCost_append (W₁ W₂ : List AppendixStep) :
    wordCost (W₁ ++ W₂) = wordCost W₁ + wordCost W₂ := by
  simp [wordCost, List.map_append, List.sum_append]

theorem wordCost_drop_succ_le (W : List AppendixStep) (j : ℕ) :
    wordCost (W.drop (j + 1)) ≤ wordCost (W.drop j) := by
  induction W generalizing j with
  | nil => simp [wordCost]
  | cons s W ih =>
    cases j with
    | zero =>
      simp only [List.drop_succ_cons, List.drop_zero, wordCost, List.map_cons, List.sum_cons]
      omega
    | succ j =>
      simpa only [List.drop_succ_cons] using ih j

theorem wordCost_take_add_drop_le (W : List AppendixStep) (j : ℕ) :
    wordCost (W.take j) + wordCost (W.drop (j + 1)) ≤ wordCost W := by
  have h1 := wordCost_drop_succ_le W j
  have h2 : wordCost (W.take j) + wordCost (W.drop j) = wordCost W := by
    rw [← wordCost_append, List.take_append_drop]
  omega

theorem length_le_wordCost {W : List AppendixStep} (hvalid : ValidWord W) :
    W.length ≤ wordCost W := by
  induction W with
  | nil => exact le_rfl
  | cons s W ih =>
    have hs : 1 ≤ s.cost := by
      have hv := hvalid s List.mem_cons_self
      cases s with
      | conference _ => simp [AppendixStep.cost]
      | transport _ _ _ => simp [AppendixStep.cost]
      | ordinary d => simp only [ValidStep, AppendixStep.cost] at hv ⊢; omega
      | mellin d _ _ _ => simp only [ValidStep, AppendixStep.cost] at hv ⊢; omega
    have hW := ih (fun t ht => hvalid t (List.mem_cons_of_mem s ht))
    simp only [List.length_cons, wordCost, List.map_cons, List.sum_cons] at hW ⊢
    omega

theorem wordDefectFactor_pos {W : List AppendixStep} (hvalid : ValidWord W) :
    1 ≤ wordDefectFactor W := by
  induction W with
  | nil => simp [wordDefectFactor]
  | cons s W ih =>
    have hs : 1 ≤ s.defectFactor := by
      have hv := hvalid s List.mem_cons_self
      cases s with
      | conference _ => simp [AppendixStep.defectFactor]
      | transport _ _ _ => simp [AppendixStep.defectFactor]
      | ordinary d => simp only [ValidStep, AppendixStep.defectFactor] at hv ⊢; omega
      | mellin d _ _ _ => simp only [ValidStep, AppendixStep.defectFactor] at hv ⊢; omega
    have hW := ih (fun t ht => hvalid t (List.mem_cons_of_mem s ht))
    simp only [wordDefectFactor, List.map_cons, List.prod_cons]
    exact Nat.mul_pos hs hW

theorem wordDefectFactor_ge_two_of_hasInsertion {W : List AppendixStep}
    (hvalid : ValidWord W) (hins : HasInsertion W) :
    2 ≤ wordDefectFactor W := by
  induction W with
  | nil =>
    rcases hins with ⟨_, hs, _⟩
    cases hs
  | cons s W ih =>
    have hvalidW : ValidWord W := fun t ht => hvalid t (List.mem_cons_of_mem s ht)
    have hs1 : 1 ≤ s.defectFactor := by
      have hv := hvalid s List.mem_cons_self
      cases s with
      | conference _ => simp [AppendixStep.defectFactor]
      | transport _ _ _ => simp [AppendixStep.defectFactor]
      | ordinary d => simp only [ValidStep, AppendixStep.defectFactor] at hv ⊢; omega
      | mellin d _ _ _ => simp only [ValidStep, AppendixStep.defectFactor] at hv ⊢; omega
    rcases hins with ⟨t, ht, ht2⟩
    simp only [List.mem_cons] at ht
    simp only [wordDefectFactor, List.map_cons, List.prod_cons]
    rcases ht with rfl | htW
    · have hW1 := wordDefectFactor_pos hvalidW
      exact (Nat.mul_le_mul_left 2 hW1).trans (Nat.mul_le_mul_right _ ht2)
    · have hW2 := ih hvalidW ⟨t, htW, ht2⟩
      exact (Nat.mul_le_mul_right 2 hs1).trans (Nat.mul_le_mul_left _ hW2)

/-- Strict extra-defect growth along any valid Appendix C word with at least one insertion
. -/
theorem extra_applyWord_gt {r : MonodromyRecord} {W : List AppendixStep}
    (hr : 0 < r.eval extra) (hvalid : ValidWord W) (hins : HasInsertion W) :
    r.eval extra < (applyWord r W).eval extra := by
  rw [extra_applyWord]
  have h2 : (2 : ℤ) ≤ (wordDefectFactor W : ℤ) := by
    exact_mod_cast wordDefectFactor_ge_two_of_hasInsertion hvalid hins
  nlinarith

/-- Consequently, the terminal record of any valid open word with an insertion is never equal to
the initial cofactor record . -/
theorem applyWord_ne_of_hasInsertion {r : MonodromyRecord} {W : List AppendixStep}
    (hr : 0 < r.eval extra) (hvalid : ValidWord W) (hins : HasInsertion W) :
    applyWord r W ≠ r := by
  intro heq
  have hgt := extra_applyWord_gt hr hvalid hins
  rw [heq] at hgt
  exact lt_irrefl _ hgt

private theorem nat_succ_le_two_pow_succ (n : ℕ) : n + 1 ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ']
    omega

private theorem nat_sq_le_four_pow (d : ℕ) : d ^ 2 ≤ 4 ^ d := by
  induction d with
  | zero => decide
  | succ d ih =>
    cases d with
    | zero => decide
    | succ m =>
      have hsq : (m + 2) ^ 2 ≤ 4 * (m + 1) ^ 2 := by
        zify
        nlinarith [Int.natCast_nonneg m]
      calc (m + 2) ^ 2 ≤ 4 * (m + 1) ^ 2 := hsq
        _ ≤ 4 * 4 ^ (m + 1) := Nat.mul_le_mul_left 4 ih
        _ = 4 ^ (m + 2) := (pow_succ' 4 (m + 1)).symm

private theorem nat_le_four_pow (d : ℕ) : d ≤ 4 ^ d := by
  cases d with
  | zero => decide
  | succ m =>
    have hsq : m + 1 ≤ (m + 1) ^ 2 := by nlinarith
    exact hsq.trans (nat_sq_le_four_pow (m + 1))

theorem wordDefectFactor_le_four_pow_wordCost (W : List AppendixStep) :
    wordDefectFactor W ≤ 4 ^ (wordCost W) := by
  induction W with
  | nil => simp [wordDefectFactor, wordCost]
  | cons s W ih =>
    have hs : s.defectFactor ≤ 4 ^ s.cost := by
      cases s with
      | conference _ => simp [AppendixStep.defectFactor, AppendixStep.cost]
      | transport _ _ _ => simp [AppendixStep.defectFactor, AppendixStep.cost]
      | ordinary d => exact nat_le_four_pow d
      | mellin d _ _ _ => exact nat_le_four_pow d
    simp only [wordDefectFactor, wordCost, List.map_cons, List.prod_cons, List.sum_cons, pow_add]
    exact Nat.mul_le_mul hs ih

theorem tt_pos_of_cofactor {r : MonodromyRecord} (hr : Cofactor r) : 0 < tt r := by
  have hrk := rank_nonneg hr.1 0
  have he := hr.2.2.1
  unfold tt
  omega

theorem tt_step_apply_le_four_pow {r : MonodromyRecord} (hr : Cofactor r)
    {s : AppendixStep} (hs : ValidStep s) :
    tt (s.apply r) ≤ (4 : ℤ) ^ s.cost * tt r := by
  have htt_nonneg : 0 ≤ tt r := (tt_pos_of_cofactor hr).le
  cases s with
  | conference a =>
    have h := tt_step_le_two_mul hr.1 a
    simp only [AppendixStep.apply, AppendixStep.cost, pow_one]
    omega
  | transport i c f =>
    rw [AppendixStep.apply, tt_orient hr.2.1]
    simp only [AppendixStep.cost, pow_one]
    omega
  | ordinary d =>
    have hord : tt (opOrdinary r d) = (d : ℤ) * tt r := by
      rw [tt, rk_ordinary, extra_ordinary, tt]
      ring
    rw [AppendixStep.apply, hord, AppendixStep.cost]
    have hd : (d : ℤ) ≤ (4 : ℤ) ^ d := by exact_mod_cast nat_le_four_pow d
    exact mul_le_mul_of_nonneg_right hd htt_nonneg
  | mellin d i c f =>
    have hd1 : 1 ≤ d := by simp only [ValidStep] at hs; omega
    simp only [AppendixStep.apply, AppendixStep.cost]
    have hmel := tt_orient_mellin_le_sq hr hd1 i c f
    have hsq : (d : ℤ) ^ 2 ≤ (4 : ℤ) ^ d := by exact_mod_cast nat_sq_le_four_pow d
    exact hmel.trans (mul_le_mul_of_nonneg_right hsq htt_nonneg)

/-- **Explicit exponential total-dimension bound :** along any valid
cofactor chain of complexity `L = wordCost W`, `tt (applyWord r W) ≤ 4 ^ L * tt r`. -/
theorem tt_applyWord_le_four_pow {r : MonodromyRecord} {W : List AppendixStep}
    (hvalid : ValidWord W) (hchain : CofactorChain r W) :
    tt (applyWord r W) ≤ (4 : ℤ) ^ (wordCost W) * tt r := by
  induction W generalizing r with
  | nil => simp [applyWord, wordCost]
  | cons s W ih =>
    have hs := hvalid s List.mem_cons_self
    have hW : ValidWord W := fun t ht => hvalid t (List.mem_cons_of_mem s ht)
    have h1 := ih hW hchain.2
    have h2 := tt_step_apply_le_four_pow hchain.1 hs
    have hpow : (0 : ℤ) ≤ (4 : ℤ) ^ (wordCost W) := by positivity
    simp only [applyWord, wordCost, List.map_cons, List.sum_cons, pow_add]
    calc tt (applyWord (s.apply r) W)
        ≤ (4 : ℤ) ^ (wordCost W) * tt (s.apply r) := h1
      _ ≤ (4 : ℤ) ^ (wordCost W) * ((4 : ℤ) ^ s.cost * tt r) :=
          mul_le_mul_of_nonneg_left h2 hpow
      _ = (4 : ℤ) ^ s.cost * (4 : ℤ) ^ (wordCost W) * tt r := by ring

theorem tt_applyWord_take_le_four_pow {r : MonodromyRecord} {W : List AppendixStep}
    (hvalid : ValidWord W) (hchain : CofactorChain r W) (j : ℕ) :
    tt (applyWord r (W.take j)) ≤ (4 : ℤ) ^ (wordCost (W.take j)) * tt r :=
  tt_applyWord_le_four_pow (validWord_take hvalid j) (cofactorChain_take hchain j)

end BalancedPullback

/-! ## Part 3: Abstract sheaf-to-trace interface for `thm:open` (`OpenWordBound`) -/

section OpenWordBound

/-- Complete catalogue of local monodromy factorization and pullback obstructions in Appendix C:
1. `mixedSwitch`: a mixed-category match `opOrdinary v d = opMellin s e` (`d, e ≥ 2`) with
 prepared `(2, 2)` separation and `(3, 2)` normalized predecessor descent.
2. `ordinaryReversal`: an ordinary-to-ordinary match across a nonempty reduced physical
 conference word with prepared strictly positive initial forward gain.
3. `mellinReversal`: a Mellin-to-Mellin match across a nonempty reduced physical conference word
 stripped at both ends (`e, e' ≥ 2`, arbitrary orientations).
4. `mellinFiniteGapTwoAdic`: vanishing on the pulled-back balanced witness of a test with a
 strict 2-adic valuation gap across a conference word.
5. `coneCaseMatch`: direct match in any of the `409` kernel-verified `appendixCases` cones.
6. `smallPairMatch`: direct match in any of the `3` kernel-verified `smallPairs` cones
 (`(3, 3), (4, 2), (2, 3)`), completing all `412 = 409 + 3` local-monodromy cones.
7. `ordinaryPullbackVanish`: vanishing on the balanced lattice of an eventually affine test's
 `opOrdinary · d` (`d ≥ 1`) pullback despite nonvanishing on the balanced lattice (`lem:pull`). -/
inductive LocalObstruction : Prop
  | mixedSwitch {v s : MonodromyRecord} {d e : ℕ}
      (hv : Cofactor v) (hs : Cofactor s) (hd : 2 ≤ d) (he : 2 ≤ e)
      (heq : opOrdinary v d = opMellin s e)
      (h22 : d = 2 → e = 2 →
        v.eval centralTrivialSingleton ≠ 0 ∨ (opMellin s 2).eval r2DivAtomTest ≠ 0)
      (h32 : d = 3 → e = 2 →
        (PrecededByOrdinary v ∨ PrecededByMellin v) ∨
          (PrecededByOrdinary s false ∨ PrecededByMellin s))
  | ordinaryReversal {u u' : MonodromyRecord} {d d' : ℕ} {w : List (Fin 4)} {a : Fin 4}
      (hu' : Cofactor u') (hd' : 2 ≤ d')
      (hred : ReducedWord w) (hchain : PhysicalChain (opOrdinary u d) w)
      (hhead : w.head? = some a) (hfwd : 0 < transportGain (opOrdinary u d) a)
      (heq : runWord (opOrdinary u d) w = opOrdinary u' d')
  | mellinReversal {u u' : MonodromyRecord} {e e' : ℕ}
      {i i' : Fin 3} {c f c' f' : Bool} {w : List (Fin 4)} {a b : Fin 4}
      (hu : Cofactor u) (hu' : Cofactor u') (he : 2 ≤ e) (he' : 2 ≤ e')
      (hred : ReducedWord w) (hchain : PhysicalChain (orient (opMellin u e) i c f) w)
      (hhead : w.head? = some a) (hlast : w.getLast? = some b)
      (ha : oddSign a i ≠ sector c) (hb : oddSign b i' ≠ sector c')
      (heq : runWord (orient (opMellin u e) i c f) w = orient (opMellin u' e') i' c' f')
  | mellinFiniteGapTwoAdic {y : Test} {α₁ α₂ : ℤ} {v : MonodromyRecord} {w : List (Fin 4)}
      (bv : Balanced v)
      (hgap : v.eval y ≠ 0 ∧
        (α₁ = 0 ∨ padicValInt 2 (v.eval y) < padicValInt 2 α₁) ∧
        (α₂ = 0 ∨ padicValInt 2 (v.eval y) < padicValInt 2 α₂))
      (hvan : (runWord v w.reverse).eval (wordPullback w y) = 0)
  | coneCaseMatch {q : ConeCase} (hq : q ∈ appendixCases) {v s : MonodromyRecord}
      (hv : Input (branch true q) v) (hs : Input (branch false q) s)
      (heq : (branch true q).output v + (branch false q).output s = 0)
  | smallPairMatch {d e : ℕ} (hp : (d, e) ∈ smallPairs) {v s : MonodromyRecord}
      (hv : Cofactor v) (hs : Cofactor s) (heq : opOrdinary v d = opMellin s e)
  | ordinaryPullbackVanish {b d : ℕ} {y : Test} {r : MonodromyRecord}
      (hd : 1 ≤ d) (hy : Tail b y) (br : Balanced r) (hne : r.eval y ≠ 0)
      (hvan : ∀ r' : MonodromyRecord, Balanced r' → r'.eval (ordinaryPullback d y) = 0)

/-- **Exhaustive local-monodromy obstruction refutation:** every case in `LocalObstruction` is
impossible, uniting all `412 = 409 + 3` kernel-verified cones, stabilizer stripping, gain
reversal, `(2, 2)` separation, 2-adic valuation gap transport, and `lem:pull` pullback
nonvanishing with zero missing combinatorial cases. -/
theorem no_localObstruction : LocalObstruction → False := by
  intro obs
  cases obs with
  | mixedSwitch hv hs hd he heq h22 h32 =>
    exact mixed_switch_impossible_of_prior_or_two_two hv hs hd he heq h22 h32
  | ordinaryReversal hu' hd' hred hchain hhead hfwd heq =>
    exact ordinary_to_ordinary_reversal_impossible hu' hd' hred hchain hhead hfwd heq
  | mellinReversal hu hu' he he' hred hchain hhead hlast ha hb heq =>
    exact mellin_to_mellin_reversal_impossible_all hu hu' he he' hred hchain hhead hlast ha hb heq
  | @mellinFiniteGapTwoAdic y _ _ v w _bv hgap hvan =>
    rw [eval_wordPullback] at hvan
    have hinv : runWord (runWord v w.reverse) w = v := by
      simpa only [List.reverse_reverse] using runWord_reverse_involution v w.reverse
    rw [hinv] at hvan
    exact hgap.1 hvan
  | coneCaseMatch hq hv hs heq =>
    exact appendixCases_no_match _ hq _ _ hv hs heq
  | smallPairMatch hp hv hs heq =>
    exact smallPairs_no_match _ _ hp _ _ hv.1 hs.1 hv.2.1 hs.2.1 hv.2.2.2 hs.2.2.2
      (Or.inl hv.2.2.1) heq
  | ordinaryPullbackVanish hd hy br hne hvan =>
    exact hne ((ordinaryPullback_eq_zero_on_balanced_iff hd hy).mp hvan _ br)

/-- Minimal remaining `WeilConjectures` moving-point specialization interface for Appendix C
(`thm:open`, ).

The combinatorial engine (`no_localObstruction` and `applyWord_ne_of_hasInsertion`) discharges
every local factorization obstruction and strict extra-defect non-isomorphism unconditionally;
`AppendixASheafData` packages only the moving-point Weil pairing bound and the stepwise and
boundary `ℓ²`-tracking discrepancies. -/
structure AppendixASheafData (W : List AppendixStep) (r₀ : MonodromyRecord) (q : ℕ) where
  /-- Normalized finite-field trace of the open word `W` over `𝔽_q`. -/
  normTrace : ℝ
  /-- Idealized sheaf-pairing trace of the prepared column against its image under `W`. -/
  sheafPairing : ℝ
  /-- Stepwise finite-field vs. sheaf-trace tracking error at step `j`. -/
  stepError : Fin W.length → ℝ
  /-- Total boundary/puncture truncation error. -/
  bdryError : ℝ
  /-- Universal constant for per-step tracking discrepancies. -/
  C_step : ℝ
  /-- Universal constant for boundary/puncture discrepancies. -/
  C_bdry : ℝ
  /-- Universal constant for the moving-point Weil pairing bound. -/
  C_weil : ℝ
  hC_step : 0 ≤ C_step
  hC_bdry : 0 ≤ C_bdry
  hC_weil : 0 ≤ C_weil
  /-- Telescoping bound decomposing `normTrace - sheafPairing` into stepwise and boundary
 discrepancies . -/
  telescope :
    |normTrace - sheafPairing| ≤ (∑ j : Fin W.length, |stepError j|) + |bdryError|
  /-- Stepwise tracking error propagated by the product of remaining insertion dimensions
 . -/
  stepError_bound : ∀ j : Fin W.length,
    |stepError j| ≤
      C_step * ((wordCost W + 1 : ℝ) ^ 2) *
        (wordDefectFactor (W.drop (j.val + 1)) : ℝ) *
        (tt (applyWord r₀ (W.take j.val)) : ℝ) / Real.sqrt (q : ℝ)
  /-- Boundary and exceptional-point error (, ). -/
  bdryError_bound :
    |bdryError| ≤
      C_bdry * ((wordCost W + 1 : ℝ) ^ 2) *
        (tt (applyWord r₀ W) : ℝ) / Real.sqrt (q : ℝ)
  /-- Moving-point Weil pairing bound : once every `LocalObstruction` is
 ruled out and the terminal record is non-isomorphic to `r₀`, the pairing exhibits square-root
 cancellation. -/
  sheafPairing_bound :
    (LocalObstruction → False) →
    applyWord r₀ W ≠ r₀ →
    |sheafPairing| ≤
      C_weil * (wordCost W + 1 : ℝ) * (tt r₀ : ℝ) *
        (tt (applyWord r₀ W) : ℝ) / Real.sqrt (q : ℝ)

private theorem nat_cube_succ_le_eight_pow (L : ℕ) : (L + 1) ^ 3 ≤ 8 * 8 ^ L := by
  have h : L + 1 ≤ 2 * 2 ^ L := by
    simpa only [pow_succ'] using nat_succ_le_two_pow_succ L
  calc (L + 1) ^ 3 ≤ (2 * 2 ^ L) ^ 3 := Nat.pow_le_pow_left h 3
    _ = 8 * (2 ^ 3) ^ L := by rw [mul_pow, ← pow_mul, mul_comm L 3, pow_mul]; norm_num
    _ = 8 * 8 ^ L := by norm_num

private theorem nat_sq_succ_le_four_mul_eight_pow (L : ℕ) : (L + 1) ^ 2 ≤ 4 * 8 ^ L := by
  have h : L + 1 ≤ 2 * 2 ^ L := by
    simpa only [pow_succ'] using nat_succ_le_two_pow_succ L
  have h48 : 4 ^ L ≤ 8 ^ L := Nat.pow_le_pow_left (by decide) L
  calc (L + 1) ^ 2 ≤ (2 * 2 ^ L) ^ 2 := Nat.pow_le_pow_left h 2
    _ = 4 * (2 ^ 2) ^ L := by rw [mul_pow, ← pow_mul, mul_comm L 2, pow_mul]; norm_num
    _ = 4 * 4 ^ L := by norm_num
    _ ≤ 4 * 8 ^ L := Nat.mul_le_mul_left 4 h48

private theorem nat_succ_le_two_mul_eight_pow (L : ℕ) : L + 1 ≤ 2 * 8 ^ L := by
  have h : L + 1 ≤ 2 * 2 ^ L := by
    simpa only [pow_succ'] using nat_succ_le_two_pow_succ L
  have h28 : 2 ^ L ≤ 8 ^ L := Nat.pow_le_pow_left (by decide) L
  exact h.trans (Nat.mul_le_mul_left 2 h28)

/-- **End-to-end conditional `thm:open` trace cancellation (, ):**
combining `no_localObstruction` (all `412` cones, `(2, 2)` separation, stabilizer stripping,
gain reversal, and `lem:pull` pullback nonvanishing), strict extra-defect non-isomorphism, and
exponential `4 ^ L` total-dimension growth yields an explicit `O(32 ^ L / √q)` normalized trace
bound from `AppendixASheafData`. -/
theorem open_word_cancellation_of_sheafData
    {W : List AppendixStep} {r₀ : MonodromyRecord} {q : ℕ}
    (hvalid : ValidWord W) (hins : HasInsertion W) (hchain : CofactorChain r₀ W)
    (S : AppendixASheafData W r₀ q) :
    |S.normTrace| ≤
      (8 * S.C_step * (tt r₀ : ℝ) + 4 * S.C_bdry * (tt r₀ : ℝ) +
          2 * S.C_weil * (tt r₀ : ℝ) ^ 2) *
        (32 : ℝ) ^ (wordCost W) / Real.sqrt (q : ℝ) := by
  set L : ℕ := wordCost W
  have hr0 : Cofactor r₀ := by
    cases W with
    | nil => exact hchain
    | cons _ _ => exact hchain.1
  have htt0_pos : (0 : ℝ) < (tt r₀ : ℝ) := by
    exact_mod_cast tt_pos_of_cofactor hr0
  have htt0_nonneg : (0 : ℝ) ≤ (tt r₀ : ℝ) := htt0_pos.le
  have hsqrt_nonneg : (0 : ℝ) ≤ Real.sqrt (q : ℝ) := Real.sqrt_nonneg _
  have hne : applyWord r₀ W ≠ r₀ := applyWord_ne_of_hasInsertion hr0.2.2.1 hvalid hins
  have httW : (tt (applyWord r₀ W) : ℝ) ≤ (4 : ℝ) ^ L * (tt r₀ : ℝ) := by
    have hZ := tt_applyWord_le_four_pow hvalid hchain
    have hR : (tt (applyWord r₀ W) : ℝ) ≤ ((4 : ℤ) ^ L * tt r₀ : ℤ) := by exact_mod_cast hZ
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using hR
  have h32 : (8 : ℝ) ^ L * (4 : ℝ) ^ L = (32 : ℝ) ^ L := by
    rw [← mul_pow]
    norm_num
  have hstep_sum :
      ∑ j : Fin W.length, |S.stepError j| ≤
        8 * S.C_step * (tt r₀ : ℝ) * (32 : ℝ) ^ L / Real.sqrt (q : ℝ) := by
    have hterm : ∀ j : Fin W.length,
        |S.stepError j| ≤
          S.C_step * ((L + 1 : ℝ) ^ 2) * ((4 : ℝ) ^ L * (tt r₀ : ℝ)) / Real.sqrt (q : ℝ) := by
      intro j
      have hfac : (wordDefectFactor (W.drop (j.val + 1)) : ℝ) ≤
          (4 : ℝ) ^ (wordCost (W.drop (j.val + 1))) := by
        exact_mod_cast wordDefectFactor_le_four_pow_wordCost (W.drop (j.val + 1))
      have httj : (tt (applyWord r₀ (W.take j.val)) : ℝ) ≤
          (4 : ℝ) ^ (wordCost (W.take j.val)) * (tt r₀ : ℝ) := by
        have hZ := tt_applyWord_take_le_four_pow hvalid hchain j.val
        have hR : (tt (applyWord r₀ (W.take j.val)) : ℝ) ≤
            ((4 : ℤ) ^ (wordCost (W.take j.val)) * tt r₀ : ℤ) := by exact_mod_cast hZ
        simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using hR
      have hpow_le : (4 : ℝ) ^ (wordCost (W.take j.val) + wordCost (W.drop (j.val + 1))) ≤
          (4 : ℝ) ^ L := by
        exact_mod_cast
          Nat.pow_le_pow_right (by decide : 0 < 4) (wordCost_take_add_drop_le W j.val)
      have hprod :
          (wordDefectFactor (W.drop (j.val + 1)) : ℝ) *
              (tt (applyWord r₀ (W.take j.val)) : ℝ) ≤
            (4 : ℝ) ^ L * (tt r₀ : ℝ) := by
        have httj_nonneg : (0 : ℝ) ≤ (tt (applyWord r₀ (W.take j.val)) : ℝ) := by
          have hlast := cofactor_applyWord_of_cofactorChain (cofactorChain_take hchain j.val)
          exact_mod_cast (tt_pos_of_cofactor hlast).le
        calc (wordDefectFactor (W.drop (j.val + 1)) : ℝ) *
                (tt (applyWord r₀ (W.take j.val)) : ℝ)
            ≤ (4 : ℝ) ^ (wordCost (W.drop (j.val + 1))) *
                ((4 : ℝ) ^ (wordCost (W.take j.val)) * (tt r₀ : ℝ)) :=
              mul_le_mul hfac httj httj_nonneg (by positivity)
          _ = (4 : ℝ) ^ (wordCost (W.take j.val) + wordCost (W.drop (j.val + 1))) *
                (tt r₀ : ℝ) := by rw [pow_add]; ring
          _ ≤ (4 : ℝ) ^ L * (tt r₀ : ℝ) := mul_le_mul_of_nonneg_right hpow_le htt0_nonneg
      have hnum :
          S.C_step * ((L + 1 : ℝ) ^ 2) *
              (wordDefectFactor (W.drop (j.val + 1)) : ℝ) *
              (tt (applyWord r₀ (W.take j.val)) : ℝ) ≤
            S.C_step * ((L + 1 : ℝ) ^ 2) * ((4 : ℝ) ^ L * (tt r₀ : ℝ)) := by
        rw [mul_assoc (S.C_step * ((L + 1 : ℝ) ^ 2))]
        exact mul_le_mul_of_nonneg_left hprod (mul_nonneg S.hC_step (sq_nonneg _))
      exact (S.stepError_bound j).trans (div_le_div_of_nonneg_right hnum hsqrt_nonneg)
    have hlen : (W.length : ℝ) ≤ (L + 1 : ℝ) := by
      have h1 : W.length ≤ L + 1 := (length_le_wordCost hvalid).trans (Nat.le_succ L)
      exact_mod_cast h1
    have hcube : ((L + 1 : ℝ) ^ 3) ≤ 8 * (8 : ℝ) ^ L := by
      exact_mod_cast nat_cube_succ_le_eight_pow L
    calc ∑ j : Fin W.length, |S.stepError j|
        ≤ ∑ _j : Fin W.length,
            (S.C_step * ((L + 1 : ℝ) ^ 2) * ((4 : ℝ) ^ L * (tt r₀ : ℝ)) / Real.sqrt (q : ℝ)) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = (W.length : ℝ) *
            (S.C_step * ((L + 1 : ℝ) ^ 2) * ((4 : ℝ) ^ L * (tt r₀ : ℝ))) /
            Real.sqrt (q : ℝ) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_div_assoc]
      _ ≤ (L + 1 : ℝ) *
            (S.C_step * ((L + 1 : ℝ) ^ 2) * ((4 : ℝ) ^ L * (tt r₀ : ℝ))) /
            Real.sqrt (q : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hsqrt_nonneg
          exact mul_le_mul_of_nonneg_right hlen
            (mul_nonneg (mul_nonneg S.hC_step (sq_nonneg _))
              (mul_nonneg (by positivity) htt0_nonneg))
      _ = S.C_step * ((L + 1 : ℝ) ^ 3) * ((4 : ℝ) ^ L * (tt r₀ : ℝ)) / Real.sqrt (q : ℝ) := by
          ring
      _ ≤ S.C_step * (8 * (8 : ℝ) ^ L) * ((4 : ℝ) ^ L * (tt r₀ : ℝ)) / Real.sqrt (q : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hsqrt_nonneg
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcube S.hC_step)
            (mul_nonneg (by positivity) htt0_nonneg)
      _ = 8 * S.C_step * (tt r₀ : ℝ) * ((8 : ℝ) ^ L * (4 : ℝ) ^ L) / Real.sqrt (q : ℝ) := by
          ring
      _ = 8 * S.C_step * (tt r₀ : ℝ) * (32 : ℝ) ^ L / Real.sqrt (q : ℝ) := by
          rw [h32]
  have hbdry :
      |S.bdryError| ≤ 4 * S.C_bdry * (tt r₀ : ℝ) * (32 : ℝ) ^ L / Real.sqrt (q : ℝ) := by
    have hsq : ((L + 1 : ℝ) ^ 2) ≤ 4 * (8 : ℝ) ^ L := by
      exact_mod_cast nat_sq_succ_le_four_mul_eight_pow L
    have h1 :
        S.C_bdry * ((L + 1 : ℝ) ^ 2) * (tt (applyWord r₀ W) : ℝ) ≤
          S.C_bdry * (4 * (8 : ℝ) ^ L) * ((4 : ℝ) ^ L * (tt r₀ : ℝ)) := by
      have h2 : S.C_bdry * ((L + 1 : ℝ) ^ 2) * (tt (applyWord r₀ W) : ℝ) ≤
          S.C_bdry * ((L + 1 : ℝ) ^ 2) * ((4 : ℝ) ^ L * (tt r₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left httW (mul_nonneg S.hC_bdry (sq_nonneg _))
      have h3 : S.C_bdry * ((L + 1 : ℝ) ^ 2) * ((4 : ℝ) ^ L * (tt r₀ : ℝ)) ≤
          S.C_bdry * (4 * (8 : ℝ) ^ L) * ((4 : ℝ) ^ L * (tt r₀ : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq S.hC_bdry)
          (mul_nonneg (by positivity) htt0_nonneg)
      exact h2.trans h3
    calc |S.bdryError|
        ≤ S.C_bdry * ((L + 1 : ℝ) ^ 2) * (tt (applyWord r₀ W) : ℝ) / Real.sqrt (q : ℝ) :=
          S.bdryError_bound
      _ ≤ S.C_bdry * (4 * (8 : ℝ) ^ L) * ((4 : ℝ) ^ L * (tt r₀ : ℝ)) / Real.sqrt (q : ℝ) :=
          div_le_div_of_nonneg_right h1 hsqrt_nonneg
      _ = 4 * S.C_bdry * (tt r₀ : ℝ) * ((8 : ℝ) ^ L * (4 : ℝ) ^ L) / Real.sqrt (q : ℝ) := by
          ring
      _ = 4 * S.C_bdry * (tt r₀ : ℝ) * (32 : ℝ) ^ L / Real.sqrt (q : ℝ) := by
          rw [h32]
  have hpair :
      |S.sheafPairing| ≤ 2 * S.C_weil * (tt r₀ : ℝ) ^ 2 * (32 : ℝ) ^ L / Real.sqrt (q : ℝ) := by
    have hlin : (L + 1 : ℝ) ≤ 2 * (8 : ℝ) ^ L := by
      exact_mod_cast nat_succ_le_two_mul_eight_pow L
    have h1 :
        S.C_weil * (L + 1 : ℝ) * (tt r₀ : ℝ) * (tt (applyWord r₀ W) : ℝ) ≤
          S.C_weil * (2 * (8 : ℝ) ^ L) * (tt r₀ : ℝ) * ((4 : ℝ) ^ L * (tt r₀ : ℝ)) := by
      have h2 : S.C_weil * (L + 1 : ℝ) * (tt r₀ : ℝ) * (tt (applyWord r₀ W) : ℝ) ≤
          S.C_weil * (L + 1 : ℝ) * (tt r₀ : ℝ) * ((4 : ℝ) ^ L * (tt r₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left httW
          (mul_nonneg (mul_nonneg S.hC_weil (by positivity)) htt0_nonneg)
      have h3 : S.C_weil * (L + 1 : ℝ) * (tt r₀ : ℝ) * ((4 : ℝ) ^ L * (tt r₀ : ℝ)) ≤
          S.C_weil * (2 * (8 : ℝ) ^ L) * (tt r₀ : ℝ) * ((4 : ℝ) ^ L * (tt r₀ : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlin S.hC_weil) htt0_nonneg)
          (mul_nonneg (by positivity) htt0_nonneg)
      exact h2.trans h3
    calc |S.sheafPairing|
        ≤ S.C_weil * (L + 1 : ℝ) * (tt r₀ : ℝ) * (tt (applyWord r₀ W) : ℝ) / Real.sqrt (q : ℝ) :=
          S.sheafPairing_bound no_localObstruction hne
      _ ≤ S.C_weil * (2 * (8 : ℝ) ^ L) * (tt r₀ : ℝ) * ((4 : ℝ) ^ L * (tt r₀ : ℝ)) /
            Real.sqrt (q : ℝ) :=
          div_le_div_of_nonneg_right h1 hsqrt_nonneg
      _ = 2 * S.C_weil * (tt r₀ : ℝ) ^ 2 * ((8 : ℝ) ^ L * (4 : ℝ) ^ L) / Real.sqrt (q : ℝ) := by
          ring
      _ = 2 * S.C_weil * (tt r₀ : ℝ) ^ 2 * (32 : ℝ) ^ L / Real.sqrt (q : ℝ) := by
          rw [h32]
  have htri : |S.normTrace| ≤ |S.normTrace - S.sheafPairing| + |S.sheafPairing| := by
    simpa only [sub_add_cancel] using abs_add_le (S.normTrace - S.sheafPairing) S.sheafPairing
  calc |S.normTrace|
      ≤ |S.normTrace - S.sheafPairing| + |S.sheafPairing| := htri
    _ ≤ ((∑ j : Fin W.length, |S.stepError j|) + |S.bdryError|) + |S.sheafPairing| :=
        add_le_add S.telescope le_rfl
    _ ≤ (8 * S.C_step * (tt r₀ : ℝ) * (32 : ℝ) ^ L / Real.sqrt (q : ℝ) +
          4 * S.C_bdry * (tt r₀ : ℝ) * (32 : ℝ) ^ L / Real.sqrt (q : ℝ)) +
          2 * S.C_weil * (tt r₀ : ℝ) ^ 2 * (32 : ℝ) ^ L / Real.sqrt (q : ℝ) :=
        add_le_add (add_le_add hstep_sum hbdry) hpair
    _ = (8 * S.C_step * (tt r₀ : ℝ) + 4 * S.C_bdry * (tt r₀ : ℝ) +
            2 * S.C_weil * (tt r₀ : ℝ) ^ 2) *
          (32 : ℝ) ^ L / Real.sqrt (q : ℝ) := by
        ring

/-- Uniform-constant family form of `open_word_cancellation_of_sheafData` ready for downstream
moment-transfer consumption (`thm:open`). -/
theorem exists_open_word_cancellation_constant
    (r₀ : MonodromyRecord) (hr₀ : Cofactor r₀)
    (C_step C_bdry C_weil : ℝ) (hC_step : 0 ≤ C_step) (hC_bdry : 0 ≤ C_bdry)
    (hC_weil : 0 ≤ C_weil) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (W : List AppendixStep) (q : ℕ),
        ValidWord W → HasInsertion W → CofactorChain r₀ W →
        ∀ S : AppendixASheafData W r₀ q,
          S.C_step ≤ C_step → S.C_bdry ≤ C_bdry → S.C_weil ≤ C_weil →
          |S.normTrace| ≤ C * (32 : ℝ) ^ (wordCost W) / Real.sqrt (q : ℝ) := by
  have htt0_pos : (0 : ℝ) < (tt r₀ : ℝ) := by
    exact_mod_cast tt_pos_of_cofactor hr₀
  refine ⟨8 * C_step * (tt r₀ : ℝ) + 4 * C_bdry * (tt r₀ : ℝ) +
      2 * C_weil * (tt r₀ : ℝ) ^ 2 + 1, by positivity, ?_⟩
  intro W q hvalid hins hchain S hS1 hS2 hS3
  have hbase := open_word_cancellation_of_sheafData hvalid hins hchain S
  have h1 : 8 * S.C_step * (tt r₀ : ℝ) ≤ 8 * C_step * (tt r₀ : ℝ) := by
    nlinarith [htt0_pos, hS1]
  have h2 : 4 * S.C_bdry * (tt r₀ : ℝ) ≤ 4 * C_bdry * (tt r₀ : ℝ) := by
    nlinarith [htt0_pos, hS2]
  have h3 : 2 * S.C_weil * (tt r₀ : ℝ) ^ 2 ≤ 2 * C_weil * (tt r₀ : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (tt r₀ : ℝ), hS3]
  have hcoef :
      8 * S.C_step * (tt r₀ : ℝ) + 4 * S.C_bdry * (tt r₀ : ℝ) +
          2 * S.C_weil * (tt r₀ : ℝ) ^ 2 ≤
        8 * C_step * (tt r₀ : ℝ) + 4 * C_bdry * (tt r₀ : ℝ) +
          2 * C_weil * (tt r₀ : ℝ) ^ 2 + 1 := by
    linarith
  have hnum := mul_le_mul_of_nonneg_right hcoef
    (by positivity : (0 : ℝ) ≤ (32 : ℝ) ^ (wordCost W))
  exact hbase.trans (div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _))

end OpenWordBound

end Paley.Arithmetic.AppendixACofactor
