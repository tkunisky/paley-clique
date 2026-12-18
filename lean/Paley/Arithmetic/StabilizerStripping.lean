/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MonodromyDescent
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stabilizer stripping, `(2, 2)` mixed-pair separation, and pullback nonvanishing

This file formalizes three algebraic and combinatorial ingredients used in Appendix C
(separately from geometric cofactor transport and the full balanced-rank / Mellin assembly of
`lem:pull`):

1. **Word stabilizer stripping and reversal gain contradiction** (,
 ): stripping leading chronological conference letters that fix a transported
 Legendre axis `(i, c)` preserves reducedness and physical chains, and a nonempty reduced
 physical conference word with positive initial forward gain cannot have nonnegative initial
 reverse gain when traversed backwards.
2. **Conditional `(2, 2)` mixed-pair separation** : using the exact
 period-four integer sine `osc k = sin (π k / 2)`, both directions of the `(2, 2)` mixed switch
 separate explicitly on block-length lists and directly on `opOrdinary · 2` and `opMellin · 2`
 under the corresponding nonvanishing test hypotheses.
3. **Symmetric-recurrence and valuation ingredients for Lemma A.6** :
 odd-extended eventually affine sequences annihilated by the symmetric `R_d` sum vanish
 identically (both over `ℚ` and modulo `2` for odd `d`), period-four oscillations either cancel
 (even `d`) or flip by a common sign (odd `d`), and a strict 2-adic valuation gap between
 oscillatory amplitudes and a lattice value forces nonvanishing and is preserved by invertible
 `ℤ`-linear automorphisms, `2^k`-divisible perturbations, common amplitude sign flips, and
 deterministic conference steps on the balanced monodromy lattice.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.StabilizerStripping

open Paley.Arithmetic MonodromyRecord

/-! ## Part 1: Geometric stabilizer stripping and reversal gain contradiction -/

/-- Sign of a deterministic conference letter `a` at mark `i`, matching `oddSign`. -/
def letterSign (a : Fin 4) (i : Fin 3) : Fin 3 := oddSign a i

/-- Strip leading chronological conference letters whose sign at mark `i` equals `c`. -/
def stripStabilizer (i c : Fin 3) : List (Fin 4) → List (Fin 4)
  | [] => []
  | a :: w => if letterSign a i = c then stripStabilizer i c w else a :: w

/-- The leading prefix of stabilizer letters removed by `stripStabilizer`. -/
def stabilizerPrefix (i c : Fin 3) : List (Fin 4) → List (Fin 4)
  | [] => []
  | a :: w => if letterSign a i = c then a :: stabilizerPrefix i c w else []

theorem stripStabilizer_length_le (i c : Fin 3) (w : List (Fin 4)) :
    (stripStabilizer i c w).length ≤ w.length := by
  induction w with
  | nil => simp [stripStabilizer]
  | cons a w ih =>
    simp only [stripStabilizer]
    split_ifs
    · exact ih.trans (Nat.le_succ _)
    · exact le_rfl

theorem stabilizerPrefix_mem (i c : Fin 3) (w : List (Fin 4)) :
    ∀ a ∈ stabilizerPrefix i c w, letterSign a i = c := by
  induction w with
  | nil => simp [stabilizerPrefix]
  | cons b w ih =>
    intro a ha
    simp only [stabilizerPrefix] at ha
    split_ifs at ha with hb
    · simp only [List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact hb
      · exact ih a ha
    · simp at ha

theorem stabilizerPrefix_append_stripStabilizer (i c : Fin 3) (w : List (Fin 4)) :
    stabilizerPrefix i c w ++ stripStabilizer i c w = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [stabilizerPrefix, stripStabilizer]
    split_ifs
    · simp only [List.cons_append, ih]
    · rfl

/-- Every chronological word splits into a leading stabilizer prefix followed by its stripped
suffix. -/
theorem stripStabilizer_prefix (i c : Fin 3) (w : List (Fin 4)) :
    ∃ p : List (Fin 4), (∀ a ∈ p, letterSign a i = c) ∧ w = p ++ stripStabilizer i c w :=
  ⟨stabilizerPrefix i c w, stabilizerPrefix_mem i c w,
    (stabilizerPrefix_append_stripStabilizer i c w).symm⟩

/-- The first remaining letter after stabilizer stripping does not stabilize `(i, c)`. -/
theorem stripStabilizer_head_ne (i c : Fin 3) (w : List (Fin 4)) {a : Fin 4}
    {rest : List (Fin 4)} (h : stripStabilizer i c w = a :: rest) :
    letterSign a i ≠ c := by
  induction w with
  | nil => simp [stripStabilizer] at h
  | cons b w ih =>
    simp only [stripStabilizer] at h
    split_ifs at h with hb
    · exact ih h
    · cases h
      exact hb

/-- `Option`-valued form of `stripStabilizer_head_ne`, matching `PrecededByMellin`. -/
theorem stripStabilizer_head?_ne (i c : Fin 3) (w : List (Fin 4)) (a : Fin 4)
    (h : (stripStabilizer i c w).head? = some a) :
    oddSign a i ≠ c := by
  cases hs : stripStabilizer i c w with
  | nil => simp [hs] at h
  | cons b rest =>
    simp only [hs, List.head?_cons, Option.some.injEq] at h
    subst h
    exact stripStabilizer_head_ne i c w hs

theorem stripStabilizer_idempotent (i c : Fin 3) (w : List (Fin 4)) :
    stripStabilizer i c (stripStabilizer i c w) = stripStabilizer i c w := by
  cases hs : stripStabilizer i c w with
  | nil => rfl
  | cons a rest =>
    rw [stripStabilizer, ite_eq_right_iff.mpr fun h => absurd h (stripStabilizer_head_ne i c w hs)]

theorem ReducedWord.of_append_left {p q : List (Fin 4)} (h : ReducedWord (p ++ q)) :
    ReducedWord p := by
  induction p with
  | nil => trivial
  | cons a p ih =>
    simp only [List.cons_append, ReducedWord] at h
    refine ⟨?_, ih h.2⟩
    cases p with
    | nil => simp
    | cons b rest => simpa using h.1

theorem ReducedWord.of_append_right {p q : List (Fin 4)} (h : ReducedWord (p ++ q)) :
    ReducedWord q := by
  induction p with
  | nil => exact h
  | cons _ p ih =>
    simp only [List.cons_append, ReducedWord] at h
    exact ih h.2

/-- If `w` is reduced, both the stripped stabilizer prefix and the stripped suffix are reduced. -/
theorem stripStabilizer_reduced {i c : Fin 3} {w : List (Fin 4)} (hw : ReducedWord w) :
    ReducedWord (stabilizerPrefix i c w) ∧ ReducedWord (stripStabilizer i c w) := by
  rw [← stabilizerPrefix_append_stripStabilizer i c w] at hw
  exact ⟨ReducedWord.of_append_left hw, ReducedWord.of_append_right hw⟩

theorem runWord_append (r : MonodromyRecord) (p q : List (Fin 4)) :
    runWord r (p ++ q) = runWord (runWord r p) q := by
  induction p generalizing r with
  | nil => rfl
  | cons a p ih => exact ih (step r a)

theorem PhysicalChain.of_append_right {r : MonodromyRecord} {p q : List (Fin 4)}
    (h : PhysicalChain r (p ++ q)) :
    PhysicalChain (runWord r p) q := by
  induction p generalizing r with
  | nil => exact h
  | cons a p ih => exact ih h.2

theorem stripStabilizer_runWord (i c : Fin 3) (r : MonodromyRecord) (w : List (Fin 4)) :
    runWord r w = runWord (runWord r (stabilizerPrefix i c w)) (stripStabilizer i c w) := by
  conv_lhs => rw [← stabilizerPrefix_append_stripStabilizer i c w]
  exact runWord_append r _ _

theorem stripStabilizer_physicalChain {i c : Fin 3} {r : MonodromyRecord} {w : List (Fin 4)}
    (h : PhysicalChain r w) :
    PhysicalChain (runWord r (stabilizerPrefix i c w)) (stripStabilizer i c w) := by
  rw [← stabilizerPrefix_append_stripStabilizer i c w] at h
  exact PhysicalChain.of_append_right h

/-! ### Gain reversal contradiction -/

/-- Reversing a single conference step negates its gain. -/
theorem transportGain_step_self (r : MonodromyRecord) (a : Fin 4) :
    transportGain (step r a) a = -transportGain r a := by
  unfold transportGain
  rw [conferenceStep_involutive]
  omega

/-- Every step along a chronological word `w` starting at `r` has nonnegative gain. -/
def AllGainsNonneg (r : MonodromyRecord) : List (Fin 4) → Prop
  | [] => True
  | a :: w => 0 ≤ transportGain r a ∧ AllGainsNonneg (step r a) w

/-- Every step along a chronological word `w` starting at `r` has strictly positive gain. -/
def AllGainsPos (r : MonodromyRecord) : List (Fin 4) → Prop
  | [] => True
  | a :: w => 0 < transportGain r a ∧ AllGainsPos (step r a) w

/-- Along a reduced physical conference word, a positive initial gain forces every forward gain
to be strictly positive. -/
theorem allGainsPos_of_start_pos {r : MonodromyRecord} {w : List (Fin 4)}
    (hred : ReducedWord w) (hchain : PhysicalChain r w)
    (hstart : ∀ a, w.head? = some a → 0 < transportGain r a) :
    AllGainsPos r w := by
  induction w generalizing r with
  | nil => trivial
  | cons a w ih =>
    have hpos : 0 < transportGain r a := hstart a rfl
    refine ⟨hpos, ih hred.2 hchain.2 ?_⟩
    intro b hb
    have hne : a ≠ b := by
      rintro rfl
      exact hred.1 hb
    exact lt_of_lt_of_le hpos (transport_gain_monotone hchain.1 hne)

/-- Forward gain monotonicity from the first letter to the last letter of a reduced physical
conference word. -/
theorem runWord_append_singleton_gain_ge {r : MonodromyRecord} {a b : Fin 4} {init : List (Fin 4)}
    (hred : ReducedWord (init ++ [b])) (hchain : PhysicalChain r (init ++ [b]))
    (hhead : (init ++ [b]).head? = some a) :
    transportGain r a ≤ transportGain (runWord r init) b := by
  induction init generalizing r a with
  | nil =>
    simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    exact le_rfl
  | cons x rest ih =>
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    simp only [List.cons_append] at hred hchain
    cases rest with
    | nil =>
      simp only [List.nil_append] at hred hchain
      have hne : x ≠ b := by
        rintro rfl
        exact hred.1 rfl
      simpa [runWord] using transport_gain_monotone hchain.1 hne
    | cons y rest' =>
      have hne : x ≠ y := by
        rintro rfl
        exact hred.1 rfl
      have hstep : transportGain r x ≤ transportGain (step r x) y :=
        transport_gain_monotone hchain.1 hne
      have htail := ih hred.2 hchain.2 rfl
      simpa [runWord] using hstep.trans htail

private theorem exists_append_singleton {α : Type*} :
    ∀ {l : List α}, l ≠ [] → ∃ init b, l = init ++ [b]
  | [], h => absurd rfl h
  | [b], _ => ⟨[], b, rfl⟩
  | a :: c :: rest, _ => by
    obtain ⟨init, b, h⟩ := exists_append_singleton (l := c :: rest) (by simp)
    exact ⟨a :: init, b, by simpa using congrArg (a :: ·) h⟩

/-- The sum of the first forward gain and the first reverse gain of a nonempty reduced physical
conference word is nonpositive. -/
theorem reversal_gain_sum_nonpos {r : MonodromyRecord} {w : List (Fin 4)} {a b : Fin 4}
    (hred : ReducedWord w) (hchain : PhysicalChain r w)
    (hhead : w.head? = some a) (hlast : w.getLast? = some b) :
    transportGain r a + transportGain (runWord r w) b ≤ 0 := by
  have hne : w ≠ [] := by
    rintro rfl
    simp at hhead
  obtain ⟨init, b', rfl⟩ := exists_append_singleton hne
  have hb : b' = b := by
    simpa using hlast
  subst hb
  have hmono := runWord_append_singleton_gain_ge hred hchain hhead
  have hrev : transportGain (runWord r (init ++ [b'])) b' =
      -transportGain (runWord r init) b' := by
    rw [runWord_append, runWord, runWord, transportGain_step_self]
  omega

/-- Reversal gain contradiction: a nonempty reduced physical conference word cannot have strictly
positive initial forward gain and nonnegative initial reverse gain. -/
theorem reversal_gain_contradiction {r : MonodromyRecord} {w : List (Fin 4)} {a b : Fin 4}
    (hred : ReducedWord w) (hchain : PhysicalChain r w)
    (hhead : w.head? = some a) (hlast : w.getLast? = some b)
    (hfwd : 0 < transportGain r a) (hrev : 0 ≤ transportGain (runWord r w) b) :
    False := by
  have hsum := reversal_gain_sum_nonpos hred hchain hhead hlast
  omega

/-- Symmetric form of `reversal_gain_contradiction`. -/
theorem reversal_gain_contradiction_right {r : MonodromyRecord} {w : List (Fin 4)} {a b : Fin 4}
    (hred : ReducedWord w) (hchain : PhysicalChain r w)
    (hhead : w.head? = some a) (hlast : w.getLast? = some b)
    (hfwd : 0 ≤ transportGain r a) (hrev : 0 < transportGain (runWord r w) b) :
    False := by
  have hsum := reversal_gain_sum_nonpos hred hchain hhead hlast
  omega

/-- A nonempty reduced physical conference word with positive initial forward gain cannot have
all reverse gains nonnegative along `w.reverse`. -/
theorem reversal_allGainsNonneg_contradiction {r : MonodromyRecord} {w : List (Fin 4)}
    (hw : w ≠ []) (hred : ReducedWord w) (hchain : PhysicalChain r w)
    (hfwd : ∀ a, w.head? = some a → 0 < transportGain r a)
    (hrev : AllGainsNonneg (runWord r w) w.reverse) :
    False := by
  obtain ⟨init, b, rfl⟩ := exists_append_singleton hw
  cases hhd : (init ++ [b]).head? with
  | none =>
    cases init <;> simp at hhd
  | some a =>
    have hlast : (init ++ [b]).getLast? = some b := by simp
    have hrev_cons : (init ++ [b]).reverse = b :: init.reverse := by simp
    rw [hrev_cons] at hrev
    exact reversal_gain_contradiction hred hchain hhd hlast (hfwd a hhd) hrev.1

/-- Two ordinary insertions connected by a nonempty reduced physical conference word cannot match
once the initial forward gain is prepared strictly positive . -/
theorem ordinary_to_ordinary_reversal_impossible {u u' : MonodromyRecord} {d d' : ℕ}
    {w : List (Fin 4)} {a : Fin 4}
    (hu' : Cofactor u') (hd' : 2 ≤ d')
    (hred : ReducedWord w) (hchain : PhysicalChain (opOrdinary u d) w)
    (hhead : w.head? = some a) (hfwd : 0 < transportGain (opOrdinary u d) a)
    (heq : runWord (opOrdinary u d) w = opOrdinary u' d') :
    False := by
  have hne : w ≠ [] := by
    rintro rfl
    simp at hhead
  obtain ⟨init, b, rfl⟩ := exists_append_singleton hne
  have hlast : (init ++ [b]).getLast? = some b := by simp
  have hrev : 0 ≤ transportGain (runWord (opOrdinary u d) (init ++ [b])) b := by
    rw [heq]
    exact ordinary_first_gain_nonneg hu'.1 hu'.2.1 hu'.2.2.2 hd' b
  exact reversal_gain_contradiction hred hchain hhead hlast hfwd hrev

/-- A standard `M_2` insertion followed by a nonempty reduced physical conference word (after
stabilizer stripping at both ends) cannot match an oriented Mellin insertion `M_{e'}` with
`e' ≥ 2` . -/
theorem mellin_two_to_mellin_reversal_impossible {u u' : MonodromyRecord} {e' : ℕ}
    {i' : Fin 3} {c' f' : Bool} {w : List (Fin 4)} {a b : Fin 4}
    (hu : Cofactor u) (hu' : Cofactor u') (he' : 2 ≤ e')
    (hred : ReducedWord w) (hchain : PhysicalChain (opMellin u 2) w)
    (hhead : w.head? = some a) (hlast : w.getLast? = some b)
    (ha : oddSign a 1 = 1) (hb : oddSign b i' ≠ sector c')
    (heq : runWord (opMellin u 2) w = orient (opMellin u' e') i' c' f') :
    False := by
  have hfwd : 0 < transportGain (opMellin u 2) a :=
    mellin_two_gain_pos hu.1 hu.2.1 hu.2.2.2 hu.2.2.1 a ha
  have hrev : 0 ≤ transportGain (runWord (opMellin u 2) w) b := by
    rw [heq]
    exact orient_mellin_first_gain_nonneg hu'.1 hu'.2.1 hu'.2.2.2 hu'.2.2.1 he' i' c' f' b hb
  exact reversal_gain_contradiction hred hchain hhead hlast hfwd hrev

/-! ## Part 2: Exact `(2, 2)` mixed-pair separation -/

/-- Exact integer period-four sine function `sin (π k / 2)`:
`0, 1, 0, -1` on residue classes `0, 1, 2, 3` modulo `4`. -/
def osc (k : ℤ) : ℤ :=
  match k % 4 with
  | 1 => 1
  | 3 => -1
  | _ => 0

@[simp] theorem osc_zero : osc 0 = 0 := rfl
@[simp] theorem osc_one : osc 1 = 1 := rfl
@[simp] theorem osc_two : osc 2 = 0 := rfl
@[simp] theorem osc_three : osc 3 = -1 := rfl

theorem osc_add_four (k : ℤ) : osc (k + 4) = osc k := by
  have h : (k + 4) % 4 = k % 4 := by omega
  simp only [osc, h]

theorem osc_add_two (k : ℤ) : osc (k + 2) = -osc k := by
  unfold osc
  have h : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases h with h | h | h | h
  · have h2 : (k + 2) % 4 = 2 := by omega
    rw [h, h2]; rfl
  · have h2 : (k + 2) % 4 = 3 := by omega
    rw [h, h2]; rfl
  · have h2 : (k + 2) % 4 = 0 := by omega
    rw [h, h2]; rfl
  · have h2 : (k + 2) % 4 = 1 := by omega
    rw [h, h2]; rfl

theorem osc_neg (k : ℤ) : osc (-k) = -osc k := by
  unfold osc
  have h : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases h with h | h | h | h
  · have h2 : (-k) % 4 = 0 := by omega
    rw [h, h2]; rfl
  · have h2 : (-k) % 4 = 3 := by omega
    rw [h, h2]; rfl
  · have h2 : (-k) % 4 = 2 := by omega
    rw [h, h2]; rfl
  · have h2 : (-k) % 4 = 1 := by omega
    rw [h, h2]; rfl

theorem osc_pred_add_succ (k : ℤ) : osc (k - 1) + osc (k + 1) = 0 := by
  have h := osc_add_two (k - 1)
  rw [show k - 1 + 2 = k + 1 by omega] at h
  omega

theorem osc_add_two_sum (k : ℤ) : osc k + osc (k + 2) = 0 := by
  rw [osc_add_two]
  ring

theorem osc_sub_two_add (k : ℤ) : osc (k - 2) + osc k = 0 := by
  have h := osc_add_two (k - 2)
  rw [show k - 2 + 2 = k by omega] at h
  omega

theorem osc_add_two_mul (k : ℤ) (m : ℕ) : osc (k + 2 * (m : ℤ)) = (-1 : ℤ) ^ m * osc k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, osc_add_two, ih, pow_succ]
    ring

/-! ### List-level `(2, 2)` separation tests -/

/-- Sum of `osc (k - 1)` over a list of positive central block lengths `k`; vanishes on every
`M_2` output by vanishing Jordan divisibility by `J_2`. -/
def m2DivTest (L : List ℕ) : ℤ :=
  (L.map (fun k => osc ((k : ℤ) - 1))).sum

/-- Sum of `osc k` over a list of positive central block lengths `k`; vanishes on every `R_2`
output by ordinary divisibility. -/
def r2DivTest (L : List ℕ) : ℤ :=
  (L.map (fun k => osc (k : ℤ))).sum

theorem m2DivTest_append (L₁ L₂ : List ℕ) :
    m2DivTest (L₁ ++ L₂) = m2DivTest L₁ + m2DivTest L₂ := by
  simp [m2DivTest, List.map_append, List.sum_append]

theorem r2DivTest_append (L₁ L₂ : List ℕ) :
    r2DivTest (L₁ ++ L₂) = r2DivTest L₁ + r2DivTest L₂ := by
  simp [r2DivTest, List.map_append, List.sum_append]

/-- Output lengths produced by `R_2` from a single central block of length `k`. -/
def r2BlockOutput : ℕ → List ℕ
  | 0 => []
  | 1 => [2]
  | k + 2 => [k + 1, k + 3]

/-- Output list of central block lengths produced by `R_2` on a list `L`. -/
def r2Output (L : List ℕ) : List ℕ :=
  L.flatMap r2BlockOutput

theorem m2DivTest_r2BlockOutput_one : m2DivTest (r2BlockOutput 1) = 1 := rfl

theorem m2DivTest_pair_sub_add (k : ℕ) (hk : 2 ≤ k) : m2DivTest [k - 1, k + 1] = 0 := by
  change osc (((k - 1 : ℕ) : ℤ) - 1) + (osc (((k + 1 : ℕ) : ℤ) - 1) + 0) = 0
  rw [add_zero, Nat.cast_sub (by omega : 1 ≤ k)]
  push_cast
  simpa only [show (k : ℤ) - 1 - 1 = (k : ℤ) - 2 by omega,
    show (k : ℤ) + 1 - 1 = (k : ℤ) by omega] using osc_sub_two_add (k : ℤ)

/-- Under `R_2`, the `M_2`-divisibility test pulls back to the exact count of trivial central
singletons . -/
theorem m2DivTest_r2Output (L : List ℕ) : m2DivTest (r2Output L) = (L.count 1 : ℤ) := by
  induction L with
  | nil => rfl
  | cons k L ih =>
    simp only [r2Output, List.flatMap_cons]
    rw [m2DivTest_append]
    change m2DivTest (r2BlockOutput k) + m2DivTest (r2Output L) = _
    rw [ih]
    cases k with
    | zero =>
      have hcount : (0 :: L).count 1 = L.count 1 := List.count_cons_of_ne (by decide)
      rw [hcount]
      simp [r2BlockOutput, m2DivTest]
    | succ k =>
      cases k with
      | zero =>
        have hcount : (1 :: L).count 1 = L.count 1 + 1 := List.count_cons_self
        change m2DivTest (r2BlockOutput 1) + (L.count 1 : ℤ) = ((1 :: L).count 1 : ℤ)
        rw [m2DivTest_r2BlockOutput_one, hcount]
        push_cast
        omega
      | succ m =>
        have hcount : ((m + 2) :: L).count 1 = L.count 1 := List.count_cons_of_ne (by omega)
        rw [hcount]
        have hpair : m2DivTest (r2BlockOutput (m + 2)) = 0 := by
          simpa [r2BlockOutput] using m2DivTest_pair_sub_add (m + 2) (by omega)
        rw [hpair, zero_add]

/-- Any input containing a trivial central singleton makes `m2DivTest (r2Output L)` strictly
positive. -/
theorem m2DivTest_r2Output_pos (L : List ℕ) (h : 1 ∈ L) : 0 < m2DivTest (r2Output L) := by
  rw [m2DivTest_r2Output]
  have hc : 0 < L.count 1 := List.count_pos_iff.mpr h
  omega

/-- On any pair of shifted lengths `[k - 1, k + 1]` differing by `2`, `r2DivTest` cancels
identically . -/
theorem r2DivTest_pair_sub_add (k : ℕ) (hk : 1 ≤ k) : r2DivTest [k - 1, k + 1] = 0 := by
  change osc ((k - 1 : ℕ) : ℤ) + (osc ((k + 1 : ℕ) : ℤ) + 0) = 0
  rw [add_zero, Nat.cast_sub hk]
  push_cast
  exact osc_pred_add_succ (k : ℤ)

/-- On the two trivial central singletons produced by the pure extra-defect unit under `M_2`,
`r2DivTest` evaluates to `2` . -/
theorem r2DivTest_defect_singletons : r2DivTest [1, 1] = 2 := rfl

/-! ### Direct `(2, 2)` separation on `MonodromyRecord` (`opOrdinary · 2` vs `opMellin · 2`) -/

/-- Indicator test for a trivial central singleton block (mark `1`, sector `0`, length `1`). -/
def centralTrivialSingleton : Test
  | .block 1 0 0 => 1
  | _ => 0

/-- `MonodromyRecord` test summing `osc (k - 1) = osc n` over trivial central blocks of length
`k = n + 1`. -/
def m2DivAtomTest : Test
  | .block 1 0 n => osc (n : ℤ)
  | _ => 0

/-- `MonodromyRecord` test summing `osc k = osc (n + 1)` over trivial central blocks of length
`k = n + 1`. -/
def r2DivAtomTest : Test
  | .block 1 0 n => osc ((n : ℤ) + 1)
  | _ => 0

private theorem eval_zero_test (r : MonodromyRecord) : r.eval (fun _ => 0) = 0 := by
  have h := r.linear (fun _ => 0) (fun _ => 0) 0 0
  simpa using h

private theorem eval_series (f : ℕ → MonodromyRecord) (n : ℕ) (y : Test) :
    (series f n).eval y = ∑ j ∈ Finset.range n, (f j).eval y := by
  induction n with
  | zero => simp [series]
  | succ n ih => rw [series, eval_add, ih, Finset.sum_range_succ]

private theorem tensor_eval_eq_zero {i c : Fin 3} (k d o : ℕ) {y : Test}
    (hy : ∀ n, y (.block i c n) = 0) :
    (tensor i c k d o).eval y = 0 := by
  rw [tensor, eval_series]
  exact Finset.sum_eq_zero fun j _ => hy _

private theorem tensor_one_eval (i c : Fin 3) (o : ℕ) (y : Test) :
    (tensor i c 1 2 o).eval y = y (.block i c (1 + o)) := by
  rw [tensor]
  change (series (fun j => unit (.block i c (1 - 2 + (2 - 1) + 2 * j + o))) 1).eval y = _
  rw [series, series, eval_add, eval_zero, zero_add, eval_unit]

private theorem tensor_two_eval (i c : Fin 3) (k o : ℕ) (hk : 2 ≤ k) (y : Test) :
    (tensor i c k 2 o).eval y =
      y (.block i c (k - 2 + o)) + y (.block i c (k + o)) := by
  rw [tensor, min_eq_right hk, series, series, series, eval_add, eval_add, eval_zero, zero_add,
    eval_unit, eval_unit]
  have h0 : k - 2 + (2 - k) + 2 * 0 + o = k - 2 + o := by omega
  have h1 : k - 2 + (2 - k) + 2 * 1 + o = k + o := by omega
  rw [h0, h1]

private theorem progression_eval_eq_zero (d : ℕ) (w : ℤ) {y : Test}
    (h₀ : ∀ n, y (.block 0 0 n) = 0) (h₂ : ∀ n, y (.block 2 0 n) = 0) :
    (progression d w).eval y = 0 := by
  rw [progression, eval_series]
  apply Finset.sum_eq_zero
  intro j _
  generalize w + 4 * (j : ℤ) - 2 * ((d : ℤ) - 1) = z
  unfold weightBlock
  split_ifs <;> cases z.natAbs <;> simp [shorten, h₀, h₂]

private theorem mellinRay_two_m2DivAtomTest (x : Atom) :
    (mellinRay 2 x).eval m2DivAtomTest = 0 := by
  have hprog : (progression 2 0).eval m2DivAtomTest = 0 :=
    progression_eval_eq_zero 2 0 (fun _ => rfl) (fun _ => rfl)
  have hloc : (mellinLocal 2 x).eval m2DivAtomTest = 0 := by
    cases x with
    | defect => simp [mellinLocal, m2DivAtomTest]
    | block i c n =>
      fin_cases i
      · by_cases hc : c = 0
        · subst hc
          change (progression 2 (-((n : ℤ) + 1))).eval m2DivAtomTest = 0
          exact progression_eval_eq_zero 2 _ (fun _ => rfl) (fun _ => rfl)
        · simp [mellinLocal, hc, m2DivAtomTest]
      · fin_cases c
        · change (tensor 1 1 n 2 0).eval m2DivAtomTest = 0
          exact tensor_eval_eq_zero n 2 0 (fun _ => rfl)
        · change (tensor 1 0 (n + 1) 2 1).eval m2DivAtomTest = 0
          cases n with
          | zero =>
            rw [tensor_one_eval]
            rfl
          | succ m =>
            rw [tensor_two_eval 1 0 (m + 2) 1 (by omega)]
            simp only [m2DivAtomTest, show m + 2 - 2 + 1 = m + 1 by omega,
              show m + 2 + 1 = m + 1 + 2 by omega]
            push_cast
            exact osc_add_two_sum ((m : ℤ) + 1)
        · change (tensor 1 2 (n + 1) 2 0).eval m2DivAtomTest = 0
          exact tensor_eval_eq_zero (n + 1) 2 0 (fun _ => rfl)
      · by_cases hc : c = 0
        · subst hc
          change (progression 2 ((n : ℤ) + 1)).eval m2DivAtomTest = 0
          exact progression_eval_eq_zero 2 _ (fun _ => rfl) (fun _ => rfl)
        · simp [mellinLocal, hc, m2DivAtomTest]
  simp only [mellinRay, rawMellin, eval_add, eval_scale, eval_unit, hloc, hprog, m2DivAtomTest,
    Nat.cast_zero, osc_zero, mul_zero, add_zero]

/-- The `M_2`-divisibility test vanishes identically on every `opMellin s 2` record. -/
theorem opMellin_two_eval_m2DivAtomTest (s : MonodromyRecord) :
    (opMellin s 2).eval m2DivAtomTest = 0 := by
  change s.eval (fun x => (mellinRay 2 x).eval m2DivAtomTest) = 0
  simp_rw [mellinRay_two_m2DivAtomTest]
  exact eval_zero_test s

private theorem ordinaryRay_two_m2DivAtomTest (x : Atom) :
    (ordinaryRay 2 x).eval m2DivAtomTest = centralTrivialSingleton x := by
  cases x with
  | defect => simp [ordinaryRay, m2DivAtomTest, centralTrivialSingleton]
  | block i c n =>
    fin_cases i
    · change (tensor 0 c (n + 1) 2 0).eval m2DivAtomTest = 0
      exact tensor_eval_eq_zero (n + 1) 2 0 (fun _ => rfl)
    · fin_cases c
      · change (tensor 1 0 (n + 1) 2 0).eval m2DivAtomTest =
          centralTrivialSingleton (.block 1 0 n)
        cases n with
        | zero =>
          rw [tensor_one_eval]
          rfl
        | succ m =>
          rw [tensor_two_eval 1 0 (m + 2) 0 (by omega)]
          simp only [m2DivAtomTest, centralTrivialSingleton, show m + 2 - 2 + 0 = m by omega,
            show m + 2 + 0 = m + 2 by omega]
          push_cast
          exact osc_add_two_sum (m : ℤ)
      · change (tensor 1 1 (n + 1) 2 0).eval m2DivAtomTest = 0
        exact tensor_eval_eq_zero (n + 1) 2 0 (fun _ => rfl)
      · change (tensor 1 2 (n + 1) 2 0).eval m2DivAtomTest = 0
        exact tensor_eval_eq_zero (n + 1) 2 0 (fun _ => rfl)
    · change (tensor 2 (flipSector c) (n + 1) 2 0).eval m2DivAtomTest = 0
      exact tensor_eval_eq_zero (n + 1) 2 0 (fun _ => rfl)

/-- On `opOrdinary v 2`, the `M_2`-divisibility test evaluates to the exact count of trivial
central singletons in `v` . -/
theorem opOrdinary_two_eval_m2DivAtomTest (v : MonodromyRecord) :
    (opOrdinary v 2).eval m2DivAtomTest = v.eval centralTrivialSingleton := by
  change v.eval (fun x => (ordinaryRay 2 x).eval m2DivAtomTest) = v.eval centralTrivialSingleton
  congr 1
  funext x
  exact ordinaryRay_two_m2DivAtomTest x

/-- Any `v` with a nonzero count of trivial central singletons separates `opOrdinary v 2` from
every `opMellin s 2`. -/
theorem opOrdinary_two_ne_opMellin_two_of_singleton (v s : MonodromyRecord)
    (hv : v.eval centralTrivialSingleton ≠ 0) :
    opOrdinary v 2 ≠ opMellin s 2 := by
  intro h
  have hev := congrArg (fun r : MonodromyRecord => r.eval m2DivAtomTest) h
  rw [opOrdinary_two_eval_m2DivAtomTest, opMellin_two_eval_m2DivAtomTest] at hev
  exact hv hev

private theorem ordinaryRay_two_r2DivAtomTest (x : Atom) :
    (ordinaryRay 2 x).eval r2DivAtomTest = 0 := by
  cases x with
  | defect => simp [ordinaryRay, r2DivAtomTest]
  | block i c n =>
    fin_cases i
    · change (tensor 0 c (n + 1) 2 0).eval r2DivAtomTest = 0
      exact tensor_eval_eq_zero (n + 1) 2 0 (fun _ => rfl)
    · fin_cases c
      · change (tensor 1 0 (n + 1) 2 0).eval r2DivAtomTest = 0
        cases n with
        | zero =>
          rw [tensor_one_eval]
          rfl
        | succ m =>
          rw [tensor_two_eval 1 0 (m + 2) 0 (by omega)]
          simp only [r2DivAtomTest, show m + 2 - 2 + 0 = m by omega,
            show m + 2 + 0 = m + 2 by omega]
          push_cast
          simpa only [show (m : ℤ) + 2 + 1 = ((m : ℤ) + 1) + 2 by omega] using
            osc_add_two_sum ((m : ℤ) + 1)
      · change (tensor 1 1 (n + 1) 2 0).eval r2DivAtomTest = 0
        exact tensor_eval_eq_zero (n + 1) 2 0 (fun _ => rfl)
      · change (tensor 1 2 (n + 1) 2 0).eval r2DivAtomTest = 0
        exact tensor_eval_eq_zero (n + 1) 2 0 (fun _ => rfl)
    · change (tensor 2 (flipSector c) (n + 1) 2 0).eval r2DivAtomTest = 0
      exact tensor_eval_eq_zero (n + 1) 2 0 (fun _ => rfl)

/-- The `R_2`-divisibility test vanishes identically on every `opOrdinary v 2` record. -/
theorem opOrdinary_two_eval_r2DivAtomTest (v : MonodromyRecord) :
    (opOrdinary v 2).eval r2DivAtomTest = 0 := by
  change v.eval (fun x => (ordinaryRay 2 x).eval r2DivAtomTest) = 0
  simp_rw [ordinaryRay_two_r2DivAtomTest]
  exact eval_zero_test v

/-- The pure extra-defect unit under `M_2` evaluates to `2` under `r2DivAtomTest`
. -/
theorem mellinRay_two_defect_r2DivAtomTest :
    (mellinRay 2 .defect).eval r2DivAtomTest = 2 := by
  have hprog_eval : (progression 2 0).eval r2DivAtomTest = 0 :=
    progression_eval_eq_zero 2 0 (fun _ => rfl) (fun _ => rfl)
  have hw0 : weightBlock (0 + 4 * ((0 : ℕ) : ℤ) - 2 * ((2 : ℕ) - 1)) = unit (.block 0 0 1) := by
    rw [show (0 : ℤ) + 4 * ((0 : ℕ) : ℤ) - 2 * ((2 : ℕ) - 1) = -2 by decide]
    unfold weightBlock
    rw [ite_eq_left_iff.mpr fun h => absurd (by decide : (-2 : ℤ) < 0) h]
    rfl
  have hw1 : weightBlock (0 + 4 * ((1 : ℕ) : ℤ) - 2 * ((2 : ℕ) - 1)) = unit (.block 2 0 1) := by
    rw [show (0 : ℤ) + 4 * ((1 : ℕ) : ℤ) - 2 * ((2 : ℕ) - 1) = 2 by decide]
    unfold weightBlock
    rw [ite_eq_right_iff.mpr fun h => absurd h (by decide : ¬ (2 : ℤ) < 0)]
    rfl
  have hprog_rk0 : rk (progression 2 0) 0 = 2 := by
    rw [rk, progression, series, series, series, eval_add, eval_add, eval_zero, zero_add,
      hw0, hw1, eval_unit, eval_unit]
    rfl
  have hprog_rk1 : rk (progression 2 0) 1 = 0 := by
    rw [rk, progression, series, series, series, eval_add, eval_add, eval_zero, zero_add,
      hw0, hw1, eval_unit, eval_unit]
    rfl
  have hrk0 : rk (rawMellin 2 .defect) 0 = 2 := by
    rw [rk, rawMellin, eval_add, eval_scale, mellinLocal, eval_scale, eval_unit]
    change (2 : ℤ) * 0 + 1 * rk (progression 2 0) 0 = 2
    rw [hprog_rk0]
    norm_num
  have hrk1 : rk (rawMellin 2 .defect) 1 = 0 := by
    rw [rk, rawMellin, eval_add, eval_scale, mellinLocal, eval_scale, eval_unit]
    change (2 : ℤ) * 0 + 1 * rk (progression 2 0) 1 = 0
    rw [hprog_rk1]
    norm_num
  rw [mellinRay, eval_add, eval_scale, eval_unit, hrk0, hrk1]
  rw [rawMellin, eval_add, eval_scale, hprog_eval, mul_zero, add_zero]
  rw [mellinLocal, eval_scale, eval_unit]
  rfl

theorem opMellin_two_defect_r2DivAtomTest :
    (opMellin (unit .defect) 2).eval r2DivAtomTest = 2 :=
  mellinRay_two_defect_r2DivAtomTest

private theorem mellinLocal_two_r2DivAtomTest_of_pos (i c : Fin 3) (n : ℕ) (hn : 1 ≤ n) :
    (mellinLocal 2 (.block i c n)).eval r2DivAtomTest = 0 := by
  fin_cases i
  · by_cases hc : c = 0
    · subst hc
      change (progression 2 (-((n : ℤ) + 1))).eval r2DivAtomTest = 0
      exact progression_eval_eq_zero 2 _ (fun _ => rfl) (fun _ => rfl)
    · simp [mellinLocal, hc, r2DivAtomTest]
  · fin_cases c
    · change (tensor 1 1 n 2 0).eval r2DivAtomTest = 0
      exact tensor_eval_eq_zero n 2 0 (fun _ => rfl)
    · change (tensor 1 0 (n + 1) 2 1).eval r2DivAtomTest = 0
      cases n with
      | zero => omega
      | succ m =>
        rw [tensor_two_eval 1 0 (m + 2) 1 (by omega)]
        simp only [r2DivAtomTest, show m + 2 - 2 + 1 = m + 1 by omega,
          show m + 2 + 1 = m + 1 + 2 by omega]
        push_cast
        simpa only [show (m : ℤ) + 1 + 2 + 1 = ((m : ℤ) + 1 + 1) + 2 by omega] using
          osc_add_two_sum ((m : ℤ) + 1 + 1)
    · change (tensor 1 2 (n + 1) 2 0).eval r2DivAtomTest = 0
      exact tensor_eval_eq_zero (n + 1) 2 0 (fun _ => rfl)
  · by_cases hc : c = 0
    · subst hc
      change (progression 2 ((n : ℤ) + 1)).eval r2DivAtomTest = 0
      exact progression_eval_eq_zero 2 _ (fun _ => rfl) (fun _ => rfl)
    · simp [mellinLocal, hc, r2DivAtomTest]

private theorem rk_rawMellin_two_one_eq (i c : Fin 3) (n : ℕ) (hn : 2 ≤ n) :
    rk (rawMellin 2 (.block i c n)) 1 =
      if i = 1 then
        if c = 0 then 2 * (n : ℤ)
        else if c = 1 then 2 * (n : ℤ) + 4
        else 2 * (n : ℤ) + 2
      else 0 := by
  have hprog : (progression 2 0).eval (rankTest 1) = 0 :=
    progression_eval_eq_zero 2 0 (fun _ => rfl) (fun _ => rfl)
  simp only [rk, rawMellin, eval_add, eval_scale, hprog, mul_zero, add_zero]
  fin_cases i
  · by_cases hc : c = 0
    · subst hc
      change (progression 2 (-((n : ℤ) + 1))).eval (rankTest 1) = 0
      exact progression_eval_eq_zero 2 _ (fun _ => rfl) (fun _ => rfl)
    · simp [mellinLocal, hc, rankTest]
  · fin_cases c
    · change (tensor 1 1 n 2 0).eval (rankTest 1) = 2 * (n : ℤ)
      rw [tensor_two_eval 1 1 n 0 hn]
      simp only [rankTest, ite_true]
      omega
    · change (tensor 1 0 (n + 1) 2 1).eval (rankTest 1) = 2 * (n : ℤ) + 4
      rw [tensor_two_eval 1 0 (n + 1) 1 (by omega)]
      simp only [rankTest, ite_true]
      omega
    · change (tensor 1 2 (n + 1) 2 0).eval (rankTest 1) = 2 * (n : ℤ) + 2
      rw [tensor_two_eval 1 2 (n + 1) 0 (by omega)]
      simp only [rankTest, ite_true]
      omega
  · by_cases hc : c = 0
    · subst hc
      change (progression 2 ((n : ℤ) + 1)).eval (rankTest 1) = 0
      exact progression_eval_eq_zero 2 _ (fun _ => rfl) (fun _ => rfl)
    · simp [mellinLocal, hc, rankTest]

/-- The pullback of `r2DivAtomTest` across `M_2` is eventually affine (`Tail 2`), because the
oscillatory central terms cancel for `n ≥ 1` and the singleton filler is eventually affine
. -/
theorem tail_mellinRay_two_r2DivAtomTest :
    Tail 2 (fun x => (mellinRay 2 x).eval r2DivAtomTest) := by
  have hprog : (progression 2 0).eval r2DivAtomTest = 0 :=
    progression_eval_eq_zero 2 0 (fun _ => rfl) (fun _ => rfl)
  have hdecomp (x : Atom) :
      (mellinRay 2 x).eval r2DivAtomTest =
        (mellinLocal 2 x).eval r2DivAtomTest + (mellinRay 2 x).eval (rankTest 0) -
          rk (rawMellin 2 x) 1 := by
    have hrk0 : (mellinRay 2 x).eval (rankTest 0) = rk (rawMellin 2 x) 0 := by
      simp [mellinRay, rk, rankTest]
    rw [hrk0, mellinRay, eval_add, eval_scale, eval_unit, rawMellin, eval_add, eval_scale,
      hprog, mul_zero, add_zero]
    change (mellinLocal 2 x).eval r2DivAtomTest +
        (rk (rawMellin 2 x) 0 - rk (rawMellin 2 x) 1) * 1 =
      (mellinLocal 2 x).eval r2DivAtomTest + rk (rawMellin 2 x) 0 - rk (rawMellin 2 x) 1
    ring
  have h1 : Tail 2 (fun x => (mellinLocal 2 x).eval r2DivAtomTest) := by
    intro i c n hn
    simp only [Flat, mellinLocal_two_r2DivAtomTest_of_pos i c (n + 2) (by omega),
      mellinLocal_two_r2DivAtomTest_of_pos i c (n + 1) (by omega),
      mellinLocal_two_r2DivAtomTest_of_pos i c n (by omega), sub_self]
  have h2 : Tail 2 (fun x => (mellinRay 2 x).eval (rankTest 0)) := by
    simpa [shift] using (tail_rank (b := 0) 0).mellin 2
  have h3 : Tail 2 (fun x => rk (rawMellin 2 x) 1) := by
    intro i c n hn
    simp only [Flat, rk_rawMellin_two_one_eq i c (n + 2) (by omega),
      rk_rawMellin_two_one_eq i c (n + 1) (by omega),
      rk_rawMellin_two_one_eq i c n hn]
    split_ifs <;> push_cast <;> ring
  have hcomb := (h1.add h2).sub h3
  intro i c n hn
  have h := hcomb i c n hn
  simpa only [Flat, hdecomp] using h

/-- Any `s` where `(opMellin s 2).eval r2DivAtomTest ≠ 0` separates `opOrdinary v 2` from
`opMellin s 2`. -/
theorem opOrdinary_two_ne_opMellin_two_of_r2DivAtomTest (v s : MonodromyRecord)
    (hs : (opMellin s 2).eval r2DivAtomTest ≠ 0) :
    opOrdinary v 2 ≠ opMellin s 2 := by
  intro h
  have hev := congrArg (fun r : MonodromyRecord => r.eval r2DivAtomTest) h
  rw [opOrdinary_two_eval_r2DivAtomTest] at hev
  exact hs hev.symm

theorem opOrdinary_two_ne_opMellin_two_defect (v : MonodromyRecord) :
    opOrdinary v 2 ≠ opMellin (unit .defect) 2 :=
  opOrdinary_two_ne_opMellin_two_of_r2DivAtomTest v (unit .defect) (by
    rw [opMellin_two_defect_r2DivAtomTest]
    decide)

/-! ## Part 3: Lemma A.6 (`lem:pull`) pullback nonvanishing -/

/-! ### Part 3A: Odd-extension symmetric sum annihilation -/

private theorem sum_range_two_mul_sub_rat (d : ℕ) :
    ∑ j ∈ Finset.range d, (2 * (j : ℚ) + 1 - (d : ℚ)) = 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ]
    have hsplit : ∑ j ∈ Finset.range d, (2 * (j : ℚ) + 1 - ((d + 1 : ℕ) : ℚ)) =
        (∑ j ∈ Finset.range d, (2 * (j : ℚ) + 1 - (d : ℚ))) - (d : ℚ) := by
      have hterm : ∀ j ∈ Finset.range d,
          2 * (j : ℚ) + 1 - ((d + 1 : ℕ) : ℚ) = (2 * (j : ℚ) + 1 - (d : ℚ)) - 1 := by
        intro j _
        push_cast
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hsplit, ih]
    push_cast
    ring

private theorem sum_range_two_mul_sub_int (d : ℕ) :
    ∑ j ∈ Finset.range d, (2 * (j : ℤ) + 1 - (d : ℤ)) = 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ]
    have hsplit : ∑ j ∈ Finset.range d, (2 * (j : ℤ) + 1 - ((d + 1 : ℕ) : ℤ)) =
        (∑ j ∈ Finset.range d, (2 * (j : ℤ) + 1 - (d : ℤ))) - (d : ℤ) := by
      have hterm : ∀ j ∈ Finset.range d,
          2 * (j : ℤ) + 1 - ((d + 1 : ℕ) : ℤ) = (2 * (j : ℤ) + 1 - (d : ℤ)) - 1 := by
        intro j _
        push_cast
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hsplit, ih]
    push_cast
    ring

/-- The affine tail of an eventually affine sequence annihilated by the symmetric `R_d` sum
(`d ≥ 1`) must vanish identically . -/
theorem odd_eventuallyAffine_tail_eq_zero {u : ℤ → ℚ} {d N : ℕ} {a b : ℚ} (hd : 1 ≤ d)
    (haff : ∀ k : ℤ, (N : ℤ) ≤ k → u k = a * (k : ℚ) + b)
    (hsum : ∀ k : ℤ, 1 ≤ k →
      ∑ j ∈ Finset.range d, u (k + 1 - (d : ℤ) + 2 * (j : ℤ)) = 0) :
    a = 0 ∧ b = 0 := by
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hval (k : ℤ) (hk : (N : ℤ) + (d : ℤ) ≤ k) : a * (k : ℚ) + b = 0 := by
    have h0 := hsum k (by omega)
    have hrew : ∀ j ∈ Finset.range d,
        u (k + 1 - (d : ℤ) + 2 * (j : ℤ)) =
          (a * (k : ℚ) + b) + a * (2 * (j : ℚ) + 1 - (d : ℚ)) := by
      intro j _
      rw [haff _ (by omega)]
      push_cast
      ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, sum_range_two_mul_sub_rat,
      mul_zero, add_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left hd0
  have hk1 := hval ((N : ℤ) + (d : ℤ)) le_rfl
  have hk2 := hval ((N : ℤ) + (d : ℤ) + 1) (by omega)
  push_cast at hk1 hk2
  have ha : a = 0 := by linarith
  exact ⟨ha, by rw [ha] at hk1; linarith⟩

/-- **Lemma A.6 (odd-extension symmetric sum annihilation):**
an odd, eventually affine sequence `u : ℤ → ℚ` whose symmetric length-`d` (`d ≥ 1`) sums vanish
for all `k ≥ 1` vanishes identically on `ℤ`. -/
theorem odd_eventuallyAffine_sum_eq_zero {u : ℤ → ℚ} {d : ℕ} (hd : 1 ≤ d)
    (hodd : ∀ k : ℤ, u (-k) = -u k)
    (haff : ∃ N : ℕ, ∃ a b : ℚ, ∀ k : ℤ, (N : ℤ) ≤ k → u k = a * (k : ℚ) + b)
    (hsum : ∀ k : ℤ, 1 ≤ k →
      ∑ j ∈ Finset.range d, u (k + 1 - (d : ℤ) + 2 * (j : ℤ)) = 0) :
    ∀ k : ℤ, u k = 0 := by
  obtain ⟨N, a, b, haff⟩ := haff
  obtain ⟨ha, hb⟩ := odd_eventuallyAffine_tail_eq_zero hd haff hsum
  have htail : ∀ k : ℤ, (N : ℤ) ≤ k → u k = 0 := by
    intro k hk
    rw [haff k hk, ha, hb]
    ring
  have hu0 : u 0 = 0 := by
    have h0 := hodd 0
    simp only [neg_zero] at h0
    linarith
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hdown : ∀ n : ℕ, ∀ m : ℕ, 1 ≤ m → N ≤ m + n → u (m : ℤ) = 0 := by
    intro n
    induction n with
    | zero =>
      intro m _ hNm
      exact htail (m : ℤ) (by omega)
    | succ n ih =>
      intro m hm hNm
      have h0 := hsum ((m : ℤ) + ((d' + 1 : ℕ) : ℤ) - 1) (by omega)
      rw [Finset.sum_range_succ'] at h0
      have hrest :
          ∑ j ∈ Finset.range d',
            u ((m : ℤ) + ((d' + 1 : ℕ) : ℤ) - 1 + 1 - ((d' + 1 : ℕ) : ℤ) +
              2 * ((j + 1 : ℕ) : ℤ)) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        have hidx : (m : ℤ) + ((d' + 1 : ℕ) : ℤ) - 1 + 1 - ((d' + 1 : ℕ) : ℤ) +
            2 * ((j + 1 : ℕ) : ℤ) = ((m + 2 * j + 2 : ℕ) : ℤ) := by
          push_cast
          ring
        rw [hidx]
        exact ih (m + 2 * j + 2) (by omega) (by omega)
      have hbase : (m : ℤ) + ((d' + 1 : ℕ) : ℤ) - 1 + 1 - ((d' + 1 : ℕ) : ℤ) +
          2 * ((0 : ℕ) : ℤ) = (m : ℤ) := by
        push_cast
        ring
      rw [hrest, zero_add, hbase] at h0
      exact h0
  intro k
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hpos : u (-k) = 0 := by
      have h1 : 1 ≤ (-k).toNat := by omega
      have h2 : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
      rw [← h2]
      exact hdown N (-k).toNat h1 (by omega)
    have ho := hodd k
    linarith
  · exact hu0
  · have h1 : 1 ≤ k.toNat := by omega
    have h2 : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
    rw [← h2]
    exact hdown N k.toNat h1 (by omega)

/-- Integer-valued corollary of `odd_eventuallyAffine_sum_eq_zero`. -/
theorem odd_eventuallyAffine_int_sum_eq_zero {u : ℤ → ℤ} {d : ℕ} (hd : 1 ≤ d)
    (hodd : ∀ k : ℤ, u (-k) = -u k)
    (haff : ∃ N : ℕ, ∃ a b : ℤ, ∀ k : ℤ, (N : ℤ) ≤ k → u k = a * k + b)
    (hsum : ∀ k : ℤ, 1 ≤ k →
      ∑ j ∈ Finset.range d, u (k + 1 - (d : ℤ) + 2 * (j : ℤ)) = 0) :
    ∀ k : ℤ, u k = 0 := by
  obtain ⟨N, a, b, haff⟩ := haff
  have hq : ∀ k : ℤ, (u k : ℚ) = 0 := by
    apply odd_eventuallyAffine_sum_eq_zero (u := fun k => (u k : ℚ)) hd
    · intro k
      rw [hodd k, Int.cast_neg]
    · refine ⟨N, (a : ℚ), (b : ℚ), fun k hk => ?_⟩
      rw [haff k hk]
      push_cast
      ring
    · intro k hk
      have hs := hsum k hk
      exact_mod_cast hs
  intro k
  exact_mod_cast hq k

private theorem dvd_sum_range {a : ℤ} {f : ℕ → ℤ} {n : ℕ}
    (h : ∀ j < n, a ∣ f j) : a ∣ ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact dvd_add (ih fun j hj => h j (Nat.lt_succ_of_lt hj)) (h n (Nat.lt_succ_self n))

/-- Modulo-2 odd-extension symmetric sum annihilation for odd `d` :
if `d` is odd and an odd eventually affine integer sequence has all symmetric `R_d` sums even,
then every value `u k` is even. -/
theorem odd_eventuallyAffine_mod_two_sum_eq_zero {u : ℤ → ℤ} {d : ℕ} (hd : d % 2 = 1)
    (hodd : ∀ k : ℤ, u (-k) = -u k)
    (haff : ∃ N : ℕ, ∃ a b : ℤ, ∀ k : ℤ, (N : ℤ) ≤ k → u k = a * k + b)
    (hsum : ∀ k : ℤ, 1 ≤ k →
      (2 : ℤ) ∣ ∑ j ∈ Finset.range d, u (k + 1 - (d : ℤ) + 2 * (j : ℤ))) :
    ∀ k : ℤ, (2 : ℤ) ∣ u k := by
  obtain ⟨N, a, b, haff⟩ := haff
  have hval (k : ℤ) (hk : (N : ℤ) + (d : ℤ) ≤ k) : (2 : ℤ) ∣ a * k + b := by
    have h0 := hsum k (by omega)
    have hrew : ∀ j ∈ Finset.range d,
        u (k + 1 - (d : ℤ) + 2 * (j : ℤ)) = (a * k + b) + a * (2 * (j : ℤ) + 1 - (d : ℤ)) := by
      intro j _
      rw [haff _ (by omega)]
      ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, sum_range_two_mul_sub_int,
      mul_zero, add_zero] at h0
    rcases h0 with ⟨q, hq⟩
    have hmod : (d : ℤ) * (a * k + b) % 2 = 0 := by omega
    have hdm : (d : ℤ) % 2 = 1 := by omega
    have hmul := Int.mul_emod (d : ℤ) (a * k + b) 2
    rw [hmod, hdm, one_mul] at hmul
    omega
  have hk1 := hval ((N : ℤ) + (d : ℤ)) le_rfl
  have hk2 := hval ((N : ℤ) + (d : ℤ) + 1) (by omega)
  have ha : (2 : ℤ) ∣ a := by
    have hsub := dvd_sub hk2 hk1
    simpa only [show a * ((N : ℤ) + (d : ℤ) + 1) + b - (a * ((N : ℤ) + (d : ℤ)) + b) = a by
      ring] using hsub
  have hb : (2 : ℤ) ∣ b := by
    have hsub := dvd_sub hk1 (dvd_mul_of_dvd_left ha ((N : ℤ) + (d : ℤ)))
    simpa only [add_sub_cancel_left] using hsub
  have htail : ∀ k : ℤ, (N : ℤ) ≤ k → (2 : ℤ) ∣ u k := by
    intro k hk
    rw [haff k hk]
    exact dvd_add (dvd_mul_of_dvd_left ha k) hb
  have hu0 : (2 : ℤ) ∣ u 0 := by
    have h0 := hodd 0
    simp only [neg_zero] at h0
    have hz : u 0 = 0 := by omega
    rw [hz]
    exact dvd_zero 2
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hdown : ∀ n : ℕ, ∀ m : ℕ, 1 ≤ m → N ≤ m + n → (2 : ℤ) ∣ u (m : ℤ) := by
    intro n
    induction n with
    | zero =>
      intro m _ hNm
      exact htail (m : ℤ) (by omega)
    | succ n ih =>
      intro m hm hNm
      have h0 := hsum ((m : ℤ) + ((d' + 1 : ℕ) : ℤ) - 1) (by omega)
      rw [Finset.sum_range_succ'] at h0
      have hrest :
          (2 : ℤ) ∣ ∑ j ∈ Finset.range d',
            u ((m : ℤ) + ((d' + 1 : ℕ) : ℤ) - 1 + 1 - ((d' + 1 : ℕ) : ℤ) +
              2 * ((j + 1 : ℕ) : ℤ)) := by
        apply dvd_sum_range
        intro j _
        have hidx : (m : ℤ) + ((d' + 1 : ℕ) : ℤ) - 1 + 1 - ((d' + 1 : ℕ) : ℤ) +
            2 * ((j + 1 : ℕ) : ℤ) = ((m + 2 * j + 2 : ℕ) : ℤ) := by
          push_cast
          ring
        rw [hidx]
        exact ih (m + 2 * j + 2) (by omega) (by omega)
      have hbase : (m : ℤ) + ((d' + 1 : ℕ) : ℤ) - 1 + 1 - ((d' + 1 : ℕ) : ℤ) +
          2 * ((0 : ℕ) : ℤ) = (m : ℤ) := by
        push_cast
        ring
      rw [hbase] at h0
      have hsub := dvd_sub h0 hrest
      simpa only [add_sub_cancel_left] using hsub
  intro k
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hpos : (2 : ℤ) ∣ u (-k) := by
      have h1 : 1 ≤ (-k).toNat := by omega
      have h2 : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
      rw [← h2]
      exact hdown N (-k).toNat h1 (by omega)
    rw [hodd k] at hpos
    exact dvd_neg.mp hpos
  · exact hu0
  · have h1 : 1 ≤ k.toNat := by omega
    have h2 : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
    rw [← h2]
    exact hdown N k.toNat h1 (by omega)

/-! ### Behavior of period-four oscillations under symmetric `R_d` sums -/

/-- For even `d = 2m`, the symmetric `R_d` sum annihilates every period-four oscillation
identically . -/
theorem osc_symmetric_sum_even (m : ℕ) (z : ℤ) :
    ∑ j ∈ Finset.range (2 * m), osc (z + 2 * (j : ℤ)) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, zero_add]
    have hpair : z + 2 * ((2 * m + 1 : ℕ) : ℤ) = (z + 2 * ((2 * m : ℕ) : ℤ)) + 2 := by
      push_cast
      ring
    rw [hpair]
    exact osc_add_two_sum _

/-- For odd `d = 2m + 1`, the symmetric `R_d` sum multiplies the period-four sine by `(-1)^m`
. -/
theorem osc_symmetric_sum_odd (m : ℕ) (k : ℤ) :
    ∑ j ∈ Finset.range (2 * m + 1),
      osc (k + 1 - ((2 * m + 1 : ℕ) : ℤ) + 2 * (j : ℤ)) = (-1 : ℤ) ^ m * osc k := by
  rw [Finset.sum_range_succ, osc_symmetric_sum_even m (k + 1 - ((2 * m + 1 : ℕ) : ℤ)), zero_add]
  have hidx : k + 1 - ((2 * m + 1 : ℕ) : ℤ) + 2 * ((2 * m : ℕ) : ℤ) = k + 2 * (m : ℤ) := by
    push_cast
    ring
  rw [hidx]
  exact osc_add_two_mul k m

/-- For odd `d = 2m + 1`, the period-four cosine `k ↦ osc (k + 1)` changes by the exact same
common sign `(-1)^m` as the sine . -/
theorem cos4_symmetric_sum_odd (m : ℕ) (k : ℤ) :
    ∑ j ∈ Finset.range (2 * m + 1),
      osc (k + 1 - ((2 * m + 1 : ℕ) : ℤ) + 2 * (j : ℤ) + 1) =
        (-1 : ℤ) ^ m * osc (k + 1) := by
  have hrew : ∀ j ∈ Finset.range (2 * m + 1),
      osc (k + 1 - ((2 * m + 1 : ℕ) : ℤ) + 2 * (j : ℤ) + 1) =
        osc ((k + 1) + 1 - ((2 * m + 1 : ℕ) : ℤ) + 2 * (j : ℤ)) := by
    intro j _
    congr 1
    ring
  rw [Finset.sum_congr rfl hrew]
  exact osc_symmetric_sum_odd m (k + 1)

/-! ### Part 3B: 2-adic valuation gap preservation (, ) -/

theorem padicValInt_neg (p : ℕ) (z : ℤ) : padicValInt p (-z) = padicValInt p z := by
  simp [padicValInt]

theorem padicValInt_neg_one_pow_mul (p m : ℕ) (z : ℤ) :
    padicValInt p ((-1 : ℤ) ^ m * z) = padicValInt p z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, neg_one_mul, padicValInt_neg, ih]

/-- Adding a `2^k`-divisible perturbation to a nonzero integer `z` with `padicValInt 2 z < k`
preserves nonvanishing and leaves `padicValInt 2` unchanged. -/
theorem padicValInt_add_of_pow_dvd {z δ : ℤ} {k : ℕ} (hz : z ≠ 0)
    (hlt : padicValInt 2 z < k) (hdvd : (2 : ℤ) ^ k ∣ δ) :
    z + δ ≠ 0 ∧ padicValInt 2 (z + δ) = padicValInt 2 z := by
  set m := padicValInt 2 z
  have hm_dvd_z : (2 : ℤ) ^ m ∣ z := padicValInt_dvd z
  have hm_dvd_δ : (2 : ℤ) ^ m ∣ δ := (pow_dvd_pow (2 : ℤ) (le_of_lt hlt)).trans hdvd
  have hm_dvd_sum : (2 : ℤ) ^ m ∣ z + δ := dvd_add hm_dvd_z hm_dvd_δ
  have hnot : ¬ ((2 : ℤ) ^ (m + 1) ∣ z + δ) := by
    intro h
    have hδ' : (2 : ℤ) ^ (m + 1) ∣ δ := (pow_dvd_pow (2 : ℤ) (by omega)).trans hdvd
    have hz' : (2 : ℤ) ^ (m + 1) ∣ z := by
      have hsub := dvd_sub h hδ'
      simpa only [add_sub_cancel_right] using hsub
    have hiff := (padicValInt_dvd_iff_of_ne_one (p := 2) (by decide) (m + 1) z).mp hz'
    rcases hiff with h0 | hle
    · exact hz h0
    · omega
  have hne : z + δ ≠ 0 := by
    intro h0
    rw [h0] at hnot
    exact hnot (dvd_zero _)
  have hge : m ≤ padicValInt 2 (z + δ) := by
    have hiff := (padicValInt_dvd_iff_of_ne_one (p := 2) (by decide) m (z + δ)).mp hm_dvd_sum
    exact hiff.resolve_left hne
  have hlt' : padicValInt 2 (z + δ) < m + 1 :=
    Nat.lt_of_not_ge fun hle =>
      hnot ((padicValInt_dvd_iff_of_ne_one (p := 2) (by decide) (m + 1) (z + δ)).mpr (Or.inr hle))
  exact ⟨hne, by omega⟩

/-- An integral linear functional decomposed into an affine component plus two period-four
oscillatory components with amplitudes `amp₁, amp₂ ∈ ℤ`. -/
structure OscFunctional (M : Type*) [AddCommGroup M] [Module ℤ M] where
  aff : M →ₗ[ℤ] ℤ
  osc₁ : M →ₗ[ℤ] ℤ
  osc₂ : M →ₗ[ℤ] ℤ
  amp₁ : ℤ
  amp₂ : ℤ

section OscFunctional

variable {M : Type*} [AddCommGroup M] [Module ℤ M]

/-- Evaluate an oscillatory functional at a lattice vector `v`. -/
def OscFunctional.eval (F : OscFunctional M) (v : M) : ℤ :=
  F.aff v + F.amp₁ * F.osc₁ v + F.amp₂ * F.osc₂ v

/-- Pull an oscillatory functional back along an invertible `ℤ`-linear lattice automorphism. -/
def OscFunctional.pullback (F : OscFunctional M) (e : M ≃ₗ[ℤ] M) : OscFunctional M where
  aff := F.aff.comp e.toLinearMap
  osc₁ := F.osc₁.comp e.toLinearMap
  osc₂ := F.osc₂.comp e.toLinearMap
  amp₁ := F.amp₁
  amp₂ := F.amp₂

@[simp] theorem OscFunctional.eval_pullback (F : OscFunctional M) (e : M ≃ₗ[ℤ] M) (v : M) :
    (F.pullback e).eval v = F.eval (e v) := rfl

/-- Strict 2-adic valuation gap witnessed at `v`: `F.eval v ≠ 0`, and its 2-adic valuation is
strictly below that of both oscillatory amplitudes (treating amplitude `0` as having infinite
2-adic valuation). -/
def OscFunctional.HasTwoAdicGapAt (F : OscFunctional M) (v : M) : Prop :=
  F.eval v ≠ 0 ∧
    (F.amp₁ = 0 ∨ padicValInt 2 (F.eval v) < padicValInt 2 F.amp₁) ∧
    (F.amp₂ = 0 ∨ padicValInt 2 (F.eval v) < padicValInt 2 F.amp₂)

theorem OscFunctional.hasTwoAdicGapAt_of_lt_min {F : OscFunctional M} {v : M}
    (hv : F.eval v ≠ 0)
    (hgap : padicValInt 2 (F.eval v) < min (padicValInt 2 F.amp₁) (padicValInt 2 F.amp₂)) :
    F.HasTwoAdicGapAt v :=
  ⟨hv, Or.inr (lt_of_lt_of_le hgap (min_le_left _ _)),
    Or.inr (lt_of_lt_of_le hgap (min_le_right _ _))⟩

theorem OscFunctional.lt_min_of_hasTwoAdicGapAt {F : OscFunctional M} {v : M}
    (hgap : F.HasTwoAdicGapAt v) (h₁ : F.amp₁ ≠ 0) (h₂ : F.amp₂ ≠ 0) :
    padicValInt 2 (F.eval v) < min (padicValInt 2 F.amp₁) (padicValInt 2 F.amp₂) :=
  lt_min (hgap.2.1.resolve_left h₁) (hgap.2.2.resolve_left h₂)

/-- Exact divisibility characterization of a strict 2-adic valuation gap. -/
theorem OscFunctional.hasTwoAdicGapAt_iff_exists_pow_dvd {F : OscFunctional M} {v : M} :
    F.HasTwoAdicGapAt v ↔
      ∃ k : ℕ, (2 : ℤ) ^ k ∣ F.amp₁ ∧ (2 : ℤ) ^ k ∣ F.amp₂ ∧ ¬ ((2 : ℤ) ^ k ∣ F.eval v) := by
  constructor
  · rintro ⟨hv, h₁, h₂⟩
    refine ⟨padicValInt 2 (F.eval v) + 1, ?_, ?_, ?_⟩
    · rcases h₁ with h0 | hlt
      · rw [h0]; exact dvd_zero _
      · exact (padicValInt_dvd_iff_of_ne_one (p := 2) (by decide) _ F.amp₁).mpr (Or.inr (by omega))
    · rcases h₂ with h0 | hlt
      · rw [h0]; exact dvd_zero _
      · exact (padicValInt_dvd_iff_of_ne_one (p := 2) (by decide) _ F.amp₂).mpr (Or.inr (by omega))
    · intro hd
      have hiff := (padicValInt_dvd_iff_of_ne_one (p := 2) (by decide) _ (F.eval v)).mp hd
      rcases hiff with h0 | hle
      · exact hv h0
      · omega
  · rintro ⟨k, h₁, h₂, hnot⟩
    have hv : F.eval v ≠ 0 := by
      intro h0
      rw [h0] at hnot
      exact hnot (dvd_zero _)
    have hlt_k : padicValInt 2 (F.eval v) < k :=
      Nat.lt_of_not_ge fun hle =>
        hnot ((padicValInt_dvd_iff_of_ne_one (p := 2) (by decide) k (F.eval v)).mpr (Or.inr hle))
    have ha₁ : F.amp₁ = 0 ∨ padicValInt 2 (F.eval v) < padicValInt 2 F.amp₁ := by
      rcases (padicValInt_dvd_iff_of_ne_one (p := 2) (by decide) k F.amp₁).mp h₁ with h0 | hle
      · exact Or.inl h0
      · exact Or.inr (by omega)
    have ha₂ : F.amp₂ = 0 ∨ padicValInt 2 (F.eval v) < padicValInt 2 F.amp₂ := by
      rcases (padicValInt_dvd_iff_of_ne_one (p := 2) (by decide) k F.amp₂).mp h₂ with h0 | hle
      · exact Or.inl h0
      · exact Or.inr (by omega)
    exact ⟨hv, ha₁, ha₂⟩

/-- A strict 2-adic valuation gap forces the functional to be nonzero. -/
theorem OscFunctional.eval_ne_zero_of_hasTwoAdicGapAt {F : OscFunctional M} {v : M}
    (hgap : F.HasTwoAdicGapAt v) : F.eval v ≠ 0 :=
  hgap.1

theorem OscFunctional.ne_zero_of_hasTwoAdicGapAt {F : OscFunctional M} {v : M}
    (hgap : F.HasTwoAdicGapAt v) : F.eval ≠ 0 := by
  intro h0
  exact hgap.1 (congrFun h0 v)

/-- Even if the oscillatory amplitudes are annihilated (as under even-`d` `R_d` pullback), the pure affine part remains nonzero with the exact same 2-adic
valuation at `v`. -/
theorem OscFunctional.aff_eval_ne_zero_of_hasTwoAdicGapAt {F : OscFunctional M} {v : M}
    (hgap : F.HasTwoAdicGapAt v) :
    F.aff v ≠ 0 ∧ padicValInt 2 (F.aff v) = padicValInt 2 (F.eval v) := by
  obtain ⟨k, h₁, h₂, hnot⟩ := F.hasTwoAdicGapAt_iff_exists_pow_dvd.mp hgap
  have hlt : padicValInt 2 (F.eval v) < k :=
    Nat.lt_of_not_ge fun hle =>
      hnot ((padicValInt_dvd_iff_of_ne_one (p := 2) (by decide) k (F.eval v)).mpr (Or.inr hle))
  have hosc : (2 : ℤ) ^ k ∣ -(F.amp₁ * F.osc₁ v + F.amp₂ * F.osc₂ v) :=
    dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_left h₂ _))
  have hsum : F.eval v + -(F.amp₁ * F.osc₁ v + F.amp₂ * F.osc₂ v) = F.aff v := by
    unfold OscFunctional.eval
    ring
  have hres := padicValInt_add_of_pow_dvd hgap.1 hlt hosc
  rwa [hsum] at hres

/-- Any invertible `ℤ`-linear lattice automorphism preserves the strict 2-adic valuation gap. -/
theorem OscFunctional.hasTwoAdicGapAt_pullback {F : OscFunctional M} {v : M}
    (e : M ≃ₗ[ℤ] M) (hgap : F.HasTwoAdicGapAt v) :
    (F.pullback e).HasTwoAdicGapAt (e.symm v) := by
  rw [OscFunctional.HasTwoAdicGapAt, OscFunctional.eval_pullback, e.apply_symm_apply]
  exact hgap

theorem OscFunctional.hasTwoAdicGap_pullback_iff (F : OscFunctional M) (e : M ≃ₗ[ℤ] M) :
    (∃ v, (F.pullback e).HasTwoAdicGapAt v) ↔ (∃ v, F.HasTwoAdicGapAt v) := by
  constructor
  · rintro ⟨v, hv⟩
    rw [OscFunctional.HasTwoAdicGapAt, OscFunctional.eval_pullback] at hv
    exact ⟨e v, hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨e.symm v, F.hasTwoAdicGapAt_pullback e hv⟩

/-- Adding any affine perturbation `P` whose value at `v` is divisible by `2^k` (for `k` above
`padicValInt 2 (F.eval v)`) preserves the strict 2-adic valuation gap and exact witness
valuation. -/
theorem OscFunctional.hasTwoAdicGapAt_add_perturbation {F : OscFunctional M} {v : M} {k : ℕ}
    (P : M →ₗ[ℤ] ℤ) (hgap : F.HasTwoAdicGapAt v)
    (hlt : padicValInt 2 (F.eval v) < k) (hP : (2 : ℤ) ^ k ∣ P v) :
    ({ F with aff := F.aff + P } : OscFunctional M).HasTwoAdicGapAt v ∧
      padicValInt 2 (({ F with aff := F.aff + P } : OscFunctional M).eval v) =
        padicValInt 2 (F.eval v) := by
  have heval : ({ F with aff := F.aff + P } : OscFunctional M).eval v = F.eval v + P v := by
    simp only [OscFunctional.eval, LinearMap.add_apply]
    ring
  obtain ⟨hne, hval⟩ := padicValInt_add_of_pow_dvd hgap.1 hlt hP
  rw [← heval] at hne hval
  refine ⟨⟨hne, ?_, ?_⟩, hval⟩
  · simpa only [hval] using hgap.2.1
  · simpa only [hval] using hgap.2.2

/-- Explicit corollary for adding a globally `2^k`-divisible affine perturbation `(2^k) • Q`. -/
theorem OscFunctional.hasTwoAdicGapAt_add_pow_smul {F : OscFunctional M} {v : M} {k : ℕ}
    (Q : M →ₗ[ℤ] ℤ) (hgap : F.HasTwoAdicGapAt v)
    (hlt : padicValInt 2 (F.eval v) < k) :
    ({ F with aff := F.aff + (2 : ℤ) ^ k • Q } : OscFunctional M).HasTwoAdicGapAt v :=
  (F.hasTwoAdicGapAt_add_perturbation ((2 : ℤ) ^ k • Q) hgap hlt
    (by simp only [LinearMap.smul_apply, smul_eq_mul]; exact dvd_mul_right _ _)).1

/-- Flipping both oscillatory amplitudes by a common sign `(-1)^m` (as in odd-`d` `R_d` pullback)
unconditionally preserves any strict 2-adic valuation gap at `v`: both oscillatory contributions
vanish modulo the witnessing power `2^k` before and after the sign change. -/
theorem OscFunctional.hasTwoAdicGapAt_neg_one_pow_amps {F : OscFunctional M} {v : M} (m : ℕ)
    (hgap : F.HasTwoAdicGapAt v) :
    ({ F with
        amp₁ := (-1 : ℤ) ^ m * F.amp₁
        amp₂ := (-1 : ℤ) ^ m * F.amp₂ } : OscFunctional M).HasTwoAdicGapAt v := by
  rw [OscFunctional.hasTwoAdicGapAt_iff_exists_pow_dvd] at hgap ⊢
  obtain ⟨k, h1, h2, hndvd⟩ := hgap
  refine ⟨k, dvd_mul_of_dvd_right h1 _, dvd_mul_of_dvd_right h2 _, ?_⟩
  intro hdvd
  apply hndvd
  have hdiff : F.eval v = ({ F with
        amp₁ := (-1 : ℤ) ^ m * F.amp₁
        amp₂ := (-1 : ℤ) ^ m * F.amp₂ } : OscFunctional M).eval v +
      (1 - (-1 : ℤ) ^ m) * (F.amp₁ * F.osc₁ v + F.amp₂ * F.osc₂ v) := by
    simp only [OscFunctional.eval]
    ring
  rw [hdiff]
  exact dvd_add hdvd (dvd_mul_of_dvd_right
    (dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)) _)

/-- Normalizing a strict 2-adic valuation gap by `2 ^ m` (`m = padicValInt 2 (F.eval v)`) produces
an odd lattice value together with even oscillatory amplitudes . -/
theorem OscFunctional.exists_odd_witness_of_hasTwoAdicGapAt {F : OscFunctional M} {v : M}
    (hgap : F.HasTwoAdicGapAt v) :
    ∃ (m : ℕ) (q a₁ a₂ : ℤ),
      F.eval v = (2 : ℤ) ^ m * q ∧ ¬ ((2 : ℤ) ∣ q) ∧
      F.amp₁ = (2 : ℤ) ^ m * (2 * a₁) ∧ F.amp₂ = (2 : ℤ) ^ m * (2 * a₂) := by
  set m := padicValInt 2 (F.eval v)
  obtain ⟨q, hq⟩ := padicValInt_dvd (p := 2) (F.eval v)
  have hodd : ¬ ((2 : ℤ) ∣ q) := by
    rintro ⟨r, rfl⟩
    have hd : (2 : ℤ) ^ (m + 1) ∣ F.eval v := ⟨r, by rw [hq, pow_succ]; ring⟩
    have hiff := (padicValInt_dvd_iff_of_ne_one (p := 2) (by decide) (m + 1) (F.eval v)).mp hd
    rcases hiff with h0 | hle
    · exact hgap.1 h0
    · omega
  have ha₁ : (2 : ℤ) ^ (m + 1) ∣ F.amp₁ := by
    rcases hgap.2.1 with h0 | hlt
    · rw [h0]; exact dvd_zero _
    · exact (padicValInt_dvd_iff_of_ne_one (p := 2) (by decide) (m + 1) F.amp₁).mpr
        (Or.inr (by omega))
  have ha₂ : (2 : ℤ) ^ (m + 1) ∣ F.amp₂ := by
    rcases hgap.2.2 with h0 | hlt
    · rw [h0]; exact dvd_zero _
    · exact (padicValInt_dvd_iff_of_ne_one (p := 2) (by decide) (m + 1) F.amp₂).mpr
        (Or.inr (by omega))
  obtain ⟨a₁, ha₁⟩ := ha₁
  obtain ⟨a₂, ha₂⟩ := ha₂
  refine ⟨m, q, a₁, a₂, hq, hodd, ?_, ?_⟩
  · rw [ha₁, pow_succ]; ring
  · rw [ha₂, pow_succ]; ring

end OscFunctional

/-! ### Specialization to deterministic conference steps on the balanced monodromy lattice -/

/-- Pullback of a `Test` across a single deterministic conference step `step · a`. -/
def conferenceStepPullback (a : Fin 4) (y : Test) : Test :=
  fun x => (conferenceRay a x).eval y

theorem eval_conferenceStepPullback (r : MonodromyRecord) (a : Fin 4) (y : Test) :
    r.eval (conferenceStepPullback a y) = (step r a).eval y := rfl

/-- Deterministic conference transport preserves the balanced lattice and any 2-adic valuation
gap witness . -/
theorem balanced_conferenceStep_preserves_twoAdicGap (a : Fin 4) (y : Test) (α₁ α₂ : ℤ)
    (v : MonodromyRecord) (bv : Balanced v)
    (hgap : v.eval y ≠ 0 ∧
      (α₁ = 0 ∨ padicValInt 2 (v.eval y) < padicValInt 2 α₁) ∧
      (α₂ = 0 ∨ padicValInt 2 (v.eval y) < padicValInt 2 α₂)) :
    ∃ v' : MonodromyRecord, Balanced v' ∧
      v'.eval (conferenceStepPullback a y) = v.eval y ∧
      v'.eval (conferenceStepPullback a y) ≠ 0 ∧
      (α₁ = 0 ∨ padicValInt 2 (v'.eval (conferenceStepPullback a y)) < padicValInt 2 α₁) ∧
      (α₂ = 0 ∨ padicValInt 2 (v'.eval (conferenceStepPullback a y)) < padicValInt 2 α₂) := by
  refine ⟨step v a, balanced_conference bv a, ?_, ?_, ?_, ?_⟩
  · rw [eval_conferenceStepPullback, conferenceStep_involutive]
  · rw [eval_conferenceStepPullback, conferenceStep_involutive]; exact hgap.1
  · rw [eval_conferenceStepPullback, conferenceStep_involutive]; exact hgap.2.1
  · rw [eval_conferenceStepPullback, conferenceStep_involutive]; exact hgap.2.2

end Paley.Arithmetic.StabilizerStripping
