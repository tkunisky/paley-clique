/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.WideChainBlocks
public import Paley.Higher.PairTreeCheck
import Mathlib.Tactic

/-!
Checking the three generating polynomials and batches of rows
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.WideCert
open Matrix Finset Paley.Tree Paley.Tree.Cholesky FinalSigned BlockCert
open FinalSigned.Adaptive (place positiveDigits Codes fastDot)
open AnchorTree (every_iff)

noncomputable section

variable {d : ℕ} {A B T A' B' T' : ℕ → Table}

private lemma total_eq (d : ℕ) (f : ℕ → ℤ) : total d f = ∑ j ∈ range d, f j := by
  induction d with
  | zero => simp [total]
  | succ d ih =>
    change total d f + f d = _
    rw [ih, sum_range_succ]

theorem conversion_band (hA : checkConversion d 12 A A' = true)
    (hB : checkConversion d 12 B B' = true) (hT : checkConversion d 12 T T' = true) :
    checkConversion d 120 (band A B T) (band A' B' T') = true := by
  simp only [checkConversion, every_iff, decide_eq_true_eq, total_eq] at *
  intro l hl i _ j _
  have hi := Nat.mod_lt i (by decide : 0 < 12)
  have hj := Nat.mod_lt j (by decide : 0 < 12)
  specialize hA l hl _ hi _ hj
  specialize hB l hl _ hi _ hj
  specialize hT l hl _ hi _ hj
  by_cases h : i / 12 = j / 12
  · by_cases hz : i / 12 = 0
    · simp only [band, ite_eq_left h, ite_eq_left hz, mul_sub, sum_sub_distrib,
        mul_left_comm _ (blockNum (i / 12)), mul_left_comm _ blockDen, ← Finset.mul_sum, hA, hT]
    · simp only [band, ite_eq_left h, ite_eq_right hz, sub_zero,
        mul_left_comm _ (blockNum (i / 12)), ← Finset.mul_sum, hA]
  by_cases he : i / 12 + 1 = j / 12 ∨ j / 12 + 1 = i / 12
  · simp only [band, ite_eq_right h, ite_eq_left he, mul_neg, sum_neg_distrib,
      mul_left_comm _ (blockNum _), ← Finset.mul_sum, hB]
  simp [band, h, he]

def smallInputs (d : ℕ) (A : ℕ → Table) : Bool :=
  every (d + 1) fun k => every 12 fun i => every 12 fun j =>
    decide (A k j i = A k i j ∧ |A k i j| ≤ 2 ^ 218)

private lemma blockBound : ∀ i : Fin 10, |blockNum i| ≤ 2 ^ 100 := by
  decide +kernel

theorem inputs_band (hA : smallInputs d A = true) (hB : smallInputs d B = true)
    (hT : smallInputs d T = true) : checkInputs 120 d (band A B T) = true := by
  simp only [checkInputs, smallInputs, every_iff, decide_eq_true_eq] at *
  intro k hk i hi j hj
  have hm := Nat.mod_lt i (by decide : 0 < 12)
  have hn := Nat.mod_lt j (by decide : 0 < 12)
  specialize hA k hk _ hm _ hn
  specialize hB k hk _ hm _ hn
  specialize hT k hk _ hm _ hn
  have mul {x y : ℤ} (hx : |x| ≤ 2 ^ 100) (hy : |y| ≤ 2 ^ 218) :
      |x * y| ≤ 2 ^ 318 := by
    rw [abs_mul]
    exact (mul_le_mul hx hy (abs_nonneg _) (by positivity)).trans (by decide +kernel)
  constructor
  · simp only [band, hA.1, hB.1, hT.1, max_comm (j / 12), or_comm]
    by_cases h : j / 12 = i / 12
    · rw [h]
    simp [h, Ne.symm h]
  have ha := mul (blockBound ⟨i / 12, by omega⟩) hA.2
  have ht := mul (show |blockDen| ≤ 2 ^ 100 by decide +kernel) hT.2
  have hb := mul (blockBound ⟨max (i / 12) (j / 12), by omega⟩) hB.2
  simp only [abs_le] at ha ht hb
  simp only [band, abs_le]
  split_ifs <;> omega

def part (p : ℕ → Bool) (a b : ℕ) : Bool :=
  every (b - a) fun i => p (a+i)

theorem combine {a b c : ℕ} {p : ℕ → Bool}
    (h : part p a b = true) (h' : part p b c = true) : part p a c = true := by
  simp only [part, every_iff] at *
  intro i hi
  by_cases hlt : a+i < b
  · exact h i (by omega)
  have he := h' (a+i-b) (by omega)
  rwa [show b + (a+i-b) = a+i by omega] at he

theorem finish {n : ℕ} {p : ℕ → Bool} (h : part p 0 n = true) : every n p = true := by
  simpa only [part, Nat.sub_zero, Nat.zero_add] using h

def testRow (n m : ℕ) (P : Table) (X Y : Codes) (r e : ℤ) (i : ℕ) :=
  let d := 2 * (m + 1)
  every (i+1) fun j =>
    let t := radius d e
    let u := P i j - center t i j -
      r * (fastDot n (m + 1) X i j + (place 1 : ℤ) * fastDot n m Y i j)
    positiveDigits (d + 1) (t + u) && positiveDigits (d + 1) (t - u)

theorem complete {n m : ℕ} {P : Table} {X Y : Codes} {r e : ℤ}
    (h : n ≤ 124 ∧ m ≤ 7 ∧ 0 ≤ r ∧ r ≤ 2 ^ 320 ∧ 0 < e ∧ e ≤ 2 ^ 320)
    (hc : every (2 * (m + 1) + 1) (fun k =>
      let c : ℤ := (2 * (m + 1)).choose k
      decide (0 < c ∧ c ≤ 2 ^ 16 ∧ c * (r / c) = r)) = true)
    (hrows : part (testRow n m P X Y r e) 0 n = true) : check n m P X Y r e = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true h, hc⟩, finish hrows⟩

end

end Paley.Higher.WideCert
