/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Four-Involutions Tree Model (`lem:tree`, `lem:quadratic`, `lem:copies`)

Implements the vertices of the 4-regular tree (reduced words in the free product of four groups of
order two), the left and right regular involution operators, the exact Chebyshev kernel formula
used in Lemma 10.2 (`lem:branch`, the manuscript ), and the exact
algebraic branch-elimination identities for Lemma 9.2 (`lem:quadratic`)
and Lemma 14.1 (`lem:copies`):
- `FreeFourInv`: reduced words over `Fin 4` with no adjacent equal letters.
- `leftMul`, `rightMul`: commuting left/right involutive actions by generators `u₀, u₁, u₂, u₃`.
- `genOp`, `altWord`, `altOp`: right-regular involution operators on finitely supported functions
 `FreeFourInv →₀ ℝ` and alternating two-color path operators.
- `chebPairOp_eq_half_alt`: exact Chebyshev identity
 `T_j((u_a + u_b)/2) = (1/2)(W_{a,b,j} + W_{b,a,j})` for `a ≠ b` and `j ≥ 1`.
- `treeChebAvg_apply`: exact kernel formula for `L_{T_j} = (1/6) ∑_{a < b} T_j((u_a + u_b)/2)`
 giving `1` at `[]` (`j = 0`), `1/4` on edges (`j = 1`), and `1/12` on alternating two-color words
 of length `j ≥ 2`.
- `quadraticMajorant_branch_eq`, `quadraticMajorant_line_eq`, `quadraticMajorant_partial_frac`:
 exact algebraic identities for `lem:quadratic`.
- `lowerEdge_branch_eq`, `lowerEdge_Rminus_diag0_lt`, `lowerEdge_Rminus_diag1_lt`: exact branch
 elimination and rational inverse-moment bounds for `A_- = I + X²` in `lem:copies`.
-/

open scoped BigOperators

public section

namespace Paley.Tree

section ReducedWords

/-- Decidable predicate for reduced words in `ℤ/2 * ℤ/2 * ℤ/2 * ℤ/2`: no adjacent equal letters. -/
@[expose] def isReduced : List (Fin 4) → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a ≠ b) && isReduced (b :: t)

/-- Vertices of the 4-regular tree: reduced words over `Fin 4`. -/
@[expose] def FreeFourInv : Type := { w : List (Fin 4) // isReduced w = true }

instance : DecidableEq FreeFourInv := inferInstanceAs (DecidableEq { w // isReduced w = true })

/-- The root (empty word) of `FreeFourInv`. -/
@[expose] def rootWord : FreeFourInv := ⟨[], rfl⟩

lemma isReduced_tail {a : Fin 4} {t : List (Fin 4)} (h : isReduced (a :: t) = true) :
    isReduced t = true := by
  cases t with
  | nil => rfl
  | cons b s =>
    simp only [isReduced, Bool.and_eq_true] at h
    exact h.2

lemma isReduced_cons_of_ne {a : Fin 4} {t : List (Fin 4)} (ht : isReduced t = true)
    (hne : ∀ b s, t = b :: s → a ≠ b) : isReduced (a :: t) = true := by
  cases t with
  | nil => rfl
  | cons b s =>
    simp only [isReduced, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hne b s rfl, ht⟩

lemma isReduced_append_singleton {w : List (Fin 4)} {c : Fin 4} (hw : isReduced w = true)
    (hne : w.getLast? ≠ some c) : isReduced (w ++ [c]) = true := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, ne_eq, Option.some.injEq] at hne
      simp [isReduced, hne]
    | cons b s =>
      simp only [isReduced, Bool.and_eq_true, decide_eq_true_eq] at hw
      simp only [List.cons_append, isReduced, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hw.1, ih hw.2 ?_⟩
      simpa using hne

lemma isReduced_dropLast {w : List (Fin 4)} (hw : isReduced w = true) :
    isReduced w.dropLast = true := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b s =>
      cases s with
      | nil => rfl
      | cons d u =>
        have htail := isReduced_tail hw
        simp only [isReduced, Bool.and_eq_true, decide_eq_true_eq] at hw
        simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), isReduced,
          Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hw.1, ih htail⟩

/-- Left multiplication by generator `c : Fin 4` on `FreeFourInv`. -/
@[expose] def leftMul (c : Fin 4) : FreeFourInv → FreeFourInv
  | ⟨[], _⟩ => ⟨[c], rfl⟩
  | ⟨a :: t, hl⟩ =>
    if h : a = c then
      ⟨t, isReduced_tail hl⟩
    else
      ⟨c :: a :: t, by
        simp only [isReduced, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨Ne.symm h, hl⟩⟩

lemma leftMul_invol (c : Fin 4) (w : FreeFourInv) : leftMul c (leftMul c w) = w := by
  rcases w with ⟨l, hl⟩
  cases l with
  | nil =>
    apply Subtype.ext; simp [leftMul]
  | cons a t =>
    by_cases h : a = c
    · subst h
      have hhead : ∀ b s, t = b :: s → a ≠ b := by
        rintro b s rfl
        simp only [isReduced, Bool.and_eq_true, decide_eq_true_eq] at hl
        exact hl.1
      cases t with
      | nil => apply Subtype.ext; simp [leftMul]
      | cons b s =>
        have hab : b ≠ a := Ne.symm (hhead b s rfl)
        apply Subtype.ext
        simp [leftMul, hab]
    · apply Subtype.ext
      simp [leftMul, h]

/-- Right multiplication by generator `c : Fin 4` on `FreeFourInv`. -/
@[expose] def rightMul (w : FreeFourInv) (c : Fin 4) : FreeFourInv :=
  if h : w.val.getLast? = some c then
    ⟨w.val.dropLast, isReduced_dropLast w.property⟩
  else
    ⟨w.val ++ [c], isReduced_append_singleton w.property h⟩

private lemma getLast?_dropLast_ne {w : List (Fin 4)} {c : Fin 4}
    (hw : isReduced w = true) (hlast : w.getLast? = some c) :
    w.dropLast.getLast? ≠ some c := by
  induction w with
  | nil => simp at hlast
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b s =>
      cases s with
      | nil =>
        simp only [isReduced, Bool.and_eq_true, decide_eq_true_eq] at hw
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
        subst hlast
        simpa using hw.1
      | cons d u =>
        have htail := isReduced_tail hw
        have hlt : (b :: d :: u).getLast? = some c := by simpa using hlast
        have hrec := ih htail hlt
        have hne : (b :: d :: u).dropLast ≠ [] := by simp
        simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
        have hcons : (a :: b :: (d :: u).dropLast).getLast? = (b :: (d :: u).dropLast).getLast? :=
          List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)
        rw [hcons]
        simpa [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)] using hrec

private lemma dropLast_append_of_getLast?_eq {α : Type*} {w : List α} {c : α}
    (h : w.getLast? = some c) : w.dropLast ++ [c] = w := by
  induction w with
  | nil => simp at h
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at h
      subst h; rfl
    | cons b s =>
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.cons_append]
      congr 1
      exact ih (by simpa using h)

lemma rightMul_invol (w : FreeFourInv) (c : Fin 4) : rightMul (rightMul w c) c = w := by
  rcases w with ⟨l, hl⟩
  by_cases h : l.getLast? = some c
  · have hne := getLast?_dropLast_ne hl h
    apply Subtype.ext
    simp only [rightMul, h, ↓reduceDIte, hne]
    exact dropLast_append_of_getLast?_eq h
  · apply Subtype.ext
    simp only [rightMul, h, ↓reduceDIte, List.getLast?_concat]
    simp

lemma rightMul_ne_self (w : FreeFourInv) (c : Fin 4) : rightMul w c ≠ w := by
  intro heq
  have hlen := congrArg (fun u : FreeFourInv => u.val.length) heq
  rcases w with ⟨l, hl⟩
  by_cases h : l.getLast? = some c
  · have hpos : 0 < l.length := by
      cases l with
      | nil => simp at h
      | cons _ _ => simp
    simp only [rightMul, h, ↓reduceDIte, List.length_dropLast] at hlen
    omega
  · simp only [rightMul, h, ↓reduceDIte, List.length_append, List.length_singleton] at hlen
    omega

lemma leftMul_rightMul_comm (a b : Fin 4) (w : FreeFourInv) :
    leftMul a (rightMul w b) = rightMul (leftMul a w) b := by
  rcases w with ⟨l, hl⟩
  cases l with
  | nil =>
    by_cases hab : a = b
    · subst hab; apply Subtype.ext; simp [leftMul, rightMul]
    · apply Subtype.ext; simp [leftMul, rightMul, hab, Ne.symm hab]
  | cons x t =>
    cases t with
    | nil =>
      by_cases hax : x = a <;> by_cases hbx : x = b
      · subst hax; subst hbx; apply Subtype.ext; simp [leftMul, rightMul]
      · subst hax; apply Subtype.ext; simp [leftMul, rightMul, hbx]
      · subst hbx; apply Subtype.ext; simp [leftMul, rightMul, hax]
      · apply Subtype.ext; simp [leftMul, rightMul, hax, hbx]
    | cons y s =>
      have hlast_eq : (x :: y :: s).getLast? = (y :: s).getLast? := rfl
      by_cases hax : x = a <;> by_cases hlb : (y :: s).getLast? = some b
      · apply Subtype.ext
        simp [leftMul, rightMul, hlb, hax]
      · apply Subtype.ext
        simp [leftMul, rightMul, hlb, hax]
      · apply Subtype.ext
        have hlast3 : (a :: x :: y :: s).getLast? = some b := by simpa using hlb
        simp [leftMul, rightMul, hlast_eq, hlb, hax, hlast3]
      · apply Subtype.ext
        simp [leftMul, rightMul, hlast_eq, hlb, hax]

/-- Alternating two-color reduced word of length `j` starting with `a` (`a ≠ b`). -/
@[expose] def altWordList (a b : Fin 4) : ℕ → List (Fin 4)
  | 0 => []
  | j + 1 => a :: altWordList b a j

lemma altWordList_length (a b : Fin 4) (j : ℕ) : (altWordList a b j).length = j := by
  induction j generalizing a b with
  | zero => rfl
  | succ j ih => simp [altWordList, ih]

lemma isReduced_altWordList {a b : Fin 4} (hab : a ≠ b) (j : ℕ) :
    isReduced (altWordList a b j) = true := by
  induction j generalizing a b with
  | zero => rfl
  | succ j ih =>
    cases j with
    | zero => rfl
    | succ k =>
      simp only [altWordList, isReduced, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hab, ih hab.symm⟩

/-- Alternating two-color word as an element of `FreeFourInv`. -/
@[expose] def altWord {a b : Fin 4} (hab : a ≠ b) (j : ℕ) : FreeFourInv :=
  ⟨altWordList a b j, isReduced_altWordList hab j⟩

lemma altWordList_succ_right (a b : Fin 4) (j : ℕ) :
    altWordList a b (j + 1) =
      altWordList a b j ++ [if j % 2 = 0 then a else b] := by
  induction j generalizing a b with
  | zero => rfl
  | succ j ih =>
    have h1 : altWordList a b (j + 1 + 1) = a :: altWordList b a (j + 1) := rfl
    have h2 : altWordList a b (j + 1) = a :: altWordList b a j := rfl
    rw [h1, h2, List.cons_append, ih b a]
    have hmod : (j + 1) % 2 = 0 ↔ ¬ j % 2 = 0 := by omega
    by_cases hj : j % 2 = 0 <;> simp [hj, hmod]

/-- Apply a list of right-regular generators (left-to-right) to a reduced word `w`. -/
@[expose] def rightMulList (w : FreeFourInv) : List (Fin 4) → FreeFourInv
  | [] => w
  | c :: cs => rightMulList (rightMul w c) cs

lemma rightMulList_nil (w : FreeFourInv) : rightMulList w [] = w := rfl

lemma rightMulList_cons (w : FreeFourInv) (c : Fin 4) (cs : List (Fin 4)) :
    rightMulList w (c :: cs) = rightMulList (rightMul w c) cs := rfl

lemma rightMulList_append (w : FreeFourInv) (xs ys : List (Fin 4)) :
    rightMulList w (xs ++ ys) = rightMulList (rightMulList w xs) ys := by
  induction xs generalizing w with
  | nil => rfl
  | cons c cs ih => simp [rightMulList, ih]

lemma rightMulList_root_eq {w : List (Fin 4)} (hw : isReduced w = true) :
    rightMulList rootWord w = ⟨w, hw⟩ := by
  have hgen : ∀ (u v : List (Fin 4)) (huv : isReduced (u ++ v) = true)
      (hu : isReduced u = true),
      rightMulList ⟨u, hu⟩ v = ⟨u ++ v, huv⟩ := by
    intro u v
    induction v generalizing u with
    | nil =>
      intro huv hu; apply Subtype.ext; simp [rightMulList]
    | cons c cs ih =>
      intro huv hu
      have hne : u.getLast? ≠ some c := by
        intro hlast
        have hu' := dropLast_append_of_getLast?_eq hlast
        rw [← hu', List.append_assoc, List.singleton_append] at huv
        have hdrop : ∀ (p q : List (Fin 4)), isReduced (p ++ c :: c :: q) = true → False := by
          intro p q hpq
          induction p with
          | nil => simp [isReduced] at hpq
          | cons x xs ihp =>
            exact ihp (isReduced_tail hpq)
        exact hdrop u.dropLast cs huv
      have hstep : rightMul (⟨u, hu⟩ : FreeFourInv) c =
          (⟨u ++ [c], isReduced_append_singleton hu hne⟩ : FreeFourInv) := by
        apply Subtype.ext; simp [rightMul, hne]
      change rightMulList (rightMul (⟨u, hu⟩ : FreeFourInv) c) cs = _
      rw [hstep]
      have huv' : isReduced ((u ++ [c]) ++ cs) = true := by simpa [List.append_assoc] using huv
      have hres := ih (u ++ [c]) huv' (isReduced_append_singleton hu hne)
      refine hres.trans ?_
      apply Subtype.ext; simp [List.append_assoc]
  simpa [rootWord] using hgen [] w hw rfl

lemma rightMulList_alt_cancel (w : FreeFourInv) {a b : Fin 4} (j : ℕ) :
    rightMulList (rightMul w a) (altWordList a b (j + 1)) =
      rightMulList w (altWordList b a j) := by
  simp only [altWordList, rightMulList_cons, rightMul_invol]

lemma rightMulList_alt_extend (w : FreeFourInv) {a b : Fin 4} (j : ℕ) :
    rightMulList (rightMul w a) (altWordList b a (j + 1)) =
      rightMulList w (altWordList a b (j + 2)) := rfl

end ReducedWords

section TreeOperators

/-- Right-regular involution operator `u_c` on `FreeFourInv → ℝ`. -/
@[expose] def genOp (c : Fin 4) (v : FreeFourInv → ℝ) : FreeFourInv → ℝ :=
  fun w => v (rightMul w c)

lemma genOp_invol (c : Fin 4) (v : FreeFourInv → ℝ) : genOp c (genOp c v) = v := by
  funext w; simp [genOp, rightMul_invol]

/-- Alternating two-color word operator `W_{a, b, j}` acting on `FreeFourInv → ℝ`. -/
@[expose] def altOp (a b : Fin 4) (j : ℕ) (v : FreeFourInv → ℝ) : FreeFourInv → ℝ :=
  fun w => v (rightMulList w (altWordList a b j))

lemma altOp_zero (a b : Fin 4) (v : FreeFourInv → ℝ) : altOp a b 0 v = v := rfl

lemma altOp_one (a b : Fin 4) (v : FreeFourInv → ℝ) : altOp a b 1 v = genOp a v := rfl

/-- Two-color average operator `S_{a, b} = (u_a + u_b) / 2`. -/
@[expose] noncomputable def pairAvgOp (a b : Fin 4) (v : FreeFourInv → ℝ) : FreeFourInv → ℝ :=
  fun w => (genOp a v w + genOp b v w) / 2

/-- Chebyshev polynomial `T_j(S_{a, b})` defined recursively on `FreeFourInv → ℝ`. -/
@[expose] noncomputable def chebPairOp (a b : Fin 4) :
    ℕ → (FreeFourInv → ℝ) → (FreeFourInv → ℝ)
  | 0, v => v
  | 1, v => pairAvgOp a b v
  | j + 2, v => fun w => 2 * pairAvgOp a b (chebPairOp a b (j + 1) v) w - chebPairOp a b j v w

/-- Exact Chebyshev two-involution identity:
for `j ≥ 1`, `T_j((u_a + u_b)/2) = (1/2) (W_{a, b, j} + W_{b, a, j})`. -/
theorem chebPairOp_eq_half_alt (a b : Fin 4) :
    ∀ j : ℕ, 1 ≤ j → ∀ (v : FreeFourInv → ℝ) (w : FreeFourInv),
      chebPairOp a b j v w = (altOp a b j v w + altOp b a j v w) / 2 := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj v w
    match j with
    | 0 => omega
    | 1 =>
      simp only [chebPairOp, pairAvgOp, altOp_one]
    | 2 =>
      simp only [chebPairOp, pairAvgOp, genOp, altOp, altWordList, rightMulList, rightMul_invol]
      ring
    | k + 3 =>
      have h1 := ih (k + 2) (by omega) (by omega) v
      have h0 := ih (k + 1) (by omega) (by omega) v
      change 2 * pairAvgOp a b (chebPairOp a b (k + 2) v) w - chebPairOp a b (k + 1) v w = _
      simp only [pairAvgOp, genOp]
      rw [h1 (rightMul w a), h1 (rightMul w b), h0 w]
      simp only [altOp, rightMulList_alt_cancel, rightMulList_alt_extend]
      ring

/-- The 6 unordered pairs `{(a, b) ∈ Fin 4 × Fin 4 | a < b}`. -/
@[expose] def unorderedPairs : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter fun p => p.1 < p.2

lemma card_unorderedPairs : unorderedPairs.card = 6 := by decide

/-- Tree Chebyshev average `L_{T_j} = (1/6) ∑_{a < b} T_j((u_a + u_b)/2)`. -/
@[expose] noncomputable def treeChebAvg (j : ℕ) (v : FreeFourInv → ℝ) (w : FreeFourInv) : ℝ :=
  (1 / 6 : ℝ) * ∑ p ∈ unorderedPairs, chebPairOp p.1 p.2 j v w

lemma treeChebAvg_zero (v : FreeFourInv → ℝ) (w : FreeFourInv) :
    treeChebAvg 0 v w = v w := by
  simp only [treeChebAvg, chebPairOp, Finset.sum_const, card_unorderedPairs, nsmul_eq_mul]
  ring

/-- `L_{T_1} = (1/4) ∑_{c : Fin 4} u_c` (normalized adjacency of the 4-regular tree). -/
theorem treeChebAvg_one (v : FreeFourInv → ℝ) (w : FreeFourInv) :
    treeChebAvg 1 v w = (1 / 4 : ℝ) * ∑ c : Fin 4, genOp c v w := by
  unfold treeChebAvg unorderedPairs
  simp only [chebPairOp, pairAvgOp, Fin.sum_univ_four]
  have hdec : (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 < p.2) =
      {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
  rw [hdec]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    Fin.reduceEq, and_self, or_self, not_false_eq_true, Finset.sum_singleton, and_false,
    false_and]
  ring

/-- For `j ≥ 2`, `L_{T_j} = (1/12) ∑_{a ≠ b} W_{a, b, j}` sums over all 12 alternating two-color
paths of length `j`. -/
theorem treeChebAvg_ge_two {j : ℕ} (hj : 2 ≤ j) (v : FreeFourInv → ℝ) (w : FreeFourInv) :
    treeChebAvg j v w =
      (1 / 12 : ℝ) * ∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 ≠ p.2),
        altOp p.1 p.2 j v w := by
  unfold treeChebAvg unorderedPairs
  have hsub : ∀ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 < p.2),
      chebPairOp p.1 p.2 j v w = (altOp p.1 p.2 j v w + altOp p.2 p.1 j v w) / 2 :=
    fun p _ => chebPairOp_eq_half_alt p.1 p.2 j (by omega) v w
  rw [Finset.sum_congr rfl hsub]
  have hdec1 : (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 < p.2) =
      {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
  have hdec2 : (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 ≠ p.2) =
      {(0, 1), (1, 0), (0, 2), (2, 0), (0, 3), (3, 0),
       (1, 2), (2, 1), (1, 3), (3, 1), (2, 3), (3, 2)} := by decide
  rw [hdec1, hdec2]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    Fin.reduceEq, and_self, or_self, not_false_eq_true, Finset.sum_singleton, and_false,
    false_and]
  ring

/-- Distinct ordered color pairs `(a, b)` (`a ≠ b`) produce distinct alternating words of length
`j ≥ 2`. -/
lemma altWord_injective_of_ge_two {j : ℕ} (hj : 2 ≤ j) {a₁ b₁ a₂ b₂ : Fin 4}
    (h1 : a₁ ≠ b₁) (h2 : a₂ ≠ b₂) (heq : altWord h1 j = altWord h2 j) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  cases j with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ m =>
      have hlist := congrArg Subtype.val heq
      simp only [altWord, altWordList, List.cons.injEq] at hlist
      exact ⟨hlist.1, hlist.2.1⟩

end TreeOperators

section QuadraticAndLowerEdge

/-- Exact branch-elimination fixed-point equation for Lemma 9.2 (`lem:quadratic`):
for `r > √3 / 2`, `t = (8 r - 4 √(4 r² - 3)) / 3` satisfies `t * (r - 3 t / 16) = 1` and
`r - t / 8 = y / 2` where `y = (4 r + √(4 r² - 3)) / 3`. -/
theorem quadraticMajorant_branch_eq {r : ℝ} (hr : Real.sqrt 3 / 2 < r) :
    let s := Real.sqrt (4 * r ^ 2 - 3)
    let t := (8 * r - 4 * s) / 3
    let y := (4 * r + s) / 3
    0 < 4 * r ^ 2 - 3 ∧ t * (r - 3 * t / 16) = 1 ∧ r - t / 8 = y / 2 := by
  intro s t y
  have hsqrt_nn : 0 ≤ Real.sqrt 3 / 2 := by positivity
  have hr_pos : 0 < r := lt_of_le_of_lt hsqrt_nn hr
  have h4r2 : 0 < 4 * r ^ 2 - 3 := by
    have hsq : (Real.sqrt 3 / 2) ^ 2 < r ^ 2 := by nlinarith
    rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq
    linarith
  have hs2 : s ^ 2 = 4 * r ^ 2 - 3 := Real.sq_sqrt h4r2.le
  refine ⟨h4r2, ?_, ?_⟩
  · dsimp only [t]
    linear_combination -(1 / 3 : ℝ) * hs2
  · dsimp only [t, y]; ring

/-- Partial-fraction identity for Lemma 9.2 (`lem:quadratic`):
`(1 / (2 a r)) * (1 / (3 (y - s)) + 1 / (3 (y + s))) = y / (3 a r (y² - s²))`. -/
theorem quadraticMajorant_partial_frac {a r y s : ℝ} (ha : a ≠ 0) (hr : r ≠ 0)
    (hym : y - s ≠ 0) (hyp : y + s ≠ 0) :
    (1 / (2 * a * r)) * (1 / (3 * (y - s)) + 1 / (3 * (y + s))) =
      y / (3 * a * r * (y ^ 2 - s ^ 2)) := by
  have hy2 : y ^ 2 - s ^ 2 ≠ 0 := by
    rw [show y ^ 2 - s ^ 2 = (y - s) * (y + s) by ring]
    exact mul_ne_zero hym hyp
  field_simp [ha, hr, hym, hyp, hy2]; ring

/-- Exact branch-elimination identity for `A_- = I + X²` in Lemma 14.1 (`lem:copies`): with `r = (1 + √7) / 3` and `u = 4 (r - 1)`,
`u * (1 + 3 u / 16) = 1`, `1 + u / 4 = r`, and `1 / (1 - 1 / r) = 3 + √7`. -/
theorem lowerEdge_branch_eq :
    let r : ℝ := (1 + Real.sqrt 7) / 3
    let u : ℝ := 4 * (r - 1)
    u * (1 + 3 * u / 16) = 1 ∧ 1 + u / 4 = r ∧ 1 / (1 - 1 / r) = 3 + Real.sqrt 7 := by
  intro r u
  have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hr_gt1 : 1 < r := by
    dsimp only [r]
    have : (2 : ℝ) < Real.sqrt 7 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [u, r]
    linear_combination (1 / 3 : ℝ) * h7
  · dsimp only [u]; ring
  · have hden : 1 - 1 / r ≠ 0 := by
      have : 1 / r < 1 := (div_lt_one hr_pos).mpr hr_gt1
      linarith
    have hmul : (1 - 1 / r) * (3 + Real.sqrt 7) = 1 := by
      have hr_ne : r ≠ 0 := hr_pos.ne'
      field_simp [hr_ne]
      dsimp only [r]
      linear_combination (1 / 3 : ℝ) * h7
    rw [div_eq_iff hden]
    linarith

/-- Exact rational verification of `R_- = diag(1.21525, 5.6457)` in Lemma 14.1 (`lem:copies`):
`1.21525 < (1 + √7) / 3` and `5.6457 < 3 + √7`. -/
theorem lowerEdge_Rminus_bounds :
    (121525 / 100000 : ℝ) < (1 + Real.sqrt 7) / 3 ∧
      (56457 / 10000 : ℝ) < 3 + Real.sqrt 7 := by
  have hsqrt : (264575 / 100000 : ℝ) < Real.sqrt 7 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  constructor <;> linarith

end QuadraticAndLowerEdge

end Paley.Tree

end
