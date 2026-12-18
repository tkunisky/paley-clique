/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finsupp.Basic
public import Paley.Tree.FourInvolutions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite Branch Test (`lem:branch`) on the Four-Involutions Tree

Implements the tree-branch cut, retained separator `C_i` (`1 + 3(m - 1)` coordinates), exact
separator property for alternating two-color paths of length `≤ m`, and the finite-support
depth-induction branch lower bound of Lemma 10.2 (`lem:branch`,
the manuscript ):
- `inBranch`: predicate `w.val.head? ≠ some i` defining the branch cut at incoming color `i`.
- `isRetained`: predicate defining the finite separator `C_i` (root `[]` plus alternating two-color
 paths `altWordList j i k` for `j ≠ i`, `1 ≤ k ≤ m - 1`).
- `reduced_cross_prefix`: if a reduced word `p` carries `w ∈ inBranch i` to a vertex starting with
 `i`, then `p = w.val.reverse ++ i :: r` for some suffix `r`.
- `altWord_cross_in_retained`: any alternating two-color path of length `k ≤ m` starting inside
 `inBranch i` and exiting `inBranch i` must start inside `C_i`.
- `branch_depth_induction`: abstract finite-support depth induction on the 4-regular tree proving
 `Q_branch i v ≥ δ ‖v‖² + K i v` from Test 1 of Lemma 10.2.
-/

open scoped BigOperators

public section

namespace Paley.Tree

section BranchGeometry

/-- Predicate for vertices in the infinite branch cut at incoming edge color `i`:
words that do not start with `i`. -/
@[expose] def inBranch (i : Fin 4) (w : FreeFourInv) : Prop :=
  w.val.head? ≠ some i

instance (i : Fin 4) (w : FreeFourInv) : Decidable (inBranch i w) :=
  inferInstanceAs (Decidable (w.val.head? ≠ some i))

lemma rootWord_inBranch (i : Fin 4) : inBranch i rootWord := by
  simp [inBranch, rootWord]

lemma leftMul_inBranch_head {j : Fin 4} {w : FreeFourInv} (hw : inBranch j w) :
    (leftMul j w).val = j :: w.val := by
  rcases w with ⟨l, hl⟩
  cases l with
  | nil => simp [leftMul]
  | cons a t =>
    have hne : a ≠ j := by
      intro h; apply hw; simp [h]
    simp [leftMul, hne]

lemma leftMul_mem_inBranch_of_ne {i j : Fin 4} (hij : j ≠ i) {w : FreeFourInv}
    (hw : inBranch j w) : inBranch i (leftMul j w) := by
  simp [inBranch, leftMul_inBranch_head hw, hij]

lemma leftMul_length_of_inBranch {j : Fin 4} {w : FreeFourInv} (hw : inBranch j w) :
    (leftMul j w).val.length = w.val.length + 1 := by
  rw [leftMul_inBranch_head hw]; simp

/-- Retained separator `C_i` of Lemma 10.2 (`lem:branch`): the root `[]` together with the
alternating two-color words `altWordList j i k` for `j ≠ i` and `1 ≤ k ≤ m - 1`. -/
@[expose] def isRetained (i : Fin 4) (m : ℕ) (w : FreeFourInv) : Prop :=
  w = rootWord ∨ ∃ (j : Fin 4) (k : ℕ), j ≠ i ∧ 1 ≤ k ∧ k < m ∧ w.val = altWordList j i k

/-- Concatenation of two reduced words is reduced whenever the boundary letters differ. -/
private lemma isReduced_append_of_getLast?_ne_head? :
    ∀ {u v : List (Fin 4)}, isReduced u = true → isReduced v = true →
      (∀ c, u.getLast? = some c → v.head? ≠ some c) → isReduced (u ++ v) = true := by
  intro u
  induction u with
  | nil => intro v _ hv _; simpa using hv
  | cons a t ih =>
    intro v hu hv hbd
    cases t with
    | nil =>
      cases v with
      | nil => exact hu
      | cons b s =>
        have hab : a ≠ b := by
          intro h; subst h; exact hbd a rfl rfl
        simp only [List.singleton_append, isReduced, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hab, hv⟩
    | cons b s =>
      simp only [isReduced, Bool.and_eq_true, decide_eq_true_eq] at hu
      simp only [List.cons_append, isReduced, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hu.1, ih hu.2 hv fun c hc => hbd c ?_⟩
      simpa using hc

/-- If `u ++ v` is reduced, then `rightMulList ⟨u, hu⟩ v = ⟨u ++ v, huv⟩`. -/
private lemma rightMulList_eq_append :
    ∀ (v : List (Fin 4)) (u : List (Fin 4)) (hu : isReduced u = true)
      (huv : isReduced (u ++ v) = true),
      rightMulList ⟨u, hu⟩ v = ⟨u ++ v, huv⟩ := by
  intro v
  induction v with
  | nil =>
    intro u hu huv; apply Subtype.ext; simp [rightMulList]
  | cons c cs ih =>
    intro u hu huv
    have hne : u.getLast? ≠ some c := by
      intro hlast
      have hu_eq : u.dropLast ++ [c] = u := by
        clear ih huv
        induction u with
        | nil => simp at hlast
        | cons a t iht =>
          cases t with
          | nil =>
            simp only [List.getLast?_singleton, Option.some.injEq] at hlast
            subst hlast; rfl
          | cons b s =>
            simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.cons_append]
            congr 1; exact iht (isReduced_tail hu) (by simpa using hlast)
      rw [← hu_eq, List.append_assoc, List.singleton_append] at huv
      have hbad : ∀ p q : List (Fin 4), isReduced (p ++ c :: c :: q) = true → False := by
        intro p q hpq
        induction p with
        | nil => simp [isReduced] at hpq
        | cons _ _ ihp => exact ihp (isReduced_tail hpq)
      exact hbad u.dropLast cs huv
    have hstep : rightMul (⟨u, hu⟩ : FreeFourInv) c =
        (⟨u ++ [c], isReduced_append_singleton hu hne⟩ : FreeFourInv) := by
      apply Subtype.ext; simp [rightMul, hne]
    change rightMulList (rightMul (⟨u, hu⟩ : FreeFourInv) c) cs = _
    rw [hstep]
    have huv' : isReduced ((u ++ [c]) ++ cs) = true := by simpa [List.append_assoc] using huv
    refine (ih (u ++ [c]) (isReduced_append_singleton hu hne) huv').trans ?_
    apply Subtype.ext; simp [List.append_assoc]

/-- Key crossing-cut lemma: if a reduced word `p` takes `w ∈ inBranch i` to a vertex starting
with `i`, then `p = w.val.reverse ++ i :: r` for some suffix `r`. -/
theorem reduced_cross_prefix {i : Fin 4} :
    ∀ (p : List (Fin 4)), isReduced p = true →
      ∀ (w : FreeFourInv), inBranch i w → (rightMulList w p).val.head? = some i →
        ∃ r : List (Fin 4), p = w.val.reverse ++ i :: r := by
  intro p
  induction p with
  | nil =>
    intro _ w hw hhead
    exact absurd hhead hw
  | cons c cs ih =>
    intro hp w hw hhead
    rcases w with ⟨l, hl⟩
    cases l with
    | nil =>
      have heq : rightMulList ⟨[], hl⟩ (c :: cs) = ⟨c :: cs, hp⟩ :=
        rightMulList_eq_append (c :: cs) [] hl hp
      rw [heq] at hhead
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      exact ⟨cs, rfl⟩
    | cons a t =>
      by_cases hlast : (a :: t).getLast? = some c
      · have hdrop : (a :: t).dropLast ++ [c] = a :: t := by
          clear ih hp hw hhead hl
          induction t generalizing a with
          | nil =>
            simp only [List.getLast?_singleton, Option.some.injEq] at hlast
            subst hlast; rfl
          | cons b s iht =>
            simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.cons_append]
            congr 1; exact iht b (by simpa using hlast)
        let w' : FreeFourInv := ⟨(a :: t).dropLast, isReduced_dropLast hl⟩
        have hstep : rightMul (⟨a :: t, hl⟩ : FreeFourInv) c = w' := by
          apply Subtype.ext; simp [rightMul, hlast, w']
        have hw' : inBranch i w' := by
          cases t with
          | nil => simp [inBranch, w']
          | cons b s =>
            simp only [inBranch, w', List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
            exact hw
        have hhead' : (rightMulList w' cs).val.head? = some i := by
          change (rightMulList (rightMul (⟨a :: t, hl⟩ : FreeFourInv) c) cs).val.head? = some i
            at hhead
          rwa [hstep] at hhead
        obtain ⟨r, hr⟩ := ih (isReduced_tail hp) w' hw' hhead'
        refine ⟨r, ?_⟩
        rw [hr]
        change c :: ((a :: t).dropLast.reverse ++ i :: r) = (a :: t).reverse ++ i :: r
        rw [← hdrop, List.reverse_append]
        simp
      · have hred : isReduced ((a :: t) ++ (c :: cs)) = true :=
          isReduced_append_of_getLast?_ne_head? hl hp fun d hd hhd => by
            simp only [List.head?_cons, Option.some.injEq] at hhd
            subst hhd; exact hlast hd
        have heq := rightMulList_eq_append (c :: cs) (a :: t) hl hred
        rw [heq] at hhead
        exact absurd (by simpa using hhead) hw

/-- A contiguous two-color alternating suffix characterization: if `w.reverse ++ i :: r` equals
`altWordList a b k` (`a ≠ b`), and `w ≠ []` does not start with `i`, then `w = altWordList j i L`
for `j = w.head` (`j ≠ i`) and `L = w.length`. -/
private lemma altWord_of_reverse_append {a b i : Fin 4} (hab : a ≠ b) :
    ∀ (k : ℕ) (u r : List (Fin 4)),
      altWordList a b k = u ++ i :: r →
      u = [] ∨ ∃ j : Fin 4, j ≠ i ∧ u.reverse = altWordList j i u.length := by
  intro k u r heq
  induction u using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton p j _ =>
    right
    have hred : isReduced (p ++ j :: i :: r) = true := by
      rw [show p ++ j :: i :: r = p ++ [j] ++ i :: r by simp [List.append_assoc], ← heq]
      exact isReduced_altWordList hab k
    have hji : j ≠ i := by
      have hsub : ∀ q : List (Fin 4), isReduced (q ++ j :: i :: r) = true → j ≠ i := fun q => by
        induction q with
        | nil =>
          intro h
          simp only [List.nil_append, isReduced, Bool.and_eq_true, decide_eq_true_eq] at h
          exact h.1
        | cons _ _ ihq => intro h; exact ihq (isReduced_tail h)
      exact hsub p hred
    refine ⟨j, hji, ?_⟩
    have halt_unique : ∀ (q : List (Fin 4)) (x y : Fin 4) (m : ℕ) (s : List (Fin 4)),
        ∀ (a' b' : Fin 4), a' ≠ b' →
          altWordList a' b' m = q ++ x :: y :: s →
          (q ++ [x]).reverse = altWordList x y (q.length + 1) := by
      intro q
      induction q using List.reverseRecOn with
      | nil =>
        intro x y _ _ _ _ _ _; simp [altWordList]
      | append_singleton q' z ihq =>
        intro x y m s a' b' hab' hqeq
        have hzy : z = y := by
          have hstep2 : ∀ (n : ℕ) (u₀ v₀ : Fin 4) (t : List (Fin 4)) (c₀ c₁ c₂ : Fin 4)
              (tail : List (Fin 4)),
              altWordList u₀ v₀ n = t ++ c₀ :: c₁ :: c₂ :: tail → c₀ = c₂ := by
            intro n
            induction n with
            | zero =>
              intro u₀ v₀ t c₀ c₁ c₂ tail h
              have := congrArg List.length h; simp [altWordList] at this
            | succ n ihn =>
              intro u₀ v₀ t c₀ c₁ c₂ tail h
              cases t with
              | nil =>
                cases n with
                | zero =>
                  have := congrArg List.length h; simp [altWordList] at this
                | succ n' =>
                  cases n' with
                  | zero =>
                    have := congrArg List.length h; simp [altWordList] at this
                  | succ n'' =>
                    simp only [altWordList, List.nil_append, List.cons.injEq] at h
                    exact h.1.symm.trans h.2.2.1
              | cons d t' =>
                simp only [altWordList, List.cons_append, List.cons.injEq] at h
                exact ihn v₀ u₀ t' c₀ c₁ c₂ tail h.2
          exact hstep2 m a' b' q' z x y s (by simpa [List.append_assoc] using hqeq)
        subst hzy
        have hrec := ihq z x m (z :: s) a' b' hab' (by simpa [List.append_assoc] using hqeq)
        simp only [List.append_assoc, List.singleton_append, List.reverse_append,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.length_append,
          List.length_singleton] at hrec ⊢
        change x :: z :: q'.reverse = x :: altWordList z x (q'.length + 1)
        congr 1
    simpa using halt_unique p j i k r a b hab (by simpa [List.append_assoc] using heq)

/-- Separator Theorem (`lem:branch`):
if `w ∈ inBranch i` and an alternating two-color path `altWordList a b k` (`a ≠ b`, `k ≤ m`)
carries `w` out of `inBranch i`, then `w` lies in the retained separator `C_i`. -/
theorem altWord_cross_in_retained {i a b : Fin 4} (hab : a ≠ b) {k m : ℕ} (hkm : k ≤ m)
    {w : FreeFourInv} (hw : inBranch i w)
    (hcross : ¬ inBranch i (rightMulList w (altWordList a b k))) :
    isRetained i m w := by
  have hhead : (rightMulList w (altWordList a b k)).val.head? = some i := by
    unfold inBranch at hcross; push Not at hcross; exact hcross
  obtain ⟨r, hr⟩ := reduced_cross_prefix (altWordList a b k)
    (isReduced_altWordList hab k) w hw hhead
  have hlen : w.val.length < m := by
    have hl := congrArg List.length hr
    rw [altWordList_length, List.length_append, List.length_reverse, List.length_cons] at hl
    omega
  by_cases hnil : w.val = []
  · left; exact Subtype.ext hnil
  · rcases altWord_of_reverse_append hab k w.val.reverse r hr with hrev_nil | ⟨j, hji, hrev⟩
    · exact absurd (List.reverse_eq_nil_iff.mp hrev_nil) hnil
    · right
      have hw_pos : 1 ≤ w.val.length := List.length_pos_iff.mpr hnil
      refine ⟨j, w.val.length, hji, hw_pos, hlen, ?_⟩
      simpa [List.reverse_reverse, List.length_reverse] using hrev

end BranchGeometry

section BranchDepthInduction

/-- Abstract depth-induction engine for Lemma 10.2 (`lem:branch`):
for any family of branch functionals `Q_branch : Fin 4 → (FreeFourInv →₀ ℝ) → ℝ` and retained-set
forms `K_ret : Fin 4 → (FreeFourInv →₀ ℝ) → ℝ` satisfying:
1. `Q_branch i 0 = 0` and `K_ret i 0 = 0`;
2. Test 1 step inequality: for every finitely supported `v` supported in `inBranch i`,
 splitting `v` at the root `[]` and its 3 children `v_j` (`j ≠ i`) satisfies
 `Q_branch i v ≥ δ * v([])² + ∑_{j ≠ i} (Q_branch j v_j - K_ret j v_j) + K_ret i v`;
then `Q_branch i v ≥ δ * ∑_{w} (v w)² + K_ret i v` for EVERY finitely supported `v` supported in
`inBranch i`! -/
theorem branch_depth_induction
    (Q_branch K_ret : Fin 4 → (FreeFourInv →₀ ℝ) → ℝ) (δ : ℝ)
    (hQ0 : ∀ i, Q_branch i 0 = 0) (hK0 : ∀ i, K_ret i 0 = 0)
    (hstep : ∀ (i : Fin 4) (v : FreeFourInv →₀ ℝ),
      (∀ w ∈ v.support, inBranch i w) →
      ∃ (child : Fin 4 → (FreeFourInv →₀ ℝ)),
        (∀ j, j ≠ i → ∀ w ∈ (child j).support, inBranch j w) ∧
        (∀ j, j ≠ i → ∀ w ∈ (child j).support, w.val.length + 1 ≤
          (v.support.sup fun u => u.val.length)) ∧
        (∑ w ∈ v.support, (v w) ^ 2 =
          (v rootWord) ^ 2 +
            ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => j ≠ i),
              ∑ w ∈ (child j).support, (child j w) ^ 2) ∧
        (δ * (v rootWord) ^ 2 +
            ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => j ≠ i),
              (Q_branch j (child j) - K_ret j (child j)) + K_ret i v ≤ Q_branch i v)) :
    ∀ (i : Fin 4) (v : FreeFourInv →₀ ℝ),
      (∀ w ∈ v.support, inBranch i w) →
      δ * (∑ w ∈ v.support, (v w) ^ 2) + K_ret i v ≤ Q_branch i v := by
  have hind : ∀ (D : ℕ) (i : Fin 4) (v : FreeFourInv →₀ ℝ),
      (∀ w ∈ v.support, inBranch i w) →
      (∀ w ∈ v.support, w.val.length ≤ D) →
      δ * (∑ w ∈ v.support, (v w) ^ 2) + K_ret i v ≤ Q_branch i v := by
    intro D
    induction D with
    | zero =>
      intro i v hv hlen0
      by_cases hv0 : v = 0
      · subst hv0; simp [hQ0, hK0]
      · obtain ⟨child, hcb, hclen, hnorm, hdom⟩ := hstep i v hv
        have hsup0 : (v.support.sup fun u => u.val.length) = 0 :=
          Nat.eq_zero_of_le_zero (Finset.sup_le fun w hw => hlen0 w hw)
        have hchild0 : ∀ j, j ≠ i → child j = 0 := fun j hj => by
          ext w
          by_contra hne
          have hmem : w ∈ (child j).support := Finsupp.mem_support_iff.mpr hne
          have hlt := hclen j hj w hmem
          omega
        have hsum_zero : ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => j ≠ i),
            (Q_branch j (child j) - K_ret j (child j)) = 0 :=
          Finset.sum_eq_zero fun j hj => by
            rw [hchild0 j (Finset.mem_filter.mp hj).2, hQ0, hK0, sub_self]
        have hnorm0 : ∑ w ∈ v.support, (v w) ^ 2 = (v rootWord) ^ 2 := by
          rw [hnorm]
          have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => j ≠ i),
              ∑ w ∈ (child j).support, (child j w) ^ 2 = 0 :=
            Finset.sum_eq_zero fun j hj => by
              rw [hchild0 j (Finset.mem_filter.mp hj).2]; simp
          linarith
        rw [hnorm0]; linarith
    | succ D ih =>
      intro i v hv hlen
      obtain ⟨child, hcb, hclen, hnorm, hdom⟩ := hstep i v hv
      have hsup_le : (v.support.sup fun u => u.val.length) ≤ D + 1 :=
        Finset.sup_le fun w hw => hlen w hw
      have hchild_ih : ∀ j ∈ Finset.univ.filter (fun j : Fin 4 => j ≠ i),
          δ * (∑ w ∈ (child j).support, (child j w) ^ 2) ≤
            Q_branch j (child j) - K_ret j (child j) := fun j hj => by
        have hji := (Finset.mem_filter.mp hj).2
        have h1 := ih j (child j) (hcb j hji) fun w hw => by
          have := hclen j hji w hw
          omega
        linarith
      have hsum_ih : δ * ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => j ≠ i),
            ∑ w ∈ (child j).support, (child j w) ^ 2 ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => j ≠ i),
            (Q_branch j (child j) - K_ret j (child j)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hchild_ih
      rw [hnorm, mul_add]
      linarith
  intro i v hv
  exact hind (v.support.sup fun u => u.val.length) i v hv fun w hw =>
    Finset.le_sup (f := fun u : FreeFourInv => u.val.length) hw

end BranchDepthInduction

end Paley.Tree

end
