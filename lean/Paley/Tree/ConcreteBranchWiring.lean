/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Tree.InnerBranchCert
public import Paley.Tree.RootFiberTest

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The degree-eight branch inequality on the four-involutions tree

The first letter separates the three children. Only alternating paths between different
pieces contribute after subtracting their diagonal blocks. We index these entries in the
color order of the parent, then transport each child's stiffness to its own color order.

The identity feeds the finite-support depth induction in both normalizations. We give
both the fiber assembly and a direct proof of the global bound by left translation.
-/

public section

noncomputable section

namespace Paley.Tree

open Matrix Real
open Degree8

section Paths

/-- Cancel the source word on the left to put the path in coordinates at the root. -/
@[expose] def treeStrip : List (Fin 4) → FreeFourInv → FreeFourInv
  | [], y => y
  | a :: l, y => treeStrip l (leftMul a y)

private lemma strip_inj (l : List (Fin 4)) : Function.Injective (treeStrip l) := by
  induction l with
  | nil => exact fun _ _ h => h
  | cons a l ih =>
    exact fun _ _ h => (Function.LeftInverse.injective (leftMul_invol a)) (ih h)

private lemma strip_self (x : FreeFourInv) : treeStrip x.val x = rootWord := by
  obtain ⟨l, hl⟩ := x
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [treeStrip, leftMul, ↓reduceDIte]
    exact ih _

private lemma strip_path (x : FreeFourInv) {l : List (Fin 4)} (hl : isReduced l = true) :
    treeStrip x.val (rightMulList x l) = ⟨l, hl⟩ := by
  have comm (a : Fin 4) (y : FreeFourInv) (p : List (Fin 4)) :
      leftMul a (rightMulList y p) = rightMulList (leftMul a y) p := by
    induction p generalizing y with
    | nil => rfl
    | cons b p ih => rw [rightMulList_cons, rightMulList_cons, ih, leftMul_rightMul_comm]
  have aux (p : List (Fin 4)) (y : FreeFourInv) :
      treeStrip p (rightMulList y l) = rightMulList (treeStrip p y) l := by
    induction p generalizing y with
    | nil => rfl
    | cons a p ih => rw [treeStrip, treeStrip, comm, ih]
  rw [aux, strip_self, rightMulList_root_eq hl]

private lemma strip_disjoint (x y : FreeFourInv)
    (h : ∀ a, x.val.head? = some a → inBranch a y) :
    (treeStrip x.val y).val = x.val.reverse ++ y.val := by
  obtain ⟨l, hl⟩ := x
  induction l generalizing y with
  | nil => rfl
  | cons a l ih =>
    have hy := h a rfl
    have ht : ∀ b, l.head? = some b → inBranch b (leftMul a y) := by
      intro b hb
      cases l with
      | nil => contradiction
      | cons c l =>
        simp only [List.head?_cons, Option.some.injEq] at hb
        subst c
        simp only [isReduced, Bool.and_eq_true, decide_eq_true_eq] at hl
        simp [inBranch, leftMul_inBranch_head hy, hl.1]
    change (treeStrip l (leftMul a y)).val = (a :: l).reverse ++ y.val
    rw [ih _ (isReduced_tail hl) ht, leftMul_inBranch_head hy]
    simp

/-- A word uses at most two of the four colors. -/
@[expose] def twoColors (l : List (Fin 4)) : Prop :=
  ∃ a b : Fin 4, a ≠ b ∧ ∀ c ∈ l, c = a ∨ c = b

instance (l : List (Fin 4)) : Decidable (twoColors l) :=
  inferInstanceAs (Decidable (∃ a b : Fin 4, a ≠ b ∧ ∀ c ∈ l, c = a ∨ c = b))

private lemma alt_colors (a b : Fin 4) (k : ℕ) :
    ∀ c ∈ altWordList a b k, c = a ∨ c = b := by
  induction k generalizing a b with
  | zero => simp [altWordList]
  | succ k ih =>
    intro c hc
    rcases List.mem_cons.mp hc with h | h
    · exact Or.inl h
    · exact (ih b a c h).symm

private lemma reduced_alt {l : List (Fin 4)} (hl : isReduced l = true) {a b : Fin 4}
    (h : l.head? ≠ some b) (hc : ∀ c ∈ l, c = a ∨ c = b) :
    l = altWordList a b l.length := by
  induction l generalizing a b with
  | nil => rfl
  | cons d t ih =>
    have hd : d = a := (hc d (by simp)).resolve_right fun he => h (by simp [he])
    subst d
    have ht : t.head? ≠ some a := by
      cases t with
      | nil => simp
      | cons c t =>
        simp only [isReduced, Bool.and_eq_true, decide_eq_true_eq] at hl
        simpa using hl.1.symm
    exact congrArg (List.cons a) (ih (isReduced_tail hl) ht
      fun c hm => (hc c (List.mem_cons_of_mem _ hm)).symm)

private lemma twoColors_alt (w : FreeFourInv) (h : twoColors w.val) :
    ∃ a b : Fin 4, a ≠ b ∧ w.val = altWordList a b w.val.length := by
  obtain ⟨a, b, hab, hc⟩ := h
  by_cases hb : w.val.head? = some b
  · exact ⟨b, a, hab.symm, reduced_alt w.property
      (by rw [hb]; simpa using hab.symm) fun c hm => (hc c hm).symm⟩
  exact ⟨a, b, hab, reduced_alt w.property hb hc⟩

/-- Entry of the alternating kernel, truncated at distance eight. -/
@[expose] def altKernelEntry (K : ℕ → ℝ) (x y : FreeFourInv) : ℝ :=
  let l := (treeStrip x.val y).val
  if twoColors l ∧ l.length ≤ 8 then K l.length else 0

/-- Quadratic form on finitely supported real functions, with one weight per endpoint. -/
@[expose] def altKernelQuad (K : ℕ → ℝ) (v : FreeFourInv →₀ ℝ) : ℝ :=
  ∑ x ∈ v.support, ∑ y ∈ v.support, v x * (altKernelEntry K x y * v y)

/-- The unscaled form in the branch test. -/
@[expose] def degree8TreeQuad (v : FreeFourInv →₀ ℝ) : ℝ :=
  altKernelQuad (fun k => (kernel k : ℝ)) v

theorem degree8_coeff_eq (k : ℕ) : (coeff k : ℝ) / den = (kernel k : ℝ) := by
  exact_mod_cast coeff_eq k

private lemma kernel_tail (k : ℕ) (h : 8 < k) : (kernel k : ℝ) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 9 := ⟨k - 9, by omega⟩
  simp [kernel, d]

private lemma entry_eq (x y : FreeFourInv) :
    altKernelEntry (fun k => (kernel k : ℝ)) x y =
      if twoColors (treeStrip x.val y).val then
        (kernel (treeStrip x.val y).val.length : ℝ) else 0 := by
  unfold altKernelEntry
  dsimp only
  by_cases h : (treeStrip x.val y).val.length ≤ 8
  · simp [h]
  · simp [h, kernel_tail _ (Nat.lt_of_not_ge h)]

private lemma strip_reverse (x y : FreeFourInv) :
    (treeStrip y.val x).val = (treeStrip x.val y).val.reverse := by
  have aux (u v : FreeFourInv) (hd : ∀ a, u.val.head? = some a → inBranch a v) :
      (treeStrip v.val u).val = (treeStrip u.val v).val.reverse := by
    have hd' : ∀ a, v.val.head? = some a → inBranch a u :=
      fun a ha he => hd a he ha
    rw [strip_disjoint u v hd, strip_disjoint v u hd']
    simp
  obtain ⟨l, hl⟩ := x
  induction l generalizing y with
  | nil => exact aux _ _ (by simp)
  | cons a t ih =>
    obtain ⟨u, hu⟩ := y
    cases u with
    | nil => exact aux _ _ (by simp [inBranch])
    | cons b u =>
      by_cases hab : a = b
      · subst b
        simp only [treeStrip, leftMul, ↓reduceDIte]
        exact ih ⟨u, isReduced_tail hu⟩ (isReduced_tail hl)
      · exact aux _ _ (by simp [inBranch, Ne.symm hab])

theorem altKernelEntry_symm (K : ℕ → ℝ) (x y : FreeFourInv) :
    altKernelEntry K x y = altKernelEntry K y x := by
  have hr (l) : twoColors l.reverse ↔ twoColors l := by simp [twoColors]
  simp only [altKernelEntry, strip_reverse x y, hr, List.length_reverse]

private def shell (x : FreeFourInv) (k : ℕ) (v : FreeFourInv →₀ ℝ) :=
  ∑ y ∈ v.support with twoColors (treeStrip x.val y).val ∧
    (treeStrip x.val y).val.length = k, v y

private lemma shell_sum {α : Type} (s : Finset α) (p : α → List (Fin 4)) (k : ℕ)
    (hp : ∀ a ∈ s, isReduced (p a) = true ∧ twoColors (p a) ∧ (p a).length = k)
    (hi : Set.InjOn p s)
    (hs : ∀ w : FreeFourInv, twoColors w.val → w.val.length = k → ∃ a ∈ s, p a = w.val)
    (x : FreeFourInv) (v : FreeFourInv →₀ ℝ) :
    shell x k v = ∑ a ∈ s, v (rightMulList x (p a)) := by
  symm
  have he (a) (ha : a ∈ s) :
      (treeStrip x.val (rightMulList x (p a))).val = p a :=
    congrArg Subtype.val (strip_path x (hp a ha).1)
  rw [← Finset.sum_filter_of_ne (p := fun a => rightMulList x (p a) ∈ v.support)
    (fun a _ h => Finsupp.mem_support_iff.mpr h)]
  apply Finset.sum_bij (fun a _ => rightMulList x (p a))
  · intro a ha
    obtain ⟨ha, hm⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨hm, by rw [he a ha]; exact (hp a ha).2⟩
  · intro a ha b hb eq
    have h1 := (Finset.mem_filter.mp ha).1
    have h2 := (Finset.mem_filter.mp hb).1
    apply hi h1 h2
    rw [← he a h1, ← he b h2, eq]
  · intro y hy
    obtain ⟨hy, hc, hk⟩ := Finset.mem_filter.mp hy
    obtain ⟨a, ha, heq⟩ := hs _ hc hk
    have ey : rightMulList x (p a) = y :=
      strip_inj x.val (Subtype.ext ((he a ha).trans heq))
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, ey.symm ▸ hy⟩, ey⟩
  · exact fun _ _ => rfl

private lemma shell_zero (x : FreeFourInv) (v : FreeFourInv →₀ ℝ) :
    shell x 0 v = v x := by
  have h := shell_sum {()} (fun _ => []) 0
    (fun _ _ => ⟨rfl, ⟨0, 1, by decide, by simp⟩, rfl⟩)
    (fun _ _ _ _ _ => Subsingleton.elim _ _)
    (fun w _ hw => ⟨(), by simp, (List.length_eq_zero_iff.mp hw).symm⟩) x v
  simpa [rightMulList] using h

private lemma shell_one (x : FreeFourInv) (v : FreeFourInv →₀ ℝ) :
    shell x 1 v = ∑ a : Fin 4, genOp a v x := by
  apply shell_sum Finset.univ (fun a => [a])
  · intro a _
    refine ⟨rfl, ?_, rfl⟩
    by_cases h : a = 0
    · exact ⟨a, 1, by rw [h]; decide, by simp⟩
    · exact ⟨a, 0, h, by simp⟩
  · exact fun _ _ _ _ e => (List.cons.inj e).1
  · intro w _ hw
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hw
    exact ⟨a, Finset.mem_univ _, ha.symm⟩

private lemma shell_two {k : ℕ} (hk : 2 ≤ k) (x : FreeFourInv) (v : FreeFourInv →₀ ℝ) :
    shell x k v = ∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 ≠ p.2),
      altOp p.1 p.2 k v x := by
  apply shell_sum _ (fun p : Fin 4 × Fin 4 => altWordList p.1 p.2 k)
  · intro p hp
    have hn := (Finset.mem_filter.mp hp).2
    exact ⟨isReduced_altWordList hn k, ⟨_, _, hn, alt_colors _ _ _⟩, altWordList_length ..⟩
  · intro p hp q hq he
    obtain ⟨h1, h2⟩ := altWord_injective_of_ge_two hk
      (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 (Subtype.ext he)
    exact Prod.ext h1 h2
  · intro w hc hw
    obtain ⟨a, b, hab, eq⟩ := twoColors_alt w hc
    exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, by rw [← hw]; exact eq.symm⟩

private lemma quad_shell (K : ℕ → ℝ) (v : FreeFourInv →₀ ℝ) :
    altKernelQuad K v =
      ∑ k ∈ Finset.range 9, K k * ∑ x ∈ v.support, v x * shell x k v := by
  simp only [altKernelQuad, shell, Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.range 9)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm (s := Finset.range 9)]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hc : twoColors (treeStrip x.val y).val
  · simp only [altKernelEntry, hc, true_and, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]
    split <;> ring
  · simp [altKernelEntry, hc]

/-- Inner product against the Chebyshev polynomial with the multiplicity of each sphere
restored. The constant has multiplicity one, edges four, and longer words twelve. -/
theorem altKernelQuad_eq_treeChebAvg (K : ℕ → ℝ) (v : FreeFourInv →₀ ℝ) :
    altKernelQuad K v = ∑ x ∈ v.support, v x *
      ∑ k ∈ Finset.range 9, (if k = 0 then 1 else if k = 1 then 4 else 12 : ℝ) *
        K k * treeChebAvg k v x := by
  rw [quad_shell]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => ?_
  match k with
  | 0 => simp [shell_zero, treeChebAvg_zero, mul_left_comm]
  | 1 => rw [treeChebAvg_one, shell_one]; norm_num; ring
  | n + 2 =>
    rw [treeChebAvg_ge_two (by omega), shell_two (by omega)]
    simp only [Nat.succ_ne_zero, Nat.succ.injEq, ↓reduceIte]
    ring

/-- The individual right translations, with the seven longer lengths indexed by `k + 2`. -/
theorem altKernelQuad_eq_altOp (K : ℕ → ℝ) (v : FreeFourInv →₀ ℝ) :
    altKernelQuad K v =
      K 0 * (∑ x ∈ v.support, v x ^ 2) +
      K 1 * (∑ c : Fin 4, ∑ x ∈ v.support, v x * genOp c v x) +
      ∑ k ∈ Finset.range 7, K (k + 2) *
        ∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 ≠ p.2),
          ∑ x ∈ v.support, v x * altOp p.1 p.2 (k + 2) v x := by
  rw [quad_shell, Finset.sum_range_succ' _ 8, Finset.sum_range_succ' _ 7,
    add_comm, ← add_assoc, add_right_comm]
  simp only [zero_add, shell_zero, shell_one, shell_two (Nat.le_add_left 2 _), sq, Finset.mul_sum]
  rw [Finset.sum_comm (s := v.support) (t := Finset.univ)]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Coefficients of the unscaled polynomial in the Chebyshev basis. -/
@[expose] def degree8ChebCoeff : ℕ → ℚ
  | 0 => z' - d 0
  | 1 => -(lam' + d 1)
  | 2 => -(3 * (1 - b') / 4 + d 2)
  | k => -d k

theorem degree8TreeQuad_eq_treeChebAvg (v : FreeFourInv →₀ ℝ) :
    degree8TreeQuad v = ∑ x ∈ v.support, v x *
      ∑ k ∈ Finset.range 9, (degree8ChebCoeff k : ℝ) * treeChebAvg k v x := by
  rw [degree8TreeQuad, altKernelQuad_eq_treeChebAvg]
  refine Finset.sum_congr rfl fun x _ => congrArg (v x * ·) ?_
  refine Finset.sum_congr rfl fun k _ => congrArg (· * treeChebAvg k v x) ?_
  match k with
  | 0 => simp [kernel, degree8ChebCoeff]
  | 1 | 2 | n + 3 => norm_num [kernel, degree8ChebCoeff]; ring

theorem degree8TreeQuad_zero : degree8TreeQuad 0 = 0 := by
  simp [degree8TreeQuad, altKernelQuad]

end Paths

section Separator

/-- The three outgoing colors, in the order induced by swapping zero and the incoming color. -/
@[expose] def branchColor (i : Fin 4) (c : Fin 3) : Fin 4 := Equiv.swap 0 i c.succ

lemma branchColor_ne (i : Fin 4) (c : Fin 3) : branchColor i c ≠ i := by
  have h := (Equiv.swap 0 i).injective.ne (Fin.succ_ne_zero c)
  simpa [branchColor] using h

private lemma color_inj (i : Fin 4) : Function.Injective (branchColor i) :=
  fun _ _ h => Fin.succ_injective _ ((Equiv.swap 0 i).injective h)

private lemma color_exists {i j : Fin 4} (h : j ≠ i) : ∃ c, branchColor i c = j := by
  have aux : ∀ i j : Fin 4, j ≠ i → ∃ c, branchColor i c = j := by decide +kernel
  exact aux i j h

/-- Suffix length in the order of the stiffness table. -/
@[expose] def sepDepth (s : Fin 22) : ℕ := (s.val + 2) / 3

/-- Which of the three rays contains a nonzero slot. The value at zero is unused. -/
@[expose] def sepRay (s : Fin 22) : Fin 3 := ⟨(s.val - 1) % 3, Nat.mod_lt _ (by decide)⟩

/-- The root and the seven successive layers of three alternating rays. -/
@[expose] def retainedVertex (i : Fin 4) (s : Fin 22) : FreeFourInv :=
  altWord (branchColor_ne i (sepRay s)) (sepDepth s)

private lemma sep_bound (s : Fin 22) : sepDepth s < 8 := by unfold sepDepth; omega

private lemma sep_unique {s t : Fin 22} (hd : sepDepth s = sepDepth t)
    (hr : sepDepth s ≠ 0 → sepRay s = sepRay t) : s = t := by
  by_cases h : sepDepth s = 0
  · unfold sepDepth at *; omega
  have he := congrArg Fin.val (hr h)
  simp only [sepRay] at he
  unfold sepDepth at *
  omega

theorem retainedVertex_injective (i : Fin 4) : Function.Injective (retainedVertex i) := by
  intro s t h
  have he := congrArg Subtype.val h
  change altWordList _ _ (sepDepth s) = altWordList _ _ (sepDepth t) at he
  have hd := congrArg List.length he
  rw [altWordList_length, altWordList_length] at hd
  refine sep_unique hd fun hn => color_inj i ?_
  rw [← hd] at he
  cases heq : sepDepth s <;> rw [heq] at he hn
  · contradiction
  · exact (List.cons.inj he).1

theorem retainedVertex_mem (i : Fin 4) (s : Fin 22) :
    inBranch i (retainedVertex i s) ∧ isRetained i 8 (retainedVertex i s) := by
  have hb := sep_bound s
  unfold retainedVertex
  cases h : sepDepth s with
  | zero => exact ⟨rootWord_inBranch _, Or.inl rfl⟩
  | succ n =>
    refine ⟨?_, Or.inr ⟨_, _, branchColor_ne i (sepRay s), Nat.succ_pos n, (by omega), rfl⟩⟩
    simp [inBranch, altWord, altWordList, branchColor_ne]

theorem range_retainedVertex (i : Fin 4) :
    Set.range (retainedVertex i) = {w | isRetained i 8 w} := by
  ext w
  constructor
  · rintro ⟨s, rfl⟩
    exact (retainedVertex_mem i s).2
  · rintro (rfl | ⟨j, k, hj, hk, hk', he⟩)
    · exact ⟨0, rfl⟩
    obtain ⟨c, rfl⟩ := color_exists hj
    let s : Fin 22 := ⟨3 * (k - 1) + c.val + 1, by omega⟩
    have hd : sepDepth s = k := by unfold sepDepth s; simp only; omega
    have hr : sepRay s = c := by
      apply Fin.ext
      simp only [sepRay, s]
      omega
    refine ⟨s, Subtype.ext ?_⟩
    simp only [retainedVertex, altWord, hr, hd, he]

/-- Stiffness evaluated on the retained coordinates. -/
@[expose] def degree8RetainedQuad (i : Fin 4) (v : FreeFourInv →₀ ℝ) : ℝ :=
  let u := fun s => v (retainedVertex i s)
  u ⬝ᵥ (of fun a b : Fin 22 => S a.val b.val) *ᵥ u

theorem degree8RetainedQuad_zero (i : Fin 4) : degree8RetainedQuad i 0 = 0 := by
  simp [degree8RetainedQuad, dotProduct]

theorem degree8RetainedQuad_nonneg (i : Fin 4) (v : FreeFourInv →₀ ℝ) :
    0 ≤ degree8RetainedQuad i v := by
  have h := degree8_branchStiffness_posDef.posSemidef.dotProduct_mulVec_nonneg
    (fun s => v (retainedVertex i s))
  rw [star_trivial] at h
  exact h

theorem degree8RetainedQuad_eq_zero_iff (i : Fin 4) (v : FreeFourInv →₀ ℝ) :
    degree8RetainedQuad i v = 0 ↔ ∀ s, v (retainedVertex i s) = 0 := by
  let u := fun s => v (retainedVertex i s)
  constructor
  · intro h
    have hu : u = 0 := by
      by_contra hn
      have hp := degree8_branchStiffness_posDef.dotProduct_mulVec_pos hn
      rw [star_trivial] at hp
      exact hp.ne' h
    exact fun s => congrFun hu s
  · intro h
    simp [degree8RetainedQuad, dotProduct, h]

end Separator

section Children

/-- Translate a child to the root, keeping only its forward branch. -/
@[expose] def degree8Child (i : Fin 4) (v : FreeFourInv →₀ ℝ) (j : Fin 4) :
    FreeFourInv →₀ ℝ :=
  if j = i then 0 else
    (Finsupp.comapDomain (leftMul j) v
      (Function.LeftInverse.injective (leftMul_invol j)).injOn).filter (inBranch j)

theorem degree8Child_self (i : Fin 4) (v : FreeFourInv →₀ ℝ) : degree8Child i v i = 0 := by
  simp [degree8Child]

theorem degree8Child_apply {i j : Fin 4} (hj : j ≠ i) (v : FreeFourInv →₀ ℝ)
    (w : FreeFourInv) :
    degree8Child i v j w = if inBranch j w then v (leftMul j w) else 0 := by
  simp only [degree8Child, ite_eq_right hj, Finsupp.filter_apply, Finsupp.comapDomain_apply]

private lemma child_mem {i j : Fin 4} {v : FreeFourInv →₀ ℝ} {w : FreeFourInv}
    (hw : w ∈ (degree8Child i v j).support) :
    inBranch j w ∧ leftMul j w ∈ v.support := by
  by_cases hj : j = i
  · simp [degree8Child, hj] at hw
  rw [Finsupp.mem_support_iff, degree8Child_apply hj] at hw
  split at hw
  · exact ⟨by assumption, Finsupp.mem_support_iff.mpr hw⟩
  · contradiction

theorem degree8Child_support {i j : Fin 4} {v : FreeFourInv →₀ ℝ} {w : FreeFourInv}
    (hw : w ∈ (degree8Child i v j).support) : inBranch j w :=
  (child_mem hw).1

theorem degree8Child_length {i j : Fin 4} {v : FreeFourInv →₀ ℝ} {w : FreeFourInv}
    (hw : w ∈ (degree8Child i v j).support) :
    w.val.length + 1 ≤ v.support.sup (fun u => u.val.length) := by
  rw [← leftMul_length_of_inBranch (degree8Child_support hw)]
  exact Finset.le_sup (f := fun u : FreeFourInv => u.val.length) (child_mem hw).2

private lemma tail_branch {j : Fin 4} {x : FreeFourInv} (hx : x.val.head? = some j) :
    inBranch j (leftMul j x) := by
  obtain ⟨l, hl⟩ := x
  cases l with
  | nil => contradiction
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst a
    cases t with
    | nil => simp [inBranch, leftMul]
    | cons b t =>
      simp only [isReduced, Bool.and_eq_true, decide_eq_true_eq] at hl
      simpa [inBranch, leftMul] using hl.1.symm

private lemma sum_child {i j : Fin 4} (hj : j ≠ i) (v : FreeFourInv →₀ ℝ)
    (f : FreeFourInv → ℝ) :
    ∑ x ∈ v.support with x.val.head? = some j, f x =
      ∑ w ∈ (degree8Child i v j).support, f (leftMul j w) := by
  symm
  apply Finset.sum_bij (fun w _ => leftMul j w)
  · intro w hw
    obtain ⟨hb, hm⟩ := child_mem hw
    exact Finset.mem_filter.mpr ⟨hm, by rw [leftMul_inBranch_head hb]; rfl⟩
  · exact fun _ _ _ _ he => Function.LeftInverse.injective (leftMul_invol j) he
  · intro x hx
    obtain ⟨hm, hh⟩ := Finset.mem_filter.mp hx
    refine ⟨leftMul j x, ?_, leftMul_invol j x⟩
    rwa [Finsupp.mem_support_iff, degree8Child_apply hj, ite_eq_left (tail_branch hh),
      leftMul_invol, ← Finsupp.mem_support_iff]
  · exact fun _ _ => rfl

private lemma sum_by_head {i : Fin 4} {v : FreeFourInv →₀ ℝ}
    (hv : ∀ w ∈ v.support, inBranch i w) (f : FreeFourInv → ℝ)
    (hf : v rootWord = 0 → f rootWord = 0) :
    ∑ x ∈ v.support, f x = f rootWord +
      ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
        ∑ x ∈ v.support with x.val.head? = some j, f x := by
  have hr : f rootWord = ∑ x ∈ v.support, if x = rootWord then f x else 0 := by
    rw [Finset.sum_ite_eq']
    split
    · rfl
    · apply hf; simpa [Finsupp.mem_support_iff] using ‹rootWord ∉ v.support›
  rw [hr]
  simp only [Finset.sum_filter (s := v.support)]
  rw [Finset.sum_comm (s := Finset.univ.filter _), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  cases he : x.val.head? with
  | none =>
    have heq : x = rootWord := Subtype.ext (List.head?_eq_none_iff.mp he)
    simp [heq]
  | some a =>
    have ha : a ≠ i := by simpa [inBranch, he] using hv _ hx
    have hn : x ≠ rootWord := fun eq => by rw [eq] at he; contradiction
    simp [hn, ha]

theorem degree8Child_norm_split (i : Fin 4) (v : FreeFourInv →₀ ℝ)
    (hv : ∀ w ∈ v.support, inBranch i w) :
    ∑ w ∈ v.support, v w ^ 2 = v rootWord ^ 2 +
      ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
        ∑ w ∈ (degree8Child i v j).support, degree8Child i v j w ^ 2 := by
  rw [sum_by_head hv (fun w => v w ^ 2) (by simp +contextual)]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have h := (Finset.mem_filter.mp hj).2
  rw [sum_child h]
  exact Finset.sum_congr rfl fun w hw => by
    rw [degree8Child_apply h, ite_eq_left (degree8Child_support hw)]

private abbrev weight := altKernelEntry fun k => (kernel k : ℝ)

private def off (x y : FreeFourInv) : ℝ :=
  if x.val.head? = none ∨ x.val.head? ≠ y.val.head? then weight x y else 0

private lemma off_symm (x y : FreeFourInv) : off x y = off y x := by
  unfold off weight
  rw [altKernelEntry_symm]
  by_cases h : x.val.head? = y.val.head? <;> simp [h, Ne.symm]

private lemma weight_child {j : Fin 4} {x : FreeFourInv} (hx : inBranch j x)
    (y : FreeFourInv) : weight (leftMul j x) (leftMul j y) = weight x y := by
  simp only [weight, altKernelEntry, leftMul_inBranch_head hx, treeStrip, leftMul_invol]

private lemma quad_off {i : Fin 4} {v : FreeFourInv →₀ ℝ}
    (hv : ∀ w ∈ v.support, inBranch i w) :
    degree8TreeQuad v -
      ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), degree8TreeQuad (degree8Child i v j) =
    ∑ x ∈ v.support, ∑ y ∈ v.support, v x * (off x y * v y) := by
  let f := fun x y => v x * (weight x y * v y)
  let g := fun x y => v x * (off x y * v y)
  let row := fun x => ∑ y ∈ v.support, (f x y - g x y)
  have hr : row rootWord = 0 := by simp [row, f, g, off, rootWord]
  rw [sub_eq_iff_eq_add, add_comm, ← sub_eq_iff_eq_add]
  change (∑ x ∈ v.support, ∑ y ∈ v.support, f x y) -
    (∑ x ∈ v.support, ∑ y ∈ v.support, g x y) = _
  simp only [← Finset.sum_sub_distrib]
  rw [sum_by_head hv row (fun _ => hr), hr, zero_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h := (Finset.mem_filter.mp hj).2
  rw [sum_child h]
  unfold degree8TreeQuad altKernelQuad
  refine Finset.sum_congr rfl fun x hx => ?_
  have hb := degree8Child_support hx
  have he : row (leftMul j x) =
      ∑ y ∈ v.support with y.val.head? = some j, f (leftMul j x) y := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y.val.head? = some j
    · simp [f, g, off, leftMul_inBranch_head hb, hy]
    · simp [f, g, off, leftMul_inBranch_head hb, hy, Ne.symm hy]
  rw [he, sum_child h]
  refine Finset.sum_congr rfl fun y hy => ?_
  unfold f
  rw [weight_child hb, degree8Child_apply h, degree8Child_apply h,
    ite_eq_left hb, ite_eq_left (degree8Child_support hy)]

end Children

section Packing

/-- Index of a child coordinate in Test 1. -/
@[expose] def branchIndex (c : Fin 3) (s : Fin 22) : Fin 67 :=
  ⟨22 * c.val + s.val + 1, by omega⟩

private lemma block_data (c : Fin 3) (s : Fin 22) :
    (branchIndex c s).val ≠ 0 ∧ child (branchIndex c s).val = c.val + 1 ∧
    slot (branchIndex c s).val = s.val ∧ depth (branchIndex c s).val = sepDepth s := by
  simp only [branchIndex, depth, child, slot, sepDepth, Nat.add_sub_cancel,
    Nat.succ_ne_zero, ↓reduceIte]
  omega

private lemma block_cases (a : Fin 67) :
    a = 0 ∨ ∃ c s, a = branchIndex c s := by
  by_cases h : a.val = 0
  · exact Or.inl (Fin.ext h)
  right
  refine ⟨⟨(a.val - 1) / 22, by omega⟩, ⟨(a.val - 1) % 22, by omega⟩, Fin.ext ?_⟩
  simp only [branchIndex]
  omega

private lemma block_sum (f : Fin 67 → ℝ) :
    ∑ a, f a = f 0 + ∑ c : Fin 3, ∑ s : Fin 22, f (branchIndex c s) := by
  rw [← Fintype.sum_prod_type' (fun c s => f (branchIndex c s)),
    ← Finset.add_sum_erase _ f (Finset.mem_univ 0)]
  refine congrArg (f 0 + ·) ?_
  symm
  apply Finset.sum_bij (fun p _ => branchIndex p.1 p.2)
  · exact fun p _ => Finset.mem_erase.mpr
      ⟨fun he => (block_data p.1 p.2).1 (congrArg Fin.val he), Finset.mem_univ _⟩
  · rintro ⟨c, s⟩ _ ⟨d, t⟩ _ he
    simp only [branchIndex, Fin.mk.injEq] at he
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  · intro a ha
    obtain ⟨c, s, rfl⟩ := (block_cases a).resolve_left (Finset.mem_erase.mp ha).1
    exact ⟨(c, s), Finset.mem_univ _, rfl⟩
  · exact fun _ _ => rfl

private lemma color_sum (i : Fin 4) (f : Fin 4 → ℝ) :
    ∑ c : Fin 3, f (branchColor i c) =
      ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), f j := by
  apply Finset.sum_bij (fun c _ => branchColor i c)
  · exact fun c _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, branchColor_ne i c⟩
  · exact fun _ _ _ _ he => color_inj i he
  · intro j hj
    obtain ⟨c, hc⟩ := color_exists (Finset.mem_filter.mp hj).2
    exact ⟨c, Finset.mem_univ _, hc⟩
  · exact fun _ _ => rfl

/-- Convert a slot in the parent's transported copy of the certificate to the local
order at the child. At nonzero depth, undo the local swap on the second edge color. -/
@[expose] def childSlot (i : Fin 4) (c : Fin 3) (s : Fin 22) : Fin 22 :=
  let b := Equiv.swap (0 : Fin 4) i (branchColor c.succ (sepRay s))
  let a := Equiv.swap 0 (branchColor i c) b
  if s.val = 0 then 0 else ⟨3 * (sepDepth s - 1) + a.val, by
    have := sep_bound s
    omega⟩

private lemma slot_depth (i : Fin 4) (c : Fin 3) (s : Fin 22) :
    sepDepth (childSlot i c s) = sepDepth s := by
  have aux : ∀ i c s, sepDepth (childSlot i c s) = sepDepth s := by decide +kernel
  exact aux i c s

private lemma slot_color (i : Fin 4) (c : Fin 3) (s : Fin 22) (h : sepDepth s ≠ 0) :
    branchColor (branchColor i c) (sepRay (childSlot i c s)) =
      Equiv.swap 0 i (branchColor c.succ (sepRay s)) := by
  have aux : ∀ (i : Fin 4) (c : Fin 3) (s : Fin 22), sepDepth s ≠ 0 →
      branchColor (branchColor i c) (sepRay (childSlot i c s)) =
        Equiv.swap 0 i (branchColor c.succ (sepRay s)) := by decide +kernel
  exact aux i c s h

private lemma slot_ray (i : Fin 4) (c : Fin 3) (s t : Fin 22)
    (hs : sepDepth s ≠ 0) (ht : sepDepth t ≠ 0) :
    sepRay (childSlot i c s) = sepRay (childSlot i c t) ↔ sepRay s = sepRay t := by
  rw [← (color_inj (branchColor i c)).eq_iff, slot_color i c s hs, slot_color i c t ht,
    Equiv.apply_eq_iff_eq, (color_inj c.succ).eq_iff]

theorem childSlot_bijective (i : Fin 4) (c : Fin 3) : Function.Bijective (childSlot i c) := by
  apply Finite.injective_iff_bijective.mp
  intro s t h
  have hd := congrArg sepDepth h
  rw [slot_depth, slot_depth] at hd
  exact sep_unique hd fun hs =>
    (slot_ray i c s t hs (hd ▸ hs)).mp (congrArg sepRay h)

private def canonical (s : Fin 22) (same : Bool) : ℕ :=
  if sepDepth s = 0 then 0 else 3 * (sepDepth s - 1) + if same then 1 else 2

-- The table depends only on the two depths and whether the two rays coincide.
private lemma stiffness_canonical : ∀ s t : Fin 22,
    stiffness s.val t.val = stiffness (canonical s true)
      (canonical t (decide (sepDepth s = 0 ∨ sepRay s = sepRay t))) := by
  decide +kernel

private lemma slot_stiffness (i : Fin 4) (c : Fin 3) (s t : Fin 22) :
    S (childSlot i c s).val (childSlot i c t).val = S s.val t.val := by
  unfold S
  rw [stiffness_canonical, stiffness_canonical s t]
  by_cases hs : sepDepth s = 0
  · simp [canonical, slot_depth, hs]
  by_cases ht : sepDepth t = 0
  · simp [canonical, slot_depth, ht]
  simp [canonical, slot_depth, slot_ray i c s t hs ht]

/-- The root followed by the three transported child separators. -/
@[expose] def branchVertex (i : Fin 4) (a : Fin 67) : FreeFourInv :=
  if a.val = 0 then rootWord else
    let c : Fin 3 := ⟨(a.val - 1) / 22, by omega⟩
    let s : Fin 22 := ⟨slot a.val, Nat.mod_lt _ (by decide)⟩
    leftMul (branchColor i c) (retainedVertex (branchColor i c) (childSlot i c s))

private lemma vertex_block (i : Fin 4) (c : Fin 3) (s : Fin 22) :
    branchVertex i (branchIndex c s) =
      leftMul (branchColor i c) (retainedVertex (branchColor i c) (childSlot i c s)) := by
  obtain ⟨hn, hc, hs, _⟩ := block_data c s
  unfold branchVertex
  rw [ite_eq_right hn]
  simp only [child, hn, ↓reduceIte, Nat.add_right_cancel_iff] at hc
  have h1 : (⟨((branchIndex c s).val - 1) / 22, by omega⟩ : Fin 3) = c := Fin.ext hc
  have h2 : (⟨slot (branchIndex c s).val, Nat.mod_lt _ (by decide)⟩ : Fin 22) = s :=
    Fin.ext hs
  simp only [h1, h2]

private lemma vertex_head (i : Fin 4) (c : Fin 3) (s : Fin 22) :
    (branchVertex i (branchIndex c s)).val.head? = some (branchColor i c) := by
  rw [vertex_block, leftMul_inBranch_head (retainedVertex_mem ..).1]
  rfl

theorem branchVertex_injective (i : Fin 4) : Function.Injective (branchVertex i) := by
  intro a b he
  have hh := congrArg (fun x : FreeFourInv => x.val.head?) he
  rcases block_cases a with rfl | ⟨c, s, rfl⟩ <;>
    rcases block_cases b with rfl | ⟨d, t, rfl⟩
  · rfl
  · rw [vertex_head] at hh; contradiction
  · rw [vertex_head] at hh; contradiction
  · rw [vertex_head, vertex_head] at hh
    obtain rfl := color_inj i (Option.some.inj hh)
    rw [vertex_block, vertex_block] at he
    have h := Function.LeftInverse.injective (leftMul_invol _) he
    rw [(childSlot_bijective i c).1 (retainedVertex_injective _ h)]

/-- The vector on which the certified 67 by 67 matrix acts. -/
@[expose] def degree8Pack (i : Fin 4) (v : FreeFourInv →₀ ℝ) (a : Fin 67) : ℝ :=
  v (branchVertex i a)

theorem degree8Pack_zero (i : Fin 4) (v : FreeFourInv →₀ ℝ) :
    degree8Pack i v 0 = v rootWord := rfl

theorem degree8Pack_child (i : Fin 4) (v : FreeFourInv →₀ ℝ) (c : Fin 3) (s : Fin 22) :
    degree8Pack i v (branchIndex c s) =
      degree8Child i v (branchColor i c)
        (retainedVertex (branchColor i c) (childSlot i c s)) := by
  rw [degree8Pack, vertex_block, degree8Child_apply (branchColor_ne i c),
    ite_eq_left (retainedVertex_mem ..).1]

private lemma off_mem {i : Fin 4} {x y : FreeFourInv} (hx : inBranch i x)
    (hne : off x y ≠ 0) : x ∈ Set.range (branchVertex i) := by
  cases hh : x.val.head? with
  | none => exact ⟨0, Subtype.ext (List.head?_eq_none_iff.mp hh).symm⟩
  | some j =>
    have hj : j ≠ i := by simpa [inBranch, hh] using hx
    have hy : inBranch j y := by
      intro he
      simp [off, hh, he] at hne
    have hw : weight x y ≠ 0 := by
      intro he
      simp [off, he] at hne
    have hc : twoColors (treeStrip x.val y).val ∧ (treeStrip x.val y).val.length ≤ 8 := by
      by_contra hn
      simp [weight, altKernelEntry, hn] at hw
    obtain ⟨a, b, hab, he⟩ := twoColors_alt _ hc.1
    let w := leftMul j x
    have hb : inBranch j w := tail_branch hh
    have heq : rightMulList w (altWordList a b (treeStrip x.val y).val.length) =
        leftMul j y := by
      apply strip_inj w.val
      rw [strip_path _ (isReduced_altWordList hab _)]
      apply Subtype.ext
      refine he.symm.trans ?_
      have hx' : x.val = j :: w.val := by
        rw [← leftMul_inBranch_head hb, leftMul_invol]
      rw [hx', treeStrip]
    have hr : isRetained j 8 w := altWord_cross_in_retained hab hc.2 hb (by
      rw [heq]
      simp [inBranch, leftMul_inBranch_head hy])
    obtain ⟨c, rfl⟩ := color_exists hj
    obtain ⟨t, ht⟩ : w ∈ Set.range (retainedVertex (branchColor i c)) := by
      rw [range_retainedVertex]; exact hr
    obtain ⟨s, rfl⟩ := (childSlot_bijective i c).2 t
    exact ⟨branchIndex c s, by rw [vertex_block, ht, leftMul_invol]⟩

private def parentIndex (s : Fin 22) : Fin 67 :=
  if s.val = 0 then 0 else
    branchIndex (sepRay s) (if sepDepth s = 1 then 0 else
      ⟨3 * (sepDepth s - 2) + (sepRay s).val + 1, by have := sep_bound s; omega⟩)

private lemma parent_left : ∀ s, parentSlot (parentIndex s).val = s.val := by decide +kernel

private lemma parent_right : ∀ a : Fin 67,
    parentSlot a.val = 22 ∨ ∃ s, parentIndex s = a := by decide +kernel

private lemma vertex_parent : ∀ (i : Fin 4) (s : Fin 22),
    branchVertex i (parentIndex s) = retainedVertex i s := by decide +kernel

private lemma pad_left (a : ℕ) : S 22 a = 0 := by
  have h : stiffness 22 a = 0 := by
    change (([] : List ℤ)[a]?).getD 0 = 0
    simp
  simp [S, h]

private lemma pad_right (a : Fin 67) : S (parentSlot a.val) 22 = 0 := by
  have h : ∀ b : Fin 67, stiffness (parentSlot b.val) 22 = 0 := by decide +kernel
  simp [S, h]

end Packing

section Cross

private lemma two_rays {a b u v : Fin 4} (hab : a ≠ b) (hu : u ≠ a) (hv : v ≠ b)
    (m n : ℕ) :
    twoColors ((a :: altWordList u a m).reverse ++ b :: altWordList v b n) ↔
      (m = 0 ∨ u = b) ∧ (n = 0 ∨ v = a) := by
  simp only [twoColors, List.mem_append, List.mem_reverse, List.mem_cons]
  constructor
  · rintro ⟨p, q, _, hc⟩
    have ha := hc a (.inl (.inl rfl))
    have hb := hc b (.inr (.inl rfl))
    constructor
    · cases m with
      | zero => exact .inl rfl
      | succ m =>
        have h := hc u (.inl (.inr (List.mem_cons_self ..)))
        right
        grind
    · cases n with
      | zero => exact .inl rfl
      | succ n =>
        have h := hc v (.inr (.inr (List.mem_cons_self ..)))
        right
        grind
  · rintro ⟨hm, hn⟩
    refine ⟨a, b, hab, ?_⟩
    intro z hz
    rcases hz with (rfl | h) | (rfl | h)
    · exact Or.inl rfl
    · rcases hm with rfl | rfl
      · contradiction
      · exact (alt_colors _ _ _ z h).symm
    · exact Or.inr rfl
    · rcases hn with rfl | rfl
      · contradiction
      · exact alt_colors _ _ _ z h

private def nextColor (i : Fin 4) (c : Fin 3) (s : Fin 22) :=
  Equiv.swap 0 i (branchColor c.succ (sepRay s))

private lemma next_ne (i : Fin 4) (c : Fin 3) (s : Fin 22) :
    nextColor i c s ≠ branchColor i c :=
  (Equiv.swap 0 i).injective.ne (branchColor_ne _ _)

private lemma next_eq (i : Fin 4) (c e : Fin 3) (s : Fin 22) :
    nextColor i c s = branchColor i e ↔
      second (branchIndex c s).val = child (branchIndex e s).val := by
  have h : ∀ c s, second (branchIndex c s).val =
      (branchColor c.succ (sepRay s)).val := by decide +kernel
  rw [h, (block_data e s).2.1]
  exact (Equiv.apply_eq_iff_eq (Equiv.swap 0 i)).trans Fin.ext_iff

private lemma vertex_word (i : Fin 4) (c : Fin 3) (s : Fin 22) :
    (branchVertex i (branchIndex c s)).val =
      branchColor i c :: altWordList (nextColor i c s) (branchColor i c) (sepDepth s) := by
  rw [vertex_block, leftMul_inBranch_head (retainedVertex_mem ..).1]
  simp only [retainedVertex, altWord, slot_depth]
  by_cases h : sepDepth s = 0
  · simp [h, altWordList]
  rw [slot_color i c s h]; rfl

private lemma off_root (i : Fin 4) (c : Fin 3) (s : Fin 22) :
    off rootWord (branchVertex i (branchIndex c s)) = (kernel (1 + sepDepth s) : ℝ) := by
  have hc : twoColors (branchVertex i (branchIndex c s)).val := by
    rw [vertex_word]
    exact ⟨_, _, (next_ne i c s).symm, alt_colors _ _ (sepDepth s + 1)⟩
  rw [off, ite_eq_left (Or.inl (show rootWord.val.head? = none from rfl)), weight, entry_eq]
  change (if twoColors (branchVertex i (branchIndex c s)).val then
    (kernel (branchVertex i (branchIndex c s)).val.length : ℝ) else 0) = _
  rw [ite_eq_left hc]
  rw [vertex_word, List.length_cons, altWordList_length, add_comm]

private lemma off_blocks (i : Fin 4) (c e : Fin 3) (s t : Fin 22) (hne : c ≠ e) :
    off (branchVertex i (branchIndex c s)) (branchVertex i (branchIndex e t)) =
    cross (fun k => (kernel k : ℝ)) (delta : ℝ)
      (branchIndex c s).val (branchIndex e t).val := by
  have hab := (color_inj i).ne hne
  have hd : ∀ a, (branchVertex i (branchIndex c s)).val.head? = some a →
      inBranch a (branchVertex i (branchIndex e t)) := by
    simp [inBranch, vertex_head, hab.symm]
  simp only [off, vertex_head, ne_eq, Option.some.injEq, hab, not_false_eq_true, or_true,
    ↓reduceIte, weight, entry_eq, strip_disjoint _ _ hd]
  simp only [vertex_word, ↓reduceIte,
    two_rays hab (next_ne i c s) (next_ne i e t), next_eq, List.length_append,
    List.length_reverse, List.length_cons, altWordList_length, cross,
    (block_data c s).1, (block_data e t).1, (block_data c s).2.2.2, (block_data e t).2.2.2,
    (block_data e s).2.1, (block_data c t).2.1, (block_data e t).2.1, (block_data c s).2.1]
  rw [show sepDepth s + 1 + (sepDepth t + 1) = 2 + sepDepth s + sepDepth t by omega]

private def childEntry (a b : Fin 67) : ℝ :=
  if a.val ≠ 0 ∧ child a.val = child b.val then S (slot a.val) (slot b.val) else 0

private def rootLoss (a b : Fin 67) : ℝ :=
  if a = 0 then if b = 0 then (delta : ℝ) else 0 else 0

private lemma matrix_entry (i : Fin 4) (a b : Fin 67) :
    branchTest a b = off (branchVertex i a) (branchVertex i b) - rootLoss a b +
      childEntry a b - S (parentSlot a.val) (parentSlot b.val) := by
  have h0 : branchVertex i 0 = rootWord := rfl
  have hn (c : Fin 3) (s : Fin 22) : branchIndex c s ≠ 0 :=
    fun h => (block_data c s).1 (congrArg Fin.val h)
  simp only [branchTest, of_apply, branchEntry, childEntry, rootLoss]
  rcases block_cases a with rfl | ⟨c, s, rfl⟩ <;>
    rcases block_cases b with rfl | ⟨e, t, rfl⟩
  · have he : off rootWord rootWord = (kernel 0 : ℝ) := by
      rw [off, ite_eq_left (Or.inl (show rootWord.val.head? = none from rfl)), weight,
        entry_eq, strip_self]
      exact ite_eq_left (show twoColors rootWord.val from ⟨0, 1, by decide, by simp [rootWord]⟩)
    simp [h0, he, cross]
  · simp [h0, off_root, hn, cross, (block_data e t).1, (block_data e t).2.2.2]
  · rw [h0, off_symm]
    simp [off_root, hn, cross, (block_data c s).1, (block_data c s).2.2.2,
      (block_data c s).2.1, show child 0 = 0 from rfl]
  · by_cases h : c = e
    · subst e
      simp [off, vertex_head, hn, (block_data c s).1, (block_data c s).2.1,
        (block_data c t).2.1]
    · rw [off_blocks i c e s t h]
      simp [hn, (block_data c s).2.1, (block_data e t).2.1, Fin.val_ne_of_ne h]

end Cross

section Assembly

private lemma reindex {α β : Type} [Fintype α] (e : α → β) (hi : Function.Injective e)
    (s : Finset β) (f : β → ℝ) (hf : ∀ x, f x ≠ 0 → x ∈ s ∧ x ∈ Set.range e) :
    ∑ a, f (e a) = ∑ x ∈ s, f x := by
  apply Finset.sum_bij_ne_zero (fun a _ _ => e a)
  · exact fun _ _ h => (hf _ h).1
  · exact fun _ _ _ _ _ _ h => hi h
  · intro x _ hx
    obtain ⟨a, rfl⟩ := (hf x hx).2
    exact ⟨a, Finset.mem_univ _, hx, rfl⟩
  · exact fun _ _ _ => rfl

private lemma sum_off {i : Fin 4} {v : FreeFourInv →₀ ℝ}
    (hv : ∀ w ∈ v.support, inBranch i w) :
    ∑ a, ∑ b, degree8Pack i v a *
      (off (branchVertex i a) (branchVertex i b) * degree8Pack i v b) =
      degree8TreeQuad v -
        ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), degree8TreeQuad (degree8Child i v j) := by
  rw [quad_off hv]
  let f := fun x y => v x * (off x y * v y)
  have rows (x : FreeFourInv) :
      ∑ b, f x (branchVertex i b) = ∑ y ∈ v.support, f x y := by
    apply reindex _ (branchVertex_injective i)
    intro y h
    have hy : y ∈ v.support := Finsupp.mem_support_iff.mpr fun he => h (by simp [f, he])
    exact ⟨hy, off_mem (y := x) (hv y hy) (fun he => h (by rw [off_symm] at he; simp [f, he]))⟩
  change (∑ a, ∑ b, f (branchVertex i a) (branchVertex i b)) = _
  simp_rw [rows]
  apply reindex (branchVertex i) (branchVertex_injective i) v.support
    (fun x => ∑ y ∈ v.support, f x y)
  intro x h
  have hx : x ∈ v.support := Finsupp.mem_support_iff.mpr fun he => h (by simp [f, he])
  refine ⟨hx, ?_⟩
  by_contra hn
  apply h
  refine Finset.sum_eq_zero fun y _ => ?_
  have he : off x y = 0 := by_contra fun he => hn (off_mem (hv x hx) he)
  simp [f, he]

private lemma sum_parent (i : Fin 4) (v : FreeFourInv →₀ ℝ) :
    ∑ a, ∑ b, degree8Pack i v a *
      (S (parentSlot a.val) (parentSlot b.val) * degree8Pack i v b) = degree8RetainedQuad i v := by
  have hi : Function.Injective parentIndex := by
    intro s t h
    apply Fin.ext
    rw [← parent_left, ← parent_left t, h]
  simp only [degree8RetainedQuad, mulVec, dotProduct, of_apply, Finset.mul_sum]
  symm
  apply Fintype.sum_of_injective parentIndex hi
  · intro a ha
    have hp := (parent_right a).resolve_right ha
    simp [hp, pad_left]
  intro s
  apply Fintype.sum_of_injective parentIndex hi
  · intro b hb
    have hp := (parent_right b).resolve_right hb
    simp [hp, pad_right]
  intro t
  simp only [degree8Pack, vertex_parent, parent_left]

private lemma sum_stiffness (i : Fin 4) (v : FreeFourInv →₀ ℝ) (c : Fin 3) :
    ∑ s : Fin 22, ∑ t : Fin 22, degree8Pack i v (branchIndex c s) *
      (S s.val t.val * degree8Pack i v (branchIndex c t)) =
      degree8RetainedQuad (branchColor i c) (degree8Child i v (branchColor i c)) := by
  simp only [degree8RetainedQuad, mulVec, dotProduct, of_apply, Finset.mul_sum]
  apply Fintype.sum_bijective _ (childSlot_bijective i c)
  intro s
  apply Fintype.sum_bijective _ (childSlot_bijective i c)
  intro t
  rw [slot_stiffness, degree8Pack_child, degree8Pack_child]

private lemma sum_children (i : Fin 4) (v : FreeFourInv →₀ ℝ) :
    ∑ a, ∑ b, degree8Pack i v a * (childEntry a b * degree8Pack i v b) =
      ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), degree8RetainedQuad j (degree8Child i v j) := by
  rw [block_sum, ← color_sum]
  have hz (b : Fin 67) : childEntry 0 b = 0 := by simp [childEntry]
  simp only [hz, zero_mul, mul_zero, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← sum_stiffness i v c]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [block_sum]
  have h0 : childEntry (branchIndex c s) 0 = 0 := by
    simp [childEntry, (block_data c s).2.1, show child 0 = 0 from rfl]
  rw [h0, zero_mul, mul_zero, zero_add, Finset.sum_eq_single c]
  · simp [childEntry, (block_data c s).1, (block_data c s).2.1, (block_data c s).2.2.1,
      show ∀ t, child (branchIndex c t).val = c.val + 1 from fun t => (block_data c t).2.1,
      show ∀ t, slot (branchIndex c t).val = t.val from fun t => (block_data c t).2.2.1]
  · intro e _ he
    refine Finset.sum_eq_zero fun t _ => ?_
    simp [childEntry, (block_data c s).2.1, (block_data e t).2.1, Fin.val_ne_of_ne he.symm]
  · simp

private lemma sum_loss (i : Fin 4) (v : FreeFourInv →₀ ℝ) :
    ∑ a, ∑ b, degree8Pack i v a * (rootLoss a b * degree8Pack i v b) =
      (delta : ℝ) * v rootWord ^ 2 := by
  simp [rootLoss, ite_mul, mul_ite, degree8Pack_zero]
  ring

/-- Exact recurrence defect. The child blocks have been replaced by the stiffness,
the root pays the margin, and the parent stiffness is subtracted once. -/
theorem degree8_branch_step_identity (i : Fin 4) (v : FreeFourInv →₀ ℝ)
    (hv : ∀ w ∈ v.support, inBranch i w) :
    degree8TreeQuad v -
      (∑ j ∈ Finset.univ.filter (fun j => j ≠ i), degree8TreeQuad (degree8Child i v j)) -
      (delta : ℝ) * v rootWord ^ 2 +
      (∑ j ∈ Finset.univ.filter (fun j => j ≠ i), degree8RetainedQuad j (degree8Child i v j)) -
      degree8RetainedQuad i v =
        degree8Pack i v ⬝ᵥ branchTest *ᵥ degree8Pack i v := by
  simp only [mulVec, dotProduct, Finset.mul_sum, matrix_entry i, sub_mul, add_mul,
    mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sum_off hv, sum_loss, sum_children, sum_parent]

private theorem scaled_branch (t : ℝ) (hp : (t • branchTest).PosDef) :
    ∀ (i : Fin 4) (v : FreeFourInv →₀ ℝ), (∀ w ∈ v.support, inBranch i w) →
      (t * (delta : ℝ)) * (∑ w ∈ v.support, v w ^ 2) + t * degree8RetainedQuad i v ≤
        t * degree8TreeQuad v := by
  apply branch_depth_induction (fun _ v => t * degree8TreeQuad v)
    (fun i v => t * degree8RetainedQuad i v) (t * (delta : ℝ))
  · intro i
    rw [degree8TreeQuad_zero, mul_zero]
  · intro i
    rw [degree8RetainedQuad_zero, mul_zero]
  intro i v hv
  refine ⟨degree8Child i v, fun _ _ _ hw => degree8Child_support hw,
    fun _ _ _ hw => degree8Child_length hw, degree8Child_norm_split i v hv, ?_⟩
  have h := hp.posSemidef.dotProduct_mulVec_nonneg (degree8Pack i v)
  rw [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← degree8_branch_step_identity i v hv] at h
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith only [h]

/-- The branch lower bound for the unscaled degree-eight kernel. -/
theorem degree8_branch_coercivity (i : Fin 4) (v : FreeFourInv →₀ ℝ)
    (hv : ∀ w ∈ v.support, inBranch i w) :
    (delta : ℝ) * (∑ w ∈ v.support, v w ^ 2) + degree8RetainedQuad i v ≤
      degree8TreeQuad v := by
  simpa only [one_mul] using
    scaled_branch 1 (by rw [one_smul]; exact degree8_branchTest_posDef) i v hv

theorem degree8_r_pos : 0 < (r : ℝ) := by
  obtain ⟨_, _, _, _, _, _, hr, _⟩ := degree8_outer_params_valid
  exact_mod_cast hr

/-- The outer normalization multiplies all three terms by the same positive factor. -/
theorem degree8_normalized_branch_coercivity (i : Fin 4) (v : FreeFourInv →₀ ℝ)
    (hv : ∀ w ∈ v.support, inBranch i w) :
    ((r : ℝ) * (delta : ℝ)) * (∑ w ∈ v.support, v w ^ 2) +
      (r : ℝ) * degree8RetainedQuad i v ≤ (r : ℝ) * degree8TreeQuad v :=
  scaled_branch r degree8_normalized_posDef.2 i v hv

end Assembly

section Fiber

variable {n radius : ℕ} {ε : ℝ} {label : FreeFourInv → ℤ × Fin n}
  {K : ℤ → Matrix (Fin n) (Fin n) ℂ}

/-- Given a labeling and the Toeplitz kernel of the replacement, only the fiber
inequality remains. Test 1 is discharged by the degree-eight certificate. -/
theorem degree8_tree_lower_bound_of_fiber
    (hinj : Set.InjOn label {w | inSpineCells 8 w})
    (hK : ∀ k ∉ band radius, K k = 0)
    (hreplace : ∀ v, degree8TreeQuad v -
        (spinePieces v).sum (branchBlock (fun _ => degree8TreeQuad)) +
        (spinePieces v).sum (retainedBlock 8 delta degree8RetainedQuad) =
        (toeplitzQuad K (spineCells 8 label v)).re)
    (hfiber : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * π), ∀ w : Fin n → ℂ,
      ε * cellNormSq w ≤ (star w ⬝ᵥ (symbol radius K θ *ᵥ w)).re)
    (v : FreeFourInv →₀ ℝ) :
    min (delta : ℝ) ε * (∑ w ∈ v.support, v w ^ 2) ≤ degree8TreeQuad v :=
  tree_lower_bound_of_two_margins (Q := fun _ => degree8TreeQuad)
    degree8_branch_coercivity hinj hK hreplace hfiber v

/-- Fiber assembly when the symbol and its margin are in the outer normalization. -/
theorem degree8_normalized_tree_lower_bound_of_fiber
    (hinj : Set.InjOn label {w | inSpineCells 8 w})
    (hK : ∀ k ∉ band radius, K k = 0)
    (hreplace : ∀ v, (r : ℝ) * degree8TreeQuad v -
        (spinePieces v).sum (branchBlock (fun _ u => (r : ℝ) * degree8TreeQuad u)) +
        (spinePieces v).sum (retainedBlock 8 ((r : ℝ) * (delta : ℝ))
          (fun i u => (r : ℝ) * degree8RetainedQuad i u)) =
        (toeplitzQuad K (spineCells 8 label v)).re)
    (hfiber : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * π), ∀ w : Fin n → ℂ,
      ε * cellNormSq w ≤ (star w ⬝ᵥ (symbol radius K θ *ᵥ w)).re)
    (v : FreeFourInv →₀ ℝ) :
    min ((r : ℝ) * (delta : ℝ)) ε * (∑ w ∈ v.support, v w ^ 2) ≤
      (r : ℝ) * degree8TreeQuad v :=
  tree_lower_bound_of_two_margins (Qtree := fun u => (r : ℝ) * degree8TreeQuad u)
    (Q := fun _ u => (r : ℝ) * degree8TreeQuad u)
    (R := fun i u => (r : ℝ) * degree8RetainedQuad i u)
    degree8_normalized_branch_coercivity hinj hK hreplace hfiber v

end Fiber

section Translation

private def translateWord : List (Fin 4) → FreeFourInv → FreeFourInv
  | [], x => x
  | a :: l, x => leftMul a (translateWord l x)

private lemma strip_translate (l : List (Fin 4)) (x : FreeFourInv) :
    treeStrip l (translateWord l x) = x := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [translateWord, treeStrip, leftMul_invol, ih]

private lemma weight_translate (l : List (Fin 4)) (x y : FreeFourInv) :
    weight (translateWord l x) (translateWord l y) = weight x y := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [translateWord, translateWord, ← ih]
    by_cases h : inBranch a (translateWord l x)
    · exact weight_child h _
    have hh := tail_branch (j := a) (x := translateWord l x) (not_not.mp h)
    simpa only [leftMul_invol] using (weight_child hh (leftMul a (translateWord l y))).symm

theorem degree8_delta_pos : 0 < (delta : ℝ) := by norm_num [delta]

/-- For coercivity alone, translate the finite support into a branch. A word longer
than the support radius cannot lose its first letter to cancellation. -/
theorem degree8_tree_coercivity (v : FreeFourInv →₀ ℝ) :
    (delta : ℝ) * (∑ w ∈ v.support, v w ^ 2) ≤ degree8TreeQuad v := by
  let D := v.support.sup fun w => w.val.length
  let p := altWord (show (1 : Fin 4) ≠ 0 by decide) (D + 1)
  let e := translateWord p.val
  have hi : Function.Injective e := Function.LeftInverse.injective (strip_translate p.val)
  have hb : ∀ y ∈ (v.mapDomain e).support, inBranch 0 y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hy)
    intro he
    have hd : ∀ a, p.val.head? = some a → inBranch a (e x) := by
      intro a ha
      have ha' : (1 : Fin 4) = a := Option.some.inj ha
      rw [← ha']
      unfold inBranch
      rw [he]
      decide
    have hl := congrArg List.length (strip_disjoint p (e x) hd)
    rw [show treeStrip p.val (e x) = x from strip_translate _ _, List.length_append,
      List.length_reverse, show p.val.length = D + 1 from altWordList_length ..] at hl
    have : x.val.length ≤ D := Finset.le_sup (f := fun u : FreeFourInv => u.val.length) hx
    omega
  have h := (le_add_of_nonneg_right (degree8RetainedQuad_nonneg 0 (v.mapDomain e))).trans
    (degree8_branch_coercivity 0 _ hb)
  have hw (x y : FreeFourInv) : weight (e x) (e y) = weight x y := weight_translate ..
  simpa only [degree8TreeQuad, altKernelQuad, Finsupp.mapDomain_support_of_injective hi,
    Finset.sum_image hi.injOn, Finsupp.mapDomain_apply_of_injective hi, hw] using h

theorem degree8_normalized_tree_coercivity (v : FreeFourInv →₀ ℝ) :
    ((r : ℝ) * (delta : ℝ)) * (∑ w ∈ v.support, v w ^ 2) ≤ (r : ℝ) * degree8TreeQuad v := by
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (degree8_tree_coercivity v) degree8_r_pos.le

end Translation

end Paley.Tree

end

end
