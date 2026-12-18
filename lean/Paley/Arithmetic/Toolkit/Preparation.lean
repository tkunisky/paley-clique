/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Toolkit.AdmissiblePaths

/-!
# Appendix C: one preparation for a whole word, and intrinsic `(3, 2)` predecessor data

This module addresses for the combinatorial part of Appendix C
(`paper.tex`, "Separating the remaining coincidences", `lem:pull`, `lem:variation`).

## Part A: simultaneous preparation

`AppendixAAdmissiblePaths` proves one existential witness per prefix and per test
(`exists_prepared_two_two_ordinary`, `exists_prepared_two_two_mellin`,
`exists_prepared_ordinary_first_gain`).
Here we prove that a *single* initial record `r₀`, which is moreover a cofactor, can be chosen so
that all of these tests are nonzero at *every* prefix of a chronological word at once
(`exists_simultaneouslyPrepared`, `exists_fullyPrepared`).
This is the lattice form of `lem:variation`: finitely many nonzero linear functionals on the
balanced lattice have a common nonvanishing point, and since every balanced record is a
difference of two cofactors (`exists_cofactor_sub`), that point can be taken in the cofactor
cone.
We also show that `lem:pull` needs only valid insertion degrees, not admissibility, so the
preparation applies to every prefix of a chronological (`AdmissibleChronological`) word.

The pure defect record `unit .defect` is *not* a valid preparation:
`not_simultaneouslyPrepared_defect` shows that it kills the ordinary-side `(2, 2)` test at the
empty prefix, for every word.
So the `(2, 2)` separation cannot be derived from the defect start alone; the preparation is a
genuine choice of initial record, as in the paper.

## Part B: intrinsic `(3, 2)` predecessor data

`precededByOrdinary_of_admissible_gap` and `precededByMellin_of_gap_stabilizer_transport` take
the run equation `hrun`, the physical chain `hchain` and (on the Mellin side) the stabilizer
transport `htrans` as hypotheses.
We prove that conference steps are equivariant under the Klein masks at the level of records
(`conferenceRay_maskAtom`, `step_opMaskF`), that masks preserve the cofactor conditions
(`cofactor_opMaskF`) and commute with ordinary insertions (`opOrdinary_opMaskF`), compute the
action of every permutation-free deterministic gap through its normal form
(`applyOpenPath_gap_eq_normalForm`), and show that every intermediate record of the reduced
conference word is a mask of a record on the path (`runWord_take_reduceWord`,
`runWord_take_gapConfWord`, `physicalChain_normalForm`).
From an `OpenCofactorChain` these give `hrun` and `hchain` intrinsically, with the trailing mask
of the gap absorbed into the predecessor, and `htrans` whenever the stabilizer prefix is empty
(`MellinHeadCondition`).
The predecessor certificates `precededByOrdinary_of_chain` and `precededByMellin_of_chain`, and
the mixed-switch exclusions `mixed_switch_impossible_of_ordinary_predecessor` and
`mixed_switch_impossible_of_mellin_predecessor`, use only the admissible word, its cofactor chain,
the simultaneous preparation and, after a Mellin insertion, the head condition.

What is not covered:
gaps containing mark permutations (the conference rays use the rank test at mark `0`, so a
permutation of marks can commute with them only on balanced records, and the atomwise argument
used here for masks does not apply);
Mellin predecessors whose transported gap word starts with a stabilizing letter, where the
stabilizer transport `htrans` remains a hypothesis of
`precededByMellin_of_gap_stabilizer_transport`;
and the first insertion of each kind (the moving-point argument), which is outside this layer.

## Part C: the trace interface

`openPathNormTrace_bound_of_arithmetic_data` already uses the unconditional refutation
`no_localObstruction`; `openPathNormTrace_bound_of_chain` restates it with only the admissible
word, its chronological cofactor chain and the analytic data `ArithmeticAppendixAData`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.AppendixAPreparation

open Paley.Arithmetic MonodromyRecord StabilizerStripping AppendixACofactor AppendixAAdmissible

/-! ## Part A: simultaneous preparation -/

section SimultaneousPreparation

/-! ### Balanced records form a lattice -/

theorem balanced_add {r s : MonodromyRecord} (hr : Balanced r) (hs : Balanced s) :
    Balanced (r + s) := by
  intro i
  simp only [rk, eval_add]
  rw [show r.eval (rankTest i) = rk r i from rfl, show s.eval (rankTest i) = rk s i from rfl,
    hr i, hs i]
  rfl

theorem balanced_smul {r : MonodromyRecord} (hr : Balanced r) (z : ℤ) : Balanced (z • r) := by
  intro i
  simp only [rk, eval_scale]
  rw [show r.eval (rankTest i) = rk r i from rfl, hr i]
  rfl

/-- Finitely many tests, each nonzero somewhere on the balanced lattice, are simultaneously
nonzero at one balanced record (the lattice form of `lem:variation`). -/
theorem exists_balanced_forall_ne_zero (ys : List Test)
    (h : ∀ y ∈ ys, ∃ r : MonodromyRecord, Balanced r ∧ r.eval y ≠ 0) :
    ∃ r₀ : MonodromyRecord, Balanced r₀ ∧ ∀ y ∈ ys, r₀.eval y ≠ 0 := by
  induction ys with
  | nil => exact ⟨0, fun _ => rfl, fun _ hy => by cases hy⟩
  | cons y ys ih =>
    obtain ⟨r, br, hr⟩ := ih fun z hz => h z (List.mem_cons_of_mem y hz)
    obtain ⟨r', br', hr'⟩ := h y List.mem_cons_self
    set t : ℤ := 1 + ((y :: ys).map fun z => |r.eval z|).sum with ht
    refine ⟨r + t • r', balanced_add br (balanced_smul br' t), ?_⟩
    have hbig : ∀ z ∈ y :: ys, |r.eval z| < t := by
      intro z hz
      have hle : |r.eval z| ≤ ((y :: ys).map fun z => |r.eval z|).sum :=
        List.single_le_sum (fun a ha => by
          obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
          exact abs_nonneg _) _ (List.mem_map_of_mem hz)
      omega
    have key : ∀ z ∈ y :: ys, r'.eval z ≠ 0 → r.eval z + t * r'.eval z ≠ 0 := by
      intro z hz hz' heq
      have h3 := hbig z hz
      have ht0 : 0 < t := lt_of_le_of_lt (abs_nonneg _) h3
      have h1 : |r.eval z| = t * |r'.eval z| := by
        have : r.eval z = -(t * r'.eval z) := by linarith
        rw [this, abs_neg, abs_mul, abs_of_pos ht0]
      have h2 : 1 ≤ |r'.eval z| := Int.one_le_abs hz'
      nlinarith
    intro z hz
    rw [eval_add, eval_scale]
    by_cases hz' : r'.eval z = 0
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact absurd hz' hr'
      · rw [hz', mul_zero, add_zero]
        exact hr z hz
    · exact key z hz hz'

/-! ### `lem:pull` needs only valid degrees -/

/-- Valid insertion degrees: ordinary dimensions at least two and Mellin types nonzero
, without any gap condition. -/
def ValidDegrees (w : OpenPath) : Prop :=
  (∀ d, OpenLetter.ordinary d ∈ w → 2 ≤ d) ∧ (∀ a b, OpenLetter.mellin a b ∈ w → 0 < a + b)

theorem ValidDegrees.of_sublist {w w' : OpenPath} (h : ValidDegrees w) (hs : w'.Sublist w) :
    ValidDegrees w' :=
  ⟨fun d hd => h.1 d (hs.subset hd), fun a b hab => h.2 a b (hs.subset hab)⟩

theorem ValidDegrees.take {w : OpenPath} (h : ValidDegrees w) (j : ℕ) :
    ValidDegrees (w.take j) :=
  h.of_sublist (List.take_sublist j w)

theorem ValidDegrees.drop {w : OpenPath} (h : ValidDegrees w) (j : ℕ) :
    ValidDegrees (w.drop j) :=
  h.of_sublist (List.drop_sublist j w)

theorem validDegrees_reverse_iff (w : OpenPath) : ValidDegrees w.reverse ↔ ValidDegrees w := by
  simp only [ValidDegrees, List.mem_reverse]

theorem validDegrees_of_admissibleFrom {prev : Option Bool} {gap : List DetLetter}
    {w : OpenPath} (h : AdmissibleFrom prev gap w) : ValidDegrees w :=
  valid_degrees_of_admissibleFrom h

theorem validDegrees_of_admissibleOpenPath {w : OpenPath} (h : AdmissibleOpenPath w) :
    ValidDegrees w :=
  validDegrees_of_admissibleFrom h.2

theorem validDegrees_of_chronological {u : OpenPath} (h : AdmissibleChronological u) :
    ValidDegrees u :=
  (validDegrees_reverse_iff u).mp (validDegrees_of_admissibleOpenPath h)

private theorem admissibleFrom_singleton {s : OpenLetter} (hs : ValidDegrees [s]) :
    AdmissibleFrom none [] [s] := by
  cases s with
  | det l => trivial
  | ordinary d =>
    exact ⟨hs.1 d List.mem_cons_self, ⟨(fun h => nomatch h), trivial⟩⟩
  | mellin a b =>
    exact ⟨hs.2 a b List.mem_cons_self, ⟨(fun h => nomatch h), trivial⟩⟩

private theorem validDegrees_cons {s : OpenLetter} {w : OpenPath} (h : ValidDegrees (s :: w)) :
    ValidDegrees [s] ∧ ValidDegrees w :=
  ⟨h.of_sublist (List.singleton_sublist.mpr List.mem_cons_self),
    h.of_sublist (List.sublist_cons_self s w)⟩

/-- `lem:pull` for eventually affine tests along any valid-degree word. -/
theorem pullbackOpenPath_nonvanishing_of_valid {b : ℕ} {y : Test} (hy : Tail b y)
    {w : OpenPath} (hw : ValidDegrees w) {r : MonodromyRecord} (br : Balanced r)
    (hne : r.eval y ≠ 0) :
    ∃ r₀ : MonodromyRecord, Balanced r₀ ∧ r₀.eval (pullbackOpenPath w y) ≠ 0 := by
  induction w with
  | nil => exact ⟨r, br, hne⟩
  | cons s w ih =>
    obtain ⟨hs, hw'⟩ := validDegrees_cons hw
    obtain ⟨r₁, br₁, hne₁⟩ := ih hw'
    exact pullbackOpenPath_nonvanishing (tail_pullbackOpenPath hy w) (admissibleFrom_singleton hs)
      br₁ hne₁

/-- `lem:pull` for eventually affine or period-four oscillatory tests along any valid-degree
word, with the same `O(L)` cutoff. -/
theorem pullbackOpenPath_oscOrAffine_of_valid {b : ℕ} {y : Test}
    (hy : OscillatoryOrAffineTail b y) {w : OpenPath} (hw : ValidDegrees w) :
    OscillatoryOrAffineTail (b + 2 * wordComplexity w) (pullbackOpenPath w y) := by
  induction w generalizing b with
  | nil => simpa [pullbackOpenPath, wordComplexity] using hy
  | cons s w ih =>
    obtain ⟨hs, hw'⟩ := validDegrees_cons hw
    have h := pullbackOpenPath_oscOrAffine (ih hy hw') (admissibleFrom_singleton hs)
    have hc : b + 2 * wordComplexity w + 2 * wordComplexity [s] =
        b + 2 * wordComplexity (s :: w) := by
      simp only [wordComplexity_cons, wordComplexity_nil]
      ring
    rw [hc] at h
    exact h

theorem pullbackOpenPath_nonvanishing_oscOrAffine_of_valid {b : ℕ} {y : Test}
    (hy : OscillatoryOrAffineTail b y) {w : OpenPath} (hw : ValidDegrees w) :
    ∃ r₀ : MonodromyRecord, Balanced r₀ ∧ r₀.eval (pullbackOpenPath w y) ≠ 0 :=
  (pullbackOpenPath_oscOrAffine_of_valid hy hw).exists_balanced_ne_zero

/-! ### The cofactor cone spans the balanced lattice -/

/-- `n`-fold sum of a record with itself. -/
def natMul : ℕ → MonodromyRecord → MonodromyRecord
  | 0, _ => 0
  | n + 1, r => r + natMul n r

theorem eval_natMul (n : ℕ) (r : MonodromyRecord) (y : Test) :
    (natMul n r).eval y = n * r.eval y := by
  induction n with
  | zero => simp [natMul]
  | succ n ih => rw [natMul, eval_add, ih]; push_cast; ring

theorem nonnegative_add {r s : MonodromyRecord} (hr : r.Nonnegative) (hs : s.Nonnegative) :
    (r + s).Nonnegative := by
  induction hr with
  | zero =>
    have h : (0 : MonodromyRecord) + s = s := by
      apply MonodromyRecord.ext; funext y; simp
    rwa [h]
  | @cons x r' _ ih =>
    have h : unit x + r' + s = unit x + (r' + s) := by
      apply MonodromyRecord.ext; funext y; simp [add_assoc]
    rw [h]
    exact .cons x ih

theorem nonnegative_natMul {r : MonodromyRecord} (hr : r.Nonnegative) (n : ℕ) :
    (natMul n r).Nonnegative := by
  induction n with
  | zero => exact .zero
  | succ n ih => exact nonnegative_add hr ih

theorem nonnegative_unit (x : Atom) : (unit x).Nonnegative := by
  have h : unit x + 0 = unit x := by apply MonodromyRecord.ext; funext y; simp
  rw [← h]
  exact .cons x .zero

theorem balanced_natMul {r : MonodromyRecord} (hr : Balanced r) (n : ℕ) :
    Balanced (natMul n r) := by
  intro i
  simp only [rk, eval_natMul]
  rw [show r.eval (rankTest i) = rk r i from rfl, hr i]
  rfl

theorem physical_add {r s : MonodromyRecord} (hr : physical r) (hs : physical s) :
    physical (r + s) := fun j => by rw [eval_add]; exact add_nonneg (hr j) (hs j)

theorem physical_natMul {r : MonodromyRecord} (hr : physical r) (n : ℕ) :
    physical (natMul n r) := fun j => by
  rw [eval_natMul]; exact mul_nonneg (Nat.cast_nonneg n) (hr j)

/-- Cofactors are closed under adding a nonnegative multiple of a cofactor. -/
theorem cofactor_add_natMul {r s : MonodromyRecord} (hr : Cofactor r) (hs : Cofactor s)
    (n : ℕ) : Cofactor (r + natMul n s) := by
  refine ⟨nonnegative_add hr.1 (nonnegative_natMul hs.1 n),
    balanced_add hr.2.1 (balanced_natMul hs.2.1 n), ?_,
    physical_add hr.2.2.2 (physical_natMul hs.2.2.2 n)⟩
  rw [eval_add, eval_natMul]
  exact add_pos_of_pos_of_nonneg hr.2.2.1 (mul_nonneg (Nat.cast_nonneg n) hs.2.2.1.le)

theorem cofactor_defect : Cofactor (unit .defect) :=
  cofactor_start_of_openCofactorChain admissibleCofactorChain_ordinary_two.2

/-- Every record is a difference of two nonnegative records. -/
theorem exists_nonnegative_sub (r : MonodromyRecord) :
    ∃ P N : MonodromyRecord, P.Nonnegative ∧ N.Nonnegative ∧
      ∀ y, r.eval y = P.eval y - N.eval y := by
  induction r using MonodromyRecord.induction with
  | hz => exact ⟨0, 0, .zero, .zero, fun y => by simp⟩
  | hu x => exact ⟨unit x, 0, nonnegative_unit x, .zero, fun y => by simp⟩
  | ha r s hr hs =>
    obtain ⟨P₁, N₁, hP₁, hN₁, h₁⟩ := hr
    obtain ⟨P₂, N₂, hP₂, hN₂, h₂⟩ := hs
    exact ⟨P₁ + P₂, N₁ + N₂, nonnegative_add hP₁ hP₂, nonnegative_add hN₁ hN₂,
      fun y => by simp only [eval_add, h₁, h₂]; ring⟩
  | hs z r hr =>
    obtain ⟨P, N, hP, hN, h⟩ := hr
    refine ⟨natMul z.toNat P + natMul (-z).toNat N, natMul z.toNat N + natMul (-z).toNat P,
      nonnegative_add (nonnegative_natMul hP _) (nonnegative_natMul hN _),
      nonnegative_add (nonnegative_natMul hN _) (nonnegative_natMul hP _), fun y => ?_⟩
    simp only [eval_scale, eval_add, eval_natMul, h]
    have hz : ((z.toNat : ℕ) : ℤ) - ((-z).toNat : ℕ) = z := by omega
    linear_combination (-(P.eval y - N.eval y)) * hz

private theorem rk_nonneg_of_nonnegative {r : MonodromyRecord} (hr : r.Nonnegative) (i : Fin 3) :
    0 ≤ rk r i :=
  eval_nonneg hr fun x => by
    cases x with
    | defect => exact le_rfl
    | block m c n => simp only [rankTest]; split_ifs <;> omega

/-- The rank filler: one trivial singleton at mark `i`. -/
private theorem rk_singleton (i j : Fin 3) :
    rk (unit (.block j 0 0)) i = if j = i then 1 else 0 := by
  simp [rk, rankTest]

/-- Balance a nonnegative record by adding singleton blocks. -/
private theorem exists_balancing_filler (P : MonodromyRecord) (hP : P.Nonnegative) :
    ∃ Q : MonodromyRecord, Q.Nonnegative ∧ Balanced (P + Q) := by
  set R := rk P 0 + rk P 1 + rk P 2
  have h0 := rk_nonneg_of_nonnegative hP 0
  have h1 := rk_nonneg_of_nonnegative hP 1
  have h2 := rk_nonneg_of_nonnegative hP 2
  let Q : MonodromyRecord := natMul (R - rk P 0).toNat (unit (.block 0 0 0)) +
    (natMul (R - rk P 1).toNat (unit (.block 1 0 0)) +
      natMul (R - rk P 2).toNat (unit (.block 2 0 0)))
  have hQ : Q.Nonnegative := nonnegative_add (nonnegative_natMul (nonnegative_unit _) _)
    (nonnegative_add (nonnegative_natMul (nonnegative_unit _) _)
      (nonnegative_natMul (nonnegative_unit _) _))
  refine ⟨Q, hQ, ?_⟩
  · intro i
    have hrk : ∀ k : Fin 3, rk (P + Q) k = R := by
      intro k
      simp only [Q, rk, eval_add, eval_natMul]
      rw [show P.eval (rankTest k) = rk P k from rfl,
        show (unit (.block 0 0 0)).eval (rankTest k) = rk (unit (.block 0 0 0)) k from rfl,
        show (unit (.block 1 0 0)).eval (rankTest k) = rk (unit (.block 1 0 0)) k from rfl,
        show (unit (.block 2 0 0)).eval (rankTest k) = rk (unit (.block 2 0 0)) k from rfl,
        rk_singleton, rk_singleton, rk_singleton]
      have e0 : P.eval (rankTest 0) = rk P 0 := rfl
      have e1 : P.eval (rankTest 1) = rk P 1 := rfl
      have e2 : P.eval (rankTest 2) = rk P 2 := rfl
      fin_cases k <;> simp <;> omega
    rw [hrk i, hrk 0]

private theorem physTest_defect_of_lt {j : ℕ} (hj : j < 4) : physTest j .defect = 1 := by
  interval_cases j <;> decide

private theorem physTest_nonneg_of_ge {j : ℕ} (hj : 4 ≤ j) (x : Atom) : 0 ≤ physTest j x := by
  unfold physTest
  split_ifs with h
  · omega
  · cases x with
    | defect => exact le_rfl
    | block i c n => cases n <;> simp only <;> (try split_ifs) <;> omega

/-- Shift a nonnegative balanced record into the cofactor cone by adding defects. -/
private theorem cofactor_add_defects {A : MonodromyRecord} (hA : A.Nonnegative) (bA : Balanced A)
    {M : ℕ} (hM : ∀ j < 4, |A.eval (physTest j)| < M) :
    Cofactor (A + natMul M (unit .defect)) := by
  have hM1 : (0 : ℤ) < M := lt_of_le_of_lt (abs_nonneg _) (hM 0 (by decide))
  refine ⟨nonnegative_add hA (nonnegative_natMul (nonnegative_unit _) M),
    balanced_add bA (balanced_natMul (fun i => by fin_cases i <;> rfl) M), ?_, fun j => ?_⟩
  · rw [eval_add, eval_natMul, eval_unit]
    have := eval_nonneg hA (f := extra) fun x => by cases x <;> simp [extra]
    change 0 < A.eval extra + (M : ℤ) * 1
    omega
  · rw [eval_add, eval_natMul, eval_unit]
    by_cases hj : j < 4
    · rw [physTest_defect_of_lt hj]
      have := hM j hj
      have := neg_abs_le (A.eval (physTest j))
      omega
    · have h1 := eval_nonneg hA (physTest_nonneg_of_ge (by omega : 4 ≤ j))
      have h2 := physTest_nonneg_of_ge (by omega : 4 ≤ j) .defect
      exact add_nonneg h1 (mul_nonneg (Nat.cast_nonneg M) h2)

private theorem exists_physTest_bound (A B : MonodromyRecord) :
    ∃ M : ℕ, (∀ j < 4, |A.eval (physTest j)| < M) ∧ (∀ j < 4, |B.eval (physTest j)| < M) := by
  refine ⟨(1 + |A.eval (physTest 0)| + |A.eval (physTest 1)| + |A.eval (physTest 2)| +
    |A.eval (physTest 3)| + |B.eval (physTest 0)| + |B.eval (physTest 1)| +
    |B.eval (physTest 2)| + |B.eval (physTest 3)|).toNat, ?_, ?_⟩ <;>
  · intro j hj
    have := abs_nonneg (A.eval (physTest 0)); have := abs_nonneg (A.eval (physTest 1))
    have := abs_nonneg (A.eval (physTest 2)); have := abs_nonneg (A.eval (physTest 3))
    have := abs_nonneg (B.eval (physTest 0)); have := abs_nonneg (B.eval (physTest 1))
    have := abs_nonneg (B.eval (physTest 2)); have := abs_nonneg (B.eval (physTest 3))
    interval_cases j <;> omega

/-- **The cofactor cone spans the balanced lattice:** every balanced record is the difference
of two cofactors. -/
theorem exists_cofactor_sub {r : MonodromyRecord} (br : Balanced r) :
    ∃ A B : MonodromyRecord, Cofactor A ∧ Cofactor B ∧ ∀ y, r.eval y = A.eval y - B.eval y := by
  obtain ⟨P, N, hP, hN, hPN⟩ := exists_nonnegative_sub r
  obtain ⟨Q, hQ, bPQ⟩ := exists_balancing_filler P hP
  have bNQ : Balanced (N + Q) := by
    intro i
    have h := bPQ i
    have hr := br i
    simp only [rk, eval_add] at h hr ⊢
    rw [hPN, hPN] at hr
    linarith
  obtain ⟨M, hMA, hMB⟩ := exists_physTest_bound (P + Q) (N + Q)
  refine ⟨_, _, cofactor_add_defects (nonnegative_add hP hQ) bPQ hMA,
    cofactor_add_defects (nonnegative_add hN hQ) bNQ hMB, fun y => ?_⟩
  simp only [eval_add, hPN]
  ring

/-- A test that is nonzero somewhere on the balanced lattice is nonzero at some cofactor. -/
theorem exists_cofactor_ne_zero {y : Test} {r : MonodromyRecord} (br : Balanced r)
    (hne : r.eval y ≠ 0) : ∃ c : MonodromyRecord, Cofactor c ∧ c.eval y ≠ 0 := by
  obtain ⟨A, B, hA, hB, h⟩ := exists_cofactor_sub br
  by_cases hAy : A.eval y = 0
  · exact ⟨B, hB, fun hBy => hne (by rw [h, hAy, hBy]; rfl)⟩
  · exact ⟨A, hA, hAy⟩

/-- **Simultaneous preparation inside the cofactor cone (`lem:variation`, lattice form):**
finitely many tests, each nonzero somewhere on the balanced lattice, are simultaneously nonzero
at one cofactor. -/
theorem exists_cofactor_forall_ne_zero (ys : List Test)
    (h : ∀ y ∈ ys, ∃ r : MonodromyRecord, Balanced r ∧ r.eval y ≠ 0) :
    ∃ r₀ : MonodromyRecord, Cofactor r₀ ∧ ∀ y ∈ ys, r₀.eval y ≠ 0 := by
  induction ys with
  | nil => exact ⟨unit .defect, cofactor_defect, fun _ hy => by cases hy⟩
  | cons y ys ih =>
    obtain ⟨r, hr, hne⟩ := ih fun z hz => h z (List.mem_cons_of_mem y hz)
    obtain ⟨r'', br'', hr''⟩ := h y List.mem_cons_self
    obtain ⟨r', hr', hy'⟩ := exists_cofactor_ne_zero br'' hr''
    set t : ℕ := (1 + ((y :: ys).map fun z => |r.eval z|).sum).toNat with ht
    refine ⟨r + natMul t r', cofactor_add_natMul hr hr' t, ?_⟩
    have hbig : ∀ z ∈ y :: ys, |r.eval z| < (t : ℤ) := by
      intro z hz
      have hle : |r.eval z| ≤ ((y :: ys).map fun z => |r.eval z|).sum :=
        List.single_le_sum (fun a ha => by
          obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
          exact abs_nonneg _) _ (List.mem_map_of_mem hz)
      omega
    intro z hz
    rw [eval_add, eval_natMul]
    by_cases hz' : r'.eval z = 0
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact absurd hz' hy'
      · rw [hz', mul_zero, add_zero]
        exact hne z hz
    · intro heq
      have h3 := hbig z hz
      have ht0 : (0 : ℤ) < t := lt_of_le_of_lt (abs_nonneg _) h3
      have h1 : |r.eval z| = (t : ℤ) * |r'.eval z| := by
        have : r.eval z = -((t : ℤ) * r'.eval z) := by linarith
        rw [this, abs_neg, abs_mul, abs_of_pos ht0]
      have h2 : 1 ≤ |r'.eval z| := Int.one_le_abs hz'
      nlinarith

/-! ### Simultaneously prepared initial records -/

/-- The two `(2, 2)` tests pulled back along a chronological prefix. -/
def twoTwoTests (w : OpenPath) : List Test :=
  [pullbackOpenPath w centralTrivialSingleton, pullbackOpenPath w (mellinPullback 2 r2DivAtomTest)]

/-- The four ordinary first-gain tests for an insertion `R_d` after the
chronological prefix `w`. -/
def firstGainTests (w : OpenPath) (d : ℕ) : List Test :=
  (List.finRange 4).map fun a => pullbackOpenPath w (ordinaryPullback d (parabolic (oddSign a)))

/-- The first-gain tests demanded at position `j` of a chronological word. -/
def firstGainTestsAt (u : OpenPath) (j : ℕ) : List Test :=
  match u[j]? with
  | some (.ordinary d) => firstGainTests (u.take j) d
  | _ => []

/-- Every test demanded along a chronological word: the two `(2, 2)` tests at every prefix and
the ordinary first-gain tests before every ordinary insertion. -/
def preparationTests (u : OpenPath) : List Test :=
  (List.range (u.length + 1)).flatMap (fun j => twoTwoTests (u.take j)) ++
    (List.range u.length).flatMap (firstGainTestsAt u)

/-- **Simultaneous `(2, 2)` preparation:** one initial record `r₀` is prepared for both
`(2, 2)` tests at every prefix of the chronological word `u`. -/
def SimultaneouslyPrepared (r₀ : MonodromyRecord) (u : OpenPath) : Prop :=
  ∀ j ≤ u.length, PreparedForPath r₀ (u.take j) centralTrivialSingleton ∧
    PreparedForPath r₀ (u.take j) (mellinPullback 2 r2DivAtomTest)

/-- First-gain preparation before every ordinary insertion of `u`. -/
def FirstGainPrepared (r₀ : MonodromyRecord) (u : OpenPath) : Prop :=
  ∀ (j d : ℕ), u[j]? = some (.ordinary d) → ∀ a : Fin 4,
    PreparedForPath r₀ (u.take j) (ordinaryPullback d (parabolic (oddSign a)))

/-- Full preparation of a chronological word (`lem:variation`). -/
def FullyPrepared (r₀ : MonodromyRecord) (u : OpenPath) : Prop :=
  SimultaneouslyPrepared r₀ u ∧ FirstGainPrepared r₀ u

theorem fullyPrepared_of_forall {r₀ : MonodromyRecord} {u : OpenPath}
    (h : ∀ y ∈ preparationTests u, r₀.eval y ≠ 0) : FullyPrepared r₀ u := by
  refine ⟨fun j hj => ⟨?_, ?_⟩, fun j d hjd a => ?_⟩
  · exact h _ (List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨j, List.mem_range.mpr (by omega), by simp [twoTwoTests]⟩))
  · exact h _ (List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨j, List.mem_range.mpr (by omega), by simp [twoTwoTests]⟩))
  · have hj : j < u.length := by
      by_contra hj
      rw [List.getElem?_eq_none (by omega)] at hjd
      cases hjd
    refine h _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨j, List.mem_range.mpr hj, ?_⟩))
    simp only [firstGainTestsAt, hjd, firstGainTests]
    exact List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩

/-- Base witnesses of the three kinds of tests at the empty prefix. -/
private theorem base_two_two_ordinary :
    Tail 1 centralTrivialSingleton ∧
      ∃ r : MonodromyRecord, Balanced r ∧ r.eval centralTrivialSingleton ≠ 0 := by
  obtain ⟨-, r, br, hr⟩ := exists_prepared_two_two_ordinary (prev := none) (gap := [])
    (w := []) trivial
  exact ⟨tail_centralTrivialSingleton, r, br, hr⟩

private theorem base_two_two_mellin :
    Tail 2 (mellinPullback 2 r2DivAtomTest) ∧
      ∃ r : MonodromyRecord, Balanced r ∧ r.eval (mellinPullback 2 r2DivAtomTest) ≠ 0 := by
  obtain ⟨ht, r, br, hr⟩ := exists_prepared_two_two_mellin (prev := none) (gap := [])
    (w := []) trivial
  exact ⟨by simpa [wordComplexity, pullbackOpenPath] using ht, r, br, hr⟩

private theorem base_first_gain {d : ℕ} (hd : 2 ≤ d) (a : Fin 4) :
    Tail (d - 1) (ordinaryPullback d (parabolic (oddSign a))) ∧
      ∃ r : MonodromyRecord, Balanced r ∧
        r.eval (ordinaryPullback d (parabolic (oddSign a))) ≠ 0 := by
  obtain ⟨ht, r, br, hr⟩ := exists_prepared_ordinary_first_gain (prev := none) (gap := [])
    (w := []) trivial hd a
  exact ⟨by simpa [wordComplexity, pullbackOpenPath] using ht, r, br, hr⟩

theorem preparationTests_nonvanishing {u : OpenPath} (hu : ValidDegrees u) :
    ∀ y ∈ preparationTests u, ∃ r : MonodromyRecord, Balanced r ∧ r.eval y ≠ 0 := by
  intro y hy
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp hy
    simp only [twoTwoTests, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · obtain ⟨ht, r, br, hr⟩ := base_two_two_ordinary
      exact pullbackOpenPath_nonvanishing_of_valid ht (hu.take j) br hr
    · obtain ⟨ht, r, br, hr⟩ := base_two_two_mellin
      exact pullbackOpenPath_nonvanishing_of_valid ht (hu.take j) br hr
  · obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp hy
    unfold firstGainTestsAt at hj
    split at hj
    · rename_i d hjd
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hj
      have hd : 2 ≤ d := hu.1 d (List.mem_of_getElem? hjd)
      obtain ⟨ht, r, br, hr⟩ := base_first_gain hd a
      exact pullbackOpenPath_nonvanishing_of_valid ht (hu.take j) br hr
    · cases hj

/-- **One preparation for a whole word (`lem:variation`, lattice form):** for every word with
valid insertion degrees there is a single cofactor `r₀` that is prepared for both `(2, 2)` tests
at every prefix and for every ordinary first-gain test, simultaneously. -/
theorem exists_fullyPrepared {u : OpenPath} (hu : ValidDegrees u) :
    ∃ r₀ : MonodromyRecord, Cofactor r₀ ∧ FullyPrepared r₀ u := by
  obtain ⟨r₀, hr₀, h⟩ := exists_cofactor_forall_ne_zero _ (preparationTests_nonvanishing hu)
  exact ⟨r₀, hr₀, fullyPrepared_of_forall h⟩

theorem exists_simultaneouslyPrepared {u : OpenPath} (hu : ValidDegrees u) :
    ∃ r₀ : MonodromyRecord, Cofactor r₀ ∧ SimultaneouslyPrepared r₀ u := by
  obtain ⟨r₀, hr₀, h, -⟩ := exists_fullyPrepared hu
  exact ⟨r₀, hr₀, h⟩

/-- Every chronologically admissible word has one simultaneously prepared cofactor start. -/
theorem exists_fullyPrepared_of_chronological {u : OpenPath} (hu : AdmissibleChronological u) :
    ∃ r₀ : MonodromyRecord, Cofactor r₀ ∧ FullyPrepared r₀ u :=
  exists_fullyPrepared (validDegrees_of_chronological hu)

/-- For a written (matrix-product) admissible word `w`, the chronological column action is
`w.reverse`; one cofactor start is prepared along all of its prefixes. -/
theorem exists_fullyPrepared_of_admissibleOpenPath {w : OpenPath} (hw : AdmissibleOpenPath w) :
    ∃ r₀ : MonodromyRecord, Cofactor r₀ ∧ FullyPrepared r₀ w.reverse :=
  exists_fullyPrepared ((validDegrees_reverse_iff w).mpr (validDegrees_of_admissibleOpenPath hw))

/-- **The pure defect start is never prepared:** `unit .defect` kills the ordinary-side
`(2, 2)` test `centralTrivialSingleton` at the empty prefix, so it is not simultaneously
prepared for any word. Preparation is a genuine choice of initial record. -/
theorem not_simultaneouslyPrepared_defect (u : OpenPath) :
    ¬ SimultaneouslyPrepared (unit .defect) u := by
  intro h
  have h0 := (h 0 (Nat.zero_le _)).1
  simp only [PreparedForPath, List.take_zero, pullbackOpenPath, eval_unit] at h0
  exact h0 rfl

/-! ### `(2, 2)` separation at every prefix from one preparation -/

theorem preparedForPath_iff (r₀ : MonodromyRecord) (w : OpenPath) (y : Test) :
    PreparedForPath r₀ w y ↔ (applyOpenPath r₀ w).eval y ≠ 0 := by
  rw [PreparedForPath, eval_pullbackOpenPath]

/-- **Prepared `(2, 2)` separation along a whole word:** if `r₀` is simultaneously prepared for
`u`, then at every prefix `u.take j`, whichever side of a `(2, 2)` switch follows the path, the
coincidence `opOrdinary v 2 = opMellin s 2` is impossible. -/
theorem two_two_impossible_of_simultaneouslyPrepared {r₀ : MonodromyRecord} {u : OpenPath}
    (hprep : SimultaneouslyPrepared r₀ u) {j : ℕ} (hj : j ≤ u.length)
    {v s : MonodromyRecord} (heq : opOrdinary v 2 = opMellin s 2)
    (hside : v = applyOpenPath r₀ (u.take j) ∨ s = applyOpenPath r₀ (u.take j)) : False := by
  rcases hside with hv | hs
  · exact two_two_impossible_of_prepared heq (Or.inl ⟨hv, (hprep j hj).1⟩)
  · exact two_two_impossible_of_prepared heq (Or.inr ⟨hs, (hprep j hj).2⟩)

/-- The `h22` hypothesis of `admissible_mixed_switch_impossible`, discharged at every prefix by
one simultaneous preparation. -/
theorem h22_of_simultaneouslyPrepared {r₀ : MonodromyRecord} {u : OpenPath}
    (hprep : SimultaneouslyPrepared r₀ u) {j : ℕ} (hj : j ≤ u.length)
    {v s : MonodromyRecord} {d e : ℕ}
    (hside : v = applyOpenPath r₀ (u.take j) ∨ s = applyOpenPath r₀ (u.take j)) :
    d = 2 → e = 2 →
      (v = applyOpenPath r₀ (u.take j) ∧
          PreparedForPath r₀ (u.take j) centralTrivialSingleton) ∨
        (s = applyOpenPath r₀ (u.take j) ∧
          PreparedForPath r₀ (u.take j) (mellinPullback 2 r2DivAtomTest)) := by
  intro _ _
  rcases hside with hv | hs
  · exact Or.inl ⟨hv, (hprep j hj).1⟩
  · exact Or.inr ⟨hs, (hprep j hj).2⟩

/-- Mixed-switch exclusion at any prefix of a simultaneously prepared word, with the `(2, 2)`
case discharged by the preparation; only the `(3, 2)` predecessor data remain. -/
theorem mixed_switch_impossible_of_simultaneouslyPrepared {r₀ : MonodromyRecord}
    {u : OpenPath} (hprep : SimultaneouslyPrepared r₀ u) {j : ℕ} (hj : j ≤ u.length)
    {v s : MonodromyRecord} {d e : ℕ}
    (hv : Cofactor v) (hs : Cofactor s) (hd : 2 ≤ d) (he : 2 ≤ e)
    (heq : opOrdinary v d = opMellin s e)
    (hside : v = applyOpenPath r₀ (u.take j) ∨ s = applyOpenPath r₀ (u.take j))
    (h32 : d = 3 → e = 2 →
      (PrecededByOrdinary v true ∨ PrecededByMellin v) ∨
        (PrecededByOrdinary s false ∨ PrecededByMellin s)) :
    False :=
  admissible_mixed_switch_impossible hv hs hd he heq
    (h22_of_simultaneouslyPrepared hprep hj hside) h32

end SimultaneousPreparation

/-! ## Part B: intrinsic `(3, 2)` predecessor data -/

section IntrinsicDescent

/-! ### Klein masks indexed by `Fin 4` -/

def maskBits (m : Fin 4) : Bool × Bool := (decide (2 ≤ m.val), decide (m.val % 2 = 1))

def maskFlip (m : Fin 4) (i : Fin 3) : Bool :=
  if i = 0 then (maskBits m).1 else if i = 1 then (maskBits m).2
  else (maskBits m).1 ^^ (maskBits m).2

def maskAtom (m : Fin 4) : Atom → Atom
  | .defect => .defect
  | .block i c n => .block i (if maskFlip m i then flipSector c else c) n

@[simp] theorem maskAtom_defect (m : Fin 4) : maskAtom m .defect = .defect := rfl

@[simp] theorem maskAtom_block (m : Fin 4) (i c : Fin 3) (n : ℕ) :
    maskAtom m (.block i c n) = .block i (if maskFlip m i then flipSector c else c) n := rfl

def opMaskF (r : MonodromyRecord) (m : Fin 4) : MonodromyRecord :=
  opMask r (maskBits m).1 (maskBits m).2

theorem eval_opMaskF (r : MonodromyRecord) (m : Fin 4) (y : Test) :
    (opMaskF r m).eval y = r.eval (fun x => y (maskAtom m x)) := by
  simp only [opMaskF, opMask, orient, opTransport, MonodromyRecord.bind]
  congr 1
  funext x
  cases x with
  | defect => rfl
  | block i c n =>
    fin_cases i <;> rfl

theorem shorten_maskAtom (m : Fin 4) (i c : Fin 3) (n : ℕ) (y : Test) :
    (shorten i c n).eval (fun z => y (maskAtom m z)) =
      (shorten i (if maskFlip m i then flipSector c else c) n).eval y := by
  cases n <;> rfl

set_option maxHeartbeats 4000000 in
-- 144 finite cases over the mask, the conference letter, the mark and the sector of a block,
-- plus 16 for the defect, are each closed by `simp`.
/-- **Atomwise mask equivariance of the conference rays:** conjugating `T_a` by a Klein mask `m`
gives `T_{m ⊕ a}` . -/
theorem conferenceRay_maskAtom (m a : Fin 4) (x : Atom) (y : Test) :
    (conferenceRay a (maskAtom m x)).eval y =
      (conferenceRay (xorFin4 m a) x).eval (fun z => y (maskAtom m z)) := by
  cases x with
  | defect =>
    fin_cases m <;> fin_cases a <;>
      simp [conferenceRay, move, heads, parabolic, rankTest, extra, xorFin4, oddSign,
        maskFlip, maskBits, flipSector]
  | block i c n =>
    fin_cases m <;> fin_cases a <;> fin_cases i <;> fin_cases c <;>
      simp [conferenceRay, move, heads, parabolic, rankTest, extra, xorFin4, oddSign,
        maskFlip, maskBits, flipSector, shorten_maskAtom]

theorem step_opMaskF (r : MonodromyRecord) (m a : Fin 4) :
    step (opMaskF r m) a = opMaskF (step r (xorFin4 m a)) m := by
  apply MonodromyRecord.ext
  funext y
  rw [eval_opMaskF (step r _)]
  change (opMaskF r m).eval (fun x => (conferenceRay a x).eval y) = _
  rw [eval_opMaskF]
  change r.eval (fun x => (conferenceRay a (maskAtom m x)).eval y) =
    r.eval (fun x => (conferenceRay (xorFin4 m a) x).eval (fun z => y (maskAtom m z)))
  congr 1
  funext x
  exact conferenceRay_maskAtom m a x y

theorem maskAtom_maskAtom (m m' : Fin 4) (x : Atom) :
    maskAtom m' (maskAtom m x) = maskAtom (xorFin4 m m') x := by
  cases x with
  | defect => rfl
  | block i c n =>
    fin_cases m <;> fin_cases m' <;> fin_cases i <;> fin_cases c <;> rfl

theorem opMaskF_opMaskF (r : MonodromyRecord) (m m' : Fin 4) :
    opMaskF (opMaskF r m) m' = opMaskF r (xorFin4 m m') := by
  apply MonodromyRecord.ext
  funext y
  simp only [eval_opMaskF, maskAtom_maskAtom]

theorem opMaskF_zero (r : MonodromyRecord) : opMaskF r 0 = r := by
  apply MonodromyRecord.ext
  funext y
  rw [eval_opMaskF]
  congr 1
  funext x
  cases x with
  | defect => rfl
  | block i c n => fin_cases i <;> rfl

theorem opMaskF_involutive (r : MonodromyRecord) (m : Fin 4) : opMaskF (opMaskF r m) m = r := by
  rw [opMaskF_opMaskF, xorFin4_self, opMaskF_zero]

theorem opMask_eq_opMaskF (r : MonodromyRecord) (b₀ b₁ : Bool) :
    opMask r b₀ b₁ = opMaskF r (maskToFin4 b₀ b₁) := by
  cases b₀ <;> cases b₁ <;> rfl

theorem xorFin4_comm (a b : Fin 4) : xorFin4 a b = xorFin4 b a := by
  revert a b; decide

theorem xorFin4_cancel_left (m a : Fin 4) : xorFin4 m (xorFin4 m a) = a := by
  rw [← xorFin4_assoc, xorFin4_self, xorFin4_zero_left]

theorem xorFin4_injective' (m : Fin 4) : Function.Injective (xorFin4 m) := by
  intro a b h
  have h2 := congrArg (xorFin4 m) h
  rwa [xorFin4_cancel_left, xorFin4_cancel_left] at h2

/-- Transport of a conference run through a mask. -/
theorem runWord_opMaskF (r : MonodromyRecord) (m : Fin 4) (W : List (Fin 4)) :
    runWord (opMaskF r m) W = opMaskF (runWord r (W.map (xorFin4 m))) m := by
  induction W generalizing r with
  | nil => rfl
  | cons a W ih =>
    rw [runWord, step_opMaskF, ih, List.map_cons, runWord]

theorem runWord_map_xorFin4 (r : MonodromyRecord) (m : Fin 4) (W : List (Fin 4)) :
    runWord r (W.map (xorFin4 m)) = opMaskF (runWord (opMaskF r m) W) m := by
  rw [runWord_opMaskF, opMaskF_involutive]

/-! ### Masks preserve the cofactor conditions -/

theorem nonnegative_opMaskF {r : MonodromyRecord} (hr : r.Nonnegative) (m : Fin 4) :
    (opMaskF r m).Nonnegative := by
  induction hr with
  | zero =>
    have h : opMaskF 0 m = 0 := by
      apply MonodromyRecord.ext; funext y; rw [eval_opMaskF]; rfl
    rw [h]; exact .zero
  | @cons x r' _ ih =>
    have h : opMaskF (unit x + r') m = unit (maskAtom m x) + opMaskF r' m := by
      apply MonodromyRecord.ext; funext y; simp [eval_opMaskF]
    rw [h]
    exact .cons _ ih

theorem rk_opMaskF (r : MonodromyRecord) (m : Fin 4) (i : Fin 3) :
    rk (opMaskF r m) i = rk r i := by
  simp only [rk, eval_opMaskF]
  congr 1
  funext x
  cases x with
  | defect => rfl
  | block j c n => rfl

theorem extra_opMaskF (r : MonodromyRecord) (m : Fin 4) :
    (opMaskF r m).eval extra = r.eval extra := by
  rw [eval_opMaskF]
  congr 1
  funext x
  cases x <;> rfl

/-- Index of the physical test carried to `physTest j` by a mask. -/
def physMap (m : Fin 4) (j : ℕ) : ℕ :=
  if j < 4 then (m.val ^^^ j) % 4
  else if j = 4 ∨ j = 5 then (if maskFlip m 0 then 9 - j else j)
  else if j = 6 ∨ j = 7 then (if maskFlip m 1 then 13 - j else j)
  else if j = 8 ∨ j = 9 then (if maskFlip m 2 then 17 - j else j)
  else j

set_option maxHeartbeats 1000000 in
-- 160 finite cases over the test index, the mask and the sector are checked by `simp`.
theorem physTest_maskAtom_lt {j : ℕ} (hj : j < 4) (m : Fin 4) (x : Atom) :
    physTest j (maskAtom m x) = physTest (physMap m j) x := by
  cases x with
  | defect => interval_cases j <;> fin_cases m <;> decide
  | block i c n =>
    interval_cases j <;> fin_cases m <;> fin_cases i <;> fin_cases c <;>
      simp [physTest, physMap, parabolic, evenSign, heads, rankTest, extra, maskFlip, maskBits,
        flipSector]

set_option maxHeartbeats 1000000 in
-- 36 finite cases over the mask, the mark and the sector, each closed by `omega`.
theorem physTest_maskAtom_ge {j : ℕ} (hj : 4 ≤ j) (m : Fin 4) (x : Atom) :
    physTest j (maskAtom m x) = physTest (physMap m j) x := by
  have hmap : 4 ≤ physMap m j := by
    unfold physMap; split_ifs <;> omega
  have h1 : ¬ j < 4 := by omega
  have h2 : ¬ physMap m j < 4 := by omega
  unfold physTest
  simp only [h1, h2, ↓reduceDIte]
  cases x with
  | defect => rfl
  | block i c n =>
    cases n with
    | succ n => rfl
    | zero =>
      fin_cases m <;> fin_cases i <;> fin_cases c <;>
        simp [physMap, maskFlip, maskBits, flipSector] <;> split_ifs <;> omega

theorem physTest_maskAtom (j : ℕ) (m : Fin 4) (x : Atom) :
    physTest j (maskAtom m x) = physTest (physMap m j) x := by
  by_cases hj : j < 4
  · exact physTest_maskAtom_lt hj m x
  · exact physTest_maskAtom_ge (by omega) m x

theorem physical_opMaskF {r : MonodromyRecord} (hr : physical r) (m : Fin 4) :
    physical (opMaskF r m) := fun j => by
  rw [eval_opMaskF]
  simp only [physTest_maskAtom]
  exact hr _

theorem cofactor_opMaskF {r : MonodromyRecord} (hr : Cofactor r) (m : Fin 4) :
    Cofactor (opMaskF r m) :=
  ⟨nonnegative_opMaskF hr.1 m, fun i => by rw [rk_opMaskF, rk_opMaskF]; exact hr.2.1 i,
    by rw [extra_opMaskF]; exact hr.2.2.1, physical_opMaskF hr.2.2.2 m⟩

/-! ### Ordinary insertions commute with masks -/

theorem series_eval (f : ℕ → MonodromyRecord) (n : ℕ) (y : Test) :
    (series f n).eval y = ∑ j ∈ Finset.range n, (f j).eval y := by
  induction n with
  | zero => simp [series]
  | succ n ih => rw [series, eval_add, ih, Finset.sum_range_succ]

theorem tensor_maskAtom (m : Fin 4) (i c : Fin 3) (k d off : ℕ) (y : Test) :
    (tensor i c k d off).eval (fun z => y (maskAtom m z)) =
      (tensor i (if maskFlip m i then flipSector c else c) k d off).eval y := by
  simp only [tensor, series_eval, eval_unit, maskAtom_block]

theorem ordinaryRay_maskAtom (d : ℕ) (m : Fin 4) (x : Atom) (y : Test) :
    (ordinaryRay d (maskAtom m x)).eval y =
      (ordinaryRay d x).eval (fun z => y (maskAtom m z)) := by
  cases x with
  | defect => simp [ordinaryRay]
  | block i c n =>
    simp only [maskAtom_block, ordinaryRay, tensor_maskAtom]
    congr 2
    rcases Nat.mod_two_eq_zero_or_one d with hd | hd <;>
      fin_cases m <;> fin_cases i <;> fin_cases c <;> simp [maskFlip, maskBits, flipSector, hd]

theorem opOrdinary_opMaskF (r : MonodromyRecord) (d : ℕ) (m : Fin 4) :
    opOrdinary (opMaskF r m) d = opMaskF (opOrdinary r d) m := by
  apply MonodromyRecord.ext
  funext y
  rw [eval_opMaskF (opOrdinary r d)]
  change (opMaskF r m).eval (fun x => (ordinaryRay d x).eval y) = _
  rw [eval_opMaskF]
  change r.eval (fun x => (ordinaryRay d (maskAtom m x)).eval y) =
    r.eval (fun x => (ordinaryRay d x).eval (fun z => y (maskAtom m z)))
  congr 1
  funext x
  exact ordinaryRay_maskAtom d m x y

/-! ### Permutation-free gaps through their normal form -/

/-- A deterministic gap without mark permutations. -/
def PermFree (g : List DetLetter) : Prop := ∀ l ∈ g, ∀ π, l ≠ .perm π

theorem PermFree.tail {l : DetLetter} {g : List DetLetter} (h : PermFree (l :: g)) :
    PermFree g := fun l' hl' => h l' (List.mem_cons_of_mem l hl')

/-- Unreduced conjugated conference word of a permutation-free gap: each `U` contributes the
conference letter conjugated by the masks before it. -/
def gapConfWord : List DetLetter → List (Fin 4)
  | [] => []
  | .mask b₀ b₁ :: g => (gapConfWord g).map (xorFin4 (maskToFin4 b₀ b₁))
  | .perm _ :: g => gapConfWord g
  | .confStep :: g => 0 :: gapConfWord g

/-- Accumulated mask of a permutation-free gap. -/
def gapMask : List DetLetter → Fin 4
  | [] => 0
  | .mask b₀ b₁ :: g => xorFin4 (maskToFin4 b₀ b₁) (gapMask g)
  | .perm _ :: g => gapMask g
  | .confStep :: g => gapMask g

/-- Exact record action of a permutation-free gap: run the conjugated conference word, then apply
the accumulated mask. -/
theorem applyOpenPath_gap_eq {g : List DetLetter} (hg : PermFree g) (r : MonodromyRecord) :
    applyOpenPath r (g.map .det) = opMaskF (runWord r (gapConfWord g)) (gapMask g) := by
  induction g generalizing r with
  | nil => exact (opMaskF_zero r).symm
  | cons l g ih =>
    cases l with
    | mask b₀ b₁ =>
      rw [List.map_cons, applyOpenPath, ih hg.tail]
      change opMaskF (runWord (opMask r b₀ b₁) (gapConfWord g)) (gapMask g) =
        opMaskF (runWord r ((gapConfWord g).map (xorFin4 (maskToFin4 b₀ b₁))))
          (xorFin4 (maskToFin4 b₀ b₁) (gapMask g))
      rw [opMask_eq_opMaskF, runWord_opMaskF, opMaskF_opMaskF]
    | perm π => exact absurd rfl (hg (.perm π) List.mem_cons_self π)
    | confStep =>
      rw [List.map_cons, applyOpenPath, ih hg.tail]
      rfl

private theorem reduceWord_map_injective (f : Fin 4 → Fin 4) (hf : Function.Injective f)
    (w : List (Fin 4)) : (reduceWord w).map f = reduceWord (w.map f) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons, reduceWord, ← ih]
    cases hw : reduceWord w with
    | nil => simp [reduceStep]
    | cons b rest =>
      simp only [List.map_cons, reduceStep]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : f a ≠ f b := fun h => hab (hf h)
        simp [hab, hne]

private theorem reduceWord_idem (w : List (Fin 4)) : reduceWord (reduceWord w) = reduceWord w :=
  reduceWord_eq_of_reduced (reduceWord_reduced w)

/-- The normal form of a permutation-free gap is the reduction of its conjugated word. -/
theorem detNormalForm_of_permFree {g : List DetLetter} (hg : PermFree g) :
    (detNormalForm g).confWord = reduceWord (gapConfWord g) ∧
      (detNormalForm g).mask = gapMask g ∧ (detNormalForm g).perm = 1 := by
  induction g with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons l g ih =>
    obtain ⟨hw, hm, hp⟩ := ih hg.tail
    cases l with
    | mask b₀ b₁ =>
      refine ⟨?_, ?_, ?_⟩
      · change reduceWord ([] ++ (detNormalForm g).confWord.map
            (fun a => xorFin4 (maskToFin4 b₀ b₁) (actConf 1 a))) = _
        simp only [actConf_one, List.nil_append, hw, gapConfWord]
        rw [← reduceWord_map_injective _ (xorFin4_injective' _), reduceWord_idem,
          reduceWord_map_injective _ (xorFin4_injective' _)]
      · change xorFin4 (maskToFin4 b₀ b₁) (actMask 1 (detNormalForm g).mask) = _
        rw [actMask_one, hm]; rfl
      · change 1 * (detNormalForm g).perm = 1
        rw [hp, mul_one]
    | perm π => exact absurd rfl (hg (.perm π) List.mem_cons_self π)
    | confStep =>
      refine ⟨?_, ?_, ?_⟩
      · change reduceWord ([0] ++ (detNormalForm g).confWord.map
            (fun a => xorFin4 0 (actConf 1 a))) = _
        simp only [actConf_one, xorFin4_zero_left, List.map_id', hw, gapConfWord,
          List.singleton_append, reduceWord, reduceWord_idem]
      · change xorFin4 0 (actMask 1 (detNormalForm g).mask) = _
        rw [actMask_one, xorFin4_zero_left, hm]; rfl
      · change 1 * (detNormalForm g).perm = 1
        rw [hp, mul_one]

/-- **Intrinsic run equation (`hrun`):** a permutation-free gap acts on records as the run of its
reduced normal-form conference word followed by its normal-form mask. -/
theorem applyOpenPath_gap_eq_normalForm {g : List DetLetter} (hg : PermFree g)
    (r : MonodromyRecord) :
    applyOpenPath r (g.map .det) =
      opMaskF (runWord r (detNormalForm g).confWord) (detNormalForm g).mask := by
  obtain ⟨hw, hm, -⟩ := detNormalForm_of_permFree hg
  rw [applyOpenPath_gap_eq hg, hw, hm, runWord_reduceWord]

/-! ### Every prefix record of the reduced word is a masked record on the path -/

/-- Prefix records of a reduced word are prefix records of the unreduced word. -/
theorem runWord_take_reduceWord (x : MonodromyRecord) (w : List (Fin 4)) :
    ∀ k ≤ (reduceWord w).length, ∃ k' ≤ w.length,
      runWord x ((reduceWord w).take k) = runWord x (w.take k') := by
  induction w generalizing x with
  | nil => intro k _; exact ⟨0, le_rfl, by simp [reduceWord, runWord]⟩
  | cons a w ih =>
    intro k hk
    rw [reduceWord] at hk ⊢
    have hcons : ∀ k ≤ (reduceWord w).length + 1, ∃ k' ≤ (a :: w).length,
        runWord x ((a :: reduceWord w).take k) = runWord x ((a :: w).take k') := by
      intro k hk
      cases k with
      | zero => exact ⟨0, Nat.zero_le _, rfl⟩
      | succ k =>
        obtain ⟨k', hk', h⟩ := ih (step x a) k (by omega)
        exact ⟨k' + 1, by simp; omega, by simpa [runWord] using h⟩
    cases hw : reduceWord w with
    | nil =>
      simp only [hw, reduceStep] at hk ⊢
      exact hcons k (by simp [hw] at hk ⊢; omega) |>.imp fun k' ⟨h1, h2⟩ => ⟨h1, by
        simpa [hw] using h2⟩
    | cons b rest =>
      simp only [hw, reduceStep] at hk ⊢
      split_ifs at hk ⊢ with hab
      · subst hab
        obtain ⟨k', hk', h⟩ := hcons (k + 2) (by simp [hw] at hk ⊢; omega)
        refine ⟨k', hk', ?_⟩
        rw [← h, hw]
        simp [runWord, conferenceStep_involutive]
      · simpa [hw] using hcons k (by simp [hw] at hk ⊢; omega)

/-- Prefix records of the conjugated word are masked prefix records of the path. -/
theorem runWord_take_gapConfWord {g : List DetLetter} (hg : PermFree g) (r : MonodromyRecord) :
    ∀ k ≤ (gapConfWord g).length, ∃ k' ≤ g.length, ∃ M : Fin 4,
      runWord r ((gapConfWord g).take k) = opMaskF (applyOpenPath r ((g.take k').map .det)) M := by
  induction g generalizing r with
  | nil =>
    intro k _
    exact ⟨0, le_rfl, 0, by simp [gapConfWord, runWord, opMaskF_zero, applyOpenPath]⟩
  | cons l g ih =>
    intro k hk
    cases l with
    | mask b₀ b₁ =>
      simp only [gapConfWord, List.length_map] at hk
      obtain ⟨k', hk', M, h⟩ := ih hg.tail (opMaskF r (maskToFin4 b₀ b₁)) k hk
      refine ⟨k' + 1, by simp; omega, xorFin4 M (maskToFin4 b₀ b₁), ?_⟩
      simp only [gapConfWord, ← List.map_take, runWord_map_xorFin4, h, List.take_succ_cons,
        List.map_cons, applyOpenPath]
      change _ = opMaskF (applyOpenPath (opMask r b₀ b₁) _) _
      rw [opMask_eq_opMaskF, opMaskF_opMaskF]
    | perm π => exact absurd rfl (hg (.perm π) List.mem_cons_self π)
    | confStep =>
      cases k with
      | zero => exact ⟨0, Nat.zero_le _, 0, by simp [runWord, opMaskF_zero, applyOpenPath]⟩
      | succ k =>
        simp only [gapConfWord, List.length_cons] at hk
        obtain ⟨k', hk', M, h⟩ := ih hg.tail (step r 0) k (by omega)
        exact ⟨k' + 1, by simp; omega, M, by
          simpa [gapConfWord, runWord, applyOpenPath, applyOpenLetter, applyDetLetter] using h⟩

/-- **Intrinsic physical chain (`hchain`):** if every record along a permutation-free gap is
physical, the run of the reduced normal-form conference word from any mask of the gap's starting
record is a physical chain. -/
theorem physicalChain_normalForm {g : List DetLetter} (hg : PermFree g) {x : MonodromyRecord}
    (hphys : ∀ k ≤ g.length, physical (applyOpenPath x ((g.take k).map .det))) (N : Fin 4) :
    PhysicalChain (opMaskF x N) ((detNormalForm g).confWord.map (xorFin4 N)) := by
  have hpre : ∀ k ≤ ((detNormalForm g).confWord.map (xorFin4 N)).length,
      physical (runWord (opMaskF x N) (((detNormalForm g).confWord.map (xorFin4 N)).take k)) := by
    intro k hk
    rw [← List.map_take, runWord_opMaskF, List.map_map]
    have hid : xorFin4 N ∘ xorFin4 N = id := funext fun a => xorFin4_cancel_left N a
    rw [hid, List.map_id]
    refine physical_opMaskF ?_ N
    rw [List.length_map] at hk
    obtain ⟨hw, -, -⟩ := detNormalForm_of_permFree hg
    rw [hw] at hk ⊢
    obtain ⟨k₁, hk₁, h₁⟩ := runWord_take_reduceWord x (gapConfWord g) k hk
    obtain ⟨k₂, hk₂, M, h₂⟩ := runWord_take_gapConfWord hg x k₁ hk₁
    rw [h₁, h₂]
    exact physical_opMaskF (hphys k₂ hk₂) M
  generalize hW : (detNormalForm g).confWord.map (xorFin4 N) = W at hpre
  clear hW
  generalize opMaskF x N = y at hpre
  induction W generalizing y with
  | nil => exact hpre 0 le_rfl
  | cons a W ih =>
    refine ⟨hpre 0 (Nat.zero_le _), ih (step y a) fun k hk => ?_⟩
    simpa [runWord] using hpre (k + 1) (by simp; omega)

/-! ### Intrinsic `(3, 2)` predecessor certificates from path data -/

theorem opMaskF_runWord (x : MonodromyRecord) (M : Fin 4) (W : List (Fin 4)) :
    opMaskF (runWord x W) M = runWord (opMaskF x M) (W.map (xorFin4 M)) := by
  rw [runWord_opMaskF, List.map_map]
  have hid : xorFin4 M ∘ xorFin4 M = id := funext fun a => xorFin4_cancel_left M a
  rw [hid, List.map_id]

theorem reducedWord_map_xorFin4 {W : List (Fin 4)} (hW : ReducedWord W) (M : Fin 4) :
    ReducedWord (W.map (xorFin4 M)) := by
  rw [← reduceWord_eq_of_reduced hW, reduceWord_map_injective _ (xorFin4_injective' M)]
  exact reduceWord_reduced _

theorem openCofactorChain_append {r : MonodromyRecord} {w₁ w₂ : OpenPath}
    (h : OpenCofactorChain r (w₁ ++ w₂)) : OpenCofactorChain (applyOpenPath r w₁) w₂ := by
  induction w₁ generalizing r with
  | nil => exact h
  | cons s w₁ ih => exact ih h.2.2

/-- Every record along a deterministic gap of an `OpenCofactorChain` is physical. -/
theorem physical_gap_of_chain {x : MonodromyRecord} {g : List DetLetter} {rest : OpenPath}
    (h : OpenCofactorChain x (g.map .det ++ rest)) :
    ∀ k ≤ g.length, physical (applyOpenPath x ((g.take k).map .det)) := by
  intro k hk
  have hc := cofactor_applyOpenPath_of_openCofactorChain (openCofactorChain_take h k)
  rw [List.take_append_of_le_length (by simpa using hk), ← List.map_take] at hc
  exact hc.2.2.2

/-- **Gap transport along a chain:** after a permutation-free gap of an `OpenCofactorChain`, the
record is the run, from the masked starting record, of the masked reduced normal-form word, and
that run is a physical chain. -/
theorem gap_run_of_chain {x : MonodromyRecord} {g : List DetLetter} {rest : OpenPath}
    (hg : PermFree g) (h : OpenCofactorChain x (g.map .det ++ rest)) :
    let M := (detNormalForm g).mask
    let W := (detNormalForm g).confWord.map (xorFin4 M)
    ReducedWord W ∧ PhysicalChain (opMaskF x M) W ∧
      runWord (opMaskF x M) W = applyOpenPath x (g.map .det) := by
  refine ⟨reducedWord_map_xorFin4 (detNormalForm_reduced g) _,
    physicalChain_normalForm hg (physical_gap_of_chain h) _, ?_⟩
  rw [applyOpenPath_gap_eq_normalForm hg, opMaskF_runWord]

/-- **Intrinsic ordinary predecessor (`hchain`, `hrun` discharged):** for an ordinary insertion
`R_d` followed by a permutation-free gap `g` inside an `OpenCofactorChain`, the record after the
gap carries an ordinary predecessor certificate. The trailing mask of the gap is absorbed into
the predecessor's cofactor. With `requireGap = true` the reduced gap word must be nonempty. -/
theorem precededByOrdinary_of_chain {r : MonodromyRecord} {d : ℕ} {g : List DetLetter}
    {rest : OpenPath} (hchain : OpenCofactorChain r (.ordinary d :: (g.map .det ++ rest)))
    (hd : 2 ≤ d) (hg : PermFree g) (requireGap : Bool)
    (hgap : requireGap = true → (detNormalForm g).confWord ≠ []) :
    PrecededByOrdinary (applyOpenPath r (.ordinary d :: g.map .det)) requireGap := by
  obtain ⟨hred, hphys, hrun⟩ := gap_run_of_chain hg hchain.2.2
  have hord : opOrdinary (opMaskF r (detNormalForm g).mask) d =
      opMaskF (applyOpenLetter r (.ordinary d)) (detNormalForm g).mask :=
    opOrdinary_opMaskF r d _
  refine ⟨opMaskF r (detNormalForm g).mask, d,
    (detNormalForm g).confWord.map (xorFin4 (detNormalForm g).mask),
    cofactor_opMaskF hchain.1 _, hd, fun hr => by simpa using hgap hr, hred, ?_, ?_⟩
  · rw [hord]; exact hphys
  · rw [hord, hrun]; rfl

/-- The mask conjugating the output of a Mellin insertion `E_{a,b}` back to a pure Mellin
action: `d₀` if the second axis is active, and the identity otherwise. -/
def mellinOutputMask (b : ℕ) : Fin 4 := if 0 < b then 2 else 0

/-- The output of a Mellin insertion is a masked single-axis Mellin action on a cofactor. -/
theorem mellin_output_eq {r : MonodromyRecord} {a b : ℕ} {rest : OpenPath}
    (hchain : OpenCofactorChain r (.mellin a b :: rest)) (hab : 0 < a + b) :
    ∃ u e, Cofactor u ∧ 2 ≤ e ∧
      applyOpenLetter r (.mellin a b) = opMaskF (opMellin u e) (mellinOutputMask b) := by
  by_cases hb : 0 < b
  · have hr₁ : Cofactor (if 0 < a then opMellin r (a + 1) else r) := by
      by_cases ha : 0 < a
      · simpa [ha] using hchain.2.1 a b rfl ha hb
      · simpa [ha] using hchain.1
    refine ⟨opMaskF (if 0 < a then opMellin r (a + 1) else r) 2, b + 1,
      cofactor_opMaskF hr₁ 2, by omega, ?_⟩
    simp only [applyOpenLetter, hb, ↓reduceIte, mellinOutputMask]
    rfl
  · have ha : 0 < a := by omega
    refine ⟨r, a + 1, hchain.1, by omega, ?_⟩
    simp only [applyOpenLetter, ha, hb, ↓reduceIte, mellinOutputMask, opMaskF_zero]

/-- The non-stabilizing head condition for a Mellin predecessor followed by a gap `g`: the first
letter of the transported reduced gap word does not stabilize the transported axis. When it
fails, the stabilizer prefix must be stripped (`htrans`), which is not derived here. -/
def MellinHeadCondition (b : ℕ) (g : List DetLetter) : Prop :=
  ∀ a, ((detNormalForm g).confWord.map (xorFin4 (detNormalForm g).mask)).head? = some a →
    oddSign a 1 ≠ sector (maskBits (xorFin4 (mellinOutputMask b) (detNormalForm g).mask)).2

/-- **Intrinsic Mellin predecessor (`hchain`, `hrun`, and `htrans` discharged):** for a Mellin
insertion followed by a permutation-free gap inside an `OpenCofactorChain`, if the transported
gap word starts with a non-stabilizing letter (or is empty), the record after the gap carries a
normalized Mellin predecessor certificate, with empty stabilizer prefix. -/
theorem precededByMellin_of_chain {r : MonodromyRecord} {a b : ℕ} {g : List DetLetter}
    {rest : OpenPath} (hchain : OpenCofactorChain r (.mellin a b :: (g.map .det ++ rest)))
    (hab : 0 < a + b) (hg : PermFree g) (hhead : MellinHeadCondition b g) :
    PrecededByMellin (applyOpenPath r (.mellin a b :: g.map .det)) := by
  obtain ⟨u, e, hu, he, hout⟩ := mellin_output_eq hchain hab
  obtain ⟨hred, hphys, hrun⟩ := gap_run_of_chain hg hchain.2.2
  set M := (detNormalForm g).mask
  set N := xorFin4 (mellinOutputMask b) M
  have hstart : opMaskF (applyOpenLetter r (.mellin a b)) M =
      orient (opMellin u e) 1 (maskBits N).2 (maskBits N).1 := by
    rw [hout, opMaskF_opMaskF]
    rfl
  refine ⟨u, e, 1, (maskBits N).2, (maskBits N).1,
    (detNormalForm g).confWord.map (xorFin4 M), hu, he, hhead, hred, ?_, ?_⟩
  · rw [← hstart]; exact hphys
  · rw [← hstart, hrun]; rfl

/-! ### Mixed-switch exclusion from path data -/

private theorem isOutside_of_reverse {g : List DetLetter} (hg : PermFree g)
    (h : isOutsideMaskPermGap g.reverse) : (detNormalForm g).confWord ≠ [] := by
  have hadj : detPathAdj g = g.reverse := by
    unfold detPathAdj
    congr 1
    conv_rhs => rw [← List.map_id g]
    apply List.map_congr_left
    intro l hl
    cases l with
    | mask b₀ b₁ => rfl
    | perm π => exact absurd rfl (hg (.perm π) hl π)
    | confStep => rfl
  rw [← hadj, isOutsideMaskPermGap_detPathAdj_iff] at h
  exact h

/-- Like-insertion gap condition in a chronological word: two ordinary insertions separated by a
permutation-free gap `g` have a nonempty reduced conference word. -/
theorem confWord_ne_nil_of_chronological {pre post : OpenPath} {d₁ d₂ : ℕ}
    {g : List DetLetter} (hg : PermFree g)
    (hadm : AdmissibleChronological
      (pre ++ .ordinary d₁ :: (g.map .det ++ .ordinary d₂ :: post))) :
    (detNormalForm g).confWord ≠ [] := by
  set mid : OpenPath := .ordinary d₁ :: (g.map .det ++ [.ordinary d₂])
  have hL : pre ++ .ordinary d₁ :: (g.map .det ++ .ordinary d₂ :: post) = pre ++ mid ++ post := by
    simp [mid]
  rw [hL, AdmissibleChronological, List.reverse_append, List.reverse_append,
    ← List.append_assoc] at hadm
  have hmid := admissibleOpenPath_subpath hadm
    ⟨.ordinary d₁, by simp [mid], rfl⟩
  have hchr : AdmissibleChronological mid := hmid
  rw [admissibleChronological_ordinary_gap_ordinary] at hchr
  exact isOutside_of_reverse hg hchr.2.2

/-- **Mixed-switch exclusion after an ordinary predecessor, from path data alone:** in a
chronologically admissible word with a cofactor chain from a simultaneously prepared start, at
the insertion following an ordinary insertion and a permutation-free gap, the coincidence
`opOrdinary v d = opMellin s e` is impossible for every `d, e ≥ 2`, whichever side follows the
path. The `(2, 2)` case uses the preparation, and the `(3, 2)` case derives the predecessor
certificate (`hchain`, `hrun`) from the chain. -/
theorem mixed_switch_impossible_of_ordinary_predecessor {r₀ : MonodromyRecord}
    {pre post : OpenPath} {d₁ : ℕ} {g : List DetLetter} {ins : OpenLetter}
    (hadm : AdmissibleChronological (pre ++ .ordinary d₁ :: (g.map .det ++ ins :: post)))
    (hchain : OpenCofactorChain r₀ (pre ++ .ordinary d₁ :: (g.map .det ++ ins :: post)))
    (hprep : SimultaneouslyPrepared r₀ (pre ++ .ordinary d₁ :: g.map .det))
    (hg : PermFree g)
    {v s : MonodromyRecord} {d e : ℕ} (hv : Cofactor v) (hs : Cofactor s) (hd : 2 ≤ d)
    (he : 2 ≤ e) (heq : opOrdinary v d = opMellin s e)
    (hside : (v = applyOpenPath r₀ (pre ++ .ordinary d₁ :: g.map .det) ∧
        ∃ d₂, ins = .ordinary d₂) ∨
      s = applyOpenPath r₀ (pre ++ .ordinary d₁ :: g.map .det)) :
    False := by
  set X := applyOpenPath r₀ (pre ++ .ordinary d₁ :: g.map .det)
  have hd₁ : 2 ≤ d₁ := (validDegrees_of_chronological hadm).1 d₁ (by simp)
  have hpre := openCofactorChain_append hchain
  have hX : X = applyOpenPath (applyOpenPath r₀ pre) (.ordinary d₁ :: g.map .det) :=
    applyOpenPath_append _ _ _
  have hlen : (pre ++ OpenLetter.ordinary d₁ :: g.map OpenLetter.det).take
      (pre ++ OpenLetter.ordinary d₁ :: g.map OpenLetter.det).length =
        pre ++ OpenLetter.ordinary d₁ :: g.map OpenLetter.det :=
    List.take_length
  refine mixed_switch_impossible_of_simultaneouslyPrepared hprep le_rfl hv hs hd he heq
    (by rw [hlen]; rcases hside with ⟨h, -⟩ | h; exacts [Or.inl h, Or.inr h]) fun _ _ => ?_
  rcases hside with ⟨hvX, d₂, rfl⟩ | hsX
  · have hgap := confWord_ne_nil_of_chronological hg hadm
    refine Or.inl (Or.inl ?_)
    rw [hvX, hX]
    exact precededByOrdinary_of_chain hpre hd₁ hg true fun _ => hgap
  · refine Or.inr (Or.inl ?_)
    rw [hsX, hX]
    exact precededByOrdinary_of_chain hpre hd₁ hg false fun h => by cases h

/-- **Mixed-switch exclusion after a Mellin predecessor, from path data alone:** as above, after
a Mellin insertion and a permutation-free gap whose transported word starts with a
non-stabilizing letter (`MellinHeadCondition`), on either side of the switch. -/
theorem mixed_switch_impossible_of_mellin_predecessor {r₀ : MonodromyRecord}
    {pre post : OpenPath} {a b : ℕ} {g : List DetLetter}
    (hadm : AdmissibleChronological (pre ++ .mellin a b :: (g.map .det ++ post)))
    (hchain : OpenCofactorChain r₀ (pre ++ .mellin a b :: (g.map .det ++ post)))
    (hprep : SimultaneouslyPrepared r₀ (pre ++ .mellin a b :: g.map .det))
    (hg : PermFree g) (hhead : MellinHeadCondition b g)
    {v s : MonodromyRecord} {d e : ℕ} (hv : Cofactor v) (hs : Cofactor s) (hd : 2 ≤ d)
    (he : 2 ≤ e) (heq : opOrdinary v d = opMellin s e)
    (hside : v = applyOpenPath r₀ (pre ++ .mellin a b :: g.map .det) ∨
      s = applyOpenPath r₀ (pre ++ .mellin a b :: g.map .det)) :
    False := by
  have hab : 0 < a + b := (validDegrees_of_chronological hadm).2 a b (by simp)
  have hpre := openCofactorChain_append hchain
  have hX : applyOpenPath r₀ (pre ++ .mellin a b :: g.map .det) =
      applyOpenPath (applyOpenPath r₀ pre) (.mellin a b :: g.map .det) :=
    applyOpenPath_append _ _ _
  have hmel := precededByMellin_of_chain hpre hab hg hhead
  rw [← hX] at hmel
  have hlen : (pre ++ OpenLetter.mellin a b :: g.map OpenLetter.det).take
      (pre ++ OpenLetter.mellin a b :: g.map OpenLetter.det).length =
        pre ++ OpenLetter.mellin a b :: g.map OpenLetter.det :=
    List.take_length
  refine mixed_switch_impossible_of_simultaneouslyPrepared hprep le_rfl hv hs hd he heq
    (by rw [hlen]; exact hside) fun _ _ => ?_
  rcases hside with h | h
  · exact Or.inl (Or.inr (h ▸ hmel))
  · exact Or.inr (Or.inr (h ▸ hmel))

end IntrinsicDescent

/-! ## Part C: the uniform `OpenPath` error interface -/

section TraceInterface

/-- **Combinatorial obligations discharged in the trace bound:** the `412`-cone local obstruction
is refuted unconditionally (`no_localObstruction`), the terminal record differs from the start by
strict defect growth, and the `(2, 2)` and `(3, 2)` switch exclusions are supplied by
`mixed_switch_impossible_of_ordinary_predecessor` and
`mixed_switch_impossible_of_mellin_predecessor`. What remains for the `O(32 ^ L / √q)` bound is
the chronological cofactor chain of the admissible word and the analytic data `D`. -/
theorem openPathNormTrace_bound_of_chain {w : OpenPath} {r₀ : MonodromyRecord}
    (hadm : AdmissibleOpenPath w) (hchain : OpenCofactorChain r₀ w.reverse)
    (D : ArithmeticAppendixAData w r₀) (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) :
    |openPathNormTrace K hq w| ≤
      (8 * D.C_step * (tt r₀ : ℝ) + 4 * D.C_bdry * (tt r₀ : ℝ) +
          2 * D.C_weil * (tt r₀ : ℝ) ^ 2) *
        (32 : ℝ) ^ (wordComplexity w) / Real.sqrt (Fintype.card K : ℝ) :=
  openPathNormTrace_bound_of_arithmetic_data ⟨hadm, hchain⟩ D K hq

/-- Every admissible written word has a cofactor start that is fully prepared along its
chronological column action, and the local obstruction is refuted. -/
theorem exists_prepared_start_and_no_localObstruction {w : OpenPath}
    (hadm : AdmissibleOpenPath w) :
    (∃ r₀ : MonodromyRecord, Cofactor r₀ ∧ FullyPrepared r₀ w.reverse) ∧
      (LocalObstruction → False) :=
  ⟨exists_fullyPrepared_of_admissibleOpenPath hadm, no_localObstruction⟩

end TraceInterface

end Paley.Arithmetic.AppendixAPreparation
