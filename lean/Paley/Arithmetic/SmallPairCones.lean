/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.LocalMonodromyCones
import Paley.Arithmetic.LocalMonodromyAllCases
-- Reuse the evaluation lemmas for linear combinations and physical penalties.
import all Paley.Arithmetic.LocalMonodromyCones

/-!
# The three small dimension pairs in Appendix C

The two inputs to the bare equality have positive extra defects. Each integer separator
charges just one defect. Since both operations multiply defect by dimension, even a match
of the truncated outputs forces both defects to vanish for the three pairs below.

The last explicit length is the cutoff plus eight. The index of a block is its length
minus one, so the first difference starts at index `cut + 7`.
-/

public section

namespace Paley.Arithmetic

open MonodromyRecord

/-- Compare the defect and short blocks exactly, and the count and total length above
the cutoff separately for each mark and sector. -/
@[expose] def SmallPairMatch (d e cut : ℕ) (v s : MonodromyRecord) : Prop :=
  ∀ y : OutputWeights, y.cut = cut →
    (opOrdinary v d).eval y.test = (opMellin s e).eval y.test

/-- The two strict fields of the cone are the two input defects. -/
@[expose] def SmallPairFeasible (d e cut : ℕ) : Prop :=
  ∃ v s : MonodromyRecord, v.Nonnegative ∧ s.Nonnegative ∧ Balanced v ∧ Balanced s ∧
    physical v ∧ physical s ∧ 0 < v.eval extra ∧ 0 < s.eval extra ∧ SmallPairMatch d e cut v s

/-- A positive defect on either side rules out exact agreement. -/
@[expose] def SmallPairNoMatch (d e : ℕ) : Prop :=
  ∀ v s : MonodromyRecord, v.Nonnegative → s.Nonnegative → Balanced v → Balanced s →
    physical v → physical s → (0 < v.eval extra ∨ 0 < s.eval extra) →
    opOrdinary v d ≠ opMellin s e

/-! ## Defect under the two insertions -/

private theorem series_extra (f : ℕ → MonodromyRecord) (n : ℕ)
    (h : ∀ j, (f j).eval extra = 0) : (series f n).eval extra = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [series, eval_add, ih, h, add_zero]

private theorem tensor_extra (i c : Fin 3) (k d o : ℕ) :
    (tensor i c k d o).eval extra = 0 :=
  series_extra _ _ (fun _ => rfl)

private theorem progression_extra (d : ℕ) (w : ℤ) : (progression d w).eval extra = 0 := by
  apply series_extra
  intro j
  generalize w + 4 * j - 2 * ((d : ℤ) - 1) = z
  unfold weightBlock
  split <;> cases z.natAbs <;> rfl

theorem extra_ordinary (r : MonodromyRecord) (d : ℕ) :
    (opOrdinary r d).eval extra = d * r.eval extra := by
  have ray (x : Atom) : (ordinaryRay d x).eval extra = d * extra x := by
    cases x with
    | defect => rfl
    | block => simp only [ordinaryRay, tensor_extra, extra, mul_zero]
  change r.eval (fun x => (ordinaryRay d x).eval extra) = _
  simp_rw [ray]
  simpa only [zero_mul, add_zero] using r.linear extra extra d 0

theorem extra_mellin (r : MonodromyRecord) (e : ℕ) :
    (opMellin r e).eval extra = e * r.eval extra := by
  have ray (x : Atom) : (mellinRay e x).eval extra = e * extra x := by
    simp only [mellinRay, rawMellin, eval_add, eval_scale, eval_unit, progression_extra,
      extra, mul_zero, add_zero]
    cases x with
    | defect => rfl
    | block i c n =>
      by_cases hi : i = 1 <;> by_cases hc : c = 0 <;>
        simp [mellinLocal, hi, hc, tensor_extra, progression_extra, extra]
  change r.eval (fun x => (mellinRay e x).eval extra) = _
  simp_rw [ray]
  simpa only [zero_mul, add_zero] using r.linear extra extra e 0

variable {d e cut : ℕ} {v s : MonodromyRecord}

/-- The defect coordinate survives every cutoff. -/
theorem SmallPairMatch.extra_eq (h : SmallPairMatch d e cut v s) :
    d * v.eval extra = e * s.eval extra := by
  have test : (OutputWeights.mk cut 1 []).test = extra := by
    funext x
    cases x with
    | defect => rfl
    | block => simp [OutputWeights.test, List.getD, extra]
  have eq := h ⟨cut, 1, []⟩ rfl
  rwa [test, extra_ordinary, extra_mellin] at eq

/-- For positive dimensions, exact agreement alone transfers vanishing of the defect
in both directions, even for signed records. -/
theorem extra_eq_zero_iff_of_match (hd : 0 < d) (he : 0 < e)
    (eq : opOrdinary v d = opMellin s e) : v.eval extra = 0 ↔ s.eval extra = 0 := by
  rw [← mul_eq_zero_iff_left (show (d : ℤ) ≠ 0 by omega), ← extra_ordinary, eq, extra_mellin,
    mul_eq_zero_iff_left (by omega)]

/-! ## Columns and the affine tail -/

/-- The ordinary output enters with positive sign, the Mellin output with negative sign.
Only stage zero of the physical tests occurs in a bare equality. -/
@[expose] def smallPairColumn (d e : ℕ) (ordinary : Bool) (w : Weights) (y : Test) : Test :=
  let input := fun x => baseTest w x + penalty (w.guards.getD 0 []) x
  if ordinary then fun x => input x + (ordinaryRay d x).eval y
  else fun x => input x - (mellinRay e x).eval y

/-- For larger dimensions extend the finite check as far as the shifts require. -/
@[expose] def smallPairBound (d e cut : ℕ) := cut + max 7 (max (d - 1) (shift e))

variable {y : Test}

theorem smallPairColumn_tail (ordinary : Bool) (w : Weights) (hy : Tail cut y) :
    Tail (smallPairBound d e cut) (smallPairColumn d e ordinary w y) := by
  have h : Tail (smallPairBound d e cut) (baseTest w) :=
    ((((tail_rank _).sub (tail_rank _)).mul _).add
      (((tail_rank _).sub (tail_rank _)).mul _)).sub (tail_extra.mul _)
  have p := h.add ((tail_penalty (w.guards.getD 0 [])).mono (by unfold smallPairBound; omega))
  cases ordinary
  · exact p.sub ((hy.mellin e).mono (by unfold smallPairBound; omega))
  · exact p.add ((hy.ordinary d).mono (by unfold smallPairBound; omega))

/-- For every test of the truncated output, the first difference is constant from length
`cut + 8` onward in the small dimension range. -/
theorem smallPairColumn_affine_tail (hd : d ≤ 8) (he : e ≤ 4) (ordinary : Bool) (w : Weights)
    (hy : Tail cut y) (i c : Fin 3) (k : ℕ) (hk : cut + 8 ≤ k) :
    let col := fun n => smallPairColumn d e ordinary w y (.block i c (n - 1))
    col (k + 1) - col k = col (cut + 9) - col (cut + 8) := by
  have h := smallPairColumn_tail (d := d) (e := e) ordinary w hy
  have b : smallPairBound d e cut = cut + 7 := by unfold smallPairBound shift; omega
  rw [b] at h
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    refine Eq.trans ?_ ih
    have a := h i c (k - 1) (by omega)
    simp only [Flat, show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] at a
    exact a

/-- The nonpositive strict and physical coefficients are stored as natural magnitudes
in `Weights`. The output equality uses the same dual on both sides. -/
structure SmallPairCert (d e : ℕ) where
  v : Weights
  s : Weights
  out : OutputWeights

namespace SmallPairCert

@[expose] def check (t : SmallPairCert d e) : Bool :=
  decide (0 < t.v.strict + t.s.strict) &&
    checkTest (smallPairColumn d e true t.v t.out.test) (smallPairBound d e t.out.cut) &&
    checkTest (smallPairColumn d e false t.s t.out.test) (smallPairBound d e t.out.cut)

variable {t : SmallPairCert d e}

/-- Nonnegativity on every block and on the separate defect ray on both sides. -/
theorem columns_nonneg (h : t.check = true) (x : Atom) :
    0 ≤ smallPairColumn d e true t.v t.out.test x ∧
    0 ≤ smallPairColumn d e false t.s t.out.test x := by
  simp only [check, Bool.and_eq_true] at h
  exact ⟨checkTest_sound (smallPairColumn_tail true _ t.out.tail) h.1.2 x,
    checkTest_sound (smallPairColumn_tail false _ t.out.tail) h.2 x⟩

/-- The Farkas inequality before imposing balance and the physical tests. Keeping the
rank and penalty terms visible allows each witness to use just the fields it needs. -/
theorem weighted_le (h : t.check = true) (hv : v.Nonnegative) (hs : s.Nonnegative)
    (eq : (opOrdinary v d).eval t.out.test = (opMellin s e).eval t.out.test) :
    v.eval extra * t.v.strict + s.eval extra * t.s.strict ≤
      (rk v 1 - rk v 0) * t.v.r₁ + (rk v 2 - rk v 0) * t.v.r₂ +
        v.eval (penalty (t.v.guards.getD 0 [])) +
      ((rk s 1 - rk s 0) * t.s.r₁ + (rk s 2 - rk s 0) * t.s.r₂ +
        s.eval (penalty (t.s.guards.getD 0 []))) := by
  have a := eval_nonneg hv (fun x => (columns_nonneg h x).1)
  have b := eval_nonneg hs (fun x => (columns_nonneg h x).2)
  simp only [smallPairColumn, ite_true, Bool.false_eq_true, ite_false, baseTest, plus_eval,
    minus_eval, mul_eval] at a b
  unfold rk
  change v.eval (fun x => (ordinaryRay d x).eval t.out.test) =
    s.eval (fun x => (mellinRay e x).eval t.out.test) at eq
  omega

/-- A checked separator excludes feasibility at its own cutoff. No equality of the
individual long blocks or of the two input defects is used. -/
theorem sound (h : t.check = true) : ¬ SmallPairFeasible d e t.out.cut := by
  rintro ⟨v, s, hv, hs, bv, bs, pv, ps, ev, es, eq⟩
  have a := weighted_le h hv hs (eq t.out rfl)
  rw [bv 1, bv 2, bs 1, bs 2] at a
  simp only [sub_self, zero_mul, zero_add] at a
  have b := a.trans (add_nonpos (penalty_nonpos v pv _) (penalty_nonpos s ps _))
  have lower (z : ℤ) (hz : 0 < z) (n : ℕ) : (n : ℤ) ≤ z * n := by
    simpa only [zero_add, one_mul] using mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt hz)
      (Int.natCast_nonneg n)
  have c := (add_le_add (lower _ ev t.v.strict) (lower _ es t.s.strict)).trans b
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

end SmallPairCert

/-! ## Integer witnesses from `small.json`

Each output row lists the count and mass coefficients, then the coefficients at lengths
one through the cutoff. The key `(3, 0, 1)` in the output is the separate defect coordinate.
-/

@[expose] def smallPair33 : SmallPairCert 3 3 :=
  ⟨⟨0, 0, 0, [], [], []⟩, ⟨72, 78, 18, [], [], []⟩,
    ⟨2, 0, [[], [0, 0, 0, 20], [0, 0, 0, 20],
      [9, 0, -18, 6], [], [],
      [], [0, 0, 6, 12], [0, 0, 6, 12]]⟩⟩

@[expose] def smallPair42 : SmallPairCert 4 2 :=
  ⟨⟨0, -104, 20, [[(1, 84)]], [], []⟩, ⟨126, 168, 32, [], [], []⟩,
    ⟨4, 21, [[0, 9, -91, -54, -101, -84], [0, 0, 21, 42, 63, 84], [0, 0, -63, 42, 63, 84],
      [-84, 47, -37, 10, 57, 104], [0, 26, -226, 52, 246, 20], [0, 26, -58, 0, 246, 156],
      [0, 0, -156, -40, -8, -104], [0, 0, 16, 32, 48, 64], [0, 0, 16, 32, 48, 64]]⟩⟩

@[expose] def smallPair23 : SmallPairCert 2 3 :=
  ⟨⟨16, 6, 4, [], [], []⟩, ⟨0, 30, 0, [], [], []⟩,
    ⟨2, 8, [[0, 5, 5, 10], [0, 5, 5, 14], [0, 5, 5, 14],
      [-3, 0, -9, -6], [0, 0, -12], [0, 0, -12],
      [0, -2, -2, -4], [], []]⟩⟩

theorem smallPair33_verified : smallPair33.check = true := by decide +kernel

theorem smallPair42_verified : smallPair42.check = true := by decide +kernel

theorem smallPair23_verified : smallPair23.check = true := by decide +kernel

/-- The three infeasible cones, in witness order with their respective cutoffs. -/
theorem smallPairs_infeasible :
    ¬ SmallPairFeasible 3 3 2 ∧ ¬ SmallPairFeasible 4 2 4 ∧ ¬ SmallPairFeasible 2 3 2 :=
  ⟨SmallPairCert.sound smallPair33_verified, SmallPairCert.sound smallPair42_verified,
    SmallPairCert.sound smallPair23_verified⟩

private theorem extra_nonneg {r : MonodromyRecord} (hr : r.Nonnegative) : 0 ≤ r.eval extra :=
  eval_nonneg hr (by intro x; cases x <;> simp [extra])

/-- The first separator gives `72 * E_S ≤ 0` using balance only on the Mellin side. -/
theorem smallPair33_defects_eq_zero (hv : v.Nonnegative) (hs : s.Nonnegative) (bs : Balanced s)
    (eq : SmallPairMatch 3 3 2 v s) : v.eval extra = 0 ∧ s.eval extra = 0 := by
  have a := SmallPairCert.weighted_le smallPair33_verified hv hs (eq smallPair33.out rfl)
  simp [smallPair33, penalty, zero_eval, bs 1, bs 2] at a
  have b := eq.extra_eq
  have c := extra_nonneg hs
  omega

/-- The second separator uses just the physical inequality at index one on the ordinary
side. Its defect coefficient is `-126` on the Mellin side. -/
theorem smallPair42_defects_eq_zero (hv : v.Nonnegative) (hs : s.Nonnegative) (bv : Balanced v)
    (bs : Balanced s) (pv : 0 ≤ v.eval (physTest 1)) (eq : SmallPairMatch 4 2 4 v s) :
    v.eval extra = 0 ∧ s.eval extra = 0 := by
  have a := SmallPairCert.weighted_le smallPair42_verified hv hs (eq smallPair42.out rfl)
  simp [smallPair42, bv 1, bv 2, bs 1, bs 2] at a
  simp only [penalty, minus_eval, mul_eval, zero_eval] at a
  have b := eq.extra_eq
  have c := extra_nonneg hs
  omega

/-- The third gives `16 * E_V ≤ 0`. Only the first rank equality on the Mellin side occurs. -/
theorem smallPair23_defects_eq_zero (hv : v.Nonnegative) (hs : s.Nonnegative) (bv : Balanced v)
    (bs : rk s 1 = rk s 0) (eq : SmallPairMatch 2 3 2 v s) :
    v.eval extra = 0 ∧ s.eval extra = 0 := by
  have a := SmallPairCert.weighted_le smallPair23_verified hv hs (eq smallPair23.out rfl)
  simp [smallPair23, penalty, zero_eval, bv 1, bv 2, bs] at a
  have b := eq.extra_eq
  have c := extra_nonneg hv
  omega

/-! ## Exact matches and the combined exclusion -/

/-- The three dimension pairs for which the bare equality is tested in Appendix C. -/
@[expose] def smallPairs : List (ℕ × ℕ) := [(3, 3), (4, 2), (2, 3)]

/-- Exact agreement transfers balance from the Mellin side and forces both defects
to vanish. The only physical inequality used occurs when `d = 4`. -/
theorem smallPairs_defects_eq_zero (hp : (d, e) ∈ smallPairs)
    (hv : v.Nonnegative) (hs : s.Nonnegative) (bs : Balanced s)
    (pv : d = 4 → 0 ≤ v.eval (physTest 1)) (eq : opOrdinary v d = opMellin s e) :
    v.eval extra = 0 ∧ s.eval extra = 0 := by
  have bv (hd : (d : ℤ) ≠ 0) : Balanced v := by
    intro i
    apply mul_left_cancel₀ hd
    rw [← rk_ordinary, ← rk_ordinary, eq, balanced_mellin s bs e i]
  have h (cut : ℕ) : SmallPairMatch d e cut v s := fun _ _ => by rw [eq]
  simp only [smallPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact smallPair33_defects_eq_zero hv hs bs (h 2)
  · exact smallPair42_defects_eq_zero hv hs (bv (by decide)) bs (pv rfl) (h 4)
  · exact smallPair23_defects_eq_zero hv hs (bv (by decide)) (bs 1) (h 2)

theorem smallPairs_no_match (d e : ℕ) (hp : (d, e) ∈ smallPairs) : SmallPairNoMatch d e := by
  intro v s hv hs _ bs pv _ pos eq
  obtain ⟨ev, es⟩ := smallPairs_defects_eq_zero hp hv hs bs (fun _ => pv 1) eq
  omega

/-- All 409 descent cases and the three separate dimension pairs in Appendix C. -/
theorem appendixCases_and_smallPairs_no_match :
    appendixCases.length = 409 ∧ smallPairs.length = 3 ∧
    (∀ q ∈ appendixCases, ∀ v s : MonodromyRecord,
      Input (branch true q) v → Input (branch false q) s →
      (branch true q).output v + (branch false q).output s ≠ 0) ∧
    (∀ d e, (d, e) ∈ smallPairs → SmallPairNoMatch d e) :=
  ⟨appendixCases_count, rfl, appendixCases_no_match, smallPairs_no_match⟩

end Paley.Arithmetic
