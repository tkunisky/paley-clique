/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.LocalMonodromyCones
import Paley.Arithmetic.LocalMonodromyAllCases
import Paley.Arithmetic.SmallPairCones
import all Paley.Arithmetic.LocalMonodromyCones
import Mathlib.Tactic.Linarith

/-!
# Dimension restriction and descent at a change of category

The dimension filter uses the number and total length of the endpoint blocks.
For descent, `opTransport` changes coordinates and `opConference` acts by a letter
of the deterministic word. The word in a cone label runs backwards from the switch.
-/

public section

namespace Paley.Arithmetic

open MonodromyRecord Finset

variable {v s r u : MonodromyRecord} {d e : ℕ}

private theorem eval_le {f g : Test} (hr : r.Nonnegative) (h : ∀ x, f x ≤ g x) :
    r.eval f ≤ r.eval g := by
  induction hr with
  | zero => exact le_rfl
  | cons x _ ih => exact add_le_add (h x) ih

private theorem eval_series (f : ℕ → MonodromyRecord) (n : ℕ) (y : Test) :
    (series f n).eval y = ∑ j ∈ range n, (f j).eval y := by
  induction n with
  | zero => simp [series]
  | succ n ih => rw [series, eval_add, ih, sum_range_succ]

private theorem tensor_const (i c : Fin 3) (k d o : ℕ) (f : Test) (z : ℤ)
    (h : ∀ n, f (.block i c n) = z) :
    (tensor i c k d o).eval f = min k d * z := by
  simp [tensor, eval_series, h]

private theorem tensor_heads (m c : Fin 3) (k d o : ℕ) (i b : Fin 3) :
    (tensor m c k d o).eval (heads i b) =
      if m = i ∧ c = b then (↑(min k d) : ℤ) else (0 : ℤ) := by
  rw [tensor_const _ _ _ _ _ _ (if m = i ∧ c = b then 1 else 0) (fun _ => rfl)]
  split <;> simp

private theorem rank_nonneg (hr : r.Nonnegative) (i : Fin 3) : 0 ≤ rk r i := by
  apply eval_nonneg hr
  rintro (_ | ⟨m, c, n⟩)
  · exact le_rfl
  · simp only [rankTest]; split <;> omega

private theorem physical_even (hp : physical r) (a : Fin 4) :
    0 ≤ r.eval (parabolic (evenSign a)) := by
  simpa only [physTest, dite_eq_left a.isLt] using hp a.val

/-! ## Ordinary heads -/

private theorem ordinary_heads (hv : v.Nonnegative) (i c : Fin 3) (d : ℕ) :
    0 ≤ head (opOrdinary v d) i c := by
  apply eval_nonneg hv
  rintro (_ | ⟨m, b, n⟩)
  · simp [ordinaryRay, heads]
  · rw [ordinaryRay, tensor_heads]
    split <;> omega

private theorem ordinary_head_count (hv : v.Nonnegative) (i : Fin 3) (d : ℕ) :
    head (opOrdinary v d) i 0 + head (opOrdinary v d) i 1 ≤ rk v i := by
  unfold head opOrdinary rk
  simp only [MonodromyRecord.bind]
  rw [← plus_eval]
  apply eval_le hv
  rintro (_ | ⟨m, b, n⟩)
  · simp [ordinaryRay, rankTest, heads]
  · simp only [ordinaryRay, tensor_heads, rankTest]
    split_ifs <;> omega

/-- Each block contributes at most its length in heads. -/
theorem ordinary_head_pair_le (hv : v.Nonnegative) (bv : Balanced v) (d : ℕ) (i : Fin 3) :
    d * (head (opOrdinary v d) i 0 + head (opOrdinary v d) i 1) ≤
      rk (opOrdinary v d) 0 := by
  rw [rk_ordinary, ← bv i]
  exact mul_le_mul_of_nonneg_left (ordinary_head_count hv i d) (Int.natCast_nonneg _)

private theorem ordinary_head_le (hv : v.Nonnegative) (bv : Balanced v) (d : ℕ)
    (i : Fin 3) : d * head (opOrdinary v d) i 0 ≤ rk (opOrdinary v d) 0 :=
  (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (ordinary_heads hv i 1 d))
    (Int.natCast_nonneg _)).trans (ordinary_head_pair_le hv bv d i)

theorem ordinary_far_end_bound (hv : v.Nonnegative) (bv : Balanced v) (hd : 4 ≤ d)
    (i : Fin 3) :
    4 * (head (opOrdinary v d) i 0 + head (opOrdinary v d) i 1) ≤ rk (opOrdinary v d) 0 :=
  (mul_le_mul_of_nonneg_right (show (4 : ℤ) ≤ d by omega)
    (add_nonneg (ordinary_heads hv i 0 d) (ordinary_heads hv i 1 d))).trans
      (ordinary_head_pair_le hv bv d i)

/-- Dimension at the trivial central character. -/
@[expose] def D' (r : MonodromyRecord) : ℤ := tt r - head r 1 0

theorem ordinary_dim_lt (hv : v.Nonnegative) (bv : Balanced v) (hd : 1 ≤ d)
    (hp : 0 < (opOrdinary v d).eval extra) :
    ((d : ℤ) - 1) * rk (opOrdinary v d) 0 < d * D' (opOrdinary v d) := by
  unfold D' tt
  linarith only [ordinary_head_le hv bv d 1, mul_pos (show (0 : ℤ) < d by omega) hp]

/-! ## Endpoint progressions -/

/-- Pair the outer two weights and recurse on the inner progression.
The correction is one for odd lengths and zero for even lengths. -/
theorem progression_abs_bound (e : ℕ) (w : ℤ) :
    (e : ℤ) ^ 2 - (e % 2 : ℕ) ≤ ∑ j ∈ range e, |w + 4 * j - 2 * ((e : ℤ) - 1)| := by
  induction e using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more e ih _ =>
    rw [sum_range_succ, sum_range_succ', Nat.add_mod_right]
    have mid (j : ℕ) :
        w + 4 * ↑(j + 1) - 2 * (↑(e + 2) - 1) = w + 4 * j - 2 * ((e : ℤ) - 1) := by
      push_cast
      ring
    simp_rw [mid]
    simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_zero]
    have h := le_abs_self (w + 4 * e - 2 * (e - 1))
    have g := neg_le_abs (w + 4 * 0 - 2 * (e + 2 - 1))
    linarith only [h, g, ih]

private def endpoints (c : Fin 3) : Test := fun x => heads 0 c x + heads 2 c x

private def mass : Test := fun x => rankTest 0 x + rankTest 2 x

private theorem weight_count (w : ℤ) :
    (weightBlock w).eval (endpoints 0) = if w = 0 then 0 else 1 := by
  unfold weightBlock
  split <;> cases h : w.natAbs <;> simp [shorten, endpoints, heads] <;> omega

private theorem weight_mass (w : ℤ) : (weightBlock w).eval mass = |w| := by
  rw [← Int.natCast_natAbs]
  unfold weightBlock
  split <;> cases h : w.natAbs <;> simp [shorten, mass, rankTest]

private theorem progression_count (e : ℕ) (w : ℤ) :
    (e : ℤ) - 1 ≤ (progression e w).eval (endpoints 0) ∧
      (progression e w).eval (endpoints 0) ≤ e := by
  let f (j : ℕ) : ℤ := w + 4 * j - 2 * ((e : ℤ) - 1)
  have aux (n : ℕ) :
      (n : ℤ) - 1 ≤ ∑ j ∈ range n, (if f j = 0 then (0 : ℤ) else 1) ∧
      (∑ j ∈ range n, (if f j = 0 then (0 : ℤ) else 1)) ≤ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      by_cases hz : f n = 0
      · have h (j : ℕ) (hj : j ∈ range n) :
            (if f j = 0 then (0 : ℤ) else 1) = 1 := by
          rw [mem_range] at hj
          unfold f at hz ⊢
          split <;> omega
        rw [sum_congr rfl h, ite_eq_left hz]
        simp
      · rw [ite_eq_right hz]
        omega
  simp only [progression, eval_series, weight_count]
  exact aux e

private theorem progression_mass (e : ℕ) (w : ℤ) :
    (e : ℤ) ^ 2 - (e % 2 : ℕ) ≤ (progression e w).eval mass := by
  simp only [progression, eval_series, weight_mass]
  exact progression_abs_bound e w

private theorem progression_vanish (e : ℕ) (w : ℤ) (y : Test)
    (h₀ : ∀ n, y (.block 0 0 n) = 0) (h₂ : ∀ n, y (.block 2 0 n) = 0) :
    (progression e w).eval y = 0 := by
  rw [progression, eval_series]
  apply sum_eq_zero
  intro j _
  generalize w + 4 * j - 2 * ((e : ℤ) - 1) = z
  unfold weightBlock
  split <;> cases z.natAbs <;> simp [shorten, h₀, h₂]

/-! ## Passing from progressions to Mellin records -/

private theorem mellin_eval (r : MonodromyRecord) (e : ℕ) (y : Test)
    (hy : y (.block 1 0 0) = 0) :
    (opMellin r e).eval y = r.eval (fun x => (mellinLocal e x).eval y) +
      r.eval (parabolic (evenSign 0)) * (progression e 0).eval y := by
  simp only [opMellin, MonodromyRecord.bind, mellinRay, rawMellin, eval_add, eval_scale,
    eval_unit, hy, mul_zero, add_zero]
  rw [plus_eval, mul_eval]

private theorem endpoints_eval (r : MonodromyRecord) (c : Fin 3) :
    r.eval (endpoints c) = head r 0 c + head r 2 c := plus_eval _ _ _

/-- Zero weights disappear. At most one term of the progression can disappear. -/
theorem progression_head_bounds (e : ℕ) (w : ℤ) :
    (e : ℤ) - 1 ≤ head (progression e w) 0 0 + head (progression e w) 2 0 ∧
      head (progression e w) 0 0 + head (progression e w) 2 0 ≤ e := by
  rw [← endpoints_eval]
  exact progression_count e w

private theorem dim_split (r : MonodromyRecord) :
    D' r = r.eval (endpoints 0) + r.eval (parabolic (evenSign 0)) := by
  rw [endpoints_eval, eval_parabolic]
  change tt r - head r 1 0 = _ + (tt r - (head r 0 0 + head r 1 0 + head r 2 0))
  omega

private theorem dim_nonneg (hr : r.Nonnegative) (hp : physical r) : 0 ≤ D' r := by
  rw [dim_split]
  refine add_nonneg (eval_nonneg hr ?_) (physical_even hp 0)
  rintro (_ | ⟨m, c, n⟩)
  · exact le_rfl
  · simp only [endpoints, heads]; split_ifs <;> omega

private theorem mellin_lower (hr : r.Nonnegative) (hp : physical r) (e : ℕ)
    (y : Test) (z : ℤ) (hy : ∀ x, 0 ≤ y x) (hc : ∀ c n, y (.block 1 c n) = 0)
    (hw : ∀ w, z ≤ (progression e w).eval y) :
    z * D' r ≤ (opMellin r e).eval y := by
  rw [mellin_eval r e y (hc 0 0), dim_split, mul_comm, add_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (hw 0) (physical_even hp 0))
  rw [← mul_eval]
  apply eval_le hr
  rintro (_ | ⟨m, c, n⟩)
  · simpa [endpoints, heads, mellinLocal] using
      mul_nonneg (Int.natCast_nonneg e) (hy .defect)
  · by_cases hm : m = 1
    · subst m
      simp [mellinLocal, tensor_const _ _ _ _ _ y 0 (hc _), endpoints, heads]
    by_cases h : c = 0
    · subst c
      have he : endpoints 0 (.block m 0 n) = 1 := by
        fin_cases m <;> first | rfl | contradiction
      rw [he, one_mul, mellinLocal, ite_eq_right hm, ite_eq_left rfl]
      exact hw _
    · simpa [mellinLocal, hm, h, endpoints, heads] using
        mul_nonneg (Int.natCast_nonneg e) (hy (.block m c n))

theorem mellin_endpoint_lower (hr : r.Nonnegative) (hp : physical r) (e : ℕ) :
    ((e : ℤ) - 1) * D' r ≤ head (opMellin r e) 0 0 + head (opMellin r e) 2 0 := by
  rw [← endpoints_eval]
  refine mellin_lower hr hp e _ _ ?_ (fun _ _ => rfl) (fun w => (progression_count e w).1)
  rintro (_ | ⟨m, c, n⟩)
  · exact le_rfl
  · simp only [endpoints, heads]; split_ifs <;> omega

theorem mellin_rank_lower (hr : r.Nonnegative) (br : Balanced r) (hp : physical r) (e : ℕ) :
    ((e : ℤ) ^ 2 - (e % 2 : ℕ)) * D' r ≤ 2 * rk (opMellin r e) 0 := by
  have h : (opMellin r e).eval mass = 2 * rk (opMellin r e) 0 := by
    unfold mass
    rw [plus_eval, two_mul]
    exact congrArg (rk (opMellin r e) 0 + ·) (balanced_mellin r br e 2)
  rw [← h]
  refine mellin_lower hr hp e _ _ ?_ (fun _ _ => rfl) (progression_mass e)
  rintro (_ | ⟨m, c, n⟩)
  · exact le_rfl
  · simp only [mass, rankTest]; split_ifs <;> omega

private def central : Test := fun x => rankTest 1 x - heads 1 0 x

private theorem central_eval (r : MonodromyRecord) :
    r.eval central = rk r 1 - head r 1 0 := minus_eval _ _ _

private theorem tensor_central (c : Fin 3) (k e : ℕ) :
    (tensor 1 c k e (if c = 0 then 1 else 0)).eval central = e * (k : ℤ) := by
  let b := k - e + (e - k)
  have h (j : ℕ) :
      central (.block 1 c (b + 2 * j + if c = 0 then 1 else 0)) =
        rankTest 1 (.block 1 c (b + 2 * j + 0)) := by
    by_cases hc : c = 0 <;> simp [central, rankTest, heads, hc]
  have a := series_rank 1 1 c b (min k e)
  simp only [rk, eval_series, eval_unit, ite_true] at a
  unfold tensor
  dsimp only [b] at h a
  simp only [eval_series, eval_unit, h]
  rw [a]
  rcases le_total k e with l | l
  · rw [min_eq_left l, Nat.sub_eq_zero_of_le l, zero_add, Nat.cast_sub l]
    ring
  · rw [min_eq_right l, Nat.sub_eq_zero_of_le l, add_zero, Nat.cast_sub l]
    ring

private theorem mellin_central (e : ℕ) (x : Atom) :
    (mellinLocal e x).eval central = central x * e := by
  cases x with
  | defect => simp [mellinLocal, central, rankTest, heads]
  | block m c n =>
    by_cases hm : m = 1
    · subst m
      rw [mellinLocal, ite_eq_left rfl]
      simp only [tensor_central]
      by_cases h : c = 0 <;> simp [central, rankTest, heads, h] <;> ring
    have hz (w : ℤ) := progression_vanish e w central (fun _ => rfl) (fun _ => rfl)
    by_cases h : c = 0 <;> simp only [mellinLocal, ite_eq_right hm, h, ite_true, hz] <;>
      simp [central, rankTest, heads, hm, h]

theorem mellin_dim (br : Balanced r) (e : ℕ) : D' (opMellin r e) = e * D' r := by
  have h := mellin_eval r e central rfl
  simp only [mellin_central, mul_eval,
    progression_vanish e 0 central (fun _ => rfl) (fun _ => rfl), mul_zero, add_zero] at h
  simp only [central_eval, br 1, balanced_mellin r br e 1] at h
  unfold D' tt
  rw [extra_mellin]
  linarith only [h]

/-- At length four the parity correction vanishes. Above four the quadratic bound
absorbs the correction. -/
theorem mellin_rank_lower_four (hr : r.Nonnegative) (br : Balanced r) (hp : physical r)
    (he : 4 ≤ e) : 2 * D' (opMellin r e) ≤ rk (opMellin r e) 0 := by
  have a : 4 * (e : ℤ) ≤ (e : ℤ) ^ 2 - (e % 2 : ℕ) := by
    rcases he.eq_or_lt with h | h
    · subst e; decide
    have l : (5 : ℤ) ≤ e := by omega
    nlinarith only [l, show ((e % 2 : ℕ) : ℤ) ≤ 1 by omega]
  rw [mellin_dim br]
  linarith only [mellin_rank_lower hr br hp e, mul_le_mul_of_nonneg_right a (dim_nonneg hr hp)]

/-- The analytic part of the dimension restriction in Theorem 13.1. -/
theorem dimension_pair_filter (hv : v.Nonnegative) (hs : s.Nonnegative)
    (bv : Balanced v) (bs : Balanced s) (_pv : physical v) (ps : physical s)
    (pos : 0 < v.eval extra ∨ 0 < s.eval extra) (hd : 2 ≤ d) (he : 2 ≤ e)
    (eq : opOrdinary v d = opMellin s e) :
    (d, e) = (2, 2) ∨ (d, e) = (3, 2) ∨ (d, e) = (4, 2) ∨
      (d, e) = (2, 3) ∨ (d, e) = (3, 3) := by
  have hpos : 0 < (opOrdinary v d).eval extra := by
    rcases pos with h | h
    · rw [extra_ordinary]; exact mul_pos (by omega) h
    · rw [eq, extra_mellin]; exact mul_pos (by omega) h
  have strict := ordinary_dim_lt hv bv (by omega : 1 ≤ d) hpos
  have rn : 0 ≤ rk (opOrdinary v d) 0 := by
    rw [rk_ordinary]
    exact mul_nonneg (Int.natCast_nonneg _) (rank_nonneg hv _)
  have small : e < 4 := by
    by_contra! h
    have a := mellin_rank_lower_four hs bs ps h
    rw [← eq] at a
    linarith only [strict, mul_le_mul_of_nonneg_left a (Int.natCast_nonneg d),
      mul_nonneg (show 0 ≤ (d : ℤ) - 2 by omega) rn]
  have prod : ((d : ℤ) - 1) * ((e : ℤ) - 1) < 2 * e := by
    have a := mellin_endpoint_lower hs ps e
    have b := add_le_add (ordinary_head_le hv bv d 0) (ordinary_head_le hv bv d 2)
    rw [eq, mellin_dim bs] at strict
    rw [eq, ← mul_add] at b
    rw [eq] at rn
    by_contra! h
    linarith only [mul_le_mul_of_nonneg_right h rn,
      mul_lt_mul_of_pos_right strict (show 0 < (e : ℤ) - 1 by omega),
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left a
        (Int.natCast_nonneg d)).trans b) (Int.natCast_nonneg e)]
  simp only [Prod.mk.injEq]
  rcases show e = 2 ∨ e = 3 by omega with rfl | rfl <;> norm_num at prod <;> omega

/-- Applying the three integer separators leaves only the two dimensions in the switch. -/
theorem dimension_pair_reduction (hv : v.Nonnegative) (hs : s.Nonnegative)
    (bv : Balanced v) (bs : Balanced s) (pv : physical v) (ps : physical s)
    (pos : 0 < v.eval extra ∨ 0 < s.eval extra) (hd : 2 ≤ d) (he : 2 ≤ e)
    (eq : opOrdinary v d = opMellin s e) :
    (d, e) = (2, 2) ∨ (d, e) = (3, 2) := by
  rcases dimension_pair_filter hv hs bv bs pv ps pos hd he eq with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  exfalso
  apply smallPairs_no_match d e _ v s hv hs bv bs pv ps pos eq
  simp only [smallPairs, List.mem_cons, List.not_mem_nil, or_false]
  rcases h with a | a | a
  · exact .inr (.inl a)
  · exact .inr (.inr a)
  · exact .inl a

/-! ## Deterministic transport -/

/-- The first component of the conference operation acts by one deterministic letter. -/
@[expose] def step (r : MonodromyRecord) (a : Fin 4) := (opConference r a).1

/-- The change in total dimension equals the gain recorded by the conference operation. -/
@[expose] def transportGain (r : MonodromyRecord) (a : Fin 4) : ℤ :=
  tt (step r a) - tt r

private theorem odd_binary (a : Fin 4) (i : Fin 3) :
    oddSign a i = 0 ∨ oddSign a i = 1 := by unfold oddSign; split <;> simp

theorem transportGain_eq_conference (r : MonodromyRecord) (a : Fin 4) :
    transportGain r a = (opConference r a).2 := by
  have h : (step r a).eval extra = r.eval extra := by
    change r.eval (fun x => (conferenceRay a x).eval extra) = _
    congr 1
    funext x
    cases x with
    | defect => rfl
    | block m c n =>
      simp only [conferenceRay, eval_add, eval_scale, eval_unit, extra, mul_zero, add_zero]
      cases n <;> simp only [move] <;> split_ifs <;> rfl
  unfold transportGain tt
  rw [h, step, rk_conference]
  omega

theorem transportGain_eq (r : MonodromyRecord) (a : Fin 4) :
    transportGain r a = tt r -
      (head r 0 (oddSign a 0) + head r 1 (oddSign a 1) + head r 2 (oddSign a 2)) :=
  (transportGain_eq_conference r a).trans (eval_parabolic r _)

private def single (a : Fin 4) (i : Fin 3) : Test
  | .block m c 0 => if m = i ∧ c = oddSign a i then 1 else 0
  | _ => 0

private theorem single_nonneg (hp : physical r) (a : Fin 4) (i : Fin 3) :
    0 ≤ r.eval (single a i) := by
  let j := 4 + 2 * i.val + (oddSign a i).val
  have h : physTest j = single a i := by
    rw [physTest, dite_eq_right (by unfold j; omega)]
    funext x
    cases x with
    | defect => rfl
    | block m c n =>
      cases n with
      | succ => rfl
      | zero =>
        have hs := odd_binary a i
        unfold j
        simp only [single]
        split_ifs <;> omega
  rw [← h]
  exact hp j

private def fillCount (r : MonodromyRecord) (a : Fin 4) (i : Fin 3) : ℤ :=
  head r i (oddSign a i) + transportGain r a - head r i (flipSector (oddSign a i))

private theorem step_eval (r : MonodromyRecord) (a : Fin 4) (y : Test) :
    (step r a).eval y = r.eval (fun x => (move (oddSign a) x).eval y) +
      fillCount r a 0 * y (.block 0 (oddSign a 0) 0) +
      fillCount r a 1 * y (.block 1 (oddSign a 1) 0) +
      fillCount r a 2 * y (.block 2 (oddSign a 2) 0) := by
  simp only [step, fillCount, transportGain_eq_conference, opConference, MonodromyRecord.bind,
    conferenceRay, eval_add, eval_scale, eval_unit, head, plus_eval, mul_eval, minus_eval]

private theorem move_heads (a : Fin 4) (i : Fin 3) (x : Atom) :
    (move (oddSign a) x).eval (heads i (oddSign a i)) =
      heads i (flipSector (oddSign a i)) x ∧
    (move (oddSign a) x).eval (heads i (flipSector (oddSign a i))) =
      heads i (oddSign a i) x - single a i x := by
  cases x with
  | defect => exact ⟨rfl, rfl⟩
  | block m c n =>
    by_cases hm : m = i
    · subst m
      rcases odd_binary a i with h | h <;> fin_cases c <;> cases n <;>
        simp [move, h, flipSector, shorten, heads, single]
    · cases n <;> simp only [move] <;> split_ifs <;> simp [shorten, heads, single, hm]

private theorem step_heads (r : MonodromyRecord) (a : Fin 4) (i : Fin 3) :
    head (step r a) i (oddSign a i) = head r i (oddSign a i) + transportGain r a ∧
    head (step r a) i (flipSector (oddSign a i)) =
      head r i (oddSign a i) - r.eval (single a i) := by
  have ne (j : Fin 3) : oddSign a j ≠ flipSector (oddSign a j) := by
    rcases odd_binary a j with h | h <;> rw [h] <;> decide
  unfold head
  simp only [step_eval, fun x => (move_heads a i x).1, fun x => (move_heads a i x).2,
    minus_eval]
  fin_cases i <;> simp [heads, ne, fillCount, head] <;> ring!

private theorem reverse_gain (r : MonodromyRecord) (a : Fin 4) :
    transportGain (step r a) a = -transportGain r a := by
  have h : tt (step r a) = tt r + transportGain r a := by unfold transportGain; omega
  rw [transportGain_eq (step r a), h, (step_heads r a 0).1, (step_heads r a 1).1,
    (step_heads r a 2).1, transportGain_eq r]
  omega

private theorem reverse_fill (r : MonodromyRecord) (a : Fin 4) (i : Fin 3) :
    fillCount (step r a) a i = r.eval (single a i) := by
  rw [fillCount, (step_heads r a i).1, (step_heads r a i).2, reverse_gain]
  omega

private theorem move_kills (a : Fin 4) (i : Fin 3) :
    move (oddSign a) (.block i (oddSign a i) 0) = 0 := by
  have h : oddSign a i ≠ 2 := by have := odd_binary a i; omega
  simp [move, h, shorten]

private theorem move_twice (a : Fin 4) (y : Test) (x : Atom) :
    (move (oddSign a) x).eval (fun z => (move (oddSign a) z).eval y) =
      y x - single a 0 x * y (.block 0 (oddSign a 0) 0) -
        single a 1 x * y (.block 1 (oddSign a 1) 0) -
        single a 2 x * y (.block 2 (oddSign a 2) 0) := by
  cases x with
  | defect => simp [move, single]
  | block i c n =>
    have h : (move (oddSign a) (.block i c n)).eval (fun z => (move (oddSign a) z).eval y) =
        y (.block i c n) - single a i (.block i c n) * y (.block i (oddSign a i) 0) := by
      rcases odd_binary a i with h | h <;> fin_cases c <;> cases n <;>
        simp [move, h, flipSector, shorten, single]
    rw [h]
    fin_cases i <;> cases n <;> simp [single]

/-- The conference step (`opConference`) is an involution even on unbalanced signed records. -/
theorem conferenceStep_involutive (r : MonodromyRecord) (a : Fin 4) :
    step (step r a) a = r := by
  apply MonodromyRecord.ext
  funext y
  rw [step_eval, step_eval]
  simp only [reverse_fill, move_kills, eval_zero, move_twice, minus_eval, mul_eval]
  ring

/-- Two signs change. Their old distinguished singletons give the increase in gain. -/
theorem transport_gain_monotone (hp : physical r) {a b : Fin 4} (hab : a ≠ b) :
    transportGain r a ≤ transportGain (step r a) b := by
  have h (i : Fin 3) :
      head (step r a) i (oddSign b i) = head r i (oddSign a i) +
        if oddSign b i = oddSign a i then transportGain r a else -r.eval (single a i) := by
    split
    next he => rw [he, (step_heads r a i).1]
    next he =>
      have hf : oddSign b i = flipSector (oddSign a i) := by
        rcases odd_binary a i with e | e <;> rw [e] at he ⊢ <;>
          rcases odd_binary b i with f | f <;> rw [f] at he ⊢ <;> first | rfl | contradiction
      rw [hf, (step_heads r a i).2, sub_eq_add_neg]
  have same :
      (oddSign b 0 = oddSign a 0 ∧ oddSign b 1 ≠ oddSign a 1 ∧ oddSign b 2 ≠ oddSign a 2) ∨
      (oddSign b 0 ≠ oddSign a 0 ∧ oddSign b 1 = oddSign a 1 ∧ oddSign b 2 ≠ oddSign a 2) ∨
      (oddSign b 0 ≠ oddSign a 0 ∧ oddSign b 1 ≠ oddSign a 1 ∧ oddSign b 2 = oddSign a 2) := by
    revert hab
    clear h
    revert a b
    decide
  have t : tt (step r a) = tt r + transportGain r a := by unfold transportGain; omega
  have g := transportGain_eq r a
  have p := single_nonneg hp a 0
  have q := single_nonneg hp a 1
  have l := single_nonneg hp a 2
  rw [transportGain_eq (step r a), h, h, h, t]
  rcases same with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ <;>
    simp only [x, y, z, ite_true, ite_false] <;> omega

/-! ## The first forward gain -/

private theorem ordinary_two_head (hu : u.Nonnegative) (i c : Fin 3) :
    head (opOrdinary u 2) i c ≤
      2 * head u i (if i = 2 then flipSector c else c) := by
  unfold head opOrdinary
  simp only [MonodromyRecord.bind]
  rw [mul_comm, ← mul_eval]
  apply eval_le hu
  rintro (_ | ⟨m, b, n⟩)
  · simp [ordinaryRay, heads]
  · rw [ordinaryRay, tensor_heads, heads]
    by_cases hm : m = i
    · subst m
      have h : flipSector b = c ↔ b = flipSector c := by
        fin_cases b <;> fin_cases c <;> decide
      by_cases hi : i = 2 <;> simp [hi, h] <;> split_ifs <;> omega
    · simp [hm]

private theorem ordinary_two_gain (hu : u.Nonnegative) (pu : physical u) (a : Fin 4) :
    0 ≤ transportGain (opOrdinary u 2) a := by
  obtain ⟨b, x, y, z⟩ : ∃ b, evenSign b 0 = oddSign a 0 ∧ evenSign b 1 = oddSign a 1 ∧
      evenSign b 2 = flipSector (oddSign a 2) := by revert a; decide
  have h := physical_even pu b
  rw [eval_parabolic, x, y, z] at h
  have p := ordinary_two_head hu 0 (oddSign a 0)
  have q := ordinary_two_head hu 1 (oddSign a 1)
  have l := ordinary_two_head hu 2 (oddSign a 2)
  rw [transportGain_eq, tt, rk_ordinary, extra_ordinary]
  unfold tt at h
  norm_num at p q l ⊢
  omega

theorem ordinary_first_gain_nonneg (hu : u.Nonnegative) (bu : Balanced u)
    (pu : physical u) (hd : 2 ≤ d) (a : Fin 4) : 0 ≤ transportGain (opOrdinary u d) a := by
  rcases hd.eq_or_lt with h | h
  · subst d; exact ordinary_two_gain hu pu _
  have bound (i : Fin 3) : head (opOrdinary u d) i (oddSign a i) ≤ rk u 0 := by
    have l := ordinary_head_count hu i d
    rw [bu] at l
    have p := ordinary_heads hu i 0 d
    have q := ordinary_heads hu i 1 d
    rcases odd_binary a i with e | e <;> rw [e] <;> omega
  have hn : 0 ≤ u.eval extra := eval_nonneg hu (by rintro (_ | ⟨_, _, _⟩) <;> simp [extra])
  rw [transportGain_eq, tt, rk_ordinary, extra_ordinary]
  linarith only [bound 0, bound 1, bound 2, mul_nonneg (Int.natCast_nonneg d) hn,
    mul_nonneg (show 0 ≤ (d : ℤ) - 3 by omega) (rank_nonneg hu 0)]

private theorem mellin_endpoint_zero (hu : u.Nonnegative) (pu : physical u) (e : ℕ) :
    head (opMellin u e) 0 0 + head (opMellin u e) 2 0 ≤ e * D' u := by
  rw [← endpoints_eval, mellin_eval _ _ _ rfl, dim_split, mul_comm (e : ℤ), add_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (progression_count e 0).2 (physical_even pu 0))
  rw [← mul_eval]
  apply eval_le hu
  rintro (_ | ⟨m, c, n⟩)
  · simp [mellinLocal, endpoints, heads]
  · by_cases hm : m = 1
    · subst m
      have h (b : Fin 3) (k o : ℕ) : (tensor 1 b k e o).eval (endpoints 0) = 0 := by
        rw [tensor_const _ _ _ _ _ _ 0 (fun _ => rfl), mul_zero]
      simp [mellinLocal, h, endpoints, heads]
    by_cases h : c = 0
    · subst c
      have he : endpoints 0 (.block m 0 n) = 1 := by
        fin_cases m <;> first | rfl | contradiction
      rw [he, one_mul, mellinLocal, ite_eq_right hm, ite_eq_left rfl]
      exact (progression_count e _).2
    · simp [mellinLocal, hm, h, endpoints, heads]

private theorem mellin_endpoint_one (pu : physical u) (e : ℕ) :
    head (opMellin u e) 0 1 + head (opMellin u e) 2 1 ≤ e * D' u := by
  have hz (w : ℤ) := progression_vanish e w (endpoints 1) (fun _ => rfl) (fun _ => rfl)
  have h (x : Atom) : (mellinLocal e x).eval (endpoints 1) = endpoints 1 x * e := by
    cases x with
    | defect => simp [mellinLocal, endpoints, heads]
    | block m c n =>
      by_cases hm : m = 1
      · subst m
        rw [mellinLocal, ite_eq_left rfl]
        rw [tensor_const _ _ _ _ _ _ 0 (fun _ => rfl), mul_zero]
        simp [endpoints, heads]
      by_cases hc : c = 0
      · subst c
        rw [mellinLocal, ite_eq_right hm, ite_eq_left rfl, hz]
        simp [endpoints, heads]
      · rw [mellinLocal, ite_eq_right hm, ite_eq_right hc, eval_scale, eval_unit, mul_comm]
  rw [← endpoints_eval, mellin_eval _ _ _ rfl, hz, mul_zero, add_zero]
  simp_rw [h]
  rw [mul_eval, endpoints_eval, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
  have a := physical_even pu 2
  rw [eval_parabolic] at a
  change 0 ≤ tt u - (head u 0 1 + head u 1 0 + head u 2 1) at a
  unfold D'
  omega

private theorem mellin_center_one (hu : u.Nonnegative) (bu : Balanced u) (e : ℕ) :
    head (opMellin u e) 1 1 ≤ D' u := by
  have hz (w : ℤ) := progression_vanish e w (heads 1 1) (fun _ => rfl) (fun _ => rfl)
  have h : head (opMellin u e) 1 1 ≤ u.eval central := by
    rw [head, mellin_eval _ _ _ rfl, hz, mul_zero, add_zero]
    apply eval_le hu
    rintro (_ | ⟨m, c, n⟩)
    · simp [mellinLocal, central, heads, rankTest]
    · by_cases hm : m = 1
      · subst m
        rw [mellinLocal, ite_eq_left rfl]
        simp only [tensor_heads, central, rankTest, heads]
        split_ifs <;> omega
      by_cases hc : c = 0
      · rw [mellinLocal, ite_eq_right hm, ite_eq_left hc, hz]
        simp [central, heads, rankTest, hm]
      · simp [mellinLocal, hm, hc, central, heads, rankTest]
  rw [central_eval, bu] at h
  have hn : 0 ≤ u.eval extra := eval_nonneg hu (by rintro (_ | ⟨_, _, _⟩) <;> simp [extra])
  unfold D' tt
  omega

/-- For the input-only version use two separators with no intermediate guards.
They charge respectively the all-zero and the (1,0,1) parabolic test. -/
private theorem start_unrestricted (a : Fin 4) (ha : a = 1 ∨ a = 3)
    (hu : u.Nonnegative) (bu : Balanced u) (pu : physical u) (pos : 0 < u.eval extra) :
    0 < transportGain (opMellin u 2) a := by
  let z : ℤ := if a = 1 then 2 else 1
  let b : Fin 4 := if a = 1 then 0 else 2
  let y : Test := fun x => (mellinRay 2 x).eval (parabolic (oddSign a)) * z +
    (rankTest 1 x - rankTest 0 x) + (rankTest 2 x - rankTest 0 x) -
    extra x - parabolic (evenSign b) x
  have gain := ((tail_parabolic (b := 0) (oddSign a)).mellin 2).mul z
  have diff (i : Fin 3) := (tail_rank (b := 2) i).sub (tail_rank 0)
  have tail : Tail 2 y :=
    ((((gain.add (diff 1)).add (diff 2)).sub tail_extra).sub (tail_parabolic _))
  have hc : checkTest y 2 = true := by
    unfold y z b
    rcases ha with rfl | rfl <;> decide +kernel
  have h := eval_nonneg hu (checkTest_sound tail hc)
  unfold y at h
  simp only [minus_eval, plus_eval, mul_eval] at h
  change 0 ≤ (opConference (opMellin u 2) a).2 * z + (rk u 1 - rk u 0) +
    (rk u 2 - rk u 0) - u.eval extra - u.eval (parabolic (evenSign b)) at h
  rw [bu 1, bu 2, sub_self] at h
  rw [transportGain_eq_conference]
  have p := physical_even pu b
  unfold z at h
  split at h <;> omega

theorem mellin_two_gain_pos (hu : u.Nonnegative) (bu : Balanced u) (pu : physical u)
    (pos : 0 < u.eval extra) (a : Fin 4) (ha : oddSign a 1 = 1) :
    0 < transportGain (opMellin u 2) a := by
  have h : a = 1 ∨ a = 3 := by revert ha; fin_cases a <;> decide
  by_cases hp : physical (opMellin u 2) ∧ physical (step (opMellin u 2) a)
  · rw [transportGain_eq_conference]
    exact startM_gain_pos a h u hu bu pos pu hp.1 hp.2
  exact start_unrestricted a h hu bu pu pos

theorem mellin_first_gain_nonneg (hu : u.Nonnegative) (bu : Balanced u) (pu : physical u)
    (pos : 0 < u.eval extra) (he : 2 ≤ e) (a : Fin 4) (ha : oddSign a 1 = 1) :
    0 ≤ transportGain (opMellin u e) a := by
  rcases he.eq_or_lt with h | h
  · subst e; exact (mellin_two_gain_pos hu bu pu pos a ha).le
  have hl : 2 * ((e : ℤ) + 1) ≤ (e : ℤ) ^ 2 - (e % 2 : ℕ) := by
    nlinarith only [show (3 : ℤ) ≤ e by omega, show ((e % 2 : ℕ) : ℤ) ≤ 1 by omega]
  have hr := mul_le_mul_of_nonneg_right hl (dim_nonneg hu pu)
  have hend : head (opMellin u e) 0 (oddSign a 0) + head (opMellin u e) 2 (oddSign a 2) ≤
      e * D' u := by
    have cases' : a = 1 ∨ a = 3 := by revert ha; fin_cases a <;> decide
    rcases cases' with rfl | rfl
    · exact mellin_endpoint_zero hu pu e
    · exact mellin_endpoint_one pu e
  rw [transportGain_eq, ha, tt, extra_mellin]
  linarith only [hend, mellin_center_one hu bu e, hr, mellin_rank_lower hu bu pu e,
    mul_nonneg (Int.natCast_nonneg e) pos.le]

/-! ## Changing the central mark and signs -/

/-- Swap mark one with `i` and apply the even mask determined by `c` and `flip`. -/
@[expose] def orient (r : MonodromyRecord) (i : Fin 3) (c flip : Bool) :=
  opTransport r i c flip

@[expose] def sector (c : Bool) : Fin 3 := if c then 1 else 0

private def pullSign (c flip : Bool) (m t : Fin 3) : Fin 3 :=
  if (if m = 0 then flip else if m = 1 then c else flip ^^ c) then flipSector t else t

private theorem head_orient (r : MonodromyRecord) (i : Fin 3) (c f : Bool) (m t : Fin 3) :
    head (orient r i c f) (exchange i m) t = head r m (pullSign c f m t) := by
  simp only [head, orient, opTransport, MonodromyRecord.bind]
  congr 1
  funext x
  cases x with
  | defect => rfl
  | block j b n =>
    have h : exchange i j = exchange i m ↔ j = m := by revert i j m; decide
    have e : flipSector b = t ↔ b = flipSector t := by revert b t; decide
    by_cases hj : j = m
    · subst j; simp only [eval_unit, heads, pullSign]; split_ifs <;> grind
    · simp [heads, h, hj]

private theorem orient_rank (br : Balanced r) (i : Fin 3) (c f : Bool) :
    rk (orient r i c f) 0 = rk r 0 := (rk_transport r i 0 c f).trans (br _)

private theorem orient_tt (br : Balanced r) (i : Fin 3) (c f : Bool) :
    tt (orient r i c f) = tt r := by
  rw [tt, orient_rank br, tt]
  congr 1
  simp only [orient, opTransport, MonodromyRecord.bind]
  congr 1
  funext x
  cases x <;> rfl

private theorem orient_center (r : MonodromyRecord) (i : Fin 3) (c f : Bool) :
    head (orient r i c f) i (sector c) = head r 1 0 := by
  have h := head_orient r i c f 1 (sector c)
  cases c <;> exact h

private theorem orient_gain (br : Balanced r) (i : Fin 3) (c f : Bool) (a : Fin 4)
    (ha : oddSign a i ≠ sector c) :
    ∃ b : Fin 4, oddSign b 1 = 1 ∧ transportGain (orient r i c f) a = transportGain r b := by
  obtain ⟨b, hb, h⟩ : ∃ b : Fin 4, oddSign b 1 = 1 ∧
      ∀ j, pullSign c f j (oddSign a (exchange i j)) = oddSign b j := by
    revert ha i c f a
    decide
  refine ⟨b, hb, ?_⟩
  let g (j : Fin 3) := head (orient r i c f) j (oddSign a j)
  have hg (j : Fin 3) : g (exchange i j) = head r j (oddSign b j) := by
    unfold g
    rw [head_orient, h]
  rw [transportGain_eq, transportGain_eq, orient_tt br, ← hg, ← hg, ← hg]
  change tt r - (g 0 + g 1 + g 2) = _
  generalize g = k
  fin_cases i <;> simp [exchange] <;> ring

theorem orient_mellin_first_gain_nonneg (hu : u.Nonnegative) (bu : Balanced u)
    (pu : physical u) (pos : 0 < u.eval extra) (he : 2 ≤ e) (i : Fin 3) (c f : Bool)
    (a : Fin 4) (ha : oddSign a i ≠ sector c) :
    0 ≤ transportGain (orient (opMellin u e) i c f) a := by
  obtain ⟨b, hb, h⟩ := orient_gain (balanced_mellin u bu e) i c f a ha
  rw [h]
  exact mellin_first_gain_nonneg hu bu pu pos he b hb

theorem mellin_far_end_bound (hu : u.Nonnegative) (bu : Balanced u) (pu : physical u)
    (he : 5 ≤ e) (i : Fin 3) (c f : Bool) :
    12 * (tt (orient (opMellin u e) i c f) -
      head (orient (opMellin u e) i c f) i (sector c)) ≤
      5 * rk (orient (opMellin u e) i c f) 0 := by
  have h := balanced_mellin u bu e
  rw [orient_tt h, orient_center, orient_rank h]
  change 12 * D' (opMellin u e) ≤ _
  rw [mellin_dim bu]
  have l : 24 * (e : ℤ) ≤ 5 * ((e : ℤ) ^ 2 - (e % 2 : ℕ)) := by
    nlinarith only [show (5 : ℤ) ≤ e by omega, show ((e % 2 : ℕ) : ℤ) ≤ 1 by omega]
  linarith only [mul_le_mul_of_nonneg_right l (dim_nonneg hu pu), mellin_rank_lower hu bu pu e]

/-! ## Words, in chronological order unless reversed explicitly -/

@[expose] def runWord (r : MonodromyRecord) : List (Fin 4) → MonodromyRecord
  | [] => r
  | a :: w => runWord (step r a) w

/-- Consecutive deterministic letters are distinct. -/
@[expose] def ReducedWord : List (Fin 4) → Prop
  | [] => True
  | a :: w => w.head? ≠ some a ∧ ReducedWord w

/-- The physical guards include both ends of the walk. -/
@[expose] def PhysicalChain (r : MonodromyRecord) : List (Fin 4) → Prop
  | [] => physical r
  | a :: w => physical r ∧ PhysicalChain (step r a) w

/-- The input conditions shared by the two cone branches. -/
@[expose] def Cofactor (r : MonodromyRecord) : Prop :=
  r.Nonnegative ∧ Balanced r ∧ 0 < r.eval extra ∧ physical r

/-- An ordinary predecessor. A gap is mandatory on the ordinary side of the switch. -/
@[expose] def PrecededByOrdinary (y : MonodromyRecord) (requireGap : Bool := true) : Prop :=
  ∃ (u : MonodromyRecord) (d : ℕ) (w : List (Fin 4)), Cofactor u ∧ 2 ≤ d ∧
    (requireGap = true → w ≠ []) ∧ ReducedWord w ∧ PhysicalChain (opOrdinary u d) w ∧
    runWord (opOrdinary u d) w = y

/-- A Mellin predecessor after geometric stabilizer stripping , where
the leading letter (if any) no longer stabilizes the transported axis and the resulting cofactor
`u` is physical. The enumeration also includes the empty word on the signed side. -/
@[expose] def PrecededByMellin (y : MonodromyRecord) : Prop :=
  ∃ (u : MonodromyRecord) (e : ℕ) (i : Fin 3) (c f : Bool) (w : List (Fin 4)),
    Cofactor u ∧ 2 ≤ e ∧ (∀ a, w.head? = some a → oddSign a i ≠ sector c) ∧
    ReducedWord w ∧ PhysicalChain (orient (opMellin u e) i c f) w ∧
    runWord (orient (opMellin u e) i c f) w = y

variable {w : List (Fin 4)} {y t : MonodromyRecord} {side : Bool}

private theorem chain_start (h : PhysicalChain r w) : physical r := by
  cases w with
  | nil => exact h
  | cons => exact h.1

/-- A backward path remembers the sign of every gain and every intermediate guard.
Appending at the far end makes each shorter path a prefix at the switch. -/
private inductive Backward (y : MonodromyRecord) : List (Fin 4) → MonodromyRecord → Prop
  | nil : Backward y [] y
  | snoc {w : List (Fin 4)} {a : Fin 4} {r : MonodromyRecord}
      (path : Backward y w (step r a)) (red : w.getLast? ≠ some a)
      (gain : transportGain (step r a) a ≤ 0) (guard : physical r) :
      Backward y (w ++ [a]) r

private theorem backward_of_forward (red : ReducedWord w) (chain : PhysicalChain r w)
    (start : ∀ a, w.head? = some a → 0 ≤ transportGain r a) :
    Backward (runWord r w) w.reverse r := by
  induction w generalizing r with
  | nil => exact .nil
  | cons a w ih =>
    have h : 0 ≤ transportGain r a := start a rfl
    have nextGain (b : Fin 4) (hb : w.head? = some b) : 0 ≤ transportGain (step r a) b := by
      apply h.trans (transport_gain_monotone chain.1 _)
      rintro rfl
      exact red.1 hb
    rw [runWord, List.reverse_cons]
    refine .snoc (ih red.2 chain.2 nextGain) ?_ ?_ chain.1
    · rw [List.getLast?_reverse]; exact red.1
    · rw [reverse_gain]; omega

private theorem walk_append (b : Bool) (p : Plan) (w l : List (Fin 4)) (j : ℕ) :
    walk b p (w ++ l) j = walk b (walk b p l (j + w.length)) w j := by
  induction w generalizing j with
  | nil => rfl
  | cons a w ih =>
    rw [List.cons_append, walk, ih, walk, List.length_cons,
      show j + 1 + w.length = j + (w.length + 1) by omega]

private theorem backward_valid (path : Backward y w r) (p : Plan) (h : p.valid r) (j : ℕ) :
    (walk true p w j).valid y := by
  induction path generalizing p with
  | nil => exact h
  | @snoc w a r _ _ hg hp ih =>
    rw [walk_append]
    apply ih
    rw [walk, Plan.valid, Plan.valid, walk]
    rw [transportGain_eq_conference] at hg
    exact ⟨fun _ => hg, by rw [show (opConference (step r a) a).1 = r from
      conferenceStep_involutive r a]; exact ⟨hp, h⟩⟩

private theorem forward_valid (chain : PhysicalChain r w) (p : Plan)
    (h : p.valid (runWord r w)) (j : ℕ) : (walk false p w j).valid r := by
  induction w generalizing r j with
  | nil => exact h
  | cons a w ih =>
    rw [walk, Plan.valid, Plan.valid]
    exact ⟨by simp, chain_start chain.2, ih chain.2 h _⟩

private theorem walk_output (p : Plan) (b : Bool) (w : List (Fin 4)) (r : MonodromyRecord)
    (j : ℕ) : (walk b p w j).output r = p.output (runWord r w) := by
  induction w generalizing r j with
  | nil => rfl
  | cons a w ih => rw [walk, Plan.output, Plan.output, ih, runWord]; rfl

/-! ## Embedding the reverse walk in the certificate plans -/

private theorem cofactor_input (h : Cofactor r) {p : Plan} (j : ℕ) (hp : p.valid r) :
    Input (.guard j p) r := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hp⟩

private theorem switch_valid (b : Bool) (r : MonodromyRecord) : (switchPlan b).valid r := by
  cases b <;> trivial

private theorem branches_impossible {q : ConeCase} (hq : q ∈ appendixCases)
    (hr : Input (branch side q) r) (ht : Input (branch (!side) q) t)
    (eq : (branch side q).output r + (branch (!side) q).output t = 0) : False := by
  cases side
  · apply appendixCases_no_match _ hq t r ht hr
    apply MonodromyRecord.ext
    funext f
    have h := congrArg (fun z : MonodromyRecord => z.eval f) eq
    simp only [Bool.not_false, eval_add, eval_zero] at h ⊢
    omega
  · exact appendixCases_no_match _ hq r t hr ht eq

private theorem far_output (far : Far) (r : MonodromyRecord) : (farPlan far).output r = 0 := by
  cases far <;> rfl

private theorem end_impossible (hy : Cofactor y) (ht : Cofactor t)
    (eq : (switchPlan side).output y + (switchPlan (!side)).output t = 0)
    (path : Backward y w r) (far : Far) (hf : (farPlan far).valid r)
    (hq : ConeCase.endGap side w far ∈ appendixCases) : False := by
  apply branches_impossible (side := side) (r := y) (t := t) hq
  · simp only [branch, ite_true]
    exact cofactor_input hy 0 ⟨switch_valid _ _, backward_valid path _ hf 0⟩
  · simp only [branch, Bool.not_eq_self, ite_false]
    exact cofactor_input ht 0 (switch_valid _ _)
  · simp only [branch, Bool.not_eq_self, ite_false, ite_true, Plan.output,
      walk_output, far_output]
    apply MonodromyRecord.ext
    funext f
    have h := congrArg (fun z : MonodromyRecord => z.eval f) eq
    simp only [eval_add, eval_zero, add_zero] at h ⊢
    exact h

private theorem in_appendix {q : ConeCase} (hw : w ∈ alive side)
    (hq : q ∈ exclusions side w) : q ∈ appendixCases := by
  rw [appendixCases, List.mem_append]
  exact Or.inr (List.mem_flatMap.mpr ⟨side, by cases side <;> decide,
    List.mem_flatMap.mpr ⟨w, hw, hq⟩⟩)

private theorem exit_case (hw : w ∈ alive side) (a : Fin 4) (red : w.getLast? ≠ some a)
    (exit : w ++ [a] ∉ alive side) :
    ConeCase.endGap side (w ++ [a]) .none ∈ appendixCases := by
  apply in_appendix hw
  rw [exclusions, List.mem_append, List.mem_append]
  refine Or.inl (Or.inl (List.mem_flatMap.mpr ⟨a, by fin_cases a <;> decide, ?_⟩))
  simp [red, exit]

/-- Induction over all prefixes. Each first exit has its own end test. -/
private theorem backward_alive (hy : Cofactor y) (ht : Cofactor t)
    (eq : (switchPlan side).output y + (switchPlan (!side)).output t = 0)
    (path : Backward y w r) : w ∈ alive side := by
  induction path with
  | nil => cases side <;> decide
  | @snoc w a r p red g guard ih =>
    by_contra e
    exact end_impossible hy ht eq (.snoc p red g guard) .none trivial (exit_case ih a red e)

private theorem ordinary_cases (hw : w.reverse ∈ alive side)
    (gap : side = true → w ≠ []) {q : ConeCase}
    (hq : q ∈ [ConeCase.endGap side w.reverse .ordinary,
      .matchGap side w.reverse (.ordinary 2), .matchGap side w.reverse (.ordinary 3)]) :
    q ∈ appendixCases := by
  apply in_appendix hw
  rw [exclusions, List.mem_append, List.mem_append]
  refine Or.inl (Or.inr ?_)
  have h : (w.reverse.isEmpty && side) = false := by
    cases side <;> simp_all
  rw [h]
  exact hq

private theorem mellin_cases (hw : w.reverse ∈ alive side) (i : Fin 3) (c : Bool)
    (first : ∀ a, w.head? = some a → oddSign a i ≠ sector c) {q : ConeCase}
    (hq : q = .endGap side w.reverse (.mellin i (sector c)) ∨
      ∃ (d : Fin 5) (f : Bool), d ∈ [2, 3, 4] ∧
        q = .matchGap side w.reverse (.mellin d i c f)) : q ∈ appendixCases := by
  apply in_appendix hw
  rw [exclusions, List.mem_append]
  refine Or.inr (List.mem_flatMap.mpr ⟨i, by fin_cases i <;> decide,
    List.mem_flatMap.mpr ⟨c, by cases c <;> decide, ?_⟩⟩)
  have h : w.reverse.getLast?.any (fun a => oddSign a i == sector c) = false := by
    rw [List.getLast?_reverse]
    cases he : w.head? with
    | none => rfl
    | some a => simp [first a he]
  unfold sector at h
  simp only [h, Bool.false_eq_true, ite_false, List.mem_cons]
  rcases hq with e | ⟨d, f, hd, rfl⟩
  · exact Or.inl e
  · exact Or.inr (List.mem_flatMap.mpr ⟨d, hd,
      List.mem_map.mpr ⟨f, by cases f <;> decide, rfl⟩⟩)

/-! ## Exact matches and the far-end tests -/

private def applyInsertion (u : MonodromyRecord) : Insertion → MonodromyRecord
  | .ordinary d => opOrdinary u d.val
  | .mellin d i c f => orient (opMellin u d.val) i c f

private theorem match_impossible (hu : Cofactor u) (ht : Cofactor t)
    (eq : (switchPlan side).output y + (switchPlan (!side)).output t = 0)
    (ins : Insertion) (chain : PhysicalChain (applyInsertion u ins) w)
    (run : runWord (applyInsertion u ins) w = y)
    (hq : ConeCase.matchGap side w.reverse ins ∈ appendixCases) : False := by
  apply branches_impossible (side := side) (r := u) (t := t) hq
  · simp only [branch, ite_true, List.reverse_reverse]
    apply cofactor_input hu
    have h := forward_valid chain (switchPlan side) (switch_valid _ _) 0
    cases ins <;> exact ⟨chain_start chain, h⟩
  · simp only [branch, Bool.not_eq_self, ite_false]
    exact cofactor_input ht 0 (switch_valid _ _)
  · simp only [branch, Bool.not_eq_self, ite_false, ite_true, List.reverse_reverse, Plan.output]
    rw [← run] at eq
    cases ins <;> rw [insertionPlan, Plan.output, Plan.output, walk_output] <;> exact eq

private theorem valid_far_ordinary (hu : Cofactor u) (hd : 4 ≤ d) :
    (farPlan .ordinary).valid (opOrdinary u d) := by
  intro i
  unfold farOrd
  simp only [minus_eval, mul_eval, plus_eval]
  rw [mul_comm]
  exact sub_nonneg.mpr (ordinary_far_end_bound hu.1 hu.2.1 hd i)

private theorem valid_far_mellin (hu : Cofactor u) (he : 5 ≤ e) (i : Fin 3) (c f : Bool) :
    (farPlan (.mellin i (sector c))).valid (orient (opMellin u e) i c f) := by
  rw [farPlan, Plan.valid]
  unfold farMel
  simp only [minus_eval, mul_eval, plus_eval]
  rw [mul_comm, mul_comm _ (12 : ℤ)]
  exact sub_nonneg.mpr (mellin_far_end_bound hu.1 hu.2.1 hu.2.2.2 he i c f)

private theorem ordinary_impossible (hy : Cofactor y) (ht : Cofactor t)
    (eq : (switchPlan side).output y + (switchPlan (!side)).output t = 0)
    (prior : PrecededByOrdinary y side) : False := by
  obtain ⟨u, d, w, hu, hd, gap, red, chain, run⟩ := prior
  have path := backward_of_forward red chain (fun a _ =>
    ordinary_first_gain_nonneg hu.1 hu.2.1 hu.2.2.2 hd a)
  rw [run] at path
  have hw := backward_alive hy ht eq path
  by_cases large : 4 ≤ d
  · exact end_impossible hy ht eq path .ordinary (valid_far_ordinary hu large)
      (ordinary_cases hw gap (by simp))
  rcases show d = 2 ∨ d = 3 by omega with rfl | rfl
  · exact match_impossible hu ht eq (.ordinary 2) chain run (ordinary_cases hw gap (by simp))
  · exact match_impossible hu ht eq (.ordinary 3) chain run (ordinary_cases hw gap (by simp))

private theorem mellin_impossible (hy : Cofactor y) (ht : Cofactor t)
    (eq : (switchPlan side).output y + (switchPlan (!side)).output t = 0)
    (prior : PrecededByMellin y) : False := by
  obtain ⟨u, e, i, c, f, w, hu, he, first, red, chain, run⟩ := prior
  have path := backward_of_forward red chain (fun a ha =>
    orient_mellin_first_gain_nonneg hu.1 hu.2.1 hu.2.2.2 hu.2.2.1 he i c f a (first a ha))
  rw [run] at path
  have hw := backward_alive hy ht eq path
  by_cases large : 5 ≤ e
  · exact end_impossible hy ht eq path (.mellin i (sector c))
      (valid_far_mellin hu large i c f) (mellin_cases hw i c first (.inl rfl))
  let d : Fin 5 := ⟨e, by omega⟩
  have hd : d ∈ [2, 3, 4] :=
    (by decide : ∀ j : Fin 5, 2 ≤ j.val → j ∈ [2, 3, 4]) d he
  exact match_impossible hu ht eq (.mellin d i c f) chain run
    (mellin_cases hw i c first (.inr ⟨d, f, hd, rfl⟩))

private theorem side_impossible (hy : Cofactor y) (ht : Cofactor t)
    (eq : (switchPlan side).output y + (switchPlan (!side)).output t = 0)
    (prior : PrecededByOrdinary y side ∨ PrecededByMellin y) : False :=
  prior.elim (ordinary_impossible hy ht eq) (mellin_impossible hy ht eq)

/-- Normalized descent for Lemma A.5: after geometric stabilizer stripping and finite-operation
absorption , a normalized preceding insertion on either actual side rules
out the `(3, 2)` switch. Only the ordinary-to-ordinary gap must be nonempty in the enumeration. -/
theorem monodromy_descent_no_match (hv : Cofactor v) (hs : Cofactor s)
    (eq : opOrdinary v 3 = opMellin s 2)
    (prior : (PrecededByOrdinary v ∨ PrecededByMellin v) ∨
      (PrecededByOrdinary s false ∨ PrecededByMellin s)) : False := by
  rcases prior with h | h
  · apply side_impossible (side := true) hv hs _ h
    apply MonodromyRecord.ext
    funext y
    simp [switchPlan, Plan.output, eq]
  · apply side_impossible (side := false) hs hv _ h
    apply MonodromyRecord.ext
    funext y
    simp [switchPlan, Plan.output, eq]

end Paley.Arithmetic
