/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Local monodromy and integer separation in Appendix C

A record acts on test functions by summation. This lets the kernel evaluate a weighted
column by pulling the test back through the local operations. We work over the integers
because the singleton corrections on individual input rays can be negative.

`appendixCases` enumerates all 409 problems. The kernel certificates in this file
cover both initial steps, the 32 exits from the surviving lists, 13 ordinary and 48
Mellin far-end tests, and five exact matches, one for each predecessor dimension
in each family. See `selected_no_match` and `startM_gain_pos` for the exclusions.
The other 309 matches are outside the certified subset.
-/

public section

namespace Paley.Arithmetic

/-- The last index is length minus one. Sector 2 pools the nonquadratic characters. -/
inductive Atom
  | defect
  | block (mark sector : Fin 3) (index : ℕ)

abbrev Test := Atom → ℤ

/-- Finite signed sums of evaluations. -/
inductive Supported : (Test → ℤ) → Prop
  | zero : Supported (fun _ => 0)
  | unit (x : Atom) : Supported (fun f => f x)
  | add {f g} : Supported f → Supported g → Supported (fun t => f t + g t)
  | scale (z : ℤ) {f} : Supported f → Supported (fun t => z * f t)

@[ext] structure MonodromyRecord where
  eval : Test → ℤ
  finite : Supported eval

namespace MonodromyRecord

instance : Zero MonodromyRecord := ⟨⟨_, .zero⟩⟩
instance : Add MonodromyRecord := ⟨fun r s => ⟨_, .add r.finite s.finite⟩⟩
instance : SMul ℤ MonodromyRecord := ⟨fun z r => ⟨_, .scale z r.finite⟩⟩

@[expose] def unit (x : Atom) : MonodromyRecord := ⟨_, .unit x⟩

@[simp] theorem eval_zero (f : Test) : (0 : MonodromyRecord).eval f = 0 := rfl
@[simp] theorem eval_unit (x : Atom) (f : Test) : (unit x).eval f = f x := rfl
@[simp] theorem eval_add (r s : MonodromyRecord) (f : Test) :
    (r + s).eval f = r.eval f + s.eval f := rfl
@[simp] theorem eval_scale (z : ℤ) (r : MonodromyRecord) (f : Test) :
    (z • r).eval f = z * r.eval f := rfl

theorem induction (P : MonodromyRecord → Prop) (r : MonodromyRecord)
    (hz : P 0) (hu : ∀ x, P (unit x)) (ha : ∀ s t, P s → P t → P (s + t))
    (hs : ∀ (z : ℤ) s, P s → P (z • s)) : P r := by
  rcases r with ⟨f, h⟩
  induction h with
  | zero => exact hz
  | unit x => exact hu x
  | add _ _ h k => exact ha _ _ h k
  | scale z _ h => exact hs z _ h

@[expose] def bind (r : MonodromyRecord) (g : Atom → MonodromyRecord) : MonodromyRecord :=
  ⟨fun f => r.eval (fun x => (g x).eval f), by
    rcases r with ⟨_, h⟩
    induction h with
    | zero => exact .zero
    | unit x => exact (g x).finite
    | add _ _ h k => exact .add h k
    | scale z _ h => exact .scale z h⟩

theorem linear (r : MonodromyRecord) (f g : Test) (a b : ℤ) :
    r.eval (fun x => a * f x + b * g x) = a * r.eval f + b * r.eval g := by
  induction r using induction with
  | hz => simp
  | hu => rfl
  | ha _ _ h k => rw [eval_add, h, k, eval_add, eval_add]; ring
  | hs _ _ h => rw [eval_scale, h, eval_scale, eval_scale]; ring

/-- Nonnegative input records are finite sums of unit rays, with repeats allowed. -/
inductive Nonnegative : MonodromyRecord → Prop
  | zero : Nonnegative 0
  | cons (x : Atom) {r} : Nonnegative r → Nonnegative (unit x + r)

theorem eval_nonneg {r : MonodromyRecord} (hr : r.Nonnegative) {f : Test}
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ r.eval f := by
  induction hr with
  | zero => exact le_refl _
  | cons x _ ih => exact add_nonneg (hf x) ih

end MonodromyRecord

open MonodromyRecord

@[expose] def rankTest (i : Fin 3) : Test
  | .defect => 0
  | .block m _ n => if m = i then (n : ℤ) + 1 else 0

@[expose] def extra : Test
  | .defect => 1
  | .block .. => 0

@[expose] def heads (i c : Fin 3) : Test
  | .defect => 0
  | .block m s _ => if m = i ∧ s = c then 1 else 0

@[expose] def rk (r : MonodromyRecord) (i : Fin 3) := r.eval (rankTest i)
@[expose] def tt (r : MonodromyRecord) := rk r 0 + r.eval extra
@[expose] def head (r : MonodromyRecord) (i c : Fin 3) := r.eval (heads i c)
@[expose] def Balanced (r : MonodromyRecord) := ∀ i, rk r i = rk r 0

@[expose] def oddSign (a : Fin 4) (i : Fin 3) : Fin 3 :=
  if a.val = 3 ∨ a.val + i.val = 2 then 1 else 0

@[expose] def evenSign (a : Fin 4) (i : Fin 3) : Fin 3 :=
  if a.val = 0 ∨ a.val = i.val + 1 then 0 else 1

@[expose] def parabolic (s : Fin 3 → Fin 3) (x : Atom) : ℤ :=
  rankTest 0 x + extra x - (heads 0 (s 0) x + heads 1 (s 1) x + heads 2 (s 2) x)

@[expose] def physTest (j : ℕ) : Test :=
  if h : j < 4 then parabolic (evenSign ⟨j, h⟩)
  else fun x => match x with
    | .block i c 0 => if c ≠ 2 ∧ 4 + 2 * i.val + c.val = j then 1 else 0
    | _ => 0

@[expose] def physical (r : MonodromyRecord) := ∀ j : ℕ, 0 ≤ r.eval (physTest j)

theorem eval_parabolic (r : MonodromyRecord) (s : Fin 3 → Fin 3) :
    r.eval (parabolic s) = tt r - (head r 0 (s 0) + head r 1 (s 1) + head r 2 (s 2)) := by
  unfold tt rk head
  induction r using MonodromyRecord.induction with
  | hz => simp
  | hu => rfl
  | ha _ _ h k => simp only [eval_add, h, k]; ring
  | hs _ _ h => simp only [eval_scale, h]; ring

@[expose] def flipSector (c : Fin 3) : Fin 3 := if c = 2 then 2 else 1 - c

@[expose] def exchange (i m : Fin 3) := if m = 1 then i else if m = i then 1 else m

@[expose] def opTransport (r : MonodromyRecord) (i : Fin 3) (c b : Bool) :=
  r.bind fun x => match x with
    | .defect => unit .defect
    | .block m s n =>
      let mask := if m = 0 then b else if m = 1 then c else b ^^ c
      unit (.block (exchange i m) (if mask then flipSector s else s) n)

@[expose] def shorten (i c : Fin 3) : ℕ → MonodromyRecord
  | 0 => 0
  | n + 1 => unit (.block i c n)

@[expose] def move (s : Fin 3 → Fin 3) (x : Atom) : MonodromyRecord :=
  match x with
  | .defect => unit x
  | .block i c n =>
    if c = 2 then unit x
    else if c = s i then shorten i (flipSector c) n
    else unit (.block i (flipSector c) (n + 1))

@[expose] def conferenceRay (a : Fin 4) (x : Atom) : MonodromyRecord :=
  let s := oddSign a
  let fill := fun i =>
    (heads i (s i) x + parabolic s x - heads i (flipSector (s i)) x) •
      unit (.block i (s i) 0)
  move s x + fill 0 + fill 1 + fill 2

@[expose] def opConference (r : MonodromyRecord) (a : Fin 4) : MonodromyRecord × ℤ :=
  (r.bind (conferenceRay a), r.eval (parabolic (oddSign a)))

/-- Sum over indices from zero to one less than the count. -/
@[expose] def series (f : ℕ → MonodromyRecord) : ℕ → MonodromyRecord
  | 0 => 0
  | n + 1 => series f n + f n

/-- The indices of the summands start at the absolute difference of the lengths. -/
@[expose] def tensor (i c : Fin 3) (k d offset : ℕ) :=
  series (fun j => unit (.block i c (k - d + (d - k) + 2 * j + offset))) (min k d)

@[expose] def ordinaryRay (d : ℕ) : Atom → MonodromyRecord
  | .defect => (d : ℤ) • unit .defect
  | .block i c n =>
    tensor i (if i = 2 ∧ d % 2 = 0 then flipSector c else c) (n + 1) d 0

@[expose] def opOrdinary (r : MonodromyRecord) (d : ℕ) := r.bind (ordinaryRay d)

@[expose] def weightBlock (w : ℤ) : MonodromyRecord :=
  if w < 0 then shorten 0 0 w.natAbs else shorten 2 0 w.natAbs

@[expose] def progression (d : ℕ) (w : ℤ) :=
  series (fun j => weightBlock (w + 4 * j - 2 * ((d : ℤ) - 1))) d

@[expose] def mellinLocal (d : ℕ) : Atom → MonodromyRecord
  | .defect => (d : ℤ) • unit .defect
  | .block i c n =>
    if i = 1 then
      let s := if d % 2 = 0 then flipSector c else c
      tensor 1 s (if c = 0 then n else n + 1) d (if s = 0 then 1 else 0)
    else if c = 0 then progression d (if i = 0 then -((n : ℤ) + 1) else n + 1)
    else (d : ℤ) • unit (.block i c n)

@[expose] def rawMellin (d : ℕ) (x : Atom) :=
  mellinLocal d x + parabolic (evenSign 0) x • progression d 0

@[expose] def mellinRay (d : ℕ) (x : Atom) :=
  let r := rawMellin d x
  r + (rk r 0 - rk r 1) • unit (.block 1 0 0)

@[expose] def opMellin (r : MonodromyRecord) (d : ℕ) := r.bind (mellinRay d)

theorem opTransport_add (r s : MonodromyRecord) (i : Fin 3) (c b : Bool) :
    opTransport (r + s) i c b = opTransport r i c b + opTransport s i c b := rfl

theorem opOrdinary_add (r s : MonodromyRecord) (d : ℕ) :
    opOrdinary (r + s) d = opOrdinary r d + opOrdinary s d := rfl

theorem opConference_add (r s : MonodromyRecord) (a : Fin 4) :
    opConference (r + s) a = opConference r a + opConference s a := rfl

theorem opMellin_add (r s : MonodromyRecord) (d : ℕ) :
    opMellin (r + s) d = opMellin r d + opMellin s d := rfl

theorem rk_transport (r : MonodromyRecord) (i j : Fin 3) (c b : Bool) :
    rk (opTransport r i c b) j = rk r (exchange i j) := by
  simp only [rk, opTransport, MonodromyRecord.bind]
  congr 1
  funext x
  cases x with
  | defect => rfl
  | block m s n =>
    have h : exchange i m = j ↔ m = exchange i j := by
      fin_cases i <;> fin_cases m <;> fin_cases j <;> decide
    simp [rankTest, h]

private theorem rk_move (a : Fin 4) (x : Atom) (i : Fin 3) :
    rk (move (oddSign a) x) i =
      rankTest i x - heads i (oddSign a i) x + heads i (flipSector (oddSign a i)) x := by
  cases x with
  | defect => simp [rk, move, rankTest, heads]
  | block m c n =>
    by_cases h : m = i
    · subst m
      have hs : oddSign a i = 0 ∨ oddSign a i = 1 := by unfold oddSign; split <;> simp
      rcases hs with hs | hs <;> fin_cases c <;> cases n <;>
        simp [rk, move, rankTest, heads, hs, shorten, flipSector]
    · cases n <;> simp [rk, move, heads, h] <;>
        split_ifs <;> simp [shorten, rankTest, h]

theorem rk_conference (r : MonodromyRecord) (a : Fin 4) (i : Fin 3) :
    rk (opConference r a).1 i = rk r i + (opConference r a).2 := by
  have ray (x : Atom) :
      rk (conferenceRay a x) i = rankTest i x + parabolic (oddSign a) x := by
    have h := rk_move a x i
    unfold rk at *
    unfold conferenceRay
    simp only [eval_add, eval_scale, eval_unit, h]
    fin_cases i <;> simp [rankTest] <;> ring
  change r.eval (fun x => rk (conferenceRay a x) i) = _
  simp_rw [ray]
  simpa only [one_mul, rk, opConference] using r.linear (rankTest i) (parabolic (oddSign a)) 1 1

private theorem series_rank (i m c : Fin 3) (b t : ℕ) :
    rk (series (fun j => unit (.block m c (b + 2 * j + 0))) t) i =
      if m = i then (t : ℤ) * (b + (t : ℤ)) else 0 := by
  unfold rk
  induction t with
  | zero => simp [series]
  | succ t ih =>
    rw [series, eval_add, ih, eval_unit]
    by_cases h : m = i <;> simp [rankTest, h]; ring

theorem rk_ordinary (r : MonodromyRecord) (d : ℕ) (i : Fin 3) :
    rk (opOrdinary r d) i = d * rk r i := by
  have ray (x : Atom) : rk (ordinaryRay d x) i = (d : ℤ) * rankTest i x := by
    cases x with
    | defect => simp [ordinaryRay, rk, rankTest]
    | block m c n =>
      rw [ordinaryRay, tensor, series_rank, rankTest]
      split
      · rcases le_total (n + 1) d with h | h
        · rw [min_eq_left h, Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]
          push_cast
          ring
        · rw [min_eq_right h, Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]
          push_cast
          ring
      · simp
  change r.eval (fun x => rk (ordinaryRay d x) i) = _
  simp_rw [ray]
  simpa only [zero_mul, add_zero, rk] using r.linear (rankTest i) extra d 0

private theorem endpoint_weight (w : ℤ) :
    rk (weightBlock w) 2 - rk (weightBlock w) 0 = w := by
  unfold weightBlock rk
  split <;> cases h : w.natAbs <;> simp [shorten, rankTest] <;> omega

private theorem endpoint_progression (d : ℕ) (w : ℤ) :
    rk (progression d w) 2 - rk (progression d w) 0 = d * w := by
  let g := fun j : ℕ => weightBlock (w + 4 * j - 2 * ((d : ℤ) - 1))
  have aux (n : ℕ) :
      rk (series g n) 2 - rk (series g n) 0 = (n : ℤ) * (w + 2 * (n - (d : ℤ))) := by
    induction n with
    | zero => simp [series, rk]
    | succ n ih =>
      have h := endpoint_weight (w + 4 * n - 2 * ((d : ℤ) - 1))
      change rk (g n) 2 - rk (g n) 0 = _ at h
      rw [series]
      change rk (series g n) 2 + rk (g n) 2 - (rk (series g n) 0 + rk (g n) 0) = _
      rw [add_sub_add_comm, ih, h]
      push_cast
      ring
  simpa [progression, g] using aux d

private theorem endpoint_tensor (c : Fin 3) (k d o : ℕ) :
    rk (tensor 1 c k d o) 2 - rk (tensor 1 c k d o) 0 = 0 := by
  unfold tensor rk
  induction min k d with
  | zero => rfl
  | succ n ih => simpa [series, rankTest] using ih

private theorem mellin_difference (d : ℕ) (x : Atom) :
    rk (mellinRay d x) 2 - rk (mellinRay d x) 0 =
      (d : ℤ) * (rankTest 2 x - rankTest 0 x) := by
  have h : rk (mellinLocal d x) 2 - rk (mellinLocal d x) 0 =
      (d : ℤ) * (rankTest 2 x - rankTest 0 x) := by
    cases x with
    | defect => simp [mellinLocal, rk, rankTest]
    | block i c n =>
      fin_cases i <;> by_cases hc : c = 0 <;>
        simp [mellinLocal, endpoint_progression, endpoint_tensor, rankTest, hc] <;>
        simp [rk, rankTest]; ring
  have e := endpoint_progression d 0
  unfold rk at e h ⊢
  simp only [mellinRay, rawMellin, eval_add, eval_scale, eval_unit]
  rw [show rankTest 2 (.block 1 0 0) = 0 from rfl,
    show rankTest 0 (.block 1 0 0) = 0 from rfl]
  simp only [mul_zero, add_zero, add_sub_add_comm, h, ← mul_sub, e]

theorem balanced_mellin (r : MonodromyRecord) (hr : Balanced r) (d : ℕ) :
    Balanced (opMellin r d) := by
  intro i
  fin_cases i
  · rfl
  · change r.eval (fun x => rk (mellinRay d x) 1) = r.eval (fun x => rk (mellinRay d x) 0)
    congr 1
    funext x
    simp [mellinRay, rk, rankTest]
  · have h := r.linear (fun x => rk (mellinRay d x) 2) (fun x => rk (mellinRay d x) 0) 1 (-1)
    simp only [one_mul, neg_one_mul, ← sub_eq_add_neg, mellin_difference] at h
    have e := r.linear (rankTest 2) (rankTest 0) d (-(d : ℤ))
    simp only [mul_sub, neg_mul, ← sub_eq_add_neg] at h e
    rw [e, show r.eval (rankTest 2) = r.eval (rankTest 0) from hr 2, sub_self] at h
    exact sub_eq_zero.mp h.symm

theorem balanced_transport {r : MonodromyRecord} (h : Balanced r)
    (i : Fin 3) (c b : Bool) : Balanced (opTransport r i c b) := by
  intro j
  rw [rk_transport, rk_transport, h, h (exchange i 0)]

theorem balanced_conference {r : MonodromyRecord} (h : Balanced r)
    (a : Fin 4) : Balanced (opConference r a).1 := by
  intro i
  rw [rk_conference, rk_conference, h i]

theorem balanced_ordinary {r : MonodromyRecord} (h : Balanced r)
    (d : ℕ) : Balanced (opOrdinary r d) := by
  intro i
  rw [rk_ordinary, rk_ordinary, h i]

@[expose] def checkRay (f : Test) (b : ℕ) (i c : Fin 3) :=
  (List.range (b+1)).all (fun k => decide (0 ≤ f (.block i c k))) &&
  decide (f (.block i c b) ≤ f (.block i c (b+1)))

@[expose] def checkTest (f : Test) (b : ℕ) :=
  decide (0 ≤ f .defect) &&
    [0,1,2].all fun i => [0,1,2].all fun c => checkRay f b i c

/-- Zero second difference at a specified index. -/
@[expose] def Flat (f : ℕ → ℤ) (n : ℕ) :=
  f (n + 2) - f (n + 1) = f (n + 1) - f n

@[expose] def Tail (b : ℕ) (f : Test) :=
  ∀ (i c : Fin 3) (n : ℕ), b ≤ n → Flat (fun j => f (.block i c j)) n

variable {f g : Test} {b t : ℕ}

theorem Tail.mono (h : Tail b f) (l : b ≤ t) : Tail t f :=
  fun i c n hn => h i c n (l.trans hn)

theorem Tail.add (h : Tail b f) (k : Tail b g) : Tail b (fun x => f x + g x) := by
  intro i c n hn
  have a := h i c n hn
  have d := k i c n hn
  simp only [Flat] at a d ⊢
  omega

theorem Tail.sub (h : Tail b f) (k : Tail b g) : Tail b (fun x => f x - g x) := by
  intro i c n hn
  have a := h i c n hn
  have d := k i c n hn
  simp only [Flat] at a d ⊢
  omega

theorem Tail.mul (h : Tail b f) (z : ℤ) : Tail b (fun x => f x * z) := by
  intro i c n hn
  unfold Flat
  rw [← sub_mul, ← sub_mul, show _ - _ = _ - _ from h i c n hn]

theorem tail_rank (i : Fin 3) : Tail b (rankTest i) := by
  intro m c n _
  by_cases h : m = i <;> simp [Flat, rankTest, h]

theorem tail_heads (i c : Fin 3) : Tail b (heads i c) := by
  intro m s n _
  simp [Flat, heads]

theorem tail_extra : Tail b extra := by
  intro i c n _
  rfl

theorem tail_parabolic (s : Fin 3 → Fin 3) : Tail b (parabolic s) :=
  ((tail_rank 0).add tail_extra).sub
    (((tail_heads 0 (s 0)).add (tail_heads 1 (s 1))).add (tail_heads 2 (s 2)))

theorem tail_phys (j : ℕ) : Tail 1 (physTest j) := by
  unfold physTest
  split
  · apply tail_parabolic
  · intro i c n h
    cases n
    · omega
    · rfl

theorem Tail.conference (h : Tail b f) (a : Fin 4) :
    Tail (b + 1) (fun x => (conferenceRay a x).eval f) := by
  have fill (i : Fin 3) : Tail (b + 1) (fun x =>
      (heads i (oddSign a i) x + parabolic (oddSign a) x -
        heads i (flipSector (oddSign a i)) x) * f (.block i (oddSign a i) 0)) :=
    (((tail_heads _ _).add (tail_parabolic _)).sub (tail_heads _ _)).mul _
  have mv : Tail (b + 1) (fun x => (move (oddSign a) x).eval f) := by
    intro i c n hn
    cases n with
    | zero => omega
    | succ n =>
      by_cases hc : c = 2
      · simpa only [move, ite_eq_left hc, eval_unit] using h i c (n + 1) (by omega)
      by_cases he : c = oddSign a i
      · simp only [move, ite_eq_right hc, ite_eq_left he, shorten]
        exact h i (flipSector c) n (by omega)
      · simp only [move, ite_eq_right hc, ite_eq_right he, eval_unit]
        exact h i (flipSector c) (n + 2) (by omega)
  exact ((mv.add (fill 0)).add (fill 1)).add (fill 2)

private theorem flat_series (r : ℕ → ℕ → MonodromyRecord) (n d : ℕ)
    (h : ∀ j < d, Flat (fun k => (r k j).eval f) n) :
    Flat (fun k => (series (r k) d).eval f) n := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have a := ih fun j hj => h j (by omega)
    have e := h d (by omega)
    simp only [Flat, series, eval_add] at a e ⊢
    omega

private theorem flat_tensor (hf : Tail b f) (i c : Fin 3) (n d a o : ℕ)
    (hn : b + d ≤ n + a) :
    Flat (fun k => (tensor i c (k + a) d o).eval f) n := by
  simp only [Flat, tensor]
  rw [min_eq_right (by omega : d ≤ n + 2 + a), min_eq_right (by omega : d ≤ n + 1 + a),
    min_eq_right (by omega : d ≤ n + a)]
  apply flat_series (fun k j => unit (.block i c (k + a - d + (d - (k + a)) + 2 * j + o)))
  intro j _
  have h := hf i c (n + a - d + 2 * j + o) (by omega)
  simp only [Flat, eval_unit, Nat.sub_eq_zero_of_le (by omega : d ≤ n + 2 + a),
    Nat.sub_eq_zero_of_le (by omega : d ≤ n + 1 + a), Nat.sub_eq_zero_of_le (by omega : d ≤ n + a),
    add_zero]
  rw [show n + 2 + a - d + 2 * j + o = n + a - d + 2 * j + o + 2 by omega,
    show n + 1 + a - d + 2 * j + o = n + a - d + 2 * j + o + 1 by omega]
  exact h

theorem Tail.ordinary (h : Tail b f) (d : ℕ) :
    Tail (b + (d - 1)) (fun x => (ordinaryRay d x).eval f) := by
  intro i c n hn
  simp only [ordinaryRay]
  apply flat_tensor h
  omega

theorem Tail.transport (h : Tail b f) (i : Fin 3) (c e : Bool) :
    Tail b (fun x => (opTransport (unit x) i c e).eval f) := by
  intro m s n hn
  exact h (exchange i m)
    (if (if m = 0 then e else if m = 1 then c else e ^^ c) then flipSector s else s) n hn

private theorem flat_weight (hf : Tail b f) (n : ℕ) (z : ℤ) (neg : Bool)
    (lo : (b : ℤ) + z ≤ n) (hi : (b : ℤ) - z ≤ n) :
    Flat (fun k => (weightBlock ((if neg then -((k : ℤ) + 1) else k + 1) + z)).eval f) n := by
  cases neg
  · have aux (k : ℕ) (hk : n ≤ k) :
        weightBlock (k + 1 + z) = unit (.block 2 0 ((k + z).toNat)) := by
      unfold weightBlock
      rw [ite_eq_right (by omega), show (k + 1 + z).natAbs = (k + z).toNat + 1 by omega]
      rfl
    simp only [Flat, Bool.false_eq_true, ite_false, aux _ (by omega : n ≤ n + 2),
      aux _ (by omega : n ≤ n + 1), aux n le_rfl, eval_unit]
    rw [show ((↑(n + 2 : ℕ) : ℤ) + z).toNat = (n + z).toNat + 2 by omega,
      show ((↑(n + 1 : ℕ) : ℤ) + z).toNat = (n + z).toNat + 1 by omega]
    exact hf 2 0 _ (by omega)
  · have aux (k : ℕ) (hk : n ≤ k) :
        weightBlock (-(k + 1) + z) = unit (.block 0 0 ((k - z).toNat)) := by
      unfold weightBlock
      rw [ite_eq_left (by omega), show (-(k + 1) + z).natAbs = (k - z).toNat + 1 by omega]
      rfl
    simp only [Flat, ite_true, aux _ (by omega : n ≤ n + 2),
      aux _ (by omega : n ≤ n + 1), aux n le_rfl, eval_unit]
    rw [show ((↑(n + 2 : ℕ) : ℤ) - z).toNat = (n - z).toNat + 2 by omega,
      show ((↑(n + 1 : ℕ) : ℤ) - z).toNat = (n - z).toNat + 1 by omega]
    exact hf 0 0 _ (by omega)

@[expose] def shift (d : ℕ) := max d (2 * (d - 1))

private theorem tail_raw (h : Tail b f) (d : ℕ) :
    Tail (b + shift d) (fun x => (rawMellin d x).eval f) := by
  refine Tail.add (f := fun x => (mellinLocal d x).eval f) ?_
    ((tail_parabolic (evenSign 0)).mul ((progression d 0).eval f))
  intro i c n hn
  unfold shift at hn
  by_cases hi : i = 1
  · by_cases hc : c = 0
    · simp only [mellinLocal, ite_eq_left hi, ite_eq_left hc]
      apply flat_tensor h _ _ n d 0
      omega
    · simp only [mellinLocal, ite_eq_left hi, ite_eq_right hc]
      apply flat_tensor h
      omega
  by_cases hc : c = 0
  · simp only [mellinLocal, ite_eq_right hi, ite_eq_left hc, progression]
    apply flat_series
    intro j hj
    have hw := flat_weight h n (4 * j - 2 * ((d : ℤ) - 1)) (decide (i = 0))
      (by omega) (by omega)
    simpa only [decide_eq_true_eq, ← add_sub_assoc] using hw
  · simp only [mellinLocal, ite_eq_right hi, ite_eq_right hc, eval_scale, eval_unit, Flat]
    rw [← mul_sub, ← mul_sub, show _ - _ = _ - _ from h i c n (by omega)]

theorem Tail.mellin (h : Tail b f) (d : ℕ) :
    Tail (b + shift d) (fun x => (mellinRay d x).eval f) :=
  (tail_raw h d).add (((tail_raw (tail_rank 0) d).sub
    (tail_raw (tail_rank 1) d)).mul (f (.block 1 0 0)))

/-- All later columns are the last bounded column plus copies of the first difference. -/
theorem Tail.expand (hf : Tail b f) (i c : Fin 3) (n : ℕ) :
    f (.block i c (b + n)) = f (.block i c b) +
      n * (f (.block i c (b + 1)) - f (.block i c b)) := by
  let v := fun k => f (.block i c k)
  have diff (j : ℕ) : v (b + j + 1) - v (b + j) = v (b + 1) - v b := by
    induction j with
    | zero => rfl
    | succ j ih => exact (hf i c (b + j) (by omega)).trans ih
  induction n with
  | zero => simp
  | succ n ih =>
    have e := diff n
    simp only [v] at e
    rw [← Nat.add_assoc, Nat.cast_succ, add_mul, one_mul, ← add_assoc, ← ih]
    omega

theorem checkTest_sound (hf : Tail b f) (hc : checkTest f b = true) (x : Atom) :
    0 ≤ f x := by
  simp only [checkTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  cases x with
  | defect => exact hc.1
  | block i c n =>
    have mem (j : Fin 3) : j ∈ [0, 1, 2] := by fin_cases j <;> decide
    have h := hc.2 i (mem i) c (mem c)
    simp only [checkRay, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
    by_cases hn : n < b + 1
    · exact h.1 n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show b ≤ n by omega)
    rw [hf.expand]
    exact add_nonneg (h.1 b (by omega)) (mul_nonneg (Int.natCast_nonneg _) (sub_nonneg.mpr h.2))

inductive Relation
  | eq | weak | strict
  deriving DecidableEq

@[expose] def Relation.holds : Relation → ℤ → Prop
  | .eq, z => z = 0
  | .weak, z => 0 ≤ z
  | .strict, z => 0 < z

/-- The finite generator set may include difference rays. Each strict field contributes
at least one independently, even when the two extra defects differ. -/
theorem cone_infeasible_of_farkas {I J : Type} (fields : Finset I) (rays : Finset J)
    (rel : I → Relation) (col : J → I → ℤ) (u : I → ℤ)
    (sign : ∀ i ∈ fields, rel i ≠ .eq → u i ≤ 0)
    (neg : (∑ i ∈ fields, if rel i = .strict then u i else 0) < 0)
    (sep : ∀ j ∈ rays, 0 ≤ ∑ i ∈ fields, u i * col j i)
    (m : J → ℕ) (feas : ∀ i ∈ fields, (rel i).holds (∑ j ∈ rays, (m j : ℤ) * col j i)) :
    False := by
  have lower : 0 ≤ ∑ i ∈ fields, u i * ∑ j ∈ rays, (m j : ℤ) * col j i := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun j hj => ?_
    simp_rw [mul_left_comm (u _) (m j : ℤ), ← Finset.mul_sum]
    exact mul_nonneg (Int.natCast_nonneg _) (sep j hj)
  refine (not_le_of_gt neg) (lower.trans (Finset.sum_le_sum fun i hi => ?_))
  have h := feas i hi
  cases hr : rel i with
  | eq => simp [hr, Relation.holds] at h; simp [h]
  | weak =>
    rw [hr] at h
    simp only [reduceCtorEq, ite_false]
    exact mul_nonpos_of_nonpos_of_nonneg (sign i hi (by simp [hr])) h
  | strict =>
    rw [hr] at h
    change 0 < _ at h
    simpa using mul_le_mul_of_nonpos_left (Int.add_one_le_of_lt h)
      (sign i hi (by simp [hr]))

/-! ## The constraint maps

A plan follows one branch. A fork in an end test uses the input both for the switch
equality and for the backward walk. Guards are numbered 0 on input, 1 after insertion
and 2 + j after letter j. The V output has positive sign and the S output negative.
-/

inductive Plan
  | stop
  | outV
  | outS
  | farR
  | farM (i c : Fin 3)
  | guard (stage : ℕ) (next : Plan)
  | step (a : Fin 4) (back : Bool) (j : ℕ) (next : Plan)
  | ordinary (d : ℕ) (next : Plan)
  | mellin (d : ℕ) (i : Fin 3) (c b : Bool) (next : Plan)
  | fork (p q : Plan)

@[expose] def farOrd (i : Fin 3) (x : Atom) :=
  rankTest 0 x - (heads i 0 x + heads i 1 x) * 4

@[expose] def farMel (i c : Fin 3) (x : Atom) :=
  rankTest 0 x * 5 - (rankTest 0 x + extra x - heads i c x) * 12

@[expose] def insertM (r : MonodromyRecord) (d : ℕ) (i : Fin 3) (c b : Bool) :=
  opTransport (opMellin r d) i c b

@[expose] def Plan.valid : Plan → MonodromyRecord → Prop
  | .farR, r => ∀ i, 0 ≤ r.eval (farOrd i)
  | .farM i c, r => 0 ≤ r.eval (farMel i c)
  | .guard _ p, r => physical r ∧ p.valid r
  | .step a back _ p, r =>
    (back = true → (opConference r a).2 ≤ 0) ∧ p.valid (opConference r a).1
  | .ordinary d p, r => p.valid (opOrdinary r d)
  | .mellin d i c b p, r => p.valid (insertM r d i c b)
  | .fork p q, r => p.valid r ∧ q.valid r
  | _, _ => True

@[expose] def Plan.output : Plan → MonodromyRecord → MonodromyRecord
  | .outV, r => opOrdinary r 3
  | .outS, r => (-1 : ℤ) • opMellin r 2
  | .guard _ p, r => p.output r
  | .step a _ _ p, r => p.output (opConference r a).1
  | .ordinary d p, r => p.output (opOrdinary r d)
  | .mellin d i c b p, r => p.output (insertM r d i c b)
  | .fork p q, r => p.output r + q.output r
  | _, _ => 0

/-- Sparse weights on the physical tests. Inequality weights are stored with sign reversed. -/
structure Weights where
  strict : ℕ
  r₁ : ℤ
  r₂ : ℤ
  guards : List (List (ℕ × ℕ))
  gains : List ℕ
  far : List ℕ

@[expose] def penalty : List (ℕ × ℕ) → Test
  | [] => fun _ => 0
  | (j, z) :: l => fun x => penalty l x - physTest j x * z

@[expose] def gainTerm (w : Weights) (a : Fin 4) (back : Bool) (j : ℕ) : Test :=
  if back then fun x => parabolic (oddSign a) x * (w.gains.getD j 0 : ℤ) else fun _ => 0

@[expose] def Plan.pull (w : Weights) (y : Test) : Plan → Test
  | .stop => fun _ => 0
  | .outV => fun x => (ordinaryRay 3 x).eval y
  | .outS => fun x => -1 * (mellinRay 2 x).eval y
  | .farR => fun x => farOrd 0 x * (-(w.far.getD 0 0 : ℤ)) +
      farOrd 1 x * (-(w.far.getD 1 0 : ℤ)) + farOrd 2 x * (-(w.far.getD 2 0 : ℤ))
  | .farM i c => fun x => farMel i c x * (-(w.far.getD 0 0 : ℤ))
  | .guard j p => fun x => penalty (w.guards.getD j []) x + p.pull w y x
  | .step a back j p => fun x =>
    gainTerm w a back j x + (conferenceRay a x).eval (p.pull w y)
  | .ordinary d p => fun x => (ordinaryRay d x).eval (p.pull w y)
  | .mellin d i c e p => fun x => (insertM (unit x) d i c e).eval (p.pull w y)
  | .fork p q => fun x => p.pull w y x + q.pull w y x

@[expose] def baseTest (w : Weights) (x : Atom) :=
  (rankTest 1 x - rankTest 0 x) * w.r₁ + (rankTest 2 x - rankTest 0 x) * w.r₂ -
    extra x * w.strict

/-- A column in dual coordinates. Varying the weights selects individual fields or
the whole separator. The output test carries the block, count, mass and defect fields. -/
@[expose] def column (p : Plan) (x : Atom) (w : Weights) (y : Test) :=
  baseTest w x + p.pull w y x

@[expose] def Plan.bound (cut : ℕ) : Plan → ℕ
  | .outV | .outS => cut + 2
  | .guard _ p => max 1 (p.bound cut)
  | .step _ _ _ p => p.bound cut + 1
  | .ordinary d p => p.bound cut + (d - 1)
  | .mellin d _ _ _ p => p.bound cut + shift d
  | .fork p q => max (p.bound cut) (q.bound cut)
  | _ => 0

inductive Far
  | none
  | ordinary
  | mellin (i c : Fin 3)
  deriving DecidableEq

inductive Insertion
  | ordinary (d : Fin 5)
  | mellin (d : Fin 5) (i : Fin 3) (c b : Bool)
  deriving DecidableEq

inductive ConeCase
  | startM (a : Fin 4)
  | endGap (v : Bool) (word : List (Fin 4)) (far : Far)
  | matchGap (v : Bool) (word : List (Fin 4)) (ins : Insertion)
  deriving DecidableEq

@[expose] def walk (back : Bool) (last : Plan) : List (Fin 4) → ℕ → Plan
  | [], _ => last
  | a :: l, j => .step a back j (.guard (j + 2) (walk back last l (j + 1)))

@[expose] def switchPlan (v : Bool) : Plan := if v then .outV else .outS

@[expose] def farPlan : Far → Plan
  | .none => .stop
  | .ordinary => .farR
  | .mellin i c => .farM i c

@[expose] def insertionPlan (p : Plan) : Insertion → Plan
  | .ordinary d => .ordinary d.val (.guard 1 p)
  | .mellin d i c b => .mellin d.val i c b (.guard 1 p)

@[expose] def branch (v : Bool) : ConeCase → Plan
  | .startM a => if v then .guard 0 (.mellin 2 1 false false
      (.guard 1 (.step a true 0 (.guard 2 .stop)))) else .stop
  | .endGap side word far => .guard 0 (if v = side then
      .fork (switchPlan v) (walk true (farPlan far) word 0) else switchPlan v)
  | .matchGap side word ins => .guard 0 (if v = side then
      insertionPlan (walk false (switchPlan v) word.reverse 0) ins else switchPlan v)

/-- Each row gives the intercept and slope above the cutoff followed by exact entries
for the short lengths. Missing entries are zero. Rows are ordered by mark then sector. -/
structure OutputWeights where
  cut : ℕ
  defect : ℤ
  rows : List (List ℤ)

@[expose] def OutputWeights.test (u : OutputWeights) : Test
  | .defect => u.defect
  | .block i c n =>
    let l := u.rows.getD (3 * i.val + c.val) []
    if n < u.cut then l.getD (n + 2) 0 else l.getD 0 0 + l.getD 1 0 * ((n : ℤ) + 1)

/-! The evaluator below combines the three singleton corrections into one dot product.
Only the mark of the input block can contribute a local head. -/

@[expose] def delta (s : Fin 3 → Fin 3) : Test
  | .defect => 1
  | .block i c n => (if i = 0 then (n : ℤ) + 1 else 0) - if c = s i then 1 else 0

private theorem delta_eq (s : Fin 3 → Fin 3) (x : Atom) : delta s x = parabolic s x := by
  cases x with
  | defect => rfl
  | block i c n => fin_cases i <;> simp [delta, parabolic, rankTest, heads, extra]

@[expose] def stepTest (s : Fin 3 → Fin 3) (y : Test) (x : Atom) :=
  let u := fun i => y (.block i (s i) 0)
  let localTerm := match x with
    | .defect => 0
    | .block i c _ =>
      ((if c = s i then 1 else 0) - (if c = flipSector (s i) then 1 else 0)) * u i
  (move s x).eval y + localTerm + delta s x * (u 0 + u 1 + u 2)

private theorem stepTest_eq (a : Fin 4) (y : Test) (x : Atom) :
    stepTest (oddSign a) y x = (conferenceRay a x).eval y := by
  unfold stepTest conferenceRay
  simp only [delta_eq, eval_add, eval_unit, eval_scale]
  cases x with
  | defect => simp [heads]; ring
  | block i c n => fin_cases i <;> simp [heads] <;> ring

@[expose] def legendreTest (y : Test) : Test
  | .defect => 3 * y .defect
  | .block i c 0 => y (.block i c 2)
  | .block i c 1 => y (.block i c 1) + y (.block i c 3)
  | .block i c (n + 2) => y (.block i c n) + y (.block i c (n + 2)) + y (.block i c (n + 4))

private theorem legendreTest_eq (y : Test) (x : Atom) :
    legendreTest y x = (ordinaryRay 3 x).eval y := by
  cases x with
  | defect => rfl
  | block i c n =>
    cases n with
    | zero => simp [legendreTest, ordinaryRay, tensor, series]
    | succ n =>
      cases n with
      | zero => simp [legendreTest, ordinaryRay, tensor, series]
      | succ n =>
        simp [legendreTest, ordinaryRay, tensor, series,
          Nat.sub_eq_zero_of_le (by omega : 3 ≤ n + 2 + 1)]

@[expose] def centered (y : Test) (x : Atom) :=
  y x + (rankTest 0 x - rankTest 1 x) * y (.block 1 0 0)

@[expose] def signedTest (y : Test) (x : Atom) :=
  (mellinLocal 2 x).eval (centered y) +
    delta (evenSign 0) x * (progression 2 0).eval (centered y)

private theorem signedTest_eq (y : Test) (x : Atom) :
    signedTest y x = (mellinRay 2 x).eval y := by
  unfold signedTest
  rw [delta_eq]
  change (rawMellin 2 x).eval (centered y) = _
  generalize h : rawMellin 2 x = s
  unfold mellinRay
  rw [h]
  clear h
  induction s using MonodromyRecord.induction with
  | hz => simp [rk]
  | hu => rfl
  | ha _ _ h k =>
    simp only [eval_add, eval_scale, eval_unit, rk] at h k ⊢
    rw [h, k]
    ring
  | hs _ _ h =>
    simp only [eval_add, eval_scale, eval_unit, rk] at h ⊢
    rw [h]
    ring

@[expose] def Plan.fast (w : Weights) (y : Test) : Plan → Test
  | .outV => legendreTest y
  | .outS => fun x => -1 * signedTest y x
  | .guard j p =>
    let l := w.guards.getD j []
    if l.isEmpty then p.fast w y else fun x => penalty l x + p.fast w y x
  | .step a back j p => fun x =>
    let z := if back then w.gains.getD j 0 else 0
    let term := stepTest (oddSign a) (p.fast w y) x
    if z = 0 then term else delta (oddSign a) x * z + term
  | .ordinary d p => fun x => (ordinaryRay d x).eval (p.fast w y)
  | .mellin d i c e p => fun x => (insertM (unit x) d i c e).eval (p.fast w y)
  | .fork p q => fun x => p.fast w y x + q.fast w y x
  | p => p.pull w y

private theorem fast_eq (p : Plan) (w : Weights) (y : Test) : p.fast w y = p.pull w y := by
  induction p with
  | outV => exact funext (legendreTest_eq y)
  | outS => simp only [Plan.fast, Plan.pull, signedTest_eq]
  | guard j p ih =>
    simp only [Plan.fast, ih, Plan.pull]
    cases w.guards.getD j [] <;> simp [penalty]
  | step a back j p ih =>
    simp only [Plan.fast, ih, Plan.pull, stepTest_eq, delta_eq, gainTerm]
    cases back <;> simp
    split_ifs with h <;> simp [h]
  | ordinary d p ih => simp only [Plan.fast, Plan.pull, ih]
  | mellin d i c e p ih => simp only [Plan.fast, Plan.pull, ih]
  | fork p q ih jh => simp only [Plan.fast, Plan.pull, ih, jh]
  | _ => rfl

@[expose] def verifyBranch (p : Plan) (w : Weights) (u : OutputWeights) :=
  checkTest (fun x => baseTest w x + p.fast w u.test x) (p.bound u.cut)

structure Certificate where
  problem : ConeCase
  v : Weights
  s : Weights
  out : OutputWeights

@[expose] def Certificate.check (t : Certificate) :=
  decide (0 < t.v.strict + t.s.strict) &&
    verifyBranch (branch true t.problem) t.v t.out &&
    verifyBranch (branch false t.problem) t.s t.out

theorem OutputWeights.tail (u : OutputWeights) : Tail u.cut u.test := by
  intro i c n hn
  simp only [Flat, test, ite_eq_right (by omega : ¬ n + 2 < u.cut),
    ite_eq_right (by omega : ¬ n + 1 < u.cut), ite_eq_right (by omega : ¬ n < u.cut)]
  push_cast
  ring

private theorem tail_zero : Tail b (fun _ => 0) := fun _ _ _ _ => rfl

private theorem tail_penalty (l : List (ℕ × ℕ)) : Tail 1 (penalty l) := by
  induction l with
  | nil => exact tail_zero
  | cons a _ ih => exact ih.sub ((tail_phys a.1).mul _)

private theorem tail_gain (w : Weights) (a : Fin 4) (back : Bool) (j : ℕ) :
    Tail b (gainTerm w a back j) := by
  cases back
  · exact tail_zero
  · exact (tail_parabolic _).mul _

theorem Plan.tail (p : Plan) (w : Weights) (hf : Tail b f) :
    Tail (p.bound b) (p.pull w f) := by
  induction p with
  | stop => exact tail_zero
  | outV => exact hf.ordinary 3
  | outS =>
    intro i c n hn
    simp only [Flat, pull, neg_one_mul]
    have h := hf.mellin 2 i c n hn
    simp only [Flat] at h
    omega
  | farR =>
    have h (i : Fin 3) : Tail 0 (farOrd i) :=
      (tail_rank _).sub (((tail_heads _ _).add (tail_heads _ _)).mul _)
    exact (((h 0).mul _).add ((h 1).mul _)).add ((h 2).mul _)
  | farM i c =>
    have h : Tail 0 (farMel i c) := ((tail_rank _).mul _).sub
      ((((tail_rank _).add tail_extra).sub (tail_heads _ _)).mul _)
    exact h.mul _
  | guard j p ih =>
    exact ((tail_penalty _).mono (le_max_left _ _)).add (ih.mono (le_max_right _ _))
  | step a back j p ih => exact (tail_gain w a back j).add (ih.conference a)
  | ordinary d p ih => exact ih.ordinary d
  | mellin d i c e p ih => exact (ih.transport i c e).mellin d
  | fork p q ih jh => exact (ih.mono (le_max_left _ _)).add (jh.mono (le_max_right _ _))

theorem column_tail (p : Plan) (w : Weights) (hf : Tail b f) :
    Tail (p.bound b) (fun x => column p x w f) := by
  have h : Tail (p.bound b) (baseTest w) :=
    ((((tail_rank _).sub (tail_rank _)).mul _).add
      (((tail_rank _).sub (tail_rank _)).mul _)).sub (tail_extra.mul _)
  exact h.add (p.tail w hf)

@[expose] def ConeCase.limit (cut : ℕ) : ConeCase → ℕ
  | .startM _ => cut + 1 + 14
  | .endGap _ l _ | .matchGap _ l _ => cut + l.length + 14

private theorem walk_bound (back : Bool) (p : Plan) (l : List (Fin 4)) (j : ℕ) :
    (walk back p l j).bound b ≤ max 1 (p.bound b) + l.length := by
  induction l generalizing j with
  | nil => simp [walk]
  | cons a l ih =>
    have h := ih (j + 1)
    simp only [walk, Plan.bound, List.length_cons]
    omega

theorem branch_bound (q : ConeCase) (v : Bool) (b : ℕ) :
    (branch v q).bound b + 1 ≤ q.limit b := by
  have sw : (switchPlan v).bound b = b + 2 := by cases v <;> rfl
  cases q with
  | startM a =>
    cases v <;> simp [branch, Plan.bound, shift, ConeCase.limit]
  | endGap side l far =>
    have h := walk_bound (b := b) true (farPlan far) l 0
    rw [show (farPlan far).bound b = 0 by cases far <;> rfl] at h
    simp only [branch, ConeCase.limit]
    split <;> simp only [Plan.bound, sw] <;> omega
  | matchGap side l ins =>
    have h := walk_bound (b := b) false (switchPlan v) l.reverse 0
    rw [sw, List.length_reverse] at h
    simp only [branch, ConeCase.limit]
    split
    · cases ins <;> simp only [insertionPlan, Plan.bound, shift] <;> omega
    · simp only [Plan.bound, sw]
      omega

/-- The length is k, so index k - 1. This holds for every linear test on the output
with affine tails, in particular for each individual field at the chosen cutoff. -/
theorem column_affine_tail (q : ConeCase) (v : Bool) (i c : Fin 3) (k : ℕ)
    (hk : q.limit b ≤ k) (w : Weights) (hf : Tail b f) :
    let col := fun n => column (branch v q) (.block i c (n - 1)) w f
    col (k + 1) - col k = col (q.limit b + 1) - col (q.limit b) := by
  have h := (column_tail (branch v q) w hf).mono
    (show (branch v q).bound b ≤ q.limit b - 1 by have := branch_bound q v b; omega)
  have pos := branch_bound q v b
  let a := fun n => column (branch v q) (.block i c n) w f
  change a (k + 1 - 1) - a (k - 1) = a (q.limit b + 1 - 1) - a (q.limit b - 1)
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    refine Eq.trans ?_ ih
    have e := h i c (k - 1) (by omega)
    simp only [Flat, show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] at e
    exact e

/-- At length limit + n the coefficient of the difference ray is exactly n. -/
theorem column_long (q : ConeCase) (v : Bool) (i c : Fin 3) (n : ℕ)
    (w : Weights) (hf : Tail b f) :
    let col := fun k => column (branch v q) (.block i c (k - 1)) w f
    col (q.limit b + n) = col (q.limit b) +
      n * (col (q.limit b + 1) - col (q.limit b)) := by
  have h := branch_bound q v b
  have ht := (column_tail (branch v q) w hf).mono
    (show (branch v q).bound b ≤ q.limit b - 1 by omega)
  dsimp only
  rw [show q.limit b + n - 1 = q.limit b - 1 + n by omega,
    show q.limit b + 1 - 1 = q.limit b - 1 + 1 by omega]
  exact ht.expand i c n

private theorem plus_eval (r : MonodromyRecord) (f g : Test) :
    r.eval (fun x => f x + g x) = r.eval f + r.eval g := by
  simpa only [one_mul] using r.linear f g 1 1

private theorem minus_eval (r : MonodromyRecord) (f g : Test) :
    r.eval (fun x => f x - g x) = r.eval f - r.eval g := by
  simpa only [one_mul, neg_one_mul, sub_eq_add_neg] using r.linear f g 1 (-1)

private theorem mul_eval (r : MonodromyRecord) (f : Test) (z : ℤ) :
    r.eval (fun x => f x * z) = r.eval f * z := by
  simpa only [mul_comm z, zero_mul, add_zero] using r.linear f extra z 0

private theorem zero_eval (r : MonodromyRecord) : r.eval (fun _ => 0) = 0 := by
  simpa only [zero_mul, add_zero] using r.linear extra extra 0 0

private theorem penalty_nonpos (r : MonodromyRecord) (hr : physical r) (l : List (ℕ × ℕ)) :
    r.eval (penalty l) ≤ 0 := by
  induction l with
  | nil => exact (zero_eval r).le
  | cons a _ ih =>
    rw [penalty, minus_eval, mul_eval]
    exact sub_nonpos.mpr (ih.trans (mul_nonneg (hr _) (Int.natCast_nonneg _)))

private theorem gain_nonpos (w : Weights) (r : MonodromyRecord) (a : Fin 4) (back : Bool)
    (j : ℕ) (h : back = true → (opConference r a).2 ≤ 0) :
    r.eval (gainTerm w a back j) ≤ 0 := by
  cases back
  · exact (zero_eval r).le
  · simp only [gainTerm, ite_true, mul_eval]
    exact mul_nonpos_of_nonpos_of_nonneg (h rfl) (Int.natCast_nonneg _)

theorem Plan.pull_le (w : Weights) (p : Plan) (r : MonodromyRecord) (hp : p.valid r)
    (y : Test) : r.eval (p.pull w y) ≤ (p.output r).eval y := by
  induction p generalizing r with
  | stop => exact (zero_eval r).le
  | outV => exact le_refl _
  | outS =>
    have h := r.linear (fun x => (mellinRay 2 x).eval y) extra (-1) 0
    simp only [zero_mul, add_zero] at h
    exact h.le
  | farR =>
    simp only [pull, plus_eval, mul_eval, output, eval_zero]
    rw [valid] at hp
    have h (i : Fin 3) (n : ℕ) : r.eval (farOrd i) * (-(n : ℤ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hp i) (neg_nonpos.mpr (Int.natCast_nonneg n))
    exact add_nonpos (add_nonpos (h _ _) (h _ _)) (h _ _)
  | farM i c =>
    simp only [pull, mul_eval, output, eval_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hp (neg_nonpos.mpr (Int.natCast_nonneg _))
  | guard j p ih =>
    rw [valid] at hp
    rw [pull, plus_eval, output]
    exact (add_le_of_nonpos_left (penalty_nonpos r hp.1 _)).trans (ih _ hp.2)
  | step a back j p ih =>
    rw [valid] at hp
    rw [pull, plus_eval, output]
    exact (add_le_of_nonpos_left (gain_nonpos w r a back j hp.1)).trans (ih _ hp.2)
  | ordinary d p ih => exact ih (opOrdinary r d) hp
  | mellin d i c e p ih => exact ih (insertM r d i c e) hp
  | fork p q ih jh =>
    rw [valid] at hp
    rw [pull, plus_eval, output, eval_add]
    exact add_le_add (ih r hp.1) (jh r hp.2)

/-- A cofactor before the branch starts. -/
@[expose] def Input (p : Plan) (r : MonodromyRecord) :=
  r.Nonnegative ∧ Balanced r ∧ 0 < r.eval extra ∧ p.valid r

theorem verifyBranch_sound {p : Plan} {w : Weights} {u : OutputWeights}
    (hc : verifyBranch p w u = true) {r : MonodromyRecord} (hr : Input p r) :
    (w.strict : ℤ) ≤ (p.output r).eval u.test := by
  rw [verifyBranch, fast_eq] at hc
  have h := eval_nonneg hr.1 (checkTest_sound (column_tail p w u.tail) hc)
  have hb : r.eval (baseTest w) = -(r.eval extra * w.strict) := by
    have h₁ : r.eval (rankTest 1) = r.eval (rankTest 0) := hr.2.1 1
    have h₂ : r.eval (rankTest 2) = r.eval (rankTest 0) := hr.2.1 2
    unfold baseTest
    simp only [minus_eval, plus_eval, mul_eval, h₁, h₂, sub_self, zero_mul, zero_add,
      zero_sub]
  unfold column at h
  rw [plus_eval, hb] at h
  have e : (w.strict : ℤ) ≤ r.eval extra * w.strict := by
    simpa using mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt hr.2.2.1)
      (Int.natCast_nonneg w.strict)
  have he := p.pull_le w r hr.2.2.2 u.test
  omega

/-- At a start test the unused second branch is the zero map. Its input can always
be chosen to be the first input. The last condition tests equality only through the
cutoff and equality of the two moments in each sector thereafter. -/
@[expose] def Feasible (q : ConeCase) (cut : ℕ) :=
  ∃ v s : MonodromyRecord, Input (branch true q) v ∧ Input (branch false q) s ∧
    ∀ y : OutputWeights, y.cut = cut →
      ((branch true q).output v + (branch false q).output s).eval y.test = 0

theorem Certificate.sound {t : Certificate} (h : t.check = true) :
    ¬ Feasible t.problem t.out.cut := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  rintro ⟨v, s, hv, hs, eq⟩
  have e := add_le_add (verifyBranch_sound h.1.2 hv) (verifyBranch_sound h.2 hs)
  have z := eq t.out rfl
  rw [eval_add] at z
  omega

/-- Reverse words left after the one-letter extension tests. -/
@[expose] def alive : Bool → List (List (Fin 4))
  | true => [[], [0], [2], [0,3], [2,3], [0,3,2], [2,3,0], [0,3,2,0], [2,3,0,2]]
  | false => [[], [1], [1,0], [1,2], [1,3]]

/-- All exclusions for one surviving prefix, in the order of the independent audit. -/
@[expose] def exclusions (v : Bool) (w : List (Fin 4)) : List ConeCase :=
  let extensions := [0,1,2,3].flatMap fun a =>
    if w.getLast? == some a || (alive v).contains (w ++ [a]) then []
    else [ConeCase.endGap v (w ++ [a]) .none]
  let ordinary := if w.isEmpty && v then [] else
    [ConeCase.endGap v w .ordinary, .matchGap v w (.ordinary 2), .matchGap v w (.ordinary 3)]
  let mellin := [0,1,2].flatMap fun i => [false,true].flatMap fun c =>
    let s : Fin 3 := if c then 1 else 0
    if w.getLast?.any (fun a => oddSign a i == s) then [] else
      ConeCase.endGap v w (.mellin i s) :: [2,3,4].flatMap fun d =>
        [false,true].map fun e => ConeCase.matchGap v w (.mellin d i c e)
  extensions ++ ordinary ++ mellin

@[expose] def appendixCases : List ConeCase :=
  [.startM 1, .startM 3] ++ [true,false].flatMap fun v => (alive v).flatMap (exclusions v)

theorem appendixCases_count : appendixCases.length = 409 := by decide +kernel

@[expose] def selectedCases : List ConeCase :=
  appendixCases.filter (fun q => match q with
    | .matchGap .. => false
    | _ => true) ++
    [.matchGap false [] (.ordinary 2), .matchGap false [] (.ordinary 3),
      .matchGap false [] (.mellin 2 1 false false), .matchGap true [0] (.mellin 3 0 true true),
      .matchGap true [0] (.mellin 4 0 true true)]

/-! ## Integer certificates

The table uses the audit column rules. The LP minimizes the sum of absolute weights
at the first successful cutoff among 0, 1, 2, 3, 5, 10, 20. After rational reconstruction
and scaling, only the integer rows below are needed. All computations of the pairings
and of the first differences use kernel reduction.
-/

@[expose] def cases0 : List Certificate :=
  [
    ⟨.startM 1,⟨3,1,1,[[],[],[(9,1)]],[2],[]⟩,⟨0,0,0,[],[],[]⟩,⟨0,0,[]⟩⟩,
    ⟨.startM 3,⟨3,1,1,[[(2,1)]],[1],[]⟩,⟨0,0,0,[],[],[]⟩,⟨0,0,[]⟩⟩,
    ⟨.endGap true [1] .none,⟨200,0,40,[[(0,90)]],[200],[]⟩,⟨0,180,20,[],[],[]⟩,⟨3,30,[[0,-15,
      -40,30,40],[],[],[0,2,-70,-68,-30],[0,16,0,136,200],[],[0,-5,-30,50,70]]⟩⟩,
    ⟨.endGap true [3] .none,⟨18,0,0,[],[6],[]⟩,⟨0,8,4,[],[],[]⟩,⟨0,4,[[0,-2],[],[],[-3,1],[0,2],
      [],[],[0,2]]⟩⟩,
    ⟨.endGap true [] (.mellin 0 0),⟨396,0,0,[[(0,63)]],[],[30]⟩,⟨0,66,33,[],[],[]⟩,⟨3,33,[[0,
      -13,-103,55,150],[],[],[-13,0,-29,-29,-21],[],[],[0,0,-162,-63,99]]⟩⟩,
    ⟨.endGap true [] (.mellin 0 1),⟨990,0,90,[],[],[30]⟩,⟨0,420,120,[],[],[]⟩,⟨3,210,[[0,-25,
      -115,-140,-120],[0,30,0,0,240],[],[0,28,-140,-112],[],[],[-180,0,0,0,-45]]⟩⟩,
    ⟨.endGap true [] (.mellin 1 0),⟨204,0,-6,[[(0,120)]],[],[12]⟩,⟨0,120,24,[],[],[]⟩,⟨5,60,[[0,
      10,-30,-20,0,-40],[0,10,0,0,30,60,60],[0,10,0,0,30,60,60],[0,1,-32,14,24,10,32],[],[],[0,
      2,-48,-36,-34,-72],[0,2,0,0,6,12,12],[0,2,0,0,6,12,12]]⟩⟩,
    ⟨.endGap true [] (.mellin 1 1),⟨18,7,0,[],[],[1]⟩,⟨0,14,2,[[(0,10)]],[],[]⟩,⟨0,2,[[],[],[],
      [-7],[5]]⟩⟩,
    ⟨.endGap true [] (.mellin 2 0),⟨261,0,96,[[(0,30)]],[],[18]⟩,⟨0,50,15,[],[],[]⟩,⟨3,25,[[0,0,
      -105,-30,75],[],[],[0,0,-20,-20,-10],[],[],[26,-13,-80,20,90]]⟩⟩,
    ⟨.endGap true [] (.mellin 2 1),⟨990,0,120,[],[],[30]⟩,⟨0,420,160,[],[],[]⟩,⟨3,210,[[-180,0,
      0,0,-90],[],[],[0,28,-140,-112],[],[],[0,-25,-70,-140,-120],[0,30,0,0,240]]⟩⟩ ]

set_option maxHeartbeats 5000000 in
-- Reduce the explicit column and tail checks for this group of witnesses.
theorem cases0_verified : cases0.all Certificate.check = true := by
  decide +kernel

@[expose] def cases1 : List Certificate :=
  [
    ⟨.endGap true [0,1] .none,⟨45,0,0,[[(0,30)]],[0,30],[]⟩,⟨0,30,10,[],[],[]⟩,⟨3,15,[[-30,5,5,
      10],[],[],[0,2,-10,-8],[],[],[-30,5,-10,-20,-15],[0,5,0,10,5]]⟩⟩,
    ⟨.endGap true [0,2] .none,⟨45,0,0,[[(0,30)]],[0,30],[]⟩,⟨0,30,10,[],[],[]⟩,⟨3,15,[[-30,5,5,
      10],[],[],[0,2,-10,-8],[],[],[-30,5,-10,-20,-15],[0,5,0,10,5]]⟩⟩,
    ⟨.endGap true [0] .ordinary,⟨420,0,0,[[(0,96),(1,42)]],[],[15,51]⟩,⟨0,240,104,[[(0,16)]],[],
      []⟩,⟨0,120,[[0,2],[0,2],[0,2],[-120,6],[],[],[-32],[0,52]]⟩⟩,
    ⟨.endGap true [0] (.mellin 0 1),⟨186,0,5,[[(0,50),(2,6)]],[],[8]⟩,⟨0,60,30,[],[],[]⟩,⟨3,30,
      [[0,-10,-1,40],[],[],[0,4,-20,-16],[],[],[0,0,-30,-60,-9],[0,10,0,0,45]]⟩⟩,
    ⟨.endGap true [0] (.mellin 1 1),⟨990,66,0,[[(0,264)],[],[(3,297)]],[],[66]⟩,⟨0,396,110,[],
      [],[]⟩,⟨5,198,[[0,0,-198,-132,-99,-264],[],[],[0,0,-88,0,132,264,154],[],[],[0,0,-144,-88,
      0,-176],[0,0,0,0,165]]⟩⟩,
    ⟨.endGap true [0] (.mellin 2 0),⟨190,0,42,[[(0,38)]],[],[6]⟩,⟨0,76,10,[],[],[]⟩,⟨0,38,[[],
      [],[],[-38,14],[],[],[0,-14],[0,5]]⟩⟩,
    ⟨.endGap true [2,0] .none,⟨45,0,0,[[(0,30)]],[0,30],[]⟩,⟨0,30,10,[],[],[]⟩,⟨3,15,[[-30,5,
      -15,-20,-10],[0,5,0,10,5],[],[0,2,-10,-8],[],[],[-30,5,0,10,5]]⟩⟩,
    ⟨.endGap true [2,1] .none,⟨45,0,0,[[(0,30)]],[0,30],[]⟩,⟨0,30,10,[],[],[]⟩,⟨3,15,[[-30,5,
      -10,-20,-15],[0,5,0,10,5],[],[0,2,-10,-8],[],[],[-30,5,5,10]]⟩⟩,
    ⟨.endGap true [2] .ordinary,⟨420,0,0,[[(0,96),(3,42)]],[],[0,51,15]⟩,⟨0,240,120,[[(0,16)]],
      [],[]⟩,⟨0,120,[[-32,2],[0,54],[0,2],[-120,6]]⟩⟩,
    ⟨.endGap true [2] (.mellin 0 0),⟨162,0,0,[[(0,42)]],[],[6]⟩,⟨0,60,30,[],[],[]⟩,⟨0,30,[[0,
      -10],[0,5],[],[-30,10]]⟩⟩ ]

set_option maxHeartbeats 5000000 in
-- Reduce the explicit column and tail checks for this group of witnesses.
theorem cases1_verified : cases1.all Certificate.check = true := by
  decide +kernel

@[expose] def cases2 : List Certificate :=
  [
    ⟨.endGap true [2] (.mellin 1 1),⟨90,6,0,[[(0,24)],[],[(1,27)]],[],[6]⟩,⟨0,36,6,[],[],[]⟩,⟨5,
      18,[[0,0,-16,-8,0,-16],[0,0,0,0,15],[],[0,0,-8,0,12,24,14],[],[],[0,0,-18,-12,-6,-24]]⟩⟩,
    ⟨.endGap true [2] (.mellin 2 1),⟨24420,60,6600,[[(0,6560),(2,660)]],[],[1040]⟩,⟨0,7920,1320,
      [],[],[]⟩,⟨3,3960,[[0,0,-3960,-7920,-1320],[0,1315,0,0,5940],[],[0,504,-2640,-2016],[],[],
      [0,-1320,0,5280]]⟩⟩,
    ⟨.endGap true [0,3,0] .none,⟨531,60,54,[],[0,6,174],[]⟩,⟨0,234,84,[],[],[]⟩,⟨5,117,[[0,7,
      -18,-36,0,-90],[],[],[0,0,-78,0,0,0,78],[],[],[0,0,-84,-42,-54,-66],[0,0,0,0,126,72]]⟩⟩,
    ⟨.endGap true [0,3,1] .none,⟨144,0,0,[[(0,96)]],[0,0,48],[]⟩,⟨0,96,32,[],[],[]⟩,⟨5,48,[[0,8,
      -16,-16,0,-32,16],[],[],[0,0,-32,0,0,0,32],[],[],[0,0,-32,-16,-16,-32],[0,3,0,0,48,48]]⟩⟩,
    ⟨.endGap true [0,3] .ordinary,⟨16,0,0,[[],[],[(3,2)]],[],[1,3]⟩,⟨0,8,4,[],[],[]⟩,⟨0,4,[[],
      [],[],[-4],[],[],[],[0,2]]⟩⟩,
    ⟨.endGap true [0,3] (.mellin 0 0),⟨1050,150,25,[[],[],[(3,25)]],[],[25]⟩,⟨0,300,200,[],[],
      []⟩,⟨3,150,[[-300],[],[],[0,0,-100],[],[],[0,25,-200,-100],[0,63,0,0,300]]⟩⟩,
    ⟨.endGap true [0,3] (.mellin 1 0),⟨216,42,9,[[],[],[],[(0,36)]],[],[9]⟩,⟨0,60,30,[],[],[]⟩,
      ⟨3,30,[[-12,-7,-10,34,-3],[],[],[0,4,-20,-16],[],[],[0,0,-27,-54],[0,9,0,0,45]]⟩⟩,
    ⟨.endGap true [0,3] (.mellin 2 0),⟨312,0,10,[[(0,160)],[],[(3,32)],[(0,76)]],[],[22]⟩,⟨0,
      128,76,[],[],[]⟩,⟨2,64,[[-128,16,-16,-4],[],[],[-45,0,-54,-23],[],[],[0,6,0,-16],[0,38]]⟩⟩,
    ⟨.endGap true [2,3,1] .none,⟨144,0,0,[[(0,96)]],[0,0,48],[]⟩,⟨0,96,32,[],[],[]⟩,⟨5,48,[[0,0,
      -32,-16,-32,-32,16],[0,3,0,0,48,48],[],[0,0,-32,0,0,0,32],[],[],[0,8,0,-16,0,-32]]⟩⟩,
    ⟨.endGap true [2,3,2] .none,⟨531,60,66,[],[0,6,174],[]⟩,⟨0,234,72,[],[],[]⟩,⟨5,117,[[0,0,
      -84,-42,-54,-66],[0,0,0,0,126,72],[],[0,0,-78,0,0,0,78],[],[],[0,7,-18,-36,0,-90]]⟩⟩ ]

set_option maxHeartbeats 5000000 in
-- Reduce the explicit column and tail checks for this group of witnesses.
theorem cases2_verified : cases2.all Certificate.check = true := by
  decide +kernel

@[expose] def cases3 : List Certificate :=
  [
    ⟨.endGap true [2,3] .ordinary,⟨16,0,0,[[],[],[(1,2)]],[],[0,3,1]⟩,⟨0,8,4,[],[],[]⟩,⟨0,4,[[],
      [0,2],[],[-4]]⟩⟩,
    ⟨.endGap true [2,3] (.mellin 0 0),⟨156,0,0,[[(0,80)],[],[(1,16)],[(0,38)]],[],[11]⟩,⟨0,64,
      16,[],[],[]⟩,⟨2,32,[[0,3,0,-8],[0,19],[],[-17,0,-27,-17],[],[],[-64,8,-8,-2]]⟩⟩,
    ⟨.endGap true [2,3] (.mellin 1 0),⟨432,84,54,[[],[],[],[(0,72)]],[],[18]⟩,⟨0,120,24,[],[],
      []⟩,⟨3,60,[[0,-2,-56,-112,-24],[0,15,0,0,84],[],[0,8,-40,-32],[],[],[-24,-12,0,72]]⟩⟩,
    ⟨.endGap true [2,3] (.mellin 2 0),⟨1050,150,300,[[],[],[(1,25)]],[],[25]⟩,⟨0,300,0,[],[],
      []⟩,⟨3,150,[[0,25,-200,-100],[0,63,0,0,300],[],[0,0,-100],[],[],[-300]]⟩⟩,
    ⟨.endGap true [0,3,2,1] .none,⟨26,3,9,[[(0,4)]],[0,0,0,12],[]⟩,⟨0,4,2,[],[],[]⟩,⟨5,2,[[-12,
      0,-1,8,0,-4,-3],[],[],[12,-1,-1,2],[],[],[0,0,-3,-10],[0,0,0,0,3]]⟩⟩,
    ⟨.endGap true [0,3,2,3] .none,⟨82,9,18,[[(0,28)]],[0,4,0,32],[]⟩,⟨0,28,12,[],[],[]⟩,⟨10,14,
      [[0,0,0,22,0,-8,1,-10],[],[],[0,0,-11,2,-5,-12,0,14],[],[],[0,0,-7,-28,-5,-4],[0,0,0,0,
      18]]⟩⟩,
    ⟨.endGap true [0,3,2] .ordinary,⟨304,0,0,[[(0,66)],[],[],[(0,2)]],[],[1,16,39]⟩,⟨0,120,32,
      [[(1,24)]],[],[]⟩,⟨2,48,[[0,-20,0,26],[],[],[0,16,-32],[],[],[-56,0,0,-82],[12,16]]⟩⟩,
    ⟨.endGap true [0,3,2] (.mellin 0 0),⟨174,0,0,[[(0,42)],[],[],[],[(1,42)]],[],[12]⟩,⟨0,32,16,
      [],[],[]⟩,⟨2,16,[[20,-13,-8,26],[],[],[-16,8,-8],[],[],[0,0,-5,-42],[0,8]]⟩⟩,
    ⟨.endGap true [0,3,2] (.mellin 1 1),⟨979,81,107,[[(0,79),(1,49)],[],[(3,22)],[(0,7)],[(1,
      23)]],[],[22]⟩,⟨0,320,128,[[(1,64)]],[],[]⟩,⟨2,128,[[0,-64,-48],[],[],[0,32,-96],[],[],[0,
      -16,0,-128],[32,64]]⟩⟩,
    ⟨.endGap true [0,3,2] (.mellin 2 1),⟨640,-96,0,[[(0,560)],[],[],[(0,400)],[(1,320)]],[],
      [80]⟩,⟨0,320,160,[],[],[]⟩,⟨5,160,[[-240,48,-32,16,-96,-128],[0,48,48,96,144,192,240],[0,
      48,48,96,144,192,240],[-160,32,-128,-96,-64,-32],[0,32,32,64,96,128,160],[0,32,32,64,96,
      128,160],[0,0,0,-80],[0,15,0,0,240,240]]⟩⟩ ]

set_option maxHeartbeats 5000000 in
-- Reduce the explicit column and tail checks for this group of witnesses.
theorem cases3_verified : cases3.all Certificate.check = true := by
  decide +kernel

@[expose] def cases4 : List Certificate :=
  [
    ⟨.endGap true [2,3,0,1] .none,⟨208,24,55,[[(0,32)]],[0,0,0,96],[]⟩,⟨0,32,6,[],[],[]⟩,⟨5,16,
      [[0,0,-27,-86,0,-12],[0,0,0,0,15],[],[96,-8,-8,16],[],[],[-96,3,-14,70,9,-20]]⟩⟩,
    ⟨.endGap true [2,3,0,3] .none,⟨82,9,13,[[(0,28)]],[0,4,0,32],[]⟩,⟨0,28,10,[],[],[]⟩,⟨10,14,
      [[0,0,-7,-28,-5,-4],[0,0,0,0,18],[],[0,0,-11,2,-5,-12,0,14],[],[],[0,0,0,22,0,-8,1,-10]]⟩⟩,
    ⟨.endGap true [2,3,0] .ordinary,⟨132,0,37,[[(0,22)],[],[],[(0,10)]],[],[10,3,5]⟩,⟨0,60,2,
      [[(3,12)]],[],[]⟩,⟨2,24,[[-20,-1,0,-28],[6,9],[],[0,8,-16],[],[],[0,-11,-3]]⟩⟩,
    ⟨.endGap true [2,3,0] (.mellin 0 1),⟨640,-96,-144,[[(0,560)],[],[],[(0,400)],[(3,320)]],[],
      [80]⟩,⟨0,320,96,[],[],[]⟩,⟨5,160,[[0,0,-80,-80],[0,15,0,0,240,240],[],[-160,32,-128,-96,
      -64,-32],[0,32,32,64,96,128,160],[0,32,32,64,96,128,160],[-240,48,-32,16,-16,-128],[0,48,
      48,96,144,192,240],[0,48,48,96,144,192,240]]⟩⟩,
    ⟨.endGap true [2,3,0] (.mellin 1 1),⟨958,74,269,[[(0,72),(3,42)],[],[(1,36)],[],[(3,30)]],
      [],[22]⟩,⟨0,320,14,[[(3,64)]],[],[]⟩,⟨2,128,[[0,-23,0,-128],[32,57],[],[0,32,-96],[],[],
      [0,-57,-41]]⟩⟩,
    ⟨.endGap true [2,3,0] (.mellin 2 0),⟨174,0,66,[[(0,42)],[],[],[],[(3,42)]],[],[12]⟩,⟨0,32,0,
      [],[],[]⟩,⟨2,16,[[0,0,-5,-42],[0,8],[],[-16,8,-8],[],[],[20,-13,-8,26]]⟩⟩,
    ⟨.endGap true [0,3,2,0,1] .none,⟨1200,240,195,[[(0,360)],[],[],[],[(1,15)]],[0,0,0,0,420],
      []⟩,⟨0,240,130,[],[],[]⟩,⟨3,120,[[300,-135,-45,270,45],[],[],[0,31,-65,-34,45],[],[],
      [-240,65,-220,-380],[0,0,0,0,195]]⟩⟩,
    ⟨.endGap true [0,3,2,0,2] .none,⟨26,4,2,[[(1,4)],[],[],[(0,1)]],[0,0,0,0,7],[]⟩,⟨0,8,4,[],
      [],[]⟩,⟨2,4,[[0,-2,-1],[],[],[-4,2,-2],[],[],[-4,1,0,-4],[0,2]]⟩⟩,
    ⟨.endGap true [0,3,2,0,3] .none,⟨108,24,33,[[(0,24)]],[0,0,0,0,24],[]⟩,⟨0,24,10,[],[],[]⟩,
      ⟨10,12,[[0,0,-6,30,9,-12,0,-30,-3],[0,0,0,0,9],[],[0,0,-8,0,0,0,8],[],[],[0,0,-19,-38,0,
      -4],[0,0,0,0,15]]⟩⟩,
    ⟨.endGap true [0,3,2,0] .ordinary,⟨644,0,0,[[],[],[],[(0,52)],[(1,192)]],[],[0,73,135]⟩,⟨0,
      184,64,[],[],[]⟩,⟨2,92,[[0,-14,0,156],[],[],[-92,28,-64,-36],[],[],[-56,0,-14,-212],[0,
      32]]⟩⟩ ]

set_option maxHeartbeats 5000000 in
-- Reduce the explicit column and tail checks for this group of witnesses.
theorem cases4_verified : cases4.all Certificate.check = true := by
  decide +kernel

@[expose] def cases5 : List Certificate :=
  [
    ⟨.endGap true [0,3,2,0] (.mellin 0 1),⟨156,0,0,[[],[],[],[(0,12)],[(1,15)],[(3,54)]],[],
      [9]⟩,⟨0,60,24,[],[],[]⟩,⟨1,30,[[12,-7,-1],[0,11],[],[-30,7,-23],[],[],[-12,0,-6],[0,12]]⟩⟩,
    ⟨.endGap true [0,3,2,0] (.mellin 1 1),⟨990,195,90,[[(0,360)],[],[],[(0,180)],[(1,225)]],[],
      [60]⟩,⟨0,180,40,[],[],[]⟩,⟨3,90,[[0,-45,-120,90,135],[],[],[0,52,-20,0,120],[],[],[0,-25,
      -295,-230],[0,0,0,0,60]]⟩⟩,
    ⟨.endGap true [0,3,2,0] (.mellin 2 0),⟨192,0,24,[[],[],[],[(0,14)],[],[(3,36)]],[],[7]⟩,⟨0,
      48,24,[],[],[]⟩,⟨2,24,[[0,-12,-12,12],[],[],[-24,12,-12],[],[],[0,0,0,-36],[0,12]]⟩⟩,
    ⟨.endGap true [2,3,0,2,0] .none,⟨212,25,60,[[(3,37)],[],[],[(0,5)]],[0,0,0,0,60],[]⟩,⟨0,68,
      0,[[(3,12)]],[],[]⟩,⟨2,28,[[-44,2,0,-49],[6,8],[],[-4,14,-14,8],[],[],[0,-14,0,9]]⟩⟩,
    ⟨.endGap true [2,3,0,2,1] .none,⟨90,15,30,[[(0,30)]],[0,0,0,0,30],[]⟩,⟨0,20,0,[],[],[]⟩,⟨3,
      10,[[-20,5,-15,-30,-5],[0,0,0,0,15],[],[0,3,-5,-2,5],[],[],[20,-10,0,20]]⟩⟩,
    ⟨.endGap true [2,3,0,2,3] .none,⟨108,24,15,[[(0,24)]],[0,0,0,0,24],[]⟩,⟨0,24,6,[],[],[]⟩,
      ⟨10,12,[[0,0,-19,-38,0,-4],[0,0,0,0,15],[],[0,0,-8,0,0,0,8],[],[],[0,0,-6,30,9,-12,0,-30,
      -3],[0,0,0,0,9]]⟩⟩,
    ⟨.endGap true [2,3,0,2] .ordinary,⟨168,0,30,[[],[],[],[(0,48)],[(3,42)]],[],[27,15,24]⟩,⟨0,
      48,4,[],[],[]⟩,⟨2,24,[[0,0,0,-48],[0,12],[],[-24,10,-14,-4],[],[],[0,-10,-10,28]]⟩⟩,
    ⟨.endGap true [2,3,0,2] (.mellin 0 0),⟨2022,0,593,[[(3,14)],[],[(1,14)],[(0,126)],[],[(1,
      410)]],[],[79]⟩,⟨0,516,0,[[(3,92)]],[],[]⟩,⟨2,212,[[0,-43,0,-464],[46,86],[],[-28,80,
      -132],[],[],[0,-106,-83,212]]⟩⟩,
    ⟨.endGap true [2,3,0,2] (.mellin 1 1),⟨990,195,135,[[(0,360)],[],[],[(0,180)],[(3,225)]],[],
      [60]⟩,⟨0,180,0,[],[],[]⟩,⟨3,90,[[0,-25,-295,-230],[0,0,0,0,60],[],[0,52,-20,0,120],[],[],
      [0,-45,-120,90,135]]⟩⟩,
    ⟨.endGap true [2,3,0,2] (.mellin 2 1),⟨156,0,0,[[],[],[],[(0,12)],[(3,15)],[(1,54)]],[],
      [9]⟩,⟨0,60,36,[],[],[]⟩,⟨1,30,[[-12,-7,-13],[0,5],[],[-30,7,-23],[],[],[12],[0,18]]⟩⟩ ]

set_option maxHeartbeats 5000000 in
-- Reduce the explicit column and tail checks for this group of witnesses.
theorem cases5_verified : cases5.all Certificate.check = true := by
  decide +kernel

@[expose] def cases6 : List Certificate :=
  [
    ⟨.endGap false [0] .none,⟨6030,0,0,[],[],[]⟩,⟨0,4020,910,[],[2520],[]⟩,⟨3,2010,[[-1440,240,
      240,480],[],[],[0,268,-1340,-1072],[],[],[0,80,-910,700,510],[0,140,-805,-350,105]]⟩⟩,
    ⟨.endGap false [2] .none,⟨6030,0,0,[],[],[]⟩,⟨0,4020,1770,[],[2520],[]⟩,⟨3,2010,[[0,80,-910,
      0,510],[0,140,-805,-350,105],[],[0,268,-1340,-1072],[],[],[-1440,240,240,1180]]⟩⟩,
    ⟨.endGap false [3] .none,⟨15,0,0,[],[],[]⟩,⟨0,14,2,[[(1,4),(3,4)]],[10],[]⟩,⟨0,5,[[],[-3,1],
      [],[-6,2],[],[],[],[-3,1]]⟩⟩,
    ⟨.endGap false [] .ordinary,⟨6,0,0,[],[],[]⟩,⟨0,6,0,[],[],[1,0,1]⟩,⟨0,2,[[],[],[],[-3,1]]⟩⟩,
    ⟨.endGap false [] (.mellin 0 0),⟨111,0,0,[],[],[]⟩,⟨0,0,7,[],[],[7]⟩,⟨3,37,[[-50,10,0,10],
      [],[],[],[],[],[20,1,-42,0,17]]⟩⟩,
    ⟨.endGap false [] (.mellin 0 1),⟨0,0,0,[],[],[]⟩,⟨48,0,0,[],[],[4]⟩,⟨0,0,[[],[-15,5]]⟩⟩,
    ⟨.endGap false [] (.mellin 1 0),⟨72,0,0,[],[],[]⟩,⟨0,48,0,[[(0,20)]],[],[4]⟩,⟨0,24,[[],[],
      [],[-15,5]]⟩⟩,
    ⟨.endGap false [] (.mellin 1 1),⟨166,-42,0,[[(0,92)]],[],[]⟩,⟨0,28,0,[],[],[12]⟩,⟨3,86,
      [[-28,20,-14,-36],[0,20,0,20,50],[0,20,0,20,50],[0,14,22,-12,-50],[0,21,0,0,42],[0,21,0,0,
      42],[-28,0,-10,-36,-36]]⟩⟩,
    ⟨.endGap false [] (.mellin 2 0),⟨111,0,0,[],[],[]⟩,⟨0,0,32,[],[],[7]⟩,⟨3,37,[[20,1,-42,0,
      17],[],[],[],[],[],[-50,10,0,10]]⟩⟩,
    ⟨.endGap false [] (.mellin 2 1),⟨18,0,0,[],[],[]⟩,⟨0,0,4,[],[],[1]⟩,⟨0,6,[[],[],[],[],[],[],
      [],[-6,2]]⟩⟩ ]

set_option maxHeartbeats 5000000 in
-- Reduce the explicit column and tail checks for this group of witnesses.
theorem cases6_verified : cases6.all Certificate.check = true := by
  decide +kernel

@[expose] def cases7 : List Certificate :=
  [
    ⟨.endGap false [1] .ordinary,⟨540,0,0,[],[],[]⟩,⟨0,0,56,[[(1,288)]],[],[45,90,81]⟩,⟨2,180,
      [[0,44,-352],[],[],[],[],[],[0,28,-224]]⟩⟩,
    ⟨.endGap false [1] (.mellin 0 1),⟨54,0,0,[[(0,6)]],[],[]⟩,⟨0,0,0,[[(1,8)],[],[(2,14)]],[],
      [4]⟩,⟨3,20,[[-24,6,-8,6,14],[0,3,0,0,6],[0,3,0,0,6],[0,0,0,0,-6],[],[],[0,0,0,-6,-6]]⟩⟩,
    ⟨.endGap false [1] (.mellin 1 0),⟨102,0,0,[[(0,6)]],[],[]⟩,⟨0,0,8,[[],[],[(2,21)]],[],[6]⟩,
      ⟨2,36,[[0,6,-36,-18],[0,3],[0,3],[0,0,11,-6],[],[],[0,4,-38,-4]]⟩⟩,
    ⟨.endGap false [1] (.mellin 2 1),⟨363,0,0,[[(0,45)]],[],[]⟩,⟨0,0,106,[[(3,52)],[],[(2,85)]],
      [],[26]⟩,⟨3,136,[[0,15,15,-15],[18,18,0,0,45],[0,18,0,18,45],[0,0,0,0,-45],[],[],[-180,30,
      -61,15,46]]⟩⟩,
    ⟨.endGap false [1,0,1] .none,⟨36,0,0,[],[],[]⟩,⟨0,6,8,[],[0,0,18],[]⟩,⟨3,12,[[-24,5,-1,4],
      [],[],[],[],[],[6,1,-14,-10,3]]⟩⟩,
    ⟨.endGap false [1,0,2] .none,⟨36,0,0,[],[],[]⟩,⟨0,8,8,[[],[],[(2,4)]],[0,0,12],[]⟩,⟨0,12,
      [[-12,4],[-3,1],[],[],[],[],[-12,4]]⟩⟩,
    ⟨.endGap false [1,0,3] .none,⟨60,0,-6,[[(0,12)]],[],[]⟩,⟨0,0,28,[],[0,0,24],[]⟩,⟨2,24,[[-24,
      6,6],[-12,6,-6],[0,3],[-24,4,4],[],[],[-48,14,-10,-8],[0,3],[0,3]]⟩⟩,
    ⟨.endGap false [1,0] .ordinary,⟨36,0,0,[],[],[]⟩,⟨0,0,4,[[],[],[(2,14)]],[],[5,7,6]⟩,⟨1,12,
      [[],[],[],[],[],[],[0,2,-16]]⟩⟩,
    ⟨.endGap false [1,0] (.mellin 0 1),⟨72,0,0,[],[],[]⟩,⟨0,0,0,[[],[],[(2,28)]],[],[4]⟩,⟨0,24,
      [[],[-15,5]]⟩⟩,
    ⟨.endGap false [1,0] (.mellin 1 1),⟨399,0,0,[],[],[]⟩,⟨0,0,53,[[],[],[(2,38)]],[],[18]⟩,⟨1,
      133,[[],[],[],[0,0,49],[],[],[0,14,-112]]⟩⟩ ]

set_option maxHeartbeats 5000000 in
-- Reduce the explicit column and tail checks for this group of witnesses.
theorem cases7_verified : cases7.all Certificate.check = true := by
  decide +kernel

@[expose] def cases8 : List Certificate :=
  [
    ⟨.endGap false [1,0] (.mellin 2 0),⟨36,0,0,[],[],[]⟩,⟨0,4,8,[[],[],[(2,3)]],[],[1]⟩,⟨0,12,
      [[],[],[],[],[],[],[-12,4]]⟩⟩,
    ⟨.endGap false [1,2,0] .none,⟨36,0,0,[],[],[]⟩,⟨0,8,8,[[],[],[(2,4)]],[0,0,12],[]⟩,⟨0,12,
      [[-12,4],[],[],[],[],[],[-12,4],[-3,1]]⟩⟩,
    ⟨.endGap false [1,2,1] .none,⟨30,0,0,[],[],[]⟩,⟨0,5,8,[],[0,0,15],[]⟩,⟨3,10,[[5,1,-12,-9,2],
      [],[],[],[],[],[-20,4,0,4]]⟩⟩,
    ⟨.endGap false [1,2,3] .none,⟨30,0,0,[[(0,6)]],[],[]⟩,⟨0,0,4,[],[0,0,12],[]⟩,⟨2,12,[[-24,8,
      -4,-2],[0,3],[0,3],[-12,2,2],[],[],[-12,2,2,-2],[-6,2,-4,-2]]⟩⟩,
    ⟨.endGap false [1,2] .ordinary,⟨36,0,0,[],[],[]⟩,⟨0,0,0,[[],[],[(2,16)]],[],[5,7,6]⟩,⟨1,12,
      [[0,2,-16]]⟩⟩,
    ⟨.endGap false [1,2] (.mellin 0 0),⟨99,0,0,[],[],[]⟩,⟨0,10,15,[[(3,12)],[],[(2,5)]],[],[3]⟩,
      ⟨0,33,[[-30,10]]⟩⟩,
    ⟨.endGap false [1,2] (.mellin 1 1),⟨0,0,0,[],[],[]⟩,⟨266,0,25,[[],[],[(2,38)]],[],[18]⟩,⟨1,
      0,[[0,14,-112],[],[],[0,0,49]]⟩⟩,
    ⟨.endGap false [1,2] (.mellin 2 1),⟨468,0,0,[],[],[]⟩,⟨0,56,84,[[],[],[(2,28)]],[],[12]⟩,⟨0,
      156,[[-168,56],[],[],[],[],[],[],[-45,15]]⟩⟩,
    ⟨.endGap false [1,3,0] .none,⟨1665,-630,0,[[(0,630)]],[],[]⟩,⟨0,690,440,[],[0,0,840],[]⟩,⟨3,
      765,[[-90,0,-540,-240],[],[],[0,242,50,-128],[0,315,0,0,630],[0,315,0,0,630],[-1530,220,
      -440,290,240]]⟩⟩,
    ⟨.endGap false [1,3,1] .none,⟨165,0,0,[[(0,24)]],[],[]⟩,⟨0,54,30,[[],[],[],[(0,6)]],[0,0,
      84],[]⟩,⟨2,63,[[12,8,-40,-20],[0,12],[0,12],[-63,13,-2],[],[],[12,0,-48,-36]]⟩⟩ ]

set_option maxHeartbeats 5000000 in
-- Reduce the explicit column and tail checks for this group of witnesses.
theorem cases8_verified : cases8.all Certificate.check = true := by
  decide +kernel

@[expose] def cases9 : List Certificate :=
  [
    ⟨.endGap false [1,3,2] .none,⟨1665,-630,0,[[(0,630)]],[],[]⟩,⟨0,690,300,[],[0,0,840],[]⟩,⟨3,
      765,[[-1530,220,-440,290,240],[],[],[0,242,50,-128],[0,315,0,0,630],[0,315,0,0,630],[-90,
      0,-540,-240]]⟩⟩,
    ⟨.endGap false [1,3] .ordinary,⟨8,0,0,[[(0,4)]],[],[]⟩,⟨0,0,0,[[],[],[(2,4)]],[],[1,1,2]⟩,
      ⟨3,4,[[-4,2,0,0,2],[0,2,0,0,4],[0,2,0,0,4],[0,0,0,0,-4],[],[],[0,0,0,-4]]⟩⟩,
    ⟨.endGap false [1,3] (.mellin 0 0),⟨579,0,0,[[(0,90)]],[],[]⟩,⟨0,0,0,[[(3,82)],[],[(2,190)],
      [(0,40)]],[],[38]⟩,⟨2,223,[[0,40,-140,-70],[0,45],[0,45],[-180,30,30],[],[],[-30,0,-30,
      -30]]⟩⟩,
    ⟨.endGap false [1,3] (.mellin 1 0),⟨1530,-300,0,[[(0,450)]],[],[]⟩,⟨0,480,150,[],[],[60]⟩,
      ⟨3,660,[[-600,125,-25,100],[0,75,0,0,150],[0,75,0,0,150],[0,106,70,0,-150],[0,150,0,0,
      300],[0,150,0,0,300],[-600,75,0,0,-75]]⟩⟩,
    ⟨.endGap false [1,3] (.mellin 2 0),⟨1917,0,0,[[(0,318)]],[],[]⟩,⟨0,0,354,[[],[],[(2,610)],
      [(0,231)]],[],[122]⟩,⟨2,745,[[-53,106,-106],[0,157,0,8],[0,157,0,8],[-636,106,106],[],[],
      [65,15,-568,-443]]⟩⟩,
    ⟨.matchGap false [] (.ordinary 2),⟨0,-12,0,[[(0,12)]],[],[]⟩,⟨308,378,117,[[(1,168)]],[],
      []⟩,⟨2,4,[[39,0,-90,-51],[],[],[0,12,-72,-18],[0,12,-60,-12],[0,6],[39,0,-6,-51]]⟩⟩,
    ⟨.matchGap false [] (.ordinary 3),⟨0,0,24,[[(0,144)]],[],[]⟩,⟨576,648,168,[],[],[]⟩,⟨1,48,
      [[-192,96],[0,63],[0,63],[-28,0,-88],[],[],[-144,16,-56]]⟩⟩,
    ⟨.matchGap false [] (.mellin 2 1 false false),⟨0,0,0,[],[],[]⟩,⟨8,4,2,[],[],[]⟩,⟨0,0,[[],[],
      [],[-3,1]]⟩⟩,
    ⟨.matchGap true [0] (.mellin 3 0 true true),⟨397,100,0,[[(0,22),(2,54)]],[],[]⟩,⟨0,56,22,
      [[(0,4)]],[],[]⟩,⟨0,28,[[4,2],[],[],[-28],[],[],[-12],[0,11]]⟩⟩,
    ⟨.matchGap true [0] (.mellin 4 0 true true),⟨1344,268,0,[[(0,68),(2,216)]],[],[]⟩,⟨0,168,66,
      [[(0,12)]],[],[]⟩,⟨0,84,[[12,6],[],[],[-84],[],[],[-36],[14,19]]⟩⟩ ]

set_option maxHeartbeats 5000000 in
-- Reduce the explicit column and tail checks for this group of witnesses.
theorem cases9_verified : cases9.all Certificate.check = true := by
  decide +kernel

@[expose] def certified : List Certificate :=
  cases0 ++ cases1 ++ cases2 ++ cases3 ++ cases4 ++
    cases5 ++ cases6 ++ cases7 ++ cases8 ++ cases9

theorem certified_all : certified.all Certificate.check = true := by
  simp only [certified, List.all_append,
    cases0_verified, cases1_verified, cases2_verified, cases3_verified,
    cases4_verified, cases5_verified, cases6_verified, cases7_verified,
    cases8_verified, cases9_verified, Bool.and_true]

set_option maxHeartbeats 1000000 in
-- Compare the sequence of case labels with the independent enumeration.
theorem certified_cases : certified.map Certificate.problem = selectedCases := by
  decide +kernel

theorem selectedCases_count : selectedCases.length = 100 := by decide +kernel

/-- Both starts, all exits and far-end tests, and five representative exact matches. -/
theorem selected_infeasible (q : ConeCase) (hq : q ∈ selectedCases) :
    ∃ cut, ¬ Feasible q cut := by
  rw [← certified_cases, List.mem_map] at hq
  obtain ⟨t, ht, rfl⟩ := hq
  exact ⟨t.out.cut, Certificate.sound (List.all_eq_true.mp certified_all t ht)⟩

/-- In particular, exact agreement of the two switch outputs is impossible. -/
theorem selected_no_match (q : ConeCase) (hq : q ∈ selectedCases) (v s : MonodromyRecord)
    (hv : Input (branch true q) v) (hs : Input (branch false q) s)
    (eq : (branch true q).output v + (branch false q).output s = 0) : False := by
  obtain ⟨cut, h⟩ := selected_infeasible q hq
  exact h ⟨v, s, hv, hs, fun _ _ => by rw [eq, eval_zero]⟩

private theorem insertM_standard (r : MonodromyRecord) (d : ℕ) :
    insertM r d 1 false false = opMellin r d := by
  unfold insertM
  generalize opMellin r d = s
  apply MonodromyRecord.ext
  funext f
  simp only [opTransport, MonodromyRecord.bind]
  congr 1
  funext x
  cases x with
  | defect => rfl
  | block i c n => fin_cases i <;> rfl

/-- Both initial steps that survive stabilizer stripping have strictly positive gain. -/
theorem startM_gain_pos (a : Fin 4) (ha : a = 1 ∨ a = 3) (r : MonodromyRecord)
    (hr : r.Nonnegative) (hb : Balanced r) (he : 0 < r.eval extra) (hp : physical r)
    (hi : physical (opMellin r 2)) (hs : physical (opConference (opMellin r 2) a).1) :
    0 < (opConference (opMellin r 2) a).2 := by
  have e : ConeCase.startM a ∈ selectedCases := by
    rcases ha with rfl | rfl <;> decide +kernel
  by_contra! h
  apply selected_no_match _ e r r
  · refine ⟨hr, hb, he, ?_⟩
    simp [branch, Plan.valid, insertM_standard, hp, hi, h, hs]
  · exact ⟨hr, hb, he, trivial⟩
  · apply MonodromyRecord.ext
    funext y
    simp [branch, Plan.output]

end Paley.Arithmetic
