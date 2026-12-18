/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Toolkit.UnipotentClebschGordan
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Multiplicative middle convolution on signed monodromy records

We formalize the algebraic consequences of Rojas-León, Corollary 5.7 and
Proposition 6.1. The geometric hypotheses giving those local laws are external.
Indices in records are one less than block lengths.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.Mellin
open MonodromyRecord LaurentPolynomial

abbrev Poly := LaurentPolynomial ℤ

/-- Pair a finite Laurent polynomial with any function on weights. -/
def pair (g : ℤ → ℤ) : Poly →ₗ[ℤ] ℤ where
  toFun p := Finsupp.linearCombination ℤ g p.coeff
  map_add' p q := map_add (Finsupp.linearCombination ℤ g) p.coeff q.coeff
  map_smul' z p := map_smul (Finsupp.linearCombination ℤ g) z p.coeff

@[simp] theorem pair_T (g : ℤ → ℤ) (w : ℤ) : pair g (T w) = g w := by
  change Finsupp.linearCombination ℤ g (Finsupp.single w 1) = _
  simp

private theorem pair_ext {p q : Poly} (h : ∀ g, pair g p = pair g q) : p = q := by
  apply LaurentPolynomial.ext
  intro w
  have aux (z : ℤ) : (if z = 0 then 0 else z) = z := by split <;> simp_all
  simpa [aux, pair, Finsupp.linearCombination_apply, Finsupp.sum, mul_ite] using
    h (fun i => if i = w then 1 else 0)

def euler (u : MonodromyRecord) := rk u 1 + u.eval extra - head u 1 0

/-- Replace one zero weight by the signed endpoint length. -/
def weightRay (x : Atom) : Poly :=
  (rankTest 1 x + extra x - heads 1 0 x) • (T 0 : Poly) +
    match x with
    | .defect => 0
    | .block i c n =>
      if i = 1 ∨ c ≠ 0 then 0
      else T (if i = 0 then -((n : ℤ) + 1) else n + 1) - T 0

theorem represent (u : MonodromyRecord) :
    ∃ p : Poly, ∀ g, pair g p = u.eval (fun x => pair g (weightRay x)) := by
  induction u using MonodromyRecord.induction with
  | hz => exact ⟨0, fun _ => map_zero _⟩
  | hu x => exact ⟨weightRay x, fun _ => rfl⟩
  | ha _ _ h k =>
    obtain ⟨p, hp⟩ := h
    obtain ⟨q, hq⟩ := k
    exact ⟨p + q, fun g => by rw [map_add, hp, hq]; rfl⟩
  | hs z _ h =>
    obtain ⟨p, hp⟩ := h
    exact ⟨z • p, fun g => by rw [map_smul, hp]; rfl⟩

def weightPoly (u : MonodromyRecord) : Poly := (represent u).choose

theorem pair_weightPoly (u : MonodromyRecord) (g : ℤ → ℤ) :
    pair g (weightPoly u) = u.eval (fun x => pair g (weightRay x)) :=
  (represent u).choose_spec g

theorem weightPoly_one (u : MonodromyRecord) :
    pair (fun _ => 1) (weightPoly u) = euler u := by
  rw [pair_weightPoly]
  unfold euler rk head
  induction u using MonodromyRecord.induction with
  | hz => simp
  | hu x =>
    cases x <;> simp [weightRay, apply_ite (pair _), -T_zero, -zsmul_eq_mul]
  | ha _ _ h k => simp only [eval_add, h, k]; ring
  | hs _ _ h => simp only [eval_scale, h]; ring

def mellinKernelPoly (d : ℕ) : Poly :=
  ∑ j ∈ Finset.range d, T (4 * (j : ℤ) - 2 * ((d : ℤ) - 1))

theorem mellinKernelPoly_one : mellinKernelPoly 1 = 1 := by
  simp [mellinKernelPoly]

private theorem eval_series (f : ℕ → MonodromyRecord) (t : Test) (b : ℕ) :
    (series f b).eval t = ∑ j ∈ Finset.range b, (f j).eval t := by
  induction b with
  | zero => simp [series]
  | succ b ih => rw [series, eval_add, ih, Finset.sum_range_succ]

private theorem pair_mul (u : MonodromyRecord) (g : ℤ → ℤ) (p : Poly) :
    pair g (weightPoly u * p) = u.eval (fun x => pair g (weightRay x * p)) := by
  induction u using MonodromyRecord.induction with
  | hz =>
    have e : weightPoly 0 = 0 := pair_ext fun _ => by simp [pair_weightPoly]
    simp [e]
  | hu x =>
    have e : weightPoly (unit x) = weightRay x := pair_ext fun _ => pair_weightPoly _ _
    rw [e, eval_unit]
  | ha u v h k =>
    have e : weightPoly (u + v) = weightPoly u + weightPoly v :=
      pair_ext fun _ => by simp [pair_weightPoly]
    rw [e, add_mul, map_add, h, k, eval_add]
  | hs z u h =>
    have e : weightPoly (z • u) = z • weightPoly u :=
      pair_ext fun _ => by simp [pair_weightPoly, -zsmul_eq_mul]
    rw [e, smul_mul_assoc, map_smul, h, eval_scale, smul_eq_mul]

private def wt (g : ℤ → ℤ) : Test := fun x => pair g (weightRay x)

private theorem wt_block (g : ℤ → ℤ) (w : ℤ) :
    (weightBlock w).eval (wt g) = g w - g 0 := by
  by_cases hw : w = 0
  · subst w; simp [weightBlock, shorten]
  unfold weightBlock
  split <;> cases h : w.natAbs <;>
    simp [shorten, wt, weightRay, rankTest, extra, heads, -T_zero] <;>
    congr 2 <;> omega

private theorem wt_prog (g : ℤ → ℤ) (w : ℤ) (d : ℕ) :
    (progression d w).eval (wt g) =
      pair g (T w * mellinKernelPoly d) - d * g 0 := by
  simp only [progression, eval_series, wt_block, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mellinKernelPoly, Finset.mul_sum, ← T_add, map_sum,
    pair_T, ← add_sub_assoc]

private theorem wt_tensor (g : ℤ → ℤ) (c : Fin 3) (k d : ℕ) :
    (tensor 1 c k d (if c = 0 then 1 else 0)).eval (wt g) = (k : ℤ) * d * g 0 := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (UnipotentCG.sum_lengths k d)
  rw [Fin.sum_univ_eq_sum_range (fun j => UnipotentCG.degree k d j + 1)] at h
  rw [tensor, eval_series, ← Nat.cast_mul, ← h, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hc : c = 0 <;>
    simp [wt, weightRay, rankTest, extra, heads, hc, -T_zero, -zsmul_eq_mul, UnipotentCG.degree]

private theorem wt_ray (g : ℤ → ℤ) (d : ℕ) (x : Atom) :
    (mellinRay d x).eval (wt g) = pair g (weightRay x * mellinKernelPoly d) +
      (rankTest 0 x - rankTest 1 x) * (pair g (mellinKernelPoly d) - d * g 0) := by
  have s : wt g (.block 1 0 0) = 0 := by
    simp [wt, weightRay, heads, rankTest, extra]
  simp only [mellinRay, rawMellin, eval_add, eval_scale, eval_unit, s, mul_zero, add_zero,
    wt_prog, T_zero, one_mul]
  cases x with
  | defect =>
    simp [mellinLocal, wt, weightRay, rankTest, extra, heads, parabolic, -T_zero,
      show (T 0 : Poly) * mellinKernelPoly d = mellinKernelPoly d by rw [T_zero, one_mul]]
  | block i c n =>
    by_cases hi : i = 1
    · subst i
      simp only [mellinLocal, ite_true, wt_tensor]
      simp only [weightRay, true_or, ite_true, add_zero, smul_mul_assoc, map_smul]
      by_cases hc : c = 0 <;>
        simp [hc, parabolic, evenSign, heads, rankTest, extra] <;> ring
    fin_cases i <;> simp at hi
    all_goals
      have hb (m : Fin 3) : wt g (.block m c n) = pair g (weightRay (.block m c n)) := rfl
      by_cases hc : c = 0
      all_goals
        simp [mellinLocal, hc, wt_prog, hb, parabolic, evenSign, heads, rankTest,
        weightRay, extra, -zsmul_eq_mul, sub_mul, -T_zero,
        show (T 0 : Poly) * mellinKernelPoly d = mellinKernelPoly d by rw [T_zero, one_mul]]
    ring

theorem weightPoly_opMellin (u : MonodromyRecord) (hu : Balanced u) (d : ℕ) :
    weightPoly (opMellin u d) = weightPoly u * mellinKernelPoly d := by
  apply pair_ext
  intro g
  rw [pair_weightPoly, pair_mul]
  change u.eval (fun x => (mellinRay d x).eval (wt g)) = _
  simp_rw [wt_ray]
  let a := pair g (mellinKernelPoly d) - d * g 0
  have h (v : MonodromyRecord) (t : Test) :
      v.eval (fun x => t x + (rankTest 0 x - rankTest 1 x) * a) =
        v.eval t + (rk v 0 - rk v 1) * a := by
    unfold rk
    induction v using MonodromyRecord.induction with
    | hz => simp
    | hu => rfl
    | ha _ _ h k => simp only [eval_add, h, k]; ring
    | hs _ _ h => simp only [eval_scale, h]; ring
  rw [h, hu 1, sub_self, zero_mul, add_zero]

/-- Restriction to the ordinary blocks at one. -/
def atOne (u : MonodromyRecord) := u.bind fun x => match x with
  | .defect => 0
  | .block i _ _ => if i = 1 then unit x else 0

def vanishRay : Atom → MonodromyRecord
  | .defect => 0
  | .block i c n =>
    if i = 1 then
      if c = 0 then shorten 1 0 n else unit (.block 1 c n)
    else 0

def vanishAtOne (u : MonodromyRecord) := u.bind vanishRay

/-- The summands have exactly the indices in the basis of UnipotentCG.unipotent. -/
def tensorVanish (v : MonodromyRecord) (d : ℕ) := v.bind fun x => match x with
  | .defect => 0
  | .block _ c n =>
    series (fun j => unit (.block 1 (if d % 2 = 0 then flipSector c else c)
      (UnipotentCG.degree (n + 1) d j))) (min (n + 1) d)

/-- After removing the scalar twist, second differences of tensor nullities give
the multiplicities in the new sector. -/
theorem tensorVanish_nullity (E : Type*) [Field E] [CharZero E] (c : Fin 3) (k d n : ℕ) :
    let s := if d % 2 = 0 then flipSector c else c
    let count : Test := fun x => match x with
      | .block _ b j => if b = s ∧ j = n then 1 else 0
      | .defect => 0
    let nullity := fun r : ℕ =>
      Module.finrank E (LinearMap.ker ((UnipotentCG.productOp E (k + 1) d - 1) ^ r))
    (nullity n : ℤ) + nullity (n + 2) +
      (tensorVanish (unit (.block 1 c k)) d).eval count = 2 * nullity (n + 1) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (UnipotentCG.multiplicity_intrinsic E (k + 1) d n)
  simp only [UnipotentCG.multiplicity] at h
  rw [Fin.sum_univ_eq_sum_range (fun j =>
    if UnipotentCG.degree (k + 1) d j + 1 = n + 1 then 1 else 0)] at h
  by_cases hd : d % 2 = 0 <;>
    simpa [tensorVanish, MonodromyRecord.bind, eval_series, hd] using h

def lengthen (v : MonodromyRecord) := v.bind fun x => match x with
  | .defect => 0
  | .block _ c n => unit (.block 1 c (if c = 0 then n + 1 else n))

def ordinaryFromVanish (v : MonodromyRecord) (r : ℤ) :=
  lengthen v + (r - rk (lengthen v) 1) • unit (.block 1 0 0)

theorem restore (u : MonodromyRecord) :
    ordinaryFromVanish (vanishAtOne u) (rk u 1) = atOne u := by
  ext t
  simp only [ordinaryFromVanish, rk, lengthen, vanishAtOne, atOne, MonodromyRecord.bind,
    eval_add, eval_scale, eval_unit]
  induction u using MonodromyRecord.induction with
  | hz => simp
  | hu x =>
    cases x with
    | defect => simp [vanishRay, rankTest]
    | block i c n =>
      by_cases hi : i = 1 <;> by_cases hc : c = 0 <;> cases n <;>
        simp [vanishRay, hi, hc, shorten, rankTest]
  | ha _ _ h k => simp only [eval_add]; linear_combination h + k
  | hs z _ h => simp only [eval_scale]; linear_combination z * h

private theorem vanish_weight (w : ℤ) (t : Test) :
    (weightBlock w).eval (fun x => (vanishRay x).eval t) = 0 := by
  unfold weightBlock
  split <;> cases w.natAbs <;> simp [shorten, vanishRay]

private theorem vanish_tensor (c : Fin 3) (k d : ℕ) (t : Test) :
    (tensor 1 c k d (if c = 0 then 1 else 0)).eval (fun x => (vanishRay x).eval t) =
      ∑ j ∈ Finset.range (min k d), t (.block 1 c (UnipotentCG.degree k d j)) := by
  by_cases hc : c = 0 <;>
    simp [tensor, eval_series, vanishRay, shorten, hc, UnipotentCG.degree]

theorem vanishAtOne_opMellin (u : MonodromyRecord) (d : ℕ) :
    vanishAtOne (opMellin u d) = tensorVanish (vanishAtOne u) d := by
  ext t
  simp only [vanishAtOne, tensorVanish, opMellin, MonodromyRecord.bind]
  congr 1
  funext x
  have hp (w : ℤ) : (progression d w).eval (fun a => (vanishRay a).eval t) = 0 := by
    simp [progression, eval_series, vanish_weight]
  simp only [mellinRay, rawMellin, eval_add, eval_scale, eval_unit, hp,
    show vanishRay (.block 1 0 0) = 0 from rfl, eval_zero, mul_zero, add_zero]
  cases x with
  | defect => simp [mellinLocal, vanishRay]
  | block i c n =>
    by_cases hi : i = 1
    · subst i
      simp only [mellinLocal, ite_true, vanish_tensor]
      by_cases hc : c = 0 <;> cases n <;> simp [vanishRay, hc, shorten, eval_series]
    · by_cases hc : c = 0
      · simp only [mellinLocal, ite_eq_right hi, ite_eq_left hc, hp]
        simp [vanishRay, hi]
      · simp [mellinLocal, hi, hc, vanishRay]

theorem ordinary_opMellin (u : MonodromyRecord) (d : ℕ) :
    ordinaryFromVanish (tensorVanish (vanishAtOne u) d) (rk (opMellin u d) 1) =
      atOne (opMellin u d) := by
  rw [← vanishAtOne_opMellin, restore]

/-- All endpoint sectors except the trivial one. -/
def other (t : Test) : Test
  | .defect => 0
  | .block i c n => if i = 1 ∨ c = 0 then 0 else t (.block i c n)

private theorem repeat_test (u : MonodromyRecord) (d : ℕ) (t : Test)
    (h₁ : ∀ c n, t (.block 1 c n) = 0)
    (h₀ : ∀ i n, t (.block i 0 n) = 0) :
    (opMellin u d).eval t = d * u.eval t := by
  have hw (w : ℤ) : (weightBlock w).eval t = 0 := by
    unfold weightBlock
    split <;> cases w.natAbs <;> simp [shorten, h₀]
  have hp (w : ℤ) : (progression d w).eval t = 0 := by
    simp [progression, eval_series, hw]
  have hr (x : Atom) : (mellinRay d x).eval t = d * t x := by
    simp only [mellinRay, rawMellin, eval_add, eval_scale, eval_unit, h₁, hp, mul_zero, add_zero]
    cases x with
    | defect => rfl
    | block i c n =>
      by_cases hi : i = 1 <;> by_cases hc : c = 0 <;>
        simp [mellinLocal, hi, hc, hp, tensor, eval_series, h₁, h₀]
  change u.eval (fun x => (mellinRay d x).eval t) = _
  simp_rw [hr]
  simpa using u.linear t t d 0

theorem other_opMellin (u : MonodromyRecord) (d : ℕ) (t : Test) :
    (opMellin u d).eval (other t) = d * u.eval (other t) :=
  repeat_test u d _ (by intros; simp [other]) (by intros; simp [other])

theorem defect_opMellin (u : MonodromyRecord) (d : ℕ) :
    (opMellin u d).eval extra = d * u.eval extra :=
  repeat_test u d _ (by intros; rfl) (by intros; rfl)

def readWeight (t : Test) (w : ℤ) := (weightBlock w).eval t

private theorem decompose (u : MonodromyRecord) (t : Test) :
    u.eval t = pair (readWeight t) (weightPoly u) + u.eval (other t) +
      u.eval extra * t .defect + (atOne u).eval t := by
  rw [pair_weightPoly]
  simp only [atOne, MonodromyRecord.bind]
  have hn (n : ℕ) : readWeight t (-((n : ℤ) + 1)) = t (.block 0 0 n) := by
    unfold readWeight weightBlock
    rw [ite_eq_left (by omega), Int.natAbs_neg]
    rfl
  have hp (n : ℕ) : readWeight t (n + 1) = t (.block 2 0 n) := by
    rfl
  have hz : readWeight t 0 = 0 := rfl
  induction u using MonodromyRecord.induction with
  | hz => simp
  | hu x =>
    cases x with
    | defect => simp [weightRay, other, extra, rankTest, heads, -T_zero, hz]
    | block i c n =>
      fin_cases i <;> by_cases hc : c = 0 <;>
        simp [weightRay, other, hc, extra, rankTest, heads, -T_zero, -zsmul_eq_mul,
          hz, hn, hp, -neg_add_rev]
  | ha _ _ h k => simp only [eval_add]; linear_combination h + k
  | hs z _ h => simp only [eval_scale]; linear_combination z * h

private theorem rank_zero (v : MonodromyRecord) :
    rk v 0 = pair (readWeight (rankTest 0)) (weightPoly v) + v.eval (other (rankTest 0)) := by
  have h : (atOne v).eval (rankTest 0) = 0 := by
    simp only [atOne, MonodromyRecord.bind]
    have e (x : Atom) :
        (match x with
        | .defect => (0 : MonodromyRecord)
        | .block i _ _ => if i = 1 then unit x else 0).eval (rankTest 0) = 0 := by
      cases x with
      | defect => rfl
      | block i c n => by_cases hi : i = 1 <;> simp [hi, rankTest]
    simp_rw [e]
    simpa using v.linear extra extra 0 0
  simpa only [h, show rankTest 0 .defect = 0 from rfl, mul_zero, add_zero, rk] using
    decompose v (rankTest 0)

/-- Sum the absolute negative weights and add the repeated nontrivial rank at zero. -/
def mellinRank (u : MonodromyRecord) (d : ℕ) :=
  pair (readWeight (rankTest 0)) (weightPoly u * mellinKernelPoly d) +
    d * u.eval (other (rankTest 0))

theorem rk_opMellin (u : MonodromyRecord) (hu : Balanced u) (d : ℕ) (i : Fin 3) :
    rk (opMellin u d) i = mellinRank u d := by
  rw [balanced_mellin u hu d i, rank_zero, weightPoly_opMellin u hu, other_opMellin]
  rfl

/-- The endpoint data fix the common rank, hence the singleton count at one. -/
theorem opMellin_eq_of_rojasLeon_rules (u v : MonodromyRecord) (d : ℕ)
    (hu : Balanced u) (hv : Balanced v)
    (hw : weightPoly v = weightPoly u * mellinKernelPoly d)
    (ho : ∀ t, v.eval (other t) = d * u.eval (other t))
    (he : v.eval extra = d * u.eval extra)
    (hm : vanishAtOne v = tensorVanish (vanishAtOne u) d) :
    v = opMellin u d := by
  have hr : rk v 1 = rk (opMellin u d) 1 := by
    rw [hv 1, rank_zero, hw, ho, rk_opMellin u hu]
    rfl
  have h : atOne v = atOne (opMellin u d) := by
    rw [← restore v, hm, hr, ordinary_opMellin]
  ext t
  rw [decompose v, decompose (opMellin u d), hw, ho, he, h, weightPoly_opMellin u hu,
    other_opMellin, defect_opMellin]

theorem weightPoly_comp (u : MonodromyRecord) (hu : Balanced u) (k d : ℕ) :
    weightPoly (opMellin (opMellin u k) d) =
      weightPoly u * (mellinKernelPoly k * mellinKernelPoly d) := by
  rw [weightPoly_opMellin _ (balanced_mellin u hu k), weightPoly_opMellin u hu, mul_assoc]

private theorem kernel_add (k d : ℕ) :
    mellinKernelPoly (k + d) = mellinKernelPoly k * T (-2 * (d : ℤ)) +
      T (2 * (k : ℤ)) * mellinKernelPoly d := by
  simp only [mellinKernelPoly, Finset.sum_range_add, Finset.sum_mul, Finset.mul_sum, ← T_add]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> congr 1 <;> push_cast <;> ring

private theorem kernel_step (k d : ℕ) :
    mellinKernelPoly (k + 1) * mellinKernelPoly (d + 1) =
      mellinKernelPoly k * mellinKernelPoly d + mellinKernelPoly (k + (d + 1)) := by
  rw [kernel_add k 1, kernel_add k (d + 1), mellinKernelPoly_one, mul_one, add_mul,
    ← add_assoc, mul_assoc]
  congr 1
  rw [show d + 1 = 1 + d by omega, kernel_add 1 d, mellinKernelPoly_one, one_mul,
    mul_add, ← T_add, ← mul_assoc, ← T_add]
  push_cast
  rw [T_zero, show -2 + -2 * d = -2 * (1 + (d : ℤ)) by ring]
  ring

/-- The same lengths as in the unipotent tensor basis occur in the kernel product. -/
theorem mellinKernelPoly_mul (k d : ℕ) :
    mellinKernelPoly k * mellinKernelPoly d =
      ∑ j ∈ Finset.range (min k d), mellinKernelPoly (UnipotentCG.degree k d j + 1) := by
  induction k generalizing d with
  | zero => simp [mellinKernelPoly]
  | succ k ih =>
    cases d with
    | zero => simp [mellinKernelPoly]
    | succ d =>
      rw [kernel_step, ih, show min (k + 1) (d + 1) = min k d + 1 by omega,
        Finset.sum_range_succ]
      simp only [UnipotentCG.degree, Nat.succ_sub_succ_eq_sub]
      congr 2
      omega

end Paley.Arithmetic.Mellin
