/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.SignedBernsteinDecoupling
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adaptive certificates for the signed chain

Each site can subdivide independently of the balance and of the other sites.
The packed checker multiplies two rectangular polynomial factors by their transposes.
It tests both signs of the difference from a scalar remainder, simultaneously for
all Bernstein coefficients. The masks leave a spare bit in each digit to detect borrows.
-/

public section

set_option linter.mathlibStandardSet true
set_option autoImplicit false
set_option exponentiation.threshold 1024

namespace Paley.Higher.FinalSigned

open Matrix Finset Paley.Tree Paley.Tree.Cholesky

/-- On a coarse piece the allocation is fixed. Each site's cover need only contain
that piece. At a common endpoint either coarse allocation suffices. -/
theorem signedBordered_of_adaptive_covers {ι : Type*} {κ : ι → Site → Type*}
    {a b : ι → ℝ} {l r : (i : ι) → (p : Site) → κ i p → ℝ}
    {D : ℝ → SignedRow ℝ} (C : ι → ℝ → Site → Square 6) (g : ι → ℚ)
    (cover : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∃ i, s ∈ Set.Icc (a i) (b i))
    (refineSite : ∀ i p s, s ∈ Set.Icc (a i) (b i) → ∃ j, s ∈ Set.Icc (l i p j) (r i p j))
    (bound : ∀ i s, s ∈ Set.Icc (a i) (b i) → CoeffBound (D s) (g i : ℝ))
    (bal : ∀ i s, s ∈ Set.Icc (a i) (b i) → (balance (D s) (C i s)).PosSemidef)
    (blocks : ∀ i p j s, s ∈ Set.Icc (l i p j) (r i p j) →
      (midBlock (D s) (C i s) (g i) p).PosDef)
    (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) : (signedBordered (D s)).PosDef := by
  obtain ⟨i, hi⟩ := cover s hs
  refine signedBordered_posDef_of_decoupled (fun p => ?_) (bal i s hi)
  obtain ⟨j, hj⟩ := refineSite i p s hi
  exact midBlock_posDef (bound i s hi) (blocks i p j s hj) (zNode_box p.2) (kNode_box p.1)

/-- The sparsity needed to identify the two presentations comes from the input data. -/
theorem signedChain_full_of_bordered {x : SignedData ℝ} (hm : CrossSymm x) {s : ℝ}
    (h : (signedBordered (signedChain x s)).PosDef) :
    (signedFull (signedChain x s)).PosDef ∧ (signedX (signedChain x s)).PosDef := by
  have hp := (signedOperator_posDef_iff (signedChain_sparse hm s)).mp h
  exact ⟨(signed_schur_posDef_iff _).mpr hp, hp.1⟩

namespace Adaptive

open BlockCert

variable {n m d : ℕ}

private lemma total_eq (n : ℕ) (f : ℕ → ℤ) : total n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    change total n f + f n = _
    rw [ih, sum_range_succ]

private lemma every_iff (n : ℕ) (p : ℕ → Bool) :
    every n p = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    change (every n p && p n) = true ↔ _
    rw [Bool.and_eq_true, ih, Nat.forall_lt_succ_right]

/-- Place value for a vector of signed coefficients. -/
@[expose] def place (k : ℕ) : ℕ := Nat.shiftLeft 1 (Nat.mul 512 k)

@[expose] def encode (n : ℕ) (f : ℕ → ℤ) : ℤ :=
  total n fun k => (place k : ℤ) * f k

@[expose] def mask (n : ℕ) : ℕ :=
  Nat.rec 0 (fun _ a => 2 ^ 511 - 1 + Nat.shiftLeft a 512) n

@[expose] def positiveDigits (n : ℕ) (z : ℤ) : Bool :=
  decide (0 ≤ z) && Nat.beq (z.toNat &&& mask n) z.toNat

private lemma mask_step {z : ℕ} (h : z &&& mask (n + 1) = z) :
    z % 2 ^ 512 < 2 ^ 511 ∧ (z / 2 ^ 512) &&& mask n = z / 2 ^ 512 := by
  change z &&& ((2 ^ 511 - 1) + (mask n <<< 512)) = z at h
  rw [Nat.shiftLeft_eq, mul_comm] at h
  constructor
  · have hm := congrArg (· % 2 ^ 512) h
    rw [Nat.and_mod_two_pow, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by decide +kernel : 2 ^ 511 - 1 < (2 : ℕ) ^ 512)] at hm
    exact hm ▸ (Nat.lt_of_le_of_lt Nat.and_le_right (by decide +kernel :
      2 ^ 511 - 1 < (2 : ℕ) ^ 511))
  · have ht := congrArg (· >>> 512) h
    rw [Nat.shiftRight_and_distrib, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.add_mul_div_left _ _ (by decide +kernel),
      Nat.div_eq_of_lt (by decide +kernel : 2 ^ 511 - 1 < (2 : ℕ) ^ 512), zero_add] at ht
    exact ht

private lemma place_eq (k : ℕ) : (place k : ℤ) = (2 ^ 512 : ℤ) ^ k := by
  change ((1 <<< (512 * k) : ℕ) : ℤ) = _
  rw [Nat.shiftLeft_eq, one_mul, pow_mul]
  norm_cast

private lemma decode {f : ℕ → ℤ} (h : positiveDigits n (encode n f) = true)
    (hb : ∀ i < n, |f i| ≤ 2 ^ 510) : ∀ i < n, 0 ≤ f i := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    simp only [positiveDigits, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at h
    obtain ⟨hm, ht⟩ := mask_step h.2
    have he := Nat.mod_add_div (encode (n + 1) f).toNat (2 ^ 512)
    have h₀ := abs_le.mp (hb 0 (Nat.succ_pos _))
    have hp : encode (n + 1) f = f 0 + 2 ^ 512 * encode n (fun i => f (i + 1)) := by
      have step (i : ℕ) : (place (i + 1) : ℤ) = 2 ^ 512 * place i := by
        rw [place_eq, pow_succ', place_eq]
      simp only [encode, total_eq, sum_range_succ', step, show place 0 = 1 from rfl,
        Nat.cast_one, one_mul,
        mul_assoc, Finset.mul_sum, add_comm]
    have hd : f 0 = ((encode (n + 1) f).toNat % 2 ^ 512 : ℕ) ∧
        encode n (fun i => f (i + 1)) = ((encode (n + 1) f).toNat / 2 ^ 512 : ℕ) := by
      omega
    rintro (_ | i) hi
    · omega
    apply ih (f := fun j => f (j + 1)) _ (fun j hj => hb _ (Nat.succ_lt_succ hj))
      i (Nat.lt_of_succ_lt_succ hi)
    simp only [positiveDigits, hd.2, Int.natCast_nonneg, decide_true, Bool.true_and,
      Int.toNat_natCast, Nat.beq_eq, ht]

/- The code for one polynomial has 56 bits per coefficient, least degree first.
Biasing every coefficient lets both factors use natural multiplication. -/

abbrev Codes := ℕ → ℕ → ℕ

@[expose] def digit (x k : ℕ) := Nat.land (Nat.shiftRight x (Nat.mul 56 k)) (2 ^ 56 - 1)

@[expose] def coeff (X : Codes) (k : ℕ) : Table :=
  fun i j => (digit (X i j) k : ℤ) - 2 ^ 55

@[expose] def tally (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec 0 (fun i a => Nat.add a (f i)) n

@[expose] def expandCode (m x : ℕ) :=
  tally (m + 1) fun k => Nat.mul (place k) (digit x k)

@[expose] def offset (m : ℕ) := Nat.shiftLeft (tally (m + 1) place) 55

@[expose] def rowSum (n m : ℕ) (X : Codes) (i : ℕ) :=
  tally n fun j => expandCode m (X i j)

/-- All coefficients of one polynomial dot product, including their signs. -/
@[expose] def fastDot (n m : ℕ) (X : Codes) : Table := fun i j =>
  let b := offset m
  let u := tally n fun k => Nat.mul (expandCode m (X i k)) (expandCode m (X j k))
  Int.ofNat (Nat.add u (Nat.mul n (Nat.mul b b))) -
    Int.ofNat (Nat.mul b (Nat.add (rowSum n m X i) (rowSum n m X j)))

private lemma tally_eq (f : ℕ → ℕ) :
    (tally n f : ℤ) = ∑ i ∈ range n, (f i : ℤ) := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    change ((tally n f + f n : ℕ) : ℤ) = _
    rw [Nat.cast_add, ih, sum_range_succ]

private lemma expand_eq (m : ℕ) (X : Codes) (i j : ℕ) :
    encode (m + 1) (fun k => coeff X k i j) = (expandCode m (X i j) : ℤ) - offset m := by
  change _ = _ - ((tally (m + 1) place <<< 55 : ℕ) : ℤ)
  simp only [encode, coeff, total_eq, mul_sub, sum_sub_distrib, expandCode, tally_eq,
    Nat.mul_eq, Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Finset.sum_mul]

private lemma fastDot_eq (n m : ℕ) (X : Codes) (i j : ℕ) :
    fastDot n m X i j = tableProduct n
      (fun u v => encode (m + 1) fun k => coeff X k u v)
      (fun u v => encode (m + 1) fun k => coeff X k u v) i j := by
  simp only [fastDot, tableProduct, total_eq, expand_eq, rowSum, Nat.add_eq, Nat.mul_eq,
    Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_mul, tally_eq, sub_mul, mul_sub,
    sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_const, card_range, nsmul_eq_mul]
  ring

private lemma encode_gram (n m a d : ℕ) (hd : 2 * (m + a) = d) (X : Codes) (i j : ℕ) :
    encode (d + 1) (fun k => gramCoeff n m a (coeff X) k i j) =
      (place a : ℤ) * fastDot n m X i j := by
  have step (l : ℕ) (hl : l ∈ range (m + 1)) :
      (∑ k ∈ range (d + 1), (place k : ℤ) *
        (if l + a ≤ k ∧ k - (l + a) ≤ m then
          tableProduct n (coeff X l) (coeff X (k - (l + a))) i j else 0)) =
      ∑ r ∈ range (m + 1), (place (l + a + r) : ℤ) *
        tableProduct n (coeff X l) (coeff X r) i j := by
    have hl' := mem_range.mp hl
    refine (sum_subset (s₁ := (range (m + 1)).image (l + a + ·)) ?_ ?_).symm.trans ?_
    · intro k hk
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hk
      rw [mem_range] at hr ⊢
      omega
    · intro k _ hk
      rw [ite_eq_right, mul_zero]
      exact fun h => hk (mem_image.mpr ⟨k - (l + a), mem_range.mpr (by omega), by omega⟩)
    · rw [sum_image (by exact fun _ _ _ _ h => Nat.add_left_cancel h)]
      refine sum_congr rfl fun r hr => ?_
      simp only [Nat.add_sub_cancel_left, Nat.le_add_right, true_and,
        ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hr))]
  simp only [encode, gramCoeff, total_eq, Finset.mul_sum]
  rw [sum_comm, sum_congr rfl step, fastDot_eq]
  simp only [encode, tableProduct, total_eq, Finset.mul_sum, Finset.sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  refine sum_congr rfl fun l _ => ?_
  simp only [place_eq, pow_add]
  ring

private lemma gram_symm (n m a : ℕ) (X : ℕ → Table) (k i j : ℕ) :
    gramCoeff n m a X k i j = gramCoeff n m a X k j i := by
  have expand (u v : ℕ) : gramCoeff n m a X k u v =
      ∑ l ∈ range (m + 1), ∑ r ∈ range (m + 1),
        if k = l + a + r then tableProduct n (X l) (X r) u v else 0 := by
    rw [gramCoeff, total_eq]
    refine sum_congr rfl fun l _ => ?_
    split
    · next h =>
      rw [sum_eq_single_of_mem (k - (l + a)) (mem_range.mpr (by omega)),
        ite_eq_left (by omega)]
      exact fun r _ hr => ite_eq_right (by omega)
    · next h =>
      exact (sum_eq_zero fun r hr => ite_eq_right (by have := mem_range.mp hr; omega)).symm
  rw [expand, expand, sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun r _ => ?_
  rw [show r + a + l = l + a + r by omega]
  simp only [tableProduct, total_eq, mul_comm]

private lemma total_bound {f : ℕ → ℤ} {b : ℤ}
    (h : ∀ i < n, |f i| ≤ b) : |total n f| ≤ n * b := by
  rw [total_eq]
  refine (abs_sum_le_sum_abs ..).trans ?_
  simpa only [sum_const, card_range, nsmul_eq_mul] using
    sum_le_sum (s := range n) fun i hi => h i (mem_range.mp hi)

private lemma coeff_bound (X : Codes) (k i j : ℕ) : |coeff X k i j| ≤ 2 ^ 55 := by
  have h : digit (X i j) k ≤ 2 ^ 56 - 1 := Nat.and_le_right
  rw [coeff, abs_le]
  omega

private lemma gram_bound (hn : n ≤ 21) (hm : m ≤ 8) (a : ℕ) (X : Codes) (k i j : ℕ) :
    |gramCoeff n m a (coeff X) k i j| ≤ 2 ^ 118 := by
  have h (l r : ℕ) : |tableProduct n (coeff X l) (coeff X r) i j| ≤ 21 * 2 ^ 110 := by
    refine (total_bound (b := 2 ^ 110) ?_).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by decide +kernel))
    intro v _
    rw [abs_mul]
    exact mul_le_mul (coeff_bound ..) (coeff_bound ..) (abs_nonneg _) (by decide +kernel)
  refine (total_bound (b := 21 * 2 ^ 110) ?_).trans ?_
  · intro l _
    split
    · apply h
    · decide +kernel
  · exact (mul_le_mul_of_nonneg_right (show ((m + 1 : ℕ) : ℤ) ≤ 9 by omega)
      (by decide +kernel : (0 : ℤ) ≤ 21 * 2 ^ 110)).trans (by decide +kernel)

/-! ## Testing the remainder -/

/-- The integer supplied for a matrix entry is the evaluation of its unnormalized
Bernstein coefficients at a power of two. -/
@[expose] def packed (d : ℕ) (A : ℕ → Table) : Table := fun i j =>
  encode (d + 1) fun k => (d.choose k : ℤ) * A k i j

@[expose] def radius (d : ℕ) (e : ℤ) : ℤ :=
  encode (d + 1) fun k => (d.choose k : ℤ) * e

@[expose] def center (e : ℤ) (i j : ℕ) : ℤ := if i = j then 24 * e else 0

/-- Two masks per lower triangular entry suffice, irrespective of degree. -/
@[expose] def check (n m : ℕ) (P : Table) (X Y : Codes) (r e : ℤ) : Bool :=
  let d := 2 * (m + 1)
  decide (n ≤ 21 ∧ m ≤ 7 ∧ 0 ≤ r ∧ r ≤ 2 ^ 320 ∧ 0 < e ∧ e ≤ 2 ^ 320) &&
  (every (d + 1) fun k =>
    let c : ℤ := d.choose k
    decide (0 < c ∧ c ≤ 2 ^ 16 ∧ c * (r / c) = r)) &&
  every n fun i => every (i + 1) fun j =>
    let t := radius d e
    let u := P i j - center t i j -
      r * (fastDot n (m + 1) X i j + (place 1 : ℤ) * fastDot n m Y i j)
    positiveDigits (d + 1) (t + u) && positiveDigits (d + 1) (t - u)

/-- External controls can be checked directly or bounded once at their source. -/
@[expose] def admissible (n d : ℕ) (A : ℕ → Table) : Prop :=
  ∀ k < d + 1, ∀ i < n, ∀ j < n, A k j i = A k i j ∧ |A k i j| ≤ 2 ^ 320

@[expose] def checkInputs (n d : ℕ) (A : ℕ → Table) : Bool :=
  every (d + 1) fun k => every n fun i => every n fun j =>
    decide (A k j i = A k i j ∧ |A k i j| ≤ 2 ^ 320)

theorem admissible_of_checkInputs {A : ℕ → Table} (h : checkInputs n d A = true) :
    admissible n d A := by
  simpa only [admissible, checkInputs, every_iff, decide_eq_true_eq] using h

private def gram (n m : ℕ) (X Y : Codes) (k : ℕ) : Table := fun i j =>
  gramCoeff n (m + 1) 0 (coeff X) k i j + gramCoeff n m 1 (coeff Y) k i j

private def rest (n m : ℕ) (A : ℕ → Table) (X Y : Codes) (r : ℤ) (k : ℕ) : Table :=
  fun i j => A k i j - r / ((2 * (m + 1)).choose k : ℤ) * gram n m X Y k i j

private lemma two_masks {f g : ℕ → ℤ}
    (ha : positiveDigits n (encode n f + encode n g) = true)
    (hb : positiveDigits n (encode n f - encode n g) = true)
    (hf : ∀ k < n, |f k| ≤ 2 ^ 500) (hg : ∀ k < n, |g k| ≤ 2 ^ 500)
    (k : ℕ) (hk : k < n) : |g k| ≤ f k := by
  have h₁ : positiveDigits n (encode n (fun i => f i + g i)) = true := by
    simpa only [encode, total_eq, mul_add, sum_add_distrib] using ha
  have h₂ : positiveDigits n (encode n (fun i => f i - g i)) = true := by
    simpa only [encode, total_eq, mul_sub, sum_sub_distrib] using hb
  have h₃ := decode h₁ (fun i hi => (abs_add_le ..).trans
    ((add_le_add (hf i hi) (hg i hi)).trans (by decide +kernel))) k hk
  have h₄ := decode h₂ (fun i hi => (abs_sub ..).trans
    ((add_le_add (hf i hi) (hg i hi)).trans (by decide +kernel))) k hk
  rw [abs_le]
  omega

private lemma packed_error (n m : ℕ) (A : ℕ → Table) (X Y : Codes) (r e : ℤ)
    (i j : ℕ) (hd : d = 2 * (m + 1)) :
    packed d A i j - center (radius d e) i j -
        r * (fastDot n (m + 1) X i j + (place 1 : ℤ) * fastDot n m Y i j) =
      encode (d + 1) fun k =>
        (d.choose k : ℤ) * (A k i j - center e i j) - r * gram n m X Y k i j := by
  have h₁ := encode_gram n (m + 1) 0 d (by omega) X i j
  rw [show place 0 = 1 from rfl, Nat.cast_one, one_mul] at h₁
  rw [← h₁, ← encode_gram n m 1 d hd.symm]
  have hc : center (radius d e) i j =
      encode (d + 1) (fun k => (d.choose k : ℤ) * center e i j) := by
    unfold center
    split <;> simp only [radius, encode, total_eq, mul_zero, sum_const_zero, Finset.mul_sum,
      mul_left_comm]
  rw [hc]
  simp only [packed, encode, gram, total_eq, mul_sub, mul_add, sum_sub_distrib,
    sum_add_distrib, Finset.mul_sum, mul_left_comm]

private lemma rest_estimate {A : ℕ → Table} {X Y : Codes} {r e : ℤ}
    (ha : admissible n (2 * (m + 1)) A)
    (h : check n m (packed (2 * (m + 1)) A) X Y r e = true)
    {k i j : ℕ} (hk : k < 2 * (m + 1) + 1) (hi : i < n) (hj : j < i + 1) :
    |rest n m A X Y r k i j - center e i j| ≤ e := by
  simp only [check, Bool.and_eq_true, every_iff, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hn, hm, hr, hr', he, he'⟩, hc⟩, h⟩ := h
  have hu := h i hi j hj
  rw [packed_error _ _ _ _ _ _ _ _ _ rfl] at hu
  have hh : |center e i j| ≤ 24 * 2 ^ 320 := by
    unfold center
    split <;> rw [abs_le] <;> omega
  have hc' (l : ℕ) (hl : l < 2 * (m + 1) + 1) :
      |((2 * (m + 1)).choose l : ℤ)| ≤ 2 ^ 16 :=
    (abs_of_pos (hc l hl).1).trans_le (hc l hl).2.1
  have hf := two_masks hu.1 hu.2 (fun l hl => by
    rw [abs_mul, abs_of_pos he]
    exact (mul_le_mul (hc' l hl) he' he.le (by decide +kernel)).trans (by decide +kernel))
    (fun l hl => by
      have hg := (abs_add_le ..).trans (add_le_add
        (gram_bound hn (Nat.succ_le_succ hm) 0 X l i j)
        (gram_bound hn (by omega : m ≤ 8) 1 Y l i j))
      refine (abs_sub ..).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hr]
      have hs := (abs_sub ..).trans (add_le_add (ha l hl i hi j (by omega)).2 hh)
      exact (add_le_add (mul_le_mul (hc' l hl) hs (abs_nonneg _) (by decide +kernel))
        (mul_le_mul hr' hg (abs_nonneg _) (by decide +kernel))).trans (by decide +kernel))
    k hk
  refine le_of_mul_le_mul_left ?_ (hc k hk).1
  rw [← abs_of_pos (hc k hk).1, ← abs_mul, abs_of_pos (hc k hk).1]
  unfold rest
  rw [mul_sub, mul_sub, ← mul_assoc, (hc k hk).2.2, sub_right_comm, ← mul_sub]
  exact hf

private lemma ident_mul (n : ℕ) (M : Table) (i j : ℕ) (hi : i < n) :
    tableProduct n ident M i j = M j i := by
  rw [tableProduct, total_eq, sum_eq_single_of_mem i (mem_range.mpr hi)]
  · simp [ident]
  · intro k _ hk
    simp [ident, Ne.symm hk]

private lemma leaf_sound {n d : ℕ} {C : ℕ → Table}
    (h : (every (d + 1) fun k => dominant n (C k)) = true) :
    checkBernsteinTree (BernsteinTree.leaf (d := d) (n := n) fun _ => ident) C = true := by
  simp only [checkBernsteinTree, every_iff]
  intro k hk
  rw [dite_eq_left hk, checkCongruencePD, every_iff]
  intro i hi
  have he (j : ℕ) (hj : j < n) :
      tableProduct n (tableProduct n ident (flip (C k))) ident i j = C k i j := by
    rw [tableProduct, total_eq, sum_eq_single_of_mem j (mem_range.mpr hj), ident_mul _ _ _ _ hi]
    · simp [ident, flip]
    · intro l _ hl
      simp [ident, Ne.symm hl]
  have hf : total n (fun j => (tableProduct n (tableProduct n ident (flip (C k))) ident i j
      ).natAbs) = total n fun j => ((C k i j).natAbs : ℤ) := by
    rw [total_eq, total_eq]
    exact sum_congr rfl fun j hj => by rw [he j (mem_range.mp hj)]
  rw [hf, he i hi]
  simp only [every_iff, dominant] at h
  simpa only [every_iff] using h k hk i hi

private lemma dominant_of_estimate {C : Table} {e : ℤ} (hn : n ≤ 21) (he : 0 < e)
    (hs : ∀ i < n, ∀ j < n, C j i = C i j)
    (h : ∀ i < n, ∀ j < i + 1, |C i j - center e i j| ≤ e) : dominant n C = true := by
  simp only [dominant, every_iff, Bool.and_eq_true, decide_eq_true_eq]
  intro i hi
  refine ⟨hs i hi, ?_⟩
  have hd := abs_le.mp (h i hi i (by omega))
  simp only [center, ↓reduceIte] at hd
  have hh (j : ℕ) (hj : j ∈ range n) :
      ((C i j).natAbs : ℤ) ≤ e + (if i = j then 24 * e else 0) := by
    rw [Int.natCast_natAbs]
    by_cases hij : j ≤ i
    · have hu := abs_le.mp (h i hi j (by omega))
      unfold center at hu
      rw [abs_le]
      split <;> split_ifs at hu <;> omega
    · rw [← hs i hi j (mem_range.mp hj), ite_eq_right (by omega), add_zero]
      simpa only [center, ite_eq_right (by omega : j ≠ i), sub_zero] using
        h j (mem_range.mp hj) i (by omega)
  rw [total_eq]
  refine (sum_le_sum hh).trans_lt ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  simp only [sum_ite_eq, mem_range, hi, ↓reduceIte]
  have := mul_le_mul_of_nonneg_right (show (n : ℤ) ≤ 21 by omega) he.le
  omega

/-- Soundness for any even degree from 2 through 16. The polynomial square factors
are rectangular, with only n columns, even when the square Gram matrices are much larger. -/
theorem check_posDef {A : ℕ → Table} {X Y : Codes} {q r e : ℤ}
    (hq : 0 < q) (ha : admissible n (2 * (m + 1)) A)
    (h : check n m (packed (2 * (m + 1)) A) X Y r e = true)
    {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (bernsteinPoly (2 * (m + 1)) (fun k => scaled n (A k) q) s).PosDef := by
  have hh := h
  simp only [check, Bool.and_eq_true, every_iff, decide_eq_true_eq] at hh
  obtain ⟨⟨⟨hn, _, hr, _, he, _⟩, hc⟩, _⟩ := hh
  refine checkSquares_posDef (C := rest n m A X Y r) (X := coeff X) (Y := coeff Y)
    hq hr ?_ _ (leaf_sound ?_) s hs
  · simp only [checkSquares, every_iff, decide_eq_true_eq]
    intro k hk i _ j _
    rw [rest, sub_sub_cancel, ← mul_assoc, (hc k hk).2.2]
    rfl
  · rw [every_iff]
    intro k hk
    refine dominant_of_estimate hn he ?_ (fun _ hi _ hj => rest_estimate ha h hk hi hj)
    intro i hi j hj
    unfold rest gram
    rw [(ha k hk i hi j hj).1, gram_symm _ _ _ _ _ j i, gram_symm _ m _ _ _ j i]


end Adaptive

end Paley.Higher.FinalSigned
