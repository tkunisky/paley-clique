/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.StaticMatricesCert

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The high interval of the final outer certificate

The three matrix polynomials share the same degree-14 Chebyshev series.
Subtracting two polynomial squares leaves strictly diagonally dominant Bernstein
controls on the entire interval in each case.

To find the factors, subtract $5·10^{-7}I$ from the constant Chebyshev coefficient
and take a spectral factor of the resulting Laurent polynomial at $s = \cos θ$.
Divide this factor by $\exp(7iθ)$ and take its real and imaginary parts.
With $u = (1 + s)/2$ these parts have the forms $X(u)$ and $\sqrt{u(1-u)}Y(u)$.
The tables give their coefficients in the unnormalized Bernstein bases of degrees
seven and six, rounded at scale $10^{10}$.
The exact difference after rounding is stored in `rem`.
All checks below use integer arithmetic and the identity congruence for the remainder.
-/

public section

set_option linter.mathlibStandardSet true

namespace Paley.Higher

open Matrix MeasureTheory Finset Paley.Tree Paley.Tree.Cholesky
open scoped Matrix.Norms.Elementwise

noncomputable section

/-- The static certificate already contains all fifteen coefficients of high38.json
and the adjusted charges of the high interval. -/
abbrev finalHighFull : Mega9OuterParams := finalHigh

theorem finalHighFull_eq : finalHighFull = finalHigh := rfl

theorem finalHighFull_V : finalHighFull.V = chebEval 14 (fun k => finalHighCoeff k) := rfl

theorem finalHigh_V_semicircle_posDef :
    (finalHighFull.R - ∫ t in (-2 : ℝ)..2,
      Quartet.semicircleDensity t • finalHighFull.V (t / 2)).PosDef :=
  finalHigh_R_sub_semicircle_posDef

theorem finalHigh_R_sub_semicircle_full_posDef :
    (finalHighFull.R - ∫ t in (-2 : ℝ)..2,
      Quartet.semicircleDensity t • finalHighFull.V (t / 2)).PosDef :=
  finalHigh_V_semicircle_posDef

namespace HighCert

-- Keep the large kernel reductions sequential to limit peak memory.
set_option Elab.async false

private def ident : Table := fun i j => if i = j then 1 else 0

private def surround (q : ℤ) (X Y : ℕ → Table) (k : ℕ) : Table := fun i j =>
  if i < 9 then
    if j < 9 then finalHighCoeffInt k i j * q else X k i (j - 9)
  else
    if j < 9 then X k j (i - 9) else Y k (i - 9) (j - 9)

/-!
## Integer arithmetic for the three tests

Packing a list of signed coefficients into one integer lets the kernel verify several
equalities with a single multiplication.
The bounds below rule out carries, even for the difference of the two sides.
For conversion we pack a row, and for a Gram product we pack the polynomial variable.
-/

private def bound : ℤ := 10 ^ 60
private def radix : ℤ := 10 ^ 190

private def pack (n : ℕ) (f : ℕ → ℤ) := total n fun k => radix ^ k * f k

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

private lemma unpack_zero {n : ℕ} {f : ℕ → ℤ} (h : pack n f = 0)
    (hb : ∀ i < n, |f i| < radix) : ∀ i < n, f i = 0 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have hs : f 0 + radix * pack n (fun i => f (i + 1)) = 0 := by
      simpa only [pack, total_eq, sum_range_succ', pow_zero, one_mul, pow_succ',
        mul_assoc, ← Finset.mul_sum, add_comm] using h
    have hd : radix ∣ f 0 := ⟨-pack n (fun i => f (i + 1)), by rw [mul_neg]; omega⟩
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
      have ht := (hb 0 (Nat.succ_pos _)).trans_le (le_abs_self radix)
      rw [← Int.natCast_natAbs, ← Int.natCast_natAbs] at ht
      omega)
    rw [hz, zero_add, mul_eq_zero] at hs
    rintro (_ | i) hi
    · exact hz
    exact ih (f := fun k => f (k + 1)) (hs.resolve_left (by decide +kernel))
      (fun k hk => hb _ (Nat.succ_lt_succ hk)) i (Nat.lt_of_succ_lt_succ hi)

private lemma unpack {n : ℕ} {f g : ℕ → ℤ} (h : pack n f = pack n g)
    (hb : ∀ i < n, |f i - g i| < radix) : ∀ i < n, f i = g i := by
  have hz : pack n (fun i => f i - g i) = 0 := by
    simp only [pack, total_eq, mul_sub, sum_sub_distrib, sub_eq_zero] at h ⊢
    exact h
  exact fun i hi => sub_eq_zero.mp (unpack_zero hz hb i hi)

private lemma sum_bound {n : ℕ} {f : ℕ → ℤ} {b : ℤ}
    (h : ∀ i < n, |f i| ≤ b) : |total n f| ≤ n * b := by
  rw [total_eq]
  refine (abs_sum_le_sum_abs ..).trans ?_
  simpa only [sum_const, card_range, nsmul_eq_mul] using
    sum_le_sum (s := range n) fun i hi => h i (mem_range.mp hi)

private def small (d n : ℕ) (A : ℕ → Table) : Bool :=
  every d fun k => every n fun i => every n fun j => decide ((A k i j).natAbs ≤ 10 ^ 60)

private lemma small_iff {d n : ℕ} {A : ℕ → Table} :
    small d n A = true ↔ ∀ k < d, ∀ i < n, ∀ j < n, |A k i j| ≤ bound := by
  simp only [small, every_iff, decide_eq_true_eq, bound, ← Int.natCast_natAbs]
  norm_cast

private def bernWeight (l k : ℕ) : ℤ :=
  (l : ℤ) ^ k * (1 - (l : ℤ)) ^ (14 - k) * (Nat.choose 14 k : ℤ)

private lemma weight_bound : ∀ l : ℕ, l < 15 → ∀ k < 15,
    |nodeT l k| ≤ bound ∧ |bernWeight l k| ≤ bound := by
  have h : (every 15 fun l => every 15 fun k =>
      decide ((nodeT l k).natAbs ≤ 10 ^ 60 ∧ (bernWeight l k).natAbs ≤ 10 ^ 60)) = true := by
    decide +kernel
  simp only [every_iff, decide_eq_true_eq] at h
  simp only [← Int.natCast_natAbs, bound]
  exact_mod_cast h

private def packedRows (n : ℕ) (A : ℕ → Table) (k i : ℕ) := pack n (A k i)

private def conversionTest (n : ℕ) (B A : ℕ → Table) : Bool :=
  small 15 n B && small 15 n A &&
  every 15 fun l => every n fun i =>
    decide (total 15 (fun k => nodeT l k * packedRows n B k i) =
      total 15 (fun k => bernWeight l k * packedRows n A k i))

private lemma pack_row (n i : ℕ) (A : ℕ → Table) (w : ℕ → ℤ) :
    total 15 (fun k => w k * packedRows n A k i) =
      pack n (fun j => total 15 fun k => w k * A k i j) := by
  simp only [packedRows, pack, total_eq, Finset.mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]

private lemma conversion_sound {n : ℕ} {B A : ℕ → Table} (h : conversionTest n B A = true) :
    checkConversion 14 n B A = true := by
  simp only [conversionTest, Bool.and_eq_true, small_iff, every_iff, decide_eq_true_eq] at h
  simp only [checkConversion, every_iff, decide_eq_true_eq]
  intro l hl i hi
  have he := h.2 l hl i hi
  rw [pack_row, pack_row] at he
  apply unpack he
  intro j hj
  have hw := weight_bound l hl
  refine (abs_sub _ _).trans_lt ?_
  refine (add_le_add (sum_bound (b := bound * bound) fun k hk => ?_)
    (sum_bound (b := bound * bound) fun k hk => ?_)).trans_lt ?_
  · rw [abs_mul]
    exact mul_le_mul (hw k hk).1 (h.1.1 k hk i hi j hj) (abs_nonneg _) (by decide +kernel)
  · rw [abs_mul]
    exact mul_le_mul (hw k hk).2 (h.1.2 k hk i hi j hj) (abs_nonneg _) (by decide +kernel)
  · decide +kernel

private def packedGram (n m a : ℕ) (X : ℕ → Table) : Table :=
  let U : Table := fun i j => pack (m + 1) fun k => X k i j
  fun i j => radix ^ a * tableProduct n U U i j

private lemma pack_gram (n m a : ℕ) (hma : m + a = 7) (X : ℕ → Table) (i j : ℕ) :
    pack 15 (fun k => gramCoeff n m a X k i j) = packedGram n m a X i j := by
  have step (l : ℕ) (hl : l ∈ range (m + 1)) :
      (∑ k ∈ range 15, radix ^ k *
        (if l + a ≤ k ∧ k - (l + a) ≤ m then
          tableProduct n (X l) (X (k - (l + a))) i j else 0)) =
      ∑ r ∈ range (m + 1), radix ^ (l + a + r) * tableProduct n (X l) (X r) i j := by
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
  simp only [pack, gramCoeff, total_eq, Finset.mul_sum]
  rw [sum_comm, sum_congr rfl step]
  simp only [packedGram, pack, tableProduct, total_eq, Finset.mul_sum, Finset.sum_mul]
  rw [sum_comm]
  conv_rhs =>
    rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  refine sum_congr rfl fun l _ => ?_
  rw [pow_add, pow_add]
  ring

private def squareTest (n : ℕ) (A C X Y : ℕ → Table) (r : ℤ) : Bool :=
  decide (n ≤ 14 ∧ r.natAbs ≤ 10 ^ 60) &&
  small 15 n A && small 15 n C && small 8 n X && small 7 n Y &&
  every n fun i => every n fun j =>
    decide (pack 15 (fun k => (Nat.choose 14 k : ℤ) * (A k i j - C k i j)) =
      r * (packedGram n 7 0 X i j + packedGram n 6 1 Y i j))

private lemma gram_bound {n m a : ℕ} {X : ℕ → Table} (hn : n ≤ 14) (hm : m ≤ 7)
    (hx : small (m + 1) n X = true) {i j : ℕ} (hi : i < n) (hj : j < n) (k : ℕ) :
    |gramCoeff n m a X k i j| ≤ 8 * (14 * (bound * bound)) := by
  rw [small_iff] at hx
  have ht (l : ℕ) (hl : l < m + 1) (r : ℕ) (hr : r ≤ m) :
      |tableProduct n (X l) (X r) i j| ≤ 14 * (bound * bound) := by
    refine (sum_bound (b := bound * bound) ?_).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by decide +kernel))
    intro v hv
    rw [abs_mul]
    exact mul_le_mul (hx l hl i hi v hv) (hx r (Nat.lt_succ_of_le hr) j hj v hv)
      (abs_nonneg _) (by decide +kernel)
  refine (sum_bound (b := 14 * (bound * bound)) ?_).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hm) (by decide +kernel))
  intro l hl
  split
  · next h => exact ht l hl _ h.2
  · rw [abs_zero]
    decide +kernel

private lemma choose_bound (k : ℕ) (hk : k < 15) : |(Nat.choose 14 k : ℤ)| ≤ bound := by
  rw [abs_of_nonneg (Int.natCast_nonneg _)]
  have h : (every 15 fun i => decide (Nat.choose 14 i ≤ 10 ^ 60)) = true := by decide +kernel
  simp only [every_iff, decide_eq_true_eq] at h
  unfold bound
  exact_mod_cast h k hk

private lemma squares_sound {n : ℕ} {A C X Y : ℕ → Table} {r : ℤ}
    (h : squareTest n A C X Y r = true) : checkSquares n 6 A C X Y r = true := by
  simp only [squareTest, Bool.and_eq_true, every_iff, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hn, hr⟩, ha⟩, hc⟩, hx⟩, hy⟩, hp⟩ := h
  have hr' : |r| ≤ bound := by rw [← Int.natCast_natAbs, bound]; exact_mod_cast hr
  rw [small_iff] at ha hc
  simp only [checkSquares, every_iff, decide_eq_true_eq]
  intro k hk i hi j hj
  have he := hp i hi j hj
  rw [← pack_gram n 7 0 rfl, ← pack_gram n 6 1 rfl] at he
  have expand (f g : ℕ → ℤ) :
      r * (pack 15 f + pack 15 g) = pack 15 (fun l => r * (f l + g l)) := by
    simp only [pack, total_eq, ← sum_add_distrib, Finset.mul_sum, mul_add, mul_left_comm]
  rw [expand] at he
  refine unpack he ?_ k hk
  intro l hl
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_mul, abs_mul]
  have hd := (abs_sub _ _).trans (add_le_add (ha l hl i hi j hj) (hc l hl i hi j hj))
  have hg := (abs_add_le _ _).trans (add_le_add
    (gram_bound (a := 0) hn (by decide : 7 ≤ 7) hx hi hj l)
    (gram_bound (a := 1) hn (by decide : 6 ≤ 7) hy hi hj l))
  exact (add_le_add (mul_le_mul (choose_bound l hl) hd (abs_nonneg _) (by decide +kernel))
    (mul_le_mul hr' hg (abs_nonneg _) (by decide +kernel))).trans_lt (by decide +kernel)

private def dominant (n : ℕ) (M : Table) : Bool :=
  every n fun i => (every n fun j => decide (M j i = M i j)) &&
    decide (total n (fun j => (M i j).natAbs) < 2 * M i i)

private lemma ident_mul (n : ℕ) (M : Table) (i j : ℕ) (hi : i < n) :
    tableProduct n ident M i j = M j i := by
  rw [tableProduct, total_eq, sum_eq_single_of_mem i (mem_range.mpr hi)]
  · simp [ident]
  · intro k _ hk
    simp [ident, Ne.symm hk]

private lemma leaf_sound {n : ℕ} {C : ℕ → Table}
    (h : (every 15 fun k => dominant n (C k)) = true) :
    checkBernsteinTree (BernsteinTree.leaf (d := 14) (n := n) fun _ => ident) C = true := by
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

/-!
## Tables

Each hexadecimal word stores 336 bits, least significant word first.
An entry of width w is biased by $2^{w-1}$.
The two symmetric arrays store only the lower triangle, in row order.
The factors are stored by rows without symmetry.
-/

private def words (u : List ℕ) := u.foldr (fun x y => x + (y <<< 336)) 0

private def entry (w z i : ℕ) : ℤ :=
  Int.ofNat ((z >>> (w * i)) &&& (2 ^ w - 1)) - Int.ofNat (2 ^ (w - 1))

private def triangle (w z : ℕ) : Table := fun i j =>
  let r := max i j
  entry w z (r * (r + 1) / 2 + min i j)

private def rectangle (w n z : ℕ) : Table := fun i j => entry w z (n * i + j)

/-!
## Recovering the outer blocks

The row map $J$ and charge $K$ are cubic in $s$.
The common denominator of the row maps is $10^8$.
The charge uses the same denominator as the full polynomial matrix.
The two checks compare coefficients of $R J$ and $J^T (R-H) J + K$ after clearing denominators.
-/

private def cubic (f : ℕ → ℤ) (s : ℝ) : ℝ :=
  f 0 + s * f 1 + (2 * s ^ 2 - 1) * f 2 + (4 * s ^ 3 - 3 * s) * f 3

private def short (m n : ℕ) (A : ℕ → Table) (q : ℤ) (s : ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  of fun i j => cubic (fun k => A k i j) s / q

private def eval (f : ℕ → ℤ) (s : ℝ) : ℝ :=
  ∑ k ∈ range 15, chebHalf k (2 * s) * f k

private lemma eval_short (f : ℕ → ℤ) (s : ℝ) :
    eval (fun k => if k < 4 then f k else 0) s = cubic f s := by
  rw [eval, show 15 = 4 + 11 from rfl, sum_range_add]
  have hn (k : ℕ) : ¬4 + k < 4 := by omega
  simp only [hn, ite_false, Int.cast_zero, mul_zero, sum_const_zero, add_zero]
  norm_num [sum_range_succ, cubic, chebHalf]
  ring

/-- Twice the product in the Chebyshev basis, by the sum and difference formula. -/
private def twice (x y : ℕ → ℤ) : ℕ → ℤ
  | 0 => 2 * x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3
  | 1 => 2 * (x 0 * y 1 + x 1 * y 0) + x 1 * y 2 + x 2 * y 1 + x 2 * y 3 + x 3 * y 2
  | 2 => 2 * (x 0 * y 2 + x 2 * y 0) + x 1 * y 1 + x 1 * y 3 + x 3 * y 1
  | 3 => 2 * (x 0 * y 3 + x 3 * y 0) + x 1 * y 2 + x 2 * y 1
  | 4 => x 1 * y 3 + x 3 * y 1 + x 2 * y 2
  | 5 => x 2 * y 3 + x 3 * y 2
  | 6 => x 3 * y 3
  | _ => 0

private lemma eval_twice (x y : ℕ → ℤ) (s : ℝ) :
    eval (twice x y) s = 2 * cubic x s * cubic y s := by
  rw [eval, show 15 = 7 + 8 from rfl, sum_range_add]
  have hn (k : ℕ) : twice x y (7 + k) = 0 := by rw [add_comm]; rfl
  simp only [hn, Int.cast_zero, mul_zero, sum_const_zero, add_zero]
  simp only [sum_range_succ, sum_range_zero, twice, cubic, chebHalf]
  push_cast
  ring

private lemma eval_total (F : ℕ → ℕ → ℤ) (s : ℝ) :
    eval (fun k => total 9 (fun l => F l k)) s =
      ∑ l : Fin 9, eval (F l) s := by
  rw [Fin.sum_univ_eq_sum_range (fun l => eval (F l) s)]
  simp only [eval, total_eq, Int.cast_sum, Finset.mul_sum]
  rw [sum_comm]

private def left (A : Table) (J : ℕ → Table) (i j k : ℕ) : ℤ :=
  total 9 fun l => A i l * J k l j

private lemma left_eq (n : ℕ) (A : Table) (J : ℕ → Table) (a q : ℤ) (s : ℝ)
    (i : Fin 9) (j : Fin n) :
    (scaled 9 A a * short 9 n J q s) i j = cubic (left A J i j) s / (a * (q : ℝ)) := by
  simp only [Matrix.mul_apply, scaled, short, of_apply]
  rw [Fin.sum_univ_eq_sum_range
    (fun l => ((A i l : ℝ) / a) * (cubic (fun k => J k l j) s / q))]
  simp only [left, total_eq, cubic, Int.cast_sum, Int.cast_mul, Finset.mul_sum,
    ← sum_add_distrib, Finset.sum_div]
  exact sum_congr rfl fun _ _ => by ring

private def rowDen : ℤ := 100000000

private def diff : Table := fun i j => 3 * finalHighRInt i j - 2000 * finalHighHInt i j

private lemma diff_eq : finalHigh.R - finalHigh.H = scaled 9 diff (3 * mega9Den) := by
  change scaled 9 finalHighRInt mega9Den - scaled 9 finalHighHInt 1500000000000000000000 = _
  ext i j
  simp only [scaled, diff, mega9Den, of_apply, Matrix.sub_apply]
  push_cast
  ring

private def quad (J : ℕ → Table) (i j k : ℕ) : ℤ :=
  total 9 fun l => twice (fun u => J u l i) (left diff J l j) k

private def quadDen : ℤ := 2 * rowDen * (3 * mega9Den * rowDen)

private lemma quad_eq (n : ℕ) (J : ℕ → Table) (s : ℝ) (i j : Fin n) :
    let W := short 9 n J rowDen s
    (Wᵀ * (finalHigh.R - finalHigh.H) * W) i j = eval (quad J i j) s / quadDen := by
  dsimp only
  rw [diff_eq, Matrix.mul_assoc, Matrix.mul_apply]
  unfold quad
  rw [eval_total (fun l => twice (fun u => J u l i) (left diff J l j)), Finset.sum_div]
  refine sum_congr rfl fun l _ => ?_
  rw [eval_twice, left_eq, transpose_apply, short, of_apply]
  simp only [quadDen, Int.cast_mul, Int.cast_ofNat]
  ring

private def checkBlocks (n : ℕ) (J K X Y : ℕ → Table) (q : ℤ) : Bool :=
  (every 9 fun i => every n fun j => every 15 fun k =>
    decide (X k i j * (mega9Den * rowDen) =
      (if k < 4 then left finalHighRInt J i j k else 0) * q)) &&
  every n fun i => every n fun j => every 15 fun k =>
    decide ((Y k i j - (if k < 4 then K k i j else 0)) * quadDen = quad J i j k * q)

private lemma eval_eq {f g : ℕ → ℤ} {q r : ℤ} (hq : 0 < q) (hr : 0 < r)
    (h : ∀ k < 15, f k * r = g k * q) (s : ℝ) : eval f s / q = eval g s / r := by
  apply (div_eq_div_iff (by exact_mod_cast hq.ne') (by exact_mod_cast hr.ne')).mpr
  simp only [eval, Finset.sum_mul]
  refine sum_congr rfl fun k hk => ?_
  rw [mul_assoc, mul_assoc, ← Int.cast_mul, ← Int.cast_mul, h k (mem_range.mp hk)]

private def series (m n : ℕ) (X : ℕ → Table) (q : ℤ) (s : ℝ) :
    Matrix (Fin m) (Fin n) ℝ := of fun i j => eval (fun k => X k i j) s / q

private lemma blocks_eq {n : ℕ} {J K X Y : ℕ → Table} {q : ℤ}
    (hq : 0 < q) (hc : checkBlocks n J K X Y q = true) (s : ℝ) :
    let W := short 9 n J rowDen s
    series 9 n X q s = finalHigh.R * W ∧
    series n n Y q s = Wᵀ * (finalHigh.R - finalHigh.H) * W + short n n K q s := by
  simp only [checkBlocks, Bool.and_eq_true, every_iff, decide_eq_true_eq] at hc
  constructor
  · ext i j
    rw [series, of_apply, show finalHigh.R = scaled 9 finalHighRInt mega9Den by rfl, left_eq,
      ← Int.cast_mul]
    refine (eval_eq (g := fun k => if k < 4 then left finalHighRInt J i j k else 0)
      hq (by decide +kernel) (hc.1 i i.isLt j j.isLt) s).trans ?_
    rw [eval_short]
  · ext i j
    rw [Matrix.add_apply, quad_eq, series, of_apply, short, of_apply, ← sub_eq_iff_eq_add,
      ← sub_div, ← eval_short]
    simp only [eval, ← sum_sub_distrib, ← mul_sub, ← Int.cast_sub]
    exact eval_eq (f := fun k => Y k i j - (if k < 4 then K k i j else 0)) (g := quad J i j)
      hq (by decide +kernel) (hc.2 i i.isLt j j.isLt) s

private lemma outer_eq {n : ℕ} {J K X Y : ℕ → Table} {q b : ℤ}
    (hq : 0 < q) (hb : mega9Den * b = q) (hc : checkBlocks n J K X Y q = true) (s : ℝ)
    (W : Matrix (Fin 9) (Fin n) ℝ) (A : Square n)
    (hw : short 9 n J rowDen s = W) (ha : short n n K q s = A) :
    let e : Fin 9 ⊕ Fin n ≃ Fin (9 + n) := finSumFinEquiv
    (chebEval 14 (fun k => scaled (9 + n) (surround b X Y k) q) s).submatrix e e =
      mega9Outer finalHigh s W A := by
  intro e
  obtain ⟨hx, hy⟩ := blocks_eq hq hc s
  rw [hw] at hx hy
  rw [ha] at hy
  have hl (i : Fin 9) : (e (.inl i)).val = i.val := rfl
  have hr (i : Fin n) : (e (.inr i)).val = 9 + i.val := rfl
  have hn (i : Fin n) : ¬9 + i.val < 9 := by omega
  have hv (x : ℤ) : ((x * b : ℤ) : ℝ) / q = (x : ℝ) / mega9Den := by
    have hne : (b : ℝ) ≠ 0 := by
      exact_mod_cast right_ne_zero_of_mul (hb.trans_ne hq.ne')
    rw [← hb, Int.cast_mul, Int.cast_mul, mul_div_mul_right _ _ hne]
  rw [mega9Outer, ← hx, ← hy, finalHighFull_V]
  ext i j
  cases i <;> cases j <;>
    simp only [submatrix_apply, hl, hr, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, transpose_apply, series, eval, chebEval,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, scaled, of_apply, surround, finalHighCoeff,
      ite_eq_left (Fin.isLt (n := 9) _), ite_eq_right (hn _), Nat.add_sub_cancel_left,
      hv, ← Fin.sum_univ_eq_sum_range, Finset.sum_div, mul_div_assoc]

private theorem outer_posDef {n : ℕ} {J K X Y A C U V : ℕ → Table} {q b r : ℤ}
    {tree : BernsteinTree 14 (9 + n)}
    (hq : 0 < q) (hb : mega9Den * b = q) (hr : 0 ≤ r)
    (hc : checkBlocks n J K X Y q = true)
    (hconv : checkConversion 14 (9 + n) (surround b X Y) A = true)
    (hsq : checkSquares (9 + n) 6 A C U V r = true) (hp : checkBernsteinTree tree C = true)
    {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    {W : Matrix (Fin 9) (Fin n) ℝ} {D : Square n}
    (hw : short 9 n J rowDen s = W) (hd : short n n K q s = D) :
    (mega9Outer finalHigh s W D).PosDef := by
  rw [← outer_eq hq hb hc s W D hw hd, chebEval_eq_bernsteinPoly _ _ q hconv]
  exact (checkSquares_posDef hq hr hsq tree hp s hs).submatrix finSumFinEquiv.injective

namespace Inside

private def denom : ℤ := 231256895056687500000000000000000000000000000000000

private def rows : ℕ → Table
  | 0 => Degree8.readTable [
      [100000000],
      [-59380000],
      [100000000],
      [],
      [59380000],
      [0, 59380000],
      [0, 0, 59380000],
      [0, 0, 0, 59380000],
      [51444883, 44535000]]
  | 1 => Degree8.readTable [
      [],
      [200000000],
      [],
      [200000000],
      [],
      [],
      [],
      [],
      []]
  | 2 => Degree8.readTable [
      [],
      [],
      [200000000],
      [],
      [],
      [],
      [],
      [],
      []]
  | 3 => Degree8.readTable [
      [],
      [],
      [],
      [200000000],
      [],
      [],
      [],
      [],
      []]
  | _ => fun _ _ => 0

private def charge : ℕ → Table
  | 0 => Degree8.readTable [
      [-224592932004416583926350712216380698447898595624796,
       -216573641246996746921522147440977294925000000000000,
       -492965407476738772231116222123498386250000000000,
       1401888043050248874666562015202068490625000000000],
      [-216573641246996746921522147440977294925000000000000,
       2519862581392253136995049998274085322295187500000,
       -670157811313913894943046689363750000000000000000,
       -165100516557788133067521041516250000000000000000],
      [-492965407476738772231116222123498386250000000000,
       -670157811313913894943046689363750000000000000000,
       328414546255120827618840157809375000000000000000,
       -71799171246718879287588862723125000000000000000],
      [1401888043050248874666562015202068490625000000000,
       -165100516557788133067521041516250000000000000000,
       -71799171246718879287588862723125000000000000000,
       122155580428486894085195950175625000000000000000]]
  | 1 => Degree8.readTable [
      [-72955095256595702813106999262781683040323132240000,
       -19319526515705252009883931721675175000000000000000,
       60239615031526775810978191656477000000000000000,
       -189360551757558026722401361176590250000000000000],
      [-19319526515705252009883931721675175000000000000000,
       -1560119194517517336739515979500000000000000000000,
       242170977290846741262520635240000000000000000000,
       65055577439072963326897329266250000000000000000],
      [60239615031526775810978191656477000000000000000,
       242170977290846741262520635240000000000000000000,
       25411903161138853965563516559000000000000000000,
       -20378762659868047167879394998750000000000000000],
      [-189360551757558026722401361176590250000000000000,
       65055577439072963326897329266250000000000000000,
       -20378762659868047167879394998750000000000000000,
       -3692590742624868776321847842625000000000000000]]
  | 2 => Degree8.readTable [
      [23143943092670802081824755027182203438000000000000,
       5281873236697707135830497320292125000000000000000,
       -383018742178466635942479522316072500000000000000,
       157231130985730906144763314762170000000000000000],
      [5281873236697707135830497320292125000000000000000],
      [-383018742178466635942479522316072500000000000000],
      [157231130985730906144763314762170000000000000000]]
  | 3 => Degree8.readTable [
      [-11228317382696018604393194382903295474500000000000,
       -1984037661238683426601279633003425000000000000000,
       188467536441761175720337540038214500000000000000,
       -254929720313645164526829974317434000000000000000],
      [-1984037661238683426601279633003425000000000000000],
      [188467536441761175720337540038214500000000000000],
      [-254929720313645164526829974317434000000000000000]]
  | _ => fun _ _ => 0

-- Normalize the sixteen entries of the cubic charge before adding the quadratic form.
set_option maxHeartbeats 2500000 in
-- The simultaneous entrywise simplification shares the rational calculations.
private theorem charge_eq (s : ℝ) :
    short 4 4 charge denom s = mega9KI finalHigh (2 * s) := by
  rw [← Matrix.ext_iff]
  simp only [mega9KI, mega9KStar, mega9P, mega9Z, mega9J, mega9Fee, mega9Iota, mega9Border,
    Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Fin.sum_univ_succ]
  simp [Fin.forall_fin_succ, short, cubic, charge, denom, Degree8.readTable]
  norm_num [mega9F, mega9K, dotProduct, Fin.sum_univ_succ, finalHigh, finalHighScalars,
      Mega9OuterParams.eff, Mega9Scalars.theta, Mega9Scalars.eff, Mega9Scalars.zeta, mega9Entry,
      scaled, mega9Den, Degree8.readTable, highTarget]
  ring_nf
  simp only [and_self]

-- Identify the nine rows of the map in the cubic Chebyshev basis.
set_option maxHeartbeats 1000000 in
-- Expand all nine rows at once to share reductions of the zero entries.
private theorem rows_eq (s : ℝ) : short 9 4 rows rowDen s = mega9W finalHigh.c (2 * s) := by
  rw [← Matrix.ext_iff]
  rw [finalHigh_params_valid.1]
  simp only [Fin.forall_fin_succ]
  norm_num [short, cubic, rows, rowDen, Degree8.readTable, mega9W]
  repeat' apply And.intro
  all_goals ring

private def cross : ℕ → Table
  | 0 => Degree8.readTable [
      [23494476798267138329777356172886370912500000000000,
       -16331600653731456250746906183303937500000000000000,
       -117931502542443134539109387015493750000000000000,
       422353541088083814801713813304112500000000000000],
      [-2185515466802920749774454257866706545625000000000,
       -5464383702664602918281123777085478125000000000000,
       227185965863536865062690012650450000000000000000,
       235418547188012690405059113528821250000000000000],
      [25437142416135363823900359031955384154562500000000,
       -11222932881139783670198035817550937500000000000,
       -25424952592630746401648422155135000000000000000,
       14130531176053828249349651808667875000000000000],
      [-1612711150779050616988715110988486713125000000000,
       454270464624529453832129810296059375000000000000,
       8963924408813279947617419862018000000000000000,
       -46298939168218457759136346527279000000000000000],
      [80019470647888488418351872067722475974375000000000,
       28411146722904105486251482360275346875000000000000,
       86867355101575359618659898275730000000000000000,
       -1926028347794917750795260474574950000000000000000],
      [27808189915008112510003369903800056643750000000000,
       63260662015240751348918347515767718750000000000000,
       -3265143063979713443984719381344225000000000000000,
       365475858870395864340191549845237500000000000000],
      [-274931641341910151792128824275020008375000000000,
       -3172680168918750274811134913431501875000000000000,
       42437726990277150409205001061888500000000000000000,
       -256060259574360416315690177984606250000000000000],
      [-1335748087214779967797630778928071485125000000000,
       443932466190199820433531022172956875000000000000,
       -256060259574360416315690177984606250000000000000,
       41194652135552604747227718969420000000000000000000],
      [18516840628059219231255709832505600187500000000000,
       40794167546552467573665925370147062500000000000000,
       123283860081284225564779290550297500000000000000,
       104608809759738608124452629770292500000000000000]]
  | 1 => Degree8.readTable [
      [47813767152344838852018076014750000000000000000000],
      [70915130729881221726387848215312500000000000000000],
      [-1451825360841496248833489051287500000000000000000],
      [46499551414390610832903792497812500000000000000000],
      [-14575796098829995380410045361375000000000000000000],
      [-12218481132840446093524301657250000000000000000000],
      [795385282156787285315956323720000000000000000000],
      [636980828628475017332175032002500000000000000000],
      [-6208358323564589735181896507250000000000000000000]]
  | 2 => Degree8.readTable [
      [2294637942957765893325425713125000000000000000000],
      [-392640246175519808959318500675000000000000000000],
      [48947465755255687667640042450000000000000000000000],
      [-1059185114665976439874170550612500000000000000000],
      [-1474562856143148004344548687250000000000000000000],
      [-438170782231281810581568260062500000000000000000],
      [-85634734229136902666380674150000000000000000000],
      [47593570818638694002524930308750000000000000000],
      [533827202709454522921161246637500000000000000000]]
  | 3 => Degree8.readTable [
      [-2621362196204221770861896585250000000000000000000],
      [1414067232258730946221922159062500000000000000000],
      [-1059185114665976439874170550612500000000000000000],
      [45085484182131879886681870338750000000000000000000],
      [1390866191047305604801287743625000000000000000000],
      [846447060303195508616500041000000000000000000000],
      [30191729231435769442968743220000000000000000000],
      [-155941189519092144692274659910000000000000000000],
      [911464387203371313905426959125000000000000000000]]
  | _ => fun _ _ => 0

private def bottom : ℕ → Table
  | 0 => Degree8.readTable [
      [87388631386108502277015653033973751185350202481329,
       24847918647033135102357373578258080354892598125000,
       -490047155691258104902232407373529199802645750000,
       -689327262976176953655477129935149130422435750000],
      [24847918647033135102357373578258080354892598125000,
       58301461207679891050409021023199092365723312500000,
       -2550545961161403810226332779067440950258750000000,
       95737473981855807145444131243511140391250000000],
      [-490047155691258104902232407373529199802645750000,
       -2550545961161403810226332779067440950258750000000,
       25531373815865277250655675201405529415000000000000,
       -225346225267103236672742703897307497750000000000],
      [-689327262976176953655477129935149130422435750000,
       95737473981855807145444131243511140391250000000,
       -225346225267103236672742703897307497750000000000,
       24585050713211844384528450147774309632400000000000]]
  | 1 => Degree8.readTable [
      [-29903855858163077888492623859830441172823132240000,
       -8638061118431804310485681031434850000000000000000,
       948307895261787044995273643219589750000000000000,
       -51241287628209678779781991565325750000000000000],
      [-8638061118431804310485681031434850000000000000000,
       -1560119194517517336739515979500000000000000000000,
       242170977290846741262520635240000000000000000000,
       65055577439072963326897329266250000000000000000],
      [948307895261787044995273643219589750000000000000,
       242170977290846741262520635240000000000000000000,
       25411903161138853965563516559000000000000000000,
       -20378762659868047167879394998750000000000000000],
      [-51241287628209678779781991565325750000000000000,
       65055577439072963326897329266250000000000000000,
       -20378762659868047167879394998750000000000000000,
       -3692590742624868776321847842625000000000000000]]
  | 2 => Degree8.readTable [
      [8197873106649619007213381524391791391250000000000,
       599960612488434470523040647953971875000000000000,
       -596108126630436574216379984918501250000000000000,
       157681509194392140404251822538771250000000000000],
      [599960612488434470523040647953971875000000000000],
      [-596108126630436574216379984918501250000000000000],
      [157681509194392140404251822538771250000000000000]]
  | 3 => Degree8.readTable [
      [-3716605703636464104643631977502478999500000000000,
       192130163989764168425180902897668750000000000000,
       178584701115941313376361583921516000000000000000,
       -260854065168449905029043431433418250000000000000],
      [192130163989764168425180902897668750000000000000],
      [178584701115941313376361583921516000000000000000],
      [-260854065168449905029043431433418250000000000000]]
  | 4 => Degree8.readTable [
      [-2664453734396616090335917510000000000000000000],
      [],
      [],
      []]
  | 5 => Degree8.readTable [
      [40983229170855951288416657550000000000000000000],
      [],
      [],
      []]
  | 6 => Degree8.readTable [
      [-41680659583572844891000928733750000000000000000],
      [],
      [],
      []]
  | _ => fun _ _ => 0

private def coeff := surround 231256895056687500000000000 cross bottom

private def controls0 : ℕ → ℕ
  | 0 => words [
      0xe0ac570ba7537c597776c96ef31d51bdb26c6000200730d0989c805b89701fa176bbbdc2350cc71d8000,
      0x503129363d7350478374461dce34d757fa00020482e02bb7cf3494d3959f497dc5635e14eef7ca000801,
      0x34ec2e368d6f61d7f6eb0257cd602dc0001fbbca6fdc4692a0f1f270b630f5fff18b8aef3f0000800dd7,
      0x24c9aa9297d0677a0124b2b7aa8200020078ac8ad1dac3e918927e8ccb66b362fe5611dc000823f0f302,
      0xd1275b9316b94eed83cf91ef80001fa1a094755289125520fb13b87088f93d731003000081930f999429,
      0x751277955d629fe52b9af80001ff9496f150d28e95713ada9536bc4c4d42b8251000082c24b15d5633be,
      0x5e662e708a3bd342f94000200108928d17c706fb9d264d5eaf790fc235dea400007fdd1c8e7d1aff4b93,
      0xc2c925b21cbda007c00204815502aa618e9b43b1d50e83275d65ac893b440007feaa576258b79537d67f,
      0x0b890208668ba0001ffc4795fc34ff43d8bb72c84634197e9b90340ca0007fe54c2ccc2a671e138ff49c,
      0x40fce90bfd000200168ea95cfabedf1bcde7e2d8940be9675d48b60007ffaddf51c7b7db1139503403b4,
      0x5c03ff1c0020448a48486d8a05f6f07617e05ff4e0724c5a5180008089f91240292072d4c55452619506,
      0x2e860001ffeec7a72ff2df2fef3017eac5f3211d7cdb67c40007ffe0f2832b44630c2a4ffc0013f06d94,
      0xc4001ffe658fd6d6fdfe8fc047701676d7f0a5fc9b0e40007fffbb8c8772a99161717f4529447fb297e1,
      0x01ffc39d5aa7fd971ba3b36dd794d608a5c577c1b00008005196942324826d86f64f10255a553e23ac04,
      0x009df509fc3f1e7633cb68c281ea7c5659740c400080c3e3438a21cb92d8f20224dc366ee20e26310400,
      0x96a66f604deef69f05cd098a59126a002a20000800490be87d9b5c931e25736dd3b706d8455450500020,
      0xbaac527a0b154a82b1aeee98204de22a2000800300f3331ccbba1f21886e2f622d8b55827f1e0001fff4,
      0xb4120f42b5907b090731ae535033e40008001bd81f6482755b1b395f03d2c9f36860f84af0001ffd4763,
      0xb9177c01179e1ccc4ff17155fec00080bdf6664a9dd22d5c79da1be313b21daffc287e8001fffac616df,
      0xa22f94aa4c4d8fae5c9c55d00007ff33f04288c3cf33cc183b01eaf05bde7cf58030001fef4844831cb7,
      0x940f3a358342a523f9a0400080019e1c4d93e1874b483ba2898f737a8e20efe20001ffdc7e2ecda881fe,
      0x0c865082a2790490340008017036acc4de43ecf8367a41a734afa675b888f4001ffebda7f3ff6db72b90,
      0xdb72a4f6832e5f000080005fc21e959a781538dc021f01992ad71a62058002000373b186809a70914973,
      0x8d5ec6888f4c6007fcae5198002031969aff9a3d24031bcf773d37220020372e3ef4222979ab5564e56b,
      0x6b3888eece0080d274db2d6824445f5973c85dcb874426899a11e401fccbf0e172ba0c692b060eaa21d6,
      0xa969cfc0080fb0e70bad067abfc161af5024e5f308f1bd2211801fbf81bcff040a2def2e22c355bf43f9,
      0xdf8e007ffcc0edf6c5a4422304c04395fdafde43b9438e680201a8225bfc9420c1bf76a97f54b5b21608,
      0xf318042a319b78f94394066e1323b24b05e5676dbfce001ffeca1a971dbd16516e96a0754d0fa9716fe1,
      0x7fd34d46cb7487ecb454b17d002177614d9fd5590002058593e7c00a5bb4190560836b77336280af5687,
      0xff822fc31fc51e90a84ad791d5f02cacc9c2ba001ffc42d88f6efb20562d4ae1a2fdc45eef94b5f03000,
      0x3f85db91b8d0495dfbcfac4ed4729dff8ac0020004f9231304764615ae5a0eb9d1948e4e8ca69f0007ff,
      0x744b37a17a7792268860249ede4bd77400202b48e2316e7be2619846844034e390e268abcbe000804dc2,
      0xb40636f826b51cf3c63af5d3048900020004dc29ec9620a0004fc5ac1174ccf72581963b0007ff751106,
      0x8f21b7e4a059f24703510cf0ab48201730eb03b5e4762387735d4f1521fad7d57755f1c8806fa666f47e,
      0x96a6b172fe8caa58a5e9540001fffeb57c4be7184eedaf43235bfcb336f21d26aa00080a3d5f86884c5a,
      0x5da522f24d6951666340001ffffb8be7dba4c2a7e6344948d15ffd9e225606800080009f2d7bf29640ce,
      0xca50e0d0d988f02600020000f374454fb6054818c906788f9db28b8deb5000080000647d339099edbc73,
      0xddf0d8bda27ad800201d097d7e3f05f5064515987d2f5cc2cacc2bb200007ff71047af58a718a4dc25cf,
      0x0bd714d3397c4200015983d4eaecb2643c670df670b285c1e99c5c0007fff4c97718200a458bb488ad35,
      0xdd952edc001ffe16d23dca82588d6183199fd6275c928c36eaf4807ff9f16e0104e553f7222723386ac8,
      0xfea8800200049fafcdfff408a17f8d1423fc06a225f031b40008045cebb8d9eb8aed3fca7bbe74584867,
      0xa00020000279a28aedcdf1f7cf6eef358f101666badd30008000a4f2218afba5418fbbfbf865e9067678,
      0x01ffeaea1e6e21bd56e249694b7bee29cc02384e900007fffdf8f88f99642010292c33516d556bcd1423,
      0xffd325dc608029162ed222b4d777c362f689eb600080010012046aa40781a9ebab04fdec0b1fa43d6f00,
      0x252d23e4c0ad4ce01eaaa7517bb8de962b540008070bf005af6504de472af661ad669ba1d4946c00001f,
      0xd2e62579ab2bdd62450148b3e5c83a3a78807fff662c13ff3650f95da42802f0e7ba8ae8a441fe420001,
      0x70b68e4c5e84418d8c3894484f91220007fff7063c3b00735dff9768e0a7c00579dd50f8e9002000055f,
      0x00000000000000000000000000000000000000000000000000000000000000000000000002010d305622]
  | 1 => words [
      0x27ca4924c80c0d691f2e88005e17ca6067d6a00020020a7ae61cdf5426545bf52d26c6191bee0af20000,
      0x8293f77d0ec3e88b9f968a187d2bcd2c8c00020447a651eb6ba603d8948aae955f25c5c5d1543a000800,
      0xfb815740c9d9abf3afb0346d81d56680001fa4db60f4f27638f9837eaf618e2158fa4a386f00007fa1d0,
      0xde0961db0df8eec334c480071a1800020003415de20b94e0654d765411f111227d2367a80007ef47bc47,
      0x0dc8105f9f48ae08102f1d09c0001fb8797966701049096acfa1881bb5c7b9d481a5000080b6c11e7635,
      0x458d87e08eae8b1c7734ba0001ffaf19e947ae240a6536fd91a07d9f24e09545e80007ed3012c9fb575e,
      0xf4faa90e4d5b7d6f8880002004a6a9aad4a1c00b2bf77aa845926f3d3a674300007ff715400e2c0d1666,
      0x236b976faa442e82400204c76c70c637765cf41810014b0b5cb59a4931540008012511ba0fba881a7054,
      0x550cd753e572c0001ffba9d9d493cc60b563f309583737596c684ad980007fe582325c0fb281d7fdd299,
      0x488630dbc70001ffef3d7d9fd448feed5f9473341ab8a58672511200080025d59b9eb520304e60573ddb,
      0xe68571080020447a3b9028bb2eff320213863dde56628e7c196000808ce2680d3a3af10b459291d3e0e8,
      0xaa0200020006c4b51ee1d908508436276d9612513225da2c000800137bfd8223618dacadafeee0b47900,
      0x38002000ece4eb625f45277f1cc2eac366ce67758ee94000800c903bbb750c20cb1e194db5dfe4ca8788,
      0x01ffc470bdb12abdc38754061cad3477ba3efcd66e0008002dc762cb0b34240410ce45b93d89cc3b34a7,
      0x0068e8f0586d0a15479ad0ec96862ea1b4edfb800080c3272653f72a42da041213057ad0d475923cc900,
      0xd36a863fee19058ce719c62203bc9954a1600008001e62865d475292bcd53c5196859c01a819ac900020,
      0xebc74a931468ae89135fecc37ac651ec800080012b13adcded33b58eb66cce7d9d4839f827040001fff6,
      0x24541b34931c707131081dfeb5b8b000080019fae9529abfbea3e1b02b94bf8926c5129500001ffd7227,
      0x495d874709ac55df7ddacb5b56000080bdbc52e52707c8fef341e6be5d7922ef5f7ade8001fffbd934ce,
      0x777067cee57846f8fe5fbd980007ff895d1a859be9413d1b2f3be7c4d086d98096b0001ff11c12454f52,
      0x38c451606a0b5bec7478c0007fef4458e9b84adef76f15a3bd985ca6e0c1da48000200851607eaf8c3bd,
      0x2828425aaa8f8cc3ac0008016dc88e58729269cfe0778294b053a3c8be8a20001ffe3781fd16a58dc243,
      0x5b3e7ed991382880008000ccf9965036365a24556283b271f5ff25ffa10001ffff05a61241b8acd24092,
      0x5a6bf9c5dd8c6007fd0c6ca5579e67f2fac7a42eff555f19ed585f220020366609ee472fd36dc24b99b6,
      0x873436dcce0080819c3e3061d5669327bb918e776131d6403711e401fd5135698aae6cebc6d1f273479f,
      0x2919cfc0080fc8ed2564006ad12cab10f2098e882c1bb42811801fec20f6e568133a1388a97c5ddb90fb,
      0xb98e007ffd4e0677dabb2211f787cbfc8616ada02c0c4e680201a3ae316b44776199883b7b29c37bfda4,
      0x3b180429509e5c663da3f9e9b9d98a25c3a17ef5cace001ffeb228fad98a119b90a45b3009355a7c309f,
      0x7fd34d46cb7487ecb454b17d002177614d9fd559000204f33a5b070d9dd0389a4b8c282ad173859a19fa,
      0xff822fc31fc51e90a84ad791d5f02cacc9c2ba001ffc42d88f6efb20562d4ae1a2fdc45eef94b5f03000,
      0x3f85db91b8d0495dfbcfac4ed4729dff8ac0020004f9231304764615ae5a0eb9d1948e4e8ca69f0007ff,
      0x744b37a17a7792268860249ede4bd77400202b48e2316e7be2619846844034e390e268abcbe000804dc2,
      0xb40636f826b51cf3c63af5d3048900020004dc29ec9620a0004fc5ac1174ccf72581963b0007ff751106,
      0x5708514c52991aad3cc4325cab48201647fbdfbd98f9c31bed9c62ed6e0bea1d9da8d1c8806fa666f47e,
      0x96a6b172fe8caa58a5e9540001fffeb57c4be7184eedaf43235bfcb336f21d26aa00080a339d0507f64d,
      0x5da522f24d6951666340001ffffb8be7dba4c2a7e6344948d15ffd9e225606800080009f2d7bf29640ce,
      0xca50e0d0d988f02600020000f374454fb6054818c906788f9db28b8deb5000080000647d339099edbc73,
      0xddf0d8bda27ad800201d097d7e3f05f5064515987d2f5cc2cacc2bb200007ff71047af58a718a4dc25cf,
      0xe228d3af2dfc4200015983d4eaecb2643c670df670b285c1e99c5c0007fff4c97718200a458bb488ad35,
      0x2df17fdc001ffe1ce192b78f024f495ed613715d98e68b0d4af4807ffbdfe35d9852d503a06b56839402,
      0xfea8800200049fafcdfff408a17f8d1423fc06a225f031b40008045d146b387979bbdb160b4bf66b1aa7,
      0xa00020000279a28aedcdf1f7cf6eef358f101666badd30008000a4f2218afba5418fbbfbf865e9067678,
      0x01ffeaea1e6e21bd56e249694b7bee29cc02384e900007fffdf8f88f99642010292c33516d556bcd1423,
      0xffd325dc608029162ed222b4d777c362f689eb600080010012046aa40781a9ebab04fdec0b1fa43d6f00,
      0x252d23e4c0ad4ce01eaaa7517bb8de962b540008070bf005af6504de472af661ad669ba1d4946c00001f,
      0x90d0598224fb7baa40b20028d776689178807ffe36ed00fd7290987f32e95c6ed78f8661bd87fe420001,
      0x9c61ec64a028e824af111d12f52cca0007fff6e59958f7afcb654eb68111586370e95b97a90020000700,
      0x00000000000000000000000000000000000000000000000000000000000000000000000002010d2edba9]
  | 2 => words [
      0x3948f1931bbb19245dcc6a45be58fa9df87fe000200f2fd7207d81d5a19b656759c99168bab5078a8000,
      0xa539cedbd3c3e5a9f99990543310bb14be00020227a38b744bb5d074fd54f4d69c8be6e0f2dc5a000802,
      0x0f0d0650db44e2f718d30dfe2daeb740002053845804a15cf70563bbd1eb3fb3a592c8906f00008112e2,
      0xd236bc592065170e3a3550012c3e0001ff92ad0b861a4f0ea804cdf84cf21241db8240f40008577f98c0,
      0x389f93c64729e2b0a7ce6932000020af7684c9737d3fed28f477994852e58cdb528b00007f5db66fd0d5,
      0x047a99d066e99e2058fbac0001ff536318967d90bb9284e7a6af418e3f37aaf9a00008256ea31d32c5e3,
      0xcef345c2a8d852953ac0001ff3865b82ccfbad1d505008d11c3eee7470a20600007fbb765cbb58ae300e,
      0x7d17eca0978ee3d4c002054eebe0d6005ea04bb025a82de9f3d8d215e4440007fd79a599147cb600b50f,
      0xfa9980dc1c81e0001ffb6ef8bb21f995bf1391ead981d6d820410f9c60007fe3272212aa72b26364258e,
      0x55257281c90002002dfb8bec77f5335dee6a5271b171deb32e966e0007ff7bed8d4bf572c4f541d3a8d6,
      0x4d7a27b4002044ba3c1d3fee70861734ad65c3041e8db6c8d24000808f61273812ab39f35891177e9496,
      0x990e0001ffde485990683407229d736f18709f062f5b71340007ff921f8ea343b8b66c4af0c6d550014f,
      0x6c001ffea27115fd7990f6035247c10b0f5b2f4b324640007fda10af58404e20a39215993c279a073895,
      0x01ffc276775a78ef4df4df90728b4d8311fc3cca9c00080057132cfe54497f58d7e697b995d31b924a53,
      0x00dc55a5364d0a71f79da13a7e1abf366848e4c00080c534c1dc43b23c220fa1f3cc55e027de8c3a9e00,
      0x21b5c814467ed5d42b5eeb899cb855399c60000800472a07431d4d47dbaf79b590fa358b7afb10500020,
      0xcb1d7dac1fa261428bd4a7fc7a336108e0007ff6f70cc9812889521335db177900deb2c3e67a0002001b,
      0xd4f358a70c6ac50d4a370e903f2afc0008001de303ff0e49412c75576c9ea6d1cc1dd02b10001ffd334b,
      0xb16d7c32bbc0670be2d1e0a69f400080be6534564f50094929c116598ffe6e5439671a8001fff8d5b250,
      0x13be45b0e04af02f1b47ebe00007fe4679be07d2fd7e14d86d604235ab292069b730001feba8b99122bc,
      0xc4d4ea0331462009303940008031ca9a79ec5ecab7a4d07dd0a0805004e29d0e0001fea9f34a2a0b59c1,
      0x6629aea3f6d4c3c8a400080175a75596559b3ad6e15387c615c1e7eefc2a8c0020001736d5d75869381b,
      0x149651fd2bbaf600007fff647242a1ab34eea4c6115ab9c69c1d7615b48002000ca62b3aa5b613001a9d,
      0xb0ac65b48fcc6007fdafe9b19123d329162ee7b1c040e7c5c6cedf22002038c9dc59df53097d1ca80fea,
      0xac74d41ace00803e1205861a9c74bcce4d3b15acf23f3b1ae891e401fdcdeecc7eee65646ed17da0c328,
      0x3f7acfc0080fbb25979f3711d4ac36548a8250f6321cd26e118020086a488f26836ca091dfa23a1dfbc7,
      0x1b8e007ffdcab02ec974cbe44ae624f17ca598f14ec00e68020199eac5cb96bf63f0f960a69d21ee2f16,
      0x83180415701629c6914b3940e94f75953c4401aae9ce001ffea95b6ab23103bcb47d60fc5dde15731c89,
      0x7fd34d46cb7487ecb454b17d002177614d9fd55900020477fe8e9b5e2bb0209c679ce26e19ce045f4292,
      0xff822fc31fc51e90a84ad791d5f02cacc9c2ba001ffc42d88f6efb20562d4ae1a2fdc45eef94b5f03000,
      0x3f85db91b8d0495dfbcfac4ed4729dff8ac0020004f9231304764615ae5a0eb9d1948e4e8ca69f0007ff,
      0x744b37a17a7792268860249ede4bd77400202b48e2316e7be2619846844034e390e268abcbe000804dc2,
      0xb40636f826b51cf3c63af5d3048900020004dc29ec9620a0004fc5ac1174ccf72581963b0007ff751106,
      0x1eeeeab404d84313763757c8ab482015568973cd772c82c4712fb36432b49a795b1231c8806fa666f47e,
      0x96a6b172fe8caa58a5e9540001fffeb57c4be7184eedaf43235bfcb336f21d26aa00080a29da8387a040,
      0x5da522f24d6951666340001ffffb8be7dba4c2a7e6344948d15ffd9e225606800080009f2d7bf29640ce,
      0xca50e0d0d988f02600020000f374454fb6054818c906788f9db28b8deb5000080000647d339099edbc73,
      0xddf0d8bda27ad800201d097d7e3f05f5064515987d2f5cc2cacc2bb200007ff71047af58a718a4dc25cf,
      0x1a713c6b967c4200015983d4eaecb2643c670df670b285c1e99c5c0007fff4c97718200a458bb488ad35,
      0x7e4dd0dc001ffe22f0e7a49bac11313a92870c93d53a89e3aaf4807ffd67a0fd7384f81a3e0c7a26d1f4,
      0xfea8800200049fafcdfff408a17f8d1423fc06a225f031b40008045d3d1d9707688a76619ad9787dece6,
      0xa00020000279a28aedcdf1f7cf6eef358f101666badd30008000a4f2218afba5418fbbfbf865e9067678,
      0x01ffeaea1e6e21bd56e249694b7bee29cc02384e900007fffdf8f88f99642010292c33516d556bcd1423,
      0xffd325dc608029162ed222b4d777c362f689eb600080010012046aa40781a9ebab04fdec0b1fa43d6f00,
      0x252d23e4c0ad4ce01eaaa7517bb8de962b540008070bf005af6504de472af661ad669ba1d4946c00001f,
      0x4eba8d8a9ecb19f23c62b79dc92496e878807ffd71cbebd020543829c62de3c9c9835ff1fc61fe420001,
      0xc80d4a7ce1cd8ebbd1e9a5dd9ac8720007fff6c4f676eeec38cb0604217af0c167f566366900200008a1,
      0x00000000000000000000000000000000000000000000000000000000000000000000000002010d2d6130]
  | _ => 0

private def controls1 : ℕ → ℕ
  | 3 => words [
      0x4a1ebeba2deb00b27a25325051d0578a0ff320001feebaddc7939db6473cb489e0ce62768e554e6b0000,
      0x4e1c7747aa23e918b1759f079bdab0b8700002057273cadf080d19233a0f9ad9feb0d5431a7b2a0007fa,
      0xebe9f5059597db91630ff06e46a56200001ef35b56ff512215b779a2c4994001dfde67067f00007d98cb,
      0x1a0ed958edc5c183b2e62acfc42400020066feeac29418149b3b76893c123335454e0920000727188349,
      0xb37f66b7d530f7d33e5dc9e240001eee8520655fd9e2663cb5e4d23815cf5d8d7405000080b0b6351e66,
      0x3b94c56053c97c79fa071e0002002bd8e823936b75678f5479b29a2eae9a9b0b78000771fc41afb654f9,
      0xf369f0d90af3877638000020186f1bece12a4baca0f234bea66215097c36ed00008062332f57ce1e07f3,
      0xb32cd0b172bd243340020527841d974bdf0fada6e882a8ada2e6bf235c54000807d34df2c0cf99e44606,
      0xed13ceca9d4a00001ffb3ff49fd977c605a21b32b30820beee6d9ee440007fe8bb58890768aff454281a,
      0x5c4d2522fb0001ff981b3b2e4a019eff56914362968fd9134aebaa000801158b3f0f59fd8b11c84c84c3,
      0xc695fc400020441b011651537c1741f798d6796cd81aa977252000809206b7d4203233ea6553ac2e698f,
      0xa8ba0002005119b9750c6505ea141394974e3b269e6710dc000800ed32d0535f8b6847b0f370fe2a709c,
      0xc0002001fef3cc240aa0fdca12dbb0edd4bb5389b2514000806235c2481e57e0c98ff3a3fc5fd8c1c028,
      0x01ffc93653f553efa71b3863b7e62ad0b5411981ea0007ffaa82242b4f9f2c67b50709d8a35ae3d83d05,
      0xff68bcc0d074579f28689ed1a7fb2715029656000080bf43637d412fdd594b1ccf36cedf5b7cf3593300,
      0x19c1df208dcc8f8d78e363256526f1f5c5600007ff6fb37baca3cfa16ecd2001abd7b253068a2f90001f,
      0xb1f1ad347886abf66356a08097dd378a4000801435c086507c5689e27fa236ac0a992fe56b200001ffb7,
      0xcb2b299f84c7da6d950b1474298d280008000e55d8ac4dc41dafb279e146e96a66dd7bdc20001ffe44f8,
      0x9b8db43ddf4631344bda6ac268800080bc4e41c5b30fc6c08cf52fbe2984b12394a26280020002a28c18,
      0x631e1e9a9dd0b403653c83680008025d860e38a232e6da108a81774635c4cf879db0001ff9aa829bcc25,
      0xaf74db8258353ba49dddc0007f9d58afa15dc0ca6478abcbc48b4b0cd29784f4000202eb1d1998b8f1e6,
      0x6cd6297158d7107c1c000801663c03b6962e59553f6fab6e4830ee6b5dc8b8001ffb6ee39928d6535905,
      0x35297dfeafebd18000800345a43ca35a712729a807deb2d2d0f97a048c0001ffe8d7bdb917551a4d1e89,
      0x4ce53c2da50c6007fe8eb14f43442ea70ca5005738e8729ed5f80722002032b66f01b84ab79518643059,
      0xfecb71e8ce00800794f3776d9505a56925fb792764c7d5c709d1e401fe437970f2448539d9343f33d0a3,
      0xdefccfc0080f8ceb1f6638dda506c28394049ffc6c46218c1180201713f61eb96abacd387d2fb767f67f,
      0xc58e007ffe38c72f47ee1479787cf67df0e70cc7ff1cce6802018ba8a5c5f07202cef5786e0f87e1cb70,
      0xcb1803f2124913e6ab0df14b7c01176eb0156484d4ce001ffead4b29b9f32de5b5bcc72b6b9b82326661,
      0x7fd34d46cb7487ecb454b17d002177614d9fd5590002041631a3b3d992b22b664ab9ba1a79af931d151c,
      0xff822fc31fc51e90a84ad791d5f02cacc9c2ba001ffc42d88f6efb20562d4ae1a2fdc45eef94b5f03000,
      0x3f85db91b8d0495dfbcfac4ed4729dff8ac0020004f9231304764615ae5a0eb9d1948e4e8ca69f0007ff,
      0x744b37a17a7792268860249ede4bd77400202b48e2316e7be2619846844034e390e268abcbe000804dc2,
      0xb40636f826b51cf3c63af5d3048900020004dc29ec9620a0004fc5ac1174ccf72581963b0007ff751106,
      0xe6d5841bb7176b79afaa7d34ab4820145f89260f84431b11f3fdc0b7620e45af79a711c8806fa666f47e,
      0x96a6b172fe8caa58a5e9540001fffeb57c4be7184eedaf43235bfcb336f21d26aa00080a201802074a32,
      0x5da522f24d6951666340001ffffb8be7dba4c2a7e6344948d15ffd9e225606800080009f2d7bf29640ce,
      0xca50e0d0d988f02600020000f374454fb6054818c906788f9db28b8deb5000080000647d339099edbc73,
      0xddf0d8bda27ad800201d097d7e3f05f5064515987d2f5cc2cacc2bb200007ff71047af58a718a4dc25cf,
      0xfcb3b0ebb2fc4200015983d4eaecb2643c670df670b285c1e99c5c0007fff4c97718200a458bb488ad35,
      0xceaa21dc001ffe29003c91a855d319164efaa7ca118e88ba0af4807ffe93a6e1ef30ece9df8688e06793,
      0xfea8800200049fafcdfff408a17f8d1423fc06a225f031b40008045d65cff595575911ad2a66fa90bf25,
      0xa00020000279a28aedcdf1f7cf6eef358f101666badd30008000a4f2218afba5418fbbfbf865e9067678,
      0x01ffeaea1e6e21bd56e249694b7bee29cc02384e900007fffdf8f88f99642010292c33516d556bcd1423,
      0xffd325dc608029162ed222b4d777c362f689eb600080010012046aa40781a9ebab04fdec0b1fa43d6f00,
      0x252d23e4c0ad4ce01eaaa7517bb8de962b540008070bf005af6504de472af661ad669ba1d4946c00001f,
      0x0ca4c193189ab83a38136f12bad2c53f78807ffd06b7904fde602a88037989f22f48db3fa193fe420001,
      0xf3b8a89523723552f4c22ea840641a0007fff6a45394e628a630bd51c1e4891f5f0170d5290020000a42,
      0x00000000000000000000000000000000000000000000000000000000000000000000000002010d2be6b7]
  | 4 => words [
      0xd54bdff1b47652ac7bb6e9e7783a7f3e457b6000202d073c77270de98003b5bb111b15092c4472578000,
      0xdf6ca5b363b905507352fe7e40712b93820001fbd6933558ef6286f825511eeb4a4df12ac767aa000802,
      0x4838ada6e011f75871f09d8d766f68c000221c4b5f374667b5c12e172bee96cbf8b2144cdf0000853a27,
      0x7329e477da285b818dfba0f147fa0001fd5097b27b97970b674ec5fbe211f28d958d8f8c0009a7ef286d,
      0xe45b10e11743959302f5d4148000223f4026e0a76600a5dad395ef24456a226b95e300007beafc4666cf,
      0x4054ef66ab495bedd706600001fe667822cdfd17dac4f26fb9dc17cf92fb7a8ab0000942ed08db2ff7f7,
      0xc375933f88aca99a9840001fc24e3b12a4408c278b6c7d3864ad9c11d2553800007f45b58177ba6519c6,
      0xb56fa6e76db45771c002069b525478dfcf897334b66809fc44c581162dc40007f2a2d2d05ac582c49b75,
      0x434b0f2ae7bc20001ff92688be1a52365fc5d20a93408068bee4aa6020007fdaaa4785ae4ce66dcfdde8,
      0x01e5adb0d5000200c34914bd78f6a2601866a08e64ee0b8cf768a60007fe971af0d6331a6645fd481052,
      0x857c2bcc002045ab2ad14a5df88c690d6275e674eb920bc23b0000808fb0e8d767e075db982d8d84d632,
      0x46160001ff81e9f870d86a82607b71e38b908dc03d9939240007fe1abfa0a792e3c07c7f433f915a5111,
      0x94002002eabdc7a7636613e5facb3fa0adf23a1c6cf640007f27002efc12d339c361879594675e4b77b5,
      0x01ffb74e0e7a39a8f2bb74bcbae7f17968d729b808000800f79c1ffc7517695d3a5664dd3884f89c0696,
      0x02c403feadcbc550ea7ee01947f9c33763417d400080ccc3775573bdaf12e0c3fb702f0916658534b800,
      0x85d800f8e205b5622c710b6af3b1e1c402a0000801065fb31dfaf8442196b006f11368da452ace500020,
      0x139b739609b31ef5591aa84e23f5815ba0007fcb2da91c8d68f1a72a3ff759e109016c083d96000200d3,
      0x3fa623b849bfdada3b2480edbd19940008003a3a7cab00a3cd36131109baed1d2671c04f30001ffbd5e0,
      0xab37bd50d87033147f54c2135fc00080c16093ac01f18fd5ef8b6eb91f8d480e65ac668001ffeab0c49b,
      0xa990778abbd9da7496ee92f00007fa37f33fa9e900577240ea2b75ca2c1fbdcc5630001fdd0c741e2802,
      0x1c01b61479a80d0cae02400080a6f224dcf32a95e70781c956730a752b1f74ba0001faab66c895f5ba33,
      0xc8ffe5ed0b4dcc791400080182bfadde06c3c4a6a469aae34031f4bc8b4f240020052aed6fd31eb45dc4,
      0xb2d49e50ae674500007ffaee3e01cab27a1e8f1e37214cda7800d084738002003359d1ac5d63e77db67d,
      0xebdbaf0a1c4c6007ff9eac11049335dafd9989b13b6ebc70ed2b272200203f3b23be1e65b5f57eda6223,
      0xa2092186ce007fdde3ca4d35dab0161443093ea1e32726f1f611e401feb331bd877b5bd2bc29c62dac3f,
      0xfa0fcfc0080f439879c0943c1d030ea78905ee5a2be8ab1a1180201ad443b69ad919d06b3a1fa29af346,
      0x778e007ffe9a278d0c43d0b0f9ede8aaf26575b51ae08e68020179b85e02b708783ca7e23de1ac2ff3c5,
      0x131803c2b97d4d92f7704ee14c6a12875f5e1c7b43ce001ffebb917b0311d1476ffda30e52ff489640ed,
      0x7fd34d46cb7487ecb454b17d002177614d9fd559000203cc6a4ac36d6449ee909b8942072973c597c665,
      0xff822fc31fc51e90a84ad791d5f02cacc9c2ba001ffc42d88f6efb20562d4ae1a2fdc45eef94b5f03000,
      0x3f85db91b8d0495dfbcfac4ed4729dff8ac0020004f9231304764615ae5a0eb9d1948e4e8ca69f0007ff,
      0x744b37a17a7792268860249ede4bd77400202b48e2316e7be2619846844034e390e268abcbe000804dc2,
      0xb40636f826b51cf3c63af5d3048900020004dc29ec9620a0004fc5ac1174ccf72581963b0007ff751106,
      0xaebc1d83695693dfe91da2a0ab48201365f05cadc57244956bed0b24ee324886c37c71c8806fa666f47e,
      0x96a6b172fe8caa58a5e9540001fffeb57c4be7184eedaf43235bfcb336f21d26aa00080a16558086f425,
      0x5da522f24d6951666340001ffffb8be7dba4c2a7e6344948d15ffd9e225606800080009f2d7bf29640ce,
      0xca50e0d0d988f02600020000f374454fb6054818c906788f9db28b8deb5000080000647d339099edbc73,
      0xddf0d8bda27ad800201d097d7e3f05f5064515987d2f5cc2cacc2bb200007ff71047af58a718a4dc25cf,
      0xd0f39312c37c4200015983d4eaecb2643c670df670b285c1e99c5c0007fff4c97718200a458bb488ad35,
      0x1f0672dc001ffe2f0f917eb4ff9500f20b6e43004de287906af4807fff6ef50c640be32169557d6e97da,
      0xfea8800200049fafcdfff408a17f8d1423fc06a225f031b40008045d8e8254234627acf8b9f47ca39165,
      0xa00020000279a28aedcdf1f7cf6eef358f101666badd30008000a4f2218afba5418fbbfbf865e9067678,
      0x01ffeaea1e6e21bd56e249694b7bee29cc02384e900007fffdf8f88f99642010292c33516d556bcd1423,
      0xffd325dc608029162ed222b4d777c362f689eb600080010012046aa40781a9ebab04fdec0b1fa43d6f00,
      0x252d23e4c0ad4ce01eaaa7517bb8de962b540008070bf005af6504de472af661ad669ba1d4946c00001f,
      0xca8ef59b926a568233c42687ac80f39678807ffce59eaa554b78c1c490503fd87a92bbf0ede1fe420001,
      0x1f6406ad6516dbea179ab772e5ffc20007fff683b0b2dd651396749f624e217d560d7b73e90020000be2,
      0x00000000000000000000000000000000000000000000000000000000000000000000000002010d2a6c3f]
  | 5 => words [
      0x8cab097c864c45665151d960b1a0b9fd4e83a0001fd13cf6111e00ea2f3645af35b5d81a7df7c8d40000,
      0x22059319707618a15a2ddcc3811b2447d40002028c05c285d02ee59c72d91de64338a7d8afbcda0007f2,
      0x2472b0e9bd822d7ea372d940ce864d80001d408c9d322f119451ee9289937a415591b399cf000077b0ed,
      0x337d7d0227a5bbbbc2aaff1606f00002095bc074e4fdc1671628ad1b2f86860c9a14ff980005352a326a,
      0x59e2cc50fe062d7642ae9502c0001c5d63d15c29ca70fb68534e7bc997cbe1fadc750000857a5a0e25b8,
      0x339df26d9a518a9133d4c2000200f87f99d715a14874b31d47a9b91c61214a6a8800061c68988f3a8a81,
      0xb998bb750d4d11896380002076f5b8b678b4782d5a2d2910becb2dc6ac8567000080b2cae0b8daf00c2b,
      0x5c3ae9574641ee044002050808b3a8aad0a66a4753099c79f3827a7b34d400080d3390eb6f0903fbc0ae,
      0x9ea36542710940002001d99d73e0fe831373b52bddbce109bd552bdf00007ffb0ce1079da0eb13e10928,
      0x263c72d64f0001ff2de8ef8eaabacbdb9a73f3f2e89d2a3696324200080082426e4478d89d7f57c9dc3b,
      0x6f80c378002042b70770502cce1b9cf6f441e9707b0746d23ce0008097bea3b39ef7449a6499a3c9f5da,
      0xc632000200da1a2491266546871acf4ae88774b5e96c160c000802fe00ad9a4b55b986e8d294dc752d70,
      0x48001ff081e2047743e5227f47655fc449408608d2e140008174e2469a4890b0d4f449850fe0e30a00af,
      0x01ffdac62d596b3c99cd08d4a5db5d4f8fa92ba4a60007fe8ee2dfbb6aac76aac0e9f6763472503d6a36,
      0xfcb64de0f9dc90c4c29589dd91506ff6152d28800080b3c2296f4256e8839dc2806a35c7a02a5320dd00,
      0x6c59c6ded9d0ff4a850f2731c46f8bea6e600007fe87b3f62f155760c57468c8bfbdd26c20019090001f,
      0xee373bf666c04b7813913cbc6a6cc24800008070aec4d1e5c62df0f6102520d727291c69097c0001fe4a,
      0xcc52d632f32de41ccea8e65acb82a00007ffdf1bde5d353118508979660e89323f621ff34000200090e8,
      0x4b51ab4e278061ee0a82cdb2d3000080b7a7342064317368b6d7887c06c1cd518432568002001943f534,
      0xaf09d47afc510db8baeef538000805c413638f1fd502019ca62e41ce041c53b21cb000200af8eb0b4ae2,
      0xde215856f9d4554d4822c0007f19081b206ea61ca87a367ed26f44c731be012000020827ca876c7316b2,
      0xca6089134382c4e88c00080153197000dd3d6b10eeaf9e0435cd1d041ae850001ff4fa8ed50a900eb1d9,
      0x9740c3c5d38e1a800080092c6f2f4138a9c1915803d3f14c8b3d4474b70001ffb69798ddf7c526f38a7b,
      0x4a54f022f48c600800d5c2896ba4a433087c1f5199f68207debf8f2200202a28550a4901c22cdcdc08b8,
      0xb9fef434ce007fc0bd4c504e890ad7eba19aebd797b8af490891e401ff1e7418e15d7895cde1a18f922f,
      0x8323cfc0080ee48863b5d79b1767d9c9e3fbaecec25578b01180201661757944de7ee118ce6cc898643d,
      0xf18e007ffef0ad5bcc92d56a48daa38190ab40497fc94e68020164ea7b2a4ffbfe433bfd827445b1c927,
      0x5b18038ae7f90997e2f67eda350609b48a669e85eece001ffed1c7a19fce2f12bedb09f6349b107adeef,
      0x7fd34d46cb7487ecb454b17d002177614d9fd5590002039708a1f238e3c7e1c9df5c2e23504fd98a3b37,
      0xff822fc31fc51e90a84ad791d5f02cacc9c2ba001ffc42d88f6efb20562d4ae1a2fdc45eef94b5f03000,
      0x3f85db91b8d0495dfbcfac4ed4729dff8ac0020004f9231304764615ae5a0eb9d1948e4e8ca69f0007ff,
      0x744b37a17a7792268860249ede4bd77400202b48e2316e7be2619846844034e390e268abcbe000804dc2,
      0xb40636f826b51cf3c63af5d3048900020004dc29ec9620a0004fc5ac1174ccf72581963b0007ff751106,
      0x76a2b6eb1b95bc462290c80cab4820126cb47dd23feeb7dfcee412eac939ffc602a751c8806fa666f47e,
      0x96a6b172fe8caa58a5e9540001fffeb57c4be7184eedaf43235bfcb336f21d26aa00080a0c92ff069e18,
      0x5da522f24d6951666340001ffffb8be7dba4c2a7e6344948d15ffd9e225606800080009f2d7bf29640ce,
      0xca50e0d0d988f02600020000f374454fb6054818c906788f9db28b8deb5000080000647d339099edbc73,
      0xddf0d8bda27ad800201d097d7e3f05f5064515987d2f5cc2cacc2bb200007ff71047af58a718a4dc25cf,
      0xdf3444c407fc4200015983d4eaecb2643c670df670b285c1e99c5c0007fff4c97718200a458bb488ad35,
      0x6f62c3dc001ffe351ee66bc1a956e8cdc7e1de368a368666caf4808000048b7e2acb0a6fbff5528fa5c0,
      0xfea8800200049fafcdfff408a17f8d1423fc06a225f031b40008045db734b2b134f648444981feb663a4,
      0xa00020000279a28aedcdf1f7cf6eef358f101666badd30008000a4f2218afba5418fbbfbf865e9067678,
      0x01ffeaea1e6e21bd56e249694b7bee29cc02384e900007fffdf8f88f99642010292c33516d556bcd1423,
      0xffd325dc608029162ed222b4d777c362f689eb600080010012046aa40781a9ebab04fdec0b1fa43d6f00,
      0x252d23e4c0ad4ce01eaaa7517bb8de962b540008070bf005af6504de472af661ad669ba1d4946c00001f,
      0x887929a40c39f4ca2f74ddfc9e2f21ed78807ffcfe6ff5b90662500a1235f66d1d13c5ac220ffe420001,
      0x4b0f64c5a6bb82813a73403d8b9b6a0007fff6630dd0d4a180fc2bed02b7b9db4d198612a90020000d83,
      0x00000000000000000000000000000000000000000000000000000000000000000000000002010d28f1c6]
  | _ => 0

private def controls2 : ℕ → ℕ
  | 6 => words [
      0x1a61297dddcc3c901a34f2a3a8aec91adef6e000205bc721c670adf764b8cb4dee5b83fdc80f03a48000,
      0xf85d7336b1696a22e38a0966123dbd4f460001ff573e7333d137d59cf805ac59bd4bf4562331ba00080d,
      0xc29d7235afa096820335a5c40c81d240002324eec6ef6455dde05e06929cd7eff95d99988f00008a2dff,
      0x897e4da23d8ff7b0c760d1541f360001f571fde3d6f5078c1b0baca285cd648e168218a4000bf17d02ef,
      0x4a4eba1d1c7afc76b66a58e7000023bd22fc3b4e8d0d89c55f26b9d398bc0eeb0a8b00007ad78560eac9,
      0xcdb3983b6efded5aed4d940001fdb61595a4ee6f6697df318541642f925498a240000a936a78066f43c0,
      0x4e1a47496566163591c0001f52074e0b2cf40cdfc03122e2eb3b2dcdde233a00007f1225f8cb84021be8,
      0x929ea2b9db748dfec00207ddc9db1b902b57d30177a3b92adaf6228071c40007fa5ecf0fa5e6f32c7dc8,
      0xc0e7a3964d8260001ff03d4063355ad6b8c9c4742d3f3a0a571f384fe0007fbfc75aa4f20f88b9199a75,
      0x81f31ad4e10002009ff4713e87887a0315088faaa159e5d548e25e00080146e6f46ce590c291fb618271,
      0x9cdb0c64002047409722b8099864f55e5f7941a1db32535ed3c0008089481dd844f19752e0749932c68a,
      0xce1e0001fef83e9276d7d7dc76094fbc13ad597436410f940007fbaf401eb4acd13b14fa6248159f3547,
      0x3c00201eb7ee5ffb0a2829885afa4ca9b9a8f298a97e40007dfc035e254943b0a0245aeec013547138c5,
      0x01ffa12d69d9fcc8313bceb04f1402bd8f087f7f74000801eb383566c8850fadfa5b10a260563a6fc7e9,
      0x06b3d48c77d80e9006b715ad263826911839c5c00080d9da2bcbd3bb03faeee29a3165c8205356c2d200,
      0xa00ff0e2a70e426cefd0cca10737065fcee0000801fe0dc76673453c59e8316c95385d9624604a500020,
      0xcc332f4b062068519be413a95a1fe5fa60007f4dad223912a465885489db308656e909651572000202a7,
      0xbadd7946e0cf9e6461812bf508f2ac000800763d924f645776cc485b14b35a8348e66a6f50001ff9aab4,
      0x1586dd4ea2621efe4b74360930400080c6cf33468211c8baaab80ef9f4f267293471e28001ffcf6f493e,
      0x25a44fbd9c8a82eaab16b1000007f9351b2c9480fae552fa7f3ebc57b07902403d30001fd1638706f125,
      0x454d4f117c2d43dba9db40008119d930b82dade21b2de759a77612db53c6ece60001f5b99ccfce94c5c8,
      0x0295c0c0cae21311840008019af69c5649555fd00c547cc405b1556494f2bc00200a7e2d3923b047976e,
      0xbd3aa6c049661c00007ff5a4d530e6c9a13575dca6582d85b63ff8c2a28002005fd8e25431f226d350ad,
      0x251631512ccc60080229dd4b0f0c351d4cbc5cca26a2802f7d0c8f220020475a97452ef73e2d1e62ef9f,
      0x6a7dfb32ce007fafe03bc992bbacb40b3ee70683acd7ef799c91e401ff869ce9a2b56ae9c48b605abea2,
      0x6ca8cfc0080e75159a4d91686efbe2f41f5b541980dd93e61180200c71cf89318adf362ff211f641bb87,
      0xf38e007fff3e34af3ef7f784dee4cf0adb42d9160b950e6802014e0f89e520c5ceebdd29a8280b406ca7,
      0xa318034e20027ac1da24ae0e10509fcb71775f9c8dce001ffeed86e0a26988787df01134310081bc732c,
      0x7fd34d46cb7487ecb454b17d002177614d9fd559000203716a693dc8152afcba091268f838db0e60485f,
      0xff822fc31fc51e90a84ad791d5f02cacc9c2ba001ffc42d88f6efb20562d4ae1a2fdc45eef94b5f03000,
      0x3f85db91b8d0495dfbcfac4ed4729dff8ac0020004f9231304764615ae5a0eb9d1948e4e8ca69f0007ff,
      0x744b37a17a7792268860249ede4bd77400202b48e2316e7be2619846844034e390e268abcbe000804dc2,
      0xb40636f826b51cf3c63af5d3048900020004dc29ec9620a0004fc5ac1174ccf72581963b0007ff751106,
      0x3e895052cdd4e4ac5c03ed78ab48201176caefa6f8ed2d8212c95846e53ec834013cb1c8806fa666f47e,
      0x96a6b172fe8caa58a5e9540001fffeb57c4be7184eedaf43235bfcb336f21d26aa00080a02d07d86480b,
      0x5da522f24d6951666340001ffffb8be7dba4c2a7e6344948d15ffd9e225606800080009f2d7bf29640ce,
      0xca50e0d0d988f02600020000f374454fb6054818c906788f9db28b8deb5000080000647d339099edbc73,
      0xddf0d8bda27ad800201d097d7e3f05f5064515987d2f5cc2cacc2bb200007ff71047af58a718a4dc25cf,
      0x6f7927e2c07c4200015983d4eaecb2643c670df670b285c1e99c5c0007fff4c97718200a458bb488ad35,
      0xbfbf14dc001ffe3b2e3b58ce5318d0a98455796cc68a853d2af48080005f6a389c239283c7e20301d43e,
      0xfea8800200049fafcdfff408a17f8d1423fc06a225f031b40008045ddfe7113f23c4e38fd90f80c935e3,
      0xa00020000279a28aedcdf1f7cf6eef358f101666badd30008000a4f2218afba5418fbbfbf865e9067678,
      0x01ffeaea1e6e21bd56e249694b7bee29cc02384e900007fffdf8f88f99642010292c33516d556bcd1423,
      0xffd325dc608029162ed222b4d777c362f689eb600080010012046aa40781a9ebab04fdec0b1fa43d6f00,
      0x252d23e4c0ad4ce01eaaa7517bb8de962b540008070bf005af6504de472af661ad669ba1d4946c00001f,
      0x46635dac860993122b2595718fdd504478807ffd411a2e53ade127832eae9ea0887ebc177ee1fe420001,
      0x76bac2dde86029185d4bc9083137120007fff6426aeecbddee61e33aa3215239442590b1690020000f24,
      0x00000000000000000000000000000000000000000000000000000000000000000000000002010d27774d]
  | 7 => words [
      0x839eec994b498cd8ceba3b2df05a32bcf52020001fd171cac2b831fbef305f85c74f93c2afe5d64d0000,
      0x334a642f6b1a63892a396276845db095b80001fe0eca1dd78a8274411bf192a8ea4b3e0db8d14a0007f1,
      0x8988e7262e823b17322a3339017ab900001d1d63e5643981e80e85695bd0a1032c71b73a5f000074c0a0,
      0x53b3660aeecfca683f2c859d13fc00020d9abd757731ab11ec5881e7d63d25e23b84661000038dfdd3e3,
      0xa1a28ec77630797c0bad55bb40001d0ec553cdbe1e93887ec3c8dfacaed599cd6775000083fcd1d644c9,
      0x00e00a67acdd45805940260002014a65c3dcdd13066311f40511957d9e03108d180004f3eea230d17566,
      0x7ee40a24708cb6280b000020c2c5d82a0a27cea2e66b1653e6ad9584d9c7b1000080a3ebfc89be98daa5,
      0x17948109cabc48154002054a81da5d488b168ef3ede8f59a83dceb97c4d40007fc99fee3a73562fcc701,
      0x054197c6d57880002009a98c7622f0472d6fd332e50af66b79a28ec1c00080156fdeb55896c9eba21435,
      0x48ccc705830001ffe67cb3093cd3a4d5cda3308dd036ba1f868fda0007fc34996e4246f4915fab38b0e7,
      0x60a9b7b000204165d630b7944cab3cc1a1992fe88cc8b7f2a8a000809929d4b46a804243da179135435a,
      0x02ea00020110d070843e6f8db4b1de71ea9de1f4785b79bc000804ba9fd77215f276b2513e791d5fc009,
      0xd0001fd460909f612d5cb9aa258d9e006b1d2eb22af94000824a7efb9ccd2ff42e1259087c4eee43c4d2,
      0x01ffed40e7da7ca041d10c5291e2dfb2cdfc5114220007fdcf5961e980fe51ffa4a741f328d8c8a18cc3,
      0xf8e0577077826acc097b3e468b741a50a9b763000080a9feb4ee09dabc8fa16f1cc57b27110502cf4700,
      0x8ee7dd1483c42a8c55c73a6b23452189ae600007fe36443d661c4e0d4cea958c59e9d2ac74d84f90001f,
      0xd9088e3241b149aafca1e655a3958dfdc00080db172a9607301a5f6008dbe215697f8928e3180001fcad,
      0x9257289e577d83e0d42ad77500cc180007ffabf1c9f0bd167e7a6f36285c5b97d464d752600020026d6a,
      0x51942df869956d3c872f5dbe85800080b357c66851ced679093af216c9cb0cbfff603a8002002f9ad27f,
      0x29f1b8cf1ee0f7a86ad4990800080445ad06862c6a86835d7757d1960c0cc95cf3b000200a7c41353d01,
      0x52641920820edcc97c27c0007ede616bc519764d7685dcaeaced58c24eed7ccc00020a90670ee9ffcd55,
      0xd3beca3135b0d238fc000801398888fc0709d778f8fe903fd80df6ca7a84e8001ff30524743a163a601c,
      0x83c2b00af4c7d38000800b670fd053e396068f39c3493f6afef9a890820001ffa41552b16aae073b38e2,
      0x38e4a46dc40c60080390e4e8855da407e9c9ddacb39573b39a697722002025e2469d0b5e7ed65b58ad14,
      0xd75747c0ce007fab0b5b01dd8e2c738f182414614ce068310d51e401ffed08966e4dc235565691906dc9,
      0xa90ecfc0080dfa9ada8f5011fe85e92fb59a50f9b8d2065411801fffbb9608daee30069f5d09f8786b45,
      0x3d8e007fff84999b19900be035ae134fe1b6acab9c01ce68020135f816db8edf243fb6c61b5db3b4ff57,
      0xeb18030fe3dfd3dd497f0954b8c577a154d8d4b6d8ce001fff0c687b1d251ea988d7ce1968c144373068,
      0x7fd34d46cb7487ecb454b17d002177614d9fd55900020356cf8c40682cfc4bf1c8dd90939663a85a72a9,
      0xff822fc31fc51e90a84ad791d5f02cacc9c2ba001ffc42d88f6efb20562d4ae1a2fdc45eef94b5f03000,
      0x3f85db91b8d0495dfbcfac4ed4729dff8ac0020004f9231304764615ae5a0eb9d1948e4e8ca69f0007ff,
      0x744b37a17a7792268860249ede4bd77400202b48e2316e7be2619846844034e390e268abcbe000804dc2,
      0xb40636f826b51cf3c63af5d3048900020004dc29ec9620a0004fc5ac1174ccf72581963b0007ff751106,
      0x066fe9ba80140d12957712e4ab48201087291855f5a25e0d2d835b773459fe97895191c8806fa666f47e,
      0x96a6b172fe8caa58a5e9540001fffeb57c4be7184eedaf43235bfcb336f21d26aa000809f90dfc05f1fe,
      0x5da522f24d6951666340001ffffb8be7dba4c2a7e6344948d15ffd9e225606800080009f2d7bf29640ce,
      0xca50e0d0d988f02600020000f374454fb6054818c906788f9db28b8deb5000080000647d339099edbc73,
      0xddf0d8bda27ad800201d097d7e3f05f5064515987d2f5cc2cacc2bb200007ff71047af58a718a4dc25cf,
      0xc9c59e522cfc4200015983d4eaecb2643c670df670b285c1e99c5c0007fff4c97718200a458bb488ad35,
      0x101b65dc001ffe413d9045dafcdab88540c914a302de84138af48080008a913d10caab0c65978983664b,
      0xfea8800200049fafcdfff408a17f8d1423fc06a225f031b40008045e08996fcd12937edb689d02dc0823,
      0xa00020000279a28aedcdf1f7cf6eef358f101666badd30008000a4f2218afba5418fbbfbf865e9067678,
      0x01ffeaea1e6e21bd56e249694b7bee29cc02384e900007fffdf8f88f99642010292c33516d556bcd1423,
      0xffd325dc608029162ed222b4d777c362f689eb600080010012046aa40781a9ebab04fdec0b1fa43d6f00,
      0x252d23e4c0ad4ce01eaaa7517bb8de962b540008070bf005af6504de472af661ad669ba1d4946c00001f,
      0x044d91b4ffd9315a26d64ce6818b7e9b78807ffd9d8c0ffde0b99a5a8b3e29632e8662d9451bfe420001,
      0xa26620f62a04cfaf802451d2d6d2ba0007fff621c80cc31a5bc79a88438aea973b319b502900200010c5,
      0x00000000000000000000000000000000000000000000000000000000000000000000000002010d25fcd4]
  | 8 => words [
      0xde3e96af04e3259561523c0b1dc20a204e8a6000205e5a5324ca310c9d56b5b47771c491342bdb918000,
      0xa000664694063be0edbeb01a19c913830a000202494fdd47b52d002f54c39730b485fb0514928a00080c,
      0x182dbf80d8e7e31a1be51bdff7e983c000221c32daaf8146541a61f9fa5dd57da269f4b77f000088fac1,
      0x796b269b4f7ab233332aa23e43720001f379c9dd1f730eca50c43941d9dea8f31397373c000c2f13efd6,
      0xdaa23e6275427ed0b7358df98000219d36f5bf936b7f5469d53a093b73ffce3a290300007e551550952b,
      0x16ff0458dd8a8f6be063c80001fe0e0e1c8e95be037397b32f15998227f8874a50000aee78f2828c94d6,
      0xf13d308953ff5e2fa740001f4c22c8b4096350666caa896089c2644b5a6b0c00007f6d342e14029c3ca5,
      0xf7b20ab104fdf49bc0020805a89394c7515995a5cf68f276273eadf44a44000809fabebed3b48cd408e9,
      0x5319d7017d1ca0001fee25021bc8900075bce5a0aed173879bfb1f63a0007fb60ee42f55694a5494ab71,
      0xfc830631ad0001ff978f9bec3d4700d851ba1c2d4091ef679a76960008056ec490f60781da39f84aea73,
      0xeecd8a7c00204777ad7bf12196baed52f5f4b38a977ea0f6e480008081844bd3fdb52ae69254d90c45ad,
      0x09a60001ff29de0ff40f4f0c3b9bc7b37db3fb3c2a6c04840007fb635cdd130d980eb4b42143dc729b88,
      0x640020304eae23e00ae0f5ee9b0118a37833e349c23e40007dde1fb14fa5cb75d3fd4cc5eb9fa35dd090,
      0x01ff9a825a497e647728d6895d71fdc201c5e79660000801e5da3529a50de33c360e68a73f6c933df4a6,
      0x0863a3eddc2fef94bd88d19cc928670ab047ae400080dbc0194814cc083ea35e12c9e00da26a7ac06c00,
      0xcd6e2dc0e7ef02a28d9d601b023ffffd33200008018710801e4a5d4da7fb6de3be26a6cc1f9b44500020,
      0x9cb8a6dfc983b8833410d5a128c73fbd20007f2452cbdbb4e61b71fb3e8a56316384f097ef0e0002035e,
      0x407c31eedea02e0d94dda2f89f29440008008a6e59a5fd79f9669c947cbc639cdef675c370001ff96e5b,
      0xdd37d29236c2a3a61e71afd700c00080c7fce4e63e9cd481f051f4da43ef1c8fd3590e8001ffc8643ee2,
      0x00e4c65c33315d3c028b6c100007fc5c9d8f6675d1a311d4e0a905c56c4e3cd94c30001fdd1ac3744e60,
      0xba5ba40b23e260196ca4400080f86ed98f576781c7700cfa6011ba3b02521b920001f74305a5e0b1bbf3,
      0x485e46fc3fc0c061f4000801a670ba25ed1424158094e7bccb9a53f763d15400200726d30fb0c190c6cb,
      0xbf4956679ea24b00007ff78ef8730d09e562c67b82c13f86e409c344a18002004f1dd3bb4fddb38ed7fc,
      0x42857b51b94c60080500c1f4652cac60ff143d8b12f21960092d9722002045a8a9776adf0961d299f0b3,
      0x245beb1ece007fb1fd6c420a1c20df932a889b2ba22d9a1cb611e40200531385e6f10ddf3972c431dbd5,
      0x2ac5cfc0080d7a72e182a205a0ccab86212e182ebb83d99211801ff2f50d1abb18668955c74f9c1de59b,
      0x8f8e007fffc5b8331277e75bc6d81859b391279b0ecd8e6802011d74aeb5ffc13847f4324875f5e8a24a,
      0x331802d3b5d747b69d89bd8608e0340b74d372cc87ce001fff2c05b4224232d6bb2d55f6fc6effc74965,
      0x7fd34d46cb7487ecb454b17d002177614d9fd55900020342ef019f9561347ce59ce0dad9db109f1b2ee2,
      0xff822fc31fc51e90a84ad791d5f02cacc9c2ba001ffc42d88f6efb20562d4ae1a2fdc45eef94b5f03000,
      0x3f85db91b8d0495dfbcfac4ed4729dff8ac0020004f9231304764615ae5a0eb9d1948e4e8ca69f0007ff,
      0x744b37a17a7792268860249ede4bd77400202b48e2316e7be2619846844034e390e268abcbe000804dc2,
      0xb40636f826b51cf3c63af5d3048900020004dc29ec9620a0004fc5ac1174ccf72581963b0007ff751106,
      0xce56832232533578ceea3850ab48200fa0c45e093b43021214f89cb9a8a4ffb764faf1c8806fa666f47e,
      0x96a6b172fe8caa58a5e9540001fffeb57c4be7184eedaf43235bfcb336f21d26aa000809ef4b7a859bf0,
      0x5da522f24d6951666340001ffffb8be7dba4c2a7e6344948d15ffd9e225606800080009f2d7bf29640ce,
      0xca50e0d0d988f02600020000f374454fb6054818c906788f9db28b8deb5000080000647d339099edbc73,
      0xddf0d8bda27ad800201d097d7e3f05f5064515987d2f5cc2cacc2bb200007ff71047af58a718a4dc25cf,
      0x361d09f58d7c4200015983d4eaecb2643c670df670b285c1e99c5c0007fff4c97718200a458bb488ad35,
      0x6077b6dc001ffe474ce532e7a69ca060fd3cafd93f3282e9eaf480800091008ce17583b87d91e0d29ee1,
      0xfea8800200049fafcdfff408a17f8d1423fc06a225f031b40008045e314bce5b01621a26f82a84eeda62,
      0xa00020000279a28aedcdf1f7cf6eef358f101666badd30008000a4f2218afba5418fbbfbf865e9067678,
      0x01ffeaea1e6e21bd56e249694b7bee29cc02384e900007fffdf8f88f99642010292c33516d556bcd1423,
      0xffd325dc608029162ed222b4d777c362f689eb600080010012046aa40781a9ebab04fdec0b1fa43d6f00,
      0x252d23e4c0ad4ce01eaaa7517bb8de962b540008070bf005af6504de472af661ad669ba1d4946c00001f,
      0xc237c5bd79a8cfa22287045b7339acf278807ffe03b456903daffabacd6887a580dd7d97b581fe420001,
      0xce117f0e6ba97646a2fcda9d7c6e620007fff601252aba56c92d51d5e3f482f5323da5eee90020001265,
      0x00000000000000000000000000000000000000000000000000000000000000000000000002010d24825b]
  | _ => 0

private def controls3 : ℕ → ℕ
  | 9 => words [
      0xa8ea63a9b3a51ee35aef68a3215b6a20e360a000200d57309825c78b976dc23081a87529fdae6ef60000,
      0x6201c322f1b96e14780330b4d9b748fd1c0001fe46fa6f0f695c0b1ba2ae30bfa344aac807b07a0007fe,
      0x3f9b2808295eec4592c2ded578b53480001ea35e9f320e8021b0f113f5b1f02027a100902f000078fae6,
      0x33e56eec31571af0542739d56cc80002070ba2586488a69bdbf43a6945f790fa360b17880004d3c12cdb,
      0x8767d2f9cf443101c2767f5bc0001fd3cfc590fdf404e9068a09f63a1020f335a98500008011f73102ec,
      0x1d18fe89e62e6c10442bca000200522f9fa9457d54b842b06dee63555a5a66dd280005ae696987e14c4f,
      0x5dea1534de1145e02e80002086b5ef55d864b53769d37ac8d74b78468906cb0000802782ea007a9714ac,
      0x6976d84e1e389886400206395d1f69b417716db653a9a67d648d071316540007f45839ec0e2a008c4bae,
      0x065c577d575fc00020051cdfd595f30d304be33e9290b7f19fb1868480008005a4583b8f7c65b4efdf3d,
      0x8a476e7857000200b6f102a80b346e7873a8b1dfb4da09cd393f720007fa739c4b483e270cac849eb7f6,
      0x8c5749e80020422126608ded192d242aeac2935c2ea4b6cdb06000808ffc9f9daef435a023d731801eb4,
      0xdf620002008bd3185284c9e50283b6666da1d04d41008bec000803677970f1466f4a0154ab4c8b39f631,
      0x58001fd68d3bcce2f66054d99d3ef70833ab6569e0f9400081a11cc5e50de71431953b9a8a4970a045dd,
      0x01ffe52b80dbb685b84f13e9e98b3b3b54dc8ee5de0007fe7a0d5f9aec56ec44a049324b0ac16509ba39,
      0xf9dc2dbd54ebf425a3597f60ef72b14832f3f5800080b0dca9711dd45606d39cfce726766aa66257f100,
      0xc941b54e7552b5edd412bd7f7de8b18cd7600007ff2eb619492316f2339adf235bcf995ab312ec90001f,
      0xb2bb6a38c00cff7fb6c4c40c7d559483800080afcac09718fe8636b84882182aa9d9309e88f40001fd3c,
      0xa5035731819653554179748f181c900007ffc14bca4c2049ada02775ab205997a56d28f180002001643a,
      0x003836c3542b364f39eb23d170000080b5e179e2bbfcd71f698497a91ab3de439c198e80020023ebadfa,
      0x1de536a1d2ba344f4e3bb4d8000800d534eb9f9648816e2ec08301d6966cc29c02b0001ff93ec89dd0a2,
      0xf84674fccee2b8eb58ccc0007f5329f0f168814206c13faca6395266197ec5f8000205e54136e8e93448,
      0xbede2f0a3adf1b7d6c0008014081bb6d34a61133c9cf488e35bf6fc3f3ba80001ff8c32c49fe01f2dbb8,
      0xccc46ceeab1dcc800080066559ef337095528f7fe8a79696ef042f284d0001ffcfa22e1c9d798bc670fb,
      0xfebde7d60b8c6008066f5d01450d0996ac0b17f716db2e009bb03f2200202cb54bdd48fca661ca8cff2f,
      0x755cf68cce007fc47531d2f38120c133734b209dd71b05e9f211e40200ba1a1eaf69dd4e240f874044f6,
      0xe43dcfc0080cf9f86c2f15b13096e900dc8c1c77da44173811801fe8d478e14c1977f541e8ddae139ca9,
      0xa98e008000036c8adfcc5ed70c048631605cb67541b64e6802010555de1cd8e5450dc0cd9bd188b47690,
      0x7b18029d182f091a42c8f779db1c77df11afaed552ce001fff49f7cec4020630f08bbe1e0c9b5c48f0e8,
      0x7fd34d46cb7487ecb454b17d002177614d9fd559000203323c0021821b2b60f4a2ae61409ecff79da1d4,
      0xff822fc31fc51e90a84ad791d5f02cacc9c2ba001ffc42d88f6efb20562d4ae1a2fdc45eef94b5f03000,
      0x3f85db91b8d0495dfbcfac4ed4729dff8ac0020004f9231304764615ae5a0eb9d1948e4e8ca69f0007ff,
      0x744b37a17a7792268860249ede4bd77400202b48e2316e7be2619846844034e390e268abcbe000804dc2,
      0xb40636f826b51cf3c63af5d3048900020004dc29ec9620a0004fc5ac1174ccf72581963b0007ff751106,
      0x963d1c89e4925ddf085d5dbcab48200ec69226eacf03d221bf0f9c4c3439285a5e4dd1c8806fa666f47e,
      0x96a6b172fe8caa58a5e9540001fffeb57c4be7184eedaf43235bfcb336f21d26aa000809e588f90545e3,
      0x5da522f24d6951666340001ffffb8be7dba4c2a7e6344948d15ffd9e225606800080009f2d7bf29640ce,
      0xca50e0d0d988f02600020000f374454fb6054818c906788f9db28b8deb5000080000647d339099edbc73,
      0xddf0d8bda27ad800201d097d7e3f05f5064515987d2f5cc2cacc2bb200007ff71047af58a718a4dc25cf,
      0xfc82ccb021fc4200015983d4eaecb2643c670df670b285c1e99c5c0007fff4c97718200a458bb488ad35,
      0xb0d407dc001ffe4d5c3a1ff4505e883cb9b04b0f7b8681c04af48080007db82966d94c36f44d03adc0f6,
      0xfea8800200049fafcdfff408a17f8d1423fc06a225f031b40008045e59fe2ce8f030b57287b80701aca1,
      0xa00020000279a28aedcdf1f7cf6eef358f101666badd30008000a4f2218afba5418fbbfbf865e9067678,
      0x01ffeaea1e6e21bd56e249694b7bee29cc02384e900007fffdf8f88f99642010292c33516d556bcd1423,
      0xffd325dc608029162ed222b4d777c362f689eb600080010012046aa40781a9ebab04fdec0b1fa43d6f00,
      0x252d23e4c0ad4ce01eaaa7517bb8de962b540008070bf005af6504de472af661ad669ba1d4946c00001f,
      0x8021f9c5f3786dea1e37bbd064e7db4978807ffe6381bde363889ace9ab1aa57f136cff910d7fe420001,
      0xf9bcdd26ad4e1cddc5d56368220a0a0007fff5e08248b19336930923845e1b532949b08da90020001406,
      0x00000000000000000000000000000000000000000000000000000000000000000000000002010d2307e2]
  | 10 => words [
      0x6f345dc49c623f573af14ab9cd6a3db185cde0002051378903c8653bece86c92f09467d37a482e3e8000,
      0xe9fd050d86b098d2ef852e61dfda1ee9ce000202432830e556bbca5676e34dbe5e05cddf24a21a00080a,
      0xa62b54e4efe05579e28b958521a60d400020952f1790f05bda2ecdd50e9c02160dfe3eddaf000083a74f,
      0x368f7f5e39e1a0c5ec7bd974762e0001f7c0a78aaaeb152696ac39b5a38e171f0b7886540009fa1e72de,
      0x9ec49a5bf289eb3cd614b19c00001fab879b5afc6421130ca76fbb41be5ef44031cb0000800947fd4ae6,
      0x02f035322808f115025b7c0001feeefc0e5753975250a53cbfc42f742d1a60cce0000994717f82c1d1a4,
      0xa889d342497fc4e958c0001fac86e9a3eebffb0dd1ee3ed8af3844ccaeffae00007fcf6ab504e6dc0ea2,
      0xcf9cbe4a4b9cf268c002078a7fa6b181c1d8b7b5c0e8273bd5c26418114400080a284222d4df22c1a68d,
      0x781dd6965bd2e0001ff6391624c8680b0bfcf34e6fab7efb9cb0579360007fd4eacb501f3bd1e4f21ca9,
      0xa67490f2f90001ff64399a9baf9407a2e3e2ac82b27834b14ce84e0008044acb9fda4bbde2ed181a2f78,
      0xa6d1a714002045f96ce5e7a15f82d788a06059caf8e3fe42b54000807cd66bc46c2aafefd380dda55526,
      0x912e0001ffc06958a0e591a128bf8598edde721a23fbe7f40007fdd48c070576f39d3648f6317924c306,
      0x0c00201cb410b4332235525a0fc177001e86d3cfad9640007ef8b87ca06021e654f6c2980608e1d237d3,
      0x01ffadb353749c707d65f4728e9daa9d4bffc5724c000800d8e63707dd760be93aafb4a159dfb00b15e9,
      0x048848febcc6b06266cf1401028c05d56bbb26c00080cf76b13a9664e156e271c4bd2a83269853c10600,
      0x96d2074f18c5ab5da37cc0650fca2c8d2160000800713f4f89fdc529cd47f7bfa62f1aaf74187c500020,
      0xc66b47057a396b7993245b526567ed7be0007f8eaae73c43575eda7c40a8071d16a36957bb6a000201de,
      0xd475e70394200733a35f28295db05c000800570aa2c29297aa2622d8cbe5bd1fcf41f10390001ffbc5e7,
      0x61644ae6e3526ed97b3ab35dc1400080c30318cd3b2ed5e0ab50385231d0788f73cb6a8001ffe0e06371,
      0xc439ed6f58ed420724bcaa200007fea60e48c92d6effe042f048d60e049ecc886330001fea8089e2fe37,
      0x73d62f309bf80e2b993d4000806bd6ad6c10ba09accf582a410a3c6d3e46b6be0001fce354afe116a38f,
      0x791e90fcbb304c9a640008018f08af770ce6c57ff9bc834271921fe509e6ec0020006047d51be57deec2,
      0xe10be42b9f66a200007ffd628156fe3d7fb87360b4b7aabf580050bed08002001cd3bb762df3666beb84,
      0x2a531bd3b9cc600807d29ea1bb927717101e088291736e612448bf2200203ce201687f6a0296202f7adf,
      0xee2b7b4ace007fe2316dfd74d8c2e18befa22a7316042c461c91e402012378c76a82bfe8cc5c69bce55f,
      0xc7e6cfc0080c7e86379c398288ab60a96229d0946663c8de11801fe4101d7f080159815279aefb3b0292,
      0x4b8e0080003f92b637aa47317ed504dff7a3c5cb127a0e680200ee6c31b87fc4849a47f781d122f19d3d,
      0xc318026f8d2d4ad4a5c0e40809f5e5f16bb5fdc8f1ce001fff63d80e14a5d9e9048e1bdfb9d8019859b5,
      0x7fd34d46cb7487ecb454b17d002177614d9fd55900020321db8969b78a91677b29a1d3f11711c995e04c,
      0xff822fc31fc51e90a84ad791d5f02cacc9c2ba001ffc42d88f6efb20562d4ae1a2fdc45eef94b5f03000,
      0x3f85db91b8d0495dfbcfac4ed4729dff8ac0020004f9231304764615ae5a0eb9d1948e4e8ca69f0007ff,
      0x744b37a17a7792268860249ede4bd77400202b48e2316e7be2619846844034e390e268abcbe000804dc2,
      0xb40636f826b51cf3c63af5d3048900020004dc29ec9620a0004fc5ac1174ccf72581963b0007ff751106,
      0x5e23b5f196d1864541d08328ab48200dfb87d924b61986cd21aeda6cc92fd5473f5f31c8806fa666f47e,
      0x96a6b172fe8caa58a5e9540001fffeb57c4be7184eedaf43235bfcb336f21d26aa000809dbc67784efd6,
      0x5da522f24d6951666340001ffffb8be7dba4c2a7e6344948d15ffd9e225606800080009f2d7bf29640ce,
      0xca50e0d0d988f02600020000f374454fb6054818c906788f9db28b8deb5000080000647d339099edbc73,
      0xddf0d8bda27ad800201d097d7e3f05f5064515987d2f5cc2cacc2bb200007ff71047af58a718a4dc25cf,
      0x64fa48652a7c4200015983d4eaecb2643c670df670b285c1e99c5c0007fff4c97718200a458bb488ad35,
      0x013058dc001ffe536b8f0d00fa2070187623e645b7da8096aaf48080005bb813f9ab3436ae44ecd30f85,
      0xfea8800200049fafcdfff408a17f8d1423fc06a225f031b40008045e82b08b76deff50be174589147ee1,
      0xa00020000279a28aedcdf1f7cf6eef358f101666badd30008000a4f2218afba5418fbbfbf865e9067678,
      0x01ffeaea1e6e21bd56e249694b7bee29cc02384e900007fffdf8f88f99642010292c33516d556bcd1423,
      0xffd325dc608029162ed222b4d777c362f689eb600080010012046aa40781a9ebab04fdec0b1fa43d6f00,
      0x252d23e4c0ad4ce01eaaa7517bb8de962b540008070bf005af6504de472af661ad669ba1d4946c00001f,
      0x3e0c2dce6d480c3219e87345569609a078807ffeace301cff107ccc0989d826af1451da397e1fe420001,
      0x25683b3eeef2c374e8adec32c7a5b20007fff5bfdf66a8cfa3f8c07124c7b3b12055bb2c6900200015a7,
      0x00000000000000000000000000000000000000000000000000000000000000000000000002010d218d6a]
  | 11 => words [
      0x51f3fb7762b45cf735ea280181c742cd22dd2000204209b8f1158b5cbb77c050768acb0ffb0556ef0000,
      0x6705380bf3741273d8bae412071880b900000200f8e7cd25bc6b12d661ad4e3f723a59efe5926a00080a,
      0xbc2b6f66a7cfe64e9c5aae3d23305000001fc0c24a2639209d9a3307972f922a6d3734c33f00007e2c9f,
      0x462e1154a4b96cee1f1171b3a2d4000200099954453162d3dbbd0236f80a8812e395af000006fbb85fb1,
      0x9f883b6a83ab1aba45d9f93440002061d6ef2c62c7027adcb3cc41f134d5ae069f2500007f0e927213a7,
      0x0642e35a91b1a0c5823a2e0001ffa089cdb125a906196c6b9dc16e77a45de704b80007365a362191ea1f,
      0xbf3ee8035b78ca4ece00002028bdde44da11c0904bdc2931359e52182b9fb500007feb4c6f57a0192094,
      0x1941d2a0a1030f77400206f91fb8a9b1aebd71a3a956d3e673566ed7b3540007fa372c17aeb0537ce06c,
      0x29dc182e878700001ffd7d396a5a94e38fe1080c96496f7da846141f40007fe96ad5c974e21bb97c7b55,
      0x3a43f4ce8b00020071cdc793f71dbfd3a8ae34e95f13d058cd4c0a0007fd4db6094a90f8c966347258c4,
      0xacafeb20002043c35dcf3dae70fe6f36db281cebfdc610789c2000808059031015678b6bf0ad93234cd6,
      0x5c1a0002001e92104b750ec6b2d6bcdf6ee7bd60d4b95c9c00080114ff559a1332e3eabef4fab461241d,
      0xe0001fefee2d50f4003f64394a9d677387bec9d10741400080860a11e3f56e90f337e503db4cce2db0da,
      0x01ffcfcec1d47ebd5f953b8380550e5528e6fdef5a0007ff81bc08355c78d657eb568b38fea9d516eca1,
      0xfdf90a1b2734b8f90a82616738039adc7f9bd0000080bd71ecb1756fd9338fcd2341b8976cbf71265b00,
      0x9ebcf11ccc5ca1f96682e5a0a08fd81a7b600007ffe21503562975b2dd932f7b0ba985527e73e790001f,
      0xbc52cdb9ec4e7748a0fd3e9d79bcedb14000803bb34e41ba63bed3031932ba4ab6ab581c3c100001fefb,
      0x5f53f210583b4c5faf9517a755a7080007fffae2c52597193294c2a7d30ace5c981a4848a0001fff38a6,
      0xca437568997397e392299cc182800080bb2ed02c552d6314901936c3f2f06d8153e3d2800200093e58cb,
      0xc82543b668eefc61e5874ea80007ff8a488fea7007afad5f354a5f50f0ec353629b0001ff14e6283c22c,
      0xfa9ebc62e5cd581dbaf1c0007fcec04aacf9d7e270b4c755e40883b13eefcaa4000201474d63004ebfab,
      0x3c0e98d2e8c48ea5dc0008015e9b78a1cc00cd74013a861eee1ef3964ca518001ffcc59096273d1c9ec6,
      0x48908ff955e8d580008001c763239a25a4c08f35601efd80c1f3bcfc780001fff73b5d1f6735315b8cf9,
      0x820a4923c30c600809206f685f50b0504abcaabf54dd974d754e672200203447b3c2cbe466bc7ca54b7b,
      0xb2988a98ce00800af0e30a693e9e09b89cc43e6689448dde90d1e40201908be6bb064515e888faa8f93e,
      0xc830cfc0080c0d7700d19be783d0d1892c7ca743b133f81c11801fe75e3f1668e000647631be50758979,
      0x358e0080007c06c8d02e754a98eb3c6e88f0c22d5ed6ce680200d988363159d830f6b50f66d57b793762,
      0x0b18024e97183fb232f5b0086fe82117c32ed49f1cce001fff773fb5266eef2fd2cf848d24b69791b68f,
      0x7fd34d46cb7487ecb454b17d002177614d9fd5590002030f4a4a5ccf99730ef1061894529f4ff03aaf17,
      0xff822fc31fc51e90a84ad791d5f02cacc9c2ba001ffc42d88f6efb20562d4ae1a2fdc45eef94b5f03000,
      0x3f85db91b8d0495dfbcfac4ed4729dff8ac0020004f9231304764615ae5a0eb9d1948e4e8ca69f0007ff,
      0x744b37a17a7792268860249ede4bd77400202b48e2316e7be2619846844034e390e268abcbe000804dc2,
      0xb40636f826b51cf3c63af5d3048900020004dc29ec9620a0004fc5ac1174ccf72581963b0007ff751106,
      0x260a4f594910aeab7b43a894ab48200d429adae0f5b8d8a532bcd75959a26344d24411c8806fa666f47e,
      0x96a6b172fe8caa58a5e9540001fffeb57c4be7184eedaf43235bfcb336f21d26aa000809d203f60499c9,
      0x5da522f24d6951666340001ffffb8be7dba4c2a7e6344948d15ffd9e225606800080009f2d7bf29640ce,
      0xca50e0d0d988f02600020000f374454fb6054818c906788f9db28b8deb5000080000647d339099edbc73,
      0xddf0d8bda27ad800201d097d7e3f05f5064515987d2f5cc2cacc2bb200007ff71047af58a718a4dc25cf,
      0xb786def7e6fc4200015983d4eaecb2643c670df670b285c1e99c5c0007fff4c97718200a458bb488ad35,
      0x518ca9dc001ffe597ae3fa0da3e257f43297817bf42e7f6d0af480800036004df2a06b668ff59700cd84,
      0xfea8800200049fafcdfff408a17f8d1423fc06a225f031b40008045eab62ea04cdcdec09a6d30b275120,
      0xa00020000279a28aedcdf1f7cf6eef358f101666badd30008000a4f2218afba5418fbbfbf865e9067678,
      0x01ffeaea1e6e21bd56e249694b7bee29cc02384e900007fffdf8f88f99642010292c33516d556bcd1423,
      0xffd325dc608029162ed222b4d777c362f689eb600080010012046aa40781a9ebab04fdec0b1fa43d6f00,
      0x252d23e4c0ad4ce01eaaa7517bb8de962b540008070bf005af6504de472af661ad669ba1d4946c00001f,
      0xfbf661d6e717aa7a15992aba484437f778807ffecfc6de2e84f1e2bb6cb000cef2bb2a3d8b63fe420001,
      0x5113995730976a0c0b8674fd6d415a0007fff59f3c84a00c115e77bec5314c0f1761c5cb290020001747,
      0x00000000000000000000000000000000000000000000000000000000000000000000000002010d2012f1]
  | _ => 0

private def controls4 : ℕ → ℕ
  | 12 => words [
      0xb3eae68e5a6945645cec9fa2757253d3a2596000205d678c65e471d19d961173b598010652d733cb8000,
      0x501e92957d4cf5284ffc31d287767a7e92000202f7d60e1e30e9ad6372f4c12b304c7c470a386a00080f,
      0x6a527e7522a17e4f0f360633ed8afec000201ea823891e4e786da97d0fe38133cb0e324f1f0000811b7c,
      0x5e9fd4173f80a918d8454e3768ea0001fd406715cab113251b7a6557e4ccaeb2f52ce0ec00086aebba5f,
      0xad7835f53e005621e822421e80001f9e5bac264152dcf64b0762ca8b54be9823ad6300007fe4a5293aec,
      0x8877c62da0ac8d42bb47300001ff578a912b515c549cef9cd0b3ed81d3fcafb3f00008553f56113ad46b,
      0x026fd89635ae34ca2640001fed41501a7c7f127af43433b440e3a1155b682000007fe67d16e84e8e22a5,
      0xb3d9b58871e00885c0020750a9338250549727cc4227c50e533235ce60c4000802ea63904a8fdf255f5c,
      0x02151fc350ed20001ffb070ce1306acb97d5a0a4478f3f237de6cad720007fe63ef01fdc54484b02f5ed,
      0x405da50c850001ffc9777dfeebcf7ca06ea57efbd3fb405c354a8600080133e5f3cfa79f7d166a78363f,
      0x951e232c002044f9c87b0d3c5e80cb536b1161c67124423a8e000080760ba5ab90d5795236925332975e,
      0x3d3600020001ed69754ad1839c7101d0f0926cb68a8f49e40007ffa1f4f06ebd4cc9afb885217db15ef1,
      0x34002006d61832f8c9d923e333ed33175ad97c9f9de640007fc73b32877014e716dc7d6a51eb9aa1e4d0,
      0x01ffbead94f5424ace6f4c2ce7f64b0acc15a408b800080029189a62f5043c086703195f8ecaa3454b0c,
      0x0134b7359f54e52ace64ebbc6b680260b31e1f400080c62c6b8d0d27d20966a879e41d54385334902000,
      0xecaba77edb72781ee341ab59e972e70a4ba00008000c1d1002c24e8ddc96fd0b84d6a08b44cbb2500020,
      0x103cdc1a0b976f62250cbf7c9e431c0ea0007fe6332a2f8653d1d46bc66b6d2fa8f53d9c5b8600020070,
      0x005435943b4b678d109bd8d697faf4000800286014cca48eb785fc6b011db6d1a2d96467b0001ffda0bd,
      0xf06782d4bc5cf8f3f79a474061c00080bf01bf58c6d4b3489980087bef53421d279a768001fff54deb37,
      0x925a380e9ebc2dbcf88f11300007ff3f65935ea60e441dfd0d247e90bf9424476230001feef9bd3be916,
      0xb86ab8d6c2c320baf486400080120ea570ed5ab5ca2c130a9a69d5d906ac146a0001ff91df8766c66c77,
      0xaadba075f046364ad400080178bd3fb7e74724601a2f17ed4ad0cc1897ef84001ffd80b1dd9a296209e4,
      0x2aa59fb617c5f1000080000f714240dfe23927bcfb3896799c64d1058f80020005ace243ebf5bf2e774e,
      0xc2a8a19f264c60080a4eb7e7c6db70b07b569a3f333c659161188722002037fc9d953b0c9e030bb8a8b7,
      0xe67535b6ce00803e725342abce4902d577e7e2335b37ab60aa11e4020202afe343befc3c2ec4c905bcc5,
      0xd78bcfc0080bac2584d6cb4dfccdfaa9b5fa13450c05ae8a11801ff57521c9e8c561d59bc9067aa4a37f,
      0x278e008000baa4d65f75be01d3e8d4e623ce182d048a8e680200c77a782fcc99842c3374b73f49246611,
      0x5318023db8361a7f56eb8852e76ecc275862a84f8bce001fff81c8070b9e873636eb0d776dc8c6113a3a,
      0x7fd34d46cb7487ecb454b17d002177614d9fd559000202f7b2d12b4841464d13a58736fd52626678c2ff,
      0xff822fc31fc51e90a84ad791d5f02cacc9c2ba001ffc42d88f6efb20562d4ae1a2fdc45eef94b5f03000,
      0x3f85db91b8d0495dfbcfac4ed4729dff8ac0020004f9231304764615ae5a0eb9d1948e4e8ca69f0007ff,
      0x744b37a17a7792268860249ede4bd77400202b48e2316e7be2619846844034e390e268abcbe000804dc2,
      0xb40636f826b51cf3c63af5d3048900020004dc29ec9620a0004fc5ac1174ccf72581963b0007ff751106,
      0xedf0e8c0fb4fd711b4b6ce00ab48200c9ec092499316803ae820134fd7aa2f19e11171c8806fa666f47e,
      0x96a6b172fe8caa58a5e9540001fffeb57c4be7184eedaf43235bfcb336f21d26aa000809c841748443bb,
      0x5da522f24d6951666340001ffffb8be7dba4c2a7e6344948d15ffd9e225606800080009f2d7bf29640ce,
      0xca50e0d0d988f02600020000f374454fb6054818c906788f9db28b8deb5000080000647d339099edbc73,
      0xddf0d8bda27ad800201d097d7e3f05f5064515987d2f5cc2cacc2bb200007ff71047af58a718a4dc25cf,
      0x3c2bf24b977c4200015983d4eaecb2643c670df670b285c1e99c5c0007fff4c97718200a458bb488ad35,
      0xa1e8fadc001ffe5f8a38e71a4da43fcfef0b1cb230827e436af48080001790d8aa6e21757ddafcf53ded,
      0xfea8800200049fafcdfff408a17f8d1423fc06a225f031b40008045ed4154892bc9c875536608d3a235f,
      0xa00020000279a28aedcdf1f7cf6eef358f101666badd30008000a4f2218afba5418fbbfbf865e9067678,
      0x01ffeaea1e6e21bd56e249694b7bee29cc02384e900007fffdf8f88f99642010292c33516d556bcd1423,
      0xffd325dc608029162ed222b4d777c362f689eb600080010012046aa40781a9ebab04fdec0b1fa43d6f00,
      0x252d23e4c0ad4ce01eaaa7517bb8de962b540008070bf005af6504de472af661ad669ba1d4946c00001f,
      0xb9e095df60e748c21149e22f39f2664e78807ffebc1c0ed7be0b2ee9bc6d1674674bb96d2c21fe420001,
      0x7cbef76f723c10a32e5efdc812dd020007fff57e99a297487ec42f0c659ae46d0e6dd069e900200018e8,
      0x00000000000000000000000000000000000000000000000000000000000000000000000002010d1e9878]
  | 13 => words [
      0x3677af5cca63b8aa9da88e5550f597b8032da000206632b793b5eaa7212254ff77df30b7bb8b4e580000,
      0x396b47e1f0410547acc59575f26d602464000203eca6141c3f324ffeee8c2d678ef37727a7ef1a000814,
      0x91f2e086371b4afe948107e0c7469b800020279aa9fc2bcd09cbe95dd3f1c7b181d25a9b8f000080a9e8,
      0xbf30395e8906b105d185d3d717a0000201e3abf2808af16dc4b524bb49a633797bf987780007e1ddf93d,
      0x3e4332a2c8264d54e921f694c000200ea64d712e86c2b78242813100a5faa0752cd50000800aa0880ad0,
      0x91cce0f8aba5796c734dd20001ff8f623348a1fc7ffafc29aecbc4f655c9deedc80007cfb5ae1d53f8d9,
      0xb8d561cb5b67cb1fe98000200488829746ce2f9c3cd41839a77ecf4ed7036f00007fe9d9b6c90bfaa6b2,
      0xe13d9e392de2c708400207470784efc9454dcd383127e96c1c3560a625d40007fe63305666953def474c,
      0xa406a25ba6b640001ffbf7c8f1840de3e1b7901f14d5113fe9e09a8a00007fe7125b0eccfa7c3ee83b3a,
      0xd1f2bb9fdf000200145c4770434f7194e34125569da1055d4290a20007ff7afdb89e50cfba3454e681b5,
      0x79b78c58002044b36dd1eae472a3dd7133ef1dc0b6e23b38b3e0008071fcc8cbce2e0eeae796ac8bb0ea,
      0xf9920002000ba2cb2f0b795b27605ad6736c0ef117e4bbcc0008003a7a58c79ae0fd5d4b0f78ccb82089,
      0x68001ffdb488deb0890c00ea1497222f4bc3a0af9c314000801415f18a1d515c50077e8c38a34952b7bc,
      0x01ffc5b8677cf1ba64222b1fd2fe677576879f46160007ffee6e247e02b902684752aa811c4fd0ab6208,
      0x002bae8ca04e0d60a63242021394a88f4aa1e2800080c2b86d83e4b04cdd7a36deb5095c23b7a6de0500,
      0xef30112e3336561ec45a40fa205808916c600008000e5b42c47076a3e61c7ae5dbb13ad8426dc0900020,
      0x51ffecf3dc7ec53cf5fd1fd90dbf8f5f00008006b6e1906ca72d9060430e8312d0cae725ed6c0001ffd5,
      0x8fa67e2b0ec23258e8a53315af1e8000080014dc8cac2a120ac65ae0b8fe2c5807b3b34fc0001ffe56dc,
      0x426c728c0f743cfbc47583dead000080bd7a378e312f15494febb21ece32e38806bc868001fffd5a2505,
      0x177e86a91449cd5aa5132c780007ff9c411c100a14af9619e046bc5b7624c12148b0001ff139876036c7,
      0x6bec0c29f15ad2a9e576c0007ff6ac5247dcfaf5b3557abcb26527f43c9818d00002001b17513f36bb1b,
      0x0a398fd57beb34824c0008017080c60f226548bee7ffa6e9ebfd1a9b96e0b0001ffd014753bf3c745033,
      0xd8b52d4a1f4dbe8000800087d290cc8a47245dd54e1ae736c1a4571d63000200018be38ed51d2a39ebc9,
      0xa8f3571ee28c60080b5360b288c673a5c15b7293feb295f8b9fe6f22002036b3312511f0a73b69f1f163,
      0xad928de4ce00807c7480ef17a35a95fe7e439b94b6390579c391e402027b4123a77774c2553f63d46c25,
      0xe867cfc0080b5fec80b35623ce699b1479178757c829f5c0118020110b09bc01c1730bb1f78246a9c2c7,
      0xe18e008000fd48f29b9cf636a96f764fd7c6345ae1534e680200b913845c3d81b843ee86df6f42cc4a5c,
      0x9b18024072cd0e087e2699bf4b0589f56b99edd1f6ce001fff810a46d675e32d0c7bcbefb5a034f31779,
      0x7fd34d46cb7487ecb454b17d002177614d9fd559000202d6f41903704101ee1be36c6d14b4a04e8f80d1,
      0xff822fc31fc51e90a84ad791d5f02cacc9c2ba001ffc42d88f6efb20562d4ae1a2fdc45eef94b5f03000,
      0x3f85db91b8d0495dfbcfac4ed4729dff8ac0020004f9231304764615ae5a0eb9d1948e4e8ca69f0007ff,
      0x744b37a17a7792268860249ede4bd77400202b48e2316e7be2619846844034e390e268abcbe000804dc2,
      0xb40636f826b51cf3c63af5d3048900020004dc29ec9620a0004fc5ac1174ccf72581963b0007ff751106,
      0xb5d78228ad8eff77ee29f36cab48200c12ee65889367361f37bf0e8e3560958d35dc51c8806fa666f47e,
      0x96a6b172fe8caa58a5e9540001fffeb57c4be7184eedaf43235bfcb336f21d26aa000809be7ef303edae,
      0x5da522f24d6951666340001ffffb8be7dba4c2a7e6344948d15ffd9e225606800080009f2d7bf29640ce,
      0xca50e0d0d988f02600020000f374454fb6054818c906788f9db28b8deb5000080000647d339099edbc73,
      0xddf0d8bda27ad800201d097d7e3f05f5064515987d2f5cc2cacc2bb200007ff71047af58a718a4dc25cf,
      0x3aece4437bfc4200015983d4eaecb2643c670df670b285c1e99c5c0007fff4c97718200a458bb488ad35,
      0xf2454bdc001ffe65998dd426f76627abab7eb7e86cd67d19caf48080000b69b579c986125c71196ea3b7,
      0xfea8800200049fafcdfff408a17f8d1423fc06a225f031b40008045efcc7a720ab6b22a0c5ee0f4cf59e,
      0xa00020000279a28aedcdf1f7cf6eef358f101666badd30008000a4f2218afba5418fbbfbf865e9067678,
      0x01ffeaea1e6e21bd56e249694b7bee29cc02384e900007fffdf8f88f99642010292c33516d556bcd1423,
      0xffd325dc608029162ed222b4d777c362f689eb600080010012046aa40781a9ebab04fdec0b1fa43d6f00,
      0x252d23e4c0ad4ce01eaaa7517bb8de962b540008070bf005af6504de472af661ad669ba1d4946c00001f,
      0x77cac9e7dab6e70a0cfa99a42ba094a578807ffe61d14fa43b1803762d58b44bc0a98ed8badffe420001,
      0xa86a5587b3e0b73a51378692b878aa0007fff55df6c08e84ec29e65a06047ccb0579db08a90020001a89,
      0x00000000000000000000000000000000000000000000000000000000000000000000000002010d1d1dff]
  | 14 => words [
      0xcff903dfbdec0f24b757b31537463aba11c4e000207881444408b601b3d6c99de07656b09c4918588000,
      0xa87146c6cc241c79e815ed758e8dea3c5600020635fc395c46493860b7ec546fc457ef41dced7a00081a,
      0xcc97707a2122f66bb2bbcb6b6217e840002062e87596e32a9c479b97c80ff4453e738e7fcf000081bb13,
      0xd98d05640a115fec622db54b7d26000207e7619107af23040665186578ff9058a0fd6204000827bb8d7f,
      0x5daa6c4d07b92d82703c95d10000206c7e9de32de8b7d729a2c44d86aaf7e091ec4b000081f234bbd3f9,
      0x6ce4ebe23c8cb8ea39b9640001ffc7b17d6deeca0d59fdf002bd3c4c2d6676c9800008334d06263d5ff7,
      0xe3895d69388268f08fc0002001392e639d12d200779dc4cebe5c1d54191f6200007ffc0db5edc3c807db,
      0xef828891e479f212c002076e7f67acf4dcac10fec4c82d62c47f49a392c4000801e3a0f41e58d26c5587,
      0x0ef47349d1b360001ffc6d3d9b2b41b184935c53651d92588dc5b526e0007fea6e992c5052696ac2f3f4,
      0xd34f4e1a1100020005d4987868b93461eb7599d83d82c39eb0003e0008004b9c1088a6f9cbfefeb9bbf9,
      0xa683ffc400204510095ad5494292f26380e93fa9938ebb36b6c000806b58a5805410f9895a00f15e53c0,
      0xa63e0002000cb877526e89b62b4ece0fd3fa4823fcdd7a540008001061b4a549f36e802b1601fa900591,
      0xdc0020018d78ae6cf54f5c1e63e077a585e67aeca18e40007ffa76a43c5fd591aed2374bacd9204f3a29,
      0x01ffc34ea55173e0589bdac9a4b9e9c7bc98d74f24000800099593eed142c088f75e1a1e5135e8966d2a,
      0x01143f98b6c02612ef07f6fe69a7bb08f73487c00080c3e44cc366ea5efdcfb14b43ab57e27524b13a00,
      0x068d00b383d8e9c266681d7f2ff03fca23e00008002cc5ce439da070c7d36d03e6b22b22c5d9a6500020,
      0x24e2fdb5794dcd72dce45d709107664d60007ffe96af17b281da4bc541d6ee97f7c46c58206200020016,
      0xdc971100fcac62684e77bd529afc0c0008001aed2ba48e80a20af58f6d3df06320f973a7d0001ffe3ac9,
      0x630ab52eadc5ebbb691b1e93d2400080be0207bdb24d2f257bb2ffc3f8555789329fb28001fffaaf7522,
      0x1e8502e234dd0435193c07400008001098c45fde29408c7323a819437d8f2a052930001ff2c0598c393c,
      0x37bc84c390d94aa7ad5f4000800e9717b233a77f356db36eeab29896666e2a9600020021eaefd3ad918f,
      0xbeafbe673b859d63440008017855b6045c81f7a8333e079ad9ce7dc108e71c001ffce9330d530a27abf0,
      0x3d7e58498e430800008000814e9ddee123a729c33e10004324fee5ed3e80020002c17956782b415f01c8,
      0xf1af9b7bf6cc60080c24525b3ba5749e3c3acf4f8962e54f52576f220020372ec9a599198017c1bf63b5,
      0x2bc1a462ce0080c4b62e5887d9698c4fad0df045c4a41cd73891e40202fb9c0e88fa3e0f12285a16438e,
      0xed34cfc0080b2e26b16ecad6d36a71d2f04a763b36f1d7561180203cd63b0f2de4293da7752c81665973,
      0x238e00800145cf313ac0f2c89320c8b4b4638347d2ef0e680200af23e75f120a074711a54bc61f4a0555,
      0xe318025a49234d1a152b11257527fd573d1d1a1e15ce001fff729fb7993644452f1cd5471cce8c138112,
      0x7fd34d46cb7487ecb454b17d002177614d9fd559000202a6586b6a6d343eeaff9f21550a6ecda5173d59,
      0xff822fc31fc51e90a84ad791d5f02cacc9c2ba001ffc42d88f6efb20562d4ae1a2fdc45eef94b5f03000,
      0x3f85db91b8d0495dfbcfac4ed4729dff8ac0020004f9231304764615ae5a0eb9d1948e4e8ca69f0007ff,
      0x744b37a17a7792268860249ede4bd77400202b48e2316e7be2619846844034e390e268abcbe000804dc2,
      0xb40636f826b51cf3c63af5d3048900020004dc29ec9620a0004fc5ac1174ccf72581963b0007ff751106,
      0x7dbe1b905fce27de279d18d8ab48200ba219bac7fbdfb2e31780495264def3659ab9b1c8806fa666f47e,
      0x96a6b172fe8caa58a5e9540001fffeb57c4be7184eedaf43235bfcb336f21d26aa000809b4bc718397a1,
      0x5da522f24d6951666340001ffffb8be7dba4c2a7e6344948d15ffd9e225606800080009f2d7bf29640ce,
      0xca50e0d0d988f02600020000f374454fb6054818c906788f9db28b8deb5000080000647d339099edbc73,
      0xddf0d8bda27ad800201d097d7e3f05f5064515987d2f5cc2cacc2bb200007ff71047af58a718a4dc25cf,
      0xfbcd16c2d47c4200015983d4eaecb2643c670df670b285c1e99c5c0007fff4c97718200a458bb488ad35,
      0x42a19cdc001ffe6ba8e2c133a1280f8767f2531ea92a7bf02af48080001c8ae5b967c8ec1033e72b41da,
      0xfea8800200049fafcdfff408a17f8d1423fc06a225f031b40008045f257a05ae9a39bdec557b915fc7de,
      0xa00020000279a28aedcdf1f7cf6eef358f101666badd30008000a4f2218afba5418fbbfbf865e9067678,
      0x01ffeaea1e6e21bd56e249694b7bee29cc02384e900007fffdf8f88f99642010292c33516d556bcd1423,
      0xffd325dc608029162ed222b4d777c362f689eb600080010012046aa40781a9ebab04fdec0b1fa43d6f00,
      0x252d23e4c0ad4ce01eaaa7517bb8de962b540008070bf005af6504de472af661ad669ba1d4946c00001f,
      0x35b4fdf05486855208ab51191d4ec2fc78807ffdb0d55c6c9adcb28b64f6cb4570876e267861fe420001,
      0xd415b39ff5855dd174100f5d5e14520007fff53d53de85c1598f9da7a66e1528fc85e5a7690020001c2a,
      0x00000000000000000000000000000000000000000000000000000000000000000000000002010d1ba386]
  | _ => 0

private def controls (k : ℕ) : Table := triangle 174 <|
  if k < 3 then controls0 k else
  if k < 6 then controls1 k else
  if k < 9 then controls2 k else
  if k < 12 then controls3 k else
  controls4 k

private def facX0 : ℕ → ℕ
  | 0 => words [
      0xbe8bb3fff98b0b33dfffed73673cfffdcbd03b37fff709d8b03ffff3354aedfffa49ac56afffb1fbef23,
      0xffc77f5d8bdfffed66068300003e864227fffe43273cc000253ec9fa00091618c190000e89db1780002d,
      0x90bfdfffae4f2964fffbffac8b8800150ca10940006eba21f9ffec41e3e6efff0351feb180036ae33e13,
      0x0237b37956ffe6149030e800069b93043ffdddad644a0004696dd65000014636e17ffffc5933d3fff9ee,
      0x4fdd0001bc7fbc780002ab4dfec0024584d9f20008e57f488fffb6e6d65b7ffeb40d0354001ae9c17920,
      0x01dc4494f7ff9885f2c8bff7bb65289200007009b0efff3f00ade0800175a685cbffeea707f49fffc307,
      0x0418000e777ccac000851c2f49fff96d8d928ffffd3ac90b7ffe86f5de23ffe06ec2ca2000cc117a1900,
      0xdab0945e40018b9918ca0002235fa5100066dd7a2b7ffe2d7be8d40009e7129b20014231fba8fff3a1b2,
      0x59c001f9b2fd95fffe26dc19efffecda7f3680002480433bfff9d422829ffe13ab5ed30003ecbfb727ff,
      0x459103c20009696c6d70002587134a8000228b7b2bffc043c2325fff84997beefffc39d3a6880008454d,
      0xd5fffef7c6f6afffe60ffc6480028c81c323fffc3385279ffff8cab5f2fffe53cf3c9800072efa21bffc,
      0xc70209cffff93687647ffd61e3c073fff11a0efb1fffcb5f221efff1004260b8004b4a771bbffe659651,
      0x2fff8b2bd05f8002ad17eecc0003b9457ea00024e95248fffcef7c19a8000fddc5f3400014b7b92a0001,
      0x2295a87fffbcdf8a1bfffdc31ac56000079a659d0001e6f3835800061094713ffbf14b21c1fff1bf3514,
      0x7fff42a2423c00107651a4a00064e9a09900032efd03680015beec883ffeea73b345fffa8db8a81000fe,
      0x31f1dc0035111c271fff2dfc02feffff331b8c77ffffca94cebfffc82a50c1ffe7acf5fcafffce952c3f,
      0xffc5ef69bfa00094ca16e4fffd4e99da08002a496124c000602b2126001a5cdd53f0007e65c3027ffcf5,
      0x51be5fffeefbc610ffff169a71b800141e0098c0019f9ffea5fff9af8c34b00001d5dc457fff2867b643,
      0xffcbfab06afffbef99aff7ff8d25137f4000a7255d3e0002b2c80db00014dac1ca7ffbe2b1f1abfffbc3,
      0x0d3100058cf3ae07ffe0045b6abfffe125ff7dfffd79c3be90002e54685a7fffb6b6526bfff6e98ac61f,
      0x01281ed5480006b5a1463ffff7e0698e00016ea1b4efffcf357bba7ffec0661503fffbbac9c21ffee5b3,
      0x3cf7ffb2aa6293bffef3f63045fff754ea9390003402fbef80004d03c9b400027fe30e1fffca811e5500,
      0x0000000000000000000000000000000ffff525fe8a8000341e8f040001ec04b6600023e338a30000778b]
  | 1 => words [
      0x809ad401276aca7420002d1e33e100935ec815080232baff553ff534087eaa00a7045c2d5019e6caea42,
      0x0b0f575c67e012107a0a22ffeae2957997fff3cb48ebbff9edc50fadfde43ce1bcaffd1ab99fdf800051,
      0x152c9ffccaa4961b00a8479753d7fc7d0fad4d3fe0ba21498202fbbe1e37701f872bb2947f31a31ac684,
      0xb1c65b74cf054f21950327f9efc97661404819d86511ff69295e70b000473644347ff88f9c7e0c0120fe,
      0xcb650007827d90e7fd211a98363fc1a73ded35ff5fb34da8d00660216a2b80302b5e5763fdf00773011f,
      0xda33adbc8808259faecf416eec46f4a9ff7c3ae9f2502b8f91e4797fdeb800e05402404f49f6a00346ac,
      0xc8a7fedcb2e1ab3ff87bad5e760052bb0c813004a8a04372800debe89f8c0231243e295ff268c32b70ff,
      0x4bda5da23fd14e1c75160058269ca66fe8e80b2b4580b16e3ec243fb17ddeca71fbd372b4109038f8f5f,
      0x3bbf525e06b53200880284a0700006433bb58007dddbbe0400346eebe620627c1e3ae6fe5766a25dc806,
      0xe8d0ea05fd90f5513eeff6978641c47ff200e0a1c4166d70edd7a03b3ec836e50141a6cc1ab7fd53a28e,
      0xae007c6a7245b008b56913f87f31787e30c401c14add4ca001930b0ba5006815906977fe36f16ed740e3,
      0xfdab685000e73c26d980ae31acfe84033841769fe00aac0180b305953881f427e69e909008c071a11f45,
      0x3026072aee7a7f2277cf9f53feb0eca5e99ff5d961b36d00cb913b95a7fa4eb913563ff9d641dcf5ffa2,
      0x250fc88012c441455c00738123be9ffeb031d264ffbc6f20ee87ffbae3407ec1791d6c463e0463ff7d08,
      0x802aff9044dbfbde74fc6e9fe9c3efd526fee468e59a77f71d72381bc0636fc20b1602ce1c86656fa66e,
      0x0261f3f6a64f6106e0263ca550d9004a325f26e80053dcc8db4013011768320585dd6f92100d516aed7e,
      0x0bc31520795fd9b6c92e870098243573d7f95508e336bffb30ebc2d5fa262a759a0ff83f19b0f08077c3,
      0xdfe8a004d558bfa5004caf7d72b7fa3ea2f8ac3f6776efef4200c4dbb3d6700073c7b5c3801fa49a73e4,
      0x0d3c16c5950151612f41c81b4d00beecbfd1ca0c4a35ff389a6b316ffab433aac9817d62312bfc029941,
      0xe848fe23bffd4d9808eb343746c00abcaeb40a00d629a4fc4ff05ef89d4580221a8f56740245ba6694e0,
      0x942eb66f27fe4e5d4fe54008d6058ad1ff7bbe5aea500c67e4a8b0804ace56696400fd181a5fa0687569,
      0x18b81bf7c26c51c0537d1e969a02d42dcd330fef21690e977fe7cdb9bee3ff452eca81e00e64cf0d24ff,
      0x00000000000000000000000000000010035a0bc2697fe7c963f1a3ff6a9723715ffb200723b2fff88f6d]
  | 2 => words [
      0xa63b23fc3d2252a6602588ac2504fb70615fbab7ecd70a364840974d2d3ccdfdc34cacf5eecef281c053,
      0xbaa697f95f9eefd662cf230065b63cf4d8011041e066401e195ebc8a0b5b6695181016100c29d37f8960,
      0xf0b8e0596b1e751afc7ee329f65811ac59261940916aed9a41f1ab0f8121efd1387501e883efd253c0e3,
      0x5b60a40ceed4453f703c081a61e14825be10d5b395520016b6cd58affee932cc947fe5991fe8cbffbe60,
      0x9428ffb113a20f080ac18ef952413edb3abbd60161fcb4a98fe981f1053e7f3b12f288b402d41ec0d7a1,
      0x5f33615d97e45de3e7b834052c863d9a007716d71e2ea0a4d08f488112558e598bf66912ef585ff51d50,
      0x0cf802ad5c453c401973bd771dfefa85b2d18fe3576c92277fb0e373e86bf95f9c4c8ce02567a5870900,
      0x1179ea1d3fecb60b23bdf5907dafdf6fe34ff82b287980cf6379bc3f42a2b8b7219944a62bace1cc0d5f,
      0x47471ff33cde3dfc676849fd101b1b3022ee7fae8d8e8f74039b25f7989dff04d0fb750c81739530c7df,
      0x49af2dae1063580a4fb03e625d2e3f807a6a72b21b0b0af15b155cc4b9aeef90f2921f6d68d81c0a5dfa,
      0x99fa534dcd97efa764fd96948841d9330593e91c4b08ed5ff79716201afd69350a39780b8a5530a7baa1,
      0xd72ae3affbf6d5daaf7b97010de123edb4f32ea89fc425a7f64cc07fa658bb1909ad989189bc2fd92bd6,
      0xee82351f1d23895c7b1018a40c690e7a9be055571f82fefa66fa326d683cec85ecd8402a5816e5160213,
      0xaab32e7f7990e374c3fd906636ac2005ddd7049effa31b955a67f874f282542fa3d024f9cdd6ae7fedd0,
      0x7f76c8041b341812c90af7606c7527e9eb0bda5e3cf8786d9da7e7bfbbf7991f7395d7900d18ac53e6e2,
      0x41c49423d6af2a59df5d0c102eb0fe05255245a7fbee04063bbf7ff71b03f5e04f96b013cf9e663fa551,
      0xb87f8ea01fe11b3a93f90cfbe494873cf813adadc3843f95cd66871a1cba19f7a40fd07100bfa67f6a6d,
      0xf3ee5fd958c52d7afcf75983adc82ef77a12c6c6cc2e68ea19ff5a5948c7aff8f3d82f6f7fbe9bf3df83,
      0xa8d5c1a48cf2df63724da75af25b57ec41475d6a30d20618ee9c069023114bfe9b6f591c95a173d4df08,
      0xdde5134a050ef697b4267eb5413f8e8bdb0d0df7733cc1df90a0d7e1d79f7e420eeb160bf14bb4c27edf,
      0x8a2f34bb380b2bcfaa4b3f6524b826ee05a8e22313cfb1e523dd3f7e319562fc03fa0aad72849b55ee75,
      0xf2a6c9be76852c3ceac95d0e91e37859adfb30b578b5444480e0f7b4e3dc0653cbf3f41f99e26d8d0504,
      0x0000000000000000000000000000000fe105a9b00c813a71cd97c4058f9b14fa9ff736d04b8aff9224d2]
  | 3 => words [
      0x74de53fa92de83cb1f9109fa0ae70758ce4af4f806a4b882fc3e5baabf6ca1ffc3ecb7fc940b048b1b06,
      0x8e9ccf7eaa23586bb9476b00c4e5c287f7ff4297fb29c00bd41e79edf821b05f800fb70ddff42781db23,
      0x3cd3df513bf407d9035d8678bde7f1d17f6063bf7ecaf597b60c0d138a4b6faaf5c6f4737cf27b76b3f4,
      0xb43f45f3cd75536d3c3327e1319253e544855218af4e0325518683900100599a1e805374f60dabfcf5d0,
      0x479b00656bde5927f90d0d4a13be886811673a00683518b2900ef069d38e80b5f5bcbbb4064cffd475de,
      0xa78e1d0698107e6750aee052ab47c7a601d579f99453989922629a7d5f6da3310407ea8406aca0066daf,
      0x66e804a4b2a586bfee94a97abe0138a0fcd6d02bad2afe7f80a1a5da499c0434119215dfe79b3a8f20ff,
      0x67010af1425f28c686b6181ed67bf5b3ce4befd6f38fd1f1fedb0b3045b0550a1d95bf02e31f4101cfd7,
      0x952bcabc1c438202ecb83b956fa9cdb00a8c80530046730bf0c941572ca21aad639f58f3b0fd7ddfd816,
      0x77d33ae1eef6b2c232efc00346072b7f50095ced76dd019c1979abe0aadb42d727240c974387aeff3f4e,
      0x6a10fdcc915b30f4257bb258691df16097644d043c1c47600770e854ad02706beaa127f5ad93fa264455,
      0x498e58900280f074d283e9c8ac0e3c0d6435c20b202ae29b7d75c4cd7d672e150b96eb156ac8e05f6ab5,
      0xd415299dcc8d624fb4351e33e22d0a11b79f4838e7214b06d0d2f5e4a7563fa20d7ebfd61431c36dfe5c,
      0xe65f2d809ade55cdb401bbda11551ffe2bc98bb904e657f77fd8177f5b8bdbf11db55bdf86675f076943,
      0x7eeb0f182e33ec8beebf281fcbd7af2e6ae03072d7329697f95a3078cb5aeabe1f5293603df755441410,
      0x93ba1406d9295e5c602cdafa00f501b4ee75415806a31f2dc140692e8842f618bc92924c70de754d54ba,
      0x69f05f1c84de3ef727c53706b3d60dbed80f6f802d52c1ac6e1cc3b200ef5a67fa103db25417057a5430,
      0xf219a044fc52f0a90857d727fb77a717be2f6b2ac3e5b62cadfc2b86da40b00abe4ae7887f722afe738c,
      0x562496332123557970a038894d57e9ba3eb3e136efedf694b45821afdc1239c848b2a4c85ba67cb49805,
      0xa9a4c976250a32f8aedd3de53fc14005010b0217bd6736884e4436c67fb885d8e79547440e204c4eece0,
      0x44a4e8a757f4ba33550a42695587b359ef6191cb68103cac1870e181f906a214bc05d7780eedee84ba8a,
      0x5ceba2a8f317e947bdbffe136e4e6606d7510dc2b6feae127deb50605d6bf1fa8fa80e2079957538def3,
      0x000000000000000000000000000000104975d219bf7be2ad3f2e73f1443ffbcae0651618233f0142ef11]
  | 4 => words [
      0x45ce2c046b9a9cb7dfd68f7e7cd902d8236707883d8a2b39583fc730a2b76602e31ddaf00b5980efba98,
      0x88180c604a1c631ab55562fea688e13997fe251b49363fd4ea0c5415f4d5c435751020390cd70c7ffdfe,
      0xde899ff00ab49951029b73d89107f16580da773f80ffcb47360b7651ef09105a17e762b17ca2eff96673,
      0xb615b37ee28b014745c8380293c1933ebc35fdce7bd9feeaf86228b0001761cdc48008a179b09bff517a,
      0x3c2d0035295b70a7f68069e82c3f6acee44949fcd4b9aec7501d5833c57880e283e1d4a3f6ec734d3dde,
      0xe3b0ffbe881c7fe294899f5d99147b51fa86e65ba68c879f3d861e82a8937bbb5408df22acf7200618c1,
      0x2927f635fe7d00bff56474e39dffdd1cc39e2ffa5ea58acf7ec66328966406473f230e1fe1b03427ccff,
      0x9cf9ee61bfddbf44fc5a09f6010d7b693a38cc2f4f729b33030a5cd5fcab73c3a1d8f0d63998d3ca7bc9,
      0x5bd2e0a17045a605a6949b0b2fed2096a70b806721316a7bfe92052fb4e172cab31e0ef1af728e68381d,
      0x88d36979efed9b2dc56fc2618076877f964836562922280ada9d91d82d27fc3cda2403dccc584e305997,
      0x69ef8ff3906ccf23b34c449e94ace356ec0bad5aa355b9600810c421c9029a7ef4b197f42c2640fe459b,
      0xf556cd5003ffb9f6c7849fd8ccbb0412b2fe787ee03f24e1fde034a8d423812acc25d2b8a7b9042e95d9,
      0x2c4662868293a16088e00f7c15773f7f91a07158412de703e6c5399fe894ff8c8160bfd4bef45e01fde5,
      0xc0e4ec8084ad92e1b4026de0965a5ff9fd7aa0faff4e396e5e9805de9b73090f465fb21389acfccc5a18,
      0x82611e6dc6bbe9bcee94431f7fe9675d0719709bfc5c498147c510b335491cc66f1955e995112dfc2669,
      0x738b23c544d55d4060b27c1fa8df0208f1e7ace804245f28c84081dbfd081a208d765c69af1dcb38c2f9,
      0xef3b9e9efa9fd7d17e0aaeff9fdc30bec7e72f678a52bf0525a767f5c375f35a0ed094fbd8fb32870930,
      0xb958dfed6ba7e096f863b5bb286821f278ba9c5630583f67e9ffc4ac74a21007aa6f24da804dfa1d9f3b,
      0x57a4984fb6e0ab60030508a559e606aebe570809e841ff1597aa02afdef2fdafc74cc5fd53b483109f1f,
      0x44cf3367a3b3bce777bc16d0e73edab3c4349dea1f494705918f86afa65679bd56823f340ed26d52f320,
      0x3c62e72217f4e5e0afeebd0f049cbc220ffee895833061f8cf50d980b2127b507c0379636641d0f54b94,
      0x32346562ec133b39c28aced935b838dce8a792834e19ade28173d4914a3c09331d598b604f4b15ae970b,
      0x0000000000000000000000000000000fcca0081cd28472108e836c0d548f0af6dfe84ee269ef01096a51]
  | 5 => words [
      0x18b3e40345912fc2a058e1c102d2f8b6b794d1980ba4c185f241ca359013960001b7f65fb1bb96282b82,
      0x28fc9adddaa156fb477dc8fed74fd277380061ec06bdbff151fc596208c24d583af04ff6b1faaa7e4741,
      0x207b20a6a967ef00fc39d8b21fe81017a47707c090b50f7465f220b6cbe2d0362d571d1a840c8c0bf714,
      0x59c28485f52b5c76202ab806d8a66d254138231f9895fd4e8a50b18ffe4844247c7fb4e6d93c0c010123,
      0x61f2ffab2fda7ce8059c6edd62c1081b8a2e760188d494710fe7db112cdb7f31efa128b401934cda47a1,
      0x0eecc1a817e7ad323d3bcc45b0f7c3ce027bf14751313deb7c3ceb7ef8ffd689cbf70a6508a39ffbf34f,
      0xffe8046015db5cc00af7345d79ffb65ced85eff1dd0fcd6b80d71de07d4bfaff7b06d3e01832577c5d00,
      0xcca51418be0fbf3c9985eaee16e7ccb2eabf31939c8447b937d893ba6435a8511ef1f357470b09e551a3,
      0xc2ba3893aea81dfaf9f3dfe890501761875b7fbaa25a6fd40e43fb2bd49d8b6d38f9410bb1e13f0627e4,
      0xf59cb08610e67464c830404110701f80aa92c8111cf60b29aa4ca585848d3ef10c22e953ed77e6e047aa,
      0x3e052841f30590406ff9c7b779f8a345a45c1c76650f2fdff6f9d1b2aafd8aa44d57c80a47fa8bacbb8d,
      0x1d35714ffd2fc8c8817c246ae1badbf256d23e60dfd171104dc1460a83be93c71e753c5e19c1ee0305ef,
      0xd121d9e46ae972f146ab1fbbfbeb4b28ea9ff1d76d6c82fad98fc393b7d7e68cf33ac02b6e747f5e01b7,
      0x93c7847f629f7b220bfe1b7b09f360021fc51894fb78ea08e8b7ea32e8153a4ff88d61a4f214e8880c65,
      0x7f2df35ef60c12b7e062e82052447750a0fa62b068cdb778badac001c362888da6963f898b76b14bdfcf,
      0xa3ad8417210aa63cdf9fb7aa43fafe49dff48b97f9e72c50fa3f94e64332a9e612d21dcdf061d3e7e0f8,
      0xe0f84adf85a0f422dfc8a6fd0b7f12c8d7fa894ab051bfc73fa07c161c6ef61466afd231c9ace87f2ec7,
      0x609f9ff43f400149024d19992e7807fe4f0332383f93a18156020250d4be2ff6c589ea31805fa2172443,
      0xa9ef5cca95091e7cf459d778d4fd3a76c1adb954f706043cc561d57021e97c8956913c1dbb039465e9d1,
      0x33acefd8323319a825402c94984056bb5fb35606b012c092cf8b6aa802528227b2fd6393f1ce55812e1f,
      0xf4c8fb7b880b4bd75358c12389acb68dfaf4452d768fb3fb57fde47f23517f9ecbfca477184c25300b6b,
      0x7e692e35aa4fafc194ebd604ce15e8c2920c8f0482325fc87fbfe359748bfe7e870a731f9d3d078b88fc,
      0x00000000000000000000000000000010089f28e0bd7e6dcb97332bfbde8120041fae2f122022fe2181ca]
  | 6 => words [
      0x2d26e3ff3f492216dff33b47b3c701c8d8d44ba7ed262430573f871aa3dd85ff977176044fd5dfb1627d,
      0xfb48e5af431fdf7210fea3009477d80c280019522c9bc0077c9625b5ff33942b6a4fe270de2cc28070a7,
      0x503c5fcc17ccb37700cd26bbbdd7fd8a44c972bfebce77673202ffebd943cfdbfc2d092d7f25214674cb,
      0xb07fbbc08cfabcf94fd167fef7383f8ebfe53a3886fe01054d85ccb000834ab3198012f17981ac00857a,
      0x2559001704eb0887ff9ea53c303fb6959a96fdfff4f36d205004216e38008028ca97ecbc00d2793d095f,
      0xf9275c2d98054998059f3e8023416b71ff785e9cff8fdbedca265f801e3c5b12ac020237886ca00067ae,
      0xb1f7ffdd15d321bffebdfd7636001fb8a5b4b003ae55020a7fbad489b78c012186d8001ffadbdc62c2ff,
      0x43c7e17140719bb8d15603d66ead6e2fb7b5ca04847f8dcdc7610405df6911d32031609d5e4eff57b7cf,
      0x1fc0783712931e00c76670662fef647bed5280051635cffbfcc659fbaf608c79a595c4feb6ee87bb1805,
      0x6c5ed125fd52f5aaacaff5dce099cd7fdf16d418e3e9619b07f31f6b18c15d34fef285eaaa28022bfe5a,
      0x59ff8e219857effb2870b70d8074d9704d83fd6b749eb92001c5e3465d005c47c2cf57fea57e0399c08d,
      0x19f8f0d00050a84079807ddcd58fbc01987fdaf86005b55437baf96ba35acfe813564de08d3fd714242a,
      0x6fe7fdec1e09816d685819b400124192b05ffeec89a9cf00d8d4a7f7680285e6409ebff92ba4f9cdffc5,
      0x5eb391801ae213b7d40041862ebaa0000f1376cd0136dfa53a4804b1ea1720be95e9490081feb7418211,
      0x800bfe4396dbfd6a5b2ea71ff62f36b8cf0030cdf67cc80cb562fa943fb52b49b321f9a188eed07061cd,
      0x3589dbfe4c1c1d12a00ba4ee50a7003d3060eb18010bfbb6d4400f12612cea03513913152ff3255ca119,
      0x08190e2a939fcbd89f792300b6672da7c8030bc59da34018ceeb89fdfe00d650ac2ff250fe9d127fc184,
      0x0b85e002cdcd4108ffcfbb309a77fd6d93e4f840bd8ab16555ffd8f86ce7b0015326e3bb7fe633cdb76c,
      0x0cd8039a72ff4a7acc9d381173481a89bfbb8014cecdff36885ed42ffad83995f37e6c0194105bf47e9d,
      0x1cd10162b3c26277fcedf7a643bff94fcc4619ff721020765008ec47d51a7fcddf55324c02174e7fe860,
      0x31cab69fe7fe42fb62193fe2243db0b2006d29b870b009937dc884801cb196c504006c3f73811f833df0,
      0xc6a7e54057a1fa3fe6bcc2667dfe2c9f5f67101b7a835c6f7fffd3060533ffffcc644820100ac9dfa100,
      0x00000000000000000000000000000010001e1c19ca80266cd2d19c005bd77c9aa0169ad1a76100609563]
  | _ => 0

private def facX1 : ℕ → ℕ
  | 7 => words [
      0x9c8f7400018520dbe00017f33380fff4ffaff4f800b8fe5e14c002ee57802e00038a8da450006e70c6ca,
      0x001572f64160004ed35b5cfffb6a18a977ffff8764c6bfffd0a37c09fffdb6a55b3000cd2be43e7ffd81,
      0x980d2001671be36efffb8dca1bc80007276455c00026fd84bdffed4a26cc50015e8b87528004e8d8bc2c,
      0x02aed67e99001c2947c187fff036736a3fffbf42b991fff7edb0f58ffffd6d7d1a7fff86002acbfff433,
      0xdfd0ffff40e643980002ff31cdc002666905220001a065a34fffd7b39ec77ffe072f6993fff7fad465e0,
      0xfee97360e7ffcbe03cb94009e060f1720002725de93000adcf68947ffe7e205053fff024aa9aa0000935,
      0x29b7fff9b1f7b6c00002d85609fffe3d131e8fffd8970d828003b42cbe83fff85786afa0001c6d362aff,
      0xe049a67c3ffdcddfdae9ffefb53fb01000aa60aa338001e4ce07fbfff0ff278bdfff04ee4b0d0001b11d,
      0x64bffed7d82cc1fffcb9acfa90004bf86fa48000021fc934001042f84f9ffcdb1c19ed000262745867ff,
      0x55870b72000b144add50002920f2df80009a6d9da40040a22e4ea001e1df51930002d2e79567fffafae5,
      0x7e0001573e1e90000719857f7fff0ef1233400071301701ffff362a43cfffea2401a780003c7ceeabffe,
      0xc73c4a2fffff948f0b7ffe7292bce3fffb7d0cfadfffed028c93001326bfec97ffcd0acc8ec00072787f,
      0xb0003d2b2de47ffb20d5e9040000b241f0e0000e6e0774fffc6c6b9777fffcda660b40001ed554fa0000,
      0xff76a77fff7f9e16fbffff15d875dffffcced6bcfff915774e47ffe8c81241c003d6a064820001d251e4,
      0x800010b46bdc0009a30bbce0001d80a60700009913bc97ffddae6d564000c3e97cde0013a5293baffee5,
      0x6001c40002b398825fffd19f1692ffff05601477fffb85ada33fffbe703ea1fff59c7e2cf000392034c7,
      0xffcf93c74a20010390234efffc0278ffb7ffecadbdba3fff6f4d830dffff074735b000a891ce76800217,
      0xe1c61ffff2eff30b0000797a8258000cadf41e3ffdcea07a29fffefa53b0cffffba78ccd80008096e0b3,
      0xffce4e7bd70001a845e387ffc6f559c8c0011ca2fcfa00037801a39000144ee2a28004765ac68c002750,
      0xbf88fffc51c27aa80008f31754c0000ee7dd2e000169c700cfffec14f07980008865ab83fff7fde970df,
      0xffbc6955d80006f96550c0005cc4edcdfffee814c3afffe24f3f9a7fffa7f8bb0bfffeb6148d60016a3f,
      0xdb480048886a01400026b794b60004b7ae568fffa23474a3800012f94314000060adf31fffbd9ff99aff,
      0x0000000000000000000000000000000ffffcb3eea47fff8e80ff2bffff0318c05fff7ea3c2c4fffe295d]
  | _ => 0

private def facX (k : ℕ) : Table := rectangle 45 13 <|
  if k < 7 then facX0 k else
  facX1 k

private def facY0 : ℕ → ℕ
  | 0 => words [
      0x2c6b0bffc0e4b403dfff9a430adeffe7235503e7ff8cc03ab6c001cd5fdc61ffd93e71916ffc197ab2ae,
      0xfd9a0d0f331ffe92d9bd1f00046c7084d80001c71d77c001180550ee006b7265f0b0006172fd73800100,
      0x6b4b5ffffff1d5faffe48ee454a80075d4224940051d93c8adff636d7b20eff733e2f926802dbf0f0efb,
      0x1351e9affaff06c8144678020584e2ce3ff109e710c6003359c8faefffde3a9ce68004c541259bffb6f0,
      0x6fa0fff8943f66d800af2a772f4009c9e96f4e001f7e2ff2cfff079b8f277ff837ada96c00a048e65760,
      0x03d89b3a47fdff8ce4a3bfb776890c62004b37519e0ff6372a8ada8009f6646a03ff6cdaf5ecdfffa39d,
      0x86e80091b77f45c0009590765a0001dcb35a4ffec4ceed188003fc4b2f6bff9a9d24b22001d9e1e74100,
      0xcc2ec4b1400b93dfa2620001acb9d8b0054b50dd6a7fe4d5f1034c00aeab05f5a00ca2ae8fe6ff645a46,
      0x42c01b4351787dffe77bf2166fffc465f4ae7ffeb17b1a53fff0bdc2bc9feb55d76711004c4ff1e757fe,
      0x7865164200707c9d26f001b865fef2800256d12c3bfc88af7e371ff804399810ffcd824584d8006bda39,
      0x3dffeed4726d8ffe97d176038020e6b9c033ffc1e01c785fffa81a5ff6ffec93c03a0800525262c83fd4,
      0x25cdf4cfffcea03bf87fe009077d03ff60bcd7fc5ffde0cfcb0cff27efd291b803ff99f58cbfec491f28,
      0xeff9e40bf0648023291d6d1400342fad352001bf1aaa68ffdb98e815a800df03d5cdc00118906fce0012,
      0xe367347ffc8485afb3ffe94d2c522000398c61ef00122df4b7e80022316cbebfc65b9cf6f5ff4755b645,
      0x7ff79154ced400c3e49caf20047226266d002bc86ff2a80154ee111dbff0697a96a5ff9e749950d00db9,
      0xa9e24c0218bcf0915ff797a5e04cfff3f30b29e7fff207edbbbffd19e90f99fee90ce6bd6ffdb157f468,
      0xfd981f5a2ea006f875c78cffe26a3629e80197b37ca54002aacdc49e012b5df334300377e57dae7fe27f,
      0x28d25fff29312104fff3b9164ee800fe99437e401714dead6dffc8fa8a3a8ffffe0e17f17ff8157801c3,
      0xfd8ed82230ffc99c8fc8d7fac7e9a83940082fff6cea002271e0e1f000fa3adaf17fc5d8881a4bffb04c,
      0x5255004b75ab0427fe7296e4e0bffe53a66ab5ffdddcd081100278e7028f7ffb5772f3fbff93bc9aba5f,
      0x107b41fd8800503d41cfbfff156cc68600143f8bd8effdb3578a657ff19f650f4bffcf0b499c1ff03ec8,
      0xc6d7fbbab955e1bff23fe24ee9ff8bb3722c7002b22458ba8003fa5de9f4001fd8c1795ffd6bae037f00,
      0x0000000000000000000000000000000fff71f2de49800350cbc51c0018d5bd82a001534b55a300038087]
  | 1 => words [
      0x0b151c03004ed45d9ff905e3f32301e306d90b0808146c7b7b3fc6d92a25aa0180448124d06a51802af8,
      0x211ce3d5caa05a873ff3acffbfc5ab2857ff821a83033feec3768c1df9e6f967094ff987832c528010fd,
      0x78a89fe3f65f336b01ca71f0e607f6ad05f06e3fb06dcf04be07c4a35387d039a86e4a6c7dabea3c79c4,
      0x3f2d3be46b1146d588f5a7ecc3ca2868c0cb1dd804c1ff248260001000c824dec17ffa75b46e5c01aa8c,
      0xc29d0037268727b7f9d91d6af03f9525622495feac718610500d5e6e38de806769d2355bfb6b57295d9f,
      0x00798bd188109487bc63c4a6f4f71951fe41c4f56ad093e2a6f47b7f8615068cc405535c4bd120035700,
      0x3697fcab3ca734bffb6de79686000c6b71c3d0099650889a7f9164512f0c034594ea291ff2d8c3731500,
      0xe497ae713fb70da5ca6a0302c7e5e0afd4ebcd9d278298b108491bea98d19bca9f3612a7186d0c9c4f9e,
      0x8fbd58a16c088201c0ae34874ff9eb2bcfa880248377f9abff82a25669a1126a460fb4fa12577c356811,
      0x6101be51f82d42ad5aafe1db453a357fcbeea72f2c595720dbfae10c626e4d3b04f189c0e5b7f59aa439,
      0xde0204d8768c9021c4b773537ce4bb7b0f6c07b307fcbf6004a40d5cd30146909a6bd7fa57c3bfbcc2bd,
      0x24238b30023f9f339b822a6c4e201c096b189c86201f9f613a1316b84a1b2ef79cf588722e4192de8779,
      0x50913f17aed67c9902603713fb1dc65c535fdc5cab617f029bda603e67e976706f52bfeb6fd48361feee,
      0x889ecc803f7e921c3c014a0de2011ffcb0f3b6fcffa02b6c3a08019ff3d027c5eda3eea4ea10453da4af,
      0x806c99cf95dbf37dde389a5fc232c89428fb9c814cb3f7da0f1ad2acc185001bfabe0d034367498e97da,
      0x224a6be84a6cfb72206452fab47500f95c63e0c8019646aee6c03efd6af49a107d472dcbd02aa1adb89a,
      0x23269dafa3df80ba5c3e9701e3bf5b7477f097d5b05dc010105b841def4e760b7bd0030c928ba480f1ec,
      0xb455e010bf236c8101267b13c677ebe7ad5fa73d92f799fbb2015467b3363002857e08c580428efb3684,
      0x2a54f0b2a5050584ace7f853f0cf24de3f666f461889fd4fbb17cfafef094f2c1286023ec278440cec92,
      0x387ef8c66f7f7a081f6a3a5830402a32ddb11e033a18f052cfc36a05c670809618813c8c0734b72cba20,
      0x52b2d13317fa95dc9f71402e2857278dfdeedf62aab02717f3f30880e6abb1bde40304faca0a61aa0769,
      0x1f987077511511c136725678c60ad614de2d8fbde3c180a27fa66bef760bfd6465993a202f99228f4efe,
      0x000000000000000000000000000000100c5b6039ae7f95d0316dd3fdd4ef36aedff940851a6d000de881]
  | 2 => words [
      0x56b05bfef07be6afe0543ecc8f4af914e31741c7e4a60dfb734153f48cec65fe4009e4e80d7ae19214e8,
      0x8f5d6614c0ddd1339aa95f001bff7cac7801b62a38fb4014d2f68b3e0cb9d76d0d3020ffe8621f7edee9,
      0x4c3ee08c76f4acb6fbdefef9a5c812e6b27f1f40a1b1c5c985ef6c58a29fd0082885667984da1c74dc13,
      0xc0d79cee7eb138755736682c01b85e153cc7eb619ab9fe578295236ffeec4a41017fc18b7433cc01c860,
      0xa4b4ff7e7e242a0808c836bebdc101f5e63d6a024c09f5b8afe2e22909837f02807e4eec04e0076fdee1,
      0x1a8447f827df5e268348a9f5c64028b2023d0e4b004d74803ae0e182263b07d88bf46b43a239dffb8428,
      0x3aa806eaafcc2cc0034560ce2a0014b6d7a82feb8467ae39817aff0b1e13f99e0b6b9820167ff1527500,
      0xf5df5641bec2724acda1eb1923e05c8e9978b890db744b091a2bcc8507dd6c44e2417df01208cc697d2f,
      0x4f4ddeee2cfa99fb50bade4ff040f65278f27f87bd5142540a522c70b39d782383b4c711875254eb07d9,
      0xc40a340a15fdd1a6ca3053ccca001480bcdd63e30a16f28ec02058d172d0f422e587290c064836fd95aa,
      0x89f4a90974394f54ac865b1f8fe671618403cf3042b2259ff4e5e3b300fca19a84fe180ec74a629c3950,
      0x3e1a892ffba6ca163b7a580a1a9c63eaa41d48209fb76b9b0bb87eee72c8e73a05e74b845ab944ffe024,
      0x6d2683a39cf993186e87cfcc16528622bc2092e6035c30f812826e0898761b91a2e2c0398c91ae7e0285,
      0x051b9a7f3f5cb99e03fd290404a6600553e105aafd5c0c8ff447ed0a5798b91f3c5840be01b43e1f3f77,
      0x7fee183967b41d8e20be546074673f66c5169df4beac68e698b39642382a1f589799a614a02482d7df64,
      0x0835bc1b6122edbcdf650ead85b0fd768d1415c7f900c968a1bf5fbb6a61d9d957321c99cf5de833623d,
      0x9892f8701121b3966bda56f9b14ba3d65808531d0c2a3eec56634b761a6b7815214fa27781cc6881d166,
      0x191e9fc210c71710fa2ff31481384cd987bc27cdddd343a5ea01c76081f8aff465aab16c8013b0cf0943,
      0x8c2e8527a0e719594c8ad73179c7e6d741beff73594e095be17ac9302f04f1a1805e7546d0c17b994e01,
      0x61332573ce4c7a677b093e2e933f235768bfe9ef8a73dae311353b4cd3ff7c4aa5857cfbecaad526cd9f,
      0xd59e0aa0980eeda2a636be95cf52b4e60b38ee71f68f9e5b10f3267d99d5d9969bf852287091d67ef9f1,
      0x18b592dccbaba7ba5656202f1dc96282c370917123312302819415360b5c0afd4eb0cf1f700380697308,
      0x0000000000000000000000000000000fc859fff12d829c089dc0140a6c55a9749fca7e21a9c4fef605e4]
  | 3 => words [
      0xf5695bf892906c9a9fca013845cf02f96eccc107dbe9f85efabeabd3df97e5fd7aba0878d4f40a89e48b,
      0x91ee21589563efb2e9b14701c10f4280c800c1b7b766c030b8f321ba03182929378fc1b791c717815a93,
      0x83499fac5e3ed1650056814e32380184864ed6c001d487003dff89b7f9a38f89d29d8c587fd5046cbb0c,
      0x028ee5e0db801f5fb9a0e7e16f4a262a445be43c70f603492cb5d2f00093438273803c1af50ea3fee8e6,
      0x13bafff859dbfa5808d03de3a7c050af7180c9ff73b5d09e30043225a56e80133c39a7a400beb5e23f20,
      0x61d5bcf227ff64edbb9b63d3cf070a1e02bb93ea2414033d0f98fd7d2c51ceb253ff5af018f19ff92bc1,
      0x9367fe0be8f93f400ecc482f21ff4b0a99c8efe8409968ff7e567d487833ff0f9584c0e00eb1c1af6500,
      0x39cf3a5dc2041e1b0d1e0b79a7023dd62a026fb7eb906c837045230e0c6ba8789dd8cb4baf233d9d7904,
      0xf8a9a6199d3899fe8cda69746fc6583317887ff242c8c59bf46c78c6c0e07ff420c48300d817298da7fa,
      0x06410e15ff70c6d0efcffdadac5c5f7fcd87ba351745e8ce51c56edce819b6172c009994e1e7a4eae99c,
      0x9e13134a618b710bf1d9ba386711eb1186ac5bc6ea843260008ca81502ffdbfe119b380153f8b5a3bf02,
      0x03db736ffe8ad666657f6602af5a3bfad37e8f021ff1a435e58fe49462890ba4b6759702ae48fc05a021,
      0x9475225c86625c3d92ee0e1be2c2d74541df54c122454501c4d4bc72c748a2e8c77b3ffe0974a6ca0065,
      0x260999801a4bf2f743ff69776f80200433651f39048b65e0f9a80fb495fc9af7f6de45bfde6a84db9262,
      0x7dde7084d4cc02cca4415f603528661a04df08e0d3d75654d0a5eb7ecca31efd3ecab5d70374c9023f59,
      0x4abb442cca4bb54c1f9bf241c9a8ffbb70b20878022ff2feafbfeb37e221ddf98552292d70f29075cf62,
      0x4645ac73ee9f016ec622ff044d420c24881f140e4254c1a93b4d911e278f8636deafc7952b21b077e22b,
      0xc40d2032870a8187091cda0a7e67b95fa39792a733d7895e15fd1bed4699100269cc79db7f5042cac59c,
      0xfecccb1c552616af73bc97e79081f3b34025c10f35e5faee9b458c2ffe65c0cd73ba3a02463d64eee6d6,
      0xd302c37d24e6b228afc6aab8a6415f60e61d0e1a0f77ac892e1d51bfa72b86f2cc63bdbbff717f2ffb1f,
      0x379bc41a37ffdd0eea7cc31142f4ede1ed53d78e22afe793118d99809e625bed9400f6f45b31f0e45369,
      0x7d8c2425c28e7847fd088470ae55bbcd9f694d4eaf1cfa397df878866d53f2c033ada6a01a77d346eef2,
      0x0000000000000000000000000000001047c3f8e14e7b18d17d3a63f0092e2abd205fdd26b74b0073f846]
  | 4 => words [
      0xecb6bbfe6602e09a9f98136d87350764e5e369f820ea6721db3e9639fea1da01c07f23750cb6070eb488,
      0xb1853fbe565d77b4a409e8fff6910c4ab7feb273e5cebff3dbcf9c75f2c7265c1c2fcf4614b50a81777f,
      0x3e531f6b78e4f1810458c3e2fc87eaf81850d0bf4527661aea10cf9c33af500a8b3f78a57b668bb98073,
      0x450ddb46cab22729b358a7ff11b5c352bdc59d63bea60144a5c24ad0013f809f0e803c1202d2f3fe0b86,
      0xd7c300823950e587f5283230b73e9157a01205fed0bc457b701842cefdfc80ee921d47fbff7fd532775e,
      0xc24e2507181e4885506929ac3e787e85fb17a8f3d88d9caa2d289b817edb1ae8140b30336d1b2008dd24,
      0x20a800f70d6ea93feef2880b3e01103d50ee5032bcc4fb6e801b78bd6564067604069f9fe46cdc859aff,
      0x5cb8c8ef41a2065cba7a173212beddaab8c59210d377750bac1cac8d417239d3e18176f62b2ae7d56e2d,
      0x89cc15f2fe746e06d02fd3056fb40c0142808071763f4cc3f374ea30c6a2a61a577672ef03efd8739823,
      0xd0ae0fd1e9d30c03530fabc5907fd07f3bc1c16652159d066fa455c62c1ccf86e7397d7b58d8335e457c,
      0x1df56ca057914f7429bbf94b8cf117cb851bc79d840f462009fee097eb035a921bd407f14a163e8c4688,
      0x32bd8990046a4b3e07859232aba76c15138f01d7204525f9dd407637a737e1e9d036aa04243bc95cc3de,
      0x8da0e4ce97909805d8dc570c0b21bcad97a035a6238ff70664ecc85f585a9ee95e2cbfc831ca3f9dfd85,
      0x01086580bfeeab115c02c4fa94f79ffadd30e4db03573251425814a602faa21fc16dedd475cf66d6b5b8,
      0x81b22a0fec63e57f3528e91f7f8f050b3f0e3d35e406c9085fd9832439061c6a44a5879e59ab30b82c63,
      0x410c43d2a670724e60a0e2ddcc170273363158c807321ff635c099a110c15a25e4012ea76f5a73be45e1,
      0x160e0e95e29f13df6f7bd9027dc62a4207f966f6a46e3fd1e1a3b979cc24fb51389080ba2577a283a7ec,
      0xfdb7200546158364fb2a04435ba80391d0f431cf237b35c159fdb6200787900be3fd4a357fcf46187844,
      0x739e475d18ec7073a440b8c3cc2490a7bdcd8bc9ceddfb9446d2f98fd30be641945dae4e653acb4aecdd,
      0xf47521462f49ba27ae8059cc1c3f46f86fbf65f20609d7a030fa37ea5c127bbda2fa3034133d6ab68720,
      0xd6fdca57b7f10c8a80debde06de94dba0a656b6fcab06f9ee97c5b8128a200c83c04bdf7b77bd5cc576f,
      0x2cc59d974a8fd83c56b9dc1549d2365d18bbd1ce7f519d9c80bd9bcd9584048f8ab2f0a07bd98ef36306,
      0x0000000000000000000000000000000fe5ef21d641830e8816c4240889f41496a0384a013eeb02067d12]
  | 5 => words [
      0x3c0e44024370c5d0602bf14efeb6fb67849e6f081d983c9503412597fd31ce008a123f25f0a62dba635e,
      0x1005bf72b0e0806726e198fedc99c5d737ffe260d7d0bfefdee74a46038a885b5d7041e8e38e907ede08,
      0x39b56079ce6e089efdd22dd97c6807fc4a7ba54044dbf9cd95f7fc146e6d903ffa2460de8242e359d95c,
      0xc420195c1910d06d85c43803b5d964bf406967e8fa5dfddd4762bbaffec1ec69627fd0b97b4d5bffbe1d,
      0x7b6cffb982400258014dc2cd37c0b1ed49ceae0009d13ea0cff70aeb47e17fa663f208fbfe278b65ec20,
      0x2935c0da17f2e1f0c7f3c4cfc73bc7fa01c824664ed080112a28da7fcd5c9502ebfaf37880229ffd567b,
      0x6417ff117e9719c00482147759ff8dfaa06acfec6d744f6f80447f1e8bbbfd05b2aca5600ac06e6c1d00,
      0x91c338f5becc50921f8df49a1a50d6d11f54042e55819ce55e0a9be7a4a970281f7442e6fc390307bee9,
      0xd9be01414a9295fd92273890702e820166187fe6f30e8e4408b74f6e295e8d4dbbe30b04ed323816b7f1,
      0xbebfe8a20857df201cb01fa9b67d99805d78fd5fb459e616420ee228fda5d22b04513af1b8b7f6fb6067,
      0x4601cb026cf7b01612f6c4297dfc67c595fc0a6cce8bbb9ffb3d9e3eccfed377b7941804b061b6d4be06,
      0x95440a8ffeca3edb227e460575ac3bfa1ddaf24e1febfda2972d19e262088557b04f340672c0a9f3d87c,
      0x90649f4bfab87accd3f50093ff2713879edffecf45e984fd613f8f96a7f3751bba97c014f85eac8a00c8,
      0x9bc2837fb05661e7bbff23247fdb60008a930dd6fcf50748d0e7f32ddf169c45bcf878ee9a0660e9e556,
      0x7fbe7f985d4c08a21b9d38e0236e544628fe98468f5677cdb4f4af1e4134c8eecf86185279afecce7c7d,
      0xc2074407dcaad59f1fd7a55cf412ff360bdd6787fcd7443a89bfced68c92ddf47a5295a8b02a06dfdffc,
      0xeb875f1e87608fb5506d1afe2431979ee7f989f9469e3fc77d36497a09eba13762700794b79911803fe9,
      0x8fc11ff84ea9d0c100cb8c1a02b8068d643400bd1c8bfc204200d72d3dd86ffb9285c0158042bffb9e4b,
      0xd693cac389031376a02357c3691ae925c0d5820f622602527ef7be10107b24c351864a99181d9c296cfc,
      0x8e94fa4b63807a280cb3479344401d3e20f71e0252f9abb0efd8df9df20c80c95f3f8703f9373dcdf49f,
      0x0c6174365805849bf4bcc070dd9b8505fe3a10419bafde4904ed677f9b78bac31bfe80af6a6f61eafcaf,
      0xbb386c90974dba407c1f86822a07a0511c40cf9bf0ccf6f57ff46989cf73ffbadb69e81fce3406000cff,
      0x0000000000000000000000000000001001671760177f69fb6ff5a3fe8960af8b1fc7b8776aa0fef0a5e4]
  | 6 => words [
      0x9fbb23ffdebb0daf5ffdfbd4ce85006bc8e112d7fa303c05243fe4c021e721ffe3573cc1aff9b30113d3,
      0xff2804f9941ffb5d77d56d0027fe80a9e80006b2081ec001d3c8de35fff556ec9e2ff8a47ed792801a33,
      0x9a149ff30e6e1e59002e86791a67ff956746b2bffce0c9953200b450d8056ff546823e5a7fcfafc4f623,
      0xeaee0ee38cff0d7b574987ffae9b07dfbffcb4545e360045011b9c70001b6b49368004306c41a4004399,
      0x74e5000817a314080041d73af93fecb6b1c74e000b823abeb000bfc1bfd08008c226fdac006bccd2679f,
      0xfc89ff51b80192628c663fb267dd42f9ffbeddb7ad6ff91861ae1780021d64adac0085bbb6d4a000246c,
      0xd878006174c58ebfffdde279be000dcd304c5001e832df1c7febae5890a4006067d8035fff173eb0b0ff,
      0x244112bc4017d729329a00bf5e558d0ff54f54b89d7febbc4f2c8400d6b3ffb3e00a46943a2affe76633,
      0x18401164beefd6002644dd2a6ffca8d6a3e780006d6a010bff532b48d4201f2d720446ffd0f52724e801,
      0x403acfbdff806ccb0aeffe269fef667ff944d2f00bfc7c870a6f9fe77cadd4aaffd75253d1a800527da6,
      0x85ffeee849f8efff507f2526800ff5f67bc3ff9b1cec3ae0006c147ec50010be7a14d7ffc58a7c77c017,
      0xa4cbd250000c1a3ecc8014eddefddc004143eecde000f0478d38fef8b9f72b0802e37586933ff9b3263e,
      0x4ffc7a00931b803dfd07900bfffb50cf63dfffab2a37610029636e01a8004b0d89603ffebb10f77dfff5,
      0xc2304e800535434fe4000bba0c6320000add63050045d6bc44e800fa43362bbfc93dcd3129ffd985ceef,
      0x80005d8f8e53ff89b0b17f1ffe6953c846ffff7b4b9bb801f71edd6dbff4b15816e5fef70c4b1d700f27,
      0xbee8c3ffca8df872a0021b99bef9000aae155678003411161fc002bc250942008d9742ed0ffd849196e1,
      0x01d95ad1979ff5153c6503002861ab780800bcb8da1bc005ba38a9a9ffd58a66b18ffafd5d5c467fed73,
      0xbe9fe000922473d8fff8f81adf27ff7509caef401de9d903ee00010723ecd0003a1a2f237ffa8562172c,
      0x0259e1eb98ffe66f41b3f802f2f931bd3ff3029b3281ffd8706c942fff0c4725e87fc1abef7823fe0b59,
      0xb9ad003505211cc7ff86fd83ee3fff130012f9ffeb324f8a50013bf6d8a87ff862230d3c006177b29ae0,
      0x05c4dff867ffad1d15c5bffb29b2ec160010136efeb00195ba8f6a8004baf34f040011c0dde4dfec7f66,
      0xa547fbf457beebbffcffbd1349ffbb1c47351004a78b11e67fff7a81511bfffd51f56f60030a20e45f00,
      0x000000000000000000000000000000100018950f0680060e307df4000df0deaae0051b4769ad0013f59a]
  | _ => 0

private def facY (k : ℕ) : Table := rectangle 45 13 <|
  facY0 k

private def rem0 : ℕ → ℕ
  | 0 => words [
      0xdc84c3a0007ffef7c870ff1df9709823e9a933d39b48000d2f5f6f47b8981476200f52ce6a0951010000,
      0x1e01347ec9abdf68000080006bb935ebc62481efc811b25a5b5f70000d2f85a64ca38c38f805880a837a,
      0x13e9d39e7edbfacbc968bccd184000d2fe3a778c1e3a54015c5d8ff84eadfcf00007ffbddff36985c12f,
      0x0007ffbd245a54f98bf9c0c326328a19921280008000e98a58cdcbf8373389899ccaf3c7f00007ffe12e,
      0x353bbd25f00007fff27796c43876f7f3744d92a2d729fa8000d2f5f5ca1c2730a1893e41d2ee726a5cb0,
      0x4577d77702e633b4db480007fff46053d647fa18b7949faf958e022180008000a388719aff4f4a2a4c91,
      0x0f5162f2b3a7491a9db23f865d9077000d2f6ac109152db641386c24531b1d87044000800037c5f1db52,
      0xf9e00080008a48cf2d1a3be58bfc907a1b76dc9800080001d2a7816719304a639d48f7fba41ca0008001,
      0xb61e0e63391480007ffdbdf4179f84bae37622ca2381a837ac0007ffe07080dd7d08cf06e89950926f28,
      0x5a20637981b2f5b787e98b40008000cbe9b44eb7b734326cbc6a1ea62c47000d2f68aa6d0cabfc7c1497,
      0x001658b8c83773534d3166fc0289eb1e40007fffa53e798f9cb2777e26de24926bb2b80007fff309ba0f,
      0x7af9780008000cb82f833cd0bd8fa4e1454fae059380008001d5668457c4b7849f1fb906e5561d590008,
      0x8555c15ef3ee7a4c00080003c1a67789434ff256139005535e42c000d2f58dd2b8ff6600310ff14fd251,
      0xeb88c3d3eb192031f89db5447800080022201d382d158db060da32e31a51c1000080003e32f5d636a263,
      0x008001cc3f7b3061e93dc0a37daf27c8ec1400080007e236c4caf23207591924e74a911aa0007ffe45ab,
      0x3ebd56ed4000d2f843fe63da0129d575ad3f04b51b638a0007fff397b70b5b32a731327e3575b5322ac0,
      0xa70b1e0187228ba759800080006aac0eba0db802755be66a6a1d7e6c0007ffeeb2f9792d21d522cef998,
      0x72603fd1bc7a037b56b9549c6b474000800222ac77e9e7d998259265f1a1efd4d00007ffdbabce1395b5,
      0x7e0007ffe9f56b317a547b71b9af95b2a73df8c0007fff6bbcf05d1a210e42661dc9e5cc808d0007fffa,
      0xc284a150cdd0800d2f439a5efd71236191c7a290d57d008e00007ffec5b57495bf0c32f630133b01c60e,
      0x97ac8082dbd8c15b3ac62f9007fff918330e07254c52e833168bcb1db946007fff160c4935d07006cd20,
      0xffa4dc14f7c43261c03ba62bfe1ea14c600800127a83c81d4dd243f4dc3e8505d2904e007fff5a9eeec6,
      0x49ed0e007fff0299f2689c0016a5f2439325af3501a007ffdb38986792e5680bb44bf0f7803dfb7c007f,
      0xdf3a2525cdf0fdff317fff87b74e3b7cf0c3c91b75ffcb32a28b8008001cd755221f384f5d5d0d480f4d,
      0xdbc7bcacb8087f1d13e2d7b1300080001326623802cdb44fa852ae941c7c54000d2f47ea71b6ff1f3c22,
      0x07ffc4f94a0d82927f9a2d54a02e08ffccf0008003155c6196d216f756de10e8b7d911168007ffdd1152,
      0x73c3d3650008000e2bf7a207f52c0be5958cac10180de0007ffee7a48ca82a3958aab44837e6a6213300,
      0xcd762fc1485cd29644000800126bfd4efa48d839dd67487c74e85830008000a82a50a947f93f45438fb1,
      0x416059fc8b7ac83a06704d9b3c32d20800014bb18b5ba38de4a11f95f69e6c1871c87fff3ad03fd733ba,
      0x80007fff6548bfab8c87ebc054c3cc4302b1f00008000aa657dd503c10cebaa4cfd3cd7cd72000d2f5cf,
      0x04cf2895bc8000800202aa731f031eea07643f5bc100054000080006bb9194767f292e9fa9fb0587479a,
      0xb05cf7483c2671e7d9c800007fffd3234217207b77b54ffadd891aec9800080012253447047f01fe2a2b,
      0xe71ae688860307120bee3863bb2ea540007fff19cf52ba3017f84a174920f8e2eb560007fffb9f48a661,
      0x64df0007fff89529c424175fff7c99fcaf88ae70f4807fff844b49b5e44462062e6fedd833479df107ff,
      0xf94f0b57a864d20007ffff08683e2196c47112f549bf852218c000d2f5534bea877d8c72015847288a9c,
      0xf0976951cc514d821779cca80008000210a17b375fb1d8a67c7921a70b61b00080012637a3b6e24eea09,
      0x8000735fc6b7c2efb859a8782dda7a4dbc0007ffecde303705c59cf756445e0fe7f7d10000800150f284,
      0xa4f1bdc00080014c5df026452e02a3ba9557fa59459800080003164da19c6c15d1c04408fe0b0e98e000,
      0xf146bfe7e383c1c478807fff932f47b3bd8203160057c19d836627f90800093f5d683ab705e8e83ec993,
      0x3b853e1970023c8d5d9a5241cb20007fffdd6da5dc92aa679a2d1fccc5dd182a4008000fc1043cb0e09b,
      0x00000000000000000000000000000000000000000000000000000000000000000000000000000d2f6360]
  | 1 => words [
      0xc70072200080048079907bd7f9ba52e466ead834e944000d2f4472ac36e52d37786ec1f215945fe08000,
      0x15cabafe68df09c5c0007ffd4af45a33f2bbe8a26d7bae36740fc8000d2e73275661c220b965cf1af9b2,
      0x0bc5630f88d8285220337a9023c000d2d57249dbb9a97e2c30c2b73dbef5c41c000801345abdab95c0c6,
      0x0008010cf7506f422b4d389ee93f956ba22080007ff67b8df3866843f4f16d3ce22ff35f3000080070b5,
      0x004015a8f00008003c17dba24477a53c6307c94d65aa590000d2f12ad64f8f3c47e0bfb87ff8fbe388b4,
      0x09eff27c449ff0f7cee800080138ec4ae81d17757998186f65a3d71cc0007fefc545654866f00a66c3a1,
      0xbee484d46f77d80ec1d5a9b327b9fd000d2dfe04c5b9c1495c6af245a3b0d06ae940007fee8c2a4ca9ff,
      0x4460007febb1bb5272bc739fd4b8d37fd3a037e0000800a2ac61db5c7c888279437694c5c69c80007ff8,
      0x80742a844037a000800c7533e36d8fdeac6d2b0bf2776c9e5c000801bfcc4584c3e8ab4db083368a01fe,
      0xc10d66e964ca77fc4a290d40007ffc086a969a3b27696a4eea23fc8272ea000d2ee9a52c7eea2bbd6efd,
      0xff01c8531ffe6674224dcc1e936313b30000800abc90b849a1b3c69882eea11f2f1a9400080015699d6f,
      0xdb99e80007ffd2e22d105288328d281ca49f51ca4ca0007ff2aea31730f93a0e1a10ea9afc037de60007,
      0x859bc4a9e00423f00007fff417fa1b8c4acf6b0c824e53396a65c000d2f2ca6499de398133133a8dca6c,
      0x8b16076b6ad06182d1b96b45ac0007ff3c44f9aa69335e39fd9a856503dd61000080030ac52625d86764,
      0x007ff360a242caf89280c22681beab653b300007ffddbcf1ca2872c5168110bad8481f8f8000801042af,
      0x2207e0058000d2e47bc22b2513e6cee2fdc213a52258d6000800513ea4090764060373f2ef8fe231b580,
      0x83eeae477433381da380007ffcbe6b24da4031c71bb8bc5ccfa24df4000800446b4ee142307bd871ebe4,
      0x07d4a0904eda396529ffece6883d40007ff2e2632261a6474d429faddb2a318a30000800af40805731c8,
      0xf800080087197320dd87f80668bfa9fac2352dc0008000b11057271e1697db0ac6ad3e03b1100007fffb,
      0xcc5e61329174800d2fae3f4c0f0c4c9296ec053af29852b2800080076082178ed483e96e26dc9485dc45,
      0x2421a2eb837d46aeccca8f9007ff99b678dd9f00665bc151febba0f2a006008004cb0a3782af02d91ed7,
      0xfd1fa7f16e5f4124b0c4c8dff18f2f246007ff0d08d9a2d11665bc423eb6cd0288838e00800dcd49ca53,
      0x0bf1ce0080078762d2f74557b6dad35c01651bb9cda0080064bbf5a178f834be58ed8112946292bc007f,
      0x99df517a8c245563b17ffe0aeb91c0a95fa56eb371986053a95b8007ff4214ffc755a599cad491fd7295,
      0xfe79221a9e3f2501f3f29cab30007ffe68d44a6316a9a8b4bf25f9e6aedbb8000d2f92ca0ec2f2a9a1fd,
      0x080186dee0c7cee71c91030b40e4c4750d30007fe8c9e7e3acc7f1b47aa6dab60785f1e2800800ef61f0,
      0xd67d07990007ff9f95468d5184baae88c6940f9b6c64e0008007c0ed78adb610413b7bf48cb2174ddb00,
      0xc37de5d6c09f8dbf740007ff8589e0043191259560ef5c7ccedef130007ffda5daa6102c38dcd253bf46,
      0x54efa6e137bf89d44f8bca57ddbed207ffe043da0f0ac674bc04b5aa36473d7f11c880013e7a5bea1bc4,
      0x400080033ffe559118cd962c9f35d1b22bf1040007ffc2d435771911034d4d28e2bba646f6e000d2f2d6,
      0xedff6b7289c0007ff5a4b1185849dd36b7f904557691fed400080018ded84dea4ab9551489d6d432f862,
      0xbc75ad1c943c56c38955c0008000dd1f7ee667b989b92a0271400b9bb40007ff8145c82290d0b6325f80,
      0xa34c52c5a5161d0c7490fca645c3e0800080067e8a04ebdb3fb596eef4ad7bdd69720007fff50962c9a9,
      0x474b00080034769f39a0b3835595658b3acd5f22b480800391629c72000635c4cb01bb0922c9dff10800,
      0xa631f7a7dffc5e00080010150b4ed77d2d2481ba236efd4ca40000d2f59175e66ddf1d99899f77b5206c,
      0x840adc7754cc42a030e6c3140007ffacdea624e09ee391af31143a591fa8b0007fffe7dc1c65f2c54d7a,
      0x7ffc3cabe61b4e2f9586124857d3dfe9b80008007684b75b750c48d644b865ffa9b59680008004a638bf,
      0xf292c040007ff7f1cb11756c52348bed6d59992a3fe80008000173b4107bbb948fd5e336d0d46607e000,
      0x4062e04e18752cb178807fff3a441aced7d3c2a430991f5f2d7fabf907ffc4eb9744a57e3dedf92f99ae,
      0xf173259d8cea056bbcbc72904620008001fdab8cee62f136935fc0937d1df50a4007ff9a840b9a7cb605,
      0x00000000000000000000000000000000000000000000000000000000000000000000000000000d2f1fe6]
  | 2 => words [
      0x616b1220007ffd9f61a78a3f5c15d1008a37f8067238000d2f5548bcfbead98f4749467f60a067bc0000,
      0x26a0a0a679ad4a6180008001eb0c4399a7c9d1c6d4870133176888000d30695b03947052e1abec702f47,
      0x1e7d322e1d6b5fd024640882544000d31831b4b7ad6d389e9345a2cd46f520c80007fec46ebe003f037b,
      0x0007fe912cb41865b13219e84c50e814b1e78000800ca440e53031703107dfadbd502950a00007ff6f9e,
      0x389e9562000007ffe2b5291924da06d33244ed0d68706c0000d300ceffd7f8ce81501dfc476ef4fbb988,
      0x26f256094b0f90e885e00007fd4aa8fdedfa63319def568a93ecf6d3800080217c27bbd0ab0e563d3e90,
      0xcd9be70ac70b25f534f9b37a849a8b000d320d2019d63fb73a06e48846fa738c8cc000802afea52bbd0e,
      0x25e00080252d4a86dd1282bf22e22add2235c9b80007fe7ab1562c5fb08373dbabff56f2ec886000800a,
      0x984dc84448ad40007ff23547e811f446b8c7922f20b4b7117c0007fdf763f37adbf50f3e00ef6b9feb87,
      0x3e6f1dc0dc5a03627bf758c0008002ff6a0faf37fd17c36eca42a19c931d000d30543772a6d2b04abe16,
      0x026e5ac463395014b2efb4182a1cd71a40007fe1d8dc344fe6c0729e892fcd79faeba000080008705541,
      0x1748d00008003e6fff9a267559a74bb40704ffa063c0008018b507f82bb4d16eba5408d29a95fecb0008,
      0x6907f655974c1c1c00080012e0491314997668a3e1cc2b864268c000d2ff21967cf98d9985e6494de7f1,
      0x0b5eedbfb42e195dbf9cb64e1800080177767f525c845155256d8cae60c19280007ff339bbf5b363aa3c,
      0x008016ec6d526ee0a11536b5ad5b40ee403c0007fffdc031ef079737a448a91e4cabd04060007fd144a6,
      0x8ceb21c74000d314ac8461063f670c3676bc361f2e88aa0007ff5b19cc6218e85468b5dff27de2f50840,
      0x49108a9d0e0e398a5880007fffebce6728dc2eb88e184dfb8eb559740007ffc9e4b579315ee5b810d789,
      0xce394e5d0d088b09fcd3202402e7c00080110f59292b1cdbfc2b77e2610047d3680007ff3e1fde7fa187,
      0x0a0007ff3d9ed8e75d8d4737954023eedc9fbf40008007b610d4110c3b2401fd85c15149a2f30007ffe3,
      0x7dd76fcc62a0800d2ef7f9f03d45019d5fd2f0569efe875700007ff41c175488ff99afc63e9165fd5865,
      0x04981179f13e7582252c5f90080129bb2adffd7a6269d52c7838c6d54546007ff919511140be7624d309,
      0x07d9252a0ea3286b6ed34d8e3cf460d460080236baa62343344cf3a9ee7dc395272e4e007fdc2d866142,
      0x02c58e007ff4f0ee71e6d620ed72b39e20ff560c61a0080003553d575bcb725ec47fc585774c16fc0080,
      0x5597b83f08d5b828318006fbe3c2e649c55fe7197e2c550371938008010ef6e049d3afeafd9cb0fd9013,
      0x38ae26fc0bf1fca55cd7fdf130008003cc6423b27c20be708df0abbbb4ecfc000d2f08fdd005abe7e96f,
      0x07fe2e18bf0d4bd6e2b27a41acfc0c528a7000802667af50b1fac35df4cf0d00a828dd768007fe5f29f3,
      0xe487889d0008009f0271eb34627b75176222a8ee8bd9e0007ff0ca0d50003d68fe654f1e9aa847e45b00,
      0x666626f5d860775284000800d14250e615041c7c900848fe28b4ca300080029bdd881dbf3242c1515f69,
      0x37a4537d9504cbdd9dc7e6f5c422d2080041b1558cf3cc2ddb7bdf8a8feea6b631c88003e42bde7db1f5,
      0x00007ffde843aee3a1a7e3a1311ebaa7aa4fd80008004ea090b9f3964ce7de4d6f055be5b2a000d2f8dc,
      0x184810d78200008016d623bf2e8f11f7a33dbcf19691b5380007ff4d9c307e74308bbe483fc9f287f57b,
      0xb211b4c6a478c7eea8ec00007fff6dd6db9e96c3a90732d3985a294098000800f066d10a95eb9b8fbe0f,
      0xd6d898b1f338648c0f2003dd3cde59c0007ff249a770cef2da7cd0c362aa0215351e000800633267fa9b,
      0x2ccf0007ff9d68c0e448d24ffd26b8485f45ef2374807ff8ce552aad57db4c8e9a3abd6f02f981f107fe,
      0xd1247f366e696a0007ffda2736e09f170cc21d0b178333c135c000d2f987c20d283b46f94637510c1e28,
      0x2705fa399deda191de6a2578000800bc79d331f97cf00b1dd45132e6168230007ff8e3fcf28a7e3ac1f5,
      0x8007888e459e5ea4b661378bed0e82b2940007ff69c85f39050ffa1e15248ab433d1bf80007fea0740b9,
      0xba354f4000800cb863ed9facbe1b7fa9e5a5d8ec45400007ffd71a5b6a5fb0510529d956dcffad1ee000,
      0x1a8db9c2854ac75cf88080048a1518dd331e981bd08f17b37e5117f9080062789422c4853d1775faae5e,
      0xb15954bd40422881f6c3ea0dada0007ffa1c12751577c255f295b9bf2a589842400800b18635490a4bee,
      0x00000000000000000000000000000000000000000000000000000000000000000000000000000d2f9c4e]
  | 3 => words [
      0x306199a0007ffc028fae25016b31564340e332d5fab8000d2f66d12486b6413f10b1f964520cc0f90000,
      0x2620ef4a1dc6848ba0008000e9ee0b6dab1696d560bac65bf58888000d2f133371d4950297fa1193b990,
      0x1fcce3c5e3c1ad3000bea7e06a8000d2eac1ffc33b7fa3833c530c3ed7f836b60008001b6b560d160f27,
      0x000800dc42108d54f3c1eaa4697501d3ad3900008002482c22fe1e04a3f18f11d3af33f0fe000800944d,
      0xb7330427880007ffd461eeb5c96de1e685fce05df368c48000d2ebffbc6dac836d748fd6aa15e8482842,
      0x2884ff787caa4372d9e6000801514a807e76461a995e902b3861b09e00007ff8bd6c7bab8629cf8c0390,
      0x50507dbcd0ab1d1222f29f59c09607000d2e348bb22ebef36001d967b488e5496460007ff49331071748,
      0x0660008007e80127a563cfb42ea940f89e23a84800080082ce180f6fb71dbeeff5e390fd449840007ffe,
      0x6b303ffb416960007ff8c7b9ca2319bd402e09966f2e8d83500007fdce14e18a090b54f74f6c04ebf1b8,
      0x51d6a430e3fc1af2362f3a6000800468585a5fc04b0296dd84968c462d20000d2df3f05c860d94615517,
      0xfc14e1c4275391261d28be93f0c18f4c000080295435bf0b526c36700a716fb1bccc9c0007ffea61f051,
      0xf2c4c60007ff9855591500f5e5bbc865dd1acbcf5280007fea71e01473115a8289f91c1736108bb60007,
      0x850b13497d35067a00080007c51f196b07581221c9f530f30470e000d2eb7c2fb84f19464b5ba120d91b,
      0x65bb9dd70aca12acf87a0762b00007feddbe1d505031b06ee6c242fc22ad242000800cea62f0d549ce89,
      0x007fed72fac83dfb388f47e0d6fd75b7a8ae00080010a053ba0e214b37183afd4e48bdd38000803bbf6b,
      0xe21e700aa000d2dabd888b11f69388aae67cae3ba02eac000800b4de93c7406f24fc91d4eba46a4e2700,
      0x90e7e63b973e9ad716e0008007a2a76519f28ac51a48dc2de931637a0007ffff6eac39bc382a0cf0bfa5,
      0xc0241bf82d528a6de6d7393fe35860007fec0ad47051f981d6e47be1a173ed630000080032ac4cba7921,
      0x060008007ac779476701221eb844d154adcffc20007fedb0cc02711eb4cec935f89dc047f6fa00080070,
      0x8373a584d354800d2f9dd27f817c582b218a5012fe82a55980008006fe7765bb5be61202193950fec292,
      0xf058bff86b2abc9eb3f9779007ff9909d6e2a4e01df9585f47eff720be0600800322c097a6a172f2cc2f,
      0xfba8a436e62c7e2afa6e83f9b2f45be46007ff003e7b7b9b71324f47f9fb4ef56bc72e0080169a107dfa,
      0x5c4bce008005dd3313eff32fff9a7c9800a637c15ba007ff89d176c39da43c8105d3659baef8af1c007f,
      0x932d7fb8dc387d4cb17ffca5285625dc2ea5a94a7fd77cc908b38007ff69d083c1c5b909919497a6695a,
      0x63508d0871a7d548ce448da410007ffeed476429a075c216406086b0ccf1e6000d2f778b2f2953a6159f,
      0x07fea58475c404a7509cc2bd537cdd19b0d0007ff93ad66023837cc5076ca38589129522800800d35e61,
      0xd146e5d70007ff5d65e7f2029a1779394669d16fae44a00080055f727e2883599ed410434d6fb47bf100,
      0x9d7b2db855ecf89e540007ff57d8457d33f7baafde1bde631fa74cb0007ffbe511b26b2f0394bce12409,
      0xb81904c5bee4e62267a0c827a3fed207ffc68d9973d727a1c6ff4b403ec9ec2cd1c87ff637e6062c415a,
      0x40007fff94736383ba322cb5fbcede775a45280007fff2dd92361b0fe0d1fd539daad5a7604000d2f408,
      0x79a78f7b3d80007fdcc9f391f1d4d7bbb387a9c189d415d80008012aa498bf25f20369e2a8b93bfd78fd,
      0xf06c21d381def0213e27c0008000502ec8526c226e04766d1b05c57dd20007ff2fd35cfc8f50c450cd16,
      0x11fc59e6ecf0d676f74f8e0efd74872000800e9567574b3d1cafe2bd0e271520430a0007ff5d57a756db,
      0x6ee300080064405f9f02df5962f872a4afd0cabc948080061eb8cce15729e0360a7375ac670e0df10801,
      0x5ecb000bd73b760008002f84e22cf010583e8800df52dfab0aa000d2ed50f269341d1122d4a8b65d7d55,
      0x623f3a0eaf96d4e38f2331000007ff6a5daff1bc8037db69f36cc1e43212b00080082bc3d36b051ff46a,
      0x7ff9f5fdebdea830e0969850a5adf643cc000800328cd4407081c08069f29ad9644d706000801f7a1e6c,
      0x2d4313a0007ff834b972399822ae485a9659400cdc3a0008004e7fbe3a103ec58286c3ee93408ebb0000,
      0xb49b391e54fb50d358807ffc40179089340e831b35830afcc05e65f907ffb617e768134da365b14145b3,
      0x39e3a9c30d7f5755a34ae8e813400080079daafa3ab73cf32005e550128280e24007ff792e5c5808e6e3,
      0x00000000000000000000000000000000000000000000000000000000000000000000000000000d2f5d01]
  | _ => 0

private def rem1 : ℕ → ℕ
  | 4 => words [
      0x21830d20008002eaa97dc7f7f61f36547974ee4f71c0000d2f7f472a3796c1f88fc0ef10e31571a60000,
      0x50f8bb26d1f22223800080003e55c549a3b149e7c6a378fb0c68b0000d2f230594afebb6baf400e42702,
      0x2455ee44099e60c3ed9c1ea728c000d2f1981fc18c875f20bb1beebe229b14d000080063fb7d16afac19,
      0x0007ff8f07512d8d89972d13f8393aa9523a00007ff25b2e2793701d1be8fc336d3853b3100007ff63dc,
      0x951154fdc00007ffd1606502ab3a5f12f15caeca6004368000d2f2570d05ad91e5d7f55c3726879d13a8,
      0x852f0f6369cfdaa3bbb0000800e9b7d59c481804e5bf080fc7f8e9d400007fe94328807e20be198cde53,
      0xc6536da97725e1a715ea9d644f8f6f000d2e58807b88f5da55d51b65ac71f6eb4140007fcd0567267d5f,
      0x7fe0007fd235643ec07ce84f81425bbf3015e4500008011a4e2cb9f1d372889a7970dc8b019da0007ffe,
      0xf50d28c9d2f60000800f1c46b6878e03907e9196e4874649f400080359ae5e9f02098e4c28be438f18fc,
      0x973b338dff62c77328f9f040007ff83579824ca396424a0ba47d4f27042b000d30d87b473cd1ee88f9ff,
      0x0409ea4d11200bcb7d70694a9fb5864040007fe6d5d94b25c42b70fbc0b226ca688b900007ffbc9c01e5,
      0x946898000800550c49a376c2c94b823c32367d0b7e8000800755e2a10c571f5942bde62c33e3363d0008,
      0x8cb558f66d4b87640007ffd36ccf2051e11b0e06014fb0151f084000d2f82152970dc296e71f7e456faf,
      0xd13f60bc761ea4a1dcdd2818680007ffc6fe7a69fa3192af36065893dc4c6280008006a51aa11e1c3cbe,
      0x008006801889e778d1b0d550b9488916477c000800541db06fcc6a50badeba2e6d6f661f20007ff1c3a2,
      0xaff9e74a4000d30417dbd7e11a964ccf2ae0296b07ba0a0007ff8660271651606c58bb0679ca8f96cc40,
      0xa6b1dfbfc91003a52c00007ffa377f48c4e38bbcff4c5cd083e42adc0007ffdef3148dd91ad084123de6,
      0x91176b9fe9c8cd7b1c2bed95fb2cc000801e35b3765f28e5526a0662e072205c200007ff9fb59494dce0,
      0x060007ffd8b15cfba15a2aa993dbc6a2db406bc000800ba70712f6e09f6386667a3ae7636dd10007ffe8,
      0x752c4f3dffa0800d2f4d160457e3204d6b9ed1766ee03eae00008000e71d657b475d22dc848262436a1d,
      0x166a1be6ca07ddbd76110f9007feffcb94a24d85526a87169d8ec63f9546007ffd89e367d87748ea47e6,
      0xfa43fa40e212313474e55036c7c66da46007fe4dabdf4387e09ca8171b447042b3c8ce00800721a90fe9,
      0xfa910e007fffd3256c6b576a00d8266512fc0b28f9a008003a6ff84c11df991b1fad8b7252ddf37c007f,
      0x3f73b79060f875d1317ffdfb2811a7033c50c2576d36975c7e8b8008002bd94384ca6fa5b8d28611dc7c,
      0xf2d6c9020318ae196e72cd90b0008000b7afc3a188c63541a059aff3e3ad5c000d2f545d99449585773b,
      0x0802ec0c8012dbf9bf557066010a3469adf0007fe1beeffe3cd7d5cad3cfce5204520576800800b31b50,
      0xab3f716d0008009311d5834f282f178c488c0d8cd06360008008ec9706d9d1e79b803bf8e00312e82300,
      0x9b8d8a41d741a10e3c0008004146c8c827ed62510a60e605de97f3300080056033f61e60244fba015882,
      0xea6aea56bdb723c3139f4ea0bee2d208000a84f3f3a8edda787e5ba1b7414be171c88004d8436d69847b,
      0x80007ffd13423c36a3e5634822f064296736b80007ffd836c71ee52c37a63573f22d3fcc632000d2f5a4,
      0x8c135ecc89800080245499ee66560a0b9f7ded67d2c375900007ff623e2aeb173189d3174359dbb0c2c6,
      0x0a47f1ea10b4cf6c007580007ffe7090ee697fe760909998a7e96eac8000080047e7916ce27d4eb340f1,
      0x6d5ec013a68a590a0263095f1bdef140007ff6f3d927f38f24ea25713ea1ca45f4160008007b0b47d1fe,
      0x7ba70007ffc6c71f33614a993fae4a6069802a63f4807ffe987f5e381db6bd6b9056c2dda5becdf107ff,
      0x03c49cd8f014420007ffd562c0e60379f03df656ddd23cf639c000d2fddd37890f9e04a57d03673c6d4b,
      0x3fecafe972ff1188f62384780007ffd54e0cb87a2dbb6ac836e31009196e30008003e0050f4a3fec65e3,
      0x80024f2b8574e5487a474a82f7442eb78c000800441e0fc05eb6c4a162bdcc8e53adcd80007ff99feef8,
      0x4d331dc00080025dc05ab49244d4871f6fdb873712080007ffb7bdfddeb7b6fc0a284c6d623eea54e000,
      0xd87ed3a7f9bf660478808000e131063a3b5132d9d8c390341f116ff908002ae680077a3c3279e5c948bd,
      0x5b1df871e282675df457cf700b20007ffa4ec9a67a3d8a49a91ff12ac30caeea4008003a65da73bfb5a2,
      0x00000000000000000000000000000000000000000000000000000000000000000000000000000d2f3676]
  | 5 => words [
      0x08a48560007fff5d1bde3b77d43385e609a305761f2c000d2f558d3095edcd6f85564a53f67c0ea20000,
      0x22e2f3309b32c878000080008def9ef301c95ecf7c57550051be90000d2f349a3cd4fd9db9ee6ea841f8,
      0xb06d8cd0e02f40fbabc4b9a93a8000d2f5011d84c44cd8c9c8fa7e1551c3769c0007ffc6fe78f9fbb809,
      0x000800d3bf87711b0a35736a9dc3aa98dbf9c000800d0e76a39e35538efe917767487202e800080050fe,
      0x52f5f83318000800136ab77117a9bd2ea5da8944c6ee594000d2fafe275d0b6cb02723ed6bc2ed992c38,
      0x645e016eba1dcefdb3400007ff2b8723a57bc4d3d360109661de1d3cc0008003c351789f83c84575e349,
      0xccb8d84c7981695cce8a50d377320d000d2faac389b8777504e7cc4d9c76eccde1000080258f80c3f88e,
      0xe5a0007ff5bd8afde968c66f04ed86a5eb28f2f80007ff7f9524111da164bca39b18e04059fc80007ff7,
      0xc60e6e2e9e2ce0008005c1d34a02280f892ccee261762959d400080226299ec3e8bd773c004b85a07c41,
      0xea811b2eb0cc222303f7a84000800483be2fef9d4cb1543ae9bb1a32610e000d2e935def69aaf31ca244,
      0xfe4e413d202588c0c1fef1c7cfd7852fc0007ffb2118ad31ac505d7bca39744eeba6cc00080088733b7b,
      0x2b85fc00080041b27fc927e2b51ad78036141267c2a0008002010d2eaa8795ecf7464571de42daee0007,
      0xfc77d4a68f608ef80008002118f395b2be021303f85893ff90ae8000d2f87db1647cb80f98dc60be81a0,
      0xbbb40a776eebb806036217c7a80008007792365b7a362d39ef97baf78499f040007fef3065e6d0679550,
      0x007ffc02d22a4cfa60d7389b2106a3a6d6b40007ffbf83a335686edfc8c945902cdf68ab00007fdc53e7,
      0xab674ef90000d2ed2be5fcbb77c24f673a9fd2029077c60008003302661d2eaeda5111a42f0475457480,
      0x76b1e71558a924be2f40007fffd0f783aad71f5b0d2fa3a14a524a7c00080031f14b8cc315bb2df274bc,
      0x12d27cf45152c9aeb54627c5ecaf00007fec03115114bcda3a1f34811ea6d97a44000800fe1670c07741,
      0x440007fffe4b9ccf5f6fa8c1663907b2c829890000800093dee3c69dda6a39fb8af0091d68480007ff9f,
      0x23be1a199ec0800d2f599eb8a074e3b2fbb8042bfedeb816c0007ffda6904ba474c6b60f20c82b6d333c,
      0x20ba593b06f07acca8a2b7900800755651f95f31a00d47d0aaaa623ea1460080039ba73b382506a5d9c4,
      0x00f10c6736442a92d3e0a6bb24bf1214600801481f15f1dbb054506d559f2566b3154e007ffcc07639e8,
      0x7fe48e007ffea7a75c30929f008af7ce601e0164a5a008000e10ccef099a2cab9f980f5f2b58b3bc0080,
      0x365227783f4ddef5b17fffdb9079e553ac96b947ecd06c010f5b8007ffee3fc151aee095755804956ae4,
      0x861b5558a565f7c53db8d7d2f0007ff9bc29b7748760793f9c154eda03cc7c000d2f5fd93cd13c0ac21c,
      0x080066e07a8860d3f8b64112cf38d3de4bf00080073f837d3a51d895127eaef77d6b58f28007ff555ea3,
      0xeb6fb6dd0007ffb0a165445dfac1d9ae445c87613512a0007ffd9e31de20c3a17aad4cd949865caca700,
      0x40edb08ad11dd0b2080007ffdeaed7ca2c7045da228c5be5960f19b0007ffef6c170f2e38664ee15f893,
      0xbfaa85216428536f6784fe0a1adad208000484689f3bd0197f381f64badaba1211c88001f03e35c298b5,
      0x000080062e6a832c1c2163cc5f70239459ad4c000800239deb510e8c3a1f457df1df9d636ea000d2f518,
      0x0d7a954dec40007ff2077b29822291282843be3a6a7ac1800007ff853a75e3aff0f837bc1a1a10097d26,
      0xa460bca0206261de5e31c0008002b3a966bd137aeea7efb06ef46e26740008001801adb3a2db8bef0e7c,
      0x29f6ffeba65e110fb0f05ee0fe0866800080037c4016f79456d1fec5f6140633959a0007ffcd55c45314,
      0x83e30008001180b8df201500a7e047e80e2a1fe034807fff51d42797d5b9ed1a1de2bb5f040aebf10800,
      0x904c8cf5ddb72200080012e8a916e7eec93d4dc4bb157b23e14000d2f095d303a339a6b3d21cdd7136a1,
      0x72986830ae237b7b5f4cfa4c0008004f52db0f6ce9dd5dd162da300de7deb0007ff59077ecb39f74ec59,
      0x7ffde8b3187f232d55cad4f941237721b00007ffb6a525b420d9fe3aeab95b9041724040007fea45d415,
      0x1d6d1cc0007ffe025cb4362b7c4e6b9a58e577afce4c000800230a81c5fefa2c135f41565758dc1fa000,
      0x685a956f56a11296f8807fff3204e44be05c90604c6d7feeec7fd3f907ffeee556a769f4aa3d8cf33a6b,
      0xf5eda2ac3bb55673078c64149a60008002a89ebc65e600f5ec81a5c7cc967cca4007ffe3683e8234ce05,
      0x00000000000000000000000000000000000000000000000000000000000000000000000000000d2f5fd1]
  | 6 => words [
      0x36c04720008003c9b7715e3112f2407bd13c3b92bbb8000d2f4c88a34236776e00b5e6988a59ff3d8000,
      0x1830043373cd88f380008000ea19f6ca0fe36cc4d2c40cbbd010a8000d2fc7e8f186f00c42df4b72267d,
      0xef38f7ff9308c1ad6bfa4a7c21c000d2fc48131514aed6266a671413dc0e0c4000080045ca76bb291bc0,
      0x0007ff52acddbbb7e3cbfbd0a2996ad7cab580007ff3a948a44b0d8a15d471dafc6d0605b00007ffa5b7,
      0x9db0ac753800080094060cc662d6937a43383429b5ffbc0000d2f4cfd27b0782c11ac0f6740a388115d0,
      0xbed8e411718535f2dff80008000244721245bf0584180fc010d5be99800080113dc70dbdb2723ae4a663,
      0x82b5c4134a751307559c50e724b573000d2fa89d5955671ae559a5ac9a7d216023c0008016e506222978,
      0x3e60008033a5ee8765c5440b969c8b4f878551100007ff1d897e69952b7f8e758a9fabc09012e0008003,
      0xd2e920a4dc6bc0007ff68a0a390a33a69b9f57419e8f8bba240007fc788f029a4ffad24145d3bd13ec4f,
      0xab448d7d8841dd7447b9ba40007ffdcf03e58f8877ac89d98640b4b09881000d2f24d9bf7049cca334f7,
      0xff72047bacd1a0ac60845145c1788ba0c000800e16164ba8b1e6478a881fc509d229900007ffb11b751f,
      0xd044080007ff61944a862789304e57d20eb10b84ab4000800068b12cc09f3c77a071cbacf61962170007,
      0x2a1a215db01e31ec0007ffeec75833c2f37c46525aaa6950a811c000d2f16a369ede8b2a13796c7a26c2,
      0x0243bc9483cf6d7c94ef1c1db000080102b03281187490a9243f96867c9fd780007ffde45b5f22c082a3,
      0x008003d57c6c94a44005c71856f72ac929740007ff7a04958d8c69898b0df40c9f42560ae00080033904,
      0xcf9d0de0c000d2fd6401ee00469bf132b30adee00ab18a0007ffdf5581d970dc5b02fec23b6a60fa6340,
      0x9c2d882cad1fc9f377800080007e783ef4d8cdb4ea7045509ac672740007ffffb093f7ade92132b97b3d,
      0x2e5c441a3a1975ae38bf9692e44640008000b0873875b22bab90b6e95338009d900007ff024d71a80767,
      0x7a0008001a8eab6ae740686d31c052d0ce909ac000800139a9b496438148d94d3b05779883d700080009,
      0xef7660d02800800d2f281de141b4d31eaf31b50b1338937580007ffff1915d8fa5fb9c50bbaf8e64115e,
      0x52a69f7c03298cc80f055f900800ca424e6d04aeb8305f00cc74d8ba64c60080021f1608eaa0acd20a07,
      0x049b7d958d8bb67efbe7ed7bb6e433dc6008013bf85326a2a72bffce133a46452a484e007ff47a2b8b95,
      0x33bb0e008001402dbb0b87d430376b2b36c9fb05f1a0080014f23caaff9afb5d81a0b40caa91edfc0080,
      0x001a389932d330fa31800091211a9e68f7ed78d13ab7b3f82a038007fff86d01ac6e896761e114e6545d,
      0x294a42c7c8576fddc22520ca30008002579ced37d75984c0a918ea403c7a0c000d2f5286d2dfbeee91ac,
      0x07fe2fabaa747ce1872739c025f340a818f0008015f683e8a4bba1fff94d93d29aff6e9e8007ff8f88aa,
      0xdce7e6950007ffef1524856fcd6679fe47dd15cee0bbe0007ffb34e698cfa6bb4b5f95a74a341e305b00,
      0x67ebe4ddd5f5a8158400080017c49faa3d49bceb528a8ffe314b6a30007ffc087d01f90238df3b0daabc,
      0x9bc27f3c7cec092fac3b431cb702d20800079a79ef4d8d6439be2a6fe78a426b31c88000ae86814e3ce5,
      0x80007ffce859f02c17fc2ef31c4252d6f3e2600007ffebc5a8e2d0d42f7bdbd0cc420008582000d2f66d,
      0xef29ba4e1580007ff94fbb1b5e3647f5cdb7259bbd9784d0000800ac1f75f17488e8009750e590897568,
      0x21a2b314081ec1ea02b080007ffd95bfd3cf47af2b4f0afb0f632f2e180007fff9b0fe5c2bc998692220,
      0x09c837fd7091b9877dc1ababb1bcac40007fff62290f2dcf99e5a66bdfbb9b3b12260007fff35b8ea654,
      0x79df0007fffa5cf03e1320d8b30203e8cf2781be74808000906620200255ecd929be397b30e731f10800,
      0xbb24921981340a0007fffe951b16151308b3b5498de02f34874000d2f643ed7da4f3fb4a799ec2ed21a4,
      0x66a429692420a8c9b887e8880008008f24a675e6a5eb0b23c4ecb828cd2130007fff0150dba233d3c84d,
      0x80015481f646a5306e289c951d9e41a8340007ffcfbab02110ca3686a6c79d71299f8f00008000726d7e,
      0x3e55ebc0008002f33caa6b9b6d6b050bba24f4bfe8200007fffafbb4243f3c0d5865c4c793b362dde000,
      0x9d7825189f0689e2f88080009a2bb555618d1cca001f29794bc3f7f907ffea6bac880c2aae267594597b,
      0x9d18b33a775e13e4805f6edd56a0007fffe9ae40c6b89214902c7e1a2b4fb64a400800029bc0b60d5c16,
      0x00000000000000000000000000000000000000000000000000000000000000000000000000000d2f66df]
  | 7 => words [
      0x71572320007ffd4966863bb384bcdcd0840cd89ca0f2000d2f1994149134066d1646b918390ad1ef7000,
      0x49d1c4c35ee14b4230007ff871c3d729d9e5181aa508e27a795b3c000d2f65075895c9c65c99ffb29faa,
      0x06ce7cecac25ff05484305bf9de000d2ee56364d7e4712978f278b20438475ee0007ff8fb6530146a542,
      0x0007ffb7f12a87ace16a807e87737ef7aa447000800b7cbd42b1a58b64a389fd4b60f7b8bd000800a0c6,
      0xef5ec623f500080001fafa3de6a8c2f6e7d340b874fd57e000d2f9f5568e639d20b1666ca3c8292a6dbf,
      0x2a713700e78104ab4ca80007ffa4c09b699ea6a32eabb325bda0aae70000800381782982cfa79415516b,
      0xfe8846d807f6378833a08d92db65db000d2fb90376a7833ef2c753b2de6f9989d1d0007ff88c6f459267,
      0x52300080096c33b0ade1afd156aac614874c3a560007fffbeb569b6b4aa1da1685937978d32df0008003,
      0xdba2947bd5d8d0007ff8b6944a7e60767e3e716120973240fe0007fe64a3f6aa8caba59f70b251968c84,
      0xac2e83ba514705086dc93c30008000bbc4004775f7269cc007c88a24d2b9000d2f5c5b54d2b0ef47b771,
      0x00a308d5b5de290864667b15d9363de39000800133f955e7aec17d07edfd31fddccfb40007ffdacab994,
      0x7aa436000800449d25a164ecb56981c5529aaa0fef90007ffc49e7b5ba77b170f8b450dc335540f70008,
      0x11f0c2548a8550750008002e4c4fa32d6c257fc66f44b53964dfb000d2f90a9de0e5e3f027019b30953c,
      0x6b86f630a65e4adbd3567805010007ff27b135a549833210724eb30cb208035000800d875c2593a81bb7,
      0x0080054f9cc02007b9643b8baf970ebb1eb3000800764cf24c93d36c53da6fe2fcf5bb1e00008022b96e,
      0xc42eaf25e000d2efa6beb32c82da699871d1547b5a66cc0008003059ddb9105498a4dfbd9a3462626ab0,
      0x03ba6ab4273dcf43b0100080006220ddab32ea0804af17a69ea001ea0007ffeff5363c67c765ecaefe17,
      0xa6ec7c51163c1a6bb2846993ad67600080069993a0a5021e5373dff6b4df658c920008000ce11c5a0f22,
      0x190007fff48e942422c06b41c82a90ee0fb38e80007ffcbb072b0e0205d48cd656c54d8cb6df0008000e,
      0x9d32488d8ee8800d2fa395121d3405948952f2b5642f3084f0007ffdce2adb371b156bedd5e66259a261,
      0x407805c1f355f9c68d172e9007ffabe8f7136ad05133808673c030b77b26007ffc8dbe3b12b0991c1687,
      0x0244b436ab354274107295064ad69a576007ff6ecbcbbfcde8f422ef6e3cf2ae29cc0e007ffeedfde011,
      0x3303ae007ffede6271a7dd631ef97fc18e8fdcb863a007ffdcd24e3c40b6d8813b0179d88ab4dbbc0080,
      0x3fcb540fd99f98beb17ffffd46275c5338ec6fa01149384704398008000d4d941446b980a423222f9a57,
      0x96d5f1ced15c078c0356cbfe10008003135fe7361845c7b4b9be0b09496dc2000d2f6509b6679c48a9cd,
      0x07ff2e0136bf5a232fac172533e8d74217d00080014f6a516ebd9386ec2b185949b4a70d8008002d3750,
      0x3faecaf60007fffe9107bcda501108d7cadfebcb5a24f0007ffcf007c0ea06d4db12db2ca8f42eebf500,
      0x5d098c8fc5e61311d30008001fb6652328a82999cd77d0732a512660008003a4b78850e70e56ccc65790,
      0x0a715d397b1c590cdc596129ca99d207fff015bb9dea07f552e849d88229391f21c87ffe0f1f6f3e77dc,
      0x30007ffd906673736f21e244dbc199c949e4c00007ffffbc286c1749aaae300cdfd7ec559c0000d2f46b,
      0x0b66aef20a00008006350184d2f237053650ed66c6f77a6a000800123660df7645361293dfd21dacdcd3,
      0x0c32e797c3640d8fcc1a60008000d6c651f8760e1cb69947a4e2bd265b0007ffdd3b1d7eacd3a6901c29,
      0xfb2925a5748be678939d2eac7255c590007fffc4a88f69e725b3f5a19926617fceaf0008002caa0f0b09,
      0xf6980008000f04c0b93599553317a41c2ea0307684807fff7e0f79daf32af5847d929f1aa6c64ef107ff,
      0xc453eb7e9ee87c00080014f8efc901a9e67b983cebbf08d7049000d2f79a22f108c73effd4c2992ba6ac,
      0xf7712cac4c1805a572a023a60007ff8719f98e17618228a30592901384b5a00080084228a10905c17d9a,
      0x80021d65a00f7ed57b9965487bafb62da50008003baf9ec572f5c930b252faa621bd40b0008016bf2135,
      0xc4f75f80007ffe0cf905f2e3da3a897ccf1090b3e8750007fffdf1d08b0bdc24b582a47604a517a6c000,
      0xd3caaad1f5cd16f788808000344ea2a26e59cd194806adccb012bdf9080007525df1a7100b05e3b51b34,
      0x386a5253451a66e6832a9cbf4a70007ffeca4c43b73bc3e8171025f15aa0d77040080013acb7299ecce4,
      0x00000000000000000000000000000000000000000000000000000000000000000000000000000d2f5724]
  | _ => 0

private def rem2 : ℕ → ℕ
  | 8 => words [
      0x6eb4cc20007ffbc4d588dee742c133f5cb4f30f01240000d2f56d125833951056d30bc7e88f1dfce0000,
      0xef0cf3c3744295030000800400aa9d6baa4b6aa7915276e434e168000d2ee03a0fdfcfe455f762659b4d,
      0xaec3ba1caa65408515216e483ec000d2f9fa98f21a6132cee782f745d6e7063000080002652283ac5935,
      0x000800af839dc4f0861c8fa230546fd73eb30000800574248bf6fe98c47af093f2b91254f80008000883,
      0xd795de09400007ff576858f9d8370fae3d33ca8bc508e10000d2f2053bbec9e3049277c491324d9fce98,
      0xd2a4dcc60cfd851367000008001ecb24063df3520719df93e86905c080007fee54f2f52371119f714cb4,
      0x01ce1ee5531be80f653a9c372ffc7f000d2f09f41685d6606d16d943e2f3eb0f0ec0007fe471ab6b4ab0,
      0x6a60007fd157e49cce0b1f03cc6bfabbee485ed0000800de8b05e994b049f5af80d65a18fc06a0008001,
      0x04779682d3f780008002aea40fe5f4ae2c278f1079d0dedcdc0008026d277f70f0dc08b7621bec4ad785,
      0x3daf664d7004f5be988e0340008003373a4b30ff82803b322a687a258f97000d2fb482e70b64634d786f,
      0xff8b7c750b74fe086dbebce7a58afbf3c0007ff33363b3ad88a7d7eb502f8df8d4ca080008006b2b4ea0,
      0xd25f6800080018e4753e7f4ecf4da1361199d2ecd600008001432e3f6e876e14325e212664ebf6390007,
      0x8787617d2bf7427c0007fff9f3afcccf5761e58b644728d23294c000d2f452a8b9a4e2431bc989e68a32,
      0x3649df4c81fab2f5e52af046900007fee9e525c6382973d87d84a16f4f5a7700008005a8c69075e2ec04,
      0x007ff71728f07fcab0e027990a562bc49eac0008006571cd70286ab4d98f6e00d3c9f8d0a00080094c4d,
      0x0d6a6e5c4000d2f561032fe3c1d8f374ad34af977061ba0007ffea1610070ecb72a9987672c92d48b7c0,
      0x063c8d8603995274de80008000ae7b299d87614d5efb23bcf564f86400080041ced07fafcd6a1151c558,
      0x5d4f0e818a0d413189a52182d6de40007ff8025097aaa0051ca46369360c7c32e000080122512ac7d18b,
      0x760007ffc89288505803573f9256bdb48c1c98c0007ffd98c0ed6e50e309125e216fc0bbdf0d0008001e,
      0x8a04b2a92210800d2ef509f7f457d2284bef8c6c88843254800080036829f085cf442d691dd41c88c6df,
      0xa8d8689a53183fc1d7933f9007ff52557e3e26521e49d0870ae3a237c6c6007ffd8b0bb0f4be3ab490e5,
      0xfad5e732d29b1cd9c56c36e0cfb091b46007fea083174559d1a588341f6ed61bc760ce00800e60f47b72,
      0x4e140e00800148f5dc03c88013807076f0352a6d19a007fffd7d4121fbe07ad5d232aaea5f4ae97c007f,
      0x227777612c9285233180023f21f120ae0aa136de9d07eb3be4638007fff79e9bb0865433156d6cf3aeea,
      0x4b36f82fa48e807b83105a1b300080017509886514d6e8cf4e006e30d12ac4000d2f584279f4b9ceaad3,
      0x08010d1fbec71558d425f25aedc3c1648b70007fee61acf828b3a67b29d09150291b298e8008006f8ff8,
      0x98ef07950008001e099faed8e4a03b0551d9e9283cf5e00080016dfad02ab59393432a5b767a9f2ce300,
      0x2faf13a303b6ccb17c0007ffba85a4bc6ef16e18038d10011a2d5a30007ffe24cdfc97bb793645f69a50,
      0x982f71dc01137ed0cae2d95c12aad2080011c76293bde21b83aba13cb62d0ff971c87ffd0851de2ce84d,
      0x8000800498493bf61b7edcd753b27a9fc125b0000800280a7813176071b9f94de628047d662000d2f5c5,
      0x1b1d72124480007ffc5197295919474598e06660852253300007ff7ac0e4dc0c9a7d8868124e8adfb296,
      0xf2dfbabcaac3ac069d3c00008001b2b38ac7d3837cf0a1ebf33eb9b07000080018af3b75eaf669f49701,
      0xdce42e1cbe64d375afaab284a996084000800009ad6d98ac6670a1f7bf0ab844f4a60007ffd459578ab5,
      0x744f0007fff7e268675e060969e4395d7c6b066c748080012b778bf590dba2c26fcecccea5e68df107ff,
      0xbff70b68bedf920007fffc11b06e4aeb878827af64de6822304000d2f2ea9ac54de5f91b0747cbc8edd3,
      0x6eee7c183f50d293cf69a8100007ff5aa5fc45940bc475745605bf8cff63b00080031f699f7e80cab0e9,
      0x7ffe2f7b05621168b9fdd0f6f38d6e913400080037793696d9b2b366e9510287f12aa5000080050496e0,
      0xc7560cc00080003bff0034617606b539574bd1a9c03000080011d122f0779dc5a9323fae6c00e24ee000,
      0x64889fc19ca5d1db78807fff1e042fb49cde3846d782bf0573d657f9080010282c250ae9295d3cb521d0,
      0xf4e814a7db90a2878571a54b35a00080011ff12861347a244f9a0527483035924007fff1da7ae342bd3f,
      0x00000000000000000000000000000000000000000000000000000000000000000000000000000d2f5d62]
  | 9 => words [
      0xc81d5160008004079547103cf5efd62386e0b4f5a174000d2fc41d4e51dab512f2a45fc195a5825e0000,
      0x94d68a2c3a3ea256c000800ce155b108cd422fb66de05eafa02ba8000d2f6f313215df9ce63a396bda3e,
      0x971e452bfd5cbbda49010745d48000d2fa39a7f0f6fbe6110592c8a739e3a120000800af79714f994fab,
      0x0007ff775f364ed3e3c68fe8086de92380f9c0007fe4441abcb3aef1d36ee173af9077876c0007fe86d2,
      0xaef5f418300007ffe092238f98dd7ab957fa969b7e935d0000d2f139d5fa4d7248533594749cfc8b4634,
      0xd84077b1dfa3664a64cc00080151e63bacd929f71e9a4ca7fc5f959b40007ff73f63105131043daa8d0f,
      0xacd00a7ae9cee2e62b2737b58b2911000d2eb72c27f970aba00f14d8b19f2a0b9700007febb259c37ca8,
      0x44e0007ff4d5511b0a2fc8d4f1ad00d3272fd0580008006fd8a0c1c315cf73570f10656090b340007ffe,
      0xfbd09098accf2000800a6be8628238dab1fbdae0931ed1ba200008012004cbe7d3bf295352947c5a9f3a,
      0x066403cc848643829bcad640007ffbd6739a94396d4cc8f7ee024192aca2000d2f7b0863575f4484c693,
      0x00f18fed523ae576afea96abb04e4d1c800080048924efc8108988c5720c644de4d34c0007ffe220c447,
      0x232d14000800236646ae8bb565fcbe88a321f15d65e0007ffeb767aa0c0f0a81284e7959f7129a3a0008,
      0x4f42847b02f636000007ff9879d4cc62892250df091f092e67534000d2f4c6eadf6702931971a11083ba,
      0x563c171a52d5f5fec18e47c1ec00080125e414ff6f758e36a4c356784caed340007feda88f12b9044163,
      0x007fff6905bfe85ffbf4698a1734079425a80007ffa67b091dbb775a1575dcf16bed2d9d80007fd74dc3,
      0x0e6c49cdc000d2f8c0d6f5daad546052e8c0a64804da020007fffd616d1f4e2f6362956fcad3fb82fdc0,
      0x2bf12909ca1c567fd9c00080017f59d5a27bf40090ed7d473c9cc8940007ffbdf3d97abe5bd8b13a21f3,
      0xb8842f31c3d5a3759f8b0fd122a6c0008009bcf98970bcc5b55051a4d927032fd00007fe830a925d94fd,
      0xcc0008004acd4f6f632ff9d9a3f5fb71dd4a4800007fff4200ddbc493de51d3215dae2399ff800080056,
      0x0fb5c1f21334800d2f88c559fdbdeff7db951cfd1e746cf140008001d35cdbcba9122773d9eca70b1f20,
      0x371bc737e27cc19ed0e60790080038a78d645d6dd4df1c23605da4be2286008002b4e30ea71dec69a78f,
      0xff91faf2cfdaadc4e59740145fbd40206007ffd02190d86322ab8a43dbde013c265fce00800011cedbb6,
      0x82df8e007ffd359f0115924031c34cfefe5bfd4071a007ffe8b53eb937aa770160c86ffb7c7e3cbc007f,
      0x31333993ff988c07b17ffecbe827725615db642763b3954902b38008000cbba4533b20f39e1bb383d60b,
      0x2eb30fb3d9574226da19521d30007ffeccd25fb083f61cd1549a6369413620000d2f5b37846a73ac80f8,
      0x0801570f9ad7426b1fc9a49adf56064970f0007ff1feb69829bfda57ab0f5062dfd3110280080057a063,
      0xf92ded79000800361d591f2c0b29e0f0853fb9d15b326000800aaa8d9dd200745d30b0805879c5e29f00,
      0xd79f5c13df84ba98980008000de7dcd1c902602d6559beb20af34a300080022c04bbaf7bed0767b12273,
      0x9d467a4d6b1917fb47a64d6c8de6d207ffeb5f48c5245f8e4911f47504e81c4811c87fff8980dc9ddd76,
      0x40007fff18dc5e88bf3c8745adb4b29fdc4b700007ffd4c5172849b37e78825a83db72a64ca000d2f7b5,
      0xee4ba5221a400080074f50245b6df7bc5495f09329bd02d800080026401faa7baaffd56cfab0a73e7d09,
      0xb3c12f4d832518cfa75e80007ffd29f2d0a9d850ec9cb028f2129a38540007ffe934bdb221f62daa50c6,
      0x2e858057e1bc798292780de57900bfc00080012183de217903a142ce73fd819865b200080024cff6574b,
      0x85630007ffec06fec287b5f5941dea49a3a7fcc234807ffe0f37cd2ef24ad8640129b791ac97fff10800,
      0x14d8df8091a03a0007ffb872eef72008f70e69fc153d7727348000d2f86b4fc3491a9b9bf6d917fe599a,
      0x55cb1b1a63d8ff281b7eef8c000800ab9e615065d14fc81fc7b444ebd57cf0007ff47ac23380d9923b23,
      0x7ffcc375eafbffdff70e5bd67fb0f552080007ffb17a7753cfd0a08dc1e20004ae1112c0007fe6e58475,
      0x872f9600007fff491371f3f2432e581329ad4c5caff40007ffcfd4fc7a86dbbf19bac13ef7c6325da000,
      0x7940b168e7b4cd38b880800075f76f335c1a6b1852db8e0b26ce17f908002f8c936ce02c40cefb4dcda5,
      0xd0a8a7a070da6a913020b2f58920007fff14efc2023e1492a774178dbb3a2db64007fff8bf107ecde17d,
      0x00000000000000000000000000000000000000000000000000000000000000000000000000000d2f3bd5]
  | 10 => words [
      0x146dfd200080021f2bdd7a2fb3a32d1e5489d0d9e6b0000d2f1ab24a3ef3853117b1b4cdccd0be060000,
      0x2b87f63a04bdf95780007fec3f942fe6a7279ca80dad1de98a4db8000d2fa11951a43faf595b834439a9,
      0xe12dd951c724205b357a9c3f3ac000d2e8966598b3c37a71eb22fd6be5d815900007ff5e2daac13f7933,
      0x000800843cb16d11f7994964927270fc205b000080177a3fdb3280c0312812fb414199cb18000801cab1,
      0xb28eb82168000800c07e6f4730821348ec2257815feb6e0000d2fb9f124f2b49e5048beb1b46547f9ee8,
      0xf99b8bd0e1a0c567c0980007fefe604643fc26620f0c2762fcc27e7b800080147b184aa0c7d8258ecd22,
      0x9835bd938637e1cdb4cd874f103e1b000d3041c9ab2c151622d3136609339fced2c000802ded1747d0ab,
      0xb2e000802648e438a19532fcd24938865304ce580007ff10b85fda70b709381035cd1809eb4160007ffc,
      0x30a49763227cc0007ffae94ae77a54cfe3f6138f600593a91c0007ffdefdb55b99cb19a5924b0df008c2,
      0x6b2dd75870818bc69957dfc0008002df2e459b8649c8448de6ed22481235000d2f83ba03c985a5427c7a,
      0xfefd14d4881367796e6eace83940b776c000800daa2628426725a09214a246250de9c00007ffa6f3c976,
      0xe46b400007ffb5d15bef85efedaadce8b035e929dcc00080045205ecc88dc92ead72016c6294a48b0007,
      0x76bc946ee7a71fcc00080017c7b3c781091d68454a2496b61735c000d2f6d01a24737a99bdc4d18d8cb7,
      0x17c579fc0d03691ecf66ef1ec8000800847524179c2679d0c63525975d05a980007fff8f9a9be54a6314,
      0x0080041a385cb396e164148ae6b190f26ac40007ff6144a22defa69339041a63e67f3c32e0007ff37a04,
      0x4a68ed5c4000d2f918a02892829dacc388e6d6f093a2ba0007ffe252f597133cc6fca587770df9e9eb40,
      0x8c8314de9936f799fe80007ffd6cc06085193f927597ce18e45befa400080002f5fb785016711a7646a7,
      0x5dc95b845f0abac41831abea0da940007ffbe08a1198b1553934308323fa554578000800b8dc74b2986c,
      0xa20007ffac46428173fb9e63f4cc097fe9561d40008008a5c52352288362214eb5a3c1862f230007ff3a,
      0x5d208fa50f50800d2f776348a39452eaf8af8d6fdebef5db00007fff1365e362ea1eead277217350e4a6,
      0x8d11aec4babc50005e0f47900800812d0ecc15a5bd9b21f07df48dc715460080019d8e45fbb7368f6db9,
      0x02f44cd3cc3daab094ff7f496cf399bc6008019fe797d69316579ebae736337f6eface007ff642ac8774,
      0xc7388e008003283859a2fd0daa0e4a5dc4db502911a00800740135fd6dd13464dbd48964baaf277c0080,
      0x22f341ebb9759e4c31800057f7817e4178bbd863b1e5329816ab8008000c1c7379aacbcc6f8f5e3596fe,
      0xeace324d7a22fa531d61936e30007ffcda31a25014e532322d138a6c616e54000d2f66e195fec8ec9226,
      0x07ff343a4a08e65a3601e275f71f270f48700080173e8e3fcfcf6c288eecdc4fac5e184e8007ff4338fb,
      0xa24b4b450007ff7bc2120a4bc0cbb80f58c28c6159b4e0007ff2c73bfa196f4329a4b032f6e7bafd8300,
      0x167b9f214763275a14000800637ea33ef34f9f92deef11236c3c4530007ffc73e755df14b69f19c02630,
      0xa15bafe5b654e0755965dee7e85ad20800319610dd3b9ea6b3d312e3834af0a231c8800751fb3a5da2de,
      0x00007ffc8ec69a1af4b2ed252ff8b783a9cd280008001fddb166f279fc99eaf4c8db4153452000d2ee61,
      0xf3bb3e8b6700007ff8177fa7b5630d9488c75f794a5262500008009b8c0862c68645ea2013896bc126ee,
      0x5714d79f85cf82c1e6fa000080014e42899fb4d611f08161eb5994b8600008001cc73951cd6196fbb2ff,
      0xbefafd13af61180f1d4e351394d0ef40007ffc5911b6a704bad5142e4d15b56e53c60007fff4c4df24f3,
      0xe8e70007fffebd3408021e050bc6ba7d6ac7c4e9f4808000f0614b348ee5c29080f7d41d233651f107ff,
      0xfb5eba14cc6a2200080038a362456a6ca2b7cc7eb06a8162d6c000d2f47ceac8e67582ff557a4b5f617f,
      0xe4c3d9cb071e3d42dbf38d6000080041e6816c81cf31a5cdde0c48b484d6b000800141957d42152cb1f2,
      0x8003cce4c64409bffe69005c62304b695c0007fff8ec84970b3c4ce05576039cff5cef00007ff87904d9,
      0x4e01e2c0008003e12d4dcbceb31f093b49b7f348fcf0000800562f241bc36c7cde2b5a72eb2ab1cb6000,
      0x8d0712772fe96a1878808001f1830d7f21cc571914624dfd6ef88ff907ff8ce3d4dbe2bdc9ba07ce737e,
      0x9d476616d1f095d96552c5235f20008001768d45e23ff66e06df44fcbbc1ce024008001fcc4fc1303f31,
      0x00000000000000000000000000000000000000000000000000000000000000000000000000000d2f889e]
  | 11 => words [
      0x3baa10800080014349988c1ebb887a1ad4808dfb0a04000d2f8a3b300775d0166a5f3b32746a1e278000,
      0x527757caaade8a1120008004fbd2d24f6fa93e09ac91f72b06d6e4000d2fad9ec6555dd9b5bd28ede0c3,
      0xff120704f9acf24822b37f1e6b8000d3064a510f86cbdd9996b605d5904981ea0007ffdba15744820e8f,
      0x0007ffbc0014ec55456af72032c1b9f5471940008004a3e03066b169e96531cf35cda0469a0007ff93d2,
      0x84fc7ffebc0007fff754d97e0304e1274f8546ce97aa296000d2ef90db3c75cbaad6c887276756a823ba,
      0x36ae885839de5911a6e20007ff7a0fbd13893481355f04bc39994ec3000080062b79b6f0bc2185ae7212,
      0x4846aee6f498a768899ba699b30c41000d2effc1d70f93d4953ce47825ed0966be000080063ae7b8829d,
      0x4fe000800a8859e1c63e30b5c53a3320f05e784a0007fff1cc49c3fcc68392d033f96dd600ffa0008005,
      0x1c57ce850f09e0007ffddb02b2d3fb195601706b74773efd100007fca02fc0de6d65885e1c7f9860621d,
      0x5e2f56d72926414629fe2f80007ff997e34e6a829528fc47e8cc54a3ad7a000d2da56d07a613ee10ab70,
      0x004eb84bdb67ffac87e50458a2180d2de0007feb63e4fc4a2cbb344b356b40a37b5e380008002ae1f926,
      0x5aa19a0007ffeb708b2ae2234490c4ebfa73ae3bc860007ffbb4b6cd233ed8d22b1cddb49b952a020008,
      0x5224c3689ea796040008009dad7e118549c551c18ffba89fa89e8000d2f6a3627d627e187c5df0d050d5,
      0x2ffae3200b0dc76fcf55bd96860007fea2905ce5fbe8b9fa85d9e72c497d45a0008013597e3aa73d760b,
      0x00800327294ad2a4783412cb2e08308f83c800080134c60beffc7bb3aac17b7e9ecc1415000080454417,
      0xfcbc6d7d8000d2ed9395150974deb3d74ea5b58337b7c80008005b39101bdd06df0a1e317f44b0fa0fe0,
      0xafa64519fc26504b47600080000cd8bd60b3fa81df8e7e0da84c4d360007ffef29e0073f55d5a858fd9e,
      0x9448bbcc37bc0d295d015a04757d20007ff6b5e98ce4f8b99a621d8cf4e2de19fc0008005ee913b77e17,
      0x64000800cf0e3081284b3fd9f81e316e2ccf63a0007ff93879bab42655bea788be8788a6acc2000800be,
      0x92540074d97c800d2f6dc3c1b6a09a6aacb24b686446ee3cc0007ff8861b3b04a2a2da2d2f8a93d3c8d6,
      0xcee320c190cb81ec7a1bf590080022cefd9a6ccfda8a709545ac9ca16ec60080027dbfca31b460af921d,
      0x040fa59232e5fac02ed7f793fd205e1860080042da7a119aefbce41d2da648475f9cae007ffe56935097,
      0x035a6e007ffe378f40b53fddd2c6cda83c34e8f2dfa007ff645a74d134a7686ffd2138091254237c0080,
      0x7e1c9b78fa3b6930b17ffa6075284ff2261e8a13f7cba05d96dd8007ff9367abd8c72ea73c824234cb08,
      0x01c8876f3a6bcbecd1672517500080048a7f8e07ce7973d4c40faf373d359e000d2f5b957c8af69349ce,
      0x07fe7fadddc628d8f92e801e7dd7413db11000800e142afbded1fa8bee51c40a561f60fc8008001ad6b1,
      0xdaa33bfd00080054d623980854977211b4e41450bd964000800ce65833ebe1368c96c7682fb1d296fd00,
      0x5034c512b2bccd2d620007ff4027185d72fc8157d0d4bdb771a5c9d0008007a3cfcb59dd5d8f568bcb30,
      0xe8edfadcece0e8db5afbc3770e24d207ffb36dfd59ab275a70e639ee526dc76751c87ff6a8902fe7ec3a,
      0xa00080014f0b6ded619234965a1bdd4fbf0af00007ffc12f0a748e8116d553900e20bb83a58000d2fc92,
      0x750f3b51ca20008002e1a13958fc73643ed218f54c696e3a0007ff033cea5b1ce2f48d05a5b1e77f635f,
      0x72cecd5f45e3a0e09dc7200080026e6cd6af63b4eddbe2983a61fef5ea0007fffdd25ed82acf249f9f18,
      0x6baef4e77442532af206274cb3534e400080080b8333ad28a650d2d51af48a0583620007ffbddaaebb14,
      0x3faf000800656ddf54df4f3fbca39d989342ec543480800051ca57731b3fe324deef9184f755c9f10800,
      0xee1fac03d44edc0008003440e7135d4e7ba33c55346a29237f6000d2f0a1bae61b83d3d30b5fa3da18a7,
      0xf5833bbef430d407ff4e21580007ff5e1e2831b9b925cd50134a5d302447f000800b7b46d3b8f8379235,
      0x8000b81b1a31cd1c32598c0d286f0e908c0008003126e18dda4a9f1a9d304427d6dd8be000802c6a5be0,
      0x74cafb20007ff9ea4789a23599767d3d3ba8421f26c40007ff7639b9c35f31122e4c351ddbcc25b22000,
      0x38338f92df5a5accd8807ff9b68fd872488f7c97f00c93738a0e07f908005d416bd00f87893235d166a0,
      0x50b63f94064b6544bc303bbe2d20007ffdd7c7231594aa34111b6a06ae52fb1a4007ffb04417879933f3,
      0x00000000000000000000000000000000000000000000000000000000000000000000000000000d2f24ca]
  | _ => 0

private def rem3 : ℕ → ℕ
  | 12 => words [
      0x714f27a0007ffa04dcb28224a2c2ac426e060a7a0768000d2f4acd679b1d08abfd0321018e17a08c8000,
      0xeea1354f1158a28480008002485e85befd5b0756b34bb221e8f898000d2e675c9dec396283f4db6964b0,
      0xf1082027c9d11b336f439a5b69c000d2e35da39cde7bc22a41f02aeeaac68f980008003be6156caae3b6,
      0x0007fff01c2b078bc570835a0c94193e7d1600007fee2acbc697aa95e7a93072d184b890b80007ffc63c,
      0x656b07d6700007ff31bbe976abc93fa5c50d16a435e0ad8000d2fc86c363b43d2598aa4dbfef8cf70ae0,
      0x44a921587bfb2e58fc78000800b320b506fe0df520b927b7b5d1625a80007fea9cb1fb1e6ab92b7886d6,
      0xcfd31667d92af1dc51962ce18e3bf7000d2f9ec21c66367ee74c56f1c60920b5f5c0007fd98996c65f6f,
      0xe160007fe00cd82583ebbc6738a96f293ac3a3480008006c6e15aa79b7a0a0cb295409e05fd620007ffa,
      0x38e0139de1d100008000080dd9bbe054229021cedb8bd5f61c000802fc1197e960295273e54f223dede1,
      0x7c0568dc0fc0e8d6c5ba9440008008446512c1152fe18bfe8c4aa895d24b000d31b7c35d3fa8c410acfa,
      0x00394d4e216458c25da03172777ee26dc000800c1d56d7521bae2137e002811c2a95300008003364b444,
      0x9f4a6800080072d5643828b807d6f1f5b8b769dc0900008000f609f4c31975fd80c1e1c5371c29450008,
      0xa0558fd5cf387a940007ff66c949ff3796b43d854f23c1b566844000d2f08e8a60d9331badd020b50eb1,
      0x42234a6f2e57f35b425d87e6e8000800dbd3c717d94b90beb6b3d993d97bf480007ff0944c176746ce74,
      0x007ff724c62e40e0ed7e40263863bbe59d6c0007fefc09d80399c3b6d93c79f832257d2ca0007fc4f0c9,
      0x02ef0b19c000d2f7044232ec33f2b1f58b8a4b7b45f38a0007ff86707f5b05e93747088888128a3e9c40,
      0x083a78e0fb1e2c65fa00008000edf8ebdbd04e5889a1ef3df603380400080026f581e25bc9b42fec04bd,
      0x173442cd0bcd9d9edd2189ea4df64000800e14a985bb4fcc05ad74141a785091180007ff3fb38cb3c08e,
      0x7e0007fed0b447a8cfc35832b3a79f21a5a267c0008002cd524c5a1f0db33272163b06ec66710007ff98,
      0xdadf69a25b80800d2ed5d0de03953ef12265a4fa82a5ec0d8000800a7c7c1d00d419ee3791e34b4a9084,
      0xc909497740e2fabad769979007ff2636db5aaf18bdb06681aaf835d84946007ff6a0287f445d63cb473b,
      0xf890c08f18cab79c1ff3c0b1f3007b046007fe49cb77ca53b3bb28453bcc8a01a059ce008004c64de496,
      0x7a260e007fffe89817733f9be1dcc07c5ab80b0fb9a00800850ed17dbce1f0db5591627f3a951cfc007f,
      0x98a2fae243f38df5318009800dc1a52bbb4af906e2bb1159f623800800b2bb7b2b57a31849245b7677db,
      0x2f66122aefe968421702645830007ff9851cf3aa49219da83c29be0c41197c000d2f31bff5324abc1a18,
      0x0801614ecc3ce317b2cd5489ea6f681713f0007fe1b106eda178e7b54e18f08881e9f15e800800204ebc,
      0xfefe670500080013be7b4218e3df2e09da9eb900486360007ff44de858f38f706714bc6206bf8bbcb300,
      0x1602778eb141f5e06c000800b928fa7b375ac9d33cd81d892b468bb0007ff5b7f11c3ba6ee49a5f835ec,
      0xd82aed0b8e431fd3dbb6c95ebc82d2080052676d7ece95da3e139c6811fad870f1c88009d8e1ce1b4513,
      0x000080031bc8dba2f9eced95257390154754380008004f3bb6c365a2e2a25d384a27e43560a000d2f6c4,
      0x3dc84beef8000080014756a1a181c8864129f436cedc8d60000800b90160c0e11cf828650d40c341133a,
      0x98202cd9550feb31dbd000007ffb6695bc01009d697a52cdd41b35a2000007ffeeea17389282a735326b,
      0xa2091876881668084df263adf6c4b540007ff681063dae55be5f832c3092b050dba60008007455400f63,
      0xd4370007ff64d268ed051bae7f121bafb4297089f48080008cb5f60d0ce09c142461f699e4b655f107ff,
      0xd21ef5ca952b520007ff78e07022b1f7a9e0b078022acb095fc000d2ff4ea41f2829e7561a864cfcbd35,
      0x259b4e5db6cfe6ca798fb2b00008003d7f29dc9a0f264400c142e98ae8a630007ff2626f9dcaec65e3f6,
      0x7ffbcdf5918bc634e56aa838f335f348ec0007fffd8dbbcfd57b4c6d150165ebd4fc0780007fd74b65df,
      0x97624ac00080059f0e97788b733fdf5bda16912646980008009b13532765464f55925a8e3654b5d36000,
      0x22a566a400584d6af8808007806af4f120fe0324f6b2738171fd47f907ffe2a5f9dd6f9b91eb8bff476d,
      0x9ddd034f419449fa7a906ca74aa0008002ca5d9d87e7ca4d0a9ed0a8471903ea400800696d0fd709d6b0,
      0x00000000000000000000000000000000000000000000000000000000000000000000000000000d2fa624]
  | 13 => words [
      0x546553e00080042052ac4f344ca00a1c41f1f89321b0000d2f1b67b552b5adf8111692fca3573f6fc000,
      0x8676ee3b8edff1ee800080034d726b22fdae2fbf0169b5d1de7b04000d30231875c317407da34c65929c,
      0xdaac2b5c628d2c31946a8195c78000d30517f53a7d7e2a4d17e8e614e0b9d1940008003dbd1a5bf8bcc4,
      0x00080009efad137e8dbe9a6f29fa912bdcb3000080073acde4dc3a7c9774856f6ab64173ec0007ffad2f,
      0x9bac668890000800c70b410858b3a1d65c3faa9b3da82a4000d2ed292af1bb1ec16eee5f1c1d4cd216a4,
      0x3946617851f091f5e26c0007ffec66c2bd7ca3ab8072954f738777170000800ce224bfc8404053bc53c7,
      0xf9503cb58a908c9d2f9506d30d5d35000d2f01fe469908cc40a771d0af89c1de4000008015cd5b9b9fe6,
      0x6fa000800bcf3808ffe49ca107f27be692b072a00007ffe2eb7ec066b933b041e3f62302ad0f00008004,
      0xff6d5694be59e000800261112e40fef4e5a456b8c82d349cc80007ff2ada8c9212648bcfd10aa02561e8,
      0x73b75906e3be1ac2515aef00007ffe26a5605909bd25c37aae1245b97ee6000d2dfcef7cd3e15732bff5,
      0xffece814bb5a491e7787d6e61f59833380007ffed593252a168e8da1d1d5035691fed40007fff0d8c03a,
      0x0b264c0007ffabd2733de9b442136a74c347f6885f600080012e5890434c14087451a792f254eef60007,
      0x8f3cfe72751b0dac0008003a73b669f3ba9cebb7c845c079ff3e8000d2f9a8d39c00d43a06052b3c3e12,
      0x2102944bc8afa860c9f94d59500007ffd6d3b1f4e1c7f3fd39933da813f1c8c00080055b19c7d08f0b80,
      0x0080060bede9f8e423a50695a31425683a2800080068e83505036ffba98583e94018d99100008013f404,
      0xe1fd14c3c000d2f8aa2ebe9c400d45103b619247618ce20008004fca48b232360880fd385772f43c9380,
      0xe4cb778e36af617f0640007ffdd2f42e057ff269b49479857f6701ec0007ffcfb253803c5099c261a00b,
      0x5d45fe05851949bd461dbaa2dc4e00007ff8d677e5638e7173ef16b67eb47615180008004cf883a0e3df,
      0x7c000800b1b5fab2bc58516ab1fdd7cf1fcc9dc0007ffe32a5cc589458935496062629ac673000080004,
      0x545d1525cd98800d2fc53920cc9ac43e6bb004688beed73a00007ffa0f8517eb833d486be0b0c98dbf02,
      0x68ee0e026f6b975d7eec1f900800b379ccde45d66d2c5392e95cfa67a00600800842f42227d62fa50071,
      0x048bc62d92ae5aef33a9b219cad7bd00600800f48ab1a4f1867205c15936ed516c8cce0080021feefd18,
      0xdd204e008001d4fed591eccf671568be84582d5bd5a007ffd5e0347c87e170e8899ed5e78f22d53c0080,
      0x1c8a19530911fe99b17ff8860e4f2a5e20c45fe5d383454ca9c78007ff8fcb2f26fb263c0fb2529b0b27,
      0xecb43544e893e04563c69f90300080074bfd56ff3b745a6af7fb39fb38e00c000d2f979ada2cf52afa8b,
      0x07ffd4e0ecfc7846534908cf270636dfeeb000800e215a3e69e12a2a6e61226bdfafab5280080015e337,
      0x6b700e910007ffcf52b81dea542499cbba8ec0f2fb4ca0008003db600e11a3fc204f89058f4539ae7300,
      0xbc09701158bc3437240007ff9a5e1d4fed2f91b71465425db99a01300080063d503f5075d7f31d4011cf,
      0xd0efca09c6bc512cb1cd105c0d3ed207ffd96647c5fce8b2806bd6acc92edebe11c87ff9b4aad86910c3,
      0xc0007ffd35abcc465e98a18694f2654456dc7c0007ffd7340484e0074614d4d368c5a44811a000d2f16c,
      0xe01da2fc88c0007fff73b382fec5550b67aecf62cfb1845c0007ffc33fa4eaaa6c3873fb42c4945a161f,
      0x92b0ea5ba7af8e00eb990000800332374abdb92ae52fadd63f9e84df800007fff1f4ffdd081c3645f88f,
      0x214084c875fb100035e1324413fe3000008004ca62a623d3d82d2c2ec11650fddade0007ffb8b1fc6080,
      0x8703000800600fa606f47a1dbc23987b1c41ca2234807ffe47ab87c13474e7f042751c31e95e87f10800,
      0xb2390f8b8730b6000800815b4cd7b1ad1bcff68eec4c4fa55b0000d2ef43de8816128c52b3ade271ee6e,
      0xe9faacae0380d44c903fcd0c0008002365cfa1aa0dc3f1d1d25f4e678edf700080090f3c3b3112218da7,
      0x8003641653f7da38cf5294e595e64ecf740007ffc2012130108045cae3ed3c20427ac900008010e27185,
      0x5d317d00007ffc693b01675e1e87b3b5170a5f762fcc0007ffaa0962e5d5fa9fb4690498b005077ca000,
      0x488663a409934431f8807ffc22418238899e7f7499f19ab021d093f907fff8ba305697ff17c2525f1ad7,
      0x495b0ff6ee31f37387571b54c1e0007ffdd796ebae7f2fe36f2c5d9cd662680e4007ffbb1a0dd259bb6f,
      0x00000000000000000000000000000000000000000000000000000000000000000000000000000d2f1020]
  | 14 => words [
      0xdea4cea0007ffecb6903947ac1e9550ee6632fc609f8000d2f6c48ef95b616e30c0cc56d97d5fa1e0000,
      0x5b3e0c757f963aec00007ffe08c4ffc512168fbe542b3f88f01380000d2f1fbb290f838de9422951ebe5,
      0x7bbd6d1bade728f042a11be90bc000d2f0e04a04a085d30c244b7f8dbe9656500007ffdffdea6a73199d,
      0x00080005abf1a416ed747886dfe8fc3d0a9580007fff64ffb14f2737c07d802868d8b5084800080036fe,
      0xcdc6fcef180007ffd254c366b482fec0810d4b935323cc8000d2fa5a1f62d5c779515e218bc55ee65e18,
      0x80676a117f9fb75107d80007fff3d22bd0f169b56710efc79383e19380007ffde2fa5a5be2ba29370c35,
      0x76b9f1a375ebec1e1aa72371b782f3000d2f7eb19d17d619cfc5c32aac387167a240007ffcc27007f31f,
      0x4660007ffef678923a5d5898b8f090f0d05affa80007fffc3386426f2563c0a1bb30454b03e3e0007ffe,
      0x4eeae971cf7d40007fff38a1290165302ee7fab9f5f0a29f640008000bb95b34cff9f35249be16d58d0a,
      0xa69386a92291588fa473fec0007ffefc7d2bb2aa72734e0e5f8656292ea1000d2f8e42461673e85cea15,
      0xffea2292fbb1ba65e30cc0c6c3f1edfb40007ffe8d3dae62ae3f69830308c80b99c3f00007fff0879155,
      0x938f28000800100da6f825129fc4c923da49d07dc3c0007fffb1d277f98d3d5fddb58b61421cd0c70007,
      0xac27c3f0a04ae68c0007fff5fd40feda67128b9488a02d41ae25c000d2f4c7c03a619e1528d0dee38cc5,
      0xcfa4e6c306fdf57de51947ab480007fff47cc069326177499583a5e0b73dbf80007fff52c21ed13270f9,
      0x007ffec9dee6df3a559852bd1057c7aa272c0007fff6135a950de6805399a961aef865f7e0007ffe500e,
      0xe50eddc5c000d2f4980783bf30f9afb9580bf04d1c629a0007fff4d125867a1e41e702ac246a0db88940,
      0xdc610bc5c352a3d44d8000800189fb4f03734ee9d2c202b429351f840008001b7dbe777648963e41d8b2,
      0x4a0c1a7814ae78a97ad3b73ad1e5c000800209d2e3b3d681f11a0793b3d89f5ff0000800078b185a2f15,
      0xea0007ffe3bf0b53e3627b06af00b7f93ab15e40008000875d70c48a1b73ecc5dfa89d1497cf00080010,
      0xf72d5c44b6a8800d2f4217d3e7b6097aa2f123cfec14819f00008001246de816d76b9ab9009f85a011d8,
      0xda910b96e9becf4fee146f9007ffd466e59ac688662c8cb4068a804a8046007ffe014c0ab70c56c26031,
      0xffc72adcdff575d528b8eaef55c4c4346007ffda2cceddd91edbfd09a7f241fe74eace007ffed0e00e3c,
      0x34d60e007fff10c9b2515f51a353d9396cd2a1b8f1a007fffdf7804b3eb96063f0a06e5263da3a7c007f,
      0xb2bd20782f5f871e3180020c7542cb295af5cf319409e63fd633800800129f772c1500acda4d7268f720,
      0xb2c4943f7ce01340e386019030007ffde058797beb43cd894ae2332aa08a5c000d2f4a56743fea354804,
      0x07ffec722306307281687ef36cc0ab0d57f0007ffdd762cadc66f6b962efc211e1bcf5568007fff08157,
      0x6e5151450008000a1508944d2e145dc8347bdb12d12fe00080007c48e1de788d256f545d1b7491d22b00,
      0xb93fae5a2a99718e5400080010ce5823cebd7ceec4f6a8a95c6d8730007fff072f113a2d6e438aac1693,
      0x61a290a7d8d52c077abc7c67243ad20800048e49770035931ace847b441c9800b1c88000f4fe6c2a7eaf,
      0x80008000500119e641995a096a7efd4d12d9c8000800034a8c977594127892cdcf7c347d82a000d2f66f,
      0xba8c26358400007fff6963fed4294ace8e33d493628130580007ffff7247459529d788e0dc60325a3249,
      0x13a73e8add4bb1c51ab680007fff78980a59a6aa56a10de0ee1ed24f080008000ce99cd1e1ccf98911b8,
      0xfb3340f53edb679f3c2c947d04384740007fff878017ff939df92e662c8152b2769e000800093d6aab5b,
      0x7e570007fff014df5298601a9d9269a948bbf8e0748080007fc35cf6e72631ddc78f119762d649f107ff,
      0x0c7bbec3e1ef1a0007ffe0f10c945007ec8e3fc0a4a9b76d0ec000d2f6836891bf25d6a0ea4bf4a6b2aa,
      0x431fa525efdf569e1ceabbc00007ffebf69d49b66320f1381b3c5da29922b0007ffe198ba245a812de9a,
      0x7fff2a785f03c91f071e78969d0b9257c40008001c1d72b458eea27b71e0b8d101b00600007ffd64cb03,
      0x9e87cd40008000ac9b1c55bcd7f01bd1cb1ce168c2480008000dd190d27dd91bfb18983640daa24a6000,
      0x11a7a7752ab5a947f8808000b467d9ac5421cbff42c5011a1ca4f7f90800040ebaf7a84b5d3dc9fd556a,
      0xf59248770e094403c4c922a94a2000800081d25e921659fc4af7999c975b60ba4008000acd85ce1992d0,
      0x00000000000000000000000000000000000000000000000000000000000000000000000000000d2f6a05]
  | _ => 0

private def rem (k : ℕ) : Table := triangle 148 <|
  if k < 4 then rem0 k else
  if k < 8 then rem1 k else
  if k < 12 then rem2 k else
  rem3 k

private def tree : BernsteinTree 14 13 := .leaf fun _ => ident

-- Compare the two degree-14 expansions at fifteen integer nodes for all 13 rows.
set_option maxHeartbeats 8000000 in
-- The packed rows carry all columns through both polynomial evaluations.
private theorem conversion : checkConversion 14 13 coeff controls = true := by
  apply conversion_sound
  decide +kernel

-- Verify the exact products of the degree-seven and degree-six factors.
set_option maxHeartbeats 8000000 in
-- The coefficient bounds and packed products cover all entries of both factors.
private theorem squares :
    checkSquares 13 6 controls rem facX facY 2312568950566875000000000000000 = true := by
  apply squares_sound
  decide +kernel

-- Test all fifteen controls of the remainder on a single leaf.
set_option maxHeartbeats 8000000 in
-- The kernel checks symmetry and every row sum of every control.
private theorem pass : checkBernsteinTree tree rem = true := by
  apply leaf_sound
  decide +kernel

-- Compute both off-diagonal blocks and the charge plus the quadratic form.
set_option maxHeartbeats 4000000 in
-- This includes a degree-six product and a sum over the nine source coordinates.
private theorem blocks : checkBlocks 4 rows charge cross bottom denom = true := by
  decide +kernel

private theorem positive (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (mega9Interior finalHigh s).PosDef :=
  outer_posDef (b := 231256895056687500000000000) (q := denom)
    (r := 2312568950566875000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    blocks conversion squares pass hs (rows_eq s) (charge_eq s)

end Inside

namespace Outside

private def denom : ℤ := 3003000000000000000000000000

private def rows : ℕ → Table
  | 0 => Degree8.readTable [
      [],
      [],
      [],
      [],
      [100000000],
      [0, 100000000],
      [0, 0, 100000000],
      [0, 0, 0, 100000000],
      [0, 0, 0, 0, 100000000]]
  | _ => fun _ _ => 0

private def charge : ℕ → Table
  | 0 => Degree8.readTable [
      [10720423965321192045924000000, -540706245486241767933000000, -39955232338620116918400000,
       56594546526367665335520000, 2484445398755638718400000],
      [-540706245486241767933000000],
      [-39955232338620116918400000],
      [56594546526367665335520000],
      [2484445398755638718400000]]
  | 1 => Degree8.readTable [
      [-537682085674886802249600000, 70158826359911614525200000, 14377086868103909509560000,
       -10049521664166663887208000, 17501889076764557905440000],
      [70158826359911614525200000],
      [14377086868103909509560000],
      [-10049521664166663887208000],
      [17501889076764557905440000]]
  | 2 => Degree8.readTable [
      [205800938654110848048000000, 36029935306432081014000000, -9462869459315641168800000,
       1466505210733483961040000, 4968890797511277436800000],
      [36029935306432081014000000],
      [-9462869459315641168800000],
      [1466505210733483961040000],
      [4968890797511277436800000]]
  | 3 => Degree8.readTable [
      [-41160187730822169609600000, -7205987061286416202800000, 1892573891863128233760000,
       -293301042146696792208000, -993778159502255487360000],
      [-7205987061286416202800000],
      [1892573891863128233760000],
      [-293301042146696792208000],
      [-993778159502255487360000]]
  | _ => fun _ _ => 0

-- Expand the exterior border, including its last exchange coordinate.
set_option maxHeartbeats 1000000 in
-- The simultaneous entrywise simplification shares the rational calculations.
private theorem charge_eq (s : ℝ) :
    short 5 5 charge denom s = mega9KE finalHigh (2 * s) := by
  rw [← Matrix.ext_iff]
  simp [Fin.forall_fin_succ, short, cubic, charge, denom, Degree8.readTable, mega9KE, mega9Border]
  norm_num [mega9F, finalHigh, finalHighScalars]
  ring_nf
  simp only [and_self]

-- Identify the nine rows of the map in the cubic Chebyshev basis.
set_option maxHeartbeats 1000000 in
-- Expand all nine rows at once to share reductions of the zero entries.
private theorem rows_eq (s : ℝ) : short 9 5 rows rowDen s = mega9WE := by
  rw [← Matrix.ext_iff]
  simp only [Fin.forall_fin_succ]
  norm_num [short, cubic, rows, rowDen, Degree8.readTable, mega9WE]

private def cross : ℕ → Table
  | 0 => Degree8.readTable [
      [-151715607330762274800000000, -126490213102677824400000000, -2578993695215457019500000,
       9236269326985589889000000, -307544788222553902020000000],
      [-103668015703376484360000000, -84827696390183340594000000, 4968232923112535076000000,
       5148267730381529453700000, -46227438094754215299000000],
      [-9574011308749129242000000, -2844946220345113384500000, -556007436723261322800000,
       309014555292151338630000, 3466022254911646329900000],
      [9030587327333993421000000, 5495794020471066312000000, 196028237038677083040000,
       -1012491739999887267120000, 5917937179993655817000000],
      [1946924065259670396900000000, 646465960311411240000000000, 1899665113198887434400000,
       -42119491897270223436000000, -33539624905448945283000000],
      [646465960311411240000000000, 1301491175659449875100000000, -71404020083179641858000000,
       7992435570308968779000000, 109238989220145474690000000],
      [1899665113198887434400000, -71404020083179641858000000, 928052538869418242280000000,
       -5599672528549708108500000, 2696042117813500255800000],
      [-42119491897270223436000000, 7992435570308968779000000, -5599672528549708108500000,
       900868265423383857600000000, 2287645412957103599400000],
      [-33539624905448945283000000, 109238989220145474690000000, 2696042117813500255800000,
       2287645412957103599400000, 1043828332874215788900000000]]
  | _ => fun _ _ => 0

private def bottom : ℕ → Table
  | 0 => Degree8.readTable [
      [2094270035260354575624000000, 659206091964822218817000000, -3725405485699579682000000,
       -40697233583642042887480000, -32168905807151048835900000],
      [659206091964822218817000000, 1302749948162901110873000000, -71340688098419271532000000,
       7907456082709734671120000, 109532072981599617208860000],
      [-3725405485699579682000000, -71340688098419271532000000, 928179116689507456774000000,
       -5654858520632801379900000, 2785886841738703620918000],
      [-40697233583642042887480000, 7907456082709734671120000, -5654858520632801379900000,
       900923901559204772689440000, 2264976458856427594278000],
      [-32168905807151048835900000, 109532072981599617208860000, 2785886841738703620918000,
       2264976458856427594278000, 1044065224527867619857780000]]
  | 1 => Degree8.readTable [
      [-537682085674886802249600000, 70158826359911614525200000, 14377086868103909509560000,
       -10049521664166663887208000, 17501889076764557905440000],
      [70158826359911614525200000],
      [14377086868103909509560000],
      [-10049521664166663887208000],
      [17501889076764557905440000]]
  | 2 => Degree8.readTable [
      [205800938654110848048000000, 36029935306432081014000000, -9462869459315641168800000,
       1466505210733483961040000, 4968890797511277436800000],
      [36029935306432081014000000],
      [-9462869459315641168800000],
      [1466505210733483961040000],
      [4968890797511277436800000]]
  | 3 => Degree8.readTable [
      [-41160187730822169609600000, -7205987061286416202800000, 1892573891863128233760000,
       -293301042146696792208000, -993778159502255487360000],
      [-7205987061286416202800000],
      [1892573891863128233760000],
      [-293301042146696792208000],
      [-993778159502255487360000]]
  | _ => fun _ _ => 0

private def coeff := surround 3003 cross bottom

private def controls0 : ℕ → ℕ
  | 0 => words [
      0x893f8c75042046d1e7a756a94ea484cdd24801d79e2ab08b479093d967c20070e22c7ffaf6ef3cd8d570,
      0x6668f6395ab8eb96d1218823439d01385c325e2799c181fbd1364da3ac947e87401560800d948fa12d13,
      0x89104a082b4fcccb2ec594b84801cb01fa367b7a1c745e24c089d7e0818b77bb7600ec68254777542007,
      0x1f84d480966803a482001039694a6a55f8597e2e807fddc4d0bac25adb4a4c74b01ff969cf5200c88ce7,
      0x4841ffc598740df70ca7c757d7247fe5ccf45db7be76fbe23985a046b9ac32bd65ebd24e875287feb0c7,
      0xf0fb8a9c87fdf080875fa91229c3b04af7fa822001621df88fcc33f83f537dc7ffaf6b66d887b0749347,
      0x7fffbcd6a701c3c5c2331bfc1ffef1ab39a4c3dac943742287ffe18845ab4e7cb28c08be9a0433fbab5a,
      0x90a1b306a81ffc4c0940d5278baad6416e0800500d191ab74fd7e9d40429ffe6d4b490a54d3bf6062168,
      0x4cdaf6a422b76e0dcc94080047ab9f40b5a9c59c04dd220009afb3fb3d028b2f2fdc2880c0328b2316c2,
      0xb949f688001b51d62447b05831f15b61ffd54835112426faa61f0c948002f276bc4c00aac319bcec1fff,
      0x66748fed122e46d7e1fef98e4a66686039f001d0b880ba62415de49722421a26411fffadf4b4cfc377c9,
      0x8409ffec3ba8aaebba155c7540a88001964f254b0ebb0a4779141ffdd296cd7eccc30e1d044207ff37c8,
      0xff10f81ef3c96080005df44cc7880622ae0f6720003630bae41699d874f74888016946de2a19fd9796dd,
      0x7ffe0527f3a59aa45f7171601ffaa3f719b9c825ceaffee007fe0a03e1c951e6b80dd89002036241f686,
      0x508488cc4020216be7dee2d40a0d0e3900081929d4d43e67a402273304020007784d1eb56c03f2d0cd40,
      0xd6197db6a5a680fec06007ff9106d529a24b571a1e6501ffdd28d9c4e070f36563d50080006491435633,
      0x43b42007fff6963ca01e1cce8ec51381ffb9d5095d4575b38fde8f807fe5d7a9f3b2ee791af7ff002094,
      0x7142a491698cc9ee020434917a018b791f7fbedf008085af9f7b8b50283438e400200048bc7974065c65,
      0x2102020b032c4d21f2a1968ca0c0801697105e2f30153138a920200069c76cce9917fca36a8c07ff13be,
      0xc609d8e0785480800107041c925a2b6e2294401fffddde078bd77c177d9ea20810d67020ccfbedde3628,
      0x7ff13be7142a491698cc9ee02000192450d58cd421223310080000a60ad91ca2420c00a401ffff8a42c6,
      0xc43c2bdfb0200023ae8bc6e940b13e60ac07ffed78e4936c127f38b9cf8202ffaac4f0eeea6f95000a00,
      0x7a3db29db11342495624080bff164af43f1e2c68bd3601ffc4fd058c81b4ac79084d007ff9e88286c1eb,
      0x563d5007fffca662d9e684ff5144f2020000416fb66d88ede1b1fb708001108c09c8f6a2831908e82000,
      0x1a195bbea4d397c001fffb5e3924db049fce2e73e08001a71db33a645ff28daa301ffdd28d9c4e070f36,
      0x968200068a780d9d8e9e1489f6807ffa06afdfbc98e10da752a020001e46d819edba0d1d8344080ba4b9,
      0x38dd035529d9407fc066b6e7e97b7dd5fa21c0202e93a0e90d3b3e6faaf6d007ffed4a26057843df61b6,
      0x7ff9106d529a24b571a1e65020004e52c0471a54101efd4408000b77d5c59034ccd5ca2f81ffd9c2f58f,
      0xf03a27084020001e46d819edba0d1d8344080008eba2f1ba502c4f982b02005a5c4178bcc054c4e2a480,
      0x24def3a723c4465bdcaf08016a69464bf46a37d412f581ffdbd871bee8c29b1339d8a080d7dbcfd3da6f,
      0x00000000000000000000000000000002035fa1693b841252442dcd20800077e827abe295197a591c2000]
  | 1 => words [
      0x219f5cc2f8204330242aef79db148939784800270a63184c01827a32964200200a319d8433aaf52d9b40,
      0x331aac08fa14378a759907ef985efc47d1ebca9b9c5101fa692f0acd6bc94a00cd33607fa396be9888fe,
      0x17790107ed8accdd69f99809d3b9d981fb9d26cbd21fbd62263a012080b34fbce3a51016dbd02ff02000,
      0x52b619ee9e18c3e502004903b61d6a9f7ad65adfe07ff7404137d583ef8de9ec841ffb0a01124cf03796,
      0x1381ffbbec3d12fe015e5ad6e2f07fe601f564e7588feeab1f1ea04b060285b62c8508cf0c3c88011f8c,
      0xcb6d7575342c9c808a3af44bf17693110047a61ffef8e51bc94df3481c03af4800251f2438d66f96bc32,
      0x800c53a49956857e8a91e25420006a410ae8c348fba3b9f38800131e059c2d744b4fb383520432ffb64c,
      0x3424692ffa1ffc58ffb9e78202aff54c00c8002cea9af6e5f03518bc3732000e86e6f44f890c63c89048,
      0x6ffa9308232a1824119c08001dcffc60908d074509bfa200066eefbad1e1bc36d0fc3080bf79f927c5f3,
      0xb979ce0800197d9d8c75acc2ca777201ffd7e7941a284e91bcb844d0800125714d465095f02f62a81fff,
      0x422d8c0489760208e1ff163e24d3add9276f1a61c080ba29460e5e3373dc134a011fffbed3a68823dec2,
      0x8941ffe401b8af3c38e2ba4a30f87fef950bf52141caa33387d020082943035cfa17229b782f07ff8b99,
      0xc89ae9a8f0e2508000c91d0a9a66ebd2a44f6a1ffff0a5d74d63df702346e3880166e47812b65268adb8,
      0x7ffe0527f3a59aa45f7171601ffaa3f719b9c825ceaffee007fe0a03e1c951e6b80dd890020355fafefc,
      0x508488cc4020216be7dee2d40a0d0e3900081929d4d43e67a402273304020007784d1eb56c03f2d0cd40,
      0x0cae5ef3922db7e199e007ff9106d529a24b571a1e6501ffdd28d9c4e070f36563d50080006491435633,
      0x43b42007fff6963ca01e1cce8ec51381ffb9d5095d4575b38fde8f807fe5d7a9f3b2ee791af7ff002088,
      0x7142a491698cc9ee020434917a018b791f7fbedf008085af9f7b8b50283438e400200048bc7974065c65,
      0x210201fa9bdcafd80828233cdfc0801697105e2f30153138a920200069c76cce9917fca36a8c07ff13be,
      0xc609d8e0785480800107041c925a2b6e2294401fffddde078bd77c177d9ea20810d67020ccfbedde3628,
      0x7ff13be7142a491698cc9ee02000192450d58cd421223310080000a60ad91ca2420c00a401ffff8a42c6,
      0x5f1ec56e40200023ae8bc6e940b13e60ac07ffed78e4936c127f38b9cf8202ffaac4f0eeea6f95000a00,
      0x7a3db29db11342495624080bff164af43f1e2c68bd3601ffc4fd058c81b4ac79084d007ffbf452737ca9,
      0x563d5007fffca662d9e684ff5144f2020000416fb66d88ede1b1fb708001108c09c8f6a2831908e82000,
      0x1a195bbea4d397c001fffb5e3924db049fce2e73e08001a71db33a645ff28daa301ffdd28d9c4e070f36,
      0x968200068a780d9d8e9e1489f6807ff97a5b824b3918b241d9d020001e46d819edba0d1d8344080ba4b9,
      0x38dd035529d9407fc066b6e7e97b7dd5fa21c0202e93a0e90d3b3e6faaf6d007ffed4a26057843df61b6,
      0x7ff9106d529a24b571a1e65020004e52c0471a54101efd4408000b77d5c59034ccd5ca2f81ffd9c2f58f,
      0xf03a27084020001e46d819edba0d1d8344080008eba2f1ba502c4f982b02005a5c4178bcc054c4e2a480,
      0x24def3a723c4465bdcaf08016a69464bf46a37d412f581ffda82123dd67debb0e00fa080d7dbcfd3da6f,
      0x00000000000000000000000000000002035fa1693b841252442dcd20800077e827abe295197a591c2000]
  | 2 => words [
      0xcdeacca92c2021d3f1ef69cb3c8478bccc48022e8f6abc7f8c6785451ac200ee698fde2c4f38c6fb2390,
      0x4bc49fe68cbcb403db408855d99cc9f9b03a5e01f2d082051f18fac289fe8e66f43360810db4f03baf6f,
      0x0135440824ba1c51d19d24cbc41034020ac284d62f0ce8d8a20ffce07f60c51c3fbff77d1235042c1ff9,
      0xce6f0098831540e381ff3c285b1b469acce488efc07fbcc0e732436afab77d9e381ff56a3913a9231a5c,
      0x6ec1ffb84feadbd18465a43f347c7fe3b2418a70404c233b8c27a0535521f1a94a4fb69532f287fd85d2,
      0x27bd96d5e203e8808cadaaf07cdb6c26ef81fa2002d1dc889547727ddbe400c7ff7e6a8118f84f96632b,
      0x7fdac7a2b8e62fa54aa20e4c1ffdeeaf5f90d9e9182af5e887ff94317778584c7ff902cf8a0436ec7471,
      0x46e0f6ffec1ffc39f3eec846173c88ea198800556f3bebb38a185dbe43b9ffea906ec3aa50d0e6df9468,
      0xa9edc43645e4968d747c080045d2d20444e7f4c2a05d22000d82f061d4d59980110c7880c17dadce89af,
      0x59211588001d52e0f4c4d4d7c27c00a1ffd40cc497fffe33347e294c7ff7229f993f00f55fcd56042001,
      0x1c40781928e320dde1fec0ad30637c284d4a6b6e0880bacef906d9fb40ba47cfd91fff8f840ba52820c5,
      0x6efa00016c6e0f36d17f353b02488030da789ec986a02240b64c1feb064ea1188758ea4e0d2c07fe4ecb,
      0xebadf7361b65c07fff67607578af0efe1ddb1d2000c692a4e505b5b12f646e88016e9d4a83ea4e33a614,
      0x7ffe0527f3a59aa45f7171601ffaa3f719b9c825ceaffee007fe0a03e1c951e6b80dd89002037b7fbaf2,
      0x508488cc4020216be7dee2d40a0d0e3900081929d4d43e67a402273304020007784d1eb56c03f2d0cd40,
      0x520defa1140c9e52116007ff9106d529a24b571a1e6501ffdd28d9c4e070f36563d50080006491435633,
      0x43b42007fff6963ca01e1cce8ec51381ffb9d5095d4575b38fde8f807fe5d7a9f3b2ee791af7ff00207d,
      0x7142a491698cc9ee020434917a018b791f7fbedf008085af9f7b8b50283438e400200048bc7974065c65,
      0x210201eff82c427c40c15f7bbac0801697105e2f30153138a920200069c76cce9917fca36a8c07ff13be,
      0xc609d8e0785480800107041c925a2b6e2294401fffddde078bd77c177d9ea20810d67020ccfbedde3628,
      0x7ff13be7142a491698cc9ee02000192450d58cd421223310080000a60ad91ca2420c00a401ffff8a42c6,
      0x6c8717b2d0200023ae8bc6e940b13e60ac07ffed78e4936c127f38b9cf8202ffaac4f0eeea6f95000a00,
      0x7a3db29db11342495624080bff164af43f1e2c68bd3601ffc4fd058c81b4ac79084d007ffd9f3ecb1fc4,
      0x563d5007fffca662d9e684ff5144f2020000416fb66d88ede1b1fb708001108c09c8f6a2831908e82000,
      0x1a195bbea4d397c001fffb5e3924db049fce2e73e08001a71db33a645ff28daa301ffdd28d9c4e070f36,
      0x968200068a780d9d8e9e1489f6807ff8fd0b12415711d3fb960020001e46d819edba0d1d8344080ba4b9,
      0x38dd035529d9407fc066b6e7e97b7dd5fa21c0202e93a0e90d3b3e6faaf6d007ffed4a26057843df61b6,
      0x7ff9106d529a24b571a1e65020004e52c0471a54101efd4408000b77d5c59034ccd5ca2f81ffd9c2f58f,
      0xf03a27084020001e46d819edba0d1d8344080008eba2f1ba502c4f982b02005a5c4178bcc054c4e2a480,
      0x24def3a723c4465bdcaf08016a69464bf46a37d412f581ffd9f733884147df2de926a080d7dbcfd3da6f,
      0x00000000000000000000000000000002035fa1693b841252442dcd20800077e827abe295197a591c2000]
  | 3 => words [
      0x956dc5d260205582eadb1c9be452eed0ae47fa65a90bdbbf7cd2bbaac341fef0e27dccc28cc4128728e0,
      0x50e3159aec33325c45f4072b2e973ca5deb3e6c1c01401ef86af148e83f75d67891d607da4624c28d768,
      0x32469b0774a928d85d8c4f60433cde81ef3ac0e4b240fd0dcc903d2080ad61f7ef4f0469d0f209e82006,
      0x7bf115781b832d3002017f945032e4592097215e2080605996feb8cf3d872e0cec2002b057110f2b656d,
      0x2401ffb56dd51c0c6a081d72d3287fe92b901212093d9c75bd28a050ea866c11a5e7e3690d1c8807ad90,
      0x626f1f8cb66f74808f4677d04de2a0c9ecc22e1ff9a10491c87c2445a6effe48011050b7b09f3ca6b084,
      0x80605c1d85212a35d792f4842004f92989113038b8337e818800e8badc8b862b6d389f2282042d28c2e9,
      0xec824b6f5e1ffca3e8e75c0933dd9bd66647ffac1e727e5f5e8cd2fd3182001f5539856720307a6f0148,
      0x879557530a61e0b8d01c07ff726b670eb811608afc3da1fff6b9641e1ec5cc4c6541c080bba8f8a31660,
      0x58400908000e10b5df09b6f4a775fd41ffe4d515128333313fd926e88013d448bdbf9612db3873401ffb,
      0xc21089694da4222ee1ff9c90eabb5e226ceb57ca5080b8c21a6328f784514441a92000295d6ea3421feb,
      0x3631ffb84e9f1aefab407ba08a187f9f34780a84fc105476dc08202dd09f282b8382ff9aa2710802521d,
      0x303bcea8cdedf0800335dc7d5801d370e032f81ffe9476c508edbdd779840988015f7c55a1c6584af25a,
      0x7ffe0527f3a59aa45f7171601ffaa3f719b9c825ceaffee007fe0a03e1c951e6b80dd89002031c1dbcc2,
      0x508488cc4020216be7dee2d40a0d0e3900081929d4d43e67a402273304020007784d1eb56c03f2d0cd40,
      0x76544e57d7de245a8ce007ff9106d529a24b571a1e6501ffdd28d9c4e070f36563d50080006491435633,
      0x43b42007fff6963ca01e1cce8ec51381ffb9d5095d4575b38fde8f807fe5d7a9f3b2ee791af7ff002074,
      0x7142a491698cc9ee020434917a018b791f7fbedf008085af9f7b8b50283438e400200048bc7974065c65,
      0x210201ea91f54684993d0cc7ddc0801697105e2f30153138a920200069c76cce9917fca36a8c07ff13be,
      0xc609d8e0785480800107041c925a2b6e2294401fffddde078bd77c177d9ea20810d67020ccfbedde3628,
      0x7ff13be7142a491698cc9ee02000192450d58cd421223310080000a60ad91ca2420c00a401ffff8a42c6,
      0xf951b4cb60200023ae8bc6e940b13e60ac07ffed78e4936c127f38b9cf8202ffaac4f0eeea6f95000a00,
      0x7a3db29db11342495624080bff164af43f1e2c68bd3601ffc4fd058c81b4ac79084d007ffef2166cad62,
      0x563d5007fffca662d9e684ff5144f2020000416fb66d88ede1b1fb708001108c09c8f6a2831908e82000,
      0x1a195bbea4d397c001fffb5e3924db049fce2e73e08001a71db33a645ff28daa301ffdd28d9c4e070f36,
      0x968200068a780d9d8e9e1489f6807ff88d611cf2a18c502ec83020001e46d819edba0d1d8344080ba4b9,
      0x38dd035529d9407fc066b6e7e97b7dd5fa21c0202e93a0e90d3b3e6faaf6d007ffed4a26057843df61b6,
      0x7ff9106d529a24b571a1e65020004e52c0471a54101efd4408000b77d5c59034ccd5ca2f81ffd9c2f58f,
      0xf03a27084020001e46d819edba0d1d8344080008eba2f1ba502c4f982b02005a5c4178bcc054c4e2a480,
      0x24def3a723c4465bdcaf08016a69464bf46a37d412f581ffda25558ba964f25ec07da080d7dbcfd3da6f,
      0x00000000000000000000000000000002035fa1693b841252442dcd20800077e827abe295197a591c2000]
  | 4 => words [
      0x689862b1541fbeaa580500c78a7185f57e4802c7a1f114577a1230eaddc202c2e1354552c5948d46adb0,
      0xd8ae69aa2dcda708a00f899ff29f9776413183ccde6f822121da8dd34f0d09a9fbd9608520f24387d4ed,
      0xf1010e093cd7a3a38ed0af9c54b6dd0223469daacc81fbee748b43e07bfeac221afaffea61ddd5041fd5,
      0x56f5828058d2c4ba81fc377c4b08162d060ecc33007f4937f173821578e540abc01fe6e2f34b163174c2,
      0xbd41ff947914b436011504693a547fdb5e562667ba35ceb4e6e9a067b757c4f2879ab7b15be287f2e346,
      0xd9723a323a2ae0808cfbebea73f17036562df2200bf9b43ecc46f6ade9e853c7fe9de7736f8f95b6ef48,
      0x7f2b16b844704d80e967699c1ff844a0dbfcb3034a48a3be87fe23e3e17224baec1913637a0445b2c054,
      0xa7b565ee301ffb8aca5d634c399fe602950800f2f1f60a221865fa9e204a002dcac6c46303beb06ea268,
      0xf89b81aa910723725ce40801016e552cc015f6eeb78922002b6ad672445dabda9414c880c8e7f0a2ef35,
      0x40c9e488003921aa3438b75ca4bdcde1ffbe9f5be7b9bd76cdedd6847fcc2c6828ab6ed1b80c849c200c,
      0x2ddcc91a8eeaaff3e1fddb5040507d8b40be9cdf5880bdbbf6cbfd1837a425e2511ffeb1789e6b5cf3fe,
      0xd7ea0051201452a862fa7108a1e880a3cd00e502b3614d446c841fac51beb6cafd60856112b607fa53d5,
      0xfcf46313dac5207ffb06b0c93e5b0bcb1d477320032622a7ea741c0e332c9488017b767b3a77f52d762b,
      0x7ffe0527f3a59aa45f7171601ffaa3f719b9c825ceaffee007fe0a03e1c951e6b80dd8900203e0a30fe5,
      0x508488cc4020216be7dee2d40a0d0e3900081929d4d43e67a402273304020007784d1eb56c03f2d0cd40,
      0x499d99b08a3d3a05726007ff9106d529a24b571a1e6501ffdd28d9c4e070f36563d50080006491435633,
      0x43b42007fff6963ca01e1cce8ec51381ffb9d5095d4575b38fde8f807fe5d7a9f3b2ee791af7ff00206d,
      0x7142a491698cc9ee020434917a018b791f7fbedf008085af9f7b8b50283438e400200048bc7974065c65,
      0x210201e9e311fd670e6aec9ff4c0801697105e2f30153138a920200069c76cce9917fca36a8c07ff13be,
      0xc609d8e0785480800107041c925a2b6e2294401fffddde078bd77c177d9ea20810d67020ccfbedde3628,
      0x7ff13be7142a491698cc9ee02000192450d58cd421223310080000a60ad91ca2420c00a401ffff8a42c6,
      0x125b2ed5f0200023ae8bc6e940b13e60ac07ffed78e4936c127f38b9cf8202ffaac4f0eeea6f95000a00,
      0x7a3db29db11342495624080bff164af43f1e2c68bd3601ffc4fd058c81b4ac79084d007ffff5a83727ab,
      0x563d5007fffca662d9e684ff5144f2020000416fb66d88ede1b1fb708001108c09c8f6a2831908e82000,
      0x1a195bbea4d397c001fffb5e3924db049fce2e73e08001a71db33a645ff28daa301ffdd28d9c4e070f36,
      0x968200068a780d9d8e9e1489f6807ff82a002fb2c7480435b16020001e46d819edba0d1d8344080ba4b9,
      0x38dd035529d9407fc066b6e7e97b7dd5fa21c0202e93a0e90d3b3e6faaf6d007ffed4a26057843df61b6,
      0x7ff9106d529a24b571a1e65020004e52c0471a54101efd4408000b77d5c59034ccd5ca2f81ffd9c2f58f,
      0xf03a27084020001e46d819edba0d1d8344080008eba2f1ba502c4f982b02005a5c4178bcc054c4e2a480,
      0x24def3a723c4465bdcaf08016a69464bf46a37d412f581ffdaf9f8358f19a217d174a080d7dbcfd3da6f,
      0x00000000000000000000000000000002035fa1693b841252442dcd20800077e827abe295197a591c2000]
  | _ => 0

private def controls1 : ℕ → ℕ
  | 5 => words [
      0xe779cbf4c82027fbd359d03dc05e3a821c47f2cd8969baeaefd2995df841fd21e7b8ed7a37e44fe1ec80,
      0xe9e4fdb0fc936d03256f0542a1ad928442905b57bb3701d4dcd30cf099065bcf56cf6077d8ff81b57e26,
      0xb0af25062584d7d426a74bdb6d6fb381c6eebee2a88d84fe6d3b6320855feed813361a70651633602092,
      0x12316950de4326d302074b8019c57ee44f2a07be6080af6c9a9854f708137c25d4200f3d126d4a4f45c0,
      0x4482001d0b151b6b928ca65539607ffb24c00e05b4a09b5d0872a04efc4d17864d2b90f21d6c880cf3e6,
      0x72e965e27411cc8094e2cf8a34760d1518d9f61ff31de2690e08fb24f41fcd48007fce385003b2d9f782,
      0x816ddbf1e5bfc8f947605234200d5fe49b0e1298e788591f8802ef926daa85f3c99b1c99b20417547515,
      0xcb6f4a87421ffdb79b56ecc8367aaf45d3c7fe95d705bf8856308e769fd1ff0cc99a9bc4627bbe1b7b48,
      0x2aaae129c8c2d0107bbc07fe8ecac0d6e50367a93127a1ffcc6292dbdbb7b4c404025080b05f3ab71152,
      0xae0ce407ffdfba7eaafcf4108b4aa8820008e2e107c94efce5597d00806e8f53abc647e90e9212581fe5,
      0x9fdbdc4885c09c04e200ac4004bb4ca7ae6c4839e080b4317ce9042ec3c221ebb120018ca1bc62ca8210,
      0xcd21ff52fb5fb0124e66fc3b2f387f1d6202fc834d9c402b0f4020800759b141e505c02ff0330805a844,
      0x927889b6b35d90800900313daa12a8f81e6f061ffb7f9a02f5c6ead4c459af88014cb60a99ec99c3e201,
      0x7ffe0527f3a59aa45f7171601ffaa3f719b9c825ceaffee007fe0a03e1c951e6b80dd890020295d042c2,
      0x508488cc4020216be7dee2d40a0d0e3900081929d4d43e67a402273304020007784d1eb56c03f2d0cd40,
      0x9c05f043d7c4cf5d27e007ff9106d529a24b571a1e6501ffdd28d9c4e070f36563d50080006491435633,
      0x43b42007fff6963ca01e1cce8ec51381ffb9d5095d4575b38fde8f807fe5d7a9f3b2ee791af7ff002067,
      0x7142a491698cc9ee020434917a018b791f7fbedf008085af9f7b8b50283438e400200048bc7974065c65,
      0x210201ed655ca8999d1ac082abc0801697105e2f30153138a920200069c76cce9917fca36a8c07ff13be,
      0xc609d8e0785480800107041c925a2b6e2294401fffddde078bd77c177d9ea20810d67020ccfbedde3628,
      0x7ff13be7142a491698cc9ee02000192450d58cd421223310080000a60ad91ca2420c00a401ffff8a42c6,
      0xc48017f080200023ae8bc6e940b13e60ac07ffed78e4936c127f38b9cf8202ffaac4f0eeea6f95000a00,
      0x7a3db29db11342495624080bff164af43f1e2c68bd3601ffc4fd058c81b4ac79084d008000b2c30990c2,
      0x563d5007fffca662d9e684ff5144f2020000416fb66d88ede1b1fb708001108c09c8f6a2831908e82000,
      0x1a195bbea4d397c001fffb5e3924db049fce2e73e08001a71db33a645ff28daa301ffdd28d9c4e070f36,
      0x968200068a780d9d8e9e1489f6807ff7d18ad7d57704cd6a929020001e46d819edba0d1d8344080ba4b9,
      0x38dd035529d9407fc066b6e7e97b7dd5fa21c0202e93a0e90d3b3e6faaf6d007ffed4a26057843df61b6,
      0x7ff9106d529a24b571a1e65020004e52c0471a54101efd4408000b77d5c59034ccd5ca2f81ffd9c2f58f,
      0xf03a27084020001e46d819edba0d1d8344080008eba2f1ba502c4f982b02005a5c4178bcc054c4e2a480,
      0x24def3a723c4465bdcaf08016a69464bf46a37d412f581ffdc629b7372aa6b2d876ba080d7dbcfd3da6f,
      0x00000000000000000000000000000002035fa1693b841252442dcd20800077e827abe295197a591c2000]
  | 6 => words [
      0xe8aa2fbb7c1ff5a6c52118a92af20246e8480cdb2fc84314cb70749da0c205a0c824e675d4edbc6f47d0,
      0x4e509864feb2a9ddf66e8bde787ce305f23029b57a3e82315c4c6dbc4e56d08b27876089fce7d93d7544,
      0x2685e80a86fe43070f7734f5f1aee6023ab1af0fcae37c790fd2fce07af065bc97dac8a7939de8dc1f5a,
      0x95e5f610c9e5382981f554e53ffd26dfba5de8d8407f16a11302d3de4dbdc126481fdc11f514350596df,
      0x03c1ff0894306a6a4b86ff9ed3ac7fc0fd13fe8a7970c04f4d0ba07b7d9d471a8a87c2c40e6287fa79f5,
      0x36ded5794bafd88086b20a136c70dc45fa0bea2009cf10495730afe0542c56c80140be620500f7a87235,
      0x7e05bbd9b1cb5363e0d5b2ec1fefd369a5aa2619f35bcfa487fbc41010dc0a897a9583a46a045e8f5143,
      0x58b0c924741ffa2f6b87216a954888b7508801e1f72c37ad4d7f834307da01e23c87e4f8b7ee26c50768,
      0xad263eccabf6d56e910c0801f471e8ec0acd98b801e1220069381813b20d8a755b4b1880d5bf8570da1a,
      0x465243880074035351ee5e988b86f321ff9c93fea101cc56a2cc0b3c7f5109259017c0d5f1d012b42029,
      0x72c02bf55a89ccd9e1fd2445285b687df3f2e51aa880c31063c088358669accca91ffd0598149364a6c4,
      0x16da00a4b926d91d673113202b88811489e6ef1a6f2d2725f7bc1f5eb2a8c7f4f5b7fe3080a007f955dd,
      0x37e599204a49807ff5d6c724dd8f646f914c292005e0aa2bc49defc2daf5ba88019338a1b76428ef3bdd,
      0x7ffe0527f3a59aa45f7171601ffaa3f719b9c825ceaffee007fe0a03e1c951e6b80dd890020460277d1b,
      0x508488cc4020216be7dee2d40a0d0e3900081929d4d43e67a402273304020007784d1eb56c03f2d0cd40,
      0x3da970aa6d0fd46c136007ff9106d529a24b571a1e6501ffdd28d9c4e070f36563d50080006491435633,
      0x43b42007fff6963ca01e1cce8ec51381ffb9d5095d4575b38fde8f807fe5d7a9f3b2ee791af7ff002063,
      0x7142a491698cc9ee020434917a018b791f7fbedf008085af9f7b8b50283438e400200048bc7974065c65,
      0x210201f492af8992421c49eeaec0801697105e2f30153138a920200069c76cce9917fca36a8c07ff13be,
      0xc609d8e0785480800107041c925a2b6e2294401fffddde078bd77c177d9ea20810d67020ccfbedde3628,
      0x7ff13be7142a491698cc9ee02000192450d58cd421223310080000a60ad91ca2420c00a401ffff8a42c6,
      0x1c9d023910200023ae8bc6e940b13e60ac07ffed78e4936c127f38b9cf8202ffaac4f0eeea6f95000a00,
      0x7a3db29db11342495624080bff164af43f1e2c68bd3601ffc4fd058c81b4ac79084d0080013235c2ead0,
      0x563d5007fffca662d9e684ff5144f2020000416fb66d88ede1b1fb708001108c09c8f6a2831908e82000,
      0x1a195bbea4d397c001fffb5e3924db049fce2e73e08001a71db33a645ff28daa301ffdd28d9c4e070f36,
      0x968200068a780d9d8e9e1489f6807ff782a3a2ae5f828927acc020001e46d819edba0d1d8344080ba4b9,
      0x38dd035529d9407fc066b6e7e97b7dd5fa21c0202e93a0e90d3b3e6faaf6d007ffed4a26057843df61b6,
      0x7ff9106d529a24b571a1e65020004e52c0471a54101efd4408000b77d5c59034ccd5ca2f81ffd9c2f58f,
      0xf03a27084020001e46d819edba0d1d8344080008eba2f1ba502c4f982b02005a5c4178bcc054c4e2a480,
      0x24def3a723c4465bdcaf08016a69464bf46a37d412f581ffde4cbf32d45bca744dc2a080d7dbcfd3da6f,
      0x00000000000000000000000000000002035fa1693b841252442dcd20800077e827abe295197a591c2000]
  | 7 => words [
      0xdca922d8301fe18280b93c566cd2b910c247f1c97b8f8c3c011778172541fd25251760af773cc26dba20,
      0x92106ca4e7a63e5d2aea03a36e2c764673e1beeb695a01d2b4e0957097d97646d3496074f6debde2e797,
      0x9ea0df0502a0b76565b0bd7aec557881d1cf5f946cd1b79b4d38432083e996aa39171c42e1114b5820d5,
      0xb6efabd2e53286ce020bf1a8045ae333984db120a080a0d56e25f8290f76d4603c201442c55ff9019930,
      0x45020097af31ee9b33e3e12aa0988015087c022cf6f306fdbe3ca0530fd627a266669014176c87fcaa62,
      0x9d93c809c270a480964728f4e2f56cb7d9647e1ffe6f7bdf4a0df9d6413bfc47fc46e6443af5c1723d8d,
      0x823f72737d027ef3258190642010bacb894e6aed08be83cd8804a3d1494a6ae1e4e1a072e20402a7044b,
      0x6e797ebaa61ffed9b50c051c19068092b947fdd9e944deb2e471f0d45021fd532f285d5dbefd01213a48,
      0xd9462aab5a413ede83bc07fe3ee3c7b09e8cbb55ad7da1ff902b283548eaa5b58b33e080a6cadc7dd91f,
      0x31563f07ffad872b300822484b0123c200261b5e60daadb11514de1880d6f68b6ff8a631e19229f01fcb,
      0x7c3439200fbbcc4ae200a49afae8ab2f76e5ebc67080aff6d8c43a431737c98f192002eb53c55a7b9846,
      0xe611ff343bdcf9aec603ef836c587ee3d62fe830f97f9c59ad7820a5d745d1fde90e2f58813508043112,
      0xbb67ccfccf5330800b3011de6282c047e733541ffa5d09d9658377ecaa45d5880133a070199b487e73d4,
      0x7ffe0527f3a59aa45f7171601ffaa3f719b9c825ceaffee007fe0a03e1c951e6b80dd890020252b921ef,
      0x508488cc4020216be7dee2d40a0d0e3900081929d4d43e67a402273304020007784d1eb56c03f2d0cd40,
      0xfea4397cf6b9393c9ae007ff9106d529a24b571a1e6501ffdd28d9c4e070f36563d50080006491435633,
      0x43b42007fff6963ca01e1cce8ec51381ffb9d5095d4575b38fde8f807fe5d7a9f3b2ee791af7ff00205f,
      0x7142a491698cc9ee020434917a018b791f7fbedf008085af9f7b8b50283438e400200048bc7974065c65,
      0x210201fee4e4e1c6fa3f4a62a9c0801697105e2f30153138a920200069c76cce9917fca36a8c07ff13be,
      0xc609d8e0785480800107041c925a2b6e2294401fffddde078bd77c177d9ea20810d67020ccfbedde3628,
      0x7ff13be7142a491698cc9ee02000192450d58cd421223310080000a60ad91ca2420c00a401ffff8a42c6,
      0x278e7fcda0200023ae8bc6e940b13e60ac07ffed78e4936c127f38b9cf8202ffaac4f0eeea6f95000a00,
      0x7a3db29db11342495624080bff164af43f1e2c68bd3601ffc4fd058c81b4ac79084d0080017ccf4237f9,
      0x563d5007fffca662d9e684ff5144f2020000416fb66d88ede1b1fb708001108c09c8f6a2831908e82000,
      0x1a195bbea4d397c001fffb5e3924db049fce2e73e08001a71db33a645ff28daa301ffdd28d9c4e070f36,
      0x968200068a780d9d8e9e1489f6807ff73bed1d912f8114c740f020001e46d819edba0d1d8344080ba4b9,
      0x38dd035529d9407fc066b6e7e97b7dd5fa21c0202e93a0e90d3b3e6faaf6d007ffed4a26057843df61b6,
      0x7ff9106d529a24b571a1e65020004e52c0471a54101efd4408000b77d5c59034ccd5ca2f81ffd9c2f58f,
      0xf03a27084020001e46d819edba0d1d8344080008eba2f1ba502c4f982b02005a5c4178bcc054c4e2a480,
      0x24def3a723c4465bdcaf08016a69464bf46a37d412f581ffe0a5e36134723cc08fd9a080d7dbcfd3da6f,
      0x00000000000000000000000000000002035fa1693b841252442dcd20800077e827abe295197a591c2000]
  | 8 => words [
      0xb403c075a42023e490b0655bad8a6dd80a480ca02f39d802fc74555853c205c93488b2318bedaf2745f0,
      0x630a9fa93968843f7d3d8c1ae661a1a871169788cbdd82212059a93a8cbd816069bd6088cf7344321041,
      0xf67e120ae0559895668b360317516f021956e1f8807c1f26d99b77e07e5d203bbaccef04dc439eb41f3b,
      0xd044a70690f62a3081f4f8639e606417a234a83f807f6ff824ab4a7afab3ac96d01fe176f94fefb80895,
      0x1241fee7b1eebec7652636cc2b847fb7737ecd7455886e3b85cda07def84450ec19a10d69eb28809ca9d,
      0x1322ccfc59cfd0807f13aad8da09188e1a79621ff99874b37c45b5393d0de9c805549138bdce8daa426a,
      0x7de8685314b59ceac507ef3c1ff2de6c5e97eda656b5439a87fb799acc4b6a1a86968e3c5a0461f01c12,
      0x32ed4325b81ff9c6bd1a1cda940c7684bc0801dcb30e75e091367a1ce86a02f65b4905afaddfc619ff68,
      0xe8c5687bf6ca2275743408017fb27d2ffae11c44b4e5220083b2e5e05e11b922e1456880d79c4b696e9f,
      0xa93812880087d2badc3d89c9af0ea061ff98e09c65ad3ec71a5b7e747f28763e99f940c268ae2a4c2034,
      0x685b2f6c16a5da4fe1fddc30e57c632349990455f880c4386660c08f868eb78de11ffc9706e9016c7723,
      0x03ca00704556d76cc5c52392eb2880f3c0b756437478b8acf3f41f76d2a105c155f83f5f3aaa07fc6e29,
      0x3c26650dc554e07ff7b7ae957f0ae42ce0a0ff2004da0444f649d8e064e1e088019e7b65afa8e49fb8af,
      0x7ffe0527f3a59aa45f7171601ffaa3f719b9c825ceaffee007fe0a03e1c951e6b80dd8900204458b6c08,
      0x508488cc4020216be7dee2d40a0d0e3900081929d4d43e67a402273304020007784d1eb56c03f2d0cd40,
      0xaf126954215bedd9246007ff9106d529a24b571a1e6501ffdd28d9c4e070f36563d50080006491435633,
      0x43b42007fff6963ca01e1cce8ec51381ffb9d5095d4575b38fde8f807fe5d7a9f3b2ee791af7ff00205d,
      0x7142a491698cc9ee020434917a018b791f7fbedf008085af9f7b8b50283438e400200048bc7974065c65,
      0x2102020bd5d6f2adc253835d48c0801697105e2f30153138a920200069c76cce9917fca36a8c07ff13be,
      0xc609d8e0785480800107041c925a2b6e2294401fffddde078bd77c177d9ea20810d67020ccfbedde3628,
      0x7ff13be7142a491698cc9ee02000192450d58cd421223310080000a60ad91ca2420c00a401ffff8a42c6,
      0xf23122cc30200023ae8bc6e940b13e60ac07ffed78e4936c127f38b9cf8202ffaac4f0eeea6f95000a00,
      0x7a3db29db11342495624080bff164af43f1e2c68bd3601ffc4fd058c81b4ac79084d0080019b5e667a63,
      0x563d5007fffca662d9e684ff5144f2020000416fb66d88ede1b1fb708001108c09c8f6a2831908e82000,
      0x1a195bbea4d397c001fffb5e3924db049fce2e73e08001a71db33a645ff28daa301ffdd28d9c4e070f36,
      0x968200068a780d9d8e9e1489f6807ff6fc09d5d195c04da3902020001e46d819edba0d1d8344080ba4b9,
      0x38dd035529d9407fc066b6e7e97b7dd5fa21c0202e93a0e90d3b3e6faaf6d007ffed4a26057843df61b6,
      0x7ff9106d529a24b571a1e65020004e52c0471a54101efd4408000b77d5c59034ccd5ca2f81ffd9c2f58f,
      0xf03a27084020001e46d819edba0d1d8344080008eba2f1ba502c4f982b02005a5c4178bcc054c4e2a480,
      0x24def3a723c4465bdcaf08016a69464bf46a37d412f581ffe35b87ec13323ee6b910a080d7dbcfd3da6f,
      0x00000000000000000000000000000002035fa1693b841252442dcd20800077e827abe295197a591c2000]
  | 9 => words [
      0xf9705c6a981fe4f4960a1f6d703a9227a047feaf61011e811a85a2ed3a4200d16d9f0df0304261f3e5c0,
      0x9a7d80dfce191f9fa54504e30e71606eb20877ec861d01ea9effbdacca8d8299f78b60791cc15f2c2a22,
      0xe4320905b99825e36c9faaa977894d81fd4a4e1c5199ea3fe2c4ad208011a08c32ac481b30d710d0206e,
      0xf52cd50c9dfa9921020842c41d233202c4cec524e08026c45c2964b4f34f13652420050a34287428a68b,
      0xf58200504377150559a64ed8d3d0800589227fec51f59dfa7fc6a061b58b4b1bbd3cfa42b55c87f4906f,
      0xf899a93f70e8fc808d46358a308a6ed1ff6746200b37eba1d74e5e14e74f6b47fa8e5e7f314153635ef5,
      0x81994123760c84933e5744142008930c109cd9670c56b08b8803570e86b4e31d3f6d483812040e239167,
      0x52d6b27c8a1ffe5ace5fe914df9dcbbd86c7fe8165ffd56e24be32141071fd7552104e6d312027fefa48,
      0xa1bfb5daafd7d3343f5c07ff32a772d7769d9a18ae3fa1ff9f9ca432c3fceb1a410c7080ad87b2cd2eb1,
      0xc581fa07ffc27a324fc64fbd5bc61f020015d84b04110706a61da13080ac7af2f375b69f5a9984081fd4,
      0xacbe3394407915c0e1ff95f5c37dddfe0d58eec60080b2744ee3d02399f8e6a2e1200233e7163b56ba7a,
      0x1901ff8e614092829afacb1c4d787f566b7d3a74429604c682b0205c8d26f7efb8a4599d6d370800d130,
      0x7a48cad89170d080064681603fb0e4a6dc4fa21ffd08b70b3f3b62536e527b88013a7800f56c9eb57642,
      0x7ffe0527f3a59aa45f7171601ffaa3f719b9c825ceaffee007fe0a03e1c951e6b80dd8900202bddade7a,
      0x508488cc4020216be7dee2d40a0d0e3900081929d4d43e67a402273304020007784d1eb56c03f2d0cd40,
      0x1f101ec89992e24c15e007ff9106d529a24b571a1e6501ffdd28d9c4e070f36563d50080006491435633,
      0x43b42007fff6963ca01e1cce8ec51381ffb9d5095d4575b38fde8f807fe5d7a9f3b2ee791af7ff00205c,
      0x7142a491698cc9ee020434917a018b791f7fbedf008085af9f7b8b50283438e400200048bc7974065c65,
      0x2102021adf5ffdbc9728b65d37c0801697105e2f30153138a920200069c76cce9917fca36a8c07ff13be,
      0xc609d8e0785480800107041c925a2b6e2294401fffddde078bd77c177d9ea20810d67020ccfbedde3628,
      0x7ff13be7142a491698cc9ee02000192450d58cd421223310080000a60ad91ca2420c00a401ffff8a42c6,
      0x89617d52c0200023ae8bc6e940b13e60ac07ffed78e4936c127f38b9cf8202ffaac4f0eeea6f95000a00,
      0x7a3db29db11342495624080bff164af43f1e2c68bd3601ffc4fd058c81b4ac79084d00800196b20eb436,
      0x563d5007fffca662d9e684ff5144f2020000416fb66d88ede1b1fb708001108c09c8f6a2831908e82000,
      0x1a195bbea4d397c001fffb5e3924db049fce2e73e08001a71db33a645ff28daa301ffdd28d9c4e070f36,
      0x968200068a780d9d8e9e1489f6807ff6c19c58c341001116db5020001e46d819edba0d1d8344080ba4b9,
      0x38dd035529d9407fc066b6e7e97b7dd5fa21c0202e93a0e90d3b3e6faaf6d007ffed4a26057843df61b6,
      0x7ff9106d529a24b571a1e65020004e52c0471a54101efd4408000b77d5c59034ccd5ca2f81ffd9c2f58f,
      0xf03a27084020001e46d819edba0d1d8344080008eba2f1ba502c4f982b02005a5c4178bcc054c4e2a480,
      0x24def3a723c4465bdcaf08016a69464bf46a37d412f581ffe65b2cc0f0e04dbb34c7a080d7dbcfd3da6f,
      0x00000000000000000000000000000002035fa1693b841252442dcd20800077e827abe295197a591c2000]
  | _ => 0

private def controls2 : ℕ → ℕ
  | 10 => words [
      0x914fd88dcc202383f0dbda637615ff07e4480a3ce1c729526ce6dd25e6c204fafd85a9c2d46bc8d57c10,
      0x86e0fefd55145775fb5c89f0958e81ce348a4b0130ec820925f9cf460698e338aafb608395b11fde3a2d,
      0xe14bcc098cd2f6a02f27ac8613879801fad1efcb17667618dce604e080091b3a750358b40555358c1f7e,
      0xb45e803e4fb2efcf81fae197bb2d8b7ad0e66448c07fd0550324c09bbe8e6786581fef420beab7ea459c,
      0xb8c1ff6683d1aa00fc21695cacdc7fd5ba9290eec318c79b5c6fa0766214ffbf86804a3819128809f745,
      0x8124d9ad63c7c8807a7c5bdafeaa578efce3da1ff6728deb02d90c05365cecc804361864d2d9d9f89a3d,
      0x7efdae388cee0c9519d4a38c1ffc19c04ba8f05ff828c1a087fddf02d897ccc48928de554a044a7f4ae4,
      0x00666ca4fc1ffaf403cb0f4001203d27478800d4d02937d1a20d0c8f2ffa01c29a2b8c29153902ee4668,
      0x592b2b62ac7bc710619c08006f1d254c7fa09a64081522004726d36cc396e9bef8d9b880cb8e24e94088,
      0x50e93188005566dadfa1c149030705a1ffbda4a7634ebc61d127a72c7f90cd7a8b658dac11b95564201d,
      0xb102eec9c4e17d15e1feae837c7c42191c051a074880bf569980dcf876e7f7f4f91ffe1767d5a29dc20a,
      0xf6ba0005e777e701802182fe6cc88069ce98f0e2d78ba8133d2c1fcf256d5928830f6c749c9407feac92,
      0x7f4bde090349407ffd6f1e27a4cba9e2b47db52001c48b4c1c356e90496f06880187843d344b7e599d98,
      0x7ffe0527f3a59aa45f7171601ffaa3f719b9c825ceaffee007fe0a03e1c951e6b80dd8900203bbc61c97,
      0x508488cc4020216be7dee2d40a0d0e3900081929d4d43e67a402273304020007784d1eb56c03f2d0cd40,
      0x1eb978730bf9069fd56007ff9106d529a24b571a1e6501ffdd28d9c4e070f36563d50080006491435633,
      0x43b42007fff6963ca01e1cce8ec51381ffb9d5095d4575b38fde8f807fe5d7a9f3b2ee791af7ff00205b,
      0x7142a491698cc9ee020434917a018b791f7fbedf008085af9f7b8b50283438e400200048bc7974065c65,
      0x2102022b7b5a4469758ea4e122c0801697105e2f30153138a920200069c76cce9917fca36a8c07ff13be,
      0xc609d8e0785480800107041c925a2b6e2294401fffddde078bd77c177d9ea20810d67020ccfbedde3628,
      0x7ff13be7142a491698cc9ee02000192450d58cd421223310080000a60ad91ca2420c00a401ffff8a42c6,
      0xf9fc217f50200023ae8bc6e940b13e60ac07ffed78e4936c127f38b9cf8202ffaac4f0eeea6f95000a00,
      0x7a3db29db11342495624080bff164af43f1e2c68bd3601ffc4fd058c81b4ac79084d008001779919e796,
      0x563d5007fffca662d9e684ff5144f2020000416fb66d88ede1b1fb708001108c09c8f6a2831908e82000,
      0x1a195bbea4d397c001fffb5e3924db049fce2e73e08001a71db33a645ff28daa301ffdd28d9c4e070f36,
      0x968200068a780d9d8e9e1489f6807ff68b4733b9e0003c7b638020001e46d819edba0d1d8344080ba4b9,
      0x38dd035529d9407fc066b6e7e97b7dd5fa21c0202e93a0e90d3b3e6faaf6d007ffed4a26057843df61b6,
      0x7ff9106d529a24b571a1e65020004e52c0471a54101efd4408000b77d5c59034ccd5ca2f81ffd9c2f58f,
      0xf03a27084020001e46d819edba0d1d8344080008eba2f1ba502c4f982b02005a5c4178bcc054c4e2a480,
      0x24def3a723c4465bdcaf08016a69464bf46a37d412f581ffe99251cd4dc0e6126e5ea080d7dbcfd3da6f,
      0x00000000000000000000000000000002035fa1693b841252442dcd20800077e827abe295197a591c2000]
  | 11 => words [
      0xe7ac655a00200f437639a97d2dbef279b6480a202e7790e9cc55b9db2742040cb3ca33de069e7a154360,
      0x96b09270193b1d8dfb6007009fa447e6c19375159d2001fc1f3494bddffe0887cc95607e356d73ee4c4d,
      0x3a20e3073a26b5d1637eb70dc3ae528205fff13ba81f1f07c7ef71207f131ecba8d7e2ad15f5e2c82000,
      0xc65d41eab4921fcc02027f9617ab0406fac107eb207febb045e467d43a51d35d8c1ffa2563156a6c6269,
      0x2601ffd89555eefa7a297dd2de087fe9d7befaa049bfcda31250a06d77e7d9696dc09add017c87fa5311,
      0xd49fa4e082d7d4807dee05757f330adad357ce2006fa8ee3e72a34c86726fa47fd5ab722fa0cb00cf2b5,
      0x808383a13d979809a20702442001dfea10a0b8a9c206c95988010fc770fe7b431689f173420427c8f8f8,
      0x90bd61efee1ffd0b72d6fcfbf6ff249eac47ff841cfb11218a1a3930aec1ff03bad4ff1d7b17985ef748,
      0x0867d29e205b998dcddc07ffe2a54cd21aa8ed0d9c6da1ffe02d0ee1654e469d3c020080b9e046aa014e,
      0x1a65f507fffafb6f40d314cd68934a41fff3c6825b2793d57d34dd48803a93627c359fb6eee5caa01ff0,
      0x4802bff56b843926e1ff1953fe54e533f4b7a3ce9080b7a8130fbf6dced8e38e092000911c476782abe1,
      0xfdf1ffcd52249ca504ec69bb9e987fcfadceac5f042d222c9ae82014122e29720e12d0d243f907ff8c80,
      0xffe0cb96b5d8708001becee9f6f42738c4f3b01fff765a6790909f326215a18801580093349fa9bbb5ad,
      0x7ffe0527f3a59aa45f7171601ffaa3f719b9c825ceaffee007fe0a03e1c951e6b80dd890020334b9153f,
      0x508488cc4020216be7dee2d40a0d0e3900081929d4d43e67a402273304020007784d1eb56c03f2d0cd40,
      0x7e2a94ec25294adec8e007ff9106d529a24b571a1e6501ffdd28d9c4e070f36563d50080006491435633,
      0x43b42007fff6963ca01e1cce8ec51381ffb9d5095d4575b38fde8f807fe5d7a9f3b2ee791af7ff00205a,
      0x7142a491698cc9ee020434917a018b791f7fbedf008085af9f7b8b50283438e400200048bc7974065c65,
      0x2102023d23a0082a5a551067b5c0801697105e2f30153138a920200069c76cce9917fca36a8c07ff13be,
      0xc609d8e0785480800107041c925a2b6e2294401fffddde078bd77c177d9ea20810d67020ccfbedde3628,
      0x7ff13be7142a491698cc9ee02000192450d58cd421223310080000a60ad91ca2420c00a401ffff8a42c6,
      0x50dda16fe0200023ae8bc6e940b13e60ac07ffed78e4936c127f38b9cf8202ffaac4f0eeea6f95000a00,
      0x7a3db29db11342495624080bff164af43f1e2c68bd3601ffc4fd058c81b4ac79084d00800146e26716ab,
      0x563d5007fffca662d9e684ff5144f2020000416fb66d88ede1b1fb708001108c09c8f6a2831908e82000,
      0x1a195bbea4d397c001fffb5e3924db049fce2e73e08001a71db33a645ff28daa301ffdd28d9c4e070f36,
      0x968200068a780d9d8e9e1489f6807ff657acf4092180ad2b69b020001e46d819edba0d1d8344080ba4b9,
      0x38dd035529d9407fc066b6e7e97b7dd5fa21c0202e93a0e90d3b3e6faaf6d007ffed4a26057843df61b6,
      0x7ff9106d529a24b571a1e65020004e52c0471a54101efd4408000b77d5c59034ccd5ca2f81ffd9c2f58f,
      0xf03a27084020001e46d819edba0d1d8344080008eba2f1ba502c4f982b02005a5c4178bcc054c4e2a480,
      0x24def3a723c4465bdcaf08016a69464bf46a37d412f581ffecee76feaa1884c0d135a080d7dbcfd3da6f,
      0x00000000000000000000000000000002035fa1693b841252442dcd20800077e827abe295197a591c2000]
  | 12 => words [
      0x40d6ea31f4202e9858b81c6553c8684d76480f682fc9c1f05df1854949c205ba514a69937f97d46b3e30,
      0xda85e65c9184db05bfab8868e812ff3dc69c932bcf0b8201e1449d11b67074389dc160811625210123bf,
      0xe9f9560853a435462ee57e9b40ba8101fa0329387ac51048b650f3e07fe529164479014dbabe4c641fd4,
      0xe800d6884a29040681fed9bb7098bb63ed296f54007fe6f81ff20aab46b2f27de01ff5ab700f0d43681a,
      0xc741ffb1f0803e20c7cd9d7702b47fe6bb24e78ab226fe4ee031a072d61cccf121d5a211b1c28802dc53,
      0x335b064530d4c08073d257741c6cea3d0f88d21ffca7e7e39d2344303e3b3fc8012e19082984c8866f59,
      0x7fc84cfacd3a124779dcd4dc20001e41dd9558dc15cd83b687ffa3ba7cc2ea4395a6ae993a043ad212a6,
      0x815f0f85401ffbfe89d3a9390489ba0b630800285268011267892463cc8a006b51fe8233fe302dc01868,
      0xecc0ff7d5d7e07664c8408000be2a451a92989de38f1220012ee658c6a7da7cb6d1e0880c270ad13f452,
      0xc143808800279d5c527a2981759152e1ffdac2dbdf34c6341b78bc647fe6af97beb870807fbb7dfc2006,
      0x749a223ee21fd3ebe1fef4bd8188ef233fd662e49880bb689111047b483488e0f11fff5818055579756e,
      0xc7a9ffd8cbd156632aee50197c688011b78f82bb6389b536ef641ff93f2a506ea1a8cc3e7a1e07ff4306,
      0x4fe366508888a080000f26c89ed6327a115a0b2000591835990c073b0bd72c880171a4531339fdccca9d,
      0x7ffe0527f3a59aa45f7171601ffaa3f719b9c825ceaffee007fe0a03e1c951e6b80dd89002036ee9ac3e,
      0x508488cc4020216be7dee2d40a0d0e3900081929d4d43e67a402273304020007784d1eb56c03f2d0cd40,
      0x0d7f92cc91be9f13566007ff9106d529a24b571a1e6501ffdd28d9c4e070f36563d50080006491435633,
      0x43b42007fff6963ca01e1cce8ec51381ffb9d5095d4575b38fde8f807fe5d7a9f3b2ee791af7ff00205a,
      0x7142a491698cc9ee020434917a018b791f7fbedf008085af9f7b8b50283438e400200048bc7974065c65,
      0x2102024f520b8a75424bba6f9cc0801697105e2f30153138a920200069c76cce9917fca36a8c07ff13be,
      0xc609d8e0785480800107041c925a2b6e2294401fffddde078bd77c177d9ea20810d67020ccfbedde3628,
      0x7ff13be7142a491698cc9ee02000192450d58cd421223310080000a60ad91ca2420c00a401ffff8a42c6,
      0x9ae28f4270200023ae8bc6e940b13e60ac07ffed78e4936c127f38b9cf8202ffaac4f0eeea6f95000a00,
      0x7a3db29db11342495624080bff164af43f1e2c68bd3601ffc4fd058c81b4ac79084d0080010d5cd54399,
      0x563d5007fffca662d9e684ff5144f2020000416fb66d88ede1b1fb708001108c09c8f6a2831908e82000,
      0x1a195bbea4d397c001fffb5e3924db049fce2e73e08001a71db33a645ff28daa301ffdd28d9c4e070f36,
      0x968200068a780d9d8e9e1489f6807ff625702704b44140812ee020001e46d819edba0d1d8344080ba4b9,
      0x38dd035529d9407fc066b6e7e97b7dd5fa21c0202e93a0e90d3b3e6faaf6d007ffed4a26057843df61b6,
      0x7ff9106d529a24b571a1e65020004e52c0471a54101efd4408000b77d5c59034ccd5ca2f81ffd9c2f58f,
      0xf03a27084020001e46d819edba0d1d8344080008eba2f1ba502c4f982b02005a5c4178bcc054c4e2a480,
      0x24def3a723c4465bdcaf08016a69464bf46a37d412f581fff05d1c42862ba69ac8aca080d7dbcfd3da6f,
      0x00000000000000000000000000000002035fa1693b841252442dcd20800077e827abe295197a591c2000]
  | 13 => words [
      0x0a06419468203d9b8e52428bbfd0a2e2044813d4fc737517dd9b9657dc4206445d6f9ab41ad154c82700,
      0xa8f502868bd14ce28c1b07e26f4c2ab73ebaeb16fa0302026dba99ac37beda759f676080a6b4cd688f09,
      0x0e53ad07d09e92a96a488fd049dfa78200e5fa69e90f582739485f20800a6d478fe96e2563324040201d,
      0x3a703f397f8f52cf0200472a5b990d35d6a5b213607fea44893c13bb372aecf2741ff918152982ba9ee3,
      0xa681ffc0b3b129f493ca44ed0a407fe78a94385d5c1db0879f1aa0723ee91a3416dd18f3c60c87fe6af7,
      0x9dc92fb3199a2c806fd70cc4ebac4746c05b9620013fa15d931b685722b18947ff7d7f3110ff317c2ca3,
      0x8013b513293dd5eb41575ff42000b6aad2a702c3235ab037880039605255be9e4b4c50ae720436819ce6,
      0x9e9b8a67d21ffc6d1792c2ae4919bcb699c7ffeec2e09884d0445e4cf911ffdbf9a1391c16b2cf56ed48,
      0x6ba0f80ed67e5fd6f67c08000e1605da5e4b8662c107a20002adbe1d5606e9320aca9080bf0d565408db,
      0x39c81008001477f076e0513f6e1b5581ffe5edeaac3358e7d76269608006967fce88c74bfe2b87b81ffd,
      0x28cdf318a825ad3ce1ff180c9572a94e9210bdb62080b9e86988acf36ae48267911fffd66ea2875c93bc,
      0x2ce1ffd0fb90b0bf5410a782ebb87ff6d94d7d842877dd5b42202001a94a9d9a80c167ab8d3b07ff9e22,
      0x742c64ab902c10800085438693fbadd8656f3e20001846e4782e051b4fb1478801698f9217f6e0b14760,
      0x7ffe0527f3a59aa45f7171601ffaa3f719b9c825ceaffee007fe0a03e1c951e6b80dd89002035ab630f2,
      0x508488cc4020216be7dee2d40a0d0e3900081929d4d43e67a402273304020007784d1eb56c03f2d0cd40,
      0x9cd490acfe53f347e3e007ff9106d529a24b571a1e6501ffdd28d9c4e070f36563d50080006491435633,
      0x43b42007fff6963ca01e1cce8ec51381ffb9d5095d4575b38fde8f807fe5d7a9f3b2ee791af7ff002059,
      0x7142a491698cc9ee020434917a018b791f7fbedf008085af9f7b8b50283438e400200048bc7974065c65,
      0x2102026180770cc02a42647783c0801697105e2f30153138a920200069c76cce9917fca36a8c07ff13be,
      0xc609d8e0785480800107041c925a2b6e2294401fffddde078bd77c177d9ea20810d67020ccfbedde3628,
      0x7ff13be7142a491698cc9ee02000192450d58cd421223310080000a60ad91ca2420c00a401ffff8a42c6,
      0xe4e77d1500200023ae8bc6e940b13e60ac07ffed78e4936c127f38b9cf8202ffaac4f0eeea6f95000a00,
      0x7a3db29db11342495624080bff164af43f1e2c68bd3601ffc4fd058c81b4ac79084d008000d3d7437087,
      0x563d5007fffca662d9e684ff5144f2020000416fb66d88ede1b1fb708001108c09c8f6a2831908e82000,
      0x1a195bbea4d397c001fffb5e3924db049fce2e73e08001a71db33a645ff28daa301ffdd28d9c4e070f36,
      0x968200068a780d9d8e9e1489f6807ff5f3335a004701d3d6f41020001e46d819edba0d1d8344080ba4b9,
      0x38dd035529d9407fc066b6e7e97b7dd5fa21c0202e93a0e90d3b3e6faaf6d007ffed4a26057843df61b6,
      0x7ff9106d529a24b571a1e65020004e52c0471a54101efd4408000b77d5c59034ccd5ca2f81ffd9c2f58f,
      0xf03a27084020001e46d819edba0d1d8344080008eba2f1ba502c4f982b02005a5c4178bcc054c4e2a480,
      0x24def3a723c4465bdcaf08016a69464bf46a37d412f581fff3cbc186623ec874c023a080d7dbcfd3da6f,
      0x00000000000000000000000000000002035fa1693b841252442dcd20800077e827abe295197a591c2000]
  | 14 => words [
      0x2b2321901c206180819d7f464fd98e17c0481a4ea9b263ed3cc310256cc20763c198b030b3b7859a6050,
      0x143470de52cd0c9d010a8826fbee8110875dc31a03da820610b72ff71cb985ff928f6081b2bacda74f65,
      0x4b38f00832559cad9b2986dd42c34a0206a735f798005df457c794e081e8d2010296f2f2fc55623c207c,
      0x86cb51fb4dece7d5820013347fd7b5bdb58cfc41407ffc20be50c4f021305f06681ffc8c10b3473283ab,
      0x0dc1ffc7e79463893dc9d259180c7fead69d96a8be0d99eda453a074aa81bb9452fdddce35028801da84,
      0xdc44895fe433b8806952f0d66a2a2ede9e35ca20005b87a08d933896c0fcc2c8004a2f6acefed2af49b4,
      0x7ffa9157d219cd72e45f082c2000c7b1e27d34282ccfbbdc88001012b364f6c3d78148322a043c2f6b77,
      0x8b80e3d9841ffc4735a4e47a2fb4ea3d7e880009675ae81c6beebe1e2c1a00185fbc54a3759e2baf3168,
      0x59c539ad33aa8e00602c08002bede0af0ef1eb1c8ef9220010f0b50cff8d357c01685880c0338f5d3f64,
      0xb514df88001a6b4f82b5ce9115d1b821ffe4352e3b3b275bf5f7b51c7ffe9d7da26c39287c24ee142001,
      0xb9932c84192b2f91e1ff3003eacd74532b09a6e3e880ba6daab96ffed037b280c91fffac916b5f8975bf,
      0xce99ffcf818e5774ff2dc4712608800e50ba3a340057aed8669c20021475c1314ffcd99d1f0808001048,
      0x46a09d653f750080007edeffc5f41478afadc120002b42f00e5c1a1ee0f0528801713ebcb66b094e59ee,
      0x7ffe0527f3a59aa45f7171601ffaa3f719b9c825ceaffee007fe0a03e1c951e6b80dd8900203624a77d0,
      0x508488cc4020216be7dee2d40a0d0e3900081929d4d43e67a402273304020007784d1eb56c03f2d0cd40,
      0xfc45ad2617843786d76007ff9106d529a24b571a1e6501ffdd28d9c4e070f36563d50080006491435633,
      0x43b42007fff6963ca01e1cce8ec51381ffb9d5095d4575b38fde8f807fe5d7a9f3b2ee791af7ff002058,
      0x7142a491698cc9ee020434917a018b791f7fbedf008085af9f7b8b50283438e400200048bc7974065c65,
      0x2102027328bcd0810f08cffe16c0801697105e2f30153138a920200069c76cce9917fca36a8c07ff13be,
      0xc609d8e0785480800107041c925a2b6e2294401fffddde078bd77c177d9ea20810d67020ccfbedde3628,
      0x7ff13be7142a491698cc9ee02000192450d58cd421223310080000a60ad91ca2420c00a401ffff8a42c6,
      0x3bc8fd0590200023ae8bc6e940b13e60ac07ffed78e4936c127f38b9cf8202ffaac4f0eeea6f95000a00,
      0x7a3db29db11342495624080bff164af43f1e2c68bd3601ffc4fd058c81b4ac79084d008000a320909f9c,
      0x563d5007fffca662d9e684ff5144f2020000416fb66d88ede1b1fb708001108c09c8f6a2831908e82000,
      0x1a195bbea4d397c001fffb5e3924db049fce2e73e08001a71db33a645ff28daa301ffdd28d9c4e070f36,
      0x968200068a780d9d8e9e1489f6807ff5bf991a4f88824486fa4020001e46d819edba0d1d8344080ba4b9,
      0x38dd035529d9407fc066b6e7e97b7dd5fa21c0202e93a0e90d3b3e6faaf6d007ffed4a26057843df61b6,
      0x7ff9106d529a24b571a1e65020004e52c0471a54101efd4408000b77d5c59034ccd5ca2f81ffd9c2f58f,
      0xf03a27084020001e46d819edba0d1d8344080008eba2f1ba502c4f982b02005a5c4178bcc054c4e2a480,
      0x24def3a723c4465bdcaf08016a69464bf46a37d412f581fff727e6b7be96672322faa080d7dbcfd3da6f,
      0x00000000000000000000000000000002035fa1693b841252442dcd20800077e827abe295197a591c2000]
  | _ => 0

private def controls (k : ℕ) : Table := triangle 98 <|
  if k < 5 then controls0 k else
  if k < 10 then controls1 k else
  controls2 k

private def facX0 : ℕ → ℕ
  | 0 => words [
      0x8ecc2bfffe81da9ba000364f8c7d0001a9fdcf27fff220ab59bfffbd0acd15fffe4b178fcfff97da47cb,
      0x00042c530f9fffc50b647b000004b32b27fff495babf4000548bf365fffd31b5ab50000cf416947fffbc,
      0xe58a200096986342fffad0c12b17ffec155d97c0016a277771ffdd48f4015000110214ce7ffd1e03251c,
      0xff4384a236fff919d28497ffe223080ac001a496bffdffea2de1f6b0003595ea797ffdb635eef4000373,
      0xf349000403ab8bb7ffd64d2102c00111d4691a000abe354c4fffd000acac80096c524233ffaf6d9a0c5f,
      0xfce3dd18d7ff9f6e84a54000bb8891a9fff632a88eafff343cc2568004cf5e070bffea2564f420006356,
      0x4217ffce64be17bfffde419642000bd27f274fffaf51fc1a7ffd4d7984dc000cb996a11ffbe1016870ff,
      0xf9690e9cbfffbdcedd2e000a5fa043f00001694f42800258230a340016d51d2a1ffeff4db45500065d5c,
      0xef3ffbfdb3de85fff371668bd0003401eee18002a8546c5bfffd981eff9ffea9b43544fff3dc8ec317ff,
      0xa62daff5fffc749e540fffd55d6dfe8001f920614bfffdb0765c20003bbc26b7000016cbd678000cc3a0,
      0xea00011a80b26fffaafaa25b8006b545f4b3fffdd0f63260010865f0eefffc13901327ff8329fd3d3ffe,
      0x4ea101efff5a2dad1480005782c9ac00066d6e915fffbe26b2530000b6e1cf67fffd0077173fff393275,
      0x700012cc5a3080004972a56c0001b5a0fae00024a4cfbb0000296e9927ffee61bf223ffc211b3c460010,
      0x85fc367ffb0dba292400117e2001e00000f86c3affffb19452c800029a5eb5bffff184514a0000583d57,
      0x7fffee5d0cebffff78c0b21ffff595108b00002f907a97fff5b33cf73ffffd21b18dffdf8bf3cdcfffa2,
      0x91fcfbfffff8e1769fffc363f95300009777ce0800196d67b6bfff73a34d9dfff7d735f990014dc5aae3,
      0x0003e95e50e000161c7a06ffffc2a1ee680003a9cb893fffc93538d60005ff7509cfffe76e9c5e800057,
      0x970ea000bf98bd8b000021f67897ff94f174133ffc07287285fffc185ff52fffe091ed568002ef213b2c,
      0x0077df197effff5223666800108a68e2c000559d3b860001e4329bcffe81c8124c7ff8b4ad7b640015bd,
      0x8f76ffff75ef8e8800412f0284bfff0a79102dffe10ada2f6fffaa8091337fff354a3573fff5771656e0,
      0x0134a1bf37ffeee7e6c2c0002b24f371ffff3934190fffcd2b6b4e800054a1a043ffea4192bb2001b724,
      0xf048000a262b2ac0000baf659dfffbbd8868cfff05ff469080041b1e7e4bffd77a61c660000e35721100,
      0x013e95b0bffff25140c600007f3eaf8ffffc15700e7fffef130a0c00046925396000068325130000c77c,
      0xce4000013f7da5fffd4839e1afffffc424ee7ff7de2f458bffe8e0dc969ffec341ac9f0004464c870800,
      0x33c6628a00067fbb7fefffd4847c9e7ffdcbfdaafc0052d7ebdd6000027156a8ffffabc277d7ffff54df,
      0x8600006d62f2effff1250aba800185b3c223fffb7e337ae00017651764ffffe203fd87fff185b4fa4000,
      0x0000000000000000000000000000000000000000000000000000000000000007fffdccf1123fffe3cfd8]
  | 1 => words [
      0x0a93ac000f47feb01ff3d5698378ffb4886654680314468b694001ea5e508e0007d9302410237db72fe2,
      0x00d043ae38200529f5e516ffec673eaba802009926d3bfedcd293fa200dd72464faffcdfc016038015e5,
      0x45f01ff13c6fa60d0087d6a0c308018794a163bfd7db33854203ab5299978ff6af12fb1380c5879369bc,
      0x1473b3d39b0107ca8a569803531c6de43fcbc9b3b38e02e0559f1f4ff9ae038d34804ef7bdcf8bfe4ffd,
      0x806cff97190f1ff80496bfbd6ebfe644e2a2c1fea28a6e97d002d76b93227edc32184174112642c42860,
      0xbfe9c590e816b4842967bfe8bc80cd4a007bd14094b0162d52f3787f5d9bdc29ac0254027ec29ff62e87,
      0xbcd8047f0094a63ff87d8f82b5ff14279e6b500449e06773804be300edb3fff2033b93e0a8c1aa4188ff,
      0x8efe3b0a4013eda5b75dfd8cd81f0d700585832d76800ef351f7fbfec846340b60123762dc6eff798cfa,
      0xa740a8288906f600a20a86eacff647ef2d497f54d3c5ed3c01d07563fea04695de24d902cf90048eb802,
      0x8de699c60114954c38500bf95567aa7f79652fce5401854c67259ff9a343f82f002dbfc17be7fcdd8452,
      0x51ff786c411750183a45b0457e0dc358007c00ac53e3339fc135ed00c700fc5c2bb0282085949b0d406b,
      0x9920aad03b47661ef77fea91f61db3fe31c536926014f04b6b30ffb4d5c73c6800d15099db402b6429a6,
      0x2ffc01a2cd9f7ff65e05c553ff47ec12d01ffa6afa8540fff2ba2383280426af14b04168a3191f81faf1,
      0xce6aa481bafe8cfd63f9cf2b11ffdffe5645865f001653de7917ff552917f3c0060b9ace420004287fca,
      0x7fffcca31054002ed805032001aa16ffc2fff9170fef780280f30f5ac0007e77ca260b9f7fb8233020cd,
      0x02da63ffe87e44d6a00e87790348ffb50c628167f6acb4e644c03661c18dee0314734b340f8a24cd6eb4,
      0x00b78d4ef19fff2ab1f2a300132efe7317ff497328fe40103bc4d485fe5a43eb3250074ad9bb3c7feff4,
      0x56a29fd222f2d0cf004f8af8820815340134c5c0e28fa6a24600e7944ad9b007edc4c1617f506a0e3714,
      0xdf565fd7770064fb158517fdc98b483e3ffef3b0cc6dff64772625d03d8cc5f14480ef1aba5c9bfbbd23,
      0x5c11002c706a9837f07d1871bac03da1167326081941acfd901acb63b6348043e0b4b16c02f9eb320c9f,
      0x9f35a58268056c5a16fdbfee1751c43a003727fbc9900b194483d47fdb8bad1d9406364e65209f81c144,
      0x9dc7fe62d8efe4bffc269e41ae0102e183daf05a8d5f1e417ebb341067440ea3f6b60c5ffb39408e68ff,
      0x8c08052940045cfc7b1dffd93f368830017de4dfca8003fd7dd5fbfeffaf29521fffbcc27784ffc32caa,
      0x7e4000159eb8fa00a7360030b000124192de82e902261e2408275da282606eb3352d3efe78ab10c787ff,
      0x9c784e89fdae4a2434900f085ec29980cdf9ae0bfbe2a2dbed191fff644551810016a94fe348000f8a7f,
      0xf1ffdbd6ec9e100436bda0d97f95098ecf04019794aac3dffbe8b987dafffc82942eb8038b1d2edabfeb,
      0x000000000000000000000000000000000000000000000000000000000000000800b3f8aa69c00697579f]
  | 2 => words [
      0x444b43ff38883ffca046adb8aebb01ee5061abf7e76eec6701c01d729d551a016f5dab128e7ede27acd0,
      0xeeba1927795fe8b8e83c4100984fe93227efb4104ef6403dc8580fa1f880a065c8101ff9ac4b727f8784,
      0xae29a015fe73e82efe238a9057080b99f8ecf540d4848dbf61fa16c1af73f026d9336ad77ab5eb36f153,
      0x17c2f6f6baf8af8efe72b7fcc206003ac052b26c956df783dd265f6ffe5242daab7ea4ff5682140c5f4f,
      0xe23b02cb8a2ef397ef91acdf2cc069975d5ade045df5b972eff084a36cda85108682e0936f3f838cd0df,
      0x347d75de773d0057dbdfc0b5d53d5689fba846d1f1cfa2becefdb382838d9a9f23f86ec223e160142775,
      0x1b17eb6c9b87cdc01184bc6dbe0362bba47a8ff5b6735de77eaa22d0d14bfdb516485b1a89571a41cf03,
      0x8cfb05763f75630ba8c2110ef223622f8e09274c8e7f0d7a1240d400ae90384e9fd7b749d895020c6591,
      0x9a3e98be63a6fa0d9f6d18b250204a17423f842d5add3b03eb2f07b0d6dec17b8b73b2ec8f49e17e87ea,
      0x2c2fe54df4b58f9f74af9ae15f1ee88441d6deda63e9756afe98e0003bdcd210fd691167cb181cc56ac1,
      0xd2052340b42e6f51aac309508e62823eaa63fa59df0900e17fccb4f17af98352a241570a52ef0fc73bc6,
      0xd1094aad70ee69bfc480d0c736a9d4114c3dc35d9f2f37210715038fc9163f47fa2952b3463f1355e4f7,
      0x5016ac55d584801944079fec0632628cffa00dd497382f006a4a1f21a7e6b1d445c6b031a5daaf8e3072,
      0x69b4ac6d3d6060000443feac45d42014fafb3f78ff21f0cd71d8065933809bbfb9b0845ed5ffc2735ed7,
      0x8006d7989933fecc2a0a121ff7fba3275700166d4743b7f0327a1a1e3ffd19b5caad7f534537310e9ab1,
      0x08408c032527ee64df9f4a944cd7038f97283598669af1cafe3dac789d7505dcf26e1768950c39e80f65,
      0xe72b2f2b9c5fff7afa5f84ff8f8d6dd4d80536b20ac73f8d54e364460bbb8a82398fb3676ac498800b5c,
      0xe41fe11d39007b12fb523bbffbf79f98942796ba22927a4df5f97e72e02c6fc4ae3aebae84a4c5e526a3,
      0x09f8f54762fa4cc5e8b39802a5508e82bf8f31ea5b9a062e33fbf4ef551f9de5637e90b23a20cc1455a0,
      0x30dcfe9fb5d3b6485e64005d44be7464d4d025c279354a742eee517221ae7d2bc8a86efbe6de5c122261,
      0xa8d320dce7ca78ab95c8c0dbe0596845fe7dae58858fc3ae82c4de8158b878e763d0e5509053639d15a7,
      0xaa0804b27fbd1a40216019fa85f9e1b8fe0a4c09637f5e468c2587fc51e35d9271ebc76033110c743f03,
      0x0a44c477bfd4f56a7e0a016d8344ba0feeb43fcbba7fe720cb7db405c24aecb25ff49c5dbc8b01e1ce3f,
      0x89bffc38229e89fbe9e74230cfff901a58ed5fcb42d2f1f3a706d4d9615b503f3908b710de5cee345805,
      0xe49311aa198f314c82cf5ed63a916876f2cb6ddd0d42405668942003f54c4936ff4d235f5e1800f4f089,
      0x06012a1c09754fdfe31ec00382f2ce64bd3beec7eeebca6002f23ebbad00c22037a487e83995b437c0eb,
      0x0000000000000000000000000000000000000000000000000000000000000007f93dbe5346bfd4fe5955]
  | 3 => words [
      0x84ddec035d82a2179faac9d8a8fefd04e870bbe80de4e707bb3f985f238e35fb34cd0d9eb48dfb374308,
      0x385556a116200bb8146e7b00a66faeda58157033e85240753a3c2c4609ed267a226fae45b0d4e78056ca,
      0x19e52012479aeb4b0075f171bca7ef69a8f8f5bf867b102dc5f6ee26e03b4feeb1fc17c98c337fc9e634,
      0xe3037629eb1130edd103580895ea34d4c09caddc9fda00dde7c4dbb01cc6f1d25c8181634b3773ec15b7,
      0x2f76fb810d467e18096fdc5cb3bf97f4f44a25ff4817e80fd01bfe3b663a7b00a0ae145583a2caf58e22,
      0x7a0ba3afba0db5c99149be1fb0e7040208ccc511ab104f710652f57e41e1519f5401c8b84b2860105f5b,
      0xfec81251798151406413eea179fe3339fa22b00a451d5c0880713ab30d5bfe9e66af9b6ecbbbd22fc0f5,
      0x7cfc3ffec0d4971d927de08e3235d6f1c0cd07575c8087ee65f68408444b7a6b1fe1bb914e98ffee0728,
      0x793c16091e63a9d8c56a7b0df023c7ef301a7c616fa5ed1c25f938be68a01275e1827f291a6ebf5ec837,
      0x95625dde2199d12ce9d0ddba14e32d76fa8ba6cbe450dce06f78203c016695df04c1a3454047c99e6d13,
      0x71f84af17c1350c7bf6d4dcd6f6830f7646c07b0cd306cdeb5c49f0759066df54b3569c6fc12431a4c5e,
      0x4f13fab7ac3b847feb7da7eb7a0f8bd1f42ccfcde23a06e6b22cf487e423046806199465fb4095fb3089,
      0x4fefb681a8be801901018c83f7f9363040e015084d0b2cff7c1b752c1815cb58054af04ef3e7939d80d8,
      0xd492d0b79410a5f803345f334ca39fbe7025e4d30266062be097ef3d4bbb8f40dafc33665a004df95869,
      0x7ff74b28ab8400fbf294c42004ddd98438fffe143b4ab80e8707c9004000654f1e23842a635f8b742684,
      0x537943efb9a38fd72083e61ce9e4f4f74d112196cd4d96a89fc6dc317ac5266ba734137b80e398086734,
      0x6a9d2c94516000e0dceac30057a2909ce7f9408e4d2c408117bbf6c5f3118fa5fb70dea18b153a819f85,
      0x82885eedf65d83f709cac1eda0881859f697c9cbc354cb2e360ecdaf8bb230759d0bd8db77b0eca13ed4,
      0xc9b2402bc914376c3d8ab80d4cda3d2ec105986b5f85f3bdf23a7f6f3fcbbda9637fb6dba966b3efd1b2,
      0x04790186b1395b47b1791633eb41534eb57e56731e6d123b932d694618bd887feeb2b8b4371cdbf7861d,
      0x5a6f78d1d89160d0ed563d37fdc8c71e0192b6cb9e902669aaf9967dfc93c7c78c4113b67dee5be696d2,
      0x2e380313e458853fc79d65f2d204eaf9ef80fc1b7b3c40a0601ef715e55de7c8fd5d679f6695a7dd88f6,
      0xe3552cf8c073ea7b2dc5fc4e4c2a0e3035eac5d5658017cb9f2cdbfbadea64b0603607332a4afd5f53a3,
      0x57c00bb9c24d4a03d0ca4e076fff9dd9e3c1e1237d530e8d08c392e9716de2060a5748cd5ff06f6c37f0,
      0x1c2832c9b3543bda15f1d84d29cd6d9ba762301de03af70dd5dd1ffc15610de10161314abcc7f92561a4,
      0x0dfe6da8f783102eb2cdff087cd1bc4e7eac3238b5ca8420680d3273a4fbe619eea7e82102019c5c3d38,
      0x000000000000000000000000000000000000000000000000000000000000000811260dc022c0401e2d45]
  | 4 => words [
      0xc7e7dc022fb8da23dfb8f2f1d554fda08b5fcfe84030fd77143fd0df2ed11600776261f66b52ed3779ae,
      0xc65e7593ad9fdec0afd2befd0bced194881a3258a75f3f9cae2cc3de06e37f0c76100f3a273093806110,
      0x437b1fed2e117d7f01b7dffa2547f4ff68b9053f3b187867720afe745d972fd48055c66d741d1008808b,
      0xc44cb73288f1822948a577fcbb3449be3f67a890c12209896d259d4ff68f2184e981344ac3a3e3fb90f1,
      0x9956ff8ebf5668a810c21c0721bf8c974a3ac9fc168f07b03015f248e9577b55f58bf3b28264a65594dc,
      0xa7ae860775faf7c15ed1c1f59e615c0a020b8fb57fb05b9daf438c7ca2f921cafc0764ffd3b21ff0d71e,
      0x16d8091c834863befe54ffd471fc943f72761005fda4c0df818acabdfea40401c1cf1390f595df6ba30b,
      0xab0da9a73fb5bf3e766217010acb750e162c7cebf28192bfdf2443f4c3eef860a06603aab89efd5bafe5,
      0xcbc21e3be37e81f22da58029efcbcb723e137bb0337da5f41181b6df06217c14dc2734d33bef9caab7bd,
      0xa1fce161dd72535b0cef69984f4b2286117b95d9aba5f6e134e0dfff57428d730261d81d7c07ed3361e5,
      0x21fafa1523b510a88c522b6471b69113d10405b680a2cd1e78427deb6b068977f034d71d79bf56f63310,
      0x0a817d6861c21ae6d58251a350b9242994e1c43b5df30fe48dd10c09c71d08c8063ca2aea840fb8fd886,
      0xcfe79b2cf1537fecb3ad670bf9c07ecbb51fef588fa2d4ff7cc8a6d95819c83b851b8ecfe4d2d496706b,
      0x81892a48fcbb01d25ccae08b3793e042e7d804fefdbb4094ed580f15592a323f1f357fe392005538fa07,
      0x7ff4272f21dc0192e93feca006e9920782fff680a804e8101a8cd5d6400a10313c9479f7eda6064be28f,
      0x3879ac172b64083c1ffce5dad45d0adba74b35d9304291fa8b394a4c48faa99294a3f0eddf1780a41690,
      0x87fa9a8d6f600c210e7fc900643a65ea87fb8cfab1bd406e51947325f43eb9a0972f281bbc6a737cd2c3,
      0x485a1f189a9635d7027ab66e80a85ee0bf06e3b44a56d6cd25f04ac9d54cefaf626d3ec385c49938ce93,
      0x7f064533f0e9a26852e847fd397f6c8f4076294586c5fbcb420a5ed0cb9bf02f41753ed225fbf40626b2,
      0x23a902140a24e79799f09373c9c1fcc47f5c35c52061de8b8ca2af5009e477362eb110d3daa0de029961,
      0x7b5b17f8f77aa7e7fd44c2ec21f6b4ea018a3ea26db03f507a8b047ebbef2ab89416a1db86ab1c531dd8,
      0xb6f7fd1ddb470b3ffbcc7de1b606f07f43e9c3acd58e073c9c2f9cc21fba1b5c392638609e4445f5f108,
      0xec8ce695bf97a34429e6033a580fc0cfc8aeef7d4a801859fb9433fa0b58d2fe9fcb2bf293fefedb1269,
      0x863ffb5ce97bd603f47d0da0b002bb1145d31e66e7b27132f964b9ac7a12429b04d6d53280dd282c080e,
      0x76d9a94a4c830216632e317c3c654a63f3832356b7c3d97340fd9ffc0fdd1070ff3b9ebb8f980a0588b2,
      0x91fef569bfdc30094552bc4e7cf23a67b7a3cfc44e531c5f34544988f105edbb253b67fe04f4cad4c2ad,
      0x0000000000000000000000000000000000000000000000000000000000000007f2111f6a19bfea44b39f]
  | 5 => words [
      0x9fb23bfe13102fede0557233e2c70287c68a941802b5a74dcf407a9ac547a605647959eaf19422c4ef9a,
      0x12b35577fa1fd531a62b90fe109ced3f07f1461e69693fad33285e25f60740eb693050884de4a17f8b63,
      0xfe1e1ffda3d4da7cff15c0c965c80d8e705163c09430356f66059a3e1c21d02343b1ab2084f833b3fd9c,
      0x463a7c59a5046712cd9f77f20120dde63f7f460ed999fc6392079dcfed64460df07e570e4241f4132fcc,
      0x6da70268f5f2e307f3470c5738c07237fa423201eeeeaeb16fe4b8aec52b851e6b089adc8a6e68ce4c21,
      0x3214082048b840de044c3f3095bd4255f9b2ac7fc76fa3d0114a65832f4b1f56a3fa335050e65ff26907,
      0x8567f2ff88a518409901c74b9202cdd697872ff7e41e75987eeee02fcd8bfec2183a92a5b8bfe5069afb,
      0x169720e5c0039673f105f6ec9f479e10975a84f1c67e84539d833c03c10a9a779fd57758cdb901511c81,
      0xd9c318dc5e700220c8428169efea327ed1ac83aeb71bc633dc19cf06749fca0917a55718232199bbd822,
      0xb13c964a0c2d851800f01db8746cbe7eb75f8d59141fd6ce2d8f5fd06251f58afbf3b4c0fde8355e57df,
      0x8e0758c3eca32f3a00f074b59010a4dfc65bf874fc9f98a152576d8c68f99943431a58101cbe959444bf,
      0x9987f67280ebc6fdec7f3789cab613f32573066fa0a42ebcabb6fbdf523e6be7f9e7022e67bf5ae3c992,
      0x50124b0000997fe1a76a1c5407c80ec96a9ff34cfc181300a0d1b5ea37e9c11945a250af8c618dadde45,
      0x2716a09232b8b955a3bcccc7e82fdfe96e60b51300be76496867fb4daca28ec04c1592c665ffa2a70d1f,
      0x800b2c050b63fe9a2d6e471ffc8719b8150000dfa50a27f10bf4844bbff7da0a5ff2828a3e1e89715c2a,
      0x081d53f60bf531e39fde8186d934fc90b4c5f9e79be8ca69da422d3d55009224da0f3654eaf8ca666e2e,
      0x263d09b2a35ff41564146cffb48826318805f61061753f7f52120e920cb0d9f9333045ecbb43cf8182ea,
      0x50fde0dc360bcb22f8684be3e2e7e92cb639bcc5cfc1e3b6b6076913bed4b016524bfcb47de5b440cc04,
      0xad4e8558e707d96586d977f6db634adabf26028a563e0c15d4e9baf07762f6256c8a6041900fcbf5b1fa,
      0x0f5afdc58ece06e8563255fb073e3b87f6555a0547fbc4c4d14195f7bbb0831e19f3c7840763e9f3be9f,
      0x81624e5868297e9b7f9d3effffe71bbdfe77785c72cfd5f15f409581e50c8e42d3d7c0cdb6e1e411b0af,
      0xeb87fca7170259c01b360230f5fa42cdce8b342e4bb659de778be42ba90c9f485790991fc81505b84afd,
      0x25d927fac01f7cd62a4dff09d881773012b20ae1967fe789316314048f57a3fca00ad3d97be301ddc683,
      0x653ffcece7a8d9fc418046ecaffe16fa7d7fa0aa58278e6456d0de90b3e48b1fb7c92eef40d57a3377fb,
      0x886b1249e69990c3047097605f3be189724f3eae6abeef2880916003f140d3a10015a08435d7fbd9d0d3,
      0xd6016d74c08b0fe85754c82a833c417833fc0f3b0cf695a060ac4547c0fd6a0ab47847f8bf73e498bf2e,
      0x0000000000000000000000000000000000000000000000000000000000000008039511fd4dc00043376d]
  | _ => 0

private def facX1 : ℕ → ℕ
  | 6 => words [
      0x3b444bffd509f8051ff66bf25308ffcbd6881ce7ef08724c34bfe5c873ce5dfe4cf6e544afdd993201cc,
      0xfedf946946602191b5fa05015eb19af717fd1e7185ba401ef5ef1a0e0226f036f62fe49b9f6df980126c,
      0xbfed6000f5ab8c63000b79143757fe719b79043ff18f0edcf5fbcaa07c39affa6533753e7f48bbe2b1db,
      0xd92154ce52ffab07af39f807832787d4404982490949ff7a55c81e90061b45df38806041357b73fa5336,
      0xc0a8ff3fb313a298022dfb5818bfe9866f585dffc0d5694bf005abe148d57eca73469f5bf0282be89adf,
      0x9e5d75f877ebb6716086c01dbb1e55b601d34968ecd014723ccf727f4855d0bffc0151ad9a78e0072254,
      0xd61802f0711cf93fdeef4b887dff8c8fafcb500218132884801f9c5cd2b3ffa8a09b859f4a41c1ad0f00,
      0xcc4b87df3fffb229dd02015aefb7b04ff5ed4f628e805150c5cbc40000c6c6e4200400dd1a9affecdd87,
      0xa43f1cd8d42671fa48c5fc9d3009c53d0d2f7f7ff7a1a1a4072584b7df5fe9f879feb6fc2ad4365477fa,
      0x56fe61d9fecef3d9b04ffed93e1cfe80119ebf0efbfd07e374596009fad4a33900b033ede977f3f54fd8,
      0x95feb64d99a9b021317b47667d749d6c7a84014346f5f35fd1461cb86f00f1f3eb4848029942f5353f83,
      0xe4fa6bcfc6f03e38888011d094b3b40124ec3a0f9ff19ae9cd3d0061616ce00800e3b1abaa4011df91e3,
      0xcffdbfb37e7c800a04c5e06bfeb20cc31c2003cb8875e2ffe2ccafd248030d98be0a3e751f00200a02d4,
      0xbfac337e5a7d0075ec060e0318ce60021e690796ffed87e5dd88006ba797d3bff90652d5560010adcb92,
      0x7ffe6626583c003997e1eb1ffffa02a8a1000007fe4fb8023204c63ac00163d9b81df418232936cfe09b,
      0x5eb4bc0116f186cee005b0b95e27004ab92e47f808d36012093fcf3ea9673dfca2753765f07514cd7d98,
      0xfd406a13432002888bff2d000ab8130a67fefa678eb7c0159a6ffeddfe055860fe2ff9aeaa60ae7fd390,
      0xa9135fe14858e67f018c6ffe2db7fcdca5f2c93f1f8298b25dfef5574f7baffdad4d9788804d0750e23b,
      0x04e49d1802ff47a9005dd801fa07cc2fc02454ec4f61fd4b466c188fd66607e7347e58ec74964402bdd4,
      0xd7af005f5e65a087f4264ed63a4042ddf18ef2006c618ec3afddf2847d967fb0ed71b2f3ffb638bd8ba0,
      0x339b782fc7fc666c9831401761dac2ee00395d04f870049bf40bb27fa9ad44341c06ea12beee5f5b6041,
      0x649800f0fdce8d3ffaab5d79b200c90a0f926f9d02bf87c980b58d00cfd3f1d609ca80a00582eb3c4f00,
      0x6cada0b63ffd6328449a0014ab1fcd8ffe4bd1c0238003d8643413ff6cc407eba00027859a06ffad423e,
      0x4ec000e2304e7e008d28391af00048cac8c47d052c300c83f82c50e0d01f96d98f100d01829adf66d800,
      0x6287f99e024b88f0b72ff2733c5c5c7f22b4b3ee741d2f281e1f9fff65b54aa100014a3f0078006e33b0,
      0x79ffc13eae8af0042d327be17f7f0951ab2bfeb58afca25ff4ff41fb83004a5fa5225801285d7bef4010,
      0x0000000000000000000000000000000000000000000000000000000000000007ffc4361c683ffffe58ba]
  | 7 => words [
      0xd9bfec0002f8a82ce00007fff86affffe97e8e0800b23008544000a1ceb076000b029e28f00046f314cd,
      0xfffca5d509dffec1634e6efff3bd5813f80038f7ac183fff0d97a8e5fff1f34027d000bd3252d97fffd3,
      0x731a2000037995b500001ed51798000193b4024000244baa76002ac526e4f000187abc038003a59808a3,
      0x005cba44a0ffff787d5847ffb7ad2916bffd63c152fa000b45037f4fffcc5b5cff7ffd2f7dfb5c002693,
      0xd7cb000571516f87ffed323ce7c000d8f0273a000174b0384fffc46e80f4800b0374a47c005098d1a6a0,
      0xfb8e849f980050b46900bffec9c2eb05ffef46c1f92fff65d498d28007e38c9993fff1fdf3a01fff9fba,
      0x0297ffdaa9669b400148a8eb9e0002a3e7a6affff0f533757fffa75d0d9c00063dcefb2004e2b6e2a2ff,
      0x1b68b5a0bffff9489451fff9d43f8f3000092b9c977ffc0685b91bfff75648376000341d6bc4fffe4da3,
      0xc6c004cdbb15b20015967406efffc68ae9e38001cb13e23bffdd31e25b6000c5ddf34b0011ec5765b800,
      0x8844d2360003aa0cc9f0000015ca0c7fffe2aa710400085f55b31fffd229b8a6fffd2761a3b800403b38,
      0x360005e6847e2fff6faf0beb800a47bf398bfffabe4e702000a98a0a6afffc6dfb59b7ffefa0a3bb4001,
      0x681f2b70009d5758427fffdac97eebfffc2691baa000295088e4fffee89f49e7fffc578ae5bfffcda1a1,
      0xf00006e929197fffa3c487340005acb60b1fffecb5cfcb000098f72197fff55f120cc004658f2c41fff8,
      0x2a2e8b80049cc7b513ffeeec8d765ffff986c547000049076887fffeca7968c00014451c05ffffa9cc61,
      0x800003c0e263fffe9806d7600007e72152fffffefc4697fff77152b33ffff73d025a00218bd2eb100058,
      0x6fd43bfffc9ac17f1fffe44067d0ffff204d8e27ffea5e880fc0007b90b18a00094b38fb4ffeb523d455,
      0x000416c39edfffe7e70532ffffbd70b3680004ecc390bfffa4b42d720007e7f345d0001299d70d80009b,
      0x9835a0006e03a21afff88b6832080023e887614003f0af319a000471c8fdd000095a192c7ffe9508a104,
      0xfff57f787f0001f62b0867fff7995fdd3fff7712eb16000e625aa81000e7e44e1180065de2cd7bfff03e,
      0x2faafffe636fb3a8002a945305bffefb731f11fffd64da10b000721575e18000f6ccd4dbfffff2b2c69f,
      0xff7d51fb280009e9b805bfffbf4c9455ffff2c1029effff3ce08e480017d864c63ffe2afd7f120029854,
      0xa587fffb439e4bc00018780dadfffd2f16ccd0011b3b546c7ffe190c90a40026a51e379fffeee57330ff,
      0xfede20de400006c9c039ffffc7fb10300004c05e397fffefefea140001dfbad69ffffb0e7a490001632a,
      0xb63ffffb5b6b75fffddddb9a8ffffed54400800867feaa0c0015d58fab600126e2b0f8fffbcc514127ff,
      0xdbfe88adfff99896e2f00025a47327800270577893ffaddd2f8860000268c7f0fffff52720e7fffeb08f,
      0x9a00010e9745cfffee29ef3780020441f0bc0003520ce62000240d316affff06cfce17fffbf66fc83fff,
      0x000000000000000000000000000000000000000000000000000000000000000800006b9b974000019d3a]
  | _ => 0

private def facX (k : ℕ) : Table := rectangle 45 14 <|
  if k < 6 then facX0 k else
  facX1 k

private def facY0 : ℕ → ℕ
  | 0 => words [
      0x710e0000954bba5800453bccaf6000bb979fff7ffb64718bb1fffef2422b87ffec0b5a761ffa7d1525d0,
      0x6ca7ed07ffe873ed1920003d9a1ad67ffcd5683042001272fb3a57ffb69bc6d56000425043747ffdd6e9,
      0x0065b2f706dffeec966a887ff8816ac3da0009365f3807fdf982f3e5200269f6e65b7fea1f0d1d95ffff,
      0x259ffcb97372cd7ff7ad1fc9fa003710ca65d7fe4fcb0cbd200329dcb53b7ff6bf8dbc3a0011b2e3e328,
      0x5313107ff894cc90fa000b279599c800cbee26ee2000abcca73580240f1daf4dff3d4621c717ffd0652c,
      0xdd1eed374a00167919d2b80049b7818ddffaf91c33ab801a6b7c4505ffc79cd6f4680056a5a679a00052,
      0xb2001bcfeebe780064c773fa9fff86005fe87ff4f7ef6a2dfff299c45e07fbd30886b860017e6d298f7f,
      0x94245800edabdc929fff9640297e7ff361ae7706002441a7f937fee8a9b35f2003032b865c7ff80eb4b3,
      0x496c162420024331ab7280102a1e7451fff0443b64c7fe2d57391b5ff78163af4d7ffc9377cf19fff0a6,
      0x5ffdf168e751800bc74e4651fff3f9fae06800355e1bcc5fffc3ab51e1800456be18d5ff5ee03958d7ff,
      0x7607802b3b3c788dfff8cecc40d8017efc8de89ffd18ada01c7fd0ee5de4b9ffb938dcaca7ffa7f960cd,
      0xd13ea72a00129599a7b7ff95acbc95a000aeaa5e7c7ffec9541e79ffdd711703280025c60ba39ffbbb01,
      0x0006d84b0958002b03c160e0002e3b3d407ff9ae33fc11ff2413d9b89801abba7c0edff6f1f114a98001,
      0xefc80006940e499fffca14fa0a8000c84d4c79fffc6047ee57fffd6915b02000c7c89ce080012ce92aea,
      0x1db2c960001de9a6d67ffc340a7c01ffff1c200c37fc6f93c9e71ffaf00c04817fdd9946fd4e003caa97,
      0x00b13643dd800bb1614d1dffde21cfa327ff13680264a01228b03b0b80000e261269fffda6509b57fff4,
      0xfc8000dce0321dfff3f92dbb88009602086fdffeed75c93c8001df10ed3dffffc40a1ac7ffa9761ac920,
      0x50759dff4e851e7be7ffa761c9ce5ffe8b564e038010caf66f6600029e165c07fffe68e4f39fffc1eb82,
      0x081fda1ef8003169e9da9ff164b5c6887fdf9d35b20a0039b9fc2ab801171ef1841fff99ccb5e57fdc36,
      0x67fd1392f1405ffba227d51a7ffaa3722f21ffdf01ac50b800b862ee631fff3557d3998004b0e83ac600,
      0xdeb4dffdc8714ad78002ac81fb5dffbad65be89802bf3a5ad71fff8a82ae078017b1346e79ffd22e6a88,
      0x32cda481801acc5846cdff70dfd6634800181a79b96000fdc1464f7ff8f0254ada000a4469a987ffec6f,
      0x7fff9e5638de000c893b35a80005dce0f16000a45b7eb58003140d07720002806e4057ff9d023079dff2,
      0xa7d9ffaf653b6577fdda84804a2003c0bb6ccf80008d4524f9fffd2a2fab18000ce24fab1fffc71da2e5,
      0x843b54880003a05c57dfffbf8801fb7fffd2329a36000016ca0d57ffc08f4998dffffcdc94217fc6e102,
      0x001e4b021b5ffff72c99247ffaafb998b6000c01fd6a8800b65eedf0dffda7cda3667ff05bea25820121,
      0x000000000000007fff15a01891fffaf2965168000bcc5dea1fff43de15b480098344bba9fff04105b2f8]
  | 1 => words [
      0xfe19ffff21fa3037fb9c0e8db6dff2fe67869d80558f3d05ddffce2fb8c097ff6c760380208c84d85380,
      0x84bae1d800d7d307d91ffc0e7a2bc680364b6042edff35781fa11806818277b59ff7ef4673fe80222d00,
      0xfd0e6533762012aecb92717ff1c906ed91fe48415011e80d6fe6e727dfe3357940c2813ba1063386014f,
      0x9f6030233361948004ff47a9b5fe943b86e8380cf00e8069dff6e78842fb805f44887b61febba54ae2e7,
      0xd1c06c804779d6571dff316f14b0d7fac13b93256005bb0947227e9a20dbb45a0df0d1de76e8083a9a2a,
      0x6cdf64bb0dfed8c62f85e801fa05af3d2032cacce1817f168aae167a0154af9ae0d7fe7f6020101ff8d6,
      0x79fe96982491b7fd0e60135ee002bed860c98055083f136a0075b1830b3843af6d0cffdfe75e62d5a082,
      0x035127f05a37e0c16020776ad307807d0d819841ff42ffa2a768063dd508959fec2e98147f803da5e8c6,
      0x8942f231dfe5c837b8577ef2e0ff08d601f9348973e818367ec872e08e3f00fdaa80487bad495a010b79,
      0xe02a0b83556d7f191c668d6601ceb66763c7feeea1816ae00dde9eb42e7fa58ad2588205bdab13bd67fb,
      0xb1607cb32ade5986009ef38be987e7cb6373782032423be30683671067eaa60664598bd308084fe0a758,
      0x732d03c9fe5a02feb0d809ee7df0611fec2ed4b36c8016474a271e01fe5e0833d7fbd1b8c07de05125c1,
      0xff5339676727fe73eebdd3dffc63e815ea8065f36e38c616c719187737da41c5465ce0ed9c5c09117fd8,
      0x8707ff17a7964f60051e353cb17fece02ed77200645ec609c800517c2dba9ff3fbe9aab57ff675fb2dd5,
      0xfab77edfff106b4acd803f04f82aa2000eb2242ee85d4ef59e86e08275dc3b95836f5a037e69f9d260c5,
      0xebd317a7867ed387ceffbe036f16a14f28191b5ad9c99e2988cafd297ffd7001009e002b9ec132080089,
      0xe67fef5ea9ed3600d9fd376ff7f50423372a601b3927e4e37feee51a69c5ffd2c469712805c0b4215d9f,
      0x6f46ce0afec87cdaa805d061a019e01a4a075e827eea51cb2962018ede363088006b4aac5b2003a08ab5,
      0x695e48d387fb426f32dee08cedbe6a1080dfdce25dfdfd13b026be27ee32341f4fe0197ff2968781cdd2,
      0x08365e1142a7e066820103de80852e4487ea029eef25ed87f1e18d5da4201d706d43f37fdecb8191be00,
      0xc641a02080731cfb7fb97235951e054bf6c2d2f7cab678e7286009cd170eb67e817067a9c2030cc81f2d,
      0x9425359a7da2339a36da0eb796b2de57fda77226519fe94bbfcfc680a43f448989fecfd55ddd88016cce,
      0x800630c41d71ff3f9cfea8d8003d0ec47b5ff2b6a55acf7fe24ae989a5ffc7e9b20cf80638d337cd216d,
      0x67ee081f0296eea836ed02ac625f9dfa1abd977ff1662c7c5200421bbcd287fee1071fbe20062346cb30,
      0x1d036537ffc2305da7a004d695c2fe7fff779bd2d60003f11377280411ef609f20003b63828985d6a618,
      0xfeef7947b45ffd5bab054b805a64937ed1feaf7974c897ed6ca2b0a3203b58b7b73181a0d51428a9e2ac,
      0x0000000000000080151c7336c600528b75d2c7fefcdca3ebe00e602f74c17f4edf015b220194b17029a7]
  | 2 => words [
      0x49c5ff6b704631880b335d71bae02ebc7994df7eec1d99335e01ba6836bf4806ce127c9a9cfdc6db5edf,
      0xb6e3ae57ff0f31bcb82005dda45abc7f375969b2ca00473fb28c57e8564c1086e02f3fb1f0117fc2448d,
      0x007db707fadfe7cd6a4c10808cfffac60203655895c0b8008f029990e033d73adb217b746f8b16f9f6e0,
      0x291f3d661261a17fe19aa6a78dff62ac396557f281528099dff624ce5b8e7f0e665696fa045e18c4c138,
      0xa83a627f7728d078e20211cd83aa080711c4f0199fe5093772ce8343b9e26475bf6e0df5d6a7cbfd9519,
      0x8c9d9d0a4e053b31ba12b7f4dfe732a31f8c936621a681f9cdd8dec1fde9e1bb0af7ff5323e4c4e018d0,
      0x6a042ef8efd27806799454029ff7ceda45ae7f5788e82bb5ff6fd49ada06c02f535cac207f02f1e04874,
      0x8448e834ed9c80cd5ef33655b9f37ede992684ca01a78a48f3f7f59cd18c1b601bc17e709c7f98bbacd0,
      0x71cc0017a013d8c3820e82aae997ff51f70310ac6d17dc481cf00b1e076bae3b327ecd63a383f9fcaee3,
      0x5f523b1861af839661ccc345f3860eb19ec7fb8c96022adfb9d177b0ef8183afa5335a02f7c46800283f,
      0xcd708a29bdbc4651fdcae5dd1bb83ca5b3f9949f762d13bf7073ba10046809dee34e282237d35d45328a,
      0xb3cd3e7208062c32cc27ce38095ca020764152002e7fbe58d2ab3dfbb3ab80d6f8107875f2dc1f0ab6f8,
      0x025b37feadf80029256437200c6028b1157f00ac3cdf65805820918f98b513631a1adae176999f6680cc,
      0x83080541715d075fe604b541c7805eb94968a1fdc251fe41d7fef3a78f94601bf1227b247ffe1b120e56,
      0xed1229a0007bbe3d307f5ad75d61c5ffcff85e8945fbcab56f13dd38a83bcc166d5d67dea1c221f7d36c,
      0x752de940d0866b9784b559ed6a2c106de771ec4537486a150c4a31c98008ec908595ff85fa049587ff0c,
      0x8b803626c93161fd7e013a402820abbc8a425f6d2d2700937fbf59b3db3e021d975d4a37eebe09b73360,
      0x1f3475dac8463b9e67ea0e3076591f9f6bf27f1a839408ab40d9f084900d5b87fdf95ac0d21ff82a8281,
      0x6286be5ac815c78173121fd3fce601a5801cd910444205b50978f3182e4700a2badf763674ff757d1ceb,
      0x073a67528db0dde3cf2be1667d2e2da07015f52d6679bd283856ccee151f37b0048d8a7fd87f17ec31fc,
      0x95569fba5c16c4af81103c6f57e5ee8cf6362528a27bb44a4c9fe0819945d283b47df1bd69f80cfa3e55,
      0x3b3590748b59aeb10eb9aeab147fbc980cba3347d2e06dc745a3d57cd236272486072a44d318f7fbe392,
      0x7fefc8ab38fa01be1d0d2327fc188846f8602d2daa5f488010402f28d600d64c02beb7f0bf8657925800,
      0x3d0dd3b16702a6e6d60944a675221c165b79828050bd3f4d31feb9d4dd1098054c3f65139fdcade3a3a8,
      0xa6bcdad800a7fa463c1fed9acd54ad801a8015d261ffdea2ba64d7f5692559cb1fffa2e560555fb46568,
      0xfbe501f6462022010ef4d37eeea38340a6076ef875970866420dbf9ddec18511fde776dc639bb27aa0f8,
      0x000000000000007f9c1a2c86e5ff062ae76c08037f46965b5fcfc4d6a307820800cf4d2df77fa4712a37]
  | 3 => words [
      0x33fa005fe0aae597fe6a814fd49ff40d33a6c47efd64918969fe4b1c6ba287f717b4c560a5435818f625,
      0xd4049aa803784998dee02fcb9dfad17fe595993f82027346e2543805fa08a5eadfcb2a5b34e27ff77c42,
      0x034499c3b2dff0ec466c497fe6bf69501e00e28ce76377e4e8e0cf1d6003052f31ba86aac77ef70e1035,
      0x2a210c00f1f908806869283b4e03dac59b5ce7f41504eed860166c8f64e0802887d6b531fe331c2123f8,
      0xf1d2467fdfb52b2931ffc2a145816805ed9b7d65a010398f5c107ffbb7dd98da682053f18f586389e108,
      0xa7e3193ca9f7b86195181804f70fce372002c31240dc7fa0dc33b3edff842bfb11a8051184998f600b93,
      0x99fc8845ac465800e039d8c89ffba00bf2c37ff2c5cf5f4e000925856b2a0a9f0546e9df25640ea48792,
      0x9688c7c607f559c222235d59bc4e806026470b0dff02451e6797ffd341c072e008155cb99c7fb973f826,
      0x56738ea92039610b71ca804543d251ea041853ca1fe7dc0280d26422ddc15cddec820c8a7be2ee0291b9,
      0xa0d2b4aa6d187bc10d2b9a7218923b185e4806857a181b6018b7b0c28a7f2a016dc5e9ec5f12fa4c67d6,
      0xda9d7f15ab928c7a00866febd4980633b8113d9ffe7c4605be8bef20d6612239603dc7f4e84d7204c131,
      0x955afa51f3ae7be3d3284e44e4938a1f2911e1c4d08002c03535cdfeca52c27187fb221656d6201a2282,
      0xff8d2aaa78480394dc1e779ffbd8b47c857fe535a1bf52dedce9a5aa56ef4754f60968bea6f4f11e7ea8,
      0xa9a7f6c280c6066029a646474c7f6cf931e0e203f4647e713800465b3aa36004812e0b56801f8cc59439,
      0x8a79816001aa831cc37ff91629d4b2001cc121252b797ebc7cb8e4b9134fe8709f94d0459125c5e7c72b,
      0x367861e5b57510646ca3061f34c3349208f8867a538acebed3ccaf637ffdbec3ff2a00132a35b687ff54,
      0xc77ff9eda9e6da003c00920467fde54ad5ffe0f5de41664f816177bd1979fa614c8b48d809343578a75f,
      0x51133a325988f57b482143bdd43a606df03dbad77c32b820e4aa210b74e7964801ceee218a5ffd57a31f,
      0xcafd45e8c7f31de6b3675ec359712e8182197cd7e425fe0d646384b7fe5098dafde05534d132c37e1728,
      0x48c31294c4e463b50d6f43f984eb75019a320d1f0eed8ff7bd0dd04ee02187884e2a978066e245373201,
      0x0eb49fec1426bedb7fb3750b9f9a0674410ed0e7f427dab9d21ffd3e17c149808713323b61fe7cfc2553,
      0x142d5cb26ee68a03919e8b0c4ea92ea7e9d1dc9e809f5aa2546cc784f6883741cdf2ed3ec74be8000d8d,
      0x7fffc70e3d120053b6b6bd2807fdd8bb865ff0cbddf758802c729907bdff7f18b24687fd3d0283422df6,
      0xb41e4b56b4adb109f8f29630989c631296b3bc7f767cbe764201f68c312d27f81fcc2c5be03e825e463e,
      0xd228ed3800008d32f1e013655af9367fb1f6db38760029786011c7ffac8f75585ffe5050effab7a4b6f3,
      0x1637971cd29fa44d3d473d80979da074edf3748a59f35750e3fcc8d32215fafe79d88fec27492998ec76,
      0x00000000000000808e1f15bb9200b7ab0cb8d7ff3498f916a0163fc3a9267fedafb5ceb20e15af04e5d8]
  | 4 => words [
      0x48ae00ed95ee09c7f27b98ce661fc5e14e674f81471d9920c9fe81476b11a7f93eb9af9a5cda868e4621,
      0x29d8b3e7fd225b873c9ff1fdf9c09980f6e208c8ae007f9f23cd68168ec8aa861fc2f1a55ed3803f8e73,
      0xfee9e4964ea01af105907c7f79dbeb57f9fc71b71d4f38041788e1f59fd4a6fb922f7bc21c860441f671,
      0xb71f7a1f9139608005e0c1f5e5ffe3fdb832e80f8e2bd760a00d7e51955380f36f30cb21fb345fe23117,
      0x05b75e808093c6a8d5fdf869c75697f9a46b1684e01ab9b416637cb780a66a11c1ac354a78d7bc8e5c26,
      0xb85aafb742055c3ffa39b80eef8b35dfa06d97cd6cfd7e9309db048a01a4080deb47ffa5a91e175fc9c1,
      0x45ffb9a3f9d4c7fa51c1117e600a4f1517608082f993872a004868c965f6b72d27ca4c208cf7b34ea174,
      0xc4c7e81eb32a7c5ddebdea8f9e8d80b976e235ce012bc28da8b8027b352282dfed177a764780afdecd9d,
      0xb834f4e45ffe3258b3f07d63a3c85aa209ae0f4579881d44e80c8fddb0ac8829977e5670895251ff8b71,
      0xdfb13e0eec68819ea7596b8df075ce9b39b80557720fe8a04e937616eb7e5146eba2b9f99996d41487b8,
      0xf7fd75ae44bf6ad2023d07a650f7c45f32d2df2089f2e1b2b37d427500893ddbf81a7644b7d0c5de0584,
      0x507f8642068d1a740d57d57c0b0727e08211e94326804023869d56040fb5c7a0e7ef02ad0b4be0f7daa4,
      0xfda41f702d180093b7f3ec5ff56e3d191580fbcceeb3857ba9d3b672988dc6ca3ed81af3f9fb372180ca,
      0xb2380566f503369fe8b1c3ce33804fd3083591fda70a7e94d800d82b4b189fe5d057898f7ffdc3f8a7e5,
      0xe541b9dffefbdc3b2880a1f6a21e5e00116aff7ef5f6d1d0cb9a9d44b31d87706dbe0debd72e21b92132,
      0x712e744db286505f7213d9ee3a6165f8a76cf0d3ffaf2a0e44c0d5ed7ff9617f34c6005ef64425980129,
      0x927fc2fffbedda028822b23ca7df1cd61bc69f74364560ce7eb5dd2f7fa2046c38645508043503dc36e0,
      0xb07baddb112ef0dae7e7a4c979011fd0c093f3ed81e261e749c1ec0c7d189ba80073f9e23220086d08d4,
      0xe9f8cd4c17e812cfaad49ff73cacdb717946f9decbe2025d2b11e937da09d3ec5ce07c007cace38214b2,
      0xd7d064250fc3dda3eff40f937cfcebe2f669fb174f22724819cae328b39f09d710971f8038a69e47ae03,
      0x97c7e04251efb0757ee301bd42ba0bbe062e33d7583ccb4a77a02d668bcb637c2e3a58ba4609b80b5837,
      0xfc43459a88e366966771afb77c00f1d80d89304066e054ed7c5f657d529330eaf607eaee25ae58041eaf,
      0x80102dd72689fe4fd6bbfc67fc41836c991fdce654ee8b800c257c52c5ff932b6c8188105e1ee0ae97b5,
      0x922dd4698089f546dc241c8379e2197cd2c631804ebc001dc9fef773843988040df554905fdad02abc92,
      0x7c6f23c7ff581d4241dffaaf83e15d803c632aa1c20003f98d1f280a3134bec5a002c41eed1a5f65fe16,
      0xeb4a96a05ee048fd7b47c28039987237fe06e2087f820865d55d96359ece919a41867698fc7e002ea093,
      0x000000000000007fbe3ec308d5ffe8f15e35c7fc8cd4fdf9601a4bb825b97de338f95229f829507b0a47]
  | 5 => words [
      0x8b6dffe3e708c6d8041cdce7eea00fcc1e412f80c1fee66d6a0105c7de37d807adcc7bda209041fb5611,
      0xe142ccc7f98d57e2371fd94361a27f7ff538ee61d1fef83f89b297f4a6057630e03fd2a8a6667fe8649e,
      0xffea0b112d5ffaeaa501168029bfbb70a600ef13ebcd180e75a9be18a010adac7d418117ac206d160184,
      0x8ce0158730f7517f9d6a7d9f45fde4cab76827ff5a81e07e9ff282cd74377f859d038866037a95c72037,
      0xea81277fd4fb5b617600cdacbe16b8018f2f1ad55ff43554bcf3817a17377d2e0ced8c287af80f9aa201,
      0x59a7cb0081fec5d72e02b7f76131c5569fce074b2cb980abc5c0d499ff4438aa3037fe87fcd752e01c93,
      0x9a00a07f45c958020d977d86dffac03f10fb7fdc665197b2002a15492ea847ab96b2ea5fe05dd4b4e682,
      0x224ee7f7d09208166031408c70517fa88667866dff84b1dcf057ff9c5591b160024add60107fbd596174,
      0xff47e1665fe98930c4ba80d816c06cedfaf289ed7fa802f6e6d96320ba1eb00202807dc1d54a26000a26,
      0x20077c2a587a7fd1ecdb57a202f14e17c577fc66926bbf9fdd671c931c81038401a0f608dad8e9c1a822,
      0x0c7783ff19545b49ff0b813bd8781389570d12dfcee5b9686e7fe9871e29d60754b3e5cab8092d62e6a8,
      0x847bfa39fee12beef478075f2e4e5e5fe7eec691027fe94874de2dfef2bd5a974807955639c39f9b1a76,
      0x00fbd929b407fec7c7131fa00501e108a77fadb84127e2187b06a4e557e88481182d60e6bdae41537fda,
      0x7e47ff050980e52004422e3f3c7ff1b9539006006dd772a147ffa0d3bcd5a007c1531b0e7ff7bcd58fbe,
      0x57ba19e00029fcce7b7fc764f2eb6dfff51cc869c85f1cac0daaa07e0b48765f834c9ea1a6d5f9eb4266,
      0xecd8a446597edf095b68a60323cb24ec181b0169bdeede2c10c6c72b800293de5e45ffdb5be18c27ffc4,
      0xe48018f5844b29fef815b4b9c80c7b6d9ff5201900b8c252804f88640ebdfeff26dba727fddb3c65f19f,
      0x51b88a0ae4455238f806b0e42ac5a00859cca8647f8802cc9a82032ee51ad367ff85379245dffd816761,
      0x3ae9997c280e802016ac6062f548eed48298c5e66235fe4ae9c093280cd415d5fddfba4dc140317fff5b,
      0x07ffd3962aa0e07dbbe6c488809717a0b42a00786bffda37fcfd28310d602e1c68e3607fd343423cb5fe,
      0x26d8dfee9712717680808a740945fabf2847dbd840a9fc36669fedd6ed69c7813de613aae5fca007b8ac,
      0x93c322477e87651845220e55fcb26de7fd5c2d6ed5dff2552045c0807591cc9e75fe89c6571b87fe88ed,
      0x7ff9fa5fa4ca0080f79db0a8003d01b5f4600fa1cde6787fecc521178e003d69e8aed7fab955eeaba188,
      0xbd5207dc1094468834b4b42d77df9eec1de7867ff220cf1932002bb3800977ff54c4f733a006d0fe650a,
      0xe69404e8003d64aa4c20000ff548927ff300356ef9fff70ad87ab7fc6d16b7345fff1808c3b585f328c1,
      0x04f914acc29fef2e6c5b7f7fe20b826ab1fee2b9712d57ed94289126203699fa875481b957aa9809e2d0,
      0x000000000000008008ec2dd215ffff0a66b668017bc53a6b9ff36b3201f880cbe43edc0a0156fe83d838]
  | _ => 0

private def facY1 : ℕ → ℕ
  | 6 => words [
      0x0a11fffb0fd0ef67ffea0bed2c5fffcaa35f0d7fd48751b9f5ffeb2d4af387ff2d6016025ffb3b867f6a,
      0x93d0c67801440a9de3a0064a0431eb7ff5bca4a74e001dc9505be800fcf72c365ff9072cdebf8000f891,
      0xfffe0d688d1ffff9e5caa27fff3c53e5cdfff9ee324107fd711d84195ffeeda45ac37fed7fb5ed11fffc,
      0xcedfff9ff7a9da8011a4e39bd200548f2b2fb7ff76d8dd1560017d3f1732800b7fef74a5ffa275f6cdf7,
      0x82656a8002ef43a5d9ffee6d8fab77fff1c2a97fe0011b2b23887fd699183c35ff55e0aeb5a7ff186f00,
      0xdf38d3304600175524536801138b4ee120054221e3647fed6969bab600142aa61478004bbb80571ffca3,
      0x8dffdbc2d22577ffdd1233e4a00063c7d0b58001a0e2c4b5fff93893d0e7fb699cd1142001c2cd4a937f,
      0xce2e7800890474465ffee37c83f1800bf4f96ffe00211dfe8367ffc9255948e0006d8ca0848006dfcef3,
      0xe3994dea20025e45a9fa7ff4cfb8434e005de2fce6e7ff2a8e2ca6dff3c6d6e24d7ff79ca85181ffff10,
      0x5fffed85adda8000fa464ed1ffe2aaafb2e800433699bf6002258195867feac015beb5ff3787497557fd,
      0xbd3c7fc2ef81d4ae000f017e5697fef848fa822002bea2b77480051cfc380dffae5cbd7b37ff9d5c2dfa,
      0x5cd36416000b1d994167ffb83dfd8aa000ee18208c8001470077b2000ae4d3f207ff82d0bf64a0066ce2,
      0xfff01c031dc8001aa580dbdfffa552a8f480044d9addd9ff0af7b3864800d907f5111ff757817eea8001,
      0x56180009200f321fffd168ca7880009613dbb1fffbd1e720680006efd4ad9fffa53330118000e5c6a4ed,
      0x3173191ffffdadfe5e80033318d0420000b93f0fe7fc54dadcbe9ffb3155969c7fdf9c5c3962003b3264,
      0x00adf859a7800a8037e891ffe25b4be007fef3cccd6aa01203f903567fffe090d60200026947b0a80000,
      0x457ffe5836f13e0010f70bd6b7ff443a0842dffefeef915f7ffc480cd0f2000b9dd231380020ad987ea0,
      0x922a21ff500cafb677ff9a6df3095fff9445ffe78007b1fb4665ffea9db08da8000d77ec0420002d6832,
      0x1aa5c272b7fed4baf5315ff69e2fe3c77fd8f751a9120027c56e5e67ff52b4620de00517c5b5f47ff6e4,
      0x5800391a0b40dffa4b1f80247ff99ae7f181fffec450f938001455136bdffe3f1d008e80031a6a970200,
      0xeffc2000b5348d517ff78706a80200550cd6efa7fc25cf6b492001277b3c777fef47f45ab600311221ad,
      0xa40e60b2800d9355ed5dff76815669c8001c7221d92000784a7a947ffba189bfce000e4f2034b8001496,
      0x80005d5966edfff9ce4ec17800047010685ffefffcf1a380019c23cc55fffbb908a3580046d34376dff0,
      0x0a51ffb341f6a067fdfb4df3eb2003b2c516b380008280af9dfffe751f7b98000634e5b31fffbd17f78f,
      0x64e923f7fffc6a560fe000068a33b380008ddb95ca0000c499a208003398cf1fa0000daba8fc7fc53bef,
      0xffc51f94e46000c88dc07a8001a12bd00a00090d11510800b41734ae5ffdede266297feef1eb504e011f,
      0x000000000000007fffc40d576dffffdd7d3777ffe7b022ea2000ce76ed167ff3fc05e2b9fff3d0449047]
  | _ => 0

private def facY (k : ℕ) : Table := rectangle 46 14 <|
  if k < 6 then facY0 k else
  facY1 k

private def rem0 : ℕ → ℕ
  | 0 => words [
      0x0c4b82611180800018824502b1b250d16375a96f9afc882480005715ddafe7b220d164fe7ab2b33fc790,
      0x999a807fff1004338db846f07ffd9aea1674f94310800068db75c32ef3d8d16564d4b82488479080017d,
      0x7ffd9fd38f556fc980800073cd6cf5c5a4107ffef6d93b06a3ee30800132f6ca56504ab0d164bc0601b3,
      0x38ad42e3aacc7ffd9099636dab10107fff1676a06290e56480008cbed39c229316d164ac60a9fc528bb8,
      0x38d8907ffef95b73b1d6af8880010374f24a187e86d165a67505e91e40d07fffc6f92d502936188000d6,
      0xd164a9336a16ead4f080004a5755d6c0edb08001b84de5f762d29a800086c927bfe3ece880002a2596b4,
      0xbb920204e6547fffed21374760d60080007afa2d9f58d7608000ddd4ebfd6c34687fffa1fd810a88e198,
      0x9348d88000cdbf6f835d5338d1647adf12b24171b47ffffad851170b10b87ffeec224c4d5847c88000f7,
      0x7ffe6d048fa1a312228001d7f7df8241a5b880001752df9b234e4080003ebee6c80002608000baec3e74,
      0x93ccd38c971080028aab1bcef9f200d165d175903cd5cad080009c4e2ee4bc552c7fffb46b134dd7f378,
      0xa816e080006794407b77e3b07fff241cfaf74df9e07ffd725d5ebb79c6607ffdeb8b6eb1281d807fff6b,
      0x80009bb18f5ab7b420d163f85c7b9a3b9c807fffbd30ed45e58c4080005123d8d1abf9e080008a29262c,
      0x95d7aff794107fffd46bc879b000a080036c100e97cf5ab07ffe4c7408f9e2935080009a87524366ce40,
      0xf8abb0800091f1cea7bd40807fff2f81064f8ab4707ffed91ee31f3e42e0800040ccc6c5a926f08000be,
      0x8000f7f019aeb925707ffd7839d8afe0a830800012dfeb467d7ed08000daf75a24cdfe00d166d9c223ce,
      0x1b3452e92af08000e599c233b252d07fff005e6301cf7b207fff4d022b6091a6c08000d398acc4ba77e0,
      0x7a41807fff301b7e58b74aa0d164526527bbe86d907fff4a759a1e949d107fff8880a66aa70b20800077,
      0x8000c8448c48dbb64080016d31ae9e79ea9080020d24eadd49c1807ffd48bd943d7460b08001a20af9df,
      0x7f8807b3b5e0800073c16d81c755f08001103e23fbd2c4907ffedb833999d2c7807fff597988d27e0db0,
      0xa6f9408002313a16301a27b08000eb045d5b0f4080d1643b1e690c8cb2f080003cc184cd852be08000ab,
      0x7fffc827dcd3cab9907fffa0b2b9f27513f080010bd2198b651ca08001a8287f51fc87607ffdf2e7e534,
      0xf658a7ead8b0800077e13ec2e2bf307ffdf26878ec899a0080001dc3d8fee45c607fffbac168fad69320,
      0x000000000000000000000000000000000000000000d16587b4ea8af32b00800004a845758317d0800094]
  | 1 => words [
      0x54a6b1bf22807ffc71907e87e3e190d1733292ceda06600c800313596270349e90d169a17d8bcb4a9a80,
      0x319eb8800260469b5dd898b0800c3ff3513d10bff8800273c01f93b62fb8d16518e9ba7a4871587ff7db,
      0x800775d1314eb88ad0800014f869dd5d9b588005046c2c32dbf8c07ffd20b9d3f331f648d16d7a35a22a,
      0x90b48deb4be4800b61f8525853c6a88003955accd828d7587ffca453ab3a1fef62d166933e8215f7f8c0,
      0xf6e9f08008a016854fab57787ff961e0e1ec55382cd1644b8e1bea4157a47fff81a613c88899087ffc60,
      0xd1692b6da8d1d657b87ffda6bac7e05ca77c7ff5316296f717be7c8004ab6d8d5e4509a87ffe22bc0399,
      0xcb2e3c2cfd987ffbe8e7fc8b8eadd88000eeca3fa0b4ec107ffb72f1a662dabe588003a86a6e3e04fc78,
      0xafa3b87ffa1c08219c581520d16c7ea16beecb24148000d4f47bf012dd7080037416ef518133b87ffac1,
      0x80092d25afd99aed387ff65c6fc63030e7207fffcd7b413ab06d00800153ea4aa0e4c8a07ff9e0a20671,
      0x620103918ef07ff6a15a30262aa3f8d164fb30172ea167c07ffb3755df21f0c2008003131417e331c3b8,
      0x926b307ffb4ff0b520d231187fffcc16c089f68f98800e9372c3f7c1f4108003f54784dc8f04708007ae,
      0x7ffcd9157e55921440d166e35ddb18e0dca080062d84389a37cb908000e8048416c251a07ffe198afbbb,
      0x25eb44b7ccb880008815ce258ad1307ff46c26a132e6b06880075c72cebefee0807fffa5ade10376e260,
      0xfebdf07ffd22b55da10b93d8800534994e940ca7f080055b007726e69be87fff31506bf4c10f307ffaeb,
      0x80023f474fc09473508006f20adb1e76f7588005b9f75cb2ed9e807ffb06e72c0db4f6c8d15c6bd54514,
      0xe56fac8e0eb07ffb1eb2df591f3ab08005209f1d352844408003750f487af1a7d07ffb6d0125ca4fc528,
      0x6f24d080050b3caff7a22940d16c24f82989dce7a88004e027cde400566880058db3687f931b007ffbf1,
      0x7ffc5880ac31d775007ff88b9321af72c1987ff885fc8258a4d80080095c8155d1f095207ffb2c7eae1a,
      0xf12dbca2e9607fffd96ed4824c3d287ffa6d193e1cccbb6080072a73c804e41cd8800295609ccc00e900,
      0xa14e207ff61c3208cee400787ffa326626943707b0d16cd4faa819895f407ffcfb23197eb5a1507ffe5c,
      0x800231bd21545401808002b4fa6060a367a07ff62fe4b3f36aad187ff8d27f7101bfbff08009b2bb919b,
      0x107e5349e7d87ffe7a577940d661988008e931e368543e588000773894303380c88000482a6349d12760,
      0x000000000000000000000000000000000000000000d166ba19fb2b9eb7607fffe861745bc2f4207ffb0a]
  | 2 => words [
      0xc6649538e9c08004d97fa9b54199e0d15bf15e4b5a02a6b47ffb1a76b1647d9c80d15e6f272eb31e8390,
      0x0661407ffb7a9cbea85e45107ff24df3393deda7c07ffca423e785808208d162e0c8d6430875b0800962,
      0x7feda9efce9b7b23708006f6396b162b28407ffa8b1f6384bc746080017f8e8e1e90af40d15e98f0a966,
      0x39197c191c9c7fed79a533bcb56c007ffebac7a10c1288dc80067c73552fa5590ed16646a35fbdb0c318,
      0xd055207fe8d0fc81ec9ce928800ab9aaa325fabcf2d167a5731608f915888001377720790cf488800983,
      0xd1625fe15181d642108005bf57a660c60c288012da5b114f0cb50e7fe34d8a8fcee9a368800e0e4cc360,
      0x3dd2ad812c5c801ae5a0383a0204507ff019d8f5e4e80f008008f89de4b05108187ff5c732e05ad0d1d8,
      0x2c5738800ac4fc89f2df9128d15a3cf5e38992b3147ffbc69e11939ce1b88000eec9dcef724748800821,
      0x7ff247a2bd4165309e800ee0e81a22f45268800393cc3aa9e225b07ff8b3320fd8004ae0800cd868e511,
      0xfe3360e20b10800a789b93ceb58b20d1613aae666bea19708008d93c6a894244947ff8a50afb227258d8,
      0xa00d708007235bb0941081d08003d742297f9617507fdb512e7993e94b9080086ba826a4ecce307ff43f,
      0x80069ecca710c76900d16831c449efd615d07ff4e36f1b2591dca07ffd2b140a33af76608000d3f1c3fd,
      0xe64cd4796e207fffdd71826234ed508015142713a1366be07ff57ef38e22d7a9c080014300c2474a02b0,
      0x55c72080040d3df40720b9907ff5ef70668d519a707ff9e05221a0865d10800060584216597430800761,
      0x7fe6af51e83f1128308004c8dec57ce15a307fe9aa42221d170c408006a13fc446646df0d172499f9576,
      0x33f422f4ea1080062cb37ff37d25407ff965d46c4b65cd007ffe8b63829693eb20800ad5ec9dce407340,
      0x7b3b307ff43e73a92185a780d15b4cdd59dd6c19d07ff9391be304affb607ff71209e23b96d5408008db,
      0x8005d21f44c2bb2800800a2a70f0cc6240a0801cf7a367cf4504407fe581bd7754c75d908006a4c29eee,
      0x056a47c12e207ffdb95a8af52e5a9080082834e50ef916107ff4a306827fa1ffa07ffeda6c6bc85bd870,
      0x122f70800cd9271fe09c59c08009b891dba5920e30d15a104853cc6963f080090eaaec93ea4bf07ffe9a,
      0x7ffa65edad7fcf84407ffa7e5c616713829080138b6b5b3a572e80800b3833b8bd35e9307ff0c7a81c4a,
      0x890602ec70507ffe58f504bc3276e07ff737ed416fd9da607ffbafddfaf99aa83080022e25ebca55f800,
      0x000000000000000000000000000000000000000000d16132b20f0c47a9208000ef53cabb689010800a89]
  | 3 => words [
      0x753bc07ef76c7ffe24167400998048d15e59b9e86216cb4c80011ac04141024500d16a0f502674a5647c,
      0x3932f4800d45a981cee5cb207fffcda0400e51d8748000758d5c5fb1452cd166925a5b3bf98c20800123,
      0x801d1ba678f88784587ff36f37e6e69e7fd47ff49295b70328b0147ff8ba3873b39ec1d8d14fc67e4d3f,
      0x2dbf5ac2721c8019ede4c22430cc307ff20649e1988a026c7ff936a81c6facf716d1688c1320c81341b4,
      0xd0a7fc8022fb34b1994cbb787ff44a61584269f50cd1608614d57836922480029533c878dcef547fe03c,
      0xd16612e9c04f6dc6087ffaee4cd95a87bfb87fee7dbde4fcf06d78804ac05552c59811b07fd765ef431b,
      0xbb4a2babbda07fa84b59f292a542648035a8f4d3c361d0187ff7065b4641a2aeec80165e88aadb117514,
      0x0ad5687ff8f1f8f906c68be8d16c100b3cff72d63880080de44e30390d147ff78426d17d5cf3a07ffbab,
      0x8008c42aad3955c5e87ff5bab9d9a88570f07ff406dc71fadaa71c800e1dc73700273ba07ff300d27531,
      0xcefc760e15e87ff1522282089e7ed4d16fd2f171f74483947ff87fad91a1f33bb48008b87efb63cb9884,
      0x46049c7ffce33334a07414087fff0f25d41ca354d4803ee569ba00f32cc47fe59d405d737c53247ff7f6,
      0x7ff8b75223a9a6b778d163ccf8115c2503a480048239cd7eb643908000cc15ce71148db4800245ae45fb,
      0x01313c6aae8080024cb190bf2a98747fd5d59da77aa71ce080129a672cd087bd047ff1a26e7a6749c300,
      0xc694287ffdc4986bd3012edc8009fadb1d454fb8c480025a1c804bc278448000edfa2a772d22447ffa49,
      0x80482f9b52450360887fdc9186a085a7389c80230ab0c8f941be8c7ff88b4e511d3b0f48d15effecd46a,
      0x710beaa052b47ffd508bf219751a408003cfdb9b40d31a007ffd0c957df688fd0c7ff0de1e9835b4930c,
      0x24dd88801812db5cde5a3430d16ca9e9581f976c10800341dc34cfa34d948005288661c54f6d547ff961,
      0x7ff915e7b67de6f3a07ffb25d46270be72ac7fa8d18bc7fffd93b0803e3821338c3fee5c7ff97009f210,
      0x12837fef673080017994e13c9281007ff8afa2a99817fb2480072d59588e77611c7ffe2d6f148cf0d0a8,
      0xeedafc7ff4ac1f8d1bba3cdc7ffb3d1876384757bcd16d3be52dd04a81ec7ff39f4798918d0d3480040a,
      0x8007057822f4e715588004ae7722d8beeb307ff135f6a95cf4f8d07ff18e4593c8b3319080114ff484aa,
      0xd2513bed96cc8005e7149af088888080007acc9d3a6bdfe08006cc2fea3d4e66e47ffbd847ce733f7278,
      0x000000000000000000000000000000000000000000d168f3661454b9afb07ffc82753491f11c747ff7c1]
  | 4 => words [
      0x6be1663316107fff6e4277776fc7c0d1687b87c3edeed82480001ae9876599c4b0d166209a38e0210da0,
      0x4d92807fe9a6a8dc1fc4d0908006e46bd89ba5cec08003648b9db280b478d169f88dc090318ac07ffbf7,
      0x7fe1f151e2b021b5808009b98b0ae92a2550801e1e21a1a520a8b0800f981ae6b6390850d1a6caab0c70,
      0x3c4dff410ebc7feb14d7f19ac74fd0801ca80ff68741ae5480051a540cf35ce3a6d15f0e4fbc52066dd8,
      0xb7afc07fed24a1d2812661088014078e784090a22ed16ca3d5f486122ed07ff9be873ef7b19a988025cc,
      0xd1647876d6f22db5908000413ab9bed00680800bdba0fdb40906027f9267a736d38f351880356e2bd9c5,
      0x6c5f8a658e8480ad8c18cbc68027a07f9cbe636e9f177ca07ffc57493a1545ff387fd54b3043c9cfd548,
      0xc7c6b87ffe6e3031d23c76e8d163640b7005aa17a47ff874ebf546b6f258800ae03f0b6c7531a87ffbcc,
      0x7ffd4a54b8b62f71ea8000d852c89b605038801103a4d3496de3607ff0ed2a3d15157d4080094cb6cbfe,
      0x9026d71332d0801822818e4e067d20d15d04ace5114c8fa08004de727882b3365c7ff7d7e1802073ebb8,
      0xbad82080003178c3a53100707ffd29c2e987aec7207fb183e2ca5a3988208024a2891a24686b708023a1,
      0x8004e516d4e2d10940d164d2c1b10b3f6b3080013a324ea16c405080010c413093cdf5c07ffc4ff8d325,
      0x7e4e8d8797207ffa3fa50a52643a80802c3eeb866c210c207fedf91e8c122398a0801b6e4b25d5185040,
      0x615be080007ae1a96a07aab07ff9e4423533f554f080015d13cf695f24e07fff29cc43b370d3c08003cc,
      0x7f93417b367c9641808033b45af00704aa807fed6123e4c629d9d080125eb824e67400c0d1660696a027,
      0x17c204121500800084a6c33decf6e07ffe4e341233b65ba08002ea4dd497ccb450800cb00edee17d8940,
      0xcc8e607fd3bb2bbda60bcca0d1630607c2ba18391080017df2684841c3b07ffe1a2da11081d5707ffe1b,
      0x80077f37f3df5bb9e07ffbd339dfa2ab150080ac61a8b568dc8cd07f988b1d1ba76b85c07ffb3412ff6c,
      0x59640972f7b08000442803dcc56ec080068fc0dd89d5b1607ffe8f9644a9f75870800138a658df203f10,
      0x8918408006c11d5d0a20a5c07ffc04df39697de880d164c989f7ceecf700800931cffe2d0cccf07ffdf8,
      0x7ffa14192b2e85bc107fff39d6e843ca08108003cb5deb5ecae560800f82a64a8c0ae7e07ff1b3b17525,
      0xb6373b0781b07ffbb1b647ab4b52c0800542ce91a619ee407ffc5db1f60fb17ae080041b423d1e4f2100,
      0x000000000000000000000000000000000000000000d16669c9a59c4bcf30800588a0d2473ff0f0800052]
  | 5 => words [
      0x59e515ce37b07ffe85a78b09cb5678d16c2546d1a7958d1c800284ddda870c9420d163ffbb16a7a5cf20,
      0x014240800f54fab7276120508000bd1e2a53776fb07ffe6ead3974a62d28d15c8452685e5d0b107ffcf8,
      0x8019c27e0b66d2ed287ff859c70222a3b1407ff80bae5cbcc85aa87ff8717e8b11d6e2d0d12aab2b6141,
      0xcb56167766247fe8ac056f016b72907fefc5c0e3255b49287ff913e8cf49047e42d166e07e5098c0a9e0,
      0xd91f907fe7da17f4e138aab87fe0c3455c5035fd64d1612958c59788b6d48004d29a03b09460b8801a8d,
      0xd16650ef85270b94708003e6bda6696235ec7ff8e123fd22187744805c956bec46d6d0b87fdfc0533341,
      0x4aa5341e9f907f23f6b870535143308076a49685d5ee8740801644bf2cf06ad678803a1ff9f078998d58,
      0xd9cea08005985d47f9359940d16947075ec7e2aee480042cdd65986d86f07ff7260a2113cd4000800a0b,
      0x8000d0e7748404be408002a62cc23879f1107ff58dc1dcef2cb288800775da75e74eeb207ffc3af0d163,
      0x12eec300ddb87fed584aafb49da730d1691819bd30e95fa07ffbf35ea4a7d5d3808007e8fe6e60223158,
      0x8f80d080012089afe40356588000e92140e5c515a8804c5c06c1436f83e07fd8ff9bf672956bb87febb9,
      0x7ff9bb302f5e069d08d16662af871626d8a87fff25290c7d590a207fff7222f595e13c688001803981f1,
      0xec008376c9408003fa340321cf2e60801698efe537d772907fea1a1714b56a4d907ff1c8e10a8930a000,
      0x7f56508000024e3018e1e3388004071051b7c717c07ffda88c96a2289cc08000d79e1ebc575ac07ffe3e,
      0x805d77259f2b68d7287fe056b892b0231e507fe7a8f1bc27dfc9787fe0b1c99258465668d166200dca89,
      0xd6c8d7f7e2787fffb72224429e61487fff68695a17c8bd287fffd2feba0136ca907ff8fa6047ead7c7f8,
      0x605e28803a85382724ddacc8d1639b8b1356e179787ffd0e38859a437b88800015fda1c0476470800779,
      0x7ff884a4c39cc852188009ae07e9007850e87f2427d2f4f3a22e38807766d5dda86b3c0080164a8d690d,
      0x19ea74e9c7c07fffc415e1e328b3a87ffb69c9a27224e6488000bba215ce5ff2208000df39db8995aca8,
      0x4b29587ffec7c74ab15bb79080077f6931641a2d60d16324fcb90450aaf87ffc6963c31479eed87ffeee,
      0x80043c92b0886388f87ffe15c37fd4e92520800100a455b9bc9fd07ff7d4b47f8e4636408005ab1841ce,
      0x9607773243f08001642cf804cffe487ffc035eb148a5e8388000fba346416b29f87ffc849fe1595bb458,
      0x000000000000000000000000000000000000000000d1641e2c67da5bd8207ffc0cfd6f3ba354488003cc]
  | 6 => words [
      0xf87695476a8080045cd7bb20c66060d1650ec6e15764e3847ffe69a24f07ede3f0d166b8c3f17022e200,
      0xcfaff08001ac7e47e64092507ffc9fb8f25a68da208000b88da900499f18d16d114dab3cb1d1e0800302,
      0x7ff9cfd37f59ec83b07ffdf5889bb82222007fe124151c55f8bd907ff63f043d474c0320d15f50cf6806,
      0xb66d4f16be9c803ec3556c62a4b3e07ffc3eacf8da35ef0c800c2024a3ec75f7ded16ab8e1c6f725ddd8,
      0x4a2900802742c0c91c0d396880172bab2943cf837ad163b05d66941a5ca87fff9d9aa932170cd87fa125,
      0xd1649b486511401f907ffdfc57276d1c97e88004f4f934b508b6967fdc3e37934fd243388003e185823b,
      0xa6a756276b6c809f348c9bc64005c07fabaa6d8667b57f107fea74731af634cd487fd34317c74b434398,
      0x9136c87ffbd0e0b2ddda6618d15fd13b7ee03d9ac47fff0e1b805b88f84880046ed21b5ed87ae87ff6de,
      0x800064b5bb3aba89f680000101e3755beba8800056600433b0d90080003eb0330e03522080004bf3454f,
      0xc2bcbeb083c07ffe437f3508f7a640d162d58251123a49808001c45d9c4aee02b47ffaf43a6c7b825738,
      0x832d207ffd988e810997bae08002eafb88abc926c07fd9d6c952348f2af08012b62430b8aa22307feabf,
      0x800bda65614fac8630d165d364b4bddb08108000908ddcb748af507fff76d35e1c9fa2e080039b004514,
      0xdd67361ea63080017c71fefa5cd8f07fa42643ccc0cd1550803bf88d15d7349cd07ffaea0a48b70447c0,
      0x6b1cf07fffb97b14413ccf107ffd3e056e186090c08000c60a60709cc3d07fffda0477f9d65e307ffee1,
      0x7fdb1fb88ca76fc9308003ec02a8466034d080272bff480a646eb08017c9712d43dc1c30d1654e902f4a,
      0xc28e2ca46ad07fffd8aebca5da852080017a9cea40e667f07fffdac3bee03e31d08002356493cd1b5010,
      0x70e7d07fd3ad68b41fce6b90d1694e31bdcb5c292080018ff5598d230a108001c3d1c9da69bbe07ff968,
      0x8004beb64f9fe605607ff8643e3ccd510140809fa80d7f8ad318f07fac4beca6909b0f807fead9ce992d,
      0x904bed2872c0800073441355a6c6908000ee9326b9037cf07ffe20f0ee8dddc8507fff9a0b3f3007b610,
      0x667db07ffeea8c35027f4c507ffaa53aa8906fe6a0d167731847eb0239c0800069a4772b04b090800134,
      0x7ffe6d286c15f8038080020407214ee712207fff28973d6d0965f07fff278a702ffa9830800155a0426e,
      0xb9522386afe07ffedbcc7ce1dfa840800083265b3a23a5707ffeabbd2ad678718080015c5d4c18881f20,
      0x000000000000000000000000000000000000000000d16565db0d940593f08000878ac379657a807ffcea]
  | _ => 0

private def rem1 : ℕ → ℕ
  | 7 => words [
      0x9e057d3d66087fff9e5e0527297dd6d15e245b32d0945a2a7ffce04ffba0242386d162fced7369322f64,
      0x7417827ffca5ad382717d5967ffda095068c1f9aa87ff979b22e77349bb0d163207f5d5ef738568004d9,
      0x7fdd6f65b56181ccac8017d0e7ae86d9c1648013c95b33443bff38800bc08bb7b5c49f72d190d30809da,
      0x2a1bd9d377b47fe5efdd540244f03a7ffeb4dcf988a863647ff5f31c79ea34d596d162c41023b73375d0,
      0xdb8d067fffaa195f7938acd480060f7ab96c07f34ad169c06602b6032eb67ffe3071a724568e28803461,
      0xd16717eb16f6dbb4887ffcba3824f60516a87ffcddff6d0adda8007ff07a7de7b28518bc8003421e579e,
      0x2a8b01514316800216b14fa0a4dea480022d705280080e9a7ffcdebe1df53941e28001671aa2c1f19e38,
      0xbfac0a800191da7c8f35a330d16a95715d295ae7c47ffe2ad7c6886a9a0680008363ebd5c90c0e800125,
      0x7ffdfe202b56c5d5b27ffe7f6170a64b832c8002f7037464ae53467ffff667dc04e603647fff9a0505e0,
      0xf9c5543fb92a800c93777f620f8d60d16852548d7f0277508001e1145d11172c027fff6c2f813180bc70,
      0x1271c68001b4a9fce242bea67ffdf6b91891c7ed707fdb4520d7db1b5c4480196070992af44e6480149b,
      0x7ff5950787a59cf7acd16426c0ff2e2e80f47fff72f08bc32de6948000cb65e0c88d73ba7ff9f0aecaf2,
      0x04fdd76416507ffc33b713f48096c28033e124c127405d407fe7170f2643ce46747ffe859516ffbf38c4,
      0x0215a47fffb4bfc68515283a7fffdc8e0c2abde09880011129a2ee445cec7ffde93988e2b6da2e8001dc,
      0x7ff01b53a67558d21480025130f4bc1d1ebc7fff8c3fd46cf441cc80053e86a585014880d164d8878d4b,
      0xd72cf8f4f51a800060e62d1de324487fff6113d563eca7827ffe7ace3a6668ac087fff7bee8b228e481c,
      0xb9ac3c80011c645c028e023ad162994e0a49de07da7fffae820a80b6138a7ffcd06e48bcce66ee8001d9,
      0x7fffb41773874eb8927fff6f0b108f7dbf40800190958af145a5628001792f227a7615b07ffc76191788,
      0x6e052a13363e7fff1d28aa7f752a9c8001cbf3943d5aa09080017f7d713cfd2be47ffd93bc93bbeb8452,
      0x19be6c7fff5d1adbea28338a80022e834fafaabe66d16365123fad778f3a7fffcce69846a0d4ee800035,
      0x7ffeea6ec11e202cea7fff0ae7fd2442ebaa80002add6b475c10248003274ad0a003feae7fffbf7cc8f8,
      0xdac61e0efd928000ef8d6467f5c3d480013ed332cd567bf28000a90af43f04076c800104de2767cfcfb6,
      0x000000000000000000000000000000000000000000d163fbad4d1fe7dd9c8000f235564fbdfc22800141]
  | 8 => words [
      0x509d1f97eff07ffb3c97ddfa015e80d165d2e82a0a7296b48001c380411bf0eeb0d167441caef08554e0,
      0x950ab08000464f191e2bf5808001d51c26e7d071308000da3ce46062b658d15f2c1d50f96ec8c07ffc51,
      0x8027ad334e7022af807fe96b893bad7a591080134997e5af0bcdc08002c3a87bc3aa2fa0d151b7e2efdc,
      0x5e20fb60647c7fcf29af6c546ff46080057a4f390cffdc147ffa769349620844d6d161476661b7a2a9f8,
      0x17e1307fdd955b0a27d2b5787fe3cf1b6adb665b66d162d60caf7d93cf6080001a1f5d2c86e698803825,
      0xd163e2eb63c16871a08005e92e00e1ba67707ffdab2f501278741a80326f6b3588ab21b87ffa257629b3,
      0x3b853e2ab5347f5b87e08a94793830805473e5bd7f4e4e50801684d073a4cc7f588027b40b06395b61b8,
      0x72b7c87fff5265ca07a42d28d162a61cd9e78694d48002f5179a1044a7787ffce60f7cb21f2a68800961,
      0x80028da137fbf03912800042d606abfbbd087ffd7fe1e05ff846e07ffca63e3350066df07fff25380362,
      0x9f54d1ae57b07ff979b63275025140d1635c11ef1952f5507ffc66c59de2c012fc80039ba5a696aab2f8,
      0x900e108000121542146f38d07ffe033c44973e20b0804acc63254d4ea2e07fd2b18874328c72308009ed,
      0x7ffbee40f79bb8b650d166d22d5b404efb808000503b7857b7a56080004fc11dc919427080031c30218b,
      0x29167b44cd10800097ce968c2aa3d08034269ec45bd4a9e07fd071f772673126908006c7cdd77d6d0e70,
      0xa3373080006bdf8325d4e7e080017b934e9ca80d907ffe70bf60e5ee687080043cb79981a0a7e07ffe7a,
      0x80338f51f73efc42807ffb40ba775db686c07fddd13c66cc5850c07fe3ddcb103d498b10d1650ce9b100,
      0x185ae2172af08000378c0395ba21408000b11650b4e5a6108002c47f5c587f49007ffe88ee183dbbd8a0,
      0xfd7af08028159e467dce90b0d1689de5a08081af7080012b40db046269608002cec7f9131505e0800352,
      0x7ffdf29b21b12653a08009686baeb623a3107f5c31f9629fd30a808054a12c492af97af08016e8005f33,
      0xacf646f11b408000e7d8ccf9ce43707ffc54ad06d734e3c07ffea380c368e188108004c1d6c5a33ec690,
      0xdf12c08000676c60e87688207fff45428bf4854790d165aa2ceafeaf3a808001f67be801882cc07fff79,
      0x80013082a6a18e29b0800032bf1d900ef9307ffef42efeaeaae3707ffc8015c3f7ec0b607ffc014baef1,
      0x336becbcdbe07fff0b88cf44ffec807ffe75df38e3a27b90800079d7374a8fcaa07ffea6c49594e9e240,
      0x000000000000000000000000000000000000000000d168a54013d1ac49d07ffe8d788dab4f6e508000f5]
  | 9 => words [
      0x497b288eae988001c72657e08b76b8d16d324e6c5d0f75cc8002cbe7acb4bdae40d166b0d23f36f0e398,
      0x737f787ff97d551dfdcb2d20800640dcfbf3a73c18800b263302a6e23148d1731e3c6111e087d87ff8bd,
      0x80191f24724406ed087fe7b3c530ed0edb887fea559ee9c46be4c87ff40eb586c6199768d15b01da2efb,
      0xa1fe8454af9c8040e4438578c698d08011b07123299a6a3080173a33e539ee3d12d168efd4e99bf400e8,
      0xeb8c988010f738bd8413e9f88016bedde64dca0bacd1661fa5476996549c800118e8e1c302cd107f96d1,
      0xd169682b89ad6d88487ffbe9c08a0a06007480090452cc128a56a47fb32f530750b720c8801984e35a9a,
      0x68bae16be22080dd558a0878b31b987f8405c1ea597336407feec7c64c849f3c407fcd9f1da8c45abdf0,
      0xea23607fffd892c515496d40d1678e03e5bacfefdc7ffd25a2da614fa0f08002ed71cdae6296b07ff26d,
      0x7ffcb13bb5cf87458880005939d1f3a462288000b976e6bddc3f7880022c335937563ff0800580813582,
      0xab718149e0787fffb9328232e41890d16a62e2f29b62b21080057530f2dddee4c07ffedf27a4d1654840,
      0x3156187ffedfa72f3ea5b8908002c9f82b9a8139607fe71d47ac1dd549f88007037972e4a9fa087ff461,
      0x8014ced9c98771f440d16571260c4dce86307ffeb3d1fe5d201ab87fff4bd30f586c9ed8800055d0d4a1,
      0x166cab45ab68800249ec5e27a528b07f9e1d7555db032e40803f360cedc6fdba988010074239d4786290,
      0xb3fa287fffebb75a2e2fa4107ffef13b5c30d850888000b0b981377c8e687ffb0ec83f506af070800168,
      0x7fb3c3a9d7e92f229080195a6e5d105e322080115cf6eb90db2a2880187aeeb5e039a158d167e8a8bd26,
      0xd796599756407ffe70ffb9d072f5087fff1688103939f3a07ffeebccd8ee1d19788005e4d4036bfcf6c0,
      0xc091007fcd20a39765e30fe8d15fa6f4db72d3d8687ffdf0ed8fb7073de87ffea04824abb013f87ff9d4,
      0x800216c6339fa73ee07ff3ae0ea8243a488880dd2ab0f08064ca107f8430a1505043be807feeaa2e1bbc,
      0xa55fb3dbcd187fffbaad60a04cd2c880066957575b26760880034af13a022343787ffa150b515897dc40,
      0x139470800431c4f57e33f5e07fffc6b1d431bb3f00d169fd459d124f9ea07ffb71f71cdc1fa1f07fffe5,
      0x80005de5ea4bae8ed07fffbd54f7b8dc0bb0800257706f99af82a0800436f19df3b495e88003a317eb11,
      0x9a745d7b075880020b2082f0009380800143d587591d98b88000e7eaabd82e9440800242b0dc236772b8,
      0x000000000000000000000000000000000000000000d1625e15ee03213d10800340de0aaff2ffb87ffb63]
  | 10 => words [
      0x7a19c60494f080062d05cb2c0a7550d1634c990b18042a148001209021f4d4b490d162d1beb87c7e0800,
      0x64e110800a99b684bb17d7d07ff78a1265889015607ff964d8084c6a7bf8d15cc814e0c1a9e930800a8a,
      0x7fba643ca0f28b7610803e2d1ca2fab66a50800470ff444f0fcdc0800aec8cc43a768a40d170f60e13ed,
      0xa7e11798e41c7fe77a12d0addf1f007fdca8913ccf8ccedc7fe6e223107595aa4ed1679deafe42344978,
      0xc69840801390fecc6be893a87ffb57e25c9ace4952d1654f305eca0b5a687fffb54b78423db9a8805372,
      0xd1602db292f33bacf07fff718b40997c51987ff45a459b7ede533e8050cd384208d973a87fd57b91e241,
      0x2e58da7bee5c7f5ea95c58c275e94080678a5c40a961cff08001c18f156fe9190880220dbd120fcab058,
      0x678c48800534ab6efb5fca68d15f1cf723db910a648004488862edc0f6c87ffd180d5031737258800848,
      0x80031e28ca4f568a8e80003f2629c364a55880044121e3d032b0208001c5ce9cc10d95007ff6bef3f390,
      0x1b5fe00f2c0080030a369e77079a50d15a6508c577e99e307ff30c70400cfff4047ffe8a2e14b5ce3788,
      0xc4ecc080018eeef900838dd08000959a7801b527107fe3145cec355e90508025ea7704cf5054f07ffdb7,
      0x7fe92f16e79486ffb0d166602227684d52007fff6d2826af9c54e07fff16106e5adfa64080002167bbee,
      0x91d7e924acb07ffe2262877b523ac0804b1a5d52756d48b07fe6bff6c2bea4d2107fde6d219c4c22de40,
      0xb2bbb0800117ada019fbd4a07fffcf8b947053d2208000056b112e6377c0800608c5cf560b82f07fffe0,
      0x804e986d0d78eb2ec07fd4aa2c5ccbfde5d080122efbb0703e73f07ff80f3dfa64fe44a0d16520bc6f88,
      0x7b7cb66ef5108001f4a4ec8275bfc080014b387ec6b2d2b07ffb9290754ff81d707ff64ffbc6005aceb0,
      0x208780802130b24e1cbc9e90d16d80ca324d5520b0800263b33fb282d1008000daf9468b37cd4080085c,
      0x7ffd188154cbb8bdf08006737fdee1e9db807f5c485220d009f3d0806862c00ca96838f0800107ae2943,
      0xacccb1ee29007ffe182a5f6d38c2c07ff5acd6c1a7bb55d07ff9e2204d3fa08dd080075fb5c68ceb97d0,
      0xe60db07ff7ab5eaf44875ba080042fab627dcfaee0d15fa41eab34efbcf080050355e7e47216207fffef,
      0x7ffedc10b0d1383a207fffedf62859a185a07ffe85d79a4ff6a1407ffee1dcc3d4a10ea07fff3c45f779,
      0xa065dfa32f107ffca5b49443d41b007ffce4b2b88815e2607ffd096da7308460c07ffa6804cd73f9d420,
      0x000000000000000000000000000000000000000000d16aa2a92c4f4efc407ffcf7e29ae0adf4b0800889]
  | 11 => words [
      0x9ae9adab56ec7ff32d76b2c48220b8d163946d293f8842e87ffc7d12c854c1e474d16ab4b33fb9658570,
      0x5a8b787ffab5df64680640a880009b3de93c92c47c7ffaba3093a5cce9d0d1600089c871b464f87ffa99,
      0x801cf886c81ef5aa647fda15330afa8884447ff180d914652e51347ff796cdeeff7bf418d16204591440,
      0x7613d2347ec47ffec50c85298d19808013c530fedcb8326c800d718e0d5d50f0ced16790b1051b5828a0,
      0x52c3c87fdfede6b280f30d187ffa3d3cccd04c3edcd1692e4c52b497eca880018ee211960647d47fcacb,
      0xd1631cc6963f6b6bac8002492cf4b599ecfc80091ab0f72c50f06c7fc672ca9c527110c880229f84bab6,
      0xfeb4bca8020c803f7cde852e07f9747fc52048590ab121248004c2dfa7e22b58787ff5593e44cf6aeed8,
      0xc90f987ff291b784e577d198d16edc4f148506c2c07ff8cafd1f3898db2880073a2f63e6fa6bfc80017d,
      0x7fff68ed1ae56347007ffe549ea1089b95347ff88adc1fc1d099dc7ffcaaabe707c86b3080094dab9515,
      0x08a8d95ffc647ff863db25dfa853b8d16ffc4f28cf621394801821a2c5a1467e707ffe2c45751451a27c,
      0x90a4d88000516592d37d1064800036396f0a164480800b52767339212a347fe2e9c0065fe09dbc7ff5b0,
      0x800c6f36392cf06b8cd164185540efc5b630800702fdd1025dc9d08003ab4c6b8e4aa8187ff9c487c55f,
      0x3de0cd2a67088001ed7b97ff5ae11c7fd44b548382a1ac7480029ba41b124a5a6480129d7ac668c03a9c,
      0xe13f687ffe49097405ca0908800175c5f7a243ab94800399f78cbef7eb787ff6c7e6716de519c87ffd7d,
      0x7fc5eec526d3de2c908023570e5b5fc7eb187fe1da1e0be27838007ffebf945a2f2c0160d15d1f325e1d,
      0x956db8488ce47ffee0830cfa97764c7ffce62ab3ee47b10c800694f764b21c5a1c800797a255740d2ce8,
      0xcbdf7c7ff8df4d67671c2bc4d161a1dcee960776a87ffa97f241f6603e407ff996d8c9273d4bdc7ff379,
      0x80063fe66322d6935c8002e8eb6302b8e7508044b2fc6861b2e9f07fc22167a18742c45880068506bcb6,
      0x92d3f43d4c2480044050680eefdfc0800dbbd5369c9c2f2c8005f13359cd0d75687ff7f7b618f4ecde18,
      0x4b3b8c800851874bff4960847ff37668f3eba0fe54d16815b72a4d2b24947ffe00824fa5411fc08002bd,
      0x800144b1db180f90c080013f0443178be1e47ffdc6cfc58c696d347ffd438cf4654bfbdc8001a3740790,
      0x30da4162ed6c8003438e44581a94588007cf05408d9947c08001921ed9b0206214800768948618b463cc,
      0x000000000000000000000000000000000000000000d15e7d3b38ea8634507ffd15b2eb51709b887ff6b5]
  | 12 => words [
      0x8118aed2a970800c2b82b39846b120d1661dd5c87546da148001c6d48603ced2b0d15f3c792ee9785c70,
      0x9f52f07ffdbff0b5bb20624080087a0b0e43562410800c2ff0d3147a5be8d172d041fe615b8b1080019c,
      0x80133c9d4ee83509707ffafa38ba30296c70801bfb79b380bd37a0800389f258c7f21a80d1634912bb24,
      0x2c5bc426407c7fff83117e885150f08002151b14fd0bccd47ffc6d11b15fbad796d153add4fd3c796088,
      0x627e8080160a416a634604688006c591a909492ffed15c0329056cff49207ffc92cc28ac6f1c088021dc,
      0xd172427b8fe72fc4408001b2e75390106e207ff890ed2d1a39acf2801d4b5c85016b76787ff0d1b93e99,
      0xca7fc534a5b47ffba6bb01ed13fa008018a2bda78eec0fa07ffd926c7babb209a87ffc73e3605ac3f538,
      0x8f57f8800f5b93355cd73068d160cb1e420796a7648007c2c2528274b8087ff3dc7a863a32e7f87ff7b5,
      0x7ffed3153e17edac1a8002612e18b969ec288003ec0eb0846d7ee08002f7eb91b3020ff07ff8f518e282,
      0xc4dfc62ba1e0800929f1dae363ee70d163b8c176c05784907fe603dfaac291aa9c80069122ea0a6c0a08,
      0xe885307ffc4038b6e9a099b07ff5f2bf70af2fcfc080139ca6726d9f6ba07ffca5092d27e62900801a9f,
      0x7ff9b9afd1dacab840d160c826b5523009f07ff5f55ca258bd94207ff9d9a0ec28d5c0e0800928e57a2a,
      0xb372a261ebe07ffe16399d2eafcb208017f366a9b11855207ffb26b3642980707080006d91f0501c9310,
      0xcd6c308000910433fb886bb07fff50af5405341ea07ff6e63585b9592080800a21c9fdca47e830800234,
      0x80223b332ebb2d2a107ff06ce98a835a84908015a2fd37078750708003ef0628aa8b3960d1732b5c9edc,
      0xace1909f86008000965083e81cd5608004f7c6b11b5526407ffd854f17594835407ffce17731382a8780,
      0x66c1d07ff7b25232557a34a0d1629b11ee0c48da408006b7a41a58ef4b40800b91580842fc3520800d71,
      0x7ff85518a87a720f507ff99d3bb5a8cd8cc07ff784ce72d0707640801ca0947b4c304fd07ffbc2f27400,
      0x50c8feca4bb07ffc551bd1c21513907ff3b3f6cd671210b07ffda19ed2ba992030800600c9b13a7ef200,
      0x9ec8707ffa2b4aaf1423e6e0801001b442e6175e50d16564f563c90abe807ffeeefbc1c07986d07ffb49,
      0x7ffedbdf4d400ae7307ffddcf35d8fbb5ed08003dca6d30e0866b08002d23c597cedaa807ffced5d9500,
      0xe908c2fcd6907ffe4cc37fabda09107ff5f27904856302a08000e8985c19577f507ffa75da01def80dc0,
      0x000000000000000000000000000000000000000000d16869450b17736380800817d7f3ec8bcbd08005a5]
  | 13 => words [
      0xaf5298d876f87ffa5bb775653b9f88d162ccd885cb5cf9a47ffcd27f7055240658d166914117d4b9dfe0,
      0x674a6080042ac2742a17d8807ff7e1b5c0f1e55cb87ff6f39de4f7a68218d15cba30f36442ab307ffeb5,
      0x7fef5682951c384fe0800be00eebb4a98c207fef26d73ac99218a07fffa3958ad8cc8ad0d1690ac6bab6,
      0x4eaea7c60bec80034cedcfe33d9de87ffa40fb37e48bf568800080a6bd89e98522d17acdd9f32e555c40,
      0x7478a87ff80a339acca81de87ffc936b29937399a4d16d816188a263a0d480017f74b560f554c87ff052,
      0xd15b5b124651ece4b87ffbbcdecdd26702148005bed286eba90b9c7ff5662075d4ba0598800393899938,
      0x976530ad93687ffa3af33305ff98e87ffa44a7bcb627d900800158222ee37df7488005ef3af003a51900,
      0x39b5f07ff8d3f6533af0b950d16584d3d5332e5b7c7ffbc627a5238e56008008a2e1311d3fd6788006e6,
      0x800091abc417fadde07ffdec0e0ab007d48080001b8b31a3d3f0b07ffe450ad374e521908003c07fdf48,
      0x55592da283107ffb22c940cb9f5770d1630a5519a07dcaf8800d739663bfe407e87ffadc74dbeaf6d710,
      0x35d9b080031547338e0257d0800d3ca87dfd79e4e87ff20bf89e2bfea1188009c5dfe84b694eb07feef0,
      0x80051c3334ce7abfc8d16d4e4b9f842aae508004cb722cba1c63488005217ef6c594cfd07ffbbf590c4d,
      0xf6f3080c86807fff7a8ddade2c01a87ff752c9caa958aca08005a53bdc5aea34007ffdc2644ed27a71b0,
      0x5abcc87fff6a5491b5b23db07fff7ff7ff3d7acea880073cbafe49b2d0907ff9d4acaca01399b8800027,
      0x7ff0554805c11fec908003d817366a29fd187ff66de2b0489828787ffc01b51caf078018d15dd11a1a07,
      0x4281a8c4d1487fffbc2a23d33135f87ffc9616c10a14a1307fff62ed61067bd2287fffe851258672e220,
      0xf2e2d080074c534708563038d168f3358f41f44a807ffcc641fd968025307ff7d26e72be948d607ff8cb,
      0x8003d3d38cb0fdfdd08003d5b25d132c5a507ffad9891bd98726007ff74e50568d36246880010dbf2ae8,
      0xc8c408b958788001d3c71c51d718388005a4ac57850051307ffffe7a69f1e1f1d07ffd77493b770f8c30,
      0xff149080014bd16e05fcf9e07ff5a7ed84b69423a0d1657dd7a9bf3e4b1080015df0a2382019d8800279,
      0x80004cafe4bde683d88001c6331ba0ab43f07ffe8c9a603918de687ffe6a6b60411a9fd08000fadeb98b,
      0xdd2c0cbaf5508000d53608679e236880062d08c5cc2fa0807fff291be84777cc4880025efd8663320508,
      0x000000000000000000000000000000000000000000d166ee03bfeddb71887ffa9b0ddc946d18c07ffe45]
  | _ => 0

private def rem2 : ℕ → ℕ
  | 14 => words [
      0xdae379c65c1080015f06d03bcdd670d166f302b6bf77204480018ed4519e04df40d166801b493654e430,
      0xb58df07ffe1411b3152965d08002147a49e8be35d08001c9f0fb38c85768d167fb7085de611aa080010c,
      0x800283e127f389b4307ffe73483330d38ca080029204202ae6b9408000351ab48e351640d163ac5e92b5,
      0x05473361aa4c7ffe84ede5b94d3810800108de962b2a12ec7fffbb1c21ae28bf9ed15fe442db5c313868,
      0x8321d0800113788e2038b5b88000b64b98ca68109ad163e7ff6d08ee45c87fffea2d49c0b388488002bc,
      0xd1674b4c006dac590080011df1d2018a0a787ffeafec824d639f568001bc1257165600a87fffd14a018c,
      0x5cc913441e4c800066044bbe8dc0107fff65ec053943b3107fff256c2b31fe34587ffe2d4f34422cab28,
      0xd8152880008caeff74c71348d165b8201fd4f763e48000a75753b75fead87ffe6d272f4e2a9d287ffe92,
      0x7ffff589087a5e43c68000985f33adfc90a87fff726e1d16b3fc00800045f9dfe61b09307fff21d4ab94,
      0x5abe259820308000b30367c844e300d1661c04edfa40ed207ffe19dc3e39a1f6748000e56a9fb2876048,
      0xa9e7b07fff5f868cffb6d5207ffc86a10dc86eaf608001a7b8898150e4407ffe08e17100f1f3c080027c,
      0x7ffe7659d0c4b1d560d16367d72325ceef507fff9aad35860b6a007ffedcf20a3cdeaf3080005ac5d64e,
      0xccab0ed525d08000685faf17f7f5b08000e14ca9ae6005507ffe8d462d1585a7a07ffff626fc0a89a3a0,
      0x568930800035ebcff068754080003390919e1753b07ffea29c4eb0a22970800106feb187d60ad07fffae,
      0x8003428c1ac28b3b307fff44dec074c150f08001a9c0d25bab7fe080011211465a7045d0d1667d1ad5ed,
      0x7b8fc46a3b808000050e2f24e7dc208000a5d7c4a4dce4c080001697680f808bb080007e99876bde7b40,
      0xf803b07ffecfc05440f84c10d164edd2514899c180800036ff5f8caed720800192f90ecb0bf2e0800109,
      0x7fff9ac3b6ea664c307fff4ddb8f85d88b408001540e0025900f508000790dc26cbfe0407ffffe6c3b62,
      0xf602080a1aa07fffa0eb7e28d557f07fff4dd7c990345660800015b2274107c260800055508cf2c9f110,
      0xd2b8308000ba0c5d65115ab0800274b2ff830fd730d16573ba7e4bd873507fffb59dbbe7ff15407fffc7,
      0x800008216aa36832107fff9003e9c750a1608000037f89364f848080012413a86eff25408000ac715d8c,
      0x14dbd8e8aed07fffb88c979a7238c07ffee8d3041732520080001d4ea5a30ba9f07fffaa588586c6be30,
      0x000000000000000000000000000000000000000000d164da9bf79cbbd3a08000d5b7e61cab4830800029]
  | _ => 0

private def rem (k : ℕ) : Table := triangle 72 <|
  if k < 7 then rem0 k else
  if k < 14 then rem1 k else
  rem2 k

private def tree : BernsteinTree 14 14 := .leaf fun _ => ident

-- Compare the two degree-14 expansions at fifteen integer nodes for all 14 rows.
set_option maxHeartbeats 8000000 in
-- The packed rows carry all columns through both polynomial evaluations.
private theorem conversion : checkConversion 14 14 coeff controls = true := by
  apply conversion_sound
  decide +kernel

-- Verify the exact products of the degree-seven and degree-six factors.
set_option maxHeartbeats 8000000 in
-- The coefficient bounds and packed products cover all entries of both factors.
private theorem squares :
    checkSquares 14 6 controls rem facX facY 30030000 = true := by
  apply squares_sound
  decide +kernel

-- Test all fifteen controls of the remainder on a single leaf.
set_option maxHeartbeats 8000000 in
-- The kernel checks symmetry and every row sum of every control.
private theorem pass : checkBernsteinTree tree rem = true := by
  apply leaf_sound
  decide +kernel

-- Compute both off-diagonal blocks and the charge plus the quadratic form.
set_option maxHeartbeats 4000000 in
-- This includes a degree-six product and a sum over the nine source coordinates.
private theorem blocks : checkBlocks 5 rows charge cross bottom denom = true := by
  decide +kernel

private theorem positive (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (mega9Exterior finalHigh s).PosDef :=
  outer_posDef (b := 3003) (q := denom)
    (r := 30030000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    blocks conversion squares pass hs (rows_eq s) (charge_eq s)

end Outside

namespace Deviation

private def denom : ℤ := 3003000000000000000000000000000000

private def rows : ℕ → Table
  | 0 => Degree8.readTable [
      [],
      [],
      [],
      [],
      [],
      [59380000],
      [0, 59380000],
      [0, 0, 59380000],
      [-14845000]]
  | _ => fun _ _ => 0

private def charge : ℕ → Table
  | 0 => Degree8.readTable [
      [98231257579123874426416079151267, -9025732401695405536140000000000,
       -4412961970257504283620000000000],
      [-9025732401695405536140000000000, 1871681565628294369950000000000,
       614817800945370332310000000000],
      [-4412961970257504283620000000000, 614817800945370332310000000000,
       324168805891138978770000000000]]
  | 1 => Degree8.readTable [
      [6753006492321985896000000000000, -1048241818730271285120000000000,
       -281594341221908895180000000000],
      [-1048241818730271285120000000000, -109995920588938976592000000000,
       88209873342490039140000000000],
      [-281594341221908895180000000000, 88209873342490039140000000000,
       15983451358115967726000000000]]
  | _ => fun _ _ => 0

private lemma project (A : Square 4) (i j : Fin 3) :
    (mega9Iotaᵀ * A * mega9Iota) i j = A i.succ j.succ := by
  fin_cases i <;> fin_cases j <;>
    simp [mega9Iota, Matrix.mul_apply, Fin.sum_univ_succ]

-- Project onto the three mean coordinates before subtracting the pair term.
set_option maxHeartbeats 2000000 in
-- The simultaneous entrywise simplification shares the rational calculations.
private theorem charge_eq (s : ℝ) :
    short 3 3 charge denom s = mega9KD finalHigh (2 * s) := by
  rw [← Matrix.ext_iff]
  simp only [mega9KD, Matrix.sub_apply, project]
  simp only [Matrix.sub_apply, mega9KStar, mega9P, mega9Z, mega9J,
    mega9Fee, mega9Border, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Fin.sum_univ_succ]
  simp [Fin.forall_fin_succ, short, cubic, charge, denom, Degree8.readTable]
  norm_num [finalHigh, scaled, mega9Den, Degree8.readTable]
  ring_nf
  simp only [and_self]

-- Identify the nine rows of the map in the cubic Chebyshev basis.
set_option maxHeartbeats 1000000 in
-- Expand all nine rows at once to share reductions of the zero entries.
private theorem rows_eq (s : ℝ) : short 9 3 rows rowDen s = mega9Wd finalHigh.c (2 * s) := by
  rw [← Matrix.ext_iff]
  rw [finalHigh_params_valid.1]
  simp only [Fin.forall_fin_succ]
  norm_num [short, cubic, rows, rowDen, Degree8.readTable, mega9Wd, mega9W]

private def cross : ℕ → Table
  | 0 => Degree8.readTable [
      [-29454864728731965373851000000000, -1531406456218938378179100000000,
       5484496726364043276088200000000],
      [-43508222931324604383580650000000, 2950136709744223328128800000000,
       3057041378300552189607060000000],
      [-2203860069382562225389755000000, -330157215926272573478640000000,
       183492842932479464878494000000],
      [2384884714985660970031950000000, 116401567153566451909152000000,
       -601217595211933059215856000000],
      [388850444550129890239261350000000, 1128021144217499358546720000000,
       -25010554288599058676296800000000],
      [756608932156850740116649500000000, -42399707125392071335280400000000,
       4745908241649465660970200000000],
      [-42799934577781485448253910000000, 551077597580660552265864000000000,
       -3325085547452816674827300000000],
      [4406307280095983631639270000000, -3325085547452816674827300000000,
       534935576008405334642880000000000],
      [-90090204216254950991283000000000, 1600909809557656451894040000000,
       1358403846213928117323720000000]]
  | _ => fun _ _ => 0

private def bottom : ℕ → Table
  | 0 => Degree8.readTable [
      [561276923568978076333805212798517, -34425922572328005590349119621980,
       -1824462082632916004198018878780],
      [-34425922572328005590349119621980, 329146190150926587996829832560000,
       -1379076491850463247072587356000],
      [-1824462082632916004198018878780, -1379076491850463247072587356000,
       317988531054380309469621148473600]]
  | 1 => Degree8.readTable [
      [6753006492321985896000000000000, -1048241818730271285120000000000,
       -281594341221908895180000000000],
      [-1048241818730271285120000000000, -109995920588938976592000000000,
       88209873342490039140000000000],
      [-281594341221908895180000000000, 88209873342490039140000000000,
       15983451358115967726000000000]]
  | _ => fun _ _ => 0

private def coeff := surround 3003000000 cross bottom

private def controls0 : ℕ → ℕ
  | 0 => words [
      0xa065012218ec3ddb6d9569100801c1c512ee4593cbdd40017597002006ba772383d32a6bfa339ecc3c00,
      0x3de3ccf8d2fc1e0d36001fc02d12da2eb81cd7ab4196281800800cf381c9d1a0f58fdecf484490020438,
      0xa1844ae7523db800817925bb82d57974822d5bc8d7d0020070ea671714a89028ce08956b600821a16727,
      0xa751f828c001ff9b7ec7b504742807f32ccd268008294e266a7526e5888e8bd5bc8c001fa7b1d59c04ae,
      0x5a99a007fec04ea60b093871704a194d22002000f79006dbbd0e4cc38da108a0007fdf5ac69f5b81edc9,
      0x001ffc84d180da16ecdb197c168911007fe703a9bbb04f6030cf0aa354c60204372ea3c93a7c7199c6c0,
      0x811a3699165c638c3ee5a322480200151b65d2002da3feb447b98af007ffb3270920d7c743ecc4a6e329,
      0x12f0525d81298982d36da007ffe2f1999112e5e3b69406e3ad6020402232eb6c679a37cafa12875c0080,
      0xfe79e1053af5c6b5a01ffe7ff320341e4dc02ec70b3d2a007fffbff3255d2ad804e805dc1f7001ffefe3,
      0x1048c409115a0080b74b33b902a0a536755f850fa001ffc77f3831847aaae783c7e0b78008004c57bdc4,
      0xf7af813001fff552781df202bb6b0a0edd4d0008004459a7ec123f5c387e93719880200093cd440c57b0,
      0x8aa008001a0dd79cb16e28dc01110859801ffd742d0bbccde3c6194f45ad4d008002cf83442aeb52d9f7,
      0x1ff05b6b6ec11e264c0e77b30b9e0080b1bfdc1eaf1431e7d23823552401fffb1c1b2bf7385a91cf88d5,
      0x837c92acc8985819917416d001ffdec695911c0feb4e1a4238148007ff410ed9d5819232aaaa07b7db80,
      0x0fbad9dcff1ec23e03200801588a59b75eb15c251c58fe31201ffed261526a0b6828720c21d37a008001,
      0x86dd1b9731896c802033a20b03f56180ae064b637d18008000599a0f88f9b4f9eac728567c0200033ae1,
      0xbb9c6792ef807fff90bbc6b618463888aa0e6a6d01ffddad959812bb60a7516aed731807ffa30e8cbcdd,
      0x90a17a020254dbf4ff6efc2ab2acb7954bf00804cafee33a871003fe3b9ac0dd6020001e19fa663fbf0f,
      0xe357fee3b9b66c3f6b9e5e88cc04b0802000379d8bf47df01f461350a205807ff78f27cf984a5ed96348,
      0x00253c67e403b23d46f6fd3a08007fffb2af0913f1d1e4addaae71040201b571369671c1cb9f85d9ab98,
      0xf354e25a0a1a3599ae44200200001781d1e9f6e429f740b7cc8007fffef54d1685631a35265158190020,
      0x337933e119c5457af00806cae4f02ec90f255480a0a6d4001ffde8d72849b70a2a189aff8e1c00800038,
      0x95741bad3cb7601ffe5ab6e596b1161d29381cc8f4a4800050d3463a47273bfc8db65bd801fffd60811b,
      0xdb2b39238080009a5755708a4ed27e56cfa5340200045395d5c95ad387b18a45df2008040ef3076b9ddb,
      0xb39801ffec4528a621db668d4c1338428007fffe1a571d862f13b78d2b8ce90020000250e5b8e325939d,
      0x080697f5845c1938cb4604c0cde0001fffd60811b337933e119c5457af008000ef9b6d2552a46792a23e,
      0xed7af12a67f8d7a6e23e5400a07fffb21ae6ddc4e063da47b271ab1200011253d535ae3ea7a54fc2b820,
      0x000000000000000000000000000000000000000000000000000803eb582dace256d736e1ed0a23401fff]
  | 1 => words [
      0x3553e0249d1f261ae12b1e900800253b63e917dc2092d1665221002001e8e38b91c27d635b9f262d5000,
      0xcfee2e4244cedf2f64001faab77a0e94f9f02d72bb1d2b98007fa7deaedc30057bc89ed2dfcae0020401,
      0xcf82e3ca93aa880080ab01373f89568c0cb956f77dc00200030bc9bb8bf9e6fc7c78e5d84007f05aebf5,
      0xf2ea53129001ffb44d66d97e7c6c2df7aa1f824007ee65b2c7d824cc02bf2ee97096001fbd12b13b8efc,
      0x7628200801123a2e913253143dd631d0340020045a1ce19a5c2ff8194c228fb8007ff7a80332635bc6e0,
      0x001ffbf13976eb0c5061fd99684a9c007fe736362aaeb0f1a3b8a9b9724a020478c473fcc700d0f1a94c,
      0x83d3a122bcd2f8d8e2a8544b5801fff05155eb3c69ad6f0d7738da5008002366e6e74460835c9231a0be,
      0x4ef8b62dd061b70423c3e00800123b4d91a5493c228e4e66b7402040132e5b6d4b0ef583a35daf5f0080,
      0x1de148630adf1182c02000dda9f195629cf14d931b8ea200800bc174a54c076761de883be3d002000655,
      0xb22b6e5c136c0080b69b2ea0f243a3e6096085072801ffc84504126cc78d8168aef671b008002ad5ecb1,
      0xf0b1ffa001fff76a693606ea910edc5db29f0008001c6e6dcb875abec2d3000372802000622a417c650a,
      0x8f800800184f4fd407e935f45e517408001ffd9c315b9c2188df45e2b7fed400800117d94195e2b23e02,
      0x1ff21125bd6ef776c1f70c4e0bf00080b18984938bce49aa0d553f5c2401fffc1d8907d2d555cec2a2d7,
      0x57c05b522b62640c10b1594002007c879aca11771383d0c69b29c007ff90fdb4a0b7dc03a7ce88bebf80,
      0x8880a13024d6486cdfe0080156443a92b8682f5c4c50c44d001ffe54db444fe0ab01970e91b42e007ff0,
      0x86dd1b9731896c802032e6b5254cabfdc7de15994134008000bfcbf630a7cf3dee3acc32e801ffff15be,
      0xbb9c6792ef807fff90bbc6b618463888aa0e6a6d01ffddad959812bb60a7516aed731807ffa30e8cbcdd,
      0x90a17a020254dbf4ff6efc2ab2acb7954bf00804cafee33a871003fe3b9ac0dd6020001e19fa663fbf0f,
      0xe357fee3b9b66c3f6b9e5e88cc04b0802000379d8bf47df01f461350a205807ff78f27cf984a5ed96348,
      0x00253c67e403b23d46f6fd3a08007fffb2af0913f1d1e4addaae71040201b6340931fae9225015bb3c70,
      0xf354e25a0a1a3599ae44200200001781d1e9f6e429f740b7cc8007fffef54d1685631a35265158190020,
      0x337933e119c5457af00806cae4f02ec90f255480a0a6d4001ffde8d72849b70a2a189aff8e1c00800038,
      0x10d744ce713f601ffe58d3084238d1832b82623bf4a4800050d3463a47273bfc8db65bd801fffd60811b,
      0xdb2b39238080009a5755708a4ed27e56cfa5340200045395d5c95ad387b18a45df2008040ee655e71c06,
      0xb39801ffec4528a621db668d4c1338428007fffe1a571d862f13b78d2b8ce90020000250e5b8e325939d,
      0x080697f5845c1938cb4604c0cde0001fffd60811b337933e119c5457af008000ef9b6d2552a46792a23e,
      0xeda3a8cedec6bccc6a032dd8a07fffb012f85d163c6aff4962348b1200011253d535ae3ea7a54fc2b820,
      0x000000000000000000000000000000000000000000000000000803eb5a05dc6fd9b6d2b32768d8401fff]
  | 2 => words [
      0x2c46636809642c5b4ed39b90080214af3de6ac13c269949b36c300200e35e23f7fd79bd41a3593640400,
      0x8e631469cf13b4df5200204e25c2e84aee20786273b4eb9800810136626aab9b3bfcc01605ba30020204,
      0xbbf38ee07450f8007f68257aa4bbeee202f1176e863001ff99b46100e3a8fa61cfd844f1200851df7c0a,
      0x2588779fe001ff5e7c156c3f93e0f6616f04d9000823068d29f74b412b638703d7500020a42e9f6d2f6e,
      0xa4c1a007fda333be66d42d7262b0d5f5fe001ff453aec82cf21790ea2a7c4b70007fbfde677c6b537202,
      0x001ffbba217168a9ba77ed756e9917007fe501eb892a75119c49b5f55b8e0204f78dc531b56a26d3be18,
      0x86294f5940d2b1f051c1908f2802002b06bb5317d172c0f483cc71b007ff846b4a05f42ec687ab57aa93,
      0x4b7bf8010cfd0586c2eb2007ff992ffcd3811554bb55b232cf2020404f1183c39ca4a6d117f81aca0080,
      0x1444dea4c6874ce5e01ffeb8ea5e211d8fa796d90e3fea007fdc810b2b1d65c83e60f46a72b001ffe073,
      0x457a6424820e0080b886ff554c466c34630ea8ed3001ffc66b4a5e476f800f70261399600800517a08c1,
      0x2edbe8900200196328473523fb3a3feea9170008004296c1d19a46c5e7ec374f98802000ce2b3870c9d8,
      0x506008001bf71e10ee068b93b58a0896801ffd615fd2c855e488d3ba11a3eb007ff78bc0fc8199c601d1,
      0x1fecf782a79a053df55ccdbfb1920080b2278a758cba2106a6a4340e8401fff94ba09ab0d78e0b4b4112,
      0x9719b04e68a78f2a7eda12b001febff0fd49a0873c7d35787ca30007fe62dcab7d6b88de823b4418b380,
      0x1c979a5fa6e1663718a008015da1792435df7c398ed4a3fae0200015b8c25fa6362b49fba78f2200802e,
      0x86dd1b9731896c8020352331c25d2caf41655b8d54f0007fff6e7279878bd2e850310a741402000bd5fb,
      0xbb9c6792ef807fff90bbc6b618463888aa0e6a6d01ffddad959812bb60a7516aed731807ffa30e8cbcdd,
      0x90a17a020254dbf4ff6efc2ab2acb7954bf00804cafee33a871003fe3b9ac0dd6020001e19fa663fbf0f,
      0xe357fee3b9b66c3f6b9e5e88cc04b0802000379d8bf47df01f461350a205807ff78f27cf984a5ed96348,
      0x00253c67e403b23d46f6fd3a08007fffb2af0913f1d1e4addaae71040201b6f6dbcd84107900a59ccd48,
      0xf354e25a0a1a3599ae44200200001781d1e9f6e429f740b7cc8007fffef54d1685631a35265158190020,
      0x337933e119c5457af00806cae4f02ec90f255480a0a6d4001ffde8d72849b70a2a189aff8e1c00800038,
      0x8c3a6defa5c7601ffe56ef2aedc08ce92dcca7aef4a4800050d3463a47273bfc8db65bd801fffd60811b,
      0xdb2b39238080009a5755708a4ed27e56cfa5340200045395d5c95ad387b18a45df2008040ed9a4629a30,
      0xb39801ffec4528a621db668d4c1338428007fffe1a571d862f13b78d2b8ce90020000250e5b8e325939d,
      0x080697f5845c1938cb4604c0cde0001fffd60811b337933e119c5457af008000ef9b6d2552a46792a23e,
      0xedcc60735594a1f1f1c807b0a07fffae0b09dc679872244b11f76b1200011253d535ae3ea7a54fc2b820,
      0x000000000000000000000000000000000000000000000000000803eb5bde0bfd5c966e8461c78d401fff]
  | 3 => words [
      0xcce41de149b8b27487b6d81007faa81b6b131d69e66881261c75001fefd71bfc0da3986ad3b6df73f800,
      0x129f96c93d1e5212d0001f04a0dd036b9d253cfd13f47a18007dc058ce69a30df921a3fc551580020518,
      0x254bcea3e8b1880080a559c216f4f7517a08137a84a00200605fbd086b2ea033307a66650007350a7ab3,
      0x7ee6cac130020029073c880db7ec657465da9cc0077b1da2b7f796e362e99f78a14a001f001a41d1a0f0,
      0x502020080752821e73365d7f1ce5841ac0002016dcf4d4bc8cd0f98a10e67bc800805be2f08403f783c9,
      0x001ffb8e23290b3c6cea5359567d1a007fea3a4f717bbb5805ca38d933b20204d2ae919e8049c595c1b4,
      0x88a3501b6386f51f120e5f267801ff9ec92ff979684077ce83814c10080103b33a6e2c9c3367aec4e510,
      0xea07ba860d78afbd1383600800ddf2d47bff80423553a342da00203fba13381daa3c1b28dabe23c50080,
      0x8cab8784e6fec8f6002001de1a2cf3d0d2ebb8304d4ce200805be559170a54e5410a61b8329002004be2,
      0xa898b40e83f00080b2f770be6843870d7238c1413801ffccbc1094441b6ba83b2439b61007ffb0013968,
      0xa1c9350001ffbbc99683b6d92bff3c057f3f0007ff78fa7554858272760bf6352a801fff727657ec990d,
      0x544008000d69e7b2289fbeea0401f89d001ffe617460c9ba73e23c7f39e98a008012e91f2f1549fb1398,
      0x1ffa12c241b98120ca7a0c52cb340080b032fc7238fdacec107c2e4fc4020002772de9729fbb8cd35719,
      0xb065cae83af302cd2a6e91200202bb14908ab1f775a0b54928be4008023697e9270d4bb0cf5ba97c1780,
      0x48037da60121eef9f56008014f33ef1a3bcc0bd98810555ec01ffbba0dab40c38ed8ae666324b6007fa3,
      0x86dd1b9731896c80202f73c4c17a147c961f403be35c0080030fc9ba79821dc951901b8ae001ffea54e1,
      0xbb9c6792ef807fff90bbc6b618463888aa0e6a6d01ffddad959812bb60a7516aed731807ffa30e8cbcdd,
      0x90a17a020254dbf4ff6efc2ab2acb7954bf00804cafee33a871003fe3b9ac0dd6020001e19fa663fbf0f,
      0xe357fee3b9b66c3f6b9e5e88cc04b0802000379d8bf47df01f461350a205807ff78f27cf984a5ed96348,
      0x00253c67e403b23d46f6fd3a08007fffb2af0913f1d1e4addaae71040201b7b9ae690d37cfb1357e5e20,
      0xf354e25a0a1a3599ae44200200001781d1e9f6e429f740b7cc8007fffef54d1685631a35265158190020,
      0x337933e119c5457af00806cae4f02ec90f255480a0a6d4001ffde8d72849b70a2a189aff8e1c00800038,
      0x079d9710da4f601ffe550b4d9948484f3016ed21f4a4800050d3463a47273bfc8db65bd801fffd60811b,
      0xdb2b39238080009a5755708a4ed27e56cfa5340200045395d5c95ad387b18a45df2008040eccf2de185b,
      0xb39801ffec4528a621db668d4c1338428007fffe1a571d862f13b78d2b8ce90020000250e5b8e325939d,
      0x080697f5845c1938cb4604c0cde0001fffd60811b337933e119c5457af008000ef9b6d2552a46792a23e,
      0xedf51817cc628717798ce188a07fffac031b5bb8f479494cc1ba4b1200011253d535ae3ea7a54fc2b820,
      0x000000000000000000000000000000000000000000000000000803eb5db63b8adf760a559c2642401fff]
  | 4 => words [
      0x12bd925724c03aba4d2dac100802a6aa6c8d4a3ca6812ebc622f00202a2220e7190a3f55f8b3b7c2cc00,
      0xce02c45c95ccd18dae0021f98ed11e9590f8b0b5ff29a1180084e41f8a6ef60c3913f37ee4ffd001fc1b,
      0x666b49d20470b8007c2e2be0b6830737623d3239c49001fd7cc98b53d0f96741fb5c5482e0098cadbe3a,
      0x81e0cb270001fe80cc7cdc7b6423e391ee57df80092e2a164ae71efcb9b2ba345b1400221a44434f6f0a,
      0x4cdda007f37ec700c63ae8aeb561256c3a001fc645a44fe4246081af4b5532c0007f51af9e000c3ac23f,
      0x001ff997448c2acd0a02f28ea6443d007fdd10c360b8441178957d8706d602062e955700edb5a88d6e08,
      0x8673f048a37a6ce791c7e91e080200b6baee933885d187366547ec7007feae4ece92908ae369cafa9b9d,
      0x2f84bca284f43ae4898ca007fe39f23eec7f0f53511a01885ce020413082c73eb2f73880e810b8780080,
      0x41ec0ca135f5012a202002babb5f721fd7e46fa4259f6a007f34f3b6d324a9a9c497633389f001ff8a05,
      0x4f87fe0a18c20080bf9951f922e8c7647aa95b3ec001ffbbfa86577c69da481b6ce60f400800e7b0c888,
      0xd02755f00200c5ec72d74ce3732c9fc9e601000800f5815cb2a15ff272408081c8802002967ef6b113ae,
      0xe2200800367c1ef5b566be160c12ea73801ffc1a6b201c99eb3e0fba5e7fa9007fce930985691dbb78e9,
      0x1fdf4bb5495c2fa614ac852ef4860080b4f1d5a921eaac70473109076401ffec0f7ebf49bb1a0a5818a2,
      0x366dae66c759f754150d129001fb03225450b2e0ba0b3477c1998007fa971af9b0e2b997f3c8b52fcb80,
      0x4eb13a3117ac5afcee20080169e24a1d0e8e8dcf0667f37ca02004d5dfbe1a41e049ef41f87e4a00809c,
      0x86dd1b9731896c80203b2a70215717080ccdb4ea6388007ffb41ad70abbb8c0b407837a82c0200300ca6,
      0xbb9c6792ef807fff90bbc6b618463888aa0e6a6d01ffddad959812bb60a7516aed731807ffa30e8cbcdd,
      0x90a17a020254dbf4ff6efc2ab2acb7954bf00804cafee33a871003fe3b9ac0dd6020001e19fa663fbf0f,
      0xe357fee3b9b66c3f6b9e5e88cc04b0802000379d8bf47df01f461350a205807ff78f27cf984a5ed96348,
      0x00253c67e403b23d46f6fd3a08007fffb2af0913f1d1e4addaae71040201b87c8104965f2661c55feef8,
      0xf354e25a0a1a3599ae44200200001781d1e9f6e429f740b7cc8007fffef54d1685631a35265158190020,
      0x337933e119c5457af00806cae4f02ec90f255480a0a6d4001ffde8d72849b70a2a189aff8e1c00800038,
      0x8300c0320ed7601ffe53277044d003b532613294f4a4800050d3463a47273bfc8db65bd801fffd60811b,
      0xdb2b39238080009a5755708a4ed27e56cfa5340200045395d5c95ad387b18a45df2008040ec041599685,
      0xb39801ffec4528a621db668d4c1338428007fffe1a571d862f13b78d2b8ce90020000250e5b8e325939d,
      0x080697f5845c1938cb4604c0cde0001fffd60811b337933e119c5457af008000ef9b6d2552a46792a23e,
      0xee1dcfbc43306c3d0151bb60a07fffa9fb2cdb0a50806e4e717d2b1200011253d535ae3ea7a54fc2b820,
      0x000000000000000000000000000000000000000000000000000803eb5f8e6b186255a626d684f7401fff]
  | 5 => words [
      0x1a4db531c2408dd043d38f9007f36a0be01906359e73cb21d3e9001fd43e9a0d859e275783e912f42000,
      0x0eaa0af35c76c6bfbc001d6dc68360323af946687e5dca98007839ae0b8f39c2d218a385fd0c20020262,
      0x6a933e3f6d4708008520312388b244ced8276016b9800208c1b9726005da008a2541f0f9c005631f782c,
      0xb5118361d00200e885a26c23201a1777fc7e5340063b7fe4648eace3d3cf29dacb3e001c9938782e0869,
      0x78d420080c5a4995b1a753e337427291ac00206f4fcb693dcb7738f314a8a4580080a74c2e9eee67666f,
      0x002001bb2a5ad1a62ceaa509eab918007ffb5e58385f68f67aaa8522521a0204b5394f54350706047261,
      0x8dfd1db4e96fe511f2a73d1e9801ff3b6abfff82688a289e0a419dd0080079e286ac2ec6fce68ef79ba2,
      0x75fef37b45a2e841e8e6e00802ccc1411df3a732703112815cc0203e6cfc778e88a9dee2a7948f0b0080,
      0x5ce152669d1900b9401ff180df3b635157bca98ed5df6200815ce9157cff1a85db15d7e51f500200cc14,
      0xe203f62c49340080a833915abe41598aaeaf65ed4801ffdd2ade0b1e82014984f33a4c7007fea69e03b7,
      0x4606746001fe668e4dea37d39e9b4f8409670007fe9fe5544ff07f7347d6a4ae12801ffcec6b1d63455f,
      0x010007ffe13936f4c924321716bf19b20020008797e6310f79826298bb99400080697027e77d246c3ea9,
      0x200a4453d832f6699d3bc1151a380080abd88203a8c129288fa169d8e4020017a41ee4ca6e872303cc32,
      0xe18ca118a86fd722109725000207a1902858fbb8daffcb7ae632c00805652d120408e019ae63ca962f80,
      0xc7aac27cbd11117e2ae008013d4c4bb43327d452f57fc358801ff5aff428d46354d2ee3e15403e007f27,
      0x86dd1b9731896c80202772790ead6f77c3580a6666840080089572f5b2c5b3ac3fe61954d801ffbb4fcb,
      0xbb9c6792ef807fff90bbc6b618463888aa0e6a6d01ffddad959812bb60a7516aed731807ffa30e8cbcdd,
      0x90a17a020254dbf4ff6efc2ab2acb7954bf00804cafee33a871003fe3b9ac0dd6020001e19fa663fbf0f,
      0xe357fee3b9b66c3f6b9e5e88cc04b0802000379d8bf47df01f461350a205807ff78f27cf984a5ed96348,
      0x00253c67e403b23d46f6fd3a08007fffb2af0913f1d1e4addaae71040201b93f53a01f867d1255417fd0,
      0xf354e25a0a1a3599ae44200200001781d1e9f6e429f740b7cc8007fffef54d1685631a35265158190020,
      0x337933e119c5457af00806cae4f02ec90f255480a0a6d4001ffde8d72849b70a2a189aff8e1c00800038,
      0xfe63e953435f601ffe514392f057bf1b34ab7807f4a4800050d3463a47273bfc8db65bd801fffd60811b,
      0xdb2b39238080009a5755708a4ed27e56cfa5340200045395d5c95ad387b18a45df2008040eb38fd514af,
      0xb39801ffec4528a621db668d4c1338428007fffe1a571d862f13b78d2b8ce90020000250e5b8e325939d,
      0x080697f5845c1938cb4604c0cde0001fffd60811b337933e119c5457af008000ef9b6d2552a46792a23e,
      0xee468760b9fe516289169538a07fffa7f33e5a5bac87935021400b1200011253d535ae3ea7a54fc2b820,
      0x000000000000000000000000000000000000000000000000000803eb61669aa5e53541f810e3ac401fff]
  | _ => 0

private def controls1 : ℕ → ℕ
  | 6 => words [
      0x17f574428b4b8b433e755a90080c42b85d981940d3caf6a3619b002055e095f50d8b7848908901859400,
      0xf197abf686d608c2ca0022f12e9d356e925c2f9f53e96898008986748ba9206a2b72ed6d688d7001ff62,
      0xaa0e41b52b10f8007b2c6ac60f41e203f04344266ef001f61fb57d495b0f61b077217f98a00bb0961ff9,
      0xcac7a6022001fddbc101db960c895e8190bf4a000a690553a427bbcb3ddcf0afd05800237f99bd7ab995,
      0x7e7da007fabb77396842de9acaddc373d6001f5d36a713a48a6b517b722db690007f2170b4c55e55ad5b,
      0x001ff140a72fc3c46ef4a9f5415b43007fc3e85aa56bc7388b26a095cb9e02075c51791e34bc4e0ba414,
      0x8074a2a3ee16d1d1ac2a84b4e8020095abca4316aaa7a8bc618eb330080131e290328da02f608a970787,
      0xa6cc1783e1799bad1fd22007fbf646e25418fc842bbe7f363ea02042abde59b7dc01acda1323e9a60080,
      0x49023c6f0a58e6fa60201cbe58209594248da713ec42aa007e1d2fd9e812cc12ec574c96193001ff0933,
      0x1df5384696f60080cbd89a1e53bfc83cf89307b05001ffa746127eada49462081f2815200801cba35ce7,
      0x5316315002027bee4cd3be8af722365cbd5b000801dd42f205bb7d7a78dbaad62880200645842d62879f,
      0x77e008006ea37be1ceb7aeb2703eb4b0801ffa12f1381445b034f595f66c47007f59241d169ee7230890,
      0x1fd462b0430cc72be39d0859fdfa0080ba070d6188e62ba39f8f5ddbc401ffd28e9bcff60a91a86a04be,
      0xba53805ed1aeaba9b176067001f662b99fe5198a5ec25f96a9680007f9a4e724834cec08cc12a0782380,
      0x9a58e2ebb701900503a00801808aae19894119c6b324dd16602009d17a310668e7d49215a03bf2008107,
      0x86dd1b9731896c802042c4328cb891ab23c4f5880560007ff64f4803245bd3e4762d05c9c4020059af5c,
      0xbb9c6792ef807fff90bbc6b618463888aa0e6a6d01ffddad959812bb60a7516aed731807ffa30e8cbcdd,
      0x90a17a020254dbf4ff6efc2ab2acb7954bf00804cafee33a871003fe3b9ac0dd6020001e19fa663fbf0f,
      0xe357fee3b9b66c3f6b9e5e88cc04b0802000379d8bf47df01f461350a205807ff78f27cf984a5ed96348,
      0x00253c67e403b23d46f6fd3a08007fffb2af0913f1d1e4addaae71040201ba02263ba8add3c2e52310a8,
      0xf354e25a0a1a3599ae44200200001781d1e9f6e429f740b7cc8007fffef54d1685631a35265158190020,
      0x337933e119c5457af00806cae4f02ec90f255480a0a6d4001ffde8d72849b70a2a189aff8e1c00800038,
      0x79c7127477e7601ffe4f5fb59bdf7a8136f5bd7af4a4800050d3463a47273bfc8db65bd801fffd60811b,
      0xdb2b39238080009a5755708a4ed27e56cfa5340200045395d5c95ad387b18a45df2008040ea6de5092da,
      0xb39801ffec4528a621db668d4c1338428007fffe1a571d862f13b78d2b8ce90020000250e5b8e325939d,
      0x080697f5845c1938cb4604c0cde0001fffd60811b337933e119c5457af008000ef9b6d2552a46792a23e,
      0xee6f3f0530cc368810db6f10a07fffa5eb4fd9ad088eb851d102eb1200011253d535ae3ea7a54fc2b820,
      0x000000000000000000000000000000000000000000000000000803eb633eca336814ddc94b4261401fff]
  | 7 => words [
      0xc190aa78edbe02605ff8051007f2720a1a31d8e97a85c2f2c23d001fd4700937f70d652addbecd4ac800,
      0xfbc85b75b7398498a8001d4ce077e0454909f502357a5d18007579bf044ef8a54fac3cfef426c001fe2e,
      0x07dd7707be3f080083bb30736e5a0e2fb7ec223e7860020cbad4031dc73fb06d1920110e8003d727fdde,
      0x6f2196b87002013527d833ad48a3be207a32b5c00526158d666f2ec173ce8ab2def2001d3f32842e8973,
      0x6b542007fcd1ee0c3e29792c1c63974cf80020b64021fc73d55206b77c001168008099620affadde0883,
      0x0020090a8503a717b487ea84b0f7560080140f0b638329b25cd6d5006a820204f36c657e45c7027bf692,
      0x8f50f50b2ac1d622850e5a39b801ffe8209be3dfbbc17584e58dc79007fc730d7169ca86f016bb4da1b4,
      0x4437e0cf0f5aad06a66e6008046cca83493c5655eb3ca80da780203d3178f94acd303716eb2b42710080,
      0xf1d2e4b9903a39c4801fd72e8a51aaa7b3800a7d438d22008224ca022b63f55999f0c3d79e100200ff46,
      0x6f0563504cb800809f10ceaef4a47db755dfb8775801ffee7572cea8f7fcdb775ed330d007fdf364fa71,
      0x0886a5c001fce43c16e89521ee118ecd9b670007fe53b1f25c6bf46e580168222a801ff9559686470fde,
      0xcdc007ffb1593c2bda81d1b9a7a23c0700200245771cd960c4d34feda9e1b60080cd01379254bd5eea03,
      0x2009cfadcf10be14fffdd0e4aa7c0080a7d00551832023906ff4bbf38402002c8b4efe1fe868450e5242,
      0x002fc80b54b0b6f775f2c4e00209e2880d1f789d64b1f0398af7400803ff5c84fb3dca97813520180780,
      0x8975394ca6f928150060080125602d682b9aeeb82f35379a401ff3dac67090db14f98d6f1bf1c6007ef1,
      0x86dd1b9731896c80202372c1661445549f9c9287172c00800aab63ca792a79a792796f47d001ffa9fe27,
      0xbb9c6792ef807fff90bbc6b618463888aa0e6a6d01ffddad959812bb60a7516aed731807ffa30e8cbcdd,
      0x90a17a020254dbf4ff6efc2ab2acb7954bf00804cafee33a871003fe3b9ac0dd6020001e19fa663fbf0f,
      0xe357fee3b9b66c3f6b9e5e88cc04b0802000379d8bf47df01f461350a205807ff78f27cf984a5ed96348,
      0x00253c67e403b23d46f6fd3a08007fffb2af0913f1d1e4addaae71040201bac4f8d731d52a737504a180,
      0xf354e25a0a1a3599ae44200200001781d1e9f6e429f740b7cc8007fffef54d1685631a35265158190020,
      0x337933e119c5457af00806cae4f02ec90f255480a0a6d4001ffde8d72849b70a2a189aff8e1c00800038,
      0xf52a3b95ac6f601ffe4d7bd8476735e7394002edf4a4800050d3463a47273bfc8db65bd801fffd60811b,
      0xdb2b39238080009a5755708a4ed27e56cfa5340200045395d5c95ad387b18a45df2008040e9a2ccc1104,
      0xb39801ffec4528a621db668d4c1338428007fffe1a571d862f13b78d2b8ce90020000250e5b8e325939d,
      0x080697f5845c1938cb4604c0cde0001fffd60811b337933e119c5457af008000ef9b6d2552a46792a23e,
      0xee97f6a9a79a1bad98a048e8a07fffa3e36158fe6495dd5380c5cb1200011253d535ae3ea7a54fc2b820,
      0x000000000000000000000000000000000000000000000000000803eb6516f9c0eaf4799a85a116401fff]
  | 8 => words [
      0xae60c7969a24c58295c26710080c0a7389c605390a61b4303ec70020584965dad104856385e102e95c00,
      0xcf47796f9bb18bc9260021f977e01e79a6069f616575e218008866f709354e88e8d0e3f730db10020223,
      0xf2568dec81e5b8007e7087d1767198a23e9f6cc5e15001f447ec00dabbe83b0bf1c4c3aa600bea375d73,
      0x81c403754001fe2e11a5b3fb91e102406d2e28800abe392177dabf1b0e8aa8e53f9c002182a5f98a1685,
      0x0731a00809567ee8b2b8d9bf1702d428d2001f57b31e0f624f499ecffc42eee0007f76a441d86b13b03e,
      0x001fef4ae2c9368e072a59a4e2fee9007fbacfe119a7c5e210403be6aee60207819ffc06bc69a11b6ed7,
      0x79309d9ab64f54aee5376a79c801ff9e468ab7bafea880a3dd8bfdf00805155a4e80e39012333e704f91,
      0x691661bdff608f5ecc3ba007fbaf44a47c9bbc34026cbd845c602042df6a0852cc7dc455916b37940080,
      0x629dfc580cb993cea0202d339a66fb03e6dbc48a3170aa007e01381ddb6c0319d4cf4522d47001ff37a2,
      0xef3479dd4e2a0080cd9f49db18434aed4d5d64ade001ffa108c2f7b2c63d8b2b72dda7000801c69db2f6,
      0xb8ce62b002032754ce358d8a75d44cb45e750008016dec146b55ddd6997613d2b8802007d9908422d361,
      0x49a008008187f3bc319ffb9b368eea0d801ff9da794a6e76c32991ee964585007f3272644b8f38c6671c,
      0x1fdf591919ad3fb931c31a68c76e0080bb2159829d23e06ef3050a67a401ffcbf77d30e1f94cebe4d3d8,
      0x75f5d8006c7f70fed0d6de5001f7d2d7718211520b34fad4e47e8007fc987ef5499605b0c94366d4bb80,
      0xa547105185fb579bd92008018b47e645b9ada8627cc83728202006b11e08589f7cbb5a108cb31a0080e8,
      0x86dd1b9731896c8020412e2aa930a7d0db75604a56f8007ff819e83b0a1c3f02dc6909afdc02004a07ab,
      0xbb9c6792ef807fff90bbc6b618463888aa0e6a6d01ffddad959812bb60a7516aed731807ffa30e8cbcdd,
      0x90a17a020254dbf4ff6efc2ab2acb7954bf00804cafee33a871003fe3b9ac0dd6020001e19fa663fbf0f,
      0xe357fee3b9b66c3f6b9e5e88cc04b0802000379d8bf47df01f461350a205807ff78f27cf984a5ed96348,
      0x00253c67e403b23d46f6fd3a08007fffb2af0913f1d1e4addaae71040201bb87cb72bafc812404e63258,
      0xf354e25a0a1a3599ae44200200001781d1e9f6e429f740b7cc8007fffef54d1685631a35265158190020,
      0x337933e119c5457af00806cae4f02ec90f255480a0a6d4001ffde8d72849b70a2a189aff8e1c00800038,
      0x708d64b6e0f7601ffe4b97faf2eef14d3b8a4860f4a4800050d3463a47273bfc8db65bd801fffd60811b,
      0xdb2b39238080009a5755708a4ed27e56cfa5340200045395d5c95ad387b18a45df2008040e8d7b478f2f,
      0xb39801ffec4528a621db668d4c1338428007fffe1a571d862f13b78d2b8ce90020000250e5b8e325939d,
      0x080697f5845c1938cb4604c0cde0001fffd60811b337933e119c5457af008000ef9b6d2552a46792a23e,
      0xeec0ae4e1e6800d3206522c0a07fffa1db72d84fc09d02553088ab1200011253d535ae3ea7a54fc2b820,
      0x000000000000000000000000000000000000000000000000000803eb66ef294e6dd4156bbfffcb401fff]
  | 9 => words [
      0x55166bf60ba5b9b8a524f89007febef91eb53b576f1a1504e13100200c7b9ef03a6e3c60eb23d474f000,
      0xdb11411b7e4d168014001eb9c8a1cbf5d5b5c611d97a719800796e7059e77a5f42aa2be297dd6001fe63,
      0xce9d51f58aad88008010cf80340354f40e5fda449d40020697acd587b6fe8edac9bf901b400507f9b217,
      0x959b20891002004ce6f25e4671474c12bc79d44005d4931d821783751d85c3ad2ce6001fd6a70e5f9c22,
      0xdab02007f5180f056d355dfc591130fca400207e0cc4f59a49dabf8c0fadeaf8008024f89b7469cea159,
      0x002004c8b96fcc80e331e89c060094008005477c2ac73b59a11cf90329ea0205d2ec64b2d0044bb1ac63,
      0x86bac8e73db2c517bcf6593dd80200ab2e07363f8f8b12768396415007faceee1684d530aa707bc89486,
      0xc2d87d544ca405c75c99e008032f72166f59e7d0911433972240203de0be3978b916aec4489f0f370080,
      0x66fe82727a2a7d0fc01fd9376b7150b1a2d8ea4a667d220081864ba2f580881efc1ff128a2d0020082d5,
      0xfa615b1007fc0080a57dbd80b55b93e4484fcd0b6801ffe6e51786fa4ac11d8614b15f3007fe931f6a2f,
      0x0f6e312001fd6a411784a025a6fa77fbc98f0007ff3c2ab901835ae509318d2572801ffa413be8779f09,
      0xf28007ffc553d1231c3be3b219bd685c0020014d539ea6ccd17534399cc6ac0080a47d70da366e9d90c3,
      0x1ff9adf54e375495c72a4164bd800080aa2ff38c3a6b33c2e2d3ad5ba40200219c78dafaf01ef3d83a88,
      0x469a795307d059a5e07a20c002058438cfdcb59b29c86a63bc7bc00800c77fcf7d93e88e4c79c2e49f80,
      0x075d97e1158e2214f5e008012be699ca0e0a8b463ba11f84001ff93a4b738b91614d4db89d144e007f5e,
      0x86dd1b9731896c802029d574ed405c69392f113fa1d4008005fc1539ee3d8ecf3172e19ac801ffd2be3b,
      0xbb9c6792ef807fff90bbc6b618463888aa0e6a6d01ffddad959812bb60a7516aed731807ffa30e8cbcdd,
      0x90a17a020254dbf4ff6efc2ab2acb7954bf00804cafee33a871003fe3b9ac0dd6020001e19fa663fbf0f,
      0xe357fee3b9b66c3f6b9e5e88cc04b0802000379d8bf47df01f461350a205807ff78f27cf984a5ed96348,
      0x00253c67e403b23d46f6fd3a08007fffb2af0913f1d1e4addaae71040201bc4a9e0e4423d7d494c7c330,
      0xf354e25a0a1a3599ae44200200001781d1e9f6e429f740b7cc8007fffef54d1685631a35265158190020,
      0x337933e119c5457af00806cae4f02ec90f255480a0a6d4001ffde8d72849b70a2a189aff8e1c00800038,
      0xebf08dd8157f601ffe49b41d9e76acb33dd48dd3f4a4800050d3463a47273bfc8db65bd801fffd60811b,
      0xdb2b39238080009a5755708a4ed27e56cfa5340200045395d5c95ad387b18a45df2008040e80c9c30d59,
      0xb39801ffec4528a621db668d4c1338428007fffe1a571d862f13b78d2b8ce90020000250e5b8e325939d,
      0x080697f5845c1938cb4604c0cde0001fffd60811b337933e119c5457af008000ef9b6d2552a46792a23e,
      0xeee965f29535e5f8a829fc98a07fff9fd38457a11ca42756e04b8b1200011253d535ae3ea7a54fc2b820,
      0x000000000000000000000000000000000000000000000000000803eb68c758dbf0b3b13cfa5e80401fff]
  | 10 => words [
      0xec01f6b118289922b62a91900809c377c193645f635b3f39437300204bfecef0c9991dc9a93b844b2400,
      0xc2cb1332efaecc4b4200208b97b70afe422a611f6efa2d9800836b2ddf484ab39ce889a19a60b002021d,
      0x2f84e0a4cfe2f8008008af3b8bbfa5040e65f704f7b001f8486596aad50b75a38c02b8302009d99460db,
      0x86b29ac46001ff00898a5644d274b50cbed18b00097a70e0bb5b7872040d77fbf160001fb0f5e134adcf,
      0x9289a00809811535b76f856cb9c1bb7f2e001fb1e4c57bdbb58ac60f7fb713b0007fd28a52f378bf8786,
      0x001ff6da00e5f84d8734d1f25c9fef007fd7afe1eebff3870dbc25f345ae02070e621ceb6832130c7e7c,
      0x74cfc109a5862b689924bbd2a801ff6e3d75ff3c345faa88c36b84b008040426db87254a6399f884c4fb,
      0xee727a8dd4605be483492007fdf84212d724841e5e3da88c9e20204179bcd48533948a7df7c72b820080,
      0xffa7ef39ce3ddb1ee0201adba4f2fb6de0152cf849d06a007f09a5ba6646b577e1964dc86fb001ffc47f,
      0x802e40a81fde0080c2201b2b824eb381adf487637001ffb2fddee13172612e2d209ac0e00800caf4548e,
      0x237352100201bfd1daf6c26463b239b5669f00080069f767a6286705bd0dc545788020043db02f965b75,
      0x8f60080051720b13ed9ef8c5271e594a801ffc0b79ab231029fb91b34e9723007f95f435b218654fed17,
      0x1febe25dd23f0793a3ccd8699a620080b679727c68bbe445d0f45bc70401ffe2e0a4239093b211e91a3f,
      0xe7cad31a15576bd5f9028a3001fd168cd7c5b269d218a65a314d0007febc4c1557b001e4069aee709380,
      0x82196e4e5124825ceea00801756118ee734f0b2ecff4aa11e020005a172d509ea55f590eb75ec2008064,
      0x86dd1b9731896c802038f7f3b1c6aa2364bd066474d0007ffd8d8c5e06a54a8ff7e932317402001af946,
      0xbb9c6792ef807fff90bbc6b618463888aa0e6a6d01ffddad959812bb60a7516aed731807ffa30e8cbcdd,
      0x90a17a020254dbf4ff6efc2ab2acb7954bf00804cafee33a871003fe3b9ac0dd6020001e19fa663fbf0f,
      0xe357fee3b9b66c3f6b9e5e88cc04b0802000379d8bf47df01f461350a205807ff78f27cf984a5ed96348,
      0x00253c67e403b23d46f6fd3a08007fffb2af0913f1d1e4addaae71040201bd0d70a9cd4b2e8524a95408,
      0xf354e25a0a1a3599ae44200200001781d1e9f6e429f740b7cc8007fffef54d1685631a35265158190020,
      0x337933e119c5457af00806cae4f02ec90f255480a0a6d4001ffde8d72849b70a2a189aff8e1c00800038,
      0x6753b6f94a07601ffe47d04049fe6819401ed346f4a4800050d3463a47273bfc8db65bd801fffd60811b,
      0xdb2b39238080009a5755708a4ed27e56cfa5340200045395d5c95ad387b18a45df2008040e74183e8b84,
      0xb39801ffec4528a621db668d4c1338428007fffe1a571d862f13b78d2b8ce90020000250e5b8e325939d,
      0x080697f5845c1938cb4604c0cde0001fffd60811b337933e119c5457af008000ef9b6d2552a46792a23e,
      0xef121d970c03cb1e2feed670a07fff9dcb95d6f278ab4c58900e6b1200011253d535ae3ea7a54fc2b820,
      0x000000000000000000000000000000000000000000000000000803eb6a9f886973934d0e34bd35401fff]
  | 11 => words [
      0xe722b95a725346df61ad2a100809a818d07eef37a27133043a8500203dcad2601dee987faa56f34f9800,
      0xa20cf3c45510cc9880001fc4d328129e4319fdaa21724818007e4aabd5e36e3cfbc4e4d808a8000200e8,
      0xdf3c7a8557e688007f1e180a71918268d94572ba8420020008fb57c676fcfe47b7b8ed9800070c743f07,
      0x30f6e297b001ffa6acfb25872450a223384fbec007435112bd2446c44adc71ab259a00205b8c9eac8a14,
      0xedf82007fa96609f90c7f0f91caadae8b00020261f4ffaa53e337fb3eb137908007feca127678714e16e,
      0x001ffda68cae7dc57a8b9c2ad46d92007feade845dbc04d52ef858634d520206865add7d30f6f02b06c7,
      0x781892acc1c28986183568b0f802006a7cb6d5060bc3e6e7fa80031007fd7a174f173f41951926c9b158,
      0xe94c3869bc4cdc0dd9e960080103304fbe714546eaa587cd3500203f68125902da60f992c481c69d0080,
      0xa260586a32716793001ff0f6a99491bf977cc8bf10b66200807d6bf43161263a8fc97725219002001c9a,
      0xa4fcb4e584800080b143e6e3f9271100dbfa74957801ffd2e7f110f5bbad9eac8627d39007ff89da335f,
      0x9d70fe8001ff0c5c423585513db3cc026a2f0007ffe4016c770ef4c1b24f027bea801ffe1a67884ec40d,
      0xa74007fffb36f1656e4d82b48f177b71001fff4577c29368a78455bfe57be2008037dcb6983c93c4d16c,
      0x1ff24039e38ae65c08d71f3ea4c40080af2605cdb0ab9497cf63608d44020008a635c08b31a32b8d0e3d,
      0xeadd6d5acd579aeb51eae8a00201324268dfe8973e9adc65ae304007ff91da06acbf58e8fd251116f780,
      0xf6c5a2c12689268f8b6008014810ec62db943ac78f628075c01ffcfab2a72734fe60605b18b2d6007fd1,
      0x86dd1b9731896c802030eb3d247fce23da84683dd2fc008001aa1c0c18476fb79fb3f604c001fff7cbac,
      0xbb9c6792ef807fff90bbc6b618463888aa0e6a6d01ffddad959812bb60a7516aed731807ffa30e8cbcdd,
      0x90a17a020254dbf4ff6efc2ab2acb7954bf00804cafee33a871003fe3b9ac0dd6020001e19fa663fbf0f,
      0xe357fee3b9b66c3f6b9e5e88cc04b0802000379d8bf47df01f461350a205807ff78f27cf984a5ed96348,
      0x00253c67e403b23d46f6fd3a08007fffb2af0913f1d1e4addaae71040201bdd0434556728535b48ae4e0,
      0xf354e25a0a1a3599ae44200200001781d1e9f6e429f740b7cc8007fffef54d1685631a35265158190020,
      0x337933e119c5457af00806cae4f02ec90f255480a0a6d4001ffde8d72849b70a2a189aff8e1c00800038,
      0xe2b6e01a7e8f601ffe45ec62f586237f426918b9f4a4800050d3463a47273bfc8db65bd801fffd60811b,
      0xdb2b39238080009a5755708a4ed27e56cfa5340200045395d5c95ad387b18a45df2008040e6766ba09ae,
      0xb39801ffec4528a621db668d4c1338428007fffe1a571d862f13b78d2b8ce90020000250e5b8e325939d,
      0x080697f5845c1938cb4604c0cde0001fffd60811b337933e119c5457af008000ef9b6d2552a46792a23e,
      0xef3ad53b82d1b043b7b3b048a07fff9bc3a75643d4b2715a3fd14b1200011253d535ae3ea7a54fc2b820,
      0x000000000000000000000000000000000000000000000000000803eb6c77b7f6f672e8df6f1bea401fff]
  | _ => 0

private def controls2 : ℕ → ℕ
  | 12 => words [
      0xfc1fbf4f4921acb987f99a10080eb1783305385f57690098995f002057663ae5b176e5aa7d0165a7ec00,
      0xf2c5fd2a4a7380139e00201caf9135af860d6964e527eb180081094280adba3b50b1f5708b96500202c6,
      0x73b97fecbd3cb8007fe667630064f64244eba3920e1001fd6da365a649fb71770477e6a1e008640bf2bd,
      0x804a13338001ff625f2ea1ac21cb44aca8d08180084fc445de629154f1c786dd2e24001fa4a2bbba0f51,
      0xa615a00802ba66f4ed6c9811d9859ac2ea001fee75d45ad68159818d7efb7d00007fe820f9573034bf78,
      0x001ffb58e400d3ffb0c12ff934ff15007fe7e6d17de0c14e37def0c6b4f60206d84398f62a6286083a7e,
      0x6e74c4eef76bce93236497658801ffccf90a18dc7b5f392193917f700801201a574cb865cc55093a8905,
      0xb087581b243baf27077aa007ffa800c52352b15c23e9da96ebe020408a87f510851fac6d445a4eb00080,
      0xa5b14545f83cfa632020066593e1be3dd95aa6186468ea007fcae189dee03596b2339def9ef0020001cd,
      0xd997c9bf7d920080b96ebccf5bacfee8cc292fbd0001ffc2e0b291f0e2457e8b103f5ec00800267436b7,
      0xaa71e770020069aa13ea76abd44c68b509290008000b55b07cf0b7613f3185d46880200120de2501d3eb,
      0x8120080025c78e1f9808bd3a430b6d27801ffdc7c7cf7a9b0558982f089ce1007fe7dbcd531e9d2a4bd0,
      0x1ff011f0a1cbb2f39cd5067c90560080b2ba04f89eaa222839d9a555e401fff5fdf487637c90213c783f,
      0xe57298c8fd394015d7e4fa1001ff98f41369cc1a39e68452dc438007ff4bc7940b4e50c05e22769eab80,
      0xa7d68fc954b96c0ac420080160849a4a01fa0ee1eae07c33a01ffda9cc02fc6aadd2ddb8e289ea008010,
      0x86dd1b9731896c80203463251079ce7f97f25756bb680080000e7318ab9a7e3b71b443258c0200054f79,
      0xbb9c6792ef807fff90bbc6b618463888aa0e6a6d01ffddad959812bb60a7516aed731807ffa30e8cbcdd,
      0x90a17a020254dbf4ff6efc2ab2acb7954bf00804cafee33a871003fe3b9ac0dd6020001e19fa663fbf0f,
      0xe357fee3b9b66c3f6b9e5e88cc04b0802000379d8bf47df01f461350a205807ff78f27cf984a5ed96348,
      0x00253c67e403b23d46f6fd3a08007fffb2af0913f1d1e4addaae71040201be9315e0df99dbe6446c75b8,
      0xf354e25a0a1a3599ae44200200001781d1e9f6e429f740b7cc8007fffef54d1685631a35265158190020,
      0x337933e119c5457af00806cae4f02ec90f255480a0a6d4001ffde8d72849b70a2a189aff8e1c00800038,
      0x5e1a093bb317601ffe440885a10ddee544b35e2cf4a4800050d3463a47273bfc8db65bd801fffd60811b,
      0xdb2b39238080009a5755708a4ed27e56cfa5340200045395d5c95ad387b18a45df2008040e5ab53587d9,
      0xb39801ffec4528a621db668d4c1338428007fffe1a571d862f13b78d2b8ce90020000250e5b8e325939d,
      0x080697f5845c1938cb4604c0cde0001fffd60811b337933e119c5457af008000ef9b6d2552a46792a23e,
      0xef638cdff99f95693f788a20a07fff99bbb8d59530b9965bef942b1200011253d535ae3ea7a54fc2b820,
      0x000000000000000000000000000000000000000000000000000803eb6e4fe784795284b0a97a9f401fff]
  | 13 => words [
      0x0ed866afe8e79d49653d59900812e9ca918bd73693752ce247f900205fa0aab83256ae34a3eb1517c000,
      0x6ca98efa5af586046c0020250ed48b5c159bf0ed478f209800809efbc5348b08bad35f62abfea00203ac,
      0x62dc81d08d7e08008009f19f933ab9cf1fcdd84e09000201c493548dc982f26b6bd656fcc007e3cdec3f,
      0xabe068a85001ff969fb8e8a7041aec195c4a854007d2d07a1619201b46bfb38f198e00200db530429076,
      0xbc3c2007fe7dbaae77340bb1aa8b14f11c0020043de6142c21d2c281d0782398007feb4644708f4136e8,
      0x001ffc3a25e20e7034192239f1a710007fe8aca4c290e8ed406e16b7a1ba0206cf40705c1551df2dfdb0,
      0x6aa8b2697c515829754a57d9180200130d2bfe15ecf4db95217c84d007ff838ae0a7199f0d500241b56a,
      0x480ccce1e612368b5adce0080036b7e0054dbdae0753a19b47c0204048b33c5ded1f1c169968b9e30080,
      0xf4092e737ea03646401ffdda4dcc51acd959ec40261fe2008012cb5bba00bc964f5c77be0e5002000ae3,
      0xf3c7d5295bc40080b63394283c42920e8dca6ac18801ffc9779cf32317e2ecf7c94389f007ffef8f5178,
      0x3b7a75e001ffd8a388f1106869d1e5d28d970008000d6ef8acf4953eb505de699280200028df9a2b21ea,
      0x240008001385320f1e84fbe1dd895606001ffe72319212127f579e41646518008006485efad3693074f1,
      0x1ff22cb60364d7eb2447f2c441c80080b14ba9451c10541cd46d0cc46401fffd85b9a77df45d42d8acf6,
      0x45d46a879d27efd61bdbcc80020019596ecb56c72720216bc184c007ffa2aacbb208a9afbb8e6a620f80,
      0xbbaacc356bfcc2d140e0080158cfaf6f62ace090f5b44bcf801ffd3292948cf3707b200571485e007ff7,
      0x86dd1b9731896c8020332ee6845f8d2a631ad8a457240080007f1719c3f8b116b31c4abcb8020001726f,
      0xbb9c6792ef807fff90bbc6b618463888aa0e6a6d01ffddad959812bb60a7516aed731807ffa30e8cbcdd,
      0x90a17a020254dbf4ff6efc2ab2acb7954bf00804cafee33a871003fe3b9ac0dd6020001e19fa663fbf0f,
      0xe357fee3b9b66c3f6b9e5e88cc04b0802000379d8bf47df01f461350a205807ff78f27cf984a5ed96348,
      0x00253c67e403b23d46f6fd3a08007fffb2af0913f1d1e4addaae71040201bf55e87c68c13296d44e0690,
      0xf354e25a0a1a3599ae44200200001781d1e9f6e429f740b7cc8007fffef54d1685631a35265158190020,
      0x337933e119c5457af00806cae4f02ec90f255480a0a6d4001ffde8d72849b70a2a189aff8e1c00800038,
      0xd97d325ce79f601ffe4224a84c959a4b46fda39ff4a4800050d3463a47273bfc8db65bd801fffd60811b,
      0xdb2b39238080009a5755708a4ed27e56cfa5340200045395d5c95ad387b18a45df2008040e4e03b10603,
      0xb39801ffec4528a621db668d4c1338428007fffe1a571d862f13b78d2b8ce90020000250e5b8e325939d,
      0x080697f5845c1938cb4604c0cde0001fffd60811b337933e119c5457af008000ef9b6d2552a46792a23e,
      0xef8c4484706d7a8ec73d63f8a07fff97b3ca54e68cc0bb5d9f570b1200011253d535ae3ea7a54fc2b820,
      0x000000000000000000000000000000000000000000000000000803eb70281711fc322081e3d954401fff]
  | 14 => words [
      0xc319c5774e9fe96069e94090081916accde4542b4676d1f0ea4b002070c1e8cc16732243125ed81cb400,
      0x8de75867243b54ccba00205c8c8f37a4620ddce6fa143a9800819e972e48633397578cee12f3f00205cf,
      0x99a1a0691f66f80081d22ce67e9c3cc9c2acdda300700207654b4d2f3c62f14db6b12277a008252d9ac0,
      0xc55f7806a001ffcb5039d39122899c7c8d8c1c00083000ad5f804d6661dabf85fe6800206584ef393b1b,
      0x5d65a00801c4890b1cbebb0d9cc2481806002001250bd3b938e5fb7e841aa2d0007ffc4ea9ffbf109166,
      0x001ffca80d5ffbcce310cde7f72d1b007febd19461c204dfb0a0260ab1be0206f42eba107bff5a31bbb8,
      0x6471dd363b57229ac61984186802000574a2419843aa3a5240d2a630080046bfa0784ffca4b2e5fa6cef,
      0x1a0e32f51a05c4c449502008000f54159d75655cf186fdf52da020409f5a9195acc4c92b6fd62a5e0080,
      0x03badebac77e451360200173eacf727b3174be11fba12a007ffad1c4249a237265d2b127163002000be7,
      0x6d5b6c7a68c60080b74c2be50988bf1a774b5c669001ffc735924b4f496a724b38d37ca0080008f7d52e,
      0xa81c8ad00200149c09ab53199d35453b776300080029e4e79a72dcae1c48498d88802001027ce69d9668,
      0x56e008001931fedfc3aa735532f4fc64801ffe57ec78af4b5d52f5eaf7427f007ffeade9e479fdb2a004,
      0x1ff39a67c58d7c3a0b7406cb12ca0080b1cabe24c0d29e4a5df7d9b04401fffb06edeca28738f478d5bf,
      0xa6f4d9a9bfa39efad83b1df002001fbcb1cb22b2c3ef85babfd20008000f879b1a5f202a90b369ba0380,
      0x23771cdd91abcb06d9a008016023b8b067abebfcbc427ded601ffd1c0a9e35fcfab81ab7828f9200800d,
      0x86dd1b9731896c802033a28ccab5c9b049aa2b87074000800078fe6324a479d5e86a506324020002941e,
      0xbb9c6792ef807fff90bbc6b618463888aa0e6a6d01ffddad959812bb60a7516aed731807ffa30e8cbcdd,
      0x90a17a020254dbf4ff6efc2ab2acb7954bf00804cafee33a871003fe3b9ac0dd6020001e19fa663fbf0f,
      0xe357fee3b9b66c3f6b9e5e88cc04b0802000379d8bf47df01f461350a205807ff78f27cf984a5ed96348,
      0x00253c67e403b23d46f6fd3a08007fffb2af0913f1d1e4addaae71040201c018bb17f1e88947642f9768,
      0xf354e25a0a1a3599ae44200200001781d1e9f6e429f740b7cc8007fffef54d1685631a35265158190020,
      0x337933e119c5457af00806cae4f02ec90f255480a0a6d4001ffde8d72849b70a2a189aff8e1c00800038,
      0x54e05b7e1c27601ffe4040caf81d55b14947e912f4a4800050d3463a47273bfc8db65bd801fffd60811b,
      0xdb2b39238080009a5755708a4ed27e56cfa5340200045395d5c95ad387b18a45df2008040e41522c842e,
      0xb39801ffec4528a621db668d4c1338428007fffe1a571d862f13b78d2b8ce90020000250e5b8e325939d,
      0x080697f5845c1938cb4604c0cde0001fffd60811b337933e119c5457af008000ef9b6d2552a46792a23e,
      0xefb4fc28e73b5fb44f023dd0a07fff95abdbd437e8c7e05f4f19eb1200011253d535ae3ea7a54fc2b820,
      0x000000000000000000000000000000000000000000000000000803eb7200469f7f11bc531e3809401fff]
  | _ => 0

private def controls (k : ℕ) : Table := triangle 118 <|
  if k < 6 then controls0 k else
  if k < 12 then controls1 k else
  controls2 k

private def facX0 : ℕ → ℕ
  | 0 => words [
      0xf58200000d889ad80000c1ccd09ffffa74e1667fff8f9c7b8dffff28c88347fffd7e66e75fff8885dc5d,
      0x8ee19927ffc67caaf6dfffdb63a1778000483be3f9ffff89837028000005aee32000136b6ae47ffffd9e,
      0x0000f6f4fea00046671f697ffff8e6271a00003fd50cb7fffde7d4b61fffed3671ab7ffbb27c885a0006,
      0xe1dfffd544156f8004c2beff71ffe45689e8a8000df374605fff93c7e67c8001e46662a1fffe26cec088,
      0xc5d3267ffe05d736f20001727ef127ffff29d155e0000f95e24a800012cccbfa0000025dce57fff9ecc0,
      0xfff46fe26a0000252f82880002516659200007a9db537ff711a0ef8e0001a71aa797ffcbdf234f200029,
      0x8e000224d1140800113fb6a62000748f43d7800155cc7629fffec86b20380000ee4e58e0007e52b21b7f,
      0xa7463800017b749f60000599df9e800014aa68adffff972d9d97fff6680d291ffe9e47ef967fffbdd102,
      0xaad6bedd5fff821444837fff84b77299ffffac5f79e8001295fc9660007c74bedb7ffe4b34f2a20003a4,
      0x2000053808ff800004724005fffffd610be7fffff4a0bf6000001d492b7fffff3befa20000021cd6f7ff,
      0x2af27fffffa9adc5ffeb5a470178000661dba05ffffd1a6f4a80001e51d39a000036822ab7fffe5865de,
      0x023e2f2e00001242d787fffe8a9a0cdffff617f0267ffff0336c3200001667f387fffff5dc5fdfffffb5,
      0xfffff51e9288000007b84b1fffffffee7e7ffae7daceb200001598c767fffd529dea20000850fa128000,
      0x8178000374ab1ae0004c06aeb68000f0bab4fdfffd0fd92de7ffe0004248200133f883e880000bb2d3cd,
      0x681f5520001d21e5dc7ffff47b1f060000103c2387fffff3f752dfffe46f1c097fffe6dc883e00007536,
      0x000364b74580000309e1adffffef6be777ffcd24611f9fffa973c73d7fff971f54e6000038d6d6080010,
      0xf780000adfc72dffffef69b9a7fffe52f9b3e00001a86afe8000066f924dffffdb95f507ffe5f513ee60,
      0x19a941ffff3cefd008000256a72fe00000a899a3800000038765fff3be57e9f8000387d6aadffffe7f91,
      0x000c259377fffe863981a00004f194d2800003e2e09e000006efa497ffff7bfaaddffffa9676c1800005,
      0x0000000000000000000000007ffff0d47ba1ffffe4d7c6b800012c03e0dffffffb48ba7ffcf991b75a00]
  | 1 => words [
      0x9805fffe9e78d337ff70deca195fff44960b90801b5a0409d1ffef7eb39567ff377e102620279c8a44da,
      0x2bc0f7c80c0be286a7600eaff43aad7ff195a78ca60017ec6d82a800074eb9c69ff9f9307daa80010bae,
      0xffe52c4dfa1fedede9bf278000cc1fc79dfff427b1f8b8006f16091260048cd961f580820519263dfe77,
      0x34e002aa6e6be87f5dd3265a3a056bcf8da5a7fb58ca56b2600e87e7313e7fbd8bc7a2060042c12cbb67,
      0x532c1e8042517f5495ffcc4f373ee8001d8aef7b1ffb8a7f466e7ffe3de5b74a0001eb4d91b8004bb3e7,
      0x00761cc061fffb7cc953d800222efb6b200112d84ac681836cf23b61ffb825d268b80aa09476401ffc64,
      0xc9ff56bd401917fa808f3b9b1fd583c418eb7fe68355a9b20015e39add07ffeb3da9315ff55bd4f99280,
      0xcf9e77ff5063d98c9ffe74e1ccfe7ffab74c678e0018a6b65bf8029aff90246086ac1bdd0e802416927d,
      0x474d6a2c202cefc3524a8028ba5066c20022cba2e167f95f465620dfd3e30338f38065fc7ccd65ff1f74,
      0x9ffe9e4d833d80002719ca11ffff2b0c9b680003f3de255fffdbcfb15280003bc55a39ffff44c357281e,
      0xc651800013bd785a075659cd4317fdce056d5d2001315f9cee7ff86a0f89a5fff8e164937800df9f6afc,
      0xa66a0e45fffc5d90fe780061d6c52ca003641b7f4f8001e14499b1fffd58e80f78000093dd13a00021f1,
      0x000138407bd7ffff37b5295fffdb6bc6bf81cf913bdf35fff8a21c4bc800eceeee68dffcedb0b27b7ffd,
      0x32c7fef15cfda8dfe5f4b5372d7fa6d23296da0126120d41880bf46e06a49f93e1e20b4a7ffece1fbf3a,
      0xfcdcc95ff5a4f34aa780016798544dfffe20f52ab800018019002009aa112df88008bcb0b275ffd53e0d,
      0xfecb32da8a7ffeeb7cc8060005e4a4b9d812141179cea01ec3d82d71802547dcd315ffebcba1ec07fa2a,
      0x567ffc2274332a0005e56b02380098813d141fff6921f7d57ffe5dabda8200093eeccba80959f3bf591f,
      0x7c066600438c9c2847ff277618211fffc411633c7ffffebedf42045b56bfd8a7febeb6b158e00088a71d,
      0xfbaea498280086498ef15ffe3e2019737ffe9e5a28f9fffd88d07f68002eede4472001ec83c95e7ffeb4,
      0x000000000000000000000000800556efaf62000a3183f0c7ff9459adafe00001ad25c981134933d305ff]
  | 2 => words [
      0xc6460006a44e2d7804f5ca7d90600bab7b87787f2aaf35bfe601dbb2c9f2080863d7b8839e49d898e731,
      0x20468347aee416cb5adf5482693ccf80648bc74755ff5dcf0d9c97ffaa82cfc8203bd1ea1f6a7ff72f7d,
      0x0014dad98c2076c7b3d2de7ffeb3c5b59e00382e7e6807fe17402f241fe6804ea34e7f43341ac4b607a2,
      0x189ff22d13677b82c60ed67909d392667d56381a4eee731cdf940adb225d80b6a14ee481ff1daea78158,
      0x3bd6f57eedff17319e00daa9bb11d7ff8b0f36cba02cf90898dd8007988752b9ffff743ff4a7fe70014f,
      0xff0e1c9976000bff471c07ff8d1e92e71ffd2c48599e7376a830a209fffa9a427577ae109452bb201d5e,
      0xfe06cc073a81a83d18cd01d261e64f9bee6c803ee84cbb01ffcdadf5efa8004e80f899601ed572315e7f,
      0xde579806dde2c716e00bca87cf97802253260969ff69bf055347ee41d4ec6419e02d62fa287e40e70214,
      0xb2598a099e137228dfff7e45d5680cf5fe66eb4aa5c8491545157d21e48f88546d7d984145313605754f,
      0xe00d949708567ffe9ee55506000389caa1d7ffe1f06a4d600107cc8be97ffdd1eccf46000716482286b2,
      0xe95f7fff8868de9daf4b3936927817bc7059f29ff418e41a658049674135c6003c784d68c7f572c551ed,
      0xcb7453960015c20f00e7fc44880c489fdb33d33eb87ff9a968ff5a00083420ac57fffe8b891c9fff8536,
      0xfffcf8291e280003aa1f64a0010049e0186c14a9c7e67200504328c3c7f5ff185ed660216281f986801d,
      0x9e580b2aa26fa7a11d44db7cb983d5befcfa95f31b670e29777b1be657a4a4a239b9393d80037c18b7ed,
      0x22835b2071e98bcad27ff91a6d6d320008157e1d17fff78422921f9633b6559d7fa06af3a8b601d8657b,
      0x0d44d09c15800be1a367d5ffbf2cec03e739233fc4211ead95b60c227e65e982ee2a00de400adc384027,
      0x49802a8501cd5dffbf2466e7b7f97272602360067b8a59dc800ac8f82ac1ffc2fa4b8ce79819c29fd2a0,
      0x00a2a9fd2ca4e03ca809770633a060029340bc6d80000dcc682dd01345c1b1180dce26612fdffa20d1bd,
      0x2f7eed76a7fa3ad6dba12013549ee80d800f32203d6e001b1f0a86c7fdfbc730f35fead65658f480088c,
      0x0000000000000000000000007fc5d88f8389ff89eef171e804ab2fe8a69fffed8f6059742bdac5eed200]
  | 3 => words [
      0x13e5ffec079c38c7fa3c43807c1ff3dd0860108059dd672e35f99eac09b3b7f688e28098e554181fd549,
      0x51b9c588ad0efd9e4ca2032d9d8b127fac8eba287600a754f277e8009b111cdedf69b71497758009c874,
      0x006deee59a5f708922f42e800075a24f2dffde6c20bd77ff7e1d562b200c7bf454e37ea9f2876539f9e4,
      0x3fa011be58c2d27d6d29bbae9276db1a075de7ce5bda7d33210b743438d58013327d1c8a0034e557d8d8,
      0x4d0add80df8af3e221ff42e8ddf26800552d16fb1fb0eb61e54f7ff88736a685fff2df72a7a8025aae9d,
      0xfeba0f5985fffb0dd14928007cadb5f6e003ea639f8ca187dd7ad2520210906a3088d599a97682dfb1c0,
      0xbdecfe8a924bd7427bcf51f55a186c1881c28012c58ddb21fff995fdd287ffca9f5db3dff76e78e5877f,
      0xf76a57f5114755e29ff42c68aa737fdf5058bbda00803815c00812378ef832734a0671deee85a3aa75e4,
      0xe818694965b56688d669852615b939260504c722d327249a3031cc5a56c7f503718201ade48649fb29b0,
      0xdfda116663257ffc2ac09b86000ad1cd70d8003794c20b1ffe7e3f941180037c47088dfff42023f78be9,
      0x5b9a80005c223a76f21eb2612d97b9a90bede3601f6773d1217f30c7cd3ca9ff566a8b27c820fda70809,
      0xf0aaf9a9ffdfac33f3980a91e24c74a06d66af0c198001aa9b037e0000aa2823c800035653d7a00097de,
      0xfffd18ce1a87fffa9a31a15ffe412c6d7fbbc2817fe991ff0f0c03c9181d901b86125f9e50fe50f47fa1,
      0xf927df7b2f6a341ca5e59175417484b373c1c62708319908a99070f6e6a8d21deac38f9d800076969021,
      0x9875ef5eaa435c9f8a80063f6be661fffc1dffb848000d5ceae8e13ee99e3b64811d82d8c2bdfa76b354,
      0xd8318e2bc27fdc5b15c88200c2793bf45a549640b39d23f73edddb9b84ce43773589fd653fdf6b673f8a,
      0x247f8070fa97ee00c292cb48f813a8a8df965fec8d60f26c7ff53707d542003d05b473293acd049695df,
      0xff5d5a083f029d64f7e31fa1adfcdff8463dcab87fffd69ac77e8fc62ebaecd7d6958cdc70e0119d8ac8,
      0x7183379c28114f7b6d1cdfc6022347da7fd2699f47bdffaea2e06bd8060caa6d26203f7cfcf5247ff773,
      0x00000000000000000000000080acb7bd4f86017404554bb7f1dd51287020003751def4a37c6fae3391ff]
  | 4 => words [
      0x16f60004f5fa8987f9e025be4e5feafbf50324822a8ad851cdff971f8910f7f87db8eaeb1a55fc3096fc,
      0x1dfb63476aff3eaedbddea18c352eb7f472cd6c51a00e1802f06b8002e89a16ee000c5e74fee800c0786,
      0xffd9ae89711fb79e11fd93800263bb8929ffd046ca0448018ac37ca960150255a959816cbdba29c1f984,
      0x2de00742ccb4197d58cdc91fc989dd06c47938214996e2029f138f0216af7f28e11e06ee00f9af94be07,
      0x54c7b18125cf2bc26dff07608af9680080c6a3d7a00667c4793e7ff8ddce0cae000dc90d7f0800e844d2,
      0x00eb3e4afdffeb3db271d801431486a62006240e47ed5e59afb224a5fbdce3407677331a30a3dfe050e6,
      0x8211c81bf09928c4411f5820e61342a772af7f87b2d5ce6a0056eb1f5527ffc21da2a89fbcb1ade6fd80,
      0xd164f7f9a358d312dfef929445ae7fdd4b106ae60098b79bc52811d7d87b898be5083fb0897a036b681d,
      0xa64415009a667358e53b7ae10045fbd9fabf8878f808db5d09d2cb65a206cb9a018272a85a0299fa74aa,
      0x2024423ebc908004736875b9fff6c51197b8000cd474801fffc2b7f7ca8001e709a685fff9c7e8e1d412,
      0x50dc80007e2624650de009605dc845b5475d631fe403f27e4180c2a98811a200c3395e41e7de0439ac18,
      0x24668a7dfff982084ce7f5e4c8074f1f93565ddcd980040c0d3c1dfff96dcf70f7ffffcfa140dffeb8b7,
      0x0002d8b12917fffe41dfd5a0008d6fb4c8443cdb9cd46e00f22e2818a7e2e02d6031a05ecbf181cf8062,
      0xc3081f82fb219fa35fee7393c38b6eba269261d8c9e0fee0066e987814be2ddee71183567ffe253cb4fa,
      0x678a10e155bca360768004519847fdfff92064c1b80003d868cd5ebcb04bd8f27ee3da9f984a0585e975,
      0x27ce71d43e8023a4ea3781ff3d86c40bb5ab69bf4c631c08c12224657b31bc88ca7a029ac02094a8c075,
      0xdc807f8f056815ff3d6d34b717ec57572069e013729f0d947ff53707d542003d05b47326c218aef35d20,
      0xff5d59f7fc0c2480681d5baa0925a007b9c235488000296538857039d1451338296a73238f5fee627537,
      0x8e7cc863e7eeb08492e36039fddcb826802d9660b84600515d1f9437f9f35592da1fc083030adc7ff773,
      0x0000000000000000000000007f5506d6d665fe7a2a8113080e43cdf52cdfffc8ae210c5c839051cc7200]
  | 5 => words [
      0x592e00161d13a52804ef9f093ee007599d1bab8036a70f6b1206e38a3203280961a9214ba2020ec08af9,
      0x14fe208832c0d258e720bf425242c280266cfdc765ff79cc416a27ff69a3c027a0965c4266e87ff84546,
      0xffbfb13449e0966dc693c07fff49f43822002b47ef6397ffd7ed570f9fef84cb1b7480d8c8e26fca0807,
      0x2a1ff635d55e2982b843332cba2ba388070317f90a83f4b9204eca82728780240fcc9c55ff92c2329d07,
      0xc9ee897edab67c38b2010742add4c7ff8c5da7a5a023cbc742fb80075ecec3fdfffcb6e69e67feb328de,
      0x00da009c0a000eea2e7867febf2160151ff9631f20c68c9660195baa01d490be14d84929cd4428dfe072,
      0xf1fa62f1740fa7bca7ddb2819dee5b9da533803ac341c4e5ffd3a38d412800355b17e62033e941c2fb80,
      0xc674780a3ed4703f2010e3d143d68020cca53715ff7d5c963a07ede750685966f0bb4009e1821ece4942,
      0xc879bcd961d0da2d5b4281b24fc6991601d7951f3df7b6ee9680545e2293d63ab77df28e1a2e6a04eb86,
      0xdff43d27f4508001a648e071fff79ffe4137ffc13219b26000bfa979c27ffcbf388332000b15b4c68950,
      0x50027fff9974b2c650b5ca515a07e8ea4bdda42008af1d293c7fc41f86825dffa7383317780bae6fba3c,
      0x8758f3260015a6dcca780337ff4d67e02411ef416c8000064a6af9fffeab49e597fffdf00dc9600164ea,
      0x000345cc22d800055e5fa320003335005d93ebf8e99ce1ffae9e9038d8098fd72bc8dfe1699190337fdd,
      0x3777f5e305ac139edd254e5c657c37683c535a0d16d2ae1db88604642a3edb613bd230b37ffdf478254a,
      0xdd7ca51f8e1674352e7ffb336c19da0003a813ceb7fff1ecc9b0206ea0c7ea71805e2cf8c205fe2ac4d1,
      0xf2bb2f63eb7ff41e5c982e0040d313fc28c6dcc03bdf21526a49f3de819a167d11d9ff21bff523d7bfd8,
      0xb77fd57afe32a60040db991858068d8d9fdcdff98475a624800ac8f82ac1ffc2fa4b8ce86b0089d63adf,
      0x00a2aa02984c5dde27f60dae153d5ffd6cbf43937ffff23397d62fecba3e4ef7f231d99ed06005df2e42,
      0xd08112896805c529245f1fecab6117f37ff0cddfc295ffe4e0f57948020438cf0ce01529a9a70c80088c,
      0x000000000000000000000000803868dc56920087e2382f77fb33b0f9bce00012709fa78bd4253a1131ff]
  | 6 => words [
      0x0705fff906f116b7ffab913c2d2001f73e543b7f6e81fd0321fe28ad54cc77fdec26bf3f5fcfee62cc00,
      0x3fd347f7fa4b9e58f65fede01c2e2c801f6bd26421fff7b33455780025b53ae7dfd44c8330167fffe09a,
      0x0014e37c9ddfda0c629fa47fff5294848dfff7e251fe380029e1766a6003d3314ec17f703c4d38fdfe4d,
      0xfbe0030c8450217f614ced0c11fabc5173f1b800896f3bf41ff881dbe5f5801869c61701fff973daa5e8,
      0x8381fe8041691444b1ffc28b4d892800168f3b929ff1e4b7bc9b7ffe35a18335fffec75e1f98006e5cef,
      0xff9fdfd9fdfffcb37fc5b8004371dba16001a93cd5f27e77ed4645ddffa6a0d8ab77f7c007111320039d,
      0xa6007ed2be00680638659fa7a030e2499e557ffa700bba660006207794e7fff7bb2365dff24d09bbe67f,
      0x9e03d7fe24d4c2491ffce5b4a4607ffb321a2be60011f5fc60a802c095ece8df599e22ba7a7fc9e6e3d5,
      0x2f1d4892dfd73d1bb0b77fd8c3223841ffd196bb5ed806a44cb6b7e02b09f55660804783f7d939ff4de2,
      0xa00110b71bb07fff8df3098a00028439e6f80010d7551d1fffd02de67880009a70ffe9fffdec203807e1,
      0xaf1780000e41a471f8a997692258021705b6aadfff380fcfb680045eb82ce2000d1f6a50a7fee2aeb51b,
      0x76a892adfffa3b977457ffb9aa0b705ffcb586e4bf7fff654eac2a00015290e89800005423e91fff9d45,
      0xfffe9c099e97fffec1a5845fffee4c9e507e305647989e00077b505757ff24886816e002b0c5c4f28003,
      0x6d3800e1978d45601ad086bbe6805637e6ca3dfecf2c0b3077f3ce0ea706606b7abfd6918000f6fe8349,
      0x032336e00a5b0cb55980011441c1f1ffff73181cf8000395a1f75ff54f4024727ff77c4895b2002a58ef,
      0x0134cd25768001148337fdfffa1b5b4637edebee86319fe13c27d28f7fdab8232cee0014345e140805d5,
      0xaa8003dd8bccd9fffa1a94fdd7ff677ec2ec200096de082b7ffe5dabda8200093eeccba7f62db3177e60,
      0x7c0665ffc5661c5f6800eb38496fe0003bee9cc48000014120c1fba4a94027680141494ea75fff7758e2,
      0x04515b67e7ff79b6710ee001c1dfe68d800161a5d70a0002772f80a7ffd1121bb91ffe137c36a27ffeb4,
      0x0000000000000000000000007ffaecba27d5fff31b663ca80070ab09399ffffe52da377eecb6cc2cfe00]
  | 7 => words [
      0x92e200002bcf8607fffe4521d4dfffe50f77258005aad3ddea000b604df148000cb56e316000803c6d0f,
      0xb586a43800197e45e320002d31c59c7ffe7c6b630a000101e7f357ffff166935e0011467489b800009bf,
      0xffff70194be000f0cd207b800009a310ee00002b7fc867fffd724014dfffe3fe9a9a800571d1d8ca0009,
      0x691fffd1788b9a8005502ff57a001ba9c34c27fff1af16b5a000023a89947ffec83a0daa0000c938dce7,
      0x6bd7267ffd822b8fa60002acd8ff27ffff44397f20006bcc4654800015a1d056000015df7317fff85b02,
      0x000ac09e76000029229c17fffa3e50139fffdeda13a2800a07cd26b20001d6c652480024c934e85fffd4,
      0xc9fffe73af4c77ffef2cc39edfff74b828417fffc448daaa000010a7cb080000104da0e000957fa5ea80,
      0x9bac480008408eb2a00013b7dfed800012765f4dffffbf9476b7fff519dab2a001e05094488000ca782a,
      0x575d9146e0006d43d4aa80006f25880e0000a3ecc8c7ffed1af9501fff87fc410a7fff01132a96000291,
      0x9ffffce8f6147ffffa50dae9fffffd2ec7b7ffff98c4c960000175cef47ffffd63283e00000967293800,
      0x65b67fffffa688ae0014a4ecdd77fffa2875ec600002b46c827ffffd51c72dffff990e42e80003bac336,
      0xf447e73600003e34e8780000a0e621a000099bbf4680000d39f51dffffe7ab8f980000007a84a000038a,
      0x0000132c203800000638ffe000007360608005188de485ffffea6fee68000266f1631ffff87ec8d87fff,
      0xdab7fffd837f1c1fffb24c44cf7fff2703a77e00034fd381f80022230e975ffed0aa21b67ffff1a75fb6,
      0x97e0ab1fffe2de1a247ffff463d88a000008587c57ffffead61b2000236eaa9e8000181b0131ffff8ac8,
      0xfffc9b48bb7ffffcf61e560000109418980032db9ee0a000568c38c3800068e0ab1dffffc7292a07ffef,
      0x097ffff52038d60000109646680001ad064c5ffffe5795028000066f924dffffdb95f508001be4e8c3df,
      0x19a94200009fd24597fffd5fc5971fffff57665d7ffffffc789e000c41a81617fffc782955600001806e,
      0xfff3da6c98000179c67e9ffffb0e6b2e7ffffc1d1f65fffff9105b78000084055260000569893f800005,
      0x00000000000000000000000080000e2106fa000025ca0967fffec03852e0000004b7468003066e48a9ff]
  | _ => 0

private def facX (k : ℕ) : Table := rectangle 46 12 <|
  facX0 k

private def facY0 : ℕ → ℕ
  | 0 => words [
      0x335e00004eb6e7d8001610710ba0000bb31f127ffab039534a0001eb2796080013ca7b075ff9e2760bcb,
      0xfa93e1b7fd97b0263c1ffdf6a4043a8002c51fa2fdfffb77ec1447ffff36dcda2000d2c485997fffd409,
      0x00077e7b0a60031a6f54b67fffc3efd092000274174ed7ffeabd7d3d9fff331c67197fdaa85fa7960054,
      0x209fff77e07e1880299d862159ff043c583c7801219ffaf51ffd34b695928010b453bad5ffefa9e795c8,
      0x9e8e6b7feef7b4fc7a000dec4ac0b7fff819d5772000279349ff80006ede76c5ffff3a678437fff0328b,
      0xffd10d946e00015c7ccd97fff796e2425fffbfc5d19d7fb1ae0e53ee002330dfacb7fdc62c66cbe000d5,
      0xc6001a65ee92e800db66cfdca006665513fd8009d2d9cc95fff7930368180006635ccd6002d7042f737f,
      0xcccc380018fd3926e0005d4c36df8000faaf0d51fffb502a8ee7ff872fabb4dfebeb8876557ffb2a035f,
      0x57383f02dff916e9e6f57ff9a42d234dfffaed2f5a480103a903d02006c87ff7507fec77549c96002a6b,
      0xa00039f6363e8000031de23a00001c25d227ffff4331e3a00002dc75db7ffff708fe9e00001cda4c17fb,
      0x07317ffffc2236b1fedf039563d8005768770cdfffcecf7a0780015a2815be000101fcde77ffe0854efb,
      0x3cd81ce60000cfaf2317ffeef2e73c9fff78ce6f377fff93480fc600009d1cd7e7ffffdb32a5e00000ff,
      0xffffb40b052800002c6c37a000003913107fb8aed90f02000124305627ffdb161ee6a00078ef8d6a8000,
      0xb2b8002a3dfd792004039cc42b800de56f9ff5ffd2fd8a34f7fe2c258a356010a606a0d4800045b43cdd,
      0xb1b6a6200197da920e7fffc31b4ec6000053b4ecf7ffffb84aaedffe8b315abf7ffea72cc9a200069236,
      0x002f8205c380002a8a5761ffff17e6a857fd37fd4fb8dffb4454e5517ffa43b6a47600031bbfb45800e5,
      0x7d8000983ce471ffff17c82717ffe889a7d5a0001735d9df80004d3adb99fffe4b077be7fe918d1a55a0,
      0x33ef11fff5785b4a78002106b7d56000093866e3800000316781ff5468cecb0800316dbd54dfffeaf9fb,
      0x00aa0e1007ffeb57251620004536237880003668487a0000611b0027fff8c7b57f1fffb43a7e8f80003d,
      0x0000000000000000000000007fff2ca9403dfffe792b0d7800107bfa189fffffbdfa307fd5a5f806ee00]
  | 1 => words [
      0x7ccdfffd1a68e5c7fde41990e29ffbb4eea08e805f22dd9d31ff65147bb087fc876da4a3a09e1bf586ed,
      0xe988b6e8258ebcb43a603d467bc6137fd2f4e30ea6004b6f1bddf8002152f1889fec7266f4cc8003c5fc,
      0xffd7b933299fc88453400580013a9b2a7dffdfb260d13801446295e8a00deafe331b80eadf4584f5fb84,
      0x8a200464912fc57e6ee8f7875611866d50a817f18db8ec27a02af7d4ff3a7f7405723c86009c2d4482d7,
      0x8d3aee80a4b092c789ff768bbeb2e80046e85e629ffb5c96cb887ffc07ea1c520007192bcf580077574c,
      0x00ca06c969fff5bd912d68005dd3c99660026b0c16dc84edc2f66281ff46f654967821d4849b9a9ff3bb,
      0x29fd76ec678447ea0d89bf1c5f528c0d2e657fca0862b27e002c3a276167ffd63369e5dfe13fca88c580,
      0x328377fd43b25d091ff8d96b26257fef39324e8e004bc5703e48087aeebf39622ac4e56d9b809c035bcf,
      0x26ca608620b3a10ab8d180a114637ca6009119349407e5798c453bdf4fbb1bfa8f8137d19eb509fd458b,
      0x5ffad1a5ee328001578e05f5fffce092af68000dba38159fffc3048b018000dc5a8301fffd32e92f0879,
      0xf5a3800041ddd2ca1d58fc46b557f74c59d1e7e0049b5d7b4c7fe3ee61f199ffecb168f3b803b39651d1,
      0xd8076379fff4d27eedf80170fb1ddca00d824f04c2800390b23879fffab6ad699800005dd3c8dfffb4cf,
      0x000240be17e7fffe5e773a5ffffd361445873e42b07e09ffe2ca943f3803ac858fa9dff3c4df742d7ff5,
      0xfb17fbe30a91a99f98502bd2067e996965af2604ae93403a68302d981e0d1e506336bdb47ffe12bc7e5a,
      0xf37324dfd693cd2a9c8002d7556671fffc32fbf0280003a21430a025c9344c0a8022d42bdbf5ff54360f,
      0xfb2ccb6a277ffbadf3201200179292e758485045e739e07b0f60b5c580951f734c51ffaf2e87aff7e8ab,
      0x5a7ff089d0cc9a001795ac08e8026204f4505ffda487df537ffac5592196001d9628f2082597f2a7749f,
      0x267ad6010a9e26d117fc965f6cb09fff10458cf07ffffafb7d0a116d5aff6287fafadac5632002229c75,
      0xeeba9260880219263bc59ff8f88065cd7ffa7968a3d9fff62341fd9800bbb7911c2007b20f25797ffbdb,
      0x000000000000000000000000801540ae01060029da7ee417fe4f64d3fba00006b49725844d24cf4c11ff]
  | 2 => words [
      0x998a000b3b7adb78073aa48e2ee0125ad60e7a7edfb20d635204cd6c158af80bd28d786f5c871477fcd2,
      0xdd20280779c1bf80dbdea9461e24df8088822d9be9ff1bcca948e7ff72cd6b496065412964c27ff349b0,
      0xffd4831684a098c3c2693d7fff4ef99a8a003bd192c987fe8c3fd3fedfe5262e253c801ff3ae46060981,
      0x521ff2e5bdb74f839320fed411b0221fdf8e382cf354d9c51f46804825af8079146d16bdff3685839fa7,
      0x8ccb857e953bd3ee0e0138eb153697ff6d684457a018ac70d12380097e8a7e0dfff8fd251587fe4688c7,
      0xfee7534fa60012430846f7ff659eb1d41ffccfa01cd468fb0ea5d702005bcca54a176a552106fa603abe,
      0x120d046f5a32187c0a8e5639a3dee4f3933d80619b37a5f5ffb652e7d63800481e9977604d3499f7eb7f,
      0xcc66780b289482546016f742c10a802cf4870765ff4330d3e137e80ec8e386537011f8a38e7c5d545b5e,
      0xcfeeea4a5c2b3a3335937c8f9f5e74c5fcba596889489226f41bbde3c79d0dc08e7d0085cb0be606f916,
      0xe01a03ff182d7ffe3cbb620a000088354407ffcd5ad63be0009d5bd2557ffc8dd7ec7e000b9be35bb564,
      0x02267fff610bfba55e96fb548fb82f28535bb29fe987a38237808fa548766a005e1fa058f7ea62f97635,
      0x9b6dd4b200253ca17cc7f8baea29d41fb6aded3ee37ffd1ba87c46000393d2b787ffff4748ec6001ff20,
      0x00001fbc888800047071f29fffb084015358293ad715b200a031ba7a17ec22f7b8b9e042014b9237803b,
      0x7f4815fa3aa592a23ab9e6ae6887ad48a35c4de5f8bfe72b76f57d97212f69426fb2249a8000099fcf7a,
      0x4506b5e0e3d31795a47ffa62fbd6420005f37b3ee7fff4b394795f2f2a56d3b77f413a4951ee03b1cca4,
      0x1a89a1382a8017c346cfadff7e59d807d672467f88421d5b2b6c18437ccbd305dc5201bc8015b868804e,
      0x9380550a039ab9ff7e48cdcf67f2e4e4c046a00cf714b3b8800e614ae3adffaea30f66872f2ac1184b60,
      0x562e35fa6cf9567058131725a44c2005268178da80001b98d059a0268b8362281b9c4cc25f9ff441a37a,
      0x5efddaed47f475adb7426026a93dd019801e64407ada00363e150d77fbf78e61e6dfd5acacb1e8800b65,
      0x0000000000000000000000007f8c45fb13b1ff0ded7fadf809616a30811fffdb1ec0b36857b58bdda200]
  | 3 => words [
      0x646dffef53e5dd980017c004896004f02ad32a7ec8984cb0c5fa6fd27e0697fead002ad7a643025d137c,
      0x0cc5fb38b3a42f9f30a252ba7758408049f00b9fd1ffdd89a9548800466603875f9e7403e4957ffe96dc,
      0x005e100d3c1fdd3ce528147ffef7c1f4e6000dc53e9307fe399780611ff70adc0ad07e23121cd72dff78,
      0xe95ff9e981a94c8013dd5345a68196bcf232a7cb69187fc4210d2edc5b8e80a9bc38f3a1ff78acede398,
      0xa75e778017ca1067a1ffce23041cb7fffe1db1832011149ecb6480007a8148160004fb828c17ff7f3ca3,
      0xfdd35e51ddfffc11f94cf800ec29b0cfa00433f751bfa51aa54c672602cca8d34708edaeb536f89faa06,
      0xd1eb30b7a0c5c723ebd95e455926b2cd5792800b808fa1c9ffee0bd3a198002470bda05fda4e89c9137f,
      0x5881b7fc5272baaf1ff8f8a918778001a1e7f52dffea6f8d9f680068af76b1f68727e3fcbf86a1635f15,
      0xd0387b6c6678081d587185dd992f3db205da8820b807055637d557598bb39efcad7f9dadd0c8ee00953d,
      0xdfd6200c4a5d7ffd340808ca000c839edf680024448fa06000706ed2378001286c3c45fffbb01b80dc7a,
      0x85157fffedc5e57b14b53212e4f7b00a7912e5202213da0cec7f174ff3db29ff57d9b5b9482665fe534b,
      0x45236169ffe330d408a80bc0c24704607c6e8c03927ff892647fd6000ab904ef6800006696a35ffd7862,
      0xfff8f374eb87fffe3e9777600134fbdacbc44c5043fa69feec8b8a9a182182aad7b91f91d296538d7f95,
      0xb877db6c59c0f4dc28b57eb84b72e2ab9dfc562ce374d5eb19ca5013d3b250248b32001380067b105589,
      0x1bf47f1e79718e6d307ffdad56871a0004b0ba95f800062333d3616a19738a23814590b73de1f9acfcd3,
      0xd281c70d707fd743869c0200de4169173aa9d049f1d8648847d8fafa857e03f5f40dfd05ffdac3e7240c,
      0xe07f6e37f9d23600de5e9f2ed816779c6d3e1fe9c625a757800000000002000000000009698b9ea6699f,
      0x000002094ad5fbf057deb91fcbe8dff72bb455657fffd0b0e3fea4503567ea17d0aaea2081201421c32d,
      0x5d283f8de813c88d0efc5fbdb94ce4677fcbe66ce449ffa303499fc806e9e7582ba0488ed7f397800000,
      0x00000000000000000000000080c46515fc1201b357e6fbd7efc56f8b01e0003f38fecda88e367df1cdff]
  | 4 => words [
      0x11adffefba8a4627f88c82025fdfee18b903a18144d6a68ecdfac75b0889e7f56614b2a89c1ac71d5237,
      0x287771079e35d8e36a9e90bd20cecb7f60a188e69e00fcc8db0e080097e1b8105f8382a293e2800d87e8,
      0x002f5fe2bf9f60159f8a42800246738e91ffc5b96e190800af7e5d0ba01701f23e2e802c217667a9f6f6,
      0x29a01229751f8d7c7d6fd87a8db17e94398408146f148bbf1f6f3e9ed8f17f6d6f75496600da47ba8d68,
      0x85543481404862f431fefa7c990278008384127f5fc60bbc35597ff6786871c5fffd1a1994d8024ddfc0,
      0x0089db6acdfff4e87c9f78002a7d327da00241b570cb69081e5fd491fc9247ea4a277193c72632a031f4,
      0xa20b5ec83fd718847bc1674ee4181123a1287fe0564be3f2001e7e74cc87ffac24448c5fdb30f0d7ea80,
      0x45c5a7f430c461eadfee951f3dd57fd36474102200b9fb969ef817e907a65a1258edaf48b87be7e11e58,
      0x3a51c8769c5059e6ad047c9840710089fc6e6b50ccf892276d545aa3be403e538882f20b870b19f920fe,
      0xa0175bf269b67ffdf700a20e000565af601800352467b6dffeab88d18c8003bb30b779fff3661f416560,
      0x19cf8000951b7fb55e9580fce5782e423c7c331fedd5129c3f808004420c0a007b5f2f49d7e8e4a4fe7a,
      0x323881d9fff690ec0e57f9821bc0e6dfb809d5d73a8005c32364bdfff9daec157800034226eea00021d7,
      0x0000e7e01997fffa3ce2be1ffebcf1773d582850eef6e200a1a7beba47ecc5fabbe7603e6590ba478040,
      0x410814982ca59622425248fde9879bc2c5bf79e5bbec269146f40d2c7dae693df7e53e6b7ffda7f6b876,
      0x4506b5e0e3d31795a480078ceb10b1fff95878d7c8000d489d6a1f2892f5992e7f431d41847e03ad3db1,
      0x1a89a1382a8017c346cfadff7e59d807d672467f88421d5b2b6c18437ccbd305dc5201bc8015b868804e,
      0x9380550a039ab9ff7e48cdcf67f2e4e4c046a00cf714b3b87ff19eb51c5600515cf099872b07b07ae460,
      0xa9d1cdfabbb7ae4cb813bb8a9879e005268178da80001b98d059a0268b8362281b9c4cc25f9ff441a37a,
      0x5efddaed47f475adb7426026a93dd019801e64407ada00363e150d77fbf78e61e6dfd5acacb1e87ff49a,
      0x0000000000000000000000007f8e996b463dfef62bf2d6e8098d93ad525fffdb1ec0b36857b58bdda200]
  | 5 => words [
      0x710a0010e2e40a8801c95692da1ffeda819c8280dbe651482a047570366ba8053a165a3ea0be506048ce,
      0x5586d6b813b01f06d2e0473d1014987fe21f84a6a9ffe21d652977ff9e9e2349a06a1131dd017ffe05ab,
      0xffcd14b5a5e06006d810d38000afca3b5a00174e7bb777ffc26d4b1d5ff636b4a73e80ffd07a4876047e,
      0x121ff8f98e4dcf8189c71c203210e71d768467fdfdcdadb3201bc36d528e7fe87a36e199ffeabc85b1b7,
      0xe709087f700e650a3e007c24882f67ffcbc36ec7e022b93f8db48003f69b81be00030eede1a7ff1c036b,
      0x00007a8d5a0004831aa44800026f97a55fff442ac08b84ec65c96c1a0121cd17a2c81e4b0d96151ff7e7,
      0x99fe0a719bf757e75d3e5175df3e18dbe9df800760b2200dfff70156cdc8001cc5fe7fa018929559f480,
      0xa7feb8057d5ba388e0081dc58a76800f96c49cd9ffc38029cf07f73ed9e7f322904eacae5980cb681af4,
      0xd7818a9c20a637f332d6809d8593d33a00af45562d97e573bf941b5f53171bbf107f0dd1edfa72024ddd,
      0x1ffbe1d4265980023d02d551fff87b2faf37ffd6def4f5a0008a1e28f37ffe3828a5f20006190434c87a,
      0x47617fffd0a600621d5953fd18c7f7a3b3ac9ce0032e40714a7feb0796b939ffdff9801b18045be3e069,
      0xb081a4b6000969fd94b8011af96a22a00d01bbc35b7fffa5aba0e9ffff4f6cfd17fffe7f355560009821,
      0x0001f41a3648000373aa9820005f2490a6873e9857ff79ffe25dde7ca8036fc8f3c21ff4ffc65cdf7ff3,
      0xf8d7fc6b682218df95b0141bfe7ea15bf3158e04c92876d24830d27091e3de52328cc2a77fff141d5142,
      0xf37324dfd693cd2a9c7ffd23af35b20001619b8197fff6f394f6e028b292df0280221ed4bc19ff55c68f,
      0xfb2ccb6a277ffbadf3201200179292e758485045e739e07b0f60b5c580951f734c51ffaf2e87aff7e8ab,
      0x5a7ff089d0cc9a001795ac08e8026204f4505ffda487df5380053aa6de6dffe269d70e0827190ff7f71f,
      0xd9852e00edfbd85267fc5a97ce145fff10458cf07ffffafb7d0a116d5aff6287fafadac5632002229c75,
      0xeeba9260880219263bc59ff8f88065cd7ffa7968a3d9fff62341fd9800bbb7911c2007b20f2579800424,
      0x000000000000000000000000801468281d3200327df7ec87fe3f55bdde200006b49725844d24cf4c11ff]
  | 6 => words [
      0x31e5fffe4cac93080000bc57786000c7801d407fd2a635415dff9611b762b7ff85a0da40dff8bc3b0fef,
      0x86b2c877fef7d8d9f4dffd5500dc7f800abcbbba9dfffa8c4edfe80008c3bd26dff58a3af2747fffcace,
      0x0005552e4e1ff6f15008c77fffbb27d675fffe36d555680012b1b292a000ffdd7a7a7fd5560e738dffa0,
      0xcca000defa69457fd6030303d9ff0dca661f9800029cf2801ffef941b9f98008c95dfa45fffb589cbd98,
      0x3f5c4f800ee508ea15fff29edb84e800048e526e5ffba30ed8307fff8dfec319ffff6272f7b8001f52db,
      0xffe2e60d4dffff52e64608000700517ae000500a95d37fb13a17b211ffdbddd1bd47fe524baddee0005b,
      0x0a00127d8286f800f3109b72a0078ba064b0800294ba883dfffe8ec787c7fffec44aa0dffbdaed6e257f,
      0x882ea7ffa25efb29dfff569495447fff1ffa6caa00032fbe53a80081c551ac1fe60da1de4e7ff6f93e3e,
      0x3dbbbd6e1ff9dc3aaf567ff9ed7feb49fff8943d544801055780e86006973ab0d5800cc97971ddffdfe1,
      0x2000282de9757fffdf800a6600009ee6b0980003ddf6d7dffff22f473280001ee26b89ffff94c12687fb,
      0x6251800002809fa9fedf043c20c80051ff218f1fffdfccef6b800090474b1200021c97aac7ffd23a3f13,
      0x7cb29f15fffeed2cc1b7fff645ee9b5fff7ffe7aae7fffeb1a11ee00003e6060480000148bd3dfffeab9,
      0xffffb4a9f3a7ffffb81ac5dffff7e267627fb8a9e74102000126723b57ffdec4597b600069b0cd0c8000,
      0xe2480021929287600427706ebd800ced371881ffd08e6e82f7fe1dbe258a6010858af1e08000316e70b5,
      0xb1b6a6200197da920e80004f6a8475ffffdbd312e80000d2df735ffe460bc8e27ffeb1a8452e00067d23,
      0x002f8205c380002a8a5761ffff17e6a857fd37fd4fb8dffb4454e5517ffa43b6a47600031bbfb45800e5,
      0x7d8000983ce471ffff17c82717ffe889a7d5a0001735d9df7fffb2c5246a0001b4f88427fe7b5541ff20,
      0xcc10f1fff71f4247e80024799e85e000093866e3800000316781ff5468cecb0800316dbd54dfffeaf9fb,
      0x00aa0e1007ffeb57251620004536237880003668487a0000611b0027fff8c7b57f1fffb43a7e8f7fffc2,
      0x0000000000000000000000007fff39272111fffdf9954d0800116927ae1fffffbdfa307fd5a5f806ee00]
  | _ => 0

private def facY (k : ℕ) : Table := rectangle 46 12 <|
  facY0 k

private def rem0 : ℕ → ℕ
  | 0 => words [
      0xe149cc52bd29c00cd9fc025f6e47cc7f57b50080009d0e4efc0ff04839000cda03a45d1d6abc819c8c00,
      0x5bb3400800116c46ea45bcccf17200cd9e68c28f55cba65d37c008000a8440acf18d5dbe34007fff0f2d,
      0x0012b0272438ad468f5400cd9e19ecf9fba20f7cff80080018f6c8d3d43aa226b8007ffea4f804fb7a4f,
      0xd3f146c182f2007fff172017922a91358cc008000a3282d46b08ecd068008000ac117b17db217a3f8008,
      0x6e9b007fff8eec05b45974c7c48007fff818a616dbb58fd70d007fffb516f69bbbc45b57d80cda127c6d,
      0xff6a1f6acc3d6a642ed80cd9f62cc3a91e1b04660c0080005a8adb9d6d5d691c6007fff194551960f461,
      0xac8d6bc3906807ffd610262580702642a2008002a11f5329d607b4880007fff2f00b247730f58d4a007f,
      0x8de008001647597106b20683c200cd9fe59b5e762d9d1f87000800215bdff27324f20b480080005bb019,
      0xfd5b4465dd4eec2d2100800221a3dcfab06337868007fffb5aca189cf634ee5c0080009540cdd4343c12,
      0x93a9796e7e00cda16031e3d72bba64b05007fffd98348864c9610492008000c7121c242b0631e66007ff,
      0xb2008002c8fec557bcd2e2e98007fff897dab9483cd212540080011eac7760ea6042326007ffff3dc488,
      0xdc7c5523209e77a0f008001cb8e2a5c10f93c0aa008000dca9d16f29e103220807fffecfe73b8f1c5f9c,
      0x38c1443c7408000c43e9fc8652c7e60d807fff59a9d91946fe1afba00cd9faf480c7867468f824007ffd,
      0xa808000cddfeff5aaf5e85fb008001758d73a2a9696f0b5808000ec6e06c5b2fb4384f807ffe1060cf4b,
      0x1b06be4bd22577ca358001174a962175bb201a20080006d5eb6bcaed22fdcd807fffe43525224f5b01a5,
      0x9a7d0d5800800009260cf9660abea280080003fe3981f642804b200080001c3cc12476d4164c500cda10,
      0x00800029c5369e0b9bb5b20008001e3684f9766308bbbc00800115425af748d702ee8007ffe738d32f60,
      0xdf61fd4de4e7c7d808000bd89eeb03682f03cca47fff5e71ccb082acb8d46007fff2cfdd4db25d69387f,
      0x75578ec007ffe70bcc2ef88d6416af808001aec180c3a90f16279008000b11cf384720670c6a00cda07c,
      0x08000ed20e695dec525e070080000498878d4ea5c7ede0080009a36dc71ad022a28c00800284d7b5e4bd,
      0x6fa0f0bd0d9220a07fff7d19db717ac4d51cec47fff8832b8facd4b8969e007fff456a16decdab925780,
      0x000000000000000000000000000000000000000000000000000000cd9ee39a5dc7334efc7f90080001fd]
  | 1 => words [
      0xcda462536fa9200cd9dcd6610de48c998731007ffe551e7c0a522481c5e00cda040cfec5ad8974539800,
      0x04310007ffda1845c5e4a57f805a00cda40e1f579f04db874ba00800092dbd83adeecc8f80008001b1af,
      0xff9027e5c9703e7704ba00cda646f580f7cdab2d4e8007ffdfd1279b49bdb48776008002ed84f17fc6c3,
      0x44b64c2ed242008002407aa04b70c10e3c8007ffec7c4938825876692e007ffafbecf14f16f785084007,
      0x41e70080056eab50bb12b60ebb60080005c6f01af6f438cecc008000e06f660982330838680cd972b2ae,
      0x03feac7dcc779a756d300cda684f552bddcf47fc6f007ffdeff62d499e83645ce008001e2387461c2bcb,
      0x01af824b801008009c57ddf883dcb86034007ff5c6837b31c5b7371b8008000c31486e51b2c9212c0080,
      0x598007ff702cb05b10d5072db600cda18ac779ab5a7297a76007ff0adf7aede95f3ecf1b007fff1c3c21,
      0x1925955604bc3fa0da007ff7509e1e4859d2ad46c007fff81dedda2020e62ecc007ffdf73c06709b4b97,
      0x4d0ba2f3d000cd984b098ecaedcd9e32d008001395e4b797b410d25e007ffb481da08940ebd0b9a00800,
      0xea007ff7f96c986219df4966e0080012a1dc3cef2ad2a2ee007ffdba565c1352bda38a800800037f417c,
      0xaa1f5a23c961a6d54007ff36f2ecd4bb1c9f6a52007ffb16122588b0a55cacc00800140a32072a55dce8,
      0xfd61d51a7407ffee35674e6ed79937e980800477067ff00741ff36800cda214e188d70d12fbcce00800d,
      0x6807ffa0e679ddea3c16ca83007ff500f10451aebd93f7f807ffcdcb36b853da4ca7f3808006f9c1b966,
      0x2b579a3513ff969a357ff91d7cf8fbf7deb97e0007ffc80379c458cb14b0e7807fffb724d01078223ef3,
      0x2726d8fc007fffd651c4285a6414406007ffd7eb03bb167109bc5e007fff38df13a032a96a8b900cd9a3,
      0x007fff72fa2df7cc7c8ae32007ff344ad129b60a287538007ff988b63b469905590e4008004d0680bc88,
      0x405739576557553807ffac1903894fa3adef24a48003fcf6c0b7431e6cb8a00800515b965a9912a02695,
      0x6438434008004c9dab97e5bc1c2aa5807ffad669c345d829b4ebb007ffbd252925f5ce8d4af600cd9f23,
      0x07ffb0b72512e1a34cd631008000883ffefaf34067606007ffa1c5f23e8107367e76007ff841b5f8251e,
      0xff995be5c2b77ea08002c43870842e353045ac48003ca0bb098dd5257560008004fa2d88f3f94c68ada0,
      0x000000000000000000000000000000000000000000000000000000cda8dc41dec8f7b3fb44d007fff91a]
  | 2 => words [
      0xe721705f07d4c00cda5f86d1332f973084150080012de4f652b1578d63400cd9e815401b77f5625c2400,
      0xc9f4400800234c434b6c5286597200cd9b55ee7958101f5af68007ffc5e6ea04d5d2bce1b4007fff4a9b,
      0x00a26f2fe242673e65e800cd997277463532f27c60c007fff15b3dd0f9e5dc5818007ffd1a2231b4e0a6,
      0x7f67e8db153e007fff5bbca40df328efc88008000ef6583f517c1f8938008008e307bd154739c7e98008,
      0x342b007ff46bf4cfbe6d449f8b4007fff0fc828319b69eaa03007fff9c7d3a874555ca7bf80cdb7add41,
      0xf81bac61f9234175abc80cd917e5b4db83284e4f1e0080051de00d4f5de4edbce007ffdaa6669c308495,
      0x9c08d6d2227807ff31eb80d65ce4d7daf200800a017324c7ccfa8104c008002218cf20d8e356eee2007f,
      0xd0600800ecec6392a9a6947b2a00cd9ec52151d3f0b7f6a7c00801e08d6b6fe3da73574a008000a94fc3,
      0xd3666adc7f483e8aa300800ca9a8ec7d23eadbdb8008003074c8e0c206c653ec008001c525b397638a31,
      0xc26df5501e00cdaef55d9adcce0c7bb05007ffd793a9928e039b36aa00800761deb7b37ced2cb06007ff,
      0xfa0080057c019743a4a34aed400800127f92a0e6e6eb24a8007fff0da72a904d67c33ca008001cf5808d,
      0xdd1ee47db64ce51ed008015fa32b2df4cded821600800662c69f428275661ff807ffacbba2a5348604c3,
      0x07d747d93407ffd4c614c98d2937e2bd807ff723ce9589966e8167a00cda18ac07268cc06df59c007fe8,
      0x680800b55854a838c1193057008015c0520cd1085cb5bf9808002e3474c2cdfe28ec8b807ff6ce11d0e8,
      0x7f915c3ed26ebcde35800ac0424c2e32cfb837e00800788ec0c1b3ea6525f98080034618a615046bc518,
      0x974bc758007fff42b6bdf42e15ee4100080043075994c30f5866cc008000fe4745aee4843ac6100cdabf,
      0x007fff94692ab1c470177c4008016c65369b007c7afb68008009cea299d625bf771a8007ffa2343e33a6,
      0x5e0c51ea9ef440d80800a378719030dbcf3270a47ff9d60f4a01cbb6a7d9e007ff8905429c17ac5d072f,
      0x4c20aa4007ffbdcc0d8d2d3b8b6d63808003aecb15de42b4d91350080071a1774ea89609652e00cd9fe7,
      0x080061fc1ec936facf79b7007ffeddb96585ca5dbd4fe00800e2288a7b535e91531c008007dc0b4cde8e,
      0x2a4585d32959a8a07ffd27d3e7b63f3f77842c47ff791e5904f200cd18ba007ff7892f1a2c9100db72c0,
      0x000000000000000000000000000000000000000000000000000000cd91028d278bf9e7f5c1900800041c]
  | 3 => words [
      0xf65e898650e1500cd9cf9cb1ac2b55f7fe94007ffe9218560eae196a71400cda3a6ea06fd0c4e4114600,
      0x15cbe007ffef83b1ab31954b808e00cda556a44a989b8afc7c8008003a5804acd23b4451dc007fffe191,
      0xffb2eb48adce3d58ed7400cda22390d18ab45c82729008002f50b147aed0cf1ba40080020bd7470737a6,
      0x7bb9152f4b35007ffd2faf6fbcb83123f180080010cc457dce54b5c576007ff8ed886c8267a55c372007,
      0xae6e00800a3ae9c72246f386996008004b9a5db7182dd1d02c007fffadf17a21415b6af2f80cd80f06d7,
      0x0725d93afb5b0c7007300cdb1d7968c0cfaeb6ee4b007ff8136b048983312e6c70080023762ad674c991,
      0xd6864a49766008007f78404cdf503f69b1007ffe4821ddc989a44e191007ffe6e7f6ddc3dc5aee910080,
      0x832007ff63970980ccd55f1e9800cda077d65251c0e7013cd007fe3fc8d6a34702bc08f8007ffd2cd476,
      0x0de18f748247c3e6e3007ff6094182e3591591cd4007ffc9b707f1037a57546c007ffde9cddae508dca7,
      0x3b7656c9a600cd91ea55272d3bf89ae19008002110a1c889fd589fb7007ffa6d656a63a8ff8d49400800,
      0x3d0080029a0a893c2ed183bf5007ffec80cda4fb62c4ba0700800397a7905f73aa133c6007ffbe48d5d8,
      0xda60f690c514486d5007ff10108ef9714bcf242f007ffd568ef81df2227d84f008008b0c35a7674e57e6,
      0x6d86483d440800545cb95df972951186808008db9911950531982b000cd96854ef23d8d67d380b008012,
      0xd807ff7321c6ef4449117790007feb9e7743a034b2b0b618080006a65da16c5fdec96e80800600fef100,
      0xca7cc150de2721c3357ff95f83f982c26ee5f09007ff8da2b8de85d74a75f5807ff922f69991fae9b9b4,
      0xa4ef04e1008001ba324fc4ec00e9c84007ffda3ec986b224616e2d008000021244e674fcccb6800cd95f,
      0x00800239c727b424c40923c007fed2430a2b091832d5d8007ff8a93fc2bc36449593b0080033740a08cb,
      0x02f13efec1c092d807ff67a5145aa921f7fc8fa4800389d08b000bb9da833008003779e552979d00f537,
      0x9083ac7008001ce0fbbc1b6b758287807ffddd2d08ee9ab360106007ffb1a70c923fa6371e9100cda309,
      0x07ffd4dcadfbf640d2a181007fff26b45c6c9f5a0feeb007ff02add9681fd100e42a007ffce61b7aa01f,
      0x036688559c677fa07fff4ae4eda3a76e872fec480090fd56652db6f8e5890080062f09de3aa97a668bb0,
      0x000000000000000000000000000000000000000000000000000000cdac807141278e014a653007fffa31]
  | 4 => words [
      0x83f1c8c9a3b0800cda0ce53f27b6bf8c00c50080018dda460914811a2e000cd9d69a483e00d171b88800,
      0x4806c007fff838b7d3d3c7df678e00cd9b8ff9c376fd97d2edc007ffeed0f22b3a927dc9780080003f4d,
      0xffef2c929063e9824c0000cda332b4e3fe74eadab78007ffe9ae1675315f46234c007fff2e25faf30ab4,
      0xc8240ba4b582008004516c9dc09e9024758007ffcbaa89e8b23a23dd48008002dc1732cf673ad0c5c007,
      0x2bb3007ffbcd2b220e65d68b104007ffac5285c6c41a07f3810080001f3626fef553ba4ed80cdb8c40f6,
      0xfd08cc9ab1cef66796780cd9380f899027e14a8dd00080075755ee8c88a4d7206007fff1aaa1d368e9cc,
      0x20edce7bf50807fff88001c063fa8dd82e007ffd2878aee4d3e95f4f8007fff42c8f3f0c04c18082007f,
      0x69200800183a66568f8cb503b200cda0f417f4c57ad610a1c00800fba40196095ff53408008005ca134e,
      0x1e0d7b04a10a01881100800459d83bfe6425486e4008002097360de82efa4d780080026b6115e2778201,
      0x1d1121d12200cda77ac88c074848a4f95007ffee3b572bdab77f7176008002b30afc15a1058bd7600800,
      0x7a007ffa8a4cca34257f0e62c007ffe7b73cfc76f549b490007ffbe16f3aab5daa7708a0080034643b07,
      0x2f16878e636457fbb0080023cc920bd637284d3a00800131e6e1e316adc38b6807ff8c7c58ead98ef239,
      0x7ed94006b407ffc8f1fe3b8a52552471807ffb3dad1b5dc7cbbf7ce00cdadf46f1646ed7ebbb98007ff7,
      0xe80800211ddc625165c6d16f00800bb7d81e27bd82b6de5807ffe5d11afb64e4961fb3807ffee1b22405,
      0xb59a869c921d039a35800190d7e29ad37b7fa22008002b71c11a4bf2e721a1808006a6f743458ecf5275,
      0x38708220007fff5d5dad826176ecd80008000004775092be21faa8007fff63e3773d47398efb900cda3c,
      0x007ffd674c4637621212f780080085f7c8d5ea2940d6b8008004060d98f9a53f68cc0007fffe17b09022,
      0x9e3fde70833c2218080045f22007eea5453a74a47fff97940f25c62ea6a4600800095afad75c26ff1dcf,
      0xd31eb1800800087afdd61304fd9433808001c0e68aac462e7cf89008001114a85c8e72d29f2600cd9ccb,
      0x0800055430ecdf3fab262f008002b9cab63fabb96329a00800a8c1ae18471bd26e1c007fff46cb0f147a,
      0x2d78cd24f7d774a08002712c1a0eb8ff0c176c47ffa1caf323f68cf61656007ffd3e7cadea9a2c9e4640,
      0x000000000000000000000000000000000000000000000000000000cd9a5776a8e59398ddac5008000efc]
  | 5 => words [
      0x23e26658052da00cd9fe46ebb547f99ef169007ffedd16edf2549d1e40a00cda12379be02e70bb4eee00,
      0xda3ce00800126d3b16ecc37a994c00cda35fcc8e0cabefd554a007fff422489585704bf3f4007fffea15,
      0x001f372285f0ac4adbf200cd9afbe6eb16b31bfa10e007fff8753fc823dd4e8c90007fffe38800167679,
      0x64ef89ba7ef2007ffb5d652a8b7a10dd24000800324990650f69f98b72007fffb30534b34e3835f2c008,
      0x8bcd007fff5609f342f7d0e833e008002c42b1e66a5e92de0a0080004afb68c5feb07f1bc80cd96256aa,
      0x0041d33291014b76bd100cda614acca699f53be83f007ffbdb93b9f5ce748bcb0007ffff61280be31ef2,
      0xe75175a790f007ffc999c5b4ca0e09f8840080010fd24715e563995ba008001d7d5d1e23d183caa60080,
      0xc9400800172626345f0d96a98e00cd9f1d815df5099a4ea16007ff8e841895b200abe0f1007ffa9701d1,
      0xccc7a1761ae80f56dc007ffec7c407549f523da860080001a9ae52e14b1e84fc007ffe414c31ece79f3d,
      0x8ff1c30a4200cda0860b18a2cac351adb00800248ab7eff3a941d55e007ffeb851a2216db1fa93e007ff,
      0xe00080030db87ce730bc0ba58008002e6ffca5ebce329b820080032de66c3281b572a78007ffee1264eb,
      0x35cfec7eedfd1afc4008001567eb483e6701a9e0007ffd40e5a11cec7a39240008002a29eae6005fc2d7,
      0x1947959a7408000cb4975ac7c856685f80800114673986e3779851600cd94aa9a42d2b64aa8308008001,
      0x08080007456af04fd7dfeead007ffa269af77bfa27eb22380800082f3b1e4b68a9f82f807ffe06868428,
      0x38b8fbdbe3621d5a35800002bd84e7884e172d4008000acef6a9122a9e6ccd807ffd0604aeffc3d2e778,
      0xb8c7eb68007fff1628665467aecc106008000cf559e110e4d927180080000180e40900fa2cd8900cd9fe,
      0x008001944574e269048b548007ffda761cdeaa216a9c78007ffebb73a00c2016398ea007ffe6f159f6e4,
      0xa37437288e930eb807fffcfb57a1bd75240ca2a47fff949de8f7cd24c91d6007fff7bc0fef7011e200bb,
      0x10857e6007fff2be76e936f56964dd807ffeaa5bb39b0e784e6d100800005774065cfaca822000cda250,
      0x080004d3f56dac36669f9f007ffe950e910313b142b30007ff9fde06834b99d5c60e008000c7f30920a6,
      0x3c570c18d93396a07fff131c47247b1226dd6c48002e66031e65c94cc4dc008001a9773feb48daffc380,
      0x000000000000000000000000000000000000000000000000000000cda210c64d2edf7c732cd007fff0aa]
  | 6 => words [
      0xd734262d946ac00cda10631760aaced4bff5008000e91bc00505320217800cd9fcb6a2a93b798d600c00,
      0x4676c007fff367b51675c71763fe00cd9ea8a0d515b139658640080010c4fa26e9e2bae56000800044ba,
      0xfff82763e92e8d7952fc00cda563e36c66f9426d80000800012b0b01d3c6f3f8b80080002d1bcf0678c3,
      0x48b769770eda00800352576b97a3b2179e8007ffee8fe57c314e1047bc007fff70d93bb47ac1207e0007,
      0xbf1f008002e22f3e8de5dc8cabc007ffe3cb72b83b1ef44beb007fff250f2a547cb87d87780cd9e84d68,
      0x0019d6f6bb771ea1fd280cd9ddd19a3329b02d1eca0080012acfd84e2a4a80962007fffd8386c7204335,
      0x47301a48511808002d7f977ed9d152bf66008000a7855bb182b5d97fc007ffe0685d62a60e5c506e0080,
      0xb42007ffe552c48f6a69376d9200cda0df6962fe28613a1c0008003059381c05be300876008003173c02,
      0x2ec15421ecc8a239c70080015062f9fa9ea60ed24007ffec1c457c69c4a54b440080018485994a8d5dd8,
      0x83db8f961e00cd9dc8cc6a0faf526a021007ffbf79d01fc6d3998622008001af3449591cd55d60a00800,
      0x22007fff1d3232309d1be9840007ffdd10c48ed5bd8db32c007ffe3d4abdbd11a892f7600800038c79fd,
      0x65ffdfe271aab28a9008000f7e66814a178f9a720080026b5e56d642fa8abe5807fff61f33bb4c0f21e4,
      0x23025f7bb407fff6eafe43877329e345807ffff3b7533ac5a3ab33200cda84725b4228705be9b8008002,
      0x6808001284e516d82dfe567b008002a62992e9630b79fd5808000180cdfc8f497015e380800368464f95,
      0xe437c26bd5bd836e357fff19915f3a9bd2da3f2007ffed547c1b4ba5e323f9807fff89495c155445b861,
      0xac2827e40080010f17602ca3b6e7f64007fff0afcf8c609dea8e14008000615140a10774e662100cda19,
      0x007fff42129ad57698a2cc40080013d590a34bdd3a7adc007fff78fb6a71aa09803d8008001a15cb6dcf,
      0x294ed54eacfc065807fff27b4bfb518b0bc1c0a4800096b15239e55cbdd6a007fff3ca7af5b59ae2f0f3,
      0x64daed4007ffff3e8904ed8739ad8f80800127c76f6337f80d6f9007fffeb2418f71c32b141e00cd9f1a,
      0x07fff7cbacb90f6ac567df008000212af95363f68e042008003f420038f8ddebab500080011604d3bd72,
      0x5caf258ada0398a07fff6e49ede979a804a4ac47ffe6e357bf37717d7862007fffb4fa7b7e179116a5c0,
      0x000000000000000000000000000000000000000000000000000000cda0addd7959e17236fc9008000c26]
  | _ => 0

private def rem1 : ℕ → ℕ
  | 7 => words [
      0x061e26de88cc680cd9f349c49e485d04e515007fff540ef9c3d8ff542b880cda0fb1a6b78dae1db18a80,
      0xc1e19808000bb4e8d6cd5571f81100cda0d5f49b7c82153a771807fff401c09883139ebd64007fff49e9,
      0xfffcefeda50bb2ced04380cd9c3e41b98ee43b7a2d90080010d537f0e414c16afb80800032d8cc7ff6ca,
      0x98056cd94c68807fff2f155dcd57160ba280080000ef9d228367b8bdc8807fffa4c79638675058259007,
      0xc2a4007ffc49c774841faaf26b1808001747d2b39fecefe4c80080012cd03ebe5f2b25cfa80cda65c0dc,
      0x000bf098b86f5f12f2700cda1e596b75f4859b661f008001239a2d5e7912fc99c0080001cbc2340018f3,
      0x957dc8398a90080000a7faa4738b59afe700800035124f98182bd756500800160811f643e35803ed0080,
      0x66b008001e3cf263b1b31448c900cda0f6fe6e3474cca74fa007ffe96803dca5ee28ddb8807ffe02bb82,
      0xf0d6b942c06bdce189007ffdee1b17a90c1a7accc0080005d863f3084761209c807ffda0e3f33e48b0dc,
      0x9e81eda2aa80cd9ec9804c737874fe07f8080032353a32d6c5d0aa5a007ffdf080290673b0b7ca2007ff,
      0x6b007fff7abdfa2c80a691a0480800090d8456086767c02e80800062f918743af5af460007ffe7ec2814,
      0x268f76daf0c86a446007ffe755100fff6096bd8d807fff0e7909efe3a7b979300800113ad2bde5278003,
      0xee7ec5bc7c08000e1695e1415b387f8d0080008218591f6228d0af500cd9bbc800f9a7111bd79d007ffe,
      0xa007ffdb8c9274ae19a70879007fff831b5c7b817143d0b007ffff8b8862b1e1634c30807ffc32bfddf9,
      0x340145a4d758b891b580017c7d1394d9a20291c0080010b6dfa174b2ee3af3008001928d09e2ff04c45c,
      0xb0530bbf007fff84aea34bee6f1577f808000d2e9366ef08557bcf00800000506c91c5fce226900cd9d9,
      0x808000e6a7cd4a00642135f807ffea6b31ab5247d69bc1008000caece4c3a190a5a65807fffb04d1ff15,
      0xad20bb61ec74699808000929c5378a65089eb6247ffee516743c6dc34fb12808000e84a92a674f4ef17c,
      0x0aa6ac7807fffe26d154b1d7ab5929807ffe835a555e03c6eba880080008130f3ba8cba5b57c80cda104,
      0x07fffd70b8ac4b9eec63ea807fffe311c86979eae143a007ffd2fcf992116d0ab91c007ffde38b80647e,
      0xf73221d0235447a08001380ef5d50a7a789ccc48001bea12d9c80ad72c5c807ffe49a9c9804f2dee6af8,
      0x000000000000000000000000000000000000000000000000000000cd9e9f4c2cc2cff6a8a49807fff3b9]
  | 8 => words [
      0xba93b1b390d9000cda0a683faca8dc798fb10080004c43344d8322be4cc00cd9e90c5eef3717547b7400,
      0xf7d0c007ffeb84d52a5ac1e3459600cd9fe774d6978948ba9a80080000bfce59b4ee916fc80080007d2d,
      0xfff02bb31720a342030c00cda1e7739149cb11df578007ffe83f1ed4fd7c98e4700080001e15a2e15bd6,
      0x981d02866b5a00800052a7c1118fe574ff8007ffeeaadf3a59b055762c0080029cf3f44909f4cd5a4007,
      0x8e7b0080044a750fb1a57580d3c007fff13dcfaa18d92ab7dd007fffbead672745ac9ac6580cd99f38e6,
      0x002fa5a45931645883980cd9e05bdd4034353967cc007ffe0871c81aa2ec1fbaa007fffbee26b170b2a2,
      0x51439f915aa807ffd08610f9dfd2f12f62007ffe4e2c522e653ab1b14007ffec209b85b29d023eba0080,
      0xd56007ffee849cb62d6822472200cd9dcdc6b940c26820734008001cdce7a41e0238be40008002d65c98,
      0xf7c4f4f1168f80910500800143fc0cd00df067658007fffb817415bbc7cb477c0080038ea7be6f7d283a,
      0x104c4a865200cda5f0756933010eaa8250080000de3abd8ebdb7ab1a008000a8a19991aa2d40f86007ff,
      0x96008002226353076393cee900080021a17e2dffe5a2854c0080001fdde972abd6531520080042de3ee4,
      0x98d509ec818304e2b0080003bb3f506a9651e97a00800031b7faeb9ae48828c807fffc647fd6aa2feb97,
      0x3e397a8db407fff82fe001e11ede062d807fff0bcc5f3352b8a018a00cda0216906317979e0158007fff,
      0x6808001631a46c6eae84db6b008000e54fecc6944b5fdd1807fffb4a7e37e15b83e73b8080035962e54f,
      0x52352afa85b8bbd2357fff725d1abd04fe7bf12007ffe450af56ef8a7465b9807fff8fa2f2ba4d461e84,
      0xcb53e15400800029d21190c73ead4b4007fff371d0c551fc7343dc007fffc98f10875bc8cb0b100cda1a,
      0x007ffe61a70cd95661fda440080007f784a0c4052f1938007fff4a94b15f059bbc234007ffe5f9f35b2c,
      0x07fa71daa3d435d807fff795252b8b0dd74154a48001bd76e29b80fc3c4020080008138d11be23d4e4af,
      0x7415838008000a403e1254aff482ff808002290caa80f255ffaa5007fffbef42014e7f3b559600cd9f0c,
      0x08000c7a2c25c868d58e1f007fffd144f335b65a6128e00800326f47d1c22b8fe730008000f42149a450,
      0xcb6f662014f99ca07ffea008f345faafb2dfac47ffd605ad50235af57ff200800223c6e6f43402c72b00,
      0x000000000000000000000000000000000000000000000000000000cda0c1a8d4b1443520401008000d0e]
  | 9 => words [
      0x0745296392a9200cda054c4155638e144ed50080007f9d78e66cb70da0c00cda2cdecbcecb8ad8cdf600,
      0xd912800800214c5cad65baa5e72600cda01d4d1fda25bf96794008000b23efaf0af8a78cfa0080007b6d,
      0x00315015fdb20457691200cda1c4973e79043a2e0180080013ad9bada40a10d0a2007fff089567929819,
      0x7e4ef9c408ec007ffd3a5e4d7a4fa9f1cba00800254d6957b3a2814ca8007ffc8bb1834f62fefc572008,
      0x8919007ffb2539319c097636d70008001f2843140cef717fec007ffe77def7b386c463fb280cda6e7b6b,
      0x00723928f5e54fe9ef900cda1746b54831c82d0143008001fdd86c92f65eb52ee008001bd659ff1e8979,
      0xe4ffe0105f100800437beeb7f6ada958a80080017144f3a3696cdaaf6008002c6faf93b58a8aaa060080,
      0x424007ffeca861ab21082d46d000cda2edb387a97ea8e01e8007ffd8df4977e8216253e5007ffcdac9fb,
      0x1474aa0342bf894f3a008000dbe06a04647d2f8ca0080028555fb73255e78c9c007ffba8812b8eca963d,
      0x621a2a71de00cd99ba8cf8f33f6715173007ffdd5a1cf2bf490e814e0080000dabf315b45658e3600800,
      0x16007ffbfe110debbd4d94d04007ffb5421992b8724a51f0007fffdf96edf942e7692d0007ffa165dc35,
      0xb3fc70128b57d1aee007fffdc0221282d989cc6a007ffe9507411d4911a07c8007ffeb9e550c621f4844,
      0xff786504f408001309cc2ba2ad3ef271808001bc90420600486838800cda223589f852ffe75224008001,
      0x2807ffe4dfd9e3daa723a335007ffc26acda060c6d4e93b808001c73865fdd4234576d807ffd6cfdd465,
      0x5b782292ff163392357ffe29319338cb7dba44c008000d53258e25bc1e586d807ffd6c0b55dfc123c952,
      0x21ea746e007fff951ee4e23300793e400800199bda62b0097754880080003c5b996528303e35700cd9f3,
      0x0080029f7b1c63cdd89110c0080004e13fb82ef1d93034008000020d21d2134d0c95a0080034146472b5,
      0x122f6e9c48ab361807fffd8fd13b4025f6b8c0a47ffebbb64e8250e92438a007ffd1e6b6ebc147a19d5d,
      0xc8c17d400800074a8f4925c0f95601807ffd08edf893566e2b7e3007ffe904a48b0a6dafe53000cda240,
      0x07fffe60620a9060ca8bed007fffb759e474349869312007ffbbe21d05cc1dcdb9b0008001636b2b8861,
      0x2505a2e65eae54a080000f018b71d431a3ff2c4800364a680edae30f8ace007fff9def31378222f8dd80,
      0x000000000000000000000000000000000000000000000000000000cda1e97b6f3f41ede9e7b007ffeed4]
  | 10 => words [
      0x74d83be4d32c000cda0971ccf9964aef881d007ffe3cc3174ed64f197b000cd9d47c46463ad7c4dd8000,
      0x5f5c8007ffbc697038d6a8c9c38e00cd9f80e34964c20cd1f9c007ffddcab2f4eb895be068007fff2b86,
      0xffd91419a3cec85552bc00cd9b660a6c91212d1395c007fff0ee58f5d60e478ddc008000658e8397b919,
      0xe7d048e2c3de00800730b8238c877af5f68007ffcec9035485dfda19e4007fffe3074162dcbcd38fc007,
      0xfa93008004271eb2e8151598df0007ffa0e9c0853dfcca03eb008000f3f81a775f6df2ccb80cd92198d2,
      0xfd4953e0d1cef0e958480cda2c9c2997ac4219969e007ffaba3f4c3c491cc1566007ffe3854fc89033a5,
      0x603e618b433807ffd929f3d421926de38a008000bbf23b3d9902afaec007ffb2de1157402342bb5a007f,
      0x9fa008004b354370b535e468de00cd9b47927c6d4f5d64e34008002d6149593a8c3409ca007fff969bb8,
      0xc450c01b1096515013007ffc926410a217c3192dc007ffa3faf2229b55e5d1a4008003711b8028275592,
      0x17ea5b0bf200cda251d0614a0720ce7f900800258bb2b8f712f77ab2008003bd96e66c12d5031d2007ff,
      0x760080049d5d5f1cdb96e0cf80080039d23eb63266559878008002d244e6dd0999237820080044636105,
      0x34f6b6aa2f9628f050080014a4f482a8e8428daa008007d6e9591d4ab7b4f7b807ffedde176ec513b4c8,
      0x4451fd8f3407ffba7d97f55913da2f35807ffb0ee9308d5ca2f5cc600cda426b2df34400dac9f0007ff9,
      0x6808006f3da487fd932af1d30080086c859000fce0a000d807ffc9accd8780c9ed946f808001ac719fbc,
      0xa92f5a1ccaaf2ff63580073cad27c675005e61a008004d63718f351da1f421808006b17a15395bc3403f,
      0x252d393c007fffe8720ab34c01753f4007ffce041af82b8fe46480007fffeaac0290d81973dcd00cda58,
      0x007ffba45b699335fdf9968008001d3b9262d28883e3e00080016a410a1a086adc724007ffca9e2dc258,
      0x45f41f77faff561808002144d3fe5d02406280a47ffc8e507c6065015a762008002db12cf8fe8806b72f,
      0xb50f6b8007ffc2055b01995adc40c3808002b4a794b673956c2ed0080036c2053a1c5db9506200cd9d6c,
      0x07ffff727fe4ce0794609b008001961d0e9cdc835d8da008004a325083b2f131daa4007ffd2dbeedcc33,
      0x0a399382bb00a0a08001a3cf4d536dacb209ac47ffb427a0e56a27247e2e007ffbb57113c855d3f5a600,
      0x000000000000000000000000000000000000000000000000000000cd9a89e48b339e3f7664500800104e]
  | 11 => words [
      0x2b4e1ccd35fb700cd9e5d3e04c3e283a1aad008003a4e74d61cc2c2c40200cda3a67c0b83c82cebb4400,
      0xa30690080078cd5bb089b8aca93300cda37d96fe2693d3557c6008005a96b95785d779c6ba008000731e,
      0xffa6ae5f1d82714faa7d00cda64b1d1923cd2c0d8c10080018b9e509c187838ef2008002282d75575123,
      0xda8e2c3c19c2007ff36c45cfa05caaffb51008006ec779d027d13a5a01008008d50ee5b8750f982a1007,
      0x713c007fff7022df8cce8f77fb300800c4f0e246783b59c1ac008004aad56fc56f4f3988980cdbe6105d,
      0x03e0dc42eaeb2585eb800cd991a94654d2c9e1eeb100800c638bfd2df25091794007ffcfe783eceddb52,
      0x51e08a4eaf1007fff729ab660f1e99e1bb007ffd08ee1ab8f618e564d0080059377a02b1356a03bc0080,
      0xf88007ff7047d8b0ad1a4b00ca00cdab66423565fea641802007ffd3b57ded5fa53c351d00800a143b09,
      0x743a09769064debc41008004e0188d1b9c67e44130080088dc6e27c7cdb8fcb900800163058e37db67aa,
      0x04e8724b3b00cda40cc0b2fe6261bd563007ffc85ad2846a41284e73007ff5af87e21566c579c0c00800,
      0x0d007fff99be01ef55819cd640080021c835df1165b2502d007ff5dfc5c747bc2904fc6007ffff9890c4,
      0xb067165171b6176fa007ffef06d6633f497f44fc007ff0559237ff66efba64300800a2e26083f2f31fec,
      0x48eaaf8f540800874c091c3dca6d921580800a6912929f4808a10fb00cd92076ad083130660f95008013,
      0x0807ff0c6cbe40eb99fbaa7b007ff32f87cfaf75557a1a6808000ed6d6b4a974930df580800041602f4a,
      0x5ce5afc12846134b357ff0bd7f0df3b28258ab2007ff2cf8ab250c1d2dd531807ff8346dd71181a8d881,
      0x2a95169e00800238c546de3f8d0b4860080049cc16d30e52db5e74007ffeedc6ee571145115f400cd95f,
      0x008005db889b5d5423c56b4007ff8abb7b9094a7c22413007ffda6867424eb7a04b4f0080020f712217c,
      0xef6681ece0b1965807ffba267d57696a34755ba4800db93ba98957026c7b2008001f120accead36d9fe0,
      0xb771556008007d54dba3566301ad7a808000b2379a6cd2d2c939c007ffc551c1c0f3831c8edb00cda1f2,
      0x07ffc22cfc6d379c6bd6fa007fff9fb7564f288b7a34b007ffb5670cfedfec86d7da00800136d6432271,
      0x3ae1ba44f4c5d7a07fffac4f13bb53728e1f3c48006aba329cfa80ae53d900800babb2a7527569be2750,
      0x000000000000000000000000000000000000000000000000000000cdac5b9ad2eeaee5202d3007fffb98]
  | 12 => words [
      0x5bf18fef0c3b400cda0f5018ea4dd2104e31007ff96150c32b45bfe4bbc00cd99cc7e3815d2bce8b4800,
      0x44040007ff7c7dd05347245dcf4a00cd9a20c707d1b349ea18c007ff6c45d84dce0639b6dc007ffe9c3e,
      0x00bb83e69ca31d151b4c00cd9ac58d5cf8b291228c4007ffd1a7576d06bd4a83b8007ffc656b76d9b116,
      0x9ed6dc2f9d0600800ccc04ffb602e4de808007ff37ae4dc4110a847e90007ff019570684d7c77c1ac008,
      0x96cb007ffc0c77c0a23860b5560007ff0998d7748dcc0ee8fd007ff63eb034a8ee7ba431580cd79dcdc0,
      0xfe227af640eb6ff065b80cda763f8af2b914f02c6c007ff03121e45a98f888b860080072980131bf0a96,
      0xba46fb08410808000914614d8027f5d2d2008002e3215a055ba904018007ffc0b31ef927f5a2673e007f,
      0x4d6008009cdac4c9948b46f2fa00cd922d2714da090cbbde0008000895307c47bbb8a770007fed168d30,
      0x87cb13e0d3b16f2f95007ffcba58e9bd25ebd484c007ff78101f8c630db287f4007ff8f42bb4dc4524e4,
      0x2770b6157e00cd9ab8ffac413b40987dd008004b35d47a79f9cd9b2600800bd05e3f8404d18d062007ff,
      0x5e007ffa75434ed4ac90d1ed0007ffaab3240c1227641de400800fb455d31a088a2bb4e007ffeb75541e,
      0xa2a271073c9848693007ffef53f45092f707bfae00800f37acc9d127d2be902807fefb19ccea09d87a98,
      0x534673967407ff6e0cc2a2a32cf30a69807ff432bcb59ea0a43cc8600cdb00f3b74b54ddf20748007fe6,
      0x2808010a2e2409eec116c30f00800b8e7830b86db33044d8080045c99ec0b66a360893807ffd037fe438,
      0x8edd9bdc19cafd4235801101698b7582ea6b55a00800ecb3516c161f792ee98080039e6ffff8461854cf,
      0x921cd738007ffbd522f5fa3d3fa7d90007ffba5da8b83bcdc0dc68008002784f33b68e911b04d00cda7b,
      0x007ffb7283f1d0cb4e0c22400800a13af69839ac3466c8008002d338fedc3bab098b4007ffe739f81f09,
      0x21b01aeb759bad1808004f911f62bd4847374ca47fec711cb9c8e9cbe91ea007ff9ffe87fb5c75fa949b,
      0x5083ae8007ff81361e21c9c4f46573807ffae9e7edea0863379cd0080014cd9105ca64d71cfa00cda0b8,
      0x0800844202c64981a91c67007ffddea771985ae91c1f20080040c1613e3ad36c32fc008002ad83d41a62,
      0x9e4374de696cfca07ffd954dd8a05c134e0cec47ffa0e0be7b635c9a70f2007ff15d4c28ca576e726340,
      0x000000000000000000000000000000000000000000000000000000cd91073ba0a4244e0ab99008000138]
  | 13 => words [
      0x9666ddf95745000cda220cf872faf14e8ca1008006c5e6b46849e030f4e00cda720c19d546af9682e000,
      0x94b46008004f9747e515ff21b2a800cda643dfccb7480c3466c008008e1c7bd1b8a40bf1da008003a8a6,
      0xffa2d4483e5c95e98de400cda37ec81aae742589c0c008002ccde526eb99edcaca00800253a89045b0ef,
      0x8be228d61584007ffb346d84cffec1e944200800a6f6664f7d1888192a00800bdf507f4bf78d17c60007,
      0x10510080045d8dd4eefa95ac880008009dcf970ffb6b5767b6008007787bb1a8c1fce4e1e80cdb6e1676,
      0x005e482eed87ed1445500cd9cdd26c06f3886c53690080097cf729ec173ed96be007ffbdc31f64b18b5d,
      0xa2250935891008000e8762a5aeac5c2210007fff48591177d0fb49f0c008001a0549fe58a3a227f00080,
      0x96e007ffb66fe9a19fcfd0131a00cda7eb76e1dacd290daec008001283cb32ad1a5497c700800dc64736,
      0x360169e337438628ca008000ce4f73214bf29ffba008004ed8fae2dbf4bd217800800627a4efcc596f31,
      0x2cbea58fc000cda2e528279570090b2af007ffd3090f4f251ef6c8a4007ff9eb86275894d28490200800,
      0x34008004d8eff1ad25092714c008001fa8e771b9f52c75d8007ff5068da380696942296007fff4f21b0e,
      0xa0b29ec7c3978ad0a008001b475c62bb20abb40c007ff8e30bd4d3a56287b8a00800a0e0afde44b1c839,
      0x8d27794c5408004a115ef332923af73580800605fdecf47c21e069000cd9892cedb5a9c36c59c200800d,
      0x8807ff7b8c50698add237601007ffb11dfd647789468fc3807ffb62ab4ced31c26e70f80800357f8bc6c,
      0xd55a2782ecc11966357ff752db7de24b8ffce76007ff8c6fb13afc3a7474878080001508fa80382ffa40,
      0x4f46f1a8008003a44c15f1755def89400800251733d1fefeda79a8007ffe95e535af6aee2d0ed00cd9e6,
      0x008001762e3fa40b0bd7100007ffa3cec92ae38554bdc4007ffdf73bdf723c7ca317a00800161210d585,
      0x0a13834ff979a8d807ffd396a9662764b2adbea4800bb93d686207459381e00800402cf45b0b6d4bcb77,
      0xb2139ba008003b70a78838efd90f47808003c476105c3754339c9007fffbb027349a041241ac00cd9ede,
      0x07ffa115e5609e7deaa845008001c1aba09f09e5623c0007ffde24afc96123a0105e007ffc82119ac8b0,
      0xf8a658037a3244a080021e4c3631189a1b224c4800272576a5be188dfa920080083d820cc562390ae580,
      0x000000000000000000000000000000000000000000000000000000cda8e615507e3e840993d007fffaa6]
  | _ => 0

private def rem2 : ℕ → ℕ
  | 14 => words [
      0x9c8d3f5d3b07c00cd9f371d6b614a9e0515d007ffe1a56616c54d3f8c7800cd9e3e75f5e538fa4872000,
      0xb0124007ffecd151ee3fa27adf0200cd9dfc80c35db499ac774007ffccabfb2907cfef333c007ffe4c37,
      0x000547476bb53ce7fdec00cd9f54ab1e9aa884918c0007ffee597205a84a938b20007fff84059a193dfb,
      0x9c56d499e556007fffafb8ba89440309d9c007ffdc7bbcb8c3bfb2e6ac007ffd9e151a66cb3864c3c008,
      0x1a2f007ffee8d829a7460d4084c007ffe1e846b8d00a08cd77007ffe703fadba34f0dd90380cd9c9aefc,
      0xffbfc7cd8e83a44970680cda0a12575838b0c92d66007ffe74e2518048f06ccea0080003a6063b6fb26d,
      0xa3ce37d0989807fff1cab16037a7cef642007fff870225c14d46a0f20007fff9be6957ab9b20043a007f,
      0x82e0080005de9e0d5bdd6c583600cd9f144d2567e0307d8ac007fffa0dbfee897f8e914e007ffd7f99f2,
      0xfaa81d2e542391481b007ffff856aefcc5032bc24007ffebf3c81e7be00e3978007ffeae92a37d98ed97,
      0x51ea5d9e6600cd9fd084e729dba289b990080006af06506196726d76008000d86640505f8d35a9a007ff,
      0x36007ffeebf69e293a91294040080004619c9d02ba91bdcc008001f0743ff4bf00fc9ea00800067c0381,
      0x29ec9400f6662897d007fff93e79651e1a100c86008000f7041585a9b844e61807ffe6b8aaaa36b40072,
      0x61b49473f407fff57f86df687566d19d807fff1ef844a8cde29d28e00cda12e0e2106313b339c8007ffe,
      0xe8080011810c78cf2ccdd4ef0080009273a43df3a78ffd58080012b9a249cfea297613807ffedc2f883c,
      0xb8bf9657602fb68a3580012c9de9812a62a7626008000e76a4d56c96a3e19d807fffca57b366b4f08637,
      0x6e089504007ffe87c6cf6dee90b0604007fff5ca4ae9219a6fff2c007fffd942ed34098cb617500cda02,
      0x007ffff03264250e4199b9c008000d599f566464c929d80080006515da88312cc4e88007fff522b84fa3,
      0x1507d547dafa83d8080006bd568321ffd62230a47ffe31e9034751e1e13a2007fff5f54b9490d414fa93,
      0x1d7f2d0007fff93c1aeb253e2a15bf807fffbc30243c221cbbf7d0080005b9a7051b842c176600cda083,
      0x080010597f981d15adeeaf007fffba623a30358d799ca0080005c808d62569a96a380080016406e7a1b9,
      0x6d6b0b725be394a07fffa3290acd65b23154ec47fffbffde59712a570eda007ffec739e686290072ebc0,
      0x000000000000000000000000000000000000000000000000000000cd9ee0e1bd64f71b6009d0080001ca]
  | _ => 0

private def rem (k : ℕ) : Table := triangle 92 <|
  if k < 7 then rem0 k else
  if k < 14 then rem1 k else
  rem2 k

private def tree : BernsteinTree 14 12 := .leaf fun _ => ident

-- Compare the two degree-14 expansions at fifteen integer nodes for all 12 rows.
set_option maxHeartbeats 8000000 in
-- The packed rows carry all columns through both polynomial evaluations.
private theorem conversion : checkConversion 14 12 coeff controls = true := by
  apply conversion_sound
  decide +kernel

-- Verify the exact products of the degree-seven and degree-six factors.
set_option maxHeartbeats 8000000 in
-- The coefficient bounds and packed products cover all entries of both factors.
private theorem squares :
    checkSquares 12 6 controls rem facX facY 30030000000000 = true := by
  apply squares_sound
  decide +kernel

-- Test all fifteen controls of the remainder on a single leaf.
set_option maxHeartbeats 8000000 in
-- The kernel checks symmetry and every row sum of every control.
private theorem pass : checkBernsteinTree tree rem = true := by
  apply leaf_sound
  decide +kernel

-- Compute both off-diagonal blocks and the charge plus the quadratic form.
set_option maxHeartbeats 4000000 in
-- This includes a degree-six product and a sum over the nine source coordinates.
private theorem blocks : checkBlocks 3 rows charge cross bottom denom = true := by
  decide +kernel

private theorem positive (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (mega9Dissenting finalHigh s).PosDef :=
  outer_posDef (b := 3003000000) (q := denom)
    (r := 30030000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    blocks conversion squares pass hs (rows_eq s) (charge_eq s)

end Deviation

end HighCert

/-- Strict positivity of the 13 by 13 interior matrix on the closed interval. -/
theorem finalHigh_interior_posDef (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (mega9Interior finalHighFull s).PosDef :=
  HighCert.Inside.positive s hs

/-- Strict positivity of the 14 by 14 exterior matrix on the closed interval. -/
theorem finalHigh_exterior_posDef (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (mega9Exterior finalHighFull s).PosDef :=
  HighCert.Outside.positive s hs

/-- Strict positivity of the 12 by 12 dissenting matrix on the closed interval. -/
theorem finalHigh_dissenting_posDef (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (mega9Dissenting finalHighFull s).PosDef :=
  HighCert.Deviation.positive s hs

/-! ## Exterior Gram multiplier

The replay replaces the pivot on coordinates 0 and 2 using the remaining kernel weight
and imposes the exchange relations on the other entries.
The congruence checks the resulting seven by seven matrix before taking the Schur complement.
-/

@[expose] def finalHighLextInt : Table :=
  Degree8.readTable [
      [185543710891707012402302, 4046378957767592801850000, 1538279036890377461833750,
       -1766958306857466576650000, 512169820133224517700000, 0, -8185524321423019628000000],
      [4046378957767592801850000, 88890646293467698885000000, 36332543714570973176000000,
       -37978487933806521014000000, 12316806180781681291500000, -1968461352349736639700,
       -165180226979900719310000000],
      [1538279036890377461833750, 36332543714570973176000000, 26651024492076545000000000,
       -12316806180781681291500000, 8905306177394303410000000, -299735978122189636215],
      [-1766958306857466576650000, -37978487933806521014000000, -12316806180781681291500000,
       19857532350590610464000000, 0, -37250166232004058980000, 89385176101429934200000000],
      [512169820133224517700000, 12316806180781681291500000, 8905306177394303410000000, 0,
       9446449134929588509000000, -58791965490273623147500],
      [0, -1968461352349736639700, -299735978122189636215, -37250166232004058980000,
       -58791965490273623147500, 689589874526728316530],
      [-8185524321423019628000000, -165180226979900719310000000, 0, 89385176101429934200000000,
       0, 0, 693607271316338815175000000]]

/-- Exterior multiplier after the pivot and exchange substitutions. -/
@[expose] def finalHighLext : Square 7 := scaled 7 finalHighLextInt 1484500000000000000000000000

private def gramWitness : Table :=
  Degree8.readTable [
      [10000000],
      [-10000000, 458543],
      [10000000, -502904, 116690],
      [10000000, -322225, 10636, 321431],
      [10000000, -5881464, 656675, -9951457, 6539306],
      [56283, 7035, -30718, 18169, 78971, 10000000],
      [10000000, 1954308, -3021628, 298874, -244488, -434389, 545094]]

theorem finalHigh_Lext_posDef : finalHighLext.PosDef :=
  checkCongruencePD_sound (M := finalHighLextInt) (W := gramWitness)
    (q := 1484500000000000000000000000) (by decide +kernel) (by decide +kernel)

theorem finalHigh_gramResidual_posSemidef :
    (mega9GramResidual finalHighFull finalHighLext).PosSemidef := by
  apply mega9_gram_residual finalHigh_Lext_posDef
  rw [← Matrix.ext_iff]
  norm_num [Fin.forall_fin_succ, submatrix_apply, finalHighLext, finalHighLextInt, scaled,
    Degree8.readTable, mega9Pivot, finalHighFull, finalHigh, finalHighScalars,
    Mega9Scalars.wExt, Mega9Scalars.eff, Mega9Scalars.zeta, mega9Den, List.sum_cons]

variable {Ω Γ Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace Λ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Γ} {κ : Measure Λ}
  {t : Ω → ℝ} {s : Γ → ℝ} {r : Λ → ℝ}
  {y z₁ z₂ : Ω → Fin 3 → ℝ} {w : Γ → Fin 5 → ℝ} {d : Λ → Fin 3 → ℝ}

/-- High-interval forcing with the scalar, static and pointwise outer tests discharged.
The remaining inputs are the measure, moment and payment hypotheses. -/
theorem finalHigh_outer_contradiction {ι : Type*} [Fintype ι] {x v : ι → Fin 5 → ℝ}
    {G : Square 7} {C W₀ : ℝ}
    (ht : ∀ᵐ i ∂μ, t i ∈ Set.Icc (-2 : ℝ) 2)
    (hs : ∀ᵐ j ∂ν, s j ∈ Set.Icc (-2 : ℝ) 2)
    (hu : ∀ᵐ k ∂κ, r k ∈ Set.Icc (-2 : ℝ) 2)
    (ii : Integrable (fun i =>
      mega9Energy finalHighFull (t i) (mega9W finalHighFull.c (t i) *ᵥ mega9Lift (y i))) μ)
    (ie : Integrable (fun j => mega9Energy finalHighFull (s j) (mega9WE *ᵥ w j)) ν)
    (idv : Integrable (fun k =>
      mega9Energy finalHighFull (r k) (mega9Wd finalHighFull.c (r k) *ᵥ d k)) κ)
    (ik : Integrable (fun i => mega9StarForm finalHighFull (t i) (mega9Lift (y i))) μ)
    (ip : Integrable (fun i => mega9Pair finalHighFull (t i) (y i) (y i)) μ)
    (ikd : Integrable (fun k => mega9StarForm finalHighFull (r k) (mega9Iota *ᵥ d k)) κ)
    (ipd : Integrable (fun k => mega9Pair finalHighFull (r k) (d k) (d k)) κ)
    (ike : Integrable (fun j => w j ⬝ᵥ mega9KE finalHighFull (s j) *ᵥ w j) ν)
    (hstar : (∫ i, mega9StarForm finalHighFull (t i) (mega9Lift (y i)) ∂μ) +
        (∫ k, mega9StarForm finalHighFull (r k) (mega9Iota *ᵥ d k) ∂κ) =
        ∫ i, mega9StarForm finalHighFull (t i) (mega9Lift (z₁ i)) ∂μ)
    (hpair : 3 * (∫ i, mega9Pair finalHighFull (t i) (y i) (y i) ∂μ) -
        (∫ k, mega9Pair finalHighFull (r k) (d k) (d k) ∂κ) =
        3 * ∫ i, mega9Pair finalHighFull (t i) (z₁ i) (z₂ i) ∂μ)
    (hG : G.PosSemidef)
    (hW : W₀ ≤ ∫ j, s j * (w j 0) ^ 2 ∂ν)
    (hupper : (∫ i,
          mega9Energy finalHighFull (t i) (mega9W finalHighFull.c (t i) *ᵥ mega9Lift (y i)) ∂μ) +
        (∫ k, mega9Energy finalHighFull (r k) (mega9Wd finalHighFull.c (r k) *ᵥ d k) ∂κ) +
        (∫ j, mega9Energy finalHighFull (s j) (mega9WE *ᵥ w j) ∂ν) ≤ C +
        ∑ i, (2 * (x i ⬝ᵥ mega9ZV finalHighFull *ᵥ v i) -
          (x i ⬝ᵥ finalHighFull.xi *ᵥ x i + 3 * (v i ⬝ᵥ finalHighFull.rho *ᵥ v i))))
    (hcharges : C + (∫ i, mega9StarForm finalHighFull (t i) (mega9Lift (z₁ i)) ∂μ) +
        3 * (∫ i, mega9Pair finalHighFull (t i) (z₁ i) (z₂ i) ∂μ) +
        (∫ j, w j ⬝ᵥ mega9KE finalHighFull (s j) *ᵥ w j ∂ν) +
        ((∑ i, ∑ j, finalHighLext i j * G i j) +
          finalHighFull.eff * ((∫ j, s j * (w j 0) ^ 2 ∂ν) - W₀)) ≤ 0) : False := by
  obtain ⟨_, hc, _, _, _, _, he, _, hw, hp, _, hd⟩ := finalHigh_params_valid
  exact mega9_outer_contradiction (p := finalHighFull) (lt_trans (by norm_num) hc)
    he hw hp hd finalHigh_dissentingBlock_posDef finalHigh_R_posDef
    finalHigh_interior_posDef finalHigh_exterior_posDef finalHigh_dissenting_posDef
    ht hs hu ii ie idv ik ip ikd ipd ike hstar hpair
    finalHigh_gramResidual_posSemidef hG hW hupper hcharges

end

end Paley.Higher
