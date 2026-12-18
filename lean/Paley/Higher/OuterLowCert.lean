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
# The low interval of the outer certificate at 0.59395

The three polynomial matrices use the same degree-16 Chebyshev series from `force95.json`.
The remaining blocks are $RJ$ and $J^T(R-H)J + K$, with $J$ and $K$ of degree at most three.

For $u = (1+s)/2$ the certificate writes each matrix as
$X(u)X(u)^T + u(1-u)Y(u)Y(u)^T + C(u)$.
The factors have degrees eight and seven, respectively.
All seventeen Bernstein controls of $C$ are strictly diagonally dominant on a single leaf.

To find the factors, subtract a multiple of the identity and use Wilson iteration on
the Laurent polynomial at $s = \cos θ$.
The shifts for the interior, exterior and dissenting tests are respectively
$7.5 \cdot 10^{-7}$, $1.5 \cdot 10^{-7}$ and $1.5 \cdot 10^{-6}$.
Multiply the spectral factor by $\exp(-8iθ)$ and take its real and imaginary parts,
$X(u)$ and $\sqrt{u(1-u)}Y(u)$ for $0 \le θ \le \pi$.
Round the coefficients in the unnormalized Bernstein bases at scale $10^{10}$.
The kernel checks the resulting decomposition over the integers, including the exact
remainder after rounding.
-/

public section

set_option linter.mathlibStandardSet true

namespace Paley.Higher

open Matrix MeasureTheory Finset Paley.Tree Paley.Tree.Cholesky
open scoped Matrix.Norms.Elementwise

noncomputable section

/-! ## Exterior Gram multiplier

The replay replaces the pivot on coordinates 0 and 2 using the remaining kernel weight
and imposes the exchange relations on the other entries.
The congruence checks the resulting seven by seven matrix before taking the Schur complement.
-/

@[expose] def finalLowLextInt : Table :=
  Degree8.readTable [
      [2713162078575152859073279, 2056237492934088845500000, 47251150656892614670442750,
       -11096042306199256565600000, -34493227907328948727200000, 0,
       -352992274381417261892000000],
      [2056237492934088845500000, 11960450998108745890100000, -31544464067719823451000000,
       -34973328628196732060000000, 23743453773196531399200000, -1988325113588869062000,
       -1212790830903300474420000000],
      [47251150656892614670442750, -31544464067719823451000000, 1261029539569146000000000000,
       -23743453773196531399200000, -920944930225852134820000000, 1020129147705126229512],
      [-11096042306199256565600000, -34973328628196732060000000, -23743453773196531399200000,
       124082781532860395042000000, 0, 46603653323972410554000, 3819036752041798863800000000],
      [-34493227907328948727200000, 23743453773196531399200000, -920944930225852134820000000, 0,
       695850137600820707610000000, -63266223684160693546000],
      [0, -1988325113588869062000, 1020129147705126229512, 46603653323972410554000,
       -63266223684160693546000, 413332400565727783616],
      [-352992274381417261892000000, -1212790830903300474420000000, 0,
       3819036752041798863800000000, 0, 0, 132222989305160145504000000000]]

/-- The exterior Gram multiplier with the recomputed weight on the pivot minor. -/
@[expose] def finalLowLext : Square 7 := scaled 7 finalLowLextInt 2375800000000000000000000000

private def gramWitness : Table :=
  Degree8.readTable [
      [1000000],
      [-757875, 1000000],
      [-1000000, 290067, 44797],
      [-1000000, 412787, 48523, 38608],
      [1000000, 18735, 19370, 98411, 74651],
      [-8559, 2472, 2289, -6, 2612, 1000000],
      [1000000, 31381, -41619, -6710, -6583, 2687, 3152]]

theorem finalLow_Lext_posDef : finalLowLext.PosDef :=
  checkCongruencePD_sound (M := finalLowLextInt) (W := gramWitness)
    (q := 2375800000000000000000000000) (by decide +kernel) (by decide +kernel)

theorem finalLow_gramResidual_posSemidef :
    (mega9GramResidual finalLow finalLowLext).PosSemidef := by
  apply mega9_gram_residual finalLow_Lext_posDef
  rw [← Matrix.ext_iff]
  norm_num [Fin.forall_fin_succ, submatrix_apply, finalLowLext, finalLowLextInt, scaled,
    Degree8.readTable, mega9Pivot, finalLow, finalLowScalars,
    Mega9Scalars.wExt, Mega9Scalars.eff, Mega9Scalars.zeta, mega9Den, List.sum_cons]

namespace LowCert

-- Keep the large kernel reductions sequential to limit peak memory.
set_option Elab.async false

private def ident : Table := fun i j => if i = j then 1 else 0

private def surround (q : ℤ) (X Y : ℕ → Table) (k : ℕ) : Table := fun i j =>
  if i < 9 then
    if j < 9 then finalLowCoeffInt k i j * q else X k i (j - 9)
  else
    if j < 9 then X k j (i - 9) else Y k (i - 9) (j - 9)

/-!
## Integer arithmetic for the three tests

To compare the two bases, we pack the entries of each row into a single integer.
For the Gram products we pack the coefficients in the polynomial variable instead.
Writing $B = 10^{62}$, each coefficient of the scaled sum of Gram products has
absolute value at most $2 \cdot 9 \cdot 14 B^3$.
The radix exceeds this bound plus the bound $2 B^2$ for the other side.
Thus equality of packed integers implies equality of all the signed coefficients.
-/

private def bound : ℤ := 10 ^ 62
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
  every d fun k => every n fun i => every n fun j => decide ((A k i j).natAbs ≤ 10 ^ 62)

private lemma small_iff {d n : ℕ} {A : ℕ → Table} :
    small d n A = true ↔ ∀ k < d, ∀ i < n, ∀ j < n, |A k i j| ≤ bound := by
  simp only [small, every_iff, decide_eq_true_eq, bound, ← Int.natCast_natAbs]
  norm_cast

private def bernWeight (l k : ℕ) : ℤ :=
  (l : ℤ) ^ k * (1 - (l : ℤ)) ^ (16 - k) * (Nat.choose 16 k : ℤ)

private lemma weight_bound : ∀ l : ℕ, l < 17 → ∀ k < 17,
    |nodeT l k| ≤ bound ∧ |bernWeight l k| ≤ bound := by
  have h : (every 17 fun l => every 17 fun k =>
      decide ((nodeT l k).natAbs ≤ 10 ^ 62 ∧ (bernWeight l k).natAbs ≤ 10 ^ 62)) = true := by
    decide +kernel
  simp only [every_iff, decide_eq_true_eq] at h
  simp only [← Int.natCast_natAbs, bound]
  exact_mod_cast h

private def packedRows (n : ℕ) (A : ℕ → Table) (k i : ℕ) := pack n (A k i)

private def conversionTest (n : ℕ) (B A : ℕ → Table) : Bool :=
  small 17 n B && small 17 n A &&
  every 17 fun l => every n fun i =>
    decide (total 17 (fun k => nodeT l k * packedRows n B k i) =
      total 17 (fun k => bernWeight l k * packedRows n A k i))

private lemma pack_row (n i : ℕ) (A : ℕ → Table) (w : ℕ → ℤ) :
    total 17 (fun k => w k * packedRows n A k i) =
      pack n (fun j => total 17 fun k => w k * A k i j) := by
  simp only [packedRows, pack, total_eq, Finset.mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]

private lemma conversion_sound {n : ℕ} {B A : ℕ → Table} (h : conversionTest n B A = true) :
    checkConversion 16 n B A = true := by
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

private lemma pack_gram (n m a : ℕ) (hma : m + a = 8) (X : ℕ → Table) (i j : ℕ) :
    pack 17 (fun k => gramCoeff n m a X k i j) = packedGram n m a X i j := by
  have step (l : ℕ) (hl : l ∈ range (m + 1)) :
      (∑ k ∈ range 17, radix ^ k *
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
  decide (n ≤ 14 ∧ r.natAbs ≤ 10 ^ 62) &&
  small 17 n A && small 17 n C && small 9 n X && small 8 n Y &&
  every n fun i => every n fun j =>
    decide (pack 17 (fun k => (Nat.choose 16 k : ℤ) * (A k i j - C k i j)) =
      r * (packedGram n 8 0 X i j + packedGram n 7 1 Y i j))

private lemma gram_bound {n m a : ℕ} {X : ℕ → Table} (hn : n ≤ 14) (hm : m ≤ 8)
    (hx : small (m + 1) n X = true) {i j : ℕ} (hi : i < n) (hj : j < n) (k : ℕ) :
    |gramCoeff n m a X k i j| ≤ 9 * (14 * (bound * bound)) := by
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

private lemma choose_bound (k : ℕ) (hk : k < 17) : |(Nat.choose 16 k : ℤ)| ≤ bound := by
  rw [abs_of_nonneg (Int.natCast_nonneg _)]
  have h : (every 17 fun i => decide (Nat.choose 16 i ≤ 10 ^ 62)) = true := by decide +kernel
  simp only [every_iff, decide_eq_true_eq] at h
  unfold bound
  exact_mod_cast h k hk

private lemma squares_sound {n : ℕ} {A C X Y : ℕ → Table} {r : ℤ}
    (h : squareTest n A C X Y r = true) : checkSquares n 7 A C X Y r = true := by
  simp only [squareTest, Bool.and_eq_true, every_iff, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hn, hr⟩, ha⟩, hc⟩, hx⟩, hy⟩, hp⟩ := h
  have hr' : |r| ≤ bound := by rw [← Int.natCast_natAbs, bound]; exact_mod_cast hr
  rw [small_iff] at ha hc
  simp only [checkSquares, every_iff, decide_eq_true_eq]
  intro k hk i hi j hj
  have he := hp i hi j hj
  rw [← pack_gram n 8 0 rfl, ← pack_gram n 7 1 rfl] at he
  have expand (f g : ℕ → ℤ) :
      r * (pack 17 f + pack 17 g) = pack 17 (fun l => r * (f l + g l)) := by
    simp only [pack, total_eq, ← sum_add_distrib, Finset.mul_sum, mul_add, mul_left_comm]
  rw [expand] at he
  refine unpack he ?_ k hk
  intro l hl
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_mul, abs_mul]
  have hd := (abs_sub _ _).trans (add_le_add (ha l hl i hi j hj) (hc l hl i hi j hj))
  have hg := (abs_add_le _ _).trans (add_le_add
    (gram_bound (a := 0) hn (by decide : 8 ≤ 8) hx hi hj l)
    (gram_bound (a := 1) hn (by decide : 7 ≤ 8) hy hi hj l))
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
    (h : (every 17 fun k => dominant n (C k)) = true) :
    checkBernsteinTree (BernsteinTree.leaf (d := 16) (n := n) fun _ => ident) C = true := by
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
The common denominator of the row maps is $16 \cdot 10^8$.
The charge uses the same denominator as the full polynomial matrix.
The two checks compare coefficients of $R J$ and $J^T (R-H) J + K$ after clearing denominators.
-/

private def cubic (f : ℕ → ℤ) (s : ℝ) : ℝ :=
  f 0 + s * f 1 + (2 * s ^ 2 - 1) * f 2 + (4 * s ^ 3 - 3 * s) * f 3

private def short (m n : ℕ) (A : ℕ → Table) (q : ℤ) (s : ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  of fun i j => cubic (fun k => A k i j) s / q

private def eval (f : ℕ → ℤ) (s : ℝ) : ℝ :=
  ∑ k ∈ range 17, chebHalf k (2 * s) * f k

private lemma eval_short (f : ℕ → ℤ) (s : ℝ) :
    eval (fun k => if k < 4 then f k else 0) s = cubic f s := by
  rw [eval, show 17 = 4 + 13 from rfl, sum_range_add]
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
  rw [eval, show 17 = 7 + 10 from rfl, sum_range_add]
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

private def rowDen : ℤ := 1600000000

private def diff : Table := fun i j => 3 * finalLowRInt i j - 200 * finalLowHInt i j

private lemma diff_eq : finalLow.R - finalLow.H = scaled 9 diff (3 * mega9Den) := by
  change scaled 9 finalLowRInt mega9Den - scaled 9 finalLowHInt 15000000000000000000000 = _
  ext i j
  simp only [scaled, diff, mega9Den, of_apply, Matrix.sub_apply]
  push_cast
  ring

private def quad (J : ℕ → Table) (i j k : ℕ) : ℤ :=
  total 9 fun l => twice (fun u => J u l i) (left diff J l j) k

private def quadDen : ℤ := 2 * rowDen * (3 * mega9Den * rowDen)

private lemma quad_eq (n : ℕ) (J : ℕ → Table) (s : ℝ) (i j : Fin n) :
    let W := short 9 n J rowDen s
    (Wᵀ * (finalLow.R - finalLow.H) * W) i j = eval (quad J i j) s / quadDen := by
  dsimp only
  rw [diff_eq, Matrix.mul_assoc, Matrix.mul_apply]
  unfold quad
  rw [eval_total (fun l => twice (fun u => J u l i) (left diff J l j)), Finset.sum_div]
  refine sum_congr rfl fun l _ => ?_
  rw [eval_twice, left_eq, transpose_apply, short, of_apply]
  simp only [quadDen, Int.cast_mul, Int.cast_ofNat]
  ring

private def checkBlocks (n : ℕ) (J K X Y : ℕ → Table) (q : ℤ) : Bool :=
  (every 9 fun i => every n fun j => every 17 fun k =>
    decide (X k i j * (mega9Den * rowDen) =
      (if k < 4 then left finalLowRInt J i j k else 0) * q)) &&
  every n fun i => every n fun j => every 17 fun k =>
    decide ((Y k i j - (if k < 4 then K k i j else 0)) * quadDen = quad J i j k * q)

private lemma eval_eq {f g : ℕ → ℤ} {q r : ℤ} (hq : 0 < q) (hr : 0 < r)
    (h : ∀ k < 17, f k * r = g k * q) (s : ℝ) : eval f s / q = eval g s / r := by
  apply (div_eq_div_iff (by exact_mod_cast hq.ne') (by exact_mod_cast hr.ne')).mpr
  simp only [eval, Finset.sum_mul]
  refine sum_congr rfl fun k hk => ?_
  rw [mul_assoc, mul_assoc, ← Int.cast_mul, ← Int.cast_mul, h k (mem_range.mp hk)]

private def series (m n : ℕ) (X : ℕ → Table) (q : ℤ) (s : ℝ) :
    Matrix (Fin m) (Fin n) ℝ := of fun i j => eval (fun k => X k i j) s / q

private lemma blocks_eq {n : ℕ} {J K X Y : ℕ → Table} {q : ℤ}
    (hq : 0 < q) (hc : checkBlocks n J K X Y q = true) (s : ℝ) :
    let W := short 9 n J rowDen s
    series 9 n X q s = finalLow.R * W ∧
    series n n Y q s = Wᵀ * (finalLow.R - finalLow.H) * W + short n n K q s := by
  simp only [checkBlocks, Bool.and_eq_true, every_iff, decide_eq_true_eq] at hc
  constructor
  · ext i j
    rw [series, of_apply, show finalLow.R = scaled 9 finalLowRInt mega9Den by rfl, left_eq,
      ← Int.cast_mul]
    refine (eval_eq (g := fun k => if k < 4 then left finalLowRInt J i j k else 0)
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
    (chebEval 16 (fun k => scaled (9 + n) (surround b X Y k) q) s).submatrix e e =
      mega9Outer finalLow s W A := by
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
  rw [mega9Outer, ← hx, ← hy,
    show finalLow.V = chebEval 16 (fun k => finalLowCoeff k) from rfl]
  ext i j
  cases i <;> cases j <;>
    simp only [submatrix_apply, hl, hr, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, transpose_apply, series, eval, chebEval,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, scaled, of_apply, surround, finalLowCoeff,
      ite_eq_left (Fin.isLt (n := 9) _), ite_eq_right (hn _), Nat.add_sub_cancel_left,
      hv, ← Fin.sum_univ_eq_sum_range, Finset.sum_div, mul_div_assoc]

private theorem outer_posDef {n : ℕ} {J K X Y A C U V : ℕ → Table} {q b r : ℤ}
    {tree : BernsteinTree 16 (9 + n)}
    (hq : 0 < q) (hb : mega9Den * b = q) (hr : 0 ≤ r)
    (hc : checkBlocks n J K X Y q = true)
    (hconv : checkConversion 16 (9 + n) (surround b X Y) A = true)
    (hsq : checkSquares (9 + n) 7 A C U V r = true) (hp : checkBernsteinTree tree C = true)
    {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    {W : Matrix (Fin 9) (Fin n) ℝ} {D : Square n}
    (hw : short 9 n J rowDen s = W) (hd : short n n K q s = D) :
    (mega9Outer finalLow s W D).PosDef := by
  rw [← outer_eq hq hb hc s W D hw hd, chebEval_eq_bernsteinPoly _ _ q hconv]
  exact (checkSquares_posDef hq hr hsq tree hp s hs).submatrix finSumFinEquiv.injective

/-!
## Shared Bernstein controls

The leading nine by nine block is common to all three tests.
Store it once with denominator $180180 \cdot 10^{24}$.
The remaining rows of the lower triangle start at offset 45.
-/

private def vertex0 : ℕ → ℕ
  | 0 => words [
      0x1f4020139c02eab903a0d142d7a24a08006253ba00c61db5feeb0ab502004c284f760dd4ce3d5875bc20,
      0x8e8c75a8080bbeaa0a6fdc2d25d1756c1c41fe64d5904b82fc5506f326bdc080003c0fba0c6c27809599,
      0x4234c53a682801fd7037a80f0a3cb810bcdabc40808a88cd987af160454db3e380200203c524a9c0d114,
      0x6bfc6d410127f8fa707ffaa1f29d869a04b4d0fde8f620007361d2e4ed3a9e5fc0a4678812d43ca6fb6f,
      0x8c2fd1e94b71c95060071020131df8d1864283c43bdc234007ffdf3ecb124b903f3772ea5c81fffdfdbb,
      0x20000e2dae3dec6b3204ef515407ffe9bb775abfeb0c8392f7ac81ffee58cdd72b1c3ce811d5d6807ffe,
      0x038d88003dfe9d40191ba083b3f29382015de3d9850f563cfbc7450ab8802e829f7c8e4dd2a7e7223d2c,
      0x5bf272230200008b1466b9e07104246123507fff97a35c37d1a94563da1d34200017f82cbf13a5fe0923,
      0x712edf16dd14688048f51d1bc9489b86855265ea1fff50c318e4fc2c3156e95e0d880064fa1ad57db2e7,
      0x72f763f04a943e9b041fffeeafe2ccfbca395d9d265508000114278daf2320a285c39301fffb542df6d8,
      0xb5b7e466c60bb4386889c40800561e0c8be2c970c5e81352e1fffa4d993d0491bb8f6a8e46587fff28f3,
      0x07ff8cb03bad4f20cf259463d441fef9c7520bbd882c22e5686ea080440c42d520fa1231e7db706e1fff,
      0xbfd381ff8b96c2375aef59b21d65f4087fff58cdb3a25e5c557ac781ec1fffe3644794262b3d736d7cff,
      0x73a63cc8308005c88ded1519f0c40c6a99681ffbccd5fc6a420c6f612aae9187feeddcd85d8687bb4cb8,
      0x0000000000000000000000000000000000000000000000000000000000000000000203c66b61aa0269b8]
  | 1 => words [
      0x78d4200ea682633456eeb44c9bc514c80006b4182af14dd179e880f872003f95f2c91ac2dfc439115b74,
      0xd916f88c87fc35287e6ef9a58a3a0dd74379fe8f42822d38f13ce4aa7958b87fedb6a6facd77cc914467,
      0x64113816131c81fe4f9a25580b5bc4b7e5ebcd18800fc37b803cb7ffa8e646f97c1ffd09f76e816a110a,
      0xc8bf63ffab4bcbe16a7ffc4b98be97915f2bac8c22c66000a6ca4e2c1ba042dec24e2517ec8c0a78c9a9,
      0xcab17d8bbe40e63d56221d20141c84d80a82d16e75211098c800021ad3b5bec35427a7a113f2001db8c5,
      0x2000db4c2177b58ae3c38bf1a84800137aba888694cdd026ffc7f1ffeea02d60bc495e0cc1eecd047ffe,
      0x2691780042647a7996f7510d7077ced2015d2bd1b850c39a8a7dfade3d802f88a68fd27e475009aaf9b7,
      0xeaac179261fffa7b8f98e54d37c305d5d20e8001e56405e59b63d6c40aaed7a00020a2dab4bd61bab2e9,
      0x948006203fef338048d3d122cb0228b700d4a79bdfff567fda98acf03328645fc2b8005e334a6fb252ef,
      0xf087dc475cdbcd46a79fffef72e67c56a6c2010a3ebea80007b712223c37d14033a7f251fffb77c569c0,
      0xbb2202a8fa279b10d0412f0800548fa02564db19cb69dc291dfffabe351da67936f224b269118003fc0d,
      0x27ff96f4e7707d32e891fe77f569fefc256e79f5cf5544a359bdce8043ede40d831fcbc56b4adf0f5fff,
      0x8f83e1ff8e30b41c8e0428ebef866fb78003ad3274a048212fbc3dad56a000bd2d4d1289bfdd9fb284a6,
      0x74cbc021b68005b84e14f6a9e3fbba75460e9ffbd0676888dff1e79c2012b757fee9653468427b15b503,
      0x0000000000000000000000000000000000000000000000000000000000000000000203c40395de79f35c]
  | 2 => words [
      0xbeb820113bb955ff4d4af286e700df8800a53fecfdfa6c62b2ed579ce2006ac3ad03d7723766c2960508,
      0x1a8793990820c5f227003e644b5bc939743200713eb35bae1fd52fa7bdd83080429de9d169db9dbada38,
      0x23c50f12b3e50203bd7c768f35e9b6a5142b7af080853a92009d2b47dd21ba27f82008a1ac132e707f9a,
      0x8ad6fb60914c572ca47ff8ab20c51a2516cc646737ee9fff66aa737f6bcb12983560c6a8416a994e1568,
      0xbd2ca41ad562ed5e7668422015f1fdcf4f71cd51e680b17588001438e0e27c508ad786dced61ff907339,
      0x1ffcc82775a03ab14a2f2a45e487ffb51f64e6904a15b849b91161ffe45a3c25d25bf278126edf487ffd,
      0xa0c268003262897c2acee7c8499187e2015f33126a656419d009f29e6280309b8b4e91cff71ea2173b2a,
      0x32dc623c4200167c61fce7245de7f98f49cc7ff84f87ad663ea44c3f344b6b20002b91051637da6a9543,
      0x34ea303eae7f4e8049406a19370d923f05b796bd9fff49038b09bdd1bcb29488d7e80064c86b8f1f878e,
      0x711d2dc3295dbcf0eb20004dc2c5e17f526625a6fff447ffe38bcb5b3f4e994b923dd2a1fffae0c4eeb2,
      0xa841c60297f9afcfefe50d08005982a5666ab567bf6ae51d19fff99b83407804469d524612ba7ff0ba6a,
      0x47ff5c47e4ccb21ce821f9739111fef46e64e0c49a45015acfd25c80445a0c2c713e070b26cd0d409fff,
      0x8ea741ff92c1c2ecd2f058cc65a70c467ff1fb1aa4d521c62f2e9f96211ffe2b38f0f4242b82df559815,
      0x20925eacfc8005e4b206d4a1dbc0eccb7fd51ffbd57f66095f8735fa30a23627feeda010a836148cf22f,
      0x0000000000000000000000000000000000000000000000000000000000000000000203c70b71a8eb0a9b]
  | 3 => words [
      0x0a7c1ffa1e2d9271525d73d2a68b1247fdfbfc2b3747b47b1b0457a551ffe7f8e5c58a4ef5510bfa3d5c,
      0xa48e876987a49d5911c99d21eb57515c97e9fcee9cee8a9da49a22fefb7aa87f5331008f2bc1e3a22d11,
      0xa31a6b83766581f77ab319d2fd4ac41f6c876fc87e5a87c188cb85e9f50817bdf41fe326aa12674e5b84,
      0xaec679b377281f551e80044d13ed8f56160ec939194ee002acb8753fad6ce6b5bde6943737fb09fc0433,
      0xc434a9aa46c19b203c4bdf2015316a05c3809f8ff5ea9a8448000d45f36ac5582fea9c311ed2012e96ce,
      0x2008bf70a600cbb3308657b310c800e67ca3a02e845ba89d4d6dd1fffe4efc531b3ccbad3df46e4c8000,
      0x9b86580062f9c0db2b9e3daff567dc72015991c6ae1cdd1c909a240bc78031233c8e05659c66a140b01d,
      0x807e102ba1ffc1e7b383d4875ea0b68482ca801507e86acb5b63c59aef243ea0001af3c57f317f19640c,
      0x88165ece3196798047f2c5eb6845124f2eafb0275fff7339aca1ffa92fb5427c0318004154dd4869592e,
      0x627153d35ba737deee9fff496863a19618acbc01fdd9e800495c97bb0c61f69276694771fffc789f625e,
      0xe1a40d0bcbbe6a054ccde408004a5bf2e0d7d3f3e53a8b8c55fffd8e5457a50801cc6b4e3153802a5296,
      0x68000f2b4dbb8d3489e1c84fcdb9ff0c0196ce328ca7aaf05d778a80431438a1c2789cf0582f6f99dfff,
      0xcf3721ff9295e3b33bd9efc28263b47580295c8be1f636af0e9eb661dba00586df3e32d9cce7f33553f4,
      0xa802bdbfc2800553478d76b692e7dffcb3fb9ffbd1e1d88e6485cb161b3c03f7fedb6c4a1748c884fd16,
      0x0000000000000000000000000000000000000000000000000000000000000000000203ba16e83928272a]
  | 4 => words [
      0xa1b02029f7f86f8d71fd5ffe0e86950803b7afacc0b3956c1254e934c2012bf5d5a36405a0400dc100f0,
      0x7bf1e09a08cfb4b8bcc5bb32ceafcc2fa82206c12be622c49eca5bb1bffea081a62afa5eaefe7279dbfd,
      0x2d5f297ad90202162ca7af6bcc15a9426bde15a08356370f73771fba8a35daea7020405e4949b89f6d98,
      0x8c91aa69c97eca1bd87fee25eabaeb66f26bb54588c71ffa3bbd9d61cfa1251e9b5115c9c9f3dde53122,
      0x2eee2cbf2a55d055714754201b0f4d0bfa1b716523cb4133080055b21f4275e3d06cd6a0de41fd1626ab,
      0x1febc609a50def035d8514283507fe0568a427957cf64f18dcc241ffb790ea94185174021518df107ff9,
      0x8d8347ffeb7d4cc2ad8d9efce3e75a4201681d155e601a2abfd3449b0c8032744d3fa634140d293c95a8,
      0x4c77bfcb82009299df7d2bc1972e386745487fce42df416dc9434ac8ace2a220005468d36be4a1ba6ae8,
      0x681e0ddf5f4a74804b25e325bd595aaf9124c1b11fff09c4678befce045e915a7a48008c722470afe6ab,
      0xacc4765b1212b54fd22001e79f78be71943201055b5387ff48e97b0ccf5473807f25a441fff8bc7c81ac,
      0x547450bf2150b66dff727a08006faa02bef40aa2a9b68afc51fff42b6ddb1f2fde9c28fb18dc7f9c92a1,
      0x87fe730f3f0d72a7addaac7731e1fed383a92aaa678d4f9c709c988046357858e883e19b98dcafb31fff,
      0xf87d01ff9f190ddb81717da466724f047fa186346a834473802a4f76161ff3499eb0bd3734c61c6cf16b,
      0xcf013a73c88006bc063747530facc2c782421ffbdd4efd6e12cad67faf1496c7ff0821fbcde2977e3e8d,
      0x0000000000000000000000000000000000000000000000000000000000000000000203d731fb30650eb2]
  | 5 => words [
      0xffe41fb30473c1e6dbd32c433c50cfc7f744b11840c648a8df5a05de31feaae14e77e43e6f40f2db6044,
      0x468684c6866b66ea542e406b372de264d659f4f4b281b69cf782e59c09d2987cf57c884014d411408c1d,
      0x6a22f26dbdde81d6fa18497d8c1ff35f806d367878f3b54f65b281987526c0506c1f89580923dee5b468,
      0xd8789974e02fecbdd280123573c923214728fc07bcb7600a7cfe3a6b7e0529355b6a7354a9333078533f,
      0x23dcc588f0190469e211012012c4dcabf3d6b227e204ea0fc7fe57fc5580e959bbc3a8dda1b205a0a19e,
      0x2027609dbebfdde107ba24abd94803901a426a4941e6f750c773b20052ed511006e3b7dd8ad97c948009,
      0x6abf3800dce5c6771b60ef67fc207712014b5b7fc58d6cf25dcb8f50d1803168735e3694ee9f95b73f63,
      0xe8af8b5ee1fee6112d653e3b244c36d95186805e36e58c4db190a3a9759ae59fffc8db3f46dec147d9f6,
      0x97e6745a9598ff8044a7bc49dc97c94b156c9eb2dfffde6e040366626af89d73b377ffea1966e7f40bb4,
      0x5f6c435d20ace5d2b59ffc6521fd55ee6830f2de2405280153e5ac6a9fcfa2d2d6821c9200007f5c4905,
      0x73748f3edc2d38a40840750800240118f1b0fce1e08ac89e8e0007a8f726dddfb3966736915580bdc3b0,
      0xa80197c4b7b34e80bac7e44b4409ff4251f8e3200647224d0d3ac6803fdbb159d92989d48688cfa46000,
      0x6bba61ff931f2157207e6dc7d3af34b380b336d137a64edea0a9256160a0184480405ca7ce69b0bd0862,
      0x7c5ef16ace8003c6b266fa081918bb21fce89ffbcf7a89df898be0d61bb9c497feac6649426229ecc094,
      0x00000000000000000000000000000000000000000000000000000000000000000002039aa92324828b7b]
  | 6 => words [
      0xe0a820791950a06c01c600b4f446aa880c6e55838d1e889423eb7bf4a20300aeb45231efddb2447b1bd8,
      0x578d7f8b0a83c31925ea88209797e3c1b41211a54d707649222855033d451084adce213a11ff99f17894,
      0x49084f456c1f023b647a680b50440aa3129a9c508b60eb1c5f811724d353461ae820ce423841e608b964,
      0x31627c0cf8bf17e80c7fd60fa27d39a961878f166b7f9feef4068f6737fcdee9f5a4d4ed52e6c8290883,
      0x4ee80a72e0a939926a6746202329bb985e5814a11eb1892888034e2c650d6be7248d08655f21f72082b2,
      0x1fc1beb28f6fd88cf5ed40998587fa7723eca0e722e5ec3a64e721ff45d23f4af4e502cf5d0739d87fed,
      0xa7c027ff474b28b9e8b62dfbf03908a2017bc544324d8198544ac17db6803426a444fafcd7ddf0fa8f66,
      0x153999f8c201c114b3b6f6209cac46c7c7c47f6b572f3879a9bf4854b4df592000c7f552e8383e3f6af4,
      0x0b629b44603bda804f9f0094db152286c644b4849ffe7496117a8a526f1bb6b524a800f4da8e8a9022e0,
      0x4d595feb5b7c851cb92005aa5416515252950c5ec212c7fde41614ab777917f4a86d63e1fff3d9161a12,
      0x8e089442c17084fb5e5afb0800a3eb7feb0b587e4c35de9489ffe71764398a552c0ab11424be7ed48735,
      0xc7fc6600f4b6e2ce7b94eb1e2ab1fe8cb4788b8a32c8e78f9b1b54804a95f3f4df89267fc29245859ffe,
      0x99d0c1ffb0320ca9b68497412482b6427ee3501d7f83c1e09e1d82544b1fdaa10461af0057cc45c095c1,
      0xfc8d6f72948008e24edf0cb3c886d1be88af1ffbdbc70380c3aa00178547a367ff4cabd12f8303d12d66,
      0x0000000000000000000000000000000000000000000000000000000000000000000203ffea16ccb7347e]
  | 7 => words [
      0xa98c1f6208ecdb4bc9869c5c79798d47ef72f1c81ff7dc2612c146db11fd1fb5a63808320e0fd346c02c,
      0x5af58f8384b7599da75614484f2a41775ac9e943cfcf8df41de1b9cceeb48879bd1a65811498c093340a,
      0x2a762ee2592781b4731a924cc9c1492b0dcbb12870f025d88cbec8c858035950e41ef7b079a96796c318,
      0xbbdf297afbc83eab868029ba6181f2b318d3143056ffe01591783e9357255519395dc270f43f6d85b212,
      0xad48afd0e082fe536c7483200e78c18d9461adadcbc0a06b47fbc45ee3cdb9a1554e50cecc920b8e458e,
      0x20513263a2c3bdfeb16aea4741c807189c792980f96bee77f0019200c9928ce151f3dd2bcf2173dc8015,
      0xbbac180182865d78cdb5e1b168d8bcb201377bcac9a30fa24456215a5b803024b451cdf97f53013f3649,
      0xda4b557421fdaf0e2958b041d966f5c4d04280c22b258914e549dd9979534c9fff4a99fadab30e473d01,
      0x6332f0e454ecc580401b669edb72fc29d6e9eefe600075ba4dd7c0f34752815203d7ff76dc0979d2ef94,
      0x669e0cbb04c6f4fefc9ff895b9f203c2b2db501057e06802c204c7f80ac38b869adf4db20005bb381e1c,
      0x3e67fabd799dd75696275207ffee9d2791d9923b26f705b3c60015f638c92babba72c6c06d1781883754,
      0xe80381b742a0ba8d417e84824c59ff81e4a9db8d81dda11769dd82803b64b5fc6daae62bd745b6eee001,
      0xc6e9a1ff9332e73c6005ab325ee21271817b4905c3576db099309eda65a030ec9fb9b141330e3fd671b0,
      0xc8322ba8da80017e2fffeddfc7e2500d34d59ffbda0f0e3f61f4275e259c6937fe696bc2b64758a9541f,
      0x00000000000000000000000000000000000000000000000000000000000000000002036fe084572e805a]
  | 8 => words [
      0x942020a981cb07e6b65992cd82cc600811aea89a21e9c660792e80548204228d9563e8d614149b2fc1c0,
      0xddc4f34c0b9be4fbcce4fd64ca3a9a38940219012fbc333552b5b7dbabbf8086b2137aa7140940f6d7ea,
      0xe73e605191dc024fd537420ec60c4b43dce11f0090a93eec110c64ecb6504e2960212a6a103e5cc3776a,
      0xae6e0409ad40ddb1407fc7ea2523be14e7c9928470181fe7fdb2042ac530d244b7eb840fc336fad2cfca,
      0xb14b7487c476200f80cb18202882c88e884f11d551f628060804b72683bc0a4fd047d1d1a001f3483d4f,
      0x1fa75c149073a17b33b764cb1607f87a3e3431ec5399d5edf3a801fef67cb7d886afacd2178fd3a07fe3,
      0x0d6907fedf160aee996e854f7ad99102018852bbc0df25ff54c81f83608033fdbe340eec85cc39e89324,
      0x697a74ec02028f514a7aa7b589ceadef83407f2b3bdbb180a42ccf9bef1e102001261637f406707c28ff,
      0x61176cf8fd59808052972d5084d52840bc555cf81ffe0f6305fc268e150414db0708013af4f186a89bf0,
      0x1a5596ed31b8ab1ca02008428d0a9ba2cda9d8a445d207fcf4fbf94ce63c14055f2f6d81ffef73d26dfc,
      0x08499fccf9b86425b68f800800c74b853b55cff600f55c89c1ffddf8076902ae85d1dce822607e5179c3,
      0x07fb4f15ef151b493139beb1ef81fe7081a5bba0c0ae5514269c90804d8154f60acef725f944fc781ffe,
      0x591e81ffbd0059968d70dee9226a3c007e5d58204e243b4dabdd3983401fca14a7a21bb99f1a80bde1d8,
      0x591263bf60800a7ac8eb14c116f545d9631c1ffbc7b83b793fe41f0d93594c07ff7c2d8a71e25af20fce,
      0x00000000000000000000000000000000000000000000000000000000000000000002041be98a66fa56fc]
  | 9 => words [
      0xf7f41f6485309f238dd517a0f6308ac7f0646e2ca21cac408ec07ed3f1fd6e87fea0dda93fe5c2df1914,
      0x132ef68084b7834e0a4800cd9b5a358c0139e8cd9cbc36052afdd24975747879a0edf6e0d10226c81167,
      0x8c9ae81a1be081b93b805226413387f1b4736fd870cdabcc65607e4c25a36d1f5c1eef0df116c0578d87,
      0xc4f0b1f8a45cb5ee3a8029d8fb6b732dc1ed37e16a2860152c66abc5733f2f5f02fa8190d44f8aa6ed1e,
      0x2b156f33d40aeb65d0f965200f8d8f916102c0ddbf740cc6c7fb84ebb9f047f733aedbe8cf720ba40781,
      0x2051386efd3c6f8d73754c588a4806a935d626daf4abf160913f7200cae2d63bc442f28dda2b70248017,
      0xe7bcf8017fa964bd1a0b94e93afd4b5201369a2437c7ddd460d8af5565802f059fa27e4dfecc42600b8f,
      0x08da033361fda3ebb87bf01dd3dbd8e410fe80c26b782183c45f1207221df39fff32aab0194d4e8f93c9,
      0xd7a4c83b7f07cb804002d2acb69678f81feb44c9e0007d179b5a9ae50915ea2e2437ff74993f95e929cd,
      0xbc6d9c2f7aaa8d80c39ff861619e13ed3c3cbca2040ba802c9819e5ef64764128d37b6d2000703beeb5a,
      0x44eb80991962638cc042eb07ffecf9a67fd58dc1c6542a5ffe00172360d555189f727cd8a899818a64de,
      0x280362cfe8ccb074b5808f88daa9ff71e5f0b53c3b1dd1dba895be803b49d0c12cf8dd5979f0d5396001,
      0xef20e1ff9c268bd1e36cafa67491cfaf818090b3b9df3bced261e9ab6aa032134edacfa012a8750b539f,
      0x2627a0ffe6800140e5656d80b12ff27c97c29ffbed5f5bb11aacd4f1712e61d7fe677130e2c814e4c7aa,
      0x00000000000000000000000000000000000000000000000000000000000000000002036e7d91e7058001]
  | 10 => words [
      0x1498207722396a8f5549620e283af5880d284721e730f0d572ed14cc62034c3a3a7fc63f4ee13e84dea8,
      0x4cf3bebd0a832d0ef3f2b3768acafd8843f2116d1eb6c554521fae6ecd81f084b41a602d48f446872211,
      0x49f22052a6d90235f6a52b28a83f2ac3201dadb08b990862bac3415785b21685d820c6e1caf27ec75910,
      0x996236ae4bf28217747fd5d3cb6fde277717e3a916909feeae0fc71bde5f89dc0ae0a32d858ee2d3bee7,
      0xc2ad88dca35e66a808b5ca202556ef8205bdc559e6b8d07b8803a3d0262eb0fd99e848ccd0e1f70b29c5,
      0x1fc1d4a56f0cb0e12f89dd2e2687fb1433407ccbc29bb82a9b2ce1ff43f37e1ee9fedab8016f50687feb,
      0x306de7ff4c6bd473da00c92cbbb8f162017b7e5a4c0d01e64aea4c290a80312f88acacae3a5f2176b3a2,
      0x7daf78cd4201d290ef87c5e13957344a29bc7f6acda11de8164e8facd7bb472000ec2b5ceb383eea83c3,
      0x64213dace76966804fc55f9834d4086882d1d8cb9ffe6b11e0761fae512d7146516800f628297d07e8f0,
      0xc1079b91e83999348720060bfa782dccea7af2d1b83147fdd88be9dd0a7153a2e5421d21fff137cbe6df,
      0x83dac7bf5ba488f0d8fcf90800a6a7748c01ec8817fa5cfff9ffe6944cd52c3ab49cc581ddc27ed15ccf,
      0x47fc8fa51f0ea20bf50e0299f451fe9ecf30317043dfdec8d62e4c804abf51c5ff394c0047e7324a9ffe,
      0xdbe241ffbd8aa9b734dc9efc70619a3e7eda2cb857d9eef45575c095751fd96675d4aa7cb5ecda5c8a6e,
      0x53fb90b02c800940e320144e471e474949891ffbbb4d33c15ffd9985b04f80a7ff53c3242b3d478b2fa7,
      0x00000000000000000000000000000000000000000000000000000000000000000002040247476652b0ae]
  | _ => 0

private def vertex11 : ℕ → ℕ
  | 11 => words [
      0xbb9c1fb66cc1217163c7bfcd34090847f96951328eeea82ab96d9500d1ff52960d03f3c9d37bde1366fc,
      0xb383589d86675bca0cc7ac79606634c025a9f489dbc2b2e455bd82411066687cd7fd7c7f67cf102e8b60,
      0x2d9afcca65a981dee69574ef1583b33a07fb0288788d68f38ad50838afb5425bd41f74b9c9c59f2b5d7c,
      0x6bf9b71c19468815ee80130175b02b6d6f4e28542030e00a3c2928863a9c8d456f1cb0b47c60f67055f0,
      0xb09deea631b3f1c5e0a2a720163d2ba271e60eb4cdfb585247fd8c26dea684acbe7bde73da5205b36bf2,
      0x2027cca4c18db1d0ca74ee4af2c8030502b7924660db7ba5ad55520053417f345fec2606c2fc6d6c8009,
      0x2e61d800d92ad9b793a78166a84f40f2014a210e3c30f915c4be0a6eef802dcaa7eeb310a5c99b531df5,
      0xefba68e4a1fed4f707fab61fd547eae5a5ba805ec58441d39a00a9f391bb5a9fffa563e2df2afdbdb9bc,
      0x395d695e0560118044828a6a9e7e0bf96d147bd55fffe96adc2948c123be1f034497ffe56ff9d298da5a,
      0xbc62c6ef1fc8f9750a9ffc1c724fba86e8b39a358f26e8015c118e10e5b22ca6c93033f20001975356bb,
      0x7d33edc238e8cfd08cf9b0080021aa92b379dc93958fdff7360009d6b15e220c75dda093e7db80c0ed30,
      0x68017b308455080e23b54d52e2f9ff351b9124cb65d6494d91b97a803fb40837a556894c87964243e000,
      0xc43c21ffac7115e042b7f51fb3180e6d80ba9f7dfd5c592b50f94882efa01901c43c62b4c685bb51aded,
      0x7c29f475f280036a131901fde0c2572b89af9ffbebfd5cd8f0b233fe09001e77fea9223e53802ba8dc25,
      0x000000000000000000000000000000000000000000000000000000000000000000020398bee905157547]
  | 12 => words [
      0x3a90202bb16ac32d1c680592656dab080641bc8e4ef45c5e075f3fd44202029b21e261d04cdbdace5e90,
      0x9a5f04be08d571616f0c5c7065c0ba24bfe205c033bf85e81dd95974d6a0608197b5edc8dac85e580f30,
      0x3caab805e7b602113fbbb442ec11b446c6fc586083bf586ea9c6b4bc3c13f2205020365649a4602f2604,
      0xd320f2281eb1c7baa87fed0a2f31a98a28a4e3a2bee91ff93acbb803569927341b37b249e06426240770,
      0x7dcbe205c3ca6e7ba1aa5c201f707221fd7bd051499bf539080188520a1aaa0c8c008cc621c1fcfa2363,
      0x1feae54d8957f7dd641b9123f707fe7186216d50720ac9592d9dc1ffb81f5269377616cdf95d54307ff9,
      0xaabec7ffef80b3489bca65307d3327c20167d71b5ba0ffb0a1ea0babb4802d84ca02fed8d63c2e152ba0,
      0x2629a0c482009f1f006a51887d2a228d6d387fcdada206280e620084eb737e20006ff61b576924a9e828,
      0x5d0caa3499718c804b41b595df19b5277d8085bf1fff02a24689690f3f5f1e8133c8008ae2db5c34f078,
      0x6602aa9f28e48e296e2002273998ade462dab33ee2d087ff441ab7852ed6625a57cbcec1fff72b763624,
      0x4d509919be5b743f79405608007173630da515c22c784c1b31fff4e0c3868cf8f6aeb5a3c2e47f9a085a,
      0x87fe7394c3f88a470aaeb25fad21fed5447e8e9e4f80c9ba3d5e8880465183eaf49d2482485664bd1fff,
      0xfb9801ffbb292d9ad1572b700c040afc7f9f4b661ee6166668a6197d6a1ff2e6134617f1be5386fea444,
      0x1a5cbf5af88007002222620959dc78b15bf61ffbc697378e69c1cca5b0e43147ff0e8ce97b1400127fe4,
      0x0000000000000000000000000000000000000000000000000000000000000000000203d885b55d881627]
  | 13 => words [
      0xe5041ff59a0b9ea6b73ef7d7b59e45c800f92be6142fdccf95080d99b200eb5c5db74145a09a9dda65e4,
      0x97c944ba87a2a6df4b8fcbb2aa14ca0ba419fd84db4ebbf1fa45e12d3ede587f59a4c3696c5aa60ba79e,
      0x7c0081524a2281f82280398d3e5c734347e2f9387e347ac6072f8652b06686664c1fd91f667d9487d9b6,
      0xdfec2efe3a750df2a27fffed52f2948d5db93b9ebb196001aef8a7005194169eafae4fd731d6649ccd29,
      0xebe24f877bc6755b28f349201af559518de2d69eae71323dc7ff5ddbbf97da92a90d2bc41d320146aef9,
      0x200920db866fd5a891f56651bb4800a761af28cba3e33e836e6b3200027291faff2b16e69ea187b48000,
      0x290ab8006202b38003b44d5ade033b9201599008ccd982e3ce83f353f9802b7e253669d841d11762b43b,
      0x1fb4714fe1ffbb2a70aa1a936340a61ea07680157c7de4e0b9f94a53c13c01a00008a73a3db7079526c5,
      0xcdeb8153d2eb978047e3223f4d0946dd5040b7e0dfff76eac2984a3184bb2f8894f8003bb38e823d9fe9,
      0x1fe6ff5d6d94e4b8d19fff0f0201ba2ea89f1d7493d228004c8a19721ec3c23c533fa111fffc81480997,
      0xe5affdfcde6bb1d7214c110800496774168a7162a95a8e0d6dffffa508e3a977a7fc08de4edd802bd64e,
      0xa7fffe8ab19474b9a72a24985949ff07ed9f0ff9795a3874177eb680430498dae753847f941aedce5fff,
      0x5c9761ffb8ac9e679bfe4bda7f0e50ab8029efba4b01499dfffaaeff74a005b8aad3175e69fc8e0e045b,
      0x4d16fa10fe80052b9266768c7adbfa29969c9ffbde45cc598520a56061340f17fed9486a11fc438e4d6c,
      0x0000000000000000000000000000000000000000000000000000000000000000000203b90636ab162fd5]
  | 14 => words [
      0x9e882010bd0b9c214adb21acd117c088047bae3a593e68653fa269e42201aa25f1e60c101ada6361ad78,
      0x926e282f0820b0dfee3071515434b1d703d2014a25abd569e0ab87bdd32ed08067feaf783b671daa0e2c,
      0x2948639219130201f106422e8f362c6ee27d2f1080806da72b7a0712d67ed1e8c82005fc93ad9785f5e7,
      0x0b747853fd545fbadc7ff831fb1a95ceed863b6299219ffe2ec5153e0538016c4368316845446fe900d4,
      0x75111b39b5a95969526bce201cd2bc9f7ea4cd1cb9c5f4ee8800445b60a6740fe41e897cc2a1ff8559ba,
      0x1ffcc1b7981b86fc535c08adc787ffc79ecaa11e33de05ce0d22a1ffe5e4e5f9c50058979180c2f87ffe,
      0xd24ba8003374e445a5cbe9d8629f322201605d1c003108b807fb10885e802a1b5f1001937b2cd225ddde,
      0x8fa5a9f9c20018e167dba0886d773165ffb47ff83973f90bc19149270f0335200033f5132ec6d5d2cd4e,
      0xc8e9241c5a37f2804947333b43262e9490c511929fff45855deba9f5f8f561fdde28005f474773035fed,
      0xf4f10f1cb51f976055200058c879e0c66cc69561bf4fc7ffe1a9934f48e2501c5656de61fffaa6e18670,
      0xa68ccee27a624c0180da87080059d875e50f798452f7427f69fffb6da87c61bd4fc2f68b9dc67ff02a93,
      0xc7ff56dc6e696644d6d2c3328df1fef17d9c91791ff1c56514fb44804460efc0356875e1691b218f9fff,
      0xbabbc1ffbdb1078a4f2c2e6a6607083a7ff17586595e4dfb0ba3e8ad9f1ffdfe9d1f3625dbcb0788ac1a,
      0x5e034515c48005f39acc7bf0d9304a8622631ffbd32b30ee19dd1be384114de7feecacd0250bf82ee118,
      0x0000000000000000000000000000000000000000000000000000000000000000000203c68028beb32c6e]
  | 15 => words [
      0xc4ac200f1eb84fc26db0d917d433834804fdac27c169c375c9f463d69201bc2622102298d3f8922e11cc,
      0xc43dd9b787fa9b9fe3ace6128eb4b5f5d88a00c401f1e9d8c2b4eba3333048803f590ac7477330335c40,
      0x7c41cadfb8eb81ff72f47d1a0b8b208d9939e3e87ff39ad80c65d85e8f24b7dec42008e5bb4330f1338b,
      0xb99987f54c40c214567ffb26b91ef3f6f947a7b904e1dfff76a6b9958bd2824c66935ef7e7e43818e345,
      0x5c9012d745e585b48aee4b201c3f6157bd14682baea5fbb947ffda882d58aa90d316b0e1c812001a2d2e,
      0x2000fe467e4eca2e14abf49823c800141f69c2cfeed91b2c16a911ffefa4214b3fc3368e64ba3afc7fff,
      0xff27980042282a5fa6811566ab605932015f4feef0233adc473b15b183802871efd5690576b310d8fd21,
      0xce7314bd21fff996ef5a6bc4a8c9540f93328001f2630cf067a4eea9ae6068a000237804991dc41015e9,
      0x739804fdbfa05d8048cf17f67521a7fc4e8574ac5fff55330734bd8000b0eb0945580056717a1a679c2f,
      0x6868e5f9d677c4a9189ffff0b4ff68f704103e7318ad6800074621da6b3d6cf258d2da31fffbeb358c31,
      0xbc15a35de7298256e6487e08005415c7a3c0ed79352666f6a5fffd143add940f9556628b419f80040cda,
      0xe7ff942f90869f7d3bbe5eb93199fefad3d2b83ae28fd85f94bb728043eb4a42d8fd00478e020f98dfff,
      0x2a0ea1ffc00c60e3853d3f38f0edb86980039a7b099e9275de9a8acf79a00095c08cd3e31bb7f5f2a6a9,
      0x3b9bc1570a8005af44f47e50ccc89a2d72899ffbd8c0fec7c57c6255010aa3b7fee2afb9ffd345ad12c7,
      0x0000000000000000000000000000000000000000000000000000000000000000000203c26d08628625bc]
  | 16 => words [
      0xd900201aac8375ac7b306b50b2e4760807022b680c7d2108708717740202137e6b7479888d66c0893760,
      0xceb36bf0080c4d4cdc460f62ecf6ce920bc202159901d9d1e87268e24d4140808b49cc0a327ac449aeb6,
      0xcbfa5ecd2f9002032e4d09ccd7a69bab9b4841c080a50746d9581841a32b234f402028ccfc014f27f44a,
      0xb6e21f9c34cadc38107ffcc616bd6e61ddb36596953a1fffa43bcfcc0ba77891e179a08813c88bf92323,
      0x098fa177dc5fc4bfcafd20201c8e649f6decce548103c64c08003f89563d2f1c9aee1447e381fffe5e2a,
      0x1fffb83b1a1f7d938817881cd807fffab89d676dd6cb1b797be381ffec4aaf269798718f715400c07fff,
      0x0d0488003cfbea40552e6dcfd41e0e8201612976f615248710c66afc088026cf7845b95a2368d503d51c,
      0x9bd78295020001e83a918bbb23ce1cf493307fff3582c5378a1b2ea4f686ec200024001c0f2d6e7ea208,
      0xa1fa6f9499c2988048f11217b0e7c7b012168a061fff4f096ef9facf1b0619ee8088005bb725ce0e12f2,
      0xc8ce22b0ce5ada9e3c20002a87041b5fbd3097e1af4f08000219dd57975ab9e733e5a801fffccc890987,
      0xb60cfea498c9cabd99e47c0800557e06f23b6327d91f5dd0a1fffce7ec5c01894622cbf65a687fff300f,
      0x07ff943911f1e8a435a90cec0ac1fefc22344da9340c9db4efd28080440cfad93f7aff22f184f6821fff,
      0x39c981ffc3b0cbee5e9048e51bfe0bf88000b7f2461bb903108ee93894200041192c381c36ceac338eb1,
      0xe9804ff6908005c6e6442c721666e12f0cd01ffbd80536f1592a79612a5cc687fee178d695b32745fb14,
      0x0000000000000000000000000000000000000000000000000000000000000000000203c440f2a92364fb]
  | _ => 0

private def vertex (k : ℕ) : Table := triangle 106 <|
  if k < 11 then vertex0 k else
  vertex11 k

private def borderControls (w z : ℕ) : Table := fun i j =>
  let a := max i j
  entry w z (a * (a + 1) / 2 + min i j - 45)

private def assemble (scale : ℤ) (border : ℕ → Table) (k : ℕ) : Table := fun i j =>
  if i < 9 ∧ j < 9 then scale * vertex k i j else border k i j

namespace Inside

private def denom : ℤ := 358222779820072046880000000000000000000000000000000000000000

private def rows : ℕ → Table
  | 0 => Degree8.readTable [
      [1600000000],
      [-950320000],
      [1600000000],
      [],
      [950320000],
      [0, 950320000],
      [0, 0, 950320000],
      [0, 0, 0, 950320000],
      [823331923, 712740000]]
  | 1 => Degree8.readTable [
      [],
      [3200000000],
      [],
      [3200000000],
      [],
      [],
      [],
      [],
      []]
  | 2 => Degree8.readTable [
      [],
      [],
      [3200000000],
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
      [3200000000],
      [],
      [],
      [],
      [],
      []]
  | _ => fun _ _ => 0

private def charge : ℕ → Table
  | 0 => Degree8.readTable [
      [2320113757092907465162935148831733092922073057859243788539109,
       -964738780256358257044392215464370335190068590000000000000000,
       486012624189327139222213964296670251536058332000000000000000,
       -5886687498398422403872446236509544085851174400000000000000],
      [-964738780256358257044392215464370335190068590000000000000000,
       434283146811875322211263364529000871236954113748400000000,
       60079005976803577862654437969862174400000000000000000000,
       -237838057563512301027746770162704297600000000000000000000],
      [486012624189327139222213964296670251536058332000000000000000,
       60079005976803577862654437969862174400000000000000000000,
       181080144284810248510886224231271611200000000000000000000,
       -129280387170567864617115931770384816000000000000000000000],
      [-5886687498398422403872446236509544085851174400000000000000,
       -237838057563512301027746770162704297600000000000000000000,
       -129280387170567864617115931770384816000000000000000000000,
       203791536367047770526283581137158704000000000000000000000]]
  | 1 => Degree8.readTable [
      [-6038411416829227190119216978149605726759694906595306137600000,
       80351530920790014315089332976999572154678400000000000000000,
       -354449875593381523662554800922419736334048000000000000000,
       -471560307704453179459894677582919816088640000000000000000],
      [80351530920790014315089332976999572154678400000000000000000,
       29309331808935425236755816325731456000000000000000000000,
       65312440896891353140237766262450531840000000000000000000,
       -71998271097350408632405520683450704000000000000000000000],
      [-354449875593381523662554800922419736334048000000000000000,
       65312440896891353140237766262450531840000000000000000000,
       21120550072993911839691230430452340480000000000000000000,
       -28352378940097362478429377316383383040000000000000000000],
      [-471560307704453179459894677582919816088640000000000000000,
       -71998271097350408632405520683450704000000000000000000000,
       -28352378940097362478429377316383383040000000000000000000,
       35057901378658929319166239338194237760000000000000000000]]
  | 2 => Degree8.readTable [
      [5472674462959558827411245411080709179971189765600000000000000,
       1058319516362858829682411152141177988608000000000000000000,
       -534853340337194082280917869618904483929760000000000000000,
       209391822140771997186431010561710151163200000000000000000],
      [1058319516362858829682411152141177988608000000000000000000],
      [-534853340337194082280917869618904483929760000000000000000],
      [209391822140771997186431010561710151163200000000000000000]]
  | 3 => Degree8.readTable [
      [326345197265861927412758547518668953908450256960000000000000,
       -1579260981613218576107634461008759133721600000000000000000,
       336784562565060943580000310536065920785952000000000000000,
       -455549715555053874428587753032904903832640000000000000000],
      [-1579260981613218576107634461008759133721600000000000000000],
      [336784562565060943580000310536065920785952000000000000000],
      [-455549715555053874428587753032904903832640000000000000000]]
  | _ => fun _ _ => 0

-- Normalize the sixteen entries of the cubic charge before adding the quadratic form.
set_option maxHeartbeats 2500000 in
-- The simultaneous entrywise simplification shares the rational calculations.
private theorem charge_eq (s : ℝ) :
    short 4 4 charge denom s = mega9KI finalLow (2 * s) := by
  rw [← Matrix.ext_iff]
  simp only [mega9KI, mega9KStar, mega9P, mega9Z, mega9J, mega9Fee, mega9Iota, mega9Border,
    Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Fin.sum_univ_succ]
  norm_num [Fin.forall_fin_succ, short, cubic, charge, denom, Degree8.readTable]
  norm_num [mega9F, mega9K, dotProduct, Fin.sum_univ_succ, finalLow, finalLowScalars,
      Mega9OuterParams.eff, Mega9Scalars.theta, Mega9Scalars.eff, Mega9Scalars.zeta, mega9Entry,
      scaled, mega9Den, Degree8.readTable, lowTarget]
  repeat' apply And.intro
  all_goals ring

-- Identify the nine rows of the map in the cubic Chebyshev basis.
set_option maxHeartbeats 1000000 in
-- Expand all nine rows at once to share reductions of the zero entries.
private theorem rows_eq (s : ℝ) : short 9 4 rows rowDen s = mega9W finalLow.c (2 * s) := by
  rw [← Matrix.ext_iff]
  rw [finalLow_params_valid.1]
  simp only [Fin.forall_fin_succ]
  norm_num [short, cubic, rows, rowDen, Degree8.readTable, mega9W]
  repeat' apply And.intro
  all_goals ring

private def cross : ℕ → Table
  | 0 => Degree8.readTable [
      [10980157535661903721828336423130943635700660000000000000000,
       -73939110870761295175447376043391873515936000000000000000000,
       5771068912559664910925872981754988511440000000000000000000,
       -1712349332024809253466808442475662816304000000000000000000],
      [-8357114768901512198433721063893010618682373000000000000000,
       -15405905350199233208893112976707977642956000000000000000000,
       893603050470489240273734885901956165568000000000000000000,
       -162543089633994757292704501806990265680000000000000000000],
      [53377143760241287139313971636963288959408861260000000000000,
       273558429937270751084491685264561202460560000000000000000,
       -288719291874112537791645318737267585028000000000000000000,
       160665517966722710782301910355253120373600000000000000000],
      [-3602208229372360779485298021342221616012623310000000000000,
       285641776309902479499887251898266563197400000000000000000,
       122002449708506888657398943723181539400000000000000000000,
       -282991329899080828007476572111907737864000000000000000000],
      [126058502907122504326634236104031071368630196000000000000000,
       45289081295318625411345567487152187333680000000000000000000,
       7691254523542011529371914439962666654160000000000000000000,
       -1625848420562879796997567133317827517728000000000000000000],
      [51001431190803127601325662163093043858570923000000000000000,
       108890989638844861259445594811670425946340000000000000000000,
       -3960829089884222711779272529525376475744000000000000000000,
       7824196517503421709095754938622492079584000000000000000000],
      [-5072398081379177108635342146313020870001719000000000000000,
       -22226947825404033640453373572909356134964000000000000000000,
       106588865393565493392400144437495401745600000000000000000000,
       -1663870495452450391198332323586320401584000000000000000000],
      [3190752977878498198644012557162659346562735000000000000000,
       14114677854626406287603571573493383148884000000000000000000,
       -1663870495452450391198332323586320401584000000000000000000,
       99436269429982538553003987948927829567200000000000000000000],
      [123011073337510830160649044789802309600388000000000000000000,
       238455246555733762051381306157495349910320000000000000000000,
       -24354824980693081238232134724511972878960000000000000000000,
       8387308449497312771343755513161188092400000000000000000000]]
  | 1 => Degree8.readTable [
      [79081354043921097429415210339796292480000000000000000000000],
      [114582824986728422012164418400877298880000000000000000000000],
      [-3260902471318977099442335779750432553600000000000000000000],
      [95985538353091320790520325337710914880000000000000000000000],
      [-22666061388580799213101385152703162304000000000000000000000],
      [-24358575905427425825045766869343566208000000000000000000000],
      [3419835003549107261322110715127999680000000000000000000000],
      [-1500242173695009968179749386038885440000000000000000000000],
      [-35407584227067467833993923658159353504000000000000000000000]]
  | 2 => Degree8.readTable [
      [6562432599854374695872421226383238080000000000000000000000],
      [-65142470781520781180884609119976713600000000000000000000],
      [101966296987075067350754537708933011200000000000000000000000],
      [-3195760000537456318261451170630455840000000000000000000000],
      [-4413062539582556058692461497646877760000000000000000000000],
      [-256511519212024184641246225974644582400000000000000000000],
      [-972200662931602113954525864928925280000000000000000000000],
      [541006879254895902962545366967768736000000000000000000000],
      [1570214948981167363440584934639307584000000000000000000000]]
  | 3 => Degree8.readTable [
      [-1797168173190782108773845939094264320000000000000000000000],
      [6608258882903950637751539831405407680000000000000000000000],
      [-3195760000537456318261451170630455840000000000000000000000],
      [89377279470187370152768785506305507200000000000000000000000],
      [2080780320730042060168599307546134336000000000000000000000],
      [265728339866292442999840390584125952000000000000000000000],
      [410817239526919399469312042169144000000000000000000000000],
      [-952912972132606542663444977226728640000000000000000000000],
      [928145927336690658540324502756329696000000000000000000000]]
  | _ => fun _ _ => 0

private def bottom : ℕ → Table
  | 0 => Degree8.readTable [
      [165346124385547367830589877462460393157275096089425951714109,
       86951287727115228859489176041883388329675870919312500000000,
       -3337225294878431168195708959495057838412261460670100000000,
       1960159495443778346501099605613327837091309283582350000000],
      [86951287727115228859489176041883388329675870919312500000000,
       171383478941436073177913396436798268562033825143748400000000,
       -13149428802714762778159640072735984578571251638000000000000,
       8147844216420215885201901802350849592570346184840000000000],
      [-3337225294878431168195708959495057838412261460670100000000,
       -13149428802714762778159640072735984578571251638000000000000,
       63491267945011418252027724146366223468513852240000000000000,
       -1118172337826510081328501949613191026128260920000000000000],
      [1960159495443778346501099605613327837091309283582350000000,
       8147844216420215885201901802350849592570346184840000000000,
       -1118172337826510081328501949613191026128260920000000000000,
       59265044234142873433086622708279818414756754008000000000000]]
  | 1 => Degree8.readTable [
      [-68291316569801126163584303862426349246447371235306137600000,
       -32944601651024682053364676025518976950012800000000000000000,
       2519939609451008266517942552639531341395552000000000000000,
       -1328768888758064155862569154451968099778240000000000000000],
      [-32944601651024682053364676025518976950012800000000000000000,
       29309331808935425236755816325731456000000000000000000000,
       65312440896891353140237766262450531840000000000000000000,
       -71998271097350408632405520683450704000000000000000000000],
      [2519939609451008266517942552639531341395552000000000000000,
       65312440896891353140237766262450531840000000000000000000,
       21120550072993911839691230430452340480000000000000000000,
       -28352378940097362478429377316383383040000000000000000000],
      [-1328768888758064155862569154451968099778240000000000000000,
       -71998271097350408632405520683450704000000000000000000000,
       -28352378940097362478429377316383383040000000000000000000,
       35057901378658929319166239338194237760000000000000000000]]
  | 2 => Degree8.readTable [
      [17492540260400921561565157905096011368320974640000000000000,
       3909286094391198513834282686574535791705120000000000000000,
       -1130242067210592007019861695731481493761200000000000000000,
       360030729919913778891978979808526572688000000000000000000],
      [3909286094391198513834282686574535791705120000000000000000],
      [-1130242067210592007019861695731481493761200000000000000000],
      [360030729919913778891978979808526572688000000000000000000]]
  | 3 => Degree8.readTable [
      [-5406804656981699165905686745935378071614435680000000000000,
       -450556559393361201563269175368562022940800000000000000000,
       410097333827771081035742346518739180363552000000000000000,
       -692884193479373354249808885642283671402240000000000000000],
      [-450556559393361201563269175368562022940800000000000000000],
      [410097333827771081035742346518739180363552000000000000000],
      [-692884193479373354249808885642283671402240000000000000000]]
  | 4 => Degree8.readTable [
      [37627935060511796154634974754950353664000000000000000000],
      [],
      [],
      []]
  | 5 => Degree8.readTable [
      [2270985961461131640732125249178048000000000000000000000],
      [],
      [],
      []]
  | 6 => Degree8.readTable [
      [-13569700241883496437241182527635776000000000000000000000],
      [],
      [],
      []]
  | _ => fun _ _ => 0

-- Compute the off-diagonal block and the sum of the charge and the quadratic form.
set_option maxHeartbeats 4000000 in
-- This compares all seventeen Chebyshev coefficients at every entry of both blocks.
private theorem blocks : checkBlocks 4 rows charge cross bottom denom = true := by
  decide +kernel

private def coeff := surround 358222779820072046880000000000000000 cross bottom

private def border0 : ℕ → ℕ
  | 0 => words [
      0x35cf518a3c929b49eacb086ef8b20fc000367b8ca331bf50ef83cadc3f3fd4bb3009552f4d6543120000,
      0x9553ccb2d4a7cba4001671adf97e4d7dbfcad203d4168008c35b4e00c401a380300015acfac9f6833a3e,
      0x00056a89e04f186fac958237499a4cc1d79b26733be520512000042c62790bf364deeeb36db213b767e7,
      0x5e22f18b58c17c9ef45a1d30b847594d6a00025f60f5fa0747899a2b099944ac048bb8501429f2389cbc,
      0xe8f981d1d108917f90000081f87b0d1c1332473e0a38152373895bc5c98d7af0f5630000f9b50646a164,
      0x600000346fa23e27ce7f2eabad13cf2dfdfadbb5752261cc9758959ed956ff78c801f277404b5367b69e,
      0x4b81534fefb2a63a2fe7425d0fbfb8f0ce0a00000d0e21ea7137de791e85e8912a455db11494ecb3ceff,
      0x0593f52e92e4ad76ddcfe0000400b28155153c69402e4809a3a71aa3508c01e8443352800007b1765afb,
      0x9e6a2000011cdc2048f459e4b97d3dfb44285f2d3c985fb024ad4b000002005d31ea135a144a3a55b723,
      0xd63d3c2fda4056175350b9d8a83e4640e2ea77b00000a2b1d5f4b51ab7c074efe9d8f17de19dffd90dd4,
      0xd6e9c82515fca87079253bb00000211fd20e6e9cf7c9b26e5093ebfdcbee98d426fc30506800003c7583,
      0x91e4a47282c00a79714bf3404ef866c1055684384b89a91f3c9dac635660a0197f3d3bfb8d4ac461047e,
      0x5ae62aa1ca8cea2e3916affd1d6afd570701fe180a000005b4c5d0175b317e9223d2e63885ff433bc1bc,
      0xb871c27b7a15ed76e3e653c744e000010091c69acae22260ab9f40507ce07c21e70079e9c39c00000207,
      0x41b7fdf9e2a000004004f9c3d7958caf8c396f212968ce97fe7b7abfd5142000007fe8734287f6f6e0b3,
      0x0fd79dc0f24b61682ff82131ec39a2eb6cf49771bcbca00000209cd638d55bab92e3a9044712a6ecfc5e,
      0xace81c58b42f2acc950631da35d5b400000a1f60f5bd34bfdb921180806e26eb0a06c3430cec47600000,
      0x82e2ae9e3f96f030cc01e0f5de1a2b4717baaf90c5d153788a706f7ecbd4fae2000003fbc2461a857e37,
      0x00007bca1f53e6f34a9afc3568c8441c6a1a5d4901994d296d4000fb4939ce330df016953377589b6e71,
      0x6022c5263856e7d73bab59b5264d6826a000004a1c834219fea016b1f6ed354b8828aeeecab5113d9e45,
      0xe8f0760e5ddefe98be00000ffe57be243bea2d2ab99ed8342e9f6addccf55f24673000001fdd151e9127,
      0xfc000003ff4756ec29b65c5649c6d13cabfefcde75674554420e00000800d1ada40cb2e11dea21a444dd,
      0x58e49032d1731862324821755bb33a8714ae000001fded8acdbd904ea4e069c269750f9900ba0227422d,
      0x38fa36a248a6a23e5c4f8000007f7848c350afc6f59d038b1685e55992a0c63b46bab680000104fc61b1,
      0x52e8c83fe020ab07cb04ab3259caffe75f879bb4ffe727aa39bcf8e000004fd75317d5eee91b73810024,
      0x651d8a78fffaf8b8e4f9e18ec49b8f883259ef0f6a00102c44bd646f839416785deb4a2f52f32a9507f9,
      0x785c83dfc10f79fa8d66f3e6ec0003fd38dbfac6cbde813bda21d63ed2b387cbf6bd90af7f48000829e7,
      0x00000000000000000000000000000000000000000000000000000000000000024b7caf49fee265b76727]
  | 1 => words [
      0x354e8bf7be0fab772d2ef9b242388fc00037366c65f881ead0335d0f7c4b84167fa4ef7fec08b5120000,
      0x78a54ef3cc78eba40014410dd737a18115869f22a7887165e672b5fefecc5710300017694e696a387019,
      0x00056ee8698773143462360160282b2aedd630f3214a4371200006724950fb668f604f7798030dd63e8e,
      0x716f7e3f47b657298c46a0400c9d78fd6a00025c0aebffab3862243bd422b9b6af0d729794ef8eca6cbc,
      0x134922b5a90b2384900000817bade40fdab311a4d4d05a4a756d22cdf73093c979630000fa95743d390c,
      0x6000003293086ffcf57b10b79a1311af73715dc794777f927ff9119ed8ad0f18abdb7b1afe77accbcb0b,
      0x4b81534fefb2a63a2fe7425d0fbfb8f0ce0a00000d0e21ea7137de791e85e8912a455db11494ecb3ceff,
      0x0593f52e92e4ad76ddcfe0000400b28155153c69402e4809a3a71aa3508c01e8443352800007b1765afb,
      0x9e6a2000011cdc2048f459e4b97d3dfb44285f2d3c985fb024ad4b000002005d31ea135a144a3a55b723,
      0xd63d3c2fda4056175350b9d8a83e4640e2ea77b00000a2b1d5f4b51ab7c074efe9d8f17de19dffd90dd4,
      0xd6e9c82515fca87079253bb00000211fd20e6e9cf7c9b26e5093ebfdcbee98d426fc30506800003c7583,
      0x228a1c1282c00a57e6867db4885b7a1932f1ba082a963885ba8283cbc960a0197f3d3bfb8d4ac461047e,
      0x5ae62aa1ca8cea2e3916affd1d6afd570701fe180a000005b4c83419406f0e6cda4b493f6a0621662b74,
      0xb871c27b7a15ed76e3e653c744e000010091c69acae22260ab9f40507ce07c21e70079e9c39c00000207,
      0x41b7fdf9e2a000004004f9c3d7958caf8c396f212968ce97fe7b7abfd5142000007fe8734287f6f6e0b3,
      0x0fd79dc0f24b61682ff82131ec39a2eb6cf49771bcbca00000209cd638d55bab92e3a9044712a6ecfc5e,
      0xace81c58b42f2acc950631da35d5b400000a1f60f5bd34bfdb921180806e26eb0a06c3430cec47600000,
      0x4ab7b0cce4700c40cc01e0f5de1a2b4717baaf90c5d153788a706f7ecbd4fae2000003fbc2461a857e37,
      0x00007bcac9cd19541b8f2bbc8e3cceacc8950b5c7571a5a76d4000fc241054d18910976e6d82677e81e2,
      0x6022c5263856e7d73bab59b5264d6826a000004a1c9ed26257dc040789ffc4896d1beaf448a5e3da7dc5,
      0xe8f0760e5ddefe98be00000ffe57be243bea2d2ab99ed8342e9f6addccf55f24673000001fdd151e9127,
      0xfc000003ff4756ec29b65c5649c6d13cabfefcde75674554420e00000800d1ada40cb2e11dea21a444dd,
      0x58e49032d1731862324821755bb33a8714ae000001fded8acdbd904ea4e069c269750f9900ba0227422d,
      0x38fa36a248a6a23e5c4f8000007f7848c350afc6f59d038b1685e55992a0c63b46bab680000104fc61b1,
      0xcd2af53fe020ab07cb04ab3259caffe75f879bb4ffe727aa39bcf8e000004fd75317d5eee91b73810024,
      0xa653c9c79ed4665c0367b0a2510fcce418affe476a001020cac543aa5bf815fa513b9c41ffa501594ff8,
      0x1c463895bee10d9240d29803ec0003fd368bf44d00b0d3aa847502644ccbedf7e0c077e20f48000829db,
      0x00000000000000000000000000000000000000000000000000000000000000024b7e1d4f846af16ac408]
  | 2 => words [
      0x7c7cd23b59b06dfbcd3b0208055a0fc000382075265de13a4dd42af5258aeb6276290af486664f120000,
      0x38daea1625188ba4001262c5331104cec3c7d01b30b2595fcd9544916b6ef4a0300018efa4acf4c957c6,
      0x00057067dcafb6f02aaf46f87e1fc3ecead4bd467298f41120000800d8ffb4f4add519d42eef635cf601,
      0xaf3c855c0d37eb27e98119ca8168f5dd6a0002588c9fd4d2a8c786e3f9b7af11994185a1dedafbd53cbc,
      0x350a8c7e80c84fc99000008120e8f29fdcd0b3a367a6438309f56c8da85f170815630000fb5080dbab97,
      0x60000030f93ec7dee1219d380384fbb4c89595f8ceaa7abf9f0e0d9ed7f83f85f674ede2d31fee88d373,
      0x4b81534fefb2a63a2fe7425d0fbfb8f0ce0a00000d0e21ea7137de791e85e8912a455db11494ecb3ceff,
      0x0593f52e92e4ad76ddcfe0000400b28155153c69402e4809a3a71aa3508c01e8443352800007b1765afb,
      0x9e6a2000011cdc2048f459e4b97d3dfb44285f2d3c985fb024ad4b000002005d31ea135a144a3a55b723,
      0xd63d3c2fda4056175350b9d8a83e4640e2ea77b00000a2b1d5f4b51ab7c074efe9d8f17de19dffd90dd4,
      0xd6e9c82515fca87079253bb00000211fd20e6e9cf7c9b26e5093ebfdcbee98d426fc30506800003c7583,
      0xb32f93b282c00a389b144c4f6fe6d58e726a3c417a0bf2b72ad2e5b35260a0197f3d3bfb8d4ac461047e,
      0x5ae62aa1ca8cea2e3916affd1d6afd570701fe180a000005b4ca981b25ac9e4790c3ac464e0cff90952b,
      0xb871c27b7a15ed76e3e653c744e000010091c69acae22260ab9f40507ce07c21e70079e9c39c00000207,
      0x41b7fdf9e2a000004004f9c3d7958caf8c396f212968ce97fe7b7abfd5142000007fe8734287f6f6e0b3,
      0x0fd79dc0f24b61682ff82131ec39a2eb6cf49771bcbca00000209cd638d55bab92e3a9044712a6ecfc5e,
      0xace81c58b42f2acc950631da35d5b400000a1f60f5bd34bfdb921180806e26eb0a06c3430cec47600000,
      0x3d725cf735bdefb0cc01e0f5de1a2b4717baaf90c5d153788a706f7ecbd4fae2000003fbc2461a857e37,
      0x00007bcb74464bb4ec835b43b3b1593d270fb96fe949fe256d4000fcd7d987eadda145f61db6c9cf242e,
      0x6022c5263856e7d73bab59b5264d6826a000004a1cba62aab117f15d1d1253c7520f26f9c696b6775d45,
      0xe8f0760e5ddefe98be00000ffe57be243bea2d2ab99ed8342e9f6addccf55f24673000001fdd151e9127,
      0xfc000003ff4756ec29b65c5649c6d13cabfefcde75674554420e00000800d1ada40cb2e11dea21a444dd,
      0x58e49032d1731862324821755bb33a8714ae000001fded8acdbd904ea4e069c269750f9900ba0227422d,
      0x38fa36a248a6a23e5c4f8000007f7848c350afc6f59d038b1685e55992a0c63b46bab680000104fc61b1,
      0x5d99d23fe020ab07cb04ab3259caffe75f879bb4ffe727aa39bcf8e000004fd75317d5eee91b73810024,
      0xe78a09163dadd3ff21d57fb5dd840a3fff060d7f6a00101862dabc4afac695031ea1f9f2d4ba8be65a74,
      0xc02fed4bbcb2a129f43e3c20ec0003fd343bedd3358326192ec82e89c6e45423cac35f149f48000829cf,
      0x00000000000000000000000000000000000000000000000000000000000000024b7f8b5509f37d1e20e8]
  | 3 => words [
      0x18823598c52befee0d1dc5e2221e8fc000393576b3f1a47e2a26d9e8a730b4a8f32dc86ad63091120000,
      0x47554fe63e6aaba40010d4f7676789250c3218296944a77f9efbe48169e98e3030001a47b0d25563107c,
      0x00056f55d00d91ac480c8af31e69c51ba9eeb2c8ddfbfd31200008f21ad2a37ff356db94a4e6746a94fe,
      0x034c5d39d5f26653bdeed456febfd32d6a000254eb05bdc163235b6d486970e139978aa30176e8650cbc,
      0xc907263288b015d690000080e3bb351f14e7ffdfce6f4ed20649c902cf9426bc29630000fbea00817978,
      0x6000002f9d7bb29147080912f8836ebc32d10aca5f9421abbe05899ed73aba7bd6549f5b5a0ac97388ee,
      0x4b81534fefb2a63a2fe7425d0fbfb8f0ce0a00000d0e21ea7137de791e85e8912a455db11494ecb3ceff,
      0x0593f52e92e4ad76ddcfe0000400b28155153c69402e4809a3a71aa3508c01e8443352800007b1765afb,
      0x9e6a2000011cdc2048f459e4b97d3dfb44285f2d3c985fb024ad4b000002005d31ea135a144a3a55b723,
      0xd63d3c2fda4056175350b9d8a83e4640e2ea77b00000a2b1d5f4b51ab7c074efe9d8f17de19dffd90dd4,
      0xd6e9c82515fca87079253bb00000211fd20e6e9cf7c9b26e5093ebfdcbee98d426fc30506800003c7583,
      0x43d50b5282c00a1b6d5bb7701ee2b8ba8132734dc88878e118957c310160a0197f3d3bfb8d4ac461047e,
      0x5ae62aa1ca8cea2e3916affd1d6afd570701fe180a000005b4ccfc1d0aea2e22473c0f4d3213ddbafee3,
      0xb871c27b7a15ed76e3e653c744e000010091c69acae22260ab9f40507ce07c21e70079e9c39c00000207,
      0x41b7fdf9e2a000004004f9c3d7958caf8c396f212968ce97fe7b7abfd5142000007fe8734287f6f6e0b3,
      0x0fd79dc0f24b61682ff82131ec39a2eb6cf49771bcbca00000209cd638d55bab92e3a9044712a6ecfc5e,
      0xace81c58b42f2acc950631da35d5b400000a1f60f5bd34bfdb921180806e26eb0a06c3430cec47600000,
      0x887d3ce9e2752600cc01e0f5de1a2b4717baaf90c5d153788a706f7ecbd4fae2000003fbc2461a857e37,
      0x00007bcc1ebf7e15bd778acad925e3cd858a67835d2256a36d4000fd68680f31e5d218c1b313b784032d,
      0x6022c5263856e7d73bab59b5264d6826a000004a1cd5f2f30a53deb2b024e305370262ff448789143cc5,
      0xe8f0760e5ddefe98be00000ffe57be243bea2d2ab99ed8342e9f6addccf55f24673000001fdd151e9127,
      0xfc000003ff4756ec29b65c5649c6d13cabfefcde75674554420e00000800d1ada40cb2e11dea21a444dd,
      0x58e49032d1731862324821755bb33a8714ae000001fded8acdbd904ea4e069c269750f9900ba0227422d,
      0x38fa36a248a6a23e5c4f8000007f7848c350afc6f59d038b1685e55992a0c63b46bab680000104fc61b1,
      0xf6271f3fe020ab07cb04ab3259caffe75f879bb4ffe727aa39bcf8e000004fd75317d5eee91b73810024,
      0x28c04864dc8741a240434ec969f8479be55c1cb76a001012a5a5db6897f597b54218e6f6a3936110f49b,
      0x6419a201ba8434c1a7a9e03dec0003fd31ebe7596a557887d91b5aaf40fcba4fb4c646472f48000829c4,
      0x00000000000000000000000000000000000000000000000000000000000000024b80f95a8f7c08d17dc9]
  | 4 => words [
      0x1686c753b6393e642f05e9b2788e0fc0003a7140de4392f526ec0f456d6f89f3d64b48c09519fb120000,
      0x1575323078534ba4000f95c7ce98404230692a894aefcb4e80df80985a3c35c030001b7926174b32b970,
      0x00056bffd9e6b0f14509d7c7bbeedccb067bf8d6119e29d120000960181731ea92ff22846c57a11e2244,
      0x59615c30ce91f666bb751a6c6cb8142d6a0002512b11febb31df3b218e494b4a067f1acf0c4e0385dcbc,
      0x4a0856d7f132753390000080bfb3a7e07e55c90014e0fa3c3f91c82b5f4ae4f515630000fc65c78e231f,
      0x6000002e79ee10704b41667cb490950c47b030e2ef0c7113e64d859ed676a9b57a00e4112efeee60a495,
      0x4b81534fefb2a63a2fe7425d0fbfb8f0ce0a00000d0e21ea7137de791e85e8912a455db11494ecb3ceff,
      0x0593f52e92e4ad76ddcfe0000400b28155153c69402e4809a3a71aa3508c01e8443352800007b1765afb,
      0x9e6a2000011cdc2048f459e4b97d3dfb44285f2d3c985fb024ad4b000002005d31ea135a144a3a55b723,
      0xd63d3c2fda4056175350b9d8a83e4640e2ea77b00000a2b1d5f4b51ab7c074efe9d8f17de19dffd90dd4,
      0xd6e9c82515fca87079253bb00000211fd20e6e9cf7c9b26e5093ebfdcbee98d426fc30506800003c7583,
      0xd47a82f282c00a003bc31775ae9763371cbcc796a4a96c310ed0f15be660a0197f3d3bfb8d4ac461047e,
      0x5ae62aa1ca8cea2e3916affd1d6afd570701fe180a000005b4cf601ef027bdfcfdb47254161abbe5689a,
      0xb871c27b7a15ed76e3e653c744e000010091c69acae22260ab9f40507ce07c21e70079e9c39c00000207,
      0x41b7fdf9e2a000004004f9c3d7958caf8c396f212968ce97fe7b7abfd5142000007fe8734287f6f6e0b3,
      0x0fd79dc0f24b61682ff82131ec39a2eb6cf49771bcbca00000209cd638d55bab92e3a9044712a6ecfc5e,
      0xace81c58b42f2acc950631da35d5b400000a1f60f5bd34bfdb921180806e26eb0a06c3430cec47600000,
      0x5942da71998a3ab0cc01e0f5de1a2b4717baaf90c5d153788a706f7ecbd4fae2000003fbc2461a857e37,
      0x00007bccc938b0768e6bba51fe9a6e5de4051596d0faaf216d4000fdd98e92597bd306669c986893ccb8,
      0x6022c5263856e7d73bab59b5264d6826a000004a1cf1833b638fcc08433772431bf59f04c2785bb11c45,
      0xe8f0760e5ddefe98be00000ffe57be243bea2d2ab99ed8342e9f6addccf55f24673000001fdd151e9127,
      0xfc000003ff4756ec29b65c5649c6d13cabfefcde75674554420e00000800d1ada40cb2e11dea21a444dd,
      0x58e49032d1731862324821755bb33a8714ae000001fded8acdbd904ea4e069c269750f9900ba0227422d,
      0x38fa36a248a6a23e5c4f8000007f7848c350afc6f59d038b1685e55992a0c63b46bab680000104fc61b1,
      0x88c49c3fe020ab07cb04ab3259caffe75f879bb4ffe727aa39bcf8e000004fd75317d5eee91b73810024,
      0x69f687b37b60af455eb11ddcf66c84f7cbb22bef6a00100f2bceae1a6b7b2233379ae7023d8f17adeb9f,
      0x080356b7b855c8595b15845aec0003fd2f9be0df9f27caf6836e86d4bb15207b9ec92d79bf48000829b8,
      0x00000000000000000000000000000000000000000000000000000000000000024b82676015049484daaa]
  | 5 => words [
      0x83b298afe28f6674752211eae8b08fc0003bcfa374e373de05e47066e47a154cff19acd37cd50d120000,
      0x149b42c132b66ba4000ea359c3003be47210ba76cf6434559979039f9c66fd5030001c8bb7b9956571d8,
      0x000566b39080c267da37034cd197b90edbd476c9bbaa44f120000964da1acb16bfe77c6ef7b24996a491,
      0x9d3dd89923c2c91a93f93691b367bc1d6a00024d51b8dc03df64bf4a99688a707667cf5a0eeafc43acbc,
      0x32d78574eabf6d6890000080b06147371476e1aa46b0c3c68af4fa0549fe73c239630000fcc7aa6128ff,
      0x6000002d88223cc6feba56dce4b065defca1476bc1d58d81e154019ed5ae36ee10001090edc30e24df7e,
      0x4b81534fefb2a63a2fe7425d0fbfb8f0ce0a00000d0e21ea7137de791e85e8912a455db11494ecb3ceff,
      0x0593f52e92e4ad76ddcfe0000400b28155153c69402e4809a3a71aa3508c01e8443352800007b1765afb,
      0x9e6a2000011cdc2048f459e4b97d3dfb44285f2d3c985fb024ad4b000002005d31ea135a144a3a55b723,
      0xd63d3c2fda4056175350b9d8a83e4640e2ea77b00000a2b1d5f4b51ab7c074efe9d8f17de19dffd90dd4,
      0xd6e9c82515fca87079253bb00000211fd20e6e9cf7c9b26e5093ebfdcbee98d426fc30506800003c7583,
      0x651ffa9282c009e6e4b0c4bf384d149e027ba1859d0c6dd4988bef4b1160a0197f3d3bfb8d4ac461047e,
      0x5ae62aa1ca8cea2e3916affd1d6afd570701fe180a000005b4d1c420d5654dd7b42cd55afa219a0fd252,
      0xb871c27b7a15ed76e3e653c744e000010091c69acae22260ab9f40507ce07c21e70079e9c39c00000207,
      0x41b7fdf9e2a000004004f9c3d7958caf8c396f212968ce97fe7b7abfd5142000007fe8734287f6f6e0b3,
      0x0fd79dc0f24b61682ff82131ec39a2eb6cf49771bcbca00000209cd638d55bab92e3a9044712a6ecfc5e,
      0xace81c58b42f2acc950631da35d5b400000a1f60f5bd34bfdb921180806e26eb0a06c3430cec47600000,
      0xdd2dbf5b09f1b940cc01e0f5de1a2b4717baaf90c5d153788a706f7ecbd4fae2000003fbc2461a857e37,
      0x00007bcd73b1e2d75f5fe9d9240ef8ee427fc3aa44d3079f6d4000fe2f1fb91479d4057a494414f52ea6,
      0x6022c5263856e7d73bab59b5264d6826a000004a1d0d1383bccbb95dd64a018100e8db0a40692e4dfbc5,
      0xe8f0760e5ddefe98be00000ffe57be243bea2d2ab99ed8342e9f6addccf55f24673000001fdd151e9127,
      0xfc000003ff4756ec29b65c5649c6d13cabfefcde75674554420e00000800d1ada40cb2e11dea21a444dd,
      0x58e49032d1731862324821755bb33a8714ae000001fded8acdbd904ea4e069c269750f9900ba0227422d,
      0x38fa36a248a6a23e5c4f8000007f7848c350afc6f59d038b1685e55992a0c63b46bab680000104fc61b1,
      0x0764093fe020ab07cb04ab3259caffe75f879bb4ffe727aa39bcf8e000004fd75317d5eee91b73810024,
      0xab2cc7021a3a1ce87d1eecf082e0c253b2083b276a00100d8dfd4177ad4d389f7b227dca740d46920caf,
      0xabed0b6db6275bf10e812877ec0003fd2d4bda65d3fa1d652dc1b2fa352d86a788cc14ac4f48000829ac,
      0x00000000000000000000000000000000000000000000000000000000000000024b83d5659a8d2038378a]
  | _ => 0

private def border6 : ℕ → ℕ
  | 6 => words [
      0x6d2dbaf0ffe5753521a0e2fd528e0fc0003d4c6e47610e7788d0a2a8788300be4d311581471447120000,
      0xb6283364cd780ba4000dfbd09efc8dca12cc7b2df052521e0f0158609069f6e030001d8718f6f32858eb,
      0x00055fbe8a2173b8c023e358da4d07fb055013ff8a4b19912000091a6a2ad9e6ad29771fb965cdf322a3,
      0xbaa428cb02310c28f960734dbae4ce3d6a00024963ee99df361d813237d87a78ffc1417818d881aa7cbc,
      0xfe3e190fa5c6fdfd90000080b1530f75d2a81c846f942975bd9aee8e8229f532f5630000fd137d5a0b8a,
      0x6000002cc154f7671f1426b46e23cba82571cf88e0f3092fb886fd9ed4e38be0c6d87967321dd994f2c0,
      0x4b81534fefb2a63a2fe7425d0fbfb8f0ce0a00000d0e21ea7137de791e85e8912a455db11494ecb3ceff,
      0x0593f52e92e4ad76ddcfe0000400b28155153c69402e4809a3a71aa3508c01e8443352800007b1765afb,
      0x9e6a2000011cdc2048f459e4b97d3dfb44285f2d3c985fb024ad4b000002005d31ea135a144a3a55b723,
      0xd63d3c2fda4056175350b9d8a83e4640e2ea77b00000a2b1d5f4b51ab7c074efe9d8f17de19dffd90dd4,
      0xd6e9c82515fca87079253bb00000211fd20e6e9cf7c9b26e5093ebfdcbee98d426fc30506800003c7583,
      0xf5c5723282c009cf468b17abd54c0c88efe16984404f1ef940cd20159260a0197f3d3bfb8d4ac461047e,
      0x5ae62aa1ca8cea2e3916affd1d6afd570701fe180a000005b4d42822baa2ddb26aa53861de28783a3c09,
      0xb871c27b7a15ed76e3e653c744e000010091c69acae22260ab9f40507ce07c21e70079e9c39c00000207,
      0x41b7fdf9e2a000004004f9c3d7958caf8c396f212968ce97fe7b7abfd5142000007fe8734287f6f6e0b3,
      0x0fd79dc0f24b61682ff82131ec39a2eb6cf49771bcbca00000209cd638d55bab92e3a9044712a6ecfc5e,
      0xace81c58b42f2acc950631da35d5b400000a1f60f5bd34bfdb921180806e26eb0a06c3430cec47600000,
      0x41a87572e2a02d30cc01e0f5de1a2b4717baaf90c5d153788a706f7ecbd4fae2000003fbc2461a857e37,
      0x00007bce1e2b1538305419604983837ea0fa71bdb8ab601d6d4000fe6cee2b15ba050c922815f49ed6d1,
      0x6022c5263856e7d73bab59b5264d6826a000004a1d28a3cc1607a6b3695c90bee5dc170fbe5a00eadb45,
      0xe8f0760e5ddefe98be00000ffe57be243bea2d2ab99ed8342e9f6addccf55f24673000001fdd151e9127,
      0xfc000003ff4756ec29b65c5649c6d13cabfefcde75674554420e00000800d1ada40cb2e11dea21a444dd,
      0x58e49032d1731862324821755bb33a8714ae000001fded8acdbd904ea4e069c269750f9900ba0227422d,
      0x38fa36a248a6a23e5c4f8000007f7848c350afc6f59d038b1685e55992a0c63b46bab680000104fc61b1,
      0x63f7263fe020ab07cb04ab3259caffe75f879bb4ffe727aa39bcf8e000004fd75317d5eee91b73810024,
      0xec630650b9138a8b9b8cbc040f54ffaf985e4a5f6a00100d64d9a2979561df1c88aa2f04186d849224fa,
      0x4fd6c023b3f8ef88c1eccc94ec0003fd2afbd3ec08cc6fd3d814df1faf45ecd372cefbdedf48000829a0,
      0x00000000000000000000000000000000000000000000000000000000000000024b85436b2015abeb946b]
  | 7 => words [
      0xe0203f5ac3f277bc76b1015b962e8fc0003ee371254c2a0071714b6595bcf651a029a3a7ad8a29120000,
      0x6b7cb5e7a87c2ba4000d9d4fbcea47b154401feaa76a943107b169a49645347030001e72fd0d23a88dde,
      0x0005576e5d0e728caf604dc250f777a35e46b7d32bab72b12000089ad194c93c8ddea06223e18e52a33a,
      0x9d56a31e9688ed4b9d901b276b454dcd6a00024566a77c9100731a2237aa678818fb0a5d39a142c64cbc,
      0x270578ae52b9267a90000080be17fcefb4464c349b40a94eacab35c4fa488b56a9630000fd4d14d84b32,
      0x6000002c1eb4308217ff5383b6c56c77718a9eec376d76673554799ed418d248cd10732097d601859775,
      0x4b81534fefb2a63a2fe7425d0fbfb8f0ce0a00000d0e21ea7137de791e85e8912a455db11494ecb3ceff,
      0x0593f52e92e4ad76ddcfe0000400b28155153c69402e4809a3a71aa3508c01e8443352800007b1765afb,
      0x9e6a2000011cdc2048f459e4b97d3dfb44285f2d3c985fb024ad4b000002005d31ea135a144a3a55b723,
      0xd63d3c2fda4056175350b9d8a83e4640e2ea77b00000a2b1d5f4b51ab7c074efe9d8f17de19dffd90dd4,
      0xd6e9c82515fca87079253bb00000211fd20e6e9cf7c9b26e5093ebfdcbee98d426fc30506800003c7583,
      0x866ae9d282c009b93fb8689a9edc8a91a26087fc1d0f20cc929b2dd27960a0197f3d3bfb8d4ac461047e,
      0x5ae62aa1ca8cea2e3916affd1d6afd570701fe180a000005b4d68c249fe06d8d211d9b68c22f5664a5c1,
      0xb871c27b7a15ed76e3e653c744e000010091c69acae22260ab9f40507ce07c21e70079e9c39c00000207,
      0x41b7fdf9e2a000004004f9c3d7958caf8c396f212968ce97fe7b7abfd5142000007fe8734287f6f6e0b3,
      0x0fd79dc0f24b61682ff82131ec39a2eb6cf49771bcbca00000209cd638d55bab92e3a9044712a6ecfc5e,
      0xace81c58b42f2acc950631da35d5b400000a1f60f5bd34bfdb921180806e26eb0a06c3430cec47600000,
      0xb41d8685d28a2200cc01e0f5de1a2b4717baaf90c5d153788a706f7ecbd4fae2000003fbc2461a857e37,
      0x00007bcec8a44799014848e76ef80e0eff751fd12c83b89b6d4000fe96cc901016961243a80d3f87730f,
      0x6022c5263856e7d73bab59b5264d6826a000004a1d4434146f439408fc6f1ffccacf53153c4ad387bac5,
      0xe8f0760e5ddefe98be00000ffe57be243bea2d2ab99ed8342e9f6addccf55f24673000001fdd151e9127,
      0xfc000003ff4756ec29b65c5649c6d13cabfefcde75674554420e00000800d1ada40cb2e11dea21a444dd,
      0x58e49032d1731862324821755bb33a8714ae000001fded8acdbd904ea4e069c269750f9900ba0227422d,
      0x38fa36a248a6a23e5c4f8000007f7848c350afc6f59d038b1685e55992a0c63b46bab680000104fc61b1,
      0x906fb33fe020ab07cb04ab3259caffe75f879bb4ffe727aa39bcf8e000004fd75317d5eee91b73810024,
      0x2d99459f57ecf82eb9fa8b179bc93d0b7eb459976a00100e490bde915baf19ccdc2c7e63fc0f688301b1,
      0xf3c074d9b1ca8320755870b1ec0003fd28abcd723d9ec24282680b45295e52ff5cd1e3116f4800082995,
      0x00000000000000000000000000000000000000000000000000000000000000024b86b170a59e379ef14b]
  | 8 => words [
      0xe9b23730e46d7b20b6811177939a0fc00040907bde348db781870ff9a85aa010d79b782469e933120000,
      0xa5f97c1623a6cba4000d85fa77267b58780f5be8ee5d6a17a9c222350df8c80030001f571739e6132fe8,
      0x00054e109f8d6c8c607c185fb07fb61bc21049a04df61b512000080019a603fa95208601a994ead42d13,
      0x31179dec0d769a3c326d78a5ac9f3e0d6a0002415ed7c85d08cf236466ef9dc23884c33d80cfeea31cbc,
      0x27f70b572205e66790000080d23f0bf7b4ae4360d56bc1562d4d5fa6a4d5583cb5630000fd78453b6869,
      0x6000002b998db6c346157bb16f081475e7ea8d83a682465d612a759ed35033e1512e5249bab236cb86b2,
      0x4b81534fefb2a63a2fe7425d0fbfb8f0ce0a00000d0e21ea7137de791e85e8912a455db11494ecb3ceff,
      0x0593f52e92e4ad76ddcfe0000400b28155153c69402e4809a3a71aa3508c01e8443352800007b1765afb,
      0x9e6a2000011cdc2048f459e4b97d3dfb44285f2d3c985fb024ad4b000002005d31ea135a144a3a55b723,
      0xd63d3c2fda4056175350b9d8a83e4640e2ea77b00000a2b1d5f4b51ab7c074efe9d8f17de19dffd90dd4,
      0xd6e9c82515fca87079253bb00000211fd20e6e9cf7c9b26e5093ebfdcbee98d426fc30506800003c7583,
      0x1710617282c009a4ae9f0feaae46ce51d76b6556c1ea147c18fcc298d660a0197f3d3bfb8d4ac461047e,
      0x5ae62aa1ca8cea2e3916affd1d6afd570701fe180a000005b4d8f026851dfd67d795fe6fa636348f0f79,
      0xb871c27b7a15ed76e3e653c744e000010091c69acae22260ab9f40507ce07c21e70079e9c39c00000207,
      0x41b7fdf9e2a000004004f9c3d7958caf8c396f212968ce97fe7b7abfd5142000007fe8734287f6f6e0b3,
      0x0fd79dc0f24b61682ff82131ec39a2eb6cf49771bcbca00000209cd638d55bab92e3a9044712a6ecfc5e,
      0xace81c58b42f2acc950631da35d5b400000a1f60f5bd34bfdb921180806e26eb0a06c3430cec47600000,
      0x61f77c6088a42330cc01e0f5de1a2b4717baaf90c5d153788a706f7ecbd4fae2000003fbc2461a857e37,
      0x00007bcf731d79f9d23c786e946c989f5defcde4a05c11196d4000feb08d8fb669b70d2438292da5b13a,
      0x6022c5263856e7d73bab59b5264d6826a000004a1d5fc45cc87f815e8f81af3aafc28f1aba3ba6249a45,
      0xe8f0760e5ddefe98be00000ffe57be243bea2d2ab99ed8342e9f6addccf55f24673000001fdd151e9127,
      0xfc000003ff4756ec29b65c5649c6d13cabfefcde75674554420e00000800d1ada40cb2e11dea21a444dd,
      0x58e49032d1731862324821755bb33a8714ae000001fded8acdbd904ea4e069c269750f9900ba0227422d,
      0x38fa36a248a6a23e5c4f8000007f7848c350afc6f59d038b1685e55992a0c63b46bab680000104fc61b1,
      0x7ebf703fe020ab07cb04ab3259caffe75f879bb4ffe727aa39bcf8e000004fd75317d5eee91b73810024,
      0x6ecf84edf6c665d1d8685a2b283d7a67650a68cf6a00100fd33c027c382aecd2f1a3ef9ef05289397004,
      0x97aa298faf9c16b828c414ceec0003fd265bc6f8727114b12cbb376aa376b92b46d4ca43ff4800082989,
      0x00000000000000000000000000000000000000000000000000000000000000024b881f762b26c3524e2c]
  | 9 => words [
      0x970bb3b7170d8c78233fb7c32ad88fc000424f5e41aa00db7ad295c01c8ea805d31eb3d535e3e5120000,
      0xd6ff37bc9edbeba4000db3f4280e3a7dbfdde264bedb435b1b6c6cdb5784c3903000203b1abaf9955e3f,
      0x000543f2e7e40f608c07190773ce71780c04b0c29f55de71200007644babf502f608b5c9bcef4396c6ed,
      0x61a96f8b93a640b469ddd64f6708a23d6a00023d5173c187199b364293b9694bd4ce054cfdef344cecbc,
      0x7bdc3810441d3d4c90000080e95738e0cf3cd4af29caef9114a8fc31744b7df479630000fd98e2e2e3a0,
      0x6000002b2b6bc7ab7b32b871dd96c27ee1dfbe42103ff48a0576f19ed28bda6581b86b6f36792a3b798f,
      0x4b81534fefb2a63a2fe7425d0fbfb8f0ce0a00000d0e21ea7137de791e85e8912a455db11494ecb3ceff,
      0x0593f52e92e4ad76ddcfe0000400b28155153c69402e4809a3a71aa3508c01e8443352800007b1765afb,
      0x9e6a2000011cdc2048f459e4b97d3dfb44285f2d3c985fb024ad4b000002005d31ea135a144a3a55b723,
      0xd63d3c2fda4056175350b9d8a83e4640e2ea77b00000a2b1d5f4b51ab7c074efe9d8f17de19dffd90dd4,
      0xd6e9c82515fca87079253bb00000211fd20e6e9cf7c9b26e5093ebfdcbee98d426fc30506800003c7583,
      0xa7b5d91282c0099171a565fb1cd317634c7469fdbd7d9b355ef8887fb960a0197f3d3bfb8d4ac461047e,
      0x5ae62aa1ca8cea2e3916affd1d6afd570701fe180a000005b4db54286a5b8d428e0e61768a3d12b97930,
      0xb871c27b7a15ed76e3e653c744e000010091c69acae22260ab9f40507ce07c21e70079e9c39c00000207,
      0x41b7fdf9e2a000004004f9c3d7958caf8c396f212968ce97fe7b7abfd5142000007fe8734287f6f6e0b3,
      0x0fd79dc0f24b61682ff82131ec39a2eb6cf49771bcbca00000209cd638d55bab92e3a9044712a6ecfc5e,
      0xace81c58b42f2acc950631da35d5b400000a1f60f5bd34bfdb921180806e26eb0a06c3430cec47600000,
      0x78a0e0cfb3e2bc40cc01e0f5de1a2b4717baaf90c5d153788a706f7ecbd4fae2000003fbc2461a857e37,
      0x00007bd01d96ac5aa330a7f5b9e1232fbc6a7bf8143469976d4000febe03d1bb8d97f3c94768f6f03f29,
      0x6022c5263856e7d73bab59b5264d6826a000004a1d7b54a521bb6eb422943e7894b5cb20382c78c179c5,
      0xe8f0760e5ddefe98be00000ffe57be243bea2d2ab99ed8342e9f6addccf55f24673000001fdd151e9127,
      0xfc000003ff4756ec29b65c5649c6d13cabfefcde75674554420e00000800d1ada40cb2e11dea21a444dd,
      0x58e49032d1731862324821755bb33a8714ae000001fded8acdbd904ea4e069c269750f9900ba0227422d,
      0x38fa36a248a6a23e5c4f8000007f7848c350afc6f59d038b1685e55992a0c63b46bab680000104fc61b1,
      0x20d81d3fe020ab07cb04ab3259caffe75f879bb4ffe727aa39bcf8e000004fd75317d5eee91b73810024,
      0xb005c43c959fd374f6d6293eb4b1b7c34b6078076a0010119c121b6f62cb5c51450b0669c6967d8a3d23,
      0x3b93de45ad6daa4fdc2fb8ebec0003fd240bc07ea743671fd70e63901d8f1f5730d7b1768f480008297d,
      0x00000000000000000000000000000000000000000000000000000000000000024b898d7bb0af4f05ab0d]
  | 10 => words [
      0xf554c6311189b8d8ff1b98b03bf20fc000441be81f3c4aab1f1482145e8bb83a724b7797cb2cbf120000,
      0x6fee9aa779ff8ba4000e256029fe96df6d4f669a12948f8482e93460d2e9392030002126bace1d5c3818,
      0x00053962cc5808b1ea91259015cc57cc177bd495cdf58711200006e170f40737e3b0bd85d05ff8b97787,
      0x1ace6e5555c40e6df5c67eab82977d9d6a000239436fac52fd40ec068c191649644669bfc089c2cfbcbc,
      0x9d7e65dfe96f2ab190000080feef7ffdff4ed2c5a413b20437e59b635b261e8d55630000fdb2c22e3d4a,
      0x6000002ace1f822dc44e61aeac9656d4847f8303588e7e7b2ba7ed9ed1cdef908d35131da6f18caa2924,
      0x4b81534fefb2a63a2fe7425d0fbfb8f0ce0a00000d0e21ea7137de791e85e8912a455db11494ecb3ceff,
      0x0593f52e92e4ad76ddcfe0000400b28155153c69402e4809a3a71aa3508c01e8443352800007b1765afb,
      0x9e6a2000011cdc2048f459e4b97d3dfb44285f2d3c985fb024ad4b000002005d31ea135a144a3a55b723,
      0xd63d3c2fda4056175350b9d8a83e4640e2ea77b00000a2b1d5f4b51ab7c074efe9d8f17de19dffd90dd4,
      0xd6e9c82515fca87079253bb00000211fd20e6e9cf7c9b26e5093ebfdcbee98d426fc30506800003c7583,
      0x385b50b282c0097f6731c32b03c9a55fbeedfe5a9e675625ef95299e3260a0197f3d3bfb8d4ac461047e,
      0x5ae62aa1ca8cea2e3916affd1d6afd570701fe180a000005b4ddb82a4f991d1d4486c47d6e43f0e3e2e8,
      0xb871c27b7a15ed76e3e653c744e000010091c69acae22260ab9f40507ce07c21e70079e9c39c00000207,
      0x41b7fdf9e2a000004004f9c3d7958caf8c396f212968ce97fe7b7abfd5142000007fe8734287f6f6e0b3,
      0x0fd79dc0f24b61682ff82131ec39a2eb6cf49771bcbca00000209cd638d55bab92e3a9044712a6ecfc5e,
      0xace81c58b42f2acc950631da35d5b400000a1f60f5bd34bfdb921180806e26eb0a06c3430cec47600000,
      0x25843da0033a78b0cc01e0f5de1a2b4717baaf90c5d153788a706f7ecbd4fae2000003fbc2461a857e37,
      0x00007bd0c80fdebb7424d77cdf55adc01ae52a0b880cc2156d4000fec301fdd25c68bcc844cbd35dcab5,
      0x6022c5263856e7d73bab59b5264d6826a000004a1d96e4ed7af75c09b5a6cdb679a90725b61d4b5e5945,
      0xe8f0760e5ddefe98be00000ffe57be243bea2d2ab99ed8342e9f6addccf55f24673000001fdd151e9127,
      0xfc000003ff4756ec29b65c5649c6d13cabfefcde75674554420e00000800d1ada40cb2e11dea21a444dd,
      0x58e49032d1731862324821755bb33a8714ae000001fded8acdbd904ea4e069c269750f9900ba0227422d,
      0x38fa36a248a6a23e5c4f8000007f7848c350afc6f59d038b1685e55992a0c63b46bab680000104fc61b1,
      0x68ab7a3fe020ab07cb04ab3259caffe75f879bb4ffe727aa39bcf8e000004fd75317d5eee91b73810024,
      0xf13c038b347941181543f8524125f51f31b6873f6a0010133c36368213866c6a525c4679503adc4a363d,
      0xdf7d92fbab3f3de78f9b5d08ec0003fd21bbba04dc15b98e81618fb597a785831ada98a91f4800082971,
      0x00000000000000000000000000000000000000000000000000000000000000024b8afb813637dab907ed]
  | 11 => words [
      0x11b57fe289990d598c4358b0a6ee8fc00045f1e9467b3265300d7a51da847ab894b9e449e37641120000,
      0xe22856a314f5aba4000ed861d754a23bc2079bc4e339be1d0671638ee0263ab030002221aab11094dcab,
      0x00052eade32f062934aa13d01162172bbfcd9c7587ffe0312000069192cba57b91322b0156566a5b459e,
      0x4848f0a1807c3122880cbc40e761d36d6a00023539bfcd047e29ddfa1e1ff0df5d5d89c9d82a49378cbc,
      0x07a6fbcc426bae1e900000810e96dda24041104a4ffb86b46c2acd3a4be05c16a9630000fdc9b77cf5d8,
      0x6000002a7bb93b8d70d33bef3888e3efb8dcdb8b5ca428249d2b699ed1189d1da22a9de1a7e20eec4e89,
      0x4b81534fefb2a63a2fe7425d0fbfb8f0ce0a00000d0e21ea7137de791e85e8912a455db11494ecb3ceff,
      0x0593f52e92e4ad76ddcfe0000400b28155153c69402e4809a3a71aa3508c01e8443352800007b1765afb,
      0x9e6a2000011cdc2048f459e4b97d3dfb44285f2d3c985fb024ad4b000002005d31ea135a144a3a55b723,
      0xd63d3c2fda4056175350b9d8a83e4640e2ea77b00000a2b1d5f4b51ab7c074efe9d8f17de19dffd90dd4,
      0xd6e9c82515fca87079253bb00000211fd20e6e9cf7c9b26e5093ebfdcbee98d426fc30506800003c7583,
      0xc900c85282c0096e6daa7fd97c72b7e0ec4a8ad6f344e67b55d9500b5160a0197f3d3bfb8d4ac461047e,
      0x5ae62aa1ca8cea2e3916affd1d6afd570701fe180a000005b4e01c2c34d6acf7faff2784524acf0e4c9f,
      0xb871c27b7a15ed76e3e653c744e000010091c69acae22260ab9f40507ce07c21e70079e9c39c00000207,
      0x41b7fdf9e2a000004004f9c3d7958caf8c396f212968ce97fe7b7abfd5142000007fe8734287f6f6e0b3,
      0x0fd79dc0f24b61682ff82131ec39a2eb6cf49771bcbca00000209cd638d55bab92e3a9044712a6ecfc5e,
      0xace81c58b42f2acc950631da35d5b400000a1f60f5bd34bfdb921180806e26eb0a06c3430cec47600000,
      0x960c1c9e259fe400cc01e0f5de1a2b4717baaf90c5d153788a706f7ecbd4fae2000003fbc2461a857e37,
      0x00007bd17289111c4519070404ca3850795fd81efbe51a936d4000fec35abbadb0595eb69f50fae501b5,
      0x6022c5263856e7d73bab59b5264d6826a000004a1db27535d433495f48b95cf45e9c432b340e1dfb38c5,
      0xe8f0760e5ddefe98be00000ffe57be243bea2d2ab99ed8342e9f6addccf55f24673000001fdd151e9127,
      0xfc000003ff4756ec29b65c5649c6d13cabfefcde75674554420e00000800d1ada40cb2e11dea21a444dd,
      0x58e49032d1731862324821755bb33a8714ae000001fded8acdbd904ea4e069c269750f9900ba0227422d,
      0x38fa36a248a6a23e5c4f8000007f7848c350afc6f59d038b1685e55992a0c63b46bab680000104fc61b1,
      0x482b473fe020ab07cb04ab3259caffe75f879bb4ffe727aa39bcf8e000004fd75317d5eee91b73810024,
      0x327242d9d352aebb33b1c765cd9a327b180c96776a0010144c5060cb82522140959233825e9f3c4e2883,
      0x836747b1a910d17f43070125ec0003fd1f6bb38b10e80bfd2bb4bbdb11bfebaf04dd7fdbaf4800082966,
      0x00000000000000000000000000000000000000000000000000000000000000024b8c6986bbc0666c64ce]
  | _ => 0

private def border12 : ℕ → ℕ
  | 12 => words [
      0xf955f20f34f297100ce59c364bd60fc00047cd3186f67f486f7e23d3fcab998a1a021ac93872eb120000,
      0x9f0d1d7bcfa24ba4000fcb1c8a6d6e50ffaa35212a7b3eadcc3de52edf3bda40300023339da1926c6b2b,
      0x00052421c2aeb56f22e1b99de1785daae051efbd7b9fb4d12000068eba803ab031a68c07c141f89b37f2,
      0xd5db4cc8407ad68bd295d9967d7da6ed6a000231395867df66bfa56717df45323682fe9f545b76905cbc,
      0x351f60db7f82c71b9000008113dc4e208d705fe33937eba686a021b438f5589fd5630000fde1972e8dbc,
      0x6000002a2e6eb67d5b77104160d2a16ba2fd8f9fe0e68cab636f659ed06e0cc7ef1f6047d51161d6a2d4,
      0x4b81534fefb2a63a2fe7425d0fbfb8f0ce0a00000d0e21ea7137de791e85e8912a455db11494ecb3ceff,
      0x0593f52e92e4ad76ddcfe0000400b28155153c69402e4809a3a71aa3508c01e8443352800007b1765afb,
      0x9e6a2000011cdc2048f459e4b97d3dfb44285f2d3c985fb024ad4b000002005d31ea135a144a3a55b723,
      0xd63d3c2fda4056175350b9d8a83e4640e2ea77b00000a2b1d5f4b51ab7c074efe9d8f17de19dffd90dd4,
      0xd6e9c82515fca87079253bb00000211fd20e6e9cf7c9b26e5093ebfdcbee98d426fc30506800003c7583,
      0x59a63ff282c0095e6375f465a0168e8091fc77dc4ab3ed631ccba5de2660a0197f3d3bfb8d4ac461047e,
      0x5ae62aa1ca8cea2e3916affd1d6afd570701fe180a000005b4e2802e1a143cd2b1778a8b3651ad38b657,
      0xb871c27b7a15ed76e3e653c744e000010091c69acae22260ab9f40507ce07c21e70079e9c39c00000207,
      0x41b7fdf9e2a000004004f9c3d7958caf8c396f212968ce97fe7b7abfd5142000007fe8734287f6f6e0b3,
      0x0fd79dc0f24b61682ff82131ec39a2eb6cf49771bcbca00000209cd638d55bab92e3a9044712a6ecfc5e,
      0xace81c58b42f2acc950631da35d5b400000a1f60f5bd34bfdb921180806e26eb0a06c3430cec47600000,
      0xf7a30796ca0789b0cc01e0f5de1a2b4717baaf90c5d153788a706f7ecbd4fae2000003fbc2461a857e37,
      0x00007bd21d02437d160d368b2a3ec2e0d7da86326fbd73116d4000fec2e0b3006399d029c5f7a57c9202,
      0x6022c5263856e7d73bab59b5264d6826a000004a1dce057e2d6f36b4dbcbec32438f7f30b1fef0981845,
      0xe8f0760e5ddefe98be00000ffe57be243bea2d2ab99ed8342e9f6addccf55f24673000001fdd151e9127,
      0xfc000003ff4756ec29b65c5649c6d13cabfefcde75674554420e00000800d1ada40cb2e11dea21a444dd,
      0x58e49032d1731862324821755bb33a8714ae000001fded8acdbd904ea4e069c269750f9900ba0227422d,
      0x38fa36a248a6a23e5c4f8000007f7848c350afc6f59d038b1685e55992a0c63b46bab680000104fc61b1,
      0xb149443fe020ab07cb04ab3259caffe75f879bb4ffe727aa39bcf8e000004fd75317d5eee91b73810024,
      0x73a88228722c1c5e521f96795a0e6fd6fe62a5af6a0010146508a762e7247ef68aa75139c323346ae124,
      0x2750fc67a6e26516f672a542ec0003fd1d1bad1145ba5e6bd607e8008bd851daeee0670e3f480008295a,
      0x00000000000000000000000000000000000000000000000000000000000000024b8dd78c4148f21fc1af]
  | 13 => words [
      0xb95e2dfac94d6312c33107b30ab08fc00049a990b03df8939f2723f63133beb8e1bc3bf383d53d120000,
      0x17fda0fe09e96ba40010fbb39da60cdd67dae5eae20980bffa87a40a302a29d03000246446dd621002d1,
      0x00051a0c011cc42c6dc7ecd000f7d95d5460b5c956ffcff1200006f2f15f31b7f8276e64839203985541,
      0xaf47d921c26c2c63874721332d00fb5d6a00022d472dc127816bdb9747685f666626617444a7f9e62cbc,
      0xa0b0fc13d1247530900000810a4ecdcbe23994366b7e5edf5c6d28cf14e0363839630000fdfe35a28569,
      0x60000029e06f3c807491ae22d9e0810c978de43d7537fbad47e1e19ecfd0684aa299aedcca46363ddf1d,
      0x4b81534fefb2a63a2fe7425d0fbfb8f0ce0a00000d0e21ea7137de791e85e8912a455db11494ecb3ceff,
      0x0593f52e92e4ad76ddcfe0000400b28155153c69402e4809a3a71aa3508c01e8443352800007b1765afb,
      0x9e6a2000011cdc2048f459e4b97d3dfb44285f2d3c985fb024ad4b000002005d31ea135a144a3a55b723,
      0xd63d3c2fda4056175350b9d8a83e4640e2ea77b00000a2b1d5f4b51ab7c074efe9d8f17de19dffd90dd4,
      0xd6e9c82515fca87079253bb00000211fd20e6e9cf7c9b26e5093ebfdcbee98d426fc30506800003c7583,
      0xea4bb79282c0094f26fa792e87fd68d86d762dd433520c0acf72d52dc160a0197f3d3bfb8d4ac461047e,
      0x5ae62aa1ca8cea2e3916affd1d6afd570701fe180a000005b4e4e42fff51ccad67efed921a588b63200e,
      0xb871c27b7a15ed76e3e653c744e000010091c69acae22260ab9f40507ce07c21e70079e9c39c00000207,
      0x41b7fdf9e2a000004004f9c3d7958caf8c396f212968ce97fe7b7abfd5142000007fe8734287f6f6e0b3,
      0x0fd79dc0f24b61682ff82131ec39a2eb6cf49771bcbca00000209cd638d55bab92e3a9044712a6ecfc5e,
      0xace81c58b42f2acc950631da35d5b400000a1f60f5bd34bfdb921180806e26eb0a06c3430cec47600000,
      0x77b388569f65f540cc01e0f5de1a2b4717baaf90c5d153788a706f7ecbd4fae2000003fbc2461a857e37,
      0x00007bd2c77b75dde70166124fb34d7136553445e395cb8f6d4000fec5668b7d505a07b727bf0b1b2975,
      0x6022c5263856e7d73bab59b5264d6826a000004a1de995c686ab240a6ede7b702882bb362fefc334f7c5,
      0xe8f0760e5ddefe98be00000ffe57be243bea2d2ab99ed8342e9f6addccf55f24673000001fdd151e9127,
      0xfc000003ff4756ec29b65c5649c6d13cabfefcde75674554420e00000800d1ada40cb2e11dea21a444dd,
      0x58e49032d1731862324821755bb33a8714ae000001fded8acdbd904ea4e069c269750f9900ba0227422d,
      0x38fa36a248a6a23e5c4f8000007f7848c350afc6f59d038b1685e55992a0c63b46bab680000104fc61b1,
      0x95f7313fe020ab07cb04ab3259caffe75f879bb4ffe727aa39bcf8e000004fd75317d5eee91b73810024,
      0xb4dec17711058a01708d658ce682ad32e4b8b4e76a0010131f07175f79f389aead9623544f265b752d51,
      0xcb3ab11da4b3f8aea9de495fec0003fd1acba6977a8cb0da805b142605f0b806d8e34e40cf480008294e,
      0x00000000000000000000000000000000000000000000000000000000000000024b8f4591c6d17dd31e8f]
  | 14 => words [
      0x5ef644e8fc607e77f1543f98c3860fc0004b82d691e1658580c92013e44f944ecb8068a67f4fb7120000,
      0xbe5a92f623af0ba40012684a6b5b8f9f3c3d615e0394f3dcb7878aea32f13b60300025bb59a23eacc2d2,
      0x000510ba34bee009cdec833ceac93856f751d5f4c84afc91200007d840b5f57517ce5fe30fb5eb71a448,
      0xc050ec0632fc60635805dd9dde01d3fd6a00022968341d20989819d47acc8ba062b74b7cb89a8244fcbc,
      0xc525347b67c0b7e590000080ed7d58f739f97fe9f2845e63c2b97288d21c16ef35630000fe2367385d50,
      0x600000298ba5998b8df3576b00f065e29052ebe74fb1230453f0dd9ecf41d960eb1fde2d23473cf6bc7c,
      0x4b81534fefb2a63a2fe7425d0fbfb8f0ce0a00000d0e21ea7137de791e85e8912a455db11494ecb3ceff,
      0x0593f52e92e4ad76ddcfe0000400b28155153c69402e4809a3a71aa3508c01e8443352800007b1765afb,
      0x9e6a2000011cdc2048f459e4b97d3dfb44285f2d3c985fb024ad4b000002005d31ea135a144a3a55b723,
      0xd63d3c2fda4056175350b9d8a83e4640e2ea77b00000a2b1d5f4b51ab7c074efe9d8f17de19dffd90dd4,
      0xd6e9c82515fca87079253bb00000211fd20e6e9cf7c9b26e5093ebfdcbee98d426fc30506800003c7583,
      0x7af12f3282c00940969e66934d6f86823c2a15283bbce39ff8d588113260a0197f3d3bfb8d4ac461047e,
      0x5ae62aa1ca8cea2e3916affd1d6afd570701fe180a000005b4e74831e48f5c881e685098fe5f698d89c6,
      0xb871c27b7a15ed76e3e653c744e000010091c69acae22260ab9f40507ce07c21e70079e9c39c00000207,
      0x41b7fdf9e2a000004004f9c3d7958caf8c396f212968ce97fe7b7abfd5142000007fe8734287f6f6e0b3,
      0x0fd79dc0f24b61682ff82131ec39a2eb6cf49771bcbca00000209cd638d55bab92e3a9044712a6ecfc5e,
      0xace81c58b42f2acc950631da35d5b400000a1f60f5bd34bfdb921180806e26eb0a06c3430cec47600000,
      0x43a828aa54afb230cc01e0f5de1a2b4717baaf90c5d153788a706f7ecbd4fae2000003fbc2461a857e37,
      0x00007bd371f4a83eb7f595997527d80194cfe259576e240d6d4000fecebeecd750c9fbf433a663b775e5,
      0x6022c5263856e7d73bab59b5264d6826a000004a1e05260edfe7116001f10aae0d75f73bade095d1d745,
      0xe8f0760e5ddefe98be00000ffe57be243bea2d2ab99ed8342e9f6addccf55f24673000001fdd151e9127,
      0xfc000003ff4756ec29b65c5649c6d13cabfefcde75674554420e00000800d1ada40cb2e11dea21a444dd,
      0x58e49032d1731862324821755bb33a8714ae000001fded8acdbd904ea4e069c269750f9900ba0227422d,
      0x38fa36a248a6a23e5c4f8000007f7848c350afc6f59d038b1685e55992a0c63b46bab680000104fc61b1,
      0xe826ce3fe020ab07cb04ab3259caffe75f879bb4ffe727aa39bcf8e000004fd75317d5eee91b73810024,
      0xf61500c5afdef7a48efb34a072f6ea8ecb0ec41f6a00101012f3bdd872b5458b7a592d86d4084841da39,
      0x6f2465d3a2858c465d49ed7cec0003fd187ba01daf5f03492aae404b80091e32c2e635735f4800082942,
      0x00000000000000000000000000000000000000000000000000000000000000024b90b3974c5a09867b70]
  | 15 => words [
      0xf746481d83e2f655d97de859565e8fc0004d54d2fb708d5cd624bd888231c455b6e6c1bfe494d9120000,
      0x0384a5307cd72ba400140f044deb0854be755ab688ce078d29768498479120f030002740892de76fca63,
      0x00050879f3dab6affbdf52bb19d528aba47d379b7dac05b120000958b1d1f0c9c3b4ee4ed81d10462bc8,
      0xf4b8dbcdbed7a044f6b7595d7896340d6a000225a15fc00e76adf968801d1604a2a555ecbfbdbeb8ccbc,
      0x1d45711873c78ec290000080b8f6ebf5900cf5a3d9ff68388eac8edf63241cd429630000fe55004f95e3,
      0x600000292967f9e8683a9635317afd871f5b72121dc70506510a599ecec489c5f73842c57bdb26d5f409,
      0x4b81534fefb2a63a2fe7425d0fbfb8f0ce0a00000d0e21ea7137de791e85e8912a455db11494ecb3ceff,
      0x0593f52e92e4ad76ddcfe0000400b28155153c69402e4809a3a71aa3508c01e8443352800007b1765afb,
      0x9e6a2000011cdc2048f459e4b97d3dfb44285f2d3c985fb024ad4b000002005d31ea135a144a3a55b723,
      0xd63d3c2fda4056175350b9d8a83e4640e2ea77b00000a2b1d5f4b51ab7c074efe9d8f17de19dffd90dd4,
      0xd6e9c82515fca87079253bb00000211fd20e6e9cf7c9b26e5093ebfdcbee98d426fc30506800003c7583,
      0x0b96a6d282c0093290c814f309b52717bb8a9641f292155023fa689f8960a0197f3d3bfb8d4ac461047e,
      0x5ae62aa1ca8cea2e3916affd1d6afd570701fe180a000005b4e9ac33c9ccec62d4e0b39fe26647b7f37e,
      0xb871c27b7a15ed76e3e653c744e000010091c69acae22260ab9f40507ce07c21e70079e9c39c00000207,
      0x41b7fdf9e2a000004004f9c3d7958caf8c396f212968ce97fe7b7abfd5142000007fe8734287f6f6e0b3,
      0x0fd79dc0f24b61682ff82131ec39a2eb6cf49771bcbca00000209cd638d55bab92e3a9044712a6ecfc5e,
      0xace81c58b42f2acc950631da35d5b400000a1f60f5bd34bfdb921180806e26eb0a06c3430cec47600000,
      0x88eb725e98d94c00cc01e0f5de1a2b4717baaf90c5d153788a706f7ecbd4fae2000003fbc2461a857e37,
      0x00007bd41c6dda9f88e9c5209a9c6291f34a906ccb467c8b6d4000fee2bc7ec13f19a37658ace748252a,
      0x6022c5263856e7d73bab59b5264d6826a000004a1e20b6573922feb5950399ebf26933412bd1686eb6c5,
      0xe8f0760e5ddefe98be00000ffe57be243bea2d2ab99ed8342e9f6addccf55f24673000001fdd151e9127,
      0xfc000003ff4756ec29b65c5649c6d13cabfefcde75674554420e00000800d1ada40cb2e11dea21a444dd,
      0x58e49032d1731862324821755bb33a8714ae000001fded8acdbd904ea4e069c269750f9900ba0227422d,
      0x38fa36a248a6a23e5c4f8000007f7848c350afc6f59d038b1685e55992a0c63b46bab680000104fc61b1,
      0x99c9db3fe020ab07cb04ab3259caffe75f879bb4ffe727aa39bcf8e000004fd75317d5eee91b73810024,
      0x374b40144eb86547ad6903b3ff6b27eab164d3576a00100ad976a7e5095fb6af6ceaf386232891a5b50d,
      0x130e1a89a0571fde10b59199ec0003fd162b99a3e43155b7d5016c70fa21845eace91ca5ef4800082937,
      0x00000000000000000000000000000000000000000000000000000000000000024b92219cd1e29539d851]
  | 16 => words [
      0x8f7648dc158bd7c2bddca666a3420fc0004f1b55bc7b375860faa1af770cf8d78387681d6d5723120000,
      0x58dc89797545cba40015ee049fb188bc302685306b652b5a768d7bddce09ec80300028fb88be1b8638bc,
      0x00050198d4b5f5c7b03031210904586f373ac219254db65120000b8e4e008e982ef4a7734f36d234f27d,
      0x3841fed092aa19c21540def8e4d41ecd6a000221f7a4ee34e617139d256b4ab79c6019f8699c5e4d9cbc,
      0x23db18f125a8f94f90000080684a8319dfd0c80a2da4fa62956e0dd0ba7369f675630000fe96d547af95,
      0x60000028b215aa5a01a97ccb9c3f3b76e0ef81a9cbdd3b40489c559ece5aa334f56931326fc8a4b03eda,
      0x4b81534fefb2a63a2fe7425d0fbfb8f0ce0a00000d0e21ea7137de791e85e8912a455db11494ecb3ceff,
      0x0593f52e92e4ad76ddcfe0000400b28155153c69402e4809a3a71aa3508c01e8443352800007b1765afb,
      0x9e6a2000011cdc2048f459e4b97d3dfb44285f2d3c985fb024ad4b000002005d31ea135a144a3a55b723,
      0xd63d3c2fda4056175350b9d8a83e4640e2ea77b00000a2b1d5f4b51ab7c074efe9d8f17de19dffd90dd4,
      0xd6e9c82515fca87079253bb00000211fd20e6e9cf7c9b26e5093ebfdcbee98d426fc30506800003c7583,
      0x9c3c1e7282c00924f3dddcacd6168a32a90a198ae66f4248dbe820efd660a0197f3d3bfb8d4ac461047e,
      0x5ae62aa1ca8cea2e3916affd1d6afd570701fe180a000005b4ec1035af0a7c3d8b5916a6c66d25e25d35,
      0xb871c27b7a15ed76e3e653c744e000010091c69acae22260ab9f40507ce07c21e70079e9c39c00000207,
      0x41b7fdf9e2a000004004f9c3d7958caf8c396f212968ce97fe7b7abfd5142000007fe8734287f6f6e0b3,
      0x0fd79dc0f24b61682ff82131ec39a2eb6cf49771bcbca00000209cd638d55bab92e3a9044712a6ecfc5e,
      0xace81c58b42f2acc950631da35d5b400000a1f60f5bd34bfdb921180806e26eb0a06c3430cec47600000,
      0x74e7ef401ad74e30cc01e0f5de1a2b4717baaf90c5d153788a706f7ecbd4fae2000003fbc2461a857e37,
      0x00007bd4c6e70d0059ddf4a7c010ed2251c53e803f1ed5096d4000ff0531e8edf578f4d305d1cdc3e51d,
      0x6022c5263856e7d73bab59b5264d6826a000004a1e3c469f925eec0b28162929d75c6f46a9c23b0b9645,
      0xe8f0760e5ddefe98be00000ffe57be243bea2d2ab99ed8342e9f6addccf55f24673000001fdd151e9127,
      0xfc000003ff4756ec29b65c5649c6d13cabfefcde75674554420e00000800d1ada40cb2e11dea21a444dd,
      0x58e49032d1731862324821755bb33a8714ae000001fded8acdbd904ea4e069c269750f9900ba0227422d,
      0x38fa36a248a6a23e5c4f8000007f7848c350afc6f59d038b1685e55992a0c63b46bab680000104fc61b1,
      0x9cd2183fe020ab07cb04ab3259caffe75f879bb4ffe727aa39bcf8e000004fd75317d5eee91b73810024,
      0x78817f62ed91d2eacbd6d2c78bdf654697bae28f6a0010030b37e29c75e8e13d0145f9070de6ce758afc,
      0xb6f7cf3f9e28b375c42135b6ec0003fd13db932a1903a8267f5498967439ea8a96ec03d87f480008292b,
      0x00000000000000000000000000000000000000000000000000000000000000024b938fa2576b20ed3531]
  | _ => 0

private def border (k : ℕ) : Table := borderControls 199 <|
  if k < 6 then border0 k else
  if k < 12 then border6 k else
  border12 k

private def controls := assemble 1988138416139816000000000000000 border

private def facX0 : ℕ → ℕ
  | 0 => words [
      0x8000231acb2880000bc867757ffffb94979480000cbddb277fffc6a8c5998000166fbbd180005421db84,
      0x8000139a5c9380002586c6a77ffff984b9ea80001c3f8a867fff83b88faf7fff801b6fbd800000bf1297,
      0x800002ae8cc88000012578097fffe1ed7f37800012c17eef80017484061e7fff923e237d8000b9b540ad,
      0x7fffe76ec1eb80004b2035367fffdff3fea7800008926c477ffff6daf0847fffd66e19d3800027f4e67c,
      0x7fff5fba485d800003d4bbef7ffffc8f3ab280002224db0c80002c9484b77ffdee58ab1d80016f60ab40,
      0x800059e452ba8000ef82d0f6800044ce3ecd8000538ee07e7ffffedbec1880001d25b01180000f8f398f,
      0x7ffff82b280a7ffff24310077fffedd0c0b980001e16842c7fffe5b45e0d7fffc329b7ba80032be9a95a,
      0x8000267ed3997fff97fe00e37fff96c90d7a8000882bd4a07ffff816360e8000058320a97ffffd1ef8fb,
      0x80006b281dd680011b62eeae7fff89f8b7bd7ffff8048ca580001a8f3a74800062cc7db680007a99c28d,
      0x7fffe2942272800009e8cd0b7fffbefd3ae07ffffafaa7a180003e16929680006ffde8fd7fffe1bcc2dc,
      0x80000e5d0a6f7fffed76c0268000d22f102c7fffc27acd157fffbba4aa388000561c1931800179ed7343,
      0x7fffd702c40c8000c4bd86fb80001319e4fa800017f09a5f7fffba67d9d78000035218b57fffe02849b7,
      0x7ffffed022b97ffffcb4757a7ffffcaf068c7fffcd0ad8cf80002b10bac980001c329437800163db562f,
      0x800045ae16a7800028036df87fff705ea62b7fffea1ba1277fffee679a8a80003e568e9a7ffffd15c59e,
      0x7ffee58bff5f80000371cea180000450a0be8000075d589580003d15e666800009f50616800169211726,
      0x800014ef60517fff65d9911c7fff8d385601800012fcd9717ffff512ecfb80011b76dc938000326530d3,
      0x7fff5e13a9d680001ebbf4d27fff6f5b4a308000209a33527fff8e2c9902800165e26e878001db97d958,
      0x80001ec934ef80000d8946b27fffcb90b01680001fb27db080005d373d267fff461ce08080006d53456b,
      0x80005a3d4cbc80000fce6bbc7fffae8d435b800051ec6ee17fffe88a84b580004574a104800189d8898d,
      0x800128938ff98000adba50da7fffe237e5c77fffec1187a88000a85f22517ffffd28f821800002bad106,
      0x80000a874a7b80000e87af777fffd900e73480000170408c7fffb4eb851d800012fa42747fffde608988,
      0x7ffffd7c20fc7fffdf771ea280001968b8c0800010de3d378000d32f5c7d7fffe89a189c80007591b52e,
      0x7fffa95e03077ffff42b9b017ffff767636b800023f10f137fffff160e8d7ffffd41059580000b6d40cd,
      0x7ffffaf664e57ffffc7434de8000253eda01800005b581128000d62dc3ca800029d7a27380001782f0a9,
      0x000000000000000000000000000000000000000000000000000000000000000000000000800009cdf0fd]
  | 1 => words [
      0x7ff136d88d627ffceea42a767ff8a42e04a77ffcfa28a4628019fa8cbf81800033c0a5ad7fdd2cc2b046,
      0x7ff942a668ac7ff3737c4fc58002442fde6d7ff613a58a808026d3df40b98032d961262b8000759d639d,
      0x7ffdbc93125f80022f7dd2f7800b9b813c357ff3852134ee7fb9753db72f80210f3cd0fb7fd095e22a1f,
      0x8015bc163b6e7ff0e192d23a8004e87c8dc97ffea3fb97778000da5612618009406e97187ff65b276fdf,
      0x80246d8dcd6e8000c032cfbd7ffd331f22b67ff789da8ab28005b52b10d5806a59b64d8c7fa65cdf1ef7,
      0x7ffb6c09681d7fc56d8d15d87ff1778a49fc7ff1890f1f8780001c433efd7ffb712ed07580023abd74a2,
      0x7ffe1897feef7ffd7d5d7660800368a8b4ad7ffcc0e31d6280083af3ff93800268bb13fe7f529fb16477,
      0x7ff046e4577280328fa832d980218f19277e7fc67438a703800335c6fd7a7ffe86f847928000d96aed61,
      0x7fe52128df357fa3608997b9803dbd32e15f8005b62a7ee67feb29a8aa1c7fd2e7d255547fcfb5c95678,
      0x7ffadb8eccbc7ff98ed0a6118019bc4a365a8007c4c18d857fe5b63834fd7fe60b5eb4b280056d134f31,
      0x7ffb34482d838005685cb00d7fb91b28086580176cafc0f5801ba712f43e7fde0ae52fe07f5047f78c8f,
      0x8011d7f361c27fb4762f38c37ff8ac03579a7ffafe90dfd8801bd13d21b27fface7a7575800961b1e603,
      0x8001e74b07758000cb0062608002689b89198012a20b20d67ff5e1abfcb97ff45a1062fa7f55c9f02c0b,
      0x7fe57270ffe17fefe4374c3c803156bb4dff80082993779a8002b95ae8197fea3c3c6cf8800320c8156c,
      0x807e4fda51d07ffeaccaecf27ffe14f8b9c77ffd2a7011fd7fe70aa6cb3a7ff5feabdb607f5613921f10,
      0x7ff3c77b4c958042bda8049e802dd2154298802058a8b95b8005879ba3c87f8f2b607bd37fde1f294633,
      0x80282c9513eb7ff8ff2df43e802fc32a43c87ff652ec015b8026e057e9137f91450fcbc97f3c5a70429f,
      0x7ff918d16a0a7ffb4cca615c800d8a651ee27ff14727d2177fee21d19eb2801dca4035ef7fe997df7ca7,
      0x7fdd48cb4a9b7ff68fefd4628026c508dd7c7ff33f28f48680035f68699e7ff2cad687497f82a68d4208,
      0x7fa119025bb67fb794a33fca800a8a15ca1e800a1b5f4c6e7faddc788ac58009cb1720ce7ffe17f6a412,
      0x7ffbc8b4d7cd7ffcdfc48504801037e2ca937ffd1dd147d78019c3e844377ff9bfc93a6580095f2008fe,
      0x80012a31a279800bb8ff47107ff9f557269b7ff90cb5de027f9af6fa562b800a497a57497fd30e85eba5,
      0x801d8d8076da8004a182c1da8001639f51937ff334e1984e8001a37ed937800187adfe677ffa6809fb1d,
      0x80025efa1abc8002649241697ff0e0dc24fe7ffa050ab11d7f9b24575d867ff0218123ed7ff682052ae7,
      0x0000000000000000000000000000000000000000000000000000000000000000000000007ffc1422df15]
  | 2 => words [
      0x80c15c7fba7180120626c79d810badb0264c801f6a0fc6f47eb4fe1187247fc429de4275820ae1a122c5,
      0x8083006913e1807cc20389f77fee4f597d68806b7cfc6e787ecae07011677d66065203367ff16ce828a2,
      0x80248daac3367fdeb2d1ba727f7b552bc957808db3fd21bc813ad37e842c7f17fb96513d81a02bb35023,
      0x7f668db320f980a8112f04167ffe5be16ef780044cd010658009c43125887fb8f375c300801fe0ca7c10,
      0x7ea2c6fc78007fe71bae228c802e34c8a1f280416c9673d77f9e290f66b97d28e98b022c83abbd801166,
      0x80560d8a99ad824dc96ac51380aeffca414280589c67bd45800d6276f0a5801a4de038d57fcc039efe76,
      0x801af545070b80008c36f3ec7fdf94527f188015a9b39a6e7fa6d063abd97ff2f606ee1586fbfb3a7406,
      0x80d1b9be29d07d296baba95a7e99dd44edbe82edcb2853647fe538ed57df800db253f48b7ff85e59b843,
      0x80a188e5755c833b50bbc7577c77df6183897f846e114c5581a4c0aacb04827ecb86573f82dc191320cd,
      0x815c30a1eac5807f20469c697ea8c38120357f32ea57ec7e816b26911c60807f0b3da35f7ffea993938e,
      0x8032e538972c7fccc65499d082ac8cb566f27ed955a454707ea1e9d63f93819b2f81f1c08a56b9efee27,
      0x7f0744b066ae8382c5765dd6805c65c1caaa7ff4f57618c17e9724e8ae32807de97960c87faaf3460f64,
      0x7fdc015806f47ff862128f407fd7f249fe047f20406969298012621f2d8f809c3dbbe4d68a4b3e0453a3,
      0x8132442d673a80cad632e39f7dfef2aebb6b7f9acb21bfb08003b0b7651580dd53a90b757fc4c338440d,
      0x78b69a83af528003c58dad6b801fe4b1ec0d801b69d11baa814eb6ee879380bc463d11a48a15a55f97a8,
      0x80d0da3785147c6dea88ba207db779d2d0ba7bc9658fe7037f9f6bc558d0858b1754309c82a0d19b3ba9,
      0x7f04f733a0ab8003a05f57267e32660268018049c466d68b7e6ea60be1fd834f82ac82108a2b6b20b17a,
      0x805057fbb025802be24392ee7fae97e32cbf80cb5fb9c80a8050b16b76037fcf90b6f24b8053e501e89a,
      0x81a6641351bc80a8f6006b2a7daa37cbda517ff5d3fe177d8008eded63c2801dcff271be8494b81ee789,
      0x832fac9946b183cf3b8154727f90e5d4dc817f596022dccc850a097323537efd82c51da38026741f0206,
      0x803589adaae07ffb84889ca27f2b3270538780492a4591217efd96d6090d8039d95427107fcbb05406cd,
      0x7ff14996035e7f74ef156a62800b3d8cea00805d7485ca72861c2ea564277f6fcee07586821643b54596,
      0x7ecce57f0bf37fc6706ba4ff8003571210898082f78ba8597fdec002da677fe920f7d6a980572fa1bc3a,
      0x7fdcf74cc0057fce5ca0d74380c9e792d4968070d868524785fc91f3ffca80b6f382f9848077e2e87d69,
      0x000000000000000000000000000000000000000000000000000000000000000000000000802e12caaa4d]
  | 3 => words [
      0x7d372f4c0cb680001188c206791004e68c8a802f7d90d8268484ae5c4df38194186076dd76a6a8a85399,
      0x7d342210aacd7eec17787853800140dce3827edd2e555dab80c878a84b818a18b7578c578050751e9dee,
      0x7f8b86d5480180557a7c64a381fe16afbfd07e79547b953c7f6184e1d72f81108c978b8a7b253bca4138,
      0x8126057eadc37d3dbb54274e7fd8a5a3871c7fef4647ce867fd080e2ee9e80615f7cbbce806a0b7330f6,
      0x84b5287d5fb0807e24586fab7f4dd163d3a87f5f3560e52f818f123e5d2985b54e7e23e67287c83118da,
      0x7ea4660e889c77a64856e6287d3c4c9de4437f8b0466f5a87f9e0610140c7fe6820e76c981060c35507c,
      0x7f96d6e89e1d803d3e250e2f80629684a9c87fe44a4efe2f81579b82e7978006827db6f365dbcac4838b,
      0x7cd25ef958748ab4df8986f184a1fb9b0c0575049694008a806983bcb6d47fcf274f97ae8022f4fb66ba,
      0x7f83c46eda127aba0c44f9d68d4953b7d0b68305c1072f66778a5d0416bd76b4e4379b1470ce11a43cbf,
      0x7601788deda77d4e38e2b4b9855e4b5418ea85000ac72e727a2ac26626bd80081b1b61aa7f7a5fb1665d,
      0x7f76f12aa5058077cc2720f37a82a554277b847fffb7402884cd5a76d5817aba9ae7780652a217bf07ac,
      0x83e1257055d474803ccce0eb7eb4dab94bd5818306cea37a8528dfc4c38a7d26fb3d85b580a5e8c3ea81,
      0x809afc5cdfde801ada18ffec80a64dfcae4a831a7209d6d481aa5039a4667d97ec4149d651c4ddd78f54,
      0x7c6c0919a4137d3af6099c6585b0f616304581667a5e258e7fbfd83b4ccb7e11f60f021f80e7d48f24c8,
      0x9fa62fe5938d804b72e99af47f5ffbce1da97fd9934145e77af9e2c983827d165389d3d653a8f2cfb37c,
      0x7c357aa10b748df5cd963565887a0bbd30069b72be319b0881ecdf46a1f26c05961c963671c35e6f93e8,
      0x8099060bc9fd813054cd4f2b83eafd4a14c17fd15cd8135d840d3bcbc58f7f156174df2a58788c1882fa,
      0x7e28eb2287007fc55299e5447ff4776ea6d97d2822920a417f6ee8e4bfca7f3b49461fbd8077e389a590,
      0x7a6172c457c27cbae62743c28a717755630b813f5be089387f90809098fd80b5632f2be3760dcce8357f,
      0x7bfddd8434e1712d92074530811ff4d22f93831efe778686692303bd0d0c8614c30ed8667f2d0e512241,
      0x7f3fa87d605f80dd9775ee3e830f9a1f4a5d7e51929b7175825572d3d2287f974e98580c7f777e03aca1,
      0x802a0b2ac46781e9975273cb80fcf457b8bc7e8e63def9ff648e65f0d7608241700176b9792ca19b3b3f,
      0x8368a5f098d680cb51743dfe7fd9ad502b5f7ed96559b47d80863e3adeb3805519fcb0a27e7a80b56086,
      0x80931a8fbae0811b1d3fc0297cf9bc503dea7e3fb89f183a65adbf1f7dc97ddc5a7699f27e5b9210c230,
      0x0000000000000000000000000000000000000000000000000000000000000000000000007f78175d195f]
  | 4 => words [
      0x83da10ee37407fc8f2b5f89d8de750bb18637d71b0af8abb7b845f77eaa77d1525fb78669084eddaea4b,
      0x85b3ffd9cc027fe36433c6a6808f08ac57da809b7ba4a6018563883658b5712b980c21c67f54aa828c5e,
      0x806ed664c4747fc0945a2b8a7cebf1d425d6816dd8df94e17f060c9e55f0817c654a56848683dc252cdb,
      0x7fab1d13328184d1c6cb74787fa96cdecba2805022cf86ee7ffb894372118086853426de7e82f712c050,
      0x79269161631d7f2089f39eca80f3c656f3848069be92429a7d87bed433387f1c82fb2cfe945a42763264,
      0x823a8313b2678c7a6173c29b849d0e4d6a5a7f4b7aac17a780e5c0180a047fa5e50bf57b7e0bca25c685,
      0x808d6bce75197f2be66dded37f8774dfaa887feffdd4d3557df7ed662bcf7ff1f486cf9ea796ace83f0a,
      0x84b1670a723b72883e7814c678f61edb8cdb8fae148715cf7f5eac80b2d88046546b9dae7fc50dbf01b4,
      0x803d7f8e66d77b6fd57426e76f55a724b4a6798eeaf3b06e8e170bdf6c838aebba419876a002536ccf18,
      0x952fdb08d66f8518dfac5a4f77c638bf943175c9d20cac8788fff239192e803136ab2685805285604cc4,
      0x80587b19d21e7fda2429db287f70c49ab9e378f05952c9777a2ddc66d0f885bf2ddae2ddc90a25fd14a5,
      0x7a6be91ef3848cc3a34a7af481a52789c8607bcd9ca70b2c796889b1165385704c839ac08026a2b4333d,
      0x7f2fd703309f7fd306b2ca5c7f1ea2f039bf7beaa9454e357acf5cbc0c79838921639655cbd466dc311c,
      0x8303c4a01d008352109be0607a1e1d2f7b707e376b348ad77fa625de03878016fab728fb7f4a9d67c35c,
      0x4d4f64d786ac7ee904291e818125ba2d050f7fb18cd9721f86a5921739b3826493235eaec7078abe5cd5,
      0x863d4fa029866c24139f61c67453c6ab7a7947e5e607b6d57c7f54dd37829a0adbf41bd89ac18871be46,
      0x8237fb26fb8d7d71017f1b1d7f8789b59f257ebcde65021d7d939f937ebb6c98a0572257b8a9234e7382,
      0x8415e46185427f6c3c91662b815edc39754683025308951981fe2705f3507f8e3f216a337f328c2e6c79,
      0x8692c12946e485babf21160d6ef6f6b7a7647ef1e3bcb1a68046a0030d9a7efe6023c1fa824bcbc4a5d4,
      0x775fdcdb097e94e5108132df7f5e960d39c37a87678490bca5c0d4986b8473e502d2044a81952574fd8f,
      0x80f44ec2a7227d90332150457c125191c85d833b74b332817f647e027ecb7fca1e75e76f82fef8533624,
      0x7fecb0377cb77d7f9e9b7b977ceb691b45e68220937250f0ad05b071fb867cc0ecf228ec878f0fd63db0,
      0x7c79489cb84b7eff3da2fac77fc4db9b9d4480129d68a5087f92b751bdaa7fa0fe6b5c7e8275ebcff301,
      0x7f20de2f57097dcdcb436cad84019d6636d18174773e796caa292de573b681ce85ed348281fa43dd6a46,
      0x000000000000000000000000000000000000000000000000000000000000000000000000806c38f85b3b]
  | 5 => words [
      0x7dcd71a1dd47804539cb992e7645f3b6fa8081f570d36bec7fe795a00d5c8185948d045573e08935f4d4,
      0x7b1f234e3be781c3ec7145467f2178471c43809e237bf50479152981ae7f88bfb14ed02280a90794f097,
      0x7ff4cb7ce8ad8001914b509981f50cd1506c7fae844f11ac7fded5a40ae07d04010eb8fa7bc68c903fd3,
      0x7f525ae6b7f57c6708d9e8f681128057520f7f89f3f3ae80806c335849227f32d22a7df4815f237e9505,
      0x84664afee9c080959f0447cf7f8739b29e4a80127e95446981a65723050c7b862e1e5397730ae838e93d,
      0x7e866062613b77fe906167957cbec8e72df281640c44cd4d7f35ad0a0d258094d283af7c8185219c8ced,
      0x7fba60d8e9e380d7b3070064803c2366acf7802aed868b6f8150e6748357802731952bd3662066b42930,
      0x7d272d4f9eb1864103855b1a855a9329253a766af0ba4cf18075833299d87fd2b04fa6c3802d1a373516,
      0x7e4771a56a4b8a7c1b2ffa5f8804bf87b2408501156f609077e948dc45f27c49c3bc0276667f2052401c,
      0x7078a2d6a8a07c662f483d3585216bf6167f878795f2deff7a83c64bd9377d70edae182080f6087241f8,
      0x80129293d8d37fc0f1d384db85bf92d53fa984abba71a1d18281ee0909b87df4b8f771b25245fc53891c,
      0x830f6bf325587b1fc34056437f38f27e83d7836e8004c7dd8306a9f6688a7c3f941934077f3d3514ca75,
      0x805a479943a78022560564e78067fd3d4cc7820fc5e0cbd88449901bcb7e7defe2730d864fd9f90cc9c0,
      0x7fd60cc14b627e9be850e19982e3db5abd9180de62b0786c816e54d8efed81ce222797077f96b8bf9233,
      0x9f93788718fc810a57238a227f32c72ae14280856bd4486e7d18a384eba7812e94022ba3540f5f91eddb,
      0x7c116eacd27a8b05119766c88660282e4a5aa904ec5ec5498264088c93ba730b94e332896d4ec80f8666,
      0x7db0e31a782f80d0c74efdf47cf3b6e7129d81ae97c64ea97f2e18fbbe85987439c4b4d26054eb521a25,
      0x7d2205d974e581050927692a7eeffecad1957f6e889f772b7d82f4180cd781472d3d1ae17f3fa5f80341,
      0x7d5dbb578ade7c3422db0b728abb129ee8177f2b8eb45255806ea54791ad7fa694f84f8f8600f72d303c,
      0x8e2de5d1c48f74c20bd67e7a7fb612c3a79183b615b71d6a67eff7f2ef4688dc560d40cf7edbbca58e86,
      0x7f8d13ffb6fd81fe82a00f7181d072a13a217dc3d6dae1057e8efa7ba8e580a142712dc07ce56c82b48e,
      0x7fe902f082bd81418f9aef4e828a54f0819e7ec1478012f7636843327e3181c71dddb86e7d2037b4d84b,
      0x81bbbd9d7d67807b2bf5ebe080e1a5c4cf15810e061d9f717fc662240267801a4842cc147e77fc01931c,
      0x80831a025641819e880019af7e3c8ab6061f80afa797efd765ebdb09a0e07fe5c4e3df7f7f29faa83b66,
      0x0000000000000000000000000000000000000000000000000000000000000000000000007ffce411a2ab]
  | _ => 0

private def facX6 : ℕ → ℕ
  | 6 => words [
      0x8077687f504a7fd72b25a142824ba54de759808d0dde419a810957d927667ff40f7709cf8387266f013e,
      0x81b0d77f35197ee74b9790c780654687a0447f81837e9b35822f8c7b08747e01b0f0ee1c7fc10e5ebb4d,
      0x7fef51657c0f8004855af2347f7cb55b3e337fe6118aa38381083d48ad99815b4a588aed813f8987eac1,
      0x806c9ee3340381255f8aecce7f558b81c14180392b590ed17fb760dc544d802c6e7061c57f877c49190a,
      0x7eca3b7849127fd6cb94b1a28015a0a4d42f7fe3d57694237f86c307f19a828167d280a3836da195d7ca,
      0x80635dbb7a0e821e460d502980f256358e4a7f5c5527442c80458ecdaaa77fbd695735b47f810e33039e,
      0x800bf403b3d37fb244328e057ff45eb637d47fedb65fdceb7fa9548060567fe8ccae858386d499a1410a,
      0x80aace9cad437ed7e4ff06e47e54086a993a826e4af256b07fdf01b6c4a5800bd3c17b1c7ff3195fdce3,
      0x8125f998ae307bdf9afda97c7e5369d810327ea11fac78c5817b6d4cc97e800f85f4c88386f2130d31b0,
      0x83e36261917980e7231357567ec87f06acee7e119726d6df813b83852fa4819c54a0b4cb7f58802c0c36,
      0x7feec7b5ae10801ca4a000387d909756c6487ed01525efc47faac861dfc58029396628008a7fedabe069,
      0x7f6548f751c5808bb3fdb7b980206c14f0ac7f1c0195d14b7f8f3e22523680e4ec45bc9f804ab9612b45,
      0x7ff65a3731237ff5cfff366a7ff21ab4a5957fa502ba6a8a7eebbb1e6d0f8073ef5ac0848b2a1e9a2e87,
      0x7fa5a41f310f802c32d153527f31ba73071f7fd840f78ac37f35c108ba387f2c2cec716280622a11c0ca,
      0x78d0632993ee7fb1d50c6a7980330fdd827b7fd09d8449718042443018267ece9587277789e71afddec3,
      0x80e6d85bc82e7dbad07b226d7eb07cf56ab67587c98d7d6f7f6bb05ee7e882494dd1f81e849f8c6e2fa0,
      0x80a696c08b978055db531638816885c14b407f6c015275da80af268064ef77bf123937728678a25a01fa,
      0x807f4d47125b7f9969b5993f8028ca9ddb097fc09fd1fa5080c66e5e58ed801a74a74e79809c38302d4c,
      0x8046900d660880e70a4e03d17d8a4ae8c7b7808dd907f1af7fbc013c88558068ed9b638e7d0e5f55c0f5,
      0x7ae2d6ea5a218227f86e3b1f80357caef89a7f14efdd68b385966cdfe9a47db2928e2ca9804b3f389d67,
      0x801280623db77f7c385e67307fbb8483fe62808831dd9bf380b6b22569147fc071b383aa80f7fd19c07e,
      0x800dc67f331d7fc9021a7d557f5cb248d43180463c46aecc86a1a9a378a57fa6a90b0e58805146636c8d,
      0x7f8453d7e6617fea9bb150a77f848bcb31037f8395900af7803850b6ded38002397b1beb8058cd360c77,
      0x7fe371b8b8047f947031b8ea802a2b851c247f4af6957d6d85e07ce5df407fca4fce1df5801b54108f76,
      0x0000000000000000000000000000000000000000000000000000000000000000000000007ff47b343e51]
  | 7 => words [
      0x7ff96e2f62aa8006d7c5409c7fdc457fcc457fbd9fdbdafb7fd6ae921a2c7ff4b01dd8577fadde5bd1f4,
      0x7fd0ea4503788027d02b0f797ff3b3f8bfd0801226a2d14f7fd5e19cb8618025e36650f780066956421e,
      0x8002e99db3e980004cfbb3bc800c05e6e10d80077c2fdc637fbb896add7b7fd805caef707fdec7ee730d,
      0x7ff0bbe3b0d97fe02de59770801a2545961a7ff85eaa943a800b1291adad800119bfeb75800e315b9218,
      0x801f858bf3118003e22708a17fff384a359f80057021015e800d5b69e19d7f9c76ded4467faf0660165f,
      0x7ff4c84a0e0d7fccc09130ba7fe52fead9fc8016e7f7c4c97ff7d9109a6d800933136869800ed26d7099,
      0x80007a415a868009ad0e43b58000f9fad30280024ee72b8b80082bd40de7800472a9a4ba7f5914f65162,
      0x7ff3c7db58f08015913b1c0b8026ceacf6827fcd091c8a6a800535681ece7ffe6d33faf7800211648220,
      0x7fda06712f8d8065810b309d8024150cd171801b7a126e027fefe11ae5c5800ced9d52117f7e5b5439b9,
      0x7fbaa95d55047fef97d5b4668015df8a446f80237b63cdeb7feb82dd74a37fccae46caa08014cda21455,
      0x80019474c4ab7ffdd91b7903803a772c01bf80169e341d5e8001de770685800195a78ad57f4c46c3b8c4,
      0x8008bc6a5fa27ffda88be85c7ffe9874863a800f7d5780e48003348215f87ff0eab4f86f7ffa0ad4921f,
      0x7fffd070fbe38000e85a413b800030eccebf80039a5fca3180115686024d7ff860fd67547f3fccd3e1bd,
      0x800c8bb0a2307fff4af748038016375f8ecd800224c75bc28018aa77f0b08014e230e3d77ff2dad0796d,
      0x8078fc2a1b188006063b14927ffc65f942ba800409900fad8005381366108029b41f35e67f5ab113ae21,
      0x7ff0af7c5cbd802388d1b26b8014b406615e80c1515e2757800a1fb599d77fe3d9fac4b67fad1de58e6a,
      0x7ff1c899c7dd7fea67cfa9d97fdcbb639c37800cfe3433a27fec6359793080b761b32c197f9e9805fc76,
      0x80009dce4f968009fe1e50e88000d46b809e800bfccbfe727ff4266cf1fc7fe2cb2b6e267fee0972b723,
      0x8000cf6a1a8d7ff0496c33488029acafc57f7ff2fde789a48007048598257ff34497d47e804cd4bcaddb,
      0x8074a3dc2ad47fe28b0b13e37ffa3ecf49f58010d60ebcd57f9fd75606dc802bc24ea8137ffa7b9218f5,
      0x7fff3941a7c58008ccc0bb138002118184e67ff71cd6cf6c7fedd79fa0cf8005d76c6d437feb7a391139,
      0x7ffe862894688002238d5a0f800a37ea51bc7ffb5c53e32d7f8dcc9cab548004fc437eb57ffebbba9422,
      0x800d4fae2b9b800118c797ec800f0d23c5d2800c416617467ff8646443db7fff5181015b7ffa2b447a13,
      0x8001dc86875b8007d2ae72ca8002d1e3a5438018c75fbb2c7f9de50db44b8007796399d67fff741fd77f,
      0x00000000000000000000000000000000000000000000000000000000000000000000000080015159676e]
  | 8 => words [
      0x8000077792297fffe05cf0bd8000332a21048001a32f2c5c80009dbc4bc680004939c0408000f7c8311d,
      0x8000a2c01e587fff60910d6080002d4906757fffb904a7ae8000558ef7f57fff8d967be77fffec59deeb,
      0x7ffff57bacdc7ffff980a8dd7fffd6fa50027fffd53d84ac8001a22c21b7800084adec4e8000835b09e4,
      0x8000244a762a80004a29ef557fff90d9232d80001e2f2b247fffd1ca53147fffe9cba4817fffbbb7862c,
      0x7fff59c5841a7ffff6245edb80000154120f7fffe251e7817fffc0a7ef20800232056d6980014d1b6d4d,
      0x7ffffc0ea8488000ea176b0780005b6f2c5c7fffa4350d82800022366ac87fffdb721f6d7fffc705c201,
      0x80000c74d9097fffcd2b7efc8000030b98437ffff11692137fffdbcde2717fffe1e0d1668003472fb7a0,
      0x80001f7c8e487fffb57e43917fff9523256280009344c7b87ffffab1a1da8000017559a47ffffd53dee7,
      0x8000824d95f77ffed7dcfe987fff863e0ccf7fffba753f82800009b139ca7fffc5b8f67c800115d281e6,
      0x800098a173e0800023c07e017fffce464f677fffaf1f9a7580002a6a5fa58000ab5a87cb7fffbaccd3e5,
      0x7ffffd92c60f8000023801297fff6164b0787fffcb01a7528000031d28327ffff53d89d0800185c38062,
      0x7ffff07c72d77ffffc5838bd800001c4869d7fffdfe7d3548000034573b780001fb9e4fd80000a4dffb0,
      0x80000316cc937ffffcc6b5ad800001b996d57fffffce03057fffe3f95aa2800010bdb3928001a1e9baf6,
      0x7fffd73c20a87ffffd153b347fffaff627107ffffb43c27d7fffac3f6ee07fffc449439a80002e509815,
      0x7fff0142fdb27ffff0876dc18000089ff1347ffff566727f7fffd7db05f07fff6a82ff8680015bb3f9d6,
      0x800020e45b267fffb7c02b367fffd4752c087ffe438a9c497fffeac407658000254983828000b74ddf50,
      0x80002ceb61af800062564a198000600d04187fffde2c3e3780003940bffd7ffe1ae4596e8000b6a842a5,
      0x7fffd7b983967fffe2d105fc7ffff233bd4c7fffd273eb3a800004821a1b8000bb526a6a800031c41c4c,
      0x7ffff2484d75800022326f677fffa74b7585800017d563b27fffedf2612c800024a5a48b7fff1bed6efb,
      0x7ffec94e16c380002f2318b0800010a127a47fffd9159f7d8000d0ca5b5a7fff97a05a3e80000ce3a94d,
      0x800000d8976b7fffef40b24e800000c29d0d80001199bff08000330a15ed7ffff03df74e8000342eba85,
      0x8000044ae97e7fffffc736627fffef268aff80000a3c95798000f87d9c9e7ffff730e4637ffffdcfd6b3,
      0x7fffcfffb5677ffffe0d2ca97fffcc12f6d97fffdd85ce5c80001aef1aab80000277d85e80000c693bb7,
      0x7ffffbe3c7a07fffee32827f7fffe9acf3187fffa7789d7d8000ce724f937fffe7af58c07ffffee548fb,
      0x0000000000000000000000000000000000000000000000000000000000000000000000007ffffcb8a1e7]
  | _ => 0

private def facX (k : ℕ) : Table := rectangle 48 13 <|
  if k < 6 then facX0 k else
  facX6 k

private def facY0 : ℕ → ℕ
  | 0 => words [
      0x800218c67c5c80008a83bc8a800031c196c280008ea2dd0e7ffc0d8eb9db80002c8261d48004ac74e62c,
      0x8000abda892c8001edb16d987fff9e1622be80018051b93a7ff989c7a7e97ff8c19867717ffffc0b3fed,
      0x8000394d1b2b7fffd94512257ffe36a41988800189e12cda800efd455cd67ff9aa2d3c1f80085df0e8e0,
      0x7ffa18292c10800246a364097ffe9fe3427d800056031a687fffa511fa077ffe3fffd0b680021120c0e5,
      0x7ffa503d7d2a8000002fc7348000386b9f7280016a9ab26e7fff13e110707feaae596130800ddaf7c391,
      0x7ffe36af59f8800a7d51c9d28001c22bbcf78002c48ad45f7fffc027fcb68000da1454f47fffed319208,
      0x7ffff67a456b800175cc55e37fff67502b1a80009d9549c97ffe94fb245e7fff94d4610e801e4000bcda,
      0x80022a82e97e7ff961e76b8c7ffacc52665f800838975b327ffe902f1dd680006cb311837fff91efb680,
      0x800507fa1abb800f0c60298b7ff8023729e67fff57990b30800245a76af2800618219c198006eb51f0dd,
      0x7fff71a777e88000c3d1649d7ffc57bf452a7fff576f6f2e8003b5108140800516b0c4257ffec4d8f52b,
      0x8000bf5291827fff19a0cd55800b40d637997ffc867818ca7ffc0608c7038004f52b8a0a801788defe8a,
      0x7ffd882d9fa5800b37bf762280010c05136880011647c9317ffc0a1158d580007752f5857ffe714360df,
      0x7fffcfe0f8257fffddd870e57fffb85f989b7ffd30e9a7308001fdba76d28001a8ca93f6801675355fcb,
      0x8003f65961e28002530afba77ff839b564d37ffed457a7b57fff59e4ab2080035fdf2dc77fffb184ab75,
      0x7feedbdfbfbd80003b9992a780003f90843580006ee2f83c80038e9c297e800102d26c9b80169ce339cd,
      0x80017817a4707ff6ba80905b7ff95c6a108c7ffe64f00aad7fff4fe205fe8010720001cf8003e022c248,
      0x7ff87c87020b80016d8f18aa7ff860a14f668001a6ccaab17ff9e8aca8c380128a597770801bdb772373,
      0x80014d309ec48000bd12473f7ffd823344de8001fdd994c48003d96fac457ff8cd9db9138004b0af762e,
      0x80051f04ff69800120f868bc7ffadf1518a480032eab5e457fff1c10a8478002e72922f180147512273a,
      0x800f8ae600b1800a3d7b61537ffe5ec3773d7ffeb490a541800abe2102817fff3c711dbf8000365a3df1,
      0x80009c0cc7f98000a8bf67f67ffdb2a5337380003dc4b3477ffbf2c075a680010193949c7ffe5526279d,
      0x7fffd72744eb7ffe385af8dd80013062cf5b8000fcd73e5f800d559031db7ffe94c66c628006aa24da07,
      0x7ffb593c8b087fff52a53fa77fffa77149758001fa6844c47fffda1642d97fffceacbab28000bb4344b1,
      0x7fffaee07ea77fffbb8ed925800228df7a3080009ae1b1b6800d6be88ab180025ddc9bd680015e6df506,
      0x000000000000000000000000000000000000000000000000000000000000000000000000800092725ca7]
  | 1 => words [
      0x7fbf95e2b10d7ff695f21b1d7fc67a4b7ccf7ff4404fa9268073008df9b3800de806219a7f60356028df,
      0x7fddea759c627fd07af9820a800834756c587fd8c8d001518089cd17e8a180dad4175a3f800397834b9b,
      0x7ff3d3b90097800c45881904802e72ba3b417fca8feab7487f45dbedf20c8071bd1b60c97f5d385aa3ae,
      0x805c8dc5d5187fc8a44bac6c800a6974c29e7ffce742c5ed8000239f1f01801fdb5fff407fe4f9ab5e74,
      0x807684a5ae508007fec2b8687feff8a48b4e7fe643cdfc09802c7958b0228147045762067ec783114b30,
      0x8004745b8c207f322a2f81827fcd3e485c607fda3dae09717fff4874464b7ff52725fe44800fab3d97eb,
      0x7ffaa9e18c4d7ff008bd0049800a6b8d43607ff9e6a690e5801f256d1d947ffe7343f3d97d9b6d2f2b54,
      0x7fbb595c5c5d80e749a658ca808233b55c737f05f353b5b88014b67ff21b7ff91f55c06680063c1eada7,
      0x7facb234fd3d7eaacb10072e81202a012990801f62fd72327f8e1ecd37ed7f32733ae4177f235f8eeac9,
      0x7fbd709b55467fdd458a3d3b806fcdbcfb4480315aa019e37f8b1d61ed3a7fb515dc50c7800ae21c03b4,
      0x7fed2c7c45a08013f73b62057ef22ef6e30880631d91ecff80768e8550777f713f9ec30d7ccf2fdf9548,
      0x804feac5ecd27ec5b69ceaad7fe1023654907ff61e62005880780a502a127fe0414b31cf8022294eba03,
      0x800a663394fb8002c77254ad800c14350c3f804d36b74d0a7fe661e163bf7fcce5ebaf667cdd8350c84c,
      0x7f92c4d8677e7fbb30318a1a80c0766086a0802217c811408004501ac65f7fab2f24c42c8010fa200ff8,
      0x824443372d757ffbe34b12727ff6c74015957ff4f2b788677f9279450f287fc9d05209dd7ce6245160c2,
      0x7fc2cfb6e7ba8128bd72813a80c42878dca580f38649e21d801b50962bf47e1f00d41e3b7f4933a4761b,
      0x807e1a7c50967fefdda2e7ca80b4e68003d67fde84dc9a10809751568a9f7e7c9a5a0f8f7ca95bae5846,
      0x7fe63a01617c7fee2c2b3548802a8506c1817fbdac0d5b957fd07c152763803e069854597fc5133caadf,
      0x7f6e63dde4e47fcfcd6719cb80b66994d4de7fea16a14f338004967dba607fe0dfa949297e2cf6882836,
      0x7ea6bd4debff7ec171dd0a878029909c1a9680312703e3fb7e79b5fa975b803f40f0dfbe7ff5a2ad2ef7,
      0x7fedf26c12b77ff9969b279d8046a5e007db7fedd86fe68180637b919d007fe8a1a3b701801da76d5efa,
      0x8005139135a3803040ce69e97ff09045c2c67fe180840f4c7e23a34d19bc802e3cac53737f45441d9bf9,
      0x807311f45e4780139cd3cd2080020f8797a17fcdf38d944580095837d2ff80073a3384a47fe57dd3c377,
      0x800af4af460e800d267809fb7fbdd63be4a07fdf82b424c07e28ba4fc1367fbecb0924697fd762ba40ff,
      0x0000000000000000000000000000000000000000000000000000000000000000000000007fefaaac4f33]
  | 2 => words [
      0x81a8da6a02928010eb5ce8f78329c32486518026d5b67d587d219da6e8337f3a00cbc5b984f792c63ff2,
      0x815b7848c1e980db8a9b24667fe98ecfffbc80ce0ef0054d7e5a5828160e7a30f1a3455a7fd7ab32169a,
      0x804cf56024d57fbf029b81ed7eda5b8593a2810f7939b93a81376362d6297ea2aa07eb9a8312f36bbaf4,
      0x7eb7f9d9c2e68189b6338137800ba3e3e6288007753c687c801961ada5b57f8e769f0d098007dbc40904,
      0x7d6d57712d8a7fb8dd346c1a806989c23db1806d84297c067ee9a170cb847b4844897ac98757d4e6306b,
      0x805aca9c7a3684a91573c30181684c61d179806692f9da5c802465ee4e6380181da268c47f732bd84e03,
      0x8023233837ce8022a7ac60277fc485d3c6bd8011245dee597f36d8241427800cb3990f528ebe21b4a8e2,
      0x81d52b25751d79a450d761097d2795c75573867a6a39981f7f86f3f50d9c80283a8bfd887fd83a124314,
      0x80c1f333e1c385406a5c047b780ab62c32387e9be298b87784553e5b6135859782892d01876a3bd5f2e9,
      0x8468d79b373b815669da964a7cf3f4fd043e7dacb37a93d58347fc691fd9806d881b999b803270f2b0e6,
      0x8061c0fa84807fa378676e4b84ad6b5ee48c7d6bcf1fbc107d0cc3c83197835cad37893c98c4132f9d70,
      0x7dc67e3eef65875488f8b74e80c7a7848bc17f87581c2bb67ce765432a6c815fe6f652fa7f6f9d98bdfe,
      0x7fa87964baa57ff0a5a8c7417fa11bb444197e1eb69f8f4c7f9a7569a2a8816264808a2c98f5a515c1a7,
      0x8269ef0fae3581b4ac712d3b7c1bcb1dab6f7f279a0bb73680212f3e2dd48190d8fe786b7f7468a49bdb,
      0x6ea6f156c12b7ff1beee4ed180513804b5b4802c507bf42482f1e767ccfe81bf022b7d8b983386eac007,
      0x8205ee939f2777e9aa9a7a857af9097e36d2735cf595d4547f072ecf342e8c10d21064b6870e3eb17e0f,
      0x7ecd756c0b997fa5759011e07ccdfa37a7d480629b3a266f7d0a640f3e05842dde0c34cc96e8beea179f,
      0x80d73100f8938045b17d8c147facf73cbafc81c0066c7bc78066239ad86b804129f0b816801de9ca4981,
      0x8380edbce80c81b059f4a71f7a596f1d0eb37f78fbd77b068034714784407fd7ffe7bcff8812c7adf7ad,
      0x84deeef9b247889a8b7005a37f2d1014d1b17e5e9d2aa9ac8c497991987e7d1d69a508c78067b3e94a6e,
      0x8074842f71177fbc14ccccc97e2a859be44d80ceb94657417e29c0812ee8806123db079f7fe8506fdc14,
      0x7fe24c43d42a7ed64c55f1bd7fc48be6199180d4342f67f98ed0e38c49a57eb53456d69e845a16be9874,
      0x7dac0c02a0147f83e490f4908014aea49c8b80edb20510d77faff86d88647fcc825a837b80d31e5db734,
      0x7fadb2788a197f777e4254b981c5f8ee39c1810c6014f5798e5dfd75050a81711946986f8102822b7cfb,
      0x000000000000000000000000000000000000000000000000000000000000000000000000805cae82c862]
  | 3 => words [
      0x7c570e5ad48c802022ed811a74c8da0500f1814277f04ff3858546708ec2828f0a678c1b7213faf33262,
      0x7b866f64cd017f47b24d7ecc7fc6851883607eeadab9672c7e18b8344dbb8da604c6ad148082780f0516,
      0x7f7bb50be72b805a97fb313582c84038b7647e5063505b848081a4b9de07802c6445af5f79f943fc5bc4,
      0x81570216d8447bb0d33f1fa5800f23c073617fd2f42aab077fe15c4ac763800de259d91f80e47bcdde35,
      0x85b140771eeb80cc6bd9406a7f1488d6f4097f6fc50a8e56829370e84da984794be42cbc6ec32904294c,
      0x7eaf11a6d274755c9928aa1e7c40912b49d48041371879cb7f60fbc7ddb9803195d5316d81ad3e9af768,
      0x7fb9259d747d803559ceb56380755cf8916f800d90ce71a481dee82adb4b7fe783aa62645d51b2c8b18e,
      0x7baf9a651b908d9a0c2867028630ef959b5b715c3a072a29811ce8f797b07fa4245d33c88064f1a6073b,
      0x7fe4065bd9057e61a61c322390ef20b726fe850382f7b8f373846ce05f0c7460d8ff0a18672d22fad14d,
      0x6f4a8deda70f7bcaac4d17a3876dca2b1eba88205b465a3b77dbf9b7bc2a80592e5774847f53568c506c,
      0x7f788d4133f88063f671bdbf7c66ce2d1a7e86487ce7422d8601e29b570379b458f27a073f2b3f8920b2,
      0x85403cd0c391722f37dedfba7e5b5749adec82f94350d471869de01f27db7b86c4ac8aa5805fd92b9416,
      0x80cebb2c113f80251c2fc41580dd72df063d84022d599ca28396136ae2b27cb8a44ea0cb3d477130c7b7,
      0x7c19d40b8de47c8cb44349f186793878edb581c4bafc08447fda353f8c997e9354b98f1f8105cac1fcca,
      0xad1944b986a680afa8c659b27f0c33575646800675df6d2f7968bc65984f7ca58f17f79540bd8d1ec07e,
      0x7a819d160e0192c1619463568b2db2ed2138accc5f5bec5282eca2293cff663e4cfe72c369dd2c200ecc,
      0x7f313fbc51ad822ad6c5839b82ee7169ec1e80730c4f9f1c83eaa74be5cc88145481a0a24abe7ff71bcd,
      0x7cdb8e39d0448014abbd20ed7f3fb4ade3707c92e2061ce67ee4a8def7227f6a8b19be3f80f924b95e43,
      0x7914c9169fef7b1b1b7b9da38f08b8caaf378196b43bc2b17f7cb503b8d581264d8af18a781f72af8fb2,
      0x8113d76f59196c2475b29d3381130dbfdebc84a80ed68a205ee11890f66989c06273bf567eb51eb1d0d3,
      0x7f0a9450d13d81ba9f67c5c183ef738045797d5838e1f49181e946bb27197fcf23f1d9b97e4536f7d47e,
      0x8027b6a782d48276448a85f5821fe98874237e07e0356e445863a172b916830e446c7aef77cfeaff8b19,
      0x83e053691cba8102264df70a7febf0deff157f254c95b270809a9904576a80688e7558a87dd14dbb7572,
      0x80cc4e39c53f81c417d544107c08a4eda9537dfa3112e1ab5a72e86a25e97daae187cf887df33ac68094,
      0x0000000000000000000000000000000000000000000000000000000000000000000000007f6f0de13fb8]
  | 4 => words [
      0x83401694ced97fba612eda868d3465f3a8127cfa1ff0c2d87dad9c62e9b57d7202578d548fd7db942f47,
      0x85e96bd342467eccddc20a7180d2eb2374117fe00f189f1287706febf2fe7350aa086fcf7f41456d1c4f,
      0x803b1ab898757fe0e4df453d7d3fb1e000f080d8fad70c387f1f43008e0f8293d11ee767859bb333b581,
      0x802997e566af850cd3c3204a7f18ce34967380735597b1c17fb31bc0285a80d09202ee417e79e8a8e798,
      0x7a8d8e09c9597f253be1d43e80b9dc7070728013194c9f207d753db81b37829fab401ecd90d403dffb71,
      0x81c4daaeab308a512ae4b76c843549c21a897e6bf55efb8080ead09173337f51a02f13b17df719474d04,
      0x801dd05a6b197f45ffd4428b7f9b60634eae7fcb32350a207e23242bf1ce7fe7d8522f9fa279c1b1f64e,
      0x84152e827c0d75b8ed952d2b794067ad92a38d9367e475057ec97e1995c1805ee257452a7f8c954802bf,
      0x8102374f461e767130bfacd073099fde94d0799114c359b58c360bf302f5879732c4cacfa06e8b7320c8,
      0x94a7d21dc1f784dbcf61e30a78bb5b415574760f99a39a6387e6ae63676a8186e23f68e37f9ad4fcedfa,
      0x801704202e98802066300d6e7b929d7f574a79945364f8d57ba298f136d783fbaa4b32f2c117168609d1,
      0x7b5610bed5ed891082560a388146a123dda17ba5c39724c67ae7240f3430851ec70c941d80a424f9c48c,
      0x7f60981f77767fd53daf244e7f4fd60951bd7cb7a2cb419f7a85e6cbbb8683089e5bbc61c41770f1745d,
      0x8175847dee398276858d04a07b8efef4d08c7e9c8d717f0c7ef5491db6eb7ec1dc9f81217fe95b351d27,
      0x52ebf95ed2b17ec64fa7fbae81149081a9c67f7d9a35a350851c5cbe3db38074ee9725c3bef95b964541,
      0x85961b4a150d6f5b467da44976502ce59bf1498d043e4af27cbd82c9d5cd94c3d3b25eff9953ec25dff6,
      0x82c3186535ab7e0a3dfb9b748206f1b7d5aa7e39dfde6ec47f8c5102019365d05b7cf441afb074ec98c9,
      0x83fc7e792f727f0764c282508178d98ea1d181cdeb52baa182a419246c927ea4448b0852800117548fad,
      0x84cb096845e38544d40e866270c2199f2a7180086791ba4e7fdb2b6495307fadfb6c87207c97937a6381,
      0x71f1be3dd5d6914f8a2e274f7fef656521f47aebed151cc2a1f9e65431b374464af58b41818508267609,
      0x80be0f5870e27d756c8c562d7cf4cf83fcc1830d9057639380c859fd85bb7f7318c2831783905f1236e9,
      0x800728c32e307dfebae07b2d7cc1db80bc8081d3cf381897a86e8d4120c67d49661069cb855ad712e286,
      0x7d5690abe5f47f37335097fd7f5a2eddd8d87f46e5cbf0787fed84edeb8c7fc21a0633a282304f6ad027,
      0x7f3f6fe3332b7ddd5373ca378315e385feac804c2db40ce0a560ab81354180e088e6d1c58178d6d039d1,
      0x0000000000000000000000000000000000000000000000000000000000000000000000008031000af01e]
  | 5 => words [
      0x7ed73ec38804803cbd00381f7a8cda0089488063006486dd7ee9f7277bde8092d7a931ac788ee0ffd975,
      0x7cb7c3aa67b881b1b95691957f51b728b6ce80b8425dea977b6e16367a2284b0e3fed2eb807757bb2a91,
      0x800fe8eeff8d7ff9fbd315cf8121098624ac80062921fed17f2c6d03ea7c7daf0099e5b27d81829d0bd4,
      0x7f4df8f2adfb7d74844035e0810c015985aa7f9f58aa69cf806fd104af887f8d758d9e5c80dba9fd5472,
      0x8245b8a5a257805e75283e937fcb929b2217802878e1497f8116542baacf7c1ec949d548791dbc8cbd8c,
      0x7f249a9791b67bc011337d627e057f0be275813c475815677f7cafccd5328081c0ab69658107619be45a,
      0x800adf5bd4e38083a64de1e28022edf10f4f80258737d60780c5bc1df0fd8029923c1311718e8c6468d0,
      0x7e6ec668f1ef82f7baccb2828369200cd0017a947d8d2e128095d19b26097fd50f3cc1928038c96182d4,
      0x7e437feccb3a87c9f8c3a833840fcd5cfca9830116a289ca7bf54971f6cc7ee54556ee71709f2ed62cdc,
      0x770d1f0453e87decc31430a182d87aa22df7846155215c547d06fe759b557d7f78b1c52780ff83c91268,
      0x801bb60ca86c7fc9599e18fa84846ed1e5ac82b03e95f2c08113fb6ba6867f43582366e266f1135ee3f2,
      0x818eff03f87d7e0ea83df1ba7fa3e5aa8b5e8204de696414815baddcdcbc7de553cec5a07f6c2412aa47,
      0x8024fc1e6f738014d3ce29d2802d9a7a9d4380fe9348f90782835a1a72647ee5e99d45636578b14b35b8,
      0x8060e4cdb0777f6ab19d02b181a721c442ae80697f5a651081486a784977817b4aeeb85b7f74ac139e02,
      0x913ec0b190cc80a66cecbd757f8af535bafc805d9c1f828d7eda198bfb1b81a6e7b324f5682016e6ab39,
      0x7dd839796fc985b52c3c7ee0834b11660ac797cef799d67481582339a79479bbc61326f67551e5b428bd,
      0x7e962ba36a657fef539763f97d75808b2b618127cccd5f017ef199c1076090998ca505656f9f0738bf90,
      0x7e87e951e4c680c0bb9698127f7b1180e8eb801e017f05357e568d151ca58080b31a87f17f16b23071e2,
      0x7ef3b6d39b4e7de0c53e3a0f85e1a3f056067f1731b5fec5806f45cc01c27f6e6b4ac0ff852eb30d0a51,
      0x8a08e3cb9afe7a584f8cd7407faac740a9c6821cd396528372bab06ae777852e67f1f50f7f55e40eb4b6,
      0x7fcab618ca1e812d48ecc83c80d0e9fc19a27ebe5bc8d00f7ebe25f07b348078d86daa607dfc61fe4afc,
      0x7fe94c4e9169809a732bc0d2817c04d5e24d7f557fbb5b96703e9e2bc23e80e746a6b3367edc74b3be00,
      0x80fdac876f02803aba8a238180c86636c1f680df52bde0f97fb149465c9a8004989eacf27f2a77c024c2,
      0x8045ce8a461080f2abd589db7f4be529bbc580f9d29d056e71d4b6ee0cd780393d06a79c7fa56c56069b,
      0x000000000000000000000000000000000000000000000000000000000000000000000000800de4e14a23]
  | _ => 0

private def facY6 : ℕ → ℕ
  | 6 => words [
      0x802241fc3ed07feb725076fd80b0c2babb56808fd91e231a8081efae5950801351295f498146385b400a,
      0x80acb95efaa37f7d881eae59802ab596ffe17fc468a7ef8f80bb70b3750b7f5efc5fd2e37fe773f8ec95,
      0x7ff69999c09d8000ab5c3edf7fd130f68f867fec45de015080a7fc10f66c808e03f5e57b8075cf64833b,
      0x80391d51af7b808478cdee907fabe254d0ce8019a9ad24077fdc3cfbd38c8005a7f02a437fd2417937a4,
      0x7f9e81e6aac07fefa4a2be108003d6e80e577feff825b3b57fce3e776e8681230c8f4e86811952f08703,
      0x802ffc65fd0480ae96708f928062beea520f7faee591ec5b801bca9499c87fdf440f15e67fc9d157a5f7,
      0x7ff6f32714e87fe139529d487ffa6da270747ff82fbb65707fe0a0f793bb7ff18e28cfea824da55ea0cf,
      0x8036650511fb7fa6a77fa24e7f6458c8c81f80d2115394437fdfdd8a78408008ca3ebfd17ff3ab964c80,
      0x8082de9f09c97e72ce3e41f27f6fd6b3ac967f8a5899999d80619f25102f7fe48f6b59108245a1245d86,
      0x813c1286a336804a562d669c7f9d3793311f7f60f0a573f380605c24419a80b3ecce7c197fb6fe340362,
      0x7ff93ce3a391800a1febecb97f16dd711aad7f9c4ef0ae0b7feeaab61125800229504ec2834089037f62,
      0x7fd3dc617410801965ff2e13800818ebc7fd7fb8849b08457fe6d8b3940e80467f1f8cbf801a853859f8,
      0x7ffec7bb10ca7ffc7e3233dc7ffd4dbd0e6e7fe91e12762e7fab185edd7d80237c21784f837832f363da,
      0x7fd4d1edee838008558905807fb02809e2307ff565fb3f1a7fa917db48027faef0532a96802cc8c94cba,
      0x7dc9db6e811b7fe61536916a80102a6fe5357fef4916dbc4800012b2cb2d7f737bb75895830801c991cb,
      0x80475ece6ee67f54650c18a47f9caca18f3a7c9f8c01f0c87fd1b0a1317c809befb814eb8178c6d4b836,
      0x80396bfaf56c803b0691ebcb808ab36228d87fcabf41146580492d323dd77d0eb5a5d76881e1d9008bfa,
      0x8016ac0bb8207fd9243e103580059326199f7fdb27abd0d8803e0427ec218039108b56d8804285bb468b,
      0x800903b2510a80484fd496947f3dc025d12d803682edef3c7fe4c2ff12a2802e2e80f14c7ed9c376f34a,
      0x7e2593bc37828099d5a938068015c44390907fb4981303ad81bc8593e5c07f3f4cd87ba48018778342e4,
      0x80049f43b4177fd69d05022a7ff0a4ce5b238029fe92e4ab8046b18d10597fe88675525780562f8bb9e6,
      0x80059239cf8b7ff24dab42b47fce0efdfbe980158ab797f9820fa3517cf37fe6a4e8f91f800e79a627e2,
      0x7fd027babfea7ffa3924ef577fcb356deda77fd0309553a08019c88429798001f3a349c5801b4402c7f2,
      0x7ff74e6ce6787fdd180de30a8000f9b900317fac7e5e218b81cc83ae29e97fe64c3a727f800561382879,
      0x0000000000000000000000000000000000000000000000000000000000000000000000007ffafb5e48e4]
  | 7 => words [
      0x7fff4ee6372b800162d16bf87ffbd5c09dc57ff02c16bd6d7ff8c38343d57ffd1d8b13047ff2b5ec9cfc,
      0x7ff79828b3058007861cf15b7ffdd1306a828003639c3add7ffa71ebc33380058fb9fc2380010a2ead92,
      0x80008dfc677880002ebe276b8002088f4b4c8001c302b8e37ff08822828e7ff93d2e43e17ffa4fca089e,
      0x7ffc56f68b767ff912e89d7780054fd071d97ffe8b6c3d85800238e3a56e8000d9c146c780028851adb5,
      0x8004bfad0f7a8000b72f87b180001e6a19c280013e85e1e78002b91195017feb71a4ddab7ff43f531576,
      0x7ffce4f70aa67ff7daeaabf07ffa12b2708b80051ecfe1637ffe776a4b8080020aa8172a80030a56f90d,
      0x800127b557c080021e831eee80004c306d49800082b7ef468001983f972080016bb2cb3f7fe2c627b0fa,
      0x7ffe3c47ae8e80035b954545800607a9ce2e7ff847f1a15d8002abfeda0e7fff536662e3800109be8957,
      0x7ff974728d49800fe6346831800618d622cc8003ff3590537ffe91a443ff8002ad03c5317fee7143510e,
      0x7ff695afb8027ffdbc0bf794800301b5d8518004ddfff9a27ffd514a40e57ff74557d10980038348e70c,
      0x8000388766577fffbb39bd208008d8b652ec80032dc716f280000254e0cc800073f2dfff7fe7d5c4cf64,
      0x8001126c06877fffffabd7287fffdc6d33748001fcc2182e80002900fb317ffe0b1b2a937fff2dea2123,
      0x7fffebe4e9808000229e82f47ffffa1027408000485d81ec80021fbf98067ffef91cf5827fe61f5e8325,
      0x80021cacdb5480000a3617bb8003dea96fee80003dc881ac800440d705d18003384f131a7ffdb39c92a0,
      0x801015d1f9218000d3ce39af7fff837bc325800094457b6380017fea1e15800750f75e687fea1a4f851a,
      0x7ffdf2e3921c80049b7826508002b4a5d3ba801acc359c1c800152c512547ffcec57a9507ff4ab769f3e,
      0x7ffdbab216ae7ffba48306387ffa87148f968001f3d6aba77ffcd83ed370801b55f0de4d7ff3da5cec20,
      0x80011e9e1da1800191d699498000737a5ae18002321caffb7ffee4ffe61b7ff8cdd81ea27ffd2fbf136f,
      0x80007a960d357ffde19d320180058e0f34a57ffe45903e8180010e8aac3b7ffdf8495712800c2dccc234,
      0x801181450f1e7ffc8de432ba7fff17f5274b800256635e8b7ff3100dd51680062c20da757fff3a93e352,
      0x7fffec43d546800120f85f6880001d123e167ffed918b1567ffd3072cf748000e22c98187ffcff5faffb,
      0x7fffc4428d488000292843ab80013d2cf2f67fff5f90af0d7ff09f1609c180009b4b7fb18000040baf7a,
      0x8002512c3c97800021bb9f69800295a92c9a8001e5b13fcc7ffeaba4b7497fffe04080c87fff394666f0,
      0x8000403988ab800114f3dd0a8000d91582c2800459dbd66c7ff30113c54880014226cd088000006a5b4c,
      0x0000000000000000000000000000000000000000000000000000000000000000000000008000325cb0c9]
  | _ => 0

private def facY (k : ℕ) : Table := rectangle 48 13 <|
  if k < 6 then facY0 k else
  facY6 k

private def rem0 : ℕ → ℕ
  | 0 => words [
      0x2d863f58cfe28b2e60edc56a500ece2210000006ce1f37da4bf8300a13eae1e036c41f346bc960800000,
      0x285893e40c21743dbcbc4e03efde000001b38357d45a0343e3b360d28dbd0f7b7e08a6dc60000020002e,
      0x9a8cf148187ec4ea9b781aa00000400030d9eedf99092dec49d3fa911d7ff7d575e0000007fffc49fa21,
      0x4a6140792d0c1bcaa0000010001e76d1afd62cb7952d891b4f9545e88c3994000003670b07b217242763,
      0xc8917f806b50000003ffeb7b1d1efd7b8b9b41202c4fa9be0d00fbba0000007fff2ac102f7640cfa224a,
      0x52e7fcc00000fffee720f1bc58de6a6e580f9badbfe17242a8b800003671c422df619df5a53adcdc6205,
      0x4000003fffa704d0739629d76682c4a88745871af81f9c000008001f692601ede2f217b12806a95aa80f,
      0x1b386452bbcfe45bd4e5a8ca6718e7fcac4a13e80000020004a758a780f14bff5e110d3ddfa7b6cc5410,
      0xade7bf01831d0f58196222d234b57a85870000007fff680f97f2e243e1f6c523d3f47819a6c370000000,
      0x19dc5074ec39681e8ec2d667185c80000020001f2787aa49ad956bd3248aa59ff09e3f218c000004000b,
      0x86a1d2cdd9a697f642c9863e000008000339948d2df1ca50b3a003068ca7a06ad5fb800000ffff5c031f,
      0x78a4c58ce4e67df561800002000349a0e03c4f5191a2eba0e05c857546a9d8c000006ce1f85700213728,
      0x7b958d7fa0fe4000007fff7db95f3f9b3370bf280c903d777336de7fc800000ffffc0f5024339f241985,
      0x8b45565800002000104514be5ee82f73544fc8925d0bc95e43c0000004000041b6d98a1d911fac12e263,
      0x5a00000d9c23c1de098ec22d2c5c2b12eabdac389bcc53400000fffc9d1cbcd8cf6a0f74083b9667b247,
      0x01fffe9c1b5405df9d87c17df94e54d97bbb7b920000003ffff86a876475c602e46b00959d1436bd849f,
      0xc7450c3361ff8810e59fccc31da8c87986e80000100002c3294ee515b845e69292de050bb449e4910000,
      0x1ea2954ba0ee462cdf96413849c68f000004000058c1f0b95de88fe3886a266af945811fae6000007fff,
      0x0735525fa1cf3c382f733883c00000fffecd655d224171e2682adc72326e4562da5a0000002000040e8d,
      0xde44116b33e515d6612000003ffefa8d0251c29ea97216cf5e5cdfc0ba8bbc2800000d9c2d3027d26509,
      0x992967cf0c977800000fffe925cf0f7d43bcce9ef0446cdd9f2968fbf3000001fffe2fbcfcdffd3a16a6,
      0x436bd2d4000003fff3805db0fde9e4d72bcf6d42f0f08353b0f02000008001718fed94fe84b9647feccf,
      0x3d000000fffb02646b8303f761021a9b66021c63df92a898000020000470f968fedfe6f17ad0448030cb,
      0x006ce2d29edc1f03771f92eb346a7549b4f22f328c00000800216585071300cbd498e14f1150a3466e87,
      0x2bd864304c884e25a51eb510c3e82a5d41b07e0001fff9c3a56ec080b933ddb93161773dc53f472e8900,
      0xfa09e0aa09275552bb3cfb9c8a0c6a5d20008000c0b30d8bfb480ebf151618130ad205cb628018001000,
      0x6806d9586ed8cde2b586c5eea5e0001fffcae1d4d39805de3db8fbdc260aaae871991090000400076fe5,
      0x5844b5cbac9e174a085b180007fff9c621b2b65d29cd82f6a9808da8d101c296b50000ffff759bc56410,
      0x5c38ad9b067726c4acf600006d30bc58343e2fbbd64acb2c226e84e900c800003fff328371e568e3d603,
      0x8e36192f5000007ffed59cc0df776c48c515e8440a56ccdb2d9f3000001b38405b84dca82a370b56b166,
      0x76bf000020004f5d080737c38fc7e8de9c7877f49cfd5a91400003ffff1577707997fe39020cf01dd061,
      0x0008000599d9fe2bdf64e5fa300768c9861748d41b800000ffff69d196f86b1e63823d477eac2f808f74,
      0xfeb7d290c260be90beb73109453eeeed0c1d58000040003db7413ed3efcd77bd41348cfaa097f5e03100,
      0x3b900a387f1c1792c8eb2a2c6be5047800000fffe1d7e5d043323fbe149a4b642d74b9e788a3400001ff,
      0x719aad1407fce243d717fce589416004000654ae9315dd5fa05ae03fabcab870061780b305008000692e,
      0x1eb73cc9551928dd7ae6000001000120549f2df77b2ff08d683a8469cfe119d25000003670ab061b96c6,
      0x652d20075fffef1000003fff54bbd1be24f213bb3eaad7b8269e48f54f27000008000cb5bf4c4010c0c9,
      0xf9458ddc50000010001aa08ceaab4a0408228c4d6c3b91493e0c5d0000020001f50e32f95ece292720cc,
      0x7d920000040002519acc3c7a911a1b582d2930e14d2048c9000000800037b7e9eb487a71797408ff5ce7,
      0x6600fffcb7cbb2b53334e1eb84c073156c0b73a07550000020000d57d508e2e88ad3261de396807d14fe,
      0x0040f3018c31177cf9927312f9f8c0ad1f800b6a0007fffbbb80ad85e0f712989a17d183d4a50d95f618,
      0x763dd9e1deb9daf22eaf1bfafbe55b0d000003670cea8cd35857d7d654bce9116b82236d387c22800040,
      0x21c4e6ca318a905d49866e68c3f000007fff9a6da3d72e3e08b08811e2cd9939662d4238000010000136,
      0xb6c094dcd6318f999b01e000001fffd03d5890a971d67522553dbc1eced33ee8df000003fffd25fbe48d,
      0xacb61cffd4595064000008001e75e4bb9def1575bf994f5c57b1fec01b070000010002c492797e5bb227,
      0x2ff1308a8b00000200020e89a88d1d771b6005ac30d8815cfedf7ec0000040002e9240f6d7e276d829f9,
      0x024f7b50007fffd31e4e8eff4bd5bfb64afe17b3b94b3957a41ff010000ab96fb17173d7cb29853c17ec,
      0x6000200020b9bdb880e4557202e6e3656f1101d6c9a7a4000400010ebe5469201a2fa6dc93839d10ddb8,
      0x00000000000000000000000000000000000000000001b3868e3c3caf7a17a95023e6223636f57a5a17b7]
  | 1 => words [
      0x8772f23301265e280bc756b390e229ea06800006cddc2236bd32501db3f5d6f8413661bcb6260ed00000,
      0x1f8a16cc81748027d809a223b4c4600001b38a3821f6474338e41d03ceefe5193a424d168400001ffed0,
      0x77c63c1b29287fff411aba9400003ffefca12d861eed310f20accb75ab403e4b6f9d000008001905d2f9,
      0x3f794370a5f2bda79c00000fffa6b7e9ad8383c5606ccea542a2a7fba55be38000036719790679f98f18,
      0x0fb50d460f48800004002c9b4eade678a75f3d5be06fa1f4d581f99b0000008002f48445edda142023cc,
      0xe6848aa80001000532b5fe37361f79fa45cb95c91b2b01d24efd0000366d2fc22c0df5adee8e84dc90f3,
      0x0000004000ef6584fb1fd2a6b6c653cdfafd00be4aea58800007ff468ebaab959bbeb899f7a19e144832,
      0x1b381977e8288234482df56ad25e62791f38483c000001fff2a5923b821ad693bd62bb5e457f3b99a592,
      0x179adfee39fe34c6e9b1704d0c6db5d99970000080059c66fcd0e8131fe701d8f640a8398343050e0000,
      0x3c60d55320e8266b17ab2e7fbbbcb400001fffa61333200b10aeef84ea25e5ebed9b03c1c8800003ffa4,
      0x783735684403187c39905f96400007ffe9cfcf792773eaa813d4e6e10d49207cabdfa00000fffd7cbe60,
      0x6a8fa0ea0d3d415c70f00001ffea6cb62acc3ef7ef7b22ac742f4ac3083d62c800006cdde25bd9a04b7d,
      0xc84df24d48524800008004515af0001d4980d3c25b76b822ceb91da7ab000010002a7d20fe43a0eb7c4b,
      0xdfdce90b00001fff9630dfad74d82b9b22c5973ab3d421cc087e000004000d7f69fca08079494a3d6e9f,
      0x95c0000d9c6ede754f2778383812e5dc7daf24a9e0b0fc3800010013166fadf5e3503de168dce7447163,
      0x02000d0dd441da9453211e6bf4edde62dec61884b00000400135b0c76b8c8764d48c54bd4277e230fef5,
      0x518a3462ae31f16d571e1134530dbfc5ed8100000fffbc4536f5d9ebbfd2e9cd6a4a77ac8a844569e000,
      0xc3500933cafef9b3e8ad6603b726ebe00003fffb3dfa3f51421ac331273405232eb38bd3e14400008002,
      0x131951f56737ff4f4ecf621b08000100091c31fa6513b10389a67d2c29797c71bea4680000200038ed3a,
      0xe1094309911c997be264000040060f8f33cb5f9be71f64e16f1333db64c9254580000d9c3499aaa66322,
      0x25d51daabfbc470000100020c931df8400b76c41a4c44d3a3874a667f7e000020023f5f05617578e7d6b,
      0x7f97d0858000040048176dcc476ac4760339a062df4bcc8ac56c1c00007ff62e3349d0fd837da385284e,
      0x4c500001001e17d80c02db9d91fcddcc19b5349e718743e900001fffcfdaf3255229b46eab6b8cad0b63,
      0x006cd988a13787ab74cb66cad0ee894501dd3d3458800007ff07d806fb90f4a07add5c1889ba78e8bc1e,
      0x3b063a3f2ab75b263a9150f190156221c9187e00020020ff7ed50793157cac0f7514c2209531f3172900,
      0x2732d66c09626ad85e6046439d82ce2d20007ffddc8169eb9b54d2d27525a92bf2c59446e0ea18000fff,
      0xd4b4e4bc1d49bfb36b5b099c81e0002001315aaef4dfac0d75011df9c6dfd7d27c532c100003ffd5826f,
      0xc4b72554dae09ac0828b18000800309f1147bea8e32cfe798178605744346e9d7500010001ca046a2d2e,
      0xd00fc9913dd13c888cf5fffed4cc6576bab4a62d01205877a429ebcbf1600000400468daa2556cc29ca3,
      0xb3fc03635000008006f906032f5fa6db9aab74382acaf185e063ba00001b3908f8dc7db7cf12b702f1cc,
      0xbc6f00001ffeaa2c3d44f6c9baa7dffe63cb51abdf2bbf16400004000173ad3bdd4f66541b263b961dc8,
      0x0007ffc0be794776526f3779960c653a8723ce86c9800000fffba45d9ebbfba91c0f3d789236679dd453,
      0xfddf912535bcbc5c9b747e83e873267aabfb5000003fff033151443d0213e306b94f3085638a8859c600,
      0x2d21b4bee6f222988091f0d293ea8f8c00001000d13bbc79174ebf5f285d64c10597b946fe16800001ff,
      0x0bef8c4667f4dfa9bc51a666aac16003ffe3a54426de58022dd00b899ecdc164b01fd3ab05008003073e,
      0x821170822e5d21c2dfcda00000fff87505969cc4ba10f7a40d56a41b3d9716a3b8000036721237a2d079,
      0x20a256b6e7b7a80800004003e2fa152ae31e5d71c805f670303aacf46685000007ffc61d623dff01b3c0,
      0xf151f1c26800000fff4491244069cd2963949fed653d7eb5baacf8400001fff48375c72baa351d1cb162,
      0xb47c800003ffebef43c8505925497cdfb4adc96c169467b0d000007ffe72a862f313f9042bafdadd4438,
      0x66010015428795b99aae9a8226833360f8e82d085e4000001ffff6340047d242b8781a2fe89436d1035b,
      0xfde581879e03e3b180983b3023fdf268db918b6a00080012b9e647f632b0e5fd6d7daca243fc2f6c38c0,
      0x1c79af3580e6784a0831954bee1ca65780000366f82ca98e73b73c8e0b28bc5af44b09d3f9b29280003f,
      0x6999ef5271c7952c1aabf724b02000008001983512c65b3262d745150d8f5f564da22718000010001557,
      0x6ad8589d1058d953d101e0000020005a3b57cf246f407211d73afaae8c0f963ebf000004000af3f37c08,
      0x5fe0b847923edbe6000007ff4d7fa8e42689103d48d9d18c2bc6f107a516a00000ffefbdbcd070e1ab36,
      0xe875db36c2800001fff70e5aa8670b4730020363b232787e6ff69ff000003ffde0d03ceecab37cdfb8dc,
      0xee2f8b50008001e3c6a0bcacec53d77a50538d6c2d87e605ca9ff00fff96c6c714fcbeede76e3e948de0,
      0x60001ffeffdd058014614a512e7a77d3d2502a330137a40003fffda95a0c1916b73886e7e609ed8fa3f0,
      0x00000000000000000000000000000000000000000001b37f2a00ab68152aaa85f8de948422ab052a99eb]
  | 2 => words [
      0x715efd9338e8f18fe85dd08ae0f7588c22000006ce7324d17a5469a748337ad847d0221f0b5dffa00000,
      0xe2832f89cc1d3f037b34f447552bc00001b381641b3825b1ff69a3eeec25bbaa35088e9458000020023c,
      0x92b3fd66626e970bd485beb800004001f2f0212e22d2bad82461cad179ada4758ef6000007fffface9b5,
      0xb9f627815c94957578000010004c1f6908afb0d6c2fd65209ae25708a34f8a00000366e8938dbebfd90a,
      0x9237dd8f91ea000003ffe64cb9d469be597b0f192e3318ad8cbbb09d2000007ff9536528214a8b0e62e1,
      0xca6da3500000fff92ea428dadcd46e9744a38cb56765ed5f21aa000036753c3a1656170584e7277761cd,
      0xb000003ffdf2867d2151375002d5d8d144263fa9d2e12d00000801266b1671a096dd07aed7db27845a71,
      0x1b389fba2086aa5d3c207ff75bfe8add3c1f0e51800001fffec8c1efbc95b6260068c9bd72a736e2d7d9,
      0xf55e297834d119aaf186ad23c34fbfede88000007ff2056f22615a5588626846dc948275dd78fea40000,
      0x8fa0fe07d267a4ebdc5ac005cc5a5000001fffd03d65f355535dba0c891a6aef7f120fef2000000400bd,
      0xb490d318a878318000a39a828000080016256dfd73707baceab42951ec87047b8dd2c00000fffea2cb5a,
      0xf86d6dcbfae1c3dd326000020027b205fde969bfb48a83f21f9a3d42cdf236c000006ce6e64991f59b27,
      0x0d4ae794e27f9000007ff5ff8f59cadf8594407d2cccee415ea367c1d200000fffa4b9121fae8e59b7cc,
      0x431fff260000200118d29e41fb9fe13b283b0ac3a8cfe4266237000003ffe2ee5b1df08339cca57a334f,
      0x7d80000d9b8e3d9c4032db1822e7abcade36a9bf035d4c300000ffe670241dbaf096916b8224c140525a,
      0x01ffe550dcf197baa8aef3feaafe1153ef52b4b7c000003ffb3a3cbf26a8507073fc1ed3165fb47ec3db,
      0xff2b2be40b61708fa0d62b561747d749335a00001000c5bf3264bc964d191f8266169b72034ff5fc4000,
      0x5be95be3b210957a3d774c393e5ac4c0000400026e33df3f31579a587df96ffa52d359ec1c4800007ff8,
      0xe663a0f412ebf83f372b9223500000ffeaa4c1501e097e3f77303381b772a3f023e10000001ffe951ab1,
      0xd99a7a0ae9fe066ae85800003ff6b0c00cbb231d4ee920f12acd0ca8b0609ead00000d9be15a636de395,
      0x3917c42072a9b600000fffc050380546e60c075f4e81edc22612b28c35400001ff99e73ef70d5d0a6374,
      0xbd4831ea000003ffa1d377c10eb905cbe99d4806704d8c8086bbb80000801693ac9491d188c3d7d7553a,
      0xd4e00000ffcfeadc044bce24e8f593b62c60d1fe54c9995200002000d29e111f40dfe5352a02d9b9c0bc,
      0x006ceb2a572c91ac16ff70ae6f61749c5a371b7a9f00000801f3be2c55cbf5bdb50e9c097ab412c93942,
      0xe453a87af0541e53f9cd294e2a0a17e8a1967e0001ffd5bac1b715970492d00b1b01a11728e67f863900,
      0x6f3c1bc4224130a932a34212ccae937d20008000e617f888aadd13e9656677351587a0934fa418001000,
      0x409461733bcc0c17dd5e7f4d75e0001ffeb9fd83932ddb3792f75d76a1d2e98dfe2d469000040048f37e,
      0x5403565abce8866d6c13180007ff9d23051afd422849cec1b1124f599eb68414750000fffe216bb0730e,
      0xa60249cd650733f06cf5fff641e2196f1990bb66c23a874f02aa7b40728800003ff96d069c84e23956f3,
      0x438ca314d000007ff57c08f006008ca922a74089a5618f3eab237c00001b3720764674c6d15f91b9fb04,
      0xf6c7000020014cfd4e443a15518b34c12dfbc4867feb1fb14000040001a9974f2f7f0fcd0a7c6b3ccaeb,
      0x000800a67bedef221df417f055f9da591578dd22a6c00001000c077213620e39271a9e2ae5e3c8943dbd,
      0x1b5f4ed019c31b7899470be00ea70be52c7658000040000fad3e9c6423b9da9a8c04fa6ed328ad0b0300,
      0xd4bf40625a7ddaccf422ce4baa6cf62c00000ffe7ebc819a85689a7ba9240bce7ee3c75d839540000200,
      0xebb04d607c64f7b2c3803c331f4160040010eda5b5b203570fbb206f09a97930e4541cd305007fed1932,
      0x78f8da4df42ade4264e4000001000f7fab0f39d1910374cfa913f897ebf094dac00000366a6dad69446c,
      0xdb2b758c0d60ea6000003ff9a68a77cabd166fed9bfc9b530d9db7b89791000008004607cc44d9e03cff,
      0x07e5987a3c000010015633ec96aee15a04c94fd6a0c0bd138ab69000000200157fd4334fcd205b50b9c2,
      0xd02e0000040032e41a940376ae5840652e35acf5eaf7821f2000008003da614245baadad25aa4671c251,
      0x6600ffda533371292a0b1b39c29c2336c81f1d8b237800001fff188955f43bc2d3fa3bcf556006518038,
      0x04c0f72c318211596a6451cf36a3b93f1222b56a0007ffdd4746f6ce3b19ce300b99afb26c86f82efa18,
      0x1db5ac369bf8de04cf3653f65d52c65900000367372aac10a3f7f17164f1dae33cb90a53ae1762800040,
      0x1f98c40c46542f96c7b851f465f000007ffd268a67a742e4bb5688ecd581f72c941e116400000fff80e7,
      0x7f666dc5007f17b18b5f9800001fff6f929459728502718c123c15bb1ba7eb5eb0000003fff9d9622095,
      0xec46a108c056507200000800faf6f1c1f7a87c41e2d7456ab6a27f516a0fc0000100147d1bbd7e295d7e,
      0xa488df08ef8000020003f26f98ba7af3d4f25b074b0d83e431554db0000040054f977b4891286bf257fc,
      0xc8a35b50007ffb235d056c3a4f9dc7dc762cdefaab95931df51ff0100111efa548932cc92c747426cd25,
      0x60002001e548f5c7a407f9ba6007c5f91e106738c7aba40003fffbaac4817afa1dc1bce0639b4d4a05aa,
      0x00000000000000000000000000000000000000000001b38bd06963878a357c069d63bf3c51821cee635f]
  | _ => 0

private def rem3 : ℕ → ℕ
  | 3 => words [
      0x6202ab9946380c899dfe913a5683ac91ce000006cdd2876af6a4dee8396dd4259866fc5efe49fa600000,
      0xa565c6f02e73038faa8dfd02bcaae00001b388a51f01e8bf37ba67485f0742c6aedb808b0800001ffdf5,
      0xc985e3eff8011d6478acb59400003ffdf972a1c2fb70944f9ac7d6ffefd71cee7038000007ffd91df443,
      0x50d5df91eca3b33dd00000100004893ef38f09624fd95e68f97156cd48c456800003672b757e7f96bb98,
      0x60868db24ec1000003ffed15364629b5c35a5d30acda50bae65181a73000008006b67d49bb99f58fe80b,
      0xda95faf800010003e2495229becb5cb6e14adc133865f706ad7f0000366d868df443bd3578735bbf1472,
      0xe8000040037185c82c8461cbfdeafea4ef94ad60679e23800007ff2b99f413adf6253db5ae8b4781ae16,
      0x1b382c1d9bf6d257d9e5c71582e1975bef514bf900000200203777da5312fe582cac526040247914da94,
      0x0fa9afeb8d6046496dfffd07bfca7119cdf00000800ea3f734c5547fa6e29b9f503444025f6da2200000,
      0x5ad2efc83ad7b2449186dc599ed9a4000020012eeef81ca45c4ce6f752ede17330fb8ffec8000003ff43,
      0xc6a894f42d30b204e43315c6c00007fffeb23931bf5cd4a7fbb7236b6558dca4d408c0000100116048be,
      0x5b1a5d54eed5404630500001ffdb2ebe9b45dd52afccccbbfb7e89f70878d6b000006cdba76fb2f44a1e,
      0x432420c957d7380000800a3c87e2b9d38beb6a62f69ee3f8091513987d00001000698e41d98fa49a40db,
      0x473295d900001ffe6e7da5a641c03a5437a14695c00fd9c1b11c0000040028273d7fad350faee07d5ffa,
      0x6040000d9cd65f694edb5d943b94e788acaefb824e2c07e8000100099da99d69e440559fb5a91843c039,
      0x02001999e9bc03296297c67d55a58cf5a9fec1e7300000400726dc10135a511cce6c7d9d15f847366424,
      0xa76524116ad94a2f38c35a00f481f2b42b9300000fff03fb750998f57fdc9b88e96a7271db87e8176000,
      0x4cf29462172d7ce2d5b3855db68cb9a00004001d7be1b8c3d81fd27d78769851e40bb571bd7c00008009,
      0x97130d0d0842145fd6f5a4c0f80001001cc92f0795d6b147d770a638953ec152c0df74000020028e699a,
      0x2775cf866ade8070b54c000040062ba6e2ddd1d27740c5551e0ece6402f412e880000d9c8bcd572d24ea,
      0xca3816cda9820d0000100050fd5d85e689ba5d601f09deba4d596d99b3e00002006c48388d1ccb26bb5f,
      0xac292a1d00000400227bfdc4c487cc8d1d03796950c584edfe3c1400007fe4248058de4ce1b77abde099,
      0x10f0000100207be50ebf005ddbdbb383ee67a9fa9c98a10b00001fff1f10c789e60a6d76f04c9e908b3c,
      0x006cdcc460e472a41c0fb829d72440364a54101daf800007fe247134457245c6b65d96de3e268708acdf,
      0x83c90f15c8e9fcf9ae2af1c19a70d42916b7be00020014ce45c3ecfd5fb288b7eca5dddefdeacd6fd900,
      0xcc96b19ea1a4f1fc651dbd75fc2d2f5d2000800254cf3cb03618bbcafbb07e7a59308c35717018000fff,
      0x48591f28cfbde14930c2e025e5e0001fffb61b8b221a6425189fec033d20d0bd3dbc8b100003ffccafb4,
      0x74350f5c2a470c1ca549180008004d487b7dc380c9e58dc75109224771ed6f58b5000100027882efef94,
      0x452eb2b8c1f9706c4cf6001a9184bb9343fade172dba775825f5007e622000004004d3ac318290dc8489,
      0x36e8d25fe00000800576b29d6791ec79d2bbc79128ea067525a74600001b391a7103feb64a43e8af1499,
      0x000700001fffc61d24b4462abf0934e1c4c110789b2c45c5400003ffee44f97b7765866b715d9c5686b4,
      0x0007ff3ecedefc2312777635c403c819470260fc4d400000fff6a5897ccf94d9a0d79000416950c60756,
      0xce159adaadc324f18fd8219328fab1b7cd1a7000004003006b4ac1da29dc384267cd2545227c98b21900,
      0xdf21dfb9ad1edf01e3b900e75e7d6ff60000100123676a56933e197bb249fe8ffa4e1799d82c000001ff,
      0xbc78486cbc7aab7cb17f20b69fc16004001ea37229e59fd99759e0677b8430ddb27f4c4b0500801f7b0b,
      0xc2b6081c17d8f61e6f5c600000ffefda9e7cbfcdf633f435d7badadb2653c82e340000367b1544e913e6,
      0x3af4e21c2825d69000004005257fa59cbbf42ac2314e10f409f9bc5e1b04000007ffd74f52eed85b4aff,
      0xdaef59417600000ffed13eda6db7efa371fe450eacd1b90463aede400001ffe44fe59a0ed43759a35db8,
      0x40be000003ffb825e4db17a18691e7fa245e330dd2c23aa8a000007ffaa58f52c15cbbffc102d23fc947,
      0x6601001da5b1482cc9a7f069dc0f9f0543253603bc2000002002814de4f923f60b7255e2096163dd8c76,
      0xfac007c122fe7287f2206eb75710d67cdac5626a00080022e3fe2047fe512f64fcbb95876a714be9d0a0,
      0xfad08fcb6d85b79972360d489d4ba94b00000366d1f2892bcd6d17d69530b011f8a84372c44a5a80003f,
      0xa1dba0c77d57b5f232381b58dee0000080035a8bf8110e0e596985fcef8e2ddd3df4284000001000d5b5,
      0x83694f2b7603e2bebabed400002000a9cbe3f9b6b8dbed0dfcbd8cb8bad8484cae800003fff18e853c36,
      0x18c2c2074380fd40000007ff84568472588abbf319691ed9eda5e16761c6e00000fffa204caa8abaa182,
      0x80dc74c93ec00002000c7b6080731dd182dcc4226938dbb0127508b800003ffb008f6a5b0c1c98800d60,
      0x2dde3b500080059e37ff825c724fd479264453250f12e157779ff00ffeccbcefd7c63689f4423c020803,
      0x60001ffeca147b59e0ac8a3ff1ea67902128872c6845a400040007edd3f8075909964ba1aa281970dc71,
      0x00000000000000000000000000000000000000000001b387d6e11ae0db7e0648af376672b6bca2d686a7]
  | 4 => words [
      0x14f53e69e73ec48809f96038bd58eb8266000006ce2bab2b0a5bae66a03790f8a551f8a754e4f4400000,
      0xf88b06bebdf4d1a49e859639eb1c800001b38460afd7eea406126a4a92534729dc38650f900000200108,
      0x6b4d83ccc6ec0b66995eaf90000040014560c50acbcaf8e7914c7c86b57cd51a873c00000800190c7c33,
      0xc3a47d6d273532e78000000fffbfab99203350da22a8b8fb3e6d768bf98ea900000366f9be7ca7d09954,
      0xd5e33a54a604000004002b1f0de5c21d4eba1ef2431db0b5a5739bf20000007ffc73867c000b64487fcf,
      0xd1c77de000010001192e401bfa0270a0d75cb83d1f91a8072d3c000036719593a05d0e2a33a020e16bc6,
      0x4000003ffd0915a1ac351b6175b4e840d69ceceb8bb95a000008004bce85e3781786736a8c0926fe014d,
      0x1b3866df535781fe87a5636d2ceb20a1a1e84ce7000001ffd03d003e135600efc7e53c96c5485a759bb7,
      0xd9c429503fe84f08cc7d57aed94597b636c000007ffba1e0272c63b44245fc517146399d81dae8400000,
      0x3b89123c8eb3f4f2d5d327288763e000001ffea4586303d6d6afa89f3bfbbd378f4859bbb20000040068,
      0x0689260b41f9fd87eef690470000080011033ad3e2bfb161c9f6f290738f78227a0f800000ffe57dd949,
      0x362db426ef671bccc24000020011db28693be6fdf08dcf723a4eeb4063f6622000006ce7394c6e4037aa,
      0xc9586af87cce6000007ffab36e825dd2df5749831b2d6cfa668a3d93ac00000fffb44491315a2353d686,
      0xd8b6282400002000f906f69b62a564f4a347a607068094c4681c000003ffd1ea0c4f682fc0e31e4dba55,
      0xc500000d9bd04a9bd2115a5e69ca39b72b03fe75feacb420000100024a674730960fa24de32dd2f8cd8b,
      0x01ffea8a5d7fd076974632a8dae4ef895c4bcd4ce000003ffb6059bdd518b2b42e61796e9906ae7eeb15,
      0x14d2ac72d284e7312fd9e2ca8021130e05e400001000c924af85facf2acc38f4840c76f486962d638000,
      0xbae5717420c0caabf467f0d1e05350800003ffc894f42ba8a6aa9210b537784cf902078c13b000007ff9,
      0x89f5344a68114c3cb1e1834b600000ffe3065fc08d131d42cb9f6979dcebfb0fe070b000001ffeb2cadc,
      0xf3507f6457c1f7fd107000003ffdb31c72eed38d14a611d44f54fed34c61fbbe00000d9c37c2c567cc02,
      0x6c93e976771834000010001371f2ac9ca5d16016934e355034ff05fd5f800001ffc9f518283e506612c9,
      0x705ecb28000004000121729aa3cf443cea945fed61135e649f651000008014dbd5008d4115135e7c802d,
      0xb440000100008130a9d11b91679941e2055a5b255e5fec1c00001ffdf0a54a3388bbd8b468100629b16a,
      0x006ce3f70a66b84cef18b7489345770531c061e09600000800c2cdf4b6f8310b8768d680a104d721da06,
      0x246f65a90c247a6eb38709668829dfc730737e0001fffe143f61df2dd3c82c2b42e31a873a1335314900,
      0x0d538736111e216b97d699450caaa05d20007ffc7627af7847fbd8029c56843adcb504ecbd6018001000,
      0x1d0980810de45eadb730694675e00020010d4ac47ee798f0c7745ec36dca07a47548da9000040007095d,
      0x6c91dec2d22dbc344b33180007fffd8171849ed64a91f7c6e97892f307543e9db50000fffa4e567cdac8,
      0xc23d4b5dd85bb96c2cf5ffece813d8b60e9dc13fe809862f2237625b7e0800003ffd649e6881d37af910,
      0x62c7b9ae90000080019f3b10261b831a700d0a9500516f51d8e88000001b3838b5acbdf8d4dab5b25d23,
      0x066f00001fffb8cbd72d5a0852c82b21ba1244e24c0e111d400004001c3e499b2748c2c11bc68bf6ba12,
      0x0008006b695faf99e35fc59939f1399d4cd240a4d900000100016aeacbe2f1b4fdd4664bbb86c49aff31,
      0x2b6a2037318c42c8977c3eda791ca19ebde73800003ffa816fa9b58272c24412a2452c8027019693ed00,
      0x7937d08e311a374686097450e0aaab6000000fffd31de8e910cb74ef2cc1665e36194f7abbf840000200,
      0x35d896a3de8fc1cc07e285f2bb416003ffd02a9156f5eb7ff9757e6d8d1ffd3a0d1417f305007fe58be8,
      0xd318fe80e3ef5ff7d386000001000883f38524f34bdbe44328c98dc94088193fb00000366778dac6ce58,
      0x194a7aaa81ff045000003ffe0fdc353983e159ce9494381166f342b783cf000008000e5b1dfd17e16b26,
      0x37069da008000010009586a924772571099a406178878eed77b2670000020016ad1ea8ec484e9e79d5ff,
      0x5eee000004004d92107b03de6eed499ae6db38ab1fa4dbef00000080026e397811f5f6288d1f8cc3e533,
      0x6600fffbb8ae1a2dd7c4d207bc3d9c0e443acb3d0a4000001ffcd3b9a78790c810fe925236fdfededb28,
      0x03484c81fc0c96eb03d164d5fa1bb8db9917b36a0007fffdfd94f0a650ae3c3b8ce1d5e47e62539cb858,
      0xd080def2a40d6d16f183b9d3ac2a9e11000003673ef6f5490a0d91a2eac7c1fca1b3efa16700e2800040,
      0x9a56891264d2fc714eb9944d9df000007ffcd2ab8f3cc8798e1b91fdbca7416d3e03f00800000fff746e,
      0xcfe423d23bd57082d8951000001fff5e95894c3947eed2a84b1ac909b8fbfada6b0000040019ee0527b7,
      0x99886a7db824e05000000800197d546a8146ac995423d04e567209c4833e800000fffe1453cb1ef974d8,
      0x9781c69825000001fff120d8c461954ec3b5420081aef57dc8bd5a8000004000c5c3b94dfad2c0863e22,
      0x6d157b50007ffc6aae965b3aeea80886ac8ef465cc15b0ba961ff010004f5e81e63c7b2f74efbac2d5cb,
      0x60001fff9e4767aca44b0711d9c78fbbffa28525c1c7a40003fffdf80a70eaa41bc55c70b7c3fd7e6afb,
      0x00000000000000000000000000000000000000000001b37c51fbc08761c0d611841ee50641a81ec5c517]
  | 5 => words [
      0x77f89c54889fb912bd14dabbf20ecce76f800006ce0b81b696e2eb7bfe86498dcb58cd9b566338200000,
      0x516a21dbf43c1c456f4a26d92485c00001b38418b7ad7fd39c13893fd5a725bc1342a2642c00001fff7f,
      0xd68eef4764b1d87b9a7c84ac00003fffbe5735c6f55f3a1e23cd85924e83ed31e075000008000a0cbf51,
      0x99fb1fd2f7a508efa20000100030d882b311e4c4489ee02b2e635be35fd424800003671060612d5dfc49,
      0x64710d8d6798000003ffe16dbadaa9801db013bd6e7285714305c5fc700000800066a736e110d8cc74fe,
      0x5018b6480000fff9e84c22320c06adfe864ad4a3df661bb27cd500003670b02befd62b4d29308830184b,
      0x80000040009b3cb23cfc75b8ebe0c26b4947865ed86539800007ffe76dd03372f683e5070becb9a6817d,
      0x1b383f9f5bdc12c5826db0dc982de73d3eb2f738800002002a0c6576383e3722e94656f14e950f556e23,
      0xb755fb66f3581608d697fe35523400cf8f6000007ff84b06a274ccd4e19595f847ca2e5fd9add6ea0000,
      0xf9d88e019e2dfd3c5841ebc07ec8d400002000c131611d11b4adc93cecb7f9f673ffefc503800003ffe3,
      0x1a66055c4fe23c5fe75e545d400007ffd1367da25665b4237c4a3f18bd6d71100893c0000100139c6ee9,
      0xc5e47a34a253530eaf7000020007578167d13511a371357bc13dd5fa2ecdca8000006cda579f62bdb9c7,
      0x6104246fbede480000800264495de1f96970e04756f3fb9b8e2dfa5fb3000010001be60e276b840db2cf,
      0x33aa66bf00002000a104c1c8a36bfd51c9bacd56224561bf523900000400242b7bd7e4176b7d0e816d33,
      0xdbc0000d9bedca2aeaef305a5eecf41c2983b3170048fc5800010009229f2acc096d13c6aa551d55c0f2,
      0x020017a2467652177101270845a299bd3c56ddecf000003fffd207631c136d89c5f6bfa35037c2f96d89,
      0xf2c65f1dd98d589c15a9335d5743c79acc6100000fff950c75d33bf4831b49109cee5d0c231a62716000,
      0x4d4e2730799113021de6ab616909bce000040014b79b6b1661db0404a56216271e2c5cd9a49400008002,
      0x8464ec4738dd14d49ebad1c9080001001bb992c69695125fadc068f7e7691c3553f90c00001ffdbe0ee3,
      0x21e377d5e7ba37b3fdac0000400209aef1da5fa34d720af108fdcc558cab68f880000d9b9a9938a0ac41,
      0x6b560d6bb9765b00000fffd289e7e9b46cacece9508405f65acd9ce5742000020015b5eb4f0d14d648a7,
      0xb12fe6d9000004002c2bff8c8acd13e1b246e7b533c290f1c1ef2c00007ff4862f9c13eb48493d243653,
      0x75d00000ffdb70cd2fac7eda4cdf160dc841a4f9007762fd0000200843c19caca0b03cfff22ccba79eee,
      0x006cd9c06ae3bc9a8fa49bd2b9b2d6088456fa832680000800a49e716957f3383d4f7765aa0351c198fa,
      0x0163180317ba0f33ae0a527a9a6b0a62ff543e00020001560a084ad46d0e7468589f896956d9d31c4100,
      0xed8767800a76bd5a0c315876754d394d2000800257125ed10faaa041c4dba63c6d71ed6656ee18001000,
      0x7d7b5135afcfddd85c610b9c81e0001fffcd50ca40e5a954059afc22b2813d6a6e3b01900004000ed763,
      0x9081e0ae2cc0904309b4180007ffc36fef14f05e8c07a4f5af8e19d4a92cb912150001001076b1bef3e2,
      0x6993e2088949f1e00cf5fff33718ff555fd33d41a08f67826188814b5d8800004002cd96042ee5738f82,
      0x80cf81805000007ffb20d17fad55b3d013ca35d0c6c28338d2896800001b38266e68235f7a57fd7f16d6,
      0x37db000020004e4ea1de1d342ec4c3bb348d394c5f152d14400003fff8b5a4b2682197b2a4cb229d2e44,
      0x0007fffbfd2208ded927443cafbab56e9abda0976fc0000100007ca6b536b3e407a31f7e4d83bef4b0e5,
      0xe00f8c60174403e9ac35bd0965c3450deb3aa0000040070172b34d7267c8572ae6021aae79aae250a200,
      0xcd63826d403543717d3bdef956838f2e00000fffd58268028561069e3d94ff04a52cbc892ad9c00001ff,
      0x4f937f697414658ce80f53eb08c1600400241acdd26d448fca7f8590b20c17e08b56d51b05008013c9ae,
      0x92909db51e95719ffaf5a00001000109cf46440957b89a8adb85415568407f220c00003676cbbf47ffbc,
      0x348a5a0f8e61052000004000435685c3feb081ee8f1be56d7e8a7f266c02000007fff671059344eb46da,
      0xd5ce6cc37a000010000efdedd52e72eeea3dd8da32c74ffe929f4a000001fff325fc591e5b5a7f50d184,
      0xc47e000003ffaabef2a61ae7c4fcf6ce3f302f49d0f7dfa9d00000800589e58db020c73e11f00d5c31d1,
      0x6600ffea90d13c4c33656a968599c3a82fcf152f653000002002a3d5ce24021e522da3f75e2230b3ed1b,
      0xfe8feedf277402193087a56c351133744b19ed6a0007ffd9d635f508b26e4f7994219eee211b461e19c0,
      0x8d3bd5817d676f9983ef9e55c293b64280000366df22920451510ec0c91708bcabe0164ab8e41a80003f,
      0xf139015596dd2d87222f4bbf5440000080038af742dd6d94dddcfa0d51946d5bda80eadc00000fffe314,
      0x16d2ae036f5755b1a042900000200082251563695e7bd54285cdd6262f1cd2144d000003ffef93bf5d10,
      0x27c58ce681efea7b000007ffa954c5b23e6b145d443c45864fb05334847c400000fffc9fa9c8f5aed523,
      0x37f00d3f0b400001ffff2e9a1bf69cab624e4e00b7d91fa723278d1800004002dbb23bc0a37dab972b60,
      0x532d7b50008002f45fac7ce8c5821c9f53e63430c47ec6fa509ff0100122e1cab46d02193702d86c3b79,
      0x600020012d8e0de0647b2930e8d53f5cfc23ff66f5212400040004f30c2a1f0fc53e9ede024662bb9e49,
      0x00000000000000000000000000000000000000000001b38ae5f79fe40d7f9227edeeea6a1ab059279c8f]
  | _ => 0

private def rem6 : ℕ → ℕ
  | 6 => words [
      0x8e92bbf3a927b8b2f5d1d226523c3e50fa000006ce1fcb85aaef84c3e65061d4334c6e94856eb7400000,
      0x53dbe1210e2c02520ece3ebb5424c00001b387530cffef04254f1d8a34fe717295ae6faff80000200065,
      0x1720b8f687a1d3c785c66e7800003fff7dc078ba09ca0022a9266aeb560b0d31818e000007fff67deef9,
      0x038bada840fc598ea800000ffff1a7df8ad9b3dd20dac2b0771582928305a5800003670598f789ea920d,
      0x87687f072fef000004000431422346957354c4f51ce1add11f2da852600000800104b15d9941dfe6849a,
      0xedef91300001000b35dab5fcc3ccfc07c8984dd01e7005b77a7600003670ad8e3e246fec74be3ec2159f,
      0x500000400221976e0098dc71bfb65ae2fa01012b44baab0000080026d34ce61c35846166fd27f291afff,
      0x1b386d98688073d14ec5d22013d6eca5f4d192ab000001ffdf3716a38f09b80b5e0184dc3c34f8e775ce,
      0xe74244a8b6da9c306c65902294ab871baa4000008010b8a8891fb7637a1f6f7be73119c31def73840000,
      0x98059b5f888eeeb6e3ef580cdc2f30000020000a33849a0503a0da69d9113016814f437448000003ffed,
      0x92f0c94f5b5f539a79c3a83580000800405efecebd5a190a9497ca7769845ff30495000000fff6040f3c,
      0x5eba2c521cd3b45031a00001ffdca9a227270ce5c01f8d46664294dc8a20d7b000006cea5ce71082e19a,
      0x06bfd25f107d9000007ffd0b5813f4fe4c02980b80d0c336aa142839fe000010000d78783012646e78ac,
      0xfd43ab4200001ffd7015e5dfd803cf804e8a38785296ae676183000003fff306d4fbd9a97934640e15fd,
      0x3a80000d9d140f8c852c89c8ddf299fafb3b5a34f2c423d00000ffddcc597eecb23ea0e9d9e6f7094012,
      0x01ffe3d83521d6003aea78f4b31cf726578abb94a0000040033eda20e698e0c53af943d19d02889e8511,
      0x5cdde9edd3c2812d45621dcf1e7b031a9f2a000010000238312c486bd2615a4818e39c08af970e984000,
      0xcab0d8f263e016d8ab36d8a5f328f5400004003179d0a5369eae90046bf0ee1ba0add5f5629800007ffd,
      0xcfee418431da7bf777c235d2700000ffe228f1a5f8dd5a6d9917d3685f9d38e4581f5000002006040983,
      0x4217681f2b118815eed800003ffcb70c297dbddab06d945d249106913c807dc300000d9cf475760cd995,
      0xbfce65c97f5b0a00000fff5ae04459928695e8ccfe900606b71ebc5cd2c00001ffec672ed187cdebc1ea,
      0x2a2a15f7000003ff82a0c8c9e9ad24318f45354f26b025e3749188000080069e3b770831f4261350f5a3,
      0x042000010050cbcfb25244c10bb58416f87b0492b847213600001ff04dc1d09c77dbe0fef803476c41c2,
      0x006cefb0a0b80bdfbd721fc65d973f63a163507003000007fe08b881081945bdbcdf7fb5107f2528126b,
      0xf5c8700b117b8b78e3f5c767e42dc470328f7e0001fff8a8044f204382af0944ff58954feba071a8f900,
      0xf766470e4d98b392fa22d1655826defd20007ffe9e48003ba510c82356e8e602e3276f7e3ee418000fff,
      0x7aa2a252c9becbb0616f15164de0001ffed8d9a39e4d7420293d4b538d4ae9c065613d900003ffedb7e7,
      0xc14350f152d04deac72f18000800770be07d60b68d753a8a0356d075f5aa6784f50000ffdd9948929172,
      0x5d80979189f85137ecf6002864dcdf67a8d6956f8dbf3d036270d1a6404800003ffb5775ccb8ec922ba1,
      0xd262083870000080070bbf7fcf09d128439c1806dbd76eac2094f000001b388a3f70e2deb3ad34a3ec8e,
      0xe76700001fff6217616d3d757120d9e5e69493c7ea49b1c6400003ffe5e44c4037e3e7b5a400865c30da,
      0x0007ffbb7314137936420c5a5ffacf95ff73b4446d4000010000b632bfae0cf32fda12d3e2a6df1c3860,
      0x261935c5738f451b2f40fe91c68be9397c7f7800003ff643b46b30b317499856e74affcf6dbf745c9100,
      0xfbf5f0fef18327cae912feee0809360400000fffe0478ed216c62a21970e7e4012ea634fb78e40000200,
      0x8891146781c211edbc3ef20618416003ffd2de4e59b9645996e25e502290534d214c459305007fe74375,
      0x5e1ace35bb6581fd356b800000fff6ca94e1f7f6e92dec6738b308050574a9fbb00000366aaf7dd5cf26,
      0x39b2e884e806f5b000003fff7f6e9ed142d866a5335eb93963925f1cfda50000080010c04489398306ab,
      0xba479a63e000000fff4aa0fda04b76bdf55d4bdc25b85f7e6d5ad28000020007ec6798bc2f65f45babed,
      0x491f0000040065d3cfc783a7bf31459bd5bdac834e0e0aff8000007ff1deb33037d17cb4b3fdabf140bf,
      0x6601002e6890034bef83304c44005269f2f5c2d07da000001ffdde19819555a0d47efde5e180e96ca6c2,
      0x016c1ba92ef71050dbab2c9b6b03eae24103a36a00080046e7c66fa0300bbd5d26088a7acf8863448198,
      0xbf00989031ad1cbe6b7559ab97f7ffd7800003673182e75ee3b4bb159d939a48472d0f953bc882800040,
      0x17d7d713fde1cfd20f328aab3fd000007ffbbf499b82e37f4b7fc9fdcb3dfa4993047e48000010008a50,
      0x6f2b4926d99863fbad306800001fff71bb81772198866945e25858013766bcffc0000003fffd96cc081d,
      0xc8b8b0ee8383db7e00000800d5c7323e5ebb62fd459b94f3cd6955e69de9400001000a75dab63c07cf14,
      0x22b977020b000002001299268927cda612d41b19e4abb82b153cc58000003ffbc2adc954cfb08eb2d232,
      0xc9cb5b50007ffacebf0f0eb6f28e0ee38ef92a327efaeba1431ff00ffd721950ab3dc7e33af31cc04311,
      0x60001ffecd5dbc3a48c67e85f3d65f9f0e839410771aa40003ffef622dce6dd1bd84043407609cebd55b,
      0x00000000000000000000000000000000000000000001b387f4bbdbf8d56288eb5e74cf08e08c63461867]
  | 7 => words [
      0xc4c884454d2bf74c94e769a3514a00960e800006ce13aee7e585d4d5ea1a2b0425b8a81b1dadeb100000,
      0x54ddf2f53edfa51ece722f51f4e0400001b38411b83fdfcfa581685b9b1cabc7d9e192cddc00001fffcf,
      0xf8c1821d5b4feed71c9c013c00004000f852c218c423db62dd9522f7dd15ce16eb08000007ffefbf7c1e,
      0x0fb2a3a92351bfca5c000010000546d0871ded8062448fa57c9c31744c24854000036714473af85bebd2,
      0xb41bcb508463800004000f85f415ba1e03d163b4f16dca4102e04dcb7000007fff42444d265c1a1e243e,
      0x5f746af80000ffef0ebfd71f73646ac949c0cc436554c84a6cfb000036709d59c2689758637962104038,
      0x1000003ffba2bea36c93ecfbb05ce9c5cb837d18b130d6800007ffc04a446c56479f2b0ade7c57059f80,
      0x1b3854792c23aa1ff79ee10ba0ef00b3ff1c264f400002001b4abc84d32f28773b52337aebba6306c8b0,
      0x74f1186a5df537cbbc261101f64f734adf2000007fe90f33697c4cbfdb14e5604133ec131db36a2a0000,
      0x5b9a88d442b5b7bda68d113e31129400001fff27a9be33a2694aa83876da8110126f13e2070000040031,
      0x1fd51852a86d2ac739ecb8bbc00007ffae0c429f893621d62a1af547702e9cbb44a5e0000100071ed00c,
      0xae15852fc418a17b6e500002003a77ffdbf331518949542decf07f05248e0a1000006cd62abf116cc747,
      0xfbfe721dcee1580000800376bbfa4631912b1a9a0f0db0740051494e8f00000fffde1783f2a1c9317fa1,
      0xd8b15629000020045a8b3e161c5764a563979ecf8ec97e217531000003fff8a7a9122110fa5192124d56,
      0xd940000d9ad31779dad3278cdde5979d1975d154b4f16be800010036fc07d95f6b1785fe9bc817fde3ff,
      0x02002012a67f22d219c86b71a35c7bd593b16c688800003ffc31978bcdfac9b5646feacfe35290720d69,
      0x0657b7cbcb0f9d6c1ab729506d08cddaa6d90000100059e1714e33de15fe2edfca260e1bb27d3529a000,
      0x2ec1eb1f31440c089df0f2fd5f1ed1a00003ff945ff96d2019705239f1cdc1ac2d5484a147bc00008005,
      0x40c1a4ff80d23b3ea20f630ff8000100210a6a55409a26ecdc48d3745609a4df093b6400001ff798e08c,
      0xeb476346fde79183d58400004003b5d3b08efad5b50625aeea1e3cd17227020a80000d9b53630e1aa559,
      0x597f19173d155500001001de63e3aca41584c6bbbdb52830ea12c19f2120000200122cbffded2ad648d6,
      0x78aa53db00000400c464cf68c1f19a6fe35f78714cef990bc38a8400007ffa9f21a8cb83d88dcb87ac54,
      0x1fd00000ff84826968a7f7ec2f95bd7d45152e70e485870b00002015c266e28894ce18aa836ab9798fb4,
      0x006cce962f8831185e654e1a85b842e242cf61384880000802d2ad9d8f5d68c4ad77ed46166606317d96,
      0xfea6bd002aceafb86f70204a5ec42f7c9394be00020008168ca5f843b3951ebae99b01475abe3d2c7900,
      0x96006f87fa9ab56a904bb43104312b8d20008001aa16974b69b5d3ec25ac66bb6e6b15a79b2e18000fff,
      0xaae00e5eeb1667e8a4630c3795e00020022715704aa9a727604068bfbd7215cd3b17c810000400113b64,
      0x0b1d7c0feb849c155172180007ff4eeb88964ff1bcf44eac725cdb1305c6f652f500010030bfbee069be,
      0x1fa0c3dd0065e8e3ccf5ffd186534b15b583a871aadcc6325537eaa023b8000040060438d43994e33feb,
      0xb96601d4c000007ff5eef4aae9e948df90bf5cf41c2e700620b47600001b3847069a1d259d5ae87d1188,
      0x391b000020011b6629d1ff9771cf8314c3b81790b5954fa1c00004002e9a95964183d6f0f3167d80fc1d,
      0x0008007b21524f454a7088dd19e3f214bb6f844f59e00001000094b99e0f3ecd5ab3e6757299bca728dc,
      0xcd8439c2c9c6cf0e75cbba60c3dcc52752f5a80000400d4446eedeb91279d714e936d8df0d4eca42fa00,
      0x1db9aea044c802b7bdd763da2d4a2582000010004cb4713ab6932663e3a83e28ea692049e129000001ff,
      0x752a32f6266f3b4a58b13bcf16c1600400491cc185981e1f99d34e982b032a8b5830deab0500802268e0,
      0xf23fdbf1bf3512492af5600001000fa6f732d7802bfcec4d50af9f58e64d4384bc000036788d8528a802,
      0x1655c1c482b102a800004000eaf91a69bb930ace4b5320c773be339a4f8a000007ffec1376e827888feb,
      0x601835a0360000100142c791f7faf3204b7b182bff681214dc75f8000001fff68f250d060561b8854ef6,
      0x3814800003ff896ec9cf908b8f3df088f5be4f4ed2571161f0000080136aaf8567d6727945726dc88855,
      0x6600ffb9f5fa32a676581fd904f00ce19c30b2ba454400002002412279bb3bbdade5822e661c1534aac6,
      0xfd8a56cade93521215b6571e2fcef879a024276a0007ff9822f31129efe94cf57a196cf9c6ac3287e7e0,
      0xeeb561e5856a616df6b55d295d8cb9ee40000366e34b0bf60703a39dae701fa89d488d0b6b140280003f,
      0x47fcb5b79da2ca1dbb2204bcbff000008004ca6557a900951c0de8f56c92ae2f0aa4b7f800000fff6644,
      0x94adf277725e169ff43a2800002000d2b3fc676e10875d2db17b2d71e43065f86a800004001041ebde60,
      0x99d616a80d1e86f3000007fec45378abb5e2c351d43345e370618a060f1ce00000ffee9276201eb3993e,
      0x8d29799cb9800001ffe1ae466195c88c7a1ea22255de1c525f50fa600000400484482759cb1cafcddcc4,
      0x2a57fb500080071aa34abb9be8875ca2a2b4d6e3cbfa16d3e59ff010038b6e039895ad4ebe4b8f4f00b8,
      0x6000200139d2425a6f2938e774c7a000d447531ed5de2400040012f12fd2d7e911cfe803002ba9ca7759,
      0x00000000000000000000000000000000000000000001b37c83bd1dfb9c3fbea90db184af5f626599c773]
  | 8 => words [
      0xb511a28b964b846be84398c5ffcadc0c54000006ce0d6a20f637f31b26bdf46280f385872c3ceb800000,
      0xfe191b9270a3e494f898217ce33e000001b385e2bc19eedb28c5d689fdd99c9b6628e5192000001ffff2,
      0xd0977fdf313b0d6636e82a4000003ffec14ebb2757199f15eb5d84d85f4c09c4ac18000008001ff3a45d,
      0xb3111db9ea8e16e6a000000fffeebe7fe784a77f91cc66666a40a53b8376b200000366fcaa6bc88cd303,
      0x20720d8a1290000003ffea78778715673f348d5b3180c221928683700000007ffff530b05c5d4e18074b,
      0x999458000001001574e6a6d136ba22b17013e7b31770101a7de0000036709205ab5ef31642e8a0880ba6,
      0x40000040059818c201686f227665fbeba27c268bf10b000000080048910eee7516aa56d8790ec3ee0e9f,
      0x1b382d3a6bd2c131e8934c1df46df429a4860a24000001ffea685837625be2e105b24ef04804d0c731a3,
      0xf710a93a11d4f0e13ea52cdfc04963c924800000801866ba03a6fe698165ca0c6ce1caff22ff20000000,
      0xbb5420c4636dd410ba61c5d43de000000020015b9e06f2d775febe65e42b3c71f184806180000003ffbd,
      0x0d03925e4998a41c0334d640000008005a298aa0c555bc254fd1ccdb29582a855e98800000fff7ee0347,
      0xcebb83f07f59f419ff000001ffbce39341ca193ce582695e6e840f8a2f7c7ec000006ced54c6c6f5a643,
      0x7968e37595ec0000007ffd867d8eb0b3115b742d40d4c327103106d2c0000010001b3b494e32f64c9d23,
      0x841a6a9000001ffabb106062bf1dd9866a2b429c7e5ea0f217c00000040012c9f3da0e4c863e13678b63,
      0x0800000d9d8707b5acaf26fc10f644f7365a6c38235387000000ffc5145a133acf614908fd02d6cbf5d9,
      0x01ffe00769d550f9f6e95ceaf98d73beebcb3cf78000004002c7435da4156bb7b02e978426526dcf7bd4,
      0x86ea918711c47b558f609b56ba061e60e24000000fff80aadc39b7f9e2efb26cef7bb038b2f7e0280000,
      0x25967a98b3a4723eaaf64fb8f53b8e00000400862dd65f49f9207b5aa7f6075e9c3bbb9d728000007ff9,
      0x9cb55b43f90645002a47c291000000ffdff2dbb6ed6e177fad59a18a80678ef9cd9560000020089d7931,
      0x352aeb24221f93864a4000003ffc9b9dd0b62f450a9e01b9a63c6e6a4b2df01400000d9cf3278f26f500,
      0xc69eb01eb2349000000ffd7fdbc7ede84a48d14c2c28866534e6f855a4000001fff3993e42b8b93b5dc9,
      0x4ff66d0c000003ff0fbd0cb3e4faed9a7ff6e4cbe6be1334e2cb800000800498107cf3ba7c2b336836fd,
      0x7a800001008b69a2225c32c9761a3fc8390bea37ab6e2dc000001fe87457a98b0e0299586f5caa3bc862,
      0x006cf466cdc5047255296fa88afad3342708b74a28000007fd1937cf9c8d59e63c310f59ed2f8410b914,
      0x0b07eff2bf0a79fceeb895d08ef390adc74c7e0001fffa9e8c0554e46ca86675072324e5530858e84900,
      0xfe0c2d8b5fe843cd2f599fe757f6dadd20007ffe22b151d2229d8b9710a01c5fd3cc33b1558018001000,
      0x963599e9da6dfb669cbc2edee5e0001ffd5f6530d4d8ccf16b643051289c76ceb59efc900003ffed906f,
      0xab50c1be28ae7861de6b18000800c9402afebf3fbcdf5312ff81a83019cbc6f6b50000ffccc7fdda3889,
      0x90d816d666428553acf6002376b31dbf4a7cf6c5a51ce1e4a4f7e091170800003ffa2cd6910d99eae83f,
      0xc5d6f7f4500000800b87fcebe2846709f00a6ad91f3d6251017b4000001b382ebb1a4618749c7be5363e,
      0x373f00001ffeac700f5ceb8fc4efcb9b700f8f77eace2f05400003ffcd227f078f5bcee38ecf109fb4d7,
      0x0007ff5a4234b2cc9f2eda8a6b9c1529d87f539de5800000fffca6d467ff49bcaaaa0234928beda67d9d,
      0x37b5ab62afbda7259f69d429c28fb75e1cfcd800003ff18a2fbd27ba6632b9a7b0397d9ac6181fb2a900,
      0xe9edefd4e33665a1c37ac183bd718a8800000fffd6d461e78b6222d045ab1381cda526cf4ef340000200,
      0x6d5de9ed701bd0301d822da1c1416003ffa589742ada9e03896b09f96c8ad8116dd7ba3305007fd92fab,
      0xe0ebc305e83428860506000000ffed9a5095933de226349be8aed83ddd0479855000003667d9ccee97bd,
      0xeb4a9c3bab27981000003fff4c25879774a12ab7b89609b514e17c1e0e17000008000e2d6f8033815f09,
      0xe3f4b5028000000ffe872994c464aaa3a2ab6f36e732232d097469000002000c8da0b9bc3cb490eea98d,
      0x619e000004007811856a907a91eb337cb39b7099e3471ee98000007fec96f6ae4cef8fb73f5d31d93a5c,
      0x6601004e915e63159d0e4e1ff3ac66d372ed40622eb000001ffd8de873525a8f94b8751572c6b1857eca,
      0x032110df0b0cedf1f45e155b7bffff097492db6a00080078a4c8846d6bde82ebd3d245fbb32da62b1298,
      0x0c06135ed02b16c3e03d22bdc72171170000036733352345616da9fe09bc1533a3701892272722800040,
      0xdabe6a2261972f6b05617f9ad4f000007ffb577579da1606788d87047197c4c38d00b638000010007a0d,
      0xf892e163a9e8385ce95f0000001fff164dc9a9951ffcdb8d4cdcfefc647f4eb827000003ffea4c763528,
      0x1e32dc741b4c451c000008015619042ad24c26f8df7c60623fab50cfc6dc0000010015e5088fc975c9c3,
      0x25f6bfb79300000200221147bb4d429ff9cb258edd9c0a86295f8d0000003ffbd7b0416c1c099195431b,
      0x0287fb50007ff9093cfe82e3e237e0474e84b50f4d1f6855481ff00ffc4114226dcb89889688de854173,
      0x60001ffeb6a506bac518abf7965c11c3da7ec396b033a40003fff53c461b3bca5f914906db38b7a13cb1,
      0x00000000000000000000000000000000000000000001b390f3827a3968d2433157ee306dc56b788bc9b7]
  | _ => 0

private def rem9 : ℕ → ℕ
  | 9 => words [
      0x3f8e9236eed087fcbe49810a86c85ad64f800006ce20f6024b8d44e052eea5d05852e52bb9ad5ce00000,
      0x16d5023e133e7a4490d4a96b4681200001b385576f28ce69f921a892df6e98e622880ea07c0000200032,
      0xc3cebe8e2646163ae7b15df40000400140f9d9dd57fe8d0bb2389cff6d3f6f52f94c000007ffea01f643,
      0xe4c29bb5b48e2d1e48000010001678f3e4b397c1c9ad23af18902a4bf67502000003671b3c38081f1921,
      0x2f06573f9ea800000400128a49d65e42a71ab693162352b17b360d9be0000080000837d3fc8347bad0d8,
      0x8dfae2080000ffe9874327f7c753de5ddbce714dc4de223aa5990000367107444a5c150cc119ce9b0238,
      0xe000003ffabf214564d77bd4119aa1114b94870192dd05800007ffc5ed9d96fb6dd62706307c4401d912,
      0x1b3895e593713870b72cd3a2a0a83068d2bcf78f400002000efe33c0abd922fa1ca35f0bdbf3d0af12c1,
      0x19861bf4cf3b9ca957bea7dc7d85bb0b6bb000007febc5d08d36dfcca02384b88e8df8c18c03f20e0000,
      0xbdf109a3ed9569c0776351696ffa3400001ffea7d5fc0e5f44273d81d9be6d7bdd846d86a68000040042,
      0x13a774f3002119f6d89403fa400007ffa9f6b3d2a39dbd25dce492c0a839be460f26c000010007b4e27d,
      0x3fa61aa3db730504ce300002003a51267af25b2704791ab7d0860498bd08f11800006cd6b06e6d2c47b1,
      0x46581430ee6598000080016b85345b81cbcf6dd56e9d3d0408fa9a321f0000100000190804cd01f2d020,
      0xad3089eb00002004e84609fb3b7b620e8f7ea9560245003351f3000003ffec1bcda68fb73d8924d354c3,
      0xfdc0000d9b343676197116bc23b93d4a1fd1eeb8caa328d80001002f1475cb9fa0c2e17d90e8ed5e57b7,
      0x020018a2835a3c1a3a9fbc5b64c6b2875460e8320800003ffe60e636a9724a96b7a0ffe8bcc2383ea159,
      0x035f9be5c7eacd637cde11d7b3656d872f8300001000613b4a483e86ed534f9f509abf42369b8061e000,
      0x900a367730c6f2feeaf7f63a674075600003ff85d1d0fea794265e683b363efd17188f92215400008006,
      0xdb5e9376be8536054172d4afc80001001a3c7172b8734cf2d3ba22d0db56d173f7d6ec00001ff9471803,
      0xe1eccc38ab17a1c25fdc00004002bb211d4808ab44e0e6e4da87495f660d9b2280000d9b959af6eea3ef,
      0x53cdb16f5fddc50000100222326200c4726af7d9b3bd6e34ab4d9ccf3a2000020004b9dee22facff61cf,
      0x8960024800000400ef56765418ceea09fac68d1cbd8cc6807be72c00007ffd5e63cab6b1f9008ad5fd52,
      0xc1900000ff879eed707b5720f47620efa55980721a09c0dd00002013d350553315112261fecc4dd9db1b,
      0x006cd1cf6b9e018483e331e800bfe8a29586a657868000080252e7a297f040045fa9fd33d791c747c232,
      0xf86507323c8264e2f959a6fb5cea60fc65ca3e000200021428f6adee7b4b4065ad11d9fda1d01ebac100,
      0x156040fb42d797e187181f4bd3978efd20008001a8a3deca6c3c73438d207ef9ce72b91ddda218000fff,
      0x4c22d37ec353a561c783f16511e0002002a0910ac1a844cc0e482088f35cc7e2e2cee4100004001682a5,
      0x9109b96bef19f6d68ee9180007ff51cac6c0955f928eae1cde9fb731e00a84ae150001002a39367c52ab,
      0x167eab516684a0f78cf5ffec38a8ea160198110df5f16940207b638980d000004004ab2ef93b018cc707,
      0xedb88ef8c000007ff5c3c685ff8c9781f467d1d1e7e17fdacbd45400001b38aa478127d0fb6728b22e54,
      0xbc3b00002001125ab923fe18208ae1b76348c069ee3ff8ef400004002a49429f4bae48563d7c526fbfab,
      0x000800aa17625c06f82c6bcc52b3959476e29b13c50000010004e3a7bbe5fa04738d12dbb5c1519d3ca0,
      0xcd30dec481e9045ef4e1545c3aed047514ec580000400bf19041b5173bc492cbe57e3c37bf2471ac5900,
      0xcd52f95c472976dfc1f59efa479292460000100001632fa1ffc461be129eebd57dfa12469de9c00001ff,
      0x13ff08eddb5ddf5ebe7f49be49c16004005524396c51bed4fde874a371dd189aa6b38e2b05008022b29e,
      0xaba1ee381f1d3be803fa200001000f89e31f5b11785b18fbfe886fcb6208fbcc740000367876c86564f9,
      0x27eb745ff68941100000400070e601c2a46e820d674397c4be7ca14dfe7b000007fffce92740fd873172,
      0xd49160569c000010013f30130af9f7730eeb79c7d09fb703e7d310800001fff45c49405e4d20bc028d82,
      0x0b1a000003ff9d0a718d525b56b572dc60a4652dc3a657dcc00000800e1ed6faa48fb68776cca51835db,
      0x6600ffbf92b7cfff437db75b7c85d08ae76dc9b42bd8000020021bf9149cb9971b1d4ded49cf758833a9,
      0xfcfdc9d1ff71e7689a8fa7b48afd8565938d326a0007ff95af3af8803c7cf65ab7f2927d92538d36e700,
      0x9d39cea0b9b8700bc5e58e3e993e76a4c0000366e54fd62dd1a2e44ea384ee90d93dfd3b4f16ca80003f,
      0x701b93733bca1a99170a16c389e00000800394bd6d25395d055e60852a1d9501dce6706200000fffb1fd,
      0x240cad4ff8b8ce8ee25cb000002000b33c7c63d0d686c1c95aa3902a0679e4270c8000040011422e97cb,
      0xbda94288ae0f37e3000007fee13aa43130b5bf2ee739bf3e8cc256c5fcbf400000ffebcb5ef66ad934a9,
      0x60ed190872400001ffe10195f3dd43c890965bd32901b9a546522cd80000400312478f2902313aca5f39,
      0x2873cb50008005c7f7915044b42ed9d49c10f3edba6e17a2ae9ff0100312cf495be507687f2ad3fadfe2,
      0x60002001068b13e7ed8de2a506289bc4cc8471e4ec27240003ffffe032c9502472712979885d74cf547a,
      0x00000000000000000000000000000000000000000001b3799e1494880d60801f4c7f0d85e450be7d629f]
  | 10 => words [
      0xa52845f06284f187fc99f40bcf1d2b0e0c000006ce0c1b0f585b9c010c100f21e96f2c72287b99800000,
      0x28666e2b2c0af159299d27ffeb1b400001b3856f9c59cd5ae4761a12017c4d110e779d51e800001fffc4,
      0xb5bace00a5a20e821ef462f800003fff302e1903dc331b41b34a76a018591beb1856000007fffcf4e7fc,
      0x8c18236ad36e822bdc00000ffff88d0f60616177dafb001d59b2fb29b5215c00000366fb1f2e5089d870,
      0xdf0ad83eacfc000003fff3a03586e04dd8c69056acd6443ed31b1eebc000008001041b3424e60c69c6bf,
      0xfa05459000010012338950e6713f460f38aa604baecc7402689200003670343c02436101c51c60a9cc49,
      0x20000040039b084ca7b3e1bdb4998ad5023604cf547c77000008001febeb5d0392390b20dc3940122044,
      0x1b38124f8782c780da996c014fc9d4be0a251399800001fff56fa499fd13882840843846c9fd8fff7bce,
      0x851a8164dede10b260d3e3d8cc3de0b7cd600000800ca7fb3a7ea443e57756f444908f8578f64f7c0000,
      0x2e9eee0c49cfb2805652d6200ab14800002000df5e3c15b34167d7210f4b3ab12b0c20c986000003ffcf,
      0xc51fab81bb0a2cfb03b9492480000800521c261d3b43e2981f01d6054d34051845bf000000fffaf90225,
      0x0b3ee3bbf71727b443600001ffd8374de14d23ee15fa229f5caa44270d9a193000006ce97478c20a85e1,
      0x2688a5a6f7427000007ffde9d3e5d860a6932ace2b641ebeb699f7285200000fffe18a88ffad0378c050,
      0x851ec86e00001ffbf4ce696e10da14626047cef829d332af20990000040004e8e418785ed9895ca34a19,
      0x1f80000d9c7c0799cc556647368794513adc841fa05323b00000ffde4aa285d3a71d87bde46e9c79eb29,
      0x01fff0a8daf054e8afc7371c6995f6d6fc8d5b6da000004001b1c48c4e0f11501618f326d9aafbe5d771,
      0x9af464f4e750d053c81f3a4e7faa59a10a4e00000fffca21d03bdf8bcbf2b2f792c64555e839ee50c000,
      0x046a2717bf2e3dd5cfb68900769c86c000040054c6d6689b1731fcc8fc7daa4bcb02aecfd0c800007ffa,
      0xe895df4b14df32ee148db934d00000ffec0c0861ad30491839a91061a5c59af6b42f4800002003fed777,
      0x7fc7feacd82cead9d45800003ffe4139bdd615db719689a0671233fc54bc788d00000d9c83a7ce9af8de,
      0x6f8ef0499e745600000ffee92c80470d591a9bf27a06cddbc8ba81e8084000020001daa53b33b3a6c029,
      0xc920a96d000003ff4e8555a7a1dbc8af7faa99c7cc520acd707298000080004e3e19c74fc49f30a41b3e,
      0x7a60000100537c5816d5d70fe5e00841238e35ff0687ed1a00001ff31579cb909c89e6c2fc03be1b7bdd,
      0x006ceb29fde2d7f1d92ec25b78fb5566a190adb31b000007fe71b3c00e4f4722261d6c9b9558fca03dde,
      0xf5d1456164a391490fdb6452940d2ae31aeafe0002000027075501f476bf77c15bba34bf043d1b2a5900,
      0xb5c4cfc26c1ebbfa26ad00bcf610a17d20007ffec7d79ae85ce36840ee7a687be967cd3b6d5018000fff,
      0x90dbbcfc85411a808f694320dde0001ffdfc4663105513e3e7acb287d091ad44373c6f900003ffe8caa0,
      0x444b6a73aff5c985b5d518000800677a6d983b71cfd8848dd7ea8c9c0bf1ccaeb50000ffe2eb3e7e1bf3,
      0x4c986875cf9a213f6cf60007edfe190ddc42e73194efe178a16afe1cfea800003ffca3a1c1e89e80e87e,
      0xa029707ad0000080070cc554031547ecabaa01198692619e8b47c000001b37f96688580896619ed1ebfa,
      0x0d8700001fff7dc62c05d9d56214cb7d520d6e6c6d6524f5400003ffe793c87b5704e7798da2b77a4d40,
      0x0007ff8c724f036134b38dbfc023e15ecf215c4fa3000000fffb42114824c96f75d00dbcefc9d3129613,
      0x23e2c8335b7fd3515a3d89760a6a44352a6a9800003ff8991923306edc2a75109dd0b2effb4385e27b00,
      0x7b6a1ca27d67930d7d1381cbc44bc85400001000147813e43f127281b2a269b86c8342ccae23c0000200,
      0x6805036be826573b95f1404c44416003ffbfa755d23c3ff5cf0a56f42d0d6d275fa0103305007fe790f8,
      0x65ab7d99ea50cf8c5923000000fff6bf973ec8e5a893fde6aedfe754dc36b782500000366b36922ca887,
      0x9319daa0e4941e5000003fff195e4bbe05c83f1fc581e614c7d351a7116b000007fff6c85dc758f36c63,
      0x39c64ceaf800000fff24a85522db571696e0d09943d9e41005a2668000020004a1aa4f688d4dcb89be53,
      0x3d64000004003de603816635e17fd6e0c7defa0d82925db94000007ff850935a19c93388be1646bd579d,
      0x66010026908e8a660d4ec9c2c765a7e7e9ac02bc130800001ffed7b4a4e589c104c0fcb3e9f53ecb246b,
      0x023a5b32a46f0c0862e6962738524dd44d5a576a0008004212f614684472530fa5d085b49fbb449dc118,
      0x2c89615d457ee173c44be252865cabd48000036729393eb15c076c5b4a902f85871ba9332447e2800040,
      0x02524773ced7456cbebfca9e6d7000007ffda4f6204df09cf15ac38a21a449e2048179e00000100039b5,
      0x677a66b4f963121c416d2000001fff83082eca52cb86a6dba59edd04e301844c4c000003fff446718d6c,
      0x24bd847e809b48a200000800b096c9e0a83495f9ecc65797aad1472f64ee400001000d0a8f973ee457e0,
      0xb4a596ad0b00000200176b3debb189812a1715ed8c38b1fa893184c000003ffe3db337190016f4ebb843,
      0x426f5b50007ffb7a0e16d7400cad868121cddbf2e0471152511ff00ffe1ed8d33aa97482b8dad0d99b8d,
      0x60001fffa3c3cae97ee805d69bbd1cac9a4c12c0848da400040009e8f4453595b621353899c49642767c,
      0x00000000000000000000000000000000000000000001b38f17f604107d58c68b51bc7804754cc2808917]
  | 11 => words [
      0xe1d8fbcce9171cbabd6667ce03ed0d7ab3800006ce1984dc1b852b5dd23df7fb1613511e7370b0000000,
      0xf46fc48960639ef4d03b894cfffe600001b383b1bb3f1a925bcad2c6dce4ac878c140cb85400001fffe9,
      0x014f8cd5162aec42d1489784000040001b07e03bd989d8b93b62179f5ddd9efcd31800000800187d0c04,
      0x1c966919785c6ccac800000ffff39a05f517643eb52bd5c37468f499b8a324c000036714444a29c1e7c9,
      0xb877504f401680000400040e6ea1cce9fe46f8bc3f56c3620aa819950000007ffd4f6355d2c0bdb1b457,
      0x146048f80000fff79e60bea2b20c70e7517aaff0de1f617662fb0000367121e2f92532977facd6c1946d,
      0x1800003ffe3c81c569ab52c15c97426942c8cf7ad03fb1800007ffe651f66cf0d27ec5947c35a9b17e78,
      0x1b38e7f67a88c60ab7ffafe20d471b7a35cf18acc000020005e10be1ead2ceeb4b30841f3f643c22c73a,
      0xb4f1e77dd03dd9ad5e03008676fe528fe5f000007ffbffd2753da0f17e55d59e53b140115b186a700000,
      0xc63477d2f3e1b269bc04dcbe87fe3800001fffcf1bb2ac11f02512a0748219a66f6fb137fb800004000c,
      0xbaa823c124c2020de0a7aa8dc00007ff9f5fc770003e1ed0ac34cf8534e4e70915920000010004f4da9d,
      0x9f648ed081c8af09ae5000020019a6b9bfdaeb78b47ee555a129251aeb49cfa000006cdb040af32447e8,
      0x15dbfb75dd9cf8000080055f1165fa551d686207418fd811c9eed1480d00000fffe42d2babaf65fe15d4,
      0xb53c7965000020034fe695ca9841b831af1f1904cda62f7c8e53000004000a363be76d21f9a165c7a96b,
      0x6240000d9c885dea11a7e78ef90d165f754ceae4bc58c54800010018dbf2748d5d3e2b16935ca7907fdf,
      0x02000eb6c6ad241969a14abe32d404709855c45c9000003ffcf10929661ff1fa9ed65202e57564a92fc2,
      0x2f98e2889124240130c6aec08465991a6de300001000409c41ea93c95ba072eb9f4ea4096a4263d4a000,
      0xcfd2e859e029b09844044a34b6001fa00003ffd170b8d1670c1123665f96b66cb8a15b88941c00008006,
      0xf69bad650b00e1185f87d93e9800010011fca92b1dbad156c0f9bf29e0aca2c376963c00001ffdc46a7c,
      0x4ea339482888ba7d84ec000040002ab93263fe2a7013b34bfa3e1470299d328580000d9bcf60a41f7112,
      0x125dcbf1fd348700000fffe54d5cf2ed317038172a8f7c25d97c848e6b60000200043522cd4947fc5b4d,
      0xf0abb7d8000004004389186bb37c9ed99cacf859b3a1afe8ed7a240000800229dbc5df0f0486bb253d2d,
      0xb0700000ffcb60340f802c0ec36f7a20568ce372b57650530000200681a15c1820880ed9cbd91c7381b1,
      0x006cdf6b667d16fcc60faa5e356ad099dc67684cf280000800e41cdeef6c6f78c78e63346627b0a115aa,
      0x232fc5490588cb9b87c4c60877b9a22b4f18be000200020858a181085cb09cd63b40520a5079155bc100,
      0x4df64c4f6f57d45bbe778a6907febe9d200080000816f09622ee12bdad49012d4b1bdbe7f71a18001000,
      0xaa145e61583e7c25a20fd7795de00020012dcec2304b09448703623e9b14e67953b4c91000040008a1a5,
      0xaa72f633c955aeb9b69c180007fff3d68bcb6dfd2de844e694fbae95322a257ed500010012c1400f04e0,
      0xa5adc2359deae31b4cf5fffa3dd0cabd7ae914521af3a061686074b080080000400227192c2f6608510e,
      0xa0d1af767000007ffd9ede1b8919a3697921e0b1a29574560d9a6a00001b388daa2e449fab48cd2319f7,
      0x0a0700001fffd7c423b8ad66645f39eef292cfa97da412dfc000040009e058acfa6bc2649dc593e2fc67,
      0x0008001b3bfb2716a06afabc11aac3982e1130511a600001000709ff6639e5c78910a9700fc53bfe4ac0,
      0xe87af28ce2382b2784847959028bf8097c3ea800004002ba1e49116fd89d396b59cde43885c8d7f9ea00,
      0x7de11d2fecbbb3fe35a4bd414ca1f04200000fff8acfc731506f10a6fcd8e1701217dc1e2680800001ff,
      0x64a8465978403f9e2f0c3812794160040025b2512cc0923db53640c3987f10f354bf413b0500800cea62,
      0x94d6fa79b394970294e4e000010005684a2999cdbfeac6cc3a6472535eafaf2514000036730eeb5e8893,
      0x15a99e746c361f08000040022ed9bb06e3ac29fc420e1df3400d5c9a302f000007fffd374b67953786a9,
      0xc0b814ae4600001000b333e80db1d873a5efc6ade883c3fb02285380000200024823441c3b5b767a3ffc,
      0x1c7d000003fff5d54dd5506b34452b4ac22bda4e3854206d9000008005437af7220872c0a5cb6a4e7796,
      0x6600ffea787c951cb5dcf7a5aee6d7a9f0c8acd0816000001fffe1d3b460492574380b1be4bda14d7b03,
      0xfe93f9af3e1a06dd2db2c932c46657f36295796a0007fff39ea8f08b231eecbcc5b026a133ec58d94ea0,
      0x05e58a399bc290e1f609626225e6ae7940000366fbd0f6f5efa1110253e83bff097b3c3ec25ada80003f,
      0xd6b3692ad5f100cbedf1782093200000800260ce51e836e043fc58fbb6a96feac76d996e00000fffb772,
      0xd64490ad62cb096a3900280000200059b208903e3a85ba562dc1e9e383040ba665000004000ee2a26484,
      0xee77f4c537b0af03000007ffde0238de682edf6afe824abf7b26bd428f27800000fffa4c7de245f7f87b,
      0x4b1f07301e400001fff5803480ca7b1b3626e7f2403c808f1bbc402000004000406b5051d902d202e650,
      0x8b709b50008003546df0b8b1c34d1f720f0e4c0dd5c1ef39cf9ff010009d840dd754ef5263bdb0c232b9,
      0x60001fff445c46df514ac53fe564722936f2cd1de45a240003fff03a8057088c8985e6079060063a3d61,
      0x00000000000000000000000000000000000000000001b3837e9de4a7331c85edaa7aae0326a840352a03]
  | _ => 0

private def rem12 : ℕ → ℕ
  | 12 => words [
      0x96f605d1d80a9a988b5d0e0dbe7d055dd2000006ce1f7a86743262f68fd9b5edc59f2f81e301fe800000,
      0xcc85acbe0a982e4d6e0906d4d4c5000001b38b150d474e5d4254b06541c30c41e9905f23a00000200100,
      0xfb91a871445d4b34707d7b90000040005ccae820d2b6301b0707e120703ec9eb7b74000007ffcea16fd0,
      0xb7fe4b8930a0ec8c300000100007bc8402a7367115bac3a9e23ae04a5347cd000003670a7d1d87313f56,
      0xfe31f3e8cefa000003fffec90257fd48cc5224fda608bb916f447b19400000800504a7dc6ea3132d246e,
      0xb2131ba00000fffce72a838a231c41e78640308c2db70fa07ee40000366f98da7e9c7c405426fb933a50,
      0x8000004000a8d6982f0e325df8df18f4d94d725d04aa62000008004cf4fff397cc911e7d236bcf6adb04,
      0x1b36f857aac97b870d12f89f267ef8d64b1e32a7000001fffdb1117c81d8fd8c1f2544e08e636136f656,
      0x4b1b29a1d33e08045c30c99a6fe667ee324000007ffc990ee73bc0df8207203e874a7cf7eaa19bd80000,
      0x920a841ba0c279d9a8a0bec9da67700000200011eef4ac06dec914a0bb5f3156aa3a23dca00000040019,
      0x1a186521b55fda6099c33ae900000800a8d6b7cb917a30617e9f126ddfe8ece6f205000000fff25f9a06,
      0x0817625cf4107c2efdc00001ffe821a632781d8b2856ddfaa1b7585a60f4eae000006ce7b161fc15d11f,
      0x1b6270767bce2000007ff498dab9e1e9bfffdc76f0b3904e9ce3f844640000100130932b8717197318bc,
      0xa9a1f97c00001ffe5260815fb1c7c68ce8a04f52263e232bce9a0000040012b27fc4ea8311bebd453bab,
      0xeb00000d9b5da1a9616cb0896c0f9cd433dbc72a0d7a67e00000fff7ac8ce2b2ec143d2e143a1f646caf,
      0x01ffe3b53e61172d0685f052243e01367c893bef80000040050065b0161235b5a976ffedc932f10ce282,
      0xaff32e824dc69567b3a1a085626ee803a7a400000fff92003a80b4a5f4f43a8fe8c902029eb02c3e8000,
      0x9713d5c3004e112d7d344437bd4dad8000040013695da618035e98c37b314e8b0eabccfed45000007ff8,
      0xeabdbf3ed53ea00edd358717a00000ffe82c8eb8a2857305f8ca0617724d8c22ab360000002002c7d178,
      0x104bf225508f7af34e3000004001998b57cfd19a792976ab2a321b6e27c58d4e00000d9d081576167da7,
      0x3378637845ecc4000010010cb42e745e43bb7f7ebf4318bf52bbbe5d33800001ffd8198ee9a6602312dd,
      0xc3d216000000040031c86daac8dc2f414e659da08e83c77eb4c63000007ff84b4fd615c6119823279864,
      0xe8c00001002363c1047e5ebc6835bbb3c2b9b6c9268a6fa400001ffe6ee9659f3cf75bf8838c6be43cff,
      0x006cd8c5c26316c1b4606ad2c0bbb50bda622faaea000007ff9b19fafbc77d0ae53238f807fb824a043f,
      0xcfb26d2d35ff7b167c91d96b61916af381c37e0001fff96879f13e2c066488562c932b98d35633be4900,
      0x98c2685801751a09629c8a1dd545f8dd200080032a90f0d5657fd26c5c88b9428b74e66062f018000fff,
      0x782d77b22bfb24f4e384ee2215e0001ffedae7225e330ef81c04f738647d5fac576670900004001a6d82,
      0x4e6fb17bb15ed85178f3180007ffbed18947d7ef8f1b7f9d22f11ac7aa502501350000fff96a645f53ba,
      0x6a449dcad5adfe7b2cf60008fbd84394865afa35ee9d0000746ab5a92ce800003ffddef375a74ce16413,
      0x53868d9d1000007ffd0b8aa26ebc509975fdf97811c75070c870c000001b3815ffa13e1eccf851f090b3,
      0x0a8f00002001220863d3da74d0a69a02b04deaab48c125f9400003ffe78bac223102ae90512dd2d6aa0a,
      0x000800375f47ee8716750360ad5a11cb37e4090607000000ffee22a5f848c262a3e5648785c668c95fe7,
      0x18dba14b96dfab09ec406b21849a656d752b98000040029a1d406d6b75998a42f66fef5fce29c8a48100,
      0xb4c926d860ddb6489e2988ea696373e0000010011a11752521adc488e53ec6c8deedd26ac1e440000200,
      0x121cc20cadabcfac06ef693377416003fffc41d3d5aeee7bdc263184753adf6d4a333df305007ffd0979,
      0x2fc3130b40ddfbb9f4b5800000fff7605f813d135bd8120a6713e0157701d4bf40000036722cf648e331,
      0xe8b36a5d756df87000003ffbe9f0349be38a0872db144e0234f6b5eab753000008004d9eba0b586fd3de,
      0xfbe87aac9800000fff251bc681e635b82aeb5164db9b2fa08e1d7b000001ffff90d33fcbf2ce495835fc,
      0x76a4000003ffc419a9994c57970283c5a39e0d6470d532ff0000007ff90e476b657a2411891eb18aa90e,
      0x6601001ad992a4958b43355c6dae35a078c9a84c32b000002000e461b0ac1872d1bd5247d694583c0eca,
      0x0157d4276b36bd5c74742ab15206b7befa4cd76a0007ffd776bf02cab6ca6953c512ccfabc2adbb473d8,
      0xa484debe779ba2f5d4a4f680a942f20600000366f941bc742f1bfc1f2daa9dcf7e1185d7f51382800040,
      0xbd453f3a1adc6ca25167b81b107000007ffc01a5e5fed264f9566285af334beb8301e020000010007326,
      0x0f2bdacad0a2d717b2626000002000169a72225f64f3841c04d142383528805ef3000003fff0163e211a,
      0xb804370a2d414da8000007ff9ee5032d2566c57c1b0bdb98d136ef840a828000010005d25621525f44f3,
      0x90dfede7d8000001fff5301a6f7621f430554870c3b2cf08e6b4114000004002a71968c40a6dc3b252a9,
      0x616dbb50007ffdb7dfb9ee1068eeeb1c2846708b0c412ca4421ff0100070afaf5e36f2bd588200c32e77,
      0x600020024231ac720743d54b969c806ca940f3a6b867a400040008c47750b38c97d8ee6db70f9567bae6,
      0x00000000000000000000000000000000000000000001b374e23e185ac49baba5366e9e5dc145572cc997]
  | 13 => words [
      0xebad734c5acef9e51108531330b34d2cc7000006cdfc6e2eb497f852c39727c4ab0ea84f9f5abb500000,
      0x4b5d5a57e8cd26d6237f179286ac000001b379cc87731ca24cfeb4527bc914fe3e70f20ac800001ffe19,
      0x4e6699f79bf320c3ee24417c00003fff87d3fc40856b97b34cd9a7a93968d755f883000008005ed750be,
      0x281941bc9e1a16fc64000010003669ede54db895cd63efbfd6b38656feb66b000003670233c05a352f0d,
      0x5db6b1ff20e600000400089379e1eaa88d932d3ca6e00fab79a405ab7000007ff8f607e41063cd76bb51,
      0x711cf0e80001000b65ff5ef26cdbbee01caf7914ec900b5af2bd000036730a606c6f1955d1ba14588738,
      0xb800003ffff78d9f3eefc7cac24de95150e788e6cac68e800007ff69fe556a3e597625d61d3b286649cd,
      0x1b3a5bb0154cc98b9eb73d23e7e884c4cee469eb000002000c2d0957e48628550460a3f1f1511d04d860,
      0xff1d7d678e1ddcbc1778da1c858e943273e000008007a41aecc85097f4b60d8a08a4a1f1e5d06bba0000,
      0x48b28d2c711ccec1a83250efc23d1000001fff1760037ce162673c523635b02c7666cb7de0800003ffe5,
      0xfea098df68cb1ed0db7492c5400007fee44733821f90647faedb5252d4eebf64dfa04000010019bb5d57,
      0x901a8ac70d5bf15c09f00002001e6da1faf2d97d66a2bad4ae50a4fb0a14854800006cdb0aa4e29a92ab,
      0xb080aca31d5ad8000080100d3b431a08a48042e0076ea3923111a29b3700000ffd6ad3d25ed41298483c,
      0x30a1626300001ffecc62e74959366ac3894d0f6911a66e298fad800003ffa0cad5a63c76be4e3c6cb727,
      0xd0c0000d9cc3454fba43083c8c49b0afbc36d7abd585f9580000fff1d9e52c4d73dd5d4b3cfb8b5a89ba,
      0x02002e1fd8f12564a624919e544bd188c12f62fd9000003ff9d5a89a427e21f0e5895c947f776c508739,
      0x1a4b955501cbe3172c67e4c25d4fdf739bcf00001000b014336c26ad869bb5ce6f165636b891a5be6000,
      0x69f919233b798d7f1c05d115914a72e000040000b31591f9ae561c6c779784ed28c755063ef400008005,
      0x533ed7e1cbe2b6c23b26419a2800010023d9a1ba875927b8b2e37581ca6308f43a724400001ffb3a140f,
      0x06d90703f5dfde2cd5a400003fff107132667629ee735d557e6df211f75083e680000d9ac4d4ee679e35,
      0x1935b8afb5027100000ffedc06b82064af0d9aa519b94f404cd93029ada00002005a540b7d21c076ac33,
      0x1cc468d9000003ff8b8180395f4c4f80a9186b696628989cfcc9ac00008011cdd4990cfeb4c70a368f8a,
      0x62700000ffecd6ad058066a3b9672cdfd47239f69968f7d900001ffcd3b5d6f5c2975faf41c557513023,
      0x006cf0f4b24fdc04352cc1b76e7c7e88e1a13b963b800008001315ca62338693b9cf665c261bc9694cd7,
      0x126f37daecb2fd72258c3474d1f6503bc9477e0002000840a5902ea71e52674a63c9a8167130b6e1f900,
      0x62bc57b94ab2cca776a6e4c66017064d20007ff944d15f30df3278e177b765aa2e034d7e078a18001000,
      0xc88ad1df6dc96524d4f14e8779e0002002829513f2d4a7a8337c798674264c44f3ead2100003ffcb709c,
      0xdba63408575764b1f5ac180008006e28bb28467f41c195e4a0cc3ed0bc58b87eb50000fff43099bc80de,
      0x29045b2fdc81844f0cf5fffec35cd69220752e59f84de3240ae93130b70000004003205db6f1381c5ec7,
      0x1999dc8630000080070787fc39aaf05c2c365bf56f838d7dcba03c00001b3942fd72a6e72e0871f7929f,
      0x9c9f00001ffddc168a0311dd3ef6d6ce5ba529f3a31dd237c0000400480737d8702aa06d2908f6f29141,
      0x0007ffa79085f09ebc0def8170032bae31d085e79d000001002168a72b233bf40428109ffeb8de2bfc10,
      0xee1c47937cbde81956f577f743f0ff18359cc800003ff7b3149e960943235ac65eed7fb6e59d00be5c00,
      0xfeda35ba5311cd8b7a70cb5882d6ac4e00000ffed33eebd6294c2637946de96e2e6d15a5452f800001ff,
      0xb8ed0178d7c0f27ea31036e2a8416003ffee629ed84c5d98919d82eeb29f9b101b7abd3b05007ffc46a5,
      0xb851a4a66a6baa796fc8c00001000f4533fa90c661e9fb799421fc39579f3cf1900000366c0e5b95ac90,
      0x0d79dd74a969fe7800004005f85cdb1d45a0be9704a810be18f5d34666c0000007ff54b3e780dfe99d0e,
      0xc271af8d1e0000100117177000aa631ef5c37a887ecd974661960a000001fffaeed2f283b62cb95474aa,
      0x4ec58000040076f423bf10aa016777e326b320aa74509bd4e0000080084123baf984d81bc24678297043,
      0x6600ffda3b8dec9842e926fab4a50097a3ea1f0c54e400001fff967270345f0edfd0b37d3232d5592007,
      0xff2b1130ba8d1b9441fd97d920e2a6e3e2e7ce6a0008005754955f7a313c6c2bc330093561f41d4cd980,
      0x388b001964e67647d1222a47aa4e8aa28000036743f6d164a0914d375a97d291b97e68d154e24a80003f,
      0xa4b8cdf69873b2a568c7a102f040000080050543b444e076e32ec90ba31de77c23d310d600000fff377d,
      0x642d1c2ead8723bcdd6fdc00001ffef1e07ff294d458c11606b0ba9cde985757e680000400080c1d0985,
      0x92f53dcd725a47780000080093de1e052067163eedee79afae0cd45edacc200000fff3bae11513de8307,
      0x405954d30cc00002002265b818763e2790da7c411fe7e3f5f0dea24000003ff9f2a5ae7a17aed596296f,
      0x77e0eb50008001254c3f45598767b75363bbe3bd43a9e0e8449ff00fff3a56fcb97ab7fc6cdde991c543,
      0x60001ffc9000b075cdcca6b99acd29963a69f476bc67240004001ac3015b4ee8a9fd9284a492edbe2073,
      0x00000000000000000000000000000000000000000001b3a9fa59970eac0a91a74c04193ce75e616403df]
  | 14 => words [
      0x89d900bfb5f1a15b8597a48b9a0640500d000006ce11f458697a5835405ba6721c2e7833c0da19000000,
      0xc064ce312a6f833a598f1f824325c00001b3955eb1d6049925541bd19efb1d2110bb9628e0000020019c,
      0x3a17d9cef9e87cc35de69248000040009c3988c86a4ee6a445e6f7f7f6e71a41b222000007ff8181c517,
      0x866522a784ce47bfb800000fff53bd7eab64eddbcd31ee720ef00e01a7dce780000367196381a1f6d8af,
      0x8ed0717d5e25000003fff142c4d23b3ac88d4567f015d9498f225371e000008005b6ecae9604f7a4fe31,
      0x876bbb300000fff25457e12897a03a8eef05820c2aaec809ac5e0000366de221031506286e4f24b47248,
      0x4000003fff189969fea3958a4277a233fc967defa04c4b00000800909f96ca629d9bc80e809357e4057c,
      0x1b3682444f51e69b3ae21b56b663fd7596a62ddc800001ffe35f626bbfc879388f305636c77e9781c0ae,
      0x0112ac84ee4ade52169bb728350d31ce3dc000007ff8c6db18800ec02a98d99e1b00a2ac90bbd98c0000,
      0x1efd0d5b1630dbf1f1d5e6201a46f00000200167148fe2061992af7da611947f6e1692779b000003fff8,
      0x458fc2d2ef525379f0d223b5800008012eca20cf371ee863f4161ab267e9f745a780400000ffe649ba30,
      0x7485637fa79c377357a00001ffe53fd55ad803af311c5ff13590fd1ab83a335000006ce535740901fda5,
      0xe00257d5fc7c1000007ff3b204d4429d5545c10d2661eb4930210e7f4200001002bac1adc80c0401724b,
      0xd838bf7200002002b9896f54e1245c444166cdab946c0bf96c2600000400882f06884bfe2e46812bc1f2,
      0x0280000d9c3334ab4f710ee5bd74e8cedc4441db095b901000010012ae12c70f00f401822ec8af96222c,
      0x01ffd4bd01c7325302fa2b97ea87d1dd09476697e000004004966551ae84c831fd92d835249746ca34c8,
      0x524cdfe8cf4dfbe7fb3656b1b88c0af9fc7200000ffef1db63fa38f41167c5d3be06a9fa1ffc70424000,
      0x3665d64b356ac49f7707a3e6226f9d400003ffe8feb1dacaaf0db4a32770fd4f397a391df01800007fff,
      0x78205a1b6cb37d6d6525d933f00000ffd8f1ed1cd04ade3f0eb4104f616ab9148f25a000002004fcd198,
      0x3bc4f93c2a095972b96800003ffd88739ed5461ead62950287aa9d923848154300000d9d548fb9b9690a,
      0x5c92b60e587fd200001000336c3c4263b665a2058fca8af07af2b9f884400001ff9b0427a1f665c4a007,
      0x30deaff50000040069a2ec1e06a98ddb19477aa8fe7e11d3ef1f0800007fe8ae134686d90add826c142a,
      0x4a200001000101834c7bc86c26297fa4041117d89e36ef5e000020058a73f8b0223970e97a0dd3981102,
      0x006cd5499d4a9acc444197d8fe8c013f5de7f8076d000008001011f6bf7ed761e2705746acc77da71755,
      0x4e5229086bb1456f95d3056a0ccd2da508b1fe0001fffbf1bd850be9a10b4743a3f5d62c79bddf212900,
      0x33e6fcbfc65cbb7ae1abf08a59fafabd20008006a6e62711ad39a7398a2728dac5413a6a5c1018001000,
      0x558037dde98c24082bb9d8544de0001ffc56187f4dd59e7485a019d4726fb9a9d9f2bf9000040022bd9b,
      0xab7fa62c1a9a1a6ed7e9180007ff9b32e30f2cf6f581d91a7cd14d0328cfcd903500010014f0b36d2c49,
      0x6c0bd1ac15f3cf06ecf5ffef31c52a5634c1cb33cbaabbb0b2f3828da9e800003ffd297320b6e0bb68a2,
      0x3378d962f000007ff9837a031b577f4183fbd7f5958a84fdad6b9c00001b36f0d51696c842218446715f,
      0xf41700002001f5c886d393591f58adbbe552e155e94abf29400003ffa38930a06577bde4c1ab8c063962,
      0x0008002b9af54afe33c7d1520a27afe6826f11935b400000ffdb9d1c889d416a1bfaabead26186246e57,
      0xf8e47bb44ca0ba61effd41cdb26e7757ba3eb80000400953392568dc0b74ed0df24f7cb6754de4925d00,
      0xfe72018f4c9c2284ac615022ef46597c000010006c85c1137afbdfb40e011477ddb38dd0e38e400001ff,
      0x2672f01551418814e3eefaae41416004000112eb01ba153eb71b16242604e661f5f359930500800408d5,
      0xc49d82e3c3fcc6ba95c0400000ffeeaa7ebfa78d7ad92836c795328cd2e9f4719800003674b2eeb7607f,
      0x42a0edb3e1ec528000003ff9fd6ce52ade905865c497f7503507c93f06e7000008009962c64437975821,
      0xbdcb051c1800000ffee42a2464275ecb5667ca98d5152b47efcdc58000020001e29e974c16ac5f8faeb8,
      0x63bf000003ff8fe8a76afcf0445c6561bfa4aaefb1674a244000007ff9efa8390bf38ba9edd81a9d762b,
      0x6601001ac8449a75fa6e4ebbb34af1971a2ac672cd2800001fff61b541d2e66e6d6adab8e92773ff64ae,
      0xff36deacf84ef1a8d818269b412fc49279a9556a0007ff883427c300f30487ab4ebafcabf8d212ef6498,
      0x7c9ae5d145114e761221ae5d25eaa5f200000366c7ed5c2a71a665e9ba2c8dcaa89e9a2092c47280003f,
      0x31d65adcfdb282ce2360e434737000007ffd56c7c9c4e565989cc7cc1260ec214ca8b66000001000fe2f,
      0xf5c6f2b044af82623deec000002001bcb16cee2eb2bb14406094b857edf4b61ba8000003fffb18515db8,
      0x138cd3f914467796000007ff9878f3e9f47610ef483b34bdeeb192bffd29800001000d2f1799fdfaa85a,
      0x359b18405a000001ffd9423b7290a057b2425eb588368d967ae8dd9000004005debc64112c6cb001a0b0,
      0xaeafdb500080009c332cb637d0ac2fb209112017124bba22571ff01000472266dcfdaa1a194c25b15224,
      0x60002002e8edfc00b3fb386dd212aacd72407888f7aea40003ffc0fd264703a7f05d41d515c5bc15b217,
      0x00000000000000000000000000000000000000000001b360db87810d50048fcb1b346b76e34f0a7c9df7]
  | _ => 0

private def rem15 : ℕ → ℕ
  | 15 => words [
      0x0a79b4fa3661927787ba5b6330e8fb5aa6800006ce47c8ca774a9ad32c850cecd57468feda6d92b00000,
      0x97b618c73df34129efdc711e4fdc800001b37950a81fb77536f338a3b08ca5b4c93bce0db400001fffb2,
      0xcb47cb0324790bc63c34661c00003fff22bec2e811ae4686e9fdfdee3f7d9718d2a6000008005d0ad694,
      0x1b20313ad8600d8b7200001000d5741591e56459cbd86dcba374723e95154340000366fad90502a2a2ab,
      0x1c5320f242e3800004000b5efe938cbf69f86cfc1601896e1d98d4421000007ffdb19b255f4baec301b4,
      0x9fdc877800010007fa19ba921d2612599dcb45b65964936b924300003672849599958d97e689d870e67b,
      0xd80000400106ba67b8929e8c2567394e042515ca8bae6a800007ffb785cb8b2132d3f8d6d9ec9059b0f1,
      0x1b39546f5dcb1bf8bdabc607723076562deb9ce14000020016d18fc9589859f451ea1c352550ee5cec7a,
      0x5900881559d39320e6de9ad00e709fa1604000008002b521866bade88c4281274d281a4c5de047980000,
      0xa9707d663f652f992eb82ed26a5ef800001fff1959e7f6d4c7e9890b8819ef36f5d1fc2535800004000f,
      0xc1507dfd8f87afa9684aab0dc00007ff5e12ed98782d2f2bc9cf0bfeba1378893a23c00001000b7d4b26,
      0x95a6fd5ecaa1612efbd000020007bfd365cd6ac1d4145419c4150874b644083800006ce05d68173a357c,
      0xdf51a28572a508000080034561b0548e6081f8a2b1e48cee2bc27453f500000ffe8d71fa5fd49932947b,
      0x5407170100001ffe71b8cccdd7718fc91c85ddd347d7ce05b6d9000003ffa633f61eded63eac662fa283,
      0x6140000d9bec42c65096b039be5edd09e01148267d05e8c80000fff8ffd21188d11a85bb00fab9a13e0c,
      0x020012541359998110ff0b7bbd3535424c2dfda00800003ffe70c4048c1a5520a7570aeaeedc2cf0bc62,
      0x0f4af4f220d98e82bea795c0c32fbe07cbcd00001000e188333f026ba90dec727cf94d0749356d48a000,
      0x0fc7e2fa2419864302746b854611f7a00004001c893320ccedef53984afc153609161fbf844c00007fff,
      0xcbab741d7a629f4ec2aa3b58d800010016249fa4e8bba5ee44b7b5b5ddd9c63be2fcec00001ffd852c89,
      0x27b5a2c5601289591cfc000040037c7a311958d176d4b535ea226870689251e480000d9bc1cda49fa60a,
      0xb4104f6a8c2f5500001000875dfe0ce0f144aa846ac4a8c7ec367e570d6000020038a6d459c798b5671c,
      0xc0475d8e800003ffce021a4daac215138c24b57f298b9b25e4eef40000800f53eda7e9ac79356340e234,
      0x2eb000010004dfd0cff28bf8816bd650cecc0bfbed0a70f300001ffcbb65f1cb6e0c52803329556c9762,
      0x006ce537596f9ca3f6f27a226d14a939d78a9956ef800007fff6d4ddd9206f1f1252f9d1deac35903719,
      0x7f81b46c166c44ab5b5efb6bf8af4472864cbe0001ffffa7099e4665e090cffe7aec0c6b9731cdfa1900,
      0xb9557beadb56ceee04580d95f6c8816d20007ffbadfc2d6297bbd82116dddfc1ff0fad57484618000fff,
      0x6bae05501fb478a1902f8010b5e00020025f3a0512ee49b7aa15171c2f80f9f449adbc900003fff3d8e2,
      0x4a211d87fb394c6cf48e18000800295102e59e727c92d0fe12045c963b9defe7d50000fff398b572afee,
      0x12dcd573abacc7d2ccf600134bcbbee945a28b6ef69ab9027a6f7aac4ef8000040013e326bd66f21f658,
      0x0b8b5200e000008001f973baa7b0ad5fcd226373d28bf071a0a12000001b3910e2d3421502151466ef71,
      0xc96300001fff14fb009a1e0d6a864a972e8ee9f418f5d8f6c00004002f35d88b76b27a481649af003b28,
      0x0008000d67131d43b1082c188bf6da3c74faa8b30f00000100136b8977b0e7ce465b8de7ce91933afa24,
      0x0e66dd7cc84b559be7db660f0777e98a5296f800003ffb7c800f9ec077b9d6dd08640fc2d6c2b3289600,
      0xe00c5e875d26555f1921c338691ccee80000100027b8b8f5ad5333df76c7d1e9042adf5376a900000200,
      0x95596eb2e9eb48f392f2a84695c16004000e215f3f72283aa57bbb3c0c681a409435587b05007fff246d,
      0xae11bd3a5524dc47b6f7800001000ce09fd764b46432f1e414dbee4e4e66fb72100000366f603a968d22,
      0x1e69817f1c59c61800004003d404a08df4a0441175d571d0144809855a1a000007ffde7a893841b09b4c,
      0x798ba99b3600001000af9ab6dd087d105e8cd1fc69a17603065e64c000020006a7ce2ec2a025dba7ef40,
      0xdc8700000400314d7013644a1fdc959ee850f9439fea06531000008002380a1286a20fc15a65a7a46833,
      0x6600fff94a0ed38241711b427b56748d72fab929805800002000bc43a96ff9edb60f991e4a441d6d25cf,
      0x0124c31c26f6cb78b982a128c324ea89d1e2366a000800606a747e2896ddae5b389517d607d8b3f25fc0,
      0xd24939db868604f9553e15215c3043a6c00003672d1aef7fcd23090b98a9909386fc8a656e3e02800040,
      0xfe304cad1116931afddd2f20415000007fff42f56aced7bb4833b2a36c6408f17913cfa800000fff5253,
      0xf49f185737183cc290324800001ffeb1bd8723f5ca440df1964ee9e372a5cf9efc80000400011720cb8c,
      0x9cfb0ffa274c9acc0000080023471099098e3edbde2214a89d2cf23a229f000000fffa1bc4b9c6e7c4e6,
      0x64238935d10000020013f49352ffaa5465bb5361c15a3c64cef561f000003ffda885a7964409944bae5b,
      0x9bf43b50007ffe7e4e938b7f00d93f9049dd5efd9b58435e9d9ff010001b9a2f42b75c00c5fd30ee48ea,
      0x60001ffedb0204f151ca7e2d35f26af2dfc40e16053a240004002f6f2284b3b91f77adbc8d9a9aebd79a,
      0x00000000000000000000000000000000000000000001b3960c6114476e43f924715739d42e4207f3bfab]
  | 16 => words [
      0xb97c096806efaab82a1e40b3070720e160000006ce00090ff4ccecbec461b916726d4a0b19bb1a800000,
      0xee49544a1c8705bef10f0ae44756000001b387da9b75322dfa4cc1836a1ef2477f881ed06000001fffda,
      0x9d16496b3438f391db16bbe00000400035d2193f5554b97882078c47c89bb67650c0000007ffe7d4b3d3,
      0xd6ff8dada13840978000000fffad81997e3cecb785e7a9354b85fe4c9b2d20000003671204b8e6ded850,
      0x562d9f39b2d0000003ffff9f0728e7e4c589be49c104f84016edec5a00000080005ffc542d6ca6572422,
      0xc7c9a9400000fffec7d5a1e12366847dfae09c0dc23e818e18880000367037ed3353375831847430784f,
      0x4000003fffe7144407594157089804f77561fa22380a04000008000cdb51f94d13094309b52edb915630,
      0x1b3825d06c860152a9454b132e4cb773ede1eb68000001fffbd36e3c0129021410100fb7156d39246e2b,
      0xdbf43e628e7e1065e2f8a694bf7dc049be0000008000081dbc14bc1c860d989348179d47db6e44800000,
      0xf94462268e7e3e7fda3266806c9100000020004be610c889b35f5c2c6393a0fbfdc3ad8a9c000003fffe,
      0xc800b06fca59917ee98ee7620000080018135bb3158cd847de1006a27983be4375d1800000ffffb6ea81,
      0xf5f94a51440f1dd7c88000020000bd0d126a5c61f0d87320280336ac102d304000006ce15dcd3940c520,
      0x3c7284d1cba8c0000080004bfc8d1ecb299486645715e8949953b80878000010003f24b12652bb4aaa1d,
      0x3f03da480000200032fdab5f39e58f644f574e7d605704439cd00000040015bb028440473e2dd79e6464,
      0x3600000d9c39b638203403bf393901ca28585db0f21cbec000010000734e235e5e3db32d763ee0a0187d,
      0x01fffe431b36eaec1ce029a5d138a646b33eec1200000040001d252643d22a855c7446d231de2313d0a9,
      0x8adefb237d9942885d0d7b85aebc20afdd9800000fffc8eb809c37c7ce9bb5ed84b1e5d57cd2693b0000,
      0x4830f0d705f4b6c50720ea5d999acd000003fff8bd3b7d05a1b0f91ce67f8871781675c31fa000008000,
      0xe23cd6854a3e275bb8090c50400000fffc7c8e0c2fdc523341e9c3b0d69081891ddc400000200055c084,
      0xa15a1a97e0bf6a37ade000003fff13cc84377d2c287c71fec7e3a10368c3912000000d9c324f9a59a56d,
      0x4b432c2b9d2e4800000fffc5133b7784d492e79a314dc16de13d933139000001fff61f0ab813ba9c4dd3,
      0xdcbe4c2400000400072d8a90c1bdd7e8723e5c5627ab8dbf0912e000007ffcb3d204e46d147b87c1127e,
      0x12000000fffed9c94af24e5f7e344a1ada5770851d3d5368000020007848015a7c0b9d88981a87608672,
      0x006ce1116602b41163d8c73f2a041a1538d2f5da54000007fffffbe53b42e5e97cdebb1271e80477ddd3,
      0x26b112ee2c8701c6cf44ef61e9e5be89a1a47e000200005e5b61fc3504b72efe43a2f153911e17308900,
      0x360345b3321118cfe11a3ff4a7e9f55d200080014c790e4a2051b7780f3db133171a38c55b2018001000,
      0x67e714b2d6ad0345891a3164a5e0001fff9bd25a9e7f67c8dba0af4c52997cddb8d0209000040005de6b,
      0x1304eb003f73ac051bab180007fffc9762e2f796ac66bf786d2c8d7062dcda7cb500010001ffc9540845,
      0x8b5de9d4c36740e2acf5fffb655b5eb9c4e45baf61431ffff3cf1ef5d6c800003fffd610a97d3f1518a9,
      0xca0d55c6500000800016b813154f3155859d391b9ecdc8ccd1b91000001b3842711dbc5624f465d7b8a1,
      0x04ff000020003bd4d170d656534fec2553f93adc86120949400003fffac4f33b18d56fa4752c6f83cb98,
      0x0007fff68965c934e1e1872bfcfeca7fed7d7d5c8b800000fffd422b830428552092d6ce0bc1dde6750f,
      0xfce732901e818998341acefb5b2c97e36204d80000400091e99546ab948cd2ccd64ff5914306f9b8a100,
      0x6d4412c2b141ab64321cf2474a39951800000fffeccbc516340403d6d03a029a917264000343400001ff,
      0x18d6e1cabd18e38492839c9dd9416003fffbdbf90cd90edf41252e8ce235ce5fe8a066b305007fffe4f6,
      0x386ffdb4fa2ab70b23e4000000fffcaa7d70f32dcf97eaa5b16d3a0433bc9a30d000003670bcb63e2f7a,
      0x8b81305cb4a7cd9000003fff06f1858fdd3ce70051150b8fb95bc6f3c597000007fff672c456a4f2a9a5,
      0xd3d4ee717000000fffdeaceaa6ba810e7ee1846e2290ea1ba5bc85000001fffab33cf8a9510a3a891fc2,
      0xac72000003fffa3b8f7fcbbac5cba83816f7d16ef55a2ce80000007fffca5387938144243c65338fbbf8,
      0x660100001210c33dc074972b685ae5ab147b6675859000001fffd805dedcd0ce94e4d531de10053c135d,
      0xffc411edf5b4b17b0a26c5ad9d8163726b5e6b6a0007ffe9a350b3e666c4fbbf01b6f5b3b251d1c5cb18,
      0xf2cd7e7b649111570f6e1d908824e08d00000367061c8c706029883eaa62c62f99373046acefa280003f,
      0x99391a48a9cc5527f724f6d259f000008000a64c30de0cc6d06ad6e073be2e20c04a4cd8000010002440,
      0xcc3b77030b3598ab5dc2600000200063563cb05eb3319093ca41bccef1290cf8df0000040001d46aca6f,
      0xd403821cc7377df4000007fffc80d696fbb465a24f34b99b5729f5c9d8a70000010000a7a48f948ab81f,
      0xfc0b772d3f000001fffd1e5a4736f7950ece4b187098047f8a3e83c00000400035333a963e576212dfe5,
      0x5ad17b500080007741c0ea7faea5e9ed7e14d9c5b919b619ec1ff00ffff54a55f41d4b4633e4ff608d03,
      0x600020001ca5cb5b870cc4668560c20eb8426104c2f7a40003fff74b00c7e9bcd838c46a11686111d069,
      0x00000000000000000000000000000000000000000001b3834dc0af29a96454a6afad9939aed60fabae77]
  | _ => 0

private def rem (k : ℕ) : Table := triangle 179 <|
  if k < 3 then rem0 k else
  if k < 6 then rem3 k else
  if k < 9 then rem6 k else
  if k < 12 then rem9 k else
  if k < 15 then rem12 k else
  rem15 k

private def tree : BernsteinTree 16 13 := .leaf fun _ => ident

private def multiplier : ℤ := 3582227798200720468800000000000000000000

-- Check both expansions at seventeen distinct nodes.
set_option maxHeartbeats 8000000 in
-- Each node compares all 13 rows in packed form.
private theorem conversion : checkConversion 16 13 coeff controls = true := by
  apply conversion_sound
  decide +kernel

-- The two Gram products include all powers through degree sixteen.
set_option maxHeartbeats 8000000 in
-- Check the coefficients of both squares together for every pair of rows.
private theorem squares : checkSquares 13 7 controls rem facX facY multiplier = true := by
  apply squares_sound
  decide +kernel

-- Check strict dominance of all seventeen symmetric controls.
set_option maxHeartbeats 8000000 in
-- The identity congruence suffices on the whole interval.
private theorem pass : checkBernsteinTree tree rem = true := by
  apply leaf_sound
  decide +kernel

private theorem positive (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (mega9Interior finalLow s).PosDef :=
  outer_posDef (b := 358222779820072046880000000000000000) (q := denom) (r := multiplier)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    blocks conversion squares pass hs (rows_eq s) (charge_eq s)

end Inside

namespace Outside

private def denom : ℤ := 180180000000000000000000000000

private def rows : ℕ → Table
  | 0 => Degree8.readTable [
      [],
      [],
      [],
      [],
      [1600000000],
      [0, 1600000000],
      [0, 0, 1600000000],
      [0, 0, 0, 1600000000],
      [0, 0, 0, 0, 1600000000]]
  | _ => fun _ _ => 0

private def charge : ℕ → Table
  | 0 => Degree8.readTable [
      [1804519329658961639003280000000, -92769580426864856975460000000,
       1889301623888714375340000000, 1612134084878662810865400000, 927122329022355926460000000],
      [-92769580426864856975460000000],
      [1889301623888714375340000000],
      [1612134084878662810865400000],
      [927122329022355926460000000]]
  | 1 => Degree8.readTable [
      [-28761313711268838812112000000, 4377710690512370835624000000,
       597144452660002591344000000, -455346159586754438162160000,
       -10167184177270408472184000000],
      [4377710690512370835624000000],
      [597144452660002591344000000],
      [-455346159586754438162160000],
      [-10167184177270408472184000000]]
  | 2 => Degree8.readTable [
      [13583739299357674006560000000, 3721482793595251765080000000,
       -772821203014498758120000000, 45309089324448440290800000, 1854244658044711852920000000],
      [3721482793595251765080000000],
      [-772821203014498758120000000],
      [45309089324448440290800000],
      [1854244658044711852920000000]]
  | 3 => Degree8.readTable [
      [-2716747859871534801312000000, -744296558719050353016000000, 154564240602899751624000000,
       -9061817864889688058160000, -370848931608942370584000000],
      [-744296558719050353016000000],
      [154564240602899751624000000],
      [-9061817864889688058160000],
      [-370848931608942370584000000]]
  | _ => fun _ _ => 0

-- Expand the exterior border, including its last exchange coordinate.
set_option maxHeartbeats 1000000 in
-- The simultaneous entrywise simplification shares the rational calculations.
private theorem charge_eq (s : ℝ) :
    short 5 5 charge denom s = mega9KE finalLow (2 * s) := by
  rw [← Matrix.ext_iff]
  norm_num [Fin.forall_fin_succ, short, cubic, charge, denom, Degree8.readTable,
    mega9KE, mega9Border]
  norm_num [mega9F, finalLow, finalLowScalars]
  repeat' apply And.intro
  all_goals ring

-- Identify the nine rows of the map in the cubic Chebyshev basis.
set_option maxHeartbeats 1000000 in
-- Expand all nine rows at once to share reductions of the zero entries.
private theorem rows_eq (s : ℝ) : short 9 5 rows rowDen s = mega9WE := by
  rw [← Matrix.ext_iff]
  simp only [Fin.forall_fin_succ]
  norm_num [short, cubic, rows, rowDen, Degree8.readTable, mega9WE]

private def cross : ℕ → Table
  | 0 => Degree8.readTable [
      [-1718780440729461749640000000, -1742598484216076967480000000,
       4887195997858608634200000000, -1450093029420395079720000000,
       -81163074204835731108000000000],
      [-6223621431087149609520000000, -6192804295061217713880000000,
       756742523456822142240000000, -137648665988030597400000000, -9138128879616409272600000000],
      [-1109847911935374792180000000, -64510478025485975683200000, -244500245817701663790000000,
       136058655389124966498000000, 394895781962180511012000000],
      [523298655626327128548000000, 66828430482781103136000000, 103317061878560029500000000,
       -239649554678086573020000000, 233420852341555156278000000],
      [128763541937520343854000000000, 58672718693211859236000000000,
       6513293966073017923800000000, -1376840237829597581040000000,
       -27093232995911146864800000000],
      [58672718693211859236000000000, 108343636996242245598000000000,
       -3354204978241801603920000000, 6625875117100614495120000000,
       -21506584652339504117400000000],
      [6513293966073017923800000000, -3354204978241801603920000000,
       90264158037350004708000000000, -1409039009850181830120000000,
       -20624741270226431137800000000],
      [-1376840237829597581040000000, 6625875117100614495120000000,
       -1409039009850181830120000000, 84207023926293614346000000000,
       7102743167384621757000000000],
      [-27093232995911146864800000000, -21506584652339504117400000000,
       -20624741270226431137800000000, 7102743167384621757000000000,
       297921356401682613600000000000]]
  | _ => fun _ _ => 0

private def bottom : ℕ → Table
  | 0 => Degree8.readTable [
      [137925679432084953689280000000, 60242788479421803194940000000,
       6084860206488367173870000000, -1323295972793445585534600000,
       -25463315946752288536932000000],
      [60242788479421803194940000000, 108461471370878048623200000000,
       -3357106090768441251240000000, 6620689201028084980453656000,
       -21625440309705471102864000000],
      [6084860206488367173870000000, -3357106090768441251240000000,
       90266626354198929150516000000, -1409945907845030634078000000,
       -20635724362944230935995600000],
      [-1323295972793445585534600000, 6620689201028084980453656000,
       -1409945907845030634078000000, 84208564442449297708057200000,
       7113971881357794009156600000],
      [-25463315946752288536932000000, -21625440309705471102864000000,
       -20635724362944230935995600000, 7113971881357794009156600000,
       298156881516701038984152000000]]
  | 1 => Degree8.readTable [
      [-28761313711268838812112000000, 4377710690512370835624000000,
       597144452660002591344000000, -455346159586754438162160000,
       -10167184177270408472184000000],
      [4377710690512370835624000000],
      [597144452660002591344000000],
      [-455346159586754438162160000],
      [-10167184177270408472184000000]]
  | 2 => Degree8.readTable [
      [13583739299357674006560000000, 3721482793595251765080000000,
       -772821203014498758120000000, 45309089324448440290800000, 1854244658044711852920000000],
      [3721482793595251765080000000],
      [-772821203014498758120000000],
      [45309089324448440290800000],
      [1854244658044711852920000000]]
  | 3 => Degree8.readTable [
      [-2716747859871534801312000000, -744296558719050353016000000, 154564240602899751624000000,
       -9061817864889688058160000, -370848931608942370584000000],
      [-744296558719050353016000000],
      [154564240602899751624000000],
      [-9061817864889688058160000],
      [-370848931608942370584000000]]
  | _ => fun _ _ => 0

-- Compute the off-diagonal block and the sum of the charge and the quadratic form.
set_option maxHeartbeats 4000000 in
-- This compares all seventeen Chebyshev coefficients at every entry of both blocks.
private theorem blocks : checkBlocks 5 rows charge cross bottom denom = true := by
  decide +kernel

private def coeff := surround 180180 cross bottom

private def border0 : ℕ → ℕ
  | 0 => words [
      0x55a8ce8200ff1a7d2408cdc14b97c166c01f5f1f873179a5e01e3e18a003fa7242159b55b006d6190e00,
      0xae959c5181a2cf3798025eca77bad1fdcfdbff4f34005a00eb49b47867b6472de4c0080361b999edcb21,
      0x8080327a1d9180aefed81d29e5a003a87500c04f11646bb1b698007f71a357a4c47b51ece04c8010542e,
      0xe278eedb14a4003ffcaa35ffa94e597912e0c007d7fadd5cf3a3096a06f93400fe97a39ab87521922119,
      0xf5297777c80b9d66aeb28c00abc278314a173af6edd8258012f653bdd68fee7edffa79a002001ba3bc3c,
      0x36d435800985e107de0af0e48787b4c200eea08ae3770221cb1839ca8020ab465d0ea199cac4bbb02003,
      0x21e3b2abb8facb23101009c7d9d996bc3e6c6b2e200207e54c00f4bdabd872f3830055e7539f090635ce,
      0xd000fd4a5dddf202e759abaca30020a85d5d2b38a303459e6f30040055763d25ad70207e2847007fe6b8,
      0x9c1fa004b23e01deadce93b25cab70f85ff7003fb727862385dbec85750b600a475185e82abf13f74483,
      0xda8416dae0e73dc9fc1d300523aacda3ced8539cdd81f5007ea4e22444ffcf723315a8c0103af0de05ea,
      0xb38132003ff39c43b9bf0b697cf265100800e11714f9d04ba754eab900ffe388f0b758ebace37f62801f,
      0xe9f8a86370f561e4007f6e4f0c470bb7d90aea16c01055a32e8750cce5625dd81001fdc68d5e9311ed47,
      0xc8082ac902f182b6795c13358b80ff57c17dc858269383cacad020b79a02f512f122388bd9100510166a,
      0x1c600981f1400be6fdea0c4d9008362bea6002880bd890c27d8c877d26c2c03fb71b8572e6e2b4d92892,
      0x1d403013c4591aec6da600200608a64e15b8eb660bb9cc040146a66f3c45a8a8782091007c4f23be1a07,
      0x17f700020b79a02f512f122388bd91003bd5b9d2764b956e1f0bfee0077504571bb8110e58c1ce5400ea,
      0x25f41a3914f9219c03ba1fdae3c359a1b042c8fc007ab87c800e10151ff8a5c6201f0a8b14901b440660,
      0x000000000000000000000000000f86cb2f0c30e80e053c894c0105bf22891c0f7e0594e3b0301dea943b]
  | 1 => words [
      0x55a8ce8200ff1a7d2408cdc14b97c166c01f5f1f873179a5e01e3e18a003fa7242159b55b006d6190e00,
      0xae959c5181a2cf3798025eca77bad1fdcfdbff4f34005a00eb49b47867b6472de4c0080361b999edcb21,
      0x8080311e9cc60f27b794eb03598403a87500c04f11646bb1b698007f71a357a4c47b51ece04c8010542e,
      0xe278eedb14a4003ffcaa35ffa94e597912e0c007d7fadd5cf3a3096a06f93400fe97a39ab87521922119,
      0xf5297777c80b9d66aeb28c00abc278314a173af6edd8258012f653bdd68fee7edffa79a002001ba3bc3c,
      0x36d435800977fabab8a7c00379fca9ab00eea08ae3770221cb1839ca8020ab465d0ea199cac4bbb02003,
      0x21e3b2abb8facb23101009c7d9d996bc3e6c6b2e200207e54c00f4bdabd872f3830055e7539f090635ce,
      0xd000fd4a5dddf202e759abaca30020a85d5d2b38a303459e6f30040055763d25ad70207e2847007fe6b8,
      0x7cfa332d7cb901deadce93b25cab70f85ff7003fb727862385dbec85750b600a475185e82abf13f74483,
      0xda8416dae0e73dc9fc1d300523aacda3ced8539cdd81f5007ea4e22444ffcf723315a8c0104325b3cab0,
      0xb38132003ff39c43b9bf0b697cf265100800e11714f9d04ba754eab900ffe388f0b758ebace37f62801f,
      0xe9f8a86370f561e4007f6e4f0c470bb7d90aea16c01055a32e8750cce5625dd81001fdc68d5e9311ed47,
      0xc8082ac902f182b6795c13358b80ff45313f33d18a72121d9bd820b79a02f512f122388bd9100510166a,
      0x1c600981f1400be6fdea0c4d9008362bea6002880bd890c27d8c877d26c2c03fb71b8572e6e2b4d92892,
      0x1d403013c4591aec6da600200608a64e15b8eb660bb9cc040146a66f3c45a8a8782091007c4f23be1a07,
      0x17f700020b79a02f512f122388bd91003bd5b9d2764b956e1f0bfee0077504571bb8110e58c1ce5400ea,
      0x25f41a3914f9219c03ba1fdae3c359a1b042c8fc0079aa140f6f073c60989848701f0a8b14901b440660,
      0x000000000000000000000000000f86cb2f0c30e80e053c894c0105bf22891c0f7e0594e3b0301dea943b]
  | 2 => words [
      0x55a8ce8200ff1a7d2408cdc14b97c166c01f5f1f873179a5e01e3e18a003fa7242159b55b006d6190e00,
      0xae959c5181a2cf3798025eca77bad1fdcfdbff4f34005a00eb49b47867b6472de4c0080361b999edcb21,
      0x80802ff69bcb34475780d9c1afa803a87500c04f11646bb1b698007f71a357a4c47b51ece04c8010542e,
      0xe278eedb14a4003ffcaa35ffa94e597912e0c007d7fadd5cf3a3096a06f93400fe97a39ab87521922119,
      0xf5297777c80b9d66aeb28c00abc278314a173af6edd8258012f653bdd68fee7edffa79a002001ba3bc3c,
      0x36d43580096d9b6844a2f196fb51c6a000eea08ae3770221cb1839ca8020ab465d0ea199cac4bbb02003,
      0x21e3b2abb8facb23101009c7d9d996bc3e6c6b2e200207e54c00f4bdabd872f3830055e7539f090635ce,
      0xd000fd4a5dddf202e759abaca30020a85d5d2b38a303459e6f30040055763d25ad70207e2847007fe6b8,
      0xfeb807dc800c01deadce93b25cab70f85ff7003fb727862385dbec85750b600a475185e82abf13f74483,
      0xda8416dae0e73dc9fc1d300523aacda3ced8539cdd81f5007ea4e22444ffcf723315a8c01049e380d2ed,
      0xb38132003ff39c43b9bf0b697cf265100800e11714f9d04ba754eab900ffe388f0b758ebace37f62801f,
      0xe9f8a86370f561e4007f6e4f0c470bb7d90aea16c01055a32e8750cce5625dd81001fdc68d5e9311ed47,
      0xc8082ac902f182b6795c13358b80ff3400cdadf6e2dcc050c14020b79a02f512f122388bd9100510166a,
      0x1c600981f1400be6fdea0c4d9008362bea6002880bd890c27d8c877d26c2c03fb71b8572e6e2b4d92892,
      0x1d403013c4591aec6da600200608a64e15b8eb660bb9cc040146a66f3c45a8a8782091007c4f23be1a07,
      0x17f700020b79a02f512f122388bd91003bd5b9d2764b956e1f0bfee0077504571bb8110e58c1ce5400ea,
      0x25f41a3914f9219c03ba1fdae3c359a1b042c8fc0078b7ca3b8ef9d2ac22d7f4801f0a8b14901b440660,
      0x000000000000000000000000000f86cb2f0c30e80e053c894c0105bf22891c0f7e0594e3b0301dea943b]
  | 3 => words [
      0x55a8ce8200ff1a7d2408cdc14b97c166c01f5f1f873179a5e01e3e18a003fa7242159b55b006d6190e00,
      0xae959c5181a2cf3798025eca77bad1fdcfdbff4f34005a00eb49b47867b6472de4c0080361b999edcb21,
      0x80802efe175183e644487277a48c03a87500c04f11646bb1b698007f71a357a4c47b51ece04c8010542e,
      0xe278eedb14a4003ffcaa35ffa94e597912e0c007d7fadd5cf3a3096a06f93400fe97a39ab87521922119,
      0xf5297777c80b9d66aeb28c00abc278314a173af6edd8258012f653bdd68fee7edffa79a002001ba3bc3c,
      0x36d4358009667cb3d494c0716422763900eea08ae3770221cb1839ca8020ab465d0ea199cac4bbb02003,
      0x21e3b2abb8facb23101009c7d9d996bc3e6c6b2e200207e54c00f4bdabd872f3830055e7539f090635ce,
      0xd000fd4a5dddf202e759abaca30020a85d5d2b38a303459e6f30040055763d25ad70207e2847007fe6b8,
      0x46ae79610ae701deadce93b25cab70f85ff7003fb727862385dbec85750b600a475185e82abf13f74483,
      0xda8416dae0e73dc9fc1d300523aacda3ced8539cdd81f5007ea4e22444ffcf723315a8c0104f477e51e6,
      0xb38132003ff39c43b9bf0b697cf265100800e11714f9d04ba754eab900ffe388f0b758ebace37f62801f,
      0xe9f8a86370f561e4007f6e4f0c470bb7d90aea16c01055a32e8750cce5625dd81001fdc68d5e9311ed47,
      0xc8082ac902f182b6795c13358b80ff2414bf7821da46f99f37c820b79a02f512f122388bd9100510166a,
      0x1c600981f1400be6fdea0c4d9008362bea6002880bd890c27d8c877d26c2c03fb71b8572e6e2b4d92892,
      0x1d403013c4591aec6da600200608a64e15b8eb660bb9cc040146a66f3c45a8a8782091007c4f23be1a07,
      0x17f700020b79a02f512f122388bd91003bd5b9d2764b956e1f0bfee0077504571bb8110e58c1ce5400ea,
      0x25f41a3914f9219c03ba1fdae3c359a1b042c8fc0077df6e16232e048d6090a5d01f0a8b14901b440660,
      0x000000000000000000000000000f86cb2f0c30e80e053c894c0105bf22891c0f7e0594e3b0301dea943b]
  | 4 => words [
      0x55a8ce8200ff1a7d2408cdc14b97c166c01f5f1f873179a5e01e3e18a003fa7242159b55b006d6190e00,
      0xae959c5181a2cf3798025eca77bad1fdcfdbff4f34005a00eb49b47867b6472de4c0080361b999edcb21,
      0x80802e310c0991dce3983e37f4b003a87500c04f11646bb1b698007f71a357a4c47b51ece04c8010542e,
      0xe278eedb14a4003ffcaa35ffa94e597912e0c007d7fadd5cf3a3096a06f93400fe97a39ab87521922119,
      0xf5297777c80b9d66aeb28c00abc278314a173af6edd8258012f653bdd68fee7edffa79a002001ba3bc3c,
      0x36d4358009625840bb1567650d0a230e00eea08ae3770221cb1839ca8020ab465d0ea199cac4bbb02003,
      0x21e3b2abb8facb23101009c7d9d996bc3e6c6b2e200207e54c00f4bdabd872f3830055e7539f090635ce,
      0xd000fd4a5dddf202e759abaca30020a85d5d2b38a303459e6f30040055763d25ad70207e2847007fe6b8,
      0x7a32e30a6bfa01deadce93b25cab70f85ff7003fb727862385dbec85750b600a475185e82abf13f74483,
      0xda8416dae0e73dc9fc1d300523aacda3ced8539cdd81f5007ea4e22444ffcf723315a8c010536ee57adc,
      0xb38132003ff39c43b9bf0b697cf265100800e11714f9d04ba754eab900ffe388f0b758ebace37f62801f,
      0xe9f8a86370f561e4007f6e4f0c470bb7d90aea16c01055a32e8750cce5625dd81001fdc68d5e9311ed47,
      0xc8082ac902f182b6795c13358b80ff1551aad3ac1b242943fc3020b79a02f512f122388bd9100510166a,
      0x1c600981f1400be6fdea0c4d9008362bea6002880bd890c27d8c877d26c2c03fb71b8572e6e2b4d92892,
      0x1d403013c4591aec6da600200608a64e15b8eb660bb9cc040146a66f3c45a8a8782091007c4f23be1a07,
      0x17f700020b79a02f512f122388bd91003bd5b9d2764b956e1f0bfee0077504571bb8110e58c1ce5400ea,
      0x25f41a3914f9219c03ba1fdae3c359a1b042c8fc00771eceb0e0e9fe8f1aee37e01f0a8b14901b440660,
      0x000000000000000000000000000f86cb2f0c30e80e053c894c0105bf22891c0f7e0594e3b0301dea943b]
  | 5 => words [
      0x55a8ce8200ff1a7d2408cdc14b97c166c01f5f1f873179a5e01e3e18a003fa7242159b55b006d6190e00,
      0xae959c5181a2cf3798025eca77bad1fdcfdbff4f34005a00eb49b47867b6472de4c0080361b999edcb21,
      0x80802d8b76a3f2039b1cc6155c9403a87500c04f11646bb1b698007f71a357a4c47b51ece04c8010542e,
      0xe278eedb14a4003ffcaa35ffa94e597912e0c007d7fadd5cf3a3096a06f93400fe97a39ab87521922119,
      0xf5297777c80b9d66aeb28c00abc278314a173af6edd8258012f653bdd68fee7edffa79a002001ba3bc3c,
      0x36d435800960e7b24abd21444ea437b700eea08ae3770221cb1839ca8020ab465d0ea199cac4bbb02003,
      0x21e3b2abb8facb23101009c7d9d996bc3e6c6b2e200207e54c00f4bdabd872f3830055e7539f090635ce,
      0xd000fd4a5dddf202e759abaca30020a85d5d2b38a303459e6f30040055763d25ad70207e2847007fe6b8,
      0xbe9aa027f1f501deadce93b25cab70f85ff7003fb727862385dbec85750b600a475185e82abf13f74483,
      0xda8416dae0e73dc9fc1d300523aacda3ced8539cdd81f5007ea4e22444ffcf723315a8c0105676ef8113,
      0xb38132003ff39c43b9bf0b697cf265100800e11714f9d04ba754eab900ffe388f0b758ebace37f62801f,
      0xe9f8a86370f561e4007f6e4f0c470bb7d90aea16c01055a32e8750cce5625dd81001fdc68d5e9311ed47,
      0xc8082ac902f182b6795c13358b80ff079c2601ef4fe7ba7a0b3820b79a02f512f122388bd9100510166a,
      0x1c600981f1400be6fdea0c4d9008362bea6002880bd890c27d8c877d26c2c03fb71b8572e6e2b4d92892,
      0x1d403013c4591aec6da600200608a64e15b8eb660bb9cc040146a66f3c45a8a8782091007c4f23be1a07,
      0x17f700020b79a02f512f122388bd91003bd5b9d2764b956e1f0bfee0077504571bb8110e58c1ce5400ea,
      0x25f41a3914f9219c03ba1fdae3c359a1b042c8fc007673bb1d7d73ed3c1b1c86301f0a8b14901b440660,
      0x000000000000000000000000000f86cb2f0c30e80e053c894c0105bf22891c0f7e0594e3b0301dea943b]
  | 6 => words [
      0x55a8ce8200ff1a7d2408cdc14b97c166c01f5f1f873179a5e01e3e18a003fa7242159b55b006d6190e00,
      0xae959c5181a2cf3798025eca77bad1fdcfdbff4f34005a00eb49b47867b6472de4c0080361b999edcb21,
      0x80802d0953d13832d082932298b803a87500c04f11646bb1b698007f71a357a4c47b51ece04c8010542e,
      0xe278eedb14a4003ffcaa35ffa94e597912e0c007d7fadd5cf3a3096a06f93400fe97a39ab87521922119,
      0xf5297777c80b9d66aeb28c00abc278314a173af6edd8258012f653bdd68fee7edffa79a002001ba3bc3c,
      0x36d435800961e4abd62428e1818c1ecc00eea08ae3770221cb1839ca8020ab465d0ea199cac4bbb02003,
      0x21e3b2abb8facb23101009c7d9d996bc3e6c6b2e200207e54c00f4bdabd872f3830055e7539f090635ce,
      0xd000fd4a5dddf202e759abaca30020a85d5d2b38a303459e6f30040055763d25ad70207e2847007fe6b8,
      0x393b0c08eb8801deadce93b25cab70f85ff7003fb727862385dbec85750b600a475185e82abf13f74483,
      0xda8416dae0e73dc9fc1d300523aacda3ced8539cdd81f5007ea4e22444ffcf723315a8c010587cd597cf,
      0xb38132003ff39c43b9bf0b697cf265100800e11714f9d04ba754eab900ffe388f0b758ebace37f62801f,
      0xe9f8a86370f561e4007f6e4f0c470bb7d90aea16c01055a32e8750cce5625dd81001fdc68d5e9311ed47,
      0xc8082ac902f182b6795c13358b80fefad8c744452305187c61a020b79a02f512f122388bd9100510166a,
      0x1c600981f1400be6fdea0c4d9008362bea6002880bd890c27d8c877d26c2c03fb71b8572e6e2b4d92892,
      0x1d403013c4591aec6da600200608a64e15b8eb660bb9cc040146a66f3c45a8a8782091007c4f23be1a07,
      0x17f700020b79a02f512f122388bd91003bd5b9d2764b956e1f0bfee0077504571bb8110e58c1ce5400ea,
      0x25f41a3914f9219c03ba1fdae3c359a1b042c8fc0075dc026dae11fd1f2a476c401f0a8b14901b440660,
      0x000000000000000000000000000f86cb2f0c30e80e053c894c0105bf22891c0f7e0594e3b0301dea943b]
  | 7 => words [
      0x55a8ce8200ff1a7d2408cdc14b97c166c01f5f1f873179a5e01e3e18a003fa7242159b55b006d6190e00,
      0xae959c5181a2cf3798025eca77bad1fdcfdbff4f34005a00eb49b47867b6472de4c0080361b999edcb21,
      0x80802ca6a041f842e9762e72659c03a87500c04f11646bb1b698007f71a357a4c47b51ece04c8010542e,
      0xe278eedb14a4003ffcaa35ffa94e597912e0c007d7fadd5cf3a3096a06f93400fe97a39ab87521922119,
      0xf5297777c80b9d66aeb28c00abc278314a173af6edd8258012f653bdd68fee7edffa79a002001ba3bc3c,
      0x36d43580096508d0afe2b90efe5d42e500eea08ae3770221cb1839ca8020ab465d0ea199cac4bbb02003,
      0x21e3b2abb8facb23101009c7d9d996bc3e6c6b2e200207e54c00f4bdabd872f3830055e7539f090635ce,
      0xd000fd4a5dddf202e759abaca30020a85d5d2b38a303459e6f30040055763d25ad70207e2847007fe6b8,
      0x0f6981fca76301deadce93b25cab70f85ff7003fb727862385dbec85750b600a475185e82abf13f74483,
      0xda8416dae0e73dc9fc1d300523aacda3ced8539cdd81f5007ea4e22444ffcf723315a8c010599dd0f252,
      0xb38132003ff39c43b9bf0b697cf265100800e11714f9d04ba754eab900ffe388f0b758ebace37f62801f,
      0xe9f8a86370f561e4007f6e4f0c470bb7d90aea16c01055a32e8750cce5625dd81001fdc68d5e9311ed47,
      0xc8082ac902f182b6795c13358b80feeeec24dc073eefae85fc2820b79a02f512f122388bd9100510166a,
      0x1c600981f1400be6fdea0c4d9008362bea6002880bd890c27d8c877d26c2c03fb71b8572e6e2b4d92892,
      0x1d403013c4591aec6da600200608a64e15b8eb660bb9cc040146a66f3c45a8a8782091007c4f23be1a07,
      0x17f700020b79a02f512f122388bd91003bd5b9d2764b956e1f0bfee0077504571bb8110e58c1ce5400ea,
      0x25f41a3914f9219c03ba1fdae3c359a1b042c8fc00755573b3280a5ac3119ac5901f0a8b14901b440660,
      0x000000000000000000000000000f86cb2f0c30e80e053c894c0105bf22891c0f7e0594e3b0301dea943b]
  | 8 => words [
      0x55a8ce8200ff1a7d2408cdc14b97c166c01f5f1f873179a5e01e3e18a003fa7242159b55b006d6190e00,
      0xae959c5181a2cf3798025eca77bad1fdcfdbff4f34005a00eb49b47867b6472de4c0080361b999edcb21,
      0x80802c5f58a6c60c4ba421177fc003a87500c04f11646bb1b698007f71a357a4c47b51ece04c8010542e,
      0xe278eedb14a4003ffcaa35ffa94e597912e0c007d7fadd5cf3a3096a06f93400fe97a39ab87521922119,
      0xf5297777c80b9d66aeb28c00abc278314a173af6edd8258012f653bdd68fee7edffa79a002001ba3bc3c,
      0x36d43580096a0dc42a910c9f1db30e9a00eea08ae3770221cb1839ca8020ab465d0ea199cac4bbb02003,
      0x21e3b2abb8facb23101009c7d9d996bc3e6c6b2e200207e54c00f4bdabd872f3830055e7539f090635ce,
      0xd000fd4a5dddf202e759abaca30020a85d5d2b38a303459e6f30040055763d25ad70207e2847007fe6b8,
      0x667b5d52743601deadce93b25cab70f85ff7003fb727862385dbec85750b600a475185e82abf13f74483,
      0xda8416dae0e73dc9fc1d300523aacda3ced8539cdd81f5007ea4e22444ffcf723315a8c01059f71ac3df,
      0xb38132003ff39c43b9bf0b697cf265100800e11714f9d04ba754eab900ffe388f0b758ebace37f62801f,
      0xe9f8a86370f561e4007f6e4f0c470bb7d90aea16c01055a32e8750cce5625dd81001fdc68d5e9311ed47,
      0xc8082ac902f182b6795c13358b80fee3bad50a8f4e1ae7d1d79020b79a02f512f122388bd9100510166a,
      0x1c600981f1400be6fdea0c4d9008362bea6002880bd890c27d8c877d26c2c03fb71b8572e6e2b4d92892,
      0x1d403013c4591aec6da600200608a64e15b8eb660bb9cc040146a66f3c45a8a8782091007c4f23be1a07,
      0x17f700020b79a02f512f122388bd91003bd5b9d2764b956e1f0bfee0077504571bb8110e58c1ce5400ea,
      0x25f41a3914f9219c03ba1fdae3c359a1b042c8fc0074ddddffa0a332b29a426da01f0a8b14901b440660,
      0x000000000000000000000000000f86cb2f0c30e80e053c894c0105bf22891c0f7e0594e3b0301dea943b]
  | _ => 0

private def border9 : ℕ → ℕ
  | 9 => words [
      0x55a8ce8200ff1a7d2408cdc14b97c166c01f5f1f873179a5e01e3e18a003fa7242159b55b006d6190e00,
      0xae959c5181a2cf3798025eca77bad1fdcfdbff4f34005a00eb49b47867b6472de4c0080361b999edcb21,
      0x80802c2f79b035675cb8f424a3a403a87500c04f11646bb1b698007f71a357a4c47b51ece04c8010542e,
      0xe278eedb14a4003ffcaa35ffa94e597912e0c007d7fadd5cf3a3096a06f93400fe97a39ab87521922119,
      0xf5297777c80b9d66aeb28c00abc278314a173af6edd8258012f653bdd68fee7edffa79a002001ba3bc3c,
      0x36d435800970ad2998c75e643828ec8300eea08ae3770221cb1839ca8020ab465d0ea199cac4bbb02003,
      0x21e3b2abb8facb23101009c7d9d996bc3e6c6b2e200207e54c00f4bdabd872f3830055e7539f090635ce,
      0xd000fd4a5dddf202e759abaca30020a85d5d2b38a303459e6f30040055763d25ad70207e2847007fe6b8,
      0x63c5f959a0b101deadce93b25cab70f85ff7003fb727862385dbec85750b600a475185e82abf13f74483,
      0xda8416dae0e73dc9fc1d300523aacda3ced8539cdd81f5007ea4e22444ffcf723315a8c01059a5ec3fba,
      0xb38132003ff39c43b9bf0b697cf265100800e11714f9d04ba754eab900ffe388f0b758ebace37f62801f,
      0xe9f8a86370f561e4007f6e4f0c470bb7d90aea16c01055a32e8750cce5625dd81001fdc68d5e9311ed47,
      0xc8082ac902f182b6795c13358b80fed9296e1136fafa2f9af09820b79a02f512f122388bd9100510166a,
      0x1c600981f1400be6fdea0c4d9008362bea6002880bd890c27d8c877d26c2c03fb71b8572e6e2b4d92892,
      0x1d403013c4591aec6da600200608a64e15b8eb660bb9cc040146a66f3c45a8a8782091007c4f23be1a07,
      0x17f700020b79a02f512f122388bd91003bd5b9d2764b956e1f0bfee0077504571bb8110e58c1ce5400ea,
      0x25f41a3914f9219c03ba1fdae3c359a1b042c8fc0074731064cd22b1788d6a3ff01f0a8b14901b440660,
      0x000000000000000000000000000f86cb2f0c30e80e053c894c0105bf22891c0f7e0594e3b0301dea943b]
  | 10 => words [
      0x55a8ce8200ff1a7d2408cdc14b97c166c01f5f1f873179a5e01e3e18a003fa7242159b55b006d6190e00,
      0xae959c5181a2cf3798025eca77bad1fdcfdbff4f34005a00eb49b47867b6472de4c0080361b999edcb21,
      0x80802c13000eda2c826130ac8dc803a87500c04f11646bb1b698007f71a357a4c47b51ece04c8010542e,
      0xe278eedb14a4003ffcaa35ffa94e597912e0c007d7fadd5cf3a3096a06f93400fe97a39ab87521922119,
      0xf5297777c80b9d66aeb28c00abc278314a173af6edd8258012f653bdd68fee7edffa79a002001ba3bc3c,
      0x36d435800978a0a44d1de930a65a473800eea08ae3770221cb1839ca8020ab465d0ea199cac4bbb02003,
      0x21e3b2abb8facb23101009c7d9d996bc3e6c6b2e200207e54c00f4bdabd872f3830055e7539f090635ce,
      0xd000fd4a5dddf202e759abaca30020a85d5d2b38a303459e6f30040055763d25ad70207e2847007fe6b8,
      0x2c9eb1617b8401deadce93b25cab70f85ff7003fb727862385dbec85750b600a475185e82abf13f74483,
      0xda8416dae0e73dc9fc1d300523aacda3ced8539cdd81f5007ea4e22444ffcf723315a8c01058c77e9926,
      0xb38132003ff39c43b9bf0b697cf265100800e11714f9d04ba754eab900ffe388f0b758ebace37f62801f,
      0xe9f8a86370f561e4007f6e4f0c470bb7d90aea16c01055a32e8750cce5625dd81001fdc68d5e9311ed47,
      0xc8082ac902f182b6795c13358b80fecf1c863157f000f11c440020b79a02f512f122388bd9100510166a,
      0x1c600981f1400be6fdea0c4d9008362bea6002880bd890c27d8c877d26c2c03fb71b8572e6e2b4d92892,
      0x1d403013c4591aec6da600200608a64e15b8eb660bb9cc040146a66f3c45a8a8782091007c4f23be1a07,
      0x17f700020b79a02f512f122388bd91003bd5b9d2764b956e1f0bfee0077504571bb8110e58c1ce5400ea,
      0x25f41a3914f9219c03ba1fdae3c359a1b042c8fc007412d9f462cf039fb43e18001f0a8b14901b440660,
      0x000000000000000000000000000f86cb2f0c30e80e053c894c0105bf22891c0f7e0594e3b0301dea943b]
  | 11 => words [
      0x55a8ce8200ff1a7d2408cdc14b97c166c01f5f1f873179a5e01e3e18a003fa7242159b55b006d6190e00,
      0xae959c5181a2cf3798025eca77bad1fdcfdbff4f34005a00eb49b47867b6472de4c0080361b999edcb21,
      0x80802c05e873483422495fc1faac03a87500c04f11646bb1b698007f71a357a4c47b51ece04c8010542e,
      0xe278eedb14a4003ffcaa35ffa94e597912e0c007d7fadd5cf3a3096a06f93400fe97a39ab87521922119,
      0xf5297777c80b9d66aeb28c00abc278314a173af6edd8258012f653bdd68fee7edffa79a002001ba3bc3c,
      0x36d435800981a1d79a2ce7d6c0e2895100eea08ae3770221cb1839ca8020ab465d0ea199cac4bbb02003,
      0x21e3b2abb8facb23101009c7d9d996bc3e6c6b2e200207e54c00f4bdabd872f3830055e7539f090635ce,
      0xd000fd4a5dddf202e759abaca30020a85d5d2b38a303459e6f30040055763d25ad70207e2847007fe6b8,
      0xe65ae0b9535f01deadce93b25cab70f85ff7003fb727862385dbec85750b600a475185e82abf13f74483,
      0xda8416dae0e73dc9fc1d300523aacda3ced8539cdd81f5007ea4e22444ffcf723315a8c01057790b0365,
      0xb38132003ff39c43b9bf0b697cf265100800e11714f9d04ba754eab900ffe388f0b758ebace37f62801f,
      0xe9f8a86370f561e4007f6e4f0c470bb7d90aea16c01055a32e8750cce5625dd81001fdc68d5e9311ed47,
      0xc8082ac902f182b6795c13358b80fec578b3ac4bd7a29790ce8820b79a02f512f122388bd9100510166a,
      0x1c600981f1400be6fdea0c4d9008362bea6002880bd890c27d8c877d26c2c03fb71b8572e6e2b4d92892,
      0x1d403013c4591aec6da600200608a64e15b8eb660bb9cc040146a66f3c45a8a8782091007c4f23be1a07,
      0x17f700020b79a02f512f122388bd91003bd5b9d2764b956e1f0bfee0077504571bb8110e58c1ce5400ea,
      0x25f41a3914f9219c03ba1fdae3c359a1b042c8fc0073bb09c016ee55b2d7e9d1501f0a8b14901b440660,
      0x000000000000000000000000000f86cb2f0c30e80e053c894c0105bf22891c0f7e0594e3b0301dea943b]
  | 12 => words [
      0x55a8ce8200ff1a7d2408cdc14b97c166c01f5f1f873179a5e01e3e18a003fa7242159b55b006d6190e00,
      0xae959c5181a2cf3798025eca77bad1fdcfdbff4f34005a00eb49b47867b6472de4c0080361b999edcb21,
      0x80802c042f8e1356a21e0a77a6d003a87500c04f11646bb1b698007f71a357a4c47b51ece04c8010542e,
      0xe278eedb14a4003ffcaa35ffa94e597912e0c007d7fadd5cf3a3096a06f93400fe97a39ab87521922119,
      0xf5297777c80b9d66aeb28c00abc278314a173af6edd8258012f653bdd68fee7edffa79a002001ba3bc3c,
      0x36d43580098b6a66d28c9528e05d1d6600eea08ae3770221cb1839ca8020ab465d0ea199cac4bbb02003,
      0x21e3b2abb8facb23101009c7d9d996bc3e6c6b2e200207e54c00f4bdabd872f3830055e7539f090635ce,
      0xd000fd4a5dddf202e759abaca30020a85d5d2b38a303459e6f30040055763d25ad70207e2847007fe6b8,
      0xb64fe2b076f201deadce93b25cab70f85ff7003fb727862385dbec85750b600a475185e82abf13f74483,
      0xda8416dae0e73dc9fc1d300523aacda3ced8539cdd81f5007ea4e22444ffcf723315a8c01055d7cab1bc,
      0xb38132003ff39c43b9bf0b697cf265100800e11714f9d04ba754eab900ffe388f0b758ebace37f62801f,
      0xe9f8a86370f561e4007f6e4f0c470bb7d90aea16c01055a32e8750cce5625dd81001fdc68d5e9311ed47,
      0xc8082ac902f182b6795c13358b80febc228cc36c5c528e338cf020b79a02f512f122388bd9100510166a,
      0x1c600981f1400be6fdea0c4d9008362bea6002880bd890c27d8c877d26c2c03fb71b8572e6e2b4d92892,
      0x1d403013c4591aec6da600200608a64e15b8eb660bb9cc040146a66f3c45a8a8782091007c4f23be1a07,
      0x17f700020b79a02f512f122388bd91003bd5b9d2764b956e1f0bfee0077504571bb8110e58c1ce5400ea,
      0x25f41a3914f9219c03ba1fdae3c359a1b042c8fc0073696ed99ec6d43cc19947601f0a8b14901b440660,
      0x000000000000000000000000000f86cb2f0c30e80e053c894c0105bf22891c0f7e0594e3b0301dea943b]
  | 13 => words [
      0x55a8ce8200ff1a7d2408cdc14b97c166c01f5f1f873179a5e01e3e18a003fa7242159b55b006d6190e00,
      0xae959c5181a2cf3798025eca77bad1fdcfdbff4f34005a00eb49b47867b6472de4c0080361b999edcb21,
      0x80802c09d20fcf6c678bb9e04eb403a87500c04f11646bb1b698007f71a357a4c47b51ece04c8010542e,
      0xe278eedb14a4003ffcaa35ffa94e597912e0c007d7fadd5cf3a3096a06f93400fe97a39ab87521922119,
      0xf5297777c80b9d66aeb28c00abc278314a173af6edd8258012f653bdd68fee7edffa79a002001ba3bc3c,
      0x36d435800995b3f548d52bf95d656e0f00eea08ae3770221cb1839ca8020ab465d0ea199cac4bbb02003,
      0x21e3b2abb8facb23101009c7d9d996bc3e6c6b2e200207e54c00f4bdabd872f3830055e7539f090635ce,
      0xd000fd4a5dddf202e759abaca30020a85d5d2b38a303459e6f30040055763d25ad70207e2847007fe6b8,
      0xc1d3129634ed01deadce93b25cab70f85ff7003fb727862385dbec85750b600a475185e82abf13f74483,
      0xda8416dae0e73dc9fc1d300523aacda3ced8539cdd81f5007ea4e22444ffcf723315a8c0105400f6d76d,
      0xb38132003ff39c43b9bf0b697cf265100800e11714f9d04ba754eab900ffe388f0b758ebace37f62801f,
      0xe9f8a86370f561e4007f6e4f0c470bb7d90aea16c01055a32e8750cce5625dd81001fdc68d5e9311ed47,
      0xc8082ac902f182b6795c13358b80feb2fea7b8132884403f7bf820b79a02f512f122388bd9100510166a,
      0x1c600981f1400be6fdea0c4d9008362bea6002880bd890c27d8c877d26c2c03fb71b8572e6e2b4d92892,
      0x1d403013c4591aec6da600200608a64e15b8eb660bb9cc040146a66f3c45a8a8782091007c4f23be1a07,
      0x17f700020b79a02f512f122388bd91003bd5b9d2764b956e1f0bfee0077504571bb8110e58c1ce5400ea,
      0x25f41a3914f9219c03ba1fdae3c359a1b042c8fc00731bd852af9eabc83a7855b01f0a8b14901b440660,
      0x000000000000000000000000000f86cb2f0c30e80e053c894c0105bf22891c0f7e0594e3b0301dea943b]
  | 14 => words [
      0x55a8ce8200ff1a7d2408cdc14b97c166c01f5f1f873179a5e01e3e18a003fa7242159b55b006d6190e00,
      0xae959c5181a2cf3798025eca77bad1fdcfdbff4f34005a00eb49b47867b6472de4c0080361b999edcb21,
      0x80802c12cca9104dd83ef70eaed803a87500c04f11646bb1b698007f71a357a4c47b51ece04c8010542e,
      0xe278eedb14a4003ffcaa35ffa94e597912e0c007d7fadd5cf3a3096a06f93400fe97a39ab87521922119,
      0xf5297777c80b9d66aeb28c00abc278314a173af6edd8258012f653bdd68fee7edffa79a002001ba3bc3c,
      0x36d4358009a038264f9ee71a9096e5e400eea08ae3770221cb1839ca8020ab465d0ea199cac4bbb02003,
      0x21e3b2abb8facb23101009c7d9d996bc3e6c6b2e200207e54c00f4bdabd872f3830055e7539f090635ce,
      0xd000fd4a5dddf202e759abaca30020a85d5d2b38a303459e6f30040055763d25ad70207e2847007fe6b8,
      0x2e39cbb9dc0001deadce93b25cab70f85ff7003fb727862385dbec85750b600a475185e82abf13f74483,
      0xda8416dae0e73dc9fc1d300523aacda3ced8539cdd81f5007ea4e22444ffcf723315a8c0105211c8a7bc,
      0xb38132003ff39c43b9bf0b697cf265100800e11714f9d04ba754eab900ffe388f0b758ebace37f62801f,
      0xe9f8a86370f561e4007f6e4f0c470bb7d90aea16c01055a32e8750cce5625dd81001fdc68d5e9311ed47,
      0xc8082ac902f182b6795c13358b80fea9f19acb99e6ab18ef986020b79a02f512f122388bd9100510166a,
      0x1c600981f1400be6fdea0c4d9008362bea6002880bd890c27d8c877d26c2c03fb71b8572e6e2b4d92892,
      0x1d403013c4591aec6da600200608a64e15b8eb660bb9cc040146a66f3c45a8a8782091007c4f23be1a07,
      0x17f700020b79a02f512f122388bd91003bd5b9d2764b956e1f0bfee0077504571bb8110e58c1ce5400ea,
      0x25f41a3914f9219c03ba1fdae3c359a1b042c8fc0072d0153cfebc08e00bb2d7c01f0a8b14901b440660,
      0x000000000000000000000000000f86cb2f0c30e80e053c894c0105bf22891c0f7e0594e3b0301dea943b]
  | 15 => words [
      0x55a8ce8200ff1a7d2408cdc14b97c166c01f5f1f873179a5e01e3e18a003fa7242159b55b006d6190e00,
      0xae959c5181a2cf3798025eca77bad1fdcfdbff4f34005a00eb49b47867b6472de4c0080361b999edcb21,
      0x80802c1b1c0a69d359e44b1583bc03a87500c04f11646bb1b698007f71a357a4c47b51ece04c8010542e,
      0xe278eedb14a4003ffcaa35ffa94e597912e0c007d7fadd5cf3a3096a06f93400fe97a39ab87521922119,
      0xf5297777c80b9d66aeb28c00abc278314a173af6edd8258012f653bdd68fee7edffa79a002001ba3bc3c,
      0x36d4358009aab09d3982015ed28cef7d00eea08ae3770221cb1839ca8020ab465d0ea199cac4bbb02003,
      0x21e3b2abb8facb23101009c7d9d996bc3e6c6b2e200207e54c00f4bdabd872f3830055e7539f090635ce,
      0xd000fd4a5dddf202e759abaca30020a85d5d2b38a303459e6f30040055763d25ad70207e2847007fe6b8,
      0x20d9696abadb01deadce93b25cab70f85ff7003fb727862385dbec85750b600a475185e82abf13f74483,
      0xda8416dae0e73dc9fc1d300523aacda3ced8539cdd81f5007ea4e22444ffcf723315a8c01050277955eb,
      0xb38132003ff39c43b9bf0b697cf265100800e11714f9d04ba754eab900ffe388f0b758ebace37f62801f,
      0xe9f8a86370f561e4007f6e4f0c470bb7d90aea16c01055a32e8750cce5625dd81001fdc68d5e9311ed47,
      0xc8082ac902f182b6795c13358b80fea0dffc3f5a413a837edee820b79a02f512f122388bd9100510166a,
      0x1c600981f1400be6fdea0c4d9008362bea6002880bd890c27d8c877d26c2c03fb71b8572e6e2b4d92892,
      0x1d403013c4591aec6da600200608a64e15b8eb660bb9cc040146a66f3c45a8a8782091007c4f23be1a07,
      0x17f700020b79a02f512f122388bd91003bd5b9d2764b956e1f0bfee0077504571bb8110e58c1ce5400ea,
      0x25f41a3914f9219c03ba1fdae3c359a1b042c8fc007283f4aa4165180efe74a9101f0a8b14901b440660,
      0x000000000000000000000000000f86cb2f0c30e80e053c894c0105bf22891c0f7e0594e3b0301dea943b]
  | 16 => words [
      0x55a8ce8200ff1a7d2408cdc14b97c166c01f5f1f873179a5e01e3e18a003fa7242159b55b006d6190e00,
      0xae959c5181a2cf3798025eca77bad1fdcfdbff4f34005a00eb49b47867b6472de4c0080361b999edcb21,
      0x80802c1ebce46fd552283f0789e003a87500c04f11646bb1b698007f71a357a4c47b51ece04c8010542e,
      0xe278eedb14a4003ffcaa35ffa94e597912e0c007d7fadd5cf3a3096a06f93400fe97a39ab87521922119,
      0xf5297777c80b9d66aeb28c00abc278314a173af6edd8258012f653bdd68fee7edffa79a002001ba3bc3c,
      0x36d4358009b4d6fd5916b5987be2f57200eea08ae3770221cb1839ca8020ab465d0ea199cac4bbb02003,
      0x21e3b2abb8facb23101009c7d9d996bc3e6c6b2e200207e54c00f4bdabd872f3830055e7539f090635ce,
      0xd000fd4a5dddf202e759abaca30020a85d5d2b38a303459e6f30040055763d25ad70207e2847007fe6b8,
      0xbf0746f8202e01deadce93b25cab70f85ff7003fb727862385dbec85750b600a475185e82abf13f74483,
      0xda8416dae0e73dc9fc1d300523aacda3ced8539cdd81f5007ea4e22444ffcf723315a8c0104e5f42153d,
      0xb38132003ff39c43b9bf0b697cf265100800e11714f9d04ba754eab900ffe388f0b758ebace37f62801f,
      0xe9f8a86370f561e4007f6e4f0c470bb7d90aea16c01055a32e8750cce5625dd81001fdc68d5e9311ed47,
      0xc8082ac902f182b6795c13358b80fe97ae6254ade2a5eb284c5020b79a02f512f122388bd9100510166a,
      0x1c600981f1400be6fdea0c4d9008362bea6002880bd890c27d8c877d26c2c03fb71b8572e6e2b4d92892,
      0x1d403013c4591aec6da600200608a64e15b8eb660bb9cc040146a66f3c45a8a8782091007c4f23be1a07,
      0x17f700020b79a02f512f122388bd91003bd5b9d2764b956e1f0bfee0077504571bb8110e58c1ce5400ea,
      0x25f41a3914f9219c03ba1fdae3c359a1b042c8fc00723545ac2ce005dfdbe9a5201f0a8b14901b440660,
      0x000000000000000000000000000f86cb2f0c30e80e053c894c0105bf22891c0f7e0594e3b0301dea943b]
  | _ => 0

private def border (k : ℕ) : Table := borderControls 99 <|
  if k < 9 then border0 k else
  border9 k

private def controls := assemble 1 border

private def facX0 : ℕ → ℕ
  | 0 => words [
      0x7ffff4a8fe877fffc47e0703800022b59c968000198cc7f47fffe130c0b3800004695458800048a072b2,
      0x8000a43892537ffff9879b0c7fffe29a3c6d7fffd7ac8f887fffdaf2852e7fffc2e8e09f800009daf6af,
      0x7fffe1f32010800052572996800060eff91c8001481d933e7fffcc9e334e8000a981184d800065fbf392,
      0x80000e40cab37fff96cfde8380003c9be8ec7fffc34853f3800034d4b88480003b4ef6c67ffffca169f9,
      0x8000330e4ea87fff53b4d25b7fff582452337ffe5da1f1658001043fe9ad7fff9073700a7fffe485938d,
      0x800046c2a43780012cfb17ea8000331861c0800056fd8d407fffca6d284b7fff48d91be38000087ae911,
      0x7fffd104344b8000aab722318000b76e82168002f5ccbe1380003ebd84d08000ed85187a80008802fe61,
      0x8000044ce761800032b026d37ffff3d2e5a27fffd7f7cb4a8000563d12e8800048f641c37ffff39c8905,
      0x800044ef15e880008ae8c73280003751fdc5800004db27ed7fffc316749e7fff838ace1f80004895be57,
      0x800050239c9e7fffd4227def7fffdab569f28001494a1c7e8000484cb2bd7fff967810067fffe9329582,
      0x800043696b7b80014e541ffe80000ea0dbe17ffffbe9fbc67fffdb9c36b67fff772e89fd80005d39a4fc,
      0x7fffe66ed7617ffffda4ea298000046352298000572d49937fff659b432e7fff421a63f17ffff8cf99cf,
      0x800191a0b9e27fffd37c654a80003f31b51e800009462e7c7ffffb00cd7b800014f737177ffff08c868b,
      0x80004817e8547ffff8461da57fffe62895817fffeaa9fc21800002afb1ec80003beb83448000060462f7,
      0x7ffffed5c51780002c8319747ffffb502c9e7ffffb74231b80000301fdaa7ffffe573a8c800000598d7b,
      0x7fffe950b2cf7fffff567a35800009e13f6c800001823b4f8000085224cb7ffff7377c468001941ad8a7,
      0x8000081db866800091dcff5c7fff6fd3194e7fffd8cef6df8000b61fbe64800056694d767fff24b51cdd,
      0x7ffdc20dfe1580003fbcbb248000ae29a26a800048b3398f80009e5f93068000faa8df667fffed82621a,
      0x800044db3c0680008a3167b08000419901d880000af7cae27fffbf217a987fff735d2b8680005bca9ed6,
      0x8000573edffd7fffbe94c3287fffe5fe4e528001f0dce2898000ad0677b17fff9aed829e7fffe8c7bfcf,
      0x800043d11ecf80014c4e937180000c7e6c407ffffbfb02067fffde1bed867fff7858c0ef80005df5ba25,
      0x7fffe8006c44800001b4aaef8000010494ef80005f774ba07fff645582217fff4174f5e57ffff8f934dc,
      0x8001918828767fffd4572c7b80003fb6dc08800008918aa17ffffc9ae560800015432a997ffff0b3554b,
      0x8000489cbe1b7ffff865aa3b7fffed6658c47fffe3c9b04a8000009e14e280003b417827800005f39eb4,
      0x7fffff098dfe80002bba33567ffffa724d717ffffda074578000029b5cba7ffffe7e05f28000003f43e5,
      0x7fffe8dec51f800004d3fc9e80000540e4058000045603d4800008ccf5f67ffff6e367f48001941f62fe,
      0x800007f9cc8e8000912785e67fff6fa01b047fffdb6aadaa8000b6445a04800052dc5f657fff278aa97f,
      0x7ffdd129576980003e73ce048000ac34d6d9800073edc5b78000b78e241a8000fd97da167fffed98b3a2]
  | 1 => words [
      0x8004ea09ba9980118b33b0e17fefd7ed1d867ff8aff1f29680149e8ab4ed800564a81b6b7fdef312319b,
      0x7fcc0b5418b1800381cb7731800c21c24b49800dbc6a53fa800bf8113904802016f96c3c7ffcc9140757,
      0x800471a821d37ff8a8dd1aa27ff801b5f2077fc53663dd6c8010360c7d4b7fd852dc06777fe6a2b14b58,
      0x7ff9726d1e98801325f5a7157ff68736a76a800c44175fa87ff2ebcb41aa7ffa4d5393cf7ffff779511d,
      0x7ffa334e4f6e801a48d6008e800fe043a24d804dd5496e6e7fc6cd816239801f0201cb72800b5847b10d,
      0x7ff6d997c7e07fc67b0db0fc7ff8ad5a6ae07ff108a449e1800f17151d5a801c0d98a43c7ffe749f2369,
      0x80063cc80efb7fe1fa8faba97feabcc509627f67abb3f2647ff79a63091d7fc7bbfa28b57fdff2c87dda,
      0x7ffb504a1b407ffb444a84fb8002f7051de0800743732a977fea6765736a7ff651ab22ba8002a1a25887,
      0x7fe0c8b0f2ac7fd038703f787fe8ebc7619e7ffccef907e48014d6b9e6ce802839f91bad7fe69dbbf89a,
      0x7fe022ac90e5800c577d8e13800bf6ab768e7fadd432d43c7ffc69f3fc02802ae2b872678007fd844b96,
      0x7fe27c15988c7f926a628bfa7ffbf22ac7327fffde0a5b43800a64d12c5f802f3225d5627fe0729cc51a,
      0x7ff21d81aa5e80049011f4dc8006568bdcb77fde5d0e698e803ea9356d848042365cfe217ffccf700c96,
      0x7f43466947fd800a38e281567fe22d32eb4b7ffc62d098d8800305b724267ff9890771f7800424b51b7c,
      0x7feaefdf73978001dde9e7bf8006016efef080087660dcca7ffd820a92bb7fe8d96703f67ffea1d62c77,
      0x8000842a025d7fec2e8e706580026092ccf5800174ecb3bf7ffeb683ba0980007a1867b6800027530a77,
      0x8007e5c9791c7fff1d8dbdbf7ffda3250af47fff1c87c2c87ffd277284078003f44f174c7f4277185471,
      0x7ffda26696e37fd8dc84188f80414d95262b800fd7adab6e7fa7e67140b77fd06786f86780700f3813f2,
      0x80bd80bce0937feb1bd735d17fc6bacf053f7fe2e72407317fc9684dc2eb7f7e740b1cea8004bd6eed6c,
      0x7fe13c9505777fcfde17de8f7fe4723649f97ffafc074a548016acea4f52802c912023c77fe45f804721,
      0x7fe10cca819a801165e9df638008eed17fa17f83eebb441f7fe293fb957d8029729d71c1800816da4352,
      0x7fe26ef397b57f92b83a07ed7ffc3826b9837fffd7eba5628009dc4d1da2802f2a2e63097fe0532797b2,
      0x7ff1a79c44e18003e44105ed8006f96b86db7fdc062c110e803edf69e5b2804248dab1067ffcc922cf24,
      0x7f434867a837800a111193117fe23d9e87f17ffc89f608778002badfad597ff95d4732fe800422d2c189,
      0x7feaf14556ce8001c849fe978004b64cf4c9800a2260ac6e7ffe1d839e837fe8eed0ed5c7ffea3fe69af,
      0x80007db1ff207fec51fd8f4480027264d14780010b0c3f327ffebe23cf5880008898e3ce800031465602,
      0x8007f13975cd7ffe110a6b487ffe756a083a7ffe80a833647ffcff9bee2b8004040422297f42762da396,
      0x7ffdad3924be7fd93a18f6d680404cec43cc800f0d74c00f7fa87bfb6e297fd1a0663715806f74f44195,
      0x80ba5e7f01497febae56a4437fc7272865377fd86d2bc1697fc331ac38d37f7e425680678004bc9cf5ee]
  | 2 => words [
      0x7fc00dc45b597f8009ab897680e24edcebcd8053731bc3c17ea8954bdfbc7f7873f280cb8224feefb6b4,
      0x81e573b838a17fe55912e2f67f94d664cc2c7f7ee64953327f980433d6da7dd86b151391801d0ec3ce1e,
      0x7feba29f90bb7fbfa6af2d077feef519e8e581314682b4047f76286a4fa781179739676b80e607e7dbda,
      0x8031161ce8ec7fd8fade33e4802c61da40f77fc2b2ea383e803d5d19b2dd7fcc70ac5a6e80082bffb4c7,
      0x800eddfd4b6b7fa5f09a75957ff2559c3ea37df942d0d12b825ea0d0b67b7f4138bf6d8c7fd7d961b967,
      0x805f7b80e19c81c4811b32f58077871f048d80652b71ff5b7fb07dd8aed27f39aa230e9580058d1d0960,
      0x7fddb6c3e5a480cd086f99a08062ddac3b3f862b6a899cfc80751afbefdc822a602d8eef8137273c0079,
      0x8034443723df805055046a327fca4cd46e607fcde56918f680ba6d60cc9b801f894a1ee57fe966c31fc2,
      0x81c635a47e0381e22c6866f4812693c84fba802e8b0d24647f24dbdabba67e77c60a9c468108a2bf993d,
      0x8166cf5420167fa456556edd7f79f405a64081cab5f656b87f59c9fadecf7e03161b1b3b7fae36412e52,
      0x8195ff867f96844756e67474803de31ba9518024941185067fb750e363ef7e1f6b633622812e176f0382,
      0x81748adbfa207f956dbbfa3e7f761fb4c38d819248d887687d3488e2f4727d63e0c0effa8083e0fce92a,
      0x8b378ca13e547fe6c16d6b1c81bbc54fc882802d17a2dda57fc4571257b48033c9f5a1227fecdca84245,
      0x80a8ffb18f0a7ff95c0c43b87fd88661ad137f9e07139b14802834f5fc95811971965b1b80022559d2fa,
      0x7ff7aaad59a38120e4da400d7fddfeefe8a87feca4e17bb28013bdbf65aa7ffad946a2577ff90d7354b0,
      0x7fb179b9230e800d046e7ac48012cbfd5a24800a52627984801c5bb2c8297fc779f9bc338b3c1167b473,
      0x8009e38ce98d80d886b162c37c68dfcd013f7f34aaecb8e18550efac4c148333aff9119778cffa1f2df4,
      0x78e5ea16a1be80babd10fe08821b112d2b06813f2e83f6b78213e0948f058850f7ae703c7febb9b650c4,
      0x81bf329856ce81eae710c257815ab3b9c29f8041f70071717f14ca4d9e917e57f61f696a810ce56ec1f4,
      0x813a0466101a7f8198affa857fa54db9ae1283129e33f29f803e1c4e6a8c7e0f7bc02c1c7fad3ff19aa5,
      0x81962c053cf784449e2921ee803cc22793b580254d0282be7fbcd6d327b47e1e204df534812f9ea1e2f1,
      0x817c75c928047f9a30d87bfd7f6ed1e4868d81bc9db9716b7d35bb2c3d7c7d646875bd628084211619c8,
      0x8b378e08e1bf7fe7e7da700281ba7b6889d0802b3e72f9997fc7321bb52280355cbe792a7fed11291b88,
      0x80a94d849ad27ffa189b53107fe603fb05017f8e82186dcb8022e1e8fe968118d740a83c80021af58aef,
      0x7ff7d8ade463811fc90fce097fddaf8cd7f47ff147359e1380137e8249617ffa57ec0ab57ff8893951eb,
      0x7fb0c7934e0c8018ab1312a1800a4d32f4b8800efc743f5c801d8753abbb7fc6d3f7a8488b3c15af4fa0,
      0x8009839961b480d60d32fad97c755aec0e9b7f3d7886d671854a5a8c8c2b8329ca3740c878d368687ed3,
      0x78ff8ae114fd80ba7a4046258218c1c4188f81882f9c16b382466cdc118b884ecda41f297feb84ed66bd]
  | 3 => words [
      0x80da3792fc948065fb9c396a7ca1886cfcdb7f5213124624862bee1e120a8311cd7a60547594d88837f3,
      0x7c1946f676847fc84f06ca3680a8323e3bb4810123b4e74880d893bd40a28aabf950a2f07fc8fd9b875d,
      0x804d9767abc580d99ffe2d207ffc5ce3be677e84dd93eba98128db6ec2007d595958acd57cbc5be7bb3c,
      0x7fadc82458a87f0a91476f257fe4b3d17a1d8041ea14c6e87fc928a9ee788176cc1a0f1e7fefe807daa7,
      0x80157eb420ae7fcc33a7eb037f6859a5913d83d114b734ed7727d185b0a481200f50b8657f9cc17df6b8,
      0x7e97d0f0ef437b711971ca567dc3ec31b1d37f155aa59dd28058a3addf7582469695f7db80017f9b5aba,
      0x80159636bc9b7ea4adca42f380315d6d4eec68ae51c221f07e27dd08d0b27859966377897bd12cbda61f,
      0x7f5b0a92c1877eec7bc68cdf80d262c16cfe806fb1f218867dff3479b7d9807a523f5ab5803aefcaebd7,
      0x7895b8c0a3907b408a44c9d97bb4526324da7f50070a7fd0824593f88a5283c7e15e3d507cf390a83736,
      0x7c7518117a8780897da0a5b4817625d7d62f7fa047d7bb8282f7f5d1befb85d590f41e5a80cbe2067cd3,
      0x79e3367397b4748970d3c1797e4eda3d7d117eb3e5764f397ff707fb5e3e847e1d9eb2567dad84a7b940,
      0x7a3eabe6b93f82126fa2c30e81f081f21c987a8fae423f5786f98f765afc85e593c523467c8e9dacb450,
      0x4e7464b483ff7eb4b685c28b78a7f9b857757f6736da8855813eaf73b2a37fdb4c5e73527f9c1eb46e64,
      0x7ef7ddf934647fd67270d41e8017ccaae2de81297f888d967f7e47dbfecc7c4f3571a37f803a69aa331e,
      0x8027eadf984c7b3266f6243180880cb07d91804ce7361e697fa8386e1fa5800dd19131c5803246139fde,
      0x80ae511cf26a7fd3e98064d57fe9541e52837fe87474541f7fc31d6c10ad80e9990fb05a4e8bc941bf6a,
      0x805a6ff4a04c818b40bb7e9e8e3961839bdc82d7a9fb106f6844f370d4ef704ef8718a83a2063adc5195,
      0x8f01b004f93a7ec1164e91247bcc3bbc88f47d08b43b26147bb6a3d0506f58bf4841655e7f982cb21a45,
      0x78ae6998365d7b0dcf7244657b0e7c77b35d7f0f729a8690826d09235690840a4df10e757d041cb053fe,
      0x7d780263c88380c49be616cd80bcb0cccdd67cbb301e25688060b759410685bd9e20203f80d090d1f315,
      0x79e4ee9f6b13748f9f856e7c7e43f22ed50d7eaeb9335ea07fe64a4de6a4848af2ad1ebb7da97336f1d1,
      0x7a1502ba234d820b976d5131820d5b06612c799e42fcf36e86e64fa788f885df95275a147c8e0213a817,
      0x4e741dfca30c7eb216b4e65978adab6503f57f6e77d3eb9481351ec005a77fd6b5af1f407f9b01c3d0e2,
      0x7ef58312f5f47fd4662b48697fe5c4d4aaf9815bbfc54aed7f8dff4641ca7c511d2e7f5c803a6f1d3c52,
      0x802773515b477b35677f202e8088b5e631d1803bb3a870f97fa8db0d16d9800f056d52d08034585ef9c7,
      0x80b1c96fb68a7fa6929626f78008b6bda3337fde90fef6637fc082c53ad180ebc4baf1214e8bc9bebb72,
      0x805a56976c898191de30cfb78e16eef85d9182b9a506a44468567b002d7770635765e1f3a1fff369deaa,
      0x8ebcf0a9aa387eaad573062c7bcf3a1013d67c98e5bc26677b333ba0ca5258d029bbf0f87f9922e82c79]
  | 4 => words [
      0x7ef992c264ef81e1d81e782884e3792d956c7f2297671f1d765d4a320cb67a33683037de929f4b0cce2b,
      0x801c3838ec7d81c56f4f3b198068225f78007fd1be0148f07f9a00b005156d21a1ebf9587feff6212d51,
      0x7f800bf34dc97fe25bf7d7478078d394a44980cba0ed21857f8d84999f088329b46f3f8f8588afa19965,
      0x8013be119c8882168ba1d6687fbac1d54bd87fe4e2204a8b7fad5912a3d87d0fe38040cf7fee19ee7156,
      0x7fbd62018cb8817e30ed1d8380d528e24fb2804c11bc9f4d8da7ca479cb98086735aa06681d8c0297cad,
      0x8217ad3a6fb0838e91e7bbd484407eebd5ce80a50907204a8044ad99c7f27cb5555085b67fedf665e962,
      0x805281022a737fbc9629d4977e322e25887ba3f78771bf6582f090e514c08b0db9786a0485cec2c8e4f3,
      0x809de4cb991d81914838f7d37ed0622f45367fd2f9a45de9819b0345320f7e26dce33bd77fd2540a16f8,
      0x8b1282db186d838ee43c0efe86de9a6eaf3d81062b6e20737e44aa1079877d6e0f00a2cb8303507f89af,
      0x80df41bf69967fbbc56524347f3f9e21862e7edb3c37e70b7f68e8706e327bcae69d02907f8592e53e81,
      0x8830bd51aa488a51f75ce74f84c747f3ba53834a613d1e7a81d6ef38f8ba7e60e7dc4a957f586570e3a8,
      0x837216884f267ce136e748c77f2718c2130287040a18e5a17f199187cd6d7f2f02f00c33870419be2815,
      0xcffbd23362a084138064e9dc8b20a03a37cb80a698c811aa7db1077769f37f1dcdcb440d81bd579f11c6,
      0x7fa42556e91e80920df42904806c50ee60af7ee65dd77d1a803153584c788429298be6887f4ad6b78766,
      0x7fb97ff37c6f8782758939db7f3feb2b8a487f8ec1c1f8db808e0c8108287ff7340b48f77f8ffe9e30e6,
      0x7febe29a5a03802bb52a2bd47fd02d5e66867ffdcf07158d7ffd68e5080a7ea03ea13524cf825514a40e,
      0x7e77c5277b4b76f1f1e705876c315fb3f1677c8660ff4324a691339a60f79ba1aa920aa14584ef3e9505,
      0x7f7579a6afde7f34ae10178c7f6de66ba5d3808953671b987f9a61a5c9fec32bd3930b8281a8919f0da1,
      0x8af65d63ae1683f4e0e0c656879c28516f53815bdf72a66c7e20ac11b4b07d3d4f79d1b282e31cf73d19,
      0x7ef5c84850497fb4417c714c806e577604f980fa5d50c784829a6dbb23087bc72054bff57f7b3bd7c207,
      0x8829ae0212568a5221968f3984f688cd563b8356d3163b5181e873815a057e4331e7799c7f56a3529fc0,
      0x83bd709127d57cde6a9fd7427efb5a256aca88e06e1b07ff7f3c057d39157f3a41277b48870414c25756,
      0xcffc8e5808d684152b4785478b16fd11dc8a809ad273cfcf7dbe704fdbf57f231b2d342481bf5764b625,
      0x7fa913377dc280945dd6bf1380b8b658053b7ea27a698b2c801e5be4e0cb84268aa188da7f4b000c2e28,
      0x7fba1838e5c5877f367ae92e7f3e8bd58acc7fa8a031518d808d69e7a2837ff6537226bf7f8d2ed49b70,
      0x7fe5de5cada78072f89706687fa007f86420800380c46cec8000813847e37e9d6afdb45dcf823ce66077,
      0x7e7b550ba0db76e6e48820496c49843a36ff7cae5b090455a682f2cd6b579b971563acc8458d20aec465,
      0x7fc32ca7717a7f7263389f9b7f6c8afddf04806cf805347a802d8d89419bc30afcb8043d81a75e619fc9]
  | 5 => words [
      0x80774390501e7d25847dab037d445f4fe64880e84b203908850736ca4c208371aceec9d972b0710c94d0,
      0x833f75b740717e9c507db5567f030171349d7fce840bbefb7fb0142414cf8caf8037dcc7804910f79113,
      0x80493c39e70d7f584230908a7fa6a28daded7ecd558842be7f411902aed17dcadc4884207bca6ebdb0ab,
      0x801944ee06157f2c88c265c8804a506164fa804690ae187480a89a7469bf8241f0f0ee1580232130c3b8,
      0x801472453e397f31d34192da80003b536c8e7b951c07421077127ddb2cdf7e697e7a22157e33f9a25493,
      0x7ede0e264ba67ffe75e6a3777c87fbade1a37ff33ec927b07feb819994af8272536304cb8004725b08d9,
      0x7f93c748d263818f998acc3781cacd56e2a46807e3d1a4827e101687eba6791b4e566c5a7c93ca3e27b6,
      0x7fe8884af9117f3437ad28f480a0d90de7ee7fcce50df1f67ffdd26a785b81cc614c3ced7ffe3c830795,
      0x79dd224c01237ee45e7956217a54f87aa8237f35a2d548e7805768ae14db8029c3c9383b7f603f600ac4,
      0x82c3d83ec3e78076d3560acb7f3a006db03a7b62e76a37aa7c76200d85d87f4f0feb94507ff456dcf214,
      0x7c11d89be8197c598c12d6d67b129111c3d97d1cbc6d99a97ded0cd31d687dce7e335265830610b52d85,
      0x83fe21f9d4088178c02991a77e46f191141a7c769fe587187948785d5b8b7b54c1e1df627af5e5eff945,
      0x4dfa641b15677cb23ef57a7979a3b0db679b7fcda6c4899081986caaf02c812f8f2bc0e57e3f0d9405d0,
      0x80f4e7ee59367f860f16a3b47f927f80dd95804270598c61806ed2160c697e77c99af0b68099c55aff8c,
      0x80306e5196267b6dac7f90b6806451646ec38040fd689f6c7fa791d936f07ffdda832e6f8058f3b3a80c,
      0x7f7261bec49f7ff8c11b1888804c303195908019f94c6431803ead3d3dc480cc97d292514e83254138de,
      0x81a28a3048e78891f2ceef538a10bfbb491f8171734c289b67d1c18d3c986d6f74359568a6b8a31cc282,
      0x72f46e96260282123d801f9a847d8b04d61c822835ae5a5a8478dc0ccfd953c34593971a7e77820ecf98,
      0x79e70eb8af587ea0595cb6b27a1123d5df907f0737bb9637805d434b91db802a06c8a6187f6ed26ea0c9,
      0x84413a0aa6c0804888d843de7e695d07f4e07b70b37f9cc57aa7506d32c37f653769dea97ffba051d615,
      0x7c19e0b20a7a7c50dc1370ec7add0d8341287d120ca57bcc7de68fa176f57de6e63d8e6e830ee836c444,
      0x83c82f5f3c048181a4fbde847e62578bb9707b0226c5b5177939540dcc707b4ce5d047b37af6bb6f2cf4,
      0x4df9c90374dc7cb26f7cfaaa79aa4f0eb7e27fd5bbb63f57819056ffe392812d29e984257e3dc8eec4d3,
      0x80f0c8de6dfe7f854d3ddb9b7f6087a43b998068966731cf80784c71b1917e7950d4fffd80998c48dbc4,
      0x8030057965e77b6f233283278065ddb8700b8030bec2babd7fa7b5040e8d7ffde5e3bd71805a377f78c2,
      0x7f7694c661d57fc94701e939806c1ff99105801c0e3b6a22803c46e5a75f80ce26c808214e83456ddcf1,
      0x819ceb2f932b889dd45d50ee8a187fe253fb815c0240a20e67d2e0f312356d6b12c6ec67a6af5b3aec80,
      0x72cff775543581d967702c49847e507fb1a482b5ce5ba7e5842a53bd5b6253dc8e766e2f7e77d337634c]
  | _ => 0

private def facX6 : ℕ → ℕ
  | 6 => words [
      0x7ff5ee2a1b3780e18d1bdbdc806529e1a3fc80ab2a7c170a7f54b62c9e757f95efa91c20839e017a412f,
      0x7e86d51e8a517fd405805213807aed1057b77ff40ec661958014b482c3077ccfa11dbcbf7fe60dfe5928,
      0x7ff6d358b704803412a8c9ba7ffc1bb4570181326ff357ac808c6570ebc880d7ecef2fee814cb67cab83,
      0x7fead402c7177fb05e43ffe37ffd0f22cc4d7fcc53acc1957fa39f77b58f7f4d5324405e7ff5e668a01d,
      0x8005b758d34d8007048b04de7fd5a8a5a2f6825757299134826b1fe1ec6280bc327a02c2809d2d55fe73,
      0x803208ed6b9e7f5dcd524a588123cc16428e7ff00d6ef5087fdba533b28e7f35b48aefcb800368f7cf06,
      0x80255799ed277f457d75752c7f770051ea958677aa42738b80821f71ee4c81c446840dc880d389eae42c,
      0x7fef74be93b1802d0dffd6d87fde9c6a9beb802385ece52f7fb5b28817937f68c277af888008d83574d6,
      0x8125f7c6087c806bf5a12c3b8217138e818a804bf457924b7ff253c7b2ce8023ba789e477fba626cd39f,
      0x7e8de7ef04f77faf4015e97480895a75022783a008b0b4c88197ba0907b480e067f40b0d800afbbeba97,
      0x80987638d05380b34924e4c981b66d41323a80ddf0fc325a80a47a5fd128812a3fba711a7ebde70ccc26,
      0x7d38502d744f7fd80caf480b810fb3e8a8f4809b510b61448354aa53031b823023b039e3813e5a969acf,
      0x8b6f07dc8dc580d1e23201548148b0a7cfbe7ffe618185127f9bec57e1ce7f996c6042c4808c3dc55426,
      0x7fb681a5650e801f335fd50b801898f814d88007a16840307fbf93169294801e58114b4b7fd6ab5c6d2e,
      0x7ff3ccabc6738105cb34388f7fee4e7dbcb37ff224e44f838013e53fe4f78001ff99e1fc7fe756de6e49,
      0x8041e41f29ca7ffbfa28eca87fe5b5328cfc7ff5217ddfac7fe3f046b3607fd4a1de04768b4002a0a6a7,
      0x7f73f3be5f6d7da5c18953b77e5282f2f6d37fd90507261085835d1986d3847f19c4c35376ab3043562b,
      0x85c539b3ac737f31a797c0d77e1e8d89773c7f04dfa724677e10f52530718a962638b5f2806f19100db2,
      0x8125f1c1c88980787317448182139093d5798053b84ffe767ff88cc26933802d2bd829417fba66ab1469,
      0x7e16bda2da077fc9fed4893a80c334b428568336ded910a98210c556a1de80da515b70128009c574db4f,
      0x80951f04489d80b9228e159281cc4ded263680e1c8257c9b80a4abb6f1028122550106327eb87bea92e5,
      0x7d4842f9f2ee7fd35ccbe7d28108caeb44b681122895ee998353ca5fd013823236499485813dcbaf08fd,
      0x8b6f36b4184d80d188f1d63c8146e1746d647ffc1e3108477f9de48576667f99d0716135808c780da2cc,
      0x7fb7d180618e801f32bb7d7780261406918e7ffed73707d17fbda28e8c3d801df2048ee97fd6c2653fc4,
      0x7ff3f2888a0281057b1cb89a7fed91a9e1137ff644f94a53801401c0dc3180021ebebde17fe7485f5577,
      0x8040b1be56088008d375f07d7fdce8d79e217ff2ee4369937fe4f69b68ae7fd448ba02e08b3ff66c6f26,
      0x7f76c223f70e7d9f86d08e067e47ef237e6a7fdcd87688dd8585c9a9f625848318723ab876b0a0f90a92,
      0x85cb3e2717cb7f45765488727e1dddbb02537ebc88c5f97a7e2698b6f95d8a8ebc3c9e04806f4b3e39a7]
  | 7 => words [
      0x7ffe202e0aa57ff7e6461ebf8001ee5717c47fbfc5c9a4637ffdf4f3b0c97ff73b9b4a6f7fb53b30338f,
      0x80289c475df8801f7a4b6a1e7fed567a44168004646a00278007d94698198040561f0b7080012e93d252,
      0x7fff023fa9818003a8059d028005326992e07fbb76e7341d7fec1ed6bc3a7fe31619af937fe0c0737523,
      0x80059dab9df5801d8da834007ffa624b68578006dbc4627e80118fba07e18013a74ef7dc7ffff6bc9cb8,
      0x7ffdd737a62f8009034ba8f38008a32f01d17fa3716b75dc7fc51e373b947fe70071205d7fefba4500ad,
      0x7fffb4a84d228022c21cc9787fdcff17569580025214ccb4800c08a8f851801861221a357ffecc176190,
      0x7ffc14dff70f801785a5002d800cf9dec9147f5ef6109fda7ff2df38f6877fd58161d6b67fed014504d6,
      0x80042f34028180000c5a60108001b25272087ffb68f3288f800e8995e32a8010762f98527ffe5f52f88b,
      0x7ff27939b55f7fed4011c98a7fc413ad87037ff6d032b5db8003abfab1767ffc99ac0b65800fc4feb46a,
      0x80277190cfeb800b104849be7fef3e8e80077f82e39b6a5b7fe0fdde7b667fe67a0c5e227fffa82455fa,
      0x7ffb78db24cc7fee5131c7207fd6df480e797fed91bec6687ff2eaa54a487fe21182b584801e61722eab,
      0x8055008f0ecd7ffe8e32e5bc7fe09d8157227ffa8ec83f5d7fa73b2e2ef97fc8d3f793e67fea3c3ae66a,
      0x7f3dc9eac1247ff2b822de547fed9ec4c9368001017f2c128006f412ee048008bff418d87ff443d0e58b,
      0x8004c2fead2e7ffde842f5ca7fff18de74017ffdfdfef59c800720674a0d8001b0f1fbe98002f55c3795,
      0x8000e510bc9c7feee8945ae18000c5613d958000e3c575fb7ffebaaa4f5c7fffc7bcb7648001f0e8db90,
      0x7ff97d98bad08000db2d2a4e80021b6da22f8000fd69273f8002cec299008002aa9778e07f421221777f,
      0x800c9861068e802a03bbb86180101755bf477fff476a3c847fa3307db1947fb00a61253180a6bde36939,
      0x7f7272d76e4880133395c1de802d1f584ee280171539a64180305761a98b7f44b5469f0e7ff7b733cd84,
      0x7ff23aeaa18a7fed0c2d40127fc6ac520af57ff6eb1f66b780022680e28b7ffb2a6e38f0800f4a24386a,
      0x8032bdeff416800799a31ef97fea229124f67f932218a7e07fd54c5544f67fe6a0db26587fffa47a261e,
      0x7ffbe5ff7df37fed4fd03a107fd418a843ad7fed0dc5aaf47ff30f3b5ee17fe2e1e1ab59801f45bbf2b7,
      0x80536f6d8c5d7fff2629095a7fe1348d063a7fee509c49df7fa8284f43507fc8bd3ef4ac7fea557ae80c,
      0x7f3dc4f0d9227ff2c92b781e7fedccca035d80013b085e7a8006c9d7cec48008bac9795c7ff442ee0e44,
      0x80049f8bdc057ffdec70f7787ffdcca5c5647ffeba1ef3268007434b3d608001bab661528002f23255b0,
      0x8000e08b94c27feeee9b62cb8000de5b792480008c3651cd7ffeb18e7c3c7fffc3fb5b7e8001e7c0242c,
      0x7ff99a832c8d7fffa4fcbae58002fb56809580014b72a92c8002a4c3b4338002af9618a87f4213b7a757,
      0x800c364b6e91802afea0a07d8011da4597d07fff3755c2877fa2ab6f28037faf8524efc780a5cbf8c7ce,
      0x7f7215e61aaf801106e55519802d4e6feb67801feb3a18ac802db1ba00ac7f45572a48c77ff7a8e0d8a2]
  | 8 => words [
      0x80000e86edf67fffd00a8d957fffe1c5ca5f8001949e1df0800033c8e55d800052a17ba28000bfb0b96e,
      0x7fff781872787fff379b0df98000620835d77fffef1e78e67fffaa3b90097fff44cc2e93800003c967b2,
      0x80000a857e9f7fffb99e49157fffe434843580019c49c30e80004da9476d800082667c02800059158cf8,
      0x7fffdc1c31427fff53d2d3da800033d634067fffed23c3827fff9323758e7fffa7cc13d58000063f06ee,
      0x80001231d7d97fff97e0e0367fffc9fc4a9c8002081109d080010ae2b6f780005ad5dc1880001df92a7c,
      0x7ffffb1f50fa7fff44a52fd98000dff87b07800004315dc17fffa57bb62f7fff6c02f3c280000a9c0ce9,
      0x8000150a77687fff5d4792797fffc50c8b518003389737f3800020b53feb8000b82d0239800038b011f5,
      0x7fffdfc17c5d800010bdf3587ffffc942f148000241171f57fff8ecfcae97fffa4149b7b80000dd0b269,
      0x80000b746b9c8000579c5b348000d4492efd8000266edc017fffe613c56f8000081ec5d17fffba9f0914,
      0x7fff87a771387fffd6467f9780003488efcf8001b75e938c800024d7a05780004a4c42df7ffffd90025f,
      0x7ffffcded641800041f04c62800075fb2d7480002e5101d480001e6306b48000539b2e477fffad133ef8,
      0x7ffeee8c3e2f80000c99d867800064a7c0577ffffad06a3180010634c6e080009be30aac80002e622ed6,
      0x8001a12cbe46800017cf478580001f21e73d7ffffc6137cc7ffff08b97467fffe9a3f6f880001e98e040,
      0x7ffff772bbb0800004667dee7ffffbb064a28000080521fd7fffeadb316a7ffff4fbc54f7ffff98912e1,
      0x7ffffde1dd5c8000241d1e097fffff3f6b867ffffd45f91d80000224b80b8000008cb5827ffffac070fa,
      0x8000129b6ee67ffffa1608ac7ffffd9748bc7ffffd2420097ffff768825e7ffffaa934768001954a17db,
      0x7fffdcf57c2b7fffabb8264c7ffffb49e15b8000099b70318000c2e0f07a8000b1e8a1ee7ffe85e5eb92,
      0x8001843579447fffc86280307fff85f3308b7fffc4fdd0707fff71307a6f8001a1ae862f800012b4ade0,
      0x80000d34a768800054e46b308000c40a68d880001fbb8e707ffff18bd2c780000bd009d87fffbc212263,
      0x7fff65edd5037fffe4f45403800047a37a0980017ad0b02d80004fe3e6328000498bebd87ffffe011e17,
      0x7ffffb36cf8680004745f3aa8000810a6b1980003204c34380001e755287800050f8966a7fffa8cede91,
      0x7ffef457d89680000b9091568000616361fc800025bc2b328001006e29f180009ada548480002dd0499e,
      0x8001a13ff83580001741d60080001e550ee07ffffb19aff67ffff12a90d37fffe9a17c2080001e4a8a71,
      0x7ffff867ee5e8000042092768000035c156a8000056b6d507fffea0bc4f17ffff4caef317ffff9a1966c,
      0x7ffffdefdae180002441eb2b7ffffef71a167fffff0b139c800002bd92f7800000ac2c3a7ffffb597f3f,
      0x8000121359f88000004baa987ffff840c3ab7ffffc530de27ffff88a8ae97ffffaaab3b0800195388f59,
      0x7fffde8bdf1a7fffa6e6e11d7ffff4f2f8b4800008c1e9d88000c68dc1fe8000b3b26fe17ffe8bed917c,
      0x8001881f43907fffd26a312c7fff84200a937fffa5bb0b607fff80590e2380019f544467800012f870e0]
  | _ => 0

private def facX (k : ℕ) : Table := rectangle 48 14 <|
  if k < 6 then facX0 k else
  facX6 k

private def facY0 : ℕ → ℕ
  | 0 => words [
      0x7fff47fd42707ffd018041a580024ea3c286800128b4bd697ffd3f3d058e7fff89cca4d88004291d7e99,
      0x80085762eadb7fff479ec7907ffde0e7b2eb7ffdc56f036d7ffdfb01bced7ffc188207c180008631718f,
      0x7ffec5bcf2138002e2f0c8f880038cc9ee80800c67dffe017ffce9a85f378007b1510785800479db4b87,
      0x8000e9f6ce257ffb300d2cb680022f792e137ffd691a1642800259e48adf8002533081da7fffea8b9dc6,
      0x80018ced97dd7ff9bb4e53eb7ffaa9d4ddac7fefcb6abce38008588d49047ff8b25a3b517ffcc10ada48,
      0x8001411797a1800a5f3749d77ffefbc98c3f8002daddcffc7ffd00e6201b7ffaa4a0c2b180005eb19765,
      0x7ffe42a0eb098007086d87b7800682951139801a00d1994b7ffff286db7e800aa5d75d2f8005f0a35428,
      0x800076543a4c7ffd933bed31800117d399437ffe0f63549e8003b83bd03580036f00fb6e7fff7ae76679,
      0x8004427e42da80077a573c0c80033cc2c9fe80005b4fec4c7ffcdb7083117ff98c5e711e80041b336d28,
      0x8004b2ac63aa7ffddc9d2d977ffe49de8bed800f782a219e800241f95cdb7ff9b8870a887ffec125d07b,
      0x800416c28f9c801191e233d88000a79a958e7fffe79bd1e37ffe37ec7dc77ff8a7b8045d800505e30e0b,
      0x80006733e34c7fffaa6d730e7fff8ff549678005044d8b6a7ff6ddaacd697ff5a7f9424a800001f27141,
      0x8019212548627ffdf77f250c8003fd8336ba80008249139c7fffad90e21e800110975ca17fff4156ac21,
      0x8003a447183e7fffa1f4f4157ffef828c9017ffebe484f118000493f5495800365bbb9818000465c4c00,
      0x7fffeeb1e78a8002b4056e187fffad2e3c2e7fffd166a5f88000294000467ffff005759e7fffffa99c7d,
      0x7ffebf297ba8800024be390a80005d469b91800021782813800071198d367fff7552fd8e8019438aec5c,
      0x800069c27a4e800723b154b77ff7064257cb7ffdbd8b3fd8800ba3c0c7198005ed6cb9c87ff1ac68117f,
      0x7fe1b9b1ff4f8003747f393f80093a1ad91280044949130c80089d34476a80108667f3e17fff1d0ff6ac,
      0x8004321768a98007866e42478003ee555f7b8000b0a21d5b7ffc779bc2167ff8b7d6dbec80049a537252,
      0x8004ca7f33c37ffcdec7c37f7ffe99de7814801727ff84e78006dfdabfc47ffa06879a357ffebc9346e3,
      0x80041986350d801183afb0a280009aea24e57fffe176018a7ffe4b104e927ff8a22f15b1800509013996,
      0x800077e96f037fffc2dc5d4f7fff7b38dafb80055816bd477ff6d79eedde7ff5a3a05191800002feab44,
      0x801920884f047ffdff3060be8003fb976fa380007fd6264e7fffb5bc00af80011a7149bf7fff3fb198bb,
      0x80039e59fcd87fffa67edaeb7fff1f5320d67ffe7357f5a480002a828ead8003630df148800045e90951,
      0x7fffeff2ac978002ad3385267fffa9b22bc77fffdb32bb1c80002a57b3137fffeae280ad7ffffea6fe3c,
      0x7ffec03ad928800047851e2880004411275980003c207faa8000795072607fff729c8052801943d2684f,
      0x800068a5978280070b1efdea7ff72ed86fdb7ffdd9e93541800b88f8c1a38005b07f3a3d7ff1cc828fe4,
      0x7fe23e02ec6280034a3a149b800920eeb0a380063e059f068009bd3b09c98010949914527fff1e19242a]
  | 1 => words [
      0x8015ba379808803b4dee6d927fb5fd4289867fe2ab154e168068d3ccc93c8023871567fe7f60b99298da,
      0x7f3fb66da164800ef00462b280300fce957a80342c77fd9a802c1a3230c3809e1d726bf17ff41b6251fa,
      0x800a3205d21880050d595d017ffce6c83d8a7f5e465cabfe803d069572817f84f90575417fa8ab3f3363,
      0x7feb6e291c2d8031b2fbd5117fe6c5f2f2bc8022fb88e6b77fdca5e348458001273f11d37ffdddfbc4be,
      0x7ff73a4afa368036fc25ef658012158c5be480efac864fc17f4170eb56ac806583d9fa3e80272da3541e,
      0x7fe7190563de7f4fcf350f747ffad91d5b1e7fd6e4eab7d2802e249e13e38043763279d17ffc5923353c,
      0x80119320cfc37fa430f30a0a7fc75a1f1b4a7dec429d77b97feb794517ab7f3909ff40617f8e7028f84b,
      0x7ff0a41fec9c80101de2eb627ffe27c2b2e2801a53e22bf17fba56f873467fe35f0e2f8e8008ac0875fb,
      0x7f710f4e73d07f477a92bdc97f9d09b573077ff1544d08c380509e21299a8098069858917f9c6663f4b8,
      0x7f7cea7ded85802968916521802e6249d7997f065c545b2e8019d53a57bc80b451e6effc801f236547d6,
      0x7f7c4a3e215f7e5d5eec8f557fee946dc6e87ff9f85491cf8022bf6b1e2580b71a109ea87f8835971d5f,
      0x7f9dfa1c1903801b6132b6938027513013507f7405f1365381036e968fc981010629d9b97fe3ab602715,
      0x7c8df1a3fbf0801a8964eff67f75bcd706fd7ff0ce732c1e800ff13366347fe925304b5b800c6851a725,
      0x7fb63921b4b580053b31497f801204a6d19e8022ffb44a4a7ff35e840c467f9ee58f454e7ffc9b674d63,
      0x80027496e0bc7fa574d25ea4800af12ef0598005dde610427ffa165620978001c608d2f680017eeabfa2,
      0x801e981263ba7ffb047c0b027ff897efca697ffc17cddcfd7ff50ecf37a18011f7b89cbf7c8b464f4239,
      0x7ff8ccf2d8177f85e679d3b48127108e29428044059105207e606e67f3407f1259f90d1b822087b50dc7,
      0x82cc19a4e99c7fb2717c63c67f28be3e828d7f899c96d6d07f2ed3b70e177d8997c0825f800de14e1a0b,
      0x7f73730725577f451db4274b7f8a2a1e027b7fe9f7da0f5d8058a6374e3880a6a19998b07f98d3ebce4e,
      0x7f872ad20ba78039be87a6a58022c4177bdf7e79c3ef61717fbf40261fe480ae7e838486801f78689755,
      0x7f7c312eff457e5e43782f7b7fef3575b81a7ffa0ec496448020fc9df3fd80b794603e537f87c3e576a3,
      0x7f9bd5d1afd88019c7f6185f8029472399547f68cd8e91658103a976c6058100eb5c9db07fe3968e2a44,
      0x7c8df377bedb801a15e4f7757f76338b74427ff13cd6f6e6800f2eb7ccf97fe86ee09b00800c7bcdfb29,
      0x7fb68384781a8004da079e63800e703140cd8028de49517e7ff59914e2117f9f1069558e7ffca0210642,
      0x8002656215337fa5defd727e800b015571fc8004b36ddea47ffa101ece4680021b9e90e380019a23924a,
      0x801e9ed278997ff7b4c784757ffad9e55f077ffa36e421887ff47db00c82801228fee2a77c8b431ae188,
      0x7ff8f33d48c47f874322eeed8122346c3693804121771c987e634227ad767f16e90a8280821ecf6fa84e,
      0x82c28ee377587fb46ace50e07f2a1bdc07e77f67e5e2e5e67f1a0bc0249b7d89d895dbe8800de988a1aa]
  | 2 => words [
      0x7f75fbd3b8dd7f561d056f8181fe6802c2cd809b6b4ffba67c9fb1549aa17e80dfc913a48563924741e6,
      0x83437e2f5a527fddf3d5d6c67f454465b08d7f1f68a0311a7f4d2adeaeb37a8916245f988030fa6ffb2a,
      0x7fd54dc69fe27f626f80051a7fe6a5129244817b570e8ffa7f03d49f5a5781d99a45f58a81ddc483245a,
      0x80420c38cb708016754a95d28030c88e93767fadf383d2d5804593aa2a227f58eb165152800fba6cd72e,
      0x7ff85b7e18107fd1308e42ce804c62ef897d7cac7cca9d2a8498c86fe63f7ec64ad0164e7fce9a854353,
      0x80a5dcb025a482fd45597e60809247455ad4809ccbb326067f7b5aeced037edba2ab7ad98005412eb0c5,
      0x7fd3920153dd81565f9b7a6e80580bbe76398ce94752098580cc305f020d84715ec8247482838ab47cc0,
      0x805ab99a91057fcd2b5ac88a7fdfb336a7517f8a9b76aae6815fecfbb5078019c262ad7b7fd5bcb46f83,
      0x842917a51a0e837f168031f3828429a3fa2e80662d2bb8127e6607b283907d2fdd84771f820d06da4d41,
      0x82aeb20c99ee7f79485e4a937f016103e01e81d372413a267e3105c3d3137bfb0afb8a8c7f67c07f13dd,
      0x8394cef6ab0288191ec3777780b472a0e97380868f30c4607fafa16dc8097c8bd653dc27820a36d537cb,
      0x83891f0561957eeb7a0075b47ebde4a7b54f8357fae2cd067aa9eb8558987b44d770b45d81931e73ba58,
      0x9af8739868cd8044d57826f48417d94f874e805f0c3da50a7f62883463598046f678de078005623c7b8c,
      0x8108bbabe40780047fbe14ed7fd4f0204aed7f39741acbc280579c66058082523de1cf677ff1b3e51d75,
      0x7feb3c1bb81a82a94ec50b0a7fb17b232fcd7fd63a3bdac8802f3089bf247ff69e65b0af7fe99b4591cc,
      0x7f721c3c7f9d801fa25a8e0a801802a54dc98013cb39eca0803278aaa7567f7c44e2e9ad9af819e05b72,
      0x7ff48ffda8b3808375280e6077c8d823c8bc7e4678b2b7578cdcdd2e1e118821cb370d156e182ae8b7e1,
      0x7385e8d4496f8136391f149683a3431e8edd8252d099b49283a68d688d5f94b1c925bcba8006421e7382,
      0x84190d4cc32a839838ce68d982f052220f6d809011a77c697e41ad0e5b407cfa95a697678206daea6c02,
      0x822df966d27e7f42382754537f5da5dc87b184071e83d6e07fe51a8be7467c1404b222387f6583c9619f,
      0x839451b9b1c28814daf3aee180b6b7498ad58087599111d37fb94af1da3c7c856452edb6820d10651cbc,
      0x839d80a9e3c07eefc453d50f7eb036b0daca83cb71b47d337ab0fe429b0c7b486a99dd108193930a3e39,
      0x9af88fe89f8f8046a776a0bf8414818ea7ad805bdf8208987f66eebc8bb1804a4c19089e800558f09a79,
      0x81084296f4c5800650a76a1f7febc56665dc7f1a8f55fe7b804d2344f89d825169c90c987ff1a9094f64,
      0x7feb7d06e2b682a75ec5c8fd7fb1668f39d47fde08d4c12a802f31d3c5417ff52c8a1ae07fe8bc90fb88,
      0x7f71209065808035e71b22df8009c33e8311801b0224bc8a8034810c19467f7b2309dffc9af82426bd7f,
      0x7ff415dde65d807edda6528677e2afd97b247e579a55d84d8cceb50c37548810242ea7826e1d0760c7a3,
      0x73afdb129857813932e99e0c839f91a9a1d682c06140b12083fffb77ff8194a9e91bac4e8005b4ff917f]
  | 3 => words [
      0x810fe5921a257f6fbb3323217b71d77ce4387fe8836eba6688eec401a2c884dd932ba91a705e99afb8d6,
      0x7d5583e10aea7f263f0b3ec48061d7e4f77a80bdd4d0301180c97c4b8b2d8ff88d35b8667fe040535618,
      0x8073f0395827809f6b0174d17fba66b121fe7f10bbb34f0c811e10047a797cf5075969f57b546edaad6d,
      0x7fd492b483457e81959059d4801939af28108034efaa68c880066727f9588244132be80c7ffcf70eeddd,
      0x80542c946b4a7ed20df2651a7ec35dfc3cc282a713118d8f74f76d9a2be3809b8905efe37f0c3dde0f31,
      0x7e6d482e165b7bc4a62c7a687dda863ec0347f43f68668378043539eebff823dbea1c6ed800be4662165,
      0x7fe7bcf3c40f7f21f5882dec8103d0fec6c4611908ce8bf87dc966abc9f47628bc32720c7a9de20bdfb9,
      0x7f75df97202180612775c925805d4f5e3c89809d912757337dff5e000d4c8100da925c91803c52ec3b0c,
      0x75be861a2d337b40974e86807a1647dc66387f167ecf9a858241ceef95d383b42d49f1be7c7ef24848f3,
      0x7d02995c258b805f18adb6bc8153d6816d1f8164bb537b3c82beaaad430b861c87b89fb180c2042dfdbe,
      0x77f700e94bfa73a40a8153d17ccaf4085d1f7d9d842b197d7f1ce6045a2c83df1da7c8587ea743f2e8b4,
      0x79dcdaeda43182e7b47fa85a81f2e786c6fa790d8cd473db858c64df158d848c6a4781017a60ae40f2f8,
      0x39116981e59d7d2d6040b99d75c86dfa9bc77f4a1bc5132281e8b625627b804d427a8f4a7ef082b176a5,
      0x7f830a7ca2c67f9ef0684a217fc95f192f56814fc179a8377f8510e38eba7b8665a38864807c9e81d659,
      0x803b9cbceb57793ce57a1a4080b7993a489880643ffd51387f82c90c2d79800cb5b7d3f68056687fae33,
      0x80859894a3be7fc4abdaf8f4800f3f82d3d17feea41010b87fd5eeb7204f81439f3f5216395689b9d318,
      0x80eb1b61489685565f1aba9a9307ba88664d83912d30a1d35de1e4f1dab6687bed8d9779b24c2415491c,
      0x8aa93a90644f7f77d9da66d57d54afa8e8987da59abab5f07d264c6392714617d13a99b27ef356317784,
      0x75de4f93d4ce7aec56c52b427948ceb1ec657ec0e3db6a5c827dfac6b7ea83f624b181ec7c9f347cd9a4,
      0x7e968377be22808bba035a9b806121b65f277e7fa18fb4c37f931bd61134860423b60e3d80c9dcafde3e,
      0x77fbcf1ef19a73a739e0a6b47cad2dd9a6957d972cf984677f0cb73de39683f78fe75d377ea514821ea5,
      0x799ee63ca9ac82eb1b1d5707821462244ab5778fb9473c00856f9f4a72da848042a78a2c7a603cb1f3ce,
      0x3910d6c6bf247d2b2005f9cc75d0f92fff347f5267faff8381df1ec1d71e80475762f5217eefef181ce1,
      0x7f825561709f7f9b6a85c31a7f929872d5b381904725942a7f982c89af7d7b88440d4403807c92c237c8,
      0x803b29c2f960794028581cca80b801fe369c805186a4a8947f82cee4f37e800edf82995280587bfade1c,
      0x808913cf04127f8d3aefe57680316130c8d87fe6c3c0bef17fd2f2bc6d8e8145e18b5fd3395685fc91f2,
      0x80e9cc0be008855ea037ffce92e2bac9dba4836def6250c15df78b365fbc688fb703fa61b245ef8f3202,
      0x8a637dd047a07f53a54635e77d57d73d55a67d69a60527b17c936c6fd75d46319e1a0fa37ef4a0821357]
  | 4 => words [
      0x7f31d2e8557a82ea8d441ff98437858f6a277e8f2653176377d19a179b467ac3332a564391a4fdd78d8a,
      0x7d9be86c965981ea50f697c880be431d40358025f067772b80063ab2e1d76ea70701ec827fc361a8ffb7,
      0x7f8d1e376e3b807ae350146c808acb4c10d580b3c1d7d81b802b09993d3e82b9a017a507855bcf9abe17,
      0x7fe49ca4e7f9816cf0066bd57fa1024b1c957fc5c39a6db57f60b37841c87d35d41c73307fddeeb29bfd,
      0x7fb4d2c87cc68183d2810b6380b773a51d5a831e3c386b8f8b10898eafe08164f72b3a17820e080b152d,
      0x815ce0e2fffa81086a39f9118303ec4efbd78022a26e76f78003e9ec521d7d93a5ac391c7ff31290c254,
      0x806e172edbc17efa1ceca7537de946b776389f5076587c3e8278d9db153a8954c2dca21684df95692764,
      0x80290235c5557f68b8f0a4bc7fbb5fc8fd097fce5b93359080a60055399f7e14493d81e97feadf602c16,
      0x895c11a70387821285e8572486c42dc03a5680f577d40e167f277dfac4487edd2edd56fa81d7afb094a5,
      0x7e7a074a0b617fad05a1c6c38040559edd5d81acbf9474db82306ae2ec4f7e9698f437247fda03b744cb,
      0x8679e674444786ca0b5a2f93858460725fbb83855240ea0c82583b0001f280e662a9c9ed7d881b2b328a,
      0x7f195c5b29e07d873976a38c80b0f5430c8285a114f87ced8446eb7a1e1182ffdf0abdd786c2f73c25d6,
      0xc745b85d447184416fad8f168983e2023247806ccecd07267dd6c29eb34b7ebfc3c337ad8208360624aa,
      0x7f158417249d8099f331064f8094b7fc30367f5520db76fa7fcc97cea2e182eef0103cd97f3f58f97582,
      0x7fbe472770678698f9b4b5b97f6215d940e77fa435f9ca25807e0d4c1e3f7ffe94ba7a4f7f8e30de087d,
      0x805bdd7f1eeb802129a054f57fa9fc2f566c7fed600bf9e87fd2269a41017ed122c5daaac6af9c751bb9,
      0x7e2ae3ed407a75a478b01e726ff01aa4cfff7d6e5d566726a2712471a56e9992006309804a5a7c446f26,
      0x8954203c83757e2c517bcfaa7c78d72110ad7ea745a5b4ea7c9ca4366c85bd7650201f9e81dacddcfeea,
      0x8946bf9a52808274a4cb84b38750c51b2de1813f7b9eabb27effc4e77a667ec77c97b47681bd5b0aaf1d,
      0x7c95f8edac1d7fc69c960e3d8142177b8df58299344f429484d1f4829ca77e8d64143f567fcfea2a623e,
      0x8670c26c3b7f86d0c09d776785bf708d5ac5838f3cb76d1b82611bcbba3080c6f8c82f3c7d816c185730,
      0x7f5ec5dcc2d67d7999cce5008090f5fd6e1087757ba5c156845f0485fbe3830d4909d64b86c276371c2b,
      0xc746851d9dcf8441ecd99e30897adee186bf8063e814d4817ddfa8eddff57ec401197a3382093fcc542d,
      0x7f179d05fab3809ca17871f580cb334f4d627f1cb334b3777fbe6773107d82ed43511c3c7f3f88466088,
      0x7fbeb74c85388696a0f980fa7f60dd0cf2d17fb64bc0242d807e0413ac877ffd5c40e5a87f8c7ad92f1f,
      0x8057d18068ff805a01d2315c7f87b16b4dfb7fed5b259b6a7fd4c4b8274b7ecf46c1280cc6af8eb8317a,
      0x7e2fd6b5d5177599d434a54b6ff6dbe1c0fe7d8ba0d4e1fca2669bd2ea66998f70a9a33e4a61f8f43874,
      0x8984a36784117e6799eb3bbc7c7789be019e7e3a42ae42747d0a2cce5e55bd57ea3a610581d9eb0528da]
  | 5 => words [
      0x8032487a9e367e0ff5bda1687eaf317bd6087fe9172d65ca82529026fbb3819267fb31297816c94cdfbb,
      0x82a8d308a3e67f9fb50b94917f46bdf706a87ff899c7a7767fc2337f2aaa87306a61a7da8035c0412be7,
      0x80239ba6d7597f7fdaaafe2f7fdb9211d48e7ea9b36f5c237f3c2447bed27e89fa60433e7d56f89f2ce0,
      0x8021d8921c6c80181c5506ee8024e1bc92a9805090f986c980925990cb5b815b9116c7c580176dc0303d,
      0x800c1d5491927f9edec18eb48009a8814f1c7c45687601517b5c8992bd107eabb9d1986a7ec582c94086,
      0x7fa1436da15a80e872c3cc067e595cc49c598021f9f23e24803a2519d6a4813d0cc89c9f7ffe6326f9f6,
      0x7fb949cc6863812545d9a790811e0cd0350a7297914a2d5a7ee89f2377f27c3d02bfcaf07e277d4b3cab,
      0x80218f948dfe8074ba3fbda18000b77e84917fe7f81c83e1806031465acb811cace826f77ff71ea1988c,
      0x7ceb61d0cfe77f56355c59d87c2095cff8137f76a8f776e380130b8080b97fd725676e6a801a675c60f8,
      0x82769ccea65f80760c025c377f21e1e42d717ac6de5c63927d06690d968e7ec2cf1e566d7febc449770c,
      0x7e33f3f7ef487e500569a3237ca591fd23577e2bfd293f8e7ea51ea666557dfc1e83414e82576e84a147,
      0x844acf4ecbae8099149e20dc7e4fcedea2927e4a5847cea97a33ff06cf737c178039474a7d1e08c078c8,
      0x64a3b3bce7317e158e5f03197cb6eac12f6a7ff4e55c0eee80e7002c92af80cef6ad509c7edce600d856,
      0x80a05493191b7fb8c9c2246a7fbb0fc0e4888008cda326be806a695296e07f71aa8be7de805c5ee45c6d,
      0x801bc49d5d257d8724710f878030ee982486801ffef06da87fcff0573a3e7ffca58118a78035e82f90c2,
      0x7f8aa4fad2eb7ffeaaf3587f80394b77dbdc8013d68a035380327ed02794806bfd8b56106500d6b8f5d8,
      0x8118626894ae853e5f0d957d84c97cca63e28092b680e9c772c672905f1575877a7b652c95c067628017,
      0x756f200eba3881861125d35a8380de7d1b0881cb04f87e618387aed063fd673aba26b7287f0d6c85f3da,
      0x7cef1addd5a47f321a2e0efd7c0c1ded26147f5eafcf8a0780179cdbcbfb7fcbebbb8fa3801e4f432959,
      0x83699c0caead804c439990567eafcabe06837b3ff5861d047c018131a29c7ecc92ce11537fef76bfc2f3,
      0x7e3a1a1b8bc47e47419004487c7df890639d7e2654d0fae27ea4996276937e0c11201222825f9e92d533,
      0x842acc34acf380a38416ba9c7e5c2426d22c7d5e4168de707a3189e49d077c116757e18b7d1ecb4bd39b,
      0x64a34eda38c17e15ed000ad37cbac5d683837ff8c1cfce8e80e394d8703080cdcec84af67edc6d4fc5f6,
      0x809ef5ea69a77fb81b7db0b17fa4972e2ff0801d22e624ec806e9f9f3b397f724f27db10805c3e94d22d,
      0x801b86cb26257d87e9a33c2480320e7f57368018fe2509957fcfdf6788ad7ffcd2334bd28036474abe6a,
      0x7f8c7f673d8a7fe68ae56ab98047ba3faf618017615cbdf48030fd764cd4806ca2bc0fc66500e2b07507,
      0x8113f0b1535585470272eb5084d76626c9858089fe920f5f72c5e846037575820636566495b97fbf5057,
      0x75635be5bc82816355b45f8283819e40fff982433f434b52835f466ba3816749257981c57f0d61af704e]
  | _ => 0

private def facY6 : ℕ → ℕ
  | 6 => words [
      0x80016065cf78803fbd0e9ef1800f47fec8ce8090c94d29e27fe3aaef7b487ffd4ed5a2d2813b76107a26,
      0x7f6919f350cf7fbd3da8181f8035aee203647ff417f028f07ff85dc43b307ef3163464737ff83f83986a,
      0x7fff9840a1a480085fb5bc0f7ff6702adaa380af470e932d803f8e542296805bcfce3b38807ada4b333c,
      0x7ff108dd12817fb5650444c58007c9ed033c7fe73200d95c7fcf029853827fbda3b790867ffdb69d39f2,
      0x8002a1f15f8d7ff951c9ffa37fef0172084d81124997c10180c0fc42a0b780587226b54180416a0adca7,
      0x8000f45adda57f968c89d1d680567b9681a77ff3e030f5477fde938c8d277fbf3d01e61980025de6162c,
      0x800d0ef81df37fbcbc15f68d7fd1097b1c05822fc5be08bf8032b1ab91ac8098ee1a31618048a6e30ba2,
      0x7ff1e543f6977fde2d30080c800526a711d28008c32628157fd560e4d4507fc9bc2c9afe8003e9a64cac,
      0x804e0fb680af8036803ec3b480d62a3a5101801f2ee463297ff93d7ef3fa800e077286b47fd31c19f412,
      0x7f6c1c44d7a57fdb391caf58803d4a7b327d81a7edcf01eb808efc2391cf805e1d006885800316e3a309,
      0x802258ef57e080404977f04380a211140d12804d68327601803897a3edad80744f2d35197f873fa7f0ff,
      0x7ecfb31c9b7a7ffd39c1dd8b807139cd64ef8026086c3aa28151a461569480d707e0381180643f09bc2f,
      0x838765fe990480403960424d805dc2757ea77ffd361ad5667fe07c222b2d7fdba91321d18030f2f071c0,
      0x7fe93496db758009b1c882fe8007be17dcfc8005c44e62ae7fe56817cc44800092051d2a7ff2a473f096,
      0x7ffc0b7b6dd1805020e862227ffb71e2b5317ffc4619401580061822c03f8000e03aadb67ff7b8ce36f5,
      0x801939b9c92b7ffe595cc57f7ff5ee11030c7ffc18d3959b7ff53fafa9277ff316d1da7883763d569c26,
      0x7fcd56e14da67f3e6674b9c27f977e0d22637ffbd689f9a381b26d20029a816c0f62307a7d0c054709c2,
      0x823057b6d1a17fb43b2dccbf7f4bf23092537fa2675ecd287f448ba147908355e2aa02658024b551a4b8,
      0x804e64a1f54980397431a72380d10b382adb8020e73dce067ffb73100c3d801313a261057fd476a48446,
      0x7f3ff2aa83067fe6b7a34845804f9c0e1f2081734d63cef580bab4afe50a805da798ba228002e2253838,
      0x8020de32218080433b91676780ab869b3a06804eb1f681268037f4d3bf7e80714410d0917f84912b36af,
      0x7ed56436b4237ffa9cc4e9ad806f8afbd2778053213e25a7814f5f1b5c8b80d7ef91f6f98063fa6452e7,
      0x838778bc6364804013da0d54805d1da60b477ffc953aff887fe0fa5d92a87fdbc5f4f38f8031043c6edd,
      0x7fe9763075208009bfec370c800b35f0d7408002db6653557fe4f9dd1c0b800077d106767ff2abaa82fd,
      0x7ffc1a7bb449804ffe7116cd7ffb1dde967f7ffd38d45b63800621a9e7268000e197d7427ff7c031c5ac,
      0x8018ea75a1e480022e655a3b7ff3a195cacc7ffaf6ea4f6e7ff5aa0fad357ff30374a39b83763b34372f,
      0x7fce918006de7f3ba60c11297f91c74330857ffc4c00988681b37d62cb1b816dd247e54f7d0e6e183b99,
      0x8230dfed12f57fbb52012f127f4b968c43a57f839a392c737f4c3af88263835397e68c948024d91b8326]
  | 7 => words [
      0x7fff7fe5e1c68000363f1638800103036f587ff0b3b000b07ffec0af0fde7ffd17aefafc7ff4f795cb43,
      0x8006ed6610568007e1a983b27ffc5d3c03c68000eb88e2b78002cae711038009a26e3dd7800007b068a0,
      0x7fffb1cb52948001a5c5f4e180012b48d29f7ff0b0dd33f27ffc749c29677ffa8e7edd4f7ffb03c86adc,
      0x80017fba96c8800766f2e26f7ffe5882dbe580013a057e2780042eec82a68003765224f97fffded2e8f4,
      0x7fff96a64706800261d9c6048001768f0a287fec752bee747ff7b254028d7ffaa58b68e47ffcf4b141a9,
      0x8001088de9f28008ae650f107ffada001ed98000960850448003bcae4d568003df2a4ebe7fffb2e5613a,
      0x7fff5114dd97800454f560ec80022a89ee6a7fe3b69bdce37ffd3409405f7ff890903c597ffcb16ab885,
      0x800170bcbada800425465a047ffeef3d11267fff8b9dff1d8003f81dd67980031b2a3c707fffa559196d,
      0x7ffeae843f267ffc3e538a8b7ff5b93d1d567ffe555434348000c37906ef7fff8df484ff80032c894599,
      0x80065451efda8001f6ea8af47ffd0a81b0f97fea26fc77447ffc61dd32ef7ffc0cbc708f800007e79b61,
      0x7fffc8765df67ffcdead73c37ff99f6165d37ffd446c7b027ffe1d165d667ffb5fb0ee8680049f52dd95,
      0x800e1d39b4427fff7564c2947ffadeefcd647fffb6667b0b7ff1db1cc4747ff77a273aaf7ffd16ddd81d,
      0x7fe604a87f1d7ffe5a3bea617ffdcc06d36b800034eb61cf8000f0269c24800149cb3c7d7ffe460fd57e,
      0x800091d438877fffbad8dc117fffe39a9f447fffa0ad570a8001295f258f800076e0befb8000667a0e4b,
      0x80002037791b7ffdb9e0b55c8000127b7ea1800016fe92f17fffd4a024aa7ffff63186d8800047536ad4,
      0x7ffeff2e56c88000223d39c1800056c6d0528000243d1a78800070faef8180005874e8267fe6acac7d94,
      0x8001ecb8d96b80058a16ae44800131dc9b8f7fff9f5b156a7ff3a6d180f37ff517d493668016da980953,
      0x7fea41b012e88002eafffb398006dca4a34c800368b9d0b3800780f9854a7fe67f17cb617ffedb13e937,
      0x7ffea22a7faf7ffc4287ef177ff646a1286e7ffe71a76de780008ad2e2507fff4b5a561880030707e010,
      0x800824d2b278800156c5298f7ffc5a6a8ee37fed1b978ac37ffa623815ee7ffbf8f7de3580000545272b,
      0x7fffdda5cc227ffca9aa376b7ff91792ae1d7ffd2e7216de7ffe2c3e7ba87ffb826644b88004cf5d0be9,
      0x800dddda6c317fff97e19ead7ffaeca1bad07ffda55d9a3d7ff2227e97267ff7765522607ffd1be7fa88,
      0x7fe603adaeba7ffe5d31cf207ffdd3fd3ada80003bcbc38c8000eb32d25d800148f47f8a7ffe454f298b,
      0x80008ed87f3a7fffbaf029a67fffbe76fba97fffbeb1ee4480012b5a70d9800077f252a180006605d57e,
      0x80001f712c1c7ffdbb12219280001743300a8000110665d87fffd3bd7ac57ffff68f107a800045b8a681,
      0x7fff020ad93e7ffff79a7d9d800070ee0a4e800033839e23800068cd40a38000587592a07fe6acd577b0,
      0x8001dabbcb718005b7e5d4a680018fa9b6307fffad87d91c7ff3911e6a017ff5027694ae8016ae3aecb5,
      0x7fea415c816b800290baf59b8006e6de74ff8004f36ff8c98007099f2afa7fe691da89577ffed7fe3600]
  | _ => 0

private def facY (k : ℕ) : Table := rectangle 48 14 <|
  if k < 6 then facY0 k else
  facY6 k

private def rem0 : ℕ → ℕ
  | 0 => words [
      0xbc5fd7c07ffcc4dee66aa4e4940db92745610e1339e5607ffe3dcf526ce3442c0db8f7d03051b7f7d860,
      0xe7052539c8ca0040800578a042025e489c07ffb619629115dec4c0db8e06a70685c8cebd080007615245,
      0x085608007b8823186316b8708001516def17232e85880042b3cdd5f5f7caf8db94d64c46f111a8a007ff,
      0x106eeb6cb18208004a9d94e5b151e1407ffd1d8a56b718e1f80db8c124fad1d164ab80800390fb6871bf,
      0xd87ffd93156c8a871c1a0db8825ecb54f82edd787ff6ed3b738e346e870800aeb92c610a0ebc807ff7c1,
      0x9057f0eb1880032d3d0f7aed6ab007ffb3d4e182914f66907ffecbf5c9e83264c907ffa11b86df6503f6,
      0xffff64fe577dda7b90800248b983f6e9bf8c080023f71f872e0382a8db9b457ad5f55ff35e880052d32a,
      0x9ee84b880001ab6f7dea4b24c07ffc42c46b2ce2a61f88001c3e69ef174319d88001665f2089ac4d5907,
      0x08c38a41f8e3ef0800fb4cd118a3cbe2307fff684c4c6e133e31080028d531a0b11fd160db937cdd3ebb,
      0x5c3080046ea6cb1452e0e207ffe33cec7b6877cb18800721f25fafb09efe08000d4c9706445f5d087ff6,
      0xced27fb4c08080008f73e314ea967408008215786918e02f4080057e2ef6f9f381600db9beae530589ec,
      0x07ffccf09af4e6f7c5007ff9b0ccd6fe353f3007ffb511d3aaa10d72407ffff9e03c42aa3b1c0800d4b9,
      0x998250a8080006ebd81b9717ae8080003d3a9d3df9af400db9e6b5358b59e9eb00800661aed97d772dc0,
      0xfe3a7012141b070007ff9446b9ccf0ef24407ff8568ad9c3a00b3808002b24f59896b281c07fff626371,
      0x804140db8ee596df42f3038007ffbf448d3c75ce09407ffb207c435a88513c07ff9a6bc0a93a1d5e807f,
      0xb6d8eaad1864808007ce4be010dea57807ff98005eb13a3a0d408000d39dcd78e6a96c08002059b19b46,
      0x6c07fefe2a78dfc62518407ff8eb775de83e6dd0080088b7ea034481ad407fff8a220e26496b98080071,
      0xb378be6e340800348b168830b58680db99d332fa87cbcb5407ff8e60affbd293ec4080005dec472adf16,
      0x7ff73074cb71cad96408003d30b172df614ec07ff86707e7f436abbc07ffe1b0e00039397c8080014112,
      0xd00249c08000d9ad25b4fe441007fff82c29d31e9588c08002fa3a35b8ea5504080021ef89ba6d385780,
      0x30862e868a0445c08006ac704a3857e2980db96e1c995ddbd3fc407ffadeb739dc52855407ff4a042529,
      0x9ff807ffed575fd2bbd70c807ffdd538065d6c518807ff8d417d027b6fa180800c9b79df358a83e80800,
      0xddef68ae850c080032cb2901097182807ffebeb02709221d14080050bd0b3447f82ac080085b4eb686c3,
      0x000000000000000000000db861ab6bb4bdb8fbc08000a57fae2177e1c007ffaf40d68dcef4c6407ff2c4]
  | 1 => words [
      0x440423188010936caec58a61350db91a72d692db07d93480061b1811646ef0100db9705e7020267fc4e0,
      0x9dd8c504ba9f671c7fed188a69b7447043c800d12326a525f3380cdb950af6ac6555de0d68004219044a,
      0x27d007fe88ac7030c7226d7a7ff704954a18669a2557ff13b7beae5aa287e9db8431411184e1d662c800,
      0x2ea1fa6ec55207ff6c0d5e4378a2b0748013b6d5528c73912d4dbb21ce95eb1dc351c87fe7d1cb30ba2f,
      0x07800f66ac4f70bd8e89cdbd5449747be680c4a18035c4eb27edcbded987fd87ee5ea3e527dbec800edc,
      0xb1f00f72537fd96a3c4514313eabc802312789d46064db6a7ff8abfbabb6e1b3c7a80314e270f183652c,
      0xff0c2076cd3c1efd567ff95a201f954dd03207ff325888f9bb256913db4f0b41077d7a7d09b7fe7ec2c1,
      0xc9c5df17ffcef520f14165d760802077e2a64edb7255b7ff4e74482f91681701800b835cdc0c7f68ab27,
      0x564189078dc4aa27fb29373e05f358c7b680023361d249f4801d680011c2d2df3972aaaadb86683f4c6e,
      0x15da7fe6d43188f679ab83a8017003136d495ccb997fcfc5e73ce49f7aed080028250dbf91947e238033,
      0xebc580ae63c47ffc466688e00a63cb07fe203fa5b68d081e747fede166f8e24876468db5785dbe722286,
      0x08018f7ec6107f9df9a8801983d07b0bb766f0c801c8cac6d45aaecb648008d0a9dd83eaf05e07fc5d52,
      0xd563cd9588003520cf196f74ed2c7fffb7e08b4c4a8a4a8db6c064d28cc93061dc7fe83395b89f0da4f9,
      0x1bfd418ac39dfb4508024c0e9bd2d109e6a080225965f8ed2e5b7207ff192a060058dcf85c7ff5ce48a9,
      0x0cca14db97bbcc5ee55329ac8800a4e2b0691fff31a4801ecf3dedbcfb13e1c8033a8ef239b1070bf880,
      0xf53e87cde1187c7ff3e3c4b17e3f0a6308013fc7dc5ce7f865f080157d6bec51dc4dabc7ffaf31593060,
      0xa60805c1a38c41e970ac48803401d297c3474e9947fc1536cad884f3d6987ff90a7aa94367d78a87fc6d,
      0x19d5910c8407feeaea8fc40ea87d94db593eb90df1c72c6b4802c197b0217a5de68c7ffc93a3aa806b62,
      0x803742957f18b3411547ff227f0cd5df6420a0801b8ede9c2d754f0348005b58d4ed93bcedf07ff04505,
      0x015df434800ed96ba36a33292407ff6509930be3603fe87feb2e26c60003842e87ff7c5b000615147c50,
      0xfbf91b87e15954e87fee8324b31e5322e24db746ce707943aced48802f16ac2a7ddb209e8804a3ecdb44,
      0x65da07ff351846a6d20d7ee0800d946fd749dca259480232f48f79aad89cbc7fc2ddfdd805ac867a47fe,
      0xa95ed436d519c7ff58338bfd4bfa32287ff7ff817778e22e4dc7fdf4a247d612306de87fcadb5eb12c83,
      0x000000000000000000000dbbc80426ccb67ea52c7fecff9525f1425398c800c775252e406b713480420a]
  | 2 => words [
      0x57c671f07feb35c1305803a8260db8fa58cbc580d7f5007ffca5ee6761e389840dba3693b8f049d14f80,
      0x160cff3ed474694880149c1fbb9cba14d387fec233b00c477efea8db9dc31c3e09e0c55347ff6a190417,
      0x681088014fdf6e22a3107ad480066474409732df3ca800da48f09a3b49d272dba41e8b07ad4129b687ff,
      0xb8c70f7cd6be07ffdb91431c842806907fdd3cb830ae9baf838db7375cbba8de2496488014861a643603,
      0x367fe0b783820c2252e10db21cb7891cf85091d27fb205813fc00f428c880204d9c28101a543887ff983,
      0xdbbb77864e8065176cd8381252b787fbe98b59befc6cc5fc801d5e1b4bdb33688447f944fc407b5802f1,
      0x0249f7cd730d108a4c800c3313db26710b0208011fcdfcb8adecde2edc11570bf39f93ad4de801abfafb,
      0x107dd1a800b2fd0c358b15bff87fbd1eb4ece6796d19680138f5a5b03f99781a7fd43b0dd1b5f19e1ac8,
      0xf5be4c7364ca6a48065c89c28a093ea8f47ff791227b39d034b547fd4ee27034e7784884dbb03d5b40cf,
      0x4eec8025d8450a3e7b9d31c7fc6f03584acc9ca71a80612da5229410f8d687fee3cf11d0c68fbc0e7fb2,
      0x21862838ac208005f6251878ed631388014438ba64a5264e58801611638cf480c6b38dbecb46b3774920,
      0x87fcf5e0b1b73eb007a07fe5591e42ce84f5a687fd22c0dc10a9d8a1787fee49b291d40e012f8803e281,
      0x58e7560587ff53859278c3007fe880043e31ba06e04b450dba7434635008d3b7507ffc70786918b704d5,
      0xb2614d30445a8d8e07fc7456fb9eb97f90207fda4faf6ce6605fcf88001e49661af2498bc880183304d0,
      0x17c8e8db9386fac37eee4caf87ffc8a129cba21262a87fc90f4d340d90a25e87f99dc02160d0ee70d87f,
      0x1ef8f66fa908308002286a4863070bb487ffa47f33a4d94e03e87fb23d66db4615cd6187ff89dfcb8460,
      0xda07f7827a9d322966b6507f96da1eb6cdf80b9d080805c2ee10dbe9a6108013b322af6817ae9308076c,
      0x08730854a908013314fda73342a1a0dc12395d83bcc10d0a07fad488ed6f0ce035388000da553761b411,
      0x7fa03287b27cf772b98800880b8a3f56cc3dd87fc50986702169dbd407ffbeae5908e14a3e40801f2c33,
      0x5a60ba407fcb8b4437143a6acf0802967936218b2102608027ac99dbfe571d430800130fadf10c9d61d8,
      0xbbfe0b6d3d841dc07fe4e235c7729fabab0dbc2ef59d3daf78e6307f8c760c2cdf36228d07f7dae0bfb9,
      0xc9fd8803f21fb5924880f7f07fea6560d2ef9340c087fc710c6e29de0be8588050e5d8c3713a8a6f0800,
      0x44132c91046587ff2e00edb8359906c08030775578158419d708035fc027944b7cfc20806113ecdb3e2d,
      0x000000000000000000000db99582b8cefe1fdd00803aa450e1e80c3af3880155423dfdb1d4c1207fa877]
  | 3 => words [
      0xe853f74c800a3c79a2853e82048db96f893e0685bc63407fffa8d7bbd96fcdbc0db6c36bdbac54effa5c,
      0xcd1dfbcf90727c607ffa276848950ddde18801ae476b0c69a73d34db8360de71284713af280051713ccb,
      0xeee207ffa8bcfbfe1d46f06a8002f026c31d2194b637ff67dee2ab4eed68ffdb88255d2443846aa0c800,
      0x0838100ab432c80053bcbd025244e784801bdc29747b9b2d134db90ccac0c243a91350800001865c77c3,
      0x2580271cd2519acb85facdbdff364718b490951b802f82d469ca6f8c2748002b7936f020dd831c7fffb3,
      0x2aa93ddb817f913e7f3e4aa2ce5d0803cae3bfe4b0230d6e7fd07958fafb08e070e807a08b030af50d4c,
      0xfe1a5463c4e9c7e74a7fe5e0456fbfcb915187ff4d1c4b718ccc8d99db2982c61601e5ab0c57ff210ebd,
      0xc85d6db7ff10cf53496626a9a880386cf2e5ca3ffe2957ff0959cfb98a15e11b804247713766e06b3367,
      0xd7859c21561f4967fc2d43af9e1df53a8e800772b22d8d093a6de8049da02dd4de404f7adb70830084c9,
      0x38f67fe299f7d9119cef52e80312ec6982c91359277f9a2880dfd3a37732880162edf7198053c5a98020,
      0x01818988c0007ffc2767fc6196df89880014f43df254329f647fe6267e73d4b0f3a24db5c5c0e7718583,
      0x48025f61015ccb4e3eb480142409ff7be6cb0908022cc920934bffc93080061d97d7166f780d87fe33a6,
      0x965141b6c8003eba4045348418ec7ff05d436e9bddcef40db90b9c780a4abc739c8037482c4efe22a9eb,
      0x552ed7dcfd9c9d620802e70447e607c0dff08019129298ea1438b948016ac304b6471621c47fe94fc2be,
      0x8630e4db9d043986b8df986488008b905b70bb1f2d8880374cc3f8204bf6fe480527db149dad04b89080,
      0x01d38943d9411480054ab658b498276187fe7d7d5627c6e44e08806ad57b015249b8184801addd097397,
      0x6d48054bb533d078a698208062d7e1c2ffee6d1f07f82482270261a7b81c7ff56f71a33cecbd6e47f909,
      0x6ac49827fa07ff65d96b7f3f5860fcdb005aec1fa61e3d474805692d10b3e88ac5d0800f823eac38372a,
      0x804f89b93a5c99a054c8005e4231b3c0ab370480434593181257bd644800725181fbf27040487fd73d11,
      0xe6fb356480378b040e320a621b87fcc62b9eae22af39507fdd0702cbe1b2285c880109ef36eb9e40977c,
      0xacd8b98811458698804d12d7c4155d1dce0db6ebac514d3783c6b88082d792399c8bd44d88068a146cdb,
      0x1fa3c7fa59e21d8808af0d14800efd9d0721b4f42dc8013686ac9343c9bc747fd3e84806273de86fc7ff,
      0x9c811247351588036f73b510d30beee07fb80614a281b4cb2f07fde671c83ccbee13c87f9f016921bcd1,
      0x000000000000000000000db36f00380947b0e4c87fc86cd20a20a7482a07fc217031e27bbce1f880414f]
  | 4 => words [
      0x5cddd7207ffd66843789b2366e0db8cd2850ee985959d07ffd21d625c7f329a60dbad21281e759bceeb0,
      0x4baa2740686429807ffa4e9b2f3b02cdd207fe4d2f28ff22fc99e0db983d9259a7cc4fbc87ffeb01ee2f,
      0xdc0007ffe5e284d687c792287ffa92bf23df248753c8003b5354bba84a91dcdb8dbf71557bb0460007ff,
      0x09ac50949f4008000a6b07f891043f107ff13327bbd3daba350db99f4ddfba6ca6592080018b93c82dee,
      0xc47fd9fec418749f33a90db81f47f8304a18a67c7ff29018d0b8eeb48307ff2c1fb0c00465fcb0800058,
      0x8c1e0a44b480397231aac0027a7707fdcb75aa375d7834a8802a812db733d35df387fa39c16bdc2f5579,
      0x0093400aac48b3c8388021ca3fcc0a95153508008f8e3158a72695f4dbbafe5b6e27fc03414800c235ff,
      0xffc340c8003c526d68a05375507fecf98cb16993e1084800383e8c991e0664bc7fc5ccffe4ccc5ccd688,
      0xdc0c877d2fcd8e88017f57ae5516d36ef8800bc88114cfa359b287fd3d13dba93413ede8db9faef98cfb,
      0xfdf880139bae6a011c0abd87ffd3d9994607ca7acc803efc2418f9719b5407ff92188e0b588a05d48015,
      0x5bd6322c2c708002fa4b150d0b16fb07ff935e7ef534c59d308012b88b6ced0bd57d0db910dd48032b9a,
      0x07ff5ddfa0ed35319d407fea644a0a57af085d07ff105ce330133547f0800050ccb7d618e3df08009f33,
      0xb21b255f080067692ae5f041d580800f946e08e43f157f0db910688cfc0bba2b307fc705297cfe4042ee,
      0xd14cfe9811216b2607febaabada808e0db807feea0805f9a9afb7e07fee3fec3d20b0a2e908009e705d5,
      0x8e5310db7e4b3eaf27f24e2a07feed2795d3e9e8f6507fdc810d9d68c24e6007fe3d39b9b10bec17207f,
      0x00e488f0e9a5a07ff694c5ad459188fc080218f0526959e080607faa7c3e934382036c07fe00dbeb076e,
      0x1707fecc5e89e0b5d6a4e07fd1f9dd608650939b0803f6855a9a751c59a07ffebc292c006b0d95080341,
      0x2aa9b1d1740800b91b063b83002dc0dbe801578ee9db6d6507fc49d2de2640f063307fe5d38019a253fa,
      0x7fdd8cac708562ff0a07ff66a8eadd9ffb33007fd2802b1b9c77343d07ff5e08607aced854008029f452,
      0x84b6c1307fea5886a7b1a96c6d08017d9cd1fb17029e50800c2ea3b218d56d2307fe7a1016a42640bd20,
      0x1bf6562d6bc818e07fc8e11e97ed7a97640db9c75335cdfec210607fb58cd1976b64894707fd4d4a768b,
      0x4c7c08039e60fb8d31a5c6407ffd57af39dabe69830801bbad4337ebd02c50800e33afd2054991980801,
      0x90504e6a7fb107fc6107187e9f0b9420802a8a94e3cbda74e40800206235a5848171d080469284e1e5c6,
      0x000000000000000000000dbe96728a29a64c21208005dac7e5f4c0cefc0803552c34d09c524ec07fd7e5]
  | 5 => words [
      0xa00e36f08002587da292e6f2f28db966f1fc0c1d71c57c8002b11d72b48fcc2f4db88e8156fdb487acf4,
      0xb5b85b92a20e3eb48005557b0f878a6f60c800e3710e804617c9f4db93b38e88ff23dea768001da19eae,
      0x44c5080001107bcfea6dac628003002eaf2bbeb7479800347c42ecf55638b9db9c15d930e1f87b434800,
      0x00eb12f86d7dc7ffe65ee6bf8b0484c4800786d890a722c720cdb94a86d9a77ef4ee8c7ff6a16c42f28f,
      0xeb801ce2963a53c4fc804db8777193384df164e98000c1e4e005727f39c8002cd033e28dec309c80007b,
      0xd393ebebff7ff3959b0ce81515bfc8014ab0a9db5b0b095a7fead0d7f2a51720d728032c6f1acffc12a9,
      0x004cd17e1575d828e67fe4356167eb0bc05ac7ff4462f744c1053063db885d896ed921861537ff0f53aa,
      0x655fb7d800c69ce157a72fd7b47ffcffa3b36a52d89ef7fff5482246e6191b5d80215a1eafaf1bcb8ea8,
      0xa4d28d5c7db42167ff0eb9e07f3cfca1ee7ff2aeb1bddf2e4ae028008090e07f6a68cad2db9c30662cca,
      0x5dee7ff753a3acb34f41a267fee1f3dd4a02a337457fe719159294686607c7ff7a6caeb98ae905bf7feb,
      0xbb4e23a99c38800052b793cf5f6c7ec8003b6ba3815ca98c747ffa1827890727e2608dba71c620d6fc5e,
      0x87ffe38f33a4a74b8a7480136396fd3eb4ea5308003b5f8e4f8d1b869480035ed7482a9ec4dd47ff75b2,
      0xc0f36b4847ffa776d207f81313f87ffcaaa9df346be35ecdb945f1c1979f35048c801ad5b37a5c0c50c6,
      0x1102a0586e5f0ef1880004d6311a2fa01c488007d4ddb135c917c547ffe8ab481c7894bef07ffd00cdc8,
      0x0e6a18db9ab208b5de4ed8048800b0125a57eb0966a88004af041eee48332908002f87a3bf49e7729c80,
      0x9e226f725acfe0800bb13e2febd2122e47fedc141d77a4ba6ad0802f22b9a5a20beb4488017140f2700e,
      0xf647ffea6e13a0ad9fdbac800a22809747368b4907ff231a11dccad500bc7ff9e06f9f4c8731d507ff44,
      0x0b36d96ead07ff05163456382c0204db803f19adf69193764801a34be77503b961588013b44412a7ec16,
      0x80049246091e93d66048001af171a482a7ba8080137c88282b9a772bc80099070f62c87da37c7fdffcec,
      0x4174b0707fff4377b98dd6155e07fffd3c686e74230940800714d7371b2110b9c80147c66646d02a27f4,
      0x001e9f469c87f150800e5c32c2c29287258db968c610c5a3e3fec48012553fd30fdac6b24800aabc1c0f,
      0xfe6247feb8ab12239d4d70947ff755f78fc955a02887fe8e44625cc723664c7ff4c337fc13d9a101c7ff,
      0x95d467eec11a0801d3bcf36fa18769787ffa7508b579606758c8006aa86f2cd932e76c7fdaa0dc14d6df,
      0x000000000000000000000db7160db9da209cd328800f097cc256f0a3f547febbe7efcb7ab9eeac80094b]
  | 6 => words [
      0x1ebb4aa07ffdec56085e684bca8db9090c28da0911f4b080025c6c441ff6fe4c8db9677903e76d8e3850,
      0x8168f2ae216cdff87ffeb40b8b1820ce2807ffeaad28c00b749330db9016110034b6430647ffe6396e9e,
      0xf4a688002280a597a96e9e3c8000734171ef11d0eae7ffd57a94812acb5a0edb89f7d9236a27f36b87ff,
      0xa392026028d388000e5ea572f3a6d2e07ffd00de96999b3d4f8db8e6ecf5136dd122408006f27f1fce41,
      0x2a7ff585ef7c82d2308b8db9cf8adc6018ef2afe80002b12e993a7624288002c61bc0470dcd6d87fff37,
      0x6975e054a27fffb62fa4a7dfd3a207ff1872f8221137d7a480074494d6230193c947fedebca812bf2dd0,
      0xff4cca271dbb7b5b04801047a363285ade838800ac4dc0fbd47a4f32db93f54e963aff44a62800b2ab9f,
      0x7d9cace7fefb3b7af292a04e1880081ac7dd01638a7ba8004ed5fc12368191ce7ff248e6b17a283db9c7,
      0xb5a4bdcfb74e7c48009ecc8c3c678758fc7ff9efad6fee6e42f3c7ffdee2b6866190fa24db7e21b5eae9,
      0x39e47ff74acc4e428bdac948002565918ed583525e80090fc123982b65f70800b9bb25aec5c3cf8a7ffb,
      0x09c5b65121a07ffe55c5fb8a0e290b080001be8b1f478abfb880021099b3bce6d7b38db864f7d1bf8da8,
      0x88002a906e9c5b39c9187ff235fe5927d2681e07fff7480ec556c653407ffcf75c8a292be9aa080089ce,
      0x1b9814bf080031c1ddad18c4b2107ffd5be517473116760db910fd2c353f5e64c07ff7fbfa8f1293db08,
      0xf9bc39d054d73987880051a6ba80155922787ffd45ffc4e7c4e19e88007f099f2dfad5bce08002d0ce9a,
      0x23fa40db92b275f57640b12987ffc25ba5de057a1fb0800c970b171d1edc4f08000d4da47c26a178807f,
      0x1efe5acde3e9807ff8b03902328813558800697bbc11981fb6487fef56c15834d955bc87ff83180882b8,
      0x6707ffaf91df62cc1d04087ffc76d2aea228626607ffda2bdec5498ef1c8800c5b2d5bd1916440880012,
      0x962962a1f28800b22c67f544848368db8bd42ece415b91a007ffa8e5d1a46dba4ed07ff43d775986b0aa,
      0x800579099339bd256e08004058396c2c118ec87ff72b98836a4e6b8e07ff4a1ca20d9a02370880127b3b,
      0x9bb0baa88003263c4afdad8d0f87ff8a458fe06b85f0487ff466504d0ceaa34f07ff2bb1557600a49a28,
      0xb2877335d361d6a87ffd92b23b765b1b0e0db8f0cc710c8bb9cc407fff6da59fb1829ce607ffe1022728,
      0x6a8108009fcc9c4fd5378290800cfb60cd5941a0e087ffd98edfd53e2f77d0800929bffd69d3041a07ff,
      0x47da0e9069ad07ff85f60f12346013e87ff6eaf302cf95e7ea07ffc46a58e6585890d88004ed821aadc8,
      0x000000000000000000000db8c9603b7f8e2b0b987ffdfedb89685aea8e87ffd647223632219bc8800d57]
  | _ => 0

private def rem7 : ℕ → ℕ
  | 7 => words [
      0x0d36411080011089237f81bfae0db91b0395695cc5df407ffb05de787deed21e0db8e30dd8176aef04e4,
      0x14dbf029690f40887ffff1fc6a5038c30887ffc985d248b826ebbcdb91d053acee5745ec67ffff48036c,
      0x817507ffdebdc9a7e00ea3427ffd94cd8e9766631eb7ffee76a48b60b16aa3db97bf9b03c668ce344800,
      0xce3245091342c7ffe9bdab116e97d9448001238a69bd4a2f86cdb948bf927bf5ca676c7fff26550c50c8,
      0x0d7ff85bdcfae9bc91e70db8ab92345827bdaf1f8000f01f3abd90777e87ffd31d1be564341ed0800103,
      0x26116f690180041454260253cecc4800ada9d8d90375ba867ff93b7104dc083e7c27ffe3dc9d9f7d1860,
      0x00b21e530ecc8b36127ff6d5f9a64f213cde87ff9169b1f2cfa19695db9b6045f961a888af97ff9d9229,
      0xc95f2bf800bc90cc9925d027d47ffc0c069082c3bce057ffd28421df4f24f39b800573c678f4b85220a8,
      0x7c6de75362d0d527ffbd78ace1e4c510ea8010bb77c887817b00680050b52321a7c8a3cedba33c54d834,
      0x5b2a80143b5df42233a79b2800ac9b37bd7e5279877ff9d57bfa8fcb172a07ffa0d0b70a69a73c71800c,
      0xf3c44c3e0e5c7fff52dfec9e949201c7ffe387ab2f864a4d9c7ffe22456dbbff5786cdb94d7c31506484,
      0x87fff3dfeffd865fa4b4800939b3eaefbb41cf87ffe1f968ff250dd500800189eef800f6b0b807ff968f,
      0xd99ce64207ffca7174446e959cd48000666f4af52cdfce0db920b22ebc969ff3a4800015b53af8ceac15,
      0x01c2bc8c1851c5dd47ffa14ba11914494bec8001b57d6483cf6f20c7ff90defe75054c9cd47ffd881b56,
      0xe4cba4db8d792e7f8c380d9d87ffedf05d66f26033c87ff87b4eb76d53386f07fff5659f705456938480,
      0x8881cf8f97472c80014faa9aa65bb669c7ff78c48c7114f025c87ffdf0c0a162ad00e647ff8c149b57ae,
      0xbe08009ff33f50ee48a2e4800613c9af03d747ec48009269f42a07c014907ff5fcc8dbddbf30b9080031,
      0x37e930424447ffa830a4dbf95fa080db9b33bd9d0254a10647ffe012831b57e02b8480078303f7569bf6,
      0x7ffb0b1eeb44848103c7ffd92b1d728a123edc80087ce298576c3da04800c88136aa20348f3c7ff6042a,
      0x82adc6347ffec5ef5f7c4ad8f98800cce7cb8be7e489ac8005a7c46c1f6473f948005535a0cf978fc338,
      0x08fac7e11c0d1eb0800232f096a4f5d1fc8db8c6c3ffc3a6e60c787fffab54ea84175c2d07ffe3eed938,
      0x7a9a07ff697da3bef7554cf07ff87926489141491a8800c26cda7e6aae868c7ffc472d5c0dc836798801,
      0x3c059825f0e587ffecb3c83e191569d0800d1129d2172ae56408002a83ec8496759bfc8009f795b891fa,
      0x000000000000000000000dba9311c6b0eba8047c7ffb0d8a389bb8baecc80092fa0868a1d033207ff53c]
  | 8 => words [
      0x6724f3007fffbd3c049a69384e0db931bf42d8c19e7c80800330b82c1fb21d760db92ae048016d6a7c20,
      0x341286befe5de8c07ffedf398eaeae8e780800350af9950b64b5c0db9574a5d44664825c080012f5e7c2,
      0xe07608000e2cad646b7367408001facc59c9d0158808001d8c2729d920f480db9120bcbe0ee23e480800,
      0xdad6784cf11c08000ebb2edb9ca861807fff7a199a1ec28d6e0db8eed614e804d929a07ffcca8939477d,
      0xf0800fe3d18ac4a8f4a80db953ba66d767af46607fff742a3b0bd7d703080025b5644f7f283da07fffc7,
      0x5d729c09907ff71132d351af7fd007ff534d863c518d92e08007abe5677bf5ef080800b12017b949026c,
      0xffab0247dc476e60a08009b74ff4e624929408002db9050417e56c60db813cc4aa40f3f872080048bae2,
      0xb6288607ff4d1bac46126c13007ffd07932ae9b0d68b07ffded68ec4bde70a207fff0a3fa27b719cd607,
      0xb1b36c0a4602f808001108fb7a378931607ff4858361e77eb36e07fffb7b981d630ef850db8acef31b45,
      0xb8607feea1223744e680cf07ffa10ad0157abdd66080045be9fa0dd72db808002985817a4a8662407ff7,
      0xb2fb674adf6080030fba23644c96aa0800158280af02e1da60800020d952a7b280600db897f0a7ac1d89,
      0x07ffaa95d9bf559738c07ffcfe63b49524d6fc08002a20d68fd132f7807ffdd598a0abdb8c6c08002f30,
      0x995a2138080023636a826baec02080010386b7e788d9640db91c8fb31266d064c080075df3bfe52153ba,
      0xfdfe2893eccb1ac0080046446a4aff4e84208000142033dd3883a408005bf8a352df3e1b408002479d76,
      0xb99300db981bdd11ae4ec4720800358f2f78103cb78080016d0b25669818ae0800014d82778d8d11407f,
      0xe1fa3be66544e07ffe6b62dbbf3835da0800ad3fe92b80c5daa0800b0d3798e643336a0800f4e675e62a,
      0x6a07ffa160ac97cf6179607ff5199c80f887428007ff3054d6330971e6208008b5f514680e0eb807ff8b,
      0x9d10b8d54e08001079efac27044140db8942e8bddf065b0a080023d13bb7f473f9607fff2d7002401f3d,
      0x8000a1fa45c4d846b2080004def3b68f8961207ff9ea5b537d7d660207ff806ad905ca08ec4080090c92,
      0xfed22ac07ffd35397fabdd331207ff498af5874f8f4e008002720282cba9f3ac080023057bd9f0df5980,
      0x3d6806c93c8b0e60800116fb3401f5d3a20db9e67557f5cc2e4d40800271a2774ef621a208003d503cc9,
      0xff7808006087dbd94a28946080038a7f8b51b5183e07ff64aab39a0c7a23407fff84a4d6df4d32f607ff,
      0xb4464a9d76ce080082a409b22253b8807ff023d1ea47a7e46607ffcb461ff3242406607ffaaac2d25075,
      0x000000000000000000000db7b6a8bda239b280808002a4ef311b65bfd407ffaa44ac8e41a57ca0800320]
  | 9 => words [
      0x6484ef1c7ffeefe600571a0c1acdb921064e08867cda7c80008a641c3af92652cdb98111539a2bfc2078,
      0xc1bf1268c1a94eb48003dbda1cfb326fe9c7ffea6f45306e966eccdb8c76f33a0381eca167ffe4f2e7a6,
      0xb7ff47fff1f6550a8d2f39fe7fffd17554b8a710af98001d486cf47acaeabddb8cd9fb1fd055389707ff,
      0xc6355c70a54107fff75daafea452ea207fff3e36d8793087fa0db97e7290f4a5391c0c8006cf2aec7a91,
      0xb77ff0cec7f5465810890db94683eef196d74d71800174075273e3343487ffe9d0567ab01fecb87ffe43,
      0x342d97e21b800c265c7874b05b3488009f2e9a8393c28d8a7ffb8081144ee26496e7ff359b9441aaba3d,
      0xfff3b222e972007bba7feff732014ad44ea8c8000b433676371c7d07dba0f48aaa8a297349f7ffbe917d,
      0xd882f71800b020e1601133b5d48004d120a15029ff6f78002179a6ec4cbb0fc97ff935eff4a5b519d3e7,
      0x4f3c339d88a576a8004937add137d7798680004785d96162204da7ff588eefdba6573ec6db9114737918,
      0x9b9e7ffff5e4a590dc9465a7ffad0ff74dcc279f897fff2b208823c8753507ff49e857c59a85f0378004,
      0x1d97054377207ffb7fb75dc1c9897547fff9e6b66da5672a4c8003376b8d7daedbcb8dba49b88b96e844,
      0xc800b063f77ccb3cd0bc7ffd8cb012ba082522480010f5eed12be70a588004eb77d8655523690800232a,
      0x1322e8ebc7fffa9901e25984620c80006ec1a3de77eede8db958069d6e10a2f27c7fed57bc0a40fa3c17,
      0x0470a13cc02e84e68800097511202b0819b880011422f4a07ee34187ffcfad600087d6928c7ffc4e4497,
      0x739d9cdb90d2124a5ad22883c80008b4438565df49287ffa18dd2ddcbae3c4c8002d3865befa56fbb080,
      0x79e7917d9a153480057ee331805b5e5287ff83a63f4943b2c04c7ff321b72a61ef79eb87fefc78f4bf75,
      0x2d48000b2fe45dd9acb8f8801268c32ef0e4282fc800758ba899aaff4b307ff8e94b976b99f1f088008d,
      0x6b98dde4d6c8002f705e5bae2c425cdb92050b75349626e6080016536cce20c6b4387ffa4c2ac848c9ec,
      0x7fff87f51cc84936de47ffe3b79f3cb260448c7ffe12fe5618b0bebbc800164bba296b3dc6f07ff17eb9,
      0x67d8edf88007992a425142fa6f47ffc84c4388719cc27c7ff69935c88d3163a287ff6260985c89598e50,
      0x1059da8dfc542ff87ff6781dd15d2783388db809aef6cefa02895c7ffd88b6954f0bd2c047ffd7c0f041,
      0xd76087ffe644dc3f596e89687ff46a8df96b3f7edd48003db8b8d18f11a05c8007ac39e6663a27e74800,
      0x1943368f450d47fed3e89857e22ef1ac8011c069bfd982444248001c9d02d7bdb347a47ffc2cdf30f744,
      0x000000000000000000000dba308f3042d58711cc7ffe6e2a27161af3b40800235a72e85b1811c07ff934]
  | 10 => words [
      0x2ec8e1f88001577a1cc42a0f5e0db90fafaf5ce6aab3407ffadd181e208c4ca58db85c23df96f3f39808,
      0x160c2244b2f839387ff90f08dd790448bc8800058945973be15180db99d2516560d7e889480011d8ee46,
      0x451f87fffff64fe9add459047ffd39d432123b974ca7ff715d5a4f3812bbfadb9b46e01844b4b3950800,
      0x31cdb5a86a9188000bea22c4abac4cd88002d928851322daa98db89cd23705f4ce8d187ff81f1e7c8b65,
      0x0680095ecdde5b65b1cb8db907545bdd3dff650a7ffda011398dded4fb88001f052fee0847947080037d,
      0x4b01056b3e7ff673c844e0d7541a87ffe5d126052a15825c8001daf0f2f853a2f9c800ba327634208c1f,
      0x0057b9e488539024c48018748533d63704dc87ffeaa1fe60c185722edb8d9b43598796196568007be594,
      0x52ec0c27ffc7e0e3d64990f9d8800270db7124dfafe7e8002eb925845824f51a800adb4d485316aa4e48,
      0xc983e8de1f44f047ff72d792db79b65ff4800c6858503eeb3adbc8015d457327c875f59cdb90b1f6c990,
      0x7db480167ff3a62a1c3a7848009dddf39f7d69ad7a7ffc637f6da2b810930801f6d6b8b373fe83ce7ffc,
      0x788dcdb0e8508002e1bcd896af928007ffe99c6b80339e06207ff72d14a4157c45718db7b66aa0e18452,
      0x07ff65716bf50de1a4088008683bdbdd85175087ffd044aeded89c3fb87ff8de01db7240740707ffc505,
      0x0b9f861e87ffe1de7311704bbe507ffec9a9deb8a8366a8db8d072e03223160aa88024f531096b7b49a8,
      0xfdbffd7b5f15c023880003e77781d09a9ae87ffdb43b5e0693a23c080011f6cc8d7153e5988005c0a16e,
      0xb91050db951da0fb6459c16487ffd6752ebc5f3470988007fc5299802ced7c87ffb60ebb8df4a9aba87f,
      0x897918c1c5a7607ffaadcd094a9f6c1c080035002c3c3de23378800c7b19f32ea9e00d0800b93990fe18,
      0x6b08003c6560639d324a807fe451461b1bb81f7608004d7431d918c958808003f4f73d823a1fab07ff83,
      0xb67c55bc7e87ffe69dd6b43cd695c0dba0863cc55e3d1a0207ff9d6ea600fd89aa588009b253ec1aebce,
      0x8006b929c3605bc18288007130fd126b8d3c2880056ce1fcbf344eb808002b7317680a5853688017ef1e,
      0x5c2937187ff93abe60dc28128e880133e00ae3b95d0b80800c75ccb8388a78978801751077a0590b4878,
      0xc159c091167690c0801405373fe2a078fb0dbac7be713c15b346c07fff32d46fb18eb49c87fff867df91,
      0x136307ffe5b6f13ec612d738801f7b88cc1adf79c18800375031865d17aba07ff514b2f81b1328478800,
      0x71abb5510dbc0802490eb39853d720007fec77bd1376caa5378800253eb691afee7db080048071e3e191,
      0x000000000000000000000db820cf5fd66d1442d07ffef28d5d036efcb507ffe47b155988cf7b40800a8f]
  | 11 => words [
      0x303931447ffc6d46fd4047124b4db97fc28115c55e8f3c800efc549ca84203c64dbab5a5e31f445dd498,
      0x61cc45983dcf1c348005fa018e8819c6ad07ffcf80f7b56e18e884db85ef3cd7a06d0e4be7fffaf723b1,
      0xa362c80036ce1d5ce78b078e80047b0c8298549d7e7800bbdb80529fd8ffb3db86cfd9e88630aa804800,
      0x5591263da86a47ffac163d4e23cd880c7ff5ca7aff3dc64e8d4db93fcc1392f96933bc800554c9745420,
      0x3d7ff46f7125b389f91dcdb8f52ce24c976d38777ffbfc2a0d52ba0a35c7ffa70335d55418681c7ffc75,
      0x164771263d80019bf5bec1dbec2407fed0ebbad5e407ba8680019a4f9a421ec595a7fe8815332e896315,
      0xfeba4b9e7debfdd5b67fe1ae2109872aa984c7ff5e9c6fa360dd1ea5db7caecdbc5a96183f17fe73c0b9,
      0x42afe277ff61fca7ab0c3e90747ff410470246f564c517ff289a944e46da3efb8001191ca06e468f6de7,
      0xe01968dcc56a04680089f4565d28ef44267fdbe241b175a0111367fd973809d84e544d16dbb44c5cc70d,
      0x36327fe5a5fa01e58864c5e7ff86e9b1065d1f0f2f800f34eca6be1c9660c7fd95d2967c73eec631800e,
      0x1aed9a09cc7080013f3b8742c949f98800323c4225f487fe54801293d03ab08eee774dba98765a5380a9,
      0x07ff5b5d3744f3b9cb087ff21bf0e1c73c60afc7ffce835d39d08573a880042d16162a6e65c987ffc570,
      0x8c70780d07fffc7766c2293324c47ffb88c2b985cdfce38db98680f8d99fd39e647fb6bc6bfb408a6ab4,
      0xf872ef52d893329d87ff29731f24d62d5cc07ff8a2a86d5434e7f487ffbd5932da7be2d8007ff734997c,
      0xababa4db78d3dc3ef215feb1c7ff9f32ffa99659a9dc800813c003fc5229c247ff98b85cec5f9cbc807f,
      0x7505d8612152d47ffcdc90276518479b08004a3ed059f849b6187fe84d24a2e2ec568e47ff6c93fafcee,
      0x9a47feaac01e06502ff890801c68a3bda59e459007feb2ff5fe831b41ae87ff220b041b8bf542f08006c,
      0x550462612f47ff80cf9493ebc0c534db7e14cb5aa48e6cc0480036726fc55de9eb587ff7f6196257526c,
      0x7ff5f2e93f4b7d0740c7ff0d83aa4a8b05444c80048c8459d46af36947ff277f67ce21e3b9ec7fe0b817,
      0xf1eb243c7ff5d5f39c80f4dd4207fdb8369b84a2803d847ff4049f9f95da4b5447fd29da9c5935690b14,
      0xad9455b54fe1b04c7fdc9a401d173fdfa28db581cca9cf5619e2d07ff8d214be6c2ca19887ffbeafdf29,
      0xb9c58800f295c4fef98c62347fdac4f03ccdcb8932c8002ef42c5c1f7446d48003225002b0e8b91347fd,
      0x7c885fba2a9087fb9cafbd61e3160234800d72e85d16a80b3b880098fecfdc1ec50adc8011c8a6ac4ac4,
      0x000000000000000000000db96164c258ff4586d07fff7ca8ff698bd5db88003f51dbd15f8846fc800654]
  | 12 => words [
      0x4b529c80800b6ca5e884a115550db848d6339a7b4188107fe2cb51b1c639a5e50db6738d96020ba8a380,
      0xd0b14d383729d7d080064d3930e8ce587e0800491659b37a772360dba4160cd67cdb687a880069658d43,
      0x34ce07ff6402de62588b3e28800324c993b823668048007ce2daa95abf3374dba8f31f8ae05b100307fe,
      0xe83a51dc3688080155b6048107feb9808021182836726420350db9daed9cc688aaaf507ff4169a93ff97,
      0xbc8027b07c53baab7fcc0db9a66ae07fea3a13c4800f56063f3c1bd168080082676352df23c24080068f,
      0xd7592d559c7ffde763e3bfd75fbe080345b8679fd855f0d87ff4eb32e03a00557588036aceade3f85194,
      0x0330873b3471384a788023c0ce2e5a1ccc90080234b34fe9d825753cdbc90099a46867e9b8c8036432ca,
      0xdcfb164801e70d55bc767576e0800587e7981ee49aa3c801b2efbb35393df0f47fe946208a1e3481ef88,
      0xea87b41e120c6787ff5000d16ac2413478803f157ef1a1f68a798803a756a2f77e790dc8db1e47109411,
      0x785880045079017a404b8c88010e394e8c81bcb5347fdfa7a79873f6b75307ff6f511955cd49d29c7fc4,
      0x914952ac9cb07ffef525957a17895408001995f63f28e38ca07fe6e59ac0898835dc0dbafe84a756f525,
      0x08038e8de12f3a74a620800d448a64bdc28a9608016a1e5534cadaa6a080038c66d8cecbde030800cc66,
      0x01e4bd3e080127dea066275c8570801f9e04264f4bb8f10db8ef01ea42c99e0250807735bb8b40165173,
      0x21344db6e4d149a608016be2104567b741a0801190551f888740f308007c2d263be60e5af08010e97bc6,
      0x890c20dbba564498f7f39535080159ca115d90922ce07fd649ada870719a0e08018e1cb9b78d537eb080,
      0xde1d4dc42d2540800fbcef84c2cf677a07fe6800d1073df8bd908032efe6983b591ccb0801c55a63b91b,
      0xd90803cbbd5a90435cb7408005112e7b22d63ba208015b2e7fd3ac59d780802c20b8fe06bd3f8007ff24,
      0x1cd5888561080110f7f73d9ae07e40db8687fe30cef9b4e908017accf3fe97af3b607fff9873837dac9a,
      0x8009ab237875d9de360801785aefa55e3e5a907ff254eb1a0fc747ef080290a6751babb4e2208022eeba,
      0x84ce23908034c9525fc9210c2c080487530d32606749d08007b6bd1de6f270770803ce8c2fba6e7cb2b0,
      0x4a182c95dc84cf10803d5421067c01424b0dc15ae74a6a0f2025c08023983c4ef10078e50801c3c5797c,
      0x4c7e07fcf4ee0f34e3ba4ee07fef0a7a1da01e5a2907fcf05e08159343f6608005753b61b8ec740b0804,
      0xafa8f0e1f0790806bc989dbcd74188308024434ce5ea1dfbf807fce13789544f558c907fba2bb30c208e,
      0x000000000000000000000dbbb856ba2310b20080801292af792624046b07fe6100c0642ccfb9207fc947]
  | 13 => words [
      0xa5bee6047ff3ef73a7a8e345d50db9d58c8121d3a6616080210198b31d26ea2e8dbc17b9e6acb8e1e0f4,
      0xb377c06b1d9667507fe15793d31b9b29c388000dc918020571e300db84cb5f72230c2fc367fe8a8258f2,
      0xc023c801080c020c59b327127fe4a44aba984dc48657fc6f2f755faa1a118ddb65000c9660a6c320c801,
      0x0a1b5e2f103307fd250509ee62e35ba87fbdc7d9f3c69fe08f4db7e2a1a6ab07db359080293b5580a5b7,
      0x3f7fb53deee12ef0d677cdb6d0ad22a4478e2e257fe8239316e496881647ff827f4c718ca556047fec4b,
      0xbbf847ef838007c1f04eb7a5882887fa7776e02ed77cb8ce800dd1e96b360677afe7fb541a74f794c0d1,
      0xfb9c1f575187deff3a7fcea39927d9e251ce07fd1134de0b06c4cc0fdb608ffe85e397b37277fad8ec76,
      0xc8a5b957fc6baced33e6d20020800fa2bba16121959577feb14f9b56aa5a24318021cf5fc02f56449ee7,
      0x82962ec710f7aa2800685ec237dc3d06a67fc24d45fdba502ae2e7fc92d9d7277e489abedc5c5f4054da,
      0x2cce800ab7378afe47033c67fcf9534a3d50bbe6e18020c9e77d6a9bdeb848069161ddcb1a2d8dd38078,
      0xc67d694ecc307ff5e6f955822733b387fe887f860d314f93e88003f056c92b4f2ecdcdaf23e1678a48a7,
      0x07fa79c1c63987da97947feabf825a290951cbc7fc299d3a98d513345c7ff429fa408f9e5806c7ff9518,
      0xccb342b3c7fce9f1bc6f0da90c487fb32cd4e04c6857938db88970b44b9bd071c47f853d148cd0fd33b9,
      0xad611210fd3ccc26c7fef973b6d579d3aac47ff25016f6e0c5a99847ff9f9c57659799e0507fe258e869,
      0xd07ad4db91472dab0a53df0107fd54e323d6e383b004804419daa92a58466407fe3d774cc6b8efb8247f,
      0x60f1f7bcf937147fe450575f3227c7684802ff69ee2223cb5e187fc1becb925fc9cfb3c7fc8ce8a79c66,
      0x13c7f995b089b862da85347fb7e325695f8a73c40801341cf81d3e42e8987fc8d1a78bf9016017c801b2,
      0x149ab07e32c7ff0f1a9b34f91d5be0dbeac605667cf698dc87fc6ecfb42f464dc81c8003c840038ff62d,
      0x7fea3c85ba82e7ecf9c7fed4a1b037733a2e7c800288f9f0220845c3c7fbd540abf7430866307fd1f7b1,
      0x2965fd687fa711c42aec738d05c7fa372af70006161cec800429ec2978bb462f47fcf91d45dab850e538,
      0x898a4af3fb2acff87fb61023c2df78a8bc0dad01336a5184a18ea87fc0c3a172740df48087fbf072701e,
      0x076e0804e9076e1ebd17cafc80754cd589291f3b5b080764c106add8a61b487ff29e5da54441775107fb,
      0xae27faf63b57c7f96b5bcde5dc3d13147f7e87440e61c43a084804ba59e10670fb636c806bb2c36f8a36,
      0x000000000000000000000db32a5fb3090d23bf5c7fe39df90222c4f386480360e9aa3e4c26cca8806d3b]
  | _ => 0

private def rem14 : ℕ → ℕ
  | 14 => words [
      0x920018187ffae984b790c953500dba0304c16e3d6a10607fef0deae7f65734db0db65c27227bb9454638,
      0xbfb389e5d08099e8803241390fa4eca91087ffc90616eeaba8d700db8e88062b8df2775148022e91f4a4,
      0x01a307fe840296b02193f3f4802db77a0c17e47245e80547d736ee692b389edbcbcf01c7a20d4b3607fe,
      0x8d1bfa93d21d8803bf51f8d70c285ca8804dc6952a402aee9d8dbb421df42029217b507fbf7462e79e12,
      0xe2804d8bcd8e8b1bcd4e8dbdf6e63136938936b68019982305fd15678d0800672fe2ed624788c0802281,
      0x59decb80aa800163e4b1a219ad1408060668033c5399c3148002394293201c90b44803d82069d3b82bff,
      0x03363fdc3f8637137c8034d0bda96b7c037b080198276119989cd8f2db9a89dee20e77e0ec2805404582,
      0xa7e725e803f1d816c053d4e4307fe70cc4ea83874503a7ff342b9957a9f965b67fe678a785d091bc2448,
      0xd4185f3996dcb1480094d041fa6d85fee4801ead99ef8666606fc801aeb2aa6b20684a3cdad519361cdd,
      0xe9347ffde002a7d196ba0dc803d8135fb9934e233e7ff686cee25d084c5487f620c264f61a5328ea7f7f,
      0x4b63a8958a208012bb19cfb16ff7a08802ff3c2f0898e4517080201e71a0b96a69658dc6f1d57775bbb4,
      0x880388175bfe06a9eea0802605b11f4647632988055a268e6b46863e488013f29f626a95ae5087ff7edb,
      0x0c8d221d0803e94b457fbee91e788058a3540cf5e953e08dba4c9d7802ed35a9f0803fab837463f681a2,
      0x6e09bd7dde16dc2108005a90be6a6a905b68800792a9c52e8702dc880026385e9b18f17f008022e17cb5,
      0x003d80db56f976b5ca7f0b7f88036e684091c9c989a07fc7e5f12eb651b5390800aa701cbdc6a680e080,
      0xd7652dc753bf408020ab50ea4293941d87fd2c355a5150ffc7b08023e81f4d86a2f7c00802e1e3b6fa50,
      0xf388062d000f8acaa471e88067639a7c0191dc7987fc70c8b992dcabd0e88013f3755710cc8e3187fe7c,
      0xf7babe0ffa8800bb44b3899ffeefe8db177467d1a59251920803069482c013d089488003aecb965bbf2f,
      0x8022761bb66e58ad2887ffcd9dcb4a24d23e68801028d789177ca4268803caf192f8d28b24c88038d163,
      0xcdbc4b8080463d8f0831167f3488038a5cb2df4be462007ff34467f9a5b4dbf40801283ebba76d0e48f8,
      0x354f19651219fcf0802fb320e7fbef29f78dc3605765ec105a0608803a9fb4b49f2832ef0804625c3a07,
      0x18bb87fbbac68c94f92edf787f64324f171bc6c0b387f7d5b3c1eb00c2ccd88015d30ff3cf9a5bb70802,
      0xcd5ffbe313840803b7bd217ce8e8bfd080a2edddb961954c7607fce17c59ccb238e8d87fac7434ee0a6d,
      0x000000000000000000000dbf572f84294b7ef3588009491d49b18a97dc07fd0551cf5010be2ca07f917f]
  | 15 => words [
      0x2b8dc7c480145eeca4d34313d10db720ddbf34a9d615ac7fff525f94e114cc868dbb594f6998e6331844,
      0x4a493c271b64c4887fd1fd55a2906653b5c7ffff97f75f2cb256a0dba3fc60911c67aaa8e7fe6723929f,
      0x6704c801aaaf440322109cca7fe4d81633796694e3b7fd10ff8b65abea222bdb657c515c4c3d97918800,
      0x896923962821c7fd38a3c1b1e2cd2cb87fcdfc985f6b184b90cdb710f8bac42a366054802c85b7b3211d,
      0x397fd096fa22c52502b48db576aef8869bdc4a0b7ff36628720820160a07ff89a3f9fad023b9b87fe0c3,
      0x2687a551517ff6e57f84661ae70e47fc37de11f75b6f98ea7fee7eceb1675f5b3a27fdd8b35b5dad9d2a,
      0xfee4912cc1dac63a767fe3f25a80fb42494787ffce2ca8bbe5d77deddb9bf2a5be2f76a55d97fd349c96,
      0xe8940df7fdec1536b047469bf0800dec75bda5dd5e3b18018ae68051fda5b0a3800a861d105e5f6b5327,
      0x0a08e2d063415f67ff702d4755aee857327ffcf4170e8259c37ca7ffd0bd1a0e7d5f1936dbe5e633ff83,
      0x1dda7ffb7ac7e0fbf579b3e7fe0075c27d069cccaf7ffa59cd3ec5bc3249c80662494a2094af4d25803f,
      0x0aff93f9ad047ff5ccb316ecd7b69a47fdb64b6c460cf1fde87fe120fede1cd7f3570db18bf2c5fa6345,
      0x47ff717fd8d7602837187fe3328425cb7017c007fccab94e84b1dc7e187fec3f2d4f2449992f48006317,
      0x37dbb5cd47fd897476c912693fa07fd04f0026890d38550db818faccf96dfcb0207ff94e509830694ee3,
      0xbe7bf022f2c3cb568800107265109e2f95a47ffc2b4ad6c6787cd947ffd487205ab064987c7fe8d1a6f5,
      0xb9e110dbca12eb3c2f07b4d207fdeb85d81614870340801508bf32e9c213f7c80035070e53ba25e3f87f,
      0xde6e6ee797b9d47feba41844453baed8c8013760ee4e71ef0c447ff7a6bff2d0876d1347fef3ea012f65,
      0x6007fd23da78e13c0793107fc53d974dfb149e0c48025b37d2daff97d2f8800852f69e08bc3a76480036,
      0xbb8504ce4407ff256f092ee0a4b0e0dbd4213a52d6b9dd5cc7ff19181a230a170b847ff66c250caabe39,
      0x7fead0cfee25d8c87f4800d15b2d56788e1c687fecc452520110770f47fdf85ce011c91d56247fd730eb,
      0x789058587fe96265abdee3578547ff410e695fa3dcbaf88007b7a4be3b4c5afb07ffe795ff878772b9c0,
      0xe3cdce2d00280fd07ff5bce44ba0f58505cdb4dcc2db8eb337c2ac7fe524a064b97b471387fdfbc5484e,
      0xa14ac801d8748aa1b74b085c805686119eb09e47c588041a26f51e38fb085c7ff29c505b94fe64e387ff,
      0xbd2c28938d50c7feeb44754019103c5c7fa8cec01aab70ed7ac800c757aa78e13a716c801eb68b6a7c0c,
      0x000000000000000000000db6226f23cab7634f00800531612e9490a91c48012578ec6c6a497aac803577]
  | 16 => words [
      0x78f569407ff79ae1a336a7cc980db9d0f6c6866337ad208001552647341d23400db89166f5551c6f87a0,
      0xec1c411d7619d0c0800e5205cca274dd6007ffe5b3284d7fc89dc0db8856bceb73e3ac7308005fd66141,
      0xc29a07ff61834092a938445080032337c20128ccd288005d27cbbf39854e88dba18515f3b194ba6407ff,
      0xb1f3abed99f608009c7688c47567e0008009d44dbb53b23ad80db99f281929123137807ff5b3415a0199,
      0x088009e3d7caeec4a1660db9cad9e31b039c668880011158e1252d056b0800458b4efa2f9911c0800864,
      0x8f54ff664880029d68ee9db45cf00800eaf541c79f5503f08007540242540785bb08007c8159691a9bdb,
      0x0036af5e3db33062b0800484aca0885b0a78080001349f9d6b94de18db8fb66c0ab7a6a6ad880068ed17,
      0xf289bc88004b65c84dc434c7007ffdf36f3c0bb7eb8e87ffa15d63c72769caa87fffc28fa17e0ea4db08,
      0xeb32620539515507ffe7b50c31ccfec5d07ffda9fdc0812a9f4f07ffdead1b15cb4d8500db881d35fde4,
      0x0e10800137af72e681a8d0080043c3bf6f906c89e88001f00c98a300549e07fee08bcb250e88d5387ff5,
      0x8e6c8fa651c0800265d133f718bb04080073f72635ae0303c080064c26e43499497c0dba2ecdb576415e,
      0x07ffeb3c294c483a824080051dc57358fd9b58080077b55c7e14367100800529f6b9ff27aef008000e63,
      0x309a28e0080076d9eaaeebe87d0080075337935bfcb20c0db96e2b7aa5d81202407ffd814f7c11549c2c,
      0x0a0d2a45c988050407fff1891deb11407d8080006b253df38556f8080038710a068f41bc408005f065c1,
      0x867640db8712278cf507b34c080051e44869d89e20807ffde2802545611ec407ffe51b54831008e20080,
      0x378f1d63fb09c080058bdd89929f091807ffee34e2082a2c18c080013b417cb3bbd23c080026eb93e12c,
      0x6808005d7ce174dbaca4c0800895128df2f4290c07ffa57394b7418451c07ffc9559cc0bf0e2b4080020,
      0x5f5845367c08004bfa82bed1603700db894273a86cd4696c0800091cb7d48d742a4080032f2ce0f1653d,
      0x8002fc753dca4fd2e807ffc7576827869a31008007fb8a1382f1bcc408007605acbe12154fc08008f1ce,
      0x898e5480800147e6a980f5dcc407ffff88ac9030fbd5c07ffef690e9e0ade33c07fffbdd4f33cdf61c00,
      0xdc4d8e4f37e17d807fff162f979925f3f80db9a3c45fb7a6be41c0800387d24a8f8f6678080038f8c14d,
      0x2e7807ffc2f785adb30fe6007ff32ccbd867df69b807ff60c61b8fe15298808000da2a4ac6c8253807ff,
      0xaf863319447c08001766bcc944c46740800c213ec28fdedf7407fff9883b5f8b476ec07ffcd78a43398d,
      0x000000000000000000000db9897f9473626787c07ffe425fbf140e5bc807ffe13b65ca7b86e5807ff8c4]
  | _ => 0

private def rem (k : ℕ) : Table := triangle 76 <|
  if k < 7 then rem0 k else
  if k < 14 then rem7 k else
  rem14 k

private def tree : BernsteinTree 16 14 := .leaf fun _ => ident

private def multiplier : ℤ := 1801800000

-- Check both expansions at seventeen distinct nodes.
set_option maxHeartbeats 8000000 in
-- Each node compares all 14 rows in packed form.
private theorem conversion : checkConversion 16 14 coeff controls = true := by
  apply conversion_sound
  decide +kernel

-- The two Gram products include all powers through degree sixteen.
set_option maxHeartbeats 8000000 in
-- Check the coefficients of both squares together for every pair of rows.
private theorem squares : checkSquares 14 7 controls rem facX facY multiplier = true := by
  apply squares_sound
  decide +kernel

-- Check strict dominance of all seventeen symmetric controls.
set_option maxHeartbeats 8000000 in
-- The identity congruence suffices on the whole interval.
private theorem pass : checkBernsteinTree tree rem = true := by
  apply leaf_sound
  decide +kernel

private theorem positive (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (mega9Exterior finalLow s).PosDef :=
  outer_posDef (b := 180180) (q := denom) (r := multiplier)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    blocks conversion squares pass hs (rows_eq s) (charge_eq s)

end Outside

namespace Deviation

private def denom : ℤ := 3603600000000000000000000000000000000

private def rows : ℕ → Table
  | 0 => Degree8.readTable [
      [],
      [],
      [],
      [],
      [],
      [950320000],
      [0, 950320000],
      [0, 0, 950320000],
      [-237580000]]
  | _ => fun _ _ => 0

private def charge : ℕ → Table
  | 0 => Degree8.readTable [
      [2477611488666040984853444456831223, -666548820696793870836000000000000,
       -701906650444228405176000000000000],
      [-666548820696793870836000000000000, 524161202670926032212000000000000,
       154158144427621774440000000000000],
      [-701906650444228405176000000000000, 154158144427621774440000000000000,
       279608126949184433400000000000000]]
  | 1 => Degree8.readTable [
      [-98280654810887989440000000000000, -219007021398112589241600000000000,
       241426084867011003960000000000000],
      [-219007021398112589241600000000000, -70821863312051566915200000000000,
       95071780750378361529600000000000],
      [241426084867011003960000000000000, 95071780750378361529600000000000,
       -117556876637484846962400000000000]]
  | _ => fun _ _ => 0

private lemma project (A : Square 4) (i j : Fin 3) :
    (mega9Iotaᵀ * A * mega9Iota) i j = A i.succ j.succ := by
  fin_cases i <;> fin_cases j <;>
    simp [mega9Iota, Matrix.mul_apply, Fin.sum_univ_succ]

-- Project onto the three mean coordinates before subtracting the pair term.
set_option maxHeartbeats 2000000 in
-- The simultaneous entrywise simplification shares the rational calculations.
private theorem charge_eq (s : ℝ) :
    short 3 3 charge denom s = mega9KD finalLow (2 * s) := by
  rw [← Matrix.ext_iff]
  simp only [mega9KD, Matrix.sub_apply, project]
  simp only [Matrix.sub_apply, mega9KStar, mega9P, mega9Z, mega9J,
    mega9Fee, mega9Border, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Fin.sum_univ_succ]
  norm_num [Fin.forall_fin_succ, short, cubic, charge, denom, Degree8.readTable]
  norm_num [finalLow, scaled, mega9Den, Degree8.readTable]
  repeat' apply And.intro
  all_goals ring

-- Identify the nine rows of the map in the cubic Chebyshev basis.
set_option maxHeartbeats 1000000 in
-- Expand all nine rows at once to share reductions of the zero entries.
private theorem rows_eq (s : ℝ) : short 9 3 rows rowDen s = mega9Wd finalLow.c (2 * s) := by
  rw [← Matrix.ext_iff]
  rw [finalLow_params_valid.1]
  simp only [Fin.forall_fin_succ]
  norm_num [short, cubic, rows, rowDen, Degree8.readTable, mega9Wd, mega9W]

private def cross : ℕ → Table
  | 0 => Degree8.readTable [
      [220333712225808134161288080000000000, 58055001258562411965661800000000000,
       -17225655096484873151993880000000000],
      [-46426363980791373785876670000000000, 8989344436143590227668960000000000,
       -1635128503271815466514600000000000],
      [-1939061716946933477718619800000000, -2904418420068478064161410000000000,
       1616240767367415477029742000000000],
      [100653349463623298795953500000000, 1227303378055414590430500000000000,
       -2846797060020990400904580000000000],
      [777433354046270804266183800000000000, 77371419022981379916820200000000000,
       -16355485185177789665174160000000000],
      [1350883243649646877811290650000000000, -39844600936534361252965680000000000,
       78708770516038199587530480000000000],
      [21405724450720582618515870000000000, 1072247933325680705926332000000000000,
       -16737974398010309959995480000000000],
      [57615398994697719124679730000000000, -16737974398010309959995480000000000,
       1000295237220441844816134000000000000],
      [-1140228667259037911149194600000000000, -245001301549019775485926200000000000,
       84373486085361921851403000000000000]]
  | _ => fun _ _ => 0

private def bottom : ℕ → Table
  | 0 => Degree8.readTable [
      [975498957128119037826913809791906223, 12046285215065973185377691372745000,
       33462364047568639837312797255417300],
      [12046285215065973185377691372745000, 637403236490096122729356912037800000,
       -9793760397139338297529151199900000],
      [33462364047568639837312797255417300, -9793760397139338297529151199900000,
       594415833435140584912589117833260000]]
  | 1 => Degree8.readTable [
      [-98280654810887989440000000000000, -219007021398112589241600000000000,
       241426084867011003960000000000000],
      [-219007021398112589241600000000000, -70821863312051566915200000000000,
       95071780750378361529600000000000],
      [241426084867011003960000000000000, 95071780750378361529600000000000,
       -117556876637484846962400000000000]]
  | _ => fun _ _ => 0

-- Compute the off-diagonal block and the sum of the charge and the quadratic form.
set_option maxHeartbeats 4000000 in
-- This compares all seventeen Chebyshev coefficients at every entry of both blocks.
private theorem blocks : checkBlocks 3 rows charge cross bottom denom = true := by
  decide +kernel

private def coeff := surround 3603600000000 cross bottom

private def border0 : ℕ → ℕ
  | 0 => words [
      0x9ad329d1f670f1c35872a007dc3c039d6f096423951e2e193850022a6f4a6d4506c8635399c4c33fa000,
      0x509a951254b2100295ba6c7883262cc042a127fcc6b00080013d9b20d0f309cd370e5c5b43c01ffa0659,
      0x0b9bf00082c62a24aa3af430c2868c67b4dd002041f623a0749d2d6b5433730a2ac00c10aebe9ea6f17f,
      0x20b2e55222ed30f0f144c6bd4f61000aef92a149c94d96f7f53126228bc6bd246662e6f6258ad178ed20,
      0xfc60316fc60078afcc99a001ff70cd15f02d6dfbd04ef2f9716c00806ecd5e9b48ec07b7530835c1b000,
      0x895406edcc77c0007e14e09baf98bd830b0624c45e080020ee6b49a3586d6d9e342ec82131000800f20a,
      0xe528fc4a1d0d080d2dc648cd5db556f8355d0007f31b043f523a4dbc3bddc602aa4002ce81e79ad90df6,
      0x07f2bad6aa06a65bce9d4888903440027ac5e5cdbb6fca674b607530d6284080972e702a53376a1e573a,
      0x5e9813e2c3275dae5b0dd8008013ebf4e4fefc620d45ebd02c33001ffaf61c6db0f8a5241bc96bebb700,
      0xdbc3bddc602aa40020f28a459f0c08db207a3f1519960007f366730487b0cf883fba2aea698001ff73a4,
      0xa946cbdd4840ffbc747d4bceefd89bfb2c5ec002c0a65ce6b1e1973262cc4dca6e60007f31b043f523a4,
      0x027280c2601d532ae0fcb93ac0436be07f861c58fb6a2e963f4b338a9383a820665eb2fe592dbaebe56f]
  | 1 => words [
      0x9ad329d1f670f1c35872a007dc3c039d6f096423951e2e193850022a6f4a6d4506c8635399c4c33fa000,
      0x509a951254b2100295ba6c7883262cc042a127fcc6b00080013d9b20d0f309cd370e5c5b43c01ffa0659,
      0x0b9bf00082c62a24aa3af430c2868c67b4dd002041f623a0749d2d6b5433730a2ac00c10aebe9ea6f17f,
      0x20b2e55222ed30f0f144c6bd4f61000aef90350cd32dc566abbafaa365c6bd246662e6f6258ad178ed20,
      0xfc60316fc60078afcc99a001ff70cd15f02d6dfbd04ef2f9716c00806ecd5e9b48ec07b7530835c1b000,
      0x895406edcc77c0007e14e09baf98bd830b0624c45e080020ee6b49a3586d6d9e342ec82131000800f20a,
      0xc805ec4a1d0d080d2dc648cd5db556f8355d0007f31b043f523a4dbc3bddc602aa4002ce81e79ad90df6,
      0x07f2bad6aa06a65bce9d4888903440027ac576110266f06ae472fcb54008408096d80e1b824ef4e87c73,
      0x5e9813e2c3275dae5b0dd8008013ebf4e4fefc620d45ebd02c33001ffaf61c6db0f8a5241bc96bebb700,
      0xdbc3bddc602aa40020f28a459f0c08db207a3f1519960007f366730487b0cf883fba2aea698001ff73a4,
      0x4093c2dd4840ffbc747d4bceefd89bfb2c5ec002c0a65ce6b1e1973262cc4dca6e60007f31b043f523a4,
      0x02728008e7452be8ce912ef0f959d3e07f8641d8c758e2008f376c168513a82066768171dab6373b298a]
  | 2 => words [
      0x9ad329d1f670f1c35872a007dc3c039d6f096423951e2e193850022a6f4a6d4506c8635399c4c33fa000,
      0x509a951254b2100295ba6c7883262cc042a127fcc6b00080013d9b20d0f309cd370e5c5b43c01ffa0659,
      0x0b9bf00082c62a24aa3af430c2868c67b4dd002041f623a0749d2d6b5433730a2ac00c10aebe9ea6f17f,
      0x20b2e55222ed30f0f144c6bd4f61000aef8dc8cfdd0df3d56244cf243fc6bd246662e6f6258ad178ed20,
      0xfc60316fc60078afcc99a001ff70cd15f02d6dfbd04ef2f9716c00806ecd5e9b48ec07b7530835c1b000,
      0x895406edcc77c0007e14e09baf98bd830b0624c45e080020ee6b49a3586d6d9e342ec82131000800f20a,
      0xaae2dc4a1d0d080d2dc648cd5db556f8355d0007f31b043f523a4dbc3bddc602aa4002ce81e79ad90df6,
      0x07f2bad6aa06a65bce9d4888903440027ac50654495e166e7d858439a9e840809681ac0cb1667fb2a1ac,
      0x5e9813e2c3275dae5b0dd8008013ebf4e4fefc620d45ebd02c33001ffaf61c6db0f8a5241bc96bebb700,
      0xdbc3bddc602aa40020f28a459f0c08db207a3f1519960007f366730487b0cf883fba2aea698001ff73a4,
      0xd7e0b9dd4840ffbc747d4bceefd89bfb2c5ec002c0a65ce6b1e1973262cc4dca6e60007f31b043f523a4,
      0x02727f4f6e6d04a6bc25a4a732703be07f8667589347956adf23a4a276a3a820668e4fe55c3eb38a6da4]
  | 3 => words [
      0x9ad329d1f670f1c35872a007dc3c039d6f096423951e2e193850022a6f4a6d4506c8635399c4c33fa000,
      0x509a951254b2100295ba6c7883262cc042a127fcc6b00080013d9b20d0f309cd370e5c5b43c01ffa0659,
      0x0b9bf00082c62a24aa3af430c2868c67b4dd002041f623a0749d2d6b5433730a2ac00c10aebe9ea6f17f,
      0x20b2e55222ed30f0f144c6bd4f61000aef8b5c92e6ee224418cea3a519c6bd246662e6f6258ad178ed20,
      0xfc60316fc60078afcc99a001ff70cd15f02d6dfbd04ef2f9716c00806ecd5e9b48ec07b7530835c1b000,
      0x895406edcc77c0007e14e09baf98bd830b0624c45e080020ee6b49a3586d6d9e342ec82131000800f20a,
      0x8dbfcc4a1d0d080d2dc648cd5db556f8355d0007f31b043f523a4dbc3bddc602aa4002ce81e79ad90df6,
      0x07f2bad6aa06a65bce9d4888903440027ac4969790553c7216980bbe13c84080962b49fde07e0a7cc6e5,
      0x5e9813e2c3275dae5b0dd8008013ebf4e4fefc620d45ebd02c33001ffaf61c6db0f8a5241bc96bebb700,
      0xdbc3bddc602aa40020f28a459f0c08db207a3f1519960007f366730487b0cf883fba2aea698001ff73a4,
      0x6f2db0dd4840ffbc747d4bceefd89bfb2c5ec002c0a65ce6b1e1973262cc4dca6e60007f31b043f523a4,
      0x02727e95f594dd64a9ba1a5d6b86a3e07f868cd85f3648d52f0fdd2e6833a82066a61e58ddc72fd9b1bf]
  | 4 => words [
      0x9ad329d1f670f1c35872a007dc3c039d6f096423951e2e193850022a6f4a6d4506c8635399c4c33fa000,
      0x509a951254b2100295ba6c7883262cc042a127fcc6b00080013d9b20d0f309cd370e5c5b43c01ffa0659,
      0x0b9bf00082c62a24aa3af430c2868c67b4dd002041f623a0749d2d6b5433730a2ac00c10aebe9ea6f17f,
      0x20b2e55222ed30f0f144c6bd4f61000aef88f055f0ce50b2cf587825f3c6bd246662e6f6258ad178ed20,
      0xfc60316fc60078afcc99a001ff70cd15f02d6dfbd04ef2f9716c00806ecd5e9b48ec07b7530835c1b000,
      0x895406edcc77c0007e14e09baf98bd830b0624c45e080020ee6b49a3586d6d9e342ec82131000800f20a,
      0x709cbc4a1d0d080d2dc648cd5db556f8355d0007f31b043f523a4dbc3bddc602aa4002ce81e79ad90df6,
      0x07f2bad6aa06a65bce9d4888903440027ac426dad74c6275afaa93427da8408095d4e7ef0f959546ec1e,
      0x5e9813e2c3275dae5b0dd8008013ebf4e4fefc620d45ebd02c33001ffaf61c6db0f8a5241bc96bebb700,
      0xdbc3bddc602aa40020f28a459f0c08db207a3f1519960007f366730487b0cf883fba2aea698001ff73a4,
      0x067aa7dd4840ffbc747d4bceefd89bfb2c5ec002c0a65ce6b1e1973262cc4dca6e60007f31b043f523a4,
      0x02727ddc7cbcb622974e9013a49d0be07f86b2582b24fc3f7efc15ba59c3a82066bdeccc5f4fac28f5da]
  | 5 => words [
      0x9ad329d1f670f1c35872a007dc3c039d6f096423951e2e193850022a6f4a6d4506c8635399c4c33fa000,
      0x509a951254b2100295ba6c7883262cc042a127fcc6b00080013d9b20d0f309cd370e5c5b43c01ffa0659,
      0x0b9bf00082c62a24aa3af430c2868c67b4dd002041f623a0749d2d6b5433730a2ac00c10aebe9ea6f17f,
      0x20b2e55222ed30f0f144c6bd4f61000aef868418faae7f2185e24ca6cdc6bd246662e6f6258ad178ed20,
      0xfc60316fc60078afcc99a001ff70cd15f02d6dfbd04ef2f9716c00806ecd5e9b48ec07b7530835c1b000,
      0x895406edcc77c0007e14e09baf98bd830b0624c45e080020ee6b49a3586d6d9e342ec82131000800f20a,
      0x5379ac4a1d0d080d2dc648cd5db556f8355d0007f31b043f523a4dbc3bddc602aa4002ce81e79ad90df6,
      0x07f2bad6aa06a65bce9d4888903440027ac3b71e1e43887948bd1ac6e7884080957e85e03ead20111157,
      0x5e9813e2c3275dae5b0dd8008013ebf4e4fefc620d45ebd02c33001ffaf61c6db0f8a5241bc96bebb700,
      0xdbc3bddc602aa40020f28a459f0c08db207a3f1519960007f366730487b0cf883fba2aea698001ff73a4,
      0x9dc79edd4840ffbc747d4bceefd89bfb2c5ec002c0a65ce6b1e1973262cc4dca6e60007f31b043f523a4,
      0x02727d2303e48ee084e305c9ddb373e07f86d7d7f713afa9cee84e464b53a82066d5bb3fe0d8287839f4]
  | 6 => words [
      0x9ad329d1f670f1c35872a007dc3c039d6f096423951e2e193850022a6f4a6d4506c8635399c4c33fa000,
      0x509a951254b2100295ba6c7883262cc042a127fcc6b00080013d9b20d0f309cd370e5c5b43c01ffa0659,
      0x0b9bf00082c62a24aa3af430c2868c67b4dd002041f623a0749d2d6b5433730a2ac00c10aebe9ea6f17f,
      0x20b2e55222ed30f0f144c6bd4f61000aef8417dc048ead903c6c2127a7c6bd246662e6f6258ad178ed20,
      0xfc60316fc60078afcc99a001ff70cd15f02d6dfbd04ef2f9716c00806ecd5e9b48ec07b7530835c1b000,
      0x895406edcc77c0007e14e09baf98bd830b0624c45e080020ee6b49a3586d6d9e342ec82131000800f20a,
      0x36569c4a1d0d080d2dc648cd5db556f8355d0007f31b043f523a4dbc3bddc602aa4002ce81e79ad90df6,
      0x07f2bad6aa06a65bce9d4888903440027ac34761653aae7ce1cfa24b51684080952823d16dc4aadb3690,
      0x5e9813e2c3275dae5b0dd8008013ebf4e4fefc620d45ebd02c33001ffaf61c6db0f8a5241bc96bebb700,
      0xdbc3bddc602aa40020f28a459f0c08db207a3f1519960007f366730487b0cf883fba2aea698001ff73a4,
      0x351495dd4840ffbc747d4bceefd89bfb2c5ec002c0a65ce6b1e1973262cc4dca6e60007f31b043f523a4,
      0x02727c698b0c679e72777b8016c9dbe07f86fd57c30263141ed486d23ce3a82066ed89b36260a4c77e0f]
  | 7 => words [
      0x9ad329d1f670f1c35872a007dc3c039d6f096423951e2e193850022a6f4a6d4506c8635399c4c33fa000,
      0x509a951254b2100295ba6c7883262cc042a127fcc6b00080013d9b20d0f309cd370e5c5b43c01ffa0659,
      0x0b9bf00082c62a24aa3af430c2868c67b4dd002041f623a0749d2d6b5433730a2ac00c10aebe9ea6f17f,
      0x20b2e55222ed30f0f144c6bd4f61000aef81ab9f0e6edbfef2f5f5a881c6bd246662e6f6258ad178ed20,
      0xfc60316fc60078afcc99a001ff70cd15f02d6dfbd04ef2f9716c00806ecd5e9b48ec07b7530835c1b000,
      0x895406edcc77c0007e14e09baf98bd830b0624c45e080020ee6b49a3586d6d9e342ec82131000800f20a,
      0x19338c4a1d0d080d2dc648cd5db556f8355d0007f31b043f523a4dbc3bddc602aa4002ce81e79ad90df6,
      0x07f2bad6aa06a65bce9d4888903440027ac2d7a4ac31d4807ae229cfbb48408094d1c1c29cdc35a55bc9,
      0x5e9813e2c3275dae5b0dd8008013ebf4e4fefc620d45ebd02c33001ffaf61c6db0f8a5241bc96bebb700,
      0xdbc3bddc602aa40020f28a459f0c08db207a3f1519960007f366730487b0cf883fba2aea698001ff73a4,
      0xcc618cdd4840ffbc747d4bceefd89bfb2c5ec002c0a65ce6b1e1973262cc4dca6e60007f31b043f523a4,
      0x02727bb01234405c600bf1364fe043e07f8722d78ef1167e6ec0bf5e2e73a82067055826e3e92116c229]
  | 8 => words [
      0x9ad329d1f670f1c35872a007dc3c039d6f096423951e2e193850022a6f4a6d4506c8635399c4c33fa000,
      0x509a951254b2100295ba6c7883262cc042a127fcc6b00080013d9b20d0f309cd370e5c5b43c01ffa0659,
      0x0b9bf00082c62a24aa3af430c2868c67b4dd002041f623a0749d2d6b5433730a2ac00c10aebe9ea6f17f,
      0x20b2e55222ed30f0f144c6bd4f61000aef7f3f62184f0a6da97fca295bc6bd246662e6f6258ad178ed20,
      0xfc60316fc60078afcc99a001ff70cd15f02d6dfbd04ef2f9716c00806ecd5e9b48ec07b7530835c1b000,
      0x895406edcc77c0007e14e09baf98bd830b0624c45e080020ee6b49a3586d6d9e342ec82131000800f20a,
      0xfc107c4a1d0d080d2dc648cd5db556f8355d0007f31b043f523a4dbc3bddc602aa4002ce81e79ad90df6,
      0x07f2bad6aa06a65bce9d4888903440027ac267e7f328fa8413f4b15425284080947b5fb3cbf3c06f8101,
      0x5e9813e2c3275dae5b0dd8008013ebf4e4fefc620d45ebd02c33001ffaf61c6db0f8a5241bc96bebb700,
      0xdbc3bddc602aa40020f28a459f0c08db207a3f1519960007f366730487b0cf883fba2aea698001ff73a4,
      0x63ae83dd4840ffbc747d4bceefd89bfb2c5ec002c0a65ce6b1e1973262cc4dca6e60007f31b043f523a4,
      0x02727af6995c191a4da066ec88f6abe07f8748575adfc9e8beacf7ea2003a820671d269a65719d660644]
  | 9 => words [
      0x9ad329d1f670f1c35872a007dc3c039d6f096423951e2e193850022a6f4a6d4506c8635399c4c33fa000,
      0x509a951254b2100295ba6c7883262cc042a127fcc6b00080013d9b20d0f309cd370e5c5b43c01ffa0659,
      0x0b9bf00082c62a24aa3af430c2868c67b4dd002041f623a0749d2d6b5433730a2ac00c10aebe9ea6f17f,
      0x20b2e55222ed30f0f144c6bd4f61000aef7cd325222f38dc60099eaa35c6bd246662e6f6258ad178ed20,
      0xfc60316fc60078afcc99a001ff70cd15f02d6dfbd04ef2f9716c00806ecd5e9b48ec07b7530835c1b000,
      0x895406edcc77c0007e14e09baf98bd830b0624c45e080020ee6b49a3586d6d9e342ec82131000800f20a,
      0xdeed6c4a1d0d080d2dc648cd5db556f8355d0007f31b043f523a4dbc3bddc602aa4002ce81e79ad90df6,
      0x07f2bad6aa06a65bce9d4888903440027ac1f82b3a202087ad0738d88f0840809424fda4fb0b4b39a63a,
      0x5e9813e2c3275dae5b0dd8008013ebf4e4fefc620d45ebd02c33001ffaf61c6db0f8a5241bc96bebb700,
      0xdbc3bddc602aa40020f28a459f0c08db207a3f1519960007f366730487b0cf883fba2aea698001ff73a4,
      0xfafb7add4840ffbc747d4bceefd89bfb2c5ec002c0a65ce6b1e1973262cc4dca6e60007f31b043f523a4,
      0x02727a3d2083f1d83b34dca2c20d13e07f876dd726ce7d530e9930761193a8206734f50de6fa19b54a5e]
  | 10 => words [
      0x9ad329d1f670f1c35872a007dc3c039d6f096423951e2e193850022a6f4a6d4506c8635399c4c33fa000,
      0x509a951254b2100295ba6c7883262cc042a127fcc6b00080013d9b20d0f309cd370e5c5b43c01ffa0659,
      0x0b9bf00082c62a24aa3af430c2868c67b4dd002041f623a0749d2d6b5433730a2ac00c10aebe9ea6f17f,
      0x20b2e55222ed30f0f144c6bd4f61000aef7a66e82c0f674b1693732b0fc6bd246662e6f6258ad178ed20,
      0xfc60316fc60078afcc99a001ff70cd15f02d6dfbd04ef2f9716c00806ecd5e9b48ec07b7530835c1b000,
      0x895406edcc77c0007e14e09baf98bd830b0624c45e080020ee6b49a3586d6d9e342ec82131000800f20a,
      0xc1ca5c4a1d0d080d2dc648cd5db556f8355d0007f31b043f523a4dbc3bddc602aa4002ce81e79ad90df6,
      0x07f2bad6aa06a65bce9d4888903440027ac1886e8117468b4619c05cf8e8408093ce9b962a22d603cb73,
      0x5e9813e2c3275dae5b0dd8008013ebf4e4fefc620d45ebd02c33001ffaf61c6db0f8a5241bc96bebb700,
      0xdbc3bddc602aa40020f28a459f0c08db207a3f1519960007f366730487b0cf883fba2aea698001ff73a4,
      0x924871dd4840ffbc747d4bceefd89bfb2c5ec002c0a65ce6b1e1973262cc4dca6e60007f31b043f523a4,
      0x02727983a7abca9628c95258fb237be07f879356f2bd30bd5e8569020323a820674cc381688296048e79]
  | 11 => words [
      0x9ad329d1f670f1c35872a007dc3c039d6f096423951e2e193850022a6f4a6d4506c8635399c4c33fa000,
      0x509a951254b2100295ba6c7883262cc042a127fcc6b00080013d9b20d0f309cd370e5c5b43c01ffa0659,
      0x0b9bf00082c62a24aa3af430c2868c67b4dd002041f623a0749d2d6b5433730a2ac00c10aebe9ea6f17f,
      0x20b2e55222ed30f0f144c6bd4f61000aef77faab35ef95b9cd1d47abe9c6bd246662e6f6258ad178ed20,
      0xfc60316fc60078afcc99a001ff70cd15f02d6dfbd04ef2f9716c00806ecd5e9b48ec07b7530835c1b000,
      0x895406edcc77c0007e14e09baf98bd830b0624c45e080020ee6b49a3586d6d9e342ec82131000800f20a,
      0xa4a74c4a1d0d080d2dc648cd5db556f8355d0007f31b043f523a4dbc3bddc602aa4002ce81e79ad90df6,
      0x07f2bad6aa06a65bce9d4888903440027ac118b1c80e6c8edf2c47e162c8408093783987593a60cdf0ac,
      0x5e9813e2c3275dae5b0dd8008013ebf4e4fefc620d45ebd02c33001ffaf61c6db0f8a5241bc96bebb700,
      0xdbc3bddc602aa40020f28a459f0c08db207a3f1519960007f366730487b0cf883fba2aea698001ff73a4,
      0x299568dd4840ffbc747d4bceefd89bfb2c5ec002c0a65ce6b1e1973262cc4dca6e60007f31b043f523a4,
      0x027278ca2ed3a354165dc80f3439e3e07f87b8d6beabe427ae71a18df4b3a820676491f4ea0b1253d294]
  | 12 => words [
      0x9ad329d1f670f1c35872a007dc3c039d6f096423951e2e193850022a6f4a6d4506c8635399c4c33fa000,
      0x509a951254b2100295ba6c7883262cc042a127fcc6b00080013d9b20d0f309cd370e5c5b43c01ffa0659,
      0x0b9bf00082c62a24aa3af430c2868c67b4dd002041f623a0749d2d6b5433730a2ac00c10aebe9ea6f17f,
      0x20b2e55222ed30f0f144c6bd4f61000aef758e6e3fcfc42883a71c2cc3c6bd246662e6f6258ad178ed20,
      0xfc60316fc60078afcc99a001ff70cd15f02d6dfbd04ef2f9716c00806ecd5e9b48ec07b7530835c1b000,
      0x895406edcc77c0007e14e09baf98bd830b0624c45e080020ee6b49a3586d6d9e342ec82131000800f20a,
      0x87843c4a1d0d080d2dc648cd5db556f8355d0007f31b043f523a4dbc3bddc602aa4002ce81e79ad90df6,
      0x07f2bad6aa06a65bce9d4888903440027ac0a8f50f059292783ecf65cca840809321d7788851eb9815e5,
      0x5e9813e2c3275dae5b0dd8008013ebf4e4fefc620d45ebd02c33001ffaf61c6db0f8a5241bc96bebb700,
      0xdbc3bddc602aa40020f28a459f0c08db207a3f1519960007f366730487b0cf883fba2aea698001ff73a4,
      0xc0e25fdd4840ffbc747d4bceefd89bfb2c5ec002c0a65ce6b1e1973262cc4dca6e60007f31b043f523a4,
      0x02727810b5fb7c1203f23dc56d504be07f87de568a9a9791fe5dda19e643a820677c60686b938ea316ae]
  | _ => 0

private def border13 : ℕ → ℕ
  | 13 => words [
      0x9ad329d1f670f1c35872a007dc3c039d6f096423951e2e193850022a6f4a6d4506c8635399c4c33fa000,
      0x509a951254b2100295ba6c7883262cc042a127fcc6b00080013d9b20d0f309cd370e5c5b43c01ffa0659,
      0x0b9bf00082c62a24aa3af430c2868c67b4dd002041f623a0749d2d6b5433730a2ac00c10aebe9ea6f17f,
      0x20b2e55222ed30f0f144c6bd4f61000aef73223149aff2973a30f0ad9dc6bd246662e6f6258ad178ed20,
      0xfc60316fc60078afcc99a001ff70cd15f02d6dfbd04ef2f9716c00806ecd5e9b48ec07b7530835c1b000,
      0x895406edcc77c0007e14e09baf98bd830b0624c45e080020ee6b49a3586d6d9e342ec82131000800f20a,
      0x6a612c4a1d0d080d2dc648cd5db556f8355d0007f31b043f523a4dbc3bddc602aa4002ce81e79ad90df6,
      0x07f2bad6aa06a65bce9d4888903440027ac0393855fcb896115156ea3688408092cb7569b76976623b1e,
      0x5e9813e2c3275dae5b0dd8008013ebf4e4fefc620d45ebd02c33001ffaf61c6db0f8a5241bc96bebb700,
      0xdbc3bddc602aa40020f28a459f0c08db207a3f1519960007f366730487b0cf883fba2aea698001ff73a4,
      0x582f56dd4840ffbc747d4bceefd89bfb2c5ec002c0a65ce6b1e1973262cc4dca6e60007f31b043f523a4,
      0x027277573d2354cff186b37ba666b3e07f8803d656894afc4e4a12a5d7d3a82067942edbed1c0af25ac9]
  | 14 => words [
      0x9ad329d1f670f1c35872a007dc3c039d6f096423951e2e193850022a6f4a6d4506c8635399c4c33fa000,
      0x509a951254b2100295ba6c7883262cc042a127fcc6b00080013d9b20d0f309cd370e5c5b43c01ffa0659,
      0x0b9bf00082c62a24aa3af430c2868c67b4dd002041f623a0749d2d6b5433730a2ac00c10aebe9ea6f17f,
      0x20b2e55222ed30f0f144c6bd4f61000aef70b5f453902105f0bac52e77c6bd246662e6f6258ad178ed20,
      0xfc60316fc60078afcc99a001ff70cd15f02d6dfbd04ef2f9716c00806ecd5e9b48ec07b7530835c1b000,
      0x895406edcc77c0007e14e09baf98bd830b0624c45e080020ee6b49a3586d6d9e342ec82131000800f20a,
      0x4d3e1c4a1d0d080d2dc648cd5db556f8355d0007f31b043f523a4dbc3bddc602aa4002ce81e79ad90df6,
      0x07f2bad6aa06a65bce9d4888903440027abfc97b9cf3de99aa63de6ea06840809275135ae681012c6057,
      0x5e9813e2c3275dae5b0dd8008013ebf4e4fefc620d45ebd02c33001ffaf61c6db0f8a5241bc96bebb700,
      0xdbc3bddc602aa40020f28a459f0c08db207a3f1519960007f366730487b0cf883fba2aea698001ff73a4,
      0xef7c4ddd4840ffbc747d4bceefd89bfb2c5ec002c0a65ce6b1e1973262cc4dca6e60007f31b043f523a4,
      0x0272769dc44b2d8ddf1b2931df7d1be07f8829562277fe669e364b31c963a82067abfd4f6ea487419ee3]
  | 15 => words [
      0x9ad329d1f670f1c35872a007dc3c039d6f096423951e2e193850022a6f4a6d4506c8635399c4c33fa000,
      0x509a951254b2100295ba6c7883262cc042a127fcc6b00080013d9b20d0f309cd370e5c5b43c01ffa0659,
      0x0b9bf00082c62a24aa3af430c2868c67b4dd002041f623a0749d2d6b5433730a2ac00c10aebe9ea6f17f,
      0x20b2e55222ed30f0f144c6bd4f61000aef6e49b75d704f74a74499af51c6bd246662e6f6258ad178ed20,
      0xfc60316fc60078afcc99a001ff70cd15f02d6dfbd04ef2f9716c00806ecd5e9b48ec07b7530835c1b000,
      0x895406edcc77c0007e14e09baf98bd830b0624c45e080020ee6b49a3586d6d9e342ec82131000800f20a,
      0x301b0c4a1d0d080d2dc648cd5db556f8355d0007f31b043f523a4dbc3bddc602aa4002ce81e79ad90df6,
      0x07f2bad6aa06a65bce9d4888903440027abf59bee3eb049d437665f30a484080921eb14c15988bf68590,
      0x5e9813e2c3275dae5b0dd8008013ebf4e4fefc620d45ebd02c33001ffaf61c6db0f8a5241bc96bebb700,
      0xdbc3bddc602aa40020f28a459f0c08db207a3f1519960007f366730487b0cf883fba2aea698001ff73a4,
      0x86c944dd4840ffbc747d4bceefd89bfb2c5ec002c0a65ce6b1e1973262cc4dca6e60007f31b043f523a4,
      0x027275e44b73064bccaf9ee8189383e07f884ed5ee66b1d0ee2283bdbaf3a82067c3cbc2f02d0390e2fe]
  | 16 => words [
      0x9ad329d1f670f1c35872a007dc3c039d6f096423951e2e193850022a6f4a6d4506c8635399c4c33fa000,
      0x509a951254b2100295ba6c7883262cc042a127fcc6b00080013d9b20d0f309cd370e5c5b43c01ffa0659,
      0x0b9bf00082c62a24aa3af430c2868c67b4dd002041f623a0749d2d6b5433730a2ac00c10aebe9ea6f17f,
      0x20b2e55222ed30f0f144c6bd4f61000aef6bdd7a67507de35dce6e302bc6bd246662e6f6258ad178ed20,
      0xfc60316fc60078afcc99a001ff70cd15f02d6dfbd04ef2f9716c00806ecd5e9b48ec07b7530835c1b000,
      0x895406edcc77c0007e14e09baf98bd830b0624c45e080020ee6b49a3586d6d9e342ec82131000800f20a,
      0x12f7fc4a1d0d080d2dc648cd5db556f8355d0007f31b043f523a4dbc3bddc602aa4002ce81e79ad90df6,
      0x07f2bad6aa06a65bce9d4888903440027abeea022ae22aa0dc88ed777428408091c84f3d44b016c0aac9,
      0x5e9813e2c3275dae5b0dd8008013ebf4e4fefc620d45ebd02c33001ffaf61c6db0f8a5241bc96bebb700,
      0xdbc3bddc602aa40020f28a459f0c08db207a3f1519960007f366730487b0cf883fba2aea698001ff73a4,
      0x1e163bdd4840ffbc747d4bceefd89bfb2c5ec002c0a65ce6b1e1973262cc4dca6e60007f31b043f523a4,
      0x0272752ad29adf09ba44149e51a9ebe07f887455ba55653b3e0ebc49ac83a82067db9a3671b57fe02719]
  | _ => 0

private def border (k : ℕ) : Table := borderControls 122 <|
  if k < 13 then border0 k else
  border13 k

private def controls := assemble 20000000 border

private def facX0 : ℕ → ℕ
  | 0 => words [
      0x80000a16efad7ffff446bbde800000933d1180000fd662c67fffc8f68c3a7fffdbe065eb800088e799b5,
      0x80009dc0a3a9800046bb193b7ffffec814ff800005c2fc36800002e354b77fff68cf63e87ffffdeab7a0,
      0x80000882590e8000031fd47c800001d73e1e7ffff70cb3437fffbcb21cbd80017287b3517fff8bc170a8,
      0x7ffdedc6fee3800161000eba80000bf40e008000095832b97fffbc69593b7ffffdcc46437fffd94f94f2,
      0x80001be47a038000343499597fff4c0c76f77ffff938c30580000805bbf38000005b36d980005b8aade7,
      0x7fffeafc012d7fffcc98eb8f80033198f216800058a8112e8000d12595ed800066fe61b480005b4e3015,
      0x7ffff3df31777fffec5169f08000013cfb4c7ffff2b920237fffe0270c3a800002fabad7800003ca8c92,
      0x7ffff99e803a80000b0ef9a4800035565cff8001926c702d8000225261407fffd4cf70357fffdad2e571,
      0x7ffff528b5737fffd88303587ffff60307af7ffff37a47ac7fff90bcfb4c7fffbef959537fffecf365f2,
      0x800007164f64800001bea01e80000054ad907fffff8ef4f68001909714ae8000df106739800025c6eabd,
      0x80001c905c0880000262585c7fffef55e5ed7fffefa20722800018bde5348000036108d8800003bc0fea,
      0x800002811a107ffffecbb9ac800001ab9a92800000af303080000030d5718001a24443287fffde281a72,
      0x7ffffd5712508000251836067ffff959a3967ffffba9fcee800002812427800005e3ec657ffff8353a3b,
      0x8000fa54ec207ffe4febfc7b7ffffceb9deb7fffffbe3b957ffffd8cd7fb8000005321e2800195a12d47,
      0x8001fe5de6ec80001475ea177fffd06891357fffe9672ab47fff9320b0b27fffe5407f098000fce8e7e4,
      0x8000199548a07fffd6863a107fffc2fff9cc80003a4271267ffff74b9db3800004098af07ffff6aabb94,
      0x80000149d8b480001540c9397fffb43547ae7ffffd08ebb6800006f978038000f2145384800093bbc6ee,
      0x7fffed6a844580000ee5335a80000094d95a7ffff64db2c17ffff7e0fcf280000f5454a17ffffd07cdf1,
      0x7ffffb7d37917fffff5fadeb8000079f8a317ffffd8f0e507fffffe52be47ffffff847588000f8a2b9bc,
      0x8000f0f701c97ffffe6005548000154aa0177ffffcec6c587ffffeb2d271800003464102800002c4132f,
      0x0000000000000000000000000000000000008000051340847fffff59781a7ffffbdb659e7fffffec315d]
  | 1 => words [
      0x7ffb698c7be68005b1986444800094af0e227ffb9f3c9dac801eb86a6fb2801893181f2d7fc387796e36,
      0x7fd641a638297feb91e172607fff431a526f7ffddcd493117ffdbccc7b158043ffd4cfe38000e94b983d,
      0x800202bf97b37fff20cc13917fff3622280b8005866a877d8012fc1134087fba7165f1be8025453d32b3,
      0x8069aded6ecd7fa6cefa874280104ffe4fdf7ffe48b2c448800d2b80015b8001722142108008c1e4b5f2,
      0x7ff821110bc87ff14c03787a80235c6451df8000ffe31dcd7ffecf84ce2a8002455d64cb7fecbe8f0f6b,
      0x8002a5fd90d6800c8d496aa57f51fffc04d27ffcb098228c7fc9edd83a527fe99f0c5ed07febcf749acb,
      0x800306142cd38007c2eda4778001663c45548005e6f0bc1d800385c7a14e7fffb3e85e877fff278d952f,
      0x80038f22e3d27ffa3faa68e77fe1198687ae7f4aa8b15efd7ff0d9388f09800dc103482a80108465e440,
      0x8003f4d2ddbc801245e7db0f80047647e6c78016a82d673f802907f4d51d802a315dfe228009a9403404,
      0x7ffc6d0353847fff966836027fffcd0cd676800045a641a17f44deaad7737f963cfa52557fee7a50c64c,
      0x7ff33f1f98197fff50993b368007a88b9a618006bd28f0d67ff4258c593f7ffd9750c6767ffeafac675d,
      0x7ffff26dd746800024ffd65a7fffeecc62fd80001263a9ff7ffff76f2efd7f3bdbb097a5800f4e6faca8,
      0x8001452c76867feefac161788002b2bba0d9800169f83cf67ffdeac5b0bb7ffda5b0b8e480039fc0deac,
      0x7f898655269480c9a0db06a480004159b4318000220752ed800068f661557ffffa988d5d7f41d6d4267f,
      0x7f10dd6cfd007ff6375bf33f80169514fc6d800c94ee880f802faccb51d7800c1a3a5db17f889b329669,
      0x7ff3fff4cc3880136b629167801c9573842a7fe4aee351b98002333706af7fffd07dbb6280034631baca,
      0x7fffa072c4f37ff61016ed0780238800950380016333afbb7ffcbc0655fd7f8e8da6129f7fbab3bf448d,
      0x8008b66d276f7ff903b219ea7fffb9dc1fcf80048712528f8003cf9005de7ff8cf995d7f800101a85e0e,
      0x80021e5d0e6780003282a95a7ffc88c233e7800138fff98880000dca6bd6800003a749d47f8b73aa6af4,
      0x7f8f0c36a6c78000c2ff93cb7ff604337e0e800172dbc85c80009cb43a267ffe7c67d7637ffeb31c9cd6,
      0x0000000000000000000000000000000000007ffdbfd6349980002b788c808001db0a012d800007dae2c9]
  | 2 => words [
      0x804563e078a57facac40b3a37ff2ff5859d5802f89fc03d27e1c5d75003c7e84f4d921198394e3a5f9cd,
      0x81784434096580fd8aad1d118010f85ed22c801a5d760381802403f429617c02a34172b47ff2046cadf3,
      0x7f9aca3b5d93800945e30cd0800ba3cef01f7f94a4591d1e7f5386a7f76d812e09ab8b587edb2bde3e8f,
      0x7d33d6998ccd83ad13bb6f887f864add190b804462e472307fcfe17c58387ff3b75f47967fd387c1d1c6,
      0x805abf20333c8084ceaffa3b7ea91ca3a3b67ff9ab410f53800a7ca53bab7fe8cb64398680960167900b,
      0x7fde545bbe2c7f8bfae4805986fff3564965804c67d2ace582318cf3d1e280ef6a6ea9068084a2710b17,
      0x7fe403f60de57fc3dca11ba07ff295c206627fcfb333cdb97fd022ef187c80007bab75608009f0b2c3d0,
      0x7fc3fbe6c696805df17ee0cf8215d2a494b98a5cf25e7f8c80d9247381197f7cfb730dae7eece7a3db0e,
      0x7fc8c32073927eea821e674e7fbd0cc8937e7e24e95c83cd7e472cfaa43c7d5f40e697c47f7097301c4d,
      0x8030970da2bc8004c5fd4524800323150fcf7ffb9cae787c8b1439d5f8c686487b723ffe8108788df417,
      0x80bbd8cbdd1f80093bbe1e6a7f8c508b07a57f9ca4fe13f280b4ecfea817802214f73b92801147e7e773,
      0x7ffd908604218000c628fc6a7fffb52fbab27ffde7b3733880002219cdb38b9f5e0c1f7a7f1ba06e8a0b,
      0x7fec8fab6f118100448afcab7fd9ab441e827fec016bfb3c80230b97b307802233a7657a7fc92a8926b1,
      0x870aac36f58e740eb415fedc7fffee15acf77ffd9bb9c8a37ffc456a092f7fffcaa8bf888b443e71bfad,
      0x8e2b06fc62a58096b9ebae257ea616d48d707f29e00056787d541fab86297f4c22f9316f871129fc01c6,
      0x80b620037cda7ed9cf0d53177e4ea17c1b9b819e6c098f077fe9b6abbc327ff000ba51567fd190703804,
      0x800229660ac4809654b202167de50d24c11a7feafe1f12bd8031785945a886b82ed0ba73841bbe069faa,
      0x7f7bd6774b698069ffc1d69c80042d5c53eb7fbb991c0d9c7fc6246902a2806d15f4f0957ff694e6135f,
      0x7fdfce17930d7ffe77a17fd68032eec2ba057fec44a1abc37fff1c6a87c07fffc8125d2886e7a698e1fd,
      0x86b11c20342e7ff47266eed38097775beb7c7fe9edcda9897ff6af54fe608016a59152268013c7a3b545,
      0x000000000000000000000000000000000000802030151b8c7fff79502d547fe52ab4c2e97fff9e8c3213]
  | 3 => words [
      0x7ecf508a51af815d325b4edd8024391eeebd7fff2d8c99ce88480bdd85ad863890d27c8b6ff311bedf1f,
      0x7b9dc90fb54c7babe8a059987fa3c05ab3187faeb41926de7f72eacd153091819388de98803ff36dec47,
      0x824eceb9c2d27fdc14c097627fcd9e60d3408218e5478ea982160b68378c7f873159e76a8203cba81426,
      0x858b817e87cd726ccf78392d80d494de17267e40c2cca17e7ff3dcef90ac80178580fe9a80229335f69f,
      0x7ea072110dcd7e606141bfe2849d8bdafa90800b8b386fa57fde33412590805240f54f607e6aaf3dfe54,
      0x808c894dbf2d81994c8cd86465d88bad0c2b7eb77d78c3b377d468d410b17c791e2b9a347f15e0e7b518,
      0x80383d394f0080bc5e067cb28029f7362fc980908d5c738b80b509c5e9f280029f8f392f7fd9e47068b2,
      0x81179e3508597e4cb68bac64761d9f89446453bb80428d077c7897bae3e4812c8301e7938508119cbb49,
      0x80e82f03a5c184c71c8178028122bd4dc7ff8849c0df9cd8843a2bdc54ed8984616faa5a824ea0dc19cf,
      0x7f40e7d7ec047fee0341833a7ff351905fc78011ea08c9db4f3706001bf4646733a2b3987b77f0e85aef,
      0x7cd4c2c8cb6b7fd9d376913a81fcd25c787881af4367be727ce0e8fc682a7f7955815ef07fb75869a7fb,
      0x800d8eb2cdcb7ff5dc6468d080008597d952800a8dda752880006100b0614cdaf037bc6083e321cc5b00,
      0x805621ff8a807b9da477fd5480a0d0d43e6e8055141127697f5e14e324d27f6c751872d180f0a5d4f712,
      0x60f86772239db48e5130f0447ffaad67a0b1800b31579f12800be29f1b378001e27d698f4e6ce17c0757,
      0x41a6bff5cb697d607f1c9b4985fe92de90f583ffbb5655fa8b355fec946d830d294a64cd60ecc157f742,
      0x7cde1c667938850cf4d8f96787722838aa8178e007bf72578055641aa267807b564a4a3480d3f5ef55eb,
      0x8005e29316e77d6c3a4e01e88943a0fc1e2a805c458669db7f26952574f4627110ef00e66de9252e0ae0,
      0x82459b4fdc8b7e2d60d7de077fed864fc1d4812bcb20472280fed772616b7e1fcbab0647800fb755c005,
      0x808def10b9688000521f0f447f27137b68d9805c0c840c6780043a7027f38000f85c490d619e526326c5,
      0x628e50e9cc4a8032d5f8cc447d6555d13ed780618d1acf3b80291fb27f577f9dbede6df27fa8b6b6c071,
      0x0000000000000000000000000000000000007f7af091bde57ff94c49489a80704cd853ba80014d638fb4]
  | 4 => words [
      0x81e77aa52ac67de4747f7b3e80433a13a03f7da5037e578b741cebfd8db576c41b5a3cfa9b012214db3d,
      0x85e5a9e4172887ce65329146809210799196805266d1a51280ae7e79281463be37c316c77f934d56b7b4,
      0x7be473b3aad18039e7b020b8804ecfbbe8ad7c6273729d487d4f818476c57edd43986ecb8027f68f1b15,
      0x7f540105730c94b6367bb5d180192891713983d8158d3fda80314688d9f57ff43a5586e8800f961706fd,
      0x8231e2c03d3d82054679b790797e2949a2e87fff795b9fc8802fb2a42a5b7f79fab32641818cc34d478e,
      0x7f111f1db6df7dc4a259e720a790941e463b8245ee70eb488c76d574d048857fa76271e97fcae3d345c5,
      0x800aca91b7077f292bf408db7fd5ef69d3707f6b8bce7ef77ee61b427aa17ffa8039f795803835324bcd,
      0x7e396bd8e59482cfbaa7350f904aab04d8f5c5b1e6861bc8856e5982d7ab7f585ceed48977d2aa1ae567,
      0x7e940eaae36a784f398c9c667e35110a807e760051c118537ee958fa3fbe7847bc47668b7cb4ddff9fa5,
      0x810cb3ff3aae80195ff5803d8010844b33e17fe8afc59a96ce8bc4333a9bac21f197790587424cd0673f,
      0x85096d59bdfd803b84ca25d57ccc8584620d7d51838d00f68508084eea3480c037cf7353806c6651af0a,
      0x7feafd1a2de18014a8039dd18000dcd747bd7feefbebf9217ffe80f4025ed233b8e9cc8b79c9b68a8747,
      0x7f74b9a79ef787055280f9f17f07ca12f9b27f78daf1c1f6810dfe31134180e9c0df5d467e7eb1b5427f,
      0xb1e7d1ecfcab2b865838a1f9800aea4fb6d47fef5638a24d7ff21ad27db77ffc3207da49cfad0d3703b6,
      0xe43b500e8896844296340a86764c49691fb67924ecf02f766eb7c44254837b241978fcceb1f1961917d6,
      0x85099dc2877c77e46bb1807f74099b1318c08b743442c1a37f7ed1a870897f1199e7620e7eae4c335cce,
      0x7fddcc1ec5b18421a4883445711c0b51b7437f6bf6f4398c815d046bc016af7e231732149d1791e1bd27,
      0x7c592033b82182ee4a6f6d4e801dd8a99afa7e2013d1dfaf7e6600e0a1f983041f3ac690801015c844ad,
      0x7f1b72c81c338009cea62261815116b6e6ff7f63a94e073d7ff8b213e4347ffe6d30f02ab0d3dd1a7c2b,
      0xaf5222bf10a97fae4bd18d76842fc4b0d9647f628444a4c57fbdaffb8476809bac43b51f808cb0f8139b,
      0x00000000000000000000000000000000000080c81471b64180194338e8607f54c8b822db7ffe81852b6c]
  | 5 => words [
      0x7ed34e6330668150722a42527f6e9369149681de91679f1f850769d8aea184e22c326e326d78ab42cec9,
      0x7c1a2badfcd479e13490d686802081a4f4837fce8ee034cb7fcae0516fdb91b424ed115d8044a8731fe6,
      0x82ad33b561027fd88bb3a07e7fd1b71f7f008261a09ba619816343c8ce207feff22700dd7d9c0e03f595,
      0x7b6c4911851c729eadefdd277f02184e8fc97cc182dccce08050ccf1ae907fef0ba6aef47ffc840e84ae,
      0x7e7e295e650e7ef41b0cb4dd83e312a8e06e7ff66b790c5b7fe1bb720b9a80645a0c446f7f7d1f25fce3,
      0x80ac7287e326815d5826b797662979a5bd897e5e8bf7346277dec5add77a7c51c19f04828122fb14e8dd,
      0x7fbd103197528069dc98b63a8008d45672a2803060d1ac6a80b2376817098000167523547fde9be783eb,
      0x8110ea8d338e7e3ebb587a87761872240bbb550a9dc725d77cb31c3451e37ffc3da2c3ce84dba33426e2,
      0x80e08a7ed9a284cb9510eaa8811707021e4082088e9b68727cf46225c9c57d82a7c76ba581b00400ace4,
      0x7f879cba8e127ff2c77321597ff96463e5358009587a6db54efdc1c02e6a64bf9a7713f57b8039c918c5,
      0x7ce1def224b07fdb6e660c08820019f3bc3581a7587050b47cdc275287797fa49ba9121a7fcd36e6dd60,
      0x800abaa89e897ff30b9c7ebd7ffee9e1e3cd80098343731980012fe6b4cd4cd9ceba425483dabffccf6a,
      0x80572904372f7ba5338dccee8094c53326f2805427c1276c7f51abecc53a7f708280655580ee4568795e,
      0x60ee96d9f2fcb48edfa8bedb7ff9fb54531980078ad5c9a380045296db02800287e832cf4e6c2172d2e3,
      0x419a222f15177d52d5206a5e8613498972f58481fa683fe18a5b0009664a8300083e961460e8ae8ccfef,
      0x7cdd08854ff48509fc99c7678770d287bf3c78df012c0e78803caa4aad7c809300a1baf980ad45af34ff,
      0x8024ada1a3707d6f983bb1ab8944236afdc6805bf33e48d87f2715b52a3b6274cec69ea66de2c491373f,
      0x8245cad62d407e2ced31610f7fed554ef4c78129718ae6c680ff6059a1d17e1f576c8b277fdc445050eb,
      0x808e7c68070f7ff37983f9267f356f8a391d806681813fed8004dc9388dd8000fce9a886619e4ad13905,
      0x628e50a596728032d70dcda67d64e89ca19080626d9574ca802966036fbb7fa08733b6597fa8342b494b,
      0x0000000000000000000000000000000000007f8c126ef8e77fe7439d68b68064c4bfae6880008e96015f]
  | 6 => words [
      0x8042df1277e97faa3b25d429802f51565733809011e0fac97fddc69376707f4fce78c5d0850130ef812a,
      0x813396cf844681fe830bb8537f9a0896aabf801b56daecfc7ffad208214f7bfc14b7ff8e7ff2d4991ea3,
      0x7f656637514d800baabbe4f280092abac20e7f688aa5bd1e7fb8c03b15728104f5f994748157733d53b8,
      0x8285614bb373839d622266058086f8b7a37a811b4d86c95f7fa54db5bcee80147e922ddb7ffbdb06ab11,
      0x80702fc32f57803ac5c2cc247f0c7ecf57678004e74cef9080084569412d7fdea178ba2880098b63caaf,
      0x7fce67edad407fab0e13211886d16dc597308077d284a0fa822db748ba5181050c7b734a7f6f9cd2da78,
      0x801cc0c4db5f7feea50024f680020a5a282b800000911dd77fd2d1f98a178001be1744a3800772f50024,
      0x7fc74a8d655080638fd51c6682162ffbe06c89cb03d2f5ae80c056dfd136800400bfab4c7f045b3b9ab4,
      0x7fcd41201eeb7ee79cf2a83e7fc2933d1e8580ee08ae9fa28192c76c168682c27657799f7fb9a01a765d,
      0x800448913ea780022d26e111800052abb5c47fff712615aa8b2e9a6a1f76862146a0aed8810436a1d21b,
      0x80b556573a6a80085d8f656b7f8aa57e9bd87fa0e892cb6780b77b1ac0af8005e4e121bd800351455d1c,
      0x7fff02c753ac8002700315ad8000a54736497ffe7d92d0c67fffbb42649b8b9fec2e76ae7f1fd2c8a41d,
      0x7fec125f55b380fc9161f2e57fdf79e743ef7fec7bc9cfe080299a4c5de58020103f07d97fca774c1a87,
      0x8710ba7f00ac740f84fdbe5780009cf632007fffa445f2c98000a9f190387fff70635c2e8b449c15d6f7,
      0x8e31a546f474809d4100cd277e9c532eb5977eebc02d94a97dbb158b1fea7f52c9f3e80787122317454b,
      0x80b69d69d56d7edb289e69d17e4f3ccc868c819ee363d3b27ffd9d80af327fe4b5ea974b7fed661ed544,
      0x7ff42a30e2288094cce8e0bd7de4d1db15a47feb2385ad6180313de9679f86b67b6eb890841ea41f5cf2,
      0x7f7bc0dd26ba806a3453553c800443a282947fbcaa8e7f3b7fc5e62e70ff806d4acb85a4800df7ba000e,
      0x7fdf8dd89e4d80044e73a129802c67d344147fe783d17d127ffed2b78a3f7fffc600a61f86e7aa09c26c,
      0x86b11c3f35627ff471e905788097a8ff78ca7fe987c4758d7ff68f5ebfa7801561c7a59a801402fa5fcb,
      0x0000000000000000000000000000000000008018668200ba8007abccd8eb7fea68916b267ffff546b897]
  | 7 => words [
      0x7ffbd14c91078007a226ffbd7ffde723206d7fbdbe9ac9e87fe70801b5567ffcdcca180f7f938022486d,
      0x7fde3dcd5d977fcaa587c0948014b01b63607ffae4ba041b800151e5ab1c8041f992da5e80004f362097,
      0x8008f7bde1947ffeb9e8514a7fff969e3fb3800bf933274a8005807dccea7fbbe842632e7fd377ff503b,
      0x7f9c6627491e7fa81b04c00b7fed8d6671ef7fdffa10bdfe8010c1b936a27ffbb6747dd580003c415f6b,
      0x7ff3eac20a3e7ffaf7e6d42780149bf395a87fff4560567a7fff2564b0a1800449eea6548001f1bee0c6,
      0x8005270a27ba800758d361ef7f596e4683ed7ff13fb6d23c7fcaa2d581697fe41a2953a080147e7be421,
      0x7ffcfab648cd80022070eb927fff0a85c8227ffed189014b80038dee1ae07fff8445b2947fff8527a307,
      0x80032f234ddf7ff9d2962a517fe1644911527f58073387287ff2cb532ddb800108c8a1b8800d3d6519aa,
      0x80034398a1db8012b59aeb628003d636a82b7fd267d124e27fd5fe51b2c17fa47ceb421280022a8939d8,
      0x800291da78e37fffe7c3c91b8000159202827fffe8597f017f423e3737607f99e84ebe5a7fef084ece54,
      0x7ff3fc8203b57fff6d7412208007e65adf2180061f5235867ff3ca57035480019f71f3c38000ae53ee21,
      0x7fffccce3fc27ffff611c04a7fffe2406a077ffffc2256528000035ed40e7f3bcbe82911800ecfc028ec,
      0x800152d063067fef680d31df80020bcd220d80015910da8a7ffcfe5430747ffdf42924b380036efa6431,
      0x7f88a3bd7e6780c936117903800023770f1b7fffd33cb4957fffc48171c9800008d391417f41cc23e451,
      0x7f0fff23f1af7ff5841a69f380179c6b731b801335a741818024e040733b800b437589ae7f8887d20cf4,
      0x7ff3f38dd726801349354603801c86172ad17fe4a31577f17ffedb1530e38000fa48cbb37ffecec59b3a,
      0x800102d4dca97ff636d66c1b80238dddab9980015f80bf627ffcc1cde21a7f8eb8b564647fba6a5a5c07,
      0x8008b890175f7ff8fe7f23e67fffb7a82c1280046c0700fe8003d5b792dd7ff8ca5f92457ffeb18dc80d,
      0x800224b7ada47fff9eabc5007ffd2e04155e8001b15814a8800015146327800003dbad847f8b73534c51,
      0x7f8f0c3395c78000c30c07b57ff5ff4ab39980017cf332c780009fdd75ce7ffe9c6db8a17ffead3e3d34,
      0x0000000000000000000000000000000000007ffe8500e2db7fff5beda01a80015653d4677fffff47081e]
  | _ => 0

private def facX8 : ℕ → ℕ
  | 8 => words [
      0x80000875cfd67fffe5c8e4947ffff98f20e38001a1b1e53e80008e77e0028000404d93d0800134a3828d,
      0x80008ad05a978000b3efd2327fff9d83cc3c80001b3fddfe7ffffdc802417fff767077a5800001ed82a5,
      0x7fffec60b7d880000518b43c800000a6cc907fffdca50bb97fffe9ebe7268001a065f97a8000a3656c5b,
      0x800231f9d24d800165e5b34d80003103d34380004b4e130d7fffb25b7d5c800016c9792a8000025c5a57,
      0x80003d1e01f6800016a1ed7e7fff8d4010f1800002f58e9380000758c5b97fffe94f26cb7fffe1341bb9,
      0x7fffe5e109f47fffd204c7088003459603cd80000afa1ab08000f310336880005d5098757fff9e650d53,
      0x80000d8e004f8000075cdacb800000227481800006342d147fffefad2b9f800003f75965800001f377d4,
      0x7ffffaee064880000b8b0b5980003395afc68001713dfd76800020ced2d37ffff459232e7ffff0d95ded,
      0x7ffff9bb63797fffd6a48c4f7ffff93acf658000ac657c5d80007b30be078001311e1e08800005e659c7,
      0x7ffff0ce5fee800000df102d7fffff8cbb0080000075afbf800197b4b05f8000d649cab980002249ba37,
      0x80001a0c60fd8000016cbc317fffed5923aa7ffff464de0380001b48ae377ffff3b084de7ffffcac3e3f,
      0x800002ed83b17ffffe44e7d38000003d59d58000014b77048000000077ad8001a27766dd7fffe03b9028,
      0x7ffffd2407c48000233850037ffffc0482f97ffffc373123800008b50eea80000383d48f7ffff9580325,
      0x8000fe30f7c57ffe55f1bbc57ffffd2f5b9880000228cd1680000175b6ed7fffffd7441a800195ceb1d6,
      0x8002036b3330800016b9bcac7fffcd164e9b7fffd48ee2637fffb49254937fffe8e202028000ff76094a,
      0x800019b88f9d7fffd6e770f27fffc32bab2580003a6404a380000538cd7a80000154196d80000aa61afc,
      0x7ffffd59d2c0800014d291c47fffb42499eb7ffffd13713a800006e907858000f199d84b8000948c8aef,
      0x7fffed64708a80000ef3fd338000009b1d7b7ffff69a9fc07ffff7cf7b6180000f6331e88000039c02cf,
      0x7ffffb6b24bb80000104334c800005c979777ffffc38be5e7fffffd070417ffffff7b2548000f8a3b18a,
      0x8000f0f70a827ffffe5fe1e88000155896f67ffffccfb7f67ffffea9d4a0800002eb2a98800002d4c49a,
      0x000000000000000000000000000000000000800002e26c17800001a7d0107ffffd54e345800000049759]
  | _ => 0

private def facX (k : ℕ) : Table := rectangle 48 12 <|
  if k < 8 then facX0 k else
  facX8 k

private def facY0 : ℕ → ℕ
  | 0 => words [
      0x80009af326a87fff37dfe7a07fffee7dee2b8000c186a8357ffbd4f1e7a17ffcb293d8ae80080ffac668,
      0x800725b101658003285e835180000e515c34800048fa24eb8000468abfa17ff6fd6d6b8f7fffe20bf489,
      0x80005b29519780002754ea5b800018a750a77fff640036097ffca541dfcb800edf75c73a7ff92cd114b4,
      0x7feac260d158800ddd3a4e657ffb58ee84aa7fffad804fd47ffd04d9526a7fffc892f0b37ffe364226fa,
      0x8001087621708002c5ed397f7ffaea8e00487fffd4f4644c8000237e60ca7fff7da6e77680039b8d5f93,
      0x7fffd1accb147ffd4713cfd4801e5aa93bbc7ffe14fc58198009527dbf668003a91d190e80045727be8c,
      0x7fff8820c98e7ffd4e2545367fffc8accba87ffe6b67f1d18000604da782800016de2ddb8000190b1bdf,
      0x7fff8e90e4e98000bc767fb28003c6e14d0e8018a9d6700580020386d4697ffdd769bc3f7ffdfcbe69d9,
      0x7fff7601553e7ffd942776d07fff68bb85e47ffdebfeaf667ff9c9d8d1417ffafa63ea627ffeac2ff8c2,
      0x80008086de5880000e6f60c280000642f1967ffff7b28cd38018f9536c56800e0e0d817a80025f58815c,
      0x8001bb3a96f980001448aa477ffefbf725f77fff1a6b36d58001934cc1e7800054a170ee800032b6113a,
      0x800004b8b8a87ffff7a1a3b880000414a5527ffffbc345b98000018882be801a26727ebd7ffdf110a0ca,
      0x7fffd4c86ab780024656ea817fffa143ce717fffd4827ff18000443eb0be800051fc96717fff849fff63,
      0x800fc772614c7fe52018f70e7ffff50ddd4c7ffffb7423b57fffef939a2f8000018896bf80195abb80ae,
      0x801fe04f945680014ac27d6c7ffd01b656297ffe71f9808a7ff971a7aa6c7ffe60c6597b800ff4e3ab8b,
      0x80019977d0fb7ffd68c4d7dd7ffc302b4e198003a448a5e27fff9daa4f53800021df33d47fff832d942f,
      0x800010ad854b8001539e5c1f7ffb4343cd187fffd09940ec80006f870fb1800f20cabd0180093c8d32db,
      0x7ffed6a2309c8000ee61ff8080000953d9c37fff652819107fff7dfe4d968000f55427527fffd71113ed,
      0x7fffb7c166407ffff79f640a8000782292577fffd79a95137ffffe3e02977fffff83e082800f8a2c9388,
      0x800f0f70254f7fffe60031d9800154b7f8527fffceaa11227fffeb24294480003408f9b280002c51e456,
      0x00000000000000000000000000000000000080004f0333d07ffff7e5d9937fffbf2fd7867ffffedb7bc7]
  | 1 => words [
      0x7feacbe4c0ec801a6a9c73128003bf41b7f47fee7f62972f809596398d8d807806db94577ee73e00460a,
      0x7f6e28bf53927fad4aec7eca7ffb40cc8e6a7ff73df599887ff4ba5b491d81391e0729ee80042fc4e392,
      0x801339d9bfac7ffca35498c07ffc8817b6f7801d77a0b8088044537c598c7f4a8f89bbe780850d6ce973,
      0x8142d9e7af477ec37ff189af804f0f305ddf7ff1fde77b098022b105248a80058c2fe74d80196b884c62,
      0x7fe3e049a2b37fca4eb0c219806a2bdea19380023e2f31327ffd7b3a21b6800b28be226f7fc2257e5107,
      0x8007516fb0dd802f27b886547d9aa4fe6c058007d12944927f3f09a300e07fb01637a4a97fbee5a07ad8,
      0x800ade55368b8026df161ff38004e7eb51148018ad0f1e298003077745ca7fff634ed40c7ffd38652d6e,
      0x8011aa415e017fe3ff7cbb137f64b5293bd57cc164ea3dcd7fbb9a78e1b98032bb0b1300804f93ad4830,
      0x801135c747df8055104267988014a220821980830c97d0ef80a3e8e8550480cfd5f76fbe802dc10ad0db,
      0x7feffeb264db7ffe93a2fc477fff09aae9cf8001537f6abc7c9747bc6d9e7e114ee814eb7fae3bf56a18,
      0x7fc57ff48b7e7ffd4b2958d6802372e8bdaa801e96d3cb997fc879e162d67ff4af7b43bc7ffa6c439c0b,
      0x8000c1c2850980000751e5da8000287b80978000cf078ce57fffec4917a47c6c8d43515f8046aa567e0a,
      0x8005f674f1677fb1018be52d800c0bc9ca458005e56ab6b87ff56c3adc9d7ff551df50e68010d89ebdb7,
      0x7dd5ad0aaa2783ac7e57f59880000bd03ec08000bc5092d88001445cabf1800006a20d947c888da8b92b,
      0x7ba44acce94a7fd1f7c1fd418069eb4fe6fb803e87f8faee80d80f01e12d803794c4405a7dd27d5b5da3,
      0x7fc7faf90460805a92817b0080855e21d43c7f8080e2fe048007fcf17f1e800245eeb760800e691925d5,
      0x7ffecbe8676f7fd1af7c91c580a5d24a79118006782b9db97ff0c5079d1b7deea5c5da407ebc7f9c73b1,
      0x8028a97cc0007fdf648ee0607ffeb7d299348015167bc51b8011cb04d2347fde716e1e2b8003cc23d1ea,
      0x8009e5802bcd8000b238d9f37ff013ce90ff8005e3777a9680004330f3dd800011210d877de01ba411de,
      0x7df0e3a883af80038e02dec57fd167078bbf8006c698fb118002dc83c3037ff8fbadfda07ff9ec3d44f0,
      0x0000000000000000000000000000000000007ff5cbea005780007a2733bb8008753d2cf68000215230d8]
  | 2 => words [
      0x80a575c3dba17f3be12750777fe235ea5b098047513b31247b614b9424607c77fa361b7088a83965214c,
      0x82c6b6a81ca482525560631e802d9f3c541f8034009072ed80530dc0c6b9767f8b8b57bf7fde4ea558ab,
      0x7eec89b242ca8014b538a5ed801ac27d44517eeb60d4e3897eaa55eefc92811d9302a4887e19b37d24a4,
      0x7b62ce74170887772b2074bb7eebc200fb9a80da3c3873fd7fd5f52623627feb797d32267fca4dfcc924,
      0x80b67f9b3ee8810f3a5501527da49fabc8777ff967c0911c800cc737a7357fc58bcc792d811617e37b56,
      0x7fc141f124ba7ef8b0ea638d8ebee8ffdbd680506e75994e847e6fbc397181f9029d48df80e1f9a952e0,
      0x7fcf22638d0d7f3ab124e4c57fea94427fe67f8b3b8af74e7fd30d5e6c1880000ed65b6780132ab639b4,
      0x7f6abbec272f80e86d314383853b11b05d14987b51eacdf781f80d0a19d57f1bb1e528807d56de644867,
      0x7f804a3f6daa7d66ca6de02c7f606796c9f77b5b68c25bfd7cc53c7a46697a1113b17adf7eabe3dd1042,
      0x806e9e9f03fb80095533322680074d4911067ff5c26025e19a9854c864388f131707feac827b2e4ceb07,
      0x81bdde2e06a4801430f6e0467eebcc9d2c487f143a2f24c781b2cb1ffd7b804ee3d09c728028174cdc0c,
      0x7ff77dae5a778004b81046d07ffed0933c277ff90fdb58f07ffff62112509be572e019867ddf4e707ae9,
      0x7fd126071a618265178a5cc47fa6b093fedc7fd30adfe6c58056f41b6a5f80519d43151e7f7cdfc4fc0e,
      0x90ec0041d84063560d53698280039f6bbefc7ff99c9a89cf7ff911e1dd6c7fff212844ec9b0a56237cc2,
      0xa1ff82cfec9e816c132061077cbe5d09d0107de6a2b11ebe79bee3b19c187e54ba99957090f6891ef44b,
      0x81b53f40ac9e7d3e58984e3d7bf0188ec8bc83e2c0b205787fd013c8d1797fc94bd74fc87f8efa35e4d5,
      0x8000fd31c0da816855bbae347af2742882677fcda04fc1c38076a8e7e491901fedbdf21c89dd0d175193,
      0x7ec2c909a9fb80fe759675da800a0d25d7687f5c27e5a9277f7511840dd48105de25d4837ff06967c24b,
      0x7fb2a825b1187ffe12c2a334807847beb4ab7fcf37abf4a07ffdc7b060277fff7926c24490925daa61b4,
      0x900f76bcfd977fe4459e10c5816b93c0df8d7fcae8ead4167fe99b354fb08035f906aafe802f8a894c9a,
      0x000000000000000000000000000000000000804aea2020788001324c39de7fc12c40d30f7fff302206f0]
  | 3 => words [
      0x7e4fd5c2aba581e96190f9f080049553ec61810aa8db989c8b871ce9984c88a7390230d7689ddbfe4f04,
      0x7a923ba9298b7982bc2f8ba17f73330fd5e47fa899660b497f4a5504132a98ec22e730eb805d1a0293f2,
      0x835d121ab2a97fcc595065b97fbb2ca7478d831bd915620382a87b47ee4880aec3312d50816da3ea5dca,
      0x843f8dc462596e54ffc2318480f72dab78d57cc35c9494fd7fdb81cd5e0d80162bcf05af8008b6a13678,
      0x7e3bffc46b577df0126fa3438523bf70a9638000c7fe04407fe66995ebf78084a99d4d887e2d83923a76,
      0x80b2c214d73482353aaa53bd5d5a0d92020a7ea21fbcc87a757952efdec87b357fe4f7877f5bf5c81cf4,
      0x8026c80dd67c8182bcfdd420801b7359f8ec80c7d164a71680853cfa6d948003931265187fd2581bd272,
      0x8194749c7a7b7d8661c91c72719be32736b3417dd2c6cefb7b1611767bea810435f4b9038742c1981eb4,
      0x814453e0872b86d1a119a0be819c2f2257da8ac45753b2398386876c446b8ab4c631cb80832da3c0b755,
      0x7efd9142f48e7feaaf458f387fef70693b2b801751037cd23a4104ffdf0458a846aa487f79868667f87c,
      0x7b810daa31ae7fcc8b8d852e82d403e36267826488a6541b7b8a1c03c4c17f469c4b702e7f9b6706c045,
      0x801671ae654b7fed4d8b3df28000adccac4680128ff4be2780011cef3b1f36eeae29d91b8588535916c8,
      0x807b7cd1b4fc79c052b0318780e0466a86748074699168407f144b04ac597f2ce74aa6f981566659e36e,
      0x53a36952f856cb178437cbba7ff2f4b64d978010c6b58adb800dcbe53d0180030fc85b98392d84a7b6d1,
      0x26f082a0e8a07c3b9d66e9668897e539b38785e9165df4db8fac52c322ee8452f9516eb853980cd5b1d4,
      0x7b860f2fb0b88736051f64b78aa29adae8b275d1f66f243e8075a847d83c80c6c081d964813170469bed,
      0x801367a0777b7c52abb20aa38d3c39220d3c8083b3a6424a7ec99544433f55c76e4702c56626372e563d,
      0x833eeed8ea2c7d653c78ebfb7fe589cd14cf81ab6fe67a0f816c401a8fe17d51d4de0192800413af6aa2,
      0x80caf5b712517ffbded069577ecf3cb5970580873ba95afa8006443f24d48001646d2f07549905473de8,
      0x55efe135a2e680489fc65b297c47782a6abe808bac08f575803ad8ae30577f74a15c36ed7f831f8a1f39,
      0x0000000000000000000000000000000000007f48085612117feffc2b4e9d809c4f756124800198203f07]
  | 4 => words [
      0x81ad51a87b967e22f4e4c82a8087c56f11427d2063e13a2c76b04b0b1fbd7841383e7165990fe4b60ef8,
      0x8519eca3ffe687ba0d2f7729804bcd2e0c1d803aad62e11d807773a036a666eb6895a6857f9e6e32753a,
      0x7c66319c4805803607db909b8041bd3d738c7cb34cc1bd0b7dd272833d567f00b6e7db2081907f5b4c37,
      0x82cbeb2b3ea9917d7e2af36c808f130391f0846f3f68ad207fe3296316f6800246ad5a23800bfc387b22,
      0x81d8ed69466081a27d9b85347b651e351ec6800dd3528df580166134368d7f730a653830811920e9f717,
      0x7f30adb771667dffe3994d7ba26b20c6c8b882029a46ff078a6a332a75f48502766a1d1e7f2d6c31cab5,
      0x802e370806df7eb1ccf4b1528005eacf89747f87ab5824aa7f6e63cf78567ffe63ff0d56802ab8e608c9,
      0x7e703c4d446c8283fb68e9558e683fc6074cbd8fe67774af84c08096881b7fd7bc5e874078d7da92078b,
      0x7ebfe40fefc9792b98be902e7e6b8d39facf79b9bf31561e81acb93554b97de69f648bec7d4249712a02,
      0x80d4b809fdaa8011f6968326800c3bb3d7557feedb241c44c5e7d4fb704ba717f6d6c5848673f0c3f7cd,
      0x8475cbd0ca758032c24aad5d7d2a51e3bb087d9f9fa57024847883da41dc809e15fa72f5805661092ff4,
      0x7feb880cfbe68014ca6fc5468000a79689867fedf409bacd7ffe55d23287c9121e231db27a7d56fd04f6,
      0x7f83ca0c79e2863a8e46f6a77f28066039d27f8c1a11a8cf80f31da83b4280d106633faa7eab43e52669,
      0xac630df4379334e64a010eaa800d68d1b5f17ff16f95f3827ff6eb2fc9527ffcb2b99b6cc6d2fef8218d,
      0xd9175143e9b183cdff47c9bf7759844c332a79bb11988c7b70ee0cc8a2137bb645bdc7f0ac6a728e7e8d,
      0x847ab5deda7978cc19e92cb6755e5935bf5a8a2ec51eb5617f98bd0193077f287721c3fa7ee616831af3,
      0x7fd6999e48b583aaeca42ead72c369b3530c7f7c871f8c2681360ee75fd7aa35e58cb12099de56f88a11,
      0x7cc0ef34dc2e829b162291db801a99337da87e563dcd5d0e7e935e1bafd682ae7e2a0d3d8020ac2fe4ba,
      0x7f34a553b638800d4e30a67681268188f8ca7f714c3412827ff947f0ba857ffe98526835ab670020fe34,
      0xaa101efb15d97fb75f73c86d83b8d5d697e27f73b39f6fb77fc4f517ff62808961d4955c807d3db4ecbe,
      0x00000000000000000000000000000000000080abbae75612801ce574082b7f6bed2e82aa7ffef0296fc7]
  | 5 => words [
      0x7f5e9786649d80bf08fac0de7f9888ce26e78058ce167fa481beaddbf0f1824366bac3ef750ddccd2fe1,
      0x7da88827b3947c0563698c038069272081867fdb2baef4767ff755c7abec899a7f06b28c80235562e927,
      0x8164ca1dc7347fe7acebc59e7fe9701154258158f3639f8780b24b9ed7807f34c19e1e3f7de0355ddb1e,
      0x7c131660eb4078b1066a06db7f19c16bafd17d9369a6358f80786eca886e7fe7cc13bb998004c23aaa0e,
      0x7f2d3055e43b7f747b3c931581b2506c11e17ff4c5d147017ff7bb956b3e8043f71465547fc40086a789,
      0x8061d7a080f180c46a21b9f07196c1518e937ef1ad36683a7ba328a5191d7dc5d4b99bb180ea3552e3a4,
      0x7fcfb6065b7a807fd967b44e7fedf410ce12801232dc2712803a1ee89a907ffd8cab97fb7ff0adfde26c,
      0x808f949e88b47f0c8d978e7a7ac2a3e423c76892c12b885b7e345aa3687d7fec05ec88f782883263b30d,
      0x8079ee64f8b1829d762172848096bba6c65d7f915d7e176b7d491b905ebe7c2929e7dc6c80d323c41af4,
      0x7fd4f33acf907ffb1a3543dc7ffdbbd891c280033beb3ff26538584260617134e2d7be507d8bf1349b37,
      0x7e4d42bdb5cf7fecaf7637b181161a4f41c080e69faffb437e49eb329a0e7fdaecd190a27fed2badf60d,
      0x8005fe0cddf47ff847a4923b7fff2d491ff0800643cfc6848000b4db416e6419964230cc8219cf1a11d7,
      0x802fb417dbec7da10593f6d4804f7bb721bd802c5eeac9077f9ff27f64fd7fb0e3a3efde808105b85d34,
      0x6f0aaa3f259d9cabc60b8f927ffb7a31c5ad80038ca0caf080008b34ffcc800129d7523164f50cecf150,
      0x5df6c01603417e888aa1391d8352bd6850bc828611520174858bed8ebece819f996c936e6f081d11d017,
      0x7e49df071a5982bf396288db840ecfe076c67c1c68784bba8014f4e2a36c804aaca5dde08049da9f34f4,
      0x80183494550a7e9a6b7b276c850df68f4bd280321c5df4af7f89c047de4d6fe321f277af761dbb228cea,
      0x813d5dd8980d7f012bca0ca17ff5cac23b0280a1ebe5f0bc808b5e7ef8517ef9c2be52627fe57e4dfa13,
      0x804dcb7ed4427ff76a8fed9c7f9377f052d480395697929f8002bcf834f680008a92ba656f6d9c240a51,
      0x6ff0890b3372801bbb4493457e9412e5887f8035cebf564880169e52bad17fcc4dcabecb7fd00aa78075,
      0x0000000000000000000000000000000000007fc31a4f0fd07ff00c6cf7ad803564653150800033c16d57]
  | 6 => words [
      0x8013e04fa1c57fe204e86965800e3083ffc4809027cd6947802bc277e07a7fe679a05b3d81bd7524a7ef,
      0x807496a7e73280c71cac6a3d7fc56cd7916a800de9edd3a27ffbbe19b49d7eca120cfe107ffd06de4f39,
      0x7fd66e80a508800498cc37a3800225bdb3617fcdba9e111e7fe9d14e96ae80a6b8c9c6b98096bdafd189,
      0x8123b72a803981348f2565a38044457a5a3b8084549dd0517fcdb985bafb800bcea4486f7ffe5f522f0d,
      0x802616d2e0508013247894e17fc61b0b24448002d5aac20e800115d939937ff1d6d1c67d80020deeb73d,
      0x7fee8a47fd9e7fe508352b2f824c251068ec803e3cc621c980b5fba6841d8069d00fea827fbffd755deb,
      0x800a1ac75bcf7fe9de4a31c8800666ee82198002769e41c07ff834e7272a8001461522228001bad4677a,
      0x7fefb04f9521801dfc60413a809ab27e9bd6830826096fa4803c07109d988000c48dcdf17fb8e533919a,
      0x7ff07eda95d27fa996b286257fed51bfccf9808b5d18c734809ffc22fd2f813e0208f77a7fee367d238f,
      0x7ffb9693d53780003e86399f7fffdc832571800023b45f748372fb7a9e1681dfcf74fce380500936de64,
      0x8037d611f5d080028217cc3d7fdc195b71e57fe2bd28e52d80385ec3b2d17ffe3cce92107ffef998d7f6,
      0x7fffd53cd5a68000d233b0e880005aecca237fff612315d67fffeaee46278393acf81e8e7fbafdd74980,
      0x7ff9d813a12c804d90dddd9a7ff6364b8f177ffa4145392b800cf0bb622e800a0db5b0cb7fefbd22e14f,
      0x822d28c4a0ad7c5392608e95800053e7a06d80000d195df0800091ac01187fffe4dad542837796e24a24,
      0x845e290cf4878030a008b7c97f9241133e2b7fa8bf3003237f50895a3c477fcb5282e056822d56e0c05f,
      0x803835420a007fa5f2678dbe7f7add9aa3aa807fad04a63e800236a187eb7ff934151e097fff3a4fc634,
      0x7ffbd1ef7542802db9d39c7c7f5a16e7f6387ff99636ec87800f247e97588210b2c5aedf81449dcf8657,
      0x7fd74e3445958020afa91540800150be8c6f7feb52b03f367fee1d0c097a8021a2e469ee8005327c756d,
      0x7ff601ca139a80018cb581a4800d698690697ff8488738617fffa07683407fffee1335ec821fe5aeba9c,
      0x820f1c6369167ffc71ccb3c9802eac0ff95f7ff9122867187ffd1731388f800687c95d8c80062a954b6b,
      0x0000000000000000000000000000000000008007355392e28002acf50e447ff98edc9d98800000093df8]
  | 7 => words [
      0x7fff7c0d59d8800144e4fd167fffedcbd7207ff03a52ae797ffa644361ca7ffdf70ad6d17fef07b97861,
      0x7ffa1196420f7ff69f6941378004429e214a7ffef08eca408000314216dc800856293f707ffff74df69a,
      0x8000c44285637fffc260c6537ffffc6cc2688001d85c127f8000e8243f647ff09c8539187ff7fb75648a,
      0x7feb7a0ce4fd7ff275611d3c7ffbaf8423487ff8e5f0605e80038ded885c7fff0c8107a47ffff55d93f4,
      0x7ffe0597d8ea7fff29e279998001e03029e47fffcfae33107ffff693c8728000df3dc0e380006a2b6361,
      0x8000f6d87c0180012e75fd967fe2dd05745c7ffbaa1f428f7ff756d3ec427ff9cd89dc2d80041b928678,
      0x7fff8dcc886d8001c210ee507fff5d70e5cb7fff9f6ea75580000870191a7fffdb3ad69c7ffffa6ce97d,
      0x800060fd0f887fff354b32fb7ffc50bad0807fe95387df007ffe2143613b8000337ad79680018200e7a0,
      0x80006da741cf800281a36e5d8000814ed6147ff7ac7963d37ff950ed68f87ff074575fc8800028ea448e,
      0x80009e6fd0f880000144a9dd8000053e7e267ffff9eef2687fe69d49054c7ff27fb8914c7ffdbe153d37,
      0x7ffe64b942cf7fffed376c6780010b2656118000d1724e3d7ffe6077166d8000669d954a80002dfc576e,
      0x7ffff5b0dbc97ffffec317f47ffff98563f88000013dcb1f80000065cd8e7fe5d6e5876d8001fa7d041c,
      0x80002d6dd4d77ffdcae8baa28000441f09608000291782aa7fff97ae46467fffb755e350800071c49b4c,
      0x7ff00cfe3039801ad08d7c83800004ea72317ffff76429797ffff3bd69a27fffffee17ff7fe6a38ea480,
      0x7fdffe2728d57ffe9813928d8003285454e98002a26ab9848004d1d2b2bd80017321f9f97ff00cee62cb,
      0x7ffe649a4d2a800291ea27c98003cd70ff077ffc59e1494e7fffb91ca1a480000dbe78f77fff9eb006a1,
      0x80002672ce0a7ffeb268ac458004bda5b39380002ed371df7fff915f172c7ff0e5e800127ff6b8081510,
      0x800129b2e3a67fff10cef6ad7ffff6546c6a800096a2f101800082f6c8597fff09dbbec17fffccd407f1,
      0x8000493ba1747ffff161509e7fffa19257d880003b1dca2b800002e440538000008445c17ff075c5df2b,
      0x7ff0f08f609580001a01be0c7ffeaa848779800032e7cc3880001559b8317fffd0f240197fffd2c467cf,
      0x0000000000000000000000000000000000007fffcfa86a247fffe7d156fd80002c2b49567fffffcef06e]
  | _ => 0

private def facY (k : ℕ) : Table := rectangle 48 12 <|
  facY0 k

private def rem0 : ℕ → ℕ
  | 0 => words [
      0x404000c439faca14e8ed035d4a9960007fff8588012ba91774508fc000c439a8f44459c1bd3e2fb22000,
      0x01af64e8c000c439eb26d4b807494f497c500080002873519bf601b8cad940008001269d8f934b4264e1,
      0xd1ee45ab509652c000800060ccf6a26807aa242bc000800048df94f3cda94aa64c40007fff40463f8dc1,
      0xffda73c873d61d64a7eb3000800054114d31c00cfc6f01780080001535322abe81a56c761800c43b402b,
      0xc000800037fe4f901d85568640c000c439780d53be688d31b75e800080004916404f189df8de10a0007f,
      0x297d8730007fff983780266ac4216fbb0000800046f19980850aa114d2e0007fffe53b86322369d8b60e,
      0x9e2372499c30f800800000e562f9e2e866a39de000c439541a3251d119d8631158007fffdb2f1432fcea,
      0xf247a1fcdb89bf59ec80008000a7f5f984ba3b0047fb50007fff8455d4b0f962a2d646d0007fffd644fc,
      0x007fff970e17494d5497d091c800c4391b957041a7f2fdc82f08007fff3b6c4f665e90a16d6d38007fff,
      0xdf5b78007fff9aa0a7af7e50b9e7c790007fff999974b45e79dba877d000800000bd4ce07c04de76b340,
      0x1e497fc8099800800046bfe9ea5a2248e253c0007fffde62d8bd9d4492b777580080000d921a577fcb0e,
      0xbb7c9ec8d1035294f0007fffa7ca48cf868e9dccd7100080002e4b691a81882f9d87e000c43a66fa4034,
      0x800036c01ba59c70b79c33e00080009f3913ffca9c6d790728007ffffffc071f242c9bf11b30007fffff,
      0xde6000c4399d84d589e52ad52ef830008000fd0ffa8f789ebbf4dde00080006dc3759973c3254e7e7800,
      0x46669caccf007ffff02306b6834f55e3416a00800014e2767d6ea75a6ad65400800053570784306f631e,
      0x4965d4348016d0ac007fff4bb382df0c1078f5f204007fff836cae791423c34431f0007fffb8a97bbacf,
      0x395c7a86ee88ad6fd12c31af7fff696d67c9e85e10aefa7000800006773f38b2ee4c4ddaf4007fffb930,
      0xa800800019bd1aacb6c63bfd37ec007fffde7dbe84158a7962f7c0007ffff79d7cb838c9ce00dc1000c4,
      0x7d2e3100008000493625d91647417356a00080008abb4b07c698cfd2f6500080005b0870d07811b676dd,
      0xdd366199a261b12880004fb8ac6f0050752ec450008000760549150adc6467e290007fff718048b6f72c,
      0x555f19dd913b657f237000800020f76e19a12b6e8bd41000c4395dc5ab9e97df91a17de84080004add63,
      0x008000722780460501a463b4a00080006c1339831c9b2efcc818007fff6d724bbca3fe2b739e0c008000,
      0x51c0f000800078b8ee06388af3855f2000800063544f2a9d9f0387f9d000800076dd4ed923eefbfc01e0,
      0x25e3c72eecebe08000650fc7c58b7373ff460ea0800089d1f6f6950d77899ebdd47fff314b3851124c99,
      0x000000000000000000000000000000000000000000000000000000000000000000000000c43a203b1f3f]
  | 1 => words [
      0x962c00c438e85018b964a778a21d340080015e1f8b64ffbdf7a7c8d400c43aa7b1b8d6bd7ef64d3d8000,
      0x9016328d0800c439d973803fe942ca921fea007fff59dbee00b227c8477d84007ffb4e9118ab4c541a3e,
      0xe184057cbfc9d528007ffebd5dceb256e74ec5a39c007fff03c60f3335158631c974008002b2f5475865,
      0xffadd864e1f612bc2a6926007fff4aa3ca084f93101822e5007fff2942ec094a9b24587b4900c434ad6a,
      0xa0007ffe007749fc9369a58be4f400c43c2103fb3566e9ce7e4c04008000735195a18d329380b160007f,
      0x9d289dd8008002a03692a8180f13042678007fffbf28f858aae0900729a80080003a84f31e7b2a264ded,
      0xb031d9049a425f007ffffcd8b37fa95202358f0800c43cfcd1a897a4166d1996c500800145f0a21c6946,
      0xb5a21bcaacba33a8e9d0007ffd21199f7c5d665bac8ace00800105e51503a14fc3562c6a008002174131,
      0x008002a3b5f20462abf1d8905300c43f1e52034a0195bf84361700800613cda516585ee3d9a5f7008000,
      0xcec515008001a0d3af3540a94221428e00800297b25295cf7285dfa236007fff81ea09f4d8152fb23a14,
      0xd7023c1b354d007ffdc0dc74f3ed4a0856f1380080012cfc33060fc1750a58f300800072455847876878,
      0xb45e6a33f4bb7a4326008001e8335a8cf8d0914acb8a007fff047a064ee724899da63600c4354517fe4a,
      0x7ffe92fd30e96452cbc4fb50007ffb19fe74626c685c7829f7007fff217a534a000430c7054e0080038a,
      0x40e400c43b9c263153cd16ab26268a007ff80e4ffa51910e00bad5e2007ffcbdb51b06fee5152dd50900,
      0xb22905e61f0080001dc58aa9314347d7a50a007fff460633f44df7075bbac0007ffd4a2840ab4bd5114d,
      0xe1524f5a1b1031c000800508a48d36de32023f9f98008003a820829c2901abdaf5c8008001a045a8d388,
      0x3ccd1a53cff14d3e71f17daf80044fc9f087f536e743e410007fff9a2489b7450da8a987d40080023ba9,
      0x9c007fffcfc5c21efa31193e0d180080014da971e77c973a15c1d400800044ddd6e35e59dd20393400c4,
      0x3c44b9ac007ffdbbb31e6b04525655c0b0007ffbec06f7d7f1cb393e6d90007ffe30cafa5fe2d932fc33,
      0x762daebcc07b0d287ffe3156300e0e03b24173b4007ffc9f372dc11755faa050b80080047f6c12bd5cde,
      0x7690fca6cd7f56c1c388007ffebf0df1e660bb2a085cc000c43d5091ef05cb914389c658407ffda730b9,
      0x007ffd24c99a819bb11e49ac4c007ffe8063b9e0135da2967924008002cfe5d71b5cb46d746638007ffe,
      0x4328d0007ffc49a65cfc33ec45118bb8007ffd3877cdd0078b637da9c4007ffcf41dd6c71bcb00ea9f00,
      0x8764ad8648cbe07ffd378044d9cc77fb7ee48ea07ffbfc05f6064eb5367f2e49d480061c7a97f0ac827e,
      0x000000000000000000000000000000000000000000000000000000000000000000000000c43702cea0d0]
  | 2 => words [
      0x73a000c43b67e68268762d6e387c80007fffcc55c1e4076dd5fb6af000c4387f6e522b9b3cdbe0459800,
      0xe226ead68000c43a349090c3709a911b19c4008000b6ab276df78a6c1541f0008006dd67b12fe087e229,
      0x020d8690257083f80080022a8a182c888814bc75f8008000e9232e653f974c021318007ffc7e8630b186,
      0x026d3a16ec3237739c9ea4007ffee0b4b79c71f9e75a123a008001f780b0baa8cdb2ba3c0a00c4415f4c,
      0x280080054946c4312a8fd0edc61800c4343b0f0abb973cb98efcb8007ffe9225bcf9c21bd541eb580080,
      0x0122d370007ffbc20cffe4e72702859b10007fff6d47f92057f0c71ecac00080009228fdd8ee9a28375d,
      0xfa627022047146007fffea4a2ed21fc3ce1ce50800c433eda2dc7fc82324220f5a007ffc721ffec262d7,
      0x3034c8c3a287fd4c7428008004a8727781567a38aecccc00800067d7d7d7bf5e52a3906c007ffb0342c8,
      0x007ffb9c644e52cea51bfad36e00c42e46d13efb5554dde82e06007ff2b14474757eb0ad7aeef6007ffe,
      0x255542007ffd8fb3d5b79cbbad20e9f4007ffa0b8514d3055bb8659114008001283f1df74d6541261b20,
      0x0f0943e75c620080050e4bfea6c89447ef17c8007ffcaf1f55261fb70f9174be007ffd7f08f58c83a1e9,
      0xcb7c5544989af05b4c007ffc9040f807e79b8cb28cd400800127f55965593ce3e3c01400c442fc44ef64,
      0x800278778f9c191f325335d0008009eb570efd6faef503262e008003209a46ed112741cfac54007ff512,
      0x49b000c434b547d2b58fb0c32ecdd400801186526ac2f5a8f54c06d4008006d3f87cd111b60e3c71e200,
      0x83e70ac8a70080003b2f325e90a395d290aa008001c90afa5924c2d16ff1bc008006420636638745adb2,
      0x6510aaf98a7d64b4007ff6b514355cc1adbed48634007ff8dae9f02ff26b254c53f0007ffd3b03d44fba,
      0x3484a9b94d55fa4be10109af7ff7881500fb7d4c68b576980080011ae1799fe0f3710dea24007ffada4a,
      0xe0008000cc345dcfe7021200fd8c007ffd4a00c34ee238e4882fd0007fffdaf2bf8cb2c325432ee800c4,
      0xc3fccce8008004ad20a14c1272dfcc2c88008007f073cdcd8e714c61bd6000800355a944d688729b2924,
      0x3d9b2daecfffa12880021148ce0113d769ca16180080067de4d4a4538cb53a2100007ff5eae50e5a4471,
      0xe936544fa86e30d6cae80080036d2d99cd95189f657cf800c431bcf3832ef76cc07b6500408004fd5974,
      0x0080040a9012b4b660e6f5cf40008001f7974b66f6b223386418007ffb51c5db7eac91ce4a963c008001,
      0x60502000800812457a7231b01ba5a0e80080057c5a61a978b820d7f608008004ad92914a1992ac439860,
      0x2e5eb5873bf3e080052f192d64b4624b79b756a08007e022fcab8917ff78a93dd47ff378eef49400ed7b,
      0x000000000000000000000000000000000000000000000000000000000000000000000000c4401225eff2]
  | 3 => words [
      0xde2c00c4384967ab15385817d56214007fff2013a64266f91120e7d400c43a3369563fb03e0c67f52400,
      0x256fff94b800c4395be7bc288d2f651139de007fffa14abb2f18f98f8d0370007ffa688a031045b78d6a,
      0xd72cb616548bc82c007ffdffa8697f2daa5b7f6d60007fff71c0db86e13a321a8830008002a677bb0a0b,
      0xfc0ec920b6d630abbb58520080031e99e5081c5d61f0800b007ffe31b514628437243c637f00c433719e,
      0xd0007ff92d401b4e4a0737a2286400c440b89b13b7fabd32cc2ad40080007cf972178a3172912188007f,
      0xbaf5fad00080023dc5fb1d326efb55aec80080012c7ee9f8a9fbf1b2345c007ffe7fd7bb2b95769551c3,
      0x1b31be088289190080002aa86e7db8b4c173887000c43e376e18aa9db79a93c58f008005646779ca6dc4,
      0xc307d5a725b27ab48368007ffc31e288997f1efdfa5d52007ffd06502d0c433f62d34dd60080051b8630,
      0x008002af6a8c425769a3b6f22500c446419abd138566082eb69500800e38548b9d4f4464df0505008001,
      0xb94b430080017d6106770a67aa57b1e60080069239809a5020e07e79ba007fff813291b1d624b5d0ea34,
      0xa596fbe82967007ffa63606f1c0c51cff28ebc008005005440305d3e6b1f93e50080045fad1e135b5abf,
      0xa74bf56ae7487ee23e008002f1bcee2f5d26cc79a5b2007fffdda96181d97bee4c0a5600c430dc4178f7,
      0x7ffdb37ed645e52323c17fb0007ff7456ac6691e21de19e1b5007ffb058a6441f46e08c6bc0e00800cdf,
      0xe2e400c440a83f7ea428813e268492007fed6383fb5f78af7f3e9ae6007ff908ba1805ba7493756bbf00,
      0x51bf670beb007fff8c594b541ba939769f76007ffde86a516c2fc987b9c678007ff8e9151d3e14517277,
      0xb3aeea242b8a9134008007274503036f5fb9690b20008006038b04a157f2929da62c008001afea054640,
      0x3d212a033e6827379491c1af8007bbf88dce6f9963cfe46c007fff37c1d2546bd22f9a0d800080061ce1,
      0xac007ffe49babb99b5180eb30be00080028289da801a27f5116d68007fff627268e754b68541cc1000c4,
      0xc33f49e8007ffbbe066010271f8eb2a458007ff91555454c7beec8311744007ffc99d71f197b1838220b,
      0xc70439c140f9ed28800024f151be6a79daa678b0007ffa72decbb13f3288fb1a5400800b14bd30b0a102,
      0xe3f9386bdc1451142eec007ffb612894f93e8171966e5c00c442a7ad85ea601be93389d8407ffb445a40,
      0x007fff008064e2b15e67c23308007ffe65a21cd1b62787eb6d98008004668c3f1c257ba3025350007ffe,
      0x5a48d8007ff7a23dbed5d1810c11b424007ffa7ad113d4174208f2a8d4007ffdf3f9a64ea4d9b8e4ee60,
      0xbb81459923cbe07ffb873408eddfb991ca51b6a07ff93c5527c23289535d1a21d4800c38fb9a12375808,
      0x000000000000000000000000000000000000000000000000000000000000000000000000c43310fb7cc8]
  | 4 => words [
      0x75f000c43a5c41a3a4888957593f3000800086185807534a88c7fc8000c43a209ad911817aa02f547000,
      0x0f767a870000c43988897890b753ada12f380080002480c3098c786f205f40008002469c209ab9fce143,
      0x46ea4a715db5c7e00080010935eb630caba9eb5c400080007163607f537c1d8e2dc0007fff301d3efb3d,
      0x038c0a3d5a424036f36058007ffd9dd38bf7be47943ecefc008000c4452bd3c7c0d818a49c00c43c883f,
      0xf0008004e7f05790500809e3686000c434f06fddf6b997696631f000800073c42b891168614e5f300080,
      0xd5ef22100080013dde804e065e49b99940007ffec8c3213382c4db58fb40008001bf6faa30b5a4f534bb,
      0xa027ab332abde4007ffff87155e8083071db000000c43930fccad4f08367c6b1ac007ffa8f54c20817cf,
      0x4328f97390d5479b4710008001ee0f09e764dce11042b800800437f719f66c06f88bff98007ffcf272a3,
      0x007ffffc593612e0b54e701e9400c43165c8e3674967ce0460b4007ff7437a5149ac9ce2c9f7a4007fff,
      0x9edcbc0080002365631f3b35b8ff2d08007ffc085d4e09cfb5b9927b18007fff359b439afdad82f50c40,
      0x0a0598decd5c0080039949e420df0590bc9160007ffc036fbf9bc36f93147b94007ffbccd5803dc20d24,
      0x45ca73db29a60590e8007fff39aa6bb788b8b1b4f598007fffcf0dae0f32ee1f8ec0b800c43e0ef06c70,
      0x800212e395ef8efa710d4c10008003717069452197bf6fb2a4008004a3808e3492c768842d28007ff94a,
      0x25b000c43385158712f391ccb82c6800800ac313199beb48919f57f8008003f808f768eabaccc1844c00,
      0x98d239a72f00800009833d82f2ca9206c1aa0080017f974e058dc2389d15a40080049c033abfff0a8a61,
      0x82fe4bf63dc4047c007ffe008f8bd47e2203bcef94007ffda7700a57fd2225e9c9900080006e2ba6fe18,
      0x39c25a2926165b751a2651af7ffc484e1cbdc66118e630f0007fff7117cce512efa203d854007ffbbb6c,
      0xb80080022c4b04bda8a6c8cdea6c007ffe96da3443493a6b248fd0008000d191d0fcbd38930a806000c4,
      0xf825a970008001d56af61b4bcbf6904910008002f35b29dc2877fc631b6000800286d61dda3de1ae0bda,
      0xd7e4e5cf3c8ff1287fff16c29163260ce2f78690008002574ab9af59af02624540007ff8dcecbf9875ec,
      0x081a188be515817b04200080037fcf27502e173bc312d000c43446d8459140ceb3d6b8684080021eb8b0,
      0x007ffdbcbd30f94bfa95e0c950008000e028dafab56e5e061ad8007ffd7c236c03391ccf4326ec008000,
      0xf479d00080046e8439ce37546cad286000800396250d7f4ae6a8832640007fff094abaae82645436b9a0,
      0x424278a46bebe080022e704314d1e25acd496ea080025a27f1458880f00b22fdd47ff98a65fb569dd73d,
      0x000000000000000000000000000000000000000000000000000000000000000000000000c43d7e2c7d04]
  | 5 => words [
      0x834800c439b6cc744b2f65c0720068007fffeaa9d1d6132d0944ca2000c439cba30c985aff2d7fa3b400,
      0x9927cbffcc00c43a85c56bf4a1ddfbf43d82007fffd54eb13af9c5b9e4905c007fffbd6827239ab64312,
      0xc147b757bd77fb04007fffb158e157c0f13612c908007fffcdb7eed806c8fcc1deec007fff981d1d1835,
      0xfdc5fdae0bb81ad659573a008000a957823c4b4e3af1b71d007ffff7d11006bbb7f0d53a6100c439ac1f,
      0x28007ffe13db9a9ef67eb7a9dd3400c43bd1f46b2a0e8a1aa953b00080002634734ad1b3c64cbe18007f,
      0xb9a1c4bc007ffdd634b0848eb0e7935300008000d52d48841f6d4851feec007ffeadddaa35c27485eab7,
      0xa3b18006d81abb007fffedaf18728861a26bcf5c00c438b21aab1235582c871de50080045f43282d804c,
      0x56a7213a1885822e44c8007ffe9250f1944328e7daa006007ffcb52c5ca28203501577de00800174a9bf,
      0x007fff706c90dad68fcc4641a300c43e0529a056e5c65642d6c30080036ab1bdc320a9c5105abf008000,
      0xc22f79007fff5033eea3611cb513be9a00800140649fcfe6012d57df620080015af2dfe5ed3336b261f8,
      0x91d55c9ee7cd007ffeb3b5e28d9c6054550810008000d01d1dcd9c7884536f7f0080028930ea5103e121,
      0x4a778311b19d08047a007fffc683810d6aee35d9b852007fff594005630d2b992cd8be00c4394e8046eb,
      0x7ffe48b4df751eebf5fe2504007fff5904111e4cbd6b53c94b007ffd5cc2ddb45dc77e93b492008000c4,
      0x0a0800c43eff6219613f840f16e32e007ffce77c24ca881e030fb97a007ffe9e0bb6eaaac39a7752c500,
      0x14f9ece9c700800034d0601a068eb4834352007fff240d4807d9eb79a85bc4007ffe46a76d052c336c78,
      0xbf2e9716db4f78c80080002116de198ac3fd8e85ac008000ed3f075dcbc63d34b794007ffee39aae46a5,
      0x3963c97fa99f586014ada1af8000c5c435e18f16861f9604008000dbdc51ced3aa5aac99f8008001612c,
      0x48007ffe1b3110a497c823541eb0008000bc5da37dbc7c5ba9b198007ffff49526b50899d79c397800c4,
      0xa5a5ae7c007fffdf8afc1ea08a680d78f8007fff9a27368ea4960c58dc1c007ffe22bbc50e920065f763,
      0x08ccf48258b07d287ffef9854366c9983665fecc007fff5be0c233db87366c1acc00800344a457e6a8e3,
      0xa0dab280e9a43ad95e14007ffeae420c14401764903a8800c43c1fbf97d4ffd22bd30e8c407fffa4a660,
      0x008002ac19974972a063f18a64007fff8f80a5069502ea1069d0008001007fe95a4f49bafb99ac008000,
      0x447070007fff391d043eb0baaff94b80007ffe84029c2bc349a0a563fc008000f7b439ff882ed90cf884,
      0xf74003e8616be07fff3cef97fda88c8544b0eea08000514c39be12079d73f101d480017c25f853b14360,
      0x000000000000000000000000000000000000000000000000000000000000000000000000c43911d5a3cb]
  | _ => 0

private def rem6 : ℕ → ℕ
  | 6 => words [
      0x40f000c439d7a4828603e14c970a4800800032f595424fcb3dafac7800c439948a4fc319e9caf6e05000,
      0x4987490ba800c4394c15dee4fcce447e54d400800034d92cc4399ce84f540800800013b1ee92764d1fc3,
      0x002ff563cd688828008000108e602d8dd9104d96f0007fffe376b52ad2f948f863280080007651f740aa,
      0x0123136ca02a9ddf048bfc007fffe9e53fa16334b00e7a8e007fff57ce81b31d3bd44a49c600c4391891,
      0xb000800030118ceacbe52a9b892800c43963cd12004491c3fccc18007fff05f48e69e3aa236354000080,
      0xf55976a0008000f7d8ac0c368cc9135ab8007fff6cb83388d2d58ee3b9000080008c4d5ed586cc636129,
      0x42404493581a6a007fffec036d25bf05a844862800c439ec76ee758a622493aeee007ffcf6d7cb69df5f,
      0x8db26bb68eac779c6b200080017e5d111fa1ac2839d324008001913fcf9a5f09d2c12d6c007fff3c9ea3,
      0x007ffff36979ebc18d51fb682a00c437b2681a84d874f22f4822007ffedefef1796b26893167aa007fff,
      0x93f1e60080005342d9f35069c35072d40080001a240bafa1f2261ea90c007ffeec92d1fe0cf94955c970,
      0x1d73a1d554de0080002d789b41817616cb3c5800800114a2a553875457200b5a007ffef73009b46d4a9d,
      0x152edb87fa4074166c007fffd30bd6a87ce74f3880540080010e1cacfbe66a2288d53c00c439aafcfe19,
      0x800056c0e9d0fe5ec9cb79d000800110c3b51e03fa2603062a008001080321f121c683bf6d8400800072,
      0xec5800c436533dcec74aeafa9895b4007fffe0395f83ea4c8cdd04040080008bda7956e9661092c88600,
      0xe7ee2619af007ffff8887efe0030a12d826200800068e79648bd294cd85e840080000a24fb45c9e9c25c,
      0x20a2693c409139dc007fff1d6dd342a1b40906c01c007ffed41af2a25d018b19e3000080007058041495,
      0x38de612911f7db4df481f1af80007f5b003e7a18a0f533a8007fffca323401f672190ffd6c00800051f4,
      0x6800800131a35d5daaa356c046b4007fff90bee1e63486685e3118007fff6ffc7ed6d4a72405abc000c4,
      0x95f13a40007fff6fbe087b038da438fac8007fffb7cc55dc63f0c8ee25a0008001527c6596a5830a928d,
      0x2ad8a13d7dbb712880026822b18cce5109fcf9d80080007356056456578b2203c8007ffe3b7e1e025b34,
      0x4785ab01591afa8104c0007fffc03ea3452b9203133ee800c43878c4cab02132dfcd02f0407fffe2bf6d,
      0x007ffe675e43dca017033b48380080001e100aebd88983ddf180007fffa702cbf0e8be550e353c007fff,
      0x46cef0007fff8d4e3b95581c12279700007fffff76be245399e71666380080003b3c0ddce996da2f1f40,
      0x640aaebf9db3e080002cf220ed2f6789c27fdea07fff7ef7ab74c651275b534dd48000abc345bd294b7c,
      0x000000000000000000000000000000000000000000000000000000000000000000000000c4394abbe884]
  | 7 => words [
      0xac3c00c439cabf434b68ab9c2a1f24007fffbeefe99702fa86ac037000c439b6c59586cc0b6159775800,
      0xed6a2a282400c439d005639005b398432856007fffc6cfc1dc5ee1a86b8f60007fff72057cc45951c387,
      0x9412cdd627e316e8008000139e38fa82708e8ca918008000535c3a2c12311ee387e000800002f0d39ddb,
      0xff5bf9bbde70684f4512be008000303bf3ca0d7e0b21339f0080012bb56fddebd3be6c0a6300c43a49f1,
      0x580080004b35942faa885b55d86800c438db7bfc3ee7a0d81acca80080013cc2b927cf9d56b302b4007f,
      0xd0e5426c008000324cc948275a13080e880080008af30eaa74266977d2980080000ba9e5dfc7aa8772fc,
      0x0088ddc86b517500800043d36be99d01f4d4ad8c00c43a69c598fe7a74e6eda92f008001725fc802b385,
      0x76a1960996d9725de1bc007ffebec91bdb89bc47457486007fff76aeced1c0775ed7172e00800087ba89,
      0x008000410db53d36234807900d00c43b266f4eebc84cb12f9999008000b52bca6f1b7ace79af39008000,
      0x531f2b00800014df9a69abdf00c24556007fff5a1c3f1208c9b0ed90920080005f8e52d0d8b69bad2140,
      0xb60775c22c8300800003d482906028745be48c007fff458b4eeb79fffa260ca900800058942b1ad05b22,
      0x43db0590a131edaabe008000386772b1ecf5a1e36532007fff7245fc6860a5871fce8600c4391b599677,
      0x8000ef70244ec53721be5a8c007ffda91356cd0d70efd65ed9007fff689743ce42902fa55ace00800099,
      0x5f1800c43b2a83e4809d8a217b9e46008000c66838b36b085188687a007fffb4f2e099f2244350595300,
      0x7be0e24057007fffe0e469dd103fdbc706fa007ffffafe13f6e0bf06f3161000800092b988155906f864,
      0x4278e4a564a256b40080014698f19320d51bfa5cc8008000ee6d1fab4faf25b2e0a80080004cb6bc08ca,
      0x3b647abfce671f1c6b10b1af7ffee6fea137f104b5c0e3d400800017dbc86042c82b62bc34007fffde43,
      0x50007fff5decf6317fcc67ee922c00800041a3cf30413bf35512340080008847ab9b44c547040cf000c4,
      0x449916ac0080009935aba06839c4b9d2100080003bed6425d0627a43c2e4007fff3aea3bebe1a99615c3,
      0xd414a33da40059287ffe2da1a142f807d0e300f4007fff8553ed18b372fd04afa40080016c0be1685ff1,
      0x71afb93e83c634083288008000a844f6968c65f3cd566c00c43afa9eb4138b7d17cdb44c4080005048fe,
      0x0080009d14d4d6f7b48827e3f800800028e1c0c5e1795033c78c0080001bb6c62960b884ec8858008000,
      0x3365bc008000550e2d6fe89532ca9e7c0080007de2d80d2c09390b92bc007fff2fa5ab5575f2aafe1270,
      0x3577c1f09bafe0800003cf1cd020dd64084a36a080000fd8e7a0f5e71fdaba91d47fff22dec905d70e9b,
      0x000000000000000000000000000000000000000000000000000000000000000000000000c43a6d20396b]
  | 8 => words [
      0x716000c439b3aa6b37bee6b2b187e00080002b6afe3ea0f4d9535c4000c43a69be465beb6c56e0aaa000,
      0xea6cdf0ce000c439e6aeba44802fd4f41500008000342fa3d293998bb984c0008001063b2b645e332325,
      0x063d7fa1f9024740007fffc35b7ee124483604ab20007fff8b0ad6c7c6b3f981edc0007fffbf84e0d384,
      0x009ff53bed641c6f5c9e60007fffb396c5add7b211fd5400007fff09551e529fd42207404000c439cefd,
      0x60007fffec7181a40140743560e000c43c57d83ad7bbaa1354e700007ffedb23141e7d56ce195c400080,
      0x2e17f1f0007fff6140cae867f09bfcf7e0007fffa3c372c9e4f1c61f28a0007fffaae90a11f91ee6d409,
      0xff4d0332cbc930007fff90e911f714fc79d955a000c43965cb6ffef67d14213c200080002f8f6c243e81,
      0x81246cfaf13225ec45a0008000ee0f1ae643ba1f3117000080007deb4ce89eccedbf6ec0007fff78abb7,
      0x007fffdaccb23f767105a5ff2000c4392949a83ee5ebdde20640007fff94326add916cd4d6a4d0007fff,
      0x54a740007fffa74fd4ea6b7e4662b520008000c7e86ea53ec4df60b240008000184024f7aaefd9104e40,
      0x0adbfdf8bd00007fffa9992d4ff3beca9060a0007ffff1c626c65e530007223000800009cf3fe3efa0e6,
      0x902375de1b8d42ec800080001b986f19a8c9b93c1c80007fff924c0242af27df9b2ed000c43add1911fc,
      0x7ffef6dfe8163fdf18911120008003260e2c6069c5d14d6d800080007025369d3a6631774300007ffe33,
      0x336000c43900d1f1a0b37489be08a0007fff303e980d2e058b1e01f0007fffcbb692132821c28b730000,
      0x6cc38c386f0080003accabe6e4ccc672814a007fffbe0fb702273fac6f7554007fff961522beeb33c40c,
      0xe913dcbbd924950c007fff06030dbbe5794163fea4007fffb4ca6471ada2b0ea8530007fff733bfe9b5d,
      0x384ffee90f6fb72bad5ed1af800168b971b9d037a73b07b0007fffce3e09582a01cdb33614007fff5f71,
      0x8800800079ae56393f24370e08ec007fffcc81892052fb99a65c00007fffa8b2f243cdb039be071000c4,
      0x9d1fa380007fffc226f676eb42c9a14440007fff97f68b5c2e0fa11889f000800078c0a40354a87de2d9,
      0xaf92e86d5fff9128800093458793954aff31447000800074afb3c8fe01bae07d50007fff2b6e89d852a4,
      0xd32ee9d33f069c854990007fff8d99d673e8e439b92b3000c439054ca1bff4b09932b888407fff803eea,
      0x007fffd79eda0ebf6c86daea60007fffc3dc8175bee507af1af8007ffffab931fb800f63950c6c007fff,
      0xbd7cd0007fffe5fde2aebb53f84afb60007fff8d9d6e958c6e122d76d0008000a5eb135c236be3292ca0,
      0x3ef2a92f7acbe080001e82841adacf8bfa91eea080002f21351f6160e433491dd480001e0e62c411606c,
      0x000000000000000000000000000000000000000000000000000000000000000000000000c43947625d81]
  | 9 => words [
      0x63b000c439dc381abcb2a589e69e5c007fffb9a2e22ca39867d0909000c43870e4d33ec77e2eff386000,
      0x09b9ec516400c439cdd63b23ca255bd39192007fffeb5734b1d6c7923d65b8007ffecabc27063c4e97ad,
      0xcb955089c191446c0080003c886dd38273f6f1959400800052380ec8689b394f3e10008000026a87666d,
      0xff25265ab3cfbb1c7616be00800049bea9751208bb75808500800083069a96733d7c283d4900c4392d34,
      0x38007fffdc66b054b698e28446ac00c435ffe36a433f1e082321b4008000e275e773f248a4bdb058007f,
      0xe5a49fa8008000a7a587c18f01a67dac08007fffd01b22dec8675b5bb4780080004b2214479fe9c037c8,
      0x911259cf7369df0080009c982de6f03b9ea8019c00c43a946f1f0aabeb7b88a3c9007ffeb21e9aab192c,
      0x8898d1adc86614349480007fff7bc3ec8573ad07efc346007fff5759d4f51938ad4ca35a00800073cc90,
      0x00800064adb30148522492e1e700c4398dd379b7c0991560f773007fffc8a0845b8d1e0517ad33008000,
      0x185079008000688fb73d775f519f9d62007fff90fe82c9b6336cf4c83e007fffc621663ac7e14ab048f4,
      0x9b0f64f41e4d0080011d0780429830b320ba8400800096104bdd5470c3a16267007fff6d0f08040d025a,
      0x6b722d56e1e3b2e31a00800011e081e10d95d3c2ce66008001844be1d057513d6fd41600c4390261eae2,
      0x80009924b072256a1cbf2e1c007ffcd3c30b1a62e7a3af880300800032b82caed4326e9d11ca008002bc,
      0x0bb800c43b8d51e221aae0633566d6008000577b8e939f722eadd60a0080008c3c474323a06a05ca0900,
      0x5db069bf87007fff81dd10170d5c852221de008000432b7b097c025690f14c0080000739efbe90127c6a,
      0xbb4dd8855945cb70008000a5f3b42138b364264034007fffb47ecb47453f3c72c1200080006e542c16e1,
      0x3aa3472105b0bbc723c1b9af7ffeaf2ad026dba877a69544007fffd36cbfe20b1262c016b8008000ef73,
      0xec007fff810309010dff06ac9dd800800025babac9e9c309730e180080005f1620ae4bbe2d458eec00c4,
      0xd4e8b514007fffec5506daeb74fb0cae30008000f5dcd825fd3737425684007fffa3e841f264183f2b3f,
      0xb8cc69b30f2ab9287fffd3a008ba98ad7aaf2cb4007fff55494733f980da933164008000022b86c3c838,
      0x0821fef26797dadf43d800800045732b77e7e02953a1cc00c439e78444f71a4df46d2eb0408000a94fee,
      0x007fffb422ae8c3f789387e95000800016040efbabcdad0b68c80080002a5d0b3ac391a8cdd7bc008000,
      0x89e6f0008000347a48f62fbc779a4c400080008395a7d6f22a6beb8118007fffbad92031e21024424edc,
      0x00d804254807e07fff867b7abc9d5ce759ca8aa07fff6b8335ebd8d190e6a185d48000d8799fd1189ccb,
      0x000000000000000000000000000000000000000000000000000000000000000000000000c43a542272ed]
  | 10 => words [
      0xd1f000c439d5ace976df8a2fccb0100080004e646f29d4a8bc7b293000c43bae4622b2533e5bf91fb000,
      0x3c4991a17800c439bc8c45efef6e02476074008000174e149320d8ea05f550008001030c20a9a75ffbf6,
      0xddb3db0141ba17f0007fffdc5a3f92b8af2e454f9000800042543a0d2322d5fb4d180080009fca09a8ee,
      0x00f2eb6098fc33138e2e64007fffa05ca46200d4faf5adf2007fffaada0aed59adb9fedd2200c43ad548,
      0xa8007fffd5917b436f4ee9f3d9b000c43d9cf6acf2473243364b58007fffc92f5240b71c6b7a12b80080,
      0x305a5290007fff57f6ff13c2478cb569f8008001197dc8ef5ed7ab790810008000155fb587c9d92c4581,
      0x9b361d07e235f6007fff12ccbe5eb6821e1b16b800c4382a310bb693fc7ef3c89a008001e13c8debef91,
      0x96b1666845691d13a010007fffe6a9e7f72d6e262ee6140080006ab824207d28ef38cfdc007fffe328e0,
      0x007ffef9b7ad2b64991857146e00c439a87753a45832d972247e00800092f2f85cc7d556f95e06007fff,
      0xe4ef82007ffff691717411c663953f64007fffad6523cdf2d3da7d6b5400800075861ba09e7faacc9e50,
      0x931e560a6ea2007ffe02ea73e8380e57bed5e0007fffd1ad0479139d2197adce008001cb4371e5821d92,
      0xaad05c4c4fe8938eb400800002817cb6cac4baf3ea5c007ffdcf20376f9d3a5236ff0c00c4398689c511,
      0x7fffe6b59ca30c8d49590858008002822764f2b0d7dd1afc8e007ffe8cb73c120ce33b17b43c007ffcee,
      0xd8d000c435d133cfb1e8d1e94f7d34008000c3a190a8076437c3a8ac007fff79c16a2f35b3aced619200,
      0x905241d7ef008000f8f2b7f65e9289d899d2007fffdcb79e23af5a4ab1a2d4007ffff99f1023984185ee,
      0x28c56c3749953d3c0080005a785052a0321448d8640080015e08e95a5038d6f0ddf8007fffdc1045dacb,
      0x3a9aa8ef6d98966fa70f39af80010f15165e42d8c08a6018008000e99d4064724ef88e45dc007ffed5f6,
      0xa0008000749dc7974e502d42c8e400800002a81fef080009a27298007fff2bc2dfb365a47dd659b800c4,
      0x6038291800800071dbaed5233832e45e30007ffed8a874a85d3bdb785bc00080000ff718a03963048fab,
      0x5a399c871ea8a928800116d4a68126e8052891780080010e15f7e15699db6021780080006f77ede287aa,
      0x28685a51f0cb50068468007fffcee59b820a4f9bbca01800c43a548b0136bccb59bc5ab8407fff30525b,
      0x008001866096a7ae7fd8d1cfb80080004aef3e27803275c3aad8007fff65142067443d6a9f3134008000,
      0x9bf8e0007ffefae1688a13affe214960007fffd0ccff57563202c82e30008000f995182dd7dd1d3c2038,
      0x4be986ba577be0800134eb59f31faff3958a0ea080018f49eaf0dd3948f1be65d47ffe0d415837aa05ef,
      0x000000000000000000000000000000000000000000000000000000000000000000000000c438a4d6b0e1]
  | 11 => words [
      0xfd7800c4394c46c0881cb128bc50d0007fffd41c377f4be61d4d512000c43762b16acdefcdebbed82400,
      0xdfe27aa75800c43a14d2bc5e0cfa2d42f1da007fffaabc78d7e270545fd350007fff819447baaa1608d6,
      0xd1f822aedc61e36c00800063fb43fccba4f583d000007fff4a5ccddece04799c1834007ffea7bc3e5e3c,
      0xff5c855f317c1c6980f0a2008000f28b91765978eaa8bd83007ffffbd16cc1b974a621d0e300c438e5dc,
      0x780080002548a1ec7c770d3f41dc00c437ca62215b7e4df4c6524c007ffe83ef2bf9e1e79df7256c007f,
      0x8ecf34e8008000b0291bca00c6d65c95b0007ffdeebd76f2c014a512a254007fffc3b50341dc1d86f0d1,
      0xc32a2c02f78bb10080017f2175dcdcf56d7a9e9400c43bb1ea488bc5144647300f007ffe079edbab54d7,
      0xe598f8e75c00b5daa0c8008000d9ba7dc09bd297de604200800054d0cb293eda0663455a007fffbb4bc6,
      0x008001ab2cba99aa67ff69e0fd00c43c13d2b494b335eaad5105007fff52c5f7070d542eb44731007fff,
      0x7ec4e7007fff3e81a7d58d41a7e5c862008000e9f172f7412c5f9636b6007fff5d88cd9616789d8e5510,
      0xc9bcb51ccf07008002b411ba47ce1965db5ecc007ffd5c029de933364fc693cd007ffc92f73205fc472d,
      0xb57d0236d304ca219e007ffed883b52ef02a0abcd276008002c7c614d240c84a484e2600c43cd4140f1c,
      0x7fffd45d0043ee9c01d51604007fff4a5367684b90dc70f2d1008002a4106387797de55afa4a00800299,
      0x838c00c441c10f8fcc64e130c7fc12007fff5e4e988932018338057a00800070a3d32efded5787bc5300,
      0x18f7dc1d73007ffe9c0de74cddf2fcbfec5e00800057cea7e412e1759722c000800007bb5cd86f3b1ac9,
      0x63e38163310e7a90007ffceb0449a2913c1ef76b24007ffc8f9b6121ac57dd7f54dc007fffbe0d29fbce,
      0x357b5483b67723155a8b49af7ffef37a17712bcd98b0413c007ffdd2bae9ee95aa488dd6dc0080019f9d,
      0xcc007fffd0ec4e378c7b966979f0007fffb07af8d2930d8102e1b800800130b7254146c0db356d9400c4,
      0x91d32820007ffefd2705897ee2050a563c0080009c122369a4a8facd0144008000972848592eacbe51f5,
      0xcb898b5f984d89287ffe7bbd2662461e2b37a024007fff5eb7f5f462b6ced2cbc4007fff85c63872d3c4,
      0xbc9c59d0118637e2a0940080000635b70f655356aa614c00c4386feb83e28a13dd84af68408000d3dbd2,
      0x007ffc17479caadf62acc1ddc0007fff17415ed46448e05650c8008000fa6055cdf657d5a00f44007fff,
      0xdfe6e800800284c14a7de14c4c6296b8007ffddcd9a072e5af22267324007ffbefb3449b0c6773ad563c,
      0x94ba7c6c60cfe07ffd69fc75e1dc33890645cea07ffc866fc15ef47a58e9da41d480047769d2dc60c856,
      0x000000000000000000000000000000000000000000000000000000000000000000000000c43bbf3c6fbc]
  | _ => 0

private def rem12 : ℕ → ℕ
  | 12 => words [
      0xaf3000c43b1326682486cae51c75100080009127356b1ca9f8ab5af000c43d21d4e7e1a6162e32b3c000,
      0xae2e7438f000c4386d2ee464b994458cf9480080001b8b6b2b40acb7213090007fff7e0efe39edcf3e24,
      0x75dfc36c40f2bfb0007fff100a27620adb3f64d0300080000cdb4e2782f6f563ffc0008001b3829e9c13,
      0x014f4536bf6a87a277add8007ffe8ed53d0c59f1cf46a4e4008000cb4416cb3e4b352f0a3400c439cf89,
      0x20008000fbf8df6aa69530157bf000c43879d9688ca7bf511a8f60008003f5242bce4e725e499ef00080,
      0xe68c4c10007fff9fcb200b5bcefaa88760008002e435a10c64a701cbdd7000800075c1b3fd5d356959bf,
      0x469c9b46d2a6dc007ffe707ac9e36e24452b5ac000c436d7af1eb2305aa5b09c64007fffe1e37b31988f,
      0xab5e0523ba4b0cef9d10007ffef7818ab10de63e69b708007fff6a8b0762effa50accf08008000b3f487,
      0x007ffe3bb7d614cdbe82a001dc00c4338b4df59f599b580176dc008001d60288bc4667345d21bc008000,
      0x3ff3340080017dab81e02649c0ed3778007ffec99e371f5732f28632680080006846e24cb47f488f2d70,
      0x05fa14f81ae4007ffd307f181f80bc87d783b0008006363bac17080c4d75573c008003d766bd60ce881e,
      0xadc033df16051eea180080013a964ddf756205167d18007ffb8e96b889dbd3bceccf3800c43104590729,
      0x7ffe8cea1cba4989ab0f47c0007ffd519152dd339251d097ac007ffe0be8b12aae44dd2b6be8007ffe9e,
      0xb04000c42c8520c322d9ba57a7c988007ffcea860714e8e32b8fe078007ffefc97999f6916ba2b83b400,
      0xcffd86931f0080016c08163c38565924739a007fffa3c88d573e9e6d12b354008000d019c6239e22f5a2,
      0xf9c85e4588fb82fc008006e0d47ed5b0f97f1d59f4008005aed483a3a30d3256ba20008001121e0e7db4,
      0x435907fb988a7411811701af7fffc9a2892ef792f483f340008003f8b56af240ca6008dc64007ffec4d2,
      0x280080002ff36dd5964f33d762dc008001038afec8a98f543564a00080002b33f838076027791df000c4,
      0x7927d7000080015498ac53e8d64f7429b0007fff7aba8beb6f0889eaf1d0007fff867eb25b088ce2f80a,
      0x4f0980ec4696a1287ffd937b1b8088a91991d500007ffe751e5e92e1e7665287a000800073ad4e8f7b58,
      0x1bb2bedecd8bd8f712d0008000b17b9adc7089a78c753000c43c7afae087ed11cf26a878407fffb4c862,
      0x008006fcc14dbabd9a280d31b000800153570c7671bca5197308007ffec69df2ed75f95b8bd98c008000,
      0x16e2f0007ffc68294505753d42bd3db0008006ab458cb51e6757177440008008d3b2eca74e2ff50c41d0,
      0x7a856282008be0800401d5783c2d9361f46d1ea0800692fcf2d272801848876dd47ff5fe20ff9a24253c,
      0x000000000000000000000000000000000000000000000000000000000000000000000000c4388bed4bc7]
  | 13 => words [
      0xce3800c4385f24555a9c91ea88fc0c007ffe6ccf40cbda5506de57d400c435816d2973563a21e6e5b800,
      0xd0c9ccb75c00c43c71679ea8b9686a9f95520080013c692bc4a80a5089139c008001ea5af10cc655dadb,
      0xed6cbfb9ac3301e0008000ecc04bb900bceb090e60008001767f71459680728919bc007ffe42d3e8ce22,
      0xfbfb725a82cfc04d121d1600800087adfbc1371775e71d35007ffe3c3ef7a878eca2b8b1dd00c43ac1b1,
      0xf0007ffe5f25a7afe9beae2c19d400c43e30f322719fbdc8599c40007ffbd7436798edcfdaffebec007f,
      0xf6f4a8b8007fff9485a371ea8ac83970bc007ffc671b07590decec40d1dc007ffdd4ff55bbb610a07ad1,
      0x020865aa069053008000705953f48c0dc79955e800c43e2d8038b65d170ceda36500800457e6423ec9da,
      0xea927e9a1242eed4ec8400800007119a55a06ff92fd2fa007fff57b1f9fda67e12bb275e007ffe713a07,
      0x0080009c606cf4b969260bd01300c444fe5ac5971146b2c7b737007ffb978a12cd919c9e663603007ffe,
      0x9ebe41007ffebaf76ad8031a1fa732320080019cb4a7d22c464510ba560080004020c87b3e3b4c55a540,
      0xa8bfd9302861008001cc1661af72d0a3438ccc007ff9b57ae0c428d9f9ba2ed3007ffd9d7ba1653a444d,
      0x76e744f7a5df5f9f32008001e3fad38c8a6e76900f56008006f7ac234236eeba6befd200c44835f9ebd4,
      0x800567111b201b89bc42f10c0080063672aa72b3e8ae15952f007ffe7dc40f5916023841a75a007fffeb,
      0x565c00c44a5106bb95acb9563be8f600800815d2c69e74bb0541f48a00800298495c67eb15fddd355500,
      0x092f0e6c07007ffe7bd16ae79e21ea7dd14a007fff08cdb908c15a6278f630007ffe640699b84f08aa81,
      0xc06e7074d251bc7c007ff6f0bd74ace2d146fbf034007ff9adc12bc6401f5621b474007ffd91996dcee1,
      0x2c5659fcbd7616f08278e1af8004015ac900b5484c0bc8f4007ffa96efeedf82bc237e8d9c007ffec1ec,
      0xcc007ffe6f05df2814712265bdd8007ffdc3fff470e9f2b9fcda5c007ffd0c606673a74ee9d9ef7c00c4,
      0x55587648007ffee608b536627baaa90cac0080014208db5d138e3b7a504c007ffe2d8500d628cb5a4671,
      0xccddba181132c52880098d30310c0da24ef216f40080040ebdf8c0e3c6e0c8e35c007fffcb6a179e3870,
      0x4ea2957f5f5570ee2ee4007ffdc44d88f336475e67b7c400c435aaeb59dba67f0a2f50e8407fff00b605,
      0x007ff71642f42bfbba25f48e40007fff247ade391b52137da3e40080018addd0bf0db2fa4989b4008000,
      0xdcca70008003036da80fc18603c1cd90007ff61745d7d946ef2d776bc4007ff472acb4f2808d5c6002b4,
      0xd1f78cc505fbe07ffbf46cc58f028439d6eca2a07ff673c87f7b177c47df0dbdd480103b4dfb91fdf735,
      0x000000000000000000000000000000000000000000000000000000000000000000000000c438647982f7]
  | 14 => words [
      0x851800c439c095ac6d708a882b7d40008001b24395ccab9bba4db8f800c43e1921a7d9a51d1217003000,
      0xa21f9fd7a000c4372838cc96cead17057f6c007ffd77ca5e7ea61c44f1d1a0007ffda6a0e88c322d0652,
      0xc45458b85f5f52b8007fffc29f13e20fd782f9efa0007ffdee7c03dd6f8a3e69795000800203f72abcab,
      0x057f08ba843a8216530f2c008001030688f6258ceeb7b5860080026f1c389f9d6a9924fc6e00c4384388,
      0x000080004744e576a066d89a20c800c433d87f3e3e39823da9c140008000e17bf9d0d5ead63467680080,
      0xab9918c8008000b2c5b7e0511584da083000800344a2c1680b5e3d29ea400080037d3b6983d20a43ce3b,
      0x082fc845c7688a0080004cc714e34bf385721ef800c4365a95c691a83f3697079e007ffa11496db1df68,
      0xeaa45b79c8073ac9fd50008000ce23e05f166252f2a45c008001817fc9e01c217106fe54008001c519a7,
      0x0080009e84470cec2d4277374200c42dd69a7340cf282f4252620080055ec6bb7ceb5b307556d2008001,
      0x22264e008000335236fa4c18081ebfa4007ffe6067065e7523b011fe04007ffedbf85f1e3692135e8c70,
      0xc76905fdb59e007fffb065080a3b4804f50c4000800304653ab4e49ba111b642008000a14117ad3f273d,
      0x1855ad6e6fb52baeac007ffb7deaf4aeaff140ecb0c4007ff8fe1f6bf806c927ac5f6400c42ca630e112,
      0x7ff8a667011b67d7690201c8007ff8df57546e407f31b2498a0080042077c601cd59f1c7db1c008000ca,
      0xce7000c42c70db6fb7d66ced162b7c007ff75008731acbd2c4103f34007ffca38082ba46c1193e99d600,
      0x77a2f4877f008001a4f0f477d0a5ede544320080025809af71a29a17b95dc4008001158cf04bd2d025a0,
      0x0664b6096264eae40080073a328c3e35977ed9f63c0080048abde0ea820840886070008002fd08f1ac70,
      0x4509b4b997b7801a82b431af7ff9d90e587d8111ca9f33a00080050488176f55b057dab7ac0080037fad,
      0x980080032c14a934dd5b7c8cb58c0080032bcb497a5126981efe600080046487b407cd4af36a00b000c4,
      0x2cf9b5880080009f475f0a31a9baccdce8007fff05830ced074f09adb6d8008004294bf79a5fac6f7250,
      0x43a95e15002621287ff4da1847f5084352461420007ffbf56375068b4af3ca9dd0007fffbd6efbd07876,
      0x1c9ede4b2551b98d9118008002c555b916febb6a80f0b800c43da32d2d5d115b11dc1000408001d7b961,
      0x0080078d5e73a4173dd2bf2e58007fffdb90772bae124a1de0e8007ffe7f40bcb0799119093cd4007fff,
      0x6f78d0007ffeac93d0b0b56912939f180080081412a86ebe54004574c0008008eb7c389263b296332010,
      0xb96f4c41fce3e08002705285ec64e7c64d203ea08008da6a452e744ed97ae045d47ff04b1d30cae0c499,
      0x000000000000000000000000000000000000000000000000000000000000000000000000c43cbe2c17aa]
  | 15 => words [
      0xa7d800c43b266d07c3f47dd10004e8007fff3e58b64b2ef210dab24000c436acc528ac07f2254a48c800,
      0x99281327a800c43aca7f3a7ce93b1802b4aa008001fb8aaddfe40cfa9b228c008000cd6821f2f7a350c1,
      0x03257a4f7febf170007fffd594e026b280a9cd7e0c0080018390953f8e01facbc89c007ffe3f60055446,
      0xfcea44b323b2d3f1e91df6007fff1e56481d12e73536179b007ffe6d2b911e8794c821ee5b00c43af265,
      0xc40080010614d26b28bb69d3401800c43df1598b5c91e7e8ada0f40080012b26ace8abd0bdfb6450007f,
      0xa3844f2400800019d0e14620e96480ee10007ffec1c803347c641b8bfce8007ffe32b218d027699670aa,
      0x5e65ceedc09b6900800062a8b931aa5abca7dc0000c43ae6bbe1f8cc909712f48f00800323f37616c813,
      0x3a1c52eea2cd27196428007fffae11bafa26a7062218aa007fffa5453fa4b03451037cd6007fff8c3580,
      0x007fffca5e591c03400acd841d00c43fe2a9d724c45a641981d5007ffd1f32fc8ea3b397cf6859007ffe,
      0xa64ab7008000892952d7b142cd4527d60080012a0ed42eb2e2765636b200800158c1565f7c42a1c98534,
      0xb18c2a35aeef007fffba0ad36be4af4db6c328007fff793fc5a949347926bb69008000091e7dac2e5861,
      0xc141da35a7a80c76ca008002e1a11e40cbf0ff8d2e3a00800367d94ee4cb567e52c7be00c43f91f88314,
      0x8004336efdbdf4b0e005b6980080043446d7e56b511ec57b4d007ffd488d408e2dd6f937cc02007fff7d,
      0x5fe000c43f75e75a27b949ff4ba95a008004497598edb9f6f50bc81e008001e5be9671af8244b0b37700,
      0xff73e2585f007ffef15d521e80c4c442082a007ffe47cd76a809f0c96bc614007fffb6e4eda9cc715365,
      0xf71bf746e5ae2cac007ffd079b9cfb16f911e4a378007ffe2ea97c4c57a9510a5b7c007ffe280ac61351,
      0x351a711b23c781f1ee7291af80037ffde6006739335321c8007ffd8040647384bd0cb5195c007ffd8bd6,
      0xcc007ffd3198e6eede6fde83fc4c007ffd5a58f0f1b41a85e857d8007ffcbdbe4debf06ac87d67cc00c4,
      0xf030e6b8007fffcb85e7aea42165050430007ffff9c419b181b641efdcb8007ffc737ed5aaabacf95748,
      0xb3dc2ef4c217d12880056450455d08fd99900910008001c5359f751b09a7bcf44400800051d1899e140d,
      0x0663dff739e9b735281c007ffee1567f16adcdd236109000c4380ad9cdea3683ff8e4e88407ffed8a9e8,
      0x007ffc73207d975f39a8499fb8008000a32055579c7ede389bd00080010b6edde6356d97e0db24008001,
      0x79e454008000381e86129b614d8d13f8007ffcc13947c96062f6af03f4007ffc8584ae75292167c3cc84,
      0x22b920dfb68be07fff40e5c1bd1140df5094fea07ffbd57585ee39cb2767e461d480077052594b5f8833,
      0x000000000000000000000000000000000000000000000000000000000000000000000000c4380f89c292]
  | 16 => words [
      0x340000c4393fadfe769ed128130ce000800025d778764e0a2f01cac000c43a9e7878d287d411594ea000,
      0x6688d5cec000c439f7c9f624d1cffdc355b0007fff939d6b8a3d429e618e800080002a99a872f6ede5c7,
      0x0930895041dffa80008000261330dd97c734018d00007fff79a512f9bae5f9613b80008000b665d03061,
      0x005e67cecf85fae0844ed0008000116e7ce39b99d5b0bd8800800038d9d71061c3154ffce800c439447f,
      0x80007fff99517383045d3fb86ec000c438fee7a1780deff92f2f00007fff74bdea42970539ba00200080,
      0x926ab330007fff958770788a3c0e748b80007ffff65ad4042a9f0b942b600080001b845cab2e173235fd,
      0x94cbe0fcd33e28007fffb40930cc99985b257aa000c439b6de10947d54c69cbd28007fff9135a444062e,
      0x623315cddd351cb6e840007fffeff23ef09418455c4ab0007fffc24d58430ed4602a7b30007fffde6760,
      0x007fffdd517e5473786e4188f800c438f58476da1c75a43418f800800064f8ddae7508a9e7c3e8008000,
      0x198888007fffa0bfbd0e5b30313c0db0007fff936040179eb28a66b770007fff97cf13a12c583ee91640,
      0x71ce38afc9e8008000131b777df55695e4c280008000003021729035b9b061c8007ffffa6061f1b2f2be,
      0x961f1bb9925d47a510007fff8d4aad069c4c34a57e70007fff89df6842734d05902d0000c43914ce3b89,
      0x7fff632798d0dbcc818342e0007fff4b63fe712e293c9cc6180080006a1c7a64259a0e771f9000800001,
      0x696000c4391826aa10dc349c0f92d0007fff6b08693453abcb394240007fffb85b35627bfacd01d28800,
      0xa8983abc0f0080003aaced7be6ce06cdce2a00800056b7d7e13fbdc33f76940080000a808975f4057006,
      0x0f515c6a7c01922c00800058e1e906330a987f52c40080003a38263415a1d66aec300080007e5b584e92,
      0x3a55e369ba41cc275b5ef1af7fff81779759550e0c09edb00080005a2ede2e4d572a0d61b400800065dc,
      0x28008000c3afc68e8b0c7fe14a6c008000b600e9edd34901097e80008000c37abf6edd6ccb96f41000c4,
      0x2338084000800003d29a4f8b344cea2ce00080001bf116fcd1e70bf1b69000800124206ca6ebaac4b86b,
      0xd48405dd092df1287fff52d75f8477bac745fd10007fffcaea5a31d3115050c3d0007ffff010d11520a0,
      0xadf5905d9735a3b5463000800000edfcbc1afc4db95ad000c43a011b92f5c3e750c3f3e84080002d4321,
      0x008000813edb45265604bc1c20007fffa637e961dae5fce36198007fffa575b532289d87aaf90c007fff,
      0xa06bf0007fffffae662dd13832c45d600080005e780f918ca96c3882d00080006250e62e45617ebac2e0,
      0xa34c05cfe0ebe0800010c3d7daab3d25c0434ea080008be72a4bc1c91ef3c4fdd47fff08f5124367d2ee,
      0x000000000000000000000000000000000000000000000000000000000000000000000000c43a07d8e756]
  | _ => 0

private def rem (k : ℕ) : Table := triangle 104 <|
  if k < 6 then rem0 k else
  if k < 12 then rem6 k else
  rem12 k

private def tree : BernsteinTree 16 12 := .leaf fun _ => ident

private def multiplier : ℤ := 36036000000000000

-- Check both expansions at seventeen distinct nodes.
set_option maxHeartbeats 8000000 in
-- Each node compares all 12 rows in packed form.
private theorem conversion : checkConversion 16 12 coeff controls = true := by
  apply conversion_sound
  decide +kernel

-- The two Gram products include all powers through degree sixteen.
set_option maxHeartbeats 8000000 in
-- Check the coefficients of both squares together for every pair of rows.
private theorem squares : checkSquares 12 7 controls rem facX facY multiplier = true := by
  apply squares_sound
  decide +kernel

-- Check strict dominance of all seventeen symmetric controls.
set_option maxHeartbeats 8000000 in
-- The identity congruence suffices on the whole interval.
private theorem pass : checkBernsteinTree tree rem = true := by
  apply leaf_sound
  decide +kernel

private theorem positive (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (mega9Dissenting finalLow s).PosDef :=
  outer_posDef (b := 3603600000000) (q := denom) (r := multiplier)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    blocks conversion squares pass hs (rows_eq s) (charge_eq s)

end Deviation

end LowCert

/-- Strict positivity of the 13 by 13 interior matrix on the closed interval. -/
theorem finalLow_interior_posDef (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (mega9Interior finalLow s).PosDef :=
  LowCert.Inside.positive s hs

/-- Strict positivity of the 14 by 14 exterior matrix on the closed interval. -/
theorem finalLow_exterior_posDef (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (mega9Exterior finalLow s).PosDef :=
  LowCert.Outside.positive s hs

/-- Strict positivity of the 12 by 12 dissenting matrix on the closed interval. -/
theorem finalLow_dissenting_posDef (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (mega9Dissenting finalLow s).PosDef :=
  LowCert.Deviation.positive s hs

/-- The shared vertex block is positive pointwise and its semicircle mean lies below R. -/
theorem finalLow_vertex_bounds :
    (∀ s ∈ Set.Icc (-1 : ℝ) 1, (finalLow.V s).PosDef) ∧
    (finalLow.R - ∫ t in (-2 : ℝ)..2,
      Quartet.semicircleDensity t • finalLow.V (t / 2)).PosDef :=
  ⟨fun s hs => (finalLow_exterior_posDef s hs).submatrix Sum.inl_injective,
    finalLow_R_sub_semicircle_posDef⟩

variable {Ω Γ Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace Λ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Γ} {κ : Measure Λ}
  {t : Ω → ℝ} {s : Γ → ℝ} {r : Λ → ℝ}
  {y z₁ z₂ : Ω → Fin 3 → ℝ} {w : Γ → Fin 5 → ℝ} {d : Λ → Fin 3 → ℝ}

/-- Low-interval forcing with the scalar, static and pointwise outer tests discharged.
The remaining inputs are the measure, moment and payment hypotheses. -/
theorem finalLow_outer_contradiction {ι : Type*} [Fintype ι] {x v : ι → Fin 5 → ℝ}
    {G : Square 7} {C W₀ : ℝ}
    (ht : ∀ᵐ i ∂μ, t i ∈ Set.Icc (-2 : ℝ) 2)
    (hs : ∀ᵐ j ∂ν, s j ∈ Set.Icc (-2 : ℝ) 2)
    (hu : ∀ᵐ k ∂κ, r k ∈ Set.Icc (-2 : ℝ) 2)
    (ii : Integrable (fun i =>
      mega9Energy finalLow (t i) (mega9W finalLow.c (t i) *ᵥ mega9Lift (y i))) μ)
    (ie : Integrable (fun j => mega9Energy finalLow (s j) (mega9WE *ᵥ w j)) ν)
    (idv : Integrable (fun k =>
      mega9Energy finalLow (r k) (mega9Wd finalLow.c (r k) *ᵥ d k)) κ)
    (ik : Integrable (fun i => mega9StarForm finalLow (t i) (mega9Lift (y i))) μ)
    (ip : Integrable (fun i => mega9Pair finalLow (t i) (y i) (y i)) μ)
    (ikd : Integrable (fun k => mega9StarForm finalLow (r k) (mega9Iota *ᵥ d k)) κ)
    (ipd : Integrable (fun k => mega9Pair finalLow (r k) (d k) (d k)) κ)
    (ike : Integrable (fun j => w j ⬝ᵥ mega9KE finalLow (s j) *ᵥ w j) ν)
    (hstar : (∫ i, mega9StarForm finalLow (t i) (mega9Lift (y i)) ∂μ) +
        (∫ k, mega9StarForm finalLow (r k) (mega9Iota *ᵥ d k) ∂κ) =
        ∫ i, mega9StarForm finalLow (t i) (mega9Lift (z₁ i)) ∂μ)
    (hpair : 3 * (∫ i, mega9Pair finalLow (t i) (y i) (y i) ∂μ) -
        (∫ k, mega9Pair finalLow (r k) (d k) (d k) ∂κ) =
        3 * ∫ i, mega9Pair finalLow (t i) (z₁ i) (z₂ i) ∂μ)
    (hG : G.PosSemidef)
    (hW : W₀ ≤ ∫ j, s j * (w j 0) ^ 2 ∂ν)
    (hupper : (∫ i,
          mega9Energy finalLow (t i) (mega9W finalLow.c (t i) *ᵥ mega9Lift (y i)) ∂μ) +
        (∫ k, mega9Energy finalLow (r k) (mega9Wd finalLow.c (r k) *ᵥ d k) ∂κ) +
        (∫ j, mega9Energy finalLow (s j) (mega9WE *ᵥ w j) ∂ν) ≤ C +
        ∑ i, (2 * (x i ⬝ᵥ mega9ZV finalLow *ᵥ v i) -
          (x i ⬝ᵥ finalLow.xi *ᵥ x i + 3 * (v i ⬝ᵥ finalLow.rho *ᵥ v i))))
    (hcharges : C + (∫ i, mega9StarForm finalLow (t i) (mega9Lift (z₁ i)) ∂μ) +
        3 * (∫ i, mega9Pair finalLow (t i) (z₁ i) (z₂ i) ∂μ) +
        (∫ j, w j ⬝ᵥ mega9KE finalLow (s j) *ᵥ w j ∂ν) +
        ((∑ i, ∑ j, finalLowLext i j * G i j) +
          finalLow.eff * ((∫ j, s j * (w j 0) ^ 2 ∂ν) - W₀)) ≤ 0) : False := by
  obtain ⟨_, hc, _, _, _, _, he, _, hw, hp, _, hd⟩ := finalLow_params_valid
  exact mega9_outer_contradiction (p := finalLow) (lt_trans (by norm_num) hc)
    he hw hp hd finalLow_dissentingBlock_posDef finalLow_R_posDef
    finalLow_interior_posDef finalLow_exterior_posDef finalLow_dissenting_posDef
    ht hs hu ii ie idv ik ip ikd ipd ike hstar hpair finalLow_gramResidual_posSemidef
    hG hW hupper hcharges

end

end Paley.Higher
