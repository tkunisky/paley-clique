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
# The middle interval of the outer certificate at 0.59395

All three tests use the degree-14 series of `finalMid` from `midforce395.json`.
Their other blocks have degree at most six.

For each test, subtract a small multiple of the identity and compute a numerical spectral
factor at $s = \cos θ$ by Wilson iteration.
The shifts for the interior, exterior and dissenting tests are respectively
$5 \cdot 10^{-7}$, $1.5 \cdot 10^{-7}$ and $1.5 \cdot 10^{-6}$.
After centering the factor at frequency seven, write its real and imaginary parts as
$X(u)$ and $\sqrt{u(1-u)}Y(u)$ for $u = (1+s)/2$.
The tables give the coefficients in the unnormalized Bernstein bases, rounded at scale $10^9$.

The kernel recomputes the polynomial identities over the integers.
With the rounded factors, the residual has fifteen strictly diagonally dominant
Bernstein controls on a single leaf.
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

@[expose] def finalMidLextInt : Table :=
  Degree8.readTable [
      [3528853735003389089199840, 19375308770700309338800000, 32794914219584643978250,
       -33562137131220168120300000, -22555282251709916634800, 0, -1037591473897507223660000000],
      [19375308770700309338800000, 106483856878467431237000000, 85096773710341038968000,
       -184386012378681332086000000, -5663036735658785623770, -196710188571149712767,
       -5700147919137316684340000000],
      [32794914219584643978250, 85096773710341038968000, 713492214040153840000000,
       5663036735658785623770, -490526865930764157810000, -36256397469877985876],
      [-33562137131220168120300000, -184386012378681332086000000, 5663036735658785623770,
       320881003188618299812000000, 0, -315739900518110521180, 9875956242339288311700000000],
      [-22555282251709916634800, -5663036735658785623770, -490526865930764157810000, 0,
       1447332516560632588460000, -5036217639426282221500],
      [0, -196710188571149712767, -36256397469877985876, -315739900518110521180,
       -5036217639426282221500, 1256111697085983809330],
      [-1037591473897507223660000000, -5700147919137316684340000000, 0,
       9875956242339288311700000000, 0, 0, 305319503056186980830000000000]]

/-- The seven by seven exterior multiplier after the pivot and exchange substitutions. -/
@[expose] def finalMidLext : Square 7 := scaled 7 finalMidLextInt 11879000000000000000000000000

private def gramWitness : Table :=
  Degree8.readTable [
      [100000],
      [-100000, 18213],
      [-100000, 18180, 19712],
      [100000, 14550, -6482, 18907],
      [100000, -19909, 20275, -981, 32711],
      [335, -32, 308, 17, 457, 100000],
      [100000, 12540, -6497, -740, -597, -804, 598]]

theorem finalMid_Lext_posDef : finalMidLext.PosDef :=
  checkCongruencePD_sound (M := finalMidLextInt) (W := gramWitness)
    (q := 11879000000000000000000000000) (by decide +kernel) (by decide +kernel)

theorem finalMid_gramResidual_posSemidef :
    (mega9GramResidual finalMid finalMidLext).PosSemidef := by
  apply mega9_gram_residual finalMid_Lext_posDef
  rw [← Matrix.ext_iff]
  norm_num [Fin.forall_fin_succ, submatrix_apply, finalMidLext, finalMidLextInt, scaled,
    Degree8.readTable, mega9Pivot, finalMid, finalMidScalars,
    Mega9Scalars.wExt, Mega9Scalars.eff, Mega9Scalars.zeta, mega9Den, List.sum_cons]

namespace MidCert

-- Keep the large kernel reductions sequential to limit peak memory.
set_option Elab.async false

private def ident : Table := fun i j => if i = j then 1 else 0

private def surround (q : ℤ) (X Y : ℕ → Table) (k : ℕ) : Table := fun i j =>
  if i < 9 then
    if j < 9 then finalMidCoeffInt k i j * q else X k i (j - 9)
  else
    if j < 9 then X k j (i - 9) else Y k (i - 9) (j - 9)

/-!
## Integer arithmetic for the three tests

To compare the two bases, we pack the entries of each row into a single integer.
For the Gram products we pack the coefficients in the polynomial variable instead.
Writing $B = 10^{61}$, each coefficient of the scaled sum of Gram products has
absolute value at most $2 \cdot 8 \cdot 14 B^3$.
The radix exceeds this bound plus the bound $2 B^2$ for the other side.
Thus equality of packed integers implies equality of all the signed coefficients.
-/

private def bound : ℤ := 10 ^ 61
private def radix : ℤ := 10 ^ 187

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
  every d fun k => every n fun i => every n fun j => decide ((A k i j).natAbs ≤ 10 ^ 61)

private lemma small_iff {d n : ℕ} {A : ℕ → Table} :
    small d n A = true ↔ ∀ k < d, ∀ i < n, ∀ j < n, |A k i j| ≤ bound := by
  simp only [small, every_iff, decide_eq_true_eq, bound, ← Int.natCast_natAbs]
  norm_cast

private def bernWeight (l k : ℕ) : ℤ :=
  (l : ℤ) ^ k * (1 - (l : ℤ)) ^ (14 - k) * (Nat.choose 14 k : ℤ)

private lemma weight_bound : ∀ l : ℕ, l < 15 → ∀ k < 15,
    |nodeT l k| ≤ bound ∧ |bernWeight l k| ≤ bound := by
  have h : (every 15 fun l => every 15 fun k =>
      decide ((nodeT l k).natAbs ≤ 10 ^ 61 ∧ (bernWeight l k).natAbs ≤ 10 ^ 61)) = true := by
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
  decide (n ≤ 14 ∧ r.natAbs ≤ 10 ^ 61) &&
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
  have h : (every 15 fun i => decide (Nat.choose 14 i ≤ 10 ^ 61)) = true := by decide +kernel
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

private def rowDen : ℤ := 1600000000

private def diff : Table := fun i j => 3 * finalMidRInt i j - 100 * finalMidHInt i j

private lemma diff_eq : finalMid.R - finalMid.H = scaled 9 diff (3 * mega9Den) := by
  change scaled 9 finalMidRInt mega9Den - scaled 9 finalMidHInt 30000000000000000000000 = _
  ext i j
  simp only [scaled, diff, mega9Den, of_apply, Matrix.sub_apply]
  push_cast
  ring

private def quad (J : ℕ → Table) (i j k : ℕ) : ℤ :=
  total 9 fun l => twice (fun u => J u l i) (left diff J l j) k

private def quadDen : ℤ := 2 * rowDen * (3 * mega9Den * rowDen)

private lemma quad_eq (n : ℕ) (J : ℕ → Table) (s : ℝ) (i j : Fin n) :
    let W := short 9 n J rowDen s
    (Wᵀ * (finalMid.R - finalMid.H) * W) i j = eval (quad J i j) s / quadDen := by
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
      (if k < 4 then left finalMidRInt J i j k else 0) * q)) &&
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
    series 9 n X q s = finalMid.R * W ∧
    series n n Y q s = Wᵀ * (finalMid.R - finalMid.H) * W + short n n K q s := by
  simp only [checkBlocks, Bool.and_eq_true, every_iff, decide_eq_true_eq] at hc
  constructor
  · ext i j
    rw [series, of_apply, show finalMid.R = scaled 9 finalMidRInt mega9Den by rfl, left_eq,
      ← Int.cast_mul]
    refine (eval_eq (g := fun k => if k < 4 then left finalMidRInt J i j k else 0)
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
      mega9Outer finalMid s W A := by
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
    show finalMid.V = chebEval 14 (fun k => finalMidCoeff k) from rfl]
  ext i j
  cases i <;> cases j <;>
    simp only [submatrix_apply, hl, hr, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, transpose_apply, series, eval, chebEval,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, scaled, of_apply, surround, finalMidCoeff,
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
    (mega9Outer finalMid s W D).PosDef := by
  rw [← outer_eq hq hb hc s W D hw hd, chebEval_eq_bernsteinPoly _ _ q hconv]
  exact (checkSquares_posDef hq hr hsq tree hp s hs).submatrix finSumFinEquiv.injective

/-!
## Shared Bernstein controls

The leading nine by nine block is common to all three tests.
Store it once with denominator $3003 \cdot 10^{24}$.
The remaining rows of the lower triangle start at offset 45.
-/

private def vertex0 : ℕ → ℕ
  | 0 => words [
      0x1ca743bb01014ded963012be9ec1eed4442002eda72d58f681426cedcd040117c36fbf5937bf1246fad8,
      0x57bbe5452af7b0ea408205bd8f39433513dc289cfec03f8f01ce2697b4e1c5c4e42907ffc41c021eabbe,
      0x31fa209ed7197828cbd41f6ec79583f4b22bace6be1bfea063c660812a6b8552254142a72ac1a0100205,
      0xc4973a48d2a054400070d7b60a9c8f1cacf85407ff4c7841d0d07bbf56eb28e10002da0fdbe1c217ccfb,
      0xffb355c0b0235c8b349560d87ffc281ba2bb6df3a3b339ac101437a8d54fb386f579a17761ffefe2ec9a,
      0xac0283b9a806408848a4adb46eb1979d1500015c71fe463cf495b93fef1fff431baa2c11f26e4e570e03,
      0xbb44198e88573cc369900021179292b35463e04135d200263433c4e7f94c2a4fdb93405e8629121f2e06,
      0x38d8fff801c4691db1c7e98d516a2003ef90101f3310546aafbf940002555bef94614e7a0ead887fffbc,
      0x5400295a7989e1fffff45753de5a0929aec7ac3ffe7f01197a4ace5b9deb0e080a4fcc2e0379ebed84ec,
      0x031486681b9fcf57fcdb4683ffe4bdcbd6bed53556530dcb7ffe684c08eed900c346612f0fffe74d4dfe,
      0xf39b24d43fc3bfc3610af5e90c971d2608098435b7a45efe064815ae80fff9d72dfce03c1f5ba7038620,
      0xb4e4564575d6a7ed6f7ffe4a47a14d52081032b8e78fffff8203fcca6aa411be7cd1ffc7e2594945b779,
      0x7da800e66d2b4e52696f6cb62c6cffad7e66131397a571da1f2e9ff7617e7b6ba515b196a888e3fe57f3,
      0x0000000000000000000000000000000000000000000000000000000000000040dcf3d4e3500749f5acd8]
  | 1 => words [
      0x1888ba1c4100f7961b51649a4d9e4b96382000638de8598074b7159d400400fd04472b14a2837d3b65d8,
      0x3bd9c143cd3bf0e4eb4200b1f57cdc53ff46820c7ed03fa8975b82320dfe003cf16707ff040fb6e37751,
      0xfb0e1f6804856d0a112eb896fc7503fa32631494df23cb480b12c080193b69df3897035f9c8d600ffcde,
      0x505389c62854ac400248b1a96971faba1fde8007ff71f6a4dbf1f7defd43077100030d9eeadd1efe9fa3,
      0xffb01da0d605aeef6b1a0b787ffc8392f705c285746c540a10159e6cce7be4cc5777c2340200045c33b8,
      0x629f46ca08066ada2b1a37900b8e6d01cd000b83e17ff8a5a338f5505e200098dfcc2a5aa5318b4f6603,
      0xb669fbd7f61425e680100028c7acd5f780475a8380620026c0461512ffbcf57d5670405e51d312372fa5,
      0x9ea0fff87480754a346a87e5d11b2003c09fda988532534f12ecc3fff045c382a8e344ee109b28800074,
      0x4a08de4cb82182000252b5499add92ba8987303ffe9e6e0f9cebbe51725468080a4c75d870807a69f425,
      0x03079172750acb9a6b22d443ffe5a0983297c75c059fcf7680064b7e41fa9b2a34a350f61000233c0a73,
      0xc865f0343fc422426bc9d3e164227fb9080980f4477f1162fbf7be0850fffa1e2edd4be5ce43af31e420,
      0xe839c01bbe138a60cf800751a9c5248aa419cb9f6f100068e80ce092af86d129eb31ffce0b66227ea1d0,
      0x7f4800e418ef90ae10f3781338c0ffadc71b65db517a23e2d8b11ff74274d3f6a36872948e4b43fe5f2d,
      0x0000000000000000000000000000000000000000000000000000000000000040dc92c344c71ab4803f63]
  | 2 => words [
      0xb619e3458100e5a588547a45155c81e70c2002c3c8d4c5838182b9f1a304014964b520441ecf85677118,
      0xa9d270fe933a7619080205641a9f173edeea6632ade0401029c36f0d69de8efd2ded0803c48441603ab8,
      0x27b2218ce382ced1a873fc35beec840f1f05ff1e9be1f2921ae92080ac6bd9e3a797ae6a5e0640100711,
      0x8f35db345f2de43ff789b7eeec11be9a0e3b7407ff17b043fd328242b18a1780fffa7a3413490898d5f5,
      0xff96432e5ced5ff7894456d87ffabdbc0f460d0052646eb810176401a23aa6a6b091c7bda20002d3866c,
      0x31f7bae668069339ffa08742f479d61f04ffd7ba39669171ee590c0d3d1ffddd16c414dade15fa039603,
      0xadd72574827b33e7069000332b14d9e614cb8fdf14f200254df392917e0483ae2b1d405ec98331f0ef62,
      0x5668fff7923fe349c72c40f977642003b6eaeafac99e2e79c3ecf4004230310e56d9e41c5e36887ffc27,
      0x0d0ea699217721fff615630f5488543e8ea6743ffe2fa2a7e4feb199ddd7b2080a555377b6425cb1cc16,
      0x032ba05a52e2835a8488a703ffe4725a04b00535633c7c717fe9491e4e49e53b98ca491d0fffaea2bbdf,
      0x583db8b43fc2ef0e2d3fe2fdaa83031c08098b489cd18502e5ecebdca0fff947458dbeb09a0b1a644a20,
      0x0a1ae145d00c7a9ff77fe562061033e07281653a3e8fffb73e27b8bf52b4a2334211ffadb4514d1143a8,
      0xdae800ea80ef29bf39bb6df93fd4ffad9f1ff2f6b70898f4e7139ff761382fcc25c9ae9d6db1a3fe688c,
      0x0000000000000000000000000000000000000000000000000000000000000040dd421d46dea571fd741c]
  | 3 => words [
      0x286a655ec100440f96a92f4ceb085f52001ff5be9023115e0e6e37dcb60400807c76f8875e5538500a98,
      0xe298f72774b6d12528c1f297a73ac3977370f6d87e703f798aad8c8a5632722213cb07f90251550444e0,
      0x1bb61b9390d20ebea5712c7a396803e584656ba735f85b74d6f5807db5258e299d3d5f038403600fea07,
      0xbdaaccf519273c400b840d0b60175ad63c52300800a55556bd7347b040536191000b2aa8ec88f96f2fab,
      0xffbbd46ad270c0373ea2e9787fff31f36732137e9ef8d246101827dce886f9373643f0114200434e769b,
      0x4cc3cdedc806b2ed9dfefddeb4d40a6dfd005662ca9016f7d0609368742006caabecbe5cb0025701ac03,
      0xed9a9143bc10f956c110003b719b77711f9b20ce2c820029a27c326b2031279379b2405db0edd2c32dfe,
      0xa530fff9fec0c369f0365e8074452003458c3cee5f8664716bbfa3ff651f871e0af459ca1ffaa88006bd,
      0x977bb312fe0ac20010a6f82e7b7504fe8d06b83fff4958630e9b99d10dd054080a3cfcc8d210e42e8278,
      0x02c8eeee30050bca2c0f9443ffe9b5cc0365e03ccdc251b48036188b826d0d114e35a864100114614f10,
      0x0fa494343fc632e7ffd201d9e648aedf08096fb312fb26e227f6fee370fffb8a61ada22fc6f18020f420,
      0xc24426f37b2e8e69e7804b6b66d3c0d2415d0b94e2100088141aba3c87ee891ae572000e84f5b7bfe633,
      0x6b8800d8d5b271cfd462b2337d68ffae7bdf3b681806c08e4e6a1ff6f647260545d2b24494de03fe7041,
      0x0000000000000000000000000000000000000000000000000000000000000040db0edca74f752e05f9ef]
  | 4 => words [
      0xa75d0ad00100981c9ba15f2053eb3a4854200861bb9c56a4e957bcb8b904023e1f3e220513d8902a7858,
      0xa13650a64acba0f21f82151d3a79e61201795a2ce300414afeeeb90bafe1be574911081202c4a9429df9,
      0x96ea290605b90212e5812a4e975384438e345d2d551353a83063e082eec9a6b9f1bc167e3081e010290a,
      0x95326ae13317f43fe30ad136b61dba0ec1693407fd77045f34ab33491042fe20ffdcc4f08690b38107e4,
      0xff4d485cd371c2c632a481d87ff4e712abd344ed50974ac4101b500ec27250d267c5795be1ff5a36d8e9,
      0xe473dd7f2806c66e76741408230e7cedf4ff65e0c7a1e9a1e9241016eb1ff23c760002c11411b4297603,
      0x4defb50d09503e5af3900017958a52714ab1d5f41012001f5a1b6909d546d1b4d24740605d2eb1b21c36,
      0x97f8fff49a000e82a25e6e94ffbe2003cf63826a7b5b63c911a454013961df616eff45777662887ff130,
      0xf74031c2dc1c61ffd75c9e1eb6e59abde5cb3c3ffd100624dfe3c8ff6585f6080a714d590c557a17078f,
      0x03a0466c58b01e0806f11183ffdf6735980a8c70d2b444377f912f089a29f24e59cc188b0ffe01fa7286,
      0xd5c864943fbf6118776015a8a9e194120809ab57ba890fd17381508cc0fff6a97b2fd85bd6c766d61e20,
      0xc2c174ea5588e6819f7f61fcf5fc4af8b5d15baae58fff01e0292d2c2a54615b8951ff55695c522710a6,
      0xac2800fe85eefb155c2a0492a93cffaccca32e4e88150cbb48489ff7d65d0e8816f4f8863f3263fe817a,
      0x0000000000000000000000000000000000000000000000000000000000000040df8c7c6f5b70a78abd6a]
  | 5 => words [
      0x621779e140fe88008d533cbfaabf8b6d481fe3ae33f18ab3a2b607f26c03ff9f008c93333fd10648b058,
      0x4fe57f23a803e1f9be41dcb3df98681c52d8fdc376103e59aa3c1b7970cfe42fdbcf07e2c3f629039d2a,
      0x951e123853063a1945f1fcdd651b03812d162011da55ab480880407acef481c2b43094fef6bce00fcde3,
      0x74bbd7eee2234c4037e31a7bb6c9d7aec53e800801b3c37a9ba7585a4d18b5b10025c2c654296933eeee,
      0x007af3c171594769142c6e78800a756ae3dc49ce5ed4a1c21019848aa0659e00223b807a8200b000cf45,
      0x12932cb98806df84bbefebcc5955f0742d00fce41c10f641c6b744218a201420082b528ce667cb6c4204,
      0xed37caa194ba7096e21000457d2d8cf07fb2a68908a200336735acdec8a025778bf4405bb2ebec931c4e,
      0xa3c0fffe072535501268112359cf20028291e02dc6d6bc5d3b4a83fdfdc78ed63a5b51dc4ed92880175a,
      0x0201fbf41fcc020040357c9d8f90180a0093404000d3a194c72aad534acac0080a14fe5ba070c79432ec,
      0x022217550c5f6fdb14303443fff3d9ed385b2865f37faef280b75703cbb846e330f9d152100332309b6a,
      0x664bd3b43fc9a381523a6284d04be9c5080941eb9b07bb8b0bf1b99890ffff4c6347078fd5b77edb0420,
      0x2ba3725035c69c861f810286354c4ce41aaa9db8d51002f4ec86d4221a00ec1d51b2005ff172ffd4cee5,
      0x57c800baf0b9baf39bc3c4861310ffaff27a2c7dff1a79d549c31ff6556e898f1b89fa8d9270c3fe849e,
      0x0000000000000000000000000000000000000000000000000000000000000040d78295c38c8c15a248c0]
  | 6 => words [
      0xf2ecd05a81024d20b11df72c97437b621c20213b98a2bd8f7feea2730f040449ae44096f28be551f3098,
      0x71aaea8855014df9970234a8fd4fbfa4ca9f4552222042109c13317f73f6f58a2e150820cb6e557699e6,
      0x8e22321257ef0bb84a0c94cf702a84a2c9cb3261d2897f448156a0879f0f1e7536e00afcdec580105243,
      0x8987bbdc7428843facb1351a063de57d4d939407fc52cd7e334203788e93a0c0ffb7c67bdaa40360d296,
      0xfe52c408929f459ea943c5d87fe3e6d8fd426e3e2fa93850101eff80baa485dfd71eac7a21ffc805cd36,
      0xb92f35fbe806c7e909cdfb0db79b0f7be4fea1cd277419fe9737b936391fe79329d4ac3df42f3e249e03,
      0x334ae8ad478453365090002e3f93d4818b830b324f320013b76e22656560325cebd140628ea262824a65,
      0x4588fff021e9d5a5396c69539a7820042faea6a145213090ed01b402c14455dc1dcc8f89aea9887fdeec,
      0x978c2d076b39a1ffa40d7d6044143d236eb4043ffbdb143563798d8c97899a080a9b96fd17e72143377b,
      0x04506eda4a91ba1b9225b203ffd88b2ac5f0e3d4854e60dd7f068b84889f35814579ab790ffbd2aa8910,
      0x43ff8f743fbe123e474977c2d801c9880809db6433a6a9b7ee3dd3aee0fff2b4d16e714ac29d0858e220,
      0x5eb0b88f7529657a677eaaea389d93ebe1dc5acd3c8ffb13a78c1bf8d794d2bc7291ff1c59ee6df95057,
      0x0968011e70be17b5a57bd8abfea4ffab2c286f73bc862187216d9ff89e596ec31f3fb8c1b3db23fe99df,
      0x0000000000000000000000000000000000000000000000000000000000000040e3082327769fb1a733fe]
  | 7 => words [
      0x92a86323c0fd153d3b515e8f906deea2101fd93a5313aec2addcb19e6203ff70a96e5b90feadf7299718,
      0x42cdaa1cba88a419bbc1c5e44d150153c66fb33e49b03dedc2b3901a4d44c1d261f307d72f0bcd972681,
      0x1dc60c0636c4dfcab44f5dbefeee0350958656ca854a409cded300773e2fdc2687844624460ae00faa9d,
      0xb5729bbb6c32dc40577cf03dd21fdbdb68e97008023199f26ef86735075bc7d10043e541b55dea426e80,
      0x0146c9cf533f9041110a5e78801a784fb981556c53a420fe101ad8661e28dc44e25f7017c1ffe2bc3c16,
      0x56c6b8a54806c6b39ddc107327aa51b65d0189828e6ca8443609a3d8e020184bb6330593aa9721a31804,
      0xc093cf2eda4f6a0c0310000dbc988fd8187ee6013cc2003d886d831a84dcb5a20bf6405a2c2972d9e2a1,
      0xc2510000f0177945d07fe5d055b920020aaf733f82541d9c7d6963fcee7224628ef35a0b546ea8802418,
      0x55877989502542006740fe42480b196f8452c840012702a57fce0179b7ca6c0809f91d1672946412ad72,
      0x01af44ed25a0cd925efda043fffafafa08e3fd8517ce6af0811327df46f7bb45fab11fc010049bc2e770,
      0xc8a2b5b43fc78b4b1256987bae37d7eb08092227c2b59a5f6dab9577b10001ed542b0a8c950e8cfdf420,
      0x606404baade6aecd7781773c80514131fbfa88d9a81006bb7efea441b41c2786cff2006a22572b302ec6,
      0xdc0800a4e5ae0263d8dce1d7cfb8ffb12008c7bc80f96b3aad5c1ff5dc2d01ecab99d78a71d383fea438,
      0x0000000000000000000000000000000000000000000000000000000000000040d5396914b5e2d61872f6]
  | 8 => words [
      0x74df61e50102b1b1de25d78e205d68fe6420265150f7880a47c22f38a50405145b03a4f83abe15bb39d8,
      0x3e6e65209f46bacf7e8238dbde31c6839ed97389ef4041b193d4eec890cf9f211579081c7e0a3a317426,
      0x1bda3205f81e1c84ed29e245b8d1849c46baee935e533356dae160888cb2b61bbe214e94b2422010508b,
      0xa9fa89c7a7e9943fae7ed76968b003ba75849407fd11f10da1f9ab649c5ec360ffb2447ee36d830106ff,
      0xfe1c10c4b4782ac2531286d87fdc30f8fb881e690d5299dc10202300d780350c6785ea40620044c07915,
      0x8482c2d4a80696fcc54a47548385dd9ad4fe95456255d04d821eb994671feca79eea00f374c98c0cfe03,
      0xafe5e19111ea96383d90006f0a51be1ddf3c6884fa5200110ed7e572031b50f9727b406263dc3012f2b6,
      0x2718fff0140557b9efa46f4717922004292226a65202a67e20211402d86708f81458f8a2a883887fdd87,
      0x03daf18ffc8ee1ff9b7198cee80a369f863ecc3ffc4488ce6b40361275325e080a9c564e2a587f7c9386,
      0x0453b8a3776d4aee026fb483ffda512e5bdfc20c455d0e237f041f8a97e8ba30a7c44de70ffc0345bae9,
      0xe90d60543fc2c84f73442727d4f2a4fe0809dbf08408ed99cacf77b300fff29f158c7ddd4ebe1e5c7620,
      0x0805c6c1bfd246b24f7eac12a27af26f354ad103a38ff8adfe506169ae55e9141dd1ff42dce35dcdcf39,
      0x0aa8011fcdbc3ae64553cdd0960cffaade5e1fb835a0e5e629229ff8b5c57e8cde1f24a1de7be3feac94,
      0x0000000000000000000000000000000000000000000000000000000000000040e2fdd903ca81486d5f31]
  | 9 => words [
      0xcc23dea640fdf8b0b3f3c8c4c346fe4a581feecdc7267cab86417a08980401d50cdc6bfc13619460fed8,
      0x055bd66a2b304f443141d533d89340ee1e5c1f515d503eb1164266e7b8ed52ab3eb707e4261dc2b600f4,
      0x2c2e1294305ce28b10b0559f96410394c51fc88827a3baf4cf0dc07950f8daaa2a3dadc14c1e600fb6de,
      0xd6fa4de9c6ffec403b1d1d7660c2b7a297d1000800a153f06428aff27c7c5bf1002200bbf6682173c0c7,
      0x00c6c4ca03d4485844ba7d788013749677434c884beb467a101cb7cbfa8dadce8e7dae9101ffb7a3e1e8,
      0x2973772908067114f78b9d2b8a8b40368d01179fc540d5591ceef64bb6200c7bfa7c247bd19947ea1e04,
      0x50669259e8903bcb440fffe73d13e6cf17f13499f0e200374adb28f3abb3c5824878405b695697581101,
      0xa8e0fffe42c3900ce1f70962bc0320026f65f452c57ff59b4af843fddc05aa30bb24d4d02cf328801952,
      0xe7a3f5dfb3d682004bd7bad23265e1c59f6b504000096d03e0334b815a0618080a13e703ec907a5bcd7a,
      0x0220029cf50a04771b3ac443fff7913e6967e1646d68296e80bbb284243ec9ace90b27ae1002faf16170,
      0x502441343fc3e59db252e5361b8c10d10809411e8f87da58752601d0d0ffff6ad7b8cac0d08bfbd7a420,
      0xcf8f0a1ee1494b97ef80fa53b886824ae63ba4f5bb1006bd29bcae23815e833c0032002c0c27b29d5412,
      0x904800b8afed40c1b967e6e28960ffb0423451aee0dda0fa13d51ff64fd1b51a1d2a1fc797d643febfbc,
      0x0000000000000000000000000000000000000000000000000000000000000040d790b9625319081c01eb]
  | 10 => words [
      0x4a85b96f8101753a193078e642a68dc72c201c72b7e7383facb90d897b04052539a98385008244a1b418,
      0xc35349f6834a6bc7e6021a2f0e49431347ff8cc9ce6040aa3f2daf296641ba52f7bd080c27c72430c940,
      0xce92287243b6939b0f9c5176b0a884410f9a279d063c6a12b6242083f1ce2e273bbfade63f48c0101ae2,
      0x659dfceed1a5243fda9c8c8ed3d0af41b13e3407fea32ac70b54db0df1802a00ffd9702f81d9300b8d4d,
      0xff07049678c86c13249ea8d87fefa85f55639549183a09e8101f637689ec8aaad0f5fed6a20042e989fb,
      0x2661ee8168063633f271772b1d34c97cc4ff4f84b663b4ca3473e3cab51ff94582e316c044bc98be8603,
      0x0a2bc54b44766657da90006c8b9fcdba0a6acef23972001d5fceb783573f96bc210540602e7ddaebf962,
      0x84a8fff47b0d88b4a2707753a70c2003b5c848f155244ba1a91e740155219f02064107d3b568887fef42,
      0x00bd0f56e5dc21ffcc8f69a0d7a96a3d20e9943ffd55c6e7922e7e1baa3402080a727380e8ddb28ca034,
      0x03a4cd8f6725e1b8f91c4503ffe4bdb0c13c06611bcc87c97f8cf59ab72de9be3416dbd50ffe552f574d,
      0xdac03e343fc253b3f55a57841fc27ff40809ac164ccb4b6fd0f9ec8920fff68952fa39538e97a700ba20,
      0x04d5370c665ae191577f6c17e3b2f715a89d19707a8ffb9111d6987e60064aadab11ff82530125c16557,
      0xc7e80100a26ce51849c4c18a0574ffac5f5d7b150b78354d2e079ff7f5fce345a344764659e4a3fec41c,
      0x0000000000000000000000000000000000000000000000000000000000000040df864c636ea9cab126ef]
  | _ => 0

private def vertex11 : ℕ → ℕ
  | 11 => words [
      0xce062fe8c0ffb181150b3593c26d59e020200d268f8ea4d28df461810e0404a588b6ebe7696b5b622798,
      0xe24155d9514337d82ec1f1ced0cdbc2f3f17321194f03fa097593d7bada39e300a9b07f8f12a103a6822,
      0xf6d61bf0331accbb055e1c25ca7403dfe64c8a8f74fce588c850807d9236294bebffa2d96d08600fdd96,
      0x885ad73276f47c40112924baefdfbe9898ab3007ff6d27d3f2f97554a2353610fff88e8486e67c19a803,
      0xfff0b237151660846e278f7880016ccf8b73c9ba7f0ae0b6101e0fda1f81155654123e8e41ffed725d50,
      0xc4d155bcc805fc84456918665e745756bd0059c48255eb74762e6ab74c2002d43788d92af1b85dcd4403,
      0x7ec27a8d43359269c510000a86a0660abc8a10324d02002b3d8d1f6064bbcf98403a405d937726621ef0,
      0x7f70fffa19430042ff574e06e0ad200317b8a88ca3f58b2fafd323ff571c60ae3c5b9ef3679ea88007c0,
      0x2d88f72f959fc200176e3417c79dd38a9b42d83ffef4c791943bde3054ec84080a3c47808cc076878a4a,
      0x02c6999922da7500a09c8c43fff12ca90a5cc85b992f6e2c80388b52f8a41f5c072e9d1c1000d205dd68,
      0x1e50fd343fc476f19e76a39064b72bf708096f27adc3e4d91712b8f3f0fffba040ea7897dd514745f420,
      0x56e52c1ebeccff7d878048dec19646cf3fc5aa5b6e10029251b83865d1b9d68c8271ffec177598dae38f,
      0x0c8800d774c4194be2669c7e9608ffaeb1071d66112ac2760fce1ff6f6dba4804a2cd90ad74903fed3bc,
      0x0000000000000000000000000000000000000000000000000000000000000040db086c9ef85d42668b63]
  | 12 => words [
      0x9aa550fa0100e1719c2ab2698dbacdc6742021028a27bb56ff51a4cd9104065a40bd05cde2afbcba3f58,
      0xdb81eba9ebba8682dd82052a2b3bfb6f8e62642243804034532ccf6af0e1d4920d61080725b0b13fed31,
      0x34ca2190e4f5fd32410af1f9e70f840839582f4deec25218543ee080968ac70e7e3bfbd1170a600fffe1,
      0xe8a22ecc5065343ff66d85877d0bf414ff7a7407ff216216ddcd34b32b6098a0ffeb4e78d54f8070d4a0,
      0xff9645d01a56cbe4e63e8fd87ffc1525e422c4d8491f9af4101eb52aaf5d10c9f4cda964e20011fab573,
      0x775d477a2805bc6bbe4135cd4cae5db3b4ffd9b8562eb7d675fa8502631fff074976172e55430da12603,
      0xc90f61c940635354479000426074fe36de3ac9ed349200253cb73f31f0dfc9d2522f405f092d59affc08,
      0x2638fff76beccd22d9ec167b18e620037ffce2dd3f4fc8c41815d40047534407cb5d08899cd0887ffc29,
      0xe2c7402280e161fff36caef36268e950a8125c3ffe2fac5d11c1ff3740ce46080a55b3143f273cc98948,
      0x032caa13b733b9a2a3188f83ffec99698f00b56985cec98f7fe88308ce3bf25605b4e1430fffb4b6a1f6,
      0xbc4d50143fc227da965a820299d75bea08098b9407185e19338faaa140fff93cd80c93b679d58dd58e20,
      0x32793801bb68c0bf7f7fe47a3f341fa239a01716218ffeebd7bcc5b90737a9353a51ffb1eab7bb1a01d0,
      0x592800eafbbef2eb387b40f8a2dcffad9833dfa4a7faa5f956bc9ff75cb0a7985fee9555b4e563fedbc2,
      0x0000000000000000000000000000000000000000000000000000000000000040dd34bceb34fdc665502c]
  | 13 => words [
      0xf9dd546b4100f67430a394e9d58e8e7d682029a580ce8513af8e613fc404074889d7040760aa6b605158,
      0x12c8ddba05b1ef6cc441ffced036f26bb99e3a55549040326bc7a2e3bd2b6d74de1f08092d2b2dae3a47,
      0x743e1f4280764bfedc54fb5a4ae703fb6909adc442a51d5c77bb407fd1f3989f8e47027467b9e01005ab,
      0xeea30120433a8c40002939b13515da029a660007ff3dc8cf1b753ac2c1a01a30fff1640d01bb1134bdb2,
      0xffb659e175326053739c58787ffdacf3c68bfca08ccdd632101e803dbde1b1a56e3c95b781ffece0383d,
      0x076561d888057c3232c6b1bf59dec5d8ed000e10747e6d382d36aff8e22000796969d7f6fb4d07387a03,
      0x52384cc463eccbcca610002731dcdea17a6988cb79220026bfda2d05222b369281fc405edf0a301f777e,
      0xee00fff85a3ab2be06d366f997b720037700353badc7ea4700d603ffecec056fb209601bf4a928800098,
      0x8c25858d1a41020002707dac8a485c033ebf603ffeaf532b854f089be3ac70080a4c091035cb565210f6,
      0x03044f05692be070fa71e443ffef9c04a9493e845c4d5cea800646ef56653ed74352340a10001f470c5e,
      0x884070b43fc3d3dd7bff8787ac2dd0dd080980d03cfa621b42f4c33110fffa278ceb9a6cb83b4c96c420,
      0x09e83ee5d9c183563f80067f17490d9f81cc70c92110005371e013d0ba9cdb6ef6b1ffcbab6b17910f69,
      0xe8c800e39ff09af693b0fd344bb0ffae150ed146b483c64c6be71ff71ef08cf545dee6f7e4fbc3fee755,
      0x0000000000000000000000000000000000000000000000000000000000000040dc71776ecbfe0fef96c1]
  | 14 => words [
      0x4a92d6848101d439f19fb7b56c75ece63c203d3be4e0be29557fc0d4e70408dd8310f72f0d7c6bb7fb98,
      0x7f7ce0c0b64dcd847502062756084114871e352bd2a04093349a45d3b0a3a5fb4ee50812feea260ff511,
      0x5d0220a6244553370b0392a9bb66840e528be32d076666fe7a51a081686a813b54cf0a21a59800102cd3,
      0x287b3ab8fcf3c44000c2c519c7e2d744db2b5407ff90ce945a0ee7199509d340fff9c4d942f29da6c7d6,
      0xffa92bc411144f19f8ac1fd87ffd0534065fb5df7b701780101ebe8935b53692bdebcc1322001ffc3d96,
      0x78723836e80539729ffee68cf3025331a4fffb2c10722c4d2c566714b11fffd81e4f0cb4e7ceb4b0ce03,
      0x1937b293b5022444a4900029da36f6f6689b57b813b2002578b08316fd2f6671e0b9405f6ccc4742b089,
      0x53c8fff7ef94b8e71c4e3ce11d2020039594fcda1ce21f784d233400063ec90b2170c2020233887ffee9,
      0xa6e4fc27e75ea20000cbef4dc78e6cceaf37243ffee3f244b33fe5ef9174ea080a4f1da7c17fb14b2a4e,
      0x030e57b00429f24ca1bdc003fff032c2d13e5652cb274f357ffe9df311c127a00e90ba31100023ed186d,
      0xa20efcf43fc48c52bad27bf7a146326008098443ce9c9b9cd43d2deb60fff9dea5de07db99e95f1ad220,
      0xd8a58628f4c06d24c78001a2a776ffeda193d7f6f890005f6404351ab2926acbeb91ffce74e469ed1d49,
      0xd66800e66f431036629d02300444ffadfa1d68d8cf998a6f61e19ff71514ffc7ee24509a7e4e23fef3b0,
      0x0000000000000000000000000000000000000000000000000000000000000040dcccd4e75f4bb7709752]
  | _ => 0

private def vertex (k : ℕ) : Table := triangle 99 <|
  if k < 11 then vertex0 k else
  vertex11 k

private def borderControls (w z : ℕ) : Table := fun i j =>
  let a := max i j
  entry w z (a * (a + 1) / 2 + min i j - 45)

private def assemble (scale : ℤ) (border : ℕ → Table) (k : ℕ) : Table := fun i j =>
  if i < 9 ∧ j < 9 then scale * vertex k i j else border k i j

namespace Inside

private def denom : ℤ := 23881518654671469792000000000000000000000000000000000000000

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
      [217749747410254353861170847246477986366306844260872399397001,
       -63394837349697007868094122281485291020238564000000000000000,
       33999620163630937992984624295435063240797343680000000000000,
       1586182747934994551778622684082460770354580120000000000000],
      [-63394837349697007868094122281485291020238564000000000000000,
       18647488891668814447804587898351533496134713608560000000,
       5597064543019437383938395205846593600000000000000000000,
       -11351995025610943200335348575842416640000000000000000000],
      [33999620163630937992984624295435063240797343680000000000000,
       5597064543019437383938395205846593600000000000000000000,
       8428333694943705269947653694855513920000000000000000000,
       -6747441208313492470708221211238163840000000000000000000],
      [1586182747934994551778622684082460770354580120000000000000,
       -11351995025610943200335348575842416640000000000000000000,
       -6747441208313492470708221211238163840000000000000000000,
       9525204233729224472396005527480234240000000000000000000]]
  | 1 => Degree8.readTable [
      [-411693047676382962363767616648810524907784762382167878848000,
       1439642801480871668153719993437328766768640000000000000000,
       -22044078139564240632132219921279968954304000000000000000,
       -34566746760194532262660034978450430876672000000000000000],
      [1439642801480871668153719993437328766768640000000000000000,
       5784198493907790980970433441891896960000000000000000000,
       3759765670385306678208212617885752384000000000000000000,
       -4649833840257227088516055554435888000000000000000000000],
      [-22044078139564240632132219921279968954304000000000000000,
       3759765670385306678208212617885752384000000000000000000,
       758569028774211411793744269838243968000000000000000000,
       -1338763348052100110122043362672250880000000000000000000],
      [-34566746760194532262660034978450430876672000000000000000,
       -4649833840257227088516055554435888000000000000000000000,
       -1338763348052100110122043362672250880000000000000000000,
       1938941724947906046179585231816117760000000000000000000]]
  | 2 => Degree8.readTable [
      [424700851529016551439055772887846765777596230272000000000000,
       134261603789619151853962650594873931756800000000000000000,
       -38467884791877068171619189486929389212480000000000000000,
       15732655973527626104088729436792334727360000000000000000],
      [134261603789619151853962650594873931756800000000000000000],
      [-38467884791877068171619189486929389212480000000000000000],
      [15732655973527626104088729436792334727360000000000000000]]
  | 3 => Degree8.readTable [
      [35510461106716543352385333947968024687703354688000000000000,
       -89095044810686368068779030024524877871360000000000000000,
       25331600132716278201375300166042988882496000000000000000,
       -31752251829490559063683607817685642625472000000000000000],
      [-89095044810686368068779030024524877871360000000000000000],
      [25331600132716278201375300166042988882496000000000000000],
      [-31752251829490559063683607817685642625472000000000000000]]
  | _ => fun _ _ => 0

-- Normalize the sixteen entries of the cubic charge before adding the quadratic form.
set_option maxHeartbeats 2500000 in
-- The simultaneous entrywise simplification shares the rational calculations.
private theorem charge_eq (s : ℝ) :
    short 4 4 charge denom s = mega9KI finalMid (2 * s) := by
  rw [← Matrix.ext_iff]
  simp only [mega9KI, mega9KStar, mega9P, mega9Z, mega9J, mega9Fee, mega9Iota, mega9Border,
    Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Fin.sum_univ_succ]
  norm_num [Fin.forall_fin_succ, short, cubic, charge, denom, Degree8.readTable]
  norm_num [mega9F, mega9K, dotProduct, Fin.sum_univ_succ, finalMid, finalMidScalars,
      Mega9OuterParams.eff, Mega9Scalars.theta, Mega9Scalars.eff, Mega9Scalars.zeta, mega9Entry,
      scaled, mega9Den, Degree8.readTable, midTarget]
  repeat' apply And.intro
  all_goals ring

-- Identify the nine rows of the map in the cubic Chebyshev basis.
set_option maxHeartbeats 1000000 in
-- Expand all nine rows at once to share reductions of the zero entries.
private theorem rows_eq (s : ℝ) : short 9 4 rows rowDen s = mega9W finalMid.c (2 * s) := by
  rw [← Matrix.ext_iff]
  rw [finalMid_params_valid.1]
  simp only [Fin.forall_fin_succ]
  norm_num [short, cubic, rows, rowDen, Degree8.readTable, mega9W]
  repeat' apply And.intro
  all_goals ring

private def cross : ℕ → Table
  | 0 => Degree8.readTable [
      [1120696138293400573561211534316111230223768000000000000000,
       -4307747066844547787547102670640968437456000000000000000000,
       441035092319359458541114118551502973196800000000000000000,
       -136318823645082145558132469442625959748800000000000000000],
      [-487290273647550397347923307138709530114462600000000000000,
       -982374096215875784237909705496252837468000000000000000000,
       66767435037585053482563620543220744499200000000000000000,
       -15739363011809750381531884949483094659520000000000000000],
      [3656696146415540571912698610196188630218751690000000000000,
       21896359526236523190547664051598900574200000000000000000,
       -23822452449427575922572401601708722327520000000000000000,
       13507010255054348123948696391111924524160000000000000000],
      [-238300945748832528894020035362034250877481836000000000000,
       14044484396626995855113677325186124684528000000000000000,
       10755557054152324417123307375036086798560000000000000000,
       -21227193516514591928193532187417595344640000000000000000],
      [8478686370038517648578191258937753197133382000000000000000,
       3182278946676950272385961529610602433640000000000000000000,
       614857925516860682166106743429936709056000000000000000000,
       -127054055565660372853161298410233793729600000000000000000],
      [3494876646047485977913885330891731161745504000000000000000,
       7445654878062016391092499664315840726720000000000000000000,
       -178970607530834452868997412403217212448000000000000000000,
       559742714171965318422979732379510680368000000000000000000],
      [-374183406941234243009672235594696983348688000000000000000,
       -1585446699544835548624970395542115089888000000000000000000,
       7533130506054589906256522001221082167040000000000000000000,
       -138771220551759888997149800716908468321600000000000000000],
      [249044156315652226020395560413766910598297600000000000000,
       1050694577836412126414932702653372542256000000000000000000,
       -138771220551759888997149800716908468321600000000000000000,
       6953501072332626209520471916568699858160000000000000000000],
      [6890104285075237093439483397738834039982524000000000000000,
       13520321322951738536377474583787820758480000000000000000000,
       -1875301456018668127674630644185197169920000000000000000000,
       654602484885929077322603960365149149184000000000000000000]]
  | 1 => Degree8.readTable [
      [5291995198593148911536338374131705280000000000000000000000],
      [7724112479781857937099003945992304576000000000000000000000],
      [-154489156992324785921330031464561088000000000000000000000],
      [6564621894360652455009944274164853696000000000000000000000],
      [-1536116047115389868437983041345846668800000000000000000000],
      [-1674052677497982681255972117391507537920000000000000000000],
      [261042148637889983667604774537441977600000000000000000000],
      [-124476998159186269247328620715214041600000000000000000000],
      [-2115454467746602156710401924331335462400000000000000000000]]
  | 2 => Degree8.readTable [
      [482162693518697570098286203366329600000000000000000000000],
      [36900345869931258567574659910836864000000000000000000000],
      [6988493262522197001509769684073505280000000000000000000000],
      [-191389502862256044488904691375397952000000000000000000000],
      [-333272327472584859493523305759018176000000000000000000000],
      [-17508277439660488738607975329985280000000000000000000000],
      [-80217029882742910758725150607656275200000000000000000000],
      [45481977456197821782805611216809241600000000000000000000],
      [121652800039867314683933069675769696000000000000000000000]]
  | 3 => Degree8.readTable [
      [-120655283766183972825297707841572160000000000000000000000],
      [469765091470788722790607391283654336000000000000000000000],
      [-191389502862256044488904691375397952000000000000000000000],
      [6094856802889863732219336882881199360000000000000000000000],
      [150741672295809102820481997395298931200000000000000000000],
      [10961106017071223156729332990425262080000000000000000000],
      [36217045388171813846698568482316985600000000000000000000],
      [-71478048712903752599355272960409446400000000000000000000],
      [48440934701382358147516272011020377600000000000000000000]]
  | _ => fun _ _ => 0

private def bottom : ℕ → Table
  | 0 => Degree8.readTable [
      [10700886177585300410637373166171799184649057017366735138001,
       5243524759914780945710292701590041085170329036636880000000,
       -243742536909942651571093994546490500568130632183780000000,
       151602427312727422063336091361096697303220783621930000000],
      [5243524759914780945710292701590041085170329036636880000000,
       10466552921440114514484658786572027703063746782008560000000,
       -936480696484817185460595529479511281954393396400000000000,
       612728167119479297733578029507485680326180169912000000000],
      [-243742536909942651571093994546490500568130632183780000000,
       -936480696484817185460595529479511281954393396400000000000,
       4482851941919482819022545566792161666894841888000000000000,
       -89214905296852202938746981880138296691669110400000000000],
      [151602427312727422063336091361096697303220783621930000000,
       612728167119479297733578029507485680326180169912000000000,
       -89214905296852202938746981880138296691669110400000000000,
       4139629852799103301234850646586910478481872753600000000000]]
  | 1 => Degree8.readTable [
      [-4311438443592746566266158862176980589160673566167878848000,
       -2003563388629651483037850482829062584739424000000000000000,
       190708879145017664054162640826525293388896000000000000000,
       -103016343093084172332000821803427074681632000000000000000],
      [-2003563388629651483037850482829062584739424000000000000000,
       5784198493907790980970433441891896960000000000000000000,
       3759765670385306678208212617885752384000000000000000000,
       -4649833840257227088516055554435888000000000000000000000],
      [190708879145017664054162640826525293388896000000000000000,
       3759765670385306678208212617885752384000000000000000000,
       758569028774211411793744269838243968000000000000000000,
       -1338763348052100110122043362672250880000000000000000000],
      [-103016343093084172332000821803427074681632000000000000000,
       -4649833840257227088516055554435888000000000000000000000,
       -1338763348052100110122043362672250880000000000000000000,
       1938941724947906046179585231816117760000000000000000000]]
  | 2 => Degree8.readTable [
      [1124272937192605991361683278026889426966135568000000000000,
       241806462468747297231872823464304411750240000000000000000,
       -84075588624102535586823540153805961321856000000000000000,
       28481248429955019572354516678096005712160000000000000000],
      [241806462468747297231872823464304411750240000000000000000],
      [-84075588624102535586823540153805961321856000000000000000],
      [28481248429955019572354516678096005712160000000000000000]]
  | 3 => Degree8.readTable [
      [-362159147206990554155664368067298910592848496000000000000,
       -37560508905039468255929458962827906027424000000000000000,
       32577286187339624255990309375194984416096000000000000000,
       -50264252737594932009234045780232167202272000000000000000],
      [-37560508905039468255929458962827906027424000000000000000],
      [32577286187339624255990309375194984416096000000000000000],
      [-50264252737594932009234045780232167202272000000000000000]]
  | 4 => Degree8.readTable [
      [2752262197079908636882561106541023987200000000000000000],
      [],
      [],
      []]
  | 5 => Degree8.readTable [
      [224540898078982195359668340296335360000000000000000000],
      [],
      [],
      []]
  | 6 => Degree8.readTable [
      [-930843051007105537128203013399041280000000000000000000],
      [],
      [],
      []]
  | _ => fun _ _ => 0

-- Compute the off-diagonal block and the sum of the charge and the quadratic form.
set_option maxHeartbeats 4000000 in
-- This compares all fifteen Chebyshev coefficients at every entry of both blocks.
private theorem blocks : checkBlocks 4 rows charge cross bottom denom = true := by
  decide +kernel

private def coeff := surround 23881518654671469792000000000000000 cross bottom

private def border0 : ℕ → ℕ
  | 0 => words [
      0x1e25731efc9c34a80bb595102a4cc0fc00036e7751b153e36d5892320beef4f5ad92e5983d81a65c0000,
      0x65d2248060123da05a8001701006b71241ab51115603b8838614691908a9c01307a80014fbad17126bf6,
      0x5f380000584b212f0fbe25cb6466e41d380ec38371de65a70d94700003d45d653eba16c3f22d5b3e5ed4,
      0x3aa89d70d5c3f2e542645220566a7f33c65c08e0000268d273f5f4196977a1f68acfb95c1e81354c1766,
      0x158f6baa689975275d461ff846000082801b994c824e3eabf1fb7f58bce3ab2c6cebdc297000000f8561,
      0x13b6c2ab21b0000035077dd61a675b7cd17f4e5d4828b6adaacdca52ff5333d68d7242c9b8202aa3cf63,
      0x0007afdf125df70da4a747d74b0f4a192bafe162ba91c0200000d414416a39180026cc80bbe2f87ead52,
      0x13a2dff35153c064746f8cbc82586ed80c0000400e49bd1284d6b0fb4d4e013fd230d3f0d43aff105cc0,
      0xf2fc71fbf202764d3c6000001207222b7723cdad2b7342f78bc6651bbb5a20f596c2800002004950cd17,
      0xc70fb6000003bf572a03005f1d0750c73be35705603e1792ae01b4800000a5f5087340638bf451149aa1,
      0xd9af6cdeb2cd785c16686038b694e08349882aed5000002156ce1b1c1c9387d25a24bd98f844b19d63dc,
      0x5192cef101ae95ea679f3309af4db1c00a65e7b745f1c3ad9268f4ca2665aa454d4f6496103594a80189,
      0x46be9a870a19e000000208fe4f83ecc78eada7bd5e7b8efe73911f8eccd6648000005aa9f857bae331d0,
      0xb000007fe0e90612b8aa2618d68f72cf1bf39aa8b824748e1a0000100ae456939c8996fdd653d6cacb04,
      0x8534b839b307a1cd6305bc3565639d0cbaf800000400704b12c5de21a1ff15b43caa3c4fd8c1e1d4f041,
      0xb8632342f65f161cac4cf8000000fe2cdd6b445e18dce027cbef07e6c23efd5d504fc0e0000020c89b54,
      0x68f32c760000003fa57292dce8ad3f5013d4e9407043bd74dfabad401e00000a66731abf072ea6a6fe09,
      0x0fa618cf99630be428f04697ade56f2e13a96170b33c3cfc01d9c2783949ef26628ac55d6f7a46e4d6c1,
      0x11a28cfd38d6d1d056e7456848d4172200007b34edcf28f76f11856f74c1eb4e141c4bd718a14a39a400,
      0x1e93b4aecda143f72800001fd3861edee794b118861c3a0044e7c21ae4cd18a909000004b6cb3cfe9106,
      0xefa8000008011a0a1ee601bdded3acf753a7987f9961e98b6c9a800000ffd6eb18b3f0cd257a2d295d69,
      0xbf33b6999a2eb46b1757f093941ca68f89c5f63000003ff2260b4ce6c3c87984ff3dfb27031d61929c2a,
      0x27a9d280e0877ae9bf575a803c0000105b4ff24aed170af16c40612260743250eaaaff5cbb000001fd68,
      0xfa135e6073000000051b95f0471895b0fdf2eba9f4aae74cb1016836011dc000007f4ae525b9d15a7ea0,
      0x600103661f10aec41a38f35cb8b90d18f27e574a637b190a27a020d592f35daddc97ea022ff9c59f25bb,
      0xa8b6aba2e6e080f02327fbabc99e9b95e8f00008325b74447b3378898129a485e98d2551efaa7140e2a2,
      0x00000000000000000000000002545fc11fcb2f799999131cf2cb30641ae0054500040ac0003fc6a87bfb]
  | 1 => words [
      0xd8d73a8e211e873d172aad5e4d9440fc00037bbc207f09e7c9a9f77cbf12ac997b2141acc5a9965c0000,
      0x77ed7f3be8396cf05a8001449cd15d3fed458d44d75474d28d1803a21bbb441307a8001721defb157bce,
      0xcf38000058b6abd034524aee3caf8fe67f52c15c21b3e3376294700006a8f3b6e38ae7452577386a28a9,
      0x89838a3fbab12390f2a844705bad714f1f05a8e00002646fd330dad2d1be0ae4541022e6286805a44d67,
      0x918dcfde9e5033dd80b6056846000081cf0c05bb3fbfe51f7d889881374cb580f466e9ce7000000f9a89,
      0x13b6c2ab21b0000032d4c87897a3274bb35d977b2643d79c93471dd0729119c68d65a40ed19a23884b43,
      0x0007afdf125df70da4a747d74b0f4a192bafe162ba91c0200000d414416a39180026cc80bbe2f87ead52,
      0x13a2dff35153c064746f8cbc82586ed80c0000400e49bd1284d6b0fb4d4e013fd230d3f0d43aff105cc0,
      0xf2fc71fbf202764d3c6000001207222b7723cdad2b7342f78bc6651bbb5a20f596c2800002004950cd17,
      0xc70fb6000003bf572a03005f1d0750c73be35705603e1792ae01b4800000a5f5087340638bf451149aa1,
      0xd9af6cdeb2cd785c16686038b694e08349882aed5000002156ce1b1c1c9387d25a24bd98f844b19d63dc,
      0xe332a53eb9f437f904a104766fadb1c00a3f597a0e34c14e32a8802ecf1e96652ff53f2ba38014a80189,
      0x46be9a870a19e000000208fe4f83ecc78eada7bd5e7b8efe73911f8eccd6648000005aaa82606b5f70ed,
      0xb000007fe0e90612b8aa2618d68f72cf1bf39aa8b824748e1a0000100ae456939c8996fdd653d6cacb04,
      0x8534b839b307a1cd6305bc3565639d0cbaf800000400704b12c5de21a1ff15b43caa3c4fd8c1e1d4f041,
      0xb8632342f65f161cac4cf8000000fe2cdd6b445e18dce027cbef07e6c23efd5d504fc0e0000020c89b54,
      0x68f32c760000003fa57292dce8ad3f5013d4e9407043bd74dfabad401e00000a66731abf072ea6a6fe09,
      0x0fb93628a2e3495e06637e4da92783b893720c19ed3cbcfc01d9c2783949ef26628ac55d6f7a46e4d6c1,
      0x44281d21c89d07f09744403e78f6f52200007b35a1414dd5393fdac577c6c58dd8c6503d95882019a400,
      0x1e93b4aecda143f72800001fd3861edee794b118861c3a0044e7c21ae4cd18a909000004b6cc5ea24794,
      0xefa8000008011a0a1ee601bdded3acf753a7987f9961e98b6c9a800000ffd6eb18b3f0cd257a2d295d69,
      0xbf33b6999a2eb46b1757f093941ca68f89c5f63000003ff2260b4ce6c3c87984ff3dfb27031d61929c2a,
      0x27a9d280e0877ae9bf575a803c0000105b4ff24aed170af16c40612260743250eaaaff5cbb000001fd68,
      0xfa135e6073000000051b95f0471895b0fdf2eba9f4aae74cb1016836011dc000007f4ae525b9d15a7ea0,
      0x6001026c8c922babf39c19bee9a65220ad441e6ed14a9dda27a020d592f35daddc97ea022ff9c59f25bb,
      0xd1efbd531e0227d3a1b36d8393bb9e99e8f00008324d956f81117a3f7453e22ca1127ca14368548efea2,
      0x000000000000000000000000025461334a7dbc3d83606bfbed779acddb0b0d08aae80ac0003fc688893d]
  | 2 => words [
      0x67957e62ce197713b599cc801f8bc0fc00038d53f1480023f65c9058b6aaee74969eb26bd2ed065c0000,
      0xc417f14a378bf8c05a80012074b25c751e029c6a870ca073b301292e93c7373307a80018f847965e6770,
      0xbf38000058db35d8860e6f0348b9dafa3dc562b99707bc8d7b9470000875f117f9f0493513f444cd3a90,
      0x89eb532c72264ed4479085011d6aaaa6da8ac8e000025fe6faeff9602fd063b1ac49d02e9d48d2f5f6bd,
      0x4c08c3c9793e33d2319285f84600008154689b689b5c1317850777a9471a16b2f5199f437000000fab6d,
      0x13b6c2ab21b0000030ff19ef5b1be07b9e65c40403d38eb2e56c290b0a733fb68d586a37f6048bf433d3,
      0x0007afdf125df70da4a747d74b0f4a192bafe162ba91c0200000d414416a39180026cc80bbe2f87ead52,
      0x13a2dff35153c064746f8cbc82586ed80c0000400e49bd1284d6b0fb4d4e013fd230d3f0d43aff105cc0,
      0xf2fc71fbf202764d3c6000001207222b7723cdad2b7342f78bc6651bbb5a20f596c2800002004950cd17,
      0xc70fb6000003bf572a03005f1d0750c73be35705603e1792ae01b4800000a5f5087340638bf451149aa1,
      0xd9af6cdeb2cd785c16686038b694e08349882aed5000002156ce1b1c1c9387d25a24bd98f844b19d63dc,
      0x74d27b8c7239da07a1a2d5e3300db1c00a1c24d0ea87c2641fc60098bd3fefee430f958fdb5994a80189,
      0x46be9a870a19e000000208fe4f83ecc78eada7bd5e7b8efe73911f8eccd6648000005aab0c691bdbb00b,
      0xb000007fe0e90612b8aa2618d68f72cf1bf39aa8b824748e1a0000100ae456939c8996fdd653d6cacb04,
      0x8534b839b307a1cd6305bc3565639d0cbaf800000400704b12c5de21a1ff15b43caa3c4fd8c1e1d4f041,
      0xb8632342f65f161cac4cf8000000fe2cdd6b445e18dce027cbef07e6c23efd5d504fc0e0000020c89b54,
      0x68f32c760000003fa57292dce8ad3f5013d4e9407043bd74dfabad401e00000a66731abf072ea6a6fe09,
      0x0fc85136246f2981f059344cb87ea7bf2e6d1f3768393cfc01d9c2783949ef26628ac55d6f7a46e4d6c1,
      0x76adad4658633e10d7a13b14a919d32200007b3654b372b3036e301b7acb9fcd9d7054a4126ef5f9a400,
      0x1e93b4aecda143f72800001fd3861edee794b118861c3a0044e7c21ae4cd18a909000004b6cd8045fe22,
      0xefa8000008011a0a1ee601bdded3acf753a7987f9961e98b6c9a800000ffd6eb18b3f0cd257a2d295d69,
      0xbf33b6999a2eb46b1757f093941ca68f89c5f63000003ff2260b4ce6c3c87984ff3dfb27031d61929c2a,
      0x27a9d280e0877ae9bf575a803c0000105b4ff24aed170af16c40612260743250eaaaff5cbb000001fd68,
      0xfa135e6073000000051b95f0471895b0fdf2eba9f4aae74cb1016836011dc000007f4ae525b9d15a7ea0,
      0x600101beb6e2b712e439b62718ff00a00d85bf3bea0f1b4a27a020d592f35daddc97ea022ff9c59f25bb,
      0xfb28cf035523ceb7203edf5b5dd8a19de8f00008323fb69a86ef7bf5677e1fd35897d3f0972637dd1aa2,
      0x000000000000000000000000025462a5753049016d27c4dae82405379b3614cc55cc0ac0003fc668967f]
  | 3 => words [
      0xaeee73a26302cb17dee15f359d5d40fc0003a2d005e0acf15468f31b76feef211aec8af1f2ad365c0000,
      0xf34d39f78cf347105a8001036bbf168acae768bbeca386d5fdce8c21f8e2118307a8001a8c604843acb1,
      0xaf38000058c165005067a59a8dcefcb01e3190bc8c44a3b8a4947000096709cd1c1d6db28168ad2817c5,
      0x334f1b9780f88ef7370e394be066c4e3eefee8e000025b3cf2f4f103a83f1502d5abb50e2567e9403267,
      0xfcd94c23558afeab0a7506e84600008107fdf7da00a01df219741f2a214ea6df6fbd81a87000000fb892,
      0x13b6c2ab21b000002f7ea487374c04d87cbbdc43c7302f39b7395d9c838c65a68d4ac1bb3b388715f056,
      0x0007afdf125df70da4a747d74b0f4a192bafe162ba91c0200000d414416a39180026cc80bbe2f87ead52,
      0x13a2dff35153c064746f8cbc82586ed80c0000400e49bd1284d6b0fb4d4e013fd230d3f0d43aff105cc0,
      0xf2fc71fbf202764d3c6000001207222b7723cdad2b7342f78bc6651bbb5a20f596c2800002004950cd17,
      0xc70fb6000003bf572a03005f1d0750c73be35705603e1792ae01b4800000a5f5087340638bf451149aa1,
      0xd9af6cdeb2cd785c16686038b694e08349882aed5000002156ce1b1c1c9387d25a24bd98f844b19d63dc,
      0x067251da2a7f7c163ea4a74ff06db1c009fc04c8cb9ac78d2e01e498954514f0cb2a978076e714a80189,
      0x46be9a870a19e000000208fe4f83ecc78eada7bd5e7b8efe73911f8eccd6648000005aab9671cc57ef29,
      0xb000007fe0e90612b8aa2618d68f72cf1bf39aa8b824748e1a0000100ae456939c8996fdd653d6cacb04,
      0x8534b839b307a1cd6305bc3565639d0cbaf800000400704b12c5de21a1ff15b43caa3c4fd8c1e1d4f041,
      0xb8632342f65f161cac4cf8000000fe2cdd6b445e18dce027cbef07e6c23efd5d504fc0e0000020c89b54,
      0x68f32c760000003fa57292dce8ad3f5013d4e9407043bd74dfabad401e00000a66731abf072ea6a6fe09,
      0x0fd3e192a38fe9844ea8c42362921431cdc49764cbcbbcfc01d9c2783949ef26628ac55d6f7a46e4d6c1,
      0xa9333d6ae829743117fe35ead93cb12200007b3708259790cd9c85717dd07a0d621a590a8f55cbd9a400,
      0x1e93b4aecda143f72800001fd3861edee794b118861c3a0044e7c21ae4cd18a909000004b6cea1e9b4b0,
      0xefa8000008011a0a1ee601bdded3acf753a7987f9961e98b6c9a800000ffd6eb18b3f0cd257a2d295d69,
      0xbf33b6999a2eb46b1757f093941ca68f89c5f63000003ff2260b4ce6c3c87984ff3dfb27031d61929c2a,
      0x27a9d280e0877ae9bf575a803c0000105b4ff24aed170af16c40612260743250eaaaff5cbb000001fd68,
      0xfa135e6073000000051b95f0471895b0fdf2eba9f4aae74cb1016836011dc000007f4ae525b9d15a7ea0,
      0x600101511561d8da3d6cc754cf9b20e20b098faad529e63a27a020d592f35daddc97ea022ff9c59f25bb,
      0x2461e0b38c45759a9eca513327f5a4a1e8f000083231d7c58ccd7dab5aa85d7a101d2b3feae41b2b36a2,
      0x000000000000000000000000025464179fe2d5c556ef1db9e2d06fa15b611c9000b00ac0003fc648a3c2]
  | 4 => words [
      0x93704f523f504a358adfd23ec432c0fc0003bbc1a01d86a944c7b61a8455e33922ec1e5bb24b665c0000,
      0xae8918902758bde05a8000ed560ced59eaf8dc728f907368737ededfd3204b1307a8001beba2701bc969,
      0x1f3800005871deffded3024411382c5fcb623485bbd54ac82994700009a7f21ae44585dc31989e3b4384,
      0x7d1e06e16bfcfe41b71286c9e96659af527588e000025676c30162ff5f9a877c1264c55d690994821f65,
      0x5bd86da48f5e1e0da5f6ed7846000080e198b894db095b0d4bca915cfaed3e23650c161d7000000fc27c,
      0x13b6c2ab21b000002e49871bfc384751f3465f47f1028e608eac65f1f66f4b968d3cd70eb70f381be813,
      0x0007afdf125df70da4a747d74b0f4a192bafe162ba91c0200000d414416a39180026cc80bbe2f87ead52,
      0x13a2dff35153c064746f8cbc82586ed80c0000400e49bd1284d6b0fb4d4e013fd230d3f0d43aff105cc0,
      0xf2fc71fbf202764d3c6000001207222b7723cdad2b7342f78bc6651bbb5a20f596c2800002004950cd17,
      0xc70fb6000003bf572a03005f1d0750c73be35705603e1792ae01b4800000a5f5087340638bf451149aa1,
      0xd9af6cdeb2cd785c16686038b694e08349882aed5000002156ce1b1c1c9387d25a24bd98f844b19d63dc,
      0x98122827e2c51e24dba678bcb0cdb1c009deb46ea21dd167319c9abefba9637d0cd274bb354d94a80189,
      0x46be9a870a19e000000208fe4f83ecc78eada7bd5e7b8efe73911f8eccd6648000005aac207a7cd42e46,
      0xb000007fe0e90612b8aa2618d68f72cf1bf39aa8b824748e1a0000100ae456939c8996fdd653d6cacb04,
      0x8534b839b307a1cd6305bc3565639d0cbaf800000400704b12c5de21a1ff15b43caa3c4fd8c1e1d4f041,
      0xb8632342f65f161cac4cf8000000fe2cdd6b445e18dce027cbef07e6c23efd5d504fc0e0000020c89b54,
      0x68f32c760000003fa57292dce8ad3f5013d4e9407043bd74dfabad401e00000a66731abf072ea6a6fe09,
      0x0fdc5ed8a5cec699892989602e0902005aa2713dbf8e3cfc01d9c2783949ef26628ac55d6f7a46e4d6c1,
      0xdbb8cd8f77efaa51585b30c1095f8f2200007b37bb97bc6e97cadac780d5544d26c45d710c3ca1b9a400,
      0x1e93b4aecda143f72800001fd3861edee794b118861c3a0044e7c21ae4cd18a909000004b6cfc38d6b3e,
      0xefa8000008011a0a1ee601bdded3acf753a7987f9961e98b6c9a800000ffd6eb18b3f0cd257a2d295d69,
      0xbf33b6999a2eb46b1757f093941ca68f89c5f63000003ff2260b4ce6c3c87984ff3dfb27031d61929c2a,
      0x27a9d280e0877ae9bf575a803c0000105b4ff24aed170af16c40612260743250eaaaff5cbb000001fd68,
      0xfa135e6073000000051b95f0471895b0fdf2eba9f4aae74cb1016836011dc000007f4ae525b9d15a7ea0,
      0x600101181f6f18e350904c079652bb319d95e5b4b9fc538a27a020d592f35daddc97ea022ff9c59f25bb,
      0x4d9af263c3671c7e1d55c30af212a7a5e8f000083223f8f092ab7f614dd29b20c7a2828f3ea1fe7952a2,
      0x00000000000000000000000002546589ca95628940b67698dd7cda0b1b8c2453ab940ac0003fc628b104]
  | 5 => words [
      0xf9a94677c277bb58b173925b913640fc0003d7ba01d303a528716fab62f6ff56c97ebfc59f28d65c0000,
      0x9ec74c6045a5c3305a8000de07b142bb753be1c7f74ab19a1a10d3cbaa965bf307a8001d23876d3d3b6e,
      0x8f38000057f5498f7cc5988fd83ea160f0223735e02463cb5694700009645e45ec9bc2d0e84844c74108,
      0x5ec7386ab808b6fbbd8e92f47d2e02b1fb0228e00002519972d6f0957a7323c1a4a3f4f5107220badcb5,
      0x20df2d0582df1b9f9eb19ee846000080d9057b1e96151fc72d06d09b08f8b49bd5bee1c27000000fc9b1,
      0x13b6c2ab21b000002d54c07e7c243ef0043822e1097b4daa84197d7b57aeb1868d2ed6a87f61c234824d,
      0x0007afdf125df70da4a747d74b0f4a192bafe162ba91c0200000d414416a39180026cc80bbe2f87ead52,
      0x13a2dff35153c064746f8cbc82586ed80c0000400e49bd1284d6b0fb4d4e013fd230d3f0d43aff105cc0,
      0xf2fc71fbf202764d3c6000001207222b7723cdad2b7342f78bc6651bbb5a20f596c2800002004950cd17,
      0xc70fb6000003bf572a03005f1d0750c73be35705603e1792ae01b4800000a5f5087340638bf451149aa1,
      0xd9af6cdeb2cd785c16686038b694e08349882aed5000002156ce1b1c1c9387d25a24bd98f844b19d63dc,
      0x29b1fe759b0ac03378a84a29712db1c009c3eecf5ec0e08ffed6919c94e839a34c935cfdd5b214a80189,
      0x46be9a870a19e000000208fe4f83ecc78eada7bd5e7b8efe73911f8eccd6648000005aacaa832d506d64,
      0xb000007fe0e90612b8aa2618d68f72cf1bf39aa8b824748e1a0000100ae456939c8996fdd653d6cacb04,
      0x8534b839b307a1cd6305bc3565639d0cbaf800000400704b12c5de21a1ff15b43caa3c4fd8c1e1d4f041,
      0xb8632342f65f161cac4cf8000000fe2cdd6b445e18dce027cbef07e6c23efd5d504fc0e0000020c89b54,
      0x68f32c760000003fa57292dce8ad3f5013d4e9407043bd74dfabad401e00000a66731abf072ea6a6fe09,
      0x0fe240a2b0b4fdf607b2df91a18aaa1abe30a95deb1abcfc01d9c2783949ef26628ac55d6f7a46e4d6c1,
      0x0e3e5db407b5e07198b82b9739826d2200007b386f09e14c61f9301d83da2e8ceb6e61d789237799a400,
      0x1e93b4aecda143f72800001fd3861edee794b118861c3a0044e7c21ae4cd18a909000004b6d0e53121cd,
      0xefa8000008011a0a1ee601bdded3acf753a7987f9961e98b6c9a800000ffd6eb18b3f0cd257a2d295d69,
      0xbf33b6999a2eb46b1757f093941ca68f89c5f63000003ff2260b4ce6c3c87984ff3dfb27031d61929c2a,
      0x27a9d280e0877ae9bf575a803c0000105b4ff24aed170af16c40612260743250eaaaff5cbb000001fd68,
      0xfa135e6073000000051b95f0471895b0fdf2eba9f4aae74cb1016836011dc000007f4ae525b9d15a7ea0,
      0x600101084c69ff0f6eff42fef5fdd7d9bcf11752bfe7b81a27a020d592f35daddc97ea022ff9c59f25bb,
      0x76d40413fa88c3619be134e2bc2faaa9e8f0000832161a1b9889811740fcd8c77f27d9de925fe1c76ea2,
      0x000000000000000000000000025466fbf547ef4d2a7dcf77d8294474dbb72c1756780ac0003fc608be46]
  | _ => 0

private def border6 : ℕ → ℕ
  | 6 => words [
      0xc6278e184beee56d4a7b0c4c0191c0fc0003f64a6cd59a3e605eb623972978142985c24c46a6c65c0000,
      0x6d0394b426c3bd005a8000d554c1788860b562f5ab498cd9f7831d490758bc3307a8001e41889efe8098,
      0x7f38000057544a6775b47c0de82b930b373c81edb39ca0d17794700008c80292cf5355af693bcd8c938d,
      0xcfb9d393e9f0d36d40738344e0825994deb848e000024caa0a373b081d595277ce9837adc3e5d9e98958,
      0x03c68efe8c3581068f3e807846000080e610dcfc9d40c17dce24df3d8073e265c28f69b77000000fceb5,
      0x13b6c2ab21b000002c94edd4c0ac15a1997960d6c97057dfddf9b583f7dd57768d20ecfeaa09488e2649,
      0x0007afdf125df70da4a747d74b0f4a192bafe162ba91c0200000d414416a39180026cc80bbe2f87ead52,
      0x13a2dff35153c064746f8cbc82586ed80c0000400e49bd1284d6b0fb4d4e013fd230d3f0d43aff105cc0,
      0xf2fc71fbf202764d3c6000001207222b7723cdad2b7342f78bc6651bbb5a20f596c2800002004950cd17,
      0xc70fb6000003bf572a03005f1d0750c73be35705603e1792ae01b4800000a5f5087340638bf451149aa1,
      0xd9af6cdeb2cd785c16686038b694e08349882aed5000002156ce1b1c1c9387d25a24bd98f844b19d63dc,
      0xbb51d4c35350624215aa1b96318db1c009ab6ef7f233f5a569f037c2057cf573cef98006173994a80189,
      0x46be9a870a19e000000208fe4f83ecc78eada7bd5e7b8efe73911f8eccd6648000005aad348bddccac81,
      0xb000007fe0e90612b8aa2618d68f72cf1bf39aa8b824748e1a0000100ae456939c8996fdd653d6cacb04,
      0x8534b839b307a1cd6305bc3565639d0cbaf800000400704b12c5de21a1ff15b43caa3c4fd8c1e1d4f041,
      0xb8632342f65f161cac4cf8000000fe2cdd6b445e18dce027cbef07e6c23efd5d504fc0e0000020c89b54,
      0x68f32c760000003fa57292dce8ad3f5013d4e9407043bd74dfabad401e00000a66731abf072ea6a6fe09,
      0x0fe5fe8b49cbccce321c224643be4570e1993c60f60b3cfc01d9c2783949ef26628ac55d6f7a46e4d6c1,
      0x40c3edd8977c1691d915266d69a54b2200007b39227c062a2c27857386df08ccb018663e060a4d79a400,
      0x1e93b4aecda143f72800001fd3861edee794b118861c3a0044e7c21ae4cd18a909000004b6d206d4d85b,
      0xefa8000008011a0a1ee601bdded3acf753a7987f9961e98b6c9a800000ffd6eb18b3f0cd257a2d295d69,
      0xbf33b6999a2eb46b1757f093941ca68f89c5f63000003ff2260b4ce6c3c87984ff3dfb27031d61929c2a,
      0x27a9d280e0877ae9bf575a803c0000105b4ff24aed170af16c40612260743250eaaaff5cbb000001fd68,
      0xfa135e6073000000051b95f0471895b0fdf2eba9f4aae74cb1016836011dc000007f4ae525b9d15a7ea0,
      0x6001011613b2133fea14aafa77747f2560e17a7e0e4d68ca27a020d592f35daddc97ea022ff9c59f25bb,
      0xa00d15c431aa6a451a6ca6ba864cadade8f0000832083b469e6782cd3427166e36ad312de61dc5158aa2,
      0x0000000000000000000000000254686e1ffa7c1114452856d2d5aede9be233db015c0ac0003fc5e8cb88]
  | 7 => words [
      0xdd795b393b2b8f5f4dd4acd0126f40fc0004170422f9c0ce4d881fd8a534820b5de2790c3626765c0000,
      0xc239b0d8099c11505a8000d31152f099a46a4a353304509711d46dbb717be3e307a8001f531f64b616bd,
      0x6f380000569787401514c04e464838b64b7bfdcdf0a8b3e9d894700007fe9346269f6f967837654bbe4e,
      0xc764fbbd868a6dde35b27d345827f800f3ab68e0000247ad90e3e3996cdd7c42d27081602ba90c0d444d,
      0xbc6798480788d7e81236f7684600008100877bb45c09958f4020bf9d96619f9e2c37331c7000000fd20e,
      0x13b6c2ab21b000002bfed3f4704336e4f6eff14eff609084263226b4038dfd668d1346874cdeee573b4b,
      0x0007afdf125df70da4a747d74b0f4a192bafe162ba91c0200000d414416a39180026cc80bbe2f87ead52,
      0x13a2dff35153c064746f8cbc82586ed80c0000400e49bd1284d6b0fb4d4e013fd230d3f0d43aff105cc0,
      0xf2fc71fbf202764d3c6000001207222b7723cdad2b7342f78bc6651bbb5a20f596c2800002004950cd17,
      0xc70fb6000003bf572a03005f1d0750c73be35705603e1792ae01b4800000a5f5087340638bf451149aa1,
      0xd9af6cdeb2cd785c16686038b694e08349882aed5000002156ce1b1c1c9387d25a24bd98f844b19d63dc,
      0x4cf1ab110b960450b2abed02f1edb1c00994eff54d2711454729fbbff1e2f4fed8910d91b90914a80189,
      0x46be9a870a19e000000208fe4f83ecc78eada7bd5e7b8efe73911f8eccd6648000005aadbe948e48eb9f,
      0xb000007fe0e90612b8aa2618d68f72cf1bf39aa8b824748e1a0000100ae456939c8996fdd653d6cacb04,
      0x8534b839b307a1cd6305bc3565639d0cbaf800000400704b12c5de21a1ff15b43caa3c4fd8c1e1d4f041,
      0xb8632342f65f161cac4cf8000000fe2cdd6b445e18dce027cbef07e6c23efd5d504fc0e0000020c89b54,
      0x68f32c760000003fa57292dce8ad3f5013d4e9407043bd74dfabad401e00000a66731abf072ea6a6fe09,
      0x0fe8102cf69c7056703cad0c9b4b0cf2ae0626e287f9bcfc01d9c2783949ef26628ac55d6f7a46e4d6c1,
      0x73497dfd27424cb21972214399c8292200007b39d5ee2b07f655dac989e3e30c74c26aa482f12359a400,
      0x1e93b4aecda143f72800001fd3861edee794b118861c3a0044e7c21ae4cd18a909000004b6d328788ee9,
      0xefa8000008011a0a1ee601bdded3acf753a7987f9961e98b6c9a800000ffd6eb18b3f0cd257a2d295d69,
      0xbf33b6999a2eb46b1757f093941ca68f89c5f63000003ff2260b4ce6c3c87984ff3dfb27031d61929c2a,
      0x27a9d280e0877ae9bf575a803c0000105b4ff24aed170af16c40612260743250eaaaff5cbb000001fd68,
      0xfa135e6073000000051b95f0471895b0fdf2eba9f4aae74cb1016836011dc000007f4ae525b9d15a7ea0,
      0x60010135eca6dd56132b82b9a38eb95f812d652fcc8eba7a27a020d592f35daddc97ea022ff9c59f25bb,
      0xc946277468cc112898f818925069b0b1e8f0000831fa5c71a445848327515414ee32887d39dba863a6a2,
      0x000000000000000000000000025469e04aad08d4fe0c8135cd8219485c0d3b9eac400ac0003fc5c8d8ca]
  | 8 => words [
      0x242ce2dfefa3801ab35ee0a7c0f8c0fc000439786613edae50e64320115f51d681763721fb09265c0000,
      0x476560182d1826205a8000d7117b0cc8375f81c015f248406f03778671144b1307a8002065c51dba7bb5,
      0xdf38000055c7a5d1a65b78e0f7ddc9b9d7ab93f751b34f23c59470000733c4a48cb341a4d8ff38c54488,
      0x3d37d44812aaa096933ca63c28e3779f2fef08e0000242a90e9e8b8b8d9009c6f25bc5e4f00003252c93,
      0x029b4d9a5100a9e9c23468f8460000812035f4cb3decf15993f674147fc4c462136fc3117000000fd441,
      0x13b6c2ab21b000002b87b3b76417fe4a14a6b267305db5d0b8d40f3b035363568d060fb87dbbd6be289a,
      0x0007afdf125df70da4a747d74b0f4a192bafe162ba91c0200000d414416a39180026cc80bbe2f87ead52,
      0x13a2dff35153c064746f8cbc82586ed80c0000400e49bd1284d6b0fb4d4e013fd230d3f0d43aff105cc0,
      0xf2fc71fbf202764d3c6000001207222b7723cdad2b7342f78bc6651bbb5a20f596c2800002004950cd17,
      0xc70fb6000003bf572a03005f1d0750c73be35705603e1792ae01b4800000a5f5087340638bf451149aa1,
      0xd9af6cdeb2cd785c16686038b694e08349882aed5000002156ce1b1c1c9387d25a24bd98f844b19d63dc,
      0xde91815ec3dba65f4fadbe6fb24db1c009802cd4604a340d6ac44c26fe959654ade6355e7a4594a80189,
      0x46be9a870a19e000000208fe4f83ecc78eada7bd5e7b8efe73911f8eccd6648000005aae489d3ec52abc,
      0xb000007fe0e90612b8aa2618d68f72cf1bf39aa8b824748e1a0000100ae456939c8996fdd653d6cacb04,
      0x8534b839b307a1cd6305bc3565639d0cbaf800000400704b12c5de21a1ff15b43caa3c4fd8c1e1d4f041,
      0xb8632342f65f161cac4cf8000000fe2cdd6b445e18dce027cbef07e6c23efd5d504fc0e0000020c89b54,
      0x68f32c760000003fa57292dce8ad3f5013d4e9407043bd74dfabad401e00000a66731abf072ea6a6fe09,
      0x0fe8ed223cb025c329ebdb732ed839900ca1657e48803cfc01d9c2783949ef26628ac55d6f7a46e4d6c1,
      0xa5cf0e21b70882d259cf1c19c9eb072200007b3a89604fe5c084301f8ce8bd4c396c6f0affd7f939a400,
      0x1e93b4aecda143f72800001fd3861edee794b118861c3a0044e7c21ae4cd18a909000004b6d44a1c4577,
      0xefa8000008011a0a1ee601bdded3acf753a7987f9961e98b6c9a800000ffd6eb18b3f0cd257a2d295d69,
      0xbf33b6999a2eb46b1757f093941ca68f89c5f63000003ff2260b4ce6c3c87984ff3dfb27031d61929c2a,
      0x27a9d280e0877ae9bf575a803c0000105b4ff24aed170af16c40612260743250eaaaff5cbb000001fd68,
      0xfa135e6073000000051b95f0471895b0fdf2eba9f4aae74cb1016836011dc000007f4ae525b9d15a7ea0,
      0x6001015c4ea7e5333b9ec8fc03248ed3159b2d61220d020a27a020d592f35daddc97ea022ff9c59f25bb,
      0xf27f39249fedb80c17838a6a1a86b3b5e8f0000831ec7d9caa2386391a7b91bba5b7dfcc8d998bb1c2a2,
      0x00000000000000000000000002546b52755f9598e7d3da14c82e83b21c38436257240ac0003fc5a8e60c]
  | 9 => words [
      0x7ed05a11c8cc7e8b72f814930a5840fc00045d3877f89737cb71b64f5ff11c0faf224faa22b0165c0000,
      0xa58261c0d02161705a8000e1294f2eed1099f3cfdb8abf45150eed0d8e3669d307a8002186f329622d55,
      0x4f38000054ed4bd474fdb95602357d6d86962d8a9127248e8a94700006934af29bc1fcf94f5774b9a975,
      0x28a18094132685de4f0323d5977972188996a8e000023da18b28d420a40163a87088f914b92f0b30612b,
      0x8e3ab3adc4c480b139d03a68460000813ce8e5c6ae682a3adaa1fefb71a028ce78f29eb67000000fd5d2,
      0x13b6c2ab21b000002b25694a6e5c65cee0d41d00f4dc7533cc55dda35bc049468cf97508527924f15578,
      0x0007afdf125df70da4a747d74b0f4a192bafe162ba91c0200000d414416a39180026cc80bbe2f87ead52,
      0x13a2dff35153c064746f8cbc82586ed80c0000400e49bd1284d6b0fb4d4e013fd230d3f0d43aff105cc0,
      0xf2fc71fbf202764d3c6000001207222b7723cdad2b7342f78bc6651bbb5a20f596c2800002004950cd17,
      0xc70fb6000003bf572a03005f1d0750c73be35705603e1792ae01b4800000a5f5087340638bf451149aa1,
      0xd9af6cdeb2cd785c16686038b694e08349882aed5000002156ce1b1c1c9387d25a24bd98f844b19d63dc,
      0x703157ac7c21486decaf8fdc72adb1c0096ce0a21c4d5e9ba8ff9787d01037859385272a1a1414a80189,
      0x46be9a870a19e000000208fe4f83ecc78eada7bd5e7b8efe73911f8eccd6648000005aaed2a5ef4169da,
      0xb000007fe0e90612b8aa2618d68f72cf1bf39aa8b824748e1a0000100ae456939c8996fdd653d6cacb04,
      0x8534b839b307a1cd6305bc3565639d0cbaf800000400704b12c5de21a1ff15b43caa3c4fd8c1e1d4f041,
      0xb8632342f65f161cac4cf8000000fe2cdd6b445e18dce027cbef07e6c23efd5d504fc0e0000020c89b54,
      0x68f32c760000003fa57292dce8ad3f5013d4e9407043bd74dfabad401e00000a66731abf072ea6a6fe09,
      0x0fe90d05a1902a48c7010908850d0438e694f4cfdf38bcfc01d9c2783949ef26628ac55d6f7a46e4d6c1,
      0xd8549e4646ceb8f29a2c16effa0de52200007b3b3cd274c38ab285758fed978bfe1673717cbecf19a400,
      0x1e93b4aecda143f72800001fd3861edee794b118861c3a0044e7c21ae4cd18a909000004b6d56bbffc05,
      0xefa8000008011a0a1ee601bdded3acf753a7987f9961e98b6c9a800000ffd6eb18b3f0cd257a2d295d69,
      0xbf33b6999a2eb46b1757f093941ca68f89c5f63000003ff2260b4ce6c3c87984ff3dfb27031d61929c2a,
      0x27a9d280e0877ae9bf575a803c0000105b4ff24aed170af16c40612260743250eaaaff5cbb000001fd68,
      0xfa135e6073000000051b95f0471895b0fdf2eba9f4aae74cb1016836011dc000007f4ae525b9d15a7ea0,
      0x6001017db114b2b8b4c97c811f0e07cb15f1290b3629945a27a020d592f35daddc97ea022ff9c59f25bb,
      0x1bb84ad4d70f5eef960efc41e4a3b6b9e8f0000831de9ec7b00187ef0da5cf625d3d371be1576effdea2,
      0x00000000000000000000000002546cc4a012225cd19b32f3c2daee1bdc634b2602080ac0003fc588f34f]
  | 10 => words [
      0xd1f1f5d4261c519d847eb551ebb7c0fc000481d59a7c33c41e230fbc1531155101c815c13a7c865c0000,
      0x858c751e31a129405a8000f12ce4b8e1271e8a9e0b45011409f580b450f6b83307a80022c422e703a975,
      0x3f38000054111f00cc70953d6a988b290306b3a8696ee639739470000648da74edfed2b29f0445e97052,
      0x811124020cd337fd5ef71b79e8ae8115f6b5c8e00002389c0e445e9ad4c1f28b8f270ec82f7a702e0113,
      0x171ecf3abefbe5e413a3d0f8460000814e6cec2c18f89591251f62aba0f6a5005d794b2b7000000fd746,
      0x13b6c2ab21b000002ace567650f3b41569c006c1116ab253f345284ecd676f368ceda2ece0effc1f292c,
      0x0007afdf125df70da4a747d74b0f4a192bafe162ba91c0200000d414416a39180026cc80bbe2f87ead52,
      0x13a2dff35153c064746f8cbc82586ed80c0000400e49bd1284d6b0fb4d4e013fd230d3f0d43aff105cc0,
      0xf2fc71fbf202764d3c6000001207222b7723cdad2b7342f78bc6651bbb5a20f596c2800002004950cd17,
      0xc70fb6000003bf572a03005f1d0750c73be35705603e1792ae01b4800000a5f5087340638bf451149aa1,
      0xd9af6cdeb2cd785c16686038b694e08349882aed5000002156ce1b1c1c9387d25a24bd98f844b19d63dc,
      0x01d12dfa3466ea7c89b16149330db1c0095ac66b71e0918dd61c4c730ace36a1cdfa12b2579994a80189,
      0x46be9a870a19e000000208fe4f83ecc78eada7bd5e7b8efe73911f8eccd6648000005aaf5cae9fbda8f8,
      0xb000007fe0e90612b8aa2618d68f72cf1bf39aa8b824748e1a0000100ae456939c8996fdd653d6cacb04,
      0x8534b839b307a1cd6305bc3565639d0cbaf800000400704b12c5de21a1ff15b43caa3c4fd8c1e1d4f041,
      0xb8632342f65f161cac4cf8000000fe2cdd6b445e18dce027cbef07e6c23efd5d504fc0e0000020c89b54,
      0x68f32c760000003fa57292dce8ad3f5013d4e9407043bd74dfabad401e00000a66731abf072ea6a6fe09,
      0x0fe8e771aac5bb1baf53915b2490a5dd250ad172f3bd3cfc01d9c2783949ef26628ac55d6f7a46e4d6c1,
      0x0ada2e6ad694ef12da8911c62a30c32200007b3bf04499a154e0dacb92f271cbc2c077d7f9a5a4f9a400,
      0x1e93b4aecda143f72800001fd3861edee794b118861c3a0044e7c21ae4cd18a909000004b6d68d63b294,
      0xefa8000008011a0a1ee601bdded3acf753a7987f9961e98b6c9a800000ffd6eb18b3f0cd257a2d295d69,
      0xbf33b6999a2eb46b1757f093941ca68f89c5f63000003ff2260b4ce6c3c87984ff3dfb27031d61929c2a,
      0x27a9d280e0877ae9bf575a803c0000105b4ff24aed170af16c40612260743250eaaaff5cbb000001fd68,
      0xfa135e6073000000051b95f0471895b0fdf2eba9f4aae74cb1016836011dc000007f4ae525b9d15a7ea0,
      0x6001018e8b4ccdc7d0069c0880232c9279f5ae273045c64a27a020d592f35daddc97ea022ff9c59f25bb,
      0x44f15c850e3105d3149a6e19aec0b9bde8f0000831d0bff2b5df89a500d00d0914c28e6b3515524dfaa2,
      0x00000000000000000000000002546e36cac4af20bb628bd2bd8758859c8e52e9acec0ac0003fc5690091]
  | 11 => words [
      0x021feb2c6708c03cdfd12fa4624140fc0004a6e10f7339aca9f2e5bbb56672349448dc83cfcfb65c0000,
      0x907f597c9080e3905a800106f0510c7d71f230642c98591c53b5e4de4169ae4307a800242acdb5f56ded,
      0x2f380000533bc50ef829202736502a43f7c80f7194f54633cc947000068027701d9cf3ef8bc9d9151c5a,
      0x3df5e1f28485d13bb909b2a261473e406d5fe8e00002339d9fb2cc3c44621f149064fad7fb267e1d2b4b,
      0x5520a4f99bce6327ea4891e8460000814c8ea580e91b88ba846aa17e42cb1114c1bd4d907000000fd923,
      0x13b6c2ab21b000002a7917e2e4852a73ef8891414b4c00981771919bf4db95268ce2c5dc3ef97f760af9,
      0x0007afdf125df70da4a747d74b0f4a192bafe162ba91c0200000d414416a39180026cc80bbe2f87ead52,
      0x13a2dff35153c064746f8cbc82586ed80c0000400e49bd1284d6b0fb4d4e013fd230d3f0d43aff105cc0,
      0xf2fc71fbf202764d3c6000001207222b7723cdad2b7342f78bc6651bbb5a20f596c2800002004950cd17,
      0xc70fb6000003bf572a03005f1d0750c73be35705603e1792ae01b4800000a5f5087340638bf451149aa1,
      0xd9af6cdeb2cd785c16686038b694e08349882aed5000002156ce1b1c1c9387d25a24bd98f844b19d63dc,
      0x93710447ecac8c8b26b332b5f36db1c00949993d51b3cd81c65ad979534af1b9a1d127b4f1fb14a80189,
      0x46be9a870a19e000000208fe4f83ecc78eada7bd5e7b8efe73911f8eccd6648000005aafe6b75039e815,
      0xb000007fe0e90612b8aa2618d68f72cf1bf39aa8b824748e1a0000100ae456939c8996fdd653d6cacb04,
      0x8534b839b307a1cd6305bc3565639d0cbaf800000400704b12c5de21a1ff15b43caa3c4fd8c1e1d4f041,
      0xb8632342f65f161cac4cf8000000fe2cdd6b445e18dce027cbef07e6c23efd5d504fc0e0000020c89b54,
      0x68f32c760000003fa57292dce8ad3f5013d4e9407043bd74dfabad401e00000a66731abf072ea6a6fe09,
      0x0fe8f400ddda15704abacff9940a576cb12cf8032da7bcfc01d9c2783949ef26628ac55d6f7a46e4d6c1,
      0x3d5fbe8f665b25331ae60c9c5a53a12200007b3ca3b6be7f1f0f302195f74c0b876a7c3e768c7ad9a400,
      0x1e93b4aecda143f72800001fd3861edee794b118861c3a0044e7c21ae4cd18a909000004b6d7af076922,
      0xefa8000008011a0a1ee601bdded3acf753a7987f9961e98b6c9a800000ffd6eb18b3f0cd257a2d295d69,
      0xbf33b6999a2eb46b1757f093941ca68f89c5f63000003ff2260b4ce6c3c87984ff3dfb27031d61929c2a,
      0x27a9d280e0877ae9bf575a803c0000105b4ff24aed170af16c40612260743250eaaaff5cbb000001fd68,
      0xfa135e6073000000051b95f0471895b0fdf2eba9f4aae74cb1016836011dc000007f4ae525b9d15a7ea0,
      0x6001018354afbe41deb12651af3c0574396f12ae37c2ecba27a020d592f35daddc97ea022ff9c59f25bb,
      0x6e2a6e354552acb69325dff178ddbcc1e8f0000831c2e11dbbbd8b5af3fa4aafcc47e5ba88d3359c16a2,
      0x00000000000000000000000002546fa8f5773be4a529e4b1b833c2ef5cb95aad57d00ac0003fc5490dd3]
  | _ => 0

private def border12 : ℕ → ℕ
  | 12 => words [
      0xf3e86f1feb0791557ccdf04a6b1ec0fc0004cbec18b21f4acfd9cea3c4d867548185f70e700ae65c0000,
      0x6f56ce282ba9f6605a80012247a98b9ae819cf5bc6fc12ccf84ecbeee7a3c41307a80025c86cf58df891,
      0x9f3800005275e3b7439c6da36aa592160fa52a06ce24f68ce19470000764e628c4cf91ced96c5afd30c9,
      0x56beddc5ff136be1532c0ec846084340e3a888e000022eab4735be47177251e7b671b11cc47780fcfed2,
      0x001939a2b76382225857e278460000812f1aaf4a8a4e5915097fbdcc8c204528a6782b057000000fdbed,
      0x13b6c2ab21b000002a1c05546ff3b2deddc64674f8fc4f33ee9098b4caaf7b168cd90a4c826ed2246225,
      0x0007afdf125df70da4a747d74b0f4a192bafe162ba91c0200000d414416a39180026cc80bbe2f87ead52,
      0x13a2dff35153c064746f8cbc82586ed80c0000400e49bd1284d6b0fb4d4e013fd230d3f0d43aff105cc0,
      0xf2fc71fbf202764d3c6000001207222b7723cdad2b7342f78bc6651bbb5a20f596c2800002004950cd17,
      0xc70fb6000003bf572a03005f1d0750c73be35705603e1792ae01b4800000a5f5087340638bf451149aa1,
      0xd9af6cdeb2cd785c16686038b694e08349882aed5000002156ce1b1c1c9387d25a24bd98f844b19d63dc,
      0x2510da95a4f22e99c3b50422b3cdb1c009391424ac7713154dfbad2b4e01c6dd539695efa85d94a80189,
      0x46be9a870a19e000000208fe4f83ecc78eada7bd5e7b8efe73911f8eccd6648000005ab070c000b62733,
      0xb000007fe0e90612b8aa2618d68f72cf1bf39aa8b824748e1a0000100ae456939c8996fdd653d6cacb04,
      0x8534b839b307a1cd6305bc3565639d0cbaf800000400704b12c5de21a1ff15b43caa3c4fd8c1e1d4f041,
      0xb8632342f65f161cac4cf8000000fe2cdd6b445e18dce027cbef07e6c23efd5d504fc0e0000020c89b54,
      0x68f32c760000003fa57292dce8ad3f5013d4e9407043bd74dfabad401e00000a66731abf072ea6a6fe09,
      0x0fe9aa4dc056767b010e20725a2151d77425651c34923cfc01d9c2783949ef26628ac55d6f7a46e4d6c1,
      0x6fe54eb3f6215b535b4307728a767f2200007b3d5728e35ce93d857798fc264b4c1480a4f37350b9a400,
      0x1e93b4aecda143f72800001fd3861edee794b118861c3a0044e7c21ae4cd18a909000004b6d8d0ab1fb0,
      0xefa8000008011a0a1ee601bdded3acf753a7987f9961e98b6c9a800000ffd6eb18b3f0cd257a2d295d69,
      0xbf33b6999a2eb46b1757f093941ca68f89c5f63000003ff2260b4ce6c3c87984ff3dfb27031d61929c2a,
      0x27a9d280e0877ae9bf575a803c0000105b4ff24aed170af16c40612260743250eaaaff5cbb000001fd68,
      0xfa135e6073000000051b95f0471895b0fdf2eba9f4aae74cb1016836011dc000007f4ae525b9d15a7ea0,
      0x60010150849d0c0832241a1c35309abb4c23ac9974025c8a27a020d592f35daddc97ea022ff9c59f25bb,
      0x97637fe57c74539a11b151c942fabfc5e8f0000831b50248c19b8d10e724885683cd3d09dc9118ea32a2,
      0x0000000000000000000000000254711b2029c8a88ef13d90b2e02d591ce4627102b40ac0003fc5291b15]
  | 13 => words [
      0x8bd9b6b4118e8bd353536404037a40fc0004f087f80d5af7f0d060c9c7ce294ae460b87da88f565c0000,
      0xcb0e926d4205c7b05a80014307039812809a51be61e77994fdbee849cbb971b307a80027aa7a0523c73b,
      0x0f38000051c820b1fa3f91420ce1f9f6f568ec88cf68a953fe9470000922cae37dc9dd6f4baff86230da,
      0xc2db3add01512236234f5564dbb629c04fa328e0000229ca0c8ed5fd7282f3a9437c256f33b1c4cc9aa9,
      0xcfe191ee6de2cc78f86b27e846000080eddda70e680e5bfec55ab9efb1f919590c6368aa7000000fe029,
      0x13b6c2ab21b0000029ac7ce3303a8dacad0f62404e98c7b8e85a57062375e1068cd09cb3c129175895f3,
      0x0007afdf125df70da4a747d74b0f4a192bafe162ba91c0200000d414416a39180026cc80bbe2f87ead52,
      0x13a2dff35153c064746f8cbc82586ed80c0000400e49bd1284d6b0fb4d4e013fd230d3f0d43aff105cc0,
      0xf2fc71fbf202764d3c6000001207222b7723cdad2b7342f78bc6651bbb5a20f596c2800002004950cd17,
      0xc70fb6000003bf572a03005f1d0750c73be35705603e1792ae01b4800000a5f5087340638bf451149aa1,
      0xd9af6cdeb2cd785c16686038b694e08349882aed5000002156ce1b1c1c9387d25a24bd98f844b19d63dc,
      0xb6b0b0e35d37d0a860b6d58f742db1c00928f22e72da62e6413f36199f6e141d27d68d2039e614a80189,
      0x46be9a870a19e000000208fe4f83ecc78eada7bd5e7b8efe73911f8eccd6648000005ab0fac8b1326650,
      0xb000007fe0e90612b8aa2618d68f72cf1bf39aa8b824748e1a0000100ae456939c8996fdd653d6cacb04,
      0x8534b839b307a1cd6305bc3565639d0cbaf800000400704b12c5de21a1ff15b43caa3c4fd8c1e1d4f041,
      0xb8632342f65f161cac4cf8000000fe2cdd6b445e18dce027cbef07e6c23efd5d504fc0e0000020c89b54,
      0x68f32c760000003fa57292dce8ad3f5013d4e9407043bd74dfabad401e00000a66731abf072ea6a6fe09,
      0x0feb81f2d7c41b703a24de53fd7cce0d571e1559b016bcfc01d9c2783949ef26628ac55d6f7a46e4d6c1,
      0xa26aded885e791739ba00248ba995d2200007b3e0a9b083ab36bdacd9c01008b10be850b705a2699a400,
      0x1e93b4aecda143f72800001fd3861edee794b118861c3a0044e7c21ae4cd18a909000004b6d9f24ed63e,
      0xefa8000008011a0a1ee601bdded3acf753a7987f9961e98b6c9a800000ffd6eb18b3f0cd257a2d295d69,
      0xbf33b6999a2eb46b1757f093941ca68f89c5f63000003ff2260b4ce6c3c87984ff3dfb27031d61929c2a,
      0x27a9d280e0877ae9bf575a803c0000105b4ff24aed170af16c40612260743250eaaaff5cbb000001fd68,
      0xfa135e6073000000051b95f0471895b0fdf2eba9f4aae74cb1016836011dc000007f4ae525b9d15a7ea0,
      0x600100ea92743efc1bba76279ad8f4b2a9d9d1e20c656a9a27a020d592f35daddc97ea022ff9c59f25bb,
      0xc09c9195b395fa7d903cc3a10d17c2c9e8f0000831a72373c7798ec6da4ec5fd3b529459304efc384ea2,
      0x0000000000000000000000000254728d4adc556c78b8966fad8c97c2dd0f6a34ad980ac0003fc5092857]
  | 14 => words [
      0xae81f6ee3a1376a25b3ff791287dc0fc00051445ef59630d6dcf3283428eecb1d7ba73ee06be465c0000,
      0x4ca26598127dbd805a800169027493bd3278a1c584d1d8e36a04ec5275bf2f3307a80029de6e440d57c0,
      0xff380000513b21b767879e93224e993e53de4018532b10986f9470000be589e4e2bf07efa658de049fca,
      0x79ba1c9810140e821f64abf167158b67a76348e0000224fef77fb4a17a246cfd79b34ba7f119958b1dcd,
      0x7c52b2951b73cbd1651bc7784600008080a42a51edd8e6d5c8f79840e95865c2f4388b9f7000000fe65d,
      0x13b6c2ab21b00000291df92d10aeff33ac5a4942662edf2b961f2a602fc186f68cc9a988110172410daa,
      0x0007afdf125df70da4a747d74b0f4a192bafe162ba91c0200000d414416a39180026cc80bbe2f87ead52,
      0x13a2dff35153c064746f8cbc82586ed80c0000400e49bd1284d6b0fb4d4e013fd230d3f0d43aff105cc0,
      0xf2fc71fbf202764d3c6000001207222b7723cdad2b7342f78bc6651bbb5a20f596c2800002004950cd17,
      0xc70fb6000003bf572a03005f1d0750c73be35705603e1792ae01b4800000a5f5087340638bf451149aa1,
      0xd9af6cdeb2cd785c16686038b694e08349882aed5000002156ce1b1c1c9387d25a24bd98f844b19d63dc,
      0x48508731157d72b6fdb8a6fc348db1c00918ee67958dbd927465e2d4ec0b3789631d3d0465b994a80189,
      0x46be9a870a19e000000208fe4f83ecc78eada7bd5e7b8efe73911f8eccd6648000005ab184d161aea56e,
      0xb000007fe0e90612b8aa2618d68f72cf1bf39aa8b824748e1a0000100ae456939c8996fdd653d6cacb04,
      0x8534b839b307a1cd6305bc3565639d0cbaf800000400704b12c5de21a1ff15b43caa3c4fd8c1e1d4f041,
      0xb8632342f65f161cac4cf8000000fe2cdd6b445e18dce027cbef07e6c23efd5d504fc0e0000020c89b54,
      0x68f32c760000003fa57292dce8ad3f5013d4e9407043bd74dfabad401e00000a66731abf072ea6a6fe09,
      0x0feef28aa9ac41845dd6652d04c404fe4341055747cf3cfc01d9c2783949ef26628ac55d6f7a46e4d6c1,
      0xd4f06efd15adc793dbfcfd1eeabc3b2200007b3ebe0d2d187d9a30239f05dacad5688971ed40fc79a400,
      0x1e93b4aecda143f72800001fd3861edee794b118861c3a0044e7c21ae4cd18a909000004b6db13f28ccc,
      0xefa8000008011a0a1ee601bdded3acf753a7987f9961e98b6c9a800000ffd6eb18b3f0cd257a2d295d69,
      0xbf33b6999a2eb46b1757f093941ca68f89c5f63000003ff2260b4ce6c3c87984ff3dfb27031d61929c2a,
      0x27a9d280e0877ae9bf575a803c0000105b4ff24aed170af16c40612260743250eaaaff5cbb000001fd68,
      0xfa135e6073000000051b95f0471895b0fdf2eba9f4aae74cb1016836011dc000007f4ae525b9d15a7ea0,
      0x60010045f594defeeccf3933690d1ba54a57d881284d6bca27a020d592f35daddc97ea022ff9c59f25bb,
      0xe9d5a345eab7a1610ec83578d734c5cde8f000083199449ecd57907ccd7903a3f2d7eba8840cdf866aa2,
      0x000000000000000000000000025473ff758ee230627fef4ea839022c9d3a71f8587c0ac0003fc4e93599]
  | _ => 0

private def border (k : ℕ) : Table := borderControls 195 <|
  if k < 6 then border0 k else
  if k < 12 then border6 k else
  border12 k

private def controls := assemble 7952553664559264000000000000000 border

private def facX0 : ℕ → ℕ
  | 0 => words [
      0x7fffee671f5fffc7ad0187fffc89ef1e00006df5977fff8e78d8600060b89737fffbb0bac5fff8aab04a,
      0x8002bf17929fff073eaa47fff5603915fffe3c07cc800042aa821fffe2d97788002f3c4926000c0bf803,
      0x800085019ae00035c11f37ffeb43e646000044f06f7fffcf75c060003bf14fe80000f794f9ffd9c51141,
      0x7fff02f8051fffc84ace7800d38df905ffe0c644ed80015dcda55fffa893599800121b5281fffeb6fbcb,
      0x7ffdecbb709fff652d1b7800064f7269fffba9b54a7ffff08b77a000f17b69c7fffc9f1d9e00009ebf5c,
      0x7fffeff39ce0002751de37fff11cb63e0003ff392980017553729ffafaf3e5d7ffdeb92205ffe7573629,
      0x7ffefd961d6000a6258a3800282cb36dfff4c54def80005c34d39ffff2d6cc780001b7414a00001790c3,
      0x80017cf32d9fff32ec1917ff8f5d8ce6000c6ca86380003795801fffd5384db7ffddfb479dfff2bb21ca,
      0x7ffd2690d45ffdcfc37f18001a0a0775ffff17a1178001c92f7fa00009b13077ffe7cf1719fff631332b,
      0x8001ce69f11ffff414e918000137d4c1fffede44187fffd51aaf5ffe85c019e800195b346e0008a9dbf2,
      0x80018149d6dfffb9f4c297fff1e5f09dffdd2922158000964e971ffe8ea9c497fff8687acdfffd3a0ebb,
      0x8003ef0416e00020d7b0880007a7fbd1fffa15168380002206eb2000116be8a7ffff24ff96000193d20a,
      0x7fffc838c9600001ed3097fff8962065fff91af0d07fffa245c3dffdbb5e0887ffddce6299fffd4289c4,
      0x7fffa81d5e2000f49b12d800286bff5e00000626e28000a11c671ffe4772e5c7ffe7d23fea00186d3883,
      0x7ffd77cd766000df745c07fff9da0c3a00079729227ffec581836000889618b7ff7bab8039ffd27bf279,
      0x7ffd6454411ffdac6e28b7fffc194c49fffe879d938001689fcb5fffcdc46c57ffd61740d600139e80e9,
      0x7ffc07891e20003546b3680001d537f1fff7b2a6837fff78a28f20006d747e97ffd86a1e2a0004ca00e1,
      0x7fffe5ba78e000320239c7fff625085a00014f90847ff8a125891ffefb052b780011b3f382000039371c,
      0x7fff591eca9fffded7bab7ffad1ff316000150dfe27ffc95e56a1fffef169e87fff9820e3200041d76c2,
      0x800047b7fce0000f05ece7fff22d54aa00003fbf58800035d42c9fffeb33509800038ee59a0003c14099,
      0x80002f910d1ffff77f5e87ffef71c2e5ffff278d857ffa9cc9699fffae81e527fff97b691e00096479d7,
      0x00000000000000000000000000000000000000000000000000000000000000000000000001fffec78c03]
  | 1 => words [
      0x80018fa606a01194127d28009132e9e600b7e59fb88014e813051fe20079cbe7feeff4ddda02515baea5,
      0x7f7b0b3d566027fdb8e248023da1603200747b82717fedc386cbe00861b35317f5966ec291fc5d95cb3c,
      0x7ff06d0c815ff6f1dad1580304c5149a002d2731867ff4e182a3dff203a96a7802b8c55bce04b6fc6017,
      0x8026b41ee6dff7c1d3f507e385e2d2b2059469ec5f7fb7d32ec3a00ea9c2c317fe0255db6e001c0c2f9d,
      0x805060330aa01378160307ff6b111c8e0094ab41377feaa6e07b1fd7cbb63917ffacfd3c32004979cc6e,
      0x80120407e39ffbb812e5c800e12a5ee5ff3f8dac287ffc000e5060c05509ea6802a48ded9603c3ee99b2,
      0x8055e42e9cdfc32eb6f657f5e3d4d49e03b0b6f58d7ff032e105e001cf9af787ff9d5d6d32003a96f7f0,
      0x7fc87347012023971134481a223d133dfb3a97e42a7fe809e5bf201a8a6171f80c40e5a16603c6191daf,
      0x80d4be3dfda0c6801f47a7fec7b27a5a007635794d7f7bacf166dff56f5227b80760e3171a0183bf5cdd,
      0x7f744f4a29a00a03e87eb7ffebbe255a004298a64c80107de161205c01a129b7f9062174bdfd69c14f8c,
      0x7f9b23ea96e0096647be380446ea46220ccbcf67467fcc7cc85220662b3e16c8023a40c9c2004b543f63,
      0x7f0b94bb091ff6844ce207ff61507b62017f4335247fe93ac8515ffa1e6260d800759e6cb9ff759a0ff9,
      0x800b88d24960004c07c0b801f69c66aa021b3039e3803eaf2400e0cf054972e809902e08e200d6cc5085,
      0x80304060779faf72eb53a7f40db8a671fcbe75ce307fcbe86a0b2080794407280bab744eb5f7b14ad711,
      0x804ee07f111fdb2a6de0b8013aa3e795fe24719472804b88a3851fdc01f89c781ca832ce420e14338025,
      0x80600f184ee0876504e8a8008c45b242006194cada7fc09a5eede0112c173108052e109881fe14f30a9e,
      0x817bee98e69fe79dc9df67ffc7200c1a0259b58f5c803728a090dfd786d4d69804cd87c221ff75c28f2f,
      0x80173343fc9ff2a474bb98028b983955ffc479306481ae97563ce052d8f5b547fb4e6c3ff9ffb29a9dd4,
      0x8016d01165600a21c47ff81e66f90c71ff8c3ee92580f204928c60051f8d397800b945e9a1feb8d905b4,
      0x7fea60d9ac5ffec86435f8038aa161f5ffcce38b667ff07ef91e60073e6c3d37ff00fc8e31ff063a13b1,
      0x7ff25f47a1e000c4a626480510d554f6009536be2581eb8c57caa016d62410f801f4c56d21fdb90f7994,
      0x000000000000000000000000000000000000000000000000000000000000000000000000020050566994]
  | 2 => words [
      0x8013b85c495f5b445df807ffe23b175def250190af7f5d35e6e4a1053ad44f1817050eb801e665633907,
      0x81ec32ba1f1f1860678a97e4b7af82d5fc8b6ba1418082732f775fb63dcbdcd8307ae668ee22846bce92,
      0x7ffa397de6e02e0cfc1707feaf983055fdfeb45485805d137d0120698b9b21c7ec69ba4831f4b749c40b,
      0x7f5cc754f7e04c855f5f888055a80241d5da07e64c80eed3f5461f76706124b800438d2dfe002b5f34fd,
      0x7d5dc5e86adfa9f532e617ff82cb6115fd165476b180dfd17568a10c4bfeec4806912944d9fd350f383b,
      0x7fd4c4c6b5201f11597dc7fbb305be1e05f6fa09118002f4f5045a300c78b447e478c05b79e3e2be0c88,
      0x7cbcb9c5c1a25c13fc01384e773f62b5dd3bc88b028065d4d90e1ff3080ba43802a2c4fbe9fe09f72016,
      0x80550167aedf861a124a976d1d079bbe2ff13daf5b81b21983e45e64b9a9d80783ba2f5d81d6ff99ae8b,
      0x79061cba921778ce9f11b7bc85769535f91c79383d84d2df4d25a0cc27ed26f7b876e4bf51fcbb71d71c,
      0x8503de197b5f5dcb29b508020dc185e1fde1c18d827f920bf1bfddb9056a24b83edced39d216dc3c3ff4,
      0x834c5a30902028e975bb77d6b325e0756ebc8859778207de0689dcc5906ab147eb8508a16a035342cda4,
      0x86975f8a326057a5fd0a97fc789fb1f1f63dacfaa9811f13bc5ea03204e2eec7fbcd846f2a0509f205f6,
      0x8003298cb11feb73cd0997f38f9ff945eb4ca56f157cff2c3b885721174b49e7b38e15d681f8d2ba8e41,
      0x7d79aeb28ba31efc0439f86ba76041a244f5e11fe2822849b6079b9cdf6cee675c9353a58e597b909b68,
      0x7fddf58cb8607f8811d2a802f69363720ceb954e7d7e124273d6211a0cb4bef783d16b8a6178b3c3b5c5,
      0x7f47a197b81cc4b584af57f19c9ce10dfd9fc67ed780c17fd85e9f5bd2d07c17f3ddc24e19ff4ff7742b,
      0x6ef6a9358e213dfb208ae7fdff9b4465ec45aed8507d6a8fe11061cc13893737fdb6ec27b5ff933999c0,
      0x7e816c3d342067c8d99557ed660c138e004729fb1a76f9a96cfe1cd7ebbb63d823b9e7f1f205d8095521,
      0x805e1a40001f9da0c26e36a70479e986049d9f86fd7859350b265fd083ac5228079c949c9a0bd9c08c82,
      0x80c89be6679ff6ce3d6717e8c57748aa0299a243768079fe71705fb406b141b80777c5cce60819c2c000,
      0x806b36654a201225b19cc7ce4e9dc925f8d0df0e766af01eebfadf49452bfce7ef36eb2aba0fbb5bd800,
      0x00000000000000000000000000000000000000000000000000000000000000000000000001fdf23584f5]
  | 3 => words [
      0x7f8ede8a1821a1abe2e547f964c77db6476b7efbf47ef722ec5f1de0cce95737a64d3a285e51fcd560d1,
      0x80bf6ddde961edc4dd24386692e2fe9e0689df2fa57f5296bcde60a889dd491825436fc4d5a2fc0e9fbd,
      0x808af2180d9ffea9d144e7dd09b212de03f0cea1f97f9b4c1f161edd1b58f3f8218e09ef520070c173c9,
      0x8081621b0e1f2a89c8607779af349bee6d99950b748027f1774fe1be412b557808dd051d4dffb0b20d03,
      0x874e845ba7604ac0b124380d338b4f0203e3366e677d4488d73e9d7bc2ff9d37e7cd34b21a0754e0883e,
      0x7f9a6e35e8dfc0ff47579801b4af69ddf118ad191c80209c62a2af25c5425b98464879bb1247b410aab4,
      0x88a125dba85a78de62dae7425194781a57482b79097f20e385f4201d638fde27f95cedb18e0575c57642,
      0x80dff6986c5ffb07ceae683ff619183d8df80366b57803b46864659fc3b2685923f201cae69de6b23526,
      0x8e80fe415339c88c4129798d83abc74e1a2310bf9472e6b7d9d51c9bb50221a8c6c394bc6dfb541a7327,
      0x73fc34198a625f4eccb247f5bd7ee202046f537a9b805ce113d4a22e947931774e9ccb659dcc026a46ce,
      0x782ef7ae505e3411e6a9187121ceee93c15aecbb637a9c5a22ede695c280a09832f1ed3009e5de830808,
      0x74487cf63a5f229df6410804581cdbb608c895e68e7d5a9c2a68dfa3e47d19d806c855a779f493cc488e,
      0x7e5a92d89920782ac49c9807c12f420a3717cbde3e866805f8553a66bc65f8688df3eece1e0eb227235d,
      0x88281bfa0017ab859ad8e6edcc840700dd6809edfb7985deb1e76a3c376edfda4c447dbe84f5259feefc,
      0x7de5383c1b602a5bba4e37cffbc6c799ebbf670e81827b81f8891dcc9d2de5875b749e790f6633ff2642,
      0x7e3c2ac3a9e37f03232b485429323c8a00985d178d8162e287b9616786404a481725e06a960666c96f22,
      0xb50148dc429bbb96745a9812858c49d22974f2bb218827df6724da7a0317fa27df3abfc39a059e08f498,
      0x85a15d58975f3c07af99a81e9c6bb456053efae4e880ce6f00646842f4865d67bfa3159549e6b92b5c28,
      0x7bc01b7096e10eabd0644c2b271c7871f3b16de4fc8f970baf09607680abb3f7c2bd105de1e37bcd1889,
      0x7e061187be200a209eda18153e86db99f9c2df744f7f357be9fea0d416b20a27f54eab9385ece218c85b,
      0x7f4927fd815f76980b1f788441c337ce0f6d3aa834beadf8a4bbe153e849fe3822727425e5e4074aa439,
      0x0000000000000000000000000000000000000000000000000000000000000000000000000201ed7c4100]
  | 4 => words [
      0x80ec30c491de7ad5aba7b8098e0ec05daae92d8b2a84ee9e378ce07bd73bced85b21969d15a142f69dc6,
      0x7a22a23ec05e1b3bd43d67723f349999ff450d7b957f7bf4a503df9ada9b751739b941abd2580c91edb2,
      0x7fbdde18145f89aba6a2983b24b3345dfe67b24cb27fd53307f5212abce8faa7f196ab0aa602e570eea3,
      0x80a86570d260d87ba8e367a3ff2f50f595d629a5f37d70a33ee69de189310318048bd310edfe0830705b,
      0x78304ef8bbe05d89941d87e57775ca9a00ae988aef830ee89eea62607ae9f4981b96ac6945fa5380d7f4,
      0x814cbc71cc2031cc3e0ae8046c9494120e396a244f801e24c3c490edcb734b17b6a980900db9b8cd49fe,
      0x7820ab179aa3e19638a758cc7981ac71b238bd430a80ccd4ac691fe525fac268065c2068a1fb2361e563,
      0x81b4a9b8c15fb40854b3e918d845648656222f03ad8b3394ec149a70845d9347500dacfe3d29b99de1c6,
      0x7771d6cc6745dd010277f5e548eef4f9e0b38d8e848cfa5fd69b2448fbe487773e7adab8b5f83d001210,
      0x88e2f7f5f4dd513d5d9a480ce21b641dfd6f1e64df80732e6ae8a21c9e58a328c25b491d1e246ca4817d,
      0x864cf1d6c8e2a538c5cd07938d2126b830eddbbdb9848ec0bfbd5c08070ad297d6430a7eae25bd32b801,
      0x8802e67af1e0bb1e9114682d03a4f63a0be8e12ee980a27df95c201bde5ef33800d5b338ae0734ab939e,
      0x83384a05ba5f4bc33c6068168073d04dd2c36b2e848056dc357385f0fd3d9077ca77d60a69f89b3b9380,
      0x77a60d63f327787280c348f2fdbc7f8b66235ed9c5868b32c9f45847f36888f561584248c70b47ad2145,
      0x7fbecbc0c41f231a115b4831425cefae04b8e003f6805b2e0006a14734a5555a9d75d68170c1c58d5537,
      0x811b4aba34a1a78733043795b0e3a2c2074872ff417d10d02e389f6083f879b7b9c52ac52209ca0a93be,
      0x494f8a7fefe4d7ad7372e7e1c436b4d1e867a4ad4277a556e26c659918b297b802ef228922003cef2c93,
      0x799eacdbece05c55a91477f802917355f5544f8f7297a7fe8dd6d9032663ba881a47a055ea2133c7bff3,
      0x86440493565efb8d257a63b424c8ec1a0a64ee74a076a160c83c9f9ed80cd22858a8a2a77e152bbab67c,
      0x81a9882eda606d6f0628381bce8ad41a0195fbfcc2801d4404c29f3ef9ffc887fe19f0c9be0f66087420,
      0x802a7177fd60dd5090eac792f862113e0096333826422464e85b5f7f096d1a47ee99303b92131cc44c69,
      0x000000000000000000000000000000000000000000000000000000000000000000000000020226f5ce9d]
  | 5 => words [
      0x7f5069cc996083078c9107f75840880e1f0dcc1d35801a431b2c20c9ce6a5cf7f00c8dbaea290bbafd0e,
      0x846257fb9b60dae41ccf884b844dcb29faaccf13f480f1813ab91ff2320929786e1bc67ff1e295d151ef,
      0x7fafb5083fe03d3968ca77e1ee923e21ff4cee6a47803a5d5a111f8a8fe4db57fdd24028e60842f661e8,
      0x7f61f9fb70dfa7435ba3686f990fa7b22708d6315181d7590930a0fafc5c0497ef81eaa6d602778af10a,
      0x831d6e6df4dfa0a2452b480efc50ff01fe08b099fa7eae79a28c9f17e845bfa7f4ddbc7786016c3d2ec6,
      0x7f2fe494aadff3dde50ef7fc24df7c61faf705e8447fc389518825b241bd7458194ee522421a57b99b2e,
      0x828bfa35711f044ef4aad7a55f2ea13e1b0377d6c77fbe999966a0083223d527fde95b04260199c68a9a,
      0x7d2789bff360c613c0e6e731049e1fb1e5e29bfcc37b1f91b94c218dc6ee68a80d2666895e59b8834b11,
      0x81197357b528e0847dbd38d1876b36b60bf83818a87b591ac4f79e52bbba54784100b48f160f73201a84,
      0x7e1b717198a0efca5426c7fa3e8ca556006e5788247f909c84ad1dfa3c58a2c7b23c3e3ee9f89b93560b,
      0x7e60f9e7729f067ca23ad8247ef13a5a9efcc221fc7ec9b7828520a627e487f80b3d4906c1f1723e3a2f,
      0x7ce3830d9d9fca9c1ee1f7cff5aaf0a5f522a020ef80effdbf36600cebc44a47fccea6ff09ff1b6b2ba9,
      0x7e71b8e46fa04f388c3a47ee92b2061a09c5bf3ced7c0dc9d1e5e887865e9427f4092e9bf5fff0096a9d,
      0x82cb1fb8655db65ec25887b4c85fbaed761f1eb93f7dcf278671e1d008bffdc8f4e611e7ada6d0c3fa9a,
      0x81b43cffc7e067aab2768804f251ab5a02fafba9667f06fedf93dfd72a2d7f7680d60ffc1a5daf3aad2b,
      0x80ccbc79a75dea46f7ce581920428571fa6572160480d28db2e69fd8f1f1285827aca71125fe00d55cb6,
      0x92bad034c5de2837a3ed180db7d0e4ce019a61188882caceeeab9e2214ed2c7811d03a36c9fc1b65dc1c,
      0x823a249e42a0009f54f7c7fbd6abe36e052e6dcb8a707152d98621dc379c9e0802696330c9f23bd4d5c4,
      0x7db1be9b066057f5b206a979accaa589fd440979fc81850bc8fde01a1f7f6a27dde75d9361fb75c21580,
      0x7f87e3be065f8c0020d387e664c22b360228a11077803094564760396685e3880500cbd1b9fc08395132,
      0x801e27113b9f9aafe91b3817e85503b9f6b06fff51943eaf606fdfe3da9ddda7ffeeaf09a1f894a0b853,
      0x00000000000000000000000000000000000000000000000000000000000000000000000001fe09ddcd52]
  | 6 => words [
      0x801e9e64379ff4e3ca2778025b94f501fd3cd95fcd7efb2d5281dfccdf253d97fd5b0b6ca9fa7c42b5fb,
      0x7f3eb37d9cdfdc73ebba07f3626ae5be01c27320be7fc63d86b5600aec13dcd7f35e6e520603058e10e6,
      0x8020f1513a1ffc5c6b154804df4dc952003feb7be97ffb6da4aee00fe27a62b8018f12f525fbaa595519,
      0x8023c1e478e00da74e8097e5a69fa251fb173710e47fa488c2259fd7b0b49ba80537c8c4fdff653f513c,
      0x7f8b4d6d0f2015cd2d3f37fd4c0373ea0085c05e16803588c8b1a02024ccf55801909c498dffedef560b,
      0x80271a6d262001185357c800a839b74e009ca8a23280105d5f9e1f47c60cb4c7fc38fbbf75fc9ea7f7e2,
      0x7fc2ad5a91a01afb311dc80b794fa47dfcf345b36c800aff5c779ffebc30ad68004e4397a5ffe0ab2f81,
      0x8093846454dfd29982fee81dfeca8c9e033768d223808ff1a4c6dfe837f32188034ab80885f6e0586ded,
      0x80092f8e319f2c9d81c4d7eb8553a5c5fecb0ef7248079c9a8a6202b8804a1c7f9f36079b1fcbae3d5ac,
      0x8012b79bf55feabf719ce800e69a4621fff3a569228013f2f8ac604b412f66f808a99796820045a06f32,
      0x80174d2e5f2013a6b441a7fc7c51a441f11f340f488014a617b51ffb1ce2a797ff2f755da6014cc36666,
      0x807f0599cb60044699dfc8091202ded2019bcd5b057fc310c6b09ffcc1d1c3380096a9a209ffef8cfe2e,
      0x802e1866aadff738334e6802722d92b5ffe0dab6ba80ded630e91f3e1ea2f5b803d383b25a003d187a20,
      0x7fc007cc1de0327ccc2e7806a1b169220e04396b248032a1faacdfe713ff6287e854f6fdee080efd0be8,
      0x7fb216e6d35ff1d8fc0b07fac6f0dcc9ff58f0db5d802968c4985ffe081c2eb830e282f205f8a79907e5,
      0x7fc9c013952053c6041878015aeb329e00dc4eab877fffd826eee00e9782afa7fca5343091fe3b8159ff,
      0x7e41b1702a2031aaebe9f7fe720ed9de0079b838de7fbff8eab7a02acaf60647fd2da3a89e00ba7d5810,
      0x7fcdb657dc1ffd4df662f800f2531419ff6513fcb982142a208cdfe12dd96977fee60becde018070e910,
      0x802e4f4bcc5ff780d35517dca5d0d226002d317f237ff4f36500dffe1e4dc488030334c8a6002e4e14d5,
      0x800965189e6015e49449f803cad28979ff724ebf957ff67882c85ffb6bd83417ff24a162ce0039510878,
      0x7ff9bc1912a00b9b872607ff9dc84752020ff0a2477e33cafda1200917fb1f88008a00baaa012eed8f4c,
      0x00000000000000000000000000000000000000000000000000000000000000000000000002004666f7ed]
  | _ => 0

private def facX7 : ℕ → ℕ
  | 7 => words [
      0x7fff6fc7bce00012e89317ffefd33c420005437ceb800aa82fb32001060a10780020fd2e0200188f09ad,
      0x80036f6bcda000d70ffcd80042b116d5fff3c58a41800159a1955fffac4abff80024852901fff3c67673,
      0x7fff0523c11ffff11f7cb7ffe0db4e1dfffea389067fffdde3ad9fffb1076417fff00c9642002a8a6f4b,
      0x7ffef2678e5fff9615ef6800e5ec0ee200186590838001f7a32ea000bff014c7ffda9379fa0003d5afaf,
      0x8002a18b9f1fff667e38880011867429fffc097c5e7ffec1b35f5fff26a92ad7fff8ce302dffffa589ca,
      0x7ffec771e1e00008921a97fff8b41abdfffc3b47737fff2b6e21600535101a9800071f6aba00163397f9,
      0x8000cf15025fff74c2d447ffd4fc6692000c37c6ba7fffc3e87f200004383f37fffda8427e00012d393a,
      0x7ffd409c69a000e684fc97ff8647afd1fff0472d427ffdf6623c600012e32397ffe95e48ea0018ab43d0,
      0x7fff960585e00261dce908003addd45a0003879cee7ffe794ea5dfff7ad2588800117dc812000fe8e5c9,
      0x80001791e9e000369fc017fffa98fb0200007aa5aa7fff9637ab1ffee436cd67ffe29ded820000239a49,
      0x7ffffd9edf9fffe2969f78000aecf2de002b0bf90a7fffdd528aa000024c6e980001d684e1fffcfaa958,
      0x7ffd750f1e9ffff42725c7ffd4488e85fff9b66ab7800141c093200010192177fffd1eec2e0000a716aa,
      0x7fff5f1d8d20001d90f327fff6ace3cdfffd07e8de7ffb9601496002116f7877ffed77dce1fffea528ed,
      0x8000b831d65fff74aebff7ffecf4d7b5ffd4a024ee7fff7a20de6000159e6df80045190e91ffe9e56c74,
      0x80010f361c6000479dd26800269b8d820002b251dc7fff5b2a3220001396efa7ff4ecebee200112319b7,
      0x8000edd6471ffea709a757ffe6d6d6a9fffc5de7897fff9f4b7f1fffaf598fc7fffe88336e001311ecab,
      0x800501ff1d1fff5b712c5800052c2e15fffcb396c38000aeeb0d1fff8bad5bf800063333d9fffd37f8cb,
      0x80007d167ce0000e98d207fffbd9548200020cefbd7ff8585211a0002dc4e808000537f27dfffb0ef693,
      0x7fffba65cf60001a60ae68006659d639ffffb6be1e8000050a0ee000041dac27fff96929760000249a74,
      0x7fffe89d001fff95767417fff15361720002e82719800027f8b660000b2f01d80003864481fffff2b29f,
      0x80001958e9dfffd9176917fff9891e39fff590d68e8004e9dfca9fffd3dbf9d7fffd08f5ddfff9efca3c,
      0x00000000000000000000000000000000000000000000000000000000000000000000000001ffff0458ae]
  | _ => 0

private def facX (k : ℕ) : Table := rectangle 42 13 <|
  if k < 7 then facX0 k else
  facX7 k

private def facY0 : ℕ → ℕ
  | 0 => words [
      0xffa47033cfff49b1369dfffb7dced1bfff5649c327ffdf97456100154e92f2a00033b1f77bffa398f486,
      0x7989548ffdc00813c1fff5a9b77cbffec776d478001a0d7380fffa839e45a004306fc35c0099107ede7f,
      0xa8ff900073d11c3dffe51285b7bffffc81f197fffca7b72f000be0285f1fff84ac49c3febe7063df8010,
      0xc250002439fcc200e40c4585bfeedd78b93800de38ce50fff6ffe2d0a0014e9e336bfff57fea85800279,
      0x6ffeda4245c20006be2b433ffded78a17800216434f1001fcd13e11fffc8247b1c0000a6ecbc7ffacbfa,
      0x0058b9fe79fff5098b6ac0030c0271b8001e4f9b2eff61fb502fa0015c58f5dbff2c4c74037ffacc440d,
      0x58871486003945c14abff6667f8ed8004eaa6190fffcc4b8e1e0007e4ad7a3fff303ffae7ffad63222d0,
      0x136835ff5ca3efd3400b9f7c9878001cde4adafff2aabc841ffc4b452c6bff5e6420417ff95223da5002,
      0x2fca0018f1ac113ffefd6624f800b06f76cd0004430cfadffd883f81e3ffa11d5715800701abb44ffdf8,
      0x4a00007eb55f3fff3ee00d87ffe9fc088effbad187c2a0026e88cfdc006eeddd3a7fede8abd26ff85656,
      0xffe9649297bfe0fd20dd180041b0f54effb8511a3edfff4467c12bffe79f80c1800b8a7cd40fffb8f47a,
      0x06d380763ffb9a6ce8e8001583d77b0003e2e4241fffdbf2c22c0016410fc48008f6a6404fff5b09691d,
      0x72f904bffa78d60187ffc1e84d84ff809d94861ffcab87387bffdb81f3e78016f0db66900062e634f200,
      0x9809400432d099b800429b061effa82c52a39ffcd724975c014c9492ef7ffeac971970000402ff15fff4,
      0xacc0057f9151b7ff8dd1f29900199eb0db9ff45b60534bfdae0508977ffd0dd262f003341994de004178,
      0x3ffee1c8c3180072d7ce76fff51c265ddffd2ae59174009cf3d86c7ff4edbab9d00223eabf15fff6fe31,
      0xf97dfb3d37ffc01bd8d900186fddfc5ffd4cef669c0028f2b48e7ff3d5fc35eff9698021f1fffc94c9a9,
      0xd9e33547fd5d7ee434ffca0675242001af2a27bc00077ccd547fe3782f175000d6c6b2220002228e62bf,
      0x4bdbd7feac6da8dcfffc948c2e1fff89db770400360e80617ffeba7d8fb000989f263dfff12dd539c000,
      0x1ac8001574879afffb7ae40f20005994623c002cd0a05a7ffce1b89f0fff94ad9791ff6ca8a4f0400123,
      0xf7fda3638354fff00d8002dfff56f016ac006da780258001ceb1cdd0001e0cea21ffeb25510240006047,
      0x00000000000000000000000000000003fff13a321c80012e7b912fffed188e39ffe5485a5f3ffedaacb6]
  | 1 => words [
      0xfee3b400b0104d24b21e001def747e40483704200802343137bafe48f4db759ff19b4111ac0936e288fe,
      0x8e778cb01ba62873be011f5242a0401792ea01a7fe1f89c4730076bfdff3dfc50aed3323f29e3c69997f,
      0xdc902ff99ba0951200b364259d400cc0b6d5a7fe900b1c20ff4ed1ed95a011f789961c09582bc2f57f4c,
      0xfe8ff79b59bcb9f7102413e841108ee4e997f88b6c6d8f00c07fa48e9ff96789831c001a60aa7e7ff339,
      0xb00ae7cbb98dffe74478cbc016134bccd7fd033e326efe41789599dffc0754fd2c0107c4fcaa802c714d,
      0xfc2f701a920053259e8a3fd81db3d6a7ff91962e97090ee3eed5e00146697bac0bb73b2e2e806aa08398,
      0x26a7b2d1fbd17a7c3f40dbea351a87fd11254ac10022663b175ffb4996cd5c00d062c55f801f4f6e932f,
      0x93edf609caa034753ed570b308a7fc31be46670205618fe2a05ffceafcf40e67bc6c1180a1e123ad2fc5,
      0x7c8e014f51946cc022e45bd9b7f0ef174c26ff18234c6d60373ffc493c0340ea4a9c7fc8db80e47015bd,
      0x51fff3328428c00e281313f801b7e8bf430482098a4e5fce2cc1a80bf6a920f8678177a01b2410c6401f,
      0x01fec35a26c34018809af7f9d05181a705852bb62060102f4fecfbffee6495e47f00492167d00c76b03d,
      0x01b608e0c04c385418a7fcdab3f754ffab093767a0038f1630b3fdfab63cba7f50efede6b0027689887a,
      0x30621ac07f1743dbf808b06b6d370cedf1e037204213114abc02fe05e6ec7e78ba68632ff76aa18d6200,
      0x902bbecbba4d7017f9b7bb5567072ef40f0aa06a558c3f5bdf35765eac800c0c29f6b00104d4c35200c8,
      0xcabfa07403fda8076ce525b2fe17cebe2d609ead6cb5ac348ffca3d8806d02de1d8fb347b29ce1fa9d97,
      0xc01356ae60e7fb38cca8f701041e6b1ba0147fcf000bfd8518b1ef80417fd8ad2fe9a431f9a2003f2cd2,
      0x84597156b8073c6f93d6fd6d11efaba01001ccbd9bff4149b2568062f5fcb710678985e9a200665effd7,
      0xf27cbad827c13f914104e1ec680d9fe06287914bfe55f51d818308e7d4b00fe546c24391fffdd3bc45c0,
      0x98ec381a2a4dd603004b5bcc405fffead1632bfb484a4567803a99b6c2aff4a94ff3aa010d918821bff7,
      0xe067fe53d81011007188d273dff941b91723fca054b76b800cbef86c90097af4f90e0f70a5ffed3fe3fa,
      0x283d65ece865013bc42bc5200dfd304d03f8b488ee537fd8430c91d000199de66e016a92a2ba3ff169ca,
      0x000000000000000000000000000000040100cd62227fe8828b950fff935086920262dacde040296c35a3]
  | 2 => words [
      0x1cd7d0a36fb4f1e90c2e0062f7d2213d6d4b616c57fbbc680ee3072cdd99e4e06f8c751813cb5bafc725,
      0x1209fecfa4798fa355f867842ddd3faa59cf32e805e94647ccfe0065e71fe045bcea8e8c40979aa25880,
      0x3432700c2aceea32014f1978c7bfcac9b8d68803f876f071031af78857dfc54484fd5bf92380c04380d9,
      0x8290280e80b8f61591d77ae73b648a7036380c6e5c84c0fba5929b939ff9bac57a14006501e9687fe3e4,
      0x0fe96d839db5ff650d0b1e3fc5cdc996680ef6996c0306e963f486a01e3657054bfaed2eccfd7fa727be,
      0x0d07d84235ffa01be2a140ab776c4b77feb82f737cd6fef62b9f1fd88063959bce15f069667dd955e6f6,
      0x344c2c7a10f6e1f0393c090c50eea80c7b0ba902ff6ae0740ee01548485e43fcd84cf1407fd09bb4ab50,
      0x9d5071eb650f355ec56ca3d1383822808f3880f1ce78c9479e3d82384b63a4f189dad77cf30dfbcf110f,
      0xc93de6700498f0bf055c3799484874b487b107b9c3024f1eedf0bc58f4007e46ecc47fd54b4a586feb48,
      0x0e00aa5dbfaebfc701fdf7a7fb94b81a38f41aa6fddea0ef04129954281e8170b07a1bc6077f4bb90d7a,
      0xf62ffab9d52d8f68d609081eb2a4a82eea718cc7ce5fb5b418cb8c0c5c7a9d8a8481d8ed34afa43cdc97,
      0xed37ce81bf34df4b67f810b53c5df701478ced1d5ff2731d977c08ebf0ed4d82eb05f8d2d032fe631505,
      0x308c85bd8d3e7f8ac7d445b8d918b94565aff21f083f7978a3f3e1d5f20e85156e9134b027c997faa5fe,
      0xef3bca7498e3603822360826b4e0f251453cdd2e0e4b7cfcb22be58d708045ad7b05aff10a49e165fe18,
      0xa641348fea4107ea5f51774f0741d3968ddf7acec64073022c4415fe7d5b87e5e27178c7ff630a18ad24,
      0xbfd531e7116800e791002afb7b0606351fe754f6f263f9c7ade33b80894effa4d0158ccb8cc6029f7aa4,
      0xe7991cb147d56f12a43b0e91df6504202069292a53fca986df238029320346ceed8870afd1faad34c056,
      0x869cbe17b6f97e5914e859038dd060718f00ae840e410683906ea362ab47b0aa8cf51a29fef8387b4b3d,
      0x17db5799e3770b30fea4ee61d22039ac9f791c1562e3aa727e4c85b14ef02a02131931fc6daa0e373fe7,
      0x017805f5319c58fdb3ff109ce0163db429ec0e4c814dc580ef2de7c78fd1273e4da5a86af83c19c08c0c,
      0xd6b024bd2b32fb5ef30b22dfc73a14ead41842a3196780b7f97cd34ffae80217fdfc3396ccfdc04ec912,
      0x00000000000000000000000000000003fd4eef85c48054563d86100ff1c5d92df4403d31843f2e8ee144]
  | 3 => words [
      0xa42796ec30712316ba01fedc798497c5a1cc282df7e162cf22f6f94744d3095f24bab4cf4463f20bd3b1,
      0x1e0070d0824f5e438a113816b00ac0487a84bdf7fe9a855e290270980a7da11317820e0399ceb273087f,
      0x5c09901062287345f9b28a1e76c033445b8f47feab680d08fac2f71d016034d343afabfaaf63501681ad,
      0x212fbf715750f1fbe01656e34752b1d5d87807098170b708fac51e07a0035a7f7c2400d7514e5a803858,
      0x6ff62934ee1e02d43d54eb40122babb047e493e0e7f8f5b80d202c5fc2188fd3a407451950917fe48abc,
      0xef53d4d855ff8c9693c8befa8d914b4800ab580d2140fbc69a7e20655d0cc4444d929dff0883f8cc8002,
      0xb4268511e50508240545c95b7221d7ed398f8f2300e70a2f2cdfded227933403b7406bdd7f9e7378f4af,
      0x48420df02db6e2b938f100ad5657a87ee4eff31a14ab28f5221ed8cc19e4d356ef666984ab577d00eeab,
      0xd3d643db023f0ec20f54f2e5878a74212b98ee679c58c0a1be2d503c8bfdeea7de99801534e4ba6ffa0d,
      0x55fe659b5cb2403e9e98dd07ffa390ee68fff9bb79941e5eaf652893cda4986792868c4a396017697541,
      0x0fb918af686095c41e4a77d26c2d56df17d36e66bce0690afc8c4bdad12d766b7a06f4072cf0ba1c2444,
      0xf2ce65a7bfe393f72dd7ef9ee43dfafee8f72f682007925a34b3f545fa61af7bfd5285bd0f5883d8e55e,
      0x4dfff0439fc609aa8820e4b655b377fbb05cb520dfbe19124c0cabaf36af7ab1a580a5afc684724b3dfd,
      0xd2a528b294182697c4dae95b5928dc1da897a5a501e097dacee014321a7e9dca71a6b02ac09c9465fef8,
      0x333f239a79c1b8093419e84cf8286729735c3eb93e4acd81a54d72c984bcbe6621edc04d94032ddb59e7,
      0x3fc63ef6a2d8161818434104cb2ee84f6061ebc9b29bfe1a6af0187f35618f54902b901a3a71f8217c70,
      0x53f8bfb2884bb12d6eace68aebd398dfc975e8d61c0433f083017ee9efa14d703c116e73ca0e3edd29ed,
      0xe71e5b4795af6900cb22e987e127df99bcab11fbde9bcb48db9ec8afddc26eb382348922037f2c4c3fc2,
      0xb38bc870a447efd101eb752cc25f511ec9379be3920b7d1b837637423e6fd7311f026a02b70f8b15c092,
      0x3367fbd5d55bc5039f655d429ff5bfed93abec65cc84c07ce8112b14104b6060eb269ac71b68873f2fb3,
      0xfa39aa926edf04312ab1d2e03b7f7116ebe6b159e3cf7ef6f6bc53aff5c30336c9ff894dacd23fb10803,
      0x00000000000000000000000000000003ffd5fb832c7fbfd7bd108fccbf82f3fe116aec0aacc09fee5b8f]
  | 4 => words [
      0x78498ca02fbf19e8303a01404b06c03c4304c1b828181f17aa8cfe0fbbcc69206933a06c3bb8ca735ca1,
      0x033efaafa868d02921f116326445403e7ff80bb7f81cabc1d8ff908b05851e9aad6eca6439c9b3c27780,
      0x5d4c2fe6595b9e6205bce9450d40011ad21287fdc3866b590351fa2b3e1ffad6913ecbfda207903c7d0f,
      0x17f02926316169eff2931295bba8b1116787ec4e852a1ef90e88853360212f7068d3fd1c354890801851,
      0x1022f6fd68a9fd17e478d8c028242f24f81304c071d30626ea3748e0293ba3d603fcef599745806c95e6,
      0x087aa2ee1a00d7fdaa50c09f13eb5ad8024e0a4198d79ed1799cdfb2d31924e3d11f3f11287d320205b5,
      0x37e81d3e1353c37ddf3cc6f97255e80ce0404240ff63e6b123a016c9a75493fedb0fd51280a22004cc90,
      0xe9d2b22577f95fd9c34a9f86300844a3515098f21cb4b8de1f6dc1c146c35dc14c094e7d703edaea508b,
      0x1659cee18c82c8be97caf74e88471c2c3cbd0c73d404875efd97909933f007fecf0081899d39f00fd0db,
      0xfa01288652c23feda2483558046ed23b2d0b04d40e2da11a43beff5c13665565027e0dc5da8e2b9ae24f,
      0xf6f9ca917b2c6ab0ecb79815e335a8b6f85323d830dfce33bff29c1b9b187f9e826e0a571a2f8a04342e,
      0x53efe81140ed44561e17fb1fe1dd54fff3de1d6b600682181dac035609ea3881de8b933cd07a543ec2e1,
      0x65a5423e67a6bf5c581d07414b14bb1869d6a9dff40e03380bfd9541aed982ab28f424f01c5dcd2b3a07,
      0x9158d01ff7ac53c822c174bbeaee7f57d10b9c53689b424cb26f26243e814feeff85afdd37fa5b52031c,
      0x5ebfe640a947c808e8dfeff9024cc87004e4bf72f55313385864f10c7d3534fa56313063cbc13e136837,
      0xc07e102da007f0454c1a38ffac47bbe19f7d44d300b4089d44b9aa7f28f802e3afd37450096a02424db7,
      0x66c07fefb7d347014fbd0ef54070cd9fdf282da4cc03b357da7d7fdde10a96d0aa5933ddc1f7b1fd5172,
      0x85bf42f8bc6312488eef2fc13f71a00bf2e4be7418d1e2058a6d835c61c790dc74c22b51fd0470b33e3f,
      0x49d3b7dbe29c2b1aff16cfc6c32081d22cfcc40b9c1385f57dcda5bafd90075dd5167e003518ed943f73,
      0xf037fec7e60a82fe18b19dbb5ff4c8d1d164092249a23d82424507fe2fd495a2f815a2f7cbd84c40637e,
      0x96b8e3f3a624ffc3d92f145ff47d3758e40cb8b1446f8082599fcc902376ce067a045cfa62b73feaad0f,
      0x0000000000000000000000000000000402b744e9a37ff77ed0d9502bd233044df84831e6fc4088077730]
  | 5 => words [
      0xd291ceaef00bb9ab6919ff4bc5930740b5f47929480b60ac4a13020f7cdf61e000beaad14c12086f0df9,
      0xd754571019142fab3a04b3190ee63fbf5b39a79804a34df72effaae6e237605bfe90bd33f4f71f3a577f,
      0x2850f004e1ffa1d1fe4b1a9740bff63a5eeb8800b855592cff33a666a69ff9ddae404c07c813a421811a,
      0xfdcff5b45d7e4207b29709dbc0f5e92e7d48081f4d611302085291149fe71040aac4018e1d97387fdb16,
      0x8ff101b46c6200f2c04a2abfea35ef32a7fad258f56efe91269a861ff5b7bed30c005dbd07217fd212bd,
      0xfe40807bfdffbbff3f653fddd890be27fe8aceaa3d08c97b95c32015df28a0dc0a47b9300d80bbcb5dcf,
      0x046a8cb5fb20f9ef99c0aafa7c8af7fcbeebf1bd00279dc5b29ffa77b48d83ffe652670a7fc3d451abef,
      0x252885f3e33c81113f568c893987effdd54eb101e96718c35ff7e384822c230f970dc6807774128c0fe9,
      0xd3a609f0238e56c049ecbbcc37f1a56f335efd69e59352202fde3f6a9c090963af317f30c82acbd01e5f,
      0x09ffadffe7bc400210500e37fe38452828fc285183391fc0fb6231d3fe1f727906800eac6466f0d0def7,
      0x01b299da1643aa973cb687fcf06e5cd300945868bb60073cff30ebfaa9abc88c7fc0e2d2feb015a9ac2f,
      0xbf8e8b9fbfad016c218804f9aa2c5500228b99891ffc9d636e23fff47922e27fc1751adb8fea1153c52a,
      0x8d2c8bc0233288c3b7ed0d80e7950c45273c575fec6101c58bff83bfa30b7f4454f19b6ffb93b70d1dfc,
      0xbc7e3cadefa35ca7f9b3aee8db021afcd46aa0b882adacc3df965f8c337fae1bc83af007f7abb0adfefe,
      0x15c01e4afc0517fbf5cdb2c2fff409f37ddeb10314065c1fcbc2f51e8081996a834fcc68da62e5fca814,
      0x3fd4b84d122801723a3882ff748ac690a01e7db47f4c01f2b1ade48077ddf13a700b4013ff9e0136c2d0,
      0xf5f5a2c2b80814367450fd4c9dee2c6012ed7001abfdd04acc7380487862264fbe0afaec1600700a2f42,
      0x88b8ad57c8002bb2e102548b164c600569d91413fa7ef7ad8483727a66268fd1f0c58fc200b3ac4e743f,
      0xf398b802ae8dafb90021e69ca95fe70276f53bfecfe35f0f8067238a811001660ab999ffaa79ae0ec022,
      0x097800e0606abf004e591650a0053f658e63fece4fb9eb7f98b3f7f7100832b5275a116bb9f48abff25c,
      0x883a3e7b218affa2e938bb9ffdcf5044abfc80e93c777febcc38394ff053dff7d9fe77d2583dc0170ca6,
      0x00000000000000000000000000000003ff156c6dbd80092aabd56ff592d5b17600b00fa526bfa631acda]
  | 6 => words [
      0x032e88440fffa36bfbc20012d001e73ff9f5d8a167fd6d94e3acffd4f1f43c5ffe095e34dbfeeaa3a4b1,
      0x930486cffe1ce4fd41ffa65cb228c0072ab5bf97ff95526d69000be639dbdffbfb9d345c0086fecae280,
      0xc3d610000b153b520021c09000c000fec1afa800018fa689000d1dcc01e00103a98cc3febdd7241a7fec,
      0x479000d71556f1ff289126b13ff1cd982987ff3ebe2e8effd6c246de2002d2e288a3ffd9bc4e9480049f,
      0x900184f6e6b5ffeb2be5e3c002673bb0d800699ae94100194a92e7a000b0e0e2e40002b1ea008004aa2f,
      0x0027f0a93e00060af7ff400270acd69800384b1282ff698b05885ffdc4528393ff55e795ea7fef8da54a,
      0x52a881a600422dda583ff74bdd1fd80064c37b04fffb4f8fdfa000a4d0ff0c0010da6f9d800666516dd0,
      0x73ab8a00b28e2d6c400a54ae253800c783a0ccfff63104d9a001baf287abfe96cf5e627ffaf9b910d001,
      0x6df1ff999e35e8bffce331d5e800a0683547001bd591aedffe1fed28b3ff5226572f800f1b50150ffd96,
      0xde0005e64cb9bfffd054d3480020c1697700363b9afaa002f077b4340003e1437b8001db91b44ff7c353,
      0xffedf4584ebfdada11b9a80014bc0782fffeb9fc9e1fffc86d1a34002f14912380007cfcf62fff388430,
      0x3bc95dbb4004b27a5b87ff969d8e66fffd67ed83200039745f8bfffa9aeef080010ff7f190009e982bd1,
      0xf74cb4c000f913dd48017796b200ff8a4e9e07e0019a120fcc000dedc504800d4773967000257a4f5a00,
      0xc764c0243e5978e8003b8ee8b6fff6045b91dff8884508b4013b52dee28003d46ba7afffa372183a000d,
      0xe53ffde71c71e8003eefe7d4fffd046ee160112e76207bfef7ff0bb07ffb0b1d7bf001ea6d41f600209f,
      0xc0029ef315480012a17e07000d0fe9009fff62ce2763ff69ccfa4b7ff90024546fff47e0a5b1ffd3f1ef,
      0x020052a087ffb23724ad0019f4798d5fff21ae6e1c0022ba5a327ffa8b3d04f003f10ab4c600167df48e,
      0x5af9008802f4d2b4a4fff1549d859fff8a52820c0040242c5d7fdd4c5f4f5002119b36cdfff7a22e5540,
      0xc7cc57fffa92dfc4fffef9fef72000d90bd05400028d712d7ffc5006b76fffd90ca3a20005fb7ff8bffe,
      0x8ec7fff14e808afffd5f5928dfffaccb29d4000534030e8002e0d0a0efffa8770605ff4f6dd6efc00057,
      0x37fdd151192500079f14eda0003f013d4c003f57bdce8000ad476750012034e80e001634ad29bffe1613,
      0x00000000000000000000000000000004000c6bb8787fff675699d0007d7d90da0004177190c006f6bc84]
  | _ => 0

private def facY (k : ℕ) : Table := rectangle 43 13 <|
  facY0 k

private def rem0 : ℕ → ℕ
  | 0 => words [
      0x9326b6abd90dc8af63a84efc83711d73010000005fe4eaf01c9f90245c014b52ce9c241643babd800000,
      0x850657069cc2048ac573e256fdafcb80000017fd680fb43d72d537c7fe57e870de2a0319084000002001,
      0xe0d0c7bcada52aa53b40e27d77a0000003ff8b00f379973e7626e0e0ce41da92235012d0000007ff9294,
      0x8c04583a3801d0a6d72cda300000010028f7f6cc0a28ced98f6bb5bf3f8a66921418000002ff5711dbf5,
      0xb6446282930df5cc71bf800000400678c226ef82485f3b3923ac49b0f948851e000000801900afcf8c7f,
      0xb7977946f742122be0000010000d8b351dbc9f2fc7051db3bf6171b8fc03a0000030019cd47bb5911de4,
      0x3a832d8f90d7b40000040076bcec96258d173e803ea7ed2c7ac27371800000080003c0c3a385183e6577,
      0x015e86a0c40000017fa6e64ecc28a1eab881fd8e522bb317ac7e16000001ffc8a8f280c051d7f54e1eec,
      0xf1831800000040072a94231d6c745f9190344398eab53bb13d8000007ffa372dcb3827b9b7ea72e0a2e7,
      0x69140000100045b6458fd1a15b7a8570a84c027a542163f000002001b71dc58646df70b054f333c1c605,
      0x000005ff11109a0431eb13aad8149bfee8ddb5b2e95a000007ff12940d9648e275d72bb636b0ef9581a5,
      0x00ffdd0539b1c20d6ccad240e3ff9813c635602d000002002e9b8940c7206c5d8d76f5bcfebbfd2246d3,
      0xf9e96222b3bd4403d66d34c57f3e1a5f1ebc800000801c0c87f71c842bf909094cdc92baa249d1718000,
      0xed1dac3d07bda7197db2ba0b1720a272a00000200027987400e9776a4f007163d1f5961c5f8f9000003f,
      0xbb3ddf4e8d72c4f2c421cb6f474e2000000bfd7e3685bc7eceaa446270693c8aa4ce6e7f580000100039,
      0x12eb9b6be8b6513253d23f12ce000001ffeaf1bd5f70de3b06001b5258b5367f30c0cc000004002897a8,
      0x30ee64b8ca09eec1b7daf4b00000800032c8fac298f8546e73377ca76c1ff82787000000fff61ba55828,
      0xbbebcfebed808e53196000001fffab0a94a89048d52a5a56799af37e8ef9d680000040050bf9f036f279,
      0x2ebaaf673045886000000bfc19c0554d8315cb9e0b70084b22d87df3d38000001001dc0f35c5d92cb205,
      0x993bde4cfa1d0000020022de7ac6f71fadc340dd325ea8b36b763d7400000400a91b45c6a669fee3b861,
      0x15e4e3daf000007ffb1571b15b64e2f55d1714ed74202f5c8fe7800000ffd57c1fa60ed6bc9c9ec8d951,
      0x8ac6e800002002e392346ac9bc1e2375926d2b5751943938e000004007f5e6255aa8c194f8e69422f13e,
      0x5a000007ff09b30cccc0d2bd51cce184bf93c4a63c71ec00000ffe8e3885c92c2b1d2199505c466dcab1,
      0x000200127db8a877ac140bfaf51f3ce281f6a64ff2e00005fe5ed9372e0bd44321c08324b0d52b915694,
      0x8005b301e08f0607f83657acf8488bccf790c83d4000ffec5a5c0b56d3077d9feaaa6a21182f402cb07e,
      0x71d9b094807c27bbb78ad3b24359a5d052a380003fefb4c4aeba17487ceabee295aeba0cb3e43c2d4000,
      0x84c6fc22d27513ea0cf905ea7f32f5c700000ffdf8d8837a18492bc71a1b6dc9e744ac89cd9c00002001,
      0x651cab572e1a1819baae5e00a862300003ffcb11b75d67380f61939f9731ab21acd3d738000007ffe3f7,
      0x3d3a925f75e5d60dee42fffd8000017fb9c09294b9c2d84ee2696f87f9e182d6666999eb460008eba484,
      0xf19a2b24f18352675a8ee6000040099271e996851530d71f9b6a40535289b20010000080069f81bc4290,
      0x25bb1cb14d65dd4a9400001000914035d0bf5f91959032ef8fe808a65b4c0600001ffb6d00af7694289d,
      0xa8afc702fa1044000003ffb4ecab87396fe0cbbe415d752b3292441bf0000007ff19507a0aea59340bf8,
      0xfb88f48bea800000fff691993d7aa813d5af03817980fd96cf8feb0000020014fd2cdd423d87a3e07df0,
      0x34da286d8e003ff496f9f7775687bae7dcbf8c562be02b92e6ca54008006d7f5583093e6b108b6a53c2a,
      0x8480000010012b8e0a86fe2efb10e04d8622b8dbe7b5aa4000002ff14a1a8aab534acc210b2b3136e054,
      0x800003ffd14070de797a33cceb52e754ed7a3c34d20d000008004b53ee0d1e59d691237d25f00fd101ab,
      0x0100089dd2613c5df54b5b568850ec034123b28c0000020063661f7cb863e67faaa5f6d1cafa6a6cee4d,
      0x027fb5cdcb941736badd4d259d3cd08270680000008003d2ff08bb8be5d09d56737c96c180e01fdf0000,
      0x06d7e17b8f57469796c1717af48845160000002000cf1124893801ca0620ba8d09a689240b96f0000040,
      0x50a0fa7b42431bd1d6f85f8e6656dcd20007ff68b0ce8fb7660b96e672a83d7b192b500ce1e7e00ffe21,
      0xb6e61cda0dbd3f39b1c5bc6d74800002ff65a6c36dfd63378047b2e31247b41d103659100004000aeebc,
      0x05d62318b44741b7c6a5614000007ff3c0167c769287257b4ece7de89b6cd93571400000fffbfef77494,
      0xab6e32bef0129098241800001ffd803a4dbf13b700a62417983954a5723805400000400358022bc5dd7d,
      0x37cd8f666074b31e00000800f4c9efb929ca514b640ca429afcf668683d8000010006c1d39a7e0b39039,
      0xbad224a914e000000200009c5d3f670c2285fa36bb1454291c20718e000004000b9fe711433af8dd2b77,
      0xbdeaacad51300080030b5afb36d3747bbf505cb39cffccc07a58513d010009c77ed7fb3703fd64803198,
      0x3a080560001fff663e3ae6e049d67612aad700eaa82999ed47800040065b35e974a0a6f96f8123a9984e,
      0x0000000000000000000000000000000000000000000000000017fb6acd60795d8b626ecce19b21f14a96]
  | 1 => words [
      0x46a2040a49526f2b42d02e442d1d764d8d0000006003c84bd740fcbc94a381037a6aa590b94d1f800000,
      0x7c37ed81c5d0d993137d9cbccb729780000017f39ffae3859efbbb3cf242413d03df85af5e8000001ffd,
      0x8d4e7ef60225894506902322cd9000000401a3cc40807834b448e9ac55b25c2724017b7000000800be25,
      0xa830bfad77e4c1f806b1cf70000000ff82e9f633af2f2c1ba17fb136f96f55d0996c000002fecbf004fa,
      0x52fe6603c91520738c860000003ff4aa152afaeb3232cf76c3f3832c69d07b640000007fb80645f87692,
      0x1efc8f110ea76805b000001001dcefd6acd6df30ba42be8a7d1e75f439786000002fd0faffc0411ed657,
      0x3366e3f31656ac000003fedd967aba4ebcaaf09a6a9f6e3826a2954040000007fdaf7f99fd2528fd6e98,
      0x2e8bab61b60000017ff55baf984a592321e7684e0526b131d02ef8000002008f92587cb396ee09a5be23,
      0xbcd3c00000003fe296d2fe291676475598f89e872d451146258000008028c6a2a9147d100c89eeed1695,
      0x970c000010038f09a9c11bcb8fc92bdbc794a1267e4dd96000001fefbf2b6d9dc85940c4b03187573c2d,
      0x000005fbb6fc9471025f6d9a8717c9fce413b4e9e6c0000008031f24c36350c512f4d2d67eb440c55251,
      0x010066dd07271be59be208bb19a5252c890574be000001ff08a6e5c6aeafe33386fe78e77dbca3e77aa0,
      0x04e3c70f895ef6fca0326a7aec68c4f34ffc8000007fadd05b15690ac3847c3067bdde4f4b17c7e00000,
      0x4479e4f8c47116b8f6825615005121013000001fffaf74c318bbc8053c5bd76f50e8f5e618e5c0000040,
      0x83f675b132093411391cef7f77c42000000bfdc08385f9de17d60292e22a18aade9c9b16a000000ffa19,
      0xf1c569aed7a70b225069a1590800000200c9b87dd9bd9901cb5a17b9f5104205c2c8d0000003febf448d,
      0x890888bee263b61695640b6000008027198946abbef40edb309da16389f491367e000001001debfb2155,
      0xdf938e0d115c4cc8024000002003a81aca14b3640728b79567679d10354c6a4000003fe0250d9471586b,
      0x7aa648b4e6c28a5000000c054a8f146747afc847916594e2ee772854e95000000ff4b112158f824d27ba,
      0x27efd014d7ab000001ffb8a4475f9ff48dfa52bb63bdb8309ab40654000003fc95e269a114b9ea9031cc,
      0xb45ebff6f00000802ced20c5c3f535d35f71b04de2f83a383b7b000001008eaeb6bdb54a046e5130d433,
      0x1ea21000001ff460fe08be9e55fcedfe2f19f3f55c6634174000003fcc3f62aef7f8a64a53417f2cf142,
      0x9400000807a2223244a5f4dc866a72db39ef42fca37e4000001008c19685473f5cfe6d4361876fd70be4,
      0x0001ffae5f6511e7c8c7856ef335268882479ce0e2e000060155d913e38679260282809b5ffa42fec3fd,
      0x7ff0fb03b1e8d436106b7bc77f7199dcc383443d4000ffffd1d16c1055a06e3af7b021f68a0b39fa487e,
      0x17c49a8322518469c177ee20b61413fa60a380004032cc70807eb92cd9970d510b1bc64e12bac02d4000,
      0x36c2ae87d6dc40154ea717fc08f2aec700001006688848eba19ed17b7897ceecc3c85a98fd1c00001fff,
      0x49dc95b4d688b7ea24fff38a93f230000401896e85db81dd41e38155f5271eb42bb7d718000008027a66,
      0xbf89b2318d149c9914d7842d8000017f74b360380e28ebe07fecd534c640e04879508ce345ff639a319c,
      0x2ed3172f9d5bd6b3dc19e600003fdc924fa26400aca8ace006e5c01dfe2f4b6e1000007fe8517837b8a4,
      0xd0d6d794c71fbc4414000010018340918ffd786566c13054ea1aaa4a6263860000200b6fcaa419180186,
      0x999dc354ecd564000004015a75e26cb116b4d409cc8ea558abf2bd10b000000803815eca33ed8a418872,
      0x20c8854702800001003e06a2e43838e3b6f83391b6912e9aff9ebb000001ff58c57e19876898e41117e4,
      0x00bd896d8e0040273dc081d5233a37d263aaec7d837a1efc680a54007fe508bc3ab3d3bf4039cd6f1675,
      0xb90000000ffa17eb51998f3f068fce7adf929f7da5d7bac00000300773aaddd820a36f6a7ee2c1767ab5,
      0x800003ffec395b1f77ecf4c9b65d9b9d644b35ed51ad000008003397b2b0a19d079ab3167e2e0f849ccc,
      0x00ffdc120895517f8eece1e4475a3b873716c904000001fedfa0655b827480444e2f3bf55c5569d9b50d,
      0xeab8ff7350f22b73ccfae3eaa12454eb14660000007fe2d083f02d2fd5d4cfa8d82a848360fb3af30000,
      0x8a7af26876e6a49ce6a7394905574b1c8000001ffbea66ec5ccce38dba04d051b1a754601951f000003f,
      0x892d15e64b5e1221338032742e898cd2000802831786e91d6898b3eb6324249dc9cafb4b65e7e01009de,
      0xf06aa034925447d39c87b5df7c800002fe716c2327cbac9466ab18ad7aecfb814f5479100003ffb1d0dc,
      0xe4425b23c4461e97821067400000803367209db2870f3afd993e9aa3265ae5f2fd400001000e54469452,
      0x7891b1d5e0b577539c18000020096bcac10e51d75b177874d7b353397a71d84000003ffb7e6b6ea69e03,
      0xc3a2263345e39c1e000007fa714b30fee7996c17b3f9a01005fbc7c4099800000ffd5af1a30a37ad7156,
      0xddc300b7a1e80000020036641e1d3d500ced08711944e46d37592f6e000003ff44ee77e9d13c7fd4b493,
      0x1448b8715130008004e40d9ca86cfc78e192a1a9c213070f5d02d13d00ffd63343bbc47ba2f0147ba439,
      0x519c856000200223524179ffb3e0b17f93ba03493be16a914780003fd7f26add74b7bdf611c830801669,
      0x0000000000000000000000000000000000000000000000000017f6d44df067697afed9e4c88b308038a7]
  | 2 => words [
      0x83d11b6d5c10e17440ffbd8a43b9f1596f0000005fcc6a1244e754ee8dcc64accf960efadd54e5800000,
      0x3c9de263caf063d84a6ce83ac7530180000017fcb01ed3d376453564aa7cdb066d19717d0fc000002001,
      0x4a7d492785c5d3a5d66b68990660000003fe8540eb97665466b587a7a4932dad017f439000000800260f,
      0x3f6047fed73292921f8b4a1000000100712c0273c711a2ad389b8d9a5b13e4f39c2000000300864575ca,
      0x9a291d04e1245549e298800000400a0facfb74b104595d0297a418707f7a8d5a0000008045bf8c31ab86,
      0x79b41150a6acf8578000000ffa641bd649504ac468151027f6594c9fbfcc20000030237583f6f57a28eb,
      0xdf5c10881491240000040093302fe4ad1b7cbdcbcee6a7d0966ec9b6000000080467954d481db42981de,
      0x272cc684b00000017f06df5bc6292bfe7d1c048db788556f6f828a000001ff80b188638592235a89025f,
      0x5349900000004027c0dd103a00b23612cb6f6c0dd63e7e3ba58000007faf2b5556e855cc26e4ca4c625f,
      0xfe0400000ffaf5d953d0b71340ec93d53df6115def45f8d000002019d7115250d8f8bfeab329c392786f,
      0x000006038cd414f84289ac4b202ab07f3072490e71a6000007fe8fcf590a233b30bc42a3e36fa7097915,
      0x00ffb9737199fa856963f3c7c66948755984909f00000201472c5b0e12280d524e1a4d534fa7f307e63d,
      0x09bf23f19c86dcb3c6db0078d4f990ec4eec8000008053ab80be8aec122f0051b214d5074c93e6ae8000,
      0x38623fceeb056154385353f8a8c29309400000200004a74342937b4dd904321b580ead6e6fbef0000040,
      0x8ffe27e269294badb3d41cf25155a000000bf8e2312921c20620e8dc0ebf68b43bed8351680000101233,
      0xc3f415b49d5227adea286fd222000001fe598554d3ad68e0e3a72f825b18e84cf2d8340000040238b13e,
      0x3a14cd86cb82e7145f92df1000007f9dc622d1ad222c1959987244b07535df0f55000000ffed220c5d8c,
      0x8303cedce4b1e0e487a000001ff7c7e5bd8c443bc5f10fd0cd3d8fc679a1f5000000402fee1a1264f5c8,
      0x3a5f4ae44bbca14000000beea89f4707198e933c970eec291c093fa215a00000100f0c6b28764022c835,
      0xd9615ebc68f1000001ffe6f51a348e9945e86549802b624c53bff7d400000404c812fc0e8541d3f6367d,
      0xea1b845b7000007ff611d9f9123b1609047ad9b26ac90fc9012e800000ff5921657c4a1803b8a4fa6f8a,
      0x7bb83800002008e5e5d965335af202d235f8e413e5e8411ba000004059ed2073ae951262eb9f7c8a6f41,
      0x2e000007f0dbf58f29f9c2bf0f9a5e3413aad1f1ca42d400000ff2344ba5f3812cb7700c43e510a92634,
      0x00020049933569c2fdb390f7e6c40967f62dc9d512e00005f7e8a2104927dc44d8e28d3f6ac5dfc8099b,
      0x7fff0b68d83c8b5c82029523fefcd05a12d1e83d4001004157a139ae28622a80f1aac0729404996b807e,
      0x27e7f0b35aac737060d2fd560d43ff2cfea380003fce0c39db50ace1ccd36e665ebf9ee9243c842d4000,
      0x9f07c7b50eb3da3c9d29a8431be80a4700000ffad2954ca7285ebafd7c16c13db84e5efeaa9c00001ffe,
      0x27d79984af8b1e623bfa3d3b2e22300003fcaf1178f554f21396d1573ea4d256be727d78000007fb2c2e,
      0x1e59b7769fc24c27f26beb358000017fe1e130f71eac261725f6c13e49324d354d699fdb46012787d5db,
      0x5c0d8e35dbefdbe991cce60000401d07149486fc8e5497ab4c19996e1add17841000008003d81dfc2b72,
      0x6b487f842158676f9400000fff5e1cb91fb27ba1ea127dd8a88f3964f8d30600001ff6de7bfacc47e27d,
      0xb68f748f46aee4000003fe66c228d8f1913942588a1adbde49247efcb0000007fdf6d5e5bc5b1fb823cd,
      0x879b6e2092800000ff939ed93be6500775a7ae55569bda726aef1b00000201a3cad8011a021d214e2de9,
      0x6501a66d8e003fe3e4eb0b8fd7ca421d824b77113b9689e454ca5400801d5e337f35307a3f7023050efb,
      0xe580000010080a759fcfd83b457caa64ef5824db439a634000002fe1c3920b1e720986d42e71aa59f75f,
      0x80000400a0c925cddd82446d1b76114625e170c3cbcd000007ff2357c3142a22a43025e6b8dc236d6625,
      0x010020b442e9749a66349d621e0a48b04ba2742c000002019de1d6314e73d675904c04cdb3170d61f8ad,
      0x294bc43ecd26066d0428e3d528143dca2d9c0000008041cd070243096bee37fb1a4d11752d8635af0000,
      0xd8b2816e760742b17bb38b1be9def8d60000002006fe1690204e283417ac41e785d18dddf160f0000040,
      0x062b255ef6bf8e2ebac6d46f33a73cd20007fc241201d27335cbdb5ec1566df6edccecc1c9e7e00ff0d2,
      0x3fee69bdbfcf3e08d7543c7b748000030155098179726dca0ebfb35b2cb1e0baf2169910000400ceb54e,
      0x151b700b85a7d49b345e894000007fb4928d7242530e30516581527f2ecc7310d1400000ffed8f9d189c,
      0x1f6717923fff6a42de1800001ff32eb90e5095483e3410596df327331154514000003ffe7d70d3752d25,
      0xc822102d475c90de000008080c5b72aefc9787c5dc4b9d83b672036a285800001003a67cc354119403e7,
      0x2760fcaaa880000001ff23793df0ac373abf8cd9bdd33bebeb8daf2e00000401e431cd299b7589e3cba8,
      0xd588c0bd5130007fdf5096f108f93a739d4dbcf94f52d25733fa513d01001c11e7496f42b646fa239d48,
      0xfc2105600020020f530e4e77e8e75e6501865b3f4ec9dd3f478000403e9a3c9b44340035b9a0e7afbe1f,
      0x0000000000000000000000000000000000000000000000000017fcec538fb39e3955da3c51783dc5140c]
  | _ => 0

private def rem3 : ℕ → ℕ
  | 3 => words [
      0x7a18f1f707e5bc8730d58f3740eb1a6e5b0000005ffb4b9a3cd0b03ae61286331d5afa0a17ccbe800000,
      0xe159ac19d61f4ca83f794fd8b8de2bc0000017fa3c4b1914e8d30c5461b4a7a66a2d2567c10000001ffd,
      0x27c874c7e3d1f7c4293e08b75a2000000400664d097350e8699b6e807ad8f2953a353ae0000007ff760d,
      0x9190aebb793a5e5be6170ec0000000ffe54bcc68e3dfc4342bbebd6abb56fc6e6de0000002fe262f2f87,
      0xcff14725a161a0350d6700000040027c54fcbca8d49e73325acb2ed42b4c14390000007fe0b3031b982b,
      0xb801db22e53eafd4d0000010068a84dd8f3efd1570a5fda8a7c2c0345844a000002fd6243e98050c1f0a,
      0xb800c603bc8b2c0000040077dffff4b46d93e93e4948a006fbc87693b0000007fdcd3313edebbbddc9cb,
      0xd0355a34b800000180246705d9a718f38cd87b4a56570c23b195a8000001ffeb60cc470dce325cb623dd,
      0x87d46e0000003fec030be7dddca04a3d5369f7007a2b10e9c080000080509455de7b11c3d8c17a50fbc9,
      0xaabc00000ffeeb00ce0edb7664e99d6cb31df62fc97f210000001fef6d3522ddc7a756e8a9f8b8aa41f8,
      0x000005fb144ab5dfbeef211a48eab81023ccf88781dc000007fe79c48e26a371a6bbbce38a0760c75157,
      0x010019936bc4e364880fe489cb6c6d1f64b19258000001ff55f96150fe0489b1bc07856285fc1e0881fa,
      0xe8fd051c09bc5c097f3313c539e269058e4e8000007fd1bd2c5f9d913a5909737831c3a391076c450000,
      0xa783a9c7980bb3008a5599899c26795a1000002000be90bcf8b9c3dd322507d2a2b8a0dc5ff72000003f,
      0x1400526b23a29cd1d4e68d37b4624000000c0455e5f8111d5d63b427884aaddb96b6b5297000000fec0d,
      0xd1a903a3248758060f5da42e340000020167baad50fb3fb2ee5babf136a91d5d1bf0c0000003fe779efe,
      0xde449636792fcc40c6cc5b400000806a52babcb5db8c0cb60af473467264b74b76000000fffdc3abf24c,
      0xcf32288cf59ff49e68c000002007d4323e473c822e31b003969ecf684ee943c000003fe631e9a3b487ef,
      0xec783eba5dd3d1d000000c0935dd0f2114c40390b613753355ae3273261000000ffa9250a052f62469de,
      0xb115d1460557000002005d4aacd2d4fa5a4a5afc8d2c34aed881cc1c000003fc6eae39a1a85c4b8fcae3,
      0x977023d37000007fc3f3a469bffa1cbcca155b444c36d044ac9800000100596fb4358b37e85052143ef8,
      0xd9e460000020043ac12496fc4965080b32db7a397f02207d0000003fb3c854354b7fdd72ff26f7ec3a67,
      0x080000080ce6fadf6b9af0dcb5a324611d9f7cebe623c80000100a053e799a02819e0935d80462f8ee61,
      0x0001ffdd33825adc3cbceb8f9d80f0c0e0e343f702e0000606a0b94f55f14e99c54fa3d2d65edf7f5db7,
      0x8014102c4bd918b92bcd096bea838a55647c083d4000ffe04ec1862120031e3eac6f0a9fa9344811b87e,
      0x8b4ad82ce0f0e2c129ebb0805773bf43efa38000400e8edeb1e8e5e272eb81c08050b535f622a72d4000,
      0x7b0ba3c3631e680e514e31d73bf7124700001002783e76e1befcfce27db617d32f0b39dfbc9c00001fff,
      0xdebd79f2349bb61bbf6e624bd0d2300004038707c4482a23102a45646d3297ab1e4e1418000008032a30,
      0x7cdd25a2d35634ef8a10091d8000017f8bae5103e28d04750611aa5e7b1acac5dcda32d345ff8cc58916,
      0x73b56e6cec4e9ba5d25ce600003ffc7eb6b8fe58b88a23ef9ef27228b28b6abf10000080217cbee03491,
      0x2a020122593dc2145400000ffb8a5831ca845a6b71cfbd47edabe54d680006000020058b928cca1500d9,
      0xd32a97ef68869400000400bd59ae8c7f0dcae62144a95f929fa14bd200000007fe5aba8a5eba761885c9,
      0x3f9a53b46a8000010049cacc9e06af7217d7fa9ed4a271966f864b000001fdee377818b8124643c39fa9,
      0x485714ed8e004008bb3774c49f5948331ce0f5c2a0d53d4ea28a54007feb8cc782c1d0c12697e6e17b1b,
      0x246000000ffb9d16da5b56ddcc4c4f0349619bdf29ed458000002ff5997acfb4184f06d2197598d1821c,
      0x800003ff5a7429e2d658e5028b3b6a50f8e472bbc4ad0000080083eedf8b1592f12a58b7d00c3809143d,
      0x00ffea4d25ac0bd9e6748daed4cf00d86eb4f2c8000001fe872420bac149a4a4958f37f0ffe27cc4721d,
      0xe209b43a54b86ebcf0b49de90b278627ef690000007fbed6a88d932f56074e5b840a1efee42779490000,
      0x4e7e2d62122fe2f473e50918918687db8000001ff8c42c68d5be3110814a6b327a1cbd56a60ff000003f,
      0x87f346b9a1214ea43f079ed10a270cd2000802ec9e33c1de721b63a0848b8704e7ddf1b51de7e0100b90,
      0x382db370e7435cbec055043b48800002fd7e7c23e26048d9f18197fb7f41727f35f061100003feba2511,
      0x1265cdd3f9ac3213e64208400000803e03bcc7f9b6c4e67844e44cca541dbf14f9400001000c892933d4,
      0x73d0a9b60a931e8c9318000020080fb07f7a29c6791c8a3b2297a4c0422308c0000040008e88804fb196,
      0xdd592976ac0e039e000007fb4faa3046cab3a31f3a62e583e750589fb738000010004b19259d645e33d1,
      0xc7aa61b898a800000201229d060aedf4137ad3b7c8feadca73404bc6000003fe178c5a8f0e95fe40cee9,
      0x3dd00cd451300080314aeaf7ad45736212a97eba33d40ae539e9d13d010013ab746457dbb2670b945e7c,
      0xfffb8560001ff7477c1d28f783d7b7d532b21df95be62a804780003fd6ac6a31ad6adc69baa1029d0184,
      0x0000000000000000000000000000000000000000000000000017fc79db5e07a4025ea2aa26abc874d825]
  | 4 => words [
      0x0c57ac6e7e5bfb32f297f58b03402a11470000005fe26178ab2d3e84a1bb03ec3ec09ebc1c02c9800000,
      0x515eab04a87d7667620f7a1b3f160f00000017fbd311212bd9d0db88f03273ee0add24f4234000002002,
      0xada7ef25b846189576a41bd8efc0000004002803ba5d909c98baeb5d4e8c225e93144190000008008380,
      0x0516e48473ba559a234a08580000010007221a7bb63b182f653ada75cf412971db18000002ffd32e4cad,
      0x86054455a387fa45348d8000003ff605bf855fee8ef882e92f4792ff93bbecce00000080028933440410,
      0x83fe920938501b2a2000000ffa9b23a0284c3879a9d2ab87e04139759a88a000002fff516873605f14e0,
      0xd51f9e9e50faf4000003ff7866c9eee439bf0678f753f442944b2b6c40000007ffef6f00ce4f9bd14d62,
      0x84c44c069c0000017f65b302e9ed230d1d5915f9cb888373adfa3e000002007a8411a462fba6b6f62f42,
      0xe2841e0000003ffc34d98fc182ba12c2a50f9e2ebbab0587158000007fdb480281eb5d4c712ab1c7817c,
      0xaef400001006a65090121e4d0e26b2dad746ce5fb7f16eb000002006525fd5a1f6661049a7e71d89aa2c,
      0x0000060037fde69ebe2d9cfa326dffeb5513a89ff9f20000080263011f9aeffa01ff2a6ab2578ed3b17f,
      0x00fff3047cb5202362428583a92ce89e4bf1d5b100000200039ac92143a1f4e315eb2fa894f795dc63e7,
      0x1b708c184b011b20cf20e779cd39815e605c8000008017d79c81234e05ff413af375082c8535446b8000,
      0x8e3316ef7d88245d43094475bc8dbb9fe000001fffb844ca9eb2db61bfbd6452cd399e11405c50000040,
      0x0ae203bc43f2523b59cb3fdf41d0a000000bf805c0b7d1f8ec3ce985f406335793a7ae0e78000010080d,
      0x072008869dea94e85f68726e36000001ff8386c65eeee0a6be1e1d55e9a43e9c5363dc00000400a908aa,
      0x2415a02f9c95ab148243937000007fbf5aa72067bfe062ba7a147fcdbdb0654253000001000842e1f3cc,
      0xb2f15a875e97e15739e000001ffa6ecc81cc1ecc45b0596917d50da1daaaaf8000003fffbd0837af8000,
      0x915f2e18b4fad96000000bf8aadaea9b4557ceb1a38a0a3b6fe04cdeb2c000000fff57543a5f4724c88a,
      0xdef806ae3435000001ffd3c813163ab5270aacc32346f81a08c4917400000402069769879a2da54b1ac6,
      0xc8113c3df0000080257a6db2a70984bd24ff961b02e1ff3d0495800000fff2a08cb56195626a8a29c921,
      0xb8178800001ff14427044758ccfb522a2d387fe0eefb7a20600000402825e06d93423907f3273b66caeb,
      0x02000007fb22d0010c9f7f898590ab5bfa5be162b154bc00000ffb35285c40d0a67584a754b5babf550b,
      0x0002001d28c3541d23b2f6055fe38279a50988ba92e00005f995b321a94784315be4700aa90e0366bc4a,
      0x7ff48fea3a33d1eb90843ac6ab8a751883e5003d4000fffbb9f6101097c7c1445878880a167d82eaa07e,
      0x0789b4bd196d44ed7fe7d8533affb0f55ea3800040082fe4b496ae9e750bcaa0b6835753ab28fc2d4000,
      0xaccf388b90135688d5c0cb8f0e07294700000fffdcff8c968de7d4784a1cf39540406d97689c00002002,
      0xdab157e23b6967152b57a26f0882300003fdf72b6dc3043d6b5089e1529b115c1e843d38000007fedfab,
      0x0071fea6bfde5d26f520f1958000017f9c1c2fc40205703a6b15e46e24633330a6e7a5cb45ff9d6baf02,
      0x78ebb988c6054ca39b28e600003ff64df3d5082137ec726aeebb9531756c35e41000007fe2d05abc99f9,
      0xf0be7400d285aad214000010045fde4920aa5327f17438441d497aa40cb40600001ffdf7825ce378b297,
      0x7b19b28a35b8840000040031eb769450fbd9a72aeb9eba6757e63583f00000080299f16e4d765dc6d493,
      0x4068c03aa2800000fffa4bb252b242132e0c02b6126bc32a189c8b000002016472b22ad9b84b41430482,
      0x43e6c46d8e003ffca1870d096d944b12dca81375043b6eadfaca5400800abe640a160ae40adb0008d9da,
      0x03000000100007b2c85407dfd6ce1108b13b928161bdc84000003003000d90c1c56992b027e9e4c56677,
      0x8000040098e9911272a7b9f21d6c9042f90e2eee00cd000007ffa00492e6ce21aba65fc1941206be43fa,
      0x010012fae77aa60c6476075684eade7038fb637c0000020117846d373298e8e7b73314215c9d7afde7cd,
      0x07b97c569389e38b92efd30622d3a66988b8000000800efd2e154799d2147d4beaaaa7ed4310e9b70000,
      0xf24c645815624f644e593e1bcf8f8e1f00000020049393a8782258a206e8ec83b6546d139be2f0000040,
      0xcbb831b184053037f17a41ebcc011cd20007ff13ce76ebf51e422a84f6f48944f97e06db71e7e00ffc56,
      0x58605217c8a7d67452699dcd54800003001d3ddd82adccfb4e9bab4d7442365924f0d9100004011953bb,
      0x1c7161f32178586c7349c94000007fe8a0432c09cd39cd94260c9c5b2e18451959400000fffedd0b5fc1,
      0x0d80210687a01cccd01800001ffc694e7c9b0d16c801e4e76d54ee1d79372540000040065c858a1a2ca8,
      0x196d178d7841cc1e00000800e3b93aa56ef8c0da70ff9c301e5e8d4ba35800000ffc0c2dfb05dc1878ad,
      0xe638a13bd690000001ff64dcea46bc91f37c669c9e7a3e9186ef7eee00000400f7f2467b4c46ccd38efd,
      0xe1aa3e255130007fd5f8f6e526cf73ec007fd92e523059c5f114513d00fff21fd71302b6feb8d8f9fa44,
      0x1646056000200711eeb55677549bdcda25c2fd5e1629fe8d478000400f2271970709f7a0a3a8c16366f6,
      0x0000000000000000000000000000000000000000000000000017f889709b1ee760e517fffb05fdcde736]
  | 5 => words [
      0x3b7b52fde9d03f071eade8f6741b23df9c0000005ff073545538b1eddaf29c71769b69e6ed0855800000,
      0x78075324652171ff337be4d50fe62040000017f95141d69608795b3e2b81ce801a75d4688b8000001fff,
      0x5d384c2a3f47baf4cd434f6d2c50000003fff9918750419fc7c038d4b74920d9af5cbc90000007ffb56f,
      0xb6b8aa0b6ab7a566359b6928000000ffe2670f78038bb7bb13d7f0b445b49a685f04000002ff50659546,
      0xd068002bcb149a2004e4000000400645d0d1ebb5d49916bf64e8ce5891b356b200000080008903757695,
      0x47d013388959a06d700000100354727c344ada0d3df2ce53b3730487f4266000002ff367cbaec85f48b3,
      0xc08476b8a1bcdc00000400070128682f1673a417cd337e92746a016640000008008ced6c419cba1d4022,
      0xf663741f220000017fc9c230b18831dfc9211c7b3abe063c0bb068000001ff8a232eb5143b957a1be28f,
      0xe3cd0f0000004006800aab5ad78fe236b57d763beeaa818a658000008001f47a7562f83ff6202da42282,
      0x6eac00000ff9cc1822d249a229eaae227acd02879678d32000001ffb849604b6a2b2c8b339eca3264fd5,
      0x000005fdc81a9b05f842fa832974bf51a8d589239e78000007fec8120df11dbd871d30325fc7824ddf09,
      0x01000e6b08b810e63a68b3589e5e54c1d1be009a00000200357da625e650651dde35f640f6d7845ddd84,
      0xe8f86bd086248c36232e768e11ed6d1209448000007ff121e7ad1e86ab34e810e336a8ef94d2cd020000,
      0x0811945e0304c7bbbd158fd2484f79c07000001ffccd5198644cf6b2ee236c4c9aba04ae47938000003f,
      0x0e5de9b7854c505f3976a3201d8ae000000bfeec3a8541b89145df0928ce0489d029ae8f800000100088,
      0x9bd0f83fa7636e44f55d2318c0000001fff28d993838e1a71d66a69f53c6392e61d150000003ff892162,
      0x3c6a4d3d86d9c5b9d3308920000080166292c4f35bb3938013543fc471a2cd8a6e000000fff72d3a3a2e,
      0x7bed735ead9c009e6c4000002005c1a03c140d5c41902d342599666adb775b4000004007a64128594270,
      0x8390275e9422eb3000000bfda4da64d43e5df149d06c7548c255d92cd49000000ffe5eb893730249f838,
      0x891786e2441b000001ffda7a6010845bad787eeb2f65def8a64e7314000003fedcdd201cd984baf22135,
      0x1b98b7bdf00000801ab0918f1c19f540e7fce1acccc839632a51000000ffec8d2d51cf6920f6bc169342,
      0x0969300000200f1740b5b0789e0ba740e834815d4dff88e1c000003ff0af2877760b337eaab7ccbabc72,
      0x5c000007ffde0678fad21923aa7ceb6d6b51eea4c76cd000001001cf7b6b52e5859199e8b1b936b28c98,
      0x0001ffefa0dffdd8463d1beb6a6c1b2d84f7faef22e00006004db72bad6577aa88842f2b44ff38c5b186,
      0x7ff7c88a212f018bbb71eeddf82e7c94768f503d40010002b6d762de6d1536337474fd247b07305f887e,
      0x4f5603f23fbe55c545849650ac5d886f1ca380003ff887dd267a92d253c477caee3d794140daf02d4000,
      0xede2dd29c9a3957ceb4d0d37f092e30700000fff048852e296909ee6eda0385f9e3a464bec9c00001ffe,
      0xf1cf0fd00c1cb0b14985670d0e8230000400a2b274b402466fd92d0b7ffec5a5e2d03a5800000800af67,
      0xf388dd1c837d5ef2c545a1d98000017fb59cc023c67476410d2dcd1c497d022a223f58c3460053748807,
      0xcb9b7879cd752dabfcc4e600004005591ac45a9f8985d0d8dfb34f66f2b716c8100000800370e0e1f67b,
      0xf9fefc4a71262f19d400000fff03e48a692bd02111ed8de2c7a9a6de08390600001ffed68228f863bda2,
      0xeeeabccc76e224000003ff840133988fa77a3a068dc50121325a265270000007fe8582fb2dad93e13556,
      0x4765b81ed6800000fff2128e359273ed5c8aee9df0a3f332dd2ab3000001ff6288dda9bc717b791a4d7d,
      0x2395356d8e003fff46e24b55d3cca4b791590b9d8e65f8a5d30a540080033ff16e2d5587b2b42c5dbe23,
      0xa28000001001aee51e341fc2a503c668176d50a45f04cfc000002fe99b6def3042367998c7504938ed1e,
      0x800003ff73f74c6f599e32e656f2db69bbedd29587cd000008005ebf56c4a351ff1878b7ad85e6cbc605,
      0x00fff96816ca5300a8c6d68e806778d5acff2e0c000001ff58a77c7f12ca783907ad5ad1722336c0acbd,
      0xfea3b50a14aa8141f792b9e3c5e27102f6b4000000801498436097a594ad56d741b715943dfd97d70000,
      0x71fba2882b52f0dc3d54617170664d7a8000001ffd6868c1e4cd7999f44c773d911e712c78b2f000003f,
      0xeea18793e4d95dd41875d1e753d40cd200080060023c096eb4bedec059f3ff4fe7ebe398d5e7e00ffe7c,
      0xca1f29296d875a14d1c0de7ed4800002ff1d2df7a01b74d55b00d385ebf8e8997d4889100003ff58906e,
      0x73febeb9dfdf300eed7fcd4000007fffe5ece6b2950dabd2401a69a785c8d73161400000fff8ff5d9f17,
      0xf0c718525a8490acbc1800002002ba42771493a4e75c70545292cf148808e54000003ff5ed1323c46387,
      0x2e95c3f53005ff7e0000080035a6d80dfdab69107352099ef969e787eb580000100379256f04c3bbabba,
      0xb322086023d0000001fffdbe0b50de86ed5e632b9c7f71329a420fde000003ffa4395a775c0b82950730,
      0x7205112f513000801256860428564e388edf97f109a9c95751f4d13d00ffde0ac9e4f394e0a88f789221,
      0x75c40560001ffe4a6138671a700c408c402792d689d401834780003ff83184e2fd29c5220a132275c7be,
      0x0000000000000000000000000000000000000000000000000017f9d81c6a42fea123e53adab0b504765a]
  | _ => 0

private def rem6 : ℕ → ℕ
  | 6 => words [
      0x6ae4872868fb8b3aa1eea5cf0828f015af0000005fe566727c5b74cc1b4469b527b90525479d15800000,
      0xac636ae94d3bc580f6f475631728ca00000017fb061a2ed70025ce4140d552234dfdb2d63ac000001fff,
      0x702e9d2f84b94c4b7a1ee53bbe80000003fff2a541e4eb69f1190e500f1ee8b41499f3d0000007ffd5f1,
      0x61753f2a28fbba09bc273470000001001abbce86aff62bd2d00ee06a2810eddbfb30000002ff45696ec6,
      0xab248de52b58d71e6fc28000003ffff8bb608f8ff5fe8b4033777630d555ad6e00000080068669a7c415,
      0x72d7fb741f77ccbec000000ffe295f2d8ed301e2dfba49e4079b55e4edcf2000002ff49a991ba86981d6,
      0x15372bc74bd2e4000003fff226c30ffc60bb1e4bb0c048536076dfab00000007ff95b7ff9d88cae365a9,
      0x3155db31300000017fa28f06e45047f8a07fd43a1e32f0903a01d20000020048a591bd8e71a41eca6c09,
      0x6945fc0000004000e752e655d79bce39fc80f1b75cfd6828498000007ffc228110bd32a34dd3bda80dc8,
      0x5fe400001003d5bc8bc04a3ab69dd981ec57b18e242e0f9000002002c777816f40237eb7b17bee097543,
      0x000005ff240f3aa0ef7404059f4c322a1c8b452e0f3e000007ff5dd33b74f7490e1cb7fa4d4a0e221c89,
      0x00ffea4fa9e2d0e1dd8967d9016f995969a38633000001ffdbdea041afb111c90e90418ed0dbe6bc9a51,
      0x0dd8a6c2e6af3a488eb97fddeb375c6dbd948000007ffe95d15556de4a14695fcd45a7183dc334d88000,
      0x098a45544fc37b28cc87533f0c4361d18000002003fea8330ca3efbddb98dda7cbd142339909b0000040,
      0xaf6df8bdabdb1c507a9d8f4b1a1f2000000bfdf945269dfce8f205665ae729bdc13a9e640800000fff3d,
      0x1e893ae121dfaec0d60cdeb38a000002000bea9ff94b12978d38cc0d1c53f54fd5cc84000004006781f3,
      0x9a7ee9a36a8eee63dfd6fdd000007fffadfc1433b514bd0b1fdaed1f88217379390000010008e0942fb0,
      0x3ee9c7abeb2f56d5c72000001ffb33577f4cd28b0fcb5c5a61d26dd5b1cd040000003ff6bd88f6cf56c0,
      0x383d1453fbb1590000000bfe6dd610ed4ada35edc89978574366778190e0000010047204f6744fdc1ac7,
      0xbf1374c91469000002004e16db1d59bb0e948bf4e51c888195c9393400000400d39e03d98badbd51f764,
      0xb13a1bfe7000007fd10c4f69a9a2bdcfded22bfde8250e2bcf3c800001002bb8179aabeecdc816dde8c8,
      0x786ad800001ff9ea9b523fb4e67e21e75e2408bd67a00a792000004002b0fa326c5b0089a1b1b07d085b,
      0x9600000800da5dc2f668c2423037334726ab60d57fe2a40000100050f5c115730263ea9763e878ce6370,
      0x000200038b6131b9bc2e87be8252b34670e700ac12e00005fdccd1f446854280d5d394aeb1709bc7a454,
      0x800e498d520e0b064ba9e82d7883a9d3ced6983d40010001ca78cefbf8d3be17692b0ce4e7516517807e,
      0x8e2b27155782d385761bc816f7da9cb622a380003fff9867f80de8d9f9a68bfed117d54c5d01b82d4000,
      0xc8674df170b1e4882dc81edfff5757c700000fffa0e2b843ea96f3b8834d2e5c5df2bac5da9c00001fff,
      0x4885773000d20bdcee1ffe967302300003fff56c951e2df4f8d13aebc8367278ebe870f8000007ff1154,
      0xe6d573a57578e164a30a14b58000017fa8146e051f26918b679920f66f9f76a9190eabbb45fffebac0f8,
      0x69f6126a9bdea00d1c48e600004003909598278e6d8e343a46cb2026a2c94c4810000080049ebdbb6117,
      0x636e8a1397ab78d91400000fffb2f48a5f356e371a89bc8d87261e0a5ef306000020034688abadc35ae3,
      0xf96e7569ecec04000004006f9ece58d2aa71ae9975011c64894b3ac4f000000800388ce8edbad07f44ce,
      0x3d9ef07e3a800000fff6295f269406046a6d6a34ed573c9e386e1b000002005c0f5f58f379a075d3d0ee,
      0x709a066d8e00400031b2d44cf9c752d9c72a75a79676d99990ca54007feda6e909059f3f7c532c7948c7,
      0xaf0000000ffee233f903e8bc016f25a37548e55d92954c4000002ff82d0f054fab6ac1dc35b190eeff03,
      0x800004003354d8fe2ec11ead3e4ffdb74def4304984d000007ff9305df35119660ba677061871dcb684c,
      0x010002e625761fa6c6488c49c57131ae79825e8c000002003ce1a7950af7062239dc8cb1c7ae5d4ddb0d,
      0x02aaa0a25d94c4688b09464784ac5408661c0000007ff52f855c6c40b768f0a9e504fd46f4e9a8370000,
      0xbb0c98af8390e50201ecf4ee1e1e03b400000020037ea4fdec1bcdfd107141390fd4cc5f2e3cf0000040,
      0x31a445975b9fde8f68aba5fb6d1ebcd20007ff81a65d4474333b564e5771526567208acad9e7e0100259,
      0x5409fa02ede8547284ae0e1544800002ff590ed5763e8584692abc5bf6449b92912bf910000400853c7e,
      0x86a0e1029a4656a161b4114000008000a69fd0702e05ea187c99be9a7593cac8194000010006b01ae85b,
      0x87e72f43e557afaa211800001ffdd3cf3afe225d062fcc96d3245f3050daa74000004007607acf770757,
      0x3effbf4109fe40de000008003fcaeb47f1ede5b4b6c9d89dd3c10d26b25800000ffdaa30c0e01dfe89bf,
      0x706195dd72100000020038dcd68cd6850c45523f27bec85e10ea50ae0000040071c8bb4f82b50bdf6436,
      0x591204515130007fffed0b57f91c417e0c5d31c0cbf5cc2c59e6513d010034ee18e255eb40281a6478e2,
      0x6ee30560002000e9349e23c12b102ccfb0663d54b2bb24b54780004006a542c43508912cdffe3c597ac1,
      0x0000000000000000000000000000000000000000000000000017fc087e61f1aa74a95924fc631724d3c3]
  | 7 => words [
      0x1574d85b56b33e0e9e0803e6c605830d2d8000005fed31209417eed30b0efda7f34e6e196816ae000000,
      0x910f93efef0f08326855c78ae72f2640000017fa83210720852d0f73a0f7d893bd03d3f4f0a000002001,
      0x91c5511ed05395247a8d8c5f9280000003fff96d3605a21e107ad891d37fa47f903d4910000008001e4c,
      0x8266320566682ded1cb460db000000fffa4aa2c2091a1a798685208639d2ac3bc1e6000002ff535e6146,
      0x5680c0f9fc281a6273cd4000003fff3002c20c90737a3802b395d8a5eaffcb7f8000007ff74a09b0d68f,
      0xe56943681bfece9910000010014793add3822084daf7de31811e4512d3a00000002ff66aca341ebaf31e,
      0x8c4d72a59b8a9c0000040050a03098374cc2dfb06fcbf5314ab9df8260000008001ae20c57df2b054477,
      0xb123c959e30000017fa2f27e3152ef3f292564e4bf679f1384cd3c000001ffd70e8f20ce407f794cb9a8,
      0xb7728a4000003ffac82338ba1e4365d1d62503395c8820057b800000801392cc87155076fa49dd5a411d,
      0xe62c00000fff430b90ea8ebc2490b13278f7114a74e2b0c0000020000fc883a9938890b75913edf337b7,
      0x000005fe6bdadf841c2b4d2fc8fe3576b210f6720aec0000080198d9abc83ff9dcd52e22f1fdefde3a52,
      0x0100123fda5994c57e8ab0b15a09f0e876e8c6920000020005e3b8c0abd52f21121f635d5a410938b1fa,
      0xfa2ec6208b0de5160066ac38f6235823b7258000008006d9afed28d9e6c6acb1ec469092b039cf5f0000,
      0x4e04ccde77235a71515ee230aa925a909000001fff0374921b183a8d4bcdc98d8473f779b31fe000003f,
      0x40633337e38278982c181341b3c5e800000bfce56d22889151f1670f9c5edc4e88a6c037a000000fff6c,
      0xc23dcbaf94eef3b9eb21d239e4000002001422e26709b1728846f8e1e69afab51fa660000003ff972c26,
      0xcbb105af5b23c79734b79c0000007ffd19a1778449e7213918d18b418d0b27d60a000000fff43f0b1836,
      0xf91d8951caccb884f3c000001ffffef44c3fb5a5652ea047acab7b8afa1204400000400861b838241871,
      0x4f40688ae42b5cb800000bfc2fef522b9c86deb4139c2d7b9c11e393a07000000ff9f9aa39d6047fba39,
      0x6f5fd2020f8d000001ffb881520e8b54fa7beaeb0887d9b5307bf460000003ff4db83c5d3843ada8038f,
      0x56a4c8b970000080204401c43bbdbf14971ede2ef1255fadfde7000000ffe14f49095d4cbdbf33032ab0,
      0x3bafc000001ffeaae9666704b29e5547a9b521e18d84ed1e0000003fff17d1036bcac49757a2d872b4d1,
      0x700000080081f6d149de8a93807d1ed59072304e25335800000ffceba848594f97c649c24946e9593c22,
      0x0001fffa18a3b6565fc199e0061775df013530c04ae00005ffe141920fca9c187f65ce25dc8e225a30e5,
      0x7ff828035d1e8ca32e239e2d54a28e44210efc3d4000fffb81d8a1b3339d3c5f719b80d169b16d3bba7e,
      0x741cb577325de370153a5036e03382b107a380004003fa58ecfb08fa30bbe96fd739e20c25f8dd2d4000,
      0xe3ce4a9cfafddb7e0afc745fecb3c217000010016f0c5988e2e3aafc803ad6dba393aed8357c00002001,
      0x2ce5ac6e07dcfe04df9e85530c7e300003ffc14b2f6b107d5cc2b1e89aa3faf79c44ce68000008009fa5,
      0xff87aeff9062646ad7e4d3e58000017fa91069e53e60c7447f14b24fd5092d8ad7eefeb345fffb3ffdbf,
      0x4f0cd69ee8800df022d1a600003ff8d9ee7b98bc6ceeb8433b7e74649e6ddae21000008002ad48247430,
      0x2aa8bb5dfc74686484000010009c36cc0efac0ae5a2d3212e0ad73fa12020600001ffe7cdaab1892b210,
      0x0724db3d5ae180000003ff66fa5fef4fd399b82ef8626c654c77cf4128000008007fc3558be06f3ebc37,
      0x17c453fe6380000100242f090081f9826d030c9d064cc5450da62f000001ffbec8eea6e8088579ffa8fe,
      0xdeb32aed8e004001ae18b7022dcf0b8bb061668c2ca22122f48a5400800f18a99318e92f8ace78717955,
      0x7c9000000fff787b0707de4c43a17a4b9f04bd662d75ef6000002ff21c25251ae453ae23f8b5b5f4cac0,
      0x8000040014dfbb243fe9ca4693f0e8f822ac48b725dd00000800495ba368ff39f5ae8a3939da35b28542,
      0x00fffb0ba7e40750d6f263b036b4156f27efe9f4000001fffbec1668d7cc01ef00007ca41f4e9925812d,
      0xfbdc84505cedd519d30dcccd72360a007bcf0000007ffa955c091b303614734056bd2ead8f6338010000,
      0xad19492012b348ccad62fbd32f5a3bc08000001ff9aa259313082040d4c79ce9fba621d68f12f000003f,
      0xb1518691ddda25a2db642b6c7be0c4d2000800648c6d4da75ecb2d7d241b93b90e733708fde7e00fffc9,
      0xb7e0cc2c38da2ac1d9bd3fe73c800002ff36edecdfcfc0ed8ed85dcb97faf64deb9bb9100003ffd41c58,
      0x1b16a30069b0fa387939cf400000800432af6726bda806c9dca70aa620df0d6a32400000fff98a9f4e5f,
      0x4da38118c101deb4d4380000200195594d9781489beaf60541eb7a970881de0000003ffb82e0d4fe6bb9,
      0x0defc48dfc29d40e000007fec01f920060d31b5f2349cfcb355db51fcb2800001001c3746050b54c0b6b,
      0xe9f1a112ec54000001fff76591d2534bac9096e3e46dc266ddab95da000003ff0bb006298811224b3ac7,
      0x2e6f960ed130007ff7a595ecea4e713305742c5f3ca8cb0168f7d13d00ffe5954392ee1057f34733b695,
      0x1d2f8560001ffbfade3da769edf0cdf94a715ae37508fb1a8780003ffbb719eabac553b1634bc2ff90d2,
      0x0000000000000000000000000000000000000000000000000017faf32be985f5f1d5562626046bac95df]
  | 8 => words [
      0x0c2915d7d26d3da85d1fd31072040806ab0000005fecf4dbbc57ffb78ab536c56e8ac8048e0c99800000,
      0x7f0a66bf681aa47247ab9df466a75500000017fa896fb871e6aadbb8f2bebe05d19864dba44000001fff,
      0x3d5724f8fb1df5645979ab044b4000000400017a92c71251f496f1a802bf1b11e191c010000008002099,
      0x424bc8a0646cd40a99e874a0000000fff6081b8bb4052004705f052f3d54b2ed2388000002ff56b4099a,
      0x4a4dcb874fb2200bf89b8000003fff7cb7153f521185986ab8000b6f4d82852200000080005329b8d570,
      0x4d9aaf56e43c2c5d6000000fff9496aa4a7bed54221c41055e0f7d918817a000002ff5c6daa1158317cb,
      0x4e293e0f56d0b4000003ffbd90217d05c2eca431c714d07dd3c5142dc0000008003a6ae0bc861502e7b2,
      0x0193ffcdbc0000017f9ed480dd26a68480023be6904f518420c856000002002a7713be8506871492ced6,
      0x99e2ec0000004005d88c7dbaec9fd0be7ce29d464750b3f2ad8000007fed3e709e11d9ba45dc82376a1a,
      0xdd5400000ffd61e7ac119cf46479ad016de90e8983917d7000001fff4fbb77ed14b019489679cded316d,
      0x000005fe5868e3877dda6c7571bf374353ed45aba5ca000007fdd74f5ace8c10cae51a5300a88b445df9,
      0x010008c8dc97bd99b16ae496c9ef906cce386bc5000002001824e5f315c0148099436ea715bda8d4027b,
      0xfccc5c76a314c8c7560d4871a0fbd76d73d88000008005d9c07fc22d53aa87d9daea84c2bb53c09d8000,
      0x868d88e82f5a03287d3b21bd94ca20562000001ffda698a8ea7f43f0ece029f127d67e21a4ff1000003f,
      0x680d8e642c8f3e78e27759dd9227a000000bfbf2c936532d49c865703c1338260120970b9800000fff39,
      0x9b931c19df98d328b9c6e97d4e000001fff18f914762f4a3cea6609206df17e3a4fdec000004003829dc,
      0x02ac35ecfe5a9ae6a655d63000007ff889b5e866c7226c99365681ff15fca51397000001000dcb50131e,
      0xbf9cd7dea7ca0406056000002005ae3e7ca55baac4665a0d1bdb3ea2aa50f08000003fff8ff4a80ee6c1,
      0x06452baa845d4be000000bfcca7369c3e323cd3de5f6e7ff8ba494316080000010061ae36516395a15c4,
      0x4c0136aa540d000002003201775a93d42a8c5bad64b0375abb13cd94000003ffecf596565751d6f32e01,
      0xa9d109d0f000007fe6cba16a926de9f0de010ba324644fe8cc43800000fff8122cd5f826f9f9f708bd6b,
      0x3bb42800002001a24a9658c4c042eb259bbce48ac55df30de0000040089676396412bee663fba73c4823,
      0x6a000007fe7e2bc47586f170565afdf9ea3ec39b3a518c000010066116b0b63272268b541fe15c719c4c,
      0x0001fffd3bfbce12d333028da7a21c331cd8823a32e00005fd7e8a239686980469ba989006812f4a0dcd,
      0x7fff9e7abd6a532b8050bd8ce141114d06f1703d40010004c66a5a22348002db9fa99eef6e74ef56f07e,
      0xcaceb03687b48fd3ab0b5286718b90104aa380003ffb6bb2fd9987cfa6d1f5352835f264bbbfc02d4000,
      0xe51739ae183e52fdbcb6da9d4421e54700000fff855fe4d76fd099fa0d23c4be3a60f736ee9c00001ffe,
      0x17f6eacc90518e384e17596cade230000400a0c4eb915338251125891237642e2b25d6b8000007ffd067,
      0x3a9e20b70f7750e820a31b758000017fabc5cfe7be8624017828a5e268bb6fcaf7d9b1ab46001860e7e5,
      0x5d2f2d24e101adda01eee600004005f58b1d2c1f169ce6975b23b5469cc58c481000007febd30224e5c2,
      0x9bc58979f88530299400000ffdfc64c4e26fcc1ea6cfdf15a133816444390600001ffef68febe33b93b2,
      0xd596cca824e6c40000040094f1a1f0e0d215e46ae9ccec141127418130000007fe9a7c58e5a5aef014eb,
      0x6dcd0dccea800000ffd7e5da0a6ee941b81ca8f3aa908e1daa2aab000002001eb84e1b421cffe83c69fd,
      0x95933c6d8e004001e4f003c8e9ab901ec98f2a383d127c2d5eca5400800eb066942813a294f88d3db7c3,
      0x108000001001d0770c9b1e427c67606c0a8626986393bd4000002fff72e988e540536f479b00282a3c96,
      0x800003fffede0dd4ce5668a62bd45cf4e9ceaaa9484d000008004a462b4098960f14debf458d06306fc8,
      0x01000360b44e521c6a1f32254b7f78f4decd711c000001ffef125c0b6e586a69bd516a652afa65976c2d,
      0x00e198a751e575b6ef898d0eee2c707390bc0000007ffde9ab2917497a33e4b8248a23cde9d17fef0000,
      0x5b8d758c1030416701b2cb25eb06b37800000020090ef951370fa949402402d526c5b58cd9d4f0000040,
      0x315149762b94e0fdcd6606c73a2b1cd20007ffa135fa8dbad88777f307a4d83d653af21b01e7e00fff06,
      0xa41734bd734e69668efe17b784800002ff721d5833ce8088e2d432905e25ddb601abf9100003ffa38c4e,
      0xafdda2436606c36811523d4000007ffdbeff0abe4bbfbdc77320c4ae8c32ccb4f94000010004e707f6e8,
      0x835e60e177451950e01800001ffd417d4a5eff7a6626ccba07dcd552ecd2f14000004003805388149e10,
      0x355340e8ea397ade00000801b948d198b166ff8616cab9521bb3b90cc1d800000fff4ad8a4d451e07de4,
      0x7900418394d0000001ffb64134bc40df88bf13e5d459fca1f55ed20e0000040173f271428c033ef803dc,
      0x49dd7bb1513000800e520a9c91aee288515dc77888bae4a282f0513d00fff68c51e51b8a7e89c3d05fa6,
      0x8e01056000200814039949ea40cf1db325739c8820b2886f478000400097955ee013257b7a6c269cb1c7,
      0x0000000000000000000000000000000000000000000000000017f8088c9bb3ad6c4ae381d56b34ef4f80]
  | _ => 0

private def rem9 : ℕ → ℕ
  | 9 => words [
      0x087868096bf9fc4e5365b268e1cdf7de5c0000005fdde6aa2d3956a9f88f9dea19daff246207bb800000,
      0xfbde2cfabebb4acec8400e4ce2890c80000017faf8b570df3e8c5dcb2d709b37d54de3eb2f0000002001,
      0x379d7215a6d6cae4f4df1e7f71c0000004005974710421b553e74e0b0d6befa06495d5f0000008001256,
      0x6cdf9df061253095714e0f6400000100051b3df84edc0fd65daaceed2ef8a377274c000002ff3909e897,
      0xeb91aece4f7c2b0029100000003fff17977d2b9c05c1984d72cfe35af2807d1c000000800adcb3652625,
      0xc8de97c64f825c977000000ffec13d679cc2eb8c65d1174273a8c238937ae000002fefc8dc6cde0d1d24,
      0x6c8cefbf92eb5c000003fff7fc5b4ab355383bb655ae8c0f1a7131c160000007ffe874e296f39ecdfc27,
      0xee82170b660000017fe260262ce8e6c2c1dc49e6b1f7d312229dd0000001ffc25da4d57e0d47e451a1bf,
      0xf182660000003ffa683d555b965f83f256d9e4f47488e1f6b5800000800730f543a5bda9a1de60629258,
      0xaa8c00001003a7927320bea2c8a2dd286452166b06b11b6000001ffbeee78aa39092b15cdb8606ccff28,
      0x000006003056f7c87eb769c8c371042ee20651c424f00000080290af6234a688310c74280469e94c2104,
      0x00ffe6364a6f833da2f20d11f9724fc6788cb596000001ff8fd32ad631f1e096f8616196dd655a1ad798,
      0x143014bea16a49c8d4594b0c1155efdbf2cc8000007fe43c6ce57ed82b3494a7f3af47b459b77f4c0000,
      0x44af65687299597d3aa6f8e7b44513e53000002002d2361c017412cb6fb911e262bb41e708d840000040,
      0x10ec2f8d5916302171df6282bfc94000000bfdd66a90c3bb4d5afd426da0dfb3d88cc9cca00000100274,
      0x3bf36f34757bdcd7faf59f4080000001ffee5578e396f78efa964b395166278c7ee530000004007a0a6a,
      0xe9779c16cb9919881ac7f0e000008016eeca78e03f12e9a28f58f17629fc59fede000000ffffe74cc4e3,
      0xd1de42b74875f75846c000001ff897733d09dde346f0187ef2ca35b52c10b64000003ff9683c6702817b,
      0x6df2449060e7ded000000bfe67811ea98d05b29bc46f02120ee7effb411000000ffc7622f3443cc9ed16,
      0xf194192c7f9b000001ffbfa7b318712ec4871c8b51ff86437ab213840000040142eced4cab22cfb69899,
      0x2765c41af00000801c513638aa739ec5a6af999e4b0cb25d0c9f0000010010038599f4a840b597642cdf,
      0xa658d000002000aa7ef4a4536660226538bcd2430dfdce494000003fe91804682ce4de0045c6174730ba,
      0x04000008011cec1200759ddf260b37c812731272856a2000000ffaaa3bfd0a1b37bd498416f9990de483,
      0x0002002afa8608b8ebf4afc8393e03902ae9a98862e000060038d9006ddf9b63ed3b677bc8a553b6260f,
      0x7fff4b9c20d03571aeb06df9191f37333db5983d4000fffd2f62fadd62d54417332cc90e0f936deec87e,
      0x3f2f8bf02642ab2f2fcdb821ca09abc082a3800040048fe1e532eb50a17bb96e75818367add9ce2d4000,
      0x624760fae8f6967452c8fcf808c6d88700001000ce4a1b7d65d15724fc04ddc1260b4f00fb9c00002005,
      0x6359ae93b8aa761c1795eedb6832300003fedfdf01b1974d31133634708af41ca476aef800000800d257,
      0xc8e23227641cd425c53f9de58000017fac0ef5c19fabf09516389e0a49f2d62ae8f824a345ff4801f35f,
      0x890df1e2f6cd4d9dc45be600003ffa23872c906135752b3a923b5ca15d16e5701000008028268c3fa878,
      0x50562025560dc4c554000010036a890c4f05954e5f4fd3188fc0917742718600001ffe51d03575e49c19,
      0xb3855e153b0e34000003ffcc94e6ee2adfd30674e9eccff5ed97ae325000000801b7db75ce7ee16360e3,
      0xddf4ac0846800001000c5856b62aac52da1b8d11a7c7d52669f3cb00000200302615c89df34e8d5d81a0,
      0xb2f9c76d8e003ff43cedceb9f760a706ac13fb7a4a654f54980a54007fdb9dc6c98dc7cd11298694f99f,
      0x36c000000ffdd86f47184552ef1cb886c9152a0ea01e96c000002fe4b7b7d6985590a94639d76dddab48,
      0x800003ffc6006eeff50014bb38dc363b2428cf891aed000007ff5ee5fbfd9e67c436064d6aecd242ca9a,
      0x010012be28fad9870e37ded77199f981803ab7c4000002003a226e04005b16375375628950548217107d,
      0x0c1cb3212772393da6328206231ccaf455c400000080153472220ba1a4178c2d9689fe47ca86eb6b0000,
      0x90e2e87212a625f4e989d5c80022c8040000001ff6d0e947e369b0218cf468d9b43ccde6d2acf0000040,
      0x0b471b55abd77f942f207b1728892cd200080090e93204fd773db0a261abd82cb86c2d56c5e7e00ffcf7,
      0x264f4d6ab05b1ce2e7e337db64800002ffbc643604c2a6d65f6a2086d8bf4a70a8eb29100004006b5a9d,
      0xb85c7ddfd5b3534e4c1b514000007ffbda42cb983d3fb7e13982bfe21706227b054000010002f0f21275,
      0xcd552a9a7863a1106b1800002004eb8bb55563bb34c9a7248e6ecacdf7bb344000003ffe167e312375d0,
      0x3e60aad70a4ae21e000007feb553bc5b38d86bdffda18e48c63801087c9800000ffef54e52634f186a4c,
      0x991f4f61d2180000020052cec7676f5bba29548ac621b25ed265fe2e000003fe4c943b26baefec70a451,
      0xc0da8ec15130007fec81d6528af52490d2a073195539a87a7a4ed13d010038c90fa292118e0dd22e4167,
      0x1e230560001ff4b13ec3c1851b7da30f192e7578d9c0fae2478000400394688b975dd3a32ec9822d7f2d,
      0x0000000000000000000000000000000000000000000000000017fd3e3d76ead807fd6c246ade296d4dcc]
  | 10 => words [
      0x5fd03cfa531b470cebb2870c1aafad5cc30000005ff87c00a7fb863cb8b8912655073ace547e41800000,
      0xab9ca2121b853f49dbdd288346f7ce00000017f8736408f47525969e1f4958149b67ccaefbc000001ffe,
      0x98e822a336d2791dd38bc9b5bea0000003ff33a5050836445eddc981f1183b0f2dc99b50000007ff8f8d,
      0x70a79baf49fa6c1ea31d46f800000100057ca6e902e4eaba1e5a5530f20d91860870000002ff9a67a7c7,
      0xf6a0870d7e36ca58a78e8000004008c4c9750ba6b8220ea99f305cee50d3a1920000007ffc17727d56b0,
      0x4d405035bf0353b280000010021ebc968245c13b4351b436b5c1d5b2108120000030016d7dcbaa9ea4da,
      0xb6163647e7c12400000400808583fe12af5ef65ed2d41e891f36e9b6800000080064d4baac08377d164e,
      0x458537e1480000017f09190d28df96e33e339f9d9576e3d1f7179a00000200389bdb1c1a1b7ff977fbae,
      0x9154e0000000400d2959ea127a582325d0cf11e626fd4f73858000007ff067b0c530b832141e5768c5e7,
      0x8ec400000ffc70b6749bba92c71ed599f58dd5827c0d47500000200fd369229646392f47c50e3e681dc4,
      0x000005fadab9f0cb058577d4f41c95b896d4df621316000007fd7af6130f3f273d93427d19ad6c3b1952,
      0x00ffe1cd17400dc9d9ad2a9aa177f890fd9dcc1700000200ff1b2f8736cfa4d3f40c7f2f9a86cb9ad665,
      0xd34278d6d320ce9db58d9340485e636dc90880000080384df40753ad0186fa36fd2dae97dbd1cc3a8000,
      0x181ed23da010136b2c13df508f57d852c000001ffbf4c92a1ed6a52663428fa63dd5fc09222e7000003f,
      0x1158f7c1c32000407720ee491d532000000c0167ca47e6a3c33c070cd7654aeaa03ff9eea80000100183,
      0x587124b93e9b2c5a1cc144c402000002001ac4a35a47f14abd82fac41de91db42cf694000003fe4436a3,
      0xe25e95f7c0662f49ae26749000007ff17e9118874c1b77101935faf1011143c21d000000ffe3493981dc,
      0x3d0e57004aa7adf3e1a0000020029fc933f39c534e3ce982e224179ecde7b90000003ff98cc393b68436,
      0x0e6766d1c7584e0000000bfcd274ede9c9b4a6ac77a93de2124fc8716c2000000fff3230857e50b13d0c,
      0xed0cd94d98a10000020019929e0c7fb8a35842d182990ff6edd6b2f4000003feaaf9d11908762444ffab,
      0x1f91106570000080025c82f96a3ced61e61324423ece6c44ffea80000100021e1f27abcf75ae180a5b7b,
      0xa19078000020049016df0f52cce0308d1f2906b7a4260dc0a00000402b94d3948fa4ec26a2e77b97b966,
      0xfe00000800622285163c4c6a59ce7c87e0037763fd4bf400000ffcfb49d899641dc65ae8f278e919397d,
      0x0001ff92eaa747e5decafa7e0b50461571e308da52e00005f9fe5d3bf637ca68c99e26f4deea02cb0d3f,
      0x800a4936d1b404e3b4a15d3f61cff5a3df41d83d4000fffd51f1dd3abaa072060825c48fdbcb25a4807e,
      0x91f367f7769d4908acefdf120ea1ae2f68a380003ffdcb76350e7360b7e87209123175f206c74c2d4000,
      0xd4bff7d228f1fa2f2935d3ced892194700000ffac3282e5281916df578c1aacdb822fabea89c00001fef,
      0xd518e40772d1f752eefc6c39846230000400c2618c60e7c4a6838ea4257fde34c9be2138000007fd1730,
      0x66a38de1c28a9cdcb59088fd8000017f95764462fef48b700ce356f67b1138a63963b79b4601fa60e237,
      0x4391126d2b484b88a28ce600004009409774d9555b8d875fc760e2b5581a50cc1000007fd6aa8565d38d,
      0x7f7178c4a8ba1c959400000ffbf2ed3bca2a97e6eb3f0e7ac35f0403caf3060000200a8f178dac5485e3,
      0x238286c214c6a4000004000b49b02c9591e2ceff33fabfca086dbedbf0000007ff101f78fbbb1f09d7ab,
      0x436d88e282800001003be603ac4bd37ada0505e6d209a217f0901b000001ff3ca5796bd5b63070040a63,
      0xffa2426d8e0040142685679944268b704bc5e85a7c890ef6b4ca54007ff5bfdfbdebba7abd9c872dede8,
      0xa3800000100172299ebaf65e50a7c0721ca7f6a0d0f89c40000030011bfeca1d23a36fe35181b593fcba,
      0x8000040065548770fe03f556723796441db2b683370d000007ff6c34a560b6a9ff1045cfaea4f546cfd8,
      0x00ff94da588e1ee40783fc252d89cb5b2c7f119c000001ff8abfd31df1c2a67c517a00b857f7a65069ed,
      0xe0446c51c195bcd8a10e6045239707c4661c0000007fd7c8a6448cd2acc1fec05ae22e96ae0e8ce70000,
      0x81a2a42bbf0a16a4449d94372fb15baa0000002003be364bd7fda2be5a4bb63e59fb2de5902ef000003f,
      0x15db915613d6778a85596ef5d9d0bcd20007fe8ce60e6c6899616f49a9b716275894d12c69e7e0100a7f,
      0xfca9a4964c119825f211c79d84800002fdc641f7a5ccc49cdf970b391d7f2dbc715a79100003ff937b78,
      0x6f4985e15df5cfb057bc394000008008c8472609b0f51d90eca84b07069b6fbcb9400000fff9cb4e0d56,
      0x3f580283f08154a7621800001ffe6377f8a8745134a4e5404bc3aff68449934000004002615860b1c851,
      0xc88d7a64217edc5e00000800756ea132ad0a55ae44207e43572eab01db58000010043f1c3ab799bdecfa,
      0x73c60b558430000001ffb73d50b72df06c052158f6cbe207ee3a5a8e000004023556b6409d798ca821d0,
      0x4ddc3bfd513000800b19344a0384c0a935aa5c276a4be6c4711a513d00ff4b519e1d289db626f1c7d509,
      0x2751056000200df4ed254de1d4f407c2401c8a6522a2f9d74780003ff7c6f98b6f2390442cde4e696f07,
      0x0000000000000000000000000000000000000000000000000017f723946e1ad8d5119003d451b8185bf1]
  | 11 => words [
      0x4fe568fbde5bea0dbf466ef74db53951a98000005fdb042a3678279292575d794c1cc22ec3004c800000,
      0x05388cc148140b8923179d57df15bac0000017fe9ea2fca2d975355f55b3e9c065be14bbfd8000002001,
      0xc8afffcb25b5a9afed750de3a34000000400b159a246473644c582f6cce11d14e08da1c000000800f764,
      0x2b94a4e25d8642acc9c392fe00000100149d3f096f3e464869bb50f4017e7d1155b0000002fea9e054e9,
      0x9c9a3fce2d49593c79c90000003fe95d765c3cdab39d456adbfba5bcc82b98ad0000007fe39b451537f2,
      0x3818459e0a53b291f000001000a1493ca2e8e1c320a704882dc6372da3ba6000002fde02b083d8f3c668,
      0x05e673f949a7a4000003fe795083873989d6b70e4747f1f9076b794810000007fd7762a0bcf16690d852,
      0xe1cc83cd9a0000018090fca99f12d8bad3d34a120489dd77b85568000002001e7a69de03602885adee19,
      0xfc3ccf8000003fd9c2ed2c43a5e4c5923aa6b0ecfcb1a53cb2800000802398a4a177f0e74c8fb92407bb,
      0x907c000010066a7717c5a5aaa488ec62e7d3dba34131a5c000001fe2287d5af65f9b4b87c76955e56378,
      0x000006043cdf70cb78361c171a78a6e1718a3cb97f9c000007ff9db90038e91ab49532d0bd6c47313775,
      0x01008beaa84b926d51cb835aa9c5ff874d3069bc000001fecd8146565540bf8146cabff93d857b086c3a,
      0x427dc8f610600124b4db36a148a069d843cf8000007fbac73c8399e6e096949113cc70e7942c56330000,
      0x971977b66f7078cbe25cf70995329324900000200e06ec47452688add225dc46567e35d1487a20000040,
      0x0ac0814215c5d3bb5d5001123967f000000bf3393d8bf6b6f20847d32f56e6da7bdced01f000000ff599,
      0x7e7c419f2cdbbebde5b01f9554000001fff9d62cc11d58cdb7e34878c76ac0de4044100000040320714d,
      0xfaa88c82ab27d881326775c000007fe5f088cd3ead02cb6ef933b2ae660333ab20000001006636510c24,
      0x61c467aff4509c3cfac00000200958a9b208597819bca10d99b73213fdc47ec00000401e2c8403e78bb0,
      0x835ebee44e3191c000000c00278e3c810bbd92ff998fff8a61f81fecc4300000100320d1f4fae3e677df,
      0x9c49d765149300000200bbd0eb3e28cdf5043a1cc987d849301cb70400000400985652f249933a3051ae,
      0x455020ff7000007fbc8597a673853b4c52fc4567ed914f9a9ad2000000ffd78a18ad331529979cf0ab80,
      0x3daee000001fe9b074ebba83d27352b251d815a7af0cbe228000003fab72f5ad8caf9f24c675d863bf0e,
      0xd8000007fd976501cb5018021fe6fdf8bfcf533f6e46280000100d0ce18347391954e96731030f621ede,
      0x000200da791151372ef2e1d9df2c757157bd025e82e0000608e35af03e1324260be590c9873460f39507,
      0x7fe6e0cc71cfad6ce1bc4dfa2a42d71eddc7683d4001000f47e2227aaf2b3aa9a74bd4735f95b8b56c7e,
      0xafeb26b6a032fe49cb35b381e7024e2a4fa380004004ad2f6bc6002073627f7160a7efa8a034c82d4000,
      0xd3c3aecc4f227f9e00f0ca9256094367000010063522b74d2f07e738ff97b7d0b344f2f5d69c00002015,
      0xf3aba33cad4c20904cf35b13ae9a30000401226d982b2d585938ab0883bc6e9ff7d56e38000008058fbb,
      0xbee6400c0b1a3c041880bdd18000017f96d75a7733ac3d6bea07fdbe038aabe10abdca9345fc71b2161d,
      0xe9c2bda71262579c74abe600003ff1610e2e65c8f0d04a64b36af31af42a78771000008014a0b98126bc,
      0x5a8420e16af6e26af400001005c2e0e3e01d6a95fa26c94bc50699d7dbb60600001fec067618f2832fd0,
      0x891d56a09516ec00000400252204d4bd13e28aeacd772aa45c46497eb0000007ffab9407193f04760008,
      0x59da9b3ebe800000ff81265dcc083d95e7348d0d4d6ac6e969215f00000201217d9635b97d8a067d551e,
      0x5580d2ed8e003fe2dfa750c5dabf55782c58e14ad833d85aee8a5400806ec1329a50aace0778431fa753,
      0x2b60000010014207592c44eb82666ecc2cd62d06475a07c000002ffd438b7b7cc56ad3e8487ea517f195,
      0x800003ffa54e5d717e06152acbe44dd2ac665216a71d00000802fd822391d759f22a8e91f85d719f50e9,
      0x01010fd43991918b0b69c53e410c6136218441d0000002007a8e997200cd71df182084aa9bfcad239fad,
      0x28662699ecf156f5c42b159797f4ae69a527000000803f8479d5b1ec3d609aa1dcd0bf47331f3e110000,
      0xd60f2f20699e70d6143654b23868f6fb000000200275660c4822d9ba5cae30067d48f9a6bceef0000040,
      0xe0fbbd6f67c3bdecebc15068b60eacd2000803b637a668c8559a0b7c446a06ad9d05ff43bde7e00ff0f1,
      0xd062ac4f8354b81e02e69fa06080000301ba4a0ac0db40e01e33f97e6ac860369f7c7110000400f290c9,
      0xfb4e6c593791cf54f2c0054000007fed6bd1a32e3f0c667ef12ff57660d31adfd7400000ffeca3a23ff1,
      0xa97dc0a9c67eeb616cd800001ff69992b11ec4a1824af19c87f767d41b5d234000003ffc419dbebe0d68,
      0x5f5fcf7f5ecc278e000008007b1442d772987b1eca232ddf5e85156eb4b800000ff5b8fe68b943d5514e,
      0xecae6abd41880000020102830c8061d37cec1e275901f570948a1b0e000003fc93b69873f03d640f24f8,
      0x32e67e065130008010185c1008d886d20f4a5add544f4ac71557d13d010179187f8c2684f562a563956e,
      0x6c33c560001fed77471ad530a377855b800e6992e261e275c780004011b086138749df16316976c25f90,
      0x000000000000000000000000000000000000000000000000001803e35820f50546824ee3b8d81b5aa26f]
  | _ => 0

private def rem12 : ℕ → ℕ
  | 12 => words [
      0x419010c89914ad859c612c0fc3bc202f6b0000005ffd60c1beec85412f51053935250e99523fd5800000,
      0xa519b3f0711ca4ee66ef008e0d13c180000017f7a05f7be4acad246bae19e99ac38f9df9d54000002000,
      0x977f8ec048569790c06e8b9ead8000000400269614d7e45af2936eefde80a2d98fa29c10000007fef162,
      0xa946d5d9f851bef22f152ee8000000ffc6f1f41eb2191640876152b54999a18ebdd80000030039ea54d1,
      0xff80af10064444d96473800000401e91be35eade7d4785ead404101d960cc792000000803673265e38cf,
      0x54224e51d4c067a2a000000ffbf2c7f8abf5db0d9075aee02fef6ab24aeba00000301598eb1f739543f8,
      0x49c30b8aefed14000004027db62fd37ac1222931a2e5a64b6cbf4f810000000805673187508bb216bcaa,
      0x9de4ae80b40000017f2441f01db625cd7ab9cbccf1638039580d5e000001ff6ea8e7ea88efb2e82f08be,
      0x3f310000000040364427fdd31524ed64e8df8b54916f2eb4218000007fe18813d9a85e95e7618c5ef702,
      0x713400000ff682d091fa15f797c441c7c90fee5d78e153300000201f51a52678159e16573c92445bb33d,
      0x000005f9e083953b1d034b57b4cc5843054c5690c22200000805b6e625d04d3170f01193817a654950ba,
      0x00ff4b2aa06af997cf9fcb86b153f8dc67b645490000020086ce855f293fb15711f479514e3e5f5dd00f,
      0xb995cfa76c8b3d9cc95a64b4130eacd22cb08000008028e345b10c12a70aed4bcd2b3de9267f41b78000,
      0xa55f655bf1bda75b2ec3ca870dc8870b6000001fe7df8785e18c70a89d6aff9e781df74702bfd000003f,
      0xc553448dfc558a0662e93b784b0c2000000c092c04779f09c1ad607f51088bc68a1a16d2380000100e30,
      0x7fda3fc532229fab8a95529d86000001ffdf744a2b2964f18161930d86f5402e3f87dc000003fc3d470d,
      0xb7bf5dc988454a4ef60bb8f00000802e8ecffbf12f784a8222e0c79a00ab2dad43000000ff3d5fafc397,
      0xc58e0a73e444e0bdc0e000001fec2c5a83e6633f7590d2f354387cb76d07498000003fe31c9fca892ec4,
      0x146e0cf47ae21ca000000bf6f95fc2dea6be95db203c84117b54436923c000000fff02f4c93c4a3733f5,
      0x31108ff30db5000001fec5e08db12c5e2c45e88ccc1f0922a124afb4000003ff4523e66444f7abc2d8ef,
      0x020e8813f00000804d8cab91c2b4d8df5c751dbb344383e968a9800001006bc1f54dee2391f2eac5d815,
      0xb765c8000020213036759b0a6c4df9da4625aa2a19af731f60000040768fa41186b1fe61392e12af4a14,
      0x520000080323811d41074674c7900d137241330544ba5c00000fef81e1f952bbd6444e7feb8f7235727d,
      0x0001fed1c6408be5797360e6431117f77056d4cb32e00005f233c022a38ac8634f1c70e5f1bf759e48b5,
      0x8026478cd7d4da6ab2ea1af574ca3c6520d6203d4000fffe4b9eace33175348d296308474de333add07e,
      0x0483d6f6e86013fd81477d83fdb5b0f024a380003feb2623f4c0751dc85fd49ee25314ba2bff682d4000,
      0x9fdf3a9442ee184b13ef477192ec9d4700001001433f72e36fdb9a855fc1bc172b3017459e9c00001ff8,
      0x7be173297053a21f0f4266fd0302300003fd72b8e81771819a11492028c7ed6c3e148238000007f97ec1,
      0x0a77f3dba90e869a2884e955800001801bdd341f9796be05e9d678422b171664e107bd8b4604226d867b,
      0xe87bfb85e0327f1729f4e60000400cea60721e6fe505d5b257c0eba8a82509741000007feac0228e19c7,
      0xa12a73f72c50c61e9400000ff7a516808b59365780aa7d1ac4d17be64ec206000020152e9de7260e884f,
      0x56a575f04f1d84000003ff27c3864c368557523bf9e3d1227b20eafb3000000801ccc110e5c3363e0c45,
      0x7013e6d9728000010079c3a76baafef0585dc5d56c018eae83d50b000001ff2333d260a246cba7227152,
      0x8b160c6d8e0040235649726f742acb4767bcff885a0c3df95eca54007f6cedf0f1339bd8526e07fe4d58,
      0x508000000ffb3c0701425ae0f15bacd553b4a33cc79c7d4000002fd9a0c393f817511e810b14896e6f0c,
      0x800004001893921bd511ba323436182d5f71e0f74a4d000007fc2ce053cf8058490b6d224f105e705dd8,
      0x00fec9c7e45d6e2862a63a2d552bb3f27b5653bc000001ffc744661e79babdd6565d80ac48f49ce0402d,
      0xe7e3109f642f08eefeee906154c6742072bc0000007fbbb029fdd6ffb3659a5258fdcd6ed8ff796f0000,
      0x7f36fa0445dd052ccc86530ed03ecaf90000001fff3bc5affecd057679da369473affec1e5a6f000003f,
      0x09ada9fe5b391bfbe9baaba11e791cd20007fb45efad0a53a0a40f9400cea58fab0235c011e7e0100b72,
      0x8084b3414e049d5579c4db4e34800002fd4f00a36b3e27f9b6b5aa4d2e954656cb7cf9100003febcc0f6,
      0xe3e60b0a3a46f7bbd4bf5940000080241ef24936601b018d80e4dcf958f7eaa4994000010044bc539fdc,
      0xbc6be5c1a2888546ab180000200e9626226399fb568b1c2baa1d9955f506df4000003fff6885735eda51,
      0x3769101e98e2291e000007fec14bcc4a799f62d4f74724b63b737cf3a8d80000100e0822e3baa22391b0,
      0x12eda86d3a60000001fe23454ffded1a12ccddfd0ec56e13e2a4ff8e00000403c1d0dd834feb032f34b7,
      0xd6eb953d5130007fe8b812b66bc086fc73845b9ee5c96e4ecf34513d00fe47fe5bbe1af6217416f13b9d,
      0x9cf305600020140663860029795d6bd8b306a3200f0b2abf4780003fe9407292469366686c2c188c810d,
      0x0000000000000000000000000000000000000000000000000017eb7dfc830987abf87ca7e4bd24e0e5e6]
  | 13 => words [
      0x5896d478ea1cceac9de65ad8838273f9eb0000005fdcb24c29a9ad822fa087913295ce28e19841800000,
      0x7cd965045ae39886d14874ddbb1e8140000017f8f4f93ade05265b27a11f8b01b3cc3da1ac0000001ffd,
      0x32dd48913dbe58aaefe9c3598770000003ff22e513d6d9f8208807f69b6d63a0af43e2d000000800634a,
      0x5a563bf1ebb00b7109ab49cc0000010018d272af2bf17d15cbce3f3c4a00573863a4000002fe98dd1219,
      0xc4c71b8bf263e6cae11d0000003fe67d6e0de1eeeec3a45a080dca8218e1f8d00000007fc9d6ad98d636,
      0xe06ede6dc71c255f3000001001d8e1c2c0bc0074e01341cafb1134d2a315e000002fdb338f1101079758,
      0xa4a5959aed5e5c000003fdd18f6aa9ba6f3c18d43a13a90be1e8d35d00000007fa6173ba8c4b392cb243,
      0x81a174bf120000017f8f0bb8a94bc2b0b05539d4768747ed6dd6c00000020061b1ad5d237b462e07f2de,
      0x7b061b0000003fe4fc3946a1a57e9fc6ca6d11faaeb9dde1598000008016d9a860f5e9602da1601b60b2,
      0x3f6c00001006d1bb33fb0e42e6f4442c595702e01ecc202000001ff24a91bfcd8bb1ab66c24975d66a05,
      0x00000600c339e427c50b038a35ba69ffa98aaf9d3748000007fae7b4db613df9fd86735aedb7319b3207,
      0x010084d53a38efe227ee82fe6774e1a5c67b8fa2000002006475d19c5ff6bda82ee3fc78b3bae73b0b7c,
      0x2f3587207c314415736cf27ab1487577ea2080000080062ea3ac93535ce2ee6b477d3ab3156be60e0000,
      0x4c91e98b3d988d7425d5352382bafbba7000002011630673c254994f8b1f9dff81e58b3d026a00000040,
      0xc2b3b34b47bc1e148d6d55e922182000000bf68f3cc74e51518184788aa2b8520a424cd70000000ff7cb,
      0xd2a33f7a26e86a72074ca90b100000020038b0141551e550689f08f7f269bcbcfa6c3000000402a678cb,
      0xf54c7c4b71c1c765b42070a000007ff19112055339ce0e790467d70a949c3dfee600000100a6d1d2b57f,
      0x01240338f3c4a0d5f1c00000200fb19a6730bed6a3a0e0170c9e6d4f54a8c34000004007ee5b6b476645,
      0x387cc8a92e03029000000c017020a6d8580bb6876885d22123a89ec11c1000000ffef1906f06197cbb67,
      0x94906b8ad1eb0000020084618392f5aac8ab48e54eb2029bfedce70400000400bde4dbd9dd8d21dc5bac,
      0x8bd10ecff000007fe123c350aed935880421b12905d617c34839000000ff90e5706886a046a7b2cd3bad,
      0xd2eef000001fec5cf31de16edf35c0098a9e9378738270cfc000003fb1f7f49795b9389fc1da5cfbbc11,
      0xac000007fe52ba647910f6bfa43b5ef9cf23e3d1160b300000100a21c72a7f29a251297affd09e7d3fb4,
      0x000200e5967b77de3dd347f013450c7e116ef987b2e00006058cc7810c33d76f7b3e9a9209ced3711b0d,
      0x7fe529cb51f6e0f72e4b3d970b571aedc01aa83d4000ffe5c538b8e5531569daf512b5c5223d7b4d207e,
      0xefe5f29068d3c857a49af9a0cdbf6dfa31a380004014df31473b09eb74e1c66571507c0b171b522d4000,
      0xb6ead30c89ff4100c152cd8be3c5f1c700000ffcc7c8681f5dedd322baa65b5644d69e35399c00001ff8,
      0x78a7bbcce582fb4096e4504a4222300004019fcf8900ee07ea3e28a3eb871a6804993c78000008049bd9,
      0x72c5bb28e593d50957b9b4f58000017f427033e7b2c2fa288d3453010049ec6537c2f08345fd88de2e93,
      0xc8d2513b97f321d5061de600004001087e3485de6fb28ab5a35fe89eb24635b4100000802a332f61dcc0,
      0x06dbd63d9288a9ec540000100729b3383eb8319eae3f4eb2670f1a759edd0600001ff74605717c263a33,
      0xc870cf8d99d59400000400e73a0d8d5bfa390ebe375b4858c2b04575d0000007fdf714c5ef90ac39d508,
      0x0fd404998e800000ffbb7c88faf2c1af8555df8bfce39968cabe5b0000020059c9abdc5f46d5aca5a6ae,
      0x7cfbd46d8e003fecf5b6c4fdd2cadf8669b107b579f71687790a5400804da2a4aca8128ad9efe4abe91d,
      0x7b40000010042e192beb318d1a8e8bd1356141ae20440840000030099cb69612fb594915e715a7346a05,
      0x8000040017b6686b2a99ef0d9c823fb5ad7e8a729e0d0000080217c8df4a810ddb12ddce2473c76fee7e,
      0x0100842ca7122c51934890b868318fc4bfaf20fc000001fffaa2eaabbc7af4ac89684fe132b0e318f28d,
      0x0433f5e4c30d9186bf4b9be4d7e8d0bdf94e0000008024244c39b87f8b986241232db89ebbd102370000,
      0x57c29d806443f74acdf9de9d9582354a0000001ffd8a746c4d2beebc77fcdf861c297b63a13cf0000040,
      0xe326c92c206865c8ff89cc79bf04acd200080263da5a812e9703f28af26049f835b14469f5e7e00ffc15,
      0xd54ef71975ba2f12cb0b63d5c4800003001f1b4cf1b96e56534c950b88ebe0e7c6aa0910000400bf9f45,
      0x0a16a670db99794b4129b34000007fe27cc21efcdc3c8ff15f4ca90fd21da9bcb5400000ffc98bbf7bbf,
      0x7b13c95e682f059b8b9800001ff8a2e77eade8da7f5fa8f610fbcfdef17fc040000040035db47071eb2f,
      0x124ea81b497e5c1e00000801390dc5f9c6265d79b5a2953ee21582a76c9800000ff74bb9e881c64f8d88,
      0xdca7184e45d80000020150cf351c005f1adb4009d5b7987fb29c0afe000003fdfa08cc578ce0cf6e58e9,
      0x30e45b235130008006f015574165dff7a657b0ec1c5bda7fc810d13d0100f4497bdbc0cbd612e206131d,
      0xb3cf8560001ff48a69b6bd5105f42e9add5e1c2477eb5173478000400bb3fed3233768770f33023ca17a,
      0x0000000000000000000000000000000000000000000000000018050a2b0b947442cc1eb437ffb66aaa2e]
  | 14 => words [
      0x74fec76c1ccccf8fab39ff33446ac9c2610000005fec7dd8bffb8bde70d1f1b7f7effc23c0116d800000,
      0x82cf0fdeb67c9b6e198424bac3437b00000017fc3c51ee325add7765ae60f5b69d00f01e1ec000002001,
      0xd60666879210f82bb66c68e46d4000000400773dafc02be8696efdb0267ca02c445db510000008001532,
      0x53c4ea6a88dbabca54f51ef80000010004cbcac4b69ac820a15243c0f61a3834fe10000002ff899111f6,
      0xf1bc2719b1cde9814d70800000400b4b15982e47b5dcac4d67cc59e1e01bf3d6000000801a9ddfdee02c,
      0xa4deb451c7c2fdb7c0000010006f4ace893ee9047e427ba49b71a07178922000003000756ee7f6afe9b7,
      0x0f90a02587a48400000400b5c192ac42ce8cb0283fcc5a02f915299b0000000801bebb22a38015351dd3,
      0xd699902f580000017fc1f448e998efcbfdbba15e92b41ac56cc242000002001c596a56d8538fee071cb8,
      0x422466000000400058aa7e54b0f9dbb447835e7af9ea099d5d8000007ff5a13aaccaf2f296b38b54fcc7,
      0xd4a400000ffda6593a3a9a9de4d5d85447a131d19a9f291000001fffc0cc604bcd61dfec4e04afbad440,
      0x000005fe56823b17456d1269bc9181abb42476c9982e00000800c7d8e3da13ed5d6627e613234d035041,
      0x00ffda3d8f9b722ee6de008e96c72eef7abad95b000001ffc2d71b9c6cbe2a1a0fdc2e3e0130c8ec0339,
      0xf05c4fa48ecf57b1e0348920a1a07eeeb0f48000007ff4f9217c1ed71079b24fecc04409f7505e948000,
      0x8722d9ef897e89712de5fbc3fb158bc70000001ffcc34e628615ad6416eac5b66e1c4348f2a33000003f,
      0x34b1f466996fec390c854c8dde94a000000bfe49a69d7354e86fbf17481c2a881b893441480000100151,
      0xff86ff40cc7c70edd91afd07aa000001ffef39ef7b3b254686d615155b30a8481d7a84000003ff7569aa,
      0x5439b881e309e28cb4cda35000007ffb95e61614a18fa3cbf26f2d748cabf500a9000000ffdae0ab3f57,
      0xb5da533bd034bb33322000001ffcbc8f0f68b24a3e5a8055232a15dfa8dc1c00000040005bffb63bfc48,
      0x0c0f2e503d90b90000000bfcae90e46cec2979278c606b8de5f8c93abc60000010005c448dfa535de01c,
      0xa1fde54d76990000020002f9b4b465103acb89ea53dd6c9bc54fe1d4000003ffe5f48efe5bf62824cae0,
      0x030e28e0700000800530fa4237a1f2976817cff9d0623c18ccc0800001001e58d44ce7f57ecdb6f23045,
      0x9d081800002002e0784ad142bd3144c94a65a791714dd290200000400d32eab667a98b8edd0259881286,
      0xe60000080039d25c26bcc3e39e9513c73a187cee42c84400000ffe3b2e4783069d4bf75feaff3e57b872,
      0x0001ffc4f432646326b52d38a7594c4a77fe0abe72e00005fda30b487deb22f56c270c3ff44bb0d37dcb,
      0x8002160ee68bc315e6d85cb80873d2d67714403d40010006da248efe43e28a1c60acababc7b092ba707e,
      0x844144b877d1d1db15848a56c6f398e46ca380003ff9c2ccdb14afffb10d9e4a157f47ff9254f02d4000,
      0x92c15a60af6bece58a59331fb6d6adc70000100032dfc1d482093d1c4f9d51026fe2e6fef39c00002003,
      0x0116d3a6146e1c5d788b99aeaba2300003ffc5949eb289b74c268ebfa516535905d53238000007fef47c,
      0x75899b7621cd2f3545061cbd8000017fb6fb07812f7b4a1719d867f058b16f3da680c37b46006a1d6425,
      0xe4f8be252a86b9913cdee600003ffd27268d614d4b5db35c2a46d56f131642f81000007ff1220ac3e07f,
      0x9de2de4a8df359511400000ffdbc307da4ba1b56f0ef1db1c3957ba3eb1706000020004bb79c92178c2e,
      0x6880711598bcc4000003ffcd645194fd239bde7e94defb31c32682c97000000800875baa8a5fc2727ba2,
      0x98570c735a800001000d97af03e083b19fb9189f3a2ef3150c49ab000001fff2da4ae6fe6ff6762a3ebb,
      0x21fb126d8e00400247c77ed8c33ae1774803d2bfc3beb808b4ca54007ff58a6398a875daebe2f66b2e0f,
      0xda0000000fff54e6c04eaea4d7f4dfdfd0a4c7fb7113064000002ff1b2b9738c1599f979cfb4490d738d,
      0x8000040001cf1212c33ac26872d0d974bd6411b995cd000007ffc4babedd4228df887bc779495ac3044b,
      0x00fff6ca69e152e23d8d41603c953a8b73bebbcc0000020019a7c3ee084fd53796a207d39df77c6b432d,
      0x0059d38e82f41dd6da380aaa49c32db760280000007ffaeea11993416d5ad8b62e60ca00532ebc2f0000,
      0x2a134a0395261fb15cc4ddc1438413eb0000002000d297ce3a829912d6f0c9422251c0d79b88f0000040,
      0xb25891c96107610d0660b99dcfe5fcd20007ffc3345f3c908298ddd61dd65596452775cc79e7e0100052,
      0xbc44a337977daf229ce9f82994800002ff3aea6ad111e809f017e4784f35d3659f9e39100003ffe1b4d0,
      0x39ecbfa20fe79c550e18654000008002abd52c965455d1036580813b8f7a973d01400001000277922b66,
      0xce1b357beb9a57c1a31800001fff39992c06816c4eb57ec158871d0321ed894000003ffd272983416ff5,
      0x48b8515f82aeb99e000007ffaf788441865183cf8f691ae6ad2d3ba9a0d800001001651ebaef8a3c8264,
      0x1d9a0a2eeab0000001ffc53c76ebe8a84592b4c17e5ad7358f99270e000004004bd5f90348b9667c9478,
      0x9cc682f55130007ffeec22bb9c0f0cea9c26394c809a0b1a22ce513d00ffdb17d24f6dfd483cccbe7b78,
      0x39140560002001d6017b46282f3bd418b966450fe4aacd294780003ffec1fb544f57cc1a99a647571741,
      0x0000000000000000000000000000000000000000000000000017f8a5ce19df34a7238d737d7344393104]
  | _ => 0

private def rem (k : ℕ) : Table := triangle 175 <|
  if k < 3 then rem0 k else
  if k < 6 then rem3 k else
  if k < 9 then rem6 k else
  if k < 12 then rem9 k else
  rem12 k

private def tree : BernsteinTree 14 13 := .leaf fun _ => ident

private def multiplier : ℤ := 23881518654671469792000000000000000000000

-- Check both expansions at fifteen distinct nodes.
set_option maxHeartbeats 8000000 in
-- Each node compares all 13 rows in packed form.
private theorem conversion : checkConversion 14 13 coeff controls = true := by
  apply conversion_sound
  decide +kernel

-- The two Gram products include all powers through degree fourteen.
set_option maxHeartbeats 8000000 in
-- Check the coefficients of both squares together for every pair of rows.
private theorem squares : checkSquares 13 6 controls rem facX facY multiplier = true := by
  apply squares_sound
  decide +kernel

-- Check strict dominance of all fifteen symmetric controls.
set_option maxHeartbeats 8000000 in
-- The identity congruence suffices on the whole interval.
private theorem pass : checkBernsteinTree tree rem = true := by
  apply leaf_sound
  decide +kernel

private theorem positive (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (mega9Interior finalMid s).PosDef :=
  outer_posDef (b := 23881518654671469792000000000000000) (q := denom) (r := multiplier)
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
      [1600000000],
      [0, 1600000000],
      [0, 0, 1600000000],
      [0, 0, 0, 1600000000],
      [0, 0, 0, 0, 1600000000]]
  | _ => fun _ _ => 0

private def charge : ℕ → Table
  | 0 => Degree8.readTable [
      [29301997104484989728844000000, -988243189077643558059000000, 18862194849273225450000000,
       24495345298549129744740000, 7952489673751432910100000],
      [-988243189077643558059000000],
      [18862194849273225450000000],
      [24495345298549129744740000],
      [7952489673751432910100000]]
  | 1 => Degree8.readTable [
      [-504491708760462000177600000, 71451531484578761115600000, 11205598434635828823600000,
       -7817803129683857406096000, -109843971343068874952040000],
      [71451531484578761115600000],
      [11205598434635828823600000],
      [-7817803129683857406096000],
      [-109843971343068874952040000]]
  | 2 => Degree8.readTable [
      [238427132073986543688000000, 65600600037202512282000000, -13248728311782271308000000,
       559843516052257917480000, 15904979347502865820200000],
      [65600600037202512282000000],
      [-13248728311782271308000000],
      [559843516052257917480000],
      [15904979347502865820200000]]
  | 3 => Degree8.readTable [
      [-47685426414797308737600000, -13120120007440502456400000, 2649745662356454261600000,
       -111968703210451583496000, -3180995869500573164040000],
      [-13120120007440502456400000],
      [2649745662356454261600000],
      [-111968703210451583496000],
      [-3180995869500573164040000]]
  | _ => fun _ _ => 0

-- Expand the exterior border, including its last exchange coordinate.
set_option maxHeartbeats 1000000 in
-- The simultaneous entrywise simplification shares the rational calculations.
private theorem charge_eq (s : ℝ) :
    short 5 5 charge denom s = mega9KE finalMid (2 * s) := by
  rw [← Matrix.ext_iff]
  norm_num [Fin.forall_fin_succ, short, cubic, charge, denom, Degree8.readTable,
    mega9KE, mega9Border]
  norm_num [mega9F, finalMid, finalMidScalars]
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
      [-41866831213759871319000000, -36990799093858179570000000, 93371997924313964856000000,
       -28860199880005815321000000, -1166675748063785559600000000],
      [-106057613099092855200000000, -105941679527694110100000000, 14135403087668326464000000,
       -3332196906917682203400000, -136050348964725225030000000],
      [-20953793053784758167000000, -1100795931606631260000000, -5043476175472535700900000,
       2859583183882762537200000, 7648662629088300319500000],
      [9477563978448381215400000, 689156369099377539360000, 2277070166126253197700000,
       -4494031208581923808800000, 3045621365452740274200000],
      [2160321946512459229500000000, 990198453121787009100000000, 130172210658322352520000000,
       -26898746197643026707000000, -421966491749600697900000000],
      [990198453121787009100000000, 1829194792419333339000000000, -37890053390086557660000000,
       118503711963059232810000000, -337156609583142148800000000],
      [130172210658322352520000000, -37890053390086557660000000, 1594846891379758816800000000,
       -29379399378793310847000000, -397022020941692546400000000],
      [-26898746197643026707000000, 118503711963059232810000000, -29379399378793310847000000,
       1472132941345214598450000000, 138586572643432193280000000],
      [-421966491749600697900000000, -337156609583142148800000000, -397022020941692546400000000,
       138586572643432193280000000, 4266077191319375632200000000]]
  | _ => fun _ _ => 0

private def bottom : ℕ → Table
  | 0 => Degree8.readTable [
      [2321335961832727743904000000, 1018110163969241364021000000, 122724780748370738737800000,
       -26067185929913113245260000, -406171776103042862012100000],
      [1018110163969241364021000000, 1831217700882516240294000000, -37934799757742821934000000,
       118412921566534036657415200, -338481264203853735264300000],
      [122724780748370738737800000, -37934799757742821934000000, 1594889930137656326974800000,
       -29395189091403259964840000, -397153268608962009564420000],
      [-26067185929913113245260000, 118412921566534036657415200, -29395189091403259964840000,
       1472158850204484674292060000, 138717187638671771899770000],
      [-406171776103042862012100000, -338481264203853735264300000, -397153268608962009564420000,
       138717187638671771899770000, 4267763918273941011086160000]]
  | 1 => Degree8.readTable [
      [-504491708760462000177600000, 71451531484578761115600000, 11205598434635828823600000,
       -7817803129683857406096000, -109843971343068874952040000],
      [71451531484578761115600000],
      [11205598434635828823600000],
      [-7817803129683857406096000],
      [-109843971343068874952040000]]
  | 2 => Degree8.readTable [
      [238427132073986543688000000, 65600600037202512282000000, -13248728311782271308000000,
       559843516052257917480000, 15904979347502865820200000],
      [65600600037202512282000000],
      [-13248728311782271308000000],
      [559843516052257917480000],
      [15904979347502865820200000]]
  | 3 => Degree8.readTable [
      [-47685426414797308737600000, -13120120007440502456400000, 2649745662356454261600000,
       -111968703210451583496000, -3180995869500573164040000],
      [-13120120007440502456400000],
      [2649745662356454261600000],
      [-111968703210451583496000],
      [-3180995869500573164040000]]
  | _ => fun _ _ => 0

-- Compute the off-diagonal block and the sum of the charge and the quadratic form.
set_option maxHeartbeats 4000000 in
-- This compares all fifteen Chebyshev coefficients at every entry of both blocks.
private theorem blocks : checkBlocks 5 rows charge cross bottom denom = true := by
  decide +kernel

private def coeff := surround 3003 cross bottom

private def border0 : ℕ → ℕ
  | 0 => words [
      0xe9f860fdb930203fbaab7268ec418122f0b101f508ada8c03d7df5fe4b000fdd5e5a883ad7f152f03c40,
      0x1eaa041aeb426b7f616b6dcbdc802666255b6819bd1372bb56016faf9f76243bcef665fc700803eb79e2,
      0x9b930d55f49a7e6c7e0341c45f3b39a2f1de773b400ea2f51ea57dbc2124bd1d007f4dffc05fc867be81,
      0xa26e576ac0200123de7bb6a9e7a53a4a00fff16e5bba43692fe4d71007d42efd05c16e5aae0839803f85,
      0x020c40c46321f97172cd1bd00fe0a87817068ee5ce115100af48988322d6779889967004ccc4ab6d0337,
      0x4cc548cecf017c015eabf6e7ac2eb6a354cb5809a816430a753b88035382e03ba4713e48cfe2215f4f40,
      0xe5ee401001e2303896c907602f2ba07fdea004de958de64f2fbb0402ec526f283ac225ef2400209a7894,
      0x7b2ab9180049fe6efa240a939cfb9c42a9b5c3bde4003f82a1e05c1a3b97384544020d75a135bfb0b5b6,
      0x3a17e35300807f04f7f31370df88cd4cc40413c61e3f17ab4bc28007701d6f2ea23caedc22d343d000fe,
      0x3008012ec52852862ab77a74c03ff4f984f99158ea32bba301fd0413adbf2c605fa8f0f8152743145b45,
      0x5c8c0024ff377d1204188188c643f2e2e59a37a01fd37ff017f219efa047aa80ffc485a147c508d0af31,
      0x0f3312103fc5d737f533acef9b61d4820e545b25050cd3c3a6280014c1b846a8e1f59bfcf830807f3d95,
      0x0ebcb33df63ed92d0b850029837b865d1161728bf11ec0fe7af539b380b5bd3c7a7c0830f974ab9a1402,
      0xf6f08492f4740200509deee1afb65a1e13b8100653aad4fae467a97de6e07c7bb1be6f1b8352c8531403,
      0x988020e545b25050cd3c3a628000eb797511e576e1169a1e8007748e27c919fc442be9e8003a8bd47a95,
      0x70c562138dec5c8d0c0ee803cde67548511faf542078d55e12713817f7afe8610772343efc38cab731bb,
      0x000000000000000000000000000000000ee51b14cbd386d4a0d5d84041cafa073d629471494ed241d6ef]
  | 1 => words [
      0xe9f860fdb930203fbaab7268ec418122f0b101f508ada8c03d7df5fe4b000fdd5e5a883ad7f152f03c40,
      0x1eaa041aeb426b7f616b6dcbdc802666255b6819bd1372bb56016faf9f76243bcef665fc700803eb79e2,
      0x9b930d55f49a7e6c7e0325e37ae662f53a549f00400ea2f51ea57dbc2124bd1d007f4dffc05fc867be81,
      0xa26e576ac0200123de7bb6a9e7a53a4a00fff16e5bba43692fe4d71007d42efd05c16e5aae0839803f85,
      0x020c40c46321f97172cd1bd00fe0a87817068ee5ce115100af48988322d6779889967004ccc4ab6d0337,
      0x4cc548cecf017c015eabf6e7ac2eb6a354cb580995d3f8ca4aaed52307bbe03ba4713e48cfe2215f4f40,
      0xe5ee401001e2303896c907602f2ba07fdea004de958de64f2fbb0402ec526f283ac225ef2400209a7894,
      0x7b2ab9180049fe6efa240a939cfb9c42a9b5c3bde4003f82a1e05c1a3b97384544020d75a135bfb0b5b6,
      0x3a17e35300807f04f7f31370df88cd4cc4041660023c797243b27bc2d01d6f2ea23caedc22d343d000fe,
      0x3008012ec52852862ab77a74c03ff4f984f99158ea32bba301fd0413adbf2c605fa8f0f8152743145b45,
      0x5c8c0024ff377d1204188188c643f2e2e59a37a01fd37ff017f219efa047aa80ffc485a147c508d0af31,
      0x0f3312103fc09c506bf4a51740025f820e545b25050cd3c3a6280014c1b846a8e1f59bfcf830807f3d95,
      0x0ebcb33df63ed92d0b850029837b865d1161728bf11ec0fe7af539b380b5bd3c7a7c0830f974ab9a1402,
      0xf6f08492f4740200509deee1afb65a1e13b8100653aad4fae467a97de6e07c7bb1be6f1b8352c8531403,
      0x988020e545b25050cd3c3a628000eb797511e576e1169a1e8007748e27c919fc442be9e8003a8bd47a95,
      0x70c562138dec5c8d0c0ee803cde67548511faf5420781651b316781c1d25ab450772343efc38cab731bb,
      0x000000000000000000000000000000000ee51b14cbd386d4a0d5d84041cafa073d629471494ed241d6ef]
  | 2 => words [
      0xe9f860fdb930203fbaab7268ec418122f0b101f508ada8c03d7df5fe4b000fdd5e5a883ad7f152f03c40,
      0x1eaa041aeb426b7f616b6dcbdc802666255b6819bd1372bb56016faf9f76243bcef665fc700803eb79e2,
      0x9b930d55f49a7e6c7e030ec732fb5528f3198e1f400ea2f51ea57dbc2124bd1d007f4dffc05fc867be81,
      0xa26e576ac0200123de7bb6a9e7a53a4a00fff16e5bba43692fe4d71007d42efd05c16e5aae0839803f85,
      0x020c40c46321f97172cd1bd00fe0a87817068ee5ce115100af48988322d6779889967004ccc4ab6d0337,
      0x4cc548cecf017c015eabf6e7ac2eb6a354cb580988d108512b44a85b5af6e03ba4713e48cfe2215f4f40,
      0xe5ee401001e2303896c907602f2ba07fdea004de958de64f2fbb0402ec526f283ac225ef2400209a7894,
      0x7b2ab9180049fe6efa240a939cfb9c42a9b5c3bde4003f82a1e05c1a3b97384544020d75a135bfb0b5b6,
      0x3a17e35300807f04f7f31370df88cd4cc40418723f58ca41ea733f40301d6f2ea23caedc22d343d000fe,
      0x3008012ec52852862ab77a74c03ff4f984f99158ea32bba301fd0413adbf2c605fa8f0f8152743145b45,
      0x5c8c0024ff377d1204188188c643f2e2e59a37a01fd37ff017f219efa047aa80ffc485a147c508d0af31,
      0x0f3312103fbbbd1fcf59a1e3726f52820e545b25050cd3c3a6280014c1b846a8e1f59bfcf830807f3d95,
      0x0ebcb33df63ed92d0b850029837b865d1161728bf11ec0fe7af539b380b5bd3c7a7c0830f974ab9a1402,
      0xf6f08492f4740200509deee1afb65a1e13b8100653aad4fae467a97de6e07c7bb1be6f1b8352c8531403,
      0x988020e545b25050cd3c3a628000eb797511e576e1169a1e8007748e27c919fc442be9e8003a8bd47a95,
      0x70c562138dec5c8d0c0ee803cde67548511faf5420776ba07d8af01d444bc6f90772343efc38cab731bb,
      0x000000000000000000000000000000000ee51b14cbd386d4a0d5d84041cafa073d629471494ed241d6ef]
  | 3 => words [
      0xe9f860fdb930203fbaab7268ec418122f0b101f508ada8c03d7df5fe4b000fdd5e5a883ad7f152f03c40,
      0x1eaa041aeb426b7f616b6dcbdc802666255b6819bd1372bb56016faf9f76243bcef665fc700803eb79e2,
      0x9b930d55f49a7e6c7e02fc009087b8299d9a784a400ea2f51ea57dbc2124bd1d007f4dffc05fc867be81,
      0xa26e576ac0200123de7bb6a9e7a53a4a00fff16e5bba43692fe4d71007d42efd05c16e5aae0839803f85,
      0x020c40c46321f97172cd1bd00fe0a87817068ee5ce115100af48988322d6779889967004ccc4ab6d0337,
      0x4cc548cecf017c015eabf6e7ac2eb6a354cb58098093522fe76e3b4cf8ede03ba4713e48cfe2215f4f40,
      0xe5ee401001e2303896c907602f2ba07fdea004de958de64f2fbb0402ec526f283ac225ef2400209a7894,
      0x7b2ab9180049fe6efa240a939cfb9c42a9b5c3bde4003f82a1e05c1a3b97384544020d75a135bfb0b5b6,
      0x3a17e35300807f04f7f31370df88cd4cc4041a092a913a30bbc343f9901d6f2ea23caedc22d343d000fe,
      0x3008012ec52852862ab77a74c03ff4f984f99158ea32bba301fd0413adbf2c605fa8f0f8152743145b45,
      0x5c8c0024ff377d1204188188c643f2e2e59a37a01fd37ff017f219efa047aa80ffc485a147c508d0af31,
      0x0f3312103fb7314facc817453d0a75820e545b25050cd3c3a6280014c1b846a8e1f59bfcf830807f3d95,
      0x0ebcb33df63ed92d0b850029837b865d1161728bf11ec0fe7af539b380b5bd3c7a7c0830f974ab9a1402,
      0xf6f08492f4740200509deee1afb65a1e13b8100653aad4fae467a97de6e07c7bb1be6f1b8352c8531403,
      0x988020e545b25050cd3c3a628000eb797511e576e1169a1e8007748e27c919fc442be9e8003a8bd47a95,
      0x70c562138dec5c8d0c0ee803cde67548511faf542076d370b3d30f618440bf0d0772343efc38cab731bb,
      0x000000000000000000000000000000000ee51b14cbd386d4a0d5d84041cafa073d629471494ed241d6ef]
  | 4 => words [
      0xe9f860fdb930203fbaab7268ec418122f0b101f508ada8c03d7df5fe4b000fdd5e5a883ad7f152f03c40,
      0x1eaa041aeb426b7f616b6dcbdc802666255b6819bd1372bb56016faf9f76243bcef665fc700803eb79e2,
      0x9b930d55f49a7e6c7e02ed209c9933e2bb449133400ea2f51ea57dbc2124bd1d007f4dffc05fc867be81,
      0xa26e576ac0200123de7bb6a9e7a53a4a00fff16e5bba43692fe4d71007d42efd05c16e5aae0839803f85,
      0x020c40c46321f97172cd1bd00fe0a87817068ee5ce115100af48988322d6779889967004ccc4ab6d0337,
      0x4cc548cecf017c015eabf6e7ac2eb6a354cb58097ca0b6f74f9cc7988d5ae03ba4713e48cfe2215f4f40,
      0xe5ee401001e2303896c907602f2ba07fdea004de958de64f2fbb0402ec526f283ac225ef2400209a7894,
      0x7b2ab9180049fe6efa240a939cfb9c42a9b5c3bde4003f82a1e05c1a3b97384544020d75a135bfb0b5b6,
      0x3a17e35300807f04f7f31370df88cd4cc4041b3118e2f95533610368f01d6f2ea23caedc22d343d000fe,
      0x3008012ec52852862ab77a74c03ff4f984f99158ea32bba301fd0413adbf2c605fa8f0f8152743145b45,
      0x5c8c0024ff377d1204188188c643f2e2e59a37a01fd37ff017f219efa047aa80ffc485a147c508d0af31,
      0x0f3312103fb2f08991a5792daa3590820e545b25050cd3c3a6280014c1b846a8e1f59bfcf830807f3d95,
      0x0ebcb33df63ed92d0b850029837b865d1161728bf11ec0fe7af539b380b5bd3c7a7c0830f974ab9a1402,
      0xf6f08492f4740200509deee1afb65a1e13b8100653aad4fae467a97de6e07c7bb1be6f1b8352c8531403,
      0x988020e545b25050cd3c3a628000eb797511e576e1169a1e8007748e27c919fc442be9e8003a8bd47a95,
      0x70c562138dec5c8d0c0ee803cde67548511faf5420764be897f3452ef42317110772343efc38cab731bb,
      0x000000000000000000000000000000000ee51b14cbd386d4a0d5d84041cafa073d629471494ed241d6ef]
  | 5 => words [
      0xe9f860fdb930203fbaab7268ec418122f0b101f508ada8c03d7df5fe4b000fdd5e5a883ad7f152f03c40,
      0x1eaa041aeb426b7f616b6dcbdc802666255b6819bd1372bb56016faf9f76243bcef665fc700803eb79e2,
      0x9b930d55f49a7e6c7e02e1b8603d703fcd850c8c400ea2f51ea57dbc2124bd1d007f4dffc05fc867be81,
      0xa26e576ac0200123de7bb6a9e7a53a4a00fff16e5bba43692fe4d71007d42efd05c16e5aae0839803f85,
      0x020c40c46321f97172cd1bd00fe0a87817068ee5ce115100af48988322d6779889967004ccc4ab6d0337,
      0x4cc548cecf017c015eabf6e7ac2eb6a354cb58097c7f1738344186dec3f7e03ba4713e48cfe2215f4f40,
      0xe5ee401001e2303896c907602f2ba07fdea004de958de64f2fbb0402ec526f283ac225ef2400209a7894,
      0x7b2ab9180049fe6efa240a939cfb9c42a9b5c3bde4003f82a1e05c1a3b97384544020d75a135bfb0b5b6,
      0x3a17e35300807f04f7f31370df88cd4cc4041bf65f4b37c5cd0af708501d6f2ea23caedc22d343d000fe,
      0x3008012ec52852862ab77a74c03ff4f984f99158ea32bba301fd0413adbf2c605fa8f0f8152743145b45,
      0x5c8c0024ff377d1204188188c643f2e2e59a37a01fd37ff017f219efa047aa80ffc485a147c508d0af31,
      0x0f3312103faef2770b573b8dc4526b820e545b25050cd3c3a6280014c1b846a8e1f59bfcf830807f3d95,
      0x0ebcb33df63ed92d0b850029837b865d1161728bf11ec0fe7af539b380b5bd3c7a7c0830f974ab9a1402,
      0xf6f08492f4740200509deee1afb65a1e13b8100653aad4fae467a97de6e07c7bb1be6f1b8352c8531403,
      0x988020e545b25050cd3c3a628000eb797511e576e1169a1e8007748e27c919fc442be9e8003a8bd47a95,
      0x70c562138dec5c8d0c0ee803cde67548511faf542075d32e6bf000cbab1152950772343efc38cab731bb,
      0x000000000000000000000000000000000ee51b14cbd386d4a0d5d84041cafa073d629471494ed241d6ef]
  | 6 => words [
      0xe9f860fdb930203fbaab7268ec418122f0b101f508ada8c03d7df5fe4b000fdd5e5a883ad7f152f03c40,
      0x1eaa041aeb426b7f616b6dcbdc802666255b6819bd1372bb56016faf9f76243bcef665fc700803eb79e2,
      0x9b930d55f49a7e6c7e02d958e482152c55c91e07400ea2f51ea57dbc2124bd1d007f4dffc05fc867be81,
      0xa26e576ac0200123de7bb6a9e7a53a4a00fff16e5bba43692fe4d71007d42efd05c16e5aae0839803f85,
      0x020c40c46321f97172cd1bd00fe0a87817068ee5ce115100af48988322d6779889967004ccc4ab6d0337,
      0x4cc548cecf017c015eabf6e7ac2eb6a354cb58097fb4538365cdb2c0487ee03ba4713e48cfe2215f4f40,
      0xe5ee401001e2303896c907602f2ba07fdea004de958de64f2fbb0402ec526f283ac225ef2400209a7894,
      0x7b2ab9180049fe6efa240a939cfb9c42a9b5c3bde4003f82a1e05c1a3b97384544020d75a135bfb0b5b6,
      0x3a17e35300807f04f7f31370df88cd4cc4041c6552c72599047f9851b01d6f2ea23caedc22d343d000fe,
      0x3008012ec52852862ab77a74c03ff4f984f99158ea32bba301fd0413adbf2c605fa8f0f8152743145b45,
      0x5c8c0024ff377d1204188188c643f2e2e59a37a01fd37ff017f219efa047aa80ffc485a147c508d0af31,
      0x0f3312103fab2ec1a742d25695c2ce820e545b25050cd3c3a6280014c1b846a8e1f59bfcf830807f3d95,
      0x0ebcb33df63ed92d0b850029837b865d1161728bf11ec0fe7af539b380b5bd3c7a7c0830f974ab9a1402,
      0xf6f08492f4740200509deee1afb65a1e13b8100653aad4fae467a97de6e07c7bb1be6f1b8352c8531403,
      0x988020e545b25050cd3c3a628000eb797511e576e1169a1e8007748e27c919fc442be9e8003a8bd47a95,
      0x70c562138dec5c8d0c0ee803cde67548511faf542075676871cdb17dc029f5290772343efc38cab731bb,
      0x000000000000000000000000000000000ee51b14cbd386d4a0d5d84041cafa073d629471494ed241d6ef]
  | 7 => words [
      0xe9f860fdb930203fbaab7268ec418122f0b101f508ada8c03d7df5fe4b000fdd5e5a883ad7f152f03c40,
      0x1eaa041aeb426b7f616b6dcbdc802666255b6819bd1372bb56016faf9f76243bcef665fc700803eb79e2,
      0x9b930d55f49a7e6c7e02d3933274ca93d57df956400ea2f51ea57dbc2124bd1d007f4dffc05fc867be81,
      0xa26e576ac0200123de7bb6a9e7a53a4a00fff16e5bba43692fe4d71007d42efd05c16e5aae0839803f85,
      0x020c40c46321f97172cd1bd00fe0a87817068ee5ce115100af48988322d6779889967004ccc4ab6d0337,
      0x4cc548cecf017c015eabf6e7ac2eb6a354cb580985c64c69b4b284ddc6a9e03ba4713e48cfe2215f4f40,
      0xe5ee401001e2303896c907602f2ba07fdea004de958de64f2fbb0402ec526f283ac225ef2400209a7894,
      0x7b2ab9180049fe6efa240a939cfb9c42a9b5c3bde4003f82a1e05c1a3b97384544020d75a135bfb0b5b6,
      0x3a17e35300807f04f7f31370df88cd4cc4041c8a4853f2e5557d60bf101d6f2ea23caedc22d343d000fe,
      0x3008012ec52852862ab77a74c03ff4f984f99158ea32bba301fd0413adbf2c605fa8f0f8152743145b45,
      0x5c8c0024ff377d1204188188c643f2e2e59a37a01fd37ff017f219efa047aa80ffc485a147c508d0af31,
      0x0f3312103fa79d12f2cdb17928e881820e545b25050cd3c3a6280014c1b846a8e1f59bfcf830807f3d95,
      0x0ebcb33df63ed92d0b850029837b865d1161728bf11ec0fe7af539b380b5bd3c7a7c0830f974ab9a1402,
      0xf6f08492f4740200509deee1afb65a1e13b8100653aad4fae467a97de6e07c7bb1be6f1b8352c8531403,
      0x988020e545b25050cd3c3a628000eb797511e576e1169a1e8007748e27c919fc442be9e8003a8bd47a95,
      0x70c562138dec5c8d0c0ee803cde67548511faf54207506bceb90c68b4a8b825d0772343efc38cab731bb,
      0x000000000000000000000000000000000ee51b14cbd386d4a0d5d84041cafa073d629471494ed241d6ef]
  | 8 => words [
      0xe9f860fdb930203fbaab7268ec418122f0b101f508ada8c03d7df5fe4b000fdd5e5a883ad7f152f03c40,
      0x1eaa041aeb426b7f616b6dcbdc802666255b6819bd1372bb56016faf9f76243bcef665fc700803eb79e2,
      0x9b930d55f49a7e6c7e02cff853233861ce10d22b400ea2f51ea57dbc2124bd1d007f4dffc05fc867be81,
      0xa26e576ac0200123de7bb6a9e7a53a4a00fff16e5bba43692fe4d71007d42efd05c16e5aae0839803f85,
      0x020c40c46321f97172cd1bd00fe0a87817068ee5ce115100af48988322d6779889967004ccc4ab6d0337,
      0x4cc548cecf017c015eabf6e7ac2eb6a354cb58098e3ae27bf16136d7ea32e03ba4713e48cfe2215f4f40,
      0xe5ee401001e2303896c907602f2ba07fdea004de958de64f2fbb0402ec526f283ac225ef2400209a7894,
      0x7b2ab9180049fe6efa240a939cfb9c42a9b5c3bde4003f82a1e05c1a3b97384544020d75a135bfb0b5b6,
      0x3a17e35300807f04f7f31370df88cd4cc4041c7194eecfc13bc2c9ca701d6f2ea23caedc22d343d000fe,
      0x3008012ec52852862ab77a74c03ff4f984f99158ea32bba301fd0413adbf2c605fa8f0f8152743145b45,
      0x5c8c0024ff377d1204188188c643f2e2e59a37a01fd37ff017f219efa047aa80ffc485a147c508d0af31,
      0x0f3312103fa435147b5d4ce688254c820e545b25050cd3c3a6280014c1b846a8e1f59bfcf830807f3d95,
      0x0ebcb33df63ed92d0b850029837b865d1161728bf11ec0fe7af539b380b5bd3c7a7c0830f974ab9a1402,
      0xf6f08492f4740200509deee1afb65a1e13b8100653aad4fae467a97de6e07c7bb1be6f1b8352c8531403,
      0x988020e545b25050cd3c3a628000eb797511e576e1169a1e8007748e27c919fc442be9e8003a8bd47a95,
      0x70c562138dec5c8d0c0ee803cde67548511faf542074af521b3daf3a61547dc10772343efc38cab731bb,
      0x000000000000000000000000000000000ee51b14cbd386d4a0d5d84041cafa073d629471494ed241d6ef]
  | _ => 0

private def border9 : ℕ → ℕ
  | 9 => words [
      0xe9f860fdb930203fbaab7268ec418122f0b101f508ada8c03d7df5fe4b000fdd5e5a883ad7f152f03c40,
      0x1eaa041aeb426b7f616b6dcbdc802666255b6819bd1372bb56016faf9f76243bcef665fc700803eb79e2,
      0x9b930d55f49a7e6c7e02ce194f9b0681c0eedc38400ea2f51ea57dbc2124bd1d007f4dffc05fc867be81,
      0xa26e576ac0200123de7bb6a9e7a53a4a00fff16e5bba43692fe4d71007d42efd05c16e5aae0839803f85,
      0x020c40c46321f97172cd1bd00fe0a87817068ee5ce115100af48988322d6779889967004ccc4ab6d0337,
      0x4cc548cecf017c015eabf6e7ac2eb6a354cb58099897f64aec4b024f5ed3e03ba4713e48cfe2215f4f40,
      0xe5ee401001e2303896c907602f2ba07fdea004de958de64f2fbb0402ec526f283ac225ef2400209a7894,
      0x7b2ab9180049fe6efa240a939cfb9c42a9b5c3bde4003f82a1e05c1a3b97384544020d75a135bfb0b5b6,
      0x3a17e35300807f04f7f31370df88cd4cc4041c278d94ec43330e4cedd01d6f2ea23caedc22d343d000fe,
      0x3008012ec52852862ab77a74c03ff4f984f99158ea32bba301fd0413adbf2c605fa8f0f8152743145b45,
      0x5c8c0024ff377d1204188188c643f2e2e59a37a01fd37ff017f219efa047aa80ffc485a147c508d0af31,
      0x0f3312103fa0ee6fce57188fbddaf7820e545b25050cd3c3a6280014c1b846a8e1f59bfcf830807f3d95,
      0x0ebcb33df63ed92d0b850029837b865d1161728bf11ec0fe7af539b380b5bd3c7a7c0830f974ab9a1402,
      0xf6f08492f4740200509deee1afb65a1e13b8100653aad4fae467a97de6e07c7bb1be6f1b8352c8531403,
      0x988020e545b25050cd3c3a628000eb797511e576e1169a1e8007748e27c919fc442be9e8003a8bd47a95,
      0x70c562138dec5c8d0c0ee803cde67548511faf5420745f4e42d8dad11ba36ae50772343efc38cab731bb,
      0x000000000000000000000000000000000ee51b14cbd386d4a0d5d84041cafa073d629471494ed241d6ef]
  | 10 => words [
      0xe9f860fdb930203fbaab7268ec418122f0b101f508ada8c03d7df5fe4b000fdd5e5a883ad7f152f03c40,
      0x1eaa041aeb426b7f616b6dcbdc802666255b6819bd1372bb56016faf9f76243bcef665fc700803eb79e2,
      0x9b930d55f49a7e6c7e02cd8730e9dcdf2f854b2f400ea2f51ea57dbc2124bd1d007f4dffc05fc867be81,
      0xa26e576ac0200123de7bb6a9e7a53a4a00fff16e5bba43692fe4d71007d42efd05c16e5aae0839803f85,
      0x020c40c46321f97172cd1bd00fe0a87817068ee5ce115100af48988322d6779889967004ccc4ab6d0337,
      0x4cc548cecf017c015eabf6e7ac2eb6a354cb5809a463686775e120e4d046e03ba4713e48cfe2215f4f40,
      0xe5ee401001e2303896c907602f2ba07fdea004de958de64f2fbb0402ec526f283ac225ef2400209a7894,
      0x7b2ab9180049fe6efa240a939cfb9c42a9b5c3bde4003f82a1e05c1a3b97384544020d75a135bfb0b5b6,
      0x3a17e35300807f04f7f31370df88cd4cc4041bb887437881b71e63a3301d6f2ea23caedc22d343d000fe,
      0x3008012ec52852862ab77a74c03ff4f984f99158ea32bba301fd0413adbf2c605fa8f0f8152743145b45,
      0x5c8c0024ff377d1204188188c643f2e2e59a37a01fd37ff017f219efa047aa80ffc485a147c508d0af31,
      0x0f3312103f9dc0ce79208865d46b4a820e545b25050cd3c3a6280014c1b846a8e1f59bfcf830807f3d95,
      0x0ebcb33df63ed92d0b850029837b865d1161728bf11ec0fe7af539b380b5bd3c7a7c0830f974ab9a1402,
      0xf6f08492f4740200509deee1afb65a1e13b8100653aad4fae467a97de6e07c7bb1be6f1b8352c8531403,
      0x988020e545b25050cd3c3a628000eb797511e576e1169a1e8007748e27c919fc442be9e8003a8bd47a95,
      0x70c562138dec5c8d0c0ee803cde67548511faf54207414d7a466b8959096cd590772343efc38cab731bb,
      0x000000000000000000000000000000000ee51b14cbd386d4a0d5d84041cafa073d629471494ed241d6ef]
  | 11 => words [
      0xe9f860fdb930203fbaab7268ec418122f0b101f508ada8c03d7df5fe4b000fdd5e5a883ad7f152f03c40,
      0x1eaa041aeb426b7f616b6dcbdc802666255b6819bd1372bb56016faf9f76243bcef665fc700803eb79e2,
      0x9b930d55f49a7e6c7e02cdd3001d63659b4152c2400ea2f51ea57dbc2124bd1d007f4dffc05fc867be81,
      0xa26e576ac0200123de7bb6a9e7a53a4a00fff16e5bba43692fe4d71007d42efd05c16e5aae0839803f85,
      0x020c40c46321f97172cd1bd00fe0a87817068ee5ce115100af48988322d6779889967004ccc4ab6d0337,
      0x4cc548cecf017c015eabf6e7ac2eb6a354cb5809b12319625e94cc38ea45e03ba4713e48cfe2215f4f40,
      0xe5ee401001e2303896c907602f2ba07fdea004de958de64f2fbb0402ec526f283ac225ef2400209a7894,
      0x7b2ab9180049fe6efa240a939cfb9c42a9b5c3bde4003f82a1e05c1a3b97384544020d75a135bfb0b5b6,
      0x3a17e35300807f04f7f31370df88cd4cc4041b30d6f7a49343b18764901d6f2ea23caedc22d343d000fe,
      0x3008012ec52852862ab77a74c03ff4f984f99158ea32bba301fd0413adbf2c605fa8f0f8152743145b45,
      0x5c8c0024ff377d1204188188c643f2e2e59a37a01fd37ff017f219efa047aa80ffc485a147c508d0af31,
      0x0f3312103f9aa3da091f1059d6380d820e545b25050cd3c3a6280014c1b846a8e1f59bfcf830807f3d95,
      0x0ebcb33df63ed92d0b850029837b865d1161728bf11ec0fe7af539b380b5bd3c7a7c0830f974ab9a1402,
      0xf6f08492f4740200509deee1afb65a1e13b8100653aad4fae467a97de6e07c7bb1be6f1b8352c8531403,
      0x988020e545b25050cd3c3a628000eb797511e576e1169a1e8007748e27c919fc442be9e8003a8bd47a95,
      0x70c562138dec5c8d0c0ee803cde67548511faf542073ce1481ebb7cdd74d28ad0772343efc38cab731bb,
      0x000000000000000000000000000000000ee51b14cbd386d4a0d5d84041cafa073d629471494ed241d6ef]
  | 12 => words [
      0xe9f860fdb930203fbaab7268ec418122f0b101f508ada8c03d7df5fe4b000fdd5e5a883ad7f152f03c40,
      0x1eaa041aeb426b7f616b6dcbdc802666255b6819bd1372bb56016faf9f76243bcef665fc700803eb79e2,
      0x9b930d55f49a7e6c7e02ce8dc6434200859026a3400ea2f51ea57dbc2124bd1d007f4dffc05fc867be81,
      0xa26e576ac0200123de7bb6a9e7a53a4a00fff16e5bba43692fe4d71007d42efd05c16e5aae0839803f85,
      0x020c40c46321f97172cd1bd00fe0a87817068ee5ce115100af48988322d6779889967004ccc4ab6d0337,
      0x4cc548cecf017c015eabf6e7ac2eb6a354cb5809be5ce9cc76d73dec588ae03ba4713e48cfe2215f4f40,
      0xe5ee401001e2303896c907602f2ba07fdea004de958de64f2fbb0402ec526f283ac225ef2400209a7894,
      0x7b2ab9180049fe6efa240a939cfb9c42a9b5c3bde4003f82a1e05c1a3b97384544020d75a135bfb0b5b6,
      0x3a17e35300807f04f7f31370df88cd4cc4041a9cd1aea08e548631abf01d6f2ea23caedc22d343d000fe,
      0x3008012ec52852862ab77a74c03ff4f984f99158ea32bba301fd0413adbf2c605fa8f0f8152743145b45,
      0x5c8c0024ff377d1204188188c643f2e2e59a37a01fd37ff017f219efa047aa80ffc485a147c508d0af31,
      0x0f3312103f978f3c0bb8245ccda308820e545b25050cd3c3a6280014c1b846a8e1f59bfcf830807f3d95,
      0x0ebcb33df63ed92d0b850029837b865d1161728bf11ec0fe7af539b380b5bd3c7a7c0830f974ab9a1402,
      0xf6f08492f4740200509deee1afb65a1e13b8100653aad4fae467a97de6e07c7bb1be6f1b8352c8531403,
      0x988020e545b25050cd3c3a628000eb797511e576e1169a1e8007748e27c919fc442be9e8003a8bd47a95,
      0x70c562138dec5c8d0c0ee803cde67548511faf542073892b1d6c47c006e500710772343efc38cab731bb,
      0x000000000000000000000000000000000ee51b14cbd386d4a0d5d84041cafa073d629471494ed241d6ef]
  | 13 => words [
      0xe9f860fdb930203fbaab7268ec418122f0b101f508ada8c03d7df5fe4b000fdd5e5a883ad7f152f03c40,
      0x1eaa041aeb426b7f616b6dcbdc802666255b6819bd1372bb56016faf9f76243bcef665fc700803eb79e2,
      0x9b930d55f49a7e6c7e02cf488c69209b6fdefa84400ea2f51ea57dbc2124bd1d007f4dffc05fc867be81,
      0xa26e576ac0200123de7bb6a9e7a53a4a00fff16e5bba43692fe4d71007d42efd05c16e5aae0839803f85,
      0x020c40c46321f97172cd1bd00fe0a87817068ee5ce115100af48988322d6779889967004ccc4ab6d0337,
      0x4cc548cecf017c015eabf6e7ac2eb6a354cb5809cb96ba368f19af9fc6cfe03ba4713e48cfe2215f4f40,
      0xe5ee401001e2303896c907602f2ba07fdea004de958de64f2fbb0402ec526f283ac225ef2400209a7894,
      0x7b2ab9180049fe6efa240a939cfb9c42a9b5c3bde4003f82a1e05c1a3b97384544020d75a135bfb0b5b6,
      0x3a17e35300807f04f7f31370df88cd4cc4041a08cc659c89655adbf3501d6f2ea23caedc22d343d000fe,
      0x3008012ec52852862ab77a74c03ff4f984f99158ea32bba301fd0413adbf2c605fa8f0f8152743145b45,
      0x5c8c0024ff377d1204188188c643f2e2e59a37a01fd37ff017f219efa047aa80ffc485a147c508d0af31,
      0x0f3312103f947a9e0e51385fc50e03820e545b25050cd3c3a6280014c1b846a8e1f59bfcf830807f3d95,
      0x0ebcb33df63ed92d0b850029837b865d1161728bf11ec0fe7af539b380b5bd3c7a7c0830f974ab9a1402,
      0xf6f08492f4740200509deee1afb65a1e13b8100653aad4fae467a97de6e07c7bb1be6f1b8352c8531403,
      0x988020e545b25050cd3c3a628000eb797511e576e1169a1e8007748e27c919fc442be9e8003a8bd47a95,
      0x70c562138dec5c8d0c0ee803cde67548511faf5420734441b8ecd7b2367cd8350772343efc38cab731bb,
      0x000000000000000000000000000000000ee51b14cbd386d4a0d5d84041cafa073d629471494ed241d6ef]
  | 14 => words [
      0xe9f860fdb930203fbaab7268ec418122f0b101f508ada8c03d7df5fe4b000fdd5e5a883ad7f152f03c40,
      0x1eaa041aeb426b7f616b6dcbdc802666255b6819bd1372bb56016faf9f76243bcef665fc700803eb79e2,
      0x9b930d55f49a7e6c7e02cf945b9ca721db9b0217400ea2f51ea57dbc2124bd1d007f4dffc05fc867be81,
      0xa26e576ac0200123de7bb6a9e7a53a4a00fff16e5bba43692fe4d71007d42efd05c16e5aae0839803f85,
      0x020c40c46321f97172cd1bd00fe0a87817068ee5ce115100af48988322d6779889967004ccc4ab6d0337,
      0x4cc548cecf017c015eabf6e7ac2eb6a354cb5809d8566b3177cd5af3e0cee03ba4713e48cfe2215f4f40,
      0xe5ee401001e2303896c907602f2ba07fdea004de958de64f2fbb0402ec526f283ac225ef2400209a7894,
      0x7b2ab9180049fe6efa240a939cfb9c42a9b5c3bde4003f82a1e05c1a3b97384544020d75a135bfb0b5b6,
      0x3a17e35300807f04f7f31370df88cd4cc40419811c19c89af1edffb4b01d6f2ea23caedc22d343d000fe,
      0x3008012ec52852862ab77a74c03ff4f984f99158ea32bba301fd0413adbf2c605fa8f0f8152743145b45,
      0x5c8c0024ff377d1204188188c643f2e2e59a37a01fd37ff017f219efa047aa80ffc485a147c508d0af31,
      0x0f3312103f915da99e4fc053c6dac6820e545b25050cd3c3a6280014c1b846a8e1f59bfcf830807f3d95,
      0x0ebcb33df63ed92d0b850029837b865d1161728bf11ec0fe7af539b380b5bd3c7a7c0830f974ab9a1402,
      0xf6f08492f4740200509deee1afb65a1e13b8100653aad4fae467a97de6e07c7bb1be6f1b8352c8531403,
      0x988020e545b25050cd3c3a628000eb797511e576e1169a1e8007748e27c919fc442be9e8003a8bd47a95,
      0x70c562138dec5c8d0c0ee803cde67548511faf542072fd7e9671d6ea7d3333890772343efc38cab731bb,
      0x000000000000000000000000000000000ee51b14cbd386d4a0d5d84041cafa073d629471494ed241d6ef]
  | _ => 0

private def border (k : ℕ) : Table := borderControls 93 <|
  if k < 9 then border0 k else
  border9 k

private def controls := assemble 1 border

private def facX0 : ℕ → ℕ
  | 0 => words [
      0x7fffd1ae65e0000ca70de800165176bdfffaeaea667fff3cc47460005af94ea80007ff8511fff794b28a,
      0x7ffc6c1c495fff68343f57ffd83dfbb200009331fe8000b81b41200026bf655800134bdede00096e989d,
      0x7ffeb0e2cadfff91f25ce800015ebb960003d90ebb7ffdba9b011fff50ca0887ff791573ba0005c68017,
      0x800ab06dd39ffebd7a7c0800281ee04600043267677fff6086f2a0009b056707ffec9b7d8e00055fb725,
      0x80009060e05fff894b22a8001ec8d31a0010a615b97fffc320d49fffa1470c68004afd575a0010f32b67,
      0x7ffb3953d75ffeaf201c37fed8a8f45dfff8570a0f7ffaa6a6ab5fff152d37d7fff167b655ffe4512a0b,
      0x7ffec662e85fffb48979580003462dea0002e9ba817ffdbafc345fff6138763800050521de000653ff4f,
      0x8000b4a6cf1fff772c99f7ffc1e9f6d1fffe9b75de7ffff549c6a00042b65148002bc913e1fffa801739,
      0x8002b924661fffa1e3e587fff60888b60003dff19a800009d3badffddc9fa487ffe38a441a000acfc29c,
      0x80033f7297e000eba33e880004ceafedfff7e8cf927ff68a717a600061626dd800047ad135ffffe447c2,
      0x7fff9d866e200024481127fffc870c9a000050dad58000fbbfbd1fffff21fff7fffa37a2f5fff7a65bfe,
      0x8000ca55ece000172ee94800074df305fffb5933d47fffcb9ed19ffd721540980016d45eddfff6a8a7b5,
      0x7ffec33a9b20000eaede58000243aec5ffff53c1687ffff8af28e000042aa067ffe3bb47b200013d41ee,
      0x80008516ac5ffffe9044e7fffb90b2ba0000101af17fffa81b6320000a805ac7ff5aaf604a0000271bbc,
      0x800025ce24e00013b7d677ffcf9b43ee0011e928de80015cfa33dffe7d7b9a67ffc188fa6a001a9a121d,
      0x800313e6c75fff924955e80083b1dac5fffa2c5a267ffcbfd3771ffff014f4b7ffb51e4d4dffdacca358,
      0x7ffbd20bb92000aeb08528000b7b21adfff731121c7ffc421cbd5fffdfd4ad97fffcbc05260004dbdf5d,
      0x80004997e81ffffaa60818002b3ba609fffa0c21707fff5f5ed4a0005fcb5127fff9bb5a4dffcc05ff2b,
      0x7fffbf82fe5fff6b5920b80034120d66000ec71d9780004bb67edfff7de9dae7ff697ad93200064e4726,
      0x800167cb285fff6987ce57fffa0d86ce000232bcb57fffc6b96d600005460358000f059a99ffff932c3e,
      0x7ffe38f55ea000138cdb08000a33157600023055058000855e41dfffb63190f7fffcc0d53dffd724d341,
      0x7ff5aad9ae20000226ae37ffec786ede0000fe933b800018bf1c5ffff4f46c17ffff82e14e00003ef3ae,
      0x7ffc226d0ca001a7ba9c3800087af261ffff651bab7fffd4b7729ffffc88c0f7fffa3f704e0000ad2f8c,
      0x7ffaefb665dffdabd0e388000254bc5e00013564b57ffd025f6fa0011f9aa8980014e42145ffe7e674c3,
      0x0000000000000000000000000000000000000000008007f8a9a45fffa0903e37ffcc3c6a29fffc3f4e22]
  | 1 => words [
      0x80095ab9ea9ffcb0460167fb2ae5ec4e01849b21358029cd9b79dfdcaddd0427fb80a96ec602f6116d31,
      0x8087c9516e6019b8bb606808dfbb0bb9ffc5855e6f7fd1204cdfdff7a2bcf607fbc03a74e1fc6eda512e,
      0x80405dd2daa00196365b58000c0ce111ffc2f1f1d5800cd40654a0033bd716680fafdb1e65fec17ef8d9,
      0x7eaff6c573a036982b7057f9a8b4baf5ff634abb4f801eeb14af1feea7d00c5801cce725d5ff4058bb5b,
      0x7ff4291148a00ecd787067fa20c25535fe872a6aca8006ab0cfc20044a52c447f9dfb187c9ffa9ff6ea0,
      0x8073c25347e00e689555b82a42c6781200e2101ec680cfa74ff06022544ac6d8016492188603b3852f75,
      0x8038c904bd60085d31ba57feccf9c2d9ff942053e380749b21af60089e39ff97ff4ddcaba1ffa0ee6347,
      0x7fd3be214a202c06a856a80ed3851d2200f449c9a3800eb973715fed83aad267f5aa60793201645804df,
      0x7f5205113a2014de09798804f36dc94dff2dda0fc17feb5c14b7605d4a115137ff833d9d5dfcec987cba,
      0x7ee05abf269fc4f0635e180106f919f20289acdcc9822adbbbcb9fea8de82447ffb638bc96001fd5fbca,
      0x801b75680a9ff3c6885b080065398736001fd93dff80361f76cf5ff94be7f2c7fe4e97a466027ae5447f,
      0x7fdc6543695ff8b2680aa7ff022f5662015164b74c8008912e3d20e9bca4ae67fc61fb8756030afbc1dd,
      0x8069daac1c5ffb2c388437ff67a63c7a003ae0afbb80033d9c629ffe12f3450805e2ebfd7dffc5cf93b6,
      0x7fde086d06e0019f38322800d0f84de60001a3a61380161a02c79ffc761a5e383ad01959f5fff1774758,
      0x8002ff9d8b1ff6a13dd1d8098b98b125fa6939f2737f98d5159f2086dbcb166816de05bfcdf5fd5d205d,
      0x7f4a93a1eae017c415b5d7e0408179820172f6575080c6b4d945200625d932c812846d13560dad1156aa,
      0x80671350ef5fceb0c218f7fd368969a602c22e87f580e7b1dc7c601412a36b38017b6bfaf5feab7fdbdd,
      0x7ffb5e46d8200290a24867f521b526320150715a3f8046a5cc02dfed8e04a7280018f7928e08d4c82775,
      0x7fe15a1b54e02adfeda907ee009b3839fc4e4a466380109018ace028a601b9082298630c49fea4a5033d,
      0x7fc6dfe87fa0309c2f65e801ac12f0d5ff3f2af8a380070a1cc8e001f44fb7980382c1c459ffa0189456,
      0x805e71019e1ffc76f0b417fe17d001b9ff6b0e2b9a7fed1ad276a015120ab6580088ac9e920e9b556df6,
      0x83ad03d0c61fff1e68c89806950a39cdffb20e5f6b7ff8482c986003bd694e38002fe405d5ffe15bba25,
      0x816b2aba141f60201c1a87fddb408f52002ce38094800972197ea000c6c65248016de5126dffc68479de,
      0x813921da11e0da9b86bd58002f44a48dff6bb4562a8096db64d09fa735ceeb97f9be75518e08654bc83f,
      0x0000000000000000000000000000000000000000007e0cf93535e0176071a7d80c6af030ea00d5648482]
  | 2 => words [
      0x7fdeb29f046016d12757a8177bde4b49f27ba2d12c7eb10c9e6d6187c242987837b8e28c41dd3721be9f,
      0x7d866adc521f510b3b2f67c95157c9ce011695c6dc810535a7e3a02678f58c28174851b5462995b8ed08,
      0x7f7566e8fd204afcf583e7fe9c598ab200d66a42f181214de825e0003a4f0e97d2bbe1f2ae06ca289e72,
      0x85a40dace01e5bfd6e0ce818a8ed1e760057724a527faaa26ea0dff43294d3f7fd1d3dc3f201c8198b32,
      0x7fb2bd159c5fbcb8abd3981509b9cdee078d23d1937ff04d6fcb9fff751623d80a30292315fe401fe617,
      0x7defc654509feb547884a6b76b37491df7e10c876d79f1c33df15f0adb954717ee291f8759ebf3d4953c,
      0x7e93a307a71fb5984d0ef80c76d26eae027c5870b87d0040fe8cdff601035c48046c7b40ca011d847b87,
      0x8122b4856f9e47f2d0af47a19341dc59f3b5600bb27f5567e0e460905d5bd15844e671ffe1f563a8647e,
      0x848e5aa6ebdf8dd6ca2ad7ce19b6cad6042726f5b88136abdde55eed5c5d35d831f17b577a18ade63627,
      0x89702b5d8161857130cc97dcc344d605e83e373cb871f89f68712055708ba997f61a647539fdc20d529a,
      0x7f1c27d110a081a75ce82803fb3f20d1fc559aa7c27b64d504c920732507f9c81e423d9d71eaa4cad09e,
      0x809cfd4b60a03b901231e800ab023e99f4e641e4b57ffbd0ff5a95e53ff2a578014146c481e1d5015bb2,
      0x7bae9800cba02cdf982f78057e9a8029fd95f8efe07fdb4dc9c1a01a76585407e13984fbae00b5214721,
      0x80e542b0801ff17c81dbd7fb9f70583dfff944524e7f6f080befa0245d3da3957897357fd200b2da340e,
      0x7f439aba54208237103017de9deaf2ee3434dca524839e36f7675a5386801a76fe6615ae0a73f7117a64,
      0x84977fc2ea5f55dcb9f3e8cdf944ef5df6cae1c62c7b2cb0eb129fdce4cf35b78a137d038565267c54b2,
      0x806a0030ed2189e35c6d2812501a91d9e4af39516b7a23dd39a85f0f8a476117f0e052f4960a2e741a37,
      0x7f609f01e71fd7e92d76c84941c318b9f8c9a8e6c57d722d8018e05936bef4880821538949dfc1a62bed,
      0x81fdc659391e7ea857f268966910d93e18534812647dcb3bad3c9e83cb1405e7202c8b12f6055b77777a,
      0x800fa32baf1e1e69124a07f221e655da0808bb4eaa803abe297c9fc5792aa577b4e3ae000606fcbd7bb5,
      0x7e10e5b422600ac25750780754b2ebd60489400c2a801db51bea9f4e56fce2a7ffbe0731195e5636b693,
      0x57896fe6d3600b058c6857bb1e28e50e02cfb142fd804942c1b51fd8df3487c7fdd2a30e0e01a8865c24,
      0x6ff422e42ea73e48ef87780e84aed8c9fe7bba767a7fd5e240479ffc4536d8e7f6b0a52592024d42aabe,
      0x78411b843c56550db5cc27f445e120560819ad613d7df3e980f9633d6e585f583858a25931a575955125,
      0x0000000000000000000000000000000000000000008ca3614ba15f6791aee567b2e6e1ebedfbfb3f2153]
  | 3 => words [
      0x7fbc0cb46edfe9de84a937f988caada21f7a9e094a81060013eb9b895018b1e74afdaeed266fdf59fff1,
      0x841f545fbee1e6838e615839a5423896047fe3dab87f382a772c600870923127e4930f2b917ba46eb589,
      0x803e32b0c45ed773af6d47ff1cac68b5fd8fb0b11f7e9a278e8920311d1030c81ca7e166f1f80a26a201,
      0x7b26ae7582a457e5d76b37f544a60b8a07ead09d118096609e2fa0bffaed9167f94b4d27b1ffcc3f8ed4,
      0x822a4734d120568e2a4607f220d1b42df0296482e87ff385c7569fdcad77f3581b2ca8d6de0789a0a6cd,
      0x807bd1a8351f6c60bccb9b643c5dfb5615b51cf89e8f7a0b60d7223e4fbb8fc836da4ee4262072c884a4,
      0x81f00f0bca20bbcde572a7def246ab09fcd1bb7e6d84eeb004afdf873a54d2d7f9baefb4c20196fb57d1,
      0x7e77e53d1ce4aa962d36f87fdc80ebde280ea6e78581add10f5f9ef50e9ac2d796c783ddca180247e470,
      0x7a6e590f2fa03b86ff21e853a32c5695fc6521bfd07d8ea774595f5a0f2b75479f1be884c9d2ad93a41e,
      0x73262f26f19e57549e0e68a05b8b27c239a787028c95e0b5a338a0cca7853528415b7aebce09bb9dbff7,
      0x81dacf6d57de86a3018f37dce1ce923a11216a3bfa8acb78f659de9f127759d7c6f149819a312dcb7acd,
      0x7fecf84f9ddf912b489d1808ed815b8e17a434f0217f364c90bc7e8327da61f851aa1d4c82506350c3d7,
      0x8c5b3ba1e65f934b37d4e7f20c6937d606df0ca680807081ed95dfa0e215465816311e969601a62cfea4,
      0x7eecaaab85601b7ebd8058017cb144d1ff961b95158091f97521df9a57c5069f977a839d0dfda805a687,
      0x83c33256099e2225622bb7b2769290f97fb422fdac778012926930ab5d9e5c7b15c07cca389336ac181c,
      0x79137d5ac921795db604871905b9f67a096e4da60e845fa556679fcc1f6e9b58704cae191bdd17c5e5d2,
      0x7f834b1bed9d296caaff27e6b982611e4a1601e9e48840a80812a2e03b2aa668250596347ded11dc4d6d,
      0x8421f4d36820a39310ab67a4b789884203d307800d83415996c45fb3876c9047f550a5134a0a232c5d9c,
      0x7c3550045863bb871d37a735aa261be9e587542a218a06e949726399764c92395ce58737ee0d7467d1e2,
      0x852269e9496502bf5577981cab7d6345e88e3dd8217dd8d5ba53a111ffb98398b15cafd3bdea13323d88,
      0x816ad0e734201b703ac5c8055b2d9bb9f73f283abb80661c021ce17a7ab03677f36693ec33e830182965,
      0xf977899fcb5fdacb0c8108c55727e061f92fc9f74e7f46b1ee7ba06f6afb39c806cd12292dfa089771eb,
      0xb14e57f31749355bf49777ee4899f2060360fc619c7fce2d3dfcdffd409aeb880999a18829f9940ead91,
      0x87b7fc60d67dca36c9f9b83c19a41141e23c64cf617b12c23dd09804aabe19277b9898481b0a4d89eb86,
      0x000000000000000000000000000000000000000000721cd33736a0acc662f5d8451e076d95fd7cdfac2a]
  | 4 => words [
      0x80e9bd7c889ff9f0794377c067d41449e58c268820827eef471a23e68ee60d68b648fc9e2984e0cc30bf,
      0x7c3ed0c7fa1dd3e47c329815e934ac19f33c80dc957f3ad79670dfd1baf6eb87f965ad27b68a575f1353,
      0x80c35bd9856167b8669ef805864683ca021c2fd15d7f570e2e36dfc970ace187ec3b893549fd90a85da9,
      0x795a1723ae9ba80ed91a67d3ce4c2e75f15241dcbb7f4821bd3ddf4897581ad80c9f8e6e2200a2490a68,
      0x7c241c1bbf9ff68757a157ffa9572b52116c677095800d12e9cd2019aec06327dde88c4435fde7c3f70c,
      0x834f67d26660f17169cae491dd94d501e97bc86ed370c847c38bddfabdf0e1a7d44e71a465f6ff9dab02,
      0x7fcfb78ec9df582f7539781ead7a324a0028ac89d17df73ed76560e1b4263788015117c781fbad3b640f,
      0x80382b5afa1be22f974227d684539861cc7b6d77257e7d4a935160971164fef826df0c6d69ed1c9bf182,
      0x7e2df850d0e0ac6b03b528190080fc4a017a0fb8827eff63e65cdf4d85223687b0191db39a10b159a468,
      0x77db6b06e3dee6067d71c7396f1d79f5d536993adb75823b48e91d47860765779c5de19961f33c8fcb4e,
      0x7eef1e7e60216ea9e3d62838274ea9d5e95af633c28080291dd321038dfdc327de481e4c25dae9e2db6a,
      0x7f14b1d3fbe02f09d53617fd179ed73df18beac66b816ac9f7ff8145af18267775914b6515ba246b4303,
      0x7428733509a0521478d9380bb68dea5df9823638437f8dcdca85e06e95c155381547950009fbe7dc37cd,
      0x7f887d8d9adff6fb2514a808f8508b8e010577bcb480876d8d31605e5b89c1006769780b46029c8dad60,
      0x7aeead3dbea23aefbc22f8dc58d5090a636713779c8633d551d50faccfb26404db672498ff7d0d06d054,
      0x827c7b3f2d1ed6e6a058a785fa978c7a072abfb90d84de0a085560ddcbf57ea870a24fddb816e0cad668,
      0x765feae025e113fc16098804abd9c355be89531a007ce4950267dc871a3d74f7dece945b420b074270dd,
      0x79b1191a635f2f813cc217e5fc05cd7e0adf43014a83e22c0aa5e00b1879bff7d50d2847f9efd412e09d,
      0x7e14d1f39b9cde584e90377ad46c3e75ee4f99a9ff7397b6320b9d56404710c75860f7d7ddd2e2a807d6,
      0x7754df461ddba62adf7967eff9680cee16ce89443a8379f22eb0de95a6b6c74802e85f10c6105dcfe3a7,
      0x814c2a9771dfbdeb872637eab2375a82047c9a67c47ff286cdb7df1872822ab816a627d408145abfb950,
      0x0676dc246f6029862a166742c27e3252052caf20bf809705d73cdf9688e571d7f906646eda06ee6f4425,
      0x4db24f05c7b7ce56d21f17f901c9e4bdfdbc98451980da49717d60104947ab9807fd955e3e05f539b539,
      0x867cba2336c1758139b647aef8391c022389eb2a548dda967aac663618e82028601da448c8fafde9b391,
      0x00000000000000000000000000000000000000000077dd6e68fd2056718412184f5f754cc2105fa31e05]
  | 5 => words [
      0x7f8119b983600df7b4bc482b5a5dba6205a83abd1880940c6d031f245c6d5e07d4d5a933262ff35dc014,
      0x822c780ae4e0f929813aa7e178ffe432012dd03b9b80ed9522e45ff00120bc480cc66c071dcf126ff103,
      0x7f3aee5f9d5f6544dcaf47fd1b36e259ffaf3a80ed80a939b7f4e00023a728f827fd22843e062dc2320c,
      0x86adca8e7521a77fadf5f823d9b0044a076b59934c803d4d24afdff5ef21d8d7fcf6b46995fe01943866,
      0x822784eceb1fedc7022617f927f98dc9f7bd088c4280090887312000f50aac88032be94cb5feae5bcc93,
      0x7d5ecd329b5f9c7f1f449953002b24aa084ee5950185b0816ea8a0acf73c151805a6b6fc59fb135f6b76,
      0x7f4b95f4fb2036967da357f669f3649601390e6e6e7f7bcc37d29f8abfc3f8b801acf656b6024fda9ee3,
      0x8021b4549121216dacfb480eac8086f21bf8140a9e80bd8d6aa19fd47f47e5c7fd941b2e8e03c16743ad,
      0x82d4c3d43bdf8641dd8b87c8bf7a48d5fde2a8dceb82349c362ce2582aca80a86100ab61ba03784b1f24,
      0x8b22e55e00213d4edf4b2849b6644c4e08dcfd687e827fed8c2b219b791316482ca0d2e44a052b591e02,
      0x8017e7dd0ddf899db2da27e70f20ccc2093c7d709179d1847ed95fe5f5b244b838d0c816de083df063ee,
      0x806cc8f7962004246e5657fa9340298601e83dd2e47f62452e5dea520ab9af4837f6264a9e138c424f73,
      0x83cd0a2a809fede28eb467fcc1e6512602070bd163802616fe609fd5fff087f7f199fbb50201d1af0640,
      0x80a6c831fedffbdc596427f9e7718ec1ff7b1db4f37f76b0a23a5fe2ef6530ba8885d714a9ff0889fbec,
      0x820b426c385f205ace70c79225386d6de8e4a777297eb2f744e9a5531103c769101f4a38f97bb0a2c2a4,
      0x7ff609f571a03c869236e895511fdc85f866cebf0c7b8992f5df9f85f6db73f793de17a6e2a6e597eb7f,
      0x87b90609f5a03406192e2801ba31bd2e1207fd9705811f253759e1c5c5e04d980e67c8d7f5fd0f9ff353,
      0x82d5c1231e2052fc895a182bc7102bf1f83f6a82617b7de6ffc35ff030aadfa82d0a8eb306211e5bb794,
      0x837e4f764ce0e390c6c428b29034a58613dce423f0849a1abb57608bc4a5105828753948321abd5b5040,
      0x837fd6ce666137432de6c8011abb77b5f8a10760777e73546a856093be2c76279f391627bdfe332cb189,
      0x7f1d08daaca01d152142f809589f384dffc79aefeb7f9ec36ebba01ea4ddfa27f62870cd9ea521497799,
      0xa88832fc07dff0a7a74b983cc39e96f1fed4ca15857fd91a12afa021287f2498025952a17dfd5fdcfbd1,
      0x910a2fd7dad7bcfa0b66780a433d5f5a0065e12b077f8128d3289ff6285f0267f7a9debbc1fe29847668,
      0x7970d74a556a6b55d31c1820b79ecf89f21d32455f79169f87f31e898008b147ec15b5d39e55371daf97,
      0x0000000000000000000000000000000000000000008982e1386d1f93c596db97b7bb7af4f5f61918f36d]
  | _ => 0

private def facX6 : ℕ → ℕ
  | 6 => words [
      0x800a911f659ffb954a0517fd49070b960018e2c2b27f07c65285e0017deed907fe8a994b7dfaa262ce17,
      0x7f82abc6ecdfde1f9d00680746b0f56a01c318323f7fbca32013a00830181fa800ca6ca4f2052660c37c,
      0x804373a43220173a488918001c1412f1ffe494e17b800d8d1761a005230a0697ef0ba1debdfe8bf6863d,
      0x7e75a97b4edfc881b7bb07f88e3939bdfedad6797880195fbd5d601a5e4c8db7febfd0311e007cf721d3,
      0x7f9a72bfaee004844bd0580350b50136016d1620e67ffb3cde5adffdbceaf05802457a1faa00705b0380,
      0x80723f38d4600b328fe297d456b883ddfee011b39e7f44b2747bdfeb153f0f2801d30594d602046670f4,
      0x802bc7fa029ffb3d5e3c5800ffa67401ffbcb4e0e1803517c3166011a1dc5067ff8df6dc4dffad005811,
      0x7ffe86de835fedb62fc337fb4ad69fedfb6b8672d47fdc5402276007a9f01b1800349ae8060024c76910,
      0x7f8fae1cf2600fe52c78c809f811d22a008a3bb1087f91c6d0fadf7651f2fdd7f2f70ec985fef25e8535,
      0x7e1f5067fcdfcfe2a3e9f7f90eb10179ffb93271117fa020b9339fc8f38bd577fae53f98c5ff7586812d,
      0x8003fa0906200a580a38b802c21e8589ff03eb6d7e8144bf54161ffa9a574b57f59f418f71ffc671ca7e,
      0x7ff7df0ba55ffdc48f60780159648b020013fb595d80103c151e1f0dd9ed0267facdec12ddfe96ddb706,
      0x7faa609a22a000bdad73b8003f23169dffd49798137ffc932f6ce0044c86ef580179e1253dffd1ba624e,
      0x7fe59783d820014436431800c6365342000ee078918014fba77e20026d9c1cf7c5046605d20018f6c09b,
      0x7fca06a2286017a56d05380c4789037a011f11e15e800bf0edc99f8708716397e7055e3b5a0c835df1a6,
      0x7ffbe26f05e001bc02d4c7e937224f9e0128b0444680a53edd9e600ddb438cd81019b130a5f07d652955,
      0x7ef693acc2dfef2a3a8e67ffebe2a575fed9496a4d7fb08059945fb93aaee017fdaf252732006ebb492b,
      0x7fabf5add8dff78c6f4717f93743438a0108cc568580c556efbee004e3f9d0b7f7fc7aa301f89980e9ea,
      0x7f5b6ae5dedfee36c4b047e221ea4c01fcfd979eb37f914e9a201ffc005e60e7f9d26ac585fc5c7a40f8,
      0x7facf942219fe9a0007918004c3732aa00a5212b4a802be72ac89ff043fa0df813fe266079ffb38416be,
      0x80172bae5d9ffd2295f7c7ff28bd8439ffe9b828d18016bb1c24a0013b5bc0280102f37559f0dd7c766a,
      0x7c504d7d22200189c48187faa73a3a9e000df1f4f180027cbad3dffd2b7d1087ffc99fa31a0044560d7e,
      0x7e6e9c196620c7b20ed577fe5dff82b5fffebffbbc80104da0bd20014a3c88e80142e59e72002777ae77,
      0x80f96704de5f0835c58c97fc9de8d8f601758fb55880c7190222201358da58b800b15fc385f86ba4aa1f,
      0x0000000000000000000000000000000000000000007e8e0af95ee0108dbc05e80a7a913ff2014b25063f]
  | 7 => words [
      0x80000f6571600020b0a9d7ffe9a31ed9fffdf712fe800a29ee5a6000504775b80026b0caf600129568f2,
      0x80038f1521a00088e8b087ffc9dcc4a5ffed20e7c980022715eb1fffd2021067ffdc1c02f5ffec530edd,
      0x7ffd13142f1fff6ea6bbf800028dbf8600016442b47ffdf6a00a1fffe3aa5a9800a4cfc626000848ab58,
      0x800d820cfa20013d57fd7800300a698e0003848ea87ffe2e72cb1ffefc334ad8001395fd05fffdd7dce0,
      0x80039b94a0dffff1a9b537ffd118cb49fff3c998d5800047141ba0001e29d377ffd2cc546dfffcda2aaa,
      0x7ffb75226e9fffca8390e80142503af600055bad918004d9831ae0005e7f25f7ffdfcab16dffedbafdbe,
      0x7ffdc453dbe0000824c627fffdf2f6b60002ce59507ffcf40372dfff6cdb76e800060b92d200027cc3fd,
      0x7fffeb66a32000129294380021bb25a20016fc5c2f8000e767c85fffcce83787fffddf5c2dfffd26a856,
      0x8001ae8bda1fffc8ac53e7ffd480dfc1fffccf130f8001f792dd6002ba26b038002003363e0004d1b8ea,
      0x8007ef05952000bbd8ae280013196825ffff311e17800211d1d8a000cf9201080010acf17a00019cb509,
      0x7fffe52dfb1fffe4c72267fff713620a00033076387ffa1affe4200028b6afb8002e9e8d49fffe430ebe,
      0x7ffff57b68a0000cc46d87fff9982665ffff19d1507fffd090bfe002af334c78000cea264a0002dc3572,
      0x8000e9010aa00000bb0d97ffff33d89a00006100778000099870dffff2189b97fffc3cdb3e000083c7c0,
      0x8000696303dffff597c937fffe3b0e89ffffcb11427fffa8bc549ffff9d4324800a6033c45ffffb205d8,
      0x8000a4e0189fffb2f84d17ffda00f36dffffd4ea67800017be6ba00149e982580046a48ce1ffdb4844c8,
      0x7ffffba9d3dfffd4bf4ce800572faee5fffb25e1437ffd9361311fffd70276a7ffbf64187a002c93b6af,
      0x800323ede4e0004d713627fffecba26600014b04e18002211848a00154695c68000c1e13b1fffd7edf9d,
      0x800124850b200018e9a9380019d154c5fffc3909867ffca443925fffe3f69c2800249e584200251afd94,
      0x8002d9f42de0002ada1658007cc04a2e000bac760e80012e1ae0dffff07193f80022da88f6000e26d4db,
      0x8000cc4b6460002c9d8367fffdf9cc29fffe4612c17fff722b22a000328cc677ffa36a84160002699027,
      0x7fffc75780e00007ce36f80001edace20000889de67fff914f93dffff1cf1937fffd1219e6002af3c5d1,
      0x800a5fc655dffffb401fd8000ea1c66dffffff30d37ffffbffbfe000076e65a8000095a171ffff2b8a99,
      0x80047247ec5ffdb9936ba800068557edffffed92017fffc4fd4b5ffffb447ca7fffb0e3c05ffff99dfcb,
      0x7ffc3b67b0e002c74f80b8000a5fab31fffb4e5e4c7ffd8ccf985ffff4edb57800014663260014d497d8,
      0x0000000000000000000000000000000000000000008005a001c19fffbf97d387ffd804fed5fffb44f162]
  | _ => 0

private def facX (k : ℕ) : Table := rectangle 42 14 <|
  if k < 6 then facX0 k else
  facX6 k

private def facY0 : ℕ → ℕ
  | 0 => words [
      0xff030af4b00029341012001eccadf73ffbbe42aec7ffc4ba7fcb0016296ef820014bbb3fbbff8ef6b3cf,
      0xf136500ffe924fff79ffc9fdda99c000e56d8f48004c9cdf6100070a0dc22001b590e75c0085f1b9ac7f,
      0x90076fff3ae4c7020000cf01724001e173dba7ff884d5c2cffec76ac36dff7c7373f7c004b6c5f647fee,
      0xf20ffd7db944fa00436130ed400424da8f47ffd5a4c7a1001678bd15dffee3d50a2c002e2789e07ff9be,
      0x0fff45f7c0920023b65f2ac006e95b99c7fff0236d96fff6eb17fb200431a0e1f400671f9221802b76a7,
      0xfe1b11b299fef251893b40004e0c3427fe6e892684ffe2521bae5fff9035acd3ff38dd100e8005465bac,
      0xc01b5c4dfff559c36b4001e8e4fbb7ff50ec374affede2b8fa2000581b02240027b3aaaa7fed7d4e896f,
      0xbdb0f9ffa5e4cadd3ffe2b9bf807fff37e36ad000cbdbc492003e06b2e93ffbcc03f7a7ffbee9d879000,
      0x6859ffe9f81e82c002a72c8818000ad7cf9cffa9a405289ffec61321e40089ea37558004295651effe36,
      0x9e00014bd6ec3ff95304c907fca5da7bc5001163d92020004508d9d3fffc042e2680100d1730cffef51b,
      0xfffc184ddf3ffffb0cf6580005d6f3270001e118f0a0001d5dc78bff9342244480171694a13002bd3e33,
      0x08580f3b3ffc6102d7f7ffef9dd250ff708f6b292001c373b473ff82435b437ffda616f1f0007a8a8cc9,
      0xe4aeca3fff6ba8eb27fffc24e8d30000fb3af79ffd94475b84000d13c73b8003a3d36c50004f6fdb7600,
      0x124ebffffc2c99d7ffdf45f16100022dfea89fede9323b7c00022bfd4f7ff79e465e300032b5faf60002,
      0x3ac00ecdca4468008a650898ffac1e9d831ff909a2008c017fa89cf8800327fa66efffebfd9ac1fffb45,
      0xbffb8d8b32d7fed27d4a7cfffbfcdb0b5ff90bf2e92bfded756b2880005ff589500051088a51ffbeaf37,
      0xf8ca5a6fa7fea139f2ccfff590f4949fff924c51d4003c6371368011815fa8affed52d375a00be50ce70,
      0xd3760467ffad70d7b1000fb8281a1fffb15a2bf3fdf9d945837fef35e4c73002259a32f20010d0e597bf,
      0xf8c058000501048cffe53ab5cf5ff2a10a9d440046b0769a80012833290fffeaa2318a004068f429bffb,
      0x05e7ffef4714d6ffffefd474e0000dce0afc0005ca3c038000afc16aaffe2b9d626e005c6467eec00afc,
      0xf80026c26686fff176a3315fffbe9f3a7bfdc264f3ea8006f7e65d0ffe09814ab9fff6b3c159c001e306,
      0x000a28beb6fffda43b275ffff1c42964000415bd5e7ff65482f15000327f0686000d4dd963c001aa2cbb,
      0xf0c5ae70ffff622ebb9fff7785e7ec0009276e807fb7a4697eb00008190f35ffdebbfc134000cf48c178,
      0x85f94f003ac42be0e0021a7196dbfeb2024f667fe47e077d7005f9579ac2000caa641abfff852d40f7ff,
      0x693affee73f44cdffb484792abffd57cdf3d7fe26315150ff7b816480200018099b3c0013d549d07fefe,
      0x00000000000000000000000000000000000000000000000000000000000000000000000000000802edf5]
  | 1 => words [
      0x0c13ac702ffd211981ddfe54dbe179c05a3608bb880468c73a90fdbe9ac368dfd8afe44e9c0c32892d4d,
      0x439596f012cfb74e32035b4b0c343ff2aaca8c07fb6e3a7834ffa0d15dd4dfe6ebe33723f17141926d80,
      0x589a0ffc3590f6ea001353a52e3ff8624b6457fd6b1e26a9000a3892f2a0418fb43dd3fc0a741cb080af,
      0x12b0290de3d11dfda807eca4bfe8df8c5ba8012094c482ff8e1ad8a3e005c49420fbfe7e805454803416,
      0xf0070cff29d1feb9974980bfcb03ccbf5800542bc03d00134699e99feec015c6bbffb99f4a767e5933af,
      0x0a73151cc60fbf118ef5401611f16ad81599aeccdf018593ff88200dcd85668c09078353317fe32be5e2,
      0x65aae20a00040f80c3bfee3c0c06b80889380681005403cb6edffc14064c23ff06db80728095f6600150,
      0x6477f605c64df4c040433f1ad3e801f3a13e42ff04ad58b89fbf2b1b61d404a0ae48e780329884cf4ffd,
      0xca7a027b61e3b5bfdb04e183f7fcd96afb43036a2ab31c9fe5be14720bf546a65ac47fb9e83f24302a03,
      0xfa011768de08c09692bd6f9835eaf43606ff16935c89a002aa531e6c00ac847f817ee9ad8f3d700f7089,
      0x00027fb729400ec55347f80b664e3f12ff71fd3b961feb7f6893bc08d52d70157df6ad4d444fd0ec2888,
      0xc689d0ce404a18aa8dc80087d112c30ea7024cc81ff20c0bde5c0b9372161f802fa229252ff405f3e256,
      0x5f8952400e7a5542e800641f2d04ffddfc93cae021ce0798fbff6fdfe0987fd2e5197a2ff9906dd6e5ff,
      0xe45d40008d9acaa80233a43028ffca0568f7e1d6ae325443ffc2488b0a80ce0a2465cffb886cd6a1ffbe,
      0xc23eb4ce4a4bf7f45d96989d0857025e8e60b953d80b63d6e16b758f7fc91553125001b866755e00451b,
      0x40496f5d88e81346251ef10050130813a074b9414e8c3787ceb3678014b16c776ff568638d1a03130415,
      0xa732daddc816b83c4a970157a66295e00bb71556c3fb7ffcf8877ee5668f975012ea984d85f38575446f,
      0xfd1612880880d84d64ff355e6b569ffc2924dbcc15c50589b4803a0ca30c8fd560e606bdfee63fa2dc40,
      0xc8712804608d719d025abfe74fe0d73477675bfc4f490f6d800a5a1e26f003106a33b9fba30dc222c03d,
      0x7a380017455c23003b0bcdefa02e821552cbfddb2ffbae7faa3241d6b026b5b2d52df7dccae3753f439e,
      0xe7fed3e6d7a1012949a6cd20021f2a78c43a9a825f837fc9248cf0702e3290de7600bb4d8af23fd08e8c,
      0xff1a046f9f003a5ed02e20018ae7041bff75631f97808749e70d0ffdd7f1fefdff626b846dbfe061e088,
      0xd33016f10008e41652a0091292e9b3ff21fa7b06875ab879e9cfff0f18757e033567ca0a3fee140ec277,
      0x26763cfade6b76039fd284305614214038393682e0e727cf2f5bb6a96951ff230be5f9c00a019dae7800,
      0x4dc90127f24e0f604d2c24d3d402620ee6eb81e9fc6fc970ddd66d704200521caa2a3fd5f6497b780c21,
      0x000000000000000000000000000000000000000000000000000000000000000000000000000007cebd83]
  | 2 => words [
      0xfc4e682b1007a761ccca02ecf62d0fbe82e51a3b77f199ad900d0c4af0320260ead8713573b801c875af,
      0x9be218afaf30c983c9f72543f376c008f3ea86f80aad333d09008d6a04dfa03bc4bcf174555b1468da7f,
      0xaa47f02a126d8b81ffde586da6401bc94569780c8932305cffa3a2dee99fb1706d501c0a092232117e41,
      0x56af4aad9ad44e046ba7c408bfe88a2a0877fdfe3a54c8fed3fb1aaba00567d5566c0194ff142c7fc32e,
      0x6fedba4fc6460286e0921bc09f40a91f77ffc7d44b6b0053dab340dff2f8eef41bfac76b562383b7da87,
      0x05dadbbf4db8196a78083f6fdc7c1327a3ad8fa640f9d98b636e5fb7b40de1b3e5630e7d8e7fe5c0636c,
      0x57235946008e75d4ae403cefd91177e18a2c13470089227e88200ca193d06c0074e952a07ee828ce9e70,
      0x07fad1ef750fedb8be6a23aef487f63abe2b8d039397d088a0c84020b3ebedc6372aac7f7b856ffd300a,
      0xe879f5c55332d0c04c4bd4fc081127dbd5c0fe4a4a30d620bedf5e3c8c2809048c1780cddcf175cf2e45,
      0x5df4bcd08a56bd4eb32abf075b8883130b004c293d191fbfe3ee5cb3fa6f3fb436832c636eafafdf6eaf,
      0x01f4a176ccbf694f324737b8408e1fbb03bca948f6606eb534cf1bda7dab583f871d16dbc65084089ab1,
      0x87caa0fbbed19f89f4f8021db69c3aaee75fcb249fc705e53eebc701a144e17f40f20da9303fcda1f0a2,
      0xbf5dbf3fb43efc3c37fdca25caa700e68941a8dfb8239d98d4000f2b181c803f10eef750182bad589dff,
      0xcf3cc001027375e7f9f22c8b41011690d48fd5e17f2d34dc017ab59b007bc988e2db10145643822e0133,
      0x55c5f09dc3e4d8334b152acad316179b041bedb22c0634eda1584c3980a0a03df9eff9454f9925ff81ee,
      0xbf3a0a0536f7ce7502e3c4ffacb7fdc41ecb2c3643fac60c3499867efe677648d048479bc6d1ff704ccb,
      0xc0226f3137bd7e9711e8f878224f201fc90c113ed41043bd0a128357934a9ecfb808f65c6a22ce8f1720,
      0xe5eefa37e0fd487d25019cdee86aa01e27659e1be4bdbcbb3580cd3513ec909f128f1f420341b6c66ebc,
      0x693ec7d2e9518edcf53c1164e09d6fd30f3b3400fedb5bd87efe7129966fe8717fb5860cd92017e9bf7c,
      0x525807aaf77376fda4c596f3dedb6450911c0ee2b0cbe881c9ea246bef512166df861c3c76b294c20f34,
      0xa7ff0daebb6efb434a398e2008734df512bba0c1f8037f194d35e0ef1c9b85c361fd13abe4be40fd810e,
      0x043805a6b6fecef1907c9ff718a1479403a64d2f627edf7c2d440fffed3c619a0090227c5b4076610af4,
      0x39907b28fff4e4efec1fe71df943e40470ce945957860882a69005da3f3b49ef2e17a607c05155d7b1f8,
      0x29fb69179c143be660c8de45579b4cb292b97f6fc09987ea33b6135be8ae028a436a953fd5cb043ef7ff,
      0xd3fafcc1102f049f3a39c180bbfce2968f377ae6ce38144b198d8093d9fbfcca228a411ff40bf027fe38,
      0x00000000000000000000000000000000000000000000000000000000000000000000000000000888acd7]
  | 3 => words [
      0xaa273291affde58e30a603fe5e6e5a420cb4685a87f64fcc0eb6ec5d0a5e35de562d1d851c85773922bd,
      0x6051945091f33243a201f7d9690b409c1d4ed097fe6d8c084900a22477915fe85f936efb65de6d3ec47f,
      0x57fd6fa68d31bea9ff84f7252abfd3121733e7fe20f1711b01098ba23a601a0fd7bf63fb621d9c7a8206,
      0x58b1268047e04601882f742e40cbc8953dd80415abc7c7030c0bef221fe3b403befbff910cb78c7fd824,
      0x5006b57f85c1ffc1bbec533f160b01c547ff42d53c7cff32dc885b605e5db4623c0833a6edff802ccbcf,
      0xcb8e6f0cf273f5cd44b6c11b0cabb5488f6aa7e5d308dca2654ba071332e01cc1212d9b407811376a7a5,
      0x556a2bb5fedad6ca0a3fd13193a03818fc0a628afceb3d46785ff5e48e0134033af8146b7f8365a9826f,
      0x2e8ab60ab27692d643229bd932380dc7c21ab4fc7b2abe7c5f67c9c9782418666742a87fe67cbbdfcff2,
      0xce8604d94af61f3fe2f88317f7f7bec9ff5efd28c38f5a1fd4fc4df663dc5dc08cbf7f8b211cad31426c,
      0x2e19ec945a1543998f839e888a086a1a2f07f1f5c08060bd4029a0140d09fbe1c97efbfebec28feeac07,
      0xf97b84af03416c8d13686837c7db8c82fa629a920c1fd3f301fd64311f662d8a7e520f2d89afecc8decf,
      0x15870803c15a84dfd3e7f5af5d6c578bf7ab2fdea103bd4a1f9c55efd4810b80d30a1d9bef95b087fbe1,
      0x897a73407b1c1c7de803e0b5af74fe2c7e29085ffab80e4d74036aaac53d805925a252cfe98e40065601,
      0xccf2bff3a09a0e880037df17a4fe42b0c87fb15b8bffec8bfd2bbd460586e7ceffd16fe4a95098a1fe43,
      0x01b7dc207b6067bd457efddb4b68edeead671f13592cb255b76df0d87fd34faa99f00670421d11ff49f4,
      0xc015efddf157fcb096969afd8a273968dffcc16ee91e2830a69af4828a9dd1eaaf6a67bf7931ea11f44a,
      0xffe46522982e73e66a3b0dffd87122204d9ef46cabef8d6bccf97d78b1dee390600a0a2ee5f9018dc435,
      0x5c28b918001e87ac9cff78d95d05e019a9abaa6c02e8205701822779bbf64f71303b8ad9fe09af36f2c4,
      0xb0578867b4acf2770e5cd991d62226d46dadcc2111dcc12582fc4c1c7b3035341d2275fb8b7f60c93fb9,
      0x2217e61947833705b3852a0ca0e995845763e9445e40897f3cac1db190f991ed8fb9f9b020432d3fb4f7,
      0xd8032c0b5ae9056e1b6c52dfd6c9cb6e4e2fdda28c6884117950ba7156b0bf32b20330c9b8523e591761,
      0xf9fe9635df01efbd65c5200fc5b8b063f8a062b2127fed1f67cad00e0c520ca602169d757a3f881fe8da,
      0x2e63b232ffd44b8f132001a6f6f58bf8edc3f402c56e1093180ff4c262f2ae1b9783a0153f92579a5f67,
      0xcd967adf88d58f169efadf55ef1d2d52dc0fb69c78ef322bc9577be89e49ff40960b2e403378134c87fb,
      0xfc6f00b81b76525ff0be7a4ae3f51eaf1c108044ca50df789eb4bec20a0a267ef14cbdabb1f70137a7c0,
      0x000000000000000000000000000000000000000000000000000000000000000000000000000007e7c6e1]
  | 4 => words [
      0x68fd9da76ffd4fb98041f77c4d183bbf028f3e5a880c1cc75883090aeeef8f60e000c470aba7c556eeff,
      0x20a60def95ad85c69e0477d50c76bf89511d3b27f903921cd6ffe9eb6e521fde097aaa645dd62e41ec80,
      0xa4c7d03fdd86b272009edbcc6d4014fb02cf37f7561e689eff72d1921d1fc666ac5d9bfa5bbd209d7e87,
      0xfa0f4ba83e91c1fa02cf9752bf39dae7a927fc2aef4c82ff28031c4be013b0bb1ce40237853ef6807d02,
      0x3006b46e993a00d3814950c0b6670af237ffebb68987003f15b3f29fda31e75443fee4bcd8147bf511fa,
      0x309915540db6a51001cc3f3af3d266e7a83d9f6e26fb0e77322f1fde4b3280a404c26c6a667eb7e0c585,
      0xe0ffb482003587646cbffceb095ee80179e1833502fe73b3a39fff1701ff43fc45a62804818a26dec510,
      0x931879fd78f34c02bd547747a047f702d03b1b0145a0aca3e01828314e0bf59547a42180c1a8222fb011,
      0x553a07ac7b377c401fc19aeee7ec8167f2f6f743c051a85f05d680c2c4021d1978307ff084afe4af5e6a,
      0x45ee5afa07c13e8c015b5617d57d1cf166f6049945641f63f9b8ffb3f67009b0c97e3ff41aef502d5089,
      0x057541b69c3ef32be5ba582eae6f6aab01d333adc11f8062a55c93eb23dabd5f7937658df4cf9891efa7,
      0x780363b6bf9545b9a9c808d5ff7a80adc11c4e2adf2f44fab11bd5199bcb8d7fc808b414303c3a77596a,
      0x604509bfbc342ad767fdb659a1ef0139f3e478602dce4953fbfcc1d653237f92723755d002e79c037e00,
      0xf8c2c00d7407670805a780bf4f00f116058a15de8ba2d36401d58ff9577c215aed04700b6f8c301e00d4,
      0x9d4385e26b59c81aa6c1d36ad4ee1ebc5d9bc6b9d4d3850355d8dd957f99054bc5efff744302b60140f8,
      0xc09e0aefdc48313a1c591b031d7d84876123bbde19b2b60bee6f947e1f694d7730674bb8c36e174cd078,
      0x7d5fd02197f2c0243e62f4d09eb01ddfd02591b72c060ef74c8a805ad872038fd675742a79e7d721e1b7,
      0x913518282cd4715c7900302514785f8f97d9a48bdf46707d4f7a8dca0391500975ddf851ffdba0eff4bd,
      0xbfedc7b97574792afa3bfd34289f555173fa4bd6905482bc7d88c998bf4fd9b903a78df9509c7c8d40b8,
      0xfdf815c53734e0fbcbd709b620b3baa53b8407a8e826457e09c82d2fef84e8ced255e4ba119967be60e4,
      0xe8026ab4a508fe5313d66da0234cb98c12b70360732f7cbc77e0714f5516c8c4d1ff310f0395c0efb2ac,
      0x02ca0625f0feeeb9c0b51ff6a271400c04eff6707580b593fe556ff2e56b0b01fddc07de6a401af700df,
      0x407b69eb003d2ab782a01614d0e29403d27cab6e577a4a310810074ad979adf087fc7ae4c02e584b83e8,
      0xaaa59d0e276e4e83e067f4fcc6d353c5c43db66f169fc09a340cc5909ba1fe6ad9b81cbfed9de5371806,
      0x9a6d022a715047a0c7133481140f65822d5484659d90caaad972103b75f87ece82edc19b3be3bcb85d91,
      0x0000000000000000000000000000000000000000000000000000000000000000000000000000079d42d8]
  | 5 => words [
      0xe7f2faa3b0025d4bbb8601f6a51b05c013e75054d80b902e06beff3bd7a0a95ff0596c3fa41352ac2c11,
      0xb2538f701bd483e795fdb974d255bfdac97072f8048234d580ffb31ea913600671559cbbed3dca10877f,
      0x36344fef328e7029ffe1bda6834000c7a35c2801347ed9d4ffe9b66c13203ffeb1162403b0679f9f8097,
      0xf0d028fa0ae8ee028cecf4e8c03cc5d0e487ff5258fe0cff454796876001652cd253fe9bbdf3997fb934,
      0xeffc72e73c21ff2c3f7b1cbfca4b7a16c8003ec0060b00075a36805ffdc4fe5a8bff589f4d5581d1b68a,
      0xf4d460e096105446e9cfc03108ef2e38136a11936f0107275aa3dffa9815e593fb18a2299d806dc4d98c,
      0xb425a4de00156784c7c007c6811e77fbb95f2d80ff31fd73ab6001a4d74e4c00fc7b75db7f7760fca04f,
      0x35070e01478ed68f40d91f0868180301929688ffb07093b9dfff4288aa14008872030e7fb0f70d358ff9,
      0x80edfc48b43b423fea5a3bf0e80a0744675d05c4c4b2f5205b55880e9402bbb1910f80063db3153016b5,
      0x4e036fd2550cc022fbc53dc808b87528c102e03797bfe024cd6e2aac020ee1666780b3a565028ff27069,
      0xfebe6a67f9c03a5c1821c7e34bdd64c10016d53ff0e03cc5bd66a40213e4119b82df3c21ed70268da9bc,
      0x8b29d56e4002ec1b38b7fe1180b3b30f1254b68c2029e3e1d5ec066390c20f7ffdcc52b5cff56a097755,
      0x9991dd400b8ef5bba80069911690ffbf74670f1ff4875fe3cc00b2b63d028015dd3820d0014297565dff,
      0x7d933ffcba89f2b7fdee59447affd7857c9a21d7c1b5b573ffa146c42a80adf0da548ffeca3b7149ffe1,
      0xa5bf9864ab1c57fd6e0a188107a804ab52e0c6fd90dc8bceeea5e4ce80296ea4726fff6ef3cbc5ffa20f,
      0xbfc59be375e7ef13ef7dd4ff34a9c01e9f98baa925d43d5c7adac680660c3e47cfea103b6489fa5b7e6f,
      0x5aae882d2805b91d376b035c438485200da8643cdbfebb528bde800636fc4ab00284881b4a092c2ddf43,
      0x14873bd7ed5ed5d50cffd15a2d2fa02f54289e9c140150a17881c7bdd441500aeea4be520015856fb640,
      0x067c980db9001ccf008736a9ad60239e2931bc0c0eaa8df98095a7ce06d0080c98159202b746944d3fc8,
      0x0747fafb6b330900e98aa275df8ef0faf81c0036b070f280f252e44730132bd4c2660b7431d1ce409a9a,
      0x77fe159b1cbd000c0365bb9ff8492011bc3c49ce9c1780a78a8c8bf01966eae411fff3aa28403fd5dfdc,
      0xff9f9364e9002ec356eae001b50a57a3fefd159dc27fd27f14485002ccd4642e006f117a7040023282ae,
      0x422ab9ccffee835aae5ff7e9dfd27bff5b97e9dc875f00d459affe88c526aa02b735cf6c3ffad8756567,
      0xbc1200fe53966d2cdff5f6f487541ea7e5378d831e56f7e38f3bffa22ede00a47f6e0bc0014e666e07fe,
      0x1e62ff2bfb21569fbb9708fb43fb9bccc3ec7e6cd7564c70f52b3b7d86019897e6da3fa9013c7a97e945,
      0x00000000000000000000000000000000000000000000000000000000000000000000000000000825159b]
  | _ => 0

private def facY6 : ℕ → ℕ
  | 6 => words [
      0x006663ac4fffb7d118720003f98669400140fdee27fd91aff3acfff983d2e79ffdf5f66303ff1271c477,
      0xb0d497effe5ce79646003d2afc21c009701cb127ff75964195000786a6d3a0018f7be60c00e3fff85680,
      0x9483d00137ec2549fffee921843fff6544dcd8005103a6810005c8422b9ff64d5463abffad6e063b7ff0,
      0xe04ffd83b6fa45ffbf6dd19b3ffba85a77480068b6a62700236662601ffeef72e65c001a9a7317800ade,
      0xb00040d211120028e2bdc1c004b3dd2597fff2efa866fffd69bfb16001b8afe72c001a7bc69b7fcd3d76,
      0x00ae90db2dfee3008b54bffbe6f9c527fea907438affee677a746001ff36954c00a92658007ff58e71e3,
      0x3d5282fdfff5af7a633fff6cbdfcc8009fbe58eb00102e7c659fffc68bba43ffee161b9e800bdd28abb0,
      0xeec105ffd9cb45173ff0f4f8f6d7ffbf2f23c70006d7a09aa00024d17c340015f129d68008f0c3f05001,
      0x31c2003e52ad054001f09f6467ff4a64cec2ff8b0095ab1ffbee2dd263ffcab88f818000259b3e0fff7e,
      0x09ffde00522ebffffece2817ff5866a55affd89f64c65ffe425cbcf3ffe8dfa6b07ff5b747a59000af94,
      0x000e964c05bffd68848f58020cd050a0fff9a950c51ffbf2d8e3ec00052268ab7fd1c624b12ffdcba1f0,
      0x0943a7f6c0007d4b0bf800147c2be0ff6a5982ef1ffe78c7a62bffd016c61b800094406030006403610e,
      0xc269e13fff965be5f7fffbf132170002c655caa0006e6dfabbfff8ef4e7b7fff5e941c0fffe060a51600,
      0x081dc00023b74198001f1198c100017036409fedd91cdc6400040a1f467ff981a64f10000287684a0000,
      0x42c00170d24888000068ee54ffb67e3c071ff8498d6f7401f66a82047ffd8fcdd8b0000ef2b8aa0004b7,
      0xc003694382d800efcfa8970008e27eba6005e8b1ffebfd96fc5a167ffba6d575d000fa40d18a00407637,
      0xfdf20c0c47ff61ee9aaeffc6cc270b9fff063d7ac400187640f27fffcfac7090004ab527c1ff796e2749,
      0xedab8df8013334b76f0004797d1a5ffcce2ff11bfe7044bf8c7fe9f3696a8fff239888da000094cbc93f,
      0x743b27ff78c330c9000067cd86dffd48555c93ff564916967ff8ca62fc4fffaa104165ffd87322a94002,
      0xbba8003a40d22afff5a0a16d2008165e5a93ffe99f0dbf7fefc6c68d8fff5da83905ff49a8aa2fbff72b,
      0x980025ee117d0001f25728a00051aef813fda9590dac7ff9e6b7490fff42f5933600027c725dc0018d2b,
      0x000268aa02fffe50e614dfffef6a79e4000b1101318001b51ebe6fffe3eb9225fffc2c4bdcbfffa8a35b,
      0x16f3ff9b0000ea2630200076f1a3b40005d36af67fb764dbc010000fe00909ffe60e05b4c00011a77d48,
      0xe09cbd000739844ee00009c8843bfed8e2624e7fe0fbd397f007d266fc61fff64497a640000693ee1800,
      0x1905000c2961d9a003cdc5268c003a99a9638016ccf3e34ff65f05401dffee885749c003d87673f80105,
      0x000000000000000000000000000000000000000000000000000000000000000000000000000007fde088]
  | _ => 0

private def facY (k : ℕ) : Table := rectangle 43 14 <|
  if k < 6 then facY0 k else
  facY6 k

private def rem0 : ℕ → ℕ
  | 0 => words [
      0xb4b5547e826b507fa23b6a6b60b6db0384f013008e638301080239eebc862d14d83863dd19b5e2d1bb58,
      0x38c5f4367c1fef86983343c7e1e07f9b4485f3f7815b0201ec02166bf648220e197b248e1e7d6890200c,
      0xab53ad87ff0eb62b66f82ffa1ffda25aa2bee1f6808027b1cc27adb1b8c2003ba7ced7e0bb0e8e1bcfff,
      0xc72a01a14fe3754e1fb3c800659175d1f5bc00200650f22cc522eb98800ecfefeead2031838658527e04,
      0x7fe61d879bac6e3431ff3b0a49302465ff47fe1b99f4f8a43109b86e5dc981824a6d5a8012d363739fc2,
      0x4ecf754a963660e22ae2fcef92d3d7b1ff51d758aed4f53a87fe87e7972052740ca012624df20df3ccc8,
      0xd314d541941fef70e088a765dc0b8073dc36ade7e946e1fe168b76386839cb88063d5a221282cf362013,
      0xf500eb480218c0cfe16540fa20121ee9d44aa02ba0e1e87abdc3c33c6e01ff48d2aa455cf0cd87fd4b60,
      0x17d9ff09d8474e9b786ba7fd0d472d25f132471feb467020957e342f7fd7ce0cdd0e3686f201f8b4d928,
      0x7fe30fd9898487f802013c3c92e2c3bbdc07ff439fd71f6da3703866977c7183ebcfda7fa7620485c1ac,
      0xe3c64718835cc0802f0548bc952d6d02010e2d91465be51408007656a72ed75ad02008ffba9c06ccf280,
      0x238a3131e0200214538826ff6b408006f49d2ca2895a0387b6da27c83d42800800cda7b197bd4ca01fec,
      0xbf410c07fb916fa5a6bb86c0200a1f69f70ee46f4080102930cb46c8250200aaad0549b3c95407fe95e4,
      0xc401ff789dc0e2573b000e1eeb71de473cd780200dfe143a0daefbc07fd7d3648732a5eb01ff282051d2,
      0x7ff348eef3fc921601ff0a6ba96564efdc08049a7d0e09d5d2d81fee56b3d8df997ea07fd039520f2c77,
      0xded05b9603ef807fe90a7501e376e101ff1b54ca55189a6408022eb48b5f1595d0201c3663107f7eca80,
      0xbc7d4f5a501fff03aeba4e7d79407fe774cbcb5532580200966afd9708ea940e212061363ac3a0a01ff5,
      0xbac4e4080370b4d2d6f6af001ffa22d7f17b1a354080476c25871901df02009883a8cb2b465807f83715,
      0x5103877ebaa4dd08220a08036b8c085ca554b0200f9a8417b151fee0803864eee322495481ffd5e2f16a,
      0x7fc6d23a36a908f9020066a213777e34c80805d173abc91525d820137d4189c468f2c08035059d12fb7d,
      0xd1e104537a97208041ff2d1a4c989201ff716192eeb0d72407ff2c0ce08fd2b7a01ff7ab303d90581240,
      0x00000000003892db79f141ba51c0802d893217f751b241ffc79341ad1f536207fe51549937af5838200e]
  | 1 => words [
      0x4164e5ac2f4570809aa09b38d75327838b262479db2e0a500804b92d2dbfaef6a038936301ce4e0b5518,
      0x9c0976c7c02026dc8b0ab84613a08114e315539c132b01fde064b5bebd5f950e1c78a8f0d6520ed01fe3,
      0xa270d40805cfbac33d3d3e4e20017805d3759c14007fd52229c45ae7d261ff3b061ee2ac81018e1e2b57,
      0x4e99fb8a6141064f9bcf88051a68609e777a001ff048bf922feaf8f8801bbe6dac181562438739c74b25,
      0x8036d7f56540a99d0206e5b91ddcdd93b98809bc5fbe26bcc960385332481d661f13a080132c0abb8ae3,
      0xc30fe25dabf840deb1906cddfd978a42043db74563869b12c808f2bbcac47383fe1faa96667c4be21008,
      0x78ce57af1a2050761329e56f46767e39ecd3b04b2e344208b5eea81affd10a07e286819fb170a9501f9f,
      0xabdd3ec7e6c2c32028142ba21fa2e9cab44d7c7150e01b4a4d25501cc9a203e54d5e05e04f090808f92c,
      0x1582045492c567bf4ea8480b3a5d2a4e5013722068aceac4475d52ef7f7f3cd5912ba35be1f9be650fc3,
      0x80472756355f7ecd01fda50c68b2cdc9bc08095f985ecd942690388afe05ee7daa593481bb2c79046328,
      0x7f35b3b358ca807ecec8acbb2113f281fc86563000c9430807fa12a7079d7688a81feebfb3e4260e01c0,
      0x5ce88dd9981ff93578fbec9ce9808025608e7110cee60381ece9b0ad24530807ed45571ca4eb76802040,
      0xfc93ee0819a86179ee5999181fd457d5390bee0bc07fff95968a06575601fe3178b4d2172f6c080b62f2,
      0x0d020276df331714d7620e0b6e107355efc6f01fc680e4caff69e38080cf20e95ca312b902035dd709f3,
      0x808a3f2ad7432a3002045b3cdd72b93bc407e7d5be04ab219de8202c776eb64a7b602081ac4b5de922db,
      0x2efebfb83782a07fcd102717c2a57482046941440fa3e93407f12c0836d7c51b281f474441bd5089f7e0,
      0x0da351b6e8203594a32aa1ffaf807f75eff408429d8981fc617eb5f4f2881c0dedc6aaaac56d4a282046,
      0x0d177207e626b92966437c1820125eb32113b61fe07e9413cd6de1bb1f81ff38fb9722d2e9b0080d2e6e,
      0x4303800ab8486903b72207e6a71440c52c72001fb4fa22e7cc9f30007f3cfda277ecfc540201d2ce1cd7,
      0x816aaf559c57a57d01fb65d593771cc1fe07ece13d5eaafcc0101f82b4b64c8ecbf8a07f36b275ca13f9,
      0xa1e4295d6c49007df45ee77c75454c82021c9c3477d50b7c0803ddf76e988c2b682014cfd0989d941ac0,
      0x000000000037417980b6bdf9cba07f381fba164e5b0d420154664be8c1e1c60806e6808dd56120f81f98]
  | 2 => words [
      0xd264c11f3b0f907fb20e738869d6c7038342e7148c6af68b07f35906c2bfe3a7183839d82afbdbfff358,
      0xde594308041fe09a08b8f4634c207eb76967a095347801ffc4315a875d3b540e14e83862e6ac69b0201c,
      0x18837e87f639856b328fda522009e3d04ce36af5c07f8f7b60e858212402008ed0b58d682ae08e100a2b,
      0x640a0408e5ed46da954747fb8432223d297190200a564857cd3e1f987f9eb107b4318f700386ed91f54a,
      0x7f735c6169951086d1f20c07c80ab1b2f3c7f0b2abe8cdef4c3eb870be4cb745b490667f5cee45ea74a4,
      0x964b00442e3b20e670a49525021488d1fa4a104947c56c6107ed0b526925837d87a0933e7279b3fbef48,
      0xee9d9ff1881f94a3d0132cbfacf182b987a2ab82089da1f25acbfe724c3010882a09da93cbaef70a205f,
      0x628910482b07243622fe138a20774a0148eacefe00e46b8af3ca292fb741fb8e54d4ed95e22a87fe022c,
      0xc7a9fc50eee94635a1a0e7f693b83c7486835d1f7f2f7091df2820378188cbc7c8ad3ff2d205e32f9174,
      0x7fbbbc03e466c21d01ff9a241ab5ca28ac07eb8df3e1d2a22a30382c921d514794c6ae7e6eb174a8e703,
      0xcecb7587c9794081c416b2e9afb414020208f7e852feb07c08053fb62752244720201b89e5131629ed80,
      0xb830b1df902008851ae45bbe3b007fb903655ddc8f6f0389cfc664358fe87c0831df325497b04b201ff4,
      0x5dafa807d9011ed6544df170200de373810046d6c07f77517f0538ec250200c42c2c423761bc07efe54d,
      0x6001fc70e70eac0e5ca40e1fd23823c8cdba10202713dca75a84e5407ec9336afc4777ed01fd989cce67,
      0x7efea6f4f507590201f9ae88cb912b653c082c5df2d840df9f181fb6af1197104097a07c96d8a7df20e6,
      0x38d0c4913a658080d52988735fe44801fb30f0faa716c790081e9f840a582d85302142627f7f6e078380,
      0xe680c778f01f6d374afcf5a6258081e3846345b91a470204a32dc929cab2d80e705b0c62647dc2c01f7c,
      0x7efb0808318f03922cd72b201fffde089d8ac6a6c081cf965ed7bda63a01fd353af3471b3db407fa1891,
      0x15039485c663e8a95c9e082fd072e224d4f1602059cb998279669b2080fce6708dadd88a81fb5a1bf2bf,
      0x7de02a160e67919e020918cb4d78c42d10081480de73f654b6f820b533ab5abd26258080ab56099b1ecb,
      0x7932e8aeea99208398d0a5c9ba2c6a02004fea725cd0c92007fd763694e16ab4c01ff8478a6488f2a880,
      0x00000000003a78edbaceef9c7f80807e48627ea5332141fdf8b11512af064e07f44c06d0cdd1e9c820cc]
  | 3 => words [
      0x473f8a05e72a508029a82f5cac620fc3880d9489d048a61308066d6b0dd014575038833f036f2267bd98,
      0x4f55465bb82003f4d450ac075de080a52d313f4cb94582025fa99972ab56500e23ede59f36d526f41ff1,
      0x42aab7080d846436f810c2621fef24d5b13d3c5320808ec251c256bf0a21ffe31c4f9a1dc6678e2939f2,
      0xac39fdd65c27b11915e607fe8f1df572fb3a201ff29a20fd9b83970880249bb5396a3bab03877d10c8a9,
      0x80d38610c29e3270a20d0f76ff9261837d08111672569a2d1cd1388281ab337249844c807fa3dc567fbd,
      0xfa3d0dba031530de34ff1943b9ff282200cfaa00685fd2324816a0e93030c574011f83858819464015d8,
      0x74cb8363f2205f0f8ee41ac6fed47d8a5ce938944532c209e6e23753ec9c3707e50f927c94ea09ec2003,
      0x95c097c7e78237eb2746bc3a1fbff53521e90ec0f0dfe55975cea751f421ff50131477e2745107f92306,
      0x99d1fe9729f8d6516c4288047a7a80c802e8002031acdbd3067d29a77e709817ac9d975641fcf465463c,
      0x8005f2b43ff14e53820216c9866ecd39c708116b49799631512038c98b0a24ec5c0c787f8f11634da1fd,
      0x2ccd60f722b5107f2b33f6f3d800a5c200443015fb65e9b20805520e009a52af9420006e95dfc82e5f20,
      0xef7e52e77c1fefdc488efc3d48807fe202d7bbb5a61583888dc66e781d9de407cd8ce386af273ff81fc6,
      0x5b32a908190d7402969b0d9c2022f73c07a4dd836080aa5aed399c01f181fff7ea39d84666230808fdc5,
      0xab42039ab9396474caf80e26e48fb4f30fa598201117893a414f6230813997fc9e8dc0ad01febec7e63f,
      0x803a7e2000a3c4424205d676f83207234907d7b3e286ec185638205113b7d0b92733e0832d1336c45f85,
      0x242d4a22325aa07f9337c9c5c1cb2f820119137389bfc00a07db217e6f4d2afad01efe2ae1c6a1695890,
      0x592887e7ac2086cf8e45a9c2c2107e4a364c7797caa9c1fe012f85c2c9cc890dd0cdb693e140aa54206a,
      0xd4d95207d8eb0017112e33581fe875e566877e42e07f07203a40bda96c420569364ec13a293307f92823,
      0x5e037a41d09c4c12783b07d863e7cefa85ffc41fc507bc7ff9731b107ef748ec485a261d820612443513,
      0x80e5e3e71ccf218fc1f765869462f3a27107f2ee23a33a738c3c1f9c3660c95bf7eed07fd9faa05efe48,
      0x770e13f8c7a4b07e389f431ddd7e25c1fb2a6ede2522a85207f8871dcc5fee462020041b4d2f790f58b0,
      0x000000000037276c74b69a7d729080c18c2a104ea84f4200c3034bcb4c56ca08101f2291d050a2681f34]
  | 4 => words [
      0x4e92c78589ca107faf6bdb9059565103862f63b801aab62507ff68f23b306b35a83871474f1e8672d958,
      0x8945878abc201430381179f180e07fe16994605a8fd601ff42854771d84e0e0e11bfa972b76a90002004,
      0xdc0b4f87f525df62f866a3fa1ffa20f4c720531b407fc44c1b707178c141ffd30996784a4e928e0ef25b,
      0xb5ea000a0a900c4be27ec80391928469171e1020036d8c088a5649588024d08b79f671e083855a872038,
      0x7f6caff3c06f0fc871f9da056a035e393c47ee6c4f8b5dfa4cc3b86868759dd2a960727fdc8de2f59ecb,
      0xd371ffc4ff9460e31d0a37247e3af7f203a6aef468fff73b87f13cfc422779a392a045396f8806b0e808,
      0x8d3eb273bc1fb8d65c6deec50af7818c443ffec4270d61fdd680ee219041858803fc5f74a194f7ee1fd4,
      0x1c7ea148025e622ff71932ca200d7f2b05b5ff70e0e15ae235c081c07b820538368a6cbdc8bb8803a45e,
      0x257a05710cfe2778cec227fbe6dbfa487d98432017cbb9bd3682551f801f6b910c431dd5b20285646a87,
      0x7fe62bd6e688a88701fecb4b5441a1ef7807f86e95a8ea5ce6f037d775fc8a93af128281141d54e40150,
      0x04bdd715adc5c07fe881a7fd2b095301ff275b88d6efb06007f990118319c3f6e01fe3dc09ca43964700,
      0x09a9e44d402007fce72856969c8080553c3b0f73cee10384c4677cdd594af00818d97709e7a8e760202c,
      0xb7174007f98600cb8c4dc3801feb625ad0529ee4c07fa1fa110a89ef0c01ff657ae4c5e5ba6c07fe3133,
      0xc301fcac2bfa8ae36da00e10b073964f6834701fe067a7e4b799ddc07f2e8412caa01eb202037c9debc9,
      0x80b400e1669f62e201fc7849227bfabc740816c2c3e5d244acc81fcd4970e8683cece07e84f944ae33c6,
      0xdf1bc414229dc07fc68485e6d4042502017b2d70d3addcb4081df5b362d53d44702072f7251f0b881bc0,
      0xf9f88edd001fd61f11935d7a0700806214466cbca39402008343afbc124e300e3dba0ca888e69e301fd4,
      0x7cf6bc08088c2250aca2e500201a1ad86ad61d97c080253d1a619e7fa901fb94df4325a1980c080d21f9,
      0x2b038c47d0f086e165aa080f6d126f137d7740203427a275d1f6352080a398d9fafa3e4e81fa6fe8ab0e,
      0x806d43272e379131020238ae09be3b215c080c8a218030f93658200dc73c4c2423f1008008f7735f5390,
      0xdfa0ab02103e607e649dd04373f3b10203e68c27c4d1e39c0814b2b5ad952c8cf01ff42059b19fe0d080,
      0x000000000038333bfc40f1e8bb007e80afddaca9edba42012f8a0187a3f65e07f3f406d9647d1208206e]
  | 5 => words [
      0x9afea716e02f908063e2986e8f6e7803873762e076ffe14a0800be051ae5fe1ff0386124514273a1fb18,
      0x163f509ca81fdfacaffe89a46fa0801a3d0a341c2d8a01fdf2e436c0142c3f0e227b64197a8cc0f81ff9,
      0xb2c98c0807dd8ba0bf8b8d8e20108c24f1329c96608007620d5c9721b1e20015db21bbdd91e78e24dfbf,
      0xf4da03187a50fde38eec87fad07ee25fa9a1b01fff8761bd12ecf5387ffd4b60991c7771438796d2e9a2,
      0x80517b93769df412c2015f261eaaecd798880d32e7da5afb3fc23868a347efaeab8c188058b29c835593,
      0xb5a2569bfcabc0e125847b58696edf01fd86952628113951c80375d427ffe54b3c1fd5c37bc82a3eb208,
      0x3d6866a7722027e3771021f819b27f31fe62492b4a0dc1fe463fc39963241008045c0e19a3a90b202010,
      0xf9c648c7ffec5a6039925fe21ffa4af705a5026e30e30f7f231e0e4edea1fbb3e1cdde65fa7108014494,
      0x8721f9618a7c6fe79122c7fc3b7f4ba053056e1fdcfc1215caa4081f8176ddbff6b86af3a1fc793972ab,
      0x80294aef997397d9020039953d03bc3b9e07ffb8f5f8ce630c48393f1b609a5f0d48dc7f9236e2903c1d,
      0x2f9ac0190b9ec080021c490f1a29370201bdd29caa6a3e24080218ca93de0e0298202c04424607d7d100,
      0x8e503560481ffdbd556aee9274807ffe6ce8ac3d75200386dd6ba20acdabb807fe137dc79613f1e01ff2,
      0xf0ec440803a4dee1dbe42020200970f90901d1e66080852d5f12a86a8c02029aebb82026a41007fcdc1f,
      0x53820224db29a40bb6140e20cf7116a082b8102027c712d0332e9b407fa353f1b3f0f95b01fbfa012378,
      0x7f973765d3debbb08200eafc41aea1fc3e07f4898279c4070df82019c48889014b5be0804ff8ced6e41d,
      0x870e5f1bb7f7e0801734b7e150156281fdb9058b10fd3df407f152a00650668a201fd5f0528a4daffd80,
      0x076e2073701fea9dfb78028e83e0804000948bef96f281ff6d5c00d7610a300e0e056f5f7912b720201e,
      0xa15c6a080942b4ae550980901fec67cd2e1c78b0208022c4ddcd74e46e020288af48bb57282407f71b1a,
      0x838385c8866c71a737f407fdaa2eed9dbabad81fc33221a907e2b0a07fd59cc4641850430203d28efef7,
      0x7f6e64166cfc22b902048f264f401a553807f0568aa6982846901ff936d7a1fa92a1a07fc925970ca18c,
      0x6fe365883a2dc083a847757bed8ef18200385c2e8b39e53807e533d3f5065ac7501ff5fd9111f4864360,
      0x00000000003969fd3580e6ac57c08170eed4d788efa341fda59c6e7456e2c207fb761dc3a0970de01ff1]
  | 6 => words [
      0x1e98ddbdb12a507fc08cc485cdd44903863e46481ecb222707fda4901a95355a983872e77d81005e20d8,
      0xb4f33d7d342026001a4bd19d06e07faccd1336e25942020386be552dcf928c0e13ef3d9321168c802009,
      0xe672dc87f926301c3339ce221ff0cf1f2ab2e5f0408001b182ae0dc4dd820001eb0312e209508e11a08d,
      0x15c9fab06b2a10386fd64805e0c0adefa44cc02002e6d1330396bf187fb010fcd8c884c7038584a254bf,
      0x7fc3aca463d5287a11ff1b07b315a77b00c7fa14578f50188e48b850ebe1fe5b3ebc7e7f4c6f713c1a9f,
      0xbd0d0fdc51d420e1cf971e8d37fd5f11ffc3129feecb93ba080324326bb0fb19bda02a6f48ba720bb3c8,
      0x5191289c601fea03182a6d791a9d806ac45174ac695c22020ee10a6f86548e87fd4829ca2fe1ccf21ff9,
      0x9edd324806e293bac9794e0a200d473b1fa90f87c0e076691c5cd3d23ac2011b8a5850b3390c87fded8f,
      0x1f4a05e79b42c655b2836818963cd9c520c4592025a51935ef12a0677dc44cde6f12095c9202f5f16a58,
      0x7fc9c15258b3aa4402001b1578bcb15fac080529aa0cc8f734303758a750b7f029a4d6801bbba096fbe8,
      0x10ee3ce9f8cf00805cfaad019cc89e01fcf6a14e58f3bfc007fe0db775dece47a01fcedff50350bdc300,
      0xdba2c92e7020034c75f8807fec007fa188cd2a2bc2c30386e37652390fda3007f6af446e8d5785602003,
      0x621d1807f7330a6ef13b07b01fe8cbb8d6799f7c407f36433e086b98b001fb7b04d55529484808055f3c,
      0x1a01ff41760ffa470e940e15655471be3c8ed01fcb26b0b544087b4081b3cde04bc126050203a1180e98,
      0x7fc4842c697eff9e020079b869456ba9f0080a0a85f596ba89b81fee80802afe254be07fcca85108b841,
      0x42c5585da12c40804219903a956c0f020341fb59509e462c0803a048c92fd73c70200a9d720e37cad280,
      0x945127a090201f8161f5ebf7ad807fd5e211ced46aa102004dfe116113e1740e1e0ce6fad771d6501fd0,
      0x99f42007f67ea0a01f345c402007a3cc9b8e7ebc007fec7ac059c745bd01feb7b3af998d09c008037b8e,
      0xdd0386cf25ac5669d0be08011a1f56b1f6b930203d1b209920938320800a6c3d51d638e381fdd9d2f255,
      0x80918b5e3a33c51501f82a4758a9b6d5d0080bc55a284a2964e82020b7e84deb53af8080461e199bee01,
      0x73ece4a416dc607b973cfdaf7429cc01fdda25d7cdd503e80818058f613cb26e3020575dc9eefc78dc40,
      0x0000000000374a9185e7e5779ac07ed105ba2851e92242035b663275c56b2608187be82cdf21de681fdc]
  | _ => 0

private def rem7 : ℕ → ℕ
  | 7 => words [
      0x862c88d8afb2e08007a049d84198d86386f30c89d2bc432108022f9a9592ce2126386376ade254cac1b0,
      0xce753852101fdc669932ed56a7d880849b4d1273d18421fc79d1ebb27a68de8e1f7bcbf64ad279ec1ff9,
      0xfe5ecc8804c299b744185cf22014551dfc42f731e87ff9747f0123e8e16200604530a88ca1a58e239a30,
      0x8d1a058245b0d738d89407fdbe1518a83673601ffd8973bfa31675d08091ca5ea18b7d6623880089aaa6,
      0x8018df4d27a5763ec200e88557e2db6336080251ab831782128b389ed91611963cd61c80c6f786caa95a,
      0xbd87f4f8978c88e1942e222cba9b0b420175e2abd1b03302c7fa510d682cb62e011fcd669676f6491858,
      0x60337b769a1fffe102c980e618107fd971465353f74ae1fea41346c4c7dd3c88003c32cbf54ef8242007,
      0x88dee047f6a1c5d28ea78ac81fedfb81e696b661a0e24e4966e16aa3e562007146633f7f4a7c0803833b,
      0x1151fab818792df1ba9387d1d77344b45e41b41fc005a2014b94eb67827cd0cbb7359821c1ff2ad13a60,
      0x805ca9b7d21c319e61ffc859afcab8cd4987fa24b3b8e80fc81e39a2c4f62aafc1f178801c541557c04c,
      0xd767f468a744687f8897355465004c02035773d037ff78db8801c6be273dabda342025e44a815407d800,
      0xe3f59163061ffb21305b73dda6388075a0a40fd9c7fb23865ae3f84e78d006880914864e04e30f081ffb,
      0x60b95e8809f3950973612452202233dd45854a152080adb0369191c6efa204f1e96139e5237c07fde854,
      0x5302006f9104be5269aa8e1f2c6bf42177b992202e13189b01a2b3687d8f0181527c82d101fd40531ec1,
      0x808798fbb1a2b75c81ff180f8d1c8e564d87f3634c8e0b8457422007ceb167281c93c08038421ff5f888,
      0x09d76b30cfe8887faa66abda5ee0dea1fb0c0f1d5c964f198800cdbc5e965ef43c20038e17d2d00115c0,
      0xfc4f49045c1fea69e5cab81a11b880013acf343cf9d142002d865bce14c7960e1e1f1a33c603f8022033,
      0xa5cab688010c0f8b80157dfe2005165d8a9a548718802c7d7d1f82962f81ffe5988b6ed4463608001a45,
      0xae0384b4fdc711f368e208004ee710580ce8081fd1823c2a98b4a2887feeab2078ede791c20137058f2c,
      0x7f084c11b1000394c208b5b523c9311a3d87fd59dfe5f00c60f41fd84d1bbf8073bc187fc85ac7dd98b9,
      0x9935290722981884930b5e7e33a87ac20212245a4e6b726e07ec6dccf9e471037c1f4d658dc4a81ed4d8,
      0x0000000000397c5fb1c2c9bd9b2880b5c6d4537243b401fb6e0de94e9624fa07da8d427c5e64ddac2024]
  | 8 => words [
      0x97326f54159bd080133e0378dee7710386a85f59197055790800975e45c76937e83872cb95d610a914d8,
      0x93a4274a2c201527b909cc1785607f5a52f3b9eb46790202d8b21aa23d9ede0e196bf960a6ad4c202000,
      0xd30d7187fce709fafe9b34da1fe6e204d00c6f2080801281fe3c0471d7c1ff4b1bf1d6c3d7e28e1325aa,
      0x73a9fb684ed645ad9c6dc7fe5907bb4ff08ca020022c157f61ca3f187f43be66f7cda34f8386a51a9366,
      0x8007d046e8c3469db20075c20a96b0c94948001bd2b764364bfdb83d83bfc123f6a2ca7f88134800b91f,
      0x7b6feb09d14ca0e23c4eabd063ed4731fe08dd393e087d5888098e0097aa885dd8a02d102b1465c611c8,
      0x1d65da7ef4201cba3b935f5659237fccc89f62a1d2aae2007e0e8c85983ab3880166faf7a73c83161ff3,
      0x3d7b9b48011de4887b9fdbfa20144e79a43e6239a0e1780449335a67b101fed355cb67db847987f9a2cf,
      0xdf1a031db742fe09d080a835a3ed709de4be0f2047830ab3e03636cf7db5c904cc202a5c71ff0c942a0b,
      0x7f90769583d51361020059724be0e954b008034cf9d8659f894037500b22001d8776aa7f674b563243cb,
      0x239e549786bdc08090d871b0baf62201fdac92c1b93715ec0801cf9849445158501fe90cee7e27fd7f80,
      0x7fd3ab6f1020073163a845bd31007f9b32c3b804a2fb0387a29f6ee0e93cb007fc61b062e9fe1b902007,
      0x15d61407fc9bb0829cd2fcf01fe4f58650ce1337407fc49b28fa18f32b01fbe3b6c2aa1f5ed407fe9642,
      0xb301ff7191f672824ae00e18ad8b391bf966d01febb3deec45e7fb80822b2aa5d38d1ca8020192c4ad27,
      0x7f4c073cf6c1fab302019c7d89509eef18080b1de7f50ee84c48200181e7173c36f020801aefcb05b1e7,
      0xd3eda8434748c08067de0d5089fdcf02055ddd0114e2505407f8b074db9922b360201158d75c6c490340,
      0xfb051e68f0200bba3c57f9be2a00801091d349c7768a01fec1b592715dc8880e1a7c90f4cb8c58f01fe4,
      0xf6f0b008048e1ad5ed2361601fe9d4f951e15dbac07f9476927f9f5fd502019cecc66268b7e007fa5b64,
      0xf40389cd2c2e9b6125da07f7d01f793a1e6780201797454cff94a8a08013cfd0f877133981ff828a86fc,
      0x8111463a6d942e9701f85f187984d9019407fd03aa580dbff0f82005479cd8e9b63e00803a9f19f80547,
      0xd67eddc745d4607bdddbadaa93765201fee4e0bf106edcd0080cbb802ee58b720020d70dadd0486312c0,
      0x0000000000377627d2756c41d700803360e846d5cffc420572e771c65c46520822c12330565efed81fef]
  | 9 => words [
      0x42896f96c7e9d07fd29c83d748708c0386bcf944b920653e07fb03439daebc74c8386ff0b14921257cd8,
      0x95b078f6981ffcbea365e9b1c94080b584eabd2c6fb581fdbb2a4e8ba2e0830e1a1bfc16564ada902006,
      0xd1cd68080397c82508c66516201607a4fa812c69e07fe0300277c7550862006fd54c145e34478e1f2675,
      0xc51a03195fc6e0f7864788029ee50f3eb0aa5820052febe9960e5ad880d03b33707b86d8c385194b4bc1,
      0x7fd90c7a94027b0701fda9087bfde1300987fe34a06dcd33d87c38833902b2781ca0507ff33bd1d7f6da,
      0x094fe84779ec20e07fb85fff9c1e854202a9d48c76f6d666c7f1062afba83ee6421fefb4c2e5a00419c8,
      0x2a4d9ca6c21fdf2d45740490de4e807b7b15b9f579ebc20079016e45d4791a0802e9e5a26e6a9c70201e,
      0x67e80ec810765065d85a52021fdd25904854889210e25d19b3bd1de6c5a201ad2703093a123b08027ee3,
      0x13c20367fc8c4c92a3a347d0752e317117a46a1feaa6c3eb45baa10f818b965a4e5c3a80e202e775a9e6,
      0x805946d20e0edbe781ff7f7670aadce68607ff9dab5d2161a280393f295fb60b117e6480bfcbf9fc10d5,
      0x3c2c45887274c07f67e4e9f73b6935820117acc8a03a9fca07fb33b14a2b9ec348200794535346345b60,
      0x62d177b4181ffda0c3afd6ed732080321b52a8c5512f8385e8b287c5afc8400801ceec53dde472601ff5,
      0xd0463007fbb0eafc03902fb82009d4ea40b598b1607f9c900eef17a1e78202c953dbfa30ddec08010707,
      0xe60200fe0b4d3a4777fa0e197f0d4dd231ac381ff74f5cb4c51d70a07f3b7411121b13d20200e2bbccd4,
      0x80d21fe4de65483301fd058d9b3ca1146a07fd451a874b5944601ffaa0a113c8643bc07f713b0fd4e729,
      0xdaacacc846b1007f8055c3d297629a01fdf940fd8e75c65a080de9e031bbe2e6f81fb644d27afe45fce0,
      0xae38f50c281ffee01a3f1d3e1200803a804d42d5c4a98202f8001bb12976200e08e16df290b190a01ff7,
      0x26048608014861a26f9929802029e21e445122d3e08017b324f9fbf2cd01fe51835f194e61aa080bd658,
      0xbb83849a1a56da3cd6900811c1fa369ced6c78200944da7ad95ee1207fe03245ea5ead3401feb405f691,
      0x7f9362906d55ded08205339c5966067aea0807d90d4eb33fdca8203f48a28d849b83e07f7292909bbe98,
      0xd96def5340fe80835eca8d2c9e93d801ffaa14efc140d7780801c2bcbe46a1fee81f376bd11b22408160,
      0x00000000003946a220719252b7c07ed70b55da40c4a1c1fafbeb12f1a1d78207f109d7c77c8ce8b02001]
  | 10 => words [
      0x2853ccc8517450807cb81e70fd22ee03862c58329f757a5f0806ddbae044b28b58384e38be87f3738498,
      0x4259af51741fe80e04cea792ab607f3cad109525bd4302023387a8797f71300e1c97ef950eef99b01ff7,
      0x8a038e87f859c703b3e9c9221fe8a2d0e9c41b0bc0804d3115a69112400200c7e19e75601df88e1e920b,
      0x0d89fe9226318de81f8d47fe0c6317e90d69c01ff1b6d4052d25d3587f351048d2c4b2ce038870d11e79,
      0x7fb9cf5905f97919520543df1a1553e455c7f8aeb7372bc8cba2b86002ff2ea9319e568009c9320487d9,
      0x556c9a94782ce0e3b2f7874356b53451fa99ab48b7106aaf081103a74024544c739fed7a26a0cce35508,
      0x3aeb8195a81fdbe2c392a75705c97f3baa02b4ba59faa1ff6b8b7fedb2d8cc87f13ff862dcce7f3a1fb7,
      0x8488ac47e249022cc9e2e3ca203e1bca8e10597280defcef4a82e6691b42010e319a7ed8ca82880fbf1e,
      0xb2e9f6f03e4b04cbb385e826ac6c133fd574151fa97d4641232765577f56f89e5994934151f9af0eadce,
      0x7fbb0e8f07f6f955020115b3e4c6850b1807ff6550602e7b18b037e5d1143c4e5ad77e80b3a51ddd1654,
      0x05a387dffe28008044991b382fafd101feba01b27f36e87c08039584541d844ac02010c4b167cd30a280,
      0x344db3fe501ffb9e39f8e018374080438b9c186ecc8c0386eee19ea799383007f999cf70104551e02014,
      0x03de440802b11741160a9f701ffb4254d9e1f7984080a417cf9347c8a301fe04f4003025089c07ff3547,
      0xa101fbeecaf73f7cd5580e1c228e983b0f84202017d4e1a7c6a9b3c07e9b5c9823da9b5f01fba1d8e461,
      0x7edb3e448819301d02046fdbc680ba90b407fb265eb0990d97281fde832f245bdd3d208131d122650fff,
      0xeb146d92bc3040807e4b325bb599fe01fe6117653b63144407fdc215acb4403b302094c24a9538c1a880,
      0x520c95d5202001db9ab7e1a8f2807f0dabb0ab4370dd01fb1bbda4cdbb493c0e44a7405591d211302019,
      0x06741407ed04afd07fe90d901fe9263b618f51514081380f3cba391d9701fdedbe02bfa9ea3c07ede84f,
      0xe20387f41db506d2188207f3ba313887b451b01fcadc2139381b8260806cb1dc07ab77eb820517e4a372,
      0x7f0c3be725cf76fc01fc3bd994bc55838807ebcdf437a87d85d81f8e8c1b9e5571a10081257db4200932,
      0xdf1dec296876607d984024a91557770203618710af33347407ed44c46514f4758020aad5355584b3ff80,
      0x000000000037bba1fe2b7906bb80816a518ce0323fc94202c6cdc3174145da07eda91395240a3a581ff9]
  | 11 => words [
      0x3eb6215ca3f8707f3808035ff37a68038789edeb3efc9d9507f7710002bdcb7578388080cfa03b60eb58,
      0x150ceb4a64204567156d0ec97f108104960f4c5293a281fe204dfb2a5fabbd0e1eecd5305afb11542008,
      0x9789f6080e8b3c18fc213762203c4323a2d67adb607fba5476d6437ca261fe314664b2223ae18e091ebc,
      0x6dba017774075d7410b10808ff399dd101e5e0201cd0cfd882ce2ff880b08d4a45f394b8038391b81dec,
      0x81dd27b8fb0fcf6061f5e1545831bf603a0818a6d970ba5b3dfd386f27580da997161c80a7a4bf15b779,
      0x4d05bc25a25a20de2fc066fe8bb07ae20b75b6f31377ae1047ed4bb71c66eea355201c9dd056238614e8,
      0x615266faaa209173253e3c62317c813adcd85153c96b81ff5869b14dddfb7508193e38049d2684d820ae,
      0xecac78c822c95d25067f31261fca4348bb0234d330e6ea056b9652aff1e1f96580c9a20f7d7307d99c34,
      0xc29205beee65589827f487d6c03e0d5a26e0f820abbd7c624c7aa5878080b7ab3c140623c207f718b3e9,
      0x8071810f952c299dc1fee48b32ef4006b008045316f76e4c835c389e1cff0b159d66187be7b099cf94b1,
      0x383e30381795f07febf26803dd086e820089bc70260ebbfe07f945ddfd63f11cb01fcc82e7697cac94c0,
      0xf6bcc5f3e02018c4233d337f0a607f47cda052fa3bc5c3857fe3806cd3c0da07ff3e68009f01ed081fcf,
      0x058680080ff5f0463ff061c82008afa517b490af007fbce97a2e61b7c14202dc27b026bf2f52080c1c98,
      0x000208d4fb910c08fddd0e1c5a38362a803c4c1fcafaad7c125ead2082d7ca4a68bbbde3020653303418,
      0x818ebd3a9bdb95c501f8bf08c3f486696a08014f84871b40915c208149877978a36b707dbec586c77713,
      0x6ba8997e61d0e07f039f6b5b4040a1c200a6cc31ecb1709707e0226743ce1fbe881f348a61f65f047bb0,
      0x8dfc3b504c1fead032448ba1bf008184e448036186e18207b76c74bcfb1bc80ded267dca2a96cab81fe9,
      0x7df6360825e656473714d1841fe033c895d18a8cf07d39be298356bddc42084bcf5f81d9f13f08173e1b,
      0xe90384b187def9571d2107f2a95005153ec104204c648c76222fa1907eef49d392d62de001f9ad4dca0f,
      0x82d48049c9dffddc8205910916b5792712081c5e891b0e5543582083775099194be3f07ee042f8ffdfdf,
      0x39f592d06c195080f7f8abd29cd305c1f587a52b7e0c423108167c6e230d52331c1f8d501abb7c545d10,
      0x000000000038b4bb6c3e5b40de707fe3540d936ffe5f02008e00324f5c4026083af2faba6ebd26702010]
  | 12 => words [
      0x73f9f5bdfba9d0803f24141803e2a80386655fb355fd0c55080d147c4419c0fe18387e5f0dd36526d3d8,
      0x1262276d4c1fa11d6d42600ba4a07eb8323ae818ad3d02012067ab95fc2b0e0e08ae77918ebb73401fe1,
      0x5de90b87f182e6fe56a4c2ca1fafa598bc6b104f407f41b3d381d8a3634200544cd320339d568e358f3a,
      0x2d69fdf7a590fb23f874c7e879a4ba5d99ed001fc26814b1bfa9ac187f1f0a8cd7039032838fcb0a29ac,
      0x7d01c278aa638d2bf20b53c1a97e2814c247ddb1cc603ea1d2a7b865c7fdee564af3a27ee9f793b41005,
      0x034227f7f95ce0e5f2b03ff13579c471f0289617fe813e5588132d0ea40678a23e9ffc422e04f77bc088,
      0x19bc136b3c1f5d293c8c4e29508f7eaf3509e418ff7a620108a7189e45cae987e6f27283c110033e1f0b,
      0xb0418547da9878ca4b1f6eda200e6f59936aa95220dc371c10a8e4b36f82080bc50dec78a6ab882bbd95,
      0x52ba024c65200d9190eb2830e95aebb45998cb1f82aa3dfaf48224ff7ef4b17b69cbfbab31fa92111496,
      0x7fb540b3bfdde84901fed19f1bf6a345e007f8bd697ad68ecd60386210f146e4e9cc928632b3ea638058,
      0xa79e4d0e67f7408029a730b7104795020207ac432af6d9fc081999f4e18f4dfa802050675a8079742140,
      0x28f9c141501faf023c503e53fb80800ebe236a0a84da038c4586081c8e2b3c081830711f231e5fe02046,
      0xc457cc07d522ae42c445e2d01ff431f4dbb3aa8940800cf48f268f492501fcc132e026a1d30c07dff5e2,
      0x9d01f6bf255213ed2cb40e19028271673e9780206684618f119a52807e0c8a66e967439d01faeeb3e0e4,
      0x7eb9c5c999b97202020aa8a945d7116ab0080912e75333d706981f55cf0c029afbf46082bcadd85af248,
      0x1571094b05720081e68f980c09274a02019c713dbed065640831294d3f8780cf5020b69fefba8956c7c0,
      0x5bb78cc7b020195c5364777e9c407e860c92dc49717201f6ddcf68a0c3a3a00e3184a98230a382d02003,
      0x6e9a8007dacddbf20cc182c0202d2fd82242f50700830be000b5ddd73c01f4d7676618a6c10407ee61a7,
      0x920389fee10f3fa485b2081c3f08f400d1b7a01fc11b68b7d7044e20810cc51edf29892482020ec78c7b,
      0x7c4e5cd99c31222601f750f1a769f8170007e964d1734fb42b981f70e1b1dee36248808072d7ee9b610a,
      0x4d5eaede8caf608013adf4d5c468fb020f85cde12cf86bd007f659f8691f069a702039f0420a31058000,
      0x000000000038828af0887cc0a7407e3dac00e04beab141fccc0fdde39266d607bc6514d2581d3b381fee]
  | 13 => words [
      0xed00e01cb9bc3080ca5795f19f1da8038852516af859d12607fc3b8fb22d5ebc983868d0d37e5451e378,
      0x7cc205b5c0203eec2e1e80e86fa080d25e85f745cac081fec04bd98e2573a90e352cbc85cd794bf02041,
      0xeb527c08034c098c42885e2e2020c1b669b7b7ade0816bfa94f197c770620239e9f0a00fcc658e06cbe5,
      0x08da01462b0528f956268817a059d52fe2ead0203c681aa1c36a267880db901a10c84aca437d29ea58ff,
      0x8210b07bf5a672d3c1fab275a6a9e0c81888182e1a87f17afa563877f2135598babae880db3d5c1ee45b,
      0x03a0aef7954cc0df15c7889489c45f820abc0daece387e73c7f46235dff879b1701ff7ee6c3e39390048,
      0xef9145a40a2053abe7ca7aa26dea80bb8b981899d4a441fffe604e042a633a080d9c152395d9f900209a,
      0x4d6aaec819bd84e4ad1831aa20057ccd8e6c52c1b0e463b6baf94da4d0a1fc1de9b2aa6f70fb07e721a0,
      0x9ae1fc174f7f8a861bc7c7dee6594449dc2a3e201aec168d1665c3df80e0fb95b55f4ba322021dd39e47,
      0x7f8f97ef7cc8d779820230d2dc710a1d76080380b0b469a4aef03879b488df348048cc7c1fb8f7211645,
      0x952d6736a831a07fe24305a8309cc181fe8eea039223f00c07e3dae237cc220c781fac0cc72082eafb60,
      0x6eea43308020659bad9e04107a60810011b273c6af678380ba1da101292bc807e6f721688d08a4b81fda,
      0x3cf104082628804a52df7800200a6401a36094b3807fb3b42819ae3d188201c8d2355213a83e0821a2d0,
      0x7f8203da88cc374685420e1a08d0246ba50c201fa619254fb90049608046991d6e8b28c9820200e56274,
      0x807717f1e88895e101f82281958db4bca207f60803e4c92431282057817117620535207e4f4e7319b180,
      0x50420e2b8f70807e7895a4ef9bca4401fecbba9e6c3a868207e4830949869df4781fa94cba1a455e3f80,
      0xb58291de081ffaaa5462e960b04080d31ed6ce31fd39020580bdcdf15b55a60e191170d582fd56582009,
      0xf0d3da081115ab6a1dd3c6c01ff022abbe0d3490c07e617e4601e3127b020818300145df542608052138,
      0xe9838452e457a926f70607f0176d7dd4b9e3f0201f10a602545197407ff1792e600611180201175df7a7,
      0x825effdcf44a495f8206bbe439886f66b2080dce2b15ad413e2020702afe1d367636c0804044dcc07666,
      0x40e7e42466d7407fddf617a2e5082281f629130b3a4776ac07ff864fb52c5333681fe2f856e6f11bc380,
      0x000000000038456dab7705c7b58081a1579803359557c202b02a4847eb25fa08205987fbd9bf47b82014]
  | _ => 0

private def rem14 : ℕ → ℕ
  | 14 => words [
      0xd216b74e5fb7d07f7b4789dee35ea203852b14f302f9e17707fc29fb9b1b0a98583859c054cbf7ff28d8,
      0xd672dd6e341fed0fc50bccff3ae07fab36a308dfbbe60200112e22777068e40e10fb0704201ee2d01fde,
      0xbe484c88000adf12d3b28eb21ffd1a265db72090c07f90fb4c32ef4d9281ff070dd2dc0834bc8e222804,
      0xef49ff53e539302ac27c47f9b6b11c3f95daf01ff173f0f2d4051c587fca23ecc5688ffe0388e1c34e9f,
      0x7f93f08c8e95627e920097fc51281eab3ac7fb7ae300cd20bb7cb8670f204814b8dc6e7fcbb8d7f6096c,
      0xeda698e8a61d60e218ba1eac418bcf91fe0ce31682324f700802285a1e2eaa2cb9a003401bbc1cf1efc8,
      0xa407830a301ff2bee3a9993f08f57fd06cc2c0cafd4821ff92565e432ae21687fd519c7a3b329b821fe4,
      0x0d7c6a47fa64572c1b0798ea1ffb0ca169920b5b40e14e31efdaf56b05c2007ac5b30c7d9044880412ad,
      0x528a00cca4a2dee3732868061cf4786fc1fb612000bd40d27aba2c077fc8bdc9160bc98811ff5eb82e87,
      0x803b101b089e248301ff757229428a6cd407ff80b3010c732d103865197e3d3ef6ca26809ea6c7273fb1,
      0x81ee27f096ac408005018504744e440200066a713247ee4c080619c048a9152e90201bae4a3611e1ab80,
      0x70320212101fe1f8bdc56aa6cd007f9565a491ec96b50387de639ea9ce0f280804f85bbc9c17f7302003,
      0x93505807f81aa452ed4be0a01ffd53b64236a3c5808021ec5f4224ba3501ff593fe33840b01007f64675,
      0x5d01ffe6b5a4dd1ade340e1b74e9630413f1502013931e60d9a414c08011dbc338c9d25c01ffc96135eb,
      0x7ff5d1a8637118d002017dbaa7e6ab7ae408036b6d01a5ff0ed81ff87e5c0288a195208058869f489ed3,
      0x358a54150de8c0804b32602aa4ecc002002b84952b7e4fd00803d39de2cd9cb060200bbbb53c61963880,
      0xa7686f4de01ffd9c1e27d7ebef407fd76915d7d8863701ff01b0756a9946f80e19e61cf4736b03701ffd,
      0xe016f807fdce8330db1337f02000c6ee3850fc4840803ddd445e14f6eb01fe1fb492c6e170640800c82f,
      0x3e03871d958c3dfa139208021949e21dd88d301ffad8d3eb8237f7207fd893b3730c6e4081ff92f206fd,
      0x7f9078ac32208fff01fdf1f02c01bd308c07fa50b158419608f81fe07d0229f6a410807fc4763e9ee501,
      0x11691f8a5081208000516bcb8ce64f020194345ffbd41de808009d3a63d602bd102006808d328fdc6b00,
      0x000000000038735a4730bd7034407fb0ab8a693c88ba41ff7ce2f48a7cf5fa07fc12e74dec9b3dd81ff9]
  | _ => 0

private def rem (k : ℕ) : Table := triangle 70 <|
  if k < 7 then rem0 k else
  if k < 14 then rem7 k else
  rem14 k

private def tree : BernsteinTree 14 14 := .leaf fun _ => ident

private def multiplier : ℤ := 3003000000

-- Check both expansions at fifteen distinct nodes.
set_option maxHeartbeats 8000000 in
-- Each node compares all 14 rows in packed form.
private theorem conversion : checkConversion 14 14 coeff controls = true := by
  apply conversion_sound
  decide +kernel

-- The two Gram products include all powers through degree fourteen.
set_option maxHeartbeats 8000000 in
-- Check the coefficients of both squares together for every pair of rows.
private theorem squares : checkSquares 14 6 controls rem facX facY multiplier = true := by
  apply squares_sound
  decide +kernel

-- Check strict dominance of all fifteen symmetric controls.
set_option maxHeartbeats 8000000 in
-- The identity congruence suffices on the whole interval.
private theorem pass : checkBernsteinTree tree rem = true := by
  apply leaf_sound
  decide +kernel

private theorem positive (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (mega9Exterior finalMid s).PosDef :=
  outer_posDef (b := 3003) (q := denom) (r := multiplier)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    blocks conversion squares pass hs (rows_eq s) (charge_eq s)

end Outside

namespace Deviation

private def denom : ℤ := 1201200000000000000000000000000000000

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
      [472537754453212995730634626366191, -57328276485722942700000000000000,
       -150735064458924289344000000000000],
      [-57328276485722942700000000000000, 101943949774201290756000000000000,
       5001618220181631048000000000000],
      [-150735064458924289344000000000000, 5001618220181631048000000000000,
       75295097915670224592000000000000]]
  | 1 => Degree8.readTable [
      [-96978467343308903352000000000000, -63036618239845611160800000000000,
       77959592794774290600000000000000],
      [-63036618239845611160800000000000, -12718246419466349361600000000000,
       22445844098578957056000000000000],
      [77959592794774290600000000000000, 22445844098578957056000000000000,
       -32508496544765553312000000000000]]
  | _ => fun _ _ => 0

private lemma project (A : Square 4) (i j : Fin 3) :
    (mega9Iotaᵀ * A * mega9Iota) i j = A i.succ j.succ := by
  fin_cases i <;> fin_cases j <;>
    simp [mega9Iota, Matrix.mul_apply, Fin.sum_univ_succ]

-- Project onto the three mean coordinates before subtracting the pair term.
set_option maxHeartbeats 2000000 in
-- The simultaneous entrywise simplification shares the rational calculations.
private theorem charge_eq (s : ℝ) :
    short 3 3 charge denom s = mega9KD finalMid (2 * s) := by
  rw [← Matrix.ext_iff]
  simp only [mega9KD, Matrix.sub_apply, project]
  simp only [Matrix.sub_apply, mega9KStar, mega9P, mega9Z, mega9J,
    mega9Fee, mega9Border, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Fin.sum_univ_succ]
  norm_num [Fin.forall_fin_succ, short, cubic, charge, denom, Degree8.readTable]
  norm_num [finalMid, scaled, mega9Den, Degree8.readTable]
  repeat' apply And.intro
  all_goals ring

-- Identify the nine rows of the map in the cubic Chebyshev basis.
set_option maxHeartbeats 1000000 in
-- Expand all nine rows at once to share reductions of the zero entries.
private theorem rows_eq (s : ℝ) : short 9 3 rows rowDen s = mega9Wd finalMid.c (2 * s) := by
  rw [← Matrix.ext_iff]
  rw [finalMid_params_valid.1]
  simp only [Fin.forall_fin_succ]
  norm_num [short, cubic, rows, rowDen, Degree8.readTable, mega9Wd, mega9W]

private def cross : ℕ → Table
  | 0 => Degree8.readTable [
      [60506432007529717010201400000000000, 22183319266858511770488480000000000,
       -6856606287491781603963180000000000],
      [-17088913745429711936901150000000000, 3358289065568241001317120000000000,
       -791663341145502937883772000000000],
      [-715819414285803052227502500000000, -1198229069768765031819822000000000,
       679379772826866723587976000000000],
      [-17164910830435392784960200000000, 540986330068275234709566000000000,
       -1067691934534893458494704000000000],
      [260314048270141691073748500000000000, 30926313808204224511701600000000000,
       -6390604121636030285049060000000000],
      [454605515609175942607596000000000000, -9001918884416764368862800000000000,
       28154111888183612530999800000000000],
      [14579204049415064424565200000000000, 378903724454003099695344000000000000,
       -6979957704413714791030260000000000],
      [19922762406026957411134200000000000, -6979957704413714791030260000000000,
       349749344204796084299751000000000000],
      [-333485322083177227386423000000000000, -94324491735327315173712000000000000,
       32925397928626620479462400000000000]]
  | _ => fun _ _ => 0

private def bottom : ℕ → Table
  | 0 => Degree8.readTable [
      [320397676799698637337631600777801191, 8600305890656494619615259554305000,
       11664970384124855241355773162000700],
      [8600305890656494619615259554305000, 225157884315944103827875618846800000,
       -4142972356783939972080209862440000],
      [11664970384124855241355773162000700, -4142972356783939972080209862440000,
       207812574104093483688620807810460000]]
  | 1 => Degree8.readTable [
      [-96978467343308903352000000000000, -63036618239845611160800000000000,
       77959592794774290600000000000000],
      [-63036618239845611160800000000000, -12718246419466349361600000000000,
       22445844098578957056000000000000],
      [77959592794774290600000000000000, 22445844098578957056000000000000,
       -32508496544765553312000000000000]]
  | _ => fun _ _ => 0

-- Compute the off-diagonal block and the sum of the charge and the quadratic form.
set_option maxHeartbeats 4000000 in
-- This compares all fifteen Chebyshev coefficients at every entry of both blocks.
private theorem blocks : checkBlocks 3 rows charge cross bottom denom = true := by
  decide +kernel

private def coeff := surround 1201200000000 cross bottom

private def border0 : ℕ → ℕ
  | 0 => words [
      0x16ba69e98cd4c028bd2f4f007cb57395a43089647746e14abc54008ba7328a2362f50733a1ccc9ea3000,
      0x48aed1e2d4dd4ac000b222793650411471a8544cf843c8007fff27592e8b7c196249167e7dbe007fdcb5,
      0x18c392a9900083d6449d3ac40c214c9da22d17b00082cecf6cf82177d1c739d9f95e2000d78dc84c0795,
      0xde00008445b8da639e914c130d1620ca4000bdb99b430fc360b784dc141b362de73fc5e77899cb322498,
      0x801aac351be381358035ad5fbcec007fc4ec391016fefe925ad3da0bb40080a5939136630a13b5cfdbb6,
      0x5c6c7c63a747c831d23f00007e442bcf570914c77d474f64b4e00085f4c8f55fe0a5b4b11dc011ffc000,
      0xfba14fb7a5293613e86dd571897b9e73d6d835d5ad5b00007ea7dc8c467805cd15dea99d157800c8f965,
      0x11404d9e28007eadf1763313de0f55a601b6bb4800ab5dc490dc7861b5a85222a1df788081ab22c16343,
      0xec18007fcb5bd54b92d0e06fdf594d1aa00080217efa70a49fde624eaf7dc150007fd8f7cdc88915a25c,
      0x7ea7dc8c467805cd15dea99d157800856c1ad9dd8ddffffa0221163db0007ec4eb3c6814c9db522ba336,
      0xa31c07ece1f182b82ff9113c865758f28b274f7ab591fba4980000c35bf9592b57cb3daa0658b6617000,
      0x000000000000000000a8078dc295bb0761539838e81229607f32a107e50df1952c6710a79a4bc0823b48]
  | 1 => words [
      0x16ba69e98cd4c028bd2f4f007cb57395a43089647746e14abc54008ba7328a2362f50733a1ccc9ea3000,
      0x48aed1e2d4dd4ac000b222793650411471a8544cf843c8007fff27592e8b7c196249167e7dbe007fdcb5,
      0x18c392a9900083d6449d3ac40c214c9da22d17b00082cecf6cf82177d1c739d9f95e2000d78dc84c0795,
      0xde00008445b8da639e914c130d1620ca4000bdb8ec662854e0a5204b7d1085ade73fc5e77899cb322498,
      0x801aac351be381358035ad5fbcec007fc4ec391016fefe925ad3da0bb40080a5939136630a13b5cfdbb6,
      0x5c6c7c63a747c831d23f00007e442bcf570914c77d474f64b4e00085f4c8f55fe0a5b4b11dc011ffc000,
      0xd1339f4eea9cc4d3e86dd571897b9e73d6d835d5ad5b00007ea7dc8c467805cd15dea99d157800c8f965,
      0x11404d9e28007eadf1763313de0f55a601b6bb4800ab5dada22a58ca0e84c2e9addcf88081aab117ea9f,
      0xec18007fcb5bd54b92d0e06fdf594d1aa00080217efa70a49fde624eaf7dc150007fd8f7cdc88915a25c,
      0x7ea7dc8c467805cd15dea99d157800856c1ad9dd8ddffffa0221163db0007ec4eb3c6814c9db522ba336,
      0x34f8900ebc932bbe8372913c865758f28b274f7ab591fba4980000c35bf9592b57cb3daa0658b6617000,
      0x000000000000000000a8075324c84a3401a46a7a60ac29607f32c980d059ac5ec3483b66ea4bc0823bd5]
  | 2 => words [
      0x16ba69e98cd4c028bd2f4f007cb57395a43089647746e14abc54008ba7328a2362f50733a1ccc9ea3000,
      0x48aed1e2d4dd4ac000b222793650411471a8544cf843c8007fff27592e8b7c196249167e7dbe007fdcb5,
      0x18c392a9900083d6449d3ac40c214c9da22d17b00082cecf6cf82177d1c739d9f95e2000d78dc84c0795,
      0xde00008445b8da639e914c130d1620ca4000bdb83d8940e66092bbbae605d52de73fc5e77899cb322498,
      0x801aac351be381358035ad5fbcec007fc4ec391016fefe925ad3da0bb40080a5939136630a13b5cfdbb6,
      0x5c6c7c63a747c831d23f00007e442bcf570914c77d474f64b4e00085f4c8f55fe0a5b4b11dc011ffc000,
      0xa6c5eee630105393e86dd571897b9e73d6d835d5ad5b00007ea7dc8c467805cd15dea99d157800c8f965,
      0x11404d9e28007eadf1763313de0f55a601b6bb4800ab5d96b3783932676133b0b9da788081aa3f6e71fb,
      0xec18007fcb5bd54b92d0e06fdf594d1aa00080217efa70a49fde624eaf7dc150007fd8f7cdc88915a25c,
      0x7ea7dc8c467805cd15dea99d157800856c1ad9dd8ddffffa0221163db0007ec4eb3c6814c9db522ba336,
      0xc6d518309734d4c4d6ec113c865758f28b274f7ab591fba4980000c35bf9592b57cb3daa0658b6617000,
      0x000000000000000000a8071886fad960a1f53cbbd94629607f32f1f9bba567285a2966263a4bc0823c61]
  | 3 => words [
      0x16ba69e98cd4c028bd2f4f007cb57395a43089647746e14abc54008ba7328a2362f50733a1ccc9ea3000,
      0x48aed1e2d4dd4ac000b222793650411471a8544cf843c8007fff27592e8b7c196249167e7dbe007fdcb5,
      0x18c392a9900083d6449d3ac40c214c9da22d17b00082cecf6cf82177d1c739d9f95e2000d78dc84c0795,
      0xde00008445b8da639e914c130d1620ca4000bdb78eac5977e080572a4efb24ade73fc5e77899cb322498,
      0x801aac351be381358035ad5fbcec007fc4ec391016fefe925ad3da0bb40080a5939136630a13b5cfdbb6,
      0x5c6c7c63a747c831d23f00007e442bcf570914c77d474f64b4e00085f4c8f55fe0a5b4b11dc011ffc000,
      0x7c583e7d7583e253e86dd571897b9e73d6d835d5ad5b00007ea7dc8c467805cd15dea99d157800c8f965,
      0x11404d9e28007eadf1763313de0f55a601b6bb4800ab5d7fc4c6199ac03da477c5d7f88081a9cdc4f957,
      0xec18007fcb5bd54b92d0e06fdf594d1aa00080217efa70a49fde624eaf7dc150007fd8f7cdc88915a25c,
      0x7ea7dc8c467805cd15dea99d157800856c1ad9dd8ddffffa0221163db0007ec4eb3c6814c9db522ba336,
      0x58b1a05271d67dcb2a65913c865758f28b274f7ab591fba4980000c35bf9592b57cb3daa0658b6617000,
      0x000000000000000000a806dde92d688d42460efd51e029607f331a72a6f121f1f10a90e58a4bc0823cee]
  | 4 => words [
      0x16ba69e98cd4c028bd2f4f007cb57395a43089647746e14abc54008ba7328a2362f50733a1ccc9ea3000,
      0x48aed1e2d4dd4ac000b222793650411471a8544cf843c8007fff27592e8b7c196249167e7dbe007fdcb5,
      0x18c392a9900083d6449d3ac40c214c9da22d17b00082cecf6cf82177d1c739d9f95e2000d78dc84c0795,
      0xde00008445b8da639e914c130d1620ca4000bdb6dfcf7209606df299b7f0742de73fc5e77899cb322498,
      0x801aac351be381358035ad5fbcec007fc4ec391016fefe925ad3da0bb40080a5939136630a13b5cfdbb6,
      0x5c6c7c63a747c831d23f00007e442bcf570914c77d474f64b4e00085f4c8f55fe0a5b4b11dc011ffc000,
      0x51ea8e14baf77113e86dd571897b9e73d6d835d5ad5b00007ea7dc8c467805cd15dea99d157800c8f965,
      0x11404d9e28007eadf1763313de0f55a601b6bb4800ab5d68d613fa03191a153ed1d5788081a95c1b80b3,
      0xec18007fcb5bd54b92d0e06fdf594d1aa00080217efa70a49fde624eaf7dc150007fd8f7cdc88915a25c,
      0x7ea7dc8c467805cd15dea99d157800856c1ad9dd8ddffffa0221163db0007ec4eb3c6814c9db522ba336,
      0xea8e28744c7826d17ddf113c865758f28b274f7ab591fba4980000c35bf9592b57cb3daa0658b6617000,
      0x000000000000000000a806a34b5ff7b9e296e13eca7a29607f3342eb923cdcbb87ebbba4da4bc0823d7a]
  | 5 => words [
      0x16ba69e98cd4c028bd2f4f007cb57395a43089647746e14abc54008ba7328a2362f50733a1ccc9ea3000,
      0x48aed1e2d4dd4ac000b222793650411471a8544cf843c8007fff27592e8b7c196249167e7dbe007fdcb5,
      0x18c392a9900083d6449d3ac40c214c9da22d17b00082cecf6cf82177d1c739d9f95e2000d78dc84c0795,
      0xde00008445b8da639e914c130d1620ca4000bdb630f28a9ae05b8e0920e5c3ade73fc5e77899cb322498,
      0x801aac351be381358035ad5fbcec007fc4ec391016fefe925ad3da0bb40080a5939136630a13b5cfdbb6,
      0x5c6c7c63a747c831d23f00007e442bcf570914c77d474f64b4e00085f4c8f55fe0a5b4b11dc011ffc000,
      0x277cddac006affd3e86dd571897b9e73d6d835d5ad5b00007ea7dc8c467805cd15dea99d157800c8f965,
      0x11404d9e28007eadf1763313de0f55a601b6bb4800ab5d51e761da6b71f68605ddd2f88081a8ea72080f,
      0xec18007fcb5bd54b92d0e06fdf594d1aa00080217efa70a49fde624eaf7dc150007fd8f7cdc88915a25c,
      0x7ea7dc8c467805cd15dea99d157800856c1ad9dd8ddffffa0221163db0007ec4eb3c6814c9db522ba336,
      0x7c6ab0962719cfd7d158913c865758f28b274f7ab591fba4980000c35bf9592b57cb3daa0658b6617000,
      0x000000000000000000a80668ad9286e682e7b380431429607f336b647d8897851ecce6642a4bc0823e07]
  | 6 => words [
      0x16ba69e98cd4c028bd2f4f007cb57395a43089647746e14abc54008ba7328a2362f50733a1ccc9ea3000,
      0x48aed1e2d4dd4ac000b222793650411471a8544cf843c8007fff27592e8b7c196249167e7dbe007fdcb5,
      0x18c392a9900083d6449d3ac40c214c9da22d17b00082cecf6cf82177d1c739d9f95e2000d78dc84c0795,
      0xde00008445b8da639e914c130d1620ca4000bdb58215a32c6049297889db132de73fc5e77899cb322498,
      0x801aac351be381358035ad5fbcec007fc4ec391016fefe925ad3da0bb40080a5939136630a13b5cfdbb6,
      0x5c6c7c63a747c831d23f00007e442bcf570914c77d474f64b4e00085f4c8f55fe0a5b4b11dc011ffc000,
      0xfd0f2d4345de8e93e86dd571897b9e73d6d835d5ad5b00007ea7dc8c467805cd15dea99d157800c8f965,
      0x11404d9e28007eadf1763313de0f55a601b6bb4800ab5d3af8afbad3cad2f6cce9d0788081a878c88f6a,
      0xec18007fcb5bd54b92d0e06fdf594d1aa00080217efa70a49fde624eaf7dc150007fd8f7cdc88915a25c,
      0x7ea7dc8c467805cd15dea99d157800856c1ad9dd8ddffffa0221163db0007ec4eb3c6814c9db522ba336,
      0x0e4738b801bb78de24d2113c865758f28b274f7ab591fba4980000c35bf9592b57cb3daa0658b6617000,
      0x000000000000000000a8062e0fc51613233885c1bbae29607f3393dd68d4524eb5ae11237a4bc0823e94]
  | 7 => words [
      0x16ba69e98cd4c028bd2f4f007cb57395a43089647746e14abc54008ba7328a2362f50733a1ccc9ea3000,
      0x48aed1e2d4dd4ac000b222793650411471a8544cf843c8007fff27592e8b7c196249167e7dbe007fdcb5,
      0x18c392a9900083d6449d3ac40c214c9da22d17b00082cecf6cf82177d1c739d9f95e2000d78dc84c0795,
      0xde00008445b8da639e914c130d1620ca4000bdb4d338bbbde036c4e7f2d062ade73fc5e77899cb322498,
      0x801aac351be381358035ad5fbcec007fc4ec391016fefe925ad3da0bb40080a5939136630a13b5cfdbb6,
      0x5c6c7c63a747c831d23f00007e442bcf570914c77d474f64b4e00085f4c8f55fe0a5b4b11dc011ffc000,
      0xd2a17cda8b521d53e86dd571897b9e73d6d835d5ad5b00007ea7dc8c467805cd15dea99d157800c8f965,
      0x11404d9e28007eadf1763313de0f55a601b6bb4800ab5d2409fd9b3c23af6793f5cdf88081a8071f16c6,
      0xec18007fcb5bd54b92d0e06fdf594d1aa00080217efa70a49fde624eaf7dc150007fd8f7cdc88915a25c,
      0x7ea7dc8c467805cd15dea99d157800856c1ad9dd8ddffffa0221163db0007ec4eb3c6814c9db522ba336,
      0xa023c0d9dc5d21e4784b913c865758f28b274f7ab591fba4980000c35bf9592b57cb3daa0658b6617000,
      0x000000000000000000a805f371f7a53fc3895803344829607f33bc5654200d184c8f3be2ca4bc0823f20]
  | 8 => words [
      0x16ba69e98cd4c028bd2f4f007cb57395a43089647746e14abc54008ba7328a2362f50733a1ccc9ea3000,
      0x48aed1e2d4dd4ac000b222793650411471a8544cf843c8007fff27592e8b7c196249167e7dbe007fdcb5,
      0x18c392a9900083d6449d3ac40c214c9da22d17b00082cecf6cf82177d1c739d9f95e2000d78dc84c0795,
      0xde00008445b8da639e914c130d1620ca4000bdb4245bd44f602460575bc5b22de73fc5e77899cb322498,
      0x801aac351be381358035ad5fbcec007fc4ec391016fefe925ad3da0bb40080a5939136630a13b5cfdbb6,
      0x5c6c7c63a747c831d23f00007e442bcf570914c77d474f64b4e00085f4c8f55fe0a5b4b11dc011ffc000,
      0xa833cc71d0c5ac13e86dd571897b9e73d6d835d5ad5b00007ea7dc8c467805cd15dea99d157800c8f965,
      0x11404d9e28007eadf1763313de0f55a601b6bb4800ab5d0d1b4b7ba47c8bd85b01cb788081a795759e22,
      0xec18007fcb5bd54b92d0e06fdf594d1aa00080217efa70a49fde624eaf7dc150007fd8f7cdc88915a25c,
      0x7ea7dc8c467805cd15dea99d157800856c1ad9dd8ddffffa0221163db0007ec4eb3c6814c9db522ba336,
      0x320048fbb6fecaeacbc5113c865758f28b274f7ab591fba4980000c35bf9592b57cb3daa0658b6617000,
      0x000000000000000000a805b8d42a346c63da2a44ace229607f33e4cf3f6bc7e1e37066a21a4bc0823fad]
  | 9 => words [
      0x16ba69e98cd4c028bd2f4f007cb57395a43089647746e14abc54008ba7328a2362f50733a1ccc9ea3000,
      0x48aed1e2d4dd4ac000b222793650411471a8544cf843c8007fff27592e8b7c196249167e7dbe007fdcb5,
      0x18c392a9900083d6449d3ac40c214c9da22d17b00082cecf6cf82177d1c739d9f95e2000d78dc84c0795,
      0xde00008445b8da639e914c130d1620ca4000bdb3757eece0e011fbc6c4bb01ade73fc5e77899cb322498,
      0x801aac351be381358035ad5fbcec007fc4ec391016fefe925ad3da0bb40080a5939136630a13b5cfdbb6,
      0x5c6c7c63a747c831d23f00007e442bcf570914c77d474f64b4e00085f4c8f55fe0a5b4b11dc011ffc000,
      0x7dc61c0916393ad3e86dd571897b9e73d6d835d5ad5b00007ea7dc8c467805cd15dea99d157800c8f965,
      0x11404d9e28007eadf1763313de0f55a601b6bb4800ab5cf62c995c0cd56849220dc8f88081a723cc257e,
      0xec18007fcb5bd54b92d0e06fdf594d1aa00080217efa70a49fde624eaf7dc150007fd8f7cdc88915a25c,
      0x7ea7dc8c467805cd15dea99d157800856c1ad9dd8ddffffa0221163db0007ec4eb3c6814c9db522ba336,
      0xc3dcd11d91a073f11f3e913c865758f28b274f7ab591fba4980000c35bf9592b57cb3daa0658b6617000,
      0x000000000000000000a8057e365cc399042afc86257c29607f340d482ab782ab7a5191616a4bc0824039]
  | 10 => words [
      0x16ba69e98cd4c028bd2f4f007cb57395a43089647746e14abc54008ba7328a2362f50733a1ccc9ea3000,
      0x48aed1e2d4dd4ac000b222793650411471a8544cf843c8007fff27592e8b7c196249167e7dbe007fdcb5,
      0x18c392a9900083d6449d3ac40c214c9da22d17b00082cecf6cf82177d1c739d9f95e2000d78dc84c0795,
      0xde00008445b8da639e914c130d1620ca4000bdb2c6a205725fff97362db0512de73fc5e77899cb322498,
      0x801aac351be381358035ad5fbcec007fc4ec391016fefe925ad3da0bb40080a5939136630a13b5cfdbb6,
      0x5c6c7c63a747c831d23f00007e442bcf570914c77d474f64b4e00085f4c8f55fe0a5b4b11dc011ffc000,
      0x53586ba05bacc993e86dd571897b9e73d6d835d5ad5b00007ea7dc8c467805cd15dea99d157800c8f965,
      0x11404d9e28007eadf1763313de0f55a601b6bb4800ab5cdf3de73c752e44b9e919c6788081a6b222acda,
      0xec18007fcb5bd54b92d0e06fdf594d1aa00080217efa70a49fde624eaf7dc150007fd8f7cdc88915a25c,
      0x7ea7dc8c467805cd15dea99d157800856c1ad9dd8ddffffa0221163db0007ec4eb3c6814c9db522ba336,
      0x55b9593f6c421cf772b8113c865758f28b274f7ab591fba4980000c35bf9592b57cb3daa0658b6617000,
      0x000000000000000000a80543988f52c5a47bcec79e1629607f3435c116033d751132bc20ba4bc08240c6]
  | 11 => words [
      0x16ba69e98cd4c028bd2f4f007cb57395a43089647746e14abc54008ba7328a2362f50733a1ccc9ea3000,
      0x48aed1e2d4dd4ac000b222793650411471a8544cf843c8007fff27592e8b7c196249167e7dbe007fdcb5,
      0x18c392a9900083d6449d3ac40c214c9da22d17b00082cecf6cf82177d1c739d9f95e2000d78dc84c0795,
      0xde00008445b8da639e914c130d1620ca4000bdb217c51e03dfed32a596a5a0ade73fc5e77899cb322498,
      0x801aac351be381358035ad5fbcec007fc4ec391016fefe925ad3da0bb40080a5939136630a13b5cfdbb6,
      0x5c6c7c63a747c831d23f00007e442bcf570914c77d474f64b4e00085f4c8f55fe0a5b4b11dc011ffc000,
      0x28eabb37a1205853e86dd571897b9e73d6d835d5ad5b00007ea7dc8c467805cd15dea99d157800c8f965,
      0x11404d9e28007eadf1763313de0f55a601b6bb4800ab5cc84f351cdd87212ab025c3f88081a640793436,
      0xec18007fcb5bd54b92d0e06fdf594d1aa00080217efa70a49fde624eaf7dc150007fd8f7cdc88915a25c,
      0x7ea7dc8c467805cd15dea99d157800856c1ad9dd8ddffffa0221163db0007ec4eb3c6814c9db522ba336,
      0xe795e16146e3c5fdc631913c865758f28b274f7ab591fba4980000c35bf9592b57cb3daa0658b6617000,
      0x000000000000000000a80508fac1e1f244cca10916b029607f345e3a014ef83ea813e6e00a4bc0824152]
  | 12 => words [
      0x16ba69e98cd4c028bd2f4f007cb57395a43089647746e14abc54008ba7328a2362f50733a1ccc9ea3000,
      0x48aed1e2d4dd4ac000b222793650411471a8544cf843c8007fff27592e8b7c196249167e7dbe007fdcb5,
      0x18c392a9900083d6449d3ac40c214c9da22d17b00082cecf6cf82177d1c739d9f95e2000d78dc84c0795,
      0xde00008445b8da639e914c130d1620ca4000bdb168e836955fdace14ff9af02de73fc5e77899cb322498,
      0x801aac351be381358035ad5fbcec007fc4ec391016fefe925ad3da0bb40080a5939136630a13b5cfdbb6,
      0x5c6c7c63a747c831d23f00007e442bcf570914c77d474f64b4e00085f4c8f55fe0a5b4b11dc011ffc000,
      0xfe7d0acee693e713e86dd571897b9e73d6d835d5ad5b00007ea7dc8c467805cd15dea99d157800c8f965,
      0x11404d9e28007eadf1763313de0f55a601b6bb4800ab5cb16082fd45dffd9b7731c1788081a5cecfbb91,
      0xec18007fcb5bd54b92d0e06fdf594d1aa00080217efa70a49fde624eaf7dc150007fd8f7cdc88915a25c,
      0x7ea7dc8c467805cd15dea99d157800856c1ad9dd8ddffffa0221163db0007ec4eb3c6814c9db522ba336,
      0x7972698321856f0419ab113c865758f28b274f7ab591fba4980000c35bf9592b57cb3daa0658b6617000,
      0x000000000000000000a804ce5cf4711ee51d734a8f4a29607f3486b2ec9ab3083ef5119f5a4bc08241df]
  | _ => 0

private def border13 : ℕ → ℕ
  | 13 => words [
      0x16ba69e98cd4c028bd2f4f007cb57395a43089647746e14abc54008ba7328a2362f50733a1ccc9ea3000,
      0x48aed1e2d4dd4ac000b222793650411471a8544cf843c8007fff27592e8b7c196249167e7dbe007fdcb5,
      0x18c392a9900083d6449d3ac40c214c9da22d17b00082cecf6cf82177d1c739d9f95e2000d78dc84c0795,
      0xde00008445b8da639e914c130d1620ca4000bdb0ba0b4f26dfc8698468903fade73fc5e77899cb322498,
      0x801aac351be381358035ad5fbcec007fc4ec391016fefe925ad3da0bb40080a5939136630a13b5cfdbb6,
      0x5c6c7c63a747c831d23f00007e442bcf570914c77d474f64b4e00085f4c8f55fe0a5b4b11dc011ffc000,
      0xd40f5a662c0775d3e86dd571897b9e73d6d835d5ad5b00007ea7dc8c467805cd15dea99d157800c8f965,
      0x11404d9e28007eadf1763313de0f55a601b6bb4800ab5c9a71d0ddae38da0c3e3dbef88081a55d2642ed,
      0xec18007fcb5bd54b92d0e06fdf594d1aa00080217efa70a49fde624eaf7dc150007fd8f7cdc88915a25c,
      0x7ea7dc8c467805cd15dea99d157800856c1ad9dd8ddffffa0221163db0007ec4eb3c6814c9db522ba336,
      0x0b4ef1a4fc27180a6d24913c865758f28b274f7ab591fba4980000c35bf9592b57cb3daa0658b6617000,
      0x000000000000000000a80493bf27004b856e458c07e429607f34af2bd7e66dd1d5d63c5eaa4bc082426c]
  | 14 => words [
      0x16ba69e98cd4c028bd2f4f007cb57395a43089647746e14abc54008ba7328a2362f50733a1ccc9ea3000,
      0x48aed1e2d4dd4ac000b222793650411471a8544cf843c8007fff27592e8b7c196249167e7dbe007fdcb5,
      0x18c392a9900083d6449d3ac40c214c9da22d17b00082cecf6cf82177d1c739d9f95e2000d78dc84c0795,
      0xde00008445b8da639e914c130d1620ca4000bdb00b2e67b85fb604f3d1858f2de73fc5e77899cb322498,
      0x801aac351be381358035ad5fbcec007fc4ec391016fefe925ad3da0bb40080a5939136630a13b5cfdbb6,
      0x5c6c7c63a747c831d23f00007e442bcf570914c77d474f64b4e00085f4c8f55fe0a5b4b11dc011ffc000,
      0xa9a1a9fd717b0493e86dd571897b9e73d6d835d5ad5b00007ea7dc8c467805cd15dea99d157800c8f965,
      0x11404d9e28007eadf1763313de0f55a601b6bb4800ab5c83831ebe1691b67d0549bc788081a4eb7cca49,
      0xec18007fcb5bd54b92d0e06fdf594d1aa00080217efa70a49fde624eaf7dc150007fd8f7cdc88915a25c,
      0x7ea7dc8c467805cd15dea99d157800856c1ad9dd8ddffffa0221163db0007ec4eb3c6814c9db522ba336,
      0x9d2b79c6d6c8c110c09e113c865758f28b274f7ab591fba4980000c35bf9592b57cb3daa0658b6617000,
      0x000000000000000000a8045921598f7825bf17cd807e29607f34d7a4c332289b6cb7671dfa4bc08242f8]
  | _ => 0

private def border (k : ℕ) : Table := borderControls 120 <|
  if k < 13 then border0 k else
  border13 k

private def controls := assemble 400000000 border

private def facX0 : ℕ → ℕ
  | 0 => words [
      0x0008d541affffb23f5a60000995f7dc00004348697fffc7bea1f00016113ad60001fe5e22bfff3d991ea,
      0x369fbb90002ce671b9fff9a53d10bfff8c464fc7ffffee0954ffffdda61f9ffffe23bf1c000e21657f80,
      0x529c8ffffc3cba0e0001fe06a5bfffd81d65e7ffff28982500000022fa60000c5b993c0006764e097ffb,
      0x110ffffc9569e2000015e681bfff735eacf8006a7fade6fff875ed2d60000e62027c00003aa1928000c2,
      0x0fffdcfa9c4dfff5374bcb3fff48310267ffeafd3340fffff070119fffcc14711c000efa4c0e800015b3,
      0xfffdc81b5e00012c94d540002628ec97ffff6bbd9cffffe66e47e0000f470f9c00056bf5477ff5e348ca,
      0xfbc6200dfffd881ba43ffd759cee87fff805d9eb0001427835a0001a5915ac0001d91372800052b91e6f,
      0xde149e0001f101d5c00014285a87fffe222f7d0002a8795c60000bd3f8440000d94f6a80001325006fff,
      0xa5d9ffff9e5b953ffffd431987ffffee2ed500000306865ffebd9c9153ffe984a97f7fff82f102f00003,
      0xe200018f8eb13fffca6aff77ffff6a2ec900008060e8e0000edad16bfffd120db87ffff677fb6ffffef6,
      0xffffb15b91c0000f92c3b7ffff81822f00000ce3735ffffe1748b3fffff94c167fffff7377efff53ee42,
      0x00206c573fffff03d937ffacf40a2d00001831b8dfffe0761b3c0000b62ed780000d09832ffffe8235a1,
      0x491a4940009f0749e80005b85bd8fffa0b48e5dfff494362a40025ddad56800008e98f0fffffc5080600,
      0x5ae1bfffb20b52c8000178418affffe17b63e000089025f3ffcf3999697fffb1fa50100016d5a1860001,
      0x44c00073f803a80000af323affffcb87ee1fff3dcbef8bfff10cfc097fffab2be470000f7ed20a0002d9,
      0xbfffe3461187ffffc65acf00004d8298a000080c36c3fffe36a09480000695acafffff59e491ffff10d2,
      0x0008cc60f800000ee3e8ffffd8037ca0000046ff04000000b10a8000001a154fff99ba612a0000dbb5b1,
      0x002d17f7ffceabf16700000e556f9fffeda91f3400005d9003800004bcc36ffffe58a6adffffd4e52340,
      0x0000000000000000000000000000000000000000000000007ffff148675000008a127a00002d76194000]
  | 1 => words [
      0xfced36451001b4b27aa5ffc9388a9dbffdd8c03d2800ac0fad50ff71b41f115ff182be3ed40413a86b9d,
      0x3ac6518ff661e56d260118a2c52d4016bb76e96800218a2fb5000826a30fa00135495e8bfb1514b2917f,
      0xdf45d0005213ff49ffbcca78e84000af5715e80028305bf100026ae8d55ffb6657b56bfeb93061168095,
      0xc43000755aba29fff36e3f1a401399c99de7f1c86b10e3016b4ea54ddff90b120bac0020f5ac9d7fe8cd,
      0x50024d901f0e01c9bb9cecc01b56afc79802e1be9397000a401d21a008730f018bfdab74aaf17ffd795d,
      0xffff16a1d1ffc96dd41bbffd5b7dd3280009c162250003cd58281ffe18f5fd5bff2952c25a81820d2bfa,
      0xbda508be01243b61cbc0dd1466b69802a2748f40ffb4629c651ff6664aa70bff8832a2617ff21517d94f,
      0x7c5e29ff516183e8bff9134df607fdb2f044b0ff66eab34ddfee1abe69f3ff8d851c0f7ff7553a2f5001,
      0x150a0026f1f5744000801472c8000855ba78fffe965528a0722b3655140816ee463a802bbec039affef7,
      0x69ff76bbfbc8401253a0a848002a32fbd0ffd1f0b86c5ffb0fa8876c010e03106780059e561350002059,
      0x001a69e701bffa9a716f680004734ab4ffff1bc15060001da71bebffff667ef4800013f9b5103d2f05a5,
      0xfbcb4b69c0000368f0c81d85839ac2fff76cfc3a200b0f7e0fe3ffc4c329c67ffc66efac9000d85311f6,
      0x95e4133fca5b981367fe0fb03209022177202e204168bdd3bbf29af42bde7fff697693cfffff823065ff,
      0x7114401bb7fff247ffbd1f8b490002c801c25ffe10946efc11598e1fb1801c1ee080cff7d0d0b209ff7c,
      0x09bfd6c6e72d47ffc1c7c5310012a3abf1e04505f9f3940550ec4581801e2ac3f1affa7f0c3435fefcbe,
      0x400a35fe12c800147fa414ffe47e756e1ffd2325e93400a29b682e7ffe5f454f70002710dd5e0053e682,
      0xfcdebd99a7fffca4d771000de7cb3edfffd964727bffffb2a6a17ffff68e3fd0245ac797bdffb1e88a1f,
      0xf107f8881188e2c926fffae75adee006850076fbffdeb116707ffe506b33d00095890c6a000f5b539b3f,
      0x000000000000000000000000000000000000000000000000800506f79fefffd6ee109dfff0dca909bfff]
  | 2 => words [
      0x21b2fdccafed58bd26ee02544682c3c017280d5957fa9286965d064fa43f03209f17d8e6f3d3075371bf,
      0x3fcaed302c199ec81df99966ba66bf3b887baa67fdfdc373f2ffc9e379739ff12130100435b3a6679980,
      0x572bcfff8a7d3b7e0067fed4aa4055a474dd17feeebabd16ffd47baa17a038db6520d4082806af927ea8,
      0x6aaffd255c12d200523eac433f9928e5d7883f8babbdd0f52eb0772c601563d2d7bbfb8d64586d80178e,
      0x0fe630f45635f2461a9d21bf2ab81a21e7f274dae0faff888224a01fce0a3be7ec101af831d2800b3579,
      0x005eb5b2d201481631b3401e10ebfc57fffe5ce328ffdc7c8ab1a0115367791405ec0e63b67458ef6499,
      0x8a64f791f13d335589b6e4371c1dc7e601d428b501c534375660757699bcac03dc985a248052864f7990,
      0x3f88ce0781496a85c04b9770d9582a0206cd91033d7d33b6e0f7745e280c0605601021806ed62ed8cfea,
      0xd441fe89e451ff3ffbd7308f07ffa1b808b700104a33b11b18dd02600ba6caaac6607e206aa16ad00a58,
      0x2605cae7ba48bf3b81776b67fe50a4b38f01fa6ff81060359484eefbf45824d37c7fc75d4d5aeffef1e6,
      0xfee1a31b8b403afdb16d580025650056fffbd9d34e1fffc31b1ce4000ef06d9d7fffda96c30d5edaaf13,
      0x1af257f3c00094ef30b6bb4030af39005eb646151f87085297bc026bea9bd780256ab5bc4ff5ea55c7b1,
      0x7da817c2363ed3246814e41acf22e893f4d42add2efda4d5e493471092d7800086999410004f3cd01600,
      0xed2ebecf01ba98f801d424a8f100156e8c3ba010f5b6aa03410985cd4a7ec771052db05a9c4faaaa061a,
      0x3f41c5735bde8802abc9a740ff3318b7689d08da1975f3c57fec85f07eb4048923703c7e1044460b23bd,
      0x3f8faf2ff6f7ff1e6ed31d012e0e424c601f82fbe413f9030b2862800a10cb0e6fff2e0e42e9fc716aa5,
      0x22748db908000f9c558cff6a6ee695e0023bc316540003f16dba800069c9344e7019130e9e035aeaaee2,
      0x98fe0bf73f1e2fce650038121fdbdfb847aacb6c016eeff89a801290b1a72ff99d953da9ff56b2db3640,
      0x0000000000000000000000000000000000000000000000007fcaf29c6ff0016ba85ac2009b46b1b4c000]
  | 3 => words [
      0x97e48ce83037c5ebbea1f91ec8f471bfdf431fdfa7f8a43aaf3eedd78c72619e3789257c548a34bd93e9,
      0x1d8fe0efe7dc488f5e0d737c4bc7c25ead4ece180811494b17003c6dc5cf6028a945cec35e5ae285997f,
      0xc1b48fff1ca8cd8200b623405ebe8516d6d008029c6fe149009bf2b9951f4ae039cec3edbba045597fec,
      0xb470065e35ed41ff14ea7f5b40b28c763f07befa553df51c7ef88da2e014d58986141454e75cb3804f20,
      0x10454b4fe9a224004c07d94229ff4a2c48103caff6f901861fbacfa06350bd7cbbd97dfd0f6d7ff34072,
      0xfe83a57081fdc061fcc9bfae4fdd4337ffbb9cfde5005e1572c75fccf544b053f1d0c2b3559e4f8acbef,
      0xa1b28386305c6389325a62e25e24a84640717604fe3b8e1b691e89728c512bf894aab14d7f6bb27bdecf,
      0xe9d2d5e974e9d084bf1fd6dda52783e4396ab2fe8fc8a94eddcd32ecbb6beca0a9d8957e9833166c3045,
      0xe18603c79de26cc009d749794800f744caa4ffd50d60712eb9f567648d0ad512778c8598a53c58afe2a6,
      0x41eecd86a6e3424444a3c22804e2bcb436fa0eb8aad6df606db454bc2310e8b9548096acda84b0038cd5,
      0x03544eafafbf4fce07ae67ff5d224301001d25ef6f20006573373bffcbde35f97fff35b8cf37e3a913c4,
      0xc83043fbbffd5ecd2d6bce47e4b9ecfee2893c6621696c17044bf90647406c7f9215a227901f8306b65a,
      0x13a52ab996584a2b17c220c02cef4640f7650c6874d2167f9a46311cef1280043120040ffec1bd63c5ff,
      0xdd5a43933da230e7fb7a679296ff6f0874e19fd17d3b96563d273bb79f83b14f6902aeeebde23fb9ec9f,
      0x543aafa80bf3d7f7fe85a961026652896628e51e2ed67caf91ffe6ba83e4618707cf4aab0bab75de94ff,
      0x4150ef1fcba802a4f2e6d8fc775d4f075fa16635984c14f7b49fc37ff9534e6fafffe27de5b60a86c95d,
      0x988e3cdbc8001116395301b68565695ff7937ab853fff24ff2f07ffebcf28d34afb5d31929f5ef8618bb,
      0x5804af3a42a5a53ba2ff57c08a2060d72cefe5fbfbb18c48027fc83e0468501307d5f4e601fd0915c63f,
      0x00000000000000000000000000000000000000000000000080986a69c28ffcc55dbb5dfe4fe60b90bffe]
  | 4 => words [
      0x6e4040cbcfc7cb638bb606d324ac9fbfd8a1627e282629eb20c30db3fe671c619e0c342deb6bac38f7a6,
      0x9043e04fbf92826029f2a03c5956bd240ab2ab97fa19b255f4ffefedc0891fe83d6745c4a5338bea4380,
      0xfc9c70001eddd135ff6b6f188641c12cd69d87fd803dec04ff56bbd95120bd0d4020d40f048ca781806f,
      0x998ffa72bacec2014425e6f43fa6fdf2eba7d010759b90e3d3bafd255f9b09419e5be31bfffc2d7fe2d5,
      0xafb2d92f1e19dc0ccdb946bdd00a16e35803d0d1d748fe2a2cf2a01fbb9d9dbd2c2222ae34127ffc41ea,
      0x00ed82a6f2010ffa4184c058c8e23618002d05b33affa5865018603880bf71240cf274e68d61e07a6f92,
      0x6989c7ddce825bc59c263b8b7d8dd7bfbb0bcdfaff5837f00421788197068c02d0c2f94b805c9b334cd0,
      0x9f5f4e1690fcff53c0dca9c09d48448242cb14fb149b2e5ee02c1d1a8fbc1266bddf86816ca114626fb7,
      0x2aedfd04590231bff860b1ec37ff4d102075001ee3caeed13caaa23552f6f92fd5707a6caa2be8301cb1,
      0xea111966e61b3dc0b323caa7fb318ae02505f5dd97e5a09ea5139d33dcdbfcb6487f80b9e4d52ffcd865,
      0xfcb20e7536c0af333db908009f08484cffdde7fbbb5fffb9dd1c0c0031a6bee480017384eba81c3976f1,
      0x22cf70f840032268fc8431aff60049011ec9df071e97d3a2af9406b89bfa83806d6e1dd48fdf60be705d,
      0x890ec1c639fda984683d660e8304b9b33e5c30578a9389a565b9b796adb87ffaa21099b0012e6dbb2a00,
      0x7dc13c6c7f8bd38803b7a7166d00af56c8502026f7d5fe91c2941cbd977c4825300891127bd987721447,
      0x9bc55055d47cf807ff97b780fd9a10c6fa171b3555f13b505c3aa0bb7c1b2f568690b52fb7dc4e216ac6,
      0xbeaf143083e7fd5acdb8ff03871a9b0ce05eaaa1233beb077547527fef2701f59002b0d96bd9f59e2d55,
      0x6785dd1d77ffaefe8cb6fe53a8816c600a25c14c7c000f8bd0f1800148bf492b504920a1e20a1033c1e3,
      0x84fc7db5bd5a261d8d00a8488c2bdf28cf1fd1cc045017862e8037d1e23a4fed17945d41fe01d542d2c0,
      0x0000000000000000000000000000000000000000000000007f6e53572b3002324b790e018e5fd3c1c001]
  | 5 => words [
      0xdbe481c750130cf899e9fd90dfa2a6c021c80bf858018282dc2efeeda5bfe55f9f1f5166e43a60019e75,
      0xa7baa33041e07ddafa065b5a54bec15fabbf9d57fb173772e3002d210a985ffb5e954e73c71ae5e80b7f,
      0x5aa9d00264e49fddffd11eab3ebf532f96169800f44101e9003c400a90dfbcc1000b3bfbc2e1469c8106,
      0xd79001f3ecb8f1ff4e04902dc00aac7affd8385b1329df0aa999f76820449367b11c0e49d2a1b17fb33c,
      0xb01ccdb3ba220da9035971c0d463191ea7f7f54558d500d378d53ce0114f0d77d3f47f90dbb780065c50,
      0xffc5a4afb2000e8604453fdf17eb7228001ee3286d001d8597821fe8a586561bfb75e749a18b601770ca,
      0x4120740e0fd37b441fc8828a921cc8144c11318b009d24f2051f894aeaa18c00b9f41c0a7ff3ffee6e4f,
      0xefb3d5f875474adfbfb7bcf4c4380c8d675289032268eef2a1081da39d03fb00c7c5c57f8ce383c4f018,
      0x5852005b7b3b5a40018ee01e180019001100fffb853ba3a4f090babaa45776c382a181d94f707eeff674,
      0x15fa5060f22340bf1bded348019800edc2fe00be0823dfcb79bdb25c0bbde2518b80164e723ef0007f00,
      0x01174028d83fc6285dce37ffddc8688b000a7be0b8600026d1269bfff405dde67fff6de8f812a1450be3,
      0xffa4e38b3ffed903da5944c86611f8ff9fecb3a3e077a49ebd7bfdd852253d7fdb087b91900b5444d01e,
      0x7d5b95bdfae1db2e27ebaaede4a517769c87c6a2d1e2047b9b6cdbce3c7280014f22d68fffc09a1679ff,
      0xb7b6c131411762b7ff795a03b4ffc5c641cb9ff9bfafe5ccbf45a7c8b2813f6d498d8fa41e977781f8f4,
      0xd1be3a8ec3b0c7fd5618f7e100cc83f83762f6d261c25c3a91d8f29b814c6a994e8fc3a72c33fdf4dc7b,
      0xc0704d7fb99800e1d08d0efed379d39fdfe06c2d607406fdcaf088800d74e48c6ffe3e9a6b8a03699ea7,
      0xdd77584dd800304ee46d008b633294dffc0b00e4ebfffa32ce647fff9084f5b18fe7f93661fca55b767f,
      0x8a00c728c0e204d86cffc7e4c9d82047bc457cd3fe8f6c39367fed5f67b670064300703600aa6ecc31bf,
      0x000000000000000000000000000000000000000000000000802e4fa2a26fff9cae70d9ff86736ef9bfff]
  | 6 => words [
      0x0232bee30ffe439bf9ba004b42e1953ffd6c7f36a7f7c66b657aff883dd28adfff1e80765bf8edab90f8,
      0x4572750ff2ce43d005fee385186e3fc95720f108023c358206ffed8f3c7b6001ef2bfcdc0549723bc380,
      0xcc966fff0cc2573a000eb9afd4c0117e534707ffda1c647efffa730481e00740edb184006a4504357f75,
      0x872fffbfba4b0e0023e58973c0016b276827f2c872630afe9958f1f6dff2d17b0de3fd9f9fe7cb801cab,
      0x8ffb63cbc12dfe3aee8c233fe25bb2e0c801fda39d54ffde11ccf2dffe67b58e5c014838d5887ffe796f,
      0xfff79a4fa9fff13ae72fc004861ddff7fff1813164fffd191779600333360ad40080d984637e903a1a46,
      0xe2e09869feb7932f133f3886b44da7fe29f0ebaefff22c5942e009730a5973ffc35db0f08000647d238f,
      0x958c5200b106a5fa40066813e237fa4fb44e6effa0aed2845fc649186e0c00457e75d1800923ea0c2ffd,
      0x78320018a1ab993fffff243778000244bbfaffffb5dc0c9f8c68e499c3f8277950767fd55e0bb55000d8,
      0x8600845b50153fee9e9785d7ffda989ec9002f112cd9e004b677990bfeed78a2fb800279db7bf000052d,
      0xffe712873b40052377f647fffc6a728cffff8f52c19fffee19c333ffffd31a4e80000caa450fc2cb84cf,
      0xfe38f6ee40001e052227e279079f3f0008ca3da61ff52b51a8dc002fa7d01a800381498d8ffee3f881c9,
      0x144b3ac02dbc476eb801d58da40efddca334979fbe6054cb240d59f3e7d28000201fe74ffffc9a6e4dff,
      0xd307bfe43de03d07ffea8c0f5b00049ff3e6dfff5a59f7b3ee96c248797fe2bd41a270086421056e00ab,
      0xfc402938c67748003def1af2ffed6b603c1fbb06ad8f8bfaac626a2c7fe1c4656210057b4f7b86010338,
      0xbff5ca827577ffeb76c1b9001b462266a002df673afbff5d4427707ffe105a43f0003cd593d9ffb1b33b,
      0x03244e17c7fff9abe1b8fff3a30a27a000697619e40000956f4b80000a4ea2afdba50fc2aa004e0cd510,
      0x09aaa1b7ee77153c9b00051a05995ff97a66c3ec00218e84ed8001b1fd8f8fff6f397c2dfff078c955c0,
      0x0000000000000000000000000000000000000000000000007ffbfe82b2b0000104c8ca000a072377c000]
  | 7 => words [
      0x00033094f00004ba2071fffe8f59f43ffff782c20800556919110003cd1c2320003d0ee54c001cb8bd99,
      0x501bd23000452e10520007147576c00112ec5647ffef77c8a300009547bbdffff8016f43fff110b28e80,
      0x56a9500007a90d61ffffdf4f0fbfffc85d1d680000f4a93300000f00a81fffe1ebaacbfffde087748005,
      0x359000020980b1fffec630903fffd890d26800730b8c0100074b862aa0004afcafac000b3787137fff2f,
      0x30000e207eb6000ba62b03c000a6318c67fff1a1cdf70000f0b97ee0000ac33ddbfff8c804e880000c3e,
      0xffffaa091a000091454e3fffed99d5d80000e74ebf000009ae6b5fffe7ba0f3bfffbd8e296800a6443ce,
      0x054e4d720002e841a5c0023f52c35800060a8a030000049ced9fffed1fd25c000189282a80000f4dfb0f,
      0x1794fdfffdfc7e0dbfffef9dcff8001fc3d6d900012fc961e001145cd29c00002fc4957fffec5a963000,
      0xb9d5ffff1102634000001f0ee7ffffe96cf1000002d1e060014794e4c40015ba76cf800071cfb0effffe,
      0x79fffe8b9b70400030fb6ee800006faf00ffff730dad9ffff390e25c0003164aea7fffdd17a07000001c,
      0x00003eab8ebffff2dce268000062b78afffff7993b6000008faf2c000012cc527fffffe0e37000ac29d7,
      0x000e4118bfffff79b00800531391f4ffffe6eba8e0001e37b6dbffff8a40bd7ffff3e14050000409b05a,
      0x068e753fff8340d607fffb0d6a5d0006113eeaa000b814d4d3ffdac5445d7ffff9fe4b50000087057a00,
      0xc784c0004e1c8d080000a47520fffff98003200007832f7400313836e880005346cf2fffe8371cedfffe,
      0xfebfff8c0940c7ffff51edc50000343cce6000c20239cc000efd9ecd800055166d0ffff0976659fffd26,
      0xc0001cb7f458000039cb02ffffb367605ffff7e9bce40001c9df2e80000773afafffff1ca77e0000d91e,
      0xfff727a04800001740a3000021e97a1ffffeb1b403fffffe330e7fffffe284d00066463eedffff24742a,
      0xffe7ca280031542e06fffff1a524600012593a7bffffa1757a7ffffb39bf900001949a3200002bc7b63f,
      0x00000000000000000000000000000000000000000000000080000ab1c6d0000013ab2dffffe6aa343fff]
  | _ => 0

private def facX (k : ℕ) : Table := rectangle 43 12 <|
  facX0 k

private def facY0 : ℕ → ℕ
  | 0 => words [
      0x0076ade7cfffbd640bb200087af3fa400059247857ffdfa036c500161d1a41a0024254a543ff5ece6d85,
      0xbed7a2d002359f5a25ffc427d6753ffbb1bf5a97fffde9f164fffe8dfcc91fffdaeffd5400c0312cee80,
      0x5c620fffe42d400e0011b849d63ffe95421ee7fff7361e36ffffe9b89be000a9c06cb40044eed8b37fd7,
      0xf5afffea05c9260002c0b42dbffb94c468080396d7229affbac39cdc2002b356f444000c9997998006bd,
      0x7000b3c1a3e5ffa1fcacc6bffb1c13f787ff51170ce0ffffa58d9a5ffe2da16bb400703bcc64800093d6,
      0xffed2c946a0011870e523ffeecbbeb17fffb865af6ffffb5fd46600034587a7400382475267fb036d84a,
      0xbfc59ed5ffd7d533c43fdd34780ec7ff95866223000e7d126ee001561659840014bb0d0280066c33ffcf,
      0xf91dde001ab6847440010afdc0380027805fe9001e2166f96001de209374000fd388a980013424950fff,
      0x5b95fff9b68b5bbfffea5b59b7fffed5a8b50000316e115fee6a86f9f3fec29b9d147ff929b021700028,
      0xe6001557946fbffd22194807fff9f0dc5f00071ee36c6000c1642a9bffd6c0c3397fff1cba7beffff8fd,
      0xfffbf0c58ac000d0759e17fffe97bebf0000413ddb5ffff81a7d2c0000443cff7ffffb96156ff69681b2,
      0x00c87a6f3ffffc227fa7fb754f24d3000151fef39ffe4ba8b9cc00094d26ee80007f87b66fffdecc481d,
      0x3c06f34008720bf2b8004cb42374ffabe890215ff5f11a6654020f7d679580001d583a2fffffb9bbca00,
      0xd5ed3ffbbc76a6d8000d6e482cffff0bd8a860005bba9e23fd552358ad7ffbb3a727d001411158d60013,
      0x7cc006578eeea80009939f34fffd21aa489ff56158f02bff2eab2dae7ffb5c242c5000d8d9440a0027e2,
      0x3ffe6dd6ef37fffcd8d18100043c3a5e200070b50adbffe6fc485980004e26150ffff873f3d5fff3018e,
      0x007b394c180000aa522afffdd643d9600004e93ef400000aca7580000170904ffa6830b022000c03c5d7,
      0x02626d17fd4d67142b0000c8b1855ffeff3d5b1400051edaa78000425c2c2fffe8ebdc7dfffda3db1040,
      0x0000000000000000000000000000000000000000000000007fff35fb77f00006ef44f20002685510c000]
  | 1 => words [
      0xf3e4cc11d006c21dd011ff2537eea7bff6f3cb6698025261c098fdb3726b9b1fc448fd71bc1049f6a926,
      0xf493c7efe49ac78fde030e287d8f404ca5b7165800996c92750019500d24200543a9de03ec8c3fc3a97f,
      0xcace10007896c8f1ff8650061dbff2178790b8007dee8ff3000bf1319c9fec4e3371b3fc36b5fcf68123,
      0x88d0011ebc5b7dffda0de59c4031226bb9d7dc6c556a5504643b23f0dfe6b00e1abc00fdf088a37fd824,
      0x900037774092058b8f4542404cf7bd58f806e85ff561002382b436a016a1eee6fbf99c24b43b7ffa71a0,
      0x0070876849ff4f484063bfff147b0368000fd2871f000a99e759dffac51b5e1bfd607b78b2848d34d528,
      0x6be85f360501690c2743616c5bf58809f9510f28ff19926e355fd808428563fe5a41fbc67fc28d2243d0,
      0x09ce1dfd478ff1513fe4ae2260c7f2fb2751f4fe3db6ddd19faa5441de23fdef379f6f7fda300c4d1007,
      0x75d200942d4126c00197b1e868002293b048fffa16309c21c8620ce14c206f2a61dc80af0b33dccffc37,
      0x8dfde12c6c9ac0483b1aa0080099fa36d4ff47888c729fec920a3934043845a5fd8016905b85d0005d36,
      0x0067ebfb86bfeac400ce67fff3b36e3d000040dd7960001cd70513fff79b82ce800023c54370f4c4385c,
      0xf4fa1de43ffff5b0e6b87616e50a88ffdd95c70e602c0dbca3f3ff1a99f0007ff2f03c8c3003aa0de02e,
      0x592900bf2e11453257f8660e80e90886afb54ea1062a7dc1cbca732825947fffcc47a74fffe6323905ff,
      0x42ab406ee40c82d7ff3877f5c700002e4c9edff94f335dcc4568a478f380711a218fafdf278934edfddb,
      0xf03f5b1bbda677ff073c54b1004a88aae7a11412d800441544c4cfbf8078b1cc0b4fe9fe728a8dfbf2fd,
      0xc028d7c4e1580052026796ff921198fcdff48b92631c028a7a9a797ffaea089c1000744dae8e014d5c88,
      0xf379be8607fff67313af0037013e051fff4ad3f833fffeadc4f17fffd9e0a4b0916b2ea12dfec7a668ce,
      0xc63ed79846238e5582ffeb9cde7e601a143ef77bff7aaae8667ff940b61ab002543cc7c6003d7edc723f,
      0x0000000000000000000000000000000000000000000000008013b3472b8fff6bbd8519ffc57debf23fff]
  | 2 => words [
      0x436ce8806fdafae724f204a05e91ddc02693709577fb1bf019990cacb040f6613bdb12002ba512ad2e35,
      0xf68a923033dd58f32df6061c3345be77ba06d397fb8f37466cffbbd9846f1fe365a7c69c6acb50cbcd80,
      0x7d7ef0005045b319fff9bcd633c0ce3d8422a7fe146dbc80ffa3788047207556be9c6c0dd27ceefa7f40,
      0xc98ffc14899b46009c794b3a3f677d809bf854de115b36ecc7f714b42025ffcd7563f4d8df54ed7fef9d,
      0x8fec63f7deb9e7694ac68a3e9a1cb8be37eed75df340ff25ca0d041fb1c029b41c1998bf81bf800c0cdf,
      0xfe6501254e025ea3f7ccc01535e88328000c78a67effc8560fb6201cc9f302e40ad0083bad6b76a2a9e7,
      0x152841f1e0dfdcf7c92e1e86916e77cecfe4a9cb0241a28ec3e0f1dc3a2084067679095d80eab3f97d6f,
      0x3a09d60efd071794409597eb49d857edf29953038dc2ad6fa1cfa00722dc0ce08f510980e8ce00c66fd3,
      0x57f5fd4470117d3ff91717e437ff4c98c6d9001f1911dd1630c05a799b4db9be236b7c41639f88d013ad,
      0x9e0b8233c8f73e7aa5a8e0f7fccc73019103f546241fa06a4c980033e8b2e9a0917f92cb4c132ffde2b2,
      0xfdc76e62ca4074c2da79a8008134465effee037e165fffe9b402d40031af4f3c80004463862abd9943f2,
      0x286841f7400117d100d5767c8e9a4300be15b7b55f0ebc948f4404ba9dc0c1804683a7b96feb1b65ffdd,
      0x1a4c9644585fb1caa8293d650430d12681ecf85a5c87c45b2d268cd854c07ffbe5b506d000e0f6ad0200,
      0xa3663d9ded2f33580326a4fbe9004b6b1da5a020291c0882820cdcaf447d8c3fef05f0b5b2a3fafa0c96,
      0x23438ae6028d480556f26ecafe6652899c1a11d009d9238af9ec8e5d7d67e406cb9078efb70b1e164768,
      0x3f1f5f7ab317fe3cc8862b025b99d29f603f0b94b153f205cef321800c4a5b93cfff37e44badf8ef2786,
      0x44efcec5180009ea4272fed8426f72e0050a9a2e3c00088172158000d5785a8ce031ccb0e606b5bdfbf9,
      0x2651d1967e3c4e0fd900702747269f708e057ec402de6be099802526b02f0ff345a3415dfead052949c0,
      0x0000000000000000000000000000000000000000000000007f9824792f30027f33c6f6012b4f5884c001]
  | 3 => words [
      0x86559942503f931d8fe1f8324b70d0c0009cccc937e28d8c2248ecf46b79d9de04295055f4a2ae8c47a7,
      0x8df75e1010e8c8c42e0e2919b040c2f49031009808fef9fe1d0015c7e7da202636b2d663468ab9cc467f,
      0xc26b0ffeab797d0a00ca31b9f63e3adf96c3b802f4bde25b00b2ebe21f1f2cee4e754bed1153007a7f37,
      0x94300536451a09fec7845f91c0953de781a7f1f4617e311f0e71bacce02dc75d70541d3ad24478803f0f,
      0x50392f61f6422741847405c2597356426804ec929b6b01babae651205aa579af5bdb220c4ef87fff4af6,
      0x033e6fe0b9fdafa24edabfc859427ce7ffbec0c1e9005b9dd4529fca52792b2bf0cbd0a175a07d06a888,
      0xc2dc5d82385f281523ddc04b8543784c645a45e2ff9227f8839e51be143163f9e3f7da317ed6213ff510,
      0x6e3839e646b6ccf43f0282d0cac78a4954b95f0248a7acbe9e7571ac5e1be9bba56a5a7e5e41f5591051,
      0x3dda03f75297e4c0092ae8ec9800f74957c6ffd541e7bcb0d9216b7705301169df4d8664c93f114fdf57,
      0x99ec6bb275c64293a112f4780564ad01d8f934faa5731f4a8a6fcff4280b4dbe8280a51fabf25003cde7,
      0x03ca479829bf384ddfb687ff17d7f9910029c441f4a0002a3adb83ffabaeb7e07ffe87f4c839044c8036,
      0xcff9a9ce3ffd5272d33c597c807db2feb8b4abf2619c257baefbf8302bb2377f87de97a6b024d591ffa2,
      0x5c394bb8c8295e3f17b9f6a55e355051a021c429aba01b2b62070b642e588009f02789cffe5cd2eff5ff,
      0x36a0c416237a7e87fb59087d2aff426bebbbdfce1845bdd68f0d15b8aa843c1751cd4ec706a400e1e951,
      0x8e39ed538d6877f6dad11c8102bddc6f192a2a3be9a794c8b103036d8472f81bb7af30d8c22d3dd9cefc,
      0x41810f6429080305cc1a34fbf7018b6a9f93d8e71e5c17f6ffa0418005d02bb38ffe65828eca0bf2a24d,
      0x89bba46cc800380d873501ef59a6d9dff563456233ffef4b81247ffe8b8b02755b198a8d51f47f9cc3e9,
      0x2f72657a954fb65a56ff3fb247f9a0f5ec76e6fbfb131e259e7fc03dca637015addc56a6024666c1afbf,
      0x00000000000000000000000000000000000000000000000080aa5653c42ffce653939dfe257144763ffe]
  | 4 => words [
      0x49ca1f75afda7071cce604a00b115a3fcd1aebe6d81701df726f064fd5a525e0f7aadc17d395b24fe3b1,
      0x17d9c82fb04a33a655f62c3031aa3dba9eaa3ff800f4d6a9d8ffe76f2acc1ffc16eb30646f557da90380,
      0x52eb8ffe8da5367200034614a5413378d48ea7fe39d5a5ccff908b54d020812bbff3a409168cce4f7fbc,
      0xeb4ffd664f3e060110ed350f3fd48ba09bf7be91f96414ed10d645479fa24d7e90ebe71916187d803907,
      0x8fcf96ee0ebde7c226054abe737456d7580a00d92844feb6ffa1191fda75aeb404139c27e6767ff5bb69,
      0xfcaaeae3aa00894b80c54025ac92d6a7ffed4855f4ffcca35a72a025a5675c540892c69cce6bd606470d,
      0x376c4fc9df67f883efaeef73571487d68e154916ff07a84913e0f576aacf3c00673449ea80a34d733daf,
      0x605b3a0f059cd5dac091c1709c580e4ffc3a40fb10fadbc11f1f8f6c9c8c0b8fc552d580eef0919b6fcf,
      0x361dfe7e9d37b03ffc64d8c4c7ffa8d367b3000f0032729624267c8623501ec2b04e7c48cff3c7d012ff,
      0x6a0b60a4f77ebe81704633f7fce347a8c103f8ec1741a069687a562be898f3d8cd7fb7864dbd0ffe8448,
      0xfdccaa83bbc073d8c6f478007ae25572ffe6456fc01fffee8249ac002d7f914f8001267e602abd718200,
      0x0b81375dc001cec751f57671e509dd00bfcdcb53df105f8e2d1c046566397e8045e06f124fe9dfb6c9c5,
      0x98e70e44183c94d0d8288807cae4d11b69de509a5b88076ba5267aa603187ff9f4e5819000d40a419a00,
      0xc78a3d9d9417392801d31e86cd007764aca66014921d0f6a81b39562a77d836417d670b7576c011e0dce,
      0xb7c38ae32dce4805546eeff6fe66d6f4c6da123f658e138ae23a984e7d674fd8de7078be11157616471b,
      0xbf1f63e5c7c7fe3c7405f102598f0ab9e03f220855fbf204b17c937feced71703002a7036315f9207074,
      0x450a9c1157ffb4b09fd2fee5d4f88f600756ea3494000afbcc978000dd1022cce03066ff9a06b56074cc,
      0xf7a8b8267e3c07dc1900703364e15f7088c51e7402e09b9e2f80253be3b26ff36f86598dfeab82f4bf40,
      0x0000000000000000000000000000000000000000000000007fa1217a6c10011ec00cda00fe572cf1c000]
  | 5 => words [
      0xf47082097006e5b9c709ff0299d9b0c00d951bafb80baaf19b9d00957d4c375febb98df96c1849e0de5d,
      0xfe6ee970245d99fd86030510874f40a7d87bcc37fb51248fe1002446ba731ffb14dc5cf3eb2d74d5847f,
      0x24ce1001fb24fb31ffd4acda5fbfc108d890780071d307b50014d69ded1fe5e15debe3fe8360334880f8,
      0x6030007e8df6c9ffa548ef264002f60867281efa95d3c3045c73a22e60253c2d5cac079f5786567fbe58,
      0xf00ec25e715a0566ab84e84061aa17e7f7fad4400cdd005a7a09e6600597786cfbfc46205b7e80046c84,
      0x011b638abe00150c0411bff6debefce8001c3da8ad00090ddc755ff6e89dc1f3fe6444a8ab846299d450,
      0xb667c9ca057dbfc49a431941e9b138074c846a75003fc2dfbf5fd7182ea04c00898eab787fdef49f99b0,
      0xb1f131fd423ba49dbfe5e9a7a5780d0bc6c0f90156d7da4e209fa89bccabfe721e42707fd85af34c1008,
      0x88d9ffeb712f1fc000209a3a0800007a31f0ffffc447bae1ccfdf85c841f9b1a084980ac1201d7effc89,
      0x69fdeeeaa561c04575e3f6f8009024e94eff464316d9dfecf25b21fc04438406898001ac0aa0cffffee3,
      0x0065d95c7e3feb313456c7fff4a08c8d000426fe0ee0001da8ca1bfff9705ae47fffc79043d0f4d44afe,
      0x035537bf3fffa75a82d8761b0f637affdcf028ed202b69087bb3ff3b83535f7ff336dda4900430b482c6,
      0x38bbb6bf4677185597f8b1e7aa7b0889cf15aea106b9940243ca8077e9ac8000f58a61efffea68097600,
      0x3586c06f047252380010f7f958ffeb8f98ae1fffd12f9d14458f67c18080748cd4798fde86be7c45fd62,
      0x45bf5b1cc531b7ff08265445004a5883ef6113ea598fec154d629d968078e7ae330fea10805841fbf319,
      0xc028d629940800522121daff92cfb321dff4836855c4028ae2687e800651a391cfff349f7782013b708f,
      0xf36fff8198001570c32f003211c657dffe74e56a3bfffdc718647fffd71dd050916bb0b31dfec7c86b6a,
      0xd73683c84623a7dcb0ffeb987697a01a1627d4b3ff79df5da47ff939007690024501792a003e0b4ca43f,
      0x00000000000000000000000000000000000000000000000080106e8c89cfffebe79a39ffd5d82a563fff]
  | 6 => words [
      0x001fac550fffbe261ee2000ecf3e7f3fffdcb482d7fd6aef8cd6ffde4843d69ffe890e0903feae251f12,
      0xbe7de98ffd1d21eca1ffc17e93debff4395854980096984860fffb1aeb27a000650efffc00cc720a5180,
      0x31d80fffbc095a5e00028870c5c0026bd6a1a7fff6f1b396ffff50d21820014efa25640013c678ef7fd7,
      0xb08ffffa88c98a000907379c40006f9df547fca15b7766ffba9f54b0dffc8b28e67bff6251bc198007d3,
      0x8ffe64859db5ffa4bcf0323ff7d15ef9080089df8a0efff8ca52785fffb2996ddc002a1b101a7fff8589,
      0xffd6f2fdb9fffbdb7814c00076c13fa7fffa842a10ffffb71d6ee000ac00bc6c001691c75d7fb4ee8cee,
      0xafab8585ffd1e727083fe103fe0477ffb449f688fffe21874c60014fd9d6f3fff3a2bf678003ded72a2f,
      0xee7416001b4a7231c000fb8601f7feb64deca4fff01823331ff41dc0f9a40006ee610b800143f54d0fff,
      0x14760007c5ed8940000730ec880000d36840ffffe23bd15fee275af01bfecd9171867ff9738b0e700020,
      0xfe001460f5c5bffd52c83397fffa8d459900073b0a8f2000b95a1f9bffd5df24d98000e5cb43500002e3,
      0xfffc19ea4a4000c5bd5807ffff067ee4ffffefc4ae1ffffaeeed9c00001512e3800001f4cf0ff6956f60,
      0xff826f36c0000342f677fb75095bcb00015bf5a4dffe56b861a40007240eab8000795469efffd32fcff9,
      0xf35c704006ef8b49280045aaa596ffaba7a93a1ff5e270523c020d6c89ef80000130d12fffff2a0c2dff,
      0x39253ffbba9829a7fff89069bf0000a41d87dfffc37acd7bfd522792197ffb7acc2fb0014b25ef36001a,
      0x5a4006577fba580009861f3afffd2471745ff563af007bff2e2beba77ffb59085b5000d7ce9f8e0027e1,
      0x3ffe6deea9d7fffcd70baf00043142b4a000712d9f4bffe6f64b3b7fffa5b5c1f0000ae56351fff40a3f,
      0x007bc93d87fffee09bbafffe1f284aa0001140dad400001819568000019957affa68292f1a000c01cf89,
      0x0167d467fd4d659b230000c8f2979ffeff2126f400052a98cf800042ce096fffe9ccd241fffd9bc0e5c0,
      0x0000000000000000000000000000000000000000000000007fff6641500fffff8a6142000176d1774000]
  | _ => 0

private def facY (k : ℕ) : Table := rectangle 43 12 <|
  facY0 k

private def rem0 : ℕ → ℕ
  | 0 => words [
      0x6e8800036bfae8cac86623914ec6640007fffdbc34c475268626c9e00036be3568ea6bf28d5aa8086000,
      0xeb61e79adaf8000dafaaee151e577cf1d90c00001fff576e6085c5a2d067ce40007ffec18b6b94ad2de2,
      0xfd1c753ca822ef71797000200078c3fcadd0c7e3729a8000800cc681ff9b329d27b2c00001fff8bc49a9,
      0x28001fff8f15d7bc78811111330000800092b94f2a763d26a78b00020017ae36617d7cb17602ba000daf,
      0x4f4d02da600080066ac5d89ad98a56003200036bb94e88ce9142959b3bc60007ff8b64693e952e482d71,
      0xebf62db633ce8218a001ffc1172344ea3e962beb8f0007ffe78e4935678360ee5540001ffe6cc854a3be,
      0x02001c14bce8b3ebfa29ed2d0007ffd1ab5a54e0183f8277660036ba52b0e53d294177082f68007ff5ca,
      0xd2c3ca0007ff976b468488fa0b622a72002002cede71244fe3836d9420007ffd3369b7a3ace11c7e30c0,
      0x283c2b968e079800200103853c047ef20e47c18000daec9d415baac6c3db6eb6c0020017e0dd3589f064,
      0x01f30b7f17f7ced2a415ac0080000f35b2015e45c436bb8002001b99a3b8fb79570c48be0007ff9b6155,
      0xde8000daefeab82b236be90b54b40001ffefa777fe793f956a5a760007ffe99e76e677ed41b0d4d00020,
      0xea4a832d1fc002000bdd5b3faef705497afd0007ffc792e11dfe73a1d65fa8001ffe745a5783d30c091f,
      0xd2b7d400e06a07420e8007ffda536e2670efab5875dc002000f04386eb0b244f0aee3c0080007a8b306d,
      0x4008003992972175d077d9aa0c0036c054494a78f6417dd92b68007fff5e8a8ef603395bc13360020005,
      0xb9bd93b2001ffed274c408943900d810be0080007350807e57ae20fd913c01fff9f2f879b4737b66a485,
      0x51b38a4fd0bb83b0007ffd8a2a7d403a9ff4e6f08001ffe41c150175e1d474fe2c0007ff7f5d445f05db,
      0x7ffcf0224b40676f199c5100036bcc5a701f3c15972a6692de780026a8ceb11cedef763a24001fff796f,
      0x73b30001ffd81d6c070d8c104824dec008008e29060193f6a4f63ced001fff06aa08833c5b8e4d6f0000,
      0xe674f9f3e1778007ffad8c1bf81bfa6a7ae7c000200174ee7c4b94757d8b2be0007ffe1f43b0db3174cd,
      0x579c0efc56579c88555e201fffe42085b2eae811545c13e88003b9f259b2d07aa4d1640001ffedc3d7bd,
      0xe80020009b19ad7c70e9d5719850007ffe0ec7e4cca89db3e734a0020007c5293118961c1f5384800daf,
      0x699ae9fc78007ffe4cea1adf980b505f62c002001c6d4a5120bd681330c18008005487202051bc7989bc,
      0x53cc19459893805044f20006e68d894a7a7e1abde00007ffcc16bc00f463aa52555c001fff75c351bbde,
      0x000000000000000000000000000daf6a3f96f64963ebbe960a581fff587a71582f1e6ffde34bc07ffe01]
  | 1 => words [
      0x260a00036b8f4f7bf43714af6e3c080008000126359521a4489f5c400036bcb72b45bb7b1adc9f8b6000,
      0x5a42520aa594000dae9bf4acd01f5d2107d6e0002001da8625111af8598938c00080030bb9b6e4d2ef5e,
      0x0e226ef52fbebec3b960001ffee6e87c8ead0f77571400007fdaee6a75bc2783bf7542000200195a5d92,
      0x58002005bf7d4b2ce7042d5b3380007ffc8c4456bd90a563421d8001ff5ed7370c7b9fdfa9386e000dae,
      0x718f992e60007fd3492a0c0733f2a080d700036c79012fd7bb6f780392c8000801c7f17b55d543fc6f0f,
      0x75794d333dbcaa82600200f8f16f19cdcac1751bce00080141235af6178b6e42c0800020056f55f2c545,
      0x01ff89ea87750527cc22219e0008017c16bdcc734bfabb15c00036d5d428c12cc45156eb8c8000803fd8,
      0x415c33000801ca9096b1894f66248c98001ff7e105991dbf45a1b1cca0008000936da8337f1c8e9ad600,
      0x8da09d41f63260001ffaf6dcc7624cae000f148000db37cacad67c9a66bccb730001ff4ec6cbca1e3ae0,
      0xeffe0ea7278ac9bfc942d8007ff1c8174bd35c5c9c37650001ff9aeecd232ea7d421f9c0000802369a69,
      0xbc4000db22510da25ff18bd8981c800200713f4c71c0e38aefe154000800a97be97734b25ea043c8001f,
      0xe73409b6cb8001ffb4dc0fc190c326c167730008017e0498c630ccaf91d068002008b2d59f0d445b34b5,
      0xa311fd0f3e5a2954590008015b1a8d9e50be27660d68001ffc1d149cfe748bb9efab3c008007c32f02bd,
      0x4007feac4e8ab2c7c1ba5545cc0036ab87e95bd9956fda2cd8d0007ff84f63c4b9b47f9511b00001ffde,
      0x68ed3f120020063d01c4cadbe6ef501fbe00800808bcde74cc85770b293c02001bcbe64041b12d1d0dfd,
      0x9e96cb3ed9fc6530008012dd647d941497d0162c800200bba66b0039e1590f97bc000802ce647bf4d2c1,
      0x8015999138852deb33589900036c606c2a87433539cf99fade77ff1286871e4ba67f5c5fa4002004d62e,
      0x65810002007492f01fe30e11f1598ec007fe4a4db1d0736e70fbb72d002000f38dd79a2e4cca6a278000,
      0x9d3f1e3f0547800801d6c65f68e6d6b4987780001ff535e405c017bfe325a6e000800763cca09956979b,
      0x441aa1d25e0c2c26587e202000dbe14673e1538af7f0d3e87fe8a7aa93ac4ccd3574b20002007e05be20,
      0xc8001ffdd43f5dba27c0f08acfd000800fd6b4a2ffc9234c4fe4a001ffdaa61b893b188334ab1c800db0,
      0x079c19f6f800800bc1bc0aa83d67b13ee6c001ff4c6a5ebb07e385e2e9818007fe6e3da8efc68926e949,
      0x24491223a5199cd044f1ffbf4c98509675144591d800080107d74ad5778754638e9c002003ec84e584b0,
      0x000000000000000000000000000dafc46f41d78b0e652054aa58200494e9158884044eb3534bc0801032]
  | 2 => words [
      0xb45000036c28e8de62ecd2377cea3c000800343ac9ddf48dbeedd6200036bcd6db3cabd1bead9e466000,
      0x1ccfed0120b0000db12a52c356b798916e3140001ffea4f9346c9b9fe3cda440007ff55179537ac85e91,
      0x2160d8dc1f04ce9a8f50002001dcea24cd80a63e894e8000802ddce09fbfaa77d6128c0001ffe2a5d97a,
      0xc8001ff4ec99d3447a1e5e0d1e00008001f495142e605fe5273800020105410f499d3426e816d2000db1,
      0xadd693626000804a8dccb3b0321e492a2400036b6ccdf91010a3850da40a0007fda891558ca5c1d14158,
      0x9d40283fcc0b42502001fe997a9b5dba5f1be0095d0007fdab77582a7aeef7657bc0001ff90914760e21,
      0x0200c075d37fa0110ee47acf0007fd0b2ec83e22a03d4a767a00369532116994d2073ca8ca98007f9fcd,
      0xd6b1e40007fe80d45190d37bf71d69de00200af1de562c86f3d528fa20007ffbfb20ef001cdcb6746740,
      0x2b576a33944d680020047f9b21f5994231d2ff8000daa097388cde73c6536587400201738e173a2cd62c,
      0x21263dfa9c7721cd47884400801fa9bd6f9f3aed5f50128002009f6bb16abf0fbbbe02420007fbe8a9da,
      0x450000dabe431fa9ee23a3b29b310001ff11f14bfbc9ccd8b9db2a0007fe8fca1cd69d9bd4b10d600020,
      0x8e77f80f7f400200a6545a7944b0c49982f10007fd59a5ca47220aeaa6a9a8001ff629e1cf8d9674605a,
      0x3eb8f645525d33d0c38007fc8718d519dd972707f37400200108e5a980bd73dd67325c007fe514ee06da,
      0x400801b1a938bd10311076afcc0036e5423638f08a5d4a628db8008029b624ffaf2f60ec7a5aa002002f,
      0x616075b2001ff59c807d56346f42374dbe007ff31a4fe22f7032f98be13c01ffca325e7516f230a11d25,
      0x6e1ad05c1c365bb0007fd63312ae5f20993cd7c48001fec2e4718ca59b3c2fbe3c0007fc2eb09a5ffe60,
      0x7fd8fa7a2cd7cfb7b71a1900036af42d3c73c8dd33253fc2de7801a6c18cd27f6824d51aa4001ff40070,
      0x58eb0001ff64f33e24aa61bf3a3e6ec0080170b8a3058a591885a3ad002003441e36a952061c91b40000,
      0x63080976fa978007fd7d976416bf54a8795ec00020148c744c73d19df50b34e0007fffcd4fcf4290e265,
      0x661e5f119746d773681e201ffd13ca946b7cc4e1fd0a93e8802320f7ff8caf468e2ffc0001ff1d6ccfa9,
      0x68002003dd5331053cbadda40850007fde286f1db2b68d2e0e30a0020023c8e6728b7e1b523f74800dae,
      0xc626e1ee78007fe492fddb7ccfb6025d6ec00201269931e180ea0b16ca81800802b7456ea5999e79e1a5,
      0xe63e4b14bd10316844f20094eeb7ea315512bee9200007ff07f43c30435417cf275c001ff83353b5e0d2,
      0x000000000000000000000000000daf9d0ba515ba32d22ff78a581ff814b8f7ddd7f3dd997a4bc07fd95b]
  | 3 => words [
      0x472700036bb0f42d5b06eea6df8ca80007ffd02af6f8fed558c574900036c3902f499737bbf53d956000,
      0x418d3d6f30b8000dadc5cf49d660b5f7e122d0002000357dd222de0807300940008011274b39fa13bac0,
      0x4b1b0afa04df0fd92030001fff0ded506622f783db9900007fde154c22e17eb98decbe000200152b0529,
      0xc800200856bcd7a49dd047ca8d00007ffbce3e63bef399ea5b9f8001ff607acee3ee2b43fcb4be000dae,
      0x7da9f8cb20007fcf943dbe314f5cbcaf6600036be774e85775658004db70000800ef89adf6d60c6b7a41,
      0xb519162e859af3cbe00200e7543b6a0c13bafda7f8000800e5f4b375d7576925f5c0002007142a993864,
      0x01ff30b9c0bab179c087256c000802824b53682836e58d0da40036da5d6d675d4d83309259b000803425,
      0xd19ff10007ff8f056b7f6506206094c4001ff647ab018d99a9f7dc4c6000801a28f2c5769173c812c480,
      0x02303608aea5f00020011449637e1ea4925266c000db1c5f9fd9b5e0debdf2908001fe8ac1679a041b6d,
      0xe1601b65a5b58c0c8f17d0007fe07e5cc564772e726ea30001ff62d191644b077e401bc8000803da8f73,
      0xb54000db1294b22f356120c1506980020114f5ab9ab51b27cc470c00080181135155689e12b63618001f,
      0x68ce08661d0001ff25901ee660ee475165530008021b565fa74db5b8d1b4e8001fffaf26a4913f814d5a,
      0x82130b71cb398f533a000804679d418aded26ea2ffe00020059b78a91725d5d3a2cc9c00802321b33c63,
      0x4007ffde41953b92fadf68a6fc003693c5b37d883de96bc952a0007fc6044b024934313d361d4001fff9,
      0x983c7a52002008139eb5771a79a531307e0080015f5cf404d71af9fff43c020042a25e4c68cfdcb97951,
      0x6fc26942a86231f000802ffbb437d54746c309b0800200d356b8a16ea307f39254000801e2cc08d71c0c,
      0x801c7491b4b0188bc8eac600036c9f2d772fc2cbe890542ede77fe2e0ad8101a14e4fb046400200e1955,
      0x12ea00020076bb0ae280ae92a8af42c00800081dff5f2d9d837347bd001ff9f190c0404a57b2063f8000,
      0xf219a86b2807800801355b34607c2e1a1aab40001ff039512dee7389f29c4f60007ff574a34eb8325099,
      0x25277325830ab3eaa5be20200630360e0346e5655fc0d3e87fedadec17336b2ec17a3a000200b84c6e35,
      0x48001ffbdf1a930b486b2b900b10008020df8e258562100a0487a002000104cf7e2a75733dadc4800db0,
      0x3e62a587f80080255ad4360123344457cfc001ff46bc81c878838fcbc3818007fd68519d996cb313ab09,
      0x2ccd94dbd464488744f1ff754d47c07ce6beb97e900007ff780f6a9fcf7f0b91563c0020089b1bee795d,
      0x000000000000000000000000000dae392ef5035831d044deca582005f9069868528ad177468bc0803013]
  | 4 => words [
      0x69f400036bf371f15be2b7b2844d940007fffb2756449292908b4b200036b825cf6572f4705c35ee6000,
      0x712f2c72d718000db074b08adf7449cf6c1b000020004393ccf4b7919d483440007ff39fa66feb6e60d4,
      0x711eab226c6ea433373000200026ac21d1c9475ae5868000800ed91ca0963d0c14f0d00001fff86633d5,
      0x68001ffddaf6da5b17b6dd92da0000800832a1f167be9fdfb171000200103f5c5cfbe4efcfbf6a000db0,
      0x0b8ed2cc60008007e5c439d0c7ecbf283e00036bd8fac126fa753e805efe0007fffcf20a1742b7e9a52b,
      0xe598bf7262ee91f3a001ffc726453dd4b3cb7fdb3b000800d72f10a06e54ee047400001ffb9cbbc7e3b2,
      0x02009b75a41caccc84bebdd10007ff19fac3a0b45a7bcfdb8e0036b8d2e63314c28d93da12c8007ffe25,
      0x1c633e0008019f91d93f2c8b6d14044a0020070cad6c21577a6974e120007fdc2d71ea0e078a9bd631c0,
      0x3810bc2516d178001ffd470739793c3db094a48000db032d330bae82f51fa043c00200bfdbb102f1fa51,
      0x0ec3338def9efca0133b5c008013c0a658a1e196308d4d8002005b0766ea06ad38cd62c60007fe40fc58,
      0xb58000db035694d62484ec9a95560001ff3f7c0ec02f2be41424fe0007ff544c0aa07a3da8ae72700020,
      0x39f6af0202c002009a5eeb7c0c130dfb9e050007ff694c1e44a5203a6dbfe8002005fdff07e2a66b0c64,
      0xed29a46b1427a7c5388007fc96abebecd1375d74f20c001ff9968bc1cd4f4af88897fc007fedf48970bb,
      0x4007feda94dcc02d96f3f54a0c0036da3ed7c8762c74f16433080080174aae1833b5d0ff2cc5e001ffd2,
      0xc44dafb2001ffc10d0f226f618a72bf0be00800a2a35fea027df467ca53c01ffce93b59f2c9de4ee7c85,
      0x46f37ae1ddca7eb0007fdb66570a6057f4206fdc8001ffdb51cb1cf8ef6087f0fc0007ff9e3390989286,
      0x7ff9090e9c06379f8119bd00036b7f38248a3f17fb5a82d2de7801ac521efb8ce5f5146aa4001ff7a897,
      0x8aa70001ffc8dbbd2d7acfd650d42ec007ff0938adfdc1b3342c8ced00200588dc8db8845f0956ed0000,
      0x51f8b8081887800800047b48b886578c46c2c000200304ca0176cb1606c555e0008008783663532f8191,
      0x3618ef6bc99e43db1bde201ff859acce1c4c6cb389d413e87ffd62938bdbf9deeaceb80001ffb92122f6,
      0xa8002002a4e5a35e45b79b466f50007ff21a22ef980f4ff4c364a001fff3fa6f50b5b8fc459504800daf,
      0x8da8f20578007fe0ecb3f9e378d13aaf16c002000f34e8989c69c27067a1800801a0056ae4c45e7cbaac,
      0x237c1244a20e4dc844f200207c310fffb3e3575e300008019f9fff7043dc4b9b375c001ff85cb678c051,
      0x000000000000000000000000000db12de46e6bb6645fae1d0a581ffd0342767cef0293ebcf4bc07fdd95]
  | 5 => words [
      0x6cae00036bd789c1c1aeda62c46d900008000de92399be2a4602b8800036c00bb6db04cfd6eca1016000,
      0x5c9041b09c64000daf329fb50eb6c3b2078a60001ffff6f88d0d20c4ba6b14c0008000daf8b645be327e,
      0x88cdea0b18da525ad620001fff8d877ea7ccf6140e5f80007ffd85cbc62f3e5cca93a400020003402eea,
      0xf8001fffc97c3c7f66778ee39f00007ff6a992d0ea1a373570c7800200186dfd791cc3ddb6f9ee000dae,
      0x61746ecfe0008006786d2cca405bbad34d00036bef237881b0ce43cec6880008004b5a6bf031a65bf8ab,
      0xbb9fe73195b67537600200038dd0cd855ffc11dfb20007ff1ab1439079bb33b77b20001ffff226b626bb,
      0x01ffb21563eb90ff534efd320007ffeebfb73ca4edc19042280036ba0f55a484954b0f3f37e0007ff90c,
      0x6023df0007fe44606715ceaded7eceb0001ffb7837ff92604cea3d552000801849cdb325923039830f00,
      0x12a289dd801bc00020013ac82b6d3941308d238000dae867caf159621757028a0001ffd5138db1272367,
      0xfba1574c7c9f8bee42a5c8007ff891ee580c71424342350001ffee1e1d6acb4a67db24580008002e10b2,
      0x884000dadcca9b1ddb7e9e0bfe1c80020035e915dd75ced4e9a02c000800051f8b6c246c34d94668001f,
      0x6bf833c47e8001ffea74bc99190f24d5ecc30007ffe378dceaefe3f696be08001ffda2df6e2d06a73818,
      0xc60d325a0968dfce53000801dbd129df295fc04f62980020039a65190c1a859da7767c007ffa33c7da7a,
      0x400800edbb3718b190d1a71d4c0036aedb331d54888bff6cd8700080096646a975d15c5622048002002c,
      0xf53fcc92002002b40d7c7bc50d3ffb86be007ff5d4a81bb3d3f720296d3c0200076b461071bfcc8aa6e5,
      0x44520b1a4f36d430008017091635614571cc71188001fff15d3c949e9015fcbdb400080061bedef67f14,
      0x7ffc5dc47dff1299b1a43500036c1031b64c554b58cd7532de77fefbbea08ec2499d38cf84002001b215,
      0xa923000200102d5551fce3e47f6dc6c00800e4ea74b5550523d7454d001ffce26278aeeb0bf578398000,
      0x98dde189c8df8007ffc249e2c84d524bd0dda0002002253cc33fc647a2074ce0007ff7f3ce5d69051d72,
      0x9048065f53ce44f80d9e2020054fed06b8f314aeb78b53e8800ae4a7695945e48235a60001fff8564318,
      0x28001fff4ed2698bdb0bd5cef7d00080007e3cb4244734d30004a0020001dd0ab2d30d724be064800daf,
      0x9927750bf800800c552161282f9c6600a6c002000ce9eb2f3d52cd2f1c118007ff5b55023a3942e2fe07,
      0xc05df9c219c9b22444f20030bbc62273502ec825f00007fe6e5a61887129a75dc79c0020051f1f5e2856,
      0x000000000000000000000000000dae368b9845d71f0547d54a5820019201d22af6ca8fe62ccbc0800a81]
  | 6 => words [
      0xb79400036bdef22adac55b68c26b3c0007fffe995bbca013d848fc600036be10c8dcbabbb60b8a936000,
      0xdab66e18fb20000daf8cb991fae2b913c26000001fffd9c9626020bb9e544f40008004aabc100f809bdf,
      0x18bac629d1cb9a0317d00020009806265e9aaa674be680007fffcd863267c95123b1c80001fffbf3b7a7,
      0x08002000621a8baf704d9b8af500008005ffb26c7c8dec4fabb20001ffef4a8652d6a331bce8e2000db0,
      0xacf7913460007ff75c679d6ffb7443070000036bd641db35af84cdfd41e20007ff8654fb2250e0051e92,
      0x62bfdd2680dce3ef2001fff3aee1e71263bdb9891900080047e8819f08d18ea1c98000200225e221744f,
      0x02001af55522b065828c86630008004aed3fceb9660ed89ca20036bed49d35dcdb2f284d14f80080001a,
      0xb177d80008015f4bb30cb6dc72343e760020038f388f319cd533772d20007ff438edb4501cfca72a2440,
      0x87f42444177008001fff5ac9487360510a65cf8000daf6b25b52b52df442259c4001fffd88bfa30ae872,
      0x00d8b92e15b7aae18de5f4008000662eb079db27ca235c8001fffc9193f6e961ddb9ebaa0008001e421c,
      0x5f0000db0deebb9b8659472f27970002001814bf31dd4fd98589c20007ffd1894905aeb72a6f36800020,
      0xe594743be24001ffc6a439f99fad20643f2900080032010462808cd91869a8001fff476522da778a17bb,
      0xd63cf16511e1cd104d8007ff78f579e81a2fb889d8e4001ffdc60b43a32a9fc45e191c00800e1d01ecd5,
      0x4007ffa283e5773d3039eb520c0036c69e2f9f3c1f948675f358007ffac9d2969aad39857d292001ffe8,
      0xddac6af2001ffd963684caa1c08d1faabe0080068dc72b43b53afe46c93c02000fc17d0a332466230365,
      0x866b2162c4d536b0007ff1e2254a229e9c378cc08001fff49078f9bbcdfdcd0c5c0007ffc38e7d4dcfe5,
      0x80058e7fda6c797f69a1f100036bc6c9eb6f22b77c1247c2de77ffe44f951a0f9b2bd5072400200002a7,
      0xc15b0002000e36789e64a23bd0135ec007ff62f1f2ee2e3a070bf8ed00200139eb111e2541a42b150000,
      0xff3e7b46a827800800206e4174421a84bf9940001fff76f50ad396d90a1b13e000800aa7f06eda754fcd,
      0xa4bf38b9560cb01bba1e201ffdf456dcb006ce66d03393e87ff4677b26e6624f31f25000020026b6c03a,
      0xe8001fffdba814f5b5f3e661495000800136b215ed2606fdc438a0020005825105ac089bb47e64800daf,
      0x5c1a565078008002ad37cf3ec37e200ecac002001cef3c8ce97427c742618007fffd016546190fdc996f,
      0xc2d875333fc25a6c44f1ffc04961d098f05bc30c600008011da118992e630f1d5f1c001ffee65d30cbf4,
      0x000000000000000000000000000db04f78552ae347e35bf2ca58200044c7bcfa7cd914afb14bc0800473]
  | _ => 0

private def rem7 : ℕ → ℕ
  | 7 => words [
      0xb2a680036be4112a422731c95060cc000800301f9b9df6045f4fc1480036be187f0ef55da3573fe4e000,
      0x70b07caa73b6000daf7b9cd36634cc47d76398001ffff07ce8b196d838e9d780007ffcd095fadd5ea7c6,
      0x712ddd20358083682d80001fffffee3fefec416deaa020007ffeb65f4cfe409373bc3d0001fff72200e7,
      0xf00020000dd398a612f3b5bb7b6000800172344d8ee9ee8c08f00002000d3042e44ed1d7a3da20000daf,
      0x8d7f3b2240008008b6bb56a443176736d580036be1c214b1fc74337701e800080024fc664c75a74fe4e9,
      0x9d8d9865abe7f501e002000ac445bc60ce04c865fa0007ffd92be155b05f78118ed8001ffe0d4e2558ba,
      0x01ffed0d0a620222ceb33d920007ffcf334e66dbe4cc6656540036bf33a26ecae5365cb418d0008002eb,
      0xee75ef0007ff27f4be4b28d485b61fb4001ffc259c5dcac979e1974e000080030c1cd2b2c73dfcb2cc00,
      0x67aa455d4e397800200038e60284d62c8348ea0000db042acf1dcf43202520d680020013a51ca61e039b,
      0x0057c5dee272879aa49a20007fffbf647513a27d940f888001ffeb99d1b783f9b87ce8ec00080023949d,
      0xb34000dae44b803eceeac8bf05038001fff92255d12cb887b975860008003de9d83a0f619512dd200020,
      0x4b60b8183180020031866af43954fc792b370007ff486487217da73c50c020002000353143c711374f76,
      0x3b854206c6878901840007ffd8cac285d2fc9bfa3cb8002000d04cf9cb17f7c89014dc007ffa9b96a573,
      0x400800077ab5c3365f8438d53c0036b6794750a7066298c124c0007ff864eab9d7be48b366344001fff9,
      0xcd2758220020016333e4ed18531270b89e007ffaab835d1d8c73c9ee46bc01fff4f5ce1056216d4fb6a7,
      0xd140e4af1a20493000800ace99668d1b5c2c35d90002001ba3d147b792e3de5d2c0007ffde7006d4b782,
      0x7ffb950f03528319c13c0980036be15f2911c383a1d90494de780123ef54e0b22df0f9867400200144bf,
      0xd8670001ffd155c8411f55fd1c44c8c008003d428821c32e6707eecd001fff1b3184a078580d9af6c000,
      0xacdf1ba36423800800016767f1ff95ff25c130001fffd3f9c70741807c46bd40007ff8d188ac7c2f4f98,
      0x360bf20cdf25ba6ea86e202000bd0b00e792d98f6fa113e8800838aaa6bb814fd6c5ae0001ffda90764e,
      0xd8001fffc3865e0c969b162c8a700080017f274fdf0cce7b3c7da001fff05427d194155dd1b93c800daf,
      0x69e6f02618007ff92fdfd395f6cb102d6ec001ffe3720cb485e4ad141d7f8008002c3687ea58d692c4da,
      0xb71cb5a8c59adcd1c4f2003ab713b84721293c22520007ff4f3e8e2bb45c081196e4001fff35dc6efcf4,
      0x000000000000000000000000000daf1854361b0ca40433255a581ffe4d62e34ee28a19f80fcbc07ffae6]
  | 8 => words [
      0x532000036bd4e390cbcf1315ccb0540007ff9f89c7021bd15f745de00036bcf863857359996ebde96000,
      0x3203f77337c8000daf68379182f2ad9b8da280001ffffe965680589ed5047e40008001900fd8411a3d4d,
      0x16588a9ac0ad84b7f7b0001fff0d4892b0f4af983e0d800080017cd99210515d3020840002001dfd0d8c,
      0xa8001ffeb4d6150385bd6df80000007ff7cef907733ff4649fbf0001ffec1158fdea078cf21e4a000daf,
      0xcf95ce5860007ff9828ae1728deca6ae4e00036bd3e357004113d7846f460008000fca81f1efbb5bcc09,
      0x735b4e16b8d443b2a001fffec745bcf9fdc040b917000800630d8ae443d6fa406c400020022df5961b32,
      0x02000dc5c37e8867096b00e50007fff002f4ff357bb68a71f60036befb8cb03d555ae2844828007ffd51,
      0xa25ba2000800c1b385fdfb0e255eda62002003b2cd6df0671df97ef62000800116aabba4a4d83af0bac0,
      0x58e064c10d4258002000646a2c3dea34bf421c8000daeada8f9f56190edc2034c001ffeb63b94366ebc6,
      0xffe8e69ed51a58b5e2730c008000573324ae43bab1380380020013d02c999b9ab050ee9e0007ff9bb6c5,
      0x4b8000db0d7c2d2854204ccfd7800001ffbcf1b55df753a05a98f60008006ada260daddee3e5fe50001f,
      0x0b3ab624f9c001fff13380b7d1c8210f742d000801460c171ed590da316a680020009c4ac2de1b7a23e3,
      0x4450769417d42fabd28007ffe5383d8489384215e93c002002479137ad24322cff38bc007ffc1867f4c3,
      0x40080013ce7fdd07bab393600c0036c5bcdf761157579c26d6a800800a75dd6c55804cc8b0e46002003c,
      0x8157adb2001ffefe9c77a538e49206cabe00800652c0a222c7b37e41413c020007faa04fe57ec1b39ef5,
      0xc4b85ee994f87db0007ffa2a2f72ad905c2c5bd88001fff91f9f567e77a2cb108c00080032e5c14123ce,
      0x8003dcad5285d6e72607bd00036bed3aa5fa6cc38bc59272de77fe6fd964159185cdbc21a4001ffe07ab,
      0xd87f00020040bba77eefe071ca5c0ec00800232bc647f1c69f6f51ad002000cb5800d725ea43b1950000,
      0x4f8e973c07c78007ffb2451623d7336b965900001fff336539f7d37cc7d720e0008003922bf08d857ce3,
      0x6a77b6d2f2f6db73109e201fffb7c6646117c16efe4d13e87ff9f2c9a6627bab7bdc800002000b5c2775,
      0xa80020002d26ca720e9bd93a9350007ffc6b3725a5e465dc38a0a00200142d6879a54d0158df94800daf,
      0xdf5e949a78008008a890daa95f971990e2c001fffa242afac040aa6f7af18007ffe2f7b706a38ce6ba2f,
      0x11eb8ef07d37fe0444f1ffd4cb7a2bcde9697d86900008006b2861d2da17d41ccb5c001fff0d9e8fa166,
      0x000000000000000000000000000daf7e7aaeabbd6101476c8a5820014b3dec4e66cdd32f434bc08000aa]
  | 9 => words [
      0xb0c800036beb0d132b1dca851a7b6800080063225690310915d820000036bf2dfaa633b4146e4930e000,
      0x7de12e4723f4000daf9c608ddb540570fdc7a00020007adfc45e4af1cfd25440007fff8c48b76f6a1575,
      0xe7a25009e7bb3165d3e000200206a59e08085ef302b80000800143233ec336c0291fa20001ffdddfd5bc,
      0x7800200161db8d998f2a0f9aa7800080115638476a565cbe77f98002000f983dce610a1adba0fe000daf,
      0x7f045205e000800743e68507e17e28f81b00036c14ad3fa552f066baeda8000800c204a79f55b6498af3,
      0xb3e1e4a68b1ba9bc600200349546d7addb7d7b339e0007ff19d464a3fd148f721140002000185bd94de5,
      0x020011863739a17792f96eb60008003ccda0afc0dc034243700036bb9dd947c17746eef5524000800503,
      0x35cc730007fe750862234e5ef4676d88001ffe5c544958838902cb5a200080096006647d962a48718e00,
      0x0b734d13ed3e80001ffef8a8c94555e0e2beda8000db01d990fdac937bb8f6570001fff20509a9c3020c,
      0xff2683ec4bfc43494ec3380080042003c94bce4517e3c3000200130baab4d034ddbdcaf8000800a2b0f3,
      0x884000dae6b523352c428496d7ec80020085154682a5bdd26c51e40007fed8a3b4309a1f43b0d388001f,
      0xc1b2a3cd558001ffe60c83432af821f86d330007fe5228f355a85be988ede8001ffe35e155eeba004c9a,
      0x7f795e2122d1809e05000800d46aad9edb5a2b82d308001ffcca9bbeac33025ae73abc007ffdfc33b48f,
      0x40080013cd991d6d243c45e0ec0036b88b13af4178e05cd36210007ff46531bd1fc4bccf93950001ff9d,
      0xa398a4b20020042e3613c209dcf4aaa33e007ff554211d7772b7eb60d53c02001028bbb31ccc8ddea7ed,
      0xcdb4c396c0bfab30007ffa09d7288d8fe18194588001fffa101eb90e7776f1dd3400080023a5b9f5e07c,
      0x7ffb0d5ad8d6841c42f96b00036bd2c96e31305d4d948492de780169d6c89a046c2147f9c40020020646,
      0x79af0001ffc9ae8e7f01e399ca7e2ec007fff69ca78b8a8c48bd3eed0020001430aa086c55afb3c50000,
      0x1a4f37acf27780080094752c2d4297b68a81000020002d9dfe9d1401b2b94d60007ff63b2184bce643dc,
      0xef763b9d5d5628e3591e201ffe9043186972f081902ad3e88008ccafd0907565608b26000200134e3c2a,
      0x08002001186d588fa8e98b9a88500080053b2c550aa152508254a001ffea2f31bf16a0c02e28d4800daf,
      0x8a532e63f8007ff4bd236185312af7786cc00200104720caab7f5f2d606180080049fba2d49155d2fda1,
      0x6583678b8425c27644f2000df953e09ba2afa63a500007ffe02d685fbfbeee0bb23c0020039d1f50b301,
      0x000000000000000000000000000dafba408426d715eb56794a581ffffab8cd2112f88da10bcbc08002aa]
  | 10 => words [
      0xb7f800036bd5773e38c77ba407764c0007ff5e940459fb59e3eb72a00036bba7cddf7be7f0f0ebce6000,
      0x0377ed208ec0000daec575de3d5b12b1f60c00001ffe655f62f6ebc9e7f6d240007ff9cc4b6193dd7c1c,
      0x75fb474f96224a38a490001ffda8ab7de61ee403855c80007ff7f84664e5ccc78cb4b8000200136c5c5b,
      0xc800200264f8df4950c13e359700007fdcb5f1f696de021d8ac00002001bb06fd07afca63cf3d2000daf,
      0x9e144b6f60007ff4360aa6f0a111b6c42400036b693dc44204408c9fc50a0007fd2684ea3fa555d21519,
      0xe9a5b87cb6dbaa822001ff3245e032f9aa4a07a8f5000802a16b909f4ede47934f00001ff6f0f2dc91e9,
      0x01ffdfbdff88a13dec44c9970007fff21827a2e376153382ca0036bc571a8e5d3bc7c232ca58007ff110,
      0xffd3ec000802889b198e6ac99bd4bece001ffac0ac99f0fda9378d2720007fe1c9f26b87136dc7f70d40,
      0x0bd95f0a372aa8002004b751c1ee557153d5688000dafd4ebd0491e6fe70baa54001ffea9944bcac3b2d,
      0x0089a249b4f1c540aa7fa4007ff70d3941171d43570cda8001ffcaa283ae7638b57b2f520007fed723ae,
      0xe00000daf97299107b94e91b82d90001ffa2e5a9cfed0c3615280a000801499dd4230d2cff3e4c200020,
      0xdbb19886b14002005f6f27adb66afc2b2f1100080361fe238926851d860b68002006c769a265d104f74e,
      0xf2625081b4f4ee14678007fe813109bd144a1544c394001fff865907c7417234fbdcdc0080101a22fd80,
      0x4007fff7b3bb76554d643be6cc0036bcb7c0d595f8ac39f44ff8007ff9b076c6117732689907a002008f,
      0xece05172001ff486d3aa2ab52ef024d9be00801a90fac9db23404304913c01ff96cd1afa7658c8f8eb25,
      0x4ce4cbe1d5e119b000800ce68234a61b762edecc8001ffaf0a7ee667ac0e6dc1cc0007fec4df2dff2ccc,
      0x800af38d82858195081ac900036ba2a3e2f96efa23008bd2de77fdd9c3f4e99ff3393e2a24001ffface4,
      0x277b0001ffff6796cc9d2a601052aec007ff79ff77abd5daeab5042d0020000d33b866b20ca1ada10000,
      0x0ad28d9b94778007fff5d9f15e553069e216800020003217103ffef6eb9041e000801346b7d0f530f799,
      0x51bceaad627bf458a7de202003ed9a374a9e62e95eeb93e87ff3f2b02d68ff39a011700001ffdd5f212e,
      0xa8001ffcf9673fe96dc1e4383750007ff5fe42984aeb9880c4f4a002003ea2ce8d0a32ac88ced4800daf,
      0x5609dd477800800db9b19172a8b1263b16c002000bbf2386af739acff9a18007ff61782e96e962145423,
      0xc8b73cca6ccfef2044f1ffb845c67e7f6dfc2698600007ff5cbcaa06a877a4f7a19c001ffd07c87e8a5a,
      0x000000000000000000000000000daea72315cfca956fc72a0a581ffef5adba010e6ac1129f4bc0800286]
  | 11 => words [
      0x814300036be77587787eca0749c144000801434f70cc758df04694600036c2ff3903201bee0e58ae6000,
      0x740723a3cb00000db1476ef75f5e8c49a5dbe0002004565b109d0fc375ba42c0008013c2c878b3212c6e,
      0x4cd141bd702743726350002000a294d340950aef726e8000801162260ad742d17a18740001ffe226c092,
      0x58001ff669d35342b14d108d8ec0008030ff899ad9f4c0c8c0038001ffa544862963a884e2cfba000daf,
      0xe32f1b39200080032db0658c27ece9e69300036caa8461bdbdc883a407ac00080442075afa6549648440,
      0xa5661339b9ce7446e00201515cc8f671b8e98868c80007fa18a970079add89588d300020112ce9adddd4,
      0x01fffb162c5115be6e48b48c0007ff6ab487691fdd14b5b3940036c83a93c93a8a578a105eb00080281f,
      0x977b890007fdb776b23e6ca7f0652cd4002011102aa750fdee6e733ea0008028a8c064e1f03b7062a880,
      0xfefa8517354780001ff2cfbd554ab7e32200bcc000dac4d2ee3272bcb1fea901800200a834f86f542220,
      0x0278e1328d59e4089de5b000800902f56ef17750a44f010002003462b115360f16175058000801a64a3e,
      0x338000db0496d432e069f5846b258001ffb279c35bfe69733c88240007ff22115d32353d3f51de980020,
      0xeb356e18240001ff8bb2706be4fd9646c8c70007fa1cb99e231b17c85ad138001ff3102a61ad4bf04084,
      0x3404b07efba34602e20008023d7a34ac48ba6db9f1d0002002a3b84ea64b39330f1c9c007ff5f2339826,
      0x4007fedb13fe14363bf4f115ec0036c828368e399bf8c40e6420008039fbf314759cdd0f98904001ff0b,
      0xbd9761e2002010c710c184d8e2ff5070be007fc9889f5fb45df73986b83c0200ba97177aff4ef1478961,
      0xfb67653535a8ee30007ff9b62c5a5033d89312748002010f2c3bf51e68ace65550000803bab30f05a07c,
      0x7fe6661faaea392e59b6a500036ca4dd9c903ed05c2af90ade7804aa165734e16b0eab0594001ff86d45,
      0x6a7e0002004975a49c0a3bb80737c6c00800b4f20ce403740a96399d001ffd40a3077a5db264a89a4000,
      0xa4c5ec3c3a978007fde9ae221689f199ee6820002005355e8db3bc602bfae3e0007ff0ae66880d4bfaf9,
      0x2591a97df4f5bda6474e201ffc154a7855cc9d76ff9653e8801099e713948f7d1047080002001594a66f,
      0x980020047a8cff88900fa6f30b900080114af987602ff89a1aaea001ff7067360a0f7314e69348800dae,
      0x0ee47905f8007fe3639ea763875dea0421c001fffc466d3be7f4e70691a18008009fdf53440f2c4edc62,
      0x262b9d897f7c0cbd44f200ee0c0412c9c1f61fae08000801ddd4695176a7add57cdc001ffce14c460043,
      0x000000000000000000000000000db172532ddad8c439842d9a582000b73bb93b6d30194788cbc07fdf3f]
  | 12 => words [
      0xee9400036bc267fce75762b98951540007fe3bc45547c4f596d952600036b5e5dce94be5a1876f126000,
      0x0c53c12e7818000dada070f9772b92faf12f00001ff95205058b123ecd378940007fe38d5aa5ce3d484e,
      0x43ec3eae8763a4ee16300020029e44cb7e14f5919b0a80007fe903c45501ec6b9543b80002003e9bba22,
      0xa800200e2bf14816524f31b06b00007fde06bd0980949f585c550002007d3649966745acbe7caa000daf,
      0x8e28dff5600080199729356d201b12374a00036ac2f3040a653c6523727e0007fd039d532a4f25eb9285,
      0xa2923e9ae995b6bda001fee3b9857351197d903653000807630b0d2fb7c70ea992c0001ff38a31f761bf,
      0x020010ad358239da2bd9d97900080103ca8caaf9d4b55e0bde0036ad854527ea5a31b1bc5588007fc949,
      0xe96836000800cfd4abe8e7cdba5c653a001fe8a63c4b70a1696821e220007fdd4dbe637a3747b2ad03c0,
      0x30111ed9c366380020131b9b4b88f06923282d8000db4a427d4fbc475c438a4dc001ff2cb94b4d7aad95,
      0xfbe1a35c8a4b794937ffbc007ffd8c90fabbf40159fce98001fffc27ae52491a298728360007fed4382c,
      0x578000daeb2d4a7781e7c72e6a2e000200c4213ddccf449b447c9e0008004a2a9e9a8c1900d02bb0001f,
      0xe77d48a650c00200259c71607a26cd949c45000805ac17a93c0766545933a800200b6e50475bace2e5be,
      0xdaf4f210800014b30c8007fd7c04c5bc7576ad8b8c6c00200189b90e4c7812b8934a7c007ff0af02d988,
      0x4008025ec937d4afd6c963b68c0036ad860d3789f05c8052d948007faa0a98df1e666044502ee002010c,
      0x82165c32001ff35667e74d46503fb4a3be0080424f9c012138cc766fb53c01ff6a0fe173a3cc5a9623e5,
      0xb2f7cd80e1db99b0007fffbb68401e99d80f3d6c8001fe9756527a95cb8c7c3cdc0007fa1fd8dc1dc743,
      0x8025d4f561e55ffc7edae500036adda604766bacc7cd2a92de77fa295edb9e20c460c4bae400200f80ab,
      0xdc1b0001ffba19e98dc133e1c6c6aec0080006b8808fe986ca2df52d002004ffd03c90f5f5bb95990000,
      0x3d64dd466467800803e407b438167a1e6feac0001ff52fadc6d2dbde70457fe00080037cc9f5a5e9692a,
      0x3b08f6a66c288ccbe11e2020011bf53578b8ede1975b13e87fe803820ba80587437d280002001a133d29,
      0xe8001ffcb9ab936f90aa0d4c0250007feeb991694e63f3573d28a00200adc999f18797f851ca84800db2,
      0x6a6104927800802ca51a6351f58fabc44ec001ffb3555ed5202cd717bec18007ffe7569121477ea586cb,
      0x4b5f19e6fe46ec7044f1fedbf7359de84777fc86300007fd7a09a14f8fdf6b591c5c002007ded3d1f495,
      0x000000000000000000000000000dacc19d0e8629a97a02774a5820013cf1aecf15efc2f4cf4bc0803e49]
  | 13 => words [
      0x6cb000036c163ccc8c9df802a3c6980008016908998b1c971fbe09a00036c39dd8ff3f68f4580c6c6000,
      0xe5f2ddc54944000dafd4f104c28a27104ac000002003e66924bc183eca57fbc000800b5cfc35afd6b972,
      0xfde79567dbabaa3dc560001ffcfc67455f74230b8f48800080157357d4567c38539c500001ffdc08d7fd,
      0x58001ff5136490e8a5e7f3f692000080026a9b3bc9c652ed4cb58001ff932d47063ff1991a14ae000daf,
      0x042c6c9de0007fdd6c0ce15ae848029f2300036cb693790517bbd98bc1c0000800981603298455c3d892,
      0x3be7fbff046fb3f16002005cf341ce2ace349211920007fb61692dabe095701b8fc000200180aa8b0492,
      0x020026d2b51b4b7b84fff4320007ffffb28cc840e7c470efd80036c8c9b9e6a7659a112484a000801c69,
      0xcd724f0008000d4f340f8c4e4d732e0000200f60a6e33fe3f810cf3ca0008017d901761ca313737f7700,
      0x0c776b7888b360001ff24bfcf10b49968745850000dac38639c454d82b7eba9e0002005b056960c42778,
      0x01cb3f02b636377b87b128007ff944d4f07f1596ffa8830001ffcf4e2d31a4df5e5623a00007fffd4280,
      0xca4000dafb708163e1edb4d1134c8001ff848b7d8653f2e4f289cc0008000f1b841a4344d0de37c80020,
      0x29f6b0ac5e8002001c5271f123b6f99ceca30007fd96b17b7af9165e642068001ffc867d91e1874aef47,
      0xafb91a8dc6fd4bf7d70008016924354eb801a88c8a38001ffc15af389dc136081feb7c0080155f8fc156,
      0x4007fe0a02989d7cd4e7ac4f6c0036c97b4d28d5c3e667fab9b0008030cd74c3402efff62fff8001ff79,
      0xbb69a6f2002003aff67bffbd18fde733be007fd6d54c34cf10e49ed4413c0200240642325266962aaead,
      0xe74ff67a558dcc30007fff9152be0f8014917bf0800200ced7be8c99d01d68a2e40008042a6e8cc1f8d5,
      0x7fdda9c96d6972eedec0d700036c71d57c4042b676c23ef2de78033e28e42df2a37f5840e4001ff52602,
      0xf5730001ffff7a2cd3f1636e60e6f6c007ff22404b7339971c490d8d001ffafa391bc85dc8b954cf8000,
      0x3b5c4f2979a78007fd68e1f6c8db5b14143b40002007432af3d5a13c243eebe0008001e0baa0fe25fa76,
      0x98f306b9f70ec3038dfe2020007e9d026559d9089fe753e880121825dea9c7aed0487a0001ffd73b1a7c,
      0xa80020000291ad47d9e21e84b0d0008004519ac91d565ca3a226a001ff8b9b81d62a37f7ef5724800dad,
      0xcd9ec678f8007fe20571cc60b19d145786c002005a8f49945123a1a947298007ff97e7b079b557ed60e9,
      0xefa30a053c3d76a644f2009312fbc0d43e4e5b6a580008019327882a1631e36caa7c001ffb048173b89f,
      0x000000000000000000000000000db142f09e3417a3229aa8ca581ffe4dfdfc958dac42c1eacbc07fd53f]
  | _ => 0

private def rem14 : ℕ → ℕ
  | 14 => words [
      0xf1d400036bc373ac9b030563b454cc0007ffa9ebfc59c7b18a2d74600036bd2db5dfc7aaff58f8276000,
      0x7a3a21eab7b0000dafea1a5932616b2b221180001fff8b7285cc516b55329540008002bc79e56df0436a,
      0x1c0c86dec7496087ca90002001a64dea9921fe66586380007ff5da32a0ef79f3a10220000200062335a5,
      0xc8002002f446a14310763c4c56000080042a6cd1ab6896f8a8560002001f9fc9c1e6b842e2c1f2000daf,
      0xc00f0739600080099556eac35236f1a23000036bb32f8fd3e5d8f5ca3d7200080054512762d8fe4c13d0,
      0x1f49df61e6e03aa120020008515564aec1a49f1451000800ed8d6abf83d585779640002000f845c1eced,
      0x01ffe1d5573a7a404fc7a1cb0007ffa7c5d72c07662c0cfab20036bc15b65bcf1ea502af9eb8007ffd0e,
      0x7f6d100007fff488b60d7afc3a962426001ffba4901ef59e928cbce420007ff70ff0f0b3ae5b90b22240,
      0x880e3f6d563a08002002feb897d139ef55c86f8000db000bb3f779586cf6578a4001fff7d8fbd536de2e,
      0xffebd2c2011451c8ada854008005284ab84f4174920b348002001c3c8d09cd354bd32a6a000800396d6e,
      0x3e0000daf7aa0a5a2518d616be1f000200120a260e3550153cbcb20007fff5e040f1c20083ddb140001f,
      0x13b1f910544001fff53064dc8361714a24890008003ef3b2f6c093cf38ea2800200008e9935db21f3505,
      0x1637bab972102dd3a18007ffcaf528be89001173e844002000ff43b5e85453efa6169c007ffa3f67e174,
      0x4008007eba01fa06933c3cafcc0036bbd5178b476b3ccca3bd98007ff91d048b03104d8e2e4a20020011,
      0x29001e32002000a53875cd4a3dd2d7c0be0080093bec06630b5c58f5553c0200089ef2dd5e04fa410595,
      0x8bbe215207e648b000800066f58393b4ec8befd08001ffe15a02bd8d1e8db8ff7c0007ff3ce0dc04ba92,
      0x800a58ec70c44d91dad11d00036bc8be29ad2007b431f0a2de77ff88f0b0870e503bf4ab24002001ccc9,
      0x0c3b0002001921d0a4066ab2e32d2ec008008358a81c72d207a1e92d002001daa80fecde123ba4540000,
      0x36194329c0078008006a64ea1cb46148f9b300001ffed94ea702067158eef9e0007fff50abe545fbafd7,
      0xc912b4b11e882de4af9e201fffd45692a0d2c0a1c23893e87ffca8bef698d9e5f5fe58000200096df1cf,
      0x68002000deb9558049dd68260450008002234fbaeac7194c7980a002001c8188a2a54d306993b4800daf,
      0xd5221b0d78008004f957456664031dab86c001ffec288ba211df7125dc5180080058b2c1d6ca2c712287,
      0x4a77d56f35090c4444f1ffed344869d03d88842c400007ffbd7aa84c0c2c2e7d40dc002000b927972515,
      0x000000000000000000000000000daf2dc0ebd29552d68b538a5820005e74000d489d3452de4bc080070b]
  | _ => 0

private def rem (k : ℕ) : Table := triangle 102 <|
  if k < 7 then rem0 k else
  if k < 14 then rem7 k else
  rem14 k

private def tree : BernsteinTree 14 12 := .leaf fun _ => ident

private def multiplier : ℤ := 1201200000000000000

-- Check both expansions at fifteen distinct nodes.
set_option maxHeartbeats 8000000 in
-- Each node compares all 12 rows in packed form.
private theorem conversion : checkConversion 14 12 coeff controls = true := by
  apply conversion_sound
  decide +kernel

-- The two Gram products include all powers through degree fourteen.
set_option maxHeartbeats 8000000 in
-- Check the coefficients of both squares together for every pair of rows.
private theorem squares : checkSquares 12 6 controls rem facX facY multiplier = true := by
  apply squares_sound
  decide +kernel

-- Check strict dominance of all fifteen symmetric controls.
set_option maxHeartbeats 8000000 in
-- The identity congruence suffices on the whole interval.
private theorem pass : checkBernsteinTree tree rem = true := by
  apply leaf_sound
  decide +kernel

private theorem positive (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (mega9Dissenting finalMid s).PosDef :=
  outer_posDef (b := 1201200000000) (q := denom) (r := multiplier)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    blocks conversion squares pass hs (rows_eq s) (charge_eq s)

end Deviation

end MidCert

/-- Strict positivity of the 13 by 13 interior matrix on the closed interval. -/
theorem finalMid_interior_posDef (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (mega9Interior finalMid s).PosDef :=
  MidCert.Inside.positive s hs

/-- Strict positivity of the 14 by 14 exterior matrix on the closed interval. -/
theorem finalMid_exterior_posDef (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (mega9Exterior finalMid s).PosDef :=
  MidCert.Outside.positive s hs

/-- Strict positivity of the 12 by 12 dissenting matrix on the closed interval. -/
theorem finalMid_dissenting_posDef (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (mega9Dissenting finalMid s).PosDef :=
  MidCert.Deviation.positive s hs

/-- The shared vertex block is positive pointwise and its semicircle mean lies below R. -/
theorem finalMid_vertex_bounds :
    (∀ s ∈ Set.Icc (-1 : ℝ) 1, (finalMid.V s).PosDef) ∧
    (finalMid.R - ∫ t in (-2 : ℝ)..2,
      Quartet.semicircleDensity t • finalMid.V (t / 2)).PosDef :=
  ⟨fun s hs => (finalMid_exterior_posDef s hs).submatrix Sum.inl_injective,
    finalMid_R_sub_semicircle_posDef⟩

variable {Ω Γ Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace Λ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Γ} {κ : Measure Λ}
  {t : Ω → ℝ} {s : Γ → ℝ} {r : Λ → ℝ}
  {y z₁ z₂ : Ω → Fin 3 → ℝ} {w : Γ → Fin 5 → ℝ} {d : Λ → Fin 3 → ℝ}

/-- Middle-interval forcing with the scalar, static and pointwise outer tests discharged.
The remaining inputs are the measure, moment and payment hypotheses. -/
theorem finalMid_outer_contradiction {ι : Type*} [Fintype ι] {x v : ι → Fin 5 → ℝ}
    {G : Square 7} {C W₀ : ℝ}
    (ht : ∀ᵐ i ∂μ, t i ∈ Set.Icc (-2 : ℝ) 2)
    (hs : ∀ᵐ j ∂ν, s j ∈ Set.Icc (-2 : ℝ) 2)
    (hu : ∀ᵐ k ∂κ, r k ∈ Set.Icc (-2 : ℝ) 2)
    (ii : Integrable (fun i =>
      mega9Energy finalMid (t i) (mega9W finalMid.c (t i) *ᵥ mega9Lift (y i))) μ)
    (ie : Integrable (fun j => mega9Energy finalMid (s j) (mega9WE *ᵥ w j)) ν)
    (idv : Integrable (fun k =>
      mega9Energy finalMid (r k) (mega9Wd finalMid.c (r k) *ᵥ d k)) κ)
    (ik : Integrable (fun i => mega9StarForm finalMid (t i) (mega9Lift (y i))) μ)
    (ip : Integrable (fun i => mega9Pair finalMid (t i) (y i) (y i)) μ)
    (ikd : Integrable (fun k => mega9StarForm finalMid (r k) (mega9Iota *ᵥ d k)) κ)
    (ipd : Integrable (fun k => mega9Pair finalMid (r k) (d k) (d k)) κ)
    (ike : Integrable (fun j => w j ⬝ᵥ mega9KE finalMid (s j) *ᵥ w j) ν)
    (hstar : (∫ i, mega9StarForm finalMid (t i) (mega9Lift (y i)) ∂μ) +
        (∫ k, mega9StarForm finalMid (r k) (mega9Iota *ᵥ d k) ∂κ) =
        ∫ i, mega9StarForm finalMid (t i) (mega9Lift (z₁ i)) ∂μ)
    (hpair : 3 * (∫ i, mega9Pair finalMid (t i) (y i) (y i) ∂μ) -
        (∫ k, mega9Pair finalMid (r k) (d k) (d k) ∂κ) =
        3 * ∫ i, mega9Pair finalMid (t i) (z₁ i) (z₂ i) ∂μ)
    (hG : G.PosSemidef)
    (hW : W₀ ≤ ∫ j, s j * (w j 0) ^ 2 ∂ν)
    (hupper : (∫ i,
          mega9Energy finalMid (t i) (mega9W finalMid.c (t i) *ᵥ mega9Lift (y i)) ∂μ) +
        (∫ k, mega9Energy finalMid (r k) (mega9Wd finalMid.c (r k) *ᵥ d k) ∂κ) +
        (∫ j, mega9Energy finalMid (s j) (mega9WE *ᵥ w j) ∂ν) ≤ C +
        ∑ i, (2 * (x i ⬝ᵥ mega9ZV finalMid *ᵥ v i) -
          (x i ⬝ᵥ finalMid.xi *ᵥ x i + 3 * (v i ⬝ᵥ finalMid.rho *ᵥ v i))))
    (hcharges : C + (∫ i, mega9StarForm finalMid (t i) (mega9Lift (z₁ i)) ∂μ) +
        3 * (∫ i, mega9Pair finalMid (t i) (z₁ i) (z₂ i) ∂μ) +
        (∫ j, w j ⬝ᵥ mega9KE finalMid (s j) *ᵥ w j ∂ν) +
        ((∑ i, ∑ j, finalMidLext i j * G i j) +
          finalMid.eff * ((∫ j, s j * (w j 0) ^ 2 ∂ν) - W₀)) ≤ 0) : False := by
  obtain ⟨_, hc, _, _, _, _, he, _, hw, hp, _, hd⟩ := finalMid_params_valid
  exact mega9_outer_contradiction (p := finalMid) (lt_trans (by norm_num) hc)
    he hw hp hd finalMid_dissentingBlock_posDef finalMid_R_posDef
    finalMid_interior_posDef finalMid_exterior_posDef finalMid_dissenting_posDef
    ht hs hu ii ie idv ik ip ikd ipd ike hstar hpair finalMid_gramResidual_posSemidef
    hG hW hupper hcharges

end

end Paley.Higher
