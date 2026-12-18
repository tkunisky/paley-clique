/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.LobattoQuadratureBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Row 13 tree tests

The data are from the verification certificate. The block order is that of `Geometry(8, True)`.
The three tests share the exact denominator of the Bernstein and signed-chain tests.

The checker applies W, D and Wᵀ from right to left to the vector of powers of 2^176.
The sparse action of D uses the two-by-two distance blocks and copies of K and Z.
Thus each multiplication computes all columns at once. A bit mask checks every entry of
the residual from a scalar matrix. The proof bounds the digits before using the mask,
so carries between signed entries cannot hide a failed check.
For target diagonal d the residual bound is 2^121 per entry, with (n + 2) 2^121 < d.
This implies strict diagonal dominance including the possible error on the diagonal.
-/

public section

set_option linter.mathlibStandardSet true
set_option autoImplicit false

namespace Paley.Higher

open Matrix Finset Paley.Tree Paley.Tree.Cholesky

namespace Row13Tree

abbrev Words := ℕ → ℕ → ℕ

variable {n : ℕ}

@[expose] def tally (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec 0 (fun i s => Nat.add s (f i)) n

private lemma tally_eq (f : ℕ → ℕ) :
    (tally n f : ℤ) = ∑ i ∈ range n, (f i : ℤ) := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    change ((tally n f + f n : ℕ) : ℤ) = _
    rw [Nat.cast_add, ih, sum_range_succ]

private lemma total_eq (f : ℕ → ℤ) : total n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    change total n f + f n = _
    rw [ih, sum_range_succ]

private lemma every_iff {p : ℕ → Bool} :
    every n p = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    change (every n p && p n) = true ↔ _
    rw [Bool.and_eq_true, ih, Nat.forall_lt_succ_right]

/- Shift the coefficients by a common bias. Both long sums then reduce by natural
arithmetic in the kernel, with only three signed operations at the end. -/
@[expose] def fastDot (n bias : ℕ) (a : ℕ → ℕ) (v : ℕ → ℤ) : ℤ :=
  (tally n (fun j => Nat.mul (a j) (v j).toNat) : ℤ) -
    tally n (fun j => Nat.mul (a j) (-(v j)).toNat) - (bias : ℤ) * total n v

private lemma fastDot_eq (bias : ℕ) (a : ℕ → ℕ) (v : ℕ → ℤ) :
    fastDot n bias a v = ∑ j ∈ range n, ((a j : ℤ) - bias) * v j := by
  simp only [fastDot, tally_eq, total_eq, Finset.mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  change ((a j * (v j).toNat : ℕ) : ℤ) - (a j * (-v j).toNat : ℕ) - _ = _
  rw [Nat.cast_mul, Nat.cast_mul, ← mul_sub, Int.toNat_sub_toNat_neg, sub_mul]

@[expose] def place (i : ℕ) : ℕ := 1 <<< (176 * i)

private def pack (n : ℕ) (f : ℕ → ℤ) : ℤ := ∑ j ∈ range n, f j * place j

private lemma place_succ (j : ℕ) : place (j + 1) = 2 ^ 176 * place j := by
  simp only [place, Nat.shiftLeft_eq, one_mul, mul_add, mul_one, pow_add]
  rw [mul_comm]

private lemma pack_succ (n : ℕ) (f : ℕ → ℤ) :
    pack (n + 1) f = f 0 + 2 ^ 176 * pack n (fun j => f (j + 1)) := by
  rw [pack, sum_range_succ', add_comm]
  simp only [pack, place_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Finset.mul_sum,
    show place 0 = 1 from rfl, Nat.cast_one, mul_one, mul_left_comm (2 ^ 176 : ℤ)]

@[expose] def mask (n : ℕ) : ℕ :=
  Nat.rec 0 (fun _ s => (2 ^ 122 - 1) + 2 ^ 176 * s) n

@[expose] def small (n : ℕ) (z : ℤ) : Bool :=
  decide (0 ≤ z) && Nat.beq (z.toNat &&& mask n) z.toNat

private lemma small_step {z : ℕ} (h : z &&& mask (n + 1) = z) :
    z % 2 ^ 176 < 2 ^ 122 ∧ (z / 2 ^ 176) &&& mask n = z / 2 ^ 176 := by
  change z &&& ((2 ^ 122 - 1) + 2 ^ 176 * mask n) = z at h
  constructor
  · have hm := congrArg (· % 2 ^ 176) h
    rw [Nat.and_mod_two_pow, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by decide +kernel : 2 ^ 122 - 1 < (2 : ℕ) ^ 176)] at hm
    exact hm ▸ (Nat.lt_of_le_of_lt Nat.and_le_right (by decide +kernel :
      2 ^ 122 - 1 < (2 : ℕ) ^ 122))
  · have ht := congrArg (· >>> 176) h
    rw [Nat.shiftRight_and_distrib, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.add_mul_div_left _ _ (by decide +kernel),
      Nat.div_eq_of_lt (by decide +kernel : 2 ^ 122 - 1 < (2 : ℕ) ^ 176),
      zero_add] at ht
    exact ht

private lemma unpack {f : ℕ → ℤ} (h : small n (pack n f) = true)
    (hb : ∀ i < n, |f i| ≤ 2 ^ 174) : ∀ i < n, 0 ≤ f i ∧ f i < 2 ^ 122 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    simp only [small, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at h
    obtain ⟨hm, ht⟩ := small_step h.2
    have he := Nat.mod_add_div (pack (n + 1) f).toNat (2 ^ 176)
    have h0 := abs_le.mp (hb 0 (Nat.succ_pos _))
    have hp := pack_succ n f
    have hd : f 0 = ((pack (n + 1) f).toNat % 2 ^ 176 : ℕ) ∧
        pack n (fun j => f (j + 1)) = ((pack (n + 1) f).toNat / 2 ^ 176 : ℕ) := by
      omega
    rintro (_ | i) hi
    · omega
    apply ih (f := fun j => f (j + 1)) _ (fun j hj => hb _ (Nat.succ_lt_succ hj))
      i (Nat.lt_of_succ_lt_succ hi)
    simp only [small, hd.2, Int.natCast_nonneg, decide_true, Bool.true_and, Int.toNat_natCast,
      Nat.beq_eq, ht]

/- The lower triangle of W is stored by columns. Each 19-bit field is biased by 2^18.
The zeros above the diagonal take no space and do not enter either product. -/
@[expose] def coeff (W : ℕ → ℕ) (i j : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight (W j) (Nat.mul 19 (Nat.sub i j))) 524287

private def lowerW (W : ℕ → ℕ) : Table := fun i j =>
  if j ≤ i then (coeff W i j : ℤ) - 262144 else 0

@[expose] def series (n : ℕ) : ℤ := (tally n place : ℤ)

@[expose] def input (n : ℕ) (W : ℕ → ℕ) (j : ℕ) : ℤ :=
  (tally (n - j) (fun k =>
    Nat.shiftLeft (Nat.land (Nat.shiftRight (W j) (Nat.mul 19 k)) 524287)
      (Nat.mul 176 (Nat.add j k))) : ℤ) -
      262144 * (series n - series j)

private lemma input_eq (W : ℕ → ℕ) {j : ℕ} (hj : j < n) :
    input n W j = pack n (fun k => lowerW W k j) := by
  have hs : series n - series j = ∑ k ∈ range (n - j), (place (j + k) : ℤ) := by
    simp only [series, tally_eq]
    rw [sub_eq_iff_eq_add, add_comm, ← sum_range_add, Nat.add_sub_of_le hj.le]
  rw [input, hs, tally_eq, Finset.mul_sum, ← sum_sub_distrib, pack]
  conv_rhs => arg 1; rw [← Nat.add_sub_of_le hj.le]
  rw [sum_range_add, sum_eq_zero (f := fun k => lowerW W k j * (place k : ℤ))
    (s := range j) (fun k hk => by simp [lowerW, (mem_range.mp hk).not_ge]), zero_add]
  refine sum_congr rfl fun k _ => ?_
  have he : Nat.sub (j + k) j = k := Nat.add_sub_cancel_left j k
  simp only [lowerW, coeff, he]
  change (((Nat.land (Nat.shiftRight (W j) (Nat.mul 19 k)) 524287) <<<
    (176 * (j + k)) : ℕ) : ℤ) - _ = _
  simp only [Nat.le_add_right, ↓reduceIte, place, Nat.shiftLeft_eq, one_mul,
    Nat.cast_mul, sub_mul]

abbrev Op := (ℕ → ℤ) → ℕ → ℤ

@[expose] def product (n : ℕ) (A : Op) (W : ℕ → ℕ) (i : ℕ) : ℤ :=
  fastDot (i + 1) 262144 (coeff W i) (A (input n W))

@[expose] def checkRow (n : ℕ) (A : Op) (W : ℕ → ℕ) (d : ℤ) (i : ℕ) : Bool :=
  small n (product n A W i + 2 ^ 121 * series n - d * place i)

@[expose] def dot (n : ℕ) (f g : ℕ → ℤ) : ℤ := ∑ j ∈ range n, f j * g j

private def congr (n : ℕ) (A : Table) (W : ℕ → ℕ) : Table := fun i j =>
  dot n (lowerW W i) (fun k => dot n (A k) (lowerW W j))

private lemma dot_pack (a : ℕ → ℤ) (M : Table) :
    dot n a (fun j => pack n (M j)) = pack n (fun i => dot n a (fun j => M j i)) := by
  simp only [dot, pack, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [sum_comm]

private lemma product_eq (A : Table) (W : ℕ → ℕ) (F : Op)
    (h : ∀ v i, i < n → F v i = dot n (A i) v) {i : ℕ} (hi : i < n) :
    product n F W i = pack n (congr n A W i) := by
  rw [product, fastDot_eq]
  unfold congr
  rw [← dot_pack (lowerW W i) (fun k j => dot n (A k) (lowerW W j))]
  symm
  refine (sum_subset (range_mono hi) ?_).symm.trans ?_
  · intro k _ hk
    simp [lowerW, show ¬ k ≤ i by simp only [mem_range] at hk; omega]
  refine sum_congr rfl fun k hk => ?_
  have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [h _ _ (hk'.trans_lt hi)]
  simp only [lowerW, hk', ↓reduceIte, Nat.cast_ofNat]
  congr 1
  refine (dot_pack (n := n) (A k) (flip (lowerW W))).symm.trans ?_
  refine sum_congr rfl fun j hj => ?_
  rw [input_eq W (mem_range.mp hj)]
  rfl

private lemma dot_bound {f g : ℕ → ℤ} {a b : ℤ} (hf : ∀ i < n, |f i| ≤ a)
    (hg : ∀ i < n, |g i| ≤ b) : |dot n f g| ≤ n * (a * b) := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  have h : ∀ j ∈ range n, |f j * g j| ≤ a * b := fun j hj => by
    rw [abs_mul]
    exact mul_le_mul (hf j (mem_range.mp hj)) (hg j (mem_range.mp hj)) (abs_nonneg _)
      ((abs_nonneg _).trans (hf j (mem_range.mp hj)))
  simpa only [sum_const, card_range, nsmul_eq_mul] using sum_le_sum h

private lemma lower_bound (W : ℕ → ℕ) (i j : ℕ) : |lowerW W i j| ≤ 2 ^ 18 := by
  have hc : coeff W i j ≤ 524287 := Nat.and_le_right
  rw [lowerW, abs_le]
  split <;> omega

private def residual (n : ℕ) (A : Table) (W : ℕ → ℕ) (d : ℤ) (i j : ℕ) : ℤ :=
  congr n A W i j + 2 ^ 121 - if j = i then d else 0

private lemma error_bound {A : Table} {W : ℕ → ℕ} {d : ℤ} (hn : n ≤ 256)
    (hd : 0 < d) (hd' : d ≤ 2 ^ 130) {F : Op}
    (hfwd : ∀ v i, i < n → F v i = dot n (A i) v) (ha : ∀ i < n, ∀ j < n, |A i j| ≤ 2 ^ 116)
    {i : ℕ} (hi : i < n) (hc : checkRow n F W d i = true) (j : ℕ) (hj : j < n) :
    |congr n A W i j - (if j = i then d else 0)| ≤ 2 ^ 121 := by
  have hf : pack n (residual n A W d i) =
      product n F W i + 2 ^ 121 * series n - d * place i := by
    rw [product_eq A W F hfwd hi]
    simp only [pack, residual, sub_mul, add_mul, ite_mul, zero_mul, sum_sub_distrib,
      sum_add_distrib, sum_ite_eq', mem_range, hi, ↓reduceIte, series, tally_eq, Finset.mul_sum]
  have h : small n (product n F W i + 2 ^ 121 * series n - d * place i) = true := hc
  rw [← hf] at h
  have hb (k : ℕ) (_ : k < n) : |residual n A W d i k| ≤ 2 ^ 174 := by
    have ht (l : ℕ) (hl : l < n) :
        |dot n (A l) (lowerW W k)| ≤ 256 * (2 ^ 116 * 2 ^ 18) := by
      refine (dot_bound (a := 2 ^ 116) (b := 2 ^ 18) ?_
        (fun m _ => lower_bound W k m)).trans ?_
      · exact ha l hl
      · omega
    have hx : |congr n A W i k| ≤ (n : ℤ) * (2 ^ 18 * (256 * (2 ^ 116 * 2 ^ 18))) :=
      dot_bound (fun l _ => lower_bound W i l) ht
    rw [abs_le] at hx
    rw [residual, abs_le]
    split <;> omega
  have := unpack h hb j hj
  unfold residual at this
  rw [abs_le]
  omega

private lemma congr_real (n : ℕ) (A : Table) (W : ℕ → ℕ) (i j : Fin n) :
    (congr n A W i j : ℝ) =
      (scaled n (lowerW W) 1 * scaled n A 1 * (scaled n (lowerW W) 1)ᵀ) i j := by
  rw [Matrix.mul_assoc]
  simp only [congr, dot, Int.cast_sum, Int.cast_mul, Matrix.mul_apply, scaled, of_apply,
    Int.cast_one, div_one, transpose_apply]
  simp only [← Fin.sum_univ_eq_sum_range]

private lemma strict {M : Square n} {d b : ℝ} (hd : (n + 2 : ℝ) * b < d) (hb : 0 ≤ b)
    (h : ∀ i j, |M i j - (if j = i then d else 0)| ≤ b) (i : Fin n) :
    ∑ j, |M i j| < 2 * M i i := by
  have hd' : 0 ≤ d := (mul_nonneg (by positivity) hb).trans hd.le
  have hu (j : Fin n) : |M i j| ≤ b + (if j = i then d else 0) := by
    refine le_trans (abs_sub_abs_le_abs_sub (M i j) (if j = i then d else 0) |>.trans
      (h i j) |> sub_le_iff_le_add.mp) ?_
    split <;> simp [abs_of_nonneg hd']
  have hl := (abs_le.mp (h i i)).1
  rw [ite_eq_left rfl] at hl
  refine lt_of_le_of_lt (sum_le_sum fun j _ => hu j) ?_
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_ite_eq', ite_eq_left (mem_univ i)]
  linarith only [hl, hd]

/-- The checker uses a sparse matrix action, a packed lower triangular witness
and an integer target diagonal. It needs no assumption on the rank of the witness. -/
theorem posDef_of_sparseCongruence {A : Table} {W : ℕ → ℕ} {q d : ℤ}
    (hq : 0 < q) (hn : n ≤ 256) (hd : (n + 2 : ℤ) * 2 ^ 121 < d) (hd' : d ≤ 2 ^ 130)
    {F : Op} (hfwd : ∀ v i, i < n → F v i = dot n (A i) v)
    (hs : ∀ i < n, ∀ j < n, A i j = A j i) (ha : ∀ i < n, ∀ j < n, |A i j| ≤ 2 ^ 116)
    (hc : every n (checkRow n F W d) = true) : (scaled n A q).PosDef := by
  have hp : (scaled n A 1).PosDef := by
    apply posDef_of_congruence_strictDiagDom (W := scaled n (lowerW W) 1)
    · exact IsSymm.ext fun i j => by
        simp only [scaled, of_apply, hs _ i.isLt _ j.isLt]
    apply strict (b := 2 ^ 121) (d := d) (by exact_mod_cast hd) (by positivity)
    intro i j
    rw [← congr_real]
    have he := error_bound (A := A) hn (by omega : 0 < d) hd'
      hfwd ha i.isLt (every_iff.mp hc _ i.isLt) j j.isLt
    simpa only [Int.cast_abs, Int.cast_sub, apply_ite Int.cast, Int.cast_zero, Int.cast_pow,
      Int.cast_ofNat, Fin.val_inj] using (Int.cast_le (R := ℝ)).mpr he
  have he : scaled n A q = (q : ℝ)⁻¹ • scaled n A 1 := by
    ext
    simp only [scaled, of_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_one, inv_one,
      mul_one, div_eq_mul_inv]
    rw [mul_comm]
  rw [he]
  exact hp.smul (inv_pos.mpr (by exact_mod_cast hq))

/- Hexadecimal literals are little-endian by chunk, 320 bits per full chunk. -/
@[expose] def chunks (a : List ℕ) : ℕ :=
  a.foldr (fun x y => x + (y <<< 320)) 0

@[expose] def aNum : Table := Degree8.readTable [
  [1106783566782819256800000000000000, 510962989960278576000000000000000],
  [510962989960278576000000000000000, 472014879833670390000000000000000]]

@[expose] def bNum : Table := Degree8.readTable [
  [-81580848201149736600000000000000, -72985792153904537040000000000000],
  [-72985792153904537040000000000000, -95581494438805494000000000000000]]

@[expose] def cNum : Table := Degree8.readTable [
  [-582228159768520221600000000000000, -331601068813512254400000000000000],
  [-331601068813512254400000000000000, 66267281126639214720000000000000]]

/- The lower triangles of the separator and state matrices, in row order.
Each field is the exact numerator at row13Den, plus 2^111. -/
@[expose] def sep0 : ℕ := chunks [
  0x293973550f8be477cc0c00009257bc0279be905af44cf0be0000a684118c488c090a8265da760000,
  0x2c65d0906f6dadfa00007efedf2601c41f6ddf2fa4b280007e3be83cff12979124db068d0000970c,
  0x9fe6858e13d600007eca45ae5f6a534c5cb8766480007ea218ba6b1a407e64410a980000a5426704,
  0xd41e7eaa80007e3ba820eebad1ad21d1f3b10000965e00d1e8ac46273c5309ff000091a8da638ee5,
  0x446e00007f02519be3b53f5b6c7a759000007e2ae1ce91f9dcd1f174512d80007efec92f0c01777f,
  0x00007eca3546062bdda46c002e9280007ea1d9f0930d35ae37048d5e8000a54311203d8d48096550,
  0x91a968ba2952c58be2294f9000008042f4cd49d288f951e78ea300007f024aafca5450916454906f,
  0xca2846aabdd81dd7691b00007e3ba52a5c95f6c6cf4fceef0000965e8b8b5591e92c023884e50000,
  0xb3ec3de8dce4b00000007f0246ae93d70034e717ab1a00007e2addc3417329a1020dbf6f00007efe,
  0xbd41874b71b20000a5430f8c12602d86d9555a4c00007f01986b7925f929d2503b4500007e2a1f70,
  0xb99b78f180007f024845cc78fb9a582068d980007eca36c1ce7eec904fe22e0500007ea1d3997848,
  0xc654000080424199925895d73207c64680007f0190fbfa42a98bfe844d0300008042eaec3cd74ebb,
  0x965e8d8e80041995de0286e3000091a96816ade45bbf81a9]

@[expose] def sep8 : ℕ := chunks [
  0x45b2d62ec64a4df6c78c00007ef45f130a06ba99cbfc83da00007de2b19bfba99a552b213b718000,
  0xe68863ae51c2f8c0e0007ef322f3079dff17bac92b1b80007eac85fd2b408abb7e081d0b80007da7,
  0xe5cf7477e0e200007ffc43a7fb7810ac6378dc52a0007ef343c9a7f0c1648ab8de8900007ffc23bf,
  0x28ee4abf0000802f13be225cfdaa9b67379940007eed8726f6d21f3b5ec20f378000a431c0fc2c2e,
  0x19e190007ffefbb816316a8179ad41f930007eca2d5dc32ea49a3be4852100007e7b8f36dfc7a246,
  0x00007fffa7ad6809060130d32f3ed0007fff0d71738ee3fc20c41daa20007fff95a402837f37e4fb,
  0x7de250a3a62ad9b0ed183aea0000959f03c57dfc9856454403b90000911171e5781e92cc0d6dfe9e,
  0x44e682d36e508a17ec1bc0007ef222059685ffdc37faa50800007ef43c2686c7fd37861448cb0000,
  0xa6e5b717b1686b8e80007eae36921d14ef830ce004dd80007da9678ee10eeb275ed9091f00007ffb,
  0xd171e06c544a40007ff99a7ce0a4e3d58c1b176460007ffb48c97ff410b7ab9f2495c0007ef23ec2,
  0xb85309e440007eed20808b90a11789b9eabb0000a43eee18ad81256f1dff95b600007ffadd84228a,
  0x60c180007fff1fe31083a6b0633abdec70007ffe9f5bdc6112e3ead9b5dc3000802f42db157a39a0,
  0xe0007ffe967adb40863d1da0625640007ecabe428dad32e0f1e09b2e00007e7c6dabc6e0218bbb41,
  0x7ffc88d105dd8b669b6881eaa0007ffb237e5a0d3a1f4d6198a600007fff099fb5b959af7e0a93a6,
  0x563e4dce917d8ee8082c000095ae6f0b4ef4cd9d4539ef1d0000911c6d7d281c42878863a9440000,
  0xdfb681682be837b820007ef20adc6900a2e8f3352bde00007ef43b4c899b8e2fd2f6042000007de2,
  0x2477484123aa00007ffb725e1e71ee0696ec353a80007ef26c417a29fbf1cb0aa17d80007ffb32b5,
  0xe51182a0c0007ff993eb2505cbe4fbe643d100007eae2595454c65d98ca7e84880007da959bded52,
  0xa0fc00007ffc2f6f9a6ab350d87e202e20007ffb70b17599d17298f54b4fc0007ffad962ac65a339,
  0x0000802f420923bf5e883111cce440007eed25494a92ed0380a0045f8000a43ef9b86a4e0e5b891a,
  0x7ffeb0d0badfb66c45523fcee0007fff17a7158caa681513ccde50007ffe9344fae3570f39ccb33a,
  0xb5cf97e576ceb7e252f980007e7c6728bee08f2f7bb9033200007fff1ff57eeea16c71c6ffefc000,
  0x46d1ee883bea6c7e00007ffc83f2a0c01c61ddd5a5cee0007ffb1bd003603ca40a05dd3e40007eca,
  0xcbc0be19624e0000911c7a4bde6c8cc049f650a700007ffd515dc69d406e5c7882bfc0007ffc36d2,
  0xeaa22ab900007ff9c8be2235e8c99f133e2280007fd135805c3c7af83ec6abbc000095ae7bc49146,
  0xaaf040007fea227d3b193afe4c3ce34f00007efd4c670224e27eacfe188c00007dd1dc198e8975e1,
  0x00007feb56f90f1dd75c5df1629b80007fea543f55135bd38fbeb36c40007feb2c3d83cf710a2ba8,
  0x8019085013bf5ae63fa2a50980007ed4d9441937289bfa4830e100007de80cc8519cb8fcbbd98199,
  0xf8e92f36fb74ac6c659c200080191c0c601a82d4edb5b1da8000800cf2b43cbe371f32663fb36000,
  0xc17e595860842d9ec0007fde20ecaf27d010adf670ffc000a23832be1782a6362f0ce5d10000800c,
  0x117638be48816000801e8119f545a48e0c5a0ac980007ee8f413ed7e5522af0463ca00007ffd5b9e,
  0x8391dde700007ff539a480a3a3d344fc16e680007ff5e670bb2bfbe49d6672f840007ff524425501,
  0xf38700007ef48fd500cf0c54a0050c9800007eae34ac7ffb62c0f7cf17f400007ff5f85ddd1cbc05,
  0xe000800aecdc3e9295806afdeb690000800571dd4ce4f29c1d589bef8000800ae0f46b3d6ae55475,
  0x94867dd57184af5475615c7b00008fef35dbcf7351dd3f9817f700008005766f4cb838ede300eff8]

@[expose] def sep16 : ℕ := chunks [
  0xc778f52fd47d6fbd230480007ffa5243ed9e2e20d22dc9ddc0007fd26bcaaff540e728cf6ea14000,
  0x2781ff69c2c7d12480007dcb19512ebc7ca0791a19cc00007fed78dbe99f784656baf815c0007fec,
  0xddaa458fe65dc0007fee53c17f13bd6882ff3caa80007fed8f638322281113e9f90a40007ef85384,
  0xc45ad0a100007dd4517f1f0a4b8352d356f70000800b9dc1f5cfa99dd2f8bf174000801616cb9fd8,
  0x48a44000800b18756d574fed9a58acb240008015765cb4f319d1d69dd31680007ec9050f85b08531,
  0x4000a2873dec843938a32f925b1b00008005f71b76893a01ec7d8f760000800d97619d446fbd3d80,
  0x7ff6bff9552cb3bf187dafd900007ffdac07380b34bad1bce19b20007fdebc7eda1933f4a150d6ee,
  0x148c8d3e35745bfef1f180007ee44f4df5afac740ef79fcf80007ff753826e78d39bd8cd1fda0000,
  0x4edb07e580063f55a0007ff7b8e2b6a9a87f2527335240007ff71ce377784a850d65e65ae000801c,
  0x96bc6bc2067500007ea150be26712b0da86ff02d000080049e94a00efb4e1bf12887400080092022,
  0x6deea29340008004638f7351400c9e63fbfea0008008d7e6441f8608c0c3072aa0007eec38e00257,
  0xf20b0000902605eb2ed576fcb3b6383700008002b59f615ae329b41a40bd40008005c2c5a3243abb,
  0x40007ffa51ba64ef3f805f77323ac0007fd26b7c19e9ae5255398ca2c00094bd00fe8d0791a3448c,
  0x7fed95f35d8d1d0d92dc920540007fed7e74e2571d71391982ab40007fecc812db5d6f3bd636fc74,
  0x4aabdf3798941c998fcc80007dcb122bee39e19dc33a00ea00007fee577b654c0fc235800dc38000,
  0xcad84ae082dd3f454000800b9361c54ea6e6aa73c0fac000801601665e24b7fb5147e35e80007ef8,
  0x5a313c32572480007dd45d120103be047043aeef0000800b2a7835c575978448af37000080159480,
  0x6e434c5f00008005e5bfa5992a3753ed84f1c000800d6ea98f159a93f300696680007ec9073d9b44,
  0x970d8000a2874adb04ccf9bb9cec4c8800008005189c47c456cfceaaa5022000800c3cb4e2e1d2e0,
  0x00007ff6c3db6a816ccdaa8e2bf940007ffdabb64d07ec9c193d446b80007fdebc59a5d8c1c70b88,
  0x7ff7b604e10922c05c657a1340007ff71b59301dd98d519c314bc0007ff759d5fd1e5313e3f6fd06,
  0x13fb2d6440c009ec4eaac000801c116e6eb38c8499f6f89440007ee44cce05294fa09b0325cc8000,
  0x07fa1d242744334140008008e956c96d4eb5506420d220008004986fba6c09a9fb076769a0008009,
  0x88e5ff3776cc80007eec385b8cfe802e4cb8bb9500007ea15619f68afd8a5289a959800080046e84,
  0xa3110d45600080051c91d26cdd5262d39f9860008002a9b03804c95c5576ea42c0008005a809d2c1,
  0xee8c800094bd0cbd392210ae51c5cd4700009026118c36f333d28142a439000080024c0fdab60694,
  0x00007fb9aec2872bdbf82efcd6cf40007ffcf48ac609f1483d15fb2de0007fdf772f62c969f6c06d,
  0x7ff96a08df3aa066eef530d420007ff89f1582fb459e014a46faa0007fe88ad3394e40745176b758,
  0x78756f4cafbfd8e4857000007ff96833db99b389691fbe5e40007ff89ebf7ac82c94c4daf09fc000,
  0x16e48cc25036df8f40008007b95ba2607bfc213f8965a0007f1e4c8b92d8f584170b33e580007e08,
  0xd64f4c181c74800080040877875da4e2cc6fb73280008007c24c15329599ce0f16304000800402a6,
  0x9bcbd84e50008003ac698ade21ea8929e347c0007eed29d47538ba8193afa2a780007e19da3bdc2d,
  0x3eba00008001a604195c65d42454af8ce0008003ab4417805df5cc4d3a8980008001a7685899ba54,
  0x00007ffece2ee5990bc51788ddab40007ffbeb1d86ad56e1f522ddaf8000a00fbfae70884600be3e,
  0x7ffd17ed48885709f08d7f03800080002478b1f86c84ab6d068a00007fdfecf243503fc39a85e022,
  0x7a4380f7eb9f87b26f9e80007ffd165eaa857611cd48b33640007ffd7c73aa0bb311a1ee83a98000,
  0xc2a410470817a6298000802c41855b2edf2a33a6315f00007f10c730a5b476b8a146204180007ffd,
  0x6cfdeb48198400008002a8997a55a70be44b5bc1a0008001517b4c0531b06393ad2760008002a41c,
  0xb6a866e0c0007f16696e559884729323528e00007edf13d24828e3ab49302def0000800154941ef7,
  0xd13980008001b001c7eff9edaa5e06a3a0008000c906b6bba04421d7160240008001af645f001ec9,
  0x0000935d97fd2f3395a9875be5da00008ebb7805df455a0b8ad51cde00008000c9088f7c7341e457,
  0x7ff91bb42abc0c2bf37bc0e9e0007ffd119cc2871f644f62e9d840007fdfa93a4862e274c2e5da6c,
  0x291568b74b0015950ac800007fba1f64a37f3fc13078005b40007ff9cd7e5d4847b0e7395b208000,
  0x9257684339f0c0fb80007ffa138583f0ccb8603549e860007ff95c126ee39408f503c38a80007fe8,
  0x2569f1a84ee580007df87ff43972cebc176ccddf00008003b0eeb471f2dbf6c7c30220008006fe3a,
  0x0df1918c20008003821a68634a131da6f3cfa0008006cc2f955a799ed749c09740007f140f41940c,
  0xd43f00007df845e44576c13b936784c500008001d1e66ddb136d253c0fbb50008003daeca9d1937f,
  0x800080018a9f17a8bd0e28e7bcdba0008003749111c258e0961fc68380007ed85c3f8d64c5bf368f,
  0xa09a8822e5d66361b94c9613000080008c7cc0314253130d411b200080011ba227d881aaa9b89425,
  0x78f42f2774906fa6c095a0007ffee3e21e4f5f5a916d6caf80007ffc12719e3b20bcb1e1a80f6000,
  0x336f3655337298d210007fdff29ece9ef1d850f0b86c00007ffdcf18c5afa1b699d721ba00007ffd,
  0x36b9c8d2156380007ffde69207c60ce1a1601e9a40007ffd8ef5079e0a01476b0274e0007fffc6bd,
  0xf2bcc71f00007f06c96fe46743b347e33f8c00008001188330bcab948a8ce6aa6000800230926a79,
  0x9939c00080010e997dcc722d1197da7880008002278c88e503ece0a9e731c000802761763bf47033,
  0x40007ecb479748e93742061a817300008000d2d175997ed4d1d21ec2a0008001a8e8444dbad90905,
  0x8000afe8dcc8d1d3298d472d00008001762dbcca6e3ed41a2275a0007f08eede22975dc73caa2fd7,
  0x5a8cb609a7307e8641620000800042e917ac1dbd61ec9d2920008000804a657805176d87df381000,
  0x93ac062824afbcaecaa3193c00008f15]

@[expose] def sep24 : ℕ := chunks [
  0x1bd20aa5541ab3980181e0007ffd11ac72e070e9f0f69a8ee0007fdfa852fe19c3dd6ee025fe8000,
  0xce2d4c6c03bf469ea0007ff959837d366f75e9c21f9800007ff9cded047a4bb483e7e63e00007ff9,
  0x390164873e0e40007fe82aeec8b042c5b31cc7f040007fba20497aa806e7f7fa85f800007ffa1008,
  0xc5184f7c20008006cf3da5c737c50d1ff419c0008003b04b04f67976df30584040008006fb721131,
  0xdf9780007f14092664e0bf8fd9ff5f1d00007df87cb94090ad03b19635728000800384eff2ee0514,
  0x8000800375abb237237ff04fc82440008001cffe5afe1ae87da343ebb0008003d62e59aaf6101ed6,
  0x7ed8597692e66d99d214d54900007df84809233d9999968e8cdc000080018aba32f7e760956fae22,
  0x0e020008f9ba9e317015a00080008be31e65cda4134290ed300080011a41f295f4c79bfaa28a4000,
  0x53bf96cf823be9aa6000a09a901e0d128b89463ec0fe0000800077a82d23a9c9c2820bff80008001,
  0x11a25060b1a840007ffd7922d40ba82ff044108620007ffee3ebe662af0a0da99eecb0007ffc1202,
  0x57e9b55680007ffde49e636c5b4828bc999840007ffd8d6c3184284c6d1522d3c0007ffdcf4f5a6c,
  0x6cbc600080022fba39d9f6b9c3e4d43840007fffc7daf5c9ec9e1a693aa960007fdff33f3c1d829e,
  0x800080010f7897201dc29ea3edb4a0008002281c3a094cb7b226132c000080011876b079097a961b,
  0x8001a78a03d4ad8c48948066600080275e720ae8ff21e5d7be0680007f06c796cf4219198da1f846,
  0xaffe2bc6371f7c49fb2cc0008001768ab86a003cbb4e242140008000d246696c37a94bbb95651000,
  0x427392004249c38f00007f08eb7e2f6b87cb4bd95c0100007ecb47435318edb0d220d46100008000,
  0x6ce27f81e3152000800077b8d9ee3d54e711bc8300008000429a89c6a994cddc616fa00080007fa4,
  0x15ce044d000093ac106a0a4bc50b76d2508d00008f1563750996ddb80139eb970000800039c22836,
  0x54a9c0007fe543583569bd5833fab8b9c0007fff1707c3b4a4f52650d448f0007ffb851c71091058,
  0xa0007ff964ad9f48dba0834c53ec80007ff9b4d9de1c758228d13024a0008007268774c246dc1ef5,
  0x7fbde102365a2a9aedb3868700007ff9662800c37bd3776ecd8400007ff9b6c52e9012d683191f86,
  0xeba721e8c4fa846e56c4c000800444b0d99c86d60625eedc00007feb3c142992e54989e8abd54000,
  0xe02e6380c2afd05d80008001ed1e80296475f69788c10000800447a65728cbcdb1799f5ca0008001,
  0xf9778ceec18500008006060ef1985584ff9a9835a0007f3db6daff98314a6a4716ce00007e43b531,
  0x03119c9f00008002b91b32ab6407f1d4b5e0a000800604849f8bfb4549694f08a0008002ba6c1a01,
  0xdd7a70008001ee4b00c828a0667bdbc3c0007f19bb6932f7d6fa3382d1e400007e598f35a32e85a5,
  0x00008000bd936483e75a805baad780008001ee3b79d8ecdc285b467420008000bd947dbd7f98229c,
  0x7fffb2854b09263e2a89d7fed0007ffebc1a6de0e646410e2034c0009dc2c744c8292e3b0a91db8c,
  0xbf77956541a718c3498420008002ccd862bf2a32882437cda0007ffdf2eb1326941ec18ad6222000,
  0xbd34c66f7dc8767b60007ffdbf96dd80c039ba03224e80007ffd9a66f62731484f0ac1bf80007ffd,
  0x25c7a3817c79c00080010e86ec40cf367818801340007fe1ae321bfd149ddaa4f25ec0007ffd9a7a,
  0x823d9ffeb00080013f7cef8bd153eb8d1ca6c00080007a0985445c23b17fc19be00080013eb7e3c5,
  0xf35800008034365e4263f950f0b8640fc0007f2f14f3c96f8cb24e4d9545800080007a71b5b61808,
  0xa000800285698161cc5bcf9be68f4000800128e07cce94f3a9f89a1b6000800285afb4c69fe31685,
  0x7f3639c3049938e7c066c43a80007f0a411fdb6db0a5c8a9d8a380008001289c4c603c8df57e5c70,
  0xd5091d2ad29af992dc6c00008000539eed8328aaece253ec50008000d4fde9828be53b9b66cab000,
  0x9a1cc9c5042dba3600008d7440253c203d6d723dfeae0000800053a4aed7f9d167e6865720008000,
  0x3f1fcc7dcb0300007fff0b16357e1b7d257a05e4a0007ffb9e0ce5cdda1f01e33478c000921afa9d,
  0xa128cb0980007fe51e515793b9f168b81bd800007ff9c46f5b5a6c9a863758ff00007ff9f9c2582f,
  0xc41220007ff9fdf77571febc9ae39bbb20007ffa330eeef41d50a6214b330000800677918a0c6f08,
  0x00007fc03784ed06f6c4e01491cd80008001dfb761a197afd9d29014800080040e8ee6d4b86ea3d2,
  0x8001decfd39d34147bbd634230008004123dc3f9bc7b4430188040007feb505d1499c6c3f354271a,
  0x6db5157ad736e4a09ce400008002da38b044b36031d65dc340008006108e27cf885b71b237ac0000,
  0xddcd23bab7ecbbe0400080053adfd5fb86c5d10839e380007f2ef84e231549be4e26e94e80007e2b,
  0xd6fae10e893600008000c7de1ec155592258f92ae0008001e5b850903548549cbfcae00080025b6a,
  0xc325061bf0008001b0bf42ffa9fa2e648e4460007f01564acb45278198a1e13680007e31076baad7,
  0xbcbc00008000b2e64214a8a81775117ec0008001cbed154bbc99e3026eb980008000a6486d50b03e,
  0xe0007fffad2ab799a6237e136159d0007ffec6ac744abb547617e7b8a0009e7871e5fdb682e60c5f,
  0x7ffdf99e676d2b2a0ae036b6e0007ffdc4c69a4cdf035c246068a0007ffddcc294c09902cae9670c,
  0xd892b621a2fab1864ecf80007ffdf1553852fc1d3c8056ee600080028fec2b9ee3ac5df744150000,
  0x1a374b39411bd4d84000800074ec0a21536c8649b901b0008001279ef4538ff5c02a729140007ffd,
  0xe62335eacba1e000800130e7f3080809f396820900008000d1c80fa9bb4954b637aa60007fe27885,
  0xa25deefa80008001345e2788df91e64a7d27c00080028589b305463c9e942f1e600080007a24f0d9,
  0xd54da00080022a3a171c835882321aef8000802e583ccc99c7d268d2ddc800007f2180c695669416,
  0x0000800056cc87d67affdc37600800008000d09508110f74ea8f0d3630008000fdff7e89dc652781,
  0x8000b997d8fbbdbf705321c4d0007f263815a5c1e616df503cc380007ef23c44f0c43748bf484809,
  0x457876a0ba3f4aea70c160008000afe4261bfaa013fd5c71a0008000491ef87d208fd8530fd57000,
  0x04ff44665277bdf98000927df5e99c1a7ece5f89f4cc00008de5e69bd7a813c2cc50889d00008000,
  0x8f3366677704a0007ff9fab1134dd996f0e3127500007fff0af7612392c0635106cf60007ffb9ec4,
  0xaf7ae0afc0007ff9fd09a306817c28007556a0007ffa330a163ddb7c21c86a17c0007ff9c5731ee4,
  0xafd4400080040c6ba54f30a221bf26a42000800678353018cef66b6d5ad760007fe51ec075d7e6c8,
  0x80008001e0541ebb6a06987ed4fc000080041572a91b7340b46dc906a0008001de5e6fbd3c1286be,
  0x80060dee91c5cfabec76ed1420007feb51463e571d2513c1e65300007fc038501b7e71631fbaddb6,
  0x5c6e8115681041461833600080053dada1182beb20f797ecc0008002d927d7135d33d83419952000,
  0xc6036a85e97c74ab40007f2ef1ad2d22aed171a6da5980007e2b6891a9a043692fcd0d4c80008002,
  0xad7beb206f8020008001b0c253d9297450db413e60008000c7e0572e389709d088dec0008001e589,
  0xe8f39a0940007f0154346455aa5efbee01b180007e31093f7112da9d9e25fed800008000a634be12,
  0x5b03d00080017d918c1df84155676eac70008000b26d1efaa7fa0b064d07a0008001caf2a490dff2,
  0x30007ffec6f046cc72ae589a3cb720009e787796539e7bfac66b8ce800008000921f71ce449cfa12,
  0x7ffdc54f82e9f76c3819ec6d80007ffddd8422d41f3dcc3c0c5060007fffad21ec788c49c6376da6,
  0xf9fcbf23fbfa26bb6951e0007ffdd7ae6d8d82554c2aa74960007ffdf0ba5e67af31627d7423c000,
  0xec2f901616b819848000800127728dbe6ed39b7606f46000800290855fb2e7c5c9d2a46c20007ffd,
  0xcf4f7d4b6ba8c00080007a77784564a95c643a542000800131a4f70ead96cdea00da0000800074ae,
  0x086d4f2f200080028525c69f1709f6f8300ac0008000d1ead4071ac91f3098cbc0007fe27859c056,
  0x02ce00008000feb23d18f6b49ae40e42500080022bbf5adc85c734ffecfb80008001342978ed0d83,
  0x70008000d07e0ddda18234cb1c238000802e54ec0a23302a3ca9be2440007f217dc52a75d1f1592d,
  0x80004920f9e6f4e895b75e5270008000b9b27019d4c6423cae0e6000800056c720d5444b64e599ad,
  0xaf5dbdf0b2dd0a87baf760007f263549940b0b9039a2b92980007ef23bfa63ecdf218e213cfc8000,
  0x44c1add8f0126e1a40008000923ae4dd83bbf91448cb00008000453377c10e82e1c43703a0008000,
  0x927dfec2ce82c2f9cad0f32000008de5edc212a0ad135fa840820000800038c9]

@[expose] def sep32 : ℕ := chunks [
  0xa80fb86a294b08ff8c8440007fffb82a6ecb93f587bd08b3e0007ffe5b7a884870709dc40c1ce000,
  0xfc50a9fd9dd50a41400080068d36e51aaf5437e431a080007ff05ad474179442a026431280007fee,
  0x2999f821ffcb400080076cf0a8cb229b007d77452000800685151531013426ab9db5a00080077472,
  0x78407e5820007ff47c23614965bbb41a36c80000801370eee82dd99f405fb29c00007ffd97b4cd3c,
  0x237080007ff9901700f4906444e7fc1960007ff4791395cc3ecd91eae4cb20007ff99099fa6bc8c1,
  0x10007fff2c0c042dc810cb3248ff00007fe6a5ab729a5d8ca969802b40007fb5cb1ba908fa862d59,
  0x7fff9148b95d749ac91563cdf0007fff30084df3461c11858a7840007fff8e487132ffe3f837f869,
  0xcb7367e2c612b27100e3f0007f5b0db6154d0eb696d28d2d00007e7fcf97d3885e5a634b7edf8000,
  0xb48ce8cc9014a5f780007fffcbf57b7612b766c53014b8007fffdb5c93bf149d4c7acabbd0007fff,
  0xefc4ef87f35600007f44a4682cd5e95aabaca36580007e9b263a006e96cf981eb1a280007fffdb89,
  0x3438769020007ffe65c3b3c21c08be7b896560007fff48c3011ce7791245105460007ffe6545beb8,
  0xa481d8007fff6a3388398e33937e3e0440009ac2e287ed7e3316b67546ae00007fff48e1e2c84e76,
  0x60007ff967fd41f89ed8878bef48e0007ff92df37f79a9f8e87cb4cd80007fffef1a8f40936ad491,
  0x8002cb672bf38c5b58bb860b000080032ac41b9e69ce38ff41b4c0008002cef72b9f2de8a9b8329d,
  0x5af51814fc6d44d874d280008006bfb417b2462905b6a55220008003277f7951e57be5e6d332c000,
  0x79c7212230d96be400007ffd493cf24042f0961a8cafc0007ffb2667abf9db3b482fd309c0008007,
  0x852710e9e5d6e0007fdf35feb69071191f2504bb80007ffd490228c43822c5f541be00007ffb2510,
  0x0975859850007fffcaa901389cac84e93f2690007fff9c8e9b80b8480c38e73c50007ffec61f8c2d,
  0xf304c0007f4d4eb9641fda6c5a7080c200007fffcbeeac558b82560442c8d0007fff9e3605eebdd8,
  0xc8007ffff09618e60ab2bdd83f6e88007fffe50d70ee5ade7c0c736460008037a15ef6e8270a3b4b,
  0x7f34ead2aed026fa1878d27400007ffff0a47e1cccde8a77d11050007fffe53c194c521e49cffb0d,
  0xb4e2faffc775332ee70c90007fff548ba4a99cc7947b15bf20007f54b406436011bbaab237a88000,
  0xb5a8abd508e4588900007fffb4f1b85dbef0246f591790007fff54c3c004c7ea045131fbd0007fff,
  0x34e07b491550a0007ffe6c477aab24d61bb923620000907e2e6a85eb4417a9fc0b0000008bdba34e,
  0x281409dc00008006d285841731ac4e3f575f20008005f5c6133ecd0dc8f92502a0007fffb5778d75,
  0x338680008005a092699e86f4c6902e2620007ff1f0642277567b11dd7c40c0007ff01e062ca11730,
  0xa0007ff98b06ba13906584627592e0007ff4d1f633efcea182367be0400080066d38ea9a1451d71b,
  0x7ff57e77f026d5dac217b3b780008011191c32039aa5b5ea66f100007ffb316547d75f1d8dbf6ab6,
  0xec48e62dadc4d4a19d2098007ffffdfcf4bb0d57441ee9dbc8007ffa16b11b19ff8d5d98cc8c0000,
  0xc13252e6d6c91848b0007fe7b9d7572bbce51f72017140007fb920635f6ac787d4b893e300007fff,
  0x69cbf07c54f278008000156a61f93827da6db87540007fffd4f25e4ba0dffb7eff7150007fffcc0a,
  0xf56f2e12d6007f4ac2234cee72318046b5b4c0007e637f4b015e2961c38875fa00007ffff34f6f64,
  0x8c0a60007ffe5b707f4d655a8fb3116040007fffefc8a0c48a7c7a1cf16458008000001839d886ff,
  0xc0007f2bfdc74ee5cc65c7256b3300007e7111a8ddd48ebf106d7b8200007fff3f552c0f4b97cd20,
  0x7ffdfd9291873ae2c229f5cc60007fff65427b236188c378739db0007ffead48e7d2c7c935af1bfe,
  0x70089ad8bf31ccedb09280009b9696d04f4c191d0b2ca64600007fff370a1b487e144a6ba05b9000,
  0x375cfd0032bb0b4dc000800287cede123b549099ed5820007fffed22d959720fd061279bb0007fff,
  0xb7a92abb2ea460007ffa244f7578eb76cfdbb69f40007ff9e068d44b49945abdf873e0008002df67,
  0x113aafa5c0007ffb59363f11a0524811b652c0008002b4a7da2ac0667667f7cde000800263ae1ef8,
  0x542c80008006638a0b33fe97dce515d700008005d6fa35335efae2a4c8f800007ffd4ff0cbd90061,
  0xc0007ffff0fec8558160db6d3c4ca8007ffd89ceccb6986d7f63bd90e0007ffba004952de967f339,
  0x7ffeedb356106e866cb3414360007fdfd9bad2d9184074c0c526c0007fffef9c821ad461765772be,
  0x02ce9337724e2d8a864e08007fffe7b461033116ea556c68d0007fffdff330d36e00f9d640dba000,
  0x554cca9ba8356e2d00007f3e2bad131b7258710ffac000007ffff99dd0a70ba174657f5e50008000,
  0x759972cf64ed00007ffff95cc2cd0c1272fbb12f70007ffffbfd37dc1a7af920e5d6780080319c56,
  0x09c0b1c380007f1d246feae1468f45e1c8c840007fffb29cd95ca312f6294bc990007fff52a63124,
  0x2382c0007fffc212ccdadb46e5020368f0007fff746edbccc288144d7b1f10007f4507fe95c22587,
  0x00008c5cb16f9a4376a60fa8d1e200007fffb4f9a4f5585794648ee270007fff3ae162687adc13d0,
  0x7fffb5b542e34ec30fa2480630007ffe6b17009c13d4770959c8d00090eef578ebca371ea67f0ee8,
  0x9ac51aeef5a18145dcb000008006d3d226c74429f739d60860008005f8efff415177eff2bccd4000,
  0x1f5329930348887a00007ff01ecca9b47fc86381653b80008006693d21faf0db739f5cdc00008005,
  0xcad0363f870700007ff98e378c5b9a070764253d80007ff4d7c75e5a86bd0fd0a1d2c0007ff1f1ae,
  0x298d5f7280007ffb2fb37439daf1a67f3e64c0007ffa1438ec9ef2a7b241045b40007ff5789d6b44,
  0x5f5250007fffed45825d32c3eca2399710008000017e9b88ce741f3a57e9d80080111865b0116a5a,
  0x80007fb91da1233c22e304862c51c0007fffd730682342d5845dabe8c0007fffce8f2cc15a6e1f61,
  0x7ffff26396a6c8aa692ec8b95800800013e9b581f72efcca5339d8007fe7b92e60c8ef6d99e49921,
  0x7a7d8119f2994c1389ff00007ffff01973c4a5a02325d6d97000800000d2bef98a9dde339d61a400,
  0x40601c7eae6b3edb00007ffe5b4605a0c24eacacab4280007f4abc3c9e4860e7b141c0c380007e63,
  0xea932314e24400007fff65492923af084883c8e510007ffead62920a5c2036d39f4ee0007fff3f43,
  0xe42e1ccd60007ffdfcf5c5814a741d50004d40007f2bfc0320fbdf70dd35533000007e711332967d,
  0x497a00007fff3368cab26f8d9b8512f6c0007ffdef0b7317b8d289970eba80007fff36c617f23e22,
  0x20007fffed37e754613ad13af74920007fff6fa5093fa9384626258910009b969b45b48592c49465,
  0x8002616a59f8dd6cb0130aaae0008002dfff0848ed92fd6e3c2c0000800289295665f835ceb3ea88,
  0x24c12f73f2e1fa8c172f80007ff9e0b9ef8cc9f351d58c9660008002b32b6c2f61d73fc82bc1a000,
  0x45f1981fc2f39e2540007ffd5133dc539c6ef3e5eb3f20007ffb5b90b928be6b8fb0f28860007ffa,
  0xe82e99dbf61b40008005d6cdd12654af5fd4c4cbe0007ffd88bf248b37289101fa7440007ffb9d9f,
  0xcb05002640007ffff009e7a5781b1209f567b8007ffff2788adc699793f84862c800800663bc67a2,
  0xba0a60007fdfd844b3aef7bbf66623e500007fffe8a3b7e778ae652bf33170007fffe103284c9e86,
  0xb8007ffff93e479388410ba58244700080000232915f50f078159c00d8007ffeed3fbf2ceff289b1,
  0x7f3e28fe647879259f7535eb80007ffff97fcc48f272aaeb8c7ad8007ffffc4c2838c32a362ce5b3,
  0xb2978489d2e34b10eec320007fff5297a0231d291820a6e020008031996f5ae446a6650245470000,
  0x36c2cf749d786e9f80007fffc210a2bbe615e89ddbda00007fff746f1f7205a4de21597720007fff,
  0x3ca8424cc1e8d0007fff3aa658815f4cdbcd6e0fa0007f45058d709afe8f671d8d5780007f1d2429,
  0xe28b3fe900007fffb2791ca42f4c19140f6650007fff336e50dd3f4c08a2cce020007fffb4e01774,
  0xd9e790007fffde88d8690b4014468384400090eefcf3a27f9e944601f61300008c5cb72cfcbf325a,
  0x80007fff35ac8a7c5a891d2ecc5cb0007ffd5a06376008633ff9045120007fffd65d9b43b1a58555,
  0x7fffbb3018b326d07705f8c2b0007fffade6af63a20db3e13d24d0007fffbab3e8f41c41845df5fe,
  0x2ef90d50874bbe81767e80007fef90127c78074184ed8e4e00007fffae30468a004851d858851000,
  0x748adeba7c85236140008000162237a9f1aae897fffba0008000545e773605c9bc0fcf7880007ff2,
  0x3b1951e5a8ac80007ff8e59080242e10e03469abc000800016411e850c8c8ac7937c2800800054a6,
  0x4039e640200080003f42f8add2ee47dba0c6400080005792dfc7e4d960da8b82c000800df41a7e31,
  0x8d2b00007fc055164d2d52957316a602400080003ef63c65cd19b92485d590008000570cccf4952a,
  0x3000800020f1132eab07744c2aa41000800029c42e70052df52558ad20007feaecdcef0e02c88d4c,
  0x7ed201c85a1da0799cd14a6600008000211023935bcb7bc25ac3d000800029f523c3666e554bd7a9,
  0x1d2483b38547e338b968b80080002dee0b03d8c690cf0fcba0007f7f7bfe390185fa5568e0da0000,
  0x393edd60f880e881800080001d28049988f3b300a523d80080002df46cfca6b692d34be570008000,
  0xd2f0730971a158008000060277a55496f250145c78007f739f9068b4672dfcbd73a280007ee63ba7,
  0x401f5e7200008000027b2af4737e1ffbd1103800800005ed138c1e2c1150ec68a8008000028624b6,
  0xae93e0007fffef3904804b4168520dd6a000800022b9abeaf5e4c689b152b800963bbeca5c831965,
  0x78007ffff14c7a6496f3efff8ee2e8007fffdd6127a1451da864610730007fff39a9e8a9bc42dc5f,
  0x7fffe4d9e57071edd3c2bfa8d8007ffff1a0fa39888a80e8123a80007fffe4957d428f5038b203da,
  0x2e6d280ccbed40daf26ad0007ffa6896cc6dd3cc82bf602f00007ff98fd26ec732d5fc1c81b84000,
  0x43dbba07e1fbe2a8000080002e862cdf6f1eb51943f1800080000d8752b766bd14753d2ce0008000,
  0x6ecc63f7d3bfc0008004c409b7ecf672801f50fe40008004060cb8cc93bab1d8533da00080000d8a,
  0x3eb057a2f800800035efe16fcd099715e76ea000800027c9f6f40e066f964fb720008000363f3a83,
  0x8d58d0007fffd104d9196a2fe32dc351f0007fe54489adf900e880620a6600008000279bbc1fa5ac,
  0x000080001e3bd3ddfee9fdbd23c30000800013b58172dd77d3ae5f37980080001e235f29a246188d,
  0x8037fa46470d6b9a76e3a83900007f75486c1514f83f5d5584890000800013c52dbaef9f8c3c4259,
  0x1c81d1a4194213446916c8008000125ed64ac73465978eed800080001c816a3bd9486cc5b2835000,
  0x59e64bfed4c2a18080007f631fd37255776174890b4480008000125fbb389b02ce35b92448008000,
  0x24bdba3a6a09b0007ffffae4fe103692ec0b9d7868007ffff6d049dfcea19e4f165c30007f7b2f91,
  0x714a2e0b00008987a89f34c85f654f7b8c2c00007ffffae14e49bc1ad0094e89b8007ffff6cab20a,
  0x8e04a3f7af310130]

@[expose] def sep40 : ℕ := chunks [
  0xa854706541a2afac0cd200007fffd48a687c5480cf37c839c0007fffdc8f2be5b74aba622334d000,
  0xd58cd37e174102b7a0007ffda258532b44f98592e7bd60007fff9c477cf1a806f15f958f20007fff,
  0x23d9d799c48390007fffa025d27f45b4e96b4e2760007fffad34507398312af038c140007fff58c8,
  0xc253a8d5c0007ff133e53f1b139cd6c86c01c00080001e643886a871082926935000800062074fa5,
  0x7f4ab000800020283fee0d7787b6a82df000800065d781254a311a6092e760007ff3b47964fec6e6,
  0x00007ff6d0310d930c23590e433e4000800051f2f3b6641be9b58aa6c00080006ffb87d647419f66,
  0x8000431fcd02f5d37d2275bb6000800060d0363b618331f7e3d31000800c137e87d723d6f61e3a50,
  0xb5a83b92d5692a8bafc080008000263d6f0a0235d3b6243d00008000306addb12303b9e53ebc6000,
  0x7ea318e5543ba74b500080002d0345bd3ae34479a95420007feb19f30589beeb1eda790200007fc1,
  0x6ff647889dde0000800021ec563c7d687bc8d372d000800037386ec0c1b119f3583df000800022cc,
  0xfa230999b8008000320ad1b494c173739910b0007f722956380765466fc5893080007ebb6ace37c8,
  0xbd570000800002ae6d369d5392c43a16b8008000046e66553af0b0c48870380080001ecb1a056e5a,
  0xe00080000587be6690cbad3ce76830007f61f655745d1ce1d1ddd4ba80007ec61ca920b38b891382,
  0x80001f57c19d0f12a994f68e900080003057d70239e2886be443c00080000233babbcdb635649aab,
  0xef0db26302202362e337d000800022657d760e0b762c2a31400096cefb6e307d2399d96148860000,
  0xf808464b0e37072210007fffdf27220b048b9ff4ba5bb0007fffeb7443066538d6572f2348007fff,
  0x1a05c6374a1928007fffeddec978ba169c38108bb0007fffe9740a1fe4fe52c7d4e4d0007fff568a,
  0xb91094b08000800010d3a2ce43dc2d0e10910800800032c6e8ee3c990d8b85a5e0007fffe0b49aeb,
  0x7eab3000800036262b6c681e1c06d0f998007ffb0faa44d0dfaf03049a5b40007ffa3a693914baac,
  0x6000800031136f73f4bd62910b1ff80080003f6cd4b2a5e29d5f79c3a00080001149ac19c1e80b0c,
  0x800036e1a6b4d42cc7cc66d038008003f7472eb23f0200115fb5c0008003088f1cbe3d8aa5dae790,
  0x16a20e8dfe3e13855b45f8008000202e8fdf9a652de1ca6170008000289a6138c69819c624eb9000,
  0x5756d51cfa3bc3fa68007fffd0412b37b9565c72ebb110007fe5a04ac8c7775c704f223c80008000,
  0xeedfc6542c64900080001f453dd4e7199fdb5d7a8000800013babad6e007732b78c8600080001d4f,
  0xdf78c216180080336fab377321a9ee96962f00007f6a70fb9c2c9d1d18faca2e400080001355a4e7,
  0xc68b70007ffff5b8588bbf3529035c4e4800800012090f18536572e62a56580080001d04ca564ef8,
  0xd8007f6e10b7c08dc7b6e847b12380007f507c74bb7e2f0419ac134840007ffffac1b94ed9622437,
  0x80001e7ead2212d27b87747990007ffffbc21ab98549bfae8904d0007ffff7906f7d708736c205cb,
  0x88e8caf413fe44981f94000089e0e97121aad54fa201eb1c0000800017ba7dfb677db0113d580000,
  0xeddc653436d33429a0007fffd47ebdab4689c1001741f0007fffdcca5846a2fccdc48df0a0008e5a,
  0xb1a1d506448070007fffae8bf95ea24165a5a7ec90007fff9b7de90aa4b2fbc944b3c0007fffa7a1,
  0xe3822079a0007fff586ff118594524bc47c3e0007ffda224b8d484c4e0b0310de0007fffa196f7f3,
  0xbde7a800800065ce848a28cf4652efd6b00080001ed0ea75feba260c25f4c8008000628be183366c,
  0xd0007ff3b66a41f841fc5e0b2fb840007ff135d2a998db58b2529dffc00080001ff815ae3f9a25b8,
  0x80005fed2468b1bc7f188acb6000800051fd756d6c9f6040e6e1d0008000700c60217a3a7692da11,
  0x1312fa9ad5c2ad2cea5d60007ff6cf8b53e8a30b9289ae35000080004297028657883050f5e75000,
  0x750a812b659650d660008000262d9227d58e9ac62d1fe00080003052716584300e63f1d9f000800c,
  0x2bec6c3675cfc0007fc1b3a4db345170d25f689f8000800022c499195afe14d3a054300080002ce7,
  0xe389b2d7480080002201310e013cb00ea7e7300080003768715d3b9b2f91d81890007feb195c2712,
  0xa80fc0007ebb67645d1b95325ba8358f800080001ebbd250a36b8bf27f7c8800800031da26f02ef5,
  0xb8008000029b5d02972eaa76d712c8008000043fd4e3d51f66198a84f8007f7224d0e6a59d4422bd,
  0x7ec61de700d2fa0d5f62a29c000080000248ae6e77cbe3904ab31000800005ba386a1750f9293de0,
  0x1f5847e2caa226ff1a54200080003059e51ab6ebaa04ab3d00007f61f4daa9c1e2ea35866bb64000,
  0xe860a700db1211ad000080001e7887ee3a409b4f000a380080003036e8d910f42f73c00d70008000,
  0x285d85f700d3a8007fffef0759b4aeffa07141b8500080002283d70da6a525fce320300096cefe42,
  0xeee631cf88007fffee8d42a6a9223a6a940d20007fffdebd291ec4a0af5ba6cae0007fffeb159176,
  0x80bd80007fffe953c181789f02a8a00770007fff566e126734d8b4a59a8f40007fffe166f3cc4cb5,
  0x6800800036379975e763d50a0815e0008000110b4261d460529dfefdf0008000330b7fd4c24e1d26,
  0x7ffb104db2a814b5abb41d5b40007ffa3b10bf1a3c5ad87cdfd08000800011405b4ac212168a5206,
  0x3666a4ab0997e980b8fe500080003116dccf892442dfadc1900080003f71cb113aaad0675a532000,
  0x4b762520f6aedfae0000800308bc63772d3cfd48907340008000284fb83e5682d9fe8a1090008000,
  0x596dde259ce270008000169be2fbe3e5831a4104e0008000202540aa905a613f329ae0008003f78d,
  0x70b25b02b0007fe59f3c53871732a8143f40c000800013b55e6f3f89be7209b1f00080001d3df73e,
  0x072fe0008000135f6cab90296902e261c00080001f5c8456b64dc5955490b0007fffcfdfffb5f2fe,
  0x80007f6a6f126f4384efce29363080008000120277cdf71c18cf89d7d00080001cee97b5cde1fcb6,
  0x7ffffab860f527c67184a72a50007ffff5a113ecdc8238d81ae2380080336d80a825b6f738ca6ee8,
  0x7c28ac7ebe85e99f107380007ffffbcba690f7ac2e70eb14a0007ffff7a6df528a846c12672a9800,
  0xaaea8f21ee235178c00080001e7f903381f84d6a82a9b8007f6e0eb2ada13ff996b257d500007f50,
  0xafe1270deea8000080001647b0ffe98eaae6302a600080001e7988b97b786e5d962dc000800017ba,
  0x226d8c0200007df9a2808a80a940e553065e80008e5a8e83fc6994e92a703666000089e0ed648ef5,
  0xf8b900007ee2325da88520729403bbe400007de0857c8178b61c0042a40a80007eecf3965db0a58b,
  0x80007ef74353c8f091269a4dd88c00007fed198c575424dd03e1e87180007fc5f016a1acdcd78067,
  0x7f1940ed974543c18cb81f6400007e3b7ad7f3d93f3a2e51477500007ff01bf05ffe564757c1d8a4,
  0xb1b42fd3d43dd454f6aa40007fee1a05d2e5decda012106c40007fe370be5ed3007cb4c920898000,
  0x1528a764d2bd19fde0007f052a0818d096bd2f469d5380007fee1d0d114ab0f367f53e4c00007fe3,
  0xd2640bc5955740007ffe88bcf67b756d7bc401f260007fef50d3757adad7089e1717c0007ff0935f,
  0x6a11fcda80007fdea66abe51d077b5b6470140007ffdc2b7c8ac882e5c47e68f60007fedc4508516,
  0xf2fd20007fff7c7d285790e710e28cd640007ffe1de0d7bd7785b3fb400f90007ff561adc64d0875,
  0xc0007ff6a189bbe0979201e74a2e20007fff4235a42297c76e328e6880007ffd9ecfd4c5a9ee8462,
  0x7fffde8c17057af9f874aaf1a0007fffdf75a72985f9abef8f4950007ffc50ae342883f87fe3de92,
  0xe409b75f0f8f79339feba0007fffc7e3332242879133021668007fff9196ada8135d5c4bdad0a000,
  0xe2d3a6670749b558c0008000b7c4e346b4086b25a07280007fff201e4583a02f4b05a7f6e0007ffc,
  0x1f0ad0e0428c00008000754a1799f29fab47397c900080010e2e7f3eeeb0831151d1800080005143,
  0x5073419290007fffeb71f43fa2aae01338a898008000f0e0beae88d3f28776712000800330112844,
  0x7ce900007fffa3664aa8bf070552a75660007fffef955dd3b260f7cbe2bc10007fff9fee02f96831,
  0x0000802a777d300d32b5744c908bc0007f0c2e56c3d0e5fa45e8155580009d53be2cef0900af6b39,
  0x7fece4bbe30349843f881350c0007ef5d8dad9931cbffc72b96580007ea853a17a5138798a94f31f,
  0x5283f89e6a11ce08b210c0007ffe2425cac49b4dcdca5dcd40007ff86f2d2e532c6e6eaf92b2a000,
  0xa846e49ec3069eb52000803f7841445e305bb1f423a140007f2c223413e5a75071d7f6d400007ff9,
  0xd485b53ce93100007ff8663f038138cd5ee71606c0007ffbf1ae188312bc86fb12a880007ff8458a,
  0x1923fdef00007ffc3df336d13f780bbca0b540007fff09d9676671cfe6615b07a0007ffc25f2cfc3,
  0xa43700007ff9fa63dcb1c69557f8b75380007ffec86a54ed25c383b8f3e740007ffa6c030b9f2a3d,
  0x70007ff6ffc6a189ca33a8b6e43f00007fec7561bee6010f1b30a00500007ffe8e264d5c25b9fa39,
  0x7ffe3f03c30fabc9066569e580007fff731a8779d0d9a178f3b630007ffe72145980492db0fc2524,
  0x34e0bc50492aefe5433600007ff923fe0956bcbfb80ec3d260007fff6098cc95cc12b1b6952a8000,
  0xc1218754d41a85f3d0007fffd207c1b0cb476745d76080007fffd4d9a72a92e93cfaab7740007ffd,
  0x20c0a3a5ac4370007ffce6da42776103d273534860007fffce68260c93a6f445f69e60007fffba5d,
  0x05a2dbd0400080008ed595207be4b1e7ecf4a0008001328d93f5569a4f0f168fc0007fff1db0c1d7,
  0xecbc700080042a65c5850331c78e231720008000979239f25a462e0f6c7580008001459de9196e61,
  0x20007fff43aa713c107ead277dfb10007fff5114632e8e0ceef705bf000080012c3942f9bc022cdf,
  0x8d171935452c71479c50f1fc00007fff461e962452e7f35c02f190007fff52150f20ed5e67c7aaab,
  0xec4ccb4df94ec417596300007df9c958b5355cc93181eaa100009216e41f8251dbdcd318fef20000,
  0x292af00f8964786700007ee22d1f2a68564b4acf83e200007de06f2dabc5c518447a2f4f80007eec,
  0x055693572d5140007fc571715dc9203b19db9adc00007ff0cf830f1840622c150da040007ef8117c,
  0xda6e0f8500007f195a368621675c2e797e9f80007e3bb8150be0d0b6ea9719cb00007fec9837986a,
  0xf4b440007fe3ba988de6f287e2c6bd1180007fedee724d8be92ba5aa83e3c0007fe37f3c74bb2d35,
  0x00007ff08c618893ecb79de91d56c0007f05148d33416fb098fd6f7b80007fee4e6995bc0981fdef,
  0x7fefe6b0977709a107dc6f6c00007ffd851ab1ae14391d14aa8a40007fed4714b62f07003eadd5db,
  0x6b842d457865c5f2eeb900007fdeb6bebf82a088028c64e400007ffed92976b8a0b167aa09eae000,
  0x94326c7c61407acb20007fff2daf0ca6c7dcf8d0bcb860007ffd6e9af21041d4e6a2d1c880007ff5,
  0x8122bf6e9324e0007ff698a8681d3c2ecb1ad126a0007fff72c9a27ecfb30245a7e140007ffe13af,
  0x75d4319ca0007fffb89ffa45f0d72b5e1322e0007fff67565bb0bcd399cf665fe0007ffc49646955,
  0xc02a90007ffcd3ee5bfa1060cf6bde07e0007fffcdb7e3875be8d03b6f70d0007fffc72566a2025f,
  0x80008000879ec5304f621291dc0de0008001381c7ab6d940e808c62d20007fff18b3849d6e38578a,
  0x800335936430a40f75e7e3f3200080004895a35aba4cf843a85240008000a0b8955616dc71487554,
  0xa3c5b301dc142e04470690007ffff106bacc3ba2f7c9ead530008000f3370e143b1398a011290000,
  0x9bb401668ec7e63cc0007fffa25b9a65192d94b18d74b0007ffff0ab9cdb272105423806f0007fff,
  0xb004bee35cb880009d5305dfac630affcffbc92800007f9e5ec5da093fa32a71c4ff80007f8e8b7c,
  0xbc4ef9c680007ea83d7b3cd6c449dd7fd6690000802a733c0788821fe2c9bda080007f0c4567ef89,
  0xab9f80007ff9b05f439729e561778aaea0007ffe98ddbfc46d23aed99e2200007ef5ce6f299c1cae,
  0x00007f2c361a41ee334c3fef731400007ff83637bdf009b2f518df18c0007feca7ad83e5026a1f1c,
  0x7ffc136d33b3e34f817cb8d000007ff853a301241a9573470ddee000803f7c8b4c9265d307c85689,
  0xfe04737e251ec85a06d0c0007ffc0c9ae09a7875b1c24588c0007ff86fb6c6e493338cab42b80000,
  0x259a83140b862c4f40007ff9bde2fbbeeaac8c0c976740007ffc3ca20b1f6c3cfdc41431e0007ffe,
  0x5a86b52e053bc0007ffef3099a71eafb87a5b7bd60007ffabf2c90850192626334a6c0007ffe70bf,
  0xf4f3a73000007ffe1f5c80061b9b811b8a81a0007ff709def74fa06cc828cfe580007fec86e5b22f,
  0x224f40007fff6d00efbad20c2332785dc0007ffe6b148fc567a3774abd2460007fff527f02490776,
  0xd0007fffa3b3314a5d476f8d689cf0007ffd2f6fc24d285679fa47cfe0007ff91d395754fdcab700,
  0x7fffc84d0112722130c2525360007fffc628101846cd12d8e81268007fffc66268e9a1ec2fbe6a91,
  0x5c54b51a0d98d7e81ccfe0007fff19d28be3cf6737b44d5300007ffcde7be835df330885ac9bc000,
  0x79d6fe3900f0da1c6000800126b37069807c5a214338c0008000a1b4d7d92baf09afca13e0008001,
  0x2e8bbcf67ad6e00080012cb8ccf50702f70e0e09400080042b9f43e5759366eb9dbb800080008a3b,
  0xd3ab6df020007fff53badfda08ecc9bdaedd20007fff465e01214068b07affa020007fff52f1f6f8,
  0x6f0700008077d35df9a5be6004b7514000007f9f5d440a23efa7c61c925800007fff44e191852672,
  0x92163697a87e721ec277481b00008d165054ac3774eea19c]

@[expose] def sep48 : ℕ := chunks [
  0xf14fd6aa31abb3847b6880007eed0041359eef78ac75089180007df950d8c3f9ca6b3679d70a0000,
  0x8d2371ae9181c5e300007de05b0f5f7facf16bd7e59800007fec1503e74aa42aa55ebe7b80007fc4,
  0x7165a0a76f39c0007ff0d86afa7ac98ae3043da100007ef7f4fd6c34272d2d83908600007ee21ff9,
  0xe49c51a700007e3aebf355f214669a044b9500007feeefcd90ab1af7fd754eda00007fe456f824d4,
  0x4dc140007fedc5bf9164ceb66e4d7d9840007fe310cc0b122a0710e94eff40007f18c43f9bce6801,
  0x40007f040710419f9d248c709f1000007ffec0404a51d0d3d61d1e82e0007ff0065d23d8ed071b60,
  0x7ffd9b951db7c16adcb65fc680007fed5bf00c3518f3ce75384800007ff012aa6d16acbd7ba37077,
  0xd58066895a51c56f5e8b00007fff4c172069f9acabd254ce80007ffddbd84e7d6a2ea8f3d4ac8000,
  0x13fd0a196250f46090007ffd9816243948c285362d6c00007ff689f1596f89c684ad65bf00007fe0,
  0xb85d1f4a7b47e0007fffd0139e7e54163188fe2620007fffd7404983a16e75d638eb50007fff4a53,
  0x07c2d8dd20007fff6a1b251971e3dd95c8d440007ffcc3d91e5d3a45621b70b720007ff748069a57,
  0x6ffd800080004543002bea2c0664c81a6000800093e065f96f6a68207c7be0007fffbcd65ba4bd78,
  0x900080014df688e11df6194aff4980007fff5115a1a9514f8630cc2b00007ffd2d0fa0bd526ec18e,
  0x7fffa28ecef1736b644a207d20007ffff59dbd58f515c8e68253300080008ed2fe2e3904a8244933,
  0xe8022d20aa53c40f052c20008000ce56738a7737fb54076940008002ddc34138c6e9b92a6f840000,
  0xf1a0505f7353cd82400080eb4af3ad276b2b3c3d028500007fff9c82d69969a2639fc8c9c0007fff,
  0x21f55305a49900008049b26554d159ef5f8a3ce2800080e981dbfa28e8f25e85c6780000804c085d,
  0x9cc64915c000802a7ac3e8164f3bd4848b7f40007f0c16df2e4589afea1da5fe00009d550326f07a,
  0x805000007ea87b216c9511246a48d1f880007ff7a761ad8e5e6ce2442f7c80007fec2d386db74927,
  0x40007ff9b9160dcdbae1117b858d20007ffe8ebe89d19c7c9c96be8460007ef620e804c474cb5500,
  0x7f2b08ccab0c9e67c009f42280007ffc7f48ea70a33729541a80c0007ff9277c56ed0c3e609b8dbf,
  0xe44d50eae51bba0eef6140007ff8016e9fa835d4dadb186f8000803e9e687d13b8156f6f558d4000,
  0x258392915a67f1d4c0007ffef9ee4d1ae2cee0c90e5420007ffaf1f392c0d78648c7f65da0007ffb,
  0xfa6bbbb84af220007ff9e9dfcf82a3745824030260007ffbfef7c6244666d393d59a80007ffe77bf,
  0xbad922dd40007fff651a60b0401e4a708c2aa0007ffe5b4066be0186c48e85b8a0007ffe8cd7f8b7,
  0xd24980007ffe4a58611a4e340092498320007ff80dc2253f67b3fcfdf860a0007fee2d592043ed38,
  0xc0007fffca039b8f9acb3ec75fd020007fffd9aa91b80a555dd8e00ca0007fff6b3b478bbb1f6226,
  0x7fffab3d4e46628cf6c30710e0007ffd847e27278b0645de473480007ff978f42e8e4744e8b03e7c,
  0x7ff098bbcc2b700656d3c00080011251a97ec06ec3099f3f20007fffcbdb5988658329a0c3682000,
  0xa39e88427ba219ae80007fff4c9749e1b54a1e2efe97f0007ffd41bdf1d0516a79296c2380008000,
  0x72b44286855640007fff5c561814f76332723539e0008000a900fe5bd1eb649a7836900080016fdf,
  0x494a827240008000f6b0f04fe113f069fa1cc0008003b7c8374ed0835ecfb113a0007fff45cf8a46,
  0x3dcc0000804a884eb3b293cf8efecc6b40007fff44cc72c357d65cec29f640007fff52726f7d0cd4,
  0x000080244eda6f0c5b7a6766fe9400008047ff3206512fa665ca896e40008025a093a2406b8942af,
  0x7df9be98b6ae1ac7939a45ba0000921862d02ec5a43a25d7166200008d18a842c285b14aaa96259f,
  0xe62aa3fa461edb0c7dc040007ef72d5711fe41992c4374e300007eecf2bef8cfe6e62c6b83a98000,
  0x2429d3745a30b941c0007ee273e33d032b1320ea1d5580007de0b5da0260760cb025f2d400007fef,
  0x8d0c3a57712d80007fe3c12425f907d11e527e2e40007fed262998d9ebd7ea9f3f1a40007fc5f3d4,
  0x71ff05af80007f17e9e908e0a263fccda82c00007e3a16c8dec1104ff47a88d980007fee30f439f0,
  0x20a1c0007feeec72fb558cfd08f7476980007fee0887338fa417d03c0dfbc0007fe34e9f985f1350,
  0x40007ff059b0a49e78cf9238d55200007f04ba0a181429c063aea5f100007ffe2a3484267955be07,
  0x7ffd82fe36931d07e946414b40007ffeab4fa32255777ad550c220007fef7c29025571b6314a6336,
  0xbe56c90e5ea9b0a61a7ba0007fe15f51c1694298f750355b80007fff1df19568c62a0a547b218000,
  0xb129e98130e03f1970007fff702e7981d6707c5c9d7930007ffe033f140ba89dc354eab2e0007ff6,
  0x6fa747a16e5160007ff782acc108755cde6ca048a0007fffbf17386e7feccf1ea8e180007fff8e8e,
  0x50426be520007fffda7d8e2ae09cc6654efca0007fffd8a0359f083f43d7d00520007ffcdbdb89fc,
  0x0eab60007ffd5453e42c607a22d2e172800080008144ca7352a4ce996fcc6000800128abdc4238ed,
  0xb00080005479bd422b78e917c912c0008000be6b49ed4b9a5c8569d060007fff5e0b29bb40710aa0,
  0x8002b50e930c112ce10cd931a0007fffa38cf73a0cd4c6f76820d0007ffff6a457dc96ffc38b323b,
  0x9ae5b8e5e9eece1bf1f780007fffe638bbaf8e40f3b6c672f0008000c256188fe271bfb4630b8000,
  0x084ea01e4b110aeb80008047f0a0a14d9188dffc8390000080e8b0995abd2f6397b36b9f80007fff,
  0xb3f5f3f7b85980007f91632e9da0628277ea09ec80008048bb5c217f4e07e24a9957400080e8b6b4,
  0x9295d9fbc0007f0c6362ceeee2506f57714980009d53396ab62b76e1ecb0e87600007fa09c154334,
  0x33d300007ff8fac5a9d4dd4bcc32960be0007ffdf44796b9a4b93fd06d5a4000802a70f354ba926b,
  0x20007fece7e410e2660bfb293090c0007ef65dafb716c951d83a280700007ea8c4b0b2bb491bcea4,
  0x7ffc483385dd3c3f45ddf7e080007ff8c4cfd83eb26b81c0ab9b00007ff879381eaf71ba9802f038,
  0x3905c9bb7d30c47eddeee000803df69716b0c5568bf9794300007f2a76864aa6bffbaa600eb90000,
  0xbd94a340e8a76fdf90007ffab906f384324bbffd0b14a0007ffbe33e663d79d678fe8bd2a0007ff8,
  0xcd0dd43a0cf700007ffc1e07d01ae028d1c4860640007ffee90143d1f59ab6406c1a30007ffedc51,
  0x5f76da3820007ffe33808314f680bd5fed28c0007ffee5af39081b68398a9be760007ffaa0ea9b78,
  0x38bd20007ff855feb92ce2e9d30b918880007feedc86ba2bfc3d7fee057c80007fff5793d007899c,
  0x80007fffc253cf7a4ab5c4deb05290007fff73c2b8b0cb0d4ad4e916f0007ffe74fff76dff09614d,
  0x7ffd9bd7e7fb43b33fb4ac24e0007ff9b885a47d3c7716c3908080007fffc81a8886a9c80e09622a,
  0x461056d33c9bf2541bbc00007fffd2a1be7b2ba9e6592b3b40007fffd7f8f82f595911852f6f2000,
  0x6f1b1dffc340369660007ffd6e83b75fd5c4706fed3e8000800094c4958858900e95dff2b0008001,
  0xa4dc2c07f4142000800093949e8fa978bde8562e200080013c8c3facea142467d72310007fff5acd,
  0x539b979a60008003793c6230223f4a75a12a40007fff45438e8704de0008403ca0007fff5988cd82,
  0x778240007fff42a31d88fa624945072530007fff5155c277f74734c35bd440008000dfd92f3b65b8,
  0x00008048157bcdc9437816523e78000080240b38c64f1a20c558e67000008048d6d8d55a90c62cbf,
  0x807893306fa49688d5de318480007fa11cb2f418122a87645c770000802472d4e6733973d19464a4,
  0xb3ea9a8cee10fc32da2b000092157905c083b5c2225089b000008d163bf124c1ad089c49b33e0000,
  0x726814a6bf57f80180007fc5c1b35aa6aadc2e84c40200007eecf0fb826b165a10f4d8af00007df9,
  0x7ebb0a1f7fdd00007ff03cf94a4590ddac95680040007ef7889a6bb82d482962f82300007fece4bc,
  0x7597ee6e80007fe3bcf45d753051cbfca33d40007ee259da98a231d2cb44f2be80007de089a49921,
  0x03c780007fee47865935ea79a8e7a37ac0007fe3f4f34726a06257b058c480007fee761d9a73464e,
  0x20007fefb5414ffb478d3a930b7ec0007f187c0ad0486f0557a8ba3f80007e3ab4fa935418db870f,
  0x7ffdcabae1d1ea29e37afb4480007feddbdd2e6827348730b48200007ffe8f2361941bd54e17ecf5,
  0xd2e615e9ffe6f5a236f1c0007ff02c97db276eea5c73a39640007f043e3a8f83d4bb3785de888000,
  0x8e775de27f4f4b8020007ffd754c16d1cc91356a131ce0007fff472d75d8c1e7d3e0d0ce40007ffd,
  0x16f5d9f4f39b80007ff67efb45d6be81eb0b847ec0007fe0ca776afde3e0d23ebd7800007fff3129,
  0xcde61799a0007fff7ef662650afde07172bfa0007fffcff92b6214461534964980007fffcb1c6889,
  0xcd3000007ffcd1c69e0d662e6a41de9100007ff761e1a659368bba87497f80007fffc0bc6d4b1ee2,
  0xe0008001224d258212c02ee87b4420008000630f522f4ffbaee8e04f80008000d8f0f6061016be65,
  0x7fff5c00da8dc3c187a60d6de0007ffd457a01a144054c8e0b81e00080007f34fb12a5b3a8e6fe0c,
  0xeb8a846c0115aa8686b480007fff9f2b89be450fcfd4ab5710007ffff144190b204b2c0a433be000,
  0xd902cc31e159393950008002e15973886dd8651cd3b3e0007fff9d9c2ec637d403f8d02d80007fff,
  0x5815dd646a5a80008049d92a31f31ef7c6e0aba3800080ea9ff150859c0cc618515c00008000cf76,
  0x69268db5800080e9087653727b00f312b907800080499ef7482cf4e5f0dd7a1a400080e82986c183,
  0x276200008047a514eb4fec6e9829c8a8800080e8d6248c9e6a31284ae27f80008048a7751a983316,
  0x0000802a719ad6da1771cd75748fc0007f0c4ecb65976bacce04a63d00009d553345c75f4547f15e,
  0x7ffe45f3a68a9e271c4dcf5480007ff81e52db1016b095e1ffd240007fec9defb33225dd5fde0122,
  0x531f2fdef82affb841e500007ea8a6fc69400e8e60cb17f680007ff94ee97ae6519a43324414e000,
  0x5fbe6a5af5e1f3c9c0007ffc3280fd42adc50d13fedbc0007ff8c0220e1f2e5be8f82caec0007ef6,
  0x7bfa4eca077780007f2aebf640141a73393341e380007ffc45da28a1c44fdf3fa4ba00007ff8a50b,
  0xa569b11200007ffed33fd037e34113293c5800007ffaa8d74719a8941b286e630000803e7080b7a8,
  0xba1380007ffe93bb3501c81e780f4b3ec0007ffea16cd8e827d329f2252e40007ffa2a57b704cdbe,
  0x80007fff63531f7b8f0a36f9a3cae0007ffe566df4a9436cbe954674e0007ffc09e6f22a941ef2f3,
  0x7fee2f46d9bf5ae12a18fb8bc0007fff5d1606e92434dc5b207400007ffe35ff367250fbd03367eb,
  0xca92ce8ae93db4cc06eab0007fffd33341c974ca6f54703ff0007ff80bffbfacfcb871c249e9a000,
  0xf0e28d305c2f49abe0007fffcef802415dc057b862e6d8007fffb9a60026e02a60891ade50007fff,
  0x8f705217765f800080013ba33d70a654e9a72299c0007ffd8d31fc24c5abb416da9e40007ff988f4,
  0x6044d847400080009e911ace3400f650a5a34000800152635c505b198bec3bfec000800091925977,
  0xed87a0007fff59331ca1d66c07032d1ef0007fff5362816979c1b8145346a0007ffd51fa9ce29b69,
  0x00007fff45a66039b2af1db49774e0007fff54dd9c31fd08df31db0d10007fff438e66fdd1c2f944,
  0x8048df071c9a8f4979280d2180008000f719542beb7c4202d1d200008003b93455dbc92cd27aeaaf,
  0x9c8bbf71f7107c53674a800080495e730d7a22757b7fbc7ac00080248034c9a901b093f343910000,
  0x26f16fdd34d7b04c80008024a1ba03a24aed9a2031a600008048fa8eff4b3babffbc365b80008024,
  0x191e68c8638500008d17b3a457d483934b24def1000080239bed6abe75492e78c70c00008048afdc,
  0xecb3ab7600007eecfca0387ff0e0f2a8b4ca00007df97041f537b58d4240cd9d800092173953d262,
  0x46d6c0007fc55205ed6c80bb6ab23bd600007fefdef15a8ca6f22d878af440007ef7196772fb484c,
  0x00007ee2b1c2600a764ee29c7a5b80007de0fec1fc1cda011779aebb80007fec9c0bd9a195a65df1,
  0x7fe366570958859767285202c0007fee491e2dff6a92e1248a02c0007fe3b9a6c717f4b6a572364d,
  0x3405d45ee1356a47db2300007e3a7b09f91e6571416b876b00007fee36c2edf3d8fab04babe80000,
  0x2d258c1a33e51bd540007ffda7e13558392eeb9b5fa480007fedce534bb410859a5e8e9700007f18,
  0xcefd557276ff00007f04593dd8501c22ede1e7ce00007ffeea7331184c65c2dbc8d340007fefed58,
  0x8ae70f1f20007fff16f3082f68405c49d546a0007ffd6692d9f9ebb844707a56c0007ff01bd3f8fe,
  0x570140007fe14e1f6a5e6fe6086794b740007fff7d43a2dceae894625a51e0007ffe2081ef4dcce0,
  0xe0007fffba1087e8948fe5feaa0030007fff7e2ceef6255d7b518ce680007ff6ba315825666b77eb,
  0x7ff7644c8fc4e4d1a749b5a600007fffd9a94ab2fb5a6231640938007fffdc40c501b1724bb51061,
  0x84a015b39c18d7ac2b2f600080012ead84a9164b6c47d201c0007ffcceaa1901a60236d3840de000,
  0xf428fde9649e0dcbc00080004a0f7813c9060fe2ef78f0008000a76fbcdbf17123fde48ed0008000,
  0x8a4ce680a20a00007ffff81ee2cb4dc5a126e1b190007fff5994e3afcee6c7e6ccacb0007ffd4bca,
  0xa140ba2e00007fff9e6cf0f3dee5cd489fbb80007fffeb7fb67f0ec9bd6cb7fd20007fffa4dcb1b5,
  0x1e8c000080e9fc9f25733ce4d1df293780008000c17981476b50ec2164f640008002b1b0ae45671b,
  0x8000804a3ae8b1b422b4586f531c000080ec95005f6218977b91a1864000804a0bfe3544a29cfc00,
  0x80eb6022e6fa2d4bb68f5fe74000804a876bb3cbd78476a0f02a000080eb358aefc2653166703452,
  0x42bb32ac3deeee9a91d980007f9027872a935ec5bf12da27c000804b616f3c51eca1428b50928000,
  0xed6b98ff833c8d7ac0007f0c3f0769ea52803b2318ee40009d50eb90fdcd9fcc12eec65200007fa0,
  0xdd31c81a96e2c0007ff905f85e7dab6aa56cfb9000007ffdf4f903982d3010eb8f45e000802a74b9,
  0x1ad1ffe380007ea8f21930f0c288e3de87d200007ff81b361010ddd1a50c0be1c0007fec889f4070,
  0xe728c0007ffc535e75bc60c81debd4fa00007ff8bf808998c3f0db787ad600007ef68aebb09ba86d,
  0x00007f2ab1c4e18dca290575abb800007ffc0eb790bcf6616af062a940007ff861771c72d27c254c,
  0x7ffe896d9a9d8c4f7a0f283060007ffa062c72602f35d4f6b1b32000803e1d0519b8057eb406999b,
  0xaf91fa8559bdc79c9192a0007fff077292662d88138bdd9800007ffadf0853fc8efdc29027120000,
  0x68b37f765749b658a0007ffe21a89d673380b6a00a4ce0007ffbfa7a9cf537d5b422cecd40007ffe,
  0xe2f47c6eb1d780007fff77d033c5b22cb7632a7760007ffe7f20c9166859edf8ab3850007fff534b,
  0xe25a0e5a48007fffb76eb71ad89b6f7aa77740007ff850412bdda4dc7e31cd3980007feecc73d7c3,
  0x71a060007fffd30b65bb00cbc37b1efe60007fffdc4b50f1adc8e6bea3cf70007fffc4b755a88987,
  0xb00080014ecf8fab58701f2fdcf2a0007ffd9320ea37f88cc7854da8a0007ff9a43cc99822915818,
  0x80008c42a269bc19b7b730b8600080012b8d352026870bff9bc180008000990c8c6940acd407fbfd,
  0x5a3b7b30d09607cccccba0007fff58a65e78b7f06b25390130007ffd6ac0dbe921bec560a0ee4000,
  0x44bac5eb228d73ebd0007fff55be797a95af51ff340a60007fff45cbae43fffb92011a66c0007fff,
  0x209d67690c7480008000ded576551bfcdf70093740008003765ab4115791cf2150d200007fff4549,
  0xb6327a39c000804a7dd732e77dfca72027d4800080255d04c2bf52bcb9d74bec0000804925988a39,
  0xbb82c0008024ef236f5fe95d7906a14d800080499ed33a7bf9781496f3b900008024f370e3938784,
  0x40007f9f26decf5d8b5e511f48c080008025376061f1f916da9e5e2d8000804ab3520e40d877d53c,
  0x9215b7e5a8bdad3ec32884b400008d15f2195288f8a509da27d4000080779848e9df83f809f40b54]

@[expose] def sepBits (i : ℕ) : ℕ :=
  let s := match i / 8 with
    | 0 => sep0
    | 1 => sep8
    | 2 => sep16
    | 3 => sep24
    | 4 => sep32
    | 5 => sep40
    | 6 => sep48
    | _ => 0
  let a := i / 8 * 8
  s >>> (56 * (i * (i + 1) - a * (a + 1)))

@[expose] def state0 : ℕ := chunks [
  0xe360f7e6924dc21a6951800080e1e238dff72df05f562f73000081da0a72d4675033e4c6fc4e0000,
  0xa910a6916f5fe98b00007efb96f9340f9468ffd71ccf80007e1f5e1dc429d91cafa1ff93800080c6,
  0xd50e5b1d6cbc00007ecf8936dc6c5ca13153896800007e95e671cb6675250eef194680009eb5325a,
  0xe6efdfde00007e385c74f26f767602564020000092b7a1e57730f6b93b422b0800008e940fb81ca8,
  0xaa7e00007f367f5300a26e864b8047bd80007e50b26512fa44fb15c52c3d80007edfd84552b3af7c,
  0x8000801a84e106d6d70145cd0f8180007f6e867c0ac15bd42a862a4000009404ff24beeb147d667f,
  0x88a310b01f6677973a29a94c00007f5898ed5940de4ca767d0c800007f2668249d3a6e2aea30172b,
  0xd87d6da320ebd0e76f7600007e9db0fcb5d025ab8ee6fc2180008b15a0cc05442756aa6ea8da0000,
  0x3ab3c0071c661ed500007effab5bc719ab92a9ce959100007e58bc88a5692d4a9f382fd600007f49,
  0xd084157676d4800094c4008d007e6d3086c2967f00007f75331b8cd360fcf58cce9e80007eef0fb8,
  0x11f051eac0007f0e98d094b24a2f5ddf0ff040008009569685ff44a058e0ab09c0007f53c42c8d37,
  0x521f0000802a08a57aded6e1bc7ef24200007f816a65b12356d790757f1800007f432bff3f51684f,
  0x8b73c2eb2b0d082d9964011b000089945424b836291b6c42]

@[expose] def state8 : ℕ := chunks [
  0x6b40625e1e64e6a6300700007ee0044b2f93e939e573910100007e37dece7b4d6395e63f44e10000,
  0xde18b33271e60908800080d55f14776bee8989e9554e80007f3c95105d307bca60f3eef800007e5d,
  0xe9529ff05a5500007f8382370633b13c7472308500007ef19c9269510604b48e1e0600007f86df2e,
  0x20bf7c450000801a92f31323bc154161b1d140007f6cfa0438ffac0682a09231000093f7e56be93d,
  0xc16240007f88e536766cc242c036b9c300007f590110180bd54b4f435a5d80007f291d07600d94a6,
  0x0000803799e2ef1041fa4bbac2e480007f8096d5499a6b3a64af6d5f40008033db87a90fc0d47c85,
  0x7fcf72392272cda2a284cbfd80008b307228a26de01fe6734c28000088a8723ce42ec06d0f1e9407,
  0x6ee555675e1b1ca2d82b40007e95a7c60e3cde8ccdf0526400007fedabd638a717e5c965fb40c000,
  0xc7cf9fc5c3bc64c380007ffe5c690bbbfea306ae02e860007f7e74c2721e5a2f9099e16880007f37,
  0x1f5702189b8220007f7ae3d2fabda9748209176500007f87f1c88aac0df1ff265d7580007f7bb243,
  0x5aa7a84c80007fe6baedb66243c6ade2e6040000924ba3c820e6d312f54fd1e600007ff9a92b6cd8,
  0x328660007ff53e0eb2e12d39dd41585740007f527ce15e33123ff943866580007ffa0fc8664f8341,
  0x00007f716a83647945adf8685c2980008001621c3a8b3cccd937663280007ffdfdac4d4245ca317d,
  0x7ffba1ce8869dc2c9ae1c55700007ffae2d70f80dbbb442d8e2b80007f76ffd7be296e1762c2b2f4,
  0x1d6a7ee4b2202d1fcd5a80008ad1aee54b39ceba9655d38500008899709959c2013599defb600000,
  0xa47f4dee0da7cb88c0007fc431d33d5a6d819b53f60700007ff7d60e6f15470c8f954d8a40007fe4,
  0x7528b81299f080007ff7b452d32639605526c9a100007ff3f8770be8e4b4297876d9e0007fdf2c9d,
  0x3e87145ee0007ff414ea88dedf55f682fa2180007f96d13e11025781d73d63a280007f33d3ee37ba,
  0x4df100007f621d57c753b67390bb522080007efb877625c2a2ed5f99d81080007ff7fe24d1d741e1,
  0x80007ffd4456919a1e564a1ae45100007ffa3bd6026435a08adadb3280009145d201c265706b1541,
  0x7ffc322c154b10e08463c81a20007ff8fe6ea2c23bae5b232f5b60007fe79d21aab1b9f0e11b869a,
  0x4cffbd9746c2793718a000007f911cf0b1e8a907824029b980007ffbaca1b742e8b79dccb2284000,
  0x9137b4150db9eef900007ffd2f5c666835198546a4eae0007ffcb1f139867bffb3aacf3120008019,
  0xfd71abc743500000881752d05dc9827b7713d25900007f78fa87bb2d452a9ee9185800007f5ac3cd,
  0x7157e13c00007ffcafef8dae776af6312f01c0007ff8e85668c61f389ded93cf80008a60387ab8a4,
  0x628a00007ffe12c5be41f6b3d37f8b5320007ff6bf471e0a00d5e8f57fed40007fe4ff4cab428539,
  0xe0007fff270e23c6b5e11151979380008000f54c531e2a3f815ddfc180007ffd8e3c95603f654bb0,
  0x7f07ac679521cb6c086e5a0f80007ffccdc0a089a3bad8b444bc40007ffe538e57161d64b71cddcb,
  0x33f6f5499723b845474e80007f012a29d272d25e306d853100007f8dfe9ec31f70b086f793ca4000,
  0xfaf502b13996491fc0007ffdc65d6b4b306b742e8db42000904f65933d43539b191c9d2900007f6e,
  0x79ed29cd656270007ffd17637f8a324723b7285840007ffa944b1e2cb1197275c79940007ffeec3b,
  0x3c7d218360007ffba1d084912df3a09e7eac00007fff2161ae51abf1b00a0427a0007fff572f784d,
  0xb06b80007ffed0c34b7b09067ee3ecf660007fff706930e569519cc37f7240008003701029943534,
  0x00007f675ef975d2cfd97ece3fe0000080152115c5ab574789159bf4c0007f871f3b0c30d5d3243c,
  0x89d639d6e112e4103be5db570000878b5fd1cbe50e0195bb359a00007f85256339ef5c13cc02cc19]

@[expose] def state16 : ℕ := chunks [
  0xd722e9fa5a4bab626b3ac0007ffddd158351fc8c2c1a4e2de0007ffbf193a04b3cf7aab271e82000,
  0x5c52d0fbf9b20a5520007ffcfec0f1515f8011c3671200007ffc8e1c5a72b9895717883400007ff8,
  0x973eed232c0d8000800b89149e56bf80dd40f17b0000800c4e5aac479e9688380fa480007ffcbe8e,
  0x61b7409980007fe8425cd289c45031b9498440007ffc9a853731171a7b03b20820007ffd155131ac,
  0x85e800007f992ed724758c26d553b29300007f1955e043e7871d71bff91100007ff84274ed721c8e,
  0xd0008f35364770d67ff10bb342c000007f80bce77000df490685649580007f18b774ce9de9702607,
  0x7ffdf1a9c2f5efe7fd39586140007fff719c4d55f2057a98b79c00007ffede19cf6c1652c8184d66,
  0xeec5d1c4a7b1b4b3f73180007fff150eab39e4117d9449fe30007ffef1044460e7577a8ded4c4000,
  0x16ecc955819a7835c00080035cb24a5fcbfd0dd060e88000800576e7ebb7538f7d0e78b520007ffe,
  0x9682bd8fc5ddc0007ff328ed31e9af5528afedea80007ffeddbcb2634917bba81e73a0007fff1779,
  0xef0fcd9e00008017b4d7ade868563280afd4c0007f917ac6146036b77219aa3ec000800100f07681,
  0x8d04000086efcd01cadb241c9bbf629600007f92d79b4e4708d5acceb9bec0007f78e73875926cc4,
  0x80007fffd4d0f7978f0389454a04d0007fff871ae5a74cf5d518db04d000893aed188935aa060286,
  0x80033b16267a1c5918b7cc8d20007ffe219e9a324461995e8f0de0007ffd4cefa22207831d4cdb0c,
  0xaed4eeb43f9a1a2f746ac0007ff7b133fee4aa4e4da24913a0008003358d9c0de0458b563fdb4000,
  0x66f0d8b27e6b0919200080028c8e99cde5c8e4e065c2c0008002e77880f68cc858caf60020007ff8,
  0x8cc3b794a09a00007fdc6c7b831b2f1029f3044fc000800865d48b11c4c6c2bc7ede40007ffd332a,
  0x8615363d80007fa50dfdec53cfa5e65397e600007f3092455014e048f71c77d780007ff42fc8db51,
  0xe859f0008dc36368073ee4ac6a54d56100007f9342b64648cf871715678980007f30d81c29e55ec0,
  0x40007fff2a1f8bc792cca196ca8bd0007ffff5fec7c95ca2afd1288c90007fffd9f55bba1ad67a31,
  0x8001589a8f87a67e5a7e440b200080013b6cfaecefdab199ca3220007fff7a6335d0f1fd9e67223d,
  0x172c9f7488e435df929e30007ffcec03eac9035ce05981ad00007ffcaf3edb0db743bc145a55c000,
  0xe707c7da1a985ad1a0008002c44238b23f17ba4ee690800080011749dc510045386a892840008001,
  0xf0f89a731c3a40007fff9d89154c62d0fdafcb35f0007feff131c9049ae49e1879a4800080031798,
  0x3fba0af7c0007f8a259d18627768459af469c0008018a9acfc5e550b1c4ee36900007f9e4fa3ee88,
  0xe86700008874017d4b8f14d8600e94df000086290ab150e9bb0b63ee171400007fa2459f7c11e198,
  0x00008490d56397dab69b1bea2ce000007efb98fa678b4339ebff524480007e1d3f23d437a8bf69db,
  0x800235d4c4b86d75c196029120007f133a10de7dd5f9b66486af8000820e3a44d53b70fc02ecd9ed,
  0x11c4120aa4b73d7b05bf80007fd507e74916d2d7e4093ab680007f01d635aad19c0ccc59b8d10000,
  0xf9b667d89c081b8880007fc4103b2888a54fcadb039980007ff6e39cb7fc4936655d099f80007f87,
  0xf64f081a8f90c0007ff89b8c595d81195cff978b00007fea45c89729529926e3d3a280007feb8c65,
  0xcbafdf1380007ffb2f23db76521e3292cdd6e0007ffce96f6ca59c9a4fb1471180007ff67eb74617,
  0x172e00007fffad87549bc82e3970288290007ffebcb0b9fc44127a88fb3ee0007ffea9270871270b,
  0x00007ecf85a9c502e83f2eb4593100007e94c33a08043328d2a5cbc300009eb43b8d0803ece85e0d,
  0x7fec18793b3b1c764fcf9c57c00083e08df150db52242ce43f130000820e1e55bb0f4bae8e2d8783,
  0x4551db5f800ad084375200007fae7b7c4f4b4a6d9ad4b38a000080007550c3d15ee1a05efa42a000,
  0xe8416e547351f7de00007ff9e72595365e08f3ede5c300007fe378440ae3b10955cbd26900007fe3,
  0x6e49ea3258cc80007fef9dca2b47cc212d38970000007fee5340c9c85dea6fab5c3740007fcd30d4,
  0x1778bdea60007ffda5db614716526ed17536c0007ff8b4233b92696133e084a040007ffa6e6dec68,
  0x6d9530007ffe90bcb861159e4cdee53780007fff1c527eca91c7eadd5ad920007ffd04e285ba13c6,
  0x000092b775ee58540c446296ade200008e93a6fdf258fef356fed25300007fffa1ea5a47519576d8,
  0x7f10f3e53e46655532391ddd80007edfc37e6cd9dc0f059299ec80007e381253433c499a755292c4,
  0x566e8b8219aa644c3f2c800081de5328d12ead5d8e2db50a00007feb57ac96cfdad45976ed9ac000,
  0xb291189e52efa2e300008008030806e00c35d242080d400080016d22805745af0acf93dbe0008009,
  0x00579b9b94492000800f8cb3f18f1d877fac93340000800f6e1851d0072b58a8c095a00081de36e9,
  0x1c8f1531a000800009305fe9a7e9da619001780080027020cd920cf220429c6180008006fba32e90,
  0x563140007fff6d27e7f48491b7b016cee00080008aa569ee806b7775a56b6000800184cb24703f1b,
  0x000080002cbdf7c929b6d8d8217928008000c0759ad5b6ac1883f39c60007ffff413540cd49fece7,
  0x94013d0033bca58273c691c900007f379ab66ec988c47c76589800007e5348ae57e2ed3c07d2f826,
  0xa24ef274120f628b27c4a000801a7bed9769cf306f1f2a11c0007f6e77841fddb51a88b48c9d8000,
  0x5dd93131d0aedaa4c0008008da4ee22d77792572b3f280007ffe2ecc815a388099b2b826b0007ffd,
  0x9935c0dd5d214000800b5c1ea0f9565e898d90a880007ffeed8b1677332f8cb7affe0000800dd767,
  0x1eec4d8a20008001e876afc7b696e23f74b570008013c73adb458790ef953e390000800b939f1391,
  0xc86190007fff9a0dd543e0b3749bc41c60008000817260a93061516ace5c200080026faa8be59cf0,
  0x68007fff973576e1f6312093f693c00080002fa7f1388f3e884e392f1000800087e5ce22b603f04b,
  0x7ffffda48f5a07478c5df5e68c007ffffe736cd76e438a67c61c00007ffff5171e3ca1e19f70e0e9,
  0x04ce9bc5aadd5b0ce21200007f5b04bf3c896d15f518946000007f2b22190ca5d49efe750c568000,
  0x8b1530f98b32b10842113e9d000088a2]

@[expose] def state24 : ℕ := chunks [
  0xb6f9e3209956f6a1c8adc0007edfd91bfaeb928cc7cacfb500007e371695d4ae760da08d67988000,
  0x63c0c44180ef5993000081d7f167fabd55b8529ec05500007fe571b05453f472e4860a3440007f8c,
  0x3a50de867ebe8000801415b09209eb3c03d705c1c0008012e2369e2986115b97bc02000080080e8f,
  0x0a8e24edc000800e37bec6ea5911320252cd4000801ab454ce91a712e7b3788c400081e78fdb05bc,
  0x2c6ec00080007908f213d0e1473386e0200080025e943a911d8e5efb651960008005086a10f47c23,
  0x98007fff5ba6432e728d3d533ada60008000518ca2d964f81f9253142000800120e40082e9a1e2e9,
  0x800018268ea21a8f2d9b3b97780080008c48ea91ceeb91ddc909c0007fffef709c704f8a8f28ac17,
  0x62e1558c27a045a8408400007f399887bcbd34135e08b923c0007e563d6c56a7df654e5dbf9e0000,
  0x3e311367a23b634580009415713639be01e8ae27ce6c00007f8107a463843d36fbef3287000080c8,
  0x6c122214a1ff40007ff6239abe7f2a98ddd2ca87c000801a8c4e5f82e125cc2067c1c0007f6c738a,
  0x8f7a357c8000801233e1219831fdcf6d2dc10000800b84b6bdf2b871716d228c60007ff91d544efb,
  0x022000008018c5e6fec823b27c2dffa44000801d74d230aec2cb38cdc38980008010aa4f47288fe7,
  0xc0007ffd445d7411213846731e5b40007ffe2621567d64bea0a742354000802e986a29468863e17e,
  0x7fff67f508b2ee6940065b436000800100394d98d0cdbbc32725c00080007fed46dd324d533c1232,
  0xda66607994dfe98d65ae40007fff4d91a6e5b04e414b5dca00007fffb251884bf888386c9f234000,
  0x0e73ad0bd8236a7480007fffce5642e92a10658adccd80007fff7d4d08827df153365d83e0007fff,
  0xfa074c3e7127c0007f828c23d24f16de7bdb483d80007f59353c128786d36e53246b00007f29160e,
  0xfa78a5a000008b3b159c0a7b7e985a2f2f3a000088b996f6a4a52bf9f3af3b62000080316fa50ff1,
  0xb0fb00007efd180bde07d09becd4e2da00007f4a333f51ec7546e000e87880007e9f6d67dea8f5ce,
  0x80007fffb64ce7effd2c08611b00e00080095648d39ef2bb13c2f8fa40007fabe09fa361de6614ba,
  0x80055f87218bcd1fd71cd718000080dfab9d3d28c778d7758ac98000826ac6c577721dc8f609c401,
  0x008dd117c2480803f938000080cb4c9f8a15b193044bc5be8000800a2c02d0179b8e6a1e44250000,
  0x029a62c16cc24d02400080200752be9e7389741d19108000805c64592fa5f694f686fddc00008041,
  0x441e3face0ef0000801a3c36d70874113eaf473a8000800c16ad87f8a1c614255eb8600080254f84,
  0x86611f3680007ffff9aa41aa80a7de4fb085200080003b23308488c865e3510d30008006b707b953,
  0x3f7800007efa71e66498cdda0ff42a9680007f020a9de03f2f5a01fbb42180007e5d691b77d6967d,
  0x00007f7f0dc1249dc6dc3efb4afc80007eefd3cb146bf3718711d71d00007f772adaa2b4adb5c786,
  0x80098cac9dbddda9431ed70740007f54db5d601a935514659987c00094ba339f025064e7785fbd1b,
  0x6bccd55e3971ad3ccb6a80007fe23dcd6f8035fdb074933ac0007fd2d82284337622bd6b495d4000,
  0x5f68f33877be4ccb000080dbacd0e594bd036f79d2280000800bb12c62aa7563f3256c510000800c,
  0xe84ad0dea5a9c0008018f75bfb0ba5fbe55f63d90000800b3a04435c005b95cab75440008058bf3c,
  0x5d50f35e2000801fd1af6559ee8ef1d7c65d8000801428c4c3dd73943375a35b8000804365af677a,
  0x13fe80008003f9443f640a3afe8b90ef8000800c3be3ba6adc534798c2352000800bf53245024403,
  0x98007ffff0619068a6661a4cc505e0008002428fbc83ddaebd049d0d20008008c14fb74db387091a,
  0x7f4420122d075bba8785d0d280007f10e770219ddabbe11d4c6100007fffeb67e96cdadc64f8a6e4,
  0x2f4e9147b055772db1150000802ab59e776f816676aa6abd00007f86f86ba955edbb68c701ac8000,
  0x4372ab6b70502b8200008991dcdda98ce8ade612639f000080378b11eadd96e4fe95c45d40007f84,
  0x19a4d3c09e1000007feda4986bd93f1b8309576880007fcf4e5ad3419bbaeb0103ac80008b740261,
  0xebec6e1f8000800fab60d655847d4a6322f140007fce65512414175a3375b57300007fc6295487bb,
  0x7460800080412a5e9dabc67d1e40133e800080c86259aeaac3c4bfb38e7900008002b2551884c561,
  0x000080472c6a6b329b0aff2f583cc0007ffd5ad25e127c9eb9124dec8000800cf6a65a79b0e656b7,
  0x800aa0d172cad182561364ff6000801f68dad247c5c3abb399fc4000801890b62f3cd504f44fa454,
  0x20f6afabbee6760841f2e00080044632fa42fb19e8ec75964000800d2e7b37ed7f2a5a1427a08000,
  0x6c8bcd7965426f27980080003a9c515fd81aa30b6c001000800256912640b6a0f160966780008009,
  0x04fd06b8d2ee80007f3635576ca560eef5e3f47700007e938b8328fff3195646abf0000080000aa3,
  0x43296e1bc0007f7e98ada7b14758a9b9c4ed00007ffeb121413c3d39d2d244bdc0007f7df65cd737,
  0xfc9200007f88615c74fc80fa25b08d2e00007f7df8eb86fd3933c4fcac9900007ffb61b5638c0ede,
  0x80007ffa0a5966f5da372dbd3eec00007fe6a249772a72ae37dc40ecc000924ae934c952da76a82b,
  0x8006d557526cd9679d4ecdec80007feecc8553193a6536253cbd40007fec601599c8a95c52ebce8a,
  0x41fbd5f65bd5cb7d1dd5c000803ff64e521661077d476ff1c0008002c19a0c6e6b6402699b668000,
  0x0d6de87b0d43dfac00007ffcfb450ac5a4060806016d80008004a550460f10ea0d06ab36c0008013,
  0x4a49e9d1ee162000800a72fe2a826d5f6f5b9ed940008009b2683ba56cb4e0866811800080188966,
  0xd4dad239000080018ae56f15d5efaf74267c50008004b6bda6d924ad01e6f5ed0000800348525e44,
  0xc2194800800032add5ded18a5d41f57be0008000d095c4855b5b252116ff000080031aaa9faf9d08,
  0x40007ff4c3388d91b1016d48e5dc20007f51a6468fec37156fe26ff3800080000caf96ab21d75346,
  0x7ffccb547c8eeb7e1436577b60008001689269d463129e0d8e91c0007ffd6b8314eabdebe9ce22f5,
  0x209892ddd2d0b93f183300007f726dc443605d34dc44a21080007ffc9494a3c2a7ca830b13c18000,
  0x395b3e1084ba920340008ad19acb49acd4c008fbab82000088992cffc869e1b1931bf9ff00007f77,
  0x73b5fb160c3ec0007fea714bc794a0e93e3a407580007ff7dd86a045f5db229c95c6e0007fe42478,
  0xd184d0dac0008000bfcfe41f36c6ece4aab9c0008002e02b0de7e79bc9e58439c0007fefa8de6088,
  0xd5cf80008003aae569c27af22badde20a000801e7d4df975bc17b8facf668000805a1de42d29f13e,
  0x8000800a42921319a0517c6783fe6000801eeb8b4c644f8429615dae4000800170389da66b63576b,
  0x8005f1cae8e60ee04e2cc09860008004dc8dec05226072f421ee0000800e1d2531fc3b37c68145b5,
  0x04728bd5293a31f333dd6000800402f8d32df05f0051473aa0008001f24251cd97726617693d4000,
  0x642dd5837b2a5e060000800000495ce4353d6ea01a90580080000aae721ba039b48a7d43d0008001,
  0x4b93d4d7919a00007ff36f81be9906fbdbf1900180007fdf18502b0cd33e459b67aa40007fc417c6,
  0xc947b59c00007ff8411ec4582eaa42c124b160007ff41945ef7951f795e06353a0007ff79079393b,
  0x6494c0007efad24ec8816dae1b6fcef080007f9737b43812682292bbac5a80007f34cc70e4ba0d25,
  0x80007ffa41c0e02f696c5f4677fc40009145c71584a6647c0534976800007f61c7b292fd0f80817e,
  0x7ffa725eb5bc518bc586abffc0007ff8adf22fb72ea88712c4c6c0007ffd478b0bc9bbfd4ec57489,
  0xd3f4c546b9a10d078d0100007fffbadc62c4843ea2c7a9f6b00080004f6b5bde94e605cec0dc0000,
  0x798e0bad3b90e46be00080013120a9fa45c4543dacdc2000800b432131118d191da744968000801e,
  0xda6e0e9fb8480000800336f6dfa3bd07a6f8d814a000800a6f95c4c00a27feadae94e00080017607,
  0x9e140da0200080020564c27f29e44e9b630240008001c2a544c9886dc5ad053da0008004da30a670,
  0xabfd240080005a579bce8ee38f4dcbdbb00080015dff8e0752f095c2eaae40008000ad7af1fecfe1,
  0xe0007fe79512cf237306dabec2c240007ffffff20e7960860e9a64ad6c00800000a550afe8dd7997,
  0x7ffb93d658f2a3047b717429e0007ffbe8fbf5875683ede74a6840007ff8f7dd3ef2949b62125c97,
  0xa90328925649a598446d00007ffd3158f1788d30e16ce857e0007ffc8395f744c2839f4af43a4000,
  0xdb0bd98e490ee3be80007f5a69d85d90818f680413658000801983fd54568e72f4bbc52c80007f91,
  0x8a603e7aa67c15a115e688ba00008817543858c4f0f6268a1a5700007f78cdc3]

@[expose] def state32 : ℕ := chunks [
  0x9b8f3dd99aadf6d9b90b80007ffcb31493176d1eda6bc197c0007ff8fb29a4ae2eef49ad91214000,
  0x8f66f0925a8366b300008001c316ceeee84cf1e347bfa0007ff8c0eff736e5ee09627d3e00007ff6,
  0x747ac841a2c06000800c0d7943cc9f953a81623340008024f2c517dce1ddbc74340dc000800082fc,
  0x464ee9da8000800d4a50329239a7524103d3c0007fff6967d9a2108a76bb5d41c0008001698bbf8d,
  0x596ac0008001ee70d9ed97e97e72a85120008005c44093312ec3bb43a61f20008004c4606e60d3a5,
  0xa0008001a9f3685d1825d5e3917fc0008000ce37f4a0cb625edf6d8fa000800274fb436a1ac7c856,
  0x800001f26a0e20d56b26c28c08008000086132a911db5025a073800080006d34787ba12fe7a24961,
  0x4c4391c39e53b50a694ee0007ff6bdfcfb5ce0f9bd2c6d0c40007fe4f4c849241540b07230da4000,
  0x94e757e1a24d01e900007ffcea252a14e6378079fa6600007ffd928957c165d065337d0900007ffe,
  0x590e6bddc23c00007fff1e3b24baca216764fa6a60008000c77395df0a742e1712b230007ffc1612,
  0xdeebee8180007f01338404c7997650afc47a00007f8e093e7fefcba98fcddeaf00007f07d6b9c125,
  0xd1f220007ffdce27f60fc9a2ab1347c6a000904f72237ca1cf7b4a95c04c00007f6e33bba56ca53f,
  0x20007ffda9da1b7da2a72f128b0380007ffcf28698912f3fa9d13a88e0007ffeed92664ff0239489,
  0x800bf52b8a97352c5216133e000080002e973c5d8851ea3a93ac70008000a78cff309861d4cc6985,
  0xb1b68273b1686edaf516600080006eddd77e12e7d0ac7c3390008003e92e8c93052ed082af4c6000,
  0x18f83486d4be392d60008001914220d44ded1e9f7dd1c0008004534926b281cdc6a7cb9120007fff,
  0x9f751d6db07050008000cddd45f68d598011b09400008000a2b7976a0287132df14b60008001dcec,
  0xaee301cae0008000259b24f293998d36f375a00080008e27bdfe2741bcef91e150008000449f0ce0,
  0xae7ee0007ffa93542817f1bb745d14ec4000800001c362e82a3d878051395000800006729d54a6eb,
  0x60007fff24721e00c8d08b9bd6a7d0007fff71f2fcfe282bc93e35e200007ffd18de9336f573f9d0,
  0x7ffb8bd182500ef31666d6e800007ffe797093b73f5619a6ed9710007ffec3df0e3034a03feb71c6,
  0x26068859c806100fb4b200007f8733039138550df351acdcc00080036b6e48fbb358e679af4be000,
  0x4ba46d4444c11b8a00007f852435ad32a58872feb9c640007f6762a246c1f3ebfb17a93380008015,
  0x766aec611b6640007ffbe92ae753180dcda1232b000089d640bb053ba6b77a07dabf0000878b6821,
  0x13b8a60980007ffcf18761a20acb7acbccd720007ffb08331b41bd5742d047f1c0007ffdda122587,
  0x0406c000801a8395f3aad9499f82c15f40007fff97b77a2651a92e287621a0007fff5de0b615e4f7,
  0xc0007fff6256683b08339c0d68f2a0007fff8b9bfd2909d4a0e73ad9b0008008dd34de383972bb7e,
  0x8004076b22108afa40e57b0120008003102b3d0295bb8fd32ecc00008009082dc9055d8f85349c94,
  0x8d66fb5967b9918d5a2920008001a82912be9230383464dca000800160ba1fea292493cfc852e000,
  0xf725057f24508653940080004b5654cfa9edf9148c7790008001266723a7bbc68bfb839790008000,
  0x219e8162c849a0007ff8fb3ba6778b5aceeee2fe0000800000c999ed39d089c9953838008000034b,
  0xcef29eb5a0007ffca7e577a7fecb502364f960007ffcc598f274677e010ee10b20007ffca3335d3d,
  0xcba58000800c79ad7626b05ee8eb38aa00007ffc8095b5b73f2a6376e6cfe0007ffcf07750fa4ca7,
  0x80007ff84551a6de3c286d64390040007fe8484675ce0217806de2b50000800b9d78b89ea34194fd,
  0x7f18bb12b574f57fb68afe7e80007f99275089d7a9b433273ce400007f194abe9c7eb79a13b60081,
  0xdaef7fe46e5046f9f0e020008f3535bc6e0233dfb5563dde00007f80bd26457853ca66c004680000,
  0x9e91c3cdd068c58000007ffe94e6955ea44a57693111a0007fff705d0190d3248c83e68050007ffe,
  0xcddf316a6e6280007ffff48e188af8792f341e9290007fffed11ca630826c1e37d4858007fff1226,
  0xa65d6cc170007ffffed42ef6cd00e0bd0332c00080025165c43d08d2cfc76b1a20008006d98cbc2d,
  0x89cf00008000cc226b36dc548d16e48bc00080024c6d7e433d06091a951580007fffe05aaee7c134,
  0x300080006c9b95c1f640607ad7e1200080005c3e2db6071af24ccc153000800107c0d73fcabf0fff,
  0x800013c907ca5ccbbe2d3cf7900080004b31575abae7e2bf91cdf00080002557348f4064d370ab91,
  0x04e204eb794f91fd30ba6000800000ea63bfbf5988d31f6da4008000021a41457c86dd0e96b6a800,
  0x9b22e544bd5241bbc0007ffefdbffdc904634d3a4401c0007ffefbfece0fce0bffa37f2a20007ffe,
  0xc7d59daad6be60007ffed3dd711dc173cb378b5260007fff0c0d50d4aa2fba280d09e0007ffee476,
  0xeaba7c9da0007ff32c879bf6b667554cd83d0000800362279cfe7e6098b750e2c0008005833debdb,
  0xfc93c0008017b18bba5eeea8801ea47b00007f9175e5b16071ee657cfdd00000800102b09f5b4056,
  0x000086efcf1768d707c91cf612a100007f92d6955619920f0df5c8ac00007f78e7d6b564e2f7a736,
  0x7fffd469caa61660f5b32895a0007fff880606a24d2e5ad7e2183000893af0dae6a9295613c037c6,
  0xb942b39d9a2c8b2296d7c0007ffe9d3802b288406bca374e20007ffed37b548ea87c977d7d7b6000,
  0xd52ffbe409efa07dd000800038b28bd4f6d42412b7d1b0007ffff89d51eb0fa6fc6b459c00008000,
  0xe07e54bfa04700007fff7294c61dbdd2b0edd0b8300080007d16e27f90302d5f0e38d0007fffec82,
  0x4528a1bc0600800008d455fe0f547269bdd7900080003531bc841282b25b594c100080004092555e,
  0x47ba98008000054e90fab14be3ee4412a000800005c0373136d5fde8d787e8007fffffdaf1efb760,
  0x84008000082dea5f8451300fa9dd98008000023c2e6a8871c5e2be7ed00080000389f582adf58c03,
  0x7ffe15bfbe785b53cad4512720007ffd36af46514f8ba0c4e560e000800002c7c834f1bc652a24e8,
  0xfd6645d1ba8624a74d28000080032fdcd94b785b875a5edc80008003324dcd645246aa02cb076000,
  0x3b29f5076ed2887600007ff7bc336e85fb41590858574000800293e3201ce73f2a102968c0008002,
  0x6e2e560da8d540008008661f948bb47e5780b45600007ffd339473d45b56ecd8ff3000007ff8b772,
  0xc0e451ac80007f3090816a92962b00d7088900007ff42e20e3255a00de1fa361c0007fdc67e434e4,
  0x255500007f9341c8183f3a8d3e41fcd600007f30d8d8f254ab7c57d8884200007fa50b5f69440484,
  0x30007ffff5d19d9e3185884b9a2918007fffda4b692b9b91a42d1db1f0008dc3658f41bcf2604ad8,
  0x80002a6552d70e1c96e3ab3110007fffa7ac0df9f9667615dfd090007fffb8138592e05afe700402,
  0xe93f0f78475c0a575a0690007ffff7b385c8520563e67991f0007ffffbb0841b032bbdd624bf6800,
  0x4defc7e6ca803ec4b8007fffc88dad564b68cc6a4a7c400080000f4416a795d7c085921a70007fff,
  0xb0b353b1b6c6ec007fffff8590279eebf64cb940740080000de6d41f90bc251f926c780080000d78,
  0xc48f7340bc008000013df7a706bdb54eb9cdf000800000c02b403e32f70fade244007fffff9c79ad,
  0xe5b0d400800002c6ee5ed0173862e1d16800800000fa46571f7ee1ab19a98800800000e7d344a31f,
  0xd0007fff74d3ec63cfe7a57f67b0a0007fff1fadd6396202f9a918cf700080000081eafa07dd0b01,
  0x80012349808d97fd42e12b92d00080015655e2f7ff84896b38594000800137a1da276120166b8e2b,
  0xf01991daf5a5e141e77d00007ffcb4f1634c9c429b364773600080011bf65c3d7fb24e37ce8e2000,
  0x93d4d5ffd0ddfa54c000800317f96de0412fac904085c0008002c49ef404c620114de2e200007ffc,
  0xd488867ed8df80007f9e4e930aa30bef911cdbc600007fff9cab422e8307a68a37f280007fefeee8,
  0xb64bd45800007fa2446122cfc18b07d0b6db00007f8a2569e533dcd54b2f1bb6c0008018a85efa2c,
  0x6212800080eaea6819cf1736c4b59e5f40008874051f21322a10bcfbd8e5000086290d74a9c1d692,
  0x40007ef63a5b34535078940ca79100007e19d892fc1d77232e27ea9e8000809c609c2e78e9e11f67,
  0x7f538630fd8726addc9af8bb80007ffef1ccd645560e4a2a5cbe60007f9559061cf437e32a8e4c40,
  0xda120a9ad1bba0b45519a0007f142898fabae5f3ef4dd24880007ff435f7c19a3d7439cbd148c000,
  0x34616c19dcd50fe7c0007ffa88959854928525d31698e0007ff1d6c4d3c003dceb844c6000008004,
  0x01984b3c34e640007ffd162cc06f4a0b3d57eaa0c0007ffe0c78e2f17ebac098f3d600007ff9e47e,
  0x129a1816c0007fff73f334b55b18d40a569fd0007ffe0d1b7d0172e1a8be9565e0007fff036a32d5,
  0x6e5e80007e17a6eca48350652c2dfb2b80007fffe1e152226db7addb7fe050007fffb33672c7f3f2,
  0x80007ffeb75277686c3f42be4257e0007f949711e5222386ff82915800007ef50bdf005cd0ab66a3,
  0x7f5647ec1efd7926b30de1cc00008004bbcdcc80e0f8eeead1c480007f144f8c29f2111d471e8bdc,
  0x633a5c6cdf0e2e2e8034a0007ff1a07b34f2a8d2ab744aee60007ff5cac811f9c06550ce15d14000,
  0xfcaf54f2caf7001400007ffe108a020da5fdc2f9e26d20007ff9ea167e7856359c63346580007ffa,
  0xa564d394815880007ffe02754ec3530bb9152df780007fff07174f2bc5280aefe372c0007ffd2072,
  0x4b73ebe1c0007fffe220d3705390406e987870007fffb3c52f65a810403c74d000007fff6fd4766a,
  0x3fbf80008011fd41359975921f4b4a768000803beb1db3a63704c7479455000080c65a1e346b2a40,
  0xc0007feae31ac484ce347e481c1d80008032d4ad97c013116d355bae40007ef404c68ec377ea0fef,
  0x8001999bf6d5a8b4a04aa485300080019e9a2b2f92b5d48b8074a0007fff420b9c0ef36d1591eed8,
  0xe62377215652806c8deb50008002ca5d417eef49e583df67e0007fec6985317e7a07fe0041d4c000,
  0xebb2471d231cfcf640007fffebb35a13cd2484f6c87d40007ffefb4a3626a668e8bab2ca20007ffe,
  0x0784d0c1401c90007fffddd5c5a7d3e1b06ce7afc0007fffadf4622b3ad711ce07f23000800007af,
  0x9efeeb37f0007fffc4cc2c27532ceb38ad80e0007fffed85efb8d82a65e58b2f90007fffdf81927a,
  0x017f800080320561018fe39ea70675fb80007ef271d90216d25fc179b0d800007fffe82d5a4d507d,
  0x80007fed1d29da5f0a84249f1bc640007fff1e0158266939cdfcb3a0b0007fea672869ffe027d061,
  0x800253e31dda00a35cbf410a00008002e04c19ca8c89d14e2db420008002fdeae1eff316f9aa9ea2,
  0xece045cb0552e85ac363d8007ffeecd8796e5cf38a7ae02940007ffed0a94a2c62fe45f1d99fe000,
  0xf2d3d669be22f971b0007fffadf24b3618ca0a830c6a7000800008fe5b4c4367a6b43cc198007fff,
  0x9ae45753e4a710007fffebf709e02a0464a4882710007fffdb5120da3639ea0a73f4c0007fffdd1f,
  0xe7987324000080448572706bd1f92f59b7f900007fffe88bfc10f2bf201c6b6f10007fffc5a18ac0,
  0x803970fba8802aa3]

@[expose] def state40 : ℕ := chunks [
  0xf23ccfc8b1bd6916228500007edec851e16b1a20586b665e80007e3d63de7877c847e5b0e92f0000,
  0x7a8c8a9f11aafcbf800081e67727593309cb8ce0d9b200007fe32fe2c285c142bb9b956f80007f84,
  0x9dcca1f579ef00007ffac66c1ede7b6fd49ab54ee0007ffd75605c7cd31a4d08d472600080070a4c,
  0x02c920dde000800af76dc6600c45cd4f9a8ee0007fedd0542db43aef57170d39000081dadf8e8006,
  0xa78d40008001614b03d0f7a203b0cf92a00080025a98d92e2d64f2b53557000080072e111d35152f,
  0xe00080009f514abe42d6722422d360008000d9f73b2f1069c9c579f8c000800251048574fdbc8dff,
  0x8000b0bd924ad2a2548a6d7be0008001cd14637f120552978b0bc000800077ae78b030e700a35ae6,
  0x4accaee5ab5f29e093e900007fef7c9d9a3d73c30407c8c440007f1a622564bbc75d809257cd0000,
  0xc5abfea29f2bae64a00081e73ef340bc6920b4b8cb6880008008b477582f637f75384139c00081ed,
  0x183973683032a0007ff43038c1decb1caf41804f00007ff2588ce89e223b296e0e3500007ff6cbac,
  0x3f63335240008001647e5d21a52c5b2962ed600080075269ecfef2bb6cc8e54b0000800a8833ddef,
  0xdd799000800108f9c4071b4d3c6718dd2000800299f452679cd30488fc7f00008000e27744fb872a,
  0x60008001c730b42d65ccb0f90bc4000080009354de5c692080c6baf510008000e4151a47f2cd9cc8,
  0x7f3f12a3046c61df4231976d00007e5fdaba97be844bf5b14baf80008000ad3544a323ce365dfc43,
  0xbe48acd11dd3794d022000007f77c2c47600be51fd7b5903000090b5a2e3d7e386ccd16a439d0000,
  0x4b4fec1ff5d70025e0007ffdb7544b959e9aef53b532c0007ffb13e7b50c86d0129623d180008019,
  0xfc456ede0c5d80007fe58e9bd02cc62fc33e2f4500008002827d2eac4d973960c17cc0008003cd69,
  0x0877f5daa0007fe140886cfa493780c7ecad40007ff91daa43bbbf69709cb63c80007fecf6b95d8c,
  0xa16b70007ffe1422c7d3d09be42045be600080054276aa7d38bdddb3aa5880007ffeb094a0d6191d,
  0xb0008000beb206f45ace1b3f0aaec0008001700537721b88b7cdb77e80007ffea382b38999a788fc,
  0x80018700bb02a0c803be5c39800080007c538cf5e847864d7999f0008000bf1a4405491d7655f243,
  0xcfc4757c8f889706c1d2c000800be84dcb702a9ed3d02c84a0008000abeb8aa1ddb9cb2534895000,
  0xb5b26b5dbf8c118da0008002e5cdc62d85e6b97a7e15400080067be6d907e1f42c1aca6500008005,
  0x6139579bceaec0007fdbbb56e7fe92c385bb7ce640007fe4ab9ef87162fbd305be9680007ffcba9b,
  0x9034eb73000080058d73c7ca2c74f734232fc0007ffee2514e9ccb187006360e80007fe713747b59,
  0xf2172000800181754f6c5f2b59803cf6f0007ffe631fbd87e7b46f5d52f6f0007ffd99c2ae41b1e0,
  0x000080008fc2fc69d6afafe02accc0008000efeb36c677687abdba8e20008000ceb804832c718693,
  0x7f2d49a18a96d449020b271b00008000a8fd8bb08921bc69abf820008001813e2d897b032c92a1a9,
  0x2fd1098d56093269d2d000008716282c25c79bbe0d616b9a00007f5c9e3222a5dd9d94a5e4260000,
  0x82e8fc4c63e8c93380007edf44d2de8e4c27a177a61f00007e3ebd2584cfa852fdc675d680008948,
  0x3384d1b95219700081df454526d14aeb959e534f80007fe7d7843620f6dcd3f86e4bc0007f0bb41d,
  0xae7d90ec80007ff88ef1b98c19bd439b04d7a0007ff605c8550f3c6211c5d5e240008001cfb5dc41,
  0x2196e000800c27049db9850bf3451c52c0007ffb9cb2fb4b75295b6001ff400081f2793b87262ed8,
  0xe00080006f8fddd5bedee9cf1ff310008000d87bccfdc0c2261df1e560008007d1f49c8e59185601,
  0x8000c7ba926269ce4762071440008000f45b720b6cdd60d3234aa0008002763599d996c67748fca7,
  0xba50c57b14911a786871b0008001e467257240c7580d2f9cf000800081eade65b0b54d0428cf9000,
  0x573ac93579f249cc00007feb0f2cc676515ebe2c4e5180007f954766522459c05a6d160b80008000,
  0x994f4a0af2f5000081d91106f5649f70e47d516080008004192950a17d33d52e2311c00081e4ac2d,
  0xdb35b1aa00007ff2cbc5ebb43bef257abae0c0007feb5b6020761f77522b4c56c0007fef3cb7b028,
  0x0612f0008001c71e8deee5365697812b4000800867cb4c0882af1c93fef08000800d6382266da665,
  0x40008000e3dfe0978494341ba1ec90008002500b00b760b99f2af3c700008000db1de5af59bd8e1d,
  0x8001dd680c6ff4265fa751df80008000824c4dd83b9d6fdaabbd60008000cf160b98a5c620a6be62,
  0x4d314387737bedd058bd00007e6068176fce9d350f97812500008000b7ef5265ca2ec72707c3c000,
  0x735b4b9c3c0397a3000080f14dbaba29fe314edae28b000083df95d5967c0164e5fac84b80007f3f,
  0x36dc93abd87780008019f6a20d233f241792fa27c0007f786fc35ee9f55649c1add2800090b695ea,
  0x1fcd161670007fffe95d9d1027da2f3705e810007fffffd618b4c5938ef864405000800115801450,
  0x25e680007febeefaa7a0c9904a922e2300007fe222cd2ab11b79c5bac55900007fffbdb0389abc3d,
  0x00007ffeffcf67ccf603f3f9e67190007fe7735bc05771d127ed1b6400008003c1da4da4a8763a4c,
  0x7ffe25b6984ca63a6036943230007ffd45b5509054e0d970bd7a600080056ef64b253d4506da6e71,
  0xd7e667734485a12da74f40008000cc737db00e86b2199eefc00080018365d8e5f38b5f4794141000,
  0xac9ec2d2a6c0a80fa000800193507a242ba4e95ba7bb4000800083c133594e5f85542a4e10008000,
  0x6a7ca2cbb61fe0008003ad885f94d839a4d8cc4720008006ba90c515eacd2af05245e0008000b0f9,
  0x016301e840007ff5fddcddcaecf80982436cc0008000d3f46cbcaaf943cc86e2e0008002eda5cc19,
  0xc3f560007fe663fdd5c6423772dbba0a80007fd86e31f8fec9937d44efae00007fe1005f56ca7144,
  0x20007ffda4359c07de32b06747cae00080062217ed8b9cf9a09004b160008000673e7c541c3100c7,
  0x8000be28d07405e90fe0ff24d0008001604aad7718fcedb4595820007ffe4e8cd35191f187c3006d,
  0x8bb57e3dc4589eae751300008000884f16c01e97d0911735b0008000e717121e643681c807a62000,
  0x2a7cea9b80de3c1f00007f2d90b0217325bbc5ef553f00008000ae1092147871c0f9060d10008001,
  0xd4701ab187a6000081f3262f713adbde6cbbfa77000080f469344b25507a12efd35480007f5cbc0f,
  0xac5b81cc00008059b3cf15759e760721d44a0000894542ab35a276ae63b31c840000871373a03332,
  0xa40b80008002f4168164ab1336f8bf6860007ef91aefb4afcaac13d750c80000802f22f59b110664,
  0xe0008000f8686bb84b52b0e26e0080007fff63d923ed0a65deb75c2210007fc5f5503d5358f585ba,
  0x8001b2d1e9b7d46dac4e0e4020007fc5ba95a281dbfd1fae9acb40008000f5c103627b99d262a62f,
  0xd158cf3b4d25f8e4f2c220007fff04da23e1c24784d4d3e320007ffe958bb261a13bc1e7d1fb0000,
  0x42078d121010783320007fffaf92cd6ca37bc1f539dfd0007fffe7b06be531f64a11a96368007fff,
  0x24b9df28feeca0007fffef377d694f3ff42b1e46d0007fffe70a48cdcf1f0f0457f3d8007fffe11d,
  0xe5ddc383e0007ef71bb502be874d878d337900007fffe811065ad9a1a4f148a7e0007fffc26484c4,
  0x77a000007fff24f622847dd32eaf3557b0007fc530df3c567609e94ef60080008001f373507b79fc,
  0x40008002653558e8e7cc3c01b5ea80008001ebd543f5966728351b8760007fc692e9e4e6e61dd983,
  0x7ffef81eddfbc8c635a9934ce0007ffe86b07b79f3a0cf5fd58e80008001c52eba3799224ad5716d,
  0xad97ed937f984715a47dd0007fffe8fb9c1734e00bc9e86170007fffd1f435c04d20f070eea7c000,
  0x365bdb1b511b300c50007fffe216e84fdc20c56ce90980007fffdf45a90f58d339d8e739f0007fff,
  0x99f39773b0d080007fffe8751c9c852e8af945f210007fffc33fada02752ddd73b7890007fffed64,
  0x966a9f2780007eb7b1062456ab485652523f8000803801d60ea72dae9ac8ce3ec0008057e38143fb,
  0x350c40007f72e4ab17233cbd46f7e84800007eb7abcda651833bb9df5fa800007f72e6228bba7c3e,
  0x800080226e7bac1a017e1796684c0000802578525b4ac13ddb2c90bf4000804647d19b8839b41219,
  0x7fcbd24fc8f801c90cc6ad9480008002a5c6f231f43bdb3e9b6180008004dadf1024d9917a97bdba,
  0xcf45bd9b44cdbea033c880007ffdf8b39a4ad940260b4e8a20007fff987ec4d22b0d27213482c000,
  0xe1f0a23ad6ea11e300007ffe929f09c0edfb0392dcf9a0007fcb2cd42caa1deb95870c6700007ffe,
  0x0cf079ad43f330007fff9a589a0b32c24e73bd7ce0007fffb31558ce0dfd066f2e8b40007ffea29e,
  0x2f4f9791be007ffff9d9b877c49851cdbede10007fffe1cf9e0092a70b9a274b40007fffbf5a7162,
  0x5752f0007ffff2ddf632483f2269dce888007ffffebc4e94e47a261d572930007ffffff96e76930a,
  0xc00080025f344d2d92a1c99f6d7ec000800440ddad47fc1f88acdb2140007ffffd0e9593b1e0d811,
  0x7fcb64f8fca04e326d9d3d7100007fff73dcf6ae1a62ccbf0983c0007fcb6ed7eb7759733204b413,
  0xee200c220c228de0fdb6a0007ffe36cc05f3c3bf6598bf0f10007ffe9c81452d82e51a1231402000,
  0x4bdb1ce9a294461d80007fffb52ec28cb17645cdb771f0007ffeab1c145ee5aae434eae250007ffe,
  0x7df6c9a6ddd230007fffdf15077dbdb381ec5508e0007fffbf449d3e227c4052d6fbe0007fff996a,
  0x2f35ff1c18007ffffe5e5ae9da3760886c13a8007ffffeec3ce78cd0af78fa84a0007ffff847f7c6,
  0xabf16000801aaf1f2f4a4e4fa81ee59680007ffffd18ebecbf5d16649f362c007ffff2ecadd68ca4,
  0x0000801a74b744ca03caf0bf3fb3c0007f45816d74ea1c0ba9ad772480008006d259c161277052fe,
  0x801779ea53ead9cbbb66f1de8000801a4b50f85e968c5e799ae400007f452d1ce222808028627896,
  0x0a421c0cd355ebf50f3f4000802463d1148ce25d72c5b6f400008017cd7c410868a4d28089890000,
  0x1e6ad853b3ced7dac00080026dbdb4e9ebfd6b9eb63fe000800471402df5db39dcac23920000801f,
  0xbcc620187ed230007ffe98441315b00efc0200b8e0007fff9c3f4437ae371201a3d960007fd04d92,
  0xfb723ae8e0007fff22cfb7c8bb15ec22166dd0007fcfc60f7b0d272fea4e6cf400007fff391ccfda,
  0x4ef710007fffaca2a128545de734a54e80007fffa3f17cf75df46f6004ea40007ffec5b2d7038778,
  0xe8007ffff7414572d0459416871468007fffde72dec4eb63248ffaf1d0007fffcb84d34a09b43d5f,
  0x7fffedb51414c0397af42a39e0007ffffcd2077d77343967bbf7e8007ffffcc64abe1ea20e4e0c9a,
  0x154d41b20da227d7ad5dc0008003b6cf388ca89771fd5b1f00007ffffa8c0da4053770c61f0e1800,
  0xc95c5fe7c2c089bc00007fff77c804b400cc46e28ac3f0007fcfe71af0b6a814d61d683980008002,
  0x2eb72459adac00007ffef8be50cc2a769cf963f1a0007fff320580a129a2950e1b88d0007fd00e09,
  0x0d60511a90007fffa3d7284a8acf40ebb5f5e0007ffeca3312f8931844b8b94560007fff6c900cb2,
  0x5e8890007fffdc1892492c8da61b2508f0007fffcba0d3e96ca9b919303ab0007fffac01bc4363e0,
  0x00007ffffc4b5eb6c7a68f40110270007ffffb4e180fc1f1b556be1808007ffff5ceb1c2869545fd,
  0x801bb97ce30d3f49fbba35fd00007ffffaa162b68e839957224ec8007fffedddbb51774d5bee9817,
  0x4deae30737d9252037b8e0007f454b500a6d75f474c20fac00008008d48e7674cfc8274c81e2c000,
  0xa522eed61661b821000080012e0fc46f8a7b288aa2eba0007f450a22c5586f81441e43d280008001,
  0x324fd5a89d9020008013738f477007e7771da2a5c0008014672e5cd4c95ff0f888b9c0008017afc3,
  0x6763a40d400080003ad0ba51626b10a57ac5700080019bb754244fb89c6bc59db0008001e42ff1b9,
  0x22c008007ffffac6a667ec71822ebcd670007ffd86c8f23770314af66faf0000800020269b56084e,
  0xf0007ffd7fb6b7dae0f5e7764a7c20007ffff5db8894ccea606780f828007fffee9caf8f9142ff3b,
  0x7ffffb3b4993b758904a1ee378007fffeff334fe2ce0070f614e80007ffff481d9a246a197988372,
  0xfe533e964bfbc829b87680007ffffd5e6679b406f5599abf60007ffffbcb7c0461a6b367d2df8800,
  0x90ff33d199e8384e94007fffffea3aad50876d9fe6bf84007fffff92ad8a596996828db544007fff,
  0x475e34b728e7e0007fffffbadc366889ff24c66a64007fffff126c89c721f3c54c0208007fffffdc,
  0xc3682ffdf0007ffd816d065bd74829bd5655000080001b7f336c815369d27c191000800031036958,
  0xe6b8d0007ffff550d37ad81e5cec06d988007ffd8382c751e8d28c6b777c00007ffff8df06305dd1,
  0xb0007ffff02d92e1e3cf619772e668007ffff8946b06e2f44f58c99118007ffff3b5b7834b410e89,
  0x7ffffd5ff3bf32a2a7e1de808c007ffffbc33ec312a7ac31af7438007ffffb38ef19abf82b9aa48b,
  0xffd6661b1da7bb3297133c007fffff7f58f3621c03881926dc007ffffe33e52719383bf347e24400,
  0xfe4a8e982387c41dc0007fffff1497a0dda42486bcd84c007fffffd576ba8e2938b57eec34007fff,
  0x801cd05da21a8000800076c1c5da20492a7b28d88000800171d530a9cd2dbe8422f8c0007fffffbb,
  0xde66004dac007ff644e2f9c81038c76f85c5a000800004951d9fa5f3c97eeab770007ff6483f9e81,
  0x07ffd00080010e7a869a43f1596e8c68900080013b9cd6a769ba5caf1f8c9000800002f09023f97a,
  0x8000e334da07bfd2c22cbd7740008000f76ba369849e45a9]

@[expose] def state48 : ℕ := chunks [
  0x35be1fb47368d32e481e30008001786fb3a31e9c1e8fad34c0008001bab6e25088dc48ef712ee000,
  0x183a37a83ac5208b90007ffdbcbade02fac06d11198f400080001d8bae351449fbfa5fa970008000,
  0xd16663e3882de0007ffff78ba8c1118ac7229c8340007ffff1c37d245b0ec968b0fb70007ffffb3c,
  0xcfb34cee80007ffff1f83a5820950b9dee6fa8007ffff5af7b326e37aa6f38ad80007ffdb6567c63,
  0x867dd0007ffffda5d2cb0cde163cecf10c007ffffc7150c638a40833839d9c007ffffbe1c2a82742,
  0x0a007ffffff07939aedff43ec9feb4007fffffa019c2238ab16718be8c007ffffe8b081c69d5efb7,
  0x7fffffbb51f54f2d0f02d2fa84007fffff1c8af4a6aff80c01255c007fffffde35de6497b0c23dcf,
  0xb7d85330767a65cf10d420008000194bc394226dc21c289c100080002ccbc94f84323981e53fd000,
  0xf9ee5e6eea25de9188007ffdb9c7cfdefe95f24f9050c0007ffff97fbe854e8fbf80a81738007ffd,
  0x0eafd6d34168e0007ffffa0b8ddda43db641d3ba90007ffff6704ef440fc6f30664618007ffff669,
  0xd434ef4af0007ffffc6a58f3f25491d69de6a0007ffffbdf3fa96b206cc85bc230007ffff22cf4cc,
  0x7fd772007fffff8e9adc8aac82fd706432007ffffe6ebfec76d948b2a5a118007ffffda783404794,
  0xd0007fffff1e85303f504cc86bc728007fffffd7a96f75a7ab4e6fe954007fffffde36d9b2bda541,
  0x80006cb39bd1b5b8779d8d79600080015257b4b9c39cb6bde1f8a0007fffffbc5a643515d804cd38,
  0x1891ebbf03611cb4a394a000800002d6ff711663908eb0c90c007ff71b9cee6220e6b13e876e4000,
  0x3d20357cf8ff300e2000800120e2a5d607b217de7d7780008000015a43aaea99211ff7e550007ff7,
  0x2d26272c057e000080000ba42c4e1e42526dea9328008000e1fdf99381d6363a06f1e0008000f783,
  0x5390d1e89800800012e09129c2b237ce03637000800015c9438590af45c6ecc220008000b5c220b5,
  0x44a92c007fffe14ff15b2f169f90d0ff0000800001d3327785d6d3909c801c0080000230f9c2313f,
  0x80008000029471d8884aca538673e8008000085149e6570efd6c93e2a8007fffffa9e629b7a0a958,
  0x80000256429241a221100310c8007fffff61a25219d6882fce4f6c007fffe1045dada14fa900ff22,
  0x004f8277826413372bfc6c0080000126b2a3fbc3b91a25b58c00800000d37945c3819f6c127cd800,
  0xfe67c7ed058d4ddebc00800000264178671aaee7fb31da00800000738447c41667c41f91ea008000,
  0xaf4246cbe36a2a007fffffed76f8fecdacb52db6ea0080000013cc22d03a305b63c4e40080000059,
  0x4f1d54ee0000800001991dd7cdfde11959d1d800800001b7f3f70a9b40b3af8a00007ffffff912e1,
  0x261fb0007fffe12449e6e008ae01c1eda0007fffff92cd52b9698c4f574396007fffe10ea4b97902,
  0x5c00800002bc11f22d9f1782e8f8b80080000898c4ebd3acd09b4dbf00007fffff661b1a7dff1b04,
  0x800001281590ad084319de8a1000800000d2f72bd33ff2ef7668080080000258cc68047b29a8eae6,
  0x0025937ec98ef9e9fd217c0080000072985b002eabc625079000800000506e81cf63a09f18910c00,
  0x8731beceaa2669b34800800000134c1224f382054653640080000058a8a929fd7c3a1dfa50008000,
  0x800357ccd74c7000800010f11ae7c1265aa7e70a20007ffffff91c04d2d851de71b6a6007fffffed,
  0xa8c5a7ce80008000001a5aa6670d58d0146b5e007fff891cc0641f1e1ebc49fb6000800005ae8878,
  0x237bf80080000f1610a0ee4592862f1520008000000dfb9dcf050e8bb55be8007fff890415422708,
  0x88008000007ca30a441c491b4961c00080000bb94a8579200e0276d7a00080000cfc7242f2799bc0,
  0x800014e04b27fa591984bd0250008000ab881d1e3f3165d1a2f28000800000c939bc7148ff15f0f7,
  0x024255ebd9433fd9ddd338008000033438432b16b6383699d400800011e22e47aa1b984aa250a000,
  0xfd00b98a77357fd698007fffffcd8b18ea8d26217b51c6007fffe430a31b4e6de66bae5098008000,
  0x2aba887b06d286007fffe3f1fa092a4dc4e4354630008000003801fb4ee946a78bf8d4007fffffc8,
  0xbd120e575c007fffffe00fdad22b3173f550d4007fffff7faae73c0d241c1d6df8007fffffd97965,
  0x8dd934007ffffff8defdaf23b26d0f8279007fffffe7f5c5570649547d5274007fffffe5971749a0,
  0xf40080000001eab6abba36003f029d0080000006fb447760aadd0d8ef90080000000cb2b12925bc7,
  0x800002cab4fe6be1820735aec4007ffffffde9a391c54be1c6abab007ffffff6aa1386706caa2c68,
  0xffb82a43f4ed173ea3e474007fffe3f4fd88d15d8df2160810008000021029a9321ceaf580724400,
  0x8c0777d966ee5ade2e007fffffe1f9aae888dcd170fe18007fffe418d54e4df3139cc66388007fff,
  0x61b151acd68768007fffff81d8a9ddcae27a604efc008000005805884da404f6ede6760080000004,
  0xc2f6486be6007fffffe843b014e969d5cabe12007fffffe5b743fddbd975e217a2007fffffdfb04d,
  0x8f8f0600800000061a742e36d2b9dfc73c007fffffffe5fa73948bae9e2ddc807ffffff767e409e6,
  0x20007ffffffdf4f1af435741affc3e007ffffff6bec1e4d0ec3f98bce800800000019aff12d16361,
  0x7fff93e9096348640d840f19b00080000528b8ce16b5770c56ef8800800010018da5106b53bf86a4,
  0x003908c16ead28491797fc007fff93c2138fd9f863ec634050008000004c488c8a5285528896b000,
  0x8348404956581a15c80080000bc4dc6c5e7572b2972cc00080000db78b2fcaaaf61a4ff050008000,
  0x1804b28d78f8620080000079ea169a11c6f6f341c8008000008f10aef938a6cc0b38140080000abd,
  0x14b85ab88c007fffffed38894b2f4966746e62008000804c5b66ddb577f0ef8e60007ffffff7261c,
  0xbf6e1000800001e01722530a62d128259c00800000e3f0f692d595132b545800800000802b2a7e6c,
  0xa800800007c266d2ed1e498f533d00008000000a4b594ea03727f55c84007ffffd6da8b6a22ba0f2,
  0x800000961fbaa98ea7304254ac007ffffd8adab6588bf2d0ee8f0c0080000379c441af8487e5ae39,
  0x0127e6e45ca1d8a120674800800000ebded0cc4734254e8a3c00800002a5e436149dd1ffc1bd5800,
  0x70d57702d477293fc60080000081aeff7fdbb1014ceb5c008000005fcedc88b7b0dd8b4c30008000,
  0x8db7d27bc4e9ab008000001a7ec4c667525a49bd2a008000005ba95e0af8deab037c44008000002e,
  0xb6d4c9fad800800000e0a90730c60f7503c14c00800000023e57688a36139149330080000002edf4,
  0xcfecac0080000008006db1803a3520442a007ffffd681abc1a6337f2a8c5f800800001de20f260dd,
  0xb800800007d062f934a0d64cd232b00080000092a1493f10de30b65dc4007ffffd7f1e47cba31143,
  0x800000eb4820a613f9f6c8ffb000800002a5a0ce3aa53189cfb4d800800003825bac12b77d6b2500,
  0x0081a52264e2084c6d8ce40080000060c6bdee5ebffc2165e40080000129dcc9af79111fe7865800,
  0x5fe029bb9f61c99830008000005b578e3faec31fb0a060008000002e602d2a4efe995a3378008000,
  0x0a6014cd80cb14008000000239d39494dac85f8ebd0080000002e295a4484002c97139008000001a,
  0x7c8a16d5e0007ffff9eb7d8abdafccf9d2c3480080000045399fae3ec126a95568008000003c8186,
  0x05bdbc00800000968b352f350e7327fc08007ffff9eba84d01aa61e171f4c0008000009719e3367f,
  0xce00800000a69c0414d56242715d4c00800000b68fef96d1eeac613fe800800000c1f6ab5752527a,
  0x7fffffe83d26f3c37e64e233f4007ffffff96ea82a7d1038d08aa4008000001522a9bc8da13e058a,
  0x0008e0020001bca0ea3d34008000809bca25043a77d5f15bc00080000029a3aa18201752134ad400,
  0x5b2786c500b6b4f32c007fffff553718a8db38b036f22000800000622ffef891e3ecc77a4a008000,
  0xe8658a332755a0008000000b97147840ee3103796c007ffffe513d966970aea6503690007fffffe2,
  0xc428936eee007ffffe57f0a2b51e083b3af494008000027aac3a7b4d566ea622a000800006f22bee,
  0x7c15b400800000ccc9204acda981ef7f78008000026133d6ced91489921fb80080000018e473d88d,
  0x1a00800000699c8efa7ff35e3fbedc008000005637098fcd7b6c4b7d10008000010e71c1a5c95e9a,
  0x800000117d278ee987a87291e800800000481dc1a7757d615c82ee008000002256095a3bc581bb71,
  0xff4eba962885b720ec8e24007ffffffd99d002eac1f8c505bc007ffffffc09ae29e97f9f0ddfb400,
  0x5a1c3e8f6e37615348007ffffe4dbd13cac1e8900dc178007fffffdf1cdae3ab0a96801000007fff,
  0xec8c7ce9e31c20008000001593fb7fd9b5126851f8007ffffe50fb50fe98339d0fb7cc008000000a,
  0x68d5473d300080000261d09b830ba7b65e37f8008000027dc4e6bcb33dca8908e800800006f6d53c,
  0x63f0a00080000056a3d57e8c8eedb276e8008000010f4839b74b6a56bc685800800000cce1e75008,
  0x1c0080000047e6b3e14d5503a41a8c008000002267745cb42bd8a006640080000069cf14881a0cff,
  0x7ffffffd97c871973045821613007ffffffc050901f2aa6c2f304f008000001167076bd43d01013f,
  0xfaee6fe91f7aa9746bcd18008000003752972503e4591bb214008000003d96454e10e6ebfe2ce400,
  0x7c36b329ed914ea100007ffffaf334279780a162d95958008000005955312edc0a9d530434007fff,
  0x11b665a311eabc0080000094ee978514857baee4d400800000a331182b9bd0d2297348008000005b,
  0x1022caaed18080000005bfe2794bb2841be4d400800000070a451f9ffebdc1869a00800000877aa1,
  0x9722c0007ffffff55f6274096dec0e5838007ffffffa99b36f44430f5c70f400800000008ddddda9,
  0x54007fffffe7ac387c567b0da65bd6007fffff8c6d9d9b283af532a0480080005583054097b6b0b3,
  0x7fffff3dfa6ab30b278fb7e2a800800000a25e3961a869be1035e4008000003a50341dc6aff904f1,
  0x01ab7d53a4fcbdce61fa34008000034529b08b1f5a19575810007ffffff0533fdb917a05ca8b3a00,
  0x92ff2074722eb913d0008000007be6d37d4dd13883292a007fffff6ab8a3478cc5709933cc008000,
  0x64af53699d18b000800000972ccb59c99e968fe6ec008000005f1b7269e32b01ad0154008000014e,
  0x6f24a4b5f0008000000c5bb69fa50d2b4cc750008000002e40aaf99f78ab9f29240080000023e835,
  0x2a8413007ffffff3c3014932f2e56a0d4000800000027fe985a8fe857beb2f00800000164345efa1,
  0x1400800000a680ed31dfbacf6902200080000042942972f6febf17cd5c007ffffff8f4953852e839,
  0x7fffff616fbc8c10f81f3b8a08007ffffff04afcd2e10c0683a128007fffff3ee0775c36daf9a1d4,
  0x01aa2fc7e05f6aaf7e03900080000342936ecc0b586b1fb72800800000791e2d43bd338f158bf400,
  0xce7238f54639bd064c008000005f3aa017db829778ea28008000014efd1e3915c404174b0c008000,
  0xddc6feffadf33a008000002e296e689f5282666bf4008000002439d39b84fc42a7ce800080000097,
  0x682bf9f9fc0080000002852d989f29e91b7d1c00800000164d7dae9826c687ac02008000000c5033,
  0xc0b56f007fffffc3666e2ba83bc056d134007ffffff8f1278b6a6161d7a036007ffffff3baa734f1,
  0x080080000057272ddcd1b1a6361fac00800000265ef67ec5a20fa11118007ffffffb0a7ff20aa859,
  0x7ffffff9dc5e8ec2c9a2ec8b68008000005421abacf305721adb9400800000211918ba999a26bb6b,
  0xffff82543a28ab1e97e82a8080000002ac02ee7f4acf0c18a20080000003e6ac793b2f3746ddc000,
  0x62c9d24559829873bf00800000083bac4cd78a2179795c008000000169c187184aa5f0fb66007fff,
  0x897aeaa76eaa500080000019060ad8699d9b0b80fc007fffffef3d0281fd267dcf6678007ffffff6,
  0x8c233b47920080000006718311c0ba6fd9cb900080000022f76ba27bf95c987a2000800055b79017,
  0x32999a0080000009096993a9e911924de4007fffffc13c361f1aa47723bcc4007fffffd9c1006d9c,
  0xdc007fffffaa1e1c61acb576665544007fffffb43f2067bc349962fcc8007fffffe914aed7e53753,
  0x7fffffe11d0f85aba92024aeca007fffffd89063cae441f7ba6c60008000000d1e63da3ec7cc1c52,
  0xfffd5118d415131d5a3cf7007ffffff50e684b774e3e19782c007fffffed131b26755a219427c600,
  0x3c611fb450adc75977807ffffffd1580c7368d31e5e64d007ffffffcf591b171b5c25afee1007fff,
  0xd6f356d83a66c70080000000e83acbf408d11c8afc807fffffff2678a7d4692b688095007fffffff,
  0x9d09e4133a007fffffbf23ae47e48ddbb249b0007fffffd592b6a9372236098dc600800000004102,
  0x40cf60008000000e040a38be86156f3dc2007fffffe8e2413cd94fe8203d8400800000081d3d0dc6,
  0x44007fffffab1cf4dda97c5da2ed70007fffffb5d715239867788a4b74007fffffd8650b6714ac2e,
  0x7ffffff50401beac9d9c07c52a007fffffed1a48c0668691f4720a007fffffe1339f40354cd073b6,
  0xfffd20383b4112bcf5c486007ffffffd0f02598b922c515070007ffffffd4d30dbcdc29a5cb78800,
  0xea33f311511e0aeed5807fffffff1fdea68f35297b15dd007fffffff2cc2981bac7b362fc8807fff,
  0x6640535d66a6c000800000175bcf3a7dd557d7ec8c008000000041c7aa0db9760201c78080000000,
  0x3e640a5f9c007fffffbeef66d7926a5ec0e9a4007fffff89b751a368d76b858d0c0080000009e78f,
  0x800acb008000000f553ad6948004ae4cd0007fffffbe41f5247309f2108d70007fffff8855d54f37,
  0x1f00800000004098c957178f6f8ae48080000007029489d2ead47e38e90080000006c0c6bf253bbf,
  0x7fffffffe4193dcec81ff4bd63807ffffffffaa42550881e956e5000800000009c3ec874dc5abbf3,
  0xfffa2015ab9269081d7cf0007ffffffce57113af25cee2342a00800000002db16e6874a9bbbc2c00,
  0xc455bf8d5018ebf52c00800000024b80939537b81d741e0080002ac0205be56279f9b55aa0007fff,
  0xd341f93f0bfa1e007fffffdba817c7cbd4a440e730007fffffd6af5da6ec4d07711374007fffffe6,
  0x6e7547788e008000009e05a7ed3381e54f11f8007fffffbb5a489b4c3d09de0608007fffffe18365,
  0xbdbbde007fffffb78793c012bf5d697cee007ffffff0ba1a64373f5b259892007fffffd74e98a25e,
  0x16008000001c9875acc2bcbf7a115e007ffffff95ca235ba1552f34f400080000036263c1db0a85c,
  0x7fffffff01d8b55afecedfead80080000009a98bca9f96736043220080000008700a7282e8ad1440,
  0xffff35e4f87d5084a4415b00800000000f2d4a39f7befbd9ba8080000008578f2b82f5c1d6b3a800,
  0x6c469070e5017a8f18007fffffd430d7b017ca78f0b932007ffffffefbfd6fe8901388c446007fff,
  0xb6d8e07a1f35b2007fffffbb006577a301f44ba4fc007fffffe05b778c831100cf97c4007fffffda,
  0x7f689ea58a008000009f0c03a229ebdb8aeb38007fffffb6fae989c4ea2dbe5860007ffffff06e64,
  0xab7fd2007ffffff96b8e4f0b90a9430a58008000003652c39016ae2ff1fc04007fffffd7fd35f71a,
  0xa40080000009bec9a0acead3e9614400800000087794fa57ce218e0d2c008000001ca5a775f171fb,
  0x800000000913368a7f99ab58f2408000000848b27bbbf19c90377e007fffffff0a6cfd683f03c937,
  0xffffb51123171edc02d624807ffffffefc0229663d38fe00c2007fffffff36211b6e36549a385900,
  0xdf63acfdd2a06e5a42007fffffa67d8e29785e9595bae0008000000c6a59c393003c435f72007fff,
  0xd446fb674d010c007fffffa4d6ba08ffd3bff82e44007fffffa8b17012f1d4ff08ee0c007fffffa3,
  0x16d65264bf8080000001e8bd25c23faddc05ce00800000011fbe8ade9ad9ebb448008000000be941,
  0x059b8f007fffffff905bc0f081fefad00f808000000021fbef159a5e08e4700080000000070e6dd5,
  0xfb007ffffffaa3daba16b5e7e92a14008000000432479f177977ee618a008000000108a2609878df,
  0x80002ad683a2c0f3fa3af238f00080000009d66b27c2b352c7168c007ffffff65ce714ae000b553d]

@[expose] def stateBits (i : ℕ) : ℕ :=
  let s := match i / 8 with
    | 0 => state0
    | 1 => state8
    | 2 => state16
    | 3 => state24
    | 4 => state32
    | 5 => state40
    | 6 => state48
    | _ => 0
  let a := i / 8 * 8
  s >>> (56 * (i * (i + 1) - a * (a + 1)))

@[expose] def powerNum (k : ℕ) : Table := fun i j =>
  let d := SignedChain.dCoeff k i j
  match k with
  | 0 => aNum i j + cNum i j / 4 - d
  | 1 => (bNum i j - d) / 4
  | 2 => cNum i j / 16 - d / 12
  | 9 => if i = 0 ∧ j = 0 then -(1686218391423563 * row13Den / 200000000000000000) else 0
  | _ => -d / 12

@[expose] def bias : ℕ := 2 ^ 111

@[expose] def triangle (bits : ℕ → ℕ) (i j : ℕ) : ℕ :=
  (bits (max i j) >>> (112 * min i j)) &&& (2 ^ 112 - 1)

@[expose] def mixNum (c i j : ℕ) : ℤ :=
  if c = 0 then 0 else if c < 11 then powerNum (c - 1) i j else
    let k := c - 11
    powerNum k i j - row13TCoeff k i j / (if k = 0 then 6 else 12)

@[expose] def code (rows : ℕ → ℕ) (i j : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight (rows i) (Nat.mul 5 j)) 31

/- Each tree pattern is stored in row order with five bits per block. The theorem
`geometry` checks every field against the word construction. -/
private def codes2Row0 : ℕ := chunks [
  0x3154450d8a5294a525294210739cc6314a52108318c4a5294a525294210739cc6314a52108318c4b,
  0x000e0018002814450c00000000000000000000000000000000000539460f7294d4a0e62914a1a507,
  0x000000000000000000000000000c000000000140000000000a02507300a020c00000000000048008,
  0x18000000000000000000000000250701805200000000000000000000000000000000005000000000,
  0x000000000a0000000000000000000000000000000000a00000000000000000000000000000000000,
  0x48008000e00180028080000000000000000000000000000000000030000000000000000000000000,
  0x00000000000000000000000000008000000000000000000000000000000000140000000000000000,
  0x010000000000000000000000000009400e0314000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x0000048008000e001805000000000000000000000000000000000002000000000000000000000000,
  0x00000000000000000000000000000500000000000000000000000000000000000000000000000000,
  0x000a000000000000000000000000000240801cc00000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x000000000048008000e0300000000000000000000000000000000000140000000000000000000000,
  0x00000000000000000000000000000030000000000000000000000000000000000000000000000000,
  0x00006000000000000000000000000000000481070000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x0000000000000004800801c00000000000000000000000000000000000c000000000000000000000,
  0x00000000000000000000000000000001c00000000000000000000000000000000000000000000000,
  0x00000380000000000000000000000000000000094000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000481000000000000000000000000000000000000700000000000000000000,
  0x00000000000000000000000000000000100000000000000000000000000000000000000000000000,
  0x00000020000000000000000000000000000000000240000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000090000000000000000000000000000000000040000000000000000000,
  0x00000000000000000000000000000000009000000000000000000000000000000000000000000000,
  0x00000001200000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000002400000000000000000,
  0x00000000000000000000000000000000000500000000000000000000000000000000000000000000,
  0x000000000a0000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000140000000000000000,
  0x00000000000000000000000000000000000028000000000000000000000000000000000000000000,
  0x00000000005000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x0000000000000000000000000000000000000000000000000000000000000000a000000000000000,
  0x0000000000000090010001c00300050008a50c400000000000000000000000000000000000000000,
  0x000000000050c0000000001404a0e628004000000000050c00000000000000000000000000000000,
  0x4a0e6000a00000000000200000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000048008000e00180028004180000000000000,
  0x00000000000000000000000000000000000001430000000000000000000000000000000000a00000,
  0x00000000000008000000000000000000000000000000000140000000000000000000000000000000,
  0x00128380060000000000014000000000000000000000000000000000000000000000000000000000,
  0x0000000000000000000000000000000000000000000000000048008000e001800290000000000000,
  0x00000000000000000000000000000000000000002000000000000000000000000000000000000000,
  0x00000000000000500000000000000000000000000000000000000000000000000000000000000000,
  0x000004a0003800000000000c00000000000000000000000000000000000000000000000000000000,
  0x000000000000000000000000000000000000000000000000000000048008000e0018a00000000000,
  0x00000000000000000000000000000000000000000140000000000000000000000000000000000000,
  0x00000000000000030000000000000000000000000000000000000000000000000000000000000000,
  0x00000001200200000000000070000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000048008000e60000000000,
  0x0000000000000000000000000000000000000000000c000000000000000000000000000000000000,
  0x00000000000000001c00000000000000000000000000000000000000000000000000000000000000,
  0x00000000000012000000000004000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000480083800000000,
  0x00000000000000000000000000000000000000000000700000000000000000000000000000000000,
  0x00000000000000000100000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000240000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000004a00000000,
  0x00000000000000000000000000000000000000000000040000000000000000000000000000000000,
  0x00000000000000000009000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000012000000,
  0x00000000000000000000000000000000000000000000002400000000000000000000000000000000,
  0x500000000000000000000000000000000000000000000000000000000000]

private def codes2Row52 : ℕ := chunks [
  0x0000000000000000000000000000000000000000000000000000000000000000000000000000000a,
  0x00000000000000000000000000000000000000000000000000001400000000000000000000000000,
  0x00000000000000000000000000280000000000000000000000000000000000000000000000000000,
  0x50000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x000000000000000000000000000000000000000000000000000000a0000000000000000000000000,
  0x000000240040007000c00154a20d8000000000000000000000000000000000000000000000000000,
  0x20c000000000000000000000000000000000000000000000000240040007000c00154a20c0000000,
  0x000000000000000000000000000000000000000000000500000000000000000090010001c0030005,
  0x00000000000000000000000000000000000000000000000000000005000000000000000000000000,
  0x00000000000000048008000e0018a400000000000000000000000000000000000000000000000000,
  0x00140000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000002400400073140000000000000000000000,
  0x00000000000000000000000090010730000000000000000000000000000000000000000000000000,
  0x02507000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000250000000000000000000000,
  0x00000000000000000000000000000002400000000000000000000000000000000000000000000000,
  0x0000a180000000000000000000000000000000000000000000000000000000000000000000000000,
  0x000000000000000000000000000000001200200038006000a4000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000a00000000000000000000,
  0x00000000000000000000000000000000140000000000000000000000000000000000000000000000,
  0x00000010000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000001200200038006280000000000000000000000000000,
  0x00000000000000048008000e60000000000000000000000000000000000028000000000000000000,
  0x00000000000000000000000000000000006000000000000000000000000000000000000000000000,
  0x00000000e000000000000000000000000000000000000000000000000000000000000000120020e0,
  0x000000000000000000000000000000000000000000000000004a0000000000000000000000000000,
  0x00000000000000000000000004800000000000000000000000000000000002000000000000000000,
  0x00000000000000000000000000000000000480000000000000000000000000000000000000000000,
  0x000000014d0000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000001400000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000140000000000000000,
  0x00000000000000000000000000000000000028000000000000000000000000000000000000000000,
  0x00000000007000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x0000000000000000000000000000000000000000000000000000000000000000f000000000000000,
  0x00000000000000000000000000000000000002000000000000000000000000000000000000000000,
  0x00000000000440000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000900000000000000,
  0x130000000000000000000000000000000000000000]

private def codes2Row (i : ℕ) : ℕ :=
  let s := match i / 52 with
    | 0 => codes2Row0
    | 1 => codes2Row52
    | _ => 0
  (s >>> (425 * (i % 52))) &&& (2 ^ 425 - 1)

private def codes3Row0 : ℕ := chunks [
  0x2108318c4a5294a525294210739cc6314a52108318c4a5294a525294210739cc6314a52108318c41,
  0x40007000c00154a20c000000000000000000000000000000000004a5294a525294210739cc6314a5,
  0x000000000000000000000000000c0000000000000240040007000c00154a20c00000000000002400,
  0x18000000000000000000000000000000000500000000000000000000000000000000005000000000,
  0x000000000a000000000000000001200200038006000a400000000000000000000000000000000000,
  0x00000000000000000140000000000000000000000000000000000030000000000000000000000000,
  0x0000000000000000000000000000800000000000000000240040007000c001480000000000000000,
  0x01000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000120020003800628000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000002000000000000000000000000,
  0x000000000000000000000000000005000000000000000000000240040007000c5000000000000000,
  0x000a0000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000001200200039800000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000140000000000000000000000,
  0x00000000000000000000000000000030000000000000000000000000240040007300000000000000,
  0x00006000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x000000000000000000000000000000000000000000120020e0000000000000000000000000000000,
  0x0000000000000000000000000000000000000000000000000000000000c000000000000000000000,
  0x00000000000000000000000000000001c0000000000000000000000000000240041c000000000000,
  0x00000380000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000128000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000700000000000000000000,
  0x00000000000000000000000000000000100000000000000000000000000000000025000000000000,
  0x00000020000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000480000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000040000000000000000000,
  0x00000000000000000000000000000000009000000000000000000000000000000000090000000000,
  0x00000001200000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000002400000000000000000,
  0x00000000000000000000000000000000000500000000000000000000000000000000000000000000,
  0x000000000a0000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000140000000000000000,
  0x00000000000000000000000000000000000028000000000000000000000000000000000000000000,
  0x00000000005000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x0000000000000000000000000000000000000000000000000000000000000000a000000000000000,
  0x00000000000000048008000e0018002814450c400000000000000000000000000000000000000000,
  0x38006000a020c00000000000048008000e0018002814450c00000000000000000000000000000000,
  0x00000000000000000000500000000000000000000000000000000000000000000000000012002000,
  0x0000000000000000000000000000000000000000000000000000000000000000a180000000000000,
  0x00000000000000000000000000000000000001430000000000000000000000000000000000a00000,
  0x02000380060148000000000000000048008000e00180028080000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000120,
  0x00000000000000000000000000000000000000000000000000000000000000000010000000000000,
  0x00000000000000000000000000000000000000002000000000000000000000000000000000000000,
  0x0012002000380c50000000000000000000048008000e001805000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000a00000000000,
  0x00000000000000000000000000000000000000000140000000000000000000000000000000000000,
  0x000000012002007300000000000000000000000048008000e0300000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000060000000000,
  0x0000000000000000000000000000000000000000000c000000000000000000000000000000000000,
  0x00000000000012041c0000000000000000000000000004800801c000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000003800000000,
  0x00000000000000000000000000000000000000000000700000000000000000000000000000000000,
  0x00000000000000002500000000000000000000000000000000481000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000200000000,
  0x00000000000000000000000000000000000000000000040000000000000000000000000000000000,
  0x00000000000000000009000000000000000000000000000000000090000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000012000000,
  0x00000000000000000000000000000000000000000000002400000000000000000000000000000000,
  0x500000000000000000000000000000000000000000000000000000000000]

private def codes3Row52 : ℕ := chunks [
  0x0000000000000000000000000000000000000000000000000000000000000000000000000000000a,
  0x00000000000000000000000000000000000000000000000000001400000000000000000000000000,
  0x00000000000000000000000000280000000000000000000000000000000000000000000000000000,
  0x50000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x000000000000000000000000000000000000000000000000000000a0000000000000000000000000,
  0x000090010001c00300050008a50c4000000000000000000000000000000000000000000000000000,
  0x20c000000000000000000000000000000000000000000000090010001c00300050008a50c0000000,
  0x0000000000000000000000000000000000000000000005000000000000000240040007000c001400,
  0x48008000e001800280040000000000000000000000000000000000a1800000000000000000000000,
  0x00000000000000000000000000014300000000000000000000000000000000000000000000000000,
  0x01480000000000000000000000000000000000000000000000000000000000000000000014000000,
  0x000000000000000000000000000000000000000000000000000000000000000000240040007000c0,
  0x0000048008000e001800280000000000000000000000000000000000100000000000000000000000,
  0x00000000000000000000000000000020000000000000000000000000000000000000000000000000,
  0x000c5000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000240040007,
  0x000000000048008000e001800000000000000000000000000000000000a000000000000000000000,
  0x00000000000000000000000000000001400000000000000000000000000000000000000000000000,
  0x40007300000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000002400,
  0x00000000000000048008000e00000000000000000000000000000000000600000000000000000000,
  0x000000000000000000000000000000000c0000000000000000000000000000000000000000000000,
  0x0240041c000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000480080000000000000000000000000000000000038000000000000000000,
  0x00000000000000000000000000000000007000000000000000000000000000000000000000000000,
  0x00000025000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000004800000000000000000000000000000000002000000000000000000,
  0x00000000000000000000000000000000000400000000000000000000000000000000000000000000,
  0x00000000090000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000120000000000000000,
  0x00000000000000000000000000000000000024000000000000000000000000000000000000000000,
  0x00000000005000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x0000000000000000000000000000000000000000000000000000000000000000a000000000000000,
  0x00000000000000000000000000000000000001400000000000000000000000000000000000000000,
  0x00000000000280000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000500000000000000,
  0xa0000000000000000000000000000000000000000]

private def codes3Row (i : ℕ) : ℕ :=
  let s := match i / 52 with
    | 0 => codes3Row0
    | 1 => codes3Row52
    | _ => 0
  (s >>> (425 * (i % 52))) &&& (2 ^ 425 - 1)

private def codes4Row0 : ℕ := chunks [
  0x2108318c4a5294a525294210739cc6314a52108318c4a5294a525294210739cc6314a52108318c41,
  0x0000000000000000004a5294a525294210739cc6314a52108318c4a5294a525294210739cc6314a5,
  0x0000048008000e0018002814450c0000000000000240040007000c00154a20c00000000000000000,
  0x2000000000000000000000000000000000000c0000000000090010001c00300050008a50c0000000,
  0x000000000050000000000000000000000000000000000500000000000000000090010001c0030005,
  0x0000000000000000000a000000000000000000000000000000000001800000000000000000000000,
  0x00000000000000000000000000000a0000000000000000240040007000c001404000000000000000,
  0x00140000000000000000000000000000000001400000000000000000000000000000000000300000,
  0x0000000000000800000000000000090010001c003000500080000000000000000000000000000000,
  0x0000000000000000000000000000000000000000000090010001c003140000000000000000000000,
  0x00000000000000000000000000000001000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000240040007000c02800000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000200000000000000000000000000000,
  0x00000000090010001c00300050000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000090010001cc0000000000000000000000000000000000050000000000,
  0x00000000a00000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000024004000701800000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000140000000000000000000000000000000000000000000000000000,
  0x30000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00009001070000000000000000000000000000000000030000000000000000000000090010001c00,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000006000000000000000,
  0x000c000000000000000000000000000000000000000000000000000000000000002400400e000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x0000000000000000000001c0000000000000000000000000090010001c0000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000009400000000000000,
  0x00000000000000000000000000000000000000003800000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000002408000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000700000000000000000000,
  0x00000000000000000000000000000900100000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000240000000000000000000000000000000000100,
  0x00000000000000002000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000004800000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000400000000000000000000000000000000000000000000,
  0x00000000090000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000090000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000012000000,
  0x00000000000240000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000050000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x0000000000000000000000000000000000000000000000000a000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000001400000000000,
  0x00000028000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000005000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000a00000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000240040007000c00154a20c40000000000000000,
  0x20c0000000000000240040007000c00154a20c0000000000000240040007000c00154a20c0000000,
  0x000000000050000000000000000000000000000000000000000000000000000090010001c0030005,
  0x0000000000000000000a180000000000000000000000000000000005000000000000000000000000,
  0x0000000000001200200038006000a400000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000001430000000000000000000000000000000000a00000,
  0x40007000c00148000000000000000000000000000000000140000000000000000000000000000000,
  0x0000000000000000000000000000000000000000000090010001c003148000000000000000002400,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x38006280000000000000000000000000000000000000000000000000000000000000000000001000,
  0x00000000000000020000000000000000000000000000000000000000000000000000000012002000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000090010001cc5000000000000000000000240040007000c50000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000a00000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000001200200039800000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000140000000,
  0x00009001073000000000000000000000000024004000730000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000600000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000120020e00000000000000000000000000000000000000000,
  0x000000000000000000000000000000000000000000000000c0000000000000000000000000000000,
  0x0000000000000000240041c000000000000000000000000000000000000000000000000000000000,
  0x0000000000000000000000000000000000000000000000000000000000000000941c000000000000,
  0x00000380000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000012800000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000070000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000250000000000000000000000000000000002500,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000002000000000000000000,
  0x40000000000000000000000000000000000000000000000000000000000000000000004800000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000009000000000000000000000000000000000090000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000001200000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000240000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x50000]

private def codes4Row52 : ℕ := chunks [
  0x0000000000000000000000000000000000000000000000000000000000000000000000000000000a,
  0x00000000000000000140000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000028000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000005000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000a00000,
  0x018002814450c4000000000000000000000000000000000000000000000000000000000000000000,
  0x0000000000000000000000000000000000048008000e0018002814450c00000000000048008000e0,
  0x00000000000000000000000000000050c00000000000048008000e0018002814450c000000000000,
  0x0000050000000000000000000000000000000000000000000000000001200200038006000a020000,
  0x00000000000000a0000000000000000240040007000c001404180000000000000000000000000000,
  0x000000000000000000000000a0000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000140000000000000000000000000000000001430000000000,
  0x000000008000000000000000048008000e0018002808000000000000000000000000000000000000,
  0x00000000000000000000000000000000000001200200038006014000000000000000000000000000,
  0x00000000000240040007000c02900000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000020000000000000000000000000000000000,
  0x0000048008000e001805000000000000000000000000000000000000000000000000000000000000,
  0x0000000000000000012002000380c000000000000000000000000000000000005000000000000000,
  0x018a0000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000240040007,
  0x00000000000000000000014000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x0200700000000000000000000000000000000000300000000000000000000000048008000e030000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000120,
  0x0000000000000000000000000000000000000000000000000002400400e600000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x000000000000000000000000000000000000000000000000000000000000000000000000000000c0,
  0x00000000000000001c0000000000000000000000000004800801c000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000012040000000000000000000,
  0x00000000000000000000000000000002408380000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000070000000000000000000000000,
  0x00000000000000000000000004810000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000024000000000000000000000000000000000010000000,
  0x00000000004a00000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000040000000000000000000000000000000000000000000000000,
  0x00009000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000009000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000001200000000000,
  0x00000024000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000005000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000a00000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000140000000000000000,
  0x02800000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000500000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x000000000000000000000000000000000000000a0000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x0010001c00300050008a50c0000000000090010001c00300050008a50c4000000000000000000000,
  0x0000000000000000000000000000000000000000000090010001c00300050008a50c000000000009,
  0x000005000000000000000240040007000c0014002000000000000000000000000000000000050c00,
  0x00000000000000a18000000000000000000000000000000000000000000000000000000000000000,
  0x0000048008000e001800280040000000000000000000000000000000000a00000000000000000000,
  0x0000000000000090010001c003000500083000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000014000000000000000000000000000000000140,
  0x0240040007000c001400000000000000000000000000000000000800000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x28000000000000000000000000000000000000000000000000000000000000000000000100000000,
  0x01c0030005200000000000000000000000000000000000000000000000000000048008000e001800,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000900100,
  0x00000000000000000000000000000500000000000000000000000000000000000000000000000000,
  0x0000000000000000000000000000000000000000000000000000000000000240040007000c000000,
  0x000000000000000000000000000000000000000000000000a0000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000048008000e00180000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000090010001c00314000000000000,
  0x00000300000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000240040007000000000000000000000000000000,
  0x00000000000000000000000060000000000000000000000000000000000000000000000000000000,
  0x000000000000000000000000048008000e0000000000000000000000000000000000000000000000,
  0x000000000000000000000000000000000090010001cc000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000024004000000000000000000000000000000000001c00000000000000000,
  0x38000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000480080000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000900107000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x02400000000000000000000000000000000001000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000200000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000480000000000000,
  0x940000]

private def codes4Row104 : ℕ := chunks [
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000009,
  0x00000000000000000120000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000024000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000005000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000a00000,
  0x00000000000014000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000002800000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000500000000000000000000000000000,
  0x00000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0xa0000000000]

private def codes4Row (i : ℕ) : ℕ :=
  let s := match i / 52 with
    | 0 => codes4Row0
    | 1 => codes4Row52
    | 2 => codes4Row104
    | _ => 0
  (s >>> (565 * (i % 52))) &&& (2 ^ 565 - 1)

/- The branch and state selectors store seven bits per node. In the inverse tables
28 denotes a missing node. The scatter check verifies both inverse identities. -/
@[expose] def nextInv : ℕ :=
  chunks [
    0xe11387081c383ce1c1c70e0d182c51c3870e1c3870e1c3824e1c1070e07387031c3814e040608080,
    0x1c3668c982e70e163870e1c3870e1c2a70e1c3870e1c385099c3870e1c3870e1c2470]

@[expose] def nextNodes : ℕ :=
  chunks [
    0xa74a8d09f321ba72bd6294c8d01f3c7490f18243040608080]

@[expose] def keepInv : ℕ :=
  chunks [
    0xe1c2270e0e387059c3820e190a6011c3870e1c3870e1c387099c3840e1c1a70e0a38703972c10080,
    0x1c3870e1c3870e1c2a70e12387079c3830e1c1270e06366819c3870e1c3870e1c3850]

@[expose] def keepNodes : ℕ :=
  chunks [
    0x76e901e080e5ae232158e8aa05c24a21fa20af0f827274080]

@[expose] def slot (ix i : ℕ) : ℕ :=
  2 * ((ix >>> (7 * (i / 2))) &&& 127) + i % 2

private def atIndex (v : ℕ → ℤ) (i : ℕ) : ℤ :=
  Nat.rec 0 (fun k _ => v k) (i + 1)

private def scatter (m : ℕ) (f g : ℕ → ℕ) (a : Words) : Op := fun v i =>
  if g i < m then
    fastDot m bias (a (g i)) (fun j => atIndex v (f j))
  else 0

@[expose] def start (k j : ℕ) := 2 + 56 * k + j

@[expose] def localIndex (k i : ℕ) :=
  if 2 + 56 * k ≤ i then i - (2 + 56 * k) else 56

private def sepAct (k : ℕ) := scatter 56 (start k) (localIndex k) (triangle sepBits)

@[expose] def rootIndex (i : ℕ) := if i < 2 then i else 2 + 56 * (i / 2 - 1) + i % 2

@[expose] def rootSlot (i : ℕ) :=
  if i < 2 then i else if (i - 2) % 56 < 2 then 2 + 2 * ((i - 2) / 56) + i % 2 else 10

@[expose] def weight (i : ℕ) := if i < 2 then 0 else 1

@[expose] def rootR (i j : ℕ) : ℕ :=
  let a := weight i
  let b := weight j
  (row13RInt (2 * a + i % 2) (2 * b + j % 2) / 4 ^ (a + b) + bias).toNat

/- Skip absent blocks without performing any signed arithmetic. Reducing the subscript
before applying `v` lets all rows use the same cached packed column in the kernel. -/
private def sparseSum (p : ℕ) (c : ℕ → ℕ) (f : ℕ → ℕ → ℤ) : ℤ :=
  Nat.rec 0 (fun j s => Nat.casesOn (c j) s (fun k => s + f j (k + 1))) p

private lemma sparseSum_eq (p : ℕ) (c : ℕ → ℕ) (f : ℕ → ℕ → ℤ) :
    sparseSum p c f = ∑ j ∈ range p, if c j == 0 then 0 else f j (c j) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [sum_range_succ, ← ih]
    change Nat.casesOn (motive := fun _ => ℤ) (c p) (sparseSum p c f)
      (fun k => sparseSum p c f + f p (k + 1)) = _
    cases c p <;> simp

private def mixAct (p : ℕ) (rows : ℕ → ℕ) : Op := fun v i =>
  sparseSum p (code rows (i / 2)) fun j c =>
    mixNum c (i % 2) 0 * atIndex v (2 * j) +
    mixNum c (i % 2) 1 * atIndex v (2 * j + 1)

private def axisAct : Op := fun v i =>
  mixAct 85 codes2Row v i + sepAct 0 v i + sepAct 1 v i +
    scatter 56 (114 + ·) (fun k => if k < 114 then 56 else k - 114) (triangle stateBits) v i -
    scatter 56 (slot nextNodes) (slot nextInv) (triangle stateBits) v i

private def branchAct : Op := fun v i =>
  mixAct 85 codes3Row v i + sepAct 0 v i + sepAct 1 v i + sepAct 2 v i -
    scatter 56 (slot keepNodes) (slot keepInv) (triangle sepBits) v i

private def rootAct : Op := fun v i =>
  mixAct 113 codes4Row v i + sepAct 0 v i + sepAct 1 v i + sepAct 2 v i + sepAct 3 v i -
    scatter 10 rootIndex rootSlot rootR v i

/- The core consists of the empty word, three alternating rays through depth seven,
then the ordered pairs of distinct nonzero letters. -/
@[expose] def alternating (a b d : ℕ) : List ℕ :=
  (List.range d).map fun j => if j % 2 = 0 then a else b

@[expose] def core (i : ℕ) : List ℕ :=
  if i = 0 then []
  else if i < 22 then alternating (1 + (i - 1) % 3) 0 (1 + (i - 1) / 3)
  else [[1, 2], [1, 3], [2, 1], [2, 3], [3, 1], [3, 2]][i - 22]?.getD []

@[expose] def swap (a : ℕ) (w : List ℕ) : List ℕ :=
  w.map fun b => if b = 0 then a else if b = a then 0 else b

@[expose] def node (k i : ℕ) : List ℕ :=
  if i = 0 then [] else
    let a := 4 - k + (i - 1) / 28
    a :: swap a (core ((i - 1) % 28))

@[expose] def remote (lag j : ℕ) : List ℕ :=
  alternating 0 1 lag ++ if lag % 2 = 1 then swap 1 (node 2 j) else node 2 j

@[expose] def letters (w : List ℕ) : ℕ :=
  w.foldr (fun a m => (1 <<< a) ||| m) 0

/- The same-direction blocks are replaced, and every remote word starts with zero.
All remaining pairs have empty common prefix. Reversal preserves length and support.
Clearing the two lowest set bits tests whether the support has at most two letters.
Code zero is absent, and codes 1 through 10 index the distance and cubic powers. -/
@[expose] def kind (u v : List ℕ) : ℕ :=
  let d := u.length + v.length
  if d > 8 then 0 else
    let s := letters u ||| letters v
    let t := s &&& (s - 1)
    if t &&& (t - 1) == 0 then d + 1 else if d = 3 then 10 else 0

@[expose] def diag (k i j : ℕ) : ℕ :=
  if 0 < i && 0 < j && (i - 1) / 28 == (j - 1) / 28 then 0
  else kind (node k i) (node k j)

/-- The flattened active rows in order of increasing lag, indexed from zero. -/
@[expose] def past (r : ℕ) : ℕ :=
  if r < 19 then (nextNodes >>> (7 * r)) &&& 127
  else if r = 20 then 1 else if r = 21 then 29 else 0

@[expose] def lagOf (r : ℕ) : ℕ :=
  if r < 19 then 1 else if r < 22 then 2 else r - 19

/-- Codes 11 through 19 subtract the corresponding T coefficient at the empty words. -/
@[expose] def link (r j : ℕ) : ℕ :=
  if past r = 0 && j = 0 then 11 + lagOf r else kind (node 2 (past r)) (remote (lagOf r) j)

@[expose] def axisCode (i j : ℕ) : ℕ :=
  if i < 57 then
    if j < 57 then if i = 0 && j = 0 then 11 else diag 2 i j
    else link (j - 57) i
  else if j < 57 then link (i - 57) j else 0

private def same (p : ℕ) (rows : ℕ → ℕ) (f : Words) :=
  every p fun i => every p fun j => Nat.beq (code rows i j) (f i j)

set_option maxHeartbeats 1000000 in
-- Check the full tables, including the suppressed blocks and both orientations of each hop.
private theorem geometry :
    same 85 codes2Row axisCode = true ∧ same 85 codes3Row (diag 3) = true ∧
      same 113 codes4Row (diag 4) = true := by decide +kernel

/- The past lists take the union of the row supports of the remaining hops.
Enumerating the cell indices in order both sorts them and removes duplicates. -/
@[expose] def touches (lag i : ℕ) : Bool :=
  (List.range 57).any fun j => kind (node 2 i) (remote lag j) != 0

@[expose] def active (lag : ℕ) : List ℕ :=
  (List.range 57).filter fun i =>
    i == 0 || ((List.range 8).drop (lag - 1)).any fun j => touches (j + 1) i

@[expose] def history : List (ℕ × ℕ) :=
  (List.range 8).flatMap fun j => (active (j + 1)).map fun i => (j + 1, i)

/-- The branch and state selectors use the order of the word lists before doubling. -/
theorem row13_index_order :
    (∀ r : Fin 28, node 3 ((keepNodes >>> (7 * r.val)) &&& 127) = core r) ∧
    (List.range 28).map (fun r => (lagOf r, past r)) = history ∧
    (∀ r : Fin 28, ((nextNodes >>> (7 * r.val)) &&& 127) =
      if lagOf r = 1 then past r else 57 + history.idxOf (lagOf r - 1, past r)) := by
  decide +kernel

/-- Insert a square block at the selected coordinates. The inverse lookup returns
an index at least `m` for a missing coordinate. -/
@[expose] def embed (m : ℕ) (g : ℕ → ℕ) (A : Table) : Table := fun i j =>
  if g i < m ∧ g j < m then A (g i) (g j) else 0

@[expose] def mix (rows : Words) : Table := fun i j =>
  mixNum (rows (i / 2) (j / 2)) (i % 2) (j % 2)

@[expose] def raw (a : Words) : Table := fun i j => (a i j : ℤ) - bias

private structure Valid (n : ℕ) (A : Table) (F : Op) (b : ℤ) : Prop where
  action : ∀ v i, i < n → F v i = dot n (A i) v
  symm : ∀ i < n, ∀ j < n, A i j = A j i
  bound : ∀ i < n, ∀ j < n, |A i j| ≤ b

variable {A B : Table} {F G : Op} {a b : ℤ}

private lemma Valid.add (h : Valid n A F a) (k : Valid n B G b) :
    Valid n (A + B) (F + G) (a + b) where
  action v i hi := by
    simp only [Pi.add_apply, h.action v i hi, k.action v i hi, dot, add_mul, sum_add_distrib]
  symm i hi j hj := by simp only [Pi.add_apply, h.symm i hi j hj, k.symm i hi j hj]
  bound i hi j hj :=
    (abs_add_le (A i j) (B i j)).trans (add_le_add (h.bound i hi j hj) (k.bound i hi j hj))

private lemma Valid.sub (h : Valid n A F a) (k : Valid n B G b) :
    Valid n (A - B) (F - G) (a + b) where
  action v i hi := by
    simp only [Pi.sub_apply, h.action v i hi, k.action v i hi, dot, sub_mul, sum_sub_distrib]
  symm i hi j hj := by simp only [Pi.sub_apply, h.symm i hi j hj, k.symm i hi j hj]
  bound i hi j hj :=
    (abs_sub (A i j) (B i j)).trans (add_le_add (h.bound i hi j hj) (k.bound i hi j hj))

private def indices (n m : ℕ) (f g : ℕ → ℕ) : Bool :=
  every m (fun k => decide (f k < n ∧ g (f k) = k)) &&
  every n (fun i => decide (g i < m → f (g i) = i))

private lemma valid_embed {m : ℕ} {f g : ℕ → ℕ} {w : Words} (h : indices n m f g = true)
    (hs : ∀ i < m, ∀ j < m, w i j = w j i)
    (hb : ∀ i < m, ∀ j < m, w i j < 2 ^ 112) :
    Valid n (embed m g (raw w)) (scatter m f g w) (2 ^ 111) where
  action v i _ := by
    simp only [indices, Bool.and_eq_true, every_iff, decide_eq_true_eq] at h
    by_cases hi : g i < m
    · rw [scatter, ite_eq_left hi, fastDot_eq, dot]
      refine sum_of_injOn f ?_ ?_ ?_ ?_
      · intro j hj k hk he
        rw [← (h.1 j (mem_range.mp hj)).2, he, (h.1 k (mem_range.mp hk)).2]
      · exact fun j hj => mem_range.mpr (h.1 j (mem_range.mp hj)).1
      · intro j hj hj'
        have hg : ¬ g j < m :=
          fun he => hj' ⟨g j, mem_range.mpr he, h.2 j (mem_range.mp hj) he⟩
        simp only [embed, hg, and_false, ↓reduceIte, zero_mul]
      · intro j hj
        have hj' := mem_range.mp hj
        simp only [embed, hi, (h.1 j hj').2, hj', and_self, ↓reduceIte, raw]
        rfl
    · simp [scatter, hi, dot, embed]
  symm i _ j _ := by
    by_cases hi : g i < m <;> by_cases hj : g j < m
    · simp only [embed, hi, hj, and_self, ↓reduceIte, raw, hs _ hi _ hj]
    all_goals simp [embed, hi, hj]
  bound i _ j _ := by
    rw [embed]
    split
    · next h =>
      have := hb _ h.1 _ h.2
      rw [raw, abs_le, bias]
      omega
    · simp

private lemma triangle_valid {m : ℕ} {f g bits : ℕ → ℕ} (h : indices n m f g = true) :
    Valid n (embed m g (raw (triangle bits))) (scatter m f g (triangle bits)) (2 ^ 111) := by
  apply valid_embed h
  · intro i _ j _
    rw [triangle, triangle, min_comm, max_comm]
  · exact fun _ _ _ _ => Nat.lt_of_le_of_lt Nat.and_le_right (by decide +kernel)

private lemma paired (p : ℕ) (u : ℕ → ℤ) :
    ∑ k ∈ range (2 * p), u k = ∑ j ∈ range p, (u (2 * j) + u (2 * j + 1)) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

private def symmetricCodes (p : ℕ) (rows : ℕ → ℕ) :=
  every p fun i => every i fun j => Nat.beq (code rows i j) (code rows j i)

private lemma mix_valid {p : ℕ} {rows : ℕ → ℕ} {f : Words} (h : symmetricCodes p rows = true)
    (hg : same p rows f = true) :
    Valid (2 * p) (mix f) (mixAct p rows) (2 ^ 111) := by
  simp only [same, every_iff, Nat.beq_eq] at hg
  have he : ∀ c : Fin 32, ∀ x y : Fin 2,
      mixNum c x y = mixNum c y x ∧
      -(2 ^ 111) ≤ mixNum c x y ∧ mixNum c x y ≤ 2 ^ 111 := by decide +kernel
  have hc (i j : ℕ) : code rows i j < 32 :=
    Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hm (i j : ℕ) := he ⟨_, hc (i / 2) (j / 2)⟩
    ⟨i % 2, Nat.mod_lt _ (by decide)⟩ ⟨j % 2, Nat.mod_lt _ (by decide)⟩
  constructor
  · intro v i hi
    rw [mixAct, sparseSum_eq, dot, paired]
    refine sum_congr rfl fun j hj => ?_
    have h0 : 2 * j / 2 = j := by omega
    have h1 : (2 * j + 1) / 2 = j := by omega
    have h2 : 2 * j % 2 = 0 := by omega
    have h3 : (2 * j + 1) % 2 = 1 := by omega
    simp only [mix, h0, h1, h2, h3, beq_iff_eq, ← hg (i / 2) (by omega) j (mem_range.mp hj)]
    split
    · next h => simp [h, mixNum]
    · rfl
  · intro i hi j hj
    simp only [symmetricCodes, every_iff, Nat.beq_eq] at h
    have hs : code rows (j / 2) (i / 2) = code rows (i / 2) (j / 2) := by
      rcases lt_trichotomy (j / 2) (i / 2) with h' | h' | h'
      · exact (h _ (by omega) _ h').symm
      · rw [h']
      · exact h _ (by omega) _ h'
    rw [mix, mix, ← hg (i / 2) (by omega) (j / 2) (by omega),
      ← hg (j / 2) (by omega) (i / 2) (by omega), hs]
    exact (hm i j).1
  · intro i hi j hj
    rw [mix, ← hg (i / 2) (by omega) (j / 2) (by omega)]
    exact abs_le.mpr (hm i j).2

@[expose] def sepNum : Table := fun i j => (triangle sepBits i j : ℤ) - bias
@[expose] def stateNum : Table := fun i j => (triangle stateBits i j : ℤ) - bias

noncomputable section

@[expose] def row13A := scaled 2 aNum row13Den
@[expose] def row13B := scaled 2 bNum row13Den
@[expose] def row13C := scaled 2 cNum row13Den

/-- The separator, indexed by the 28 core words and then by the weight. -/
@[expose] def row13K := scaled 56 sepNum row13Den

/-- The state matrix, indexed by lag, active word and weight. -/
@[expose] def row13Z := scaled 56 stateNum row13Den

end

end Row13Tree

noncomputable section

/-- The distance blocks, with the all-distinct cubic word in slot nine. -/
@[expose] def row13Powers (k : Fin 10) := scaled 2 (Row13Tree.powerNum k) row13Den

/-- The four blocks of the matrix used by the outer test, in their original order. -/
theorem row13_H_eq :
    row13H.submatrix (finSumFinEquiv (m := 2) (n := 2)) finSumFinEquiv =
      fromBlocks (Row13Tree.row13A + (1 / 3 : ℝ) • row13Coupling)
        ((1 / 2 : ℝ) • Row13Tree.row13B) ((1 / 2 : ℝ) • Row13Tree.row13B)
        (Row13Tree.row13C - (4 / 3 : ℝ) • row13Coupling) := by
  have hl (i : Fin 2) : (finSumFinEquiv (n := 2) (.inl i)).val = i.val := rfl
  have hr (i : Fin 2) : (finSumFinEquiv (m := 2) (.inr i)).val = 2 + i.val := rfl
  let q := fun z : ℤ => (z : ℚ) / row13Den
  have blocks : ∀ i j : Fin 2,
      q (row13HInt i j) = q (Row13Tree.aNum i j) + 1 / 3 * SignedChain.row13U i j ∧
      q (row13HInt i (2 + j.val)) = 1 / 2 * q (Row13Tree.bNum i j) ∧
      q (row13HInt (2 + i.val) j) = 1 / 2 * q (Row13Tree.bNum i j) ∧
      q (row13HInt (2 + i.val) (2 + j.val)) =
        q (Row13Tree.cNum i j) - 4 / 3 * SignedChain.row13U i j := by
    unfold q
    decide +kernel
  ext (i | i) (j | j)
  all_goals
    obtain ⟨ha, hb, hb', hc⟩ := blocks i j
    simp only [submatrix_apply, hl, hr, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, row13H, Row13Tree.row13A, Row13Tree.row13B,
      Row13Tree.row13C, row13Coupling, Matrix.map_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, scaled, of_apply]
  · simpa [q] using congrArg (Rat.cast : ℚ → ℝ) ha
  · simpa [q] using congrArg (Rat.cast : ℚ → ℝ) hb
  · simpa [q] using congrArg (Rat.cast : ℚ → ℝ) hb'
  · simpa [q] using congrArg (Rat.cast : ℚ → ℝ) hc

/-- The exact formulas for the ten powers in terms of the signed-chain data. -/
theorem row13_powers_eq (k : Fin 10) (i j : Fin 2) :
    row13Powers k i j =
      let d := fun a => (row13D a i j : ℝ)
      if k.val = 0 then Row13Tree.row13A i j + Row13Tree.row13C i j / 4 - d 0
      else if k.val = 1 then (Row13Tree.row13B i j - d 1) / 4
      else if k.val = 2 then Row13Tree.row13C i j / 16 - d 2 / 12
      else if k.val = 9 then if i = 0 ∧ j = 0 then -row13Theta / 4 else 0
      else -d ⟨k.val % 9, Nat.mod_lt _ (by decide)⟩ / 12 := by
  let q := fun z : ℤ => (z : ℚ) / row13Den
  have h : ∀ k : Fin 10, ∀ i j : Fin 2,
      q (Row13Tree.powerNum k i j) =
        if k.val = 0 then q (Row13Tree.aNum i j) + q (Row13Tree.cNum i j) / 4 - row13D 0 i j
        else if k.val = 1 then (q (Row13Tree.bNum i j) - row13D 1 i j) / 4
        else if k.val = 2 then q (Row13Tree.cNum i j) / 16 - row13D 2 i j / 12
        else if k.val = 9 then
          if i = 0 ∧ j = 0 then -(1686218391423563 / 50000000000000000) / 4 else 0
        else -row13D ⟨k.val % 9, Nat.mod_lt _ (by decide)⟩ i j / 12 := by
    unfold q
    decide +kernel
  simpa only [q, Rat.cast_div, Rat.cast_intCast, Rat.cast_add, Rat.cast_sub, Rat.cast_neg,
    Rat.cast_ofNat, Rat.cast_zero, apply_ite Rat.cast, row13Powers, Row13Tree.row13A,
    Row13Tree.row13B, Row13Tree.row13C, row13Theta, scaled, of_apply] using
    congrArg (Rat.cast : ℚ → ℝ) (h k i j)

end

namespace Row13Tree

/-- Empty-to-empty links subtract the unaveraged T coefficient at lag zero
with divisor six, and the coefficients at positive lags with divisor twelve. -/
theorem mix_T_eq (k : Fin 9) (i j : Fin 2) :
    (mixNum (11 + k.val) i j : ℝ) / row13Den =
      row13Powers ⟨k, by omega⟩ i j -
        scaled 2 (row13TCoeff k) row13Den i j / (if k.val = 0 then 6 else 12) := by
  have h : ∀ k : Fin 9, ∀ i j : Fin 2,
      (mixNum (11 + k.val) i j : ℚ) / row13Den =
        (powerNum k i j : ℚ) / row13Den -
          (row13TCoeff k i j : ℚ) / row13Den / (if k.val = 0 then 6 else 12) := by
    decide +kernel
  simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_sub, Rat.cast_ofNat, apply_ite Rat.cast,
    row13Powers, scaled, of_apply] using congrArg (Rat.cast : ℚ → ℝ) (h k i j)

/-- Each nonzero row of the root projection selects one coordinate, with weight
one at the root and one quarter on each neighbor. This is the entry of W R Wᵀ. -/
theorem root_R_eq (i j : Fin 10) :
    (raw rootR i j : ℝ) / row13Den =
      row13R ⟨2 * weight i + i.val % 2, by unfold weight; split <;> omega⟩
        ⟨2 * weight j + j.val % 2, by unfold weight; split <;> omega⟩ /
      4 ^ (weight i + weight j) := by
  have h : ∀ i j : Fin 10, (raw rootR i j : ℚ) / row13Den =
      (row13RInt (2 * weight i + i.val % 2) (2 * weight j + j.val % 2) : ℚ) / row13Den /
        4 ^ (weight i + weight j) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat, row13R,
    scaled, of_apply] using congrArg (Rat.cast : ℚ → ℝ) (h i j)

/-- The input symmetry checks, including the nine coefficients of each signed polynomial.
The root matrix is already symmetric by `row13_R_posDef`. -/
theorem row13_input_symmetry :
    row13A.IsSymm ∧ row13B.IsSymm ∧ row13C.IsSymm ∧ SignedChain.row13U.IsSymm ∧
    row13K.IsSymm ∧ row13Z.IsSymm ∧ row13R.IsSymm ∧
    ∀ k : Fin 9, (row13D k).IsSymm ∧ (scaled 2 (row13TCoeff k) row13Den).IsSymm := by
  have hs : ∀ i j : Fin 2, aNum i j = aNum j i ∧ bNum i j = bNum j i ∧
      cNum i j = cNum j i ∧ SignedChain.uCoeff i j = SignedChain.uCoeff j i := by
    decide +kernel
  have hd : ∀ k : Fin 9, ∀ i j : Fin 2,
      SignedChain.dCoeff k i j = SignedChain.dCoeff k j i ∧
      row13TCoeff k i j = row13TCoeff k j i := by
    decide +kernel
  have tri (w : ℕ → ℕ) : (scaled 56 (raw (triangle w)) row13Den).IsSymm := by
    apply IsSymm.ext
    intro i j
    simp only [scaled, of_apply, raw, triangle, min_comm, max_comm]
  refine ⟨IsSymm.ext ?_, IsSymm.ext ?_, IsSymm.ext ?_, IsSymm.ext ?_, tri sepBits,
    tri stateBits, isHermitian_iff_isSymm.mp row13_R_posDef.isHermitian,
    fun k => ⟨IsSymm.ext ?_, IsSymm.ext ?_⟩⟩
  · intro i j
    simp only [row13A, scaled, of_apply, (hs i j).1]
  · intro i j
    simp only [row13B, scaled, of_apply, (hs i j).2.1]
  · intro i j
    simp only [row13C, scaled, of_apply, (hs i j).2.2.1]
  · intro i j
    simp only [SignedChain.row13U, of_apply, (hs i j).2.2.2]
  · intro i j
    simp only [row13D, of_apply, (hd k i j).1]
  · intro i j
    simp only [scaled, of_apply, (hd k i j).2]

@[expose] def sep (k : ℕ) : Table := embed 56 (localIndex k) sepNum

@[expose] def pastIndex (i : ℕ) := if i < 114 then 56 else i - 114

/-- The current cell occupies the first 114 coordinates.
The lag blocks in the last 56 rows include the transposed links in the last 56 columns. -/
@[expose] def row13AxisInt : Table :=
  mix axisCode + sep 0 + sep 1 + embed 56 pastIndex stateNum -
    embed 56 (slot nextInv) stateNum

/-- The branch subtracts the copy at the retained core words. -/
@[expose] def row13BranchInt : Table :=
  mix (diag 3) + sep 0 + sep 1 + sep 2 - embed 56 (slot keepInv) sepNum

/-- The only nonzero rows of the root projection are the root and the four neighbors. -/
@[expose] def row13RootInt : Table :=
  mix (diag 4) + sep 0 + sep 1 + sep 2 + sep 3 - embed 10 rootSlot (raw rootR)

private lemma sep_valid {n : ℕ} (k : ℕ) (hk : 2 + 56 * k + 56 ≤ n) :
    Valid n (sep k) (sepAct k) (2 ^ 111) := by
  apply triangle_valid (f := start k)
  simp only [indices, every_iff, Bool.and_eq_true]
  constructor <;> intro i hi <;> apply decide_eq_true
  · constructor
    · unfold start
      omega
    · unfold start localIndex
      split <;> omega
  · unfold start localIndex
    split <;> omega

private lemma axis_valid : Valid 170 row13AxisInt axisAct (5 * 2 ^ 111) := by
  have h := mix_valid (p := 85) (rows := codes2Row) (by decide +kernel)
    geometry.1
  have hz := triangle_valid (n := 170) (m := 56) (bits := stateBits) (f := (114 + ·))
    (g := pastIndex) (by decide +kernel)
  have hn := triangle_valid (n := 170) (m := 56) (bits := stateBits) (f := slot nextNodes)
    (g := slot nextInv) (by decide +kernel)
  exact (((h.add (sep_valid 0 (by decide))).add (sep_valid 1 (by decide))).add hz).sub hn

private lemma branch_valid : Valid 170 row13BranchInt branchAct (5 * 2 ^ 111) := by
  have h := mix_valid (p := 85) (rows := codes3Row) (by decide +kernel)
    geometry.2.1
  have hk := triangle_valid (n := 170) (m := 56) (bits := sepBits) (f := slot keepNodes)
    (g := slot keepInv) (by decide +kernel)
  have h2 := (h.add (sep_valid 0 (by decide))).add (sep_valid 1 (by decide))
  exact (h2.add (sep_valid 2 (by decide))).sub hk

private lemma root_valid : Valid 226 row13RootInt rootAct (6 * 2 ^ 111) := by
  have h := mix_valid (p := 113) (rows := codes4Row) (by decide +kernel)
    geometry.2.2
  have hr : Valid 226 (embed 10 rootSlot (raw rootR)) (scatter 10 rootIndex rootSlot rootR)
      (2 ^ 111) := by
    have he : ∀ i j : Fin 10, rootR i j = rootR j i ∧ rootR i j < 2 ^ 112 := by decide +kernel
    exact valid_embed (by decide +kernel) (fun i hi j hj => (he ⟨i, hi⟩ ⟨j, hj⟩).1)
      (fun i hi j hj => (he ⟨i, hi⟩ ⟨j, hj⟩).2)
  have h2 := (h.add (sep_valid 0 (by decide))).add (sep_valid 1 (by decide))
  exact ((h2.add (sep_valid 2 (by decide))).add (sep_valid 3 (by decide))).sub hr

end Row13Tree

@[expose] noncomputable def row13Axis := scaled 170 Row13Tree.row13AxisInt row13Den
@[expose] noncomputable def row13Branch := scaled 170 Row13Tree.row13BranchInt row13Den
@[expose] noncomputable def row13Root := scaled 226 Row13Tree.row13RootInt row13Den

namespace Row13Tree

/- Batches of 16 rows. They share the intermediate vector within one kernel decision
per matrix. Splitting the decisions would recompute that vector for every batch. -/
private def inBatches (n : ℕ) (p : ℕ → Bool) : Bool :=
  every ((n + 15) / 16) fun a =>
    every (min 16 (n - 16 * a)) fun b => p (16 * a + b)

private lemma batches_sound {n : ℕ} {p : ℕ → Bool} (h : inBatches n p = true) :
    every n p = true := by
  simp only [inBatches, every_iff] at h ⊢
  intro i hi
  have := h (i / 16) (by omega) (i % 16) (by omega)
  rwa [Nat.div_add_mod] at this

/- For each scaled tree matrix M, divide by its largest absolute entry, take a lower
Cholesky factor, invert it and round at scale 1000. Each group of ten columns is stored
from its diagonal down, in increasing column order. Only the resulting integers enter
the proof. The target diagonal is a million times the largest absolute entry of M. -/
private def axisW0 : ℕ := chunks [
  0x000d800c2ffe7e00173ff22800baffe9e01ba400958022f0099201aac00977fbceff029ff7ec15ef,
  0x0023fffe80002fffb600023fffe7ffeefffea00013ffdc7ffeefffe9ffdec000d80038ffee5ffdec,
  0x1b1fe934047f7fa7f00fca00004000180000ffffa00004000180002ffffe00003fffb80002ffffe0,
  0x5afe4cdfa4dc081b80693003da01c4c002d7e876fbb59fe484056a7f8d70140dfe74404f67f9db01,
  0x67ffcb003c5ffe53ff1c7ff92ffc7a00c14035d7ffa4ffbc9ffe13fee28092eff6a202a03f7cf808,
  0xc001e80000fffe600003fff97ffef0010200043ffe180010fff85ffde400bc7fff8fff1dffff3ffc,
  0x0016c05d87573ef247dfe64409e17f69500ba9fea7bfe967f7b70058dff643feba7f9db0052e0001,
  0x618200023ff8b80152ff6fdffe13fcd07f982fd255ff1bbf7a77d31d05cf224d6bb4ce7e0db05e2e,
  0x116fc6620695bd09a80b9ee93edd44031c0380bf0ea74b3620342cf7e1350ebe5eb99441f478b0f0,
  0x067fffd00039ffde3ffe17ffb0ffec1ffdd3fa997f316ff7294d39d2bf07a0a7038c645ecc360f80,
  0xc3f9d280940ffee9fdb6bf9f780918fd3f1f9dabb4e484d44fd8e1fc38c08427fe8519336000cc00,
  0xe0012bffca7ff2f000020011c005d800af00311ff944005c800ab001d9ffed4053480199001bdffe,
  0xfedc201343ffaf7fad0ffffa0004c00017fff8ffffa0004bfff580032fffd5fff63fff580032ffff,
  0x001c91dba2fae3ed407e6e0fcd71f7de42da57ed08ffdc9ff0fbfb018061aff9420184bfe5180572,
  0x5f8826fd00b2dffad402af7fea71036225d9407187f35b017e9fc8bc0fe7817d6f84b1ffef3e56e8,
  0x49bfff08008afffc200213ff37807eeffebe003bbffb1800fefe3b20792bff9680164ffebe004bc0,
  0xa17813be1607fa5efe5f627da3de2982f84fdc11d9aa3bae182771021b9e3113c881834cd000f201,
  0x6fff760080bffb480322ffb5601b2c0082809b10334e027d3c07c86700ff099fde0bc84c84ec0b39,
  0x8011cffdc60059bff1e7fee100c49ff02c11217bdf0fa4e9f14abeb0d7bdacfac21f7743886e3399,
  0xffcb80004ffe05ffe13ffe97fffd0002e000f4000d7ffb100871fd22c00627ff78ffec60272bffe0,
  0x01c400fe80223003060054400f88020f00085fff6400547ff9500079fff2bf8ee8111d000420009b,
  0xff60005bfffe8000affff600053ffe680060fffb2000ebffe68005f00072001c400128003b0006e0,
  0x35003e20094c00fe8022d0000200014000080005000020001400018000b000060001c00018000aff,
  0x380f730086e000bc03667fa00ffa760107bee3182f35003ca00a54010180259003d2009b400ff802,
  0xbff2c8029affb8a00e1bfeec803b1002a600bbc00d2803990050a012bc07e980cf1022d6047cc07e,
  0x0009bffff80024ffffe000ac00088004f000320016c000b8005efffae0022bffe8800acfff720036,
  0x0f1602ef3e2fe7bc2b73f32591ac2cbc84a350632e0c514139581f6903b3606c640ca5814ccffffe,
  0x1290000a002cbffae80394fff1601533ff2580952ff71604bfbfeed7f93301d1e02f1bfe767f85f0,
  0x6e80ce6ff35e0808bede9860b70454e1e0744a198893503d2e0829c080b7fcecfddde06cfbdc0c82,
  0x23fffa8001300151fffd400a28008100029ffbd3ff5c7f33cfad6205efbfd5f8010b00289fd6a400,
  0x1ffef3ffed7fc4100079ff4f3ffd87fc5d00066003ec0055800d3000ae003ec004881de0ffffe000,
  0x0000200023fffe80006fffe200023fffe80044fffb6000dbffe580044fffb5ffef3ffed7ffe6fff4,
  0xfc9300031ff344000b7fcbb0001a00003ffff80000ffffa00003ffff7fffd00001ffffbfffc7fffd,
  0x46a7dc7900d3609a9bf9d18027700d4e02ab3ff0c859a100039ff1e400347fc63000a5ff29c00147,
  0x213ffe5802a0ff15600debff7e80366ffd79fe693f75b7fcd0fffb1feff3ff5a7da62fea19f59640,
  0xfdfffe3ffac7fffefffedffffbfff88000effd21fff1c00057ffc900006004a3fe2c8006affffe00,
  0x500cadfce9c01b1825bd0611140bcbc6c57704afe959ea57403707c132fff0df28b4031a7d77cffb,
  0x774dd01a4dffffbffbc80084ffa7e000f3fe0980116ff18a0100bf9468029500b35fe89bf9e48035,
  0xf5b98013301f2dfe4dc11417cf030edb20c22445538dda7143120cab405f48299701c45fa4a42037,
  0x001400047fffafff1e001ebfffe8012f0010a000cbff3d7fe1efdca5efe0415ac7f7b70045600d1b,
  0x0b5fffec0010800c700285ffd6c008c7ff6f001b5fff4400957fea70053e0025c00327f65b016be0,
  0xff00009ffffc00087fffd000220000400047ffeb00072000340011800070003200064002c8002100,
  0xb7ff7f002160001c002e8000f00279fffc400a38000100006000040001800010000dffffc00037ff,
  0xc00957ffe9002e1fffec009b800bb00111ff2fc01f17fd6f00621ffe5400f57ff6b0029a00054003,
  0xfffe4000f7fff700041fffec001180001000920000400257fff5000360015400558005900161fff0,
  0x041a0028400a08000100006000040002800010000a0000400037ffff00015ffffc00058000300011,
  0x3faff7d9ffc13fff37f733013d9fe9b3fc0182857028fe007c40250800d90071e003bc01018006b0,
  0x927da9f0a271d08c410508000300009ffffc00087ffe500065fffbbffeb8006b00239ffa8bffb980,
  0x0c009881879045a2007240c377f4cd07189ed98c5c908486f1b9ae5071c7fe08460103eee0c51404,
  0x1fff14095a800010001e000bbffff8001100035ffeabffdf7ffd6ffbf1ff6cbf32b7957703041fce,
  0xfffb1fffa3fff57ffdcffffdfffd3ff5b7ffd7000fdffd1c00307ff770018e0007400877fead0006,
  0x000100005fffe400017fffb0000a0001c00017fffd0000200004000d7ffdefffedfffc3fffd7fff8,
  0x0067ffe0fff1a001c400077fff0fff3a001bc001e800af000a2002440000800010000200003ffff8,
  0xefbffcf7ffc0fff21ffcc3fff97fff2fffe9fffc402ea7fecf00749ff59c01687fe39001ca001c40,
  0x05fffec000d7ffbb00015fffbc00057ffeefffe9ffe53fffc7ffeaffff1fffabff977feb2fff35ff,
  0x0ffe3a0033bff588016effefe0018c00007fff500001ffffc00007ffff00009fffa400017fffb000,
  0x7ff02fff0e008d402de7fb88fffa2007dc04df7fd9eff239ff85bfecc805c2ffa5e0069bff0b8024,
  0x09ad7d99efbdae002f40a567d2350eea1fd49c00007fff50001dfff5400057ffaefff3dffcdbffa3,
  0x4104109a817f7006220046bfd8e7e26cffdd1fbaf4044c7d68306075dfc23e3f975a08e5fe1d49ac,
  0xe02004bbffdc7ff6afe4aa031fc00017fff8fffb9ffffc00017ffeb000c6000e4000d800af001720,
  0x0b0001e0006c000d800550001e0006c00018001d001d2004d400018001effdf2004f3ffec800daff,
  0x080003000020002c000080002ffffe0001bffff8000effffe0001c00008000afffce000f40000800,
  0xbff597fefcffe7a0011bffde800baffd82006ebffd180216fff5600783ff788017efffd20012c000,
  0x0008c037580931001cdffe44006d7ff970077e00c3bffb180034ffef2000f3e8ce80c4effd79ffb3,
  0xffda0021bfffe80010ffffa00043ff97801ecfffde0006bfff88001d000d200ad400068001f00016,
  0x77900a460239401f37fba8ff8ce0126c01e87fbe6ff906011ec000380052ffffe0002bffff8000af,
  0xe58008effec20016c0074801beff056022d4054c7f932ff2ce01bb3f0587e66afd7c5fd9a429f282,
  0xdbff9a803cb0522604fa425797f19d0066a01703fba280ef6fb561f23ebffff80022ffffe00113ff,
  0x1fffcbfffb7feb0ffcf9fef2be83e85496ff0fe00ffbffc17c39b0008a00673fff98025afeeee035,
  0x000260035bff9480077000e60033bff97800390030e0571c000380006ffff60000bfffc7fffd0001,
  0xffff0000600063fff67ffff00005fffdbfffc7ffd8ffff5fffdbfffc8000300021ffadbffe580005,
  0x009800acffec5fff3400358000100001ffffbffff80001000020000bfffc800050000a0000bfffc7,
  0x34c002d82d28feb960077400ed8019f0037dffff400737ffd70009e002e3ffa88009500026002640,
  0xe1ffe3bfed27ffe900009fffac00017f956fef1dffc9c00527ff3b0014dff243ff05800ef000fa00,
  0xafff6e0000bfffc80002ffff200053ffc480004fffee00013fffa800c4ffc9200043fff88000efff,
  0x81cc903766015b3ffbc7d9fefe539feff3fe937fc7700ffe00e63ff0c7fc6d00c2200d93feab7fff,
  0x1fb880004fffba00043ffd380022ffebe00063ff627fedeffcea01413fd2f80028ffba201253fe03,
  0x00cc010d7ff2500961fe3f4085e806150246a079240d4d80f6f000f2017e401cf7fc59014f5fd71c,
  0xffe0002bfffe800150000e0002c0003800010002600043ff037ef40fc8c5ffb73ff5a810430665e0,
  0x0d000460031c00a17fff90003e00084002c7ffc900271ffdc4006d7ff6100219fd89405c87fffeff,
  0x17fffd00021ffffc00027ffff0000dfffac001c8000100011ffff4000880019000b20001c000c800,
  0xc00c37fffd0027a0001c00387ff85001ee000b400357ff8700232000040003800010000600004000,
  0x000f4003d7ff0d00135ffc6400557ff3f0011a001cc003e7fc6900841ff62c01738013cfffbdfff5,
  0x000e0000c00017fffb00031fffec000b8000f0000e0006c00118001b00041fffa3fffd8004300106,
  0xf2900145ffc5c006c7ff7b000b200004000080001000060000400017ffff00005ffffc00037ffff0,
  0x5c80045001ce00f23fea38005f001c9fdbfc04727fbc8ffd25ffc2402607fde9002b5ffa7400b07f,
  0x7c11bd8320101555f78b427b97498d03c3e0000c000080006fffedfff9c00087ffe2fffaa0030400,
  0xde7bb420207f3830063201953f1a2801bb02fd9fd40c1bd37b84716a1611c6c6cbd939731f3060fb,
  0x000b5ffdc4003d7ff49025c20000c00078002affff600024000d7ff9cfff69fff43fed27fd58fcc9,
  0x000100005ffff3ffec7ffeaffff5fffdbfffb7fff2ffd65fff6c00007fff6fffd5fff7c006780015,
  0x0097ffc4ffffe00004000080001000020000400028000500005fffec00017fff900035fff8400008,
  0xb9c02077fd470057dff98bffb68021b0008a002b4001d800aefff3e001a400087ffdefff2a0017c0,
  0xc600033fff28000cffe6dffb33ffd47ffe2fff69fffb400147ffa50015a00254004d8007b00c69ff,
  0xf000020000400027ffeb00005ffffc00017ffff00035ffefc00047fff50000dfffdbfff27ffacfff,
  0x7f8890413204c2400508046700002010740052801f6fffa6009d4003e8012500001fffdc00007fff,
  0x00057ffe900015fff2bffd47ff36ffdfdffd4bff11800fb00bd9fe973ff5580121013c5ff99bfbf8,
  0x5ddc174e78286f9225d738b9b8e757c30332df58b3ef1f7ff7502349f4ef4387e7f73b00001fffdc,
  0x015fffac00388004100042003dc00838104103299fd6e4018b7ff7b014ea0615bff7a7ef2b010d9f,
  0x100005fffe3fff08000100]

private def axisW10 : ℕ := chunks [
  0x0004800030000a0013400448000b0002a0003400047ffff00109fff5c00257ffe500059fe79403fa,
  0x000400007ffff0000e0000400028000100009fffe40009800010000a000040001800090004e00014,
  0x0ce00a44018a7ffdb000d1fff5c00317ffe1000c5fff84002c800330019a000ec005c80001000020,
  0x16fff760000400208000300085ffc74003b7fecb00371ffc1c00b68000d0001e000ec00268002500,
  0xc7ffff00011ffffc000480002fffe20000c0007800010001e00043fff58000f000660003c0018800,
  0x402817fe9500745ffb7401357ff1b00419ffcd400c980000ffffe000040001800010000600003fff,
  0xfff8c0010800050013dffd8c00438021cffdb9ffe0400387fd6300131ff093fe7581875028b5ff85,
  0x454e0d82c150c813a30079e0205401267f98501c69f7ef401a0800010000dffffc000a7fff70004d,
  0xffefff0dffdc3fdc47eaad01f39ff4e4005f802b0ff6260013c01fb7fe4501225fcebc0f1480b030,
  0xfd7fff90009e0008c001f7ffeb00059fffe4067480001000060000bfffd80013000020007c00047f,
  0x0400067fff300001ffffc00007fffefffddfffebfffd7fffeffffa00003ffb47fffeffff9fffdbff,
  0x9ffff400157fff8fff2200043ffc5800110000200004000080001000060001400008000100002000,
  0x00425ffeac00e37ffc30003e0008400167ff96fff660004bfdd48003f0004dffffc00177fff90004,
  0x0000ffff60000bffed8003efffa60003bffea800130000e001cc000e800090004e0005c00da8006f,
  0x10e8001d0000200014000080001000020000400008000d0000a00004000180000ffff600063fffe8,
  0x073fff47ffa3004560032bfedf7fd1104ce601afc036b800d70081e00134019980023004ee0007c0,
  0x99fec7406028014d0000200013fffd8001effffe000a3fff780042fff6a0024bfff67ff9b0017a00,
  0x70026e01173fff37fe730017dff17c023f7f458ff5e1fc533f6177f07d000f5ff40bfe3a7ff81003,
  0x80b3b0000200004000080006ffffa00003fffc7ffff000020007c00118019b00689ff2bc003a7ffd,
  0x0000800030000a0001c0034800cf0000a0001c000680010fffee0033c000680010fffba0010bfbb3,
  0x00f4000080000ffffe0003c000080001000020001bfffa8001d000020001c00008000300012000fc,
  0xfee001fbfff380089002020080bfff38005cfffd20014c0047801430012e00493fff980040fffe20,
  0x27000060009c000b8002d0001a000e400078003cfff4200333ffbf8011efff3a003c3ffe9800b2ff,
  0x080003000020000c000080007000020001bfffe800110000200033ffff8000d00006000740001800,
  0x40ca281006ffff200f23ffe28028cfff86006f3ffec8016afff9e00494000080003000020000c000,
  0x0004bfffb80022fffca00074000280096ffefa0019c01067fedcfff3200163fed88011cff8b1ff3e,
  0xe5460837c0611826030752a0b75409f780471011b20097bfc8780f4efba6e0123c000080004ffffe,
  0x0050001a00003ffff7ff84ffee1fecc3f4f980e5effa56002c401827fc83000aa0114bff0c809eaf,
  0xfd7fffaffffdffff3fff98007b00039ffff3fff98003efffda048740000800030000dffffc000780,
  0x040000800010000200043fff7800010000200003ffff7ffe8fffea00003ffff7fffaffffdffcbbff,
  0x60009bfffe8002100009ffbb4000c7fee700022000b3fffc80032fffe6000040000800030000e000,
  0x00006000a40008801b7000d60078bffe38019efffb1ffaec002980046ffec9fff33fff67fc07000e,
  0x000300001fffdc00107fffd00001fffec00017ffe10008dfff5c00087ffd70002a000fc004f8001f,
  0x027802db000c200994000a801d9000a20000400038000100002000040000800010001e0000c00008,
  0xee4004c7ffb4fffce003cc00047ffb8fffba005c3ffcf7fd42ffa0209e3c04298067f0028200f7c0,
  0x2a0023bfdbf7fae6ffec600b0bfc7081128ffcce0000400037fffb00041ffffc00167ffe900091ff,
  0xb004aa014cbff638009cfffde0019400977ffd8ffb5e0047bfd46806acfdd2dfe1f3f5057e2c0fd1,
  0x8000d000120002c000a7f9e300fea00003ffff7fffd00009ffff3ffff80001000060000400128002,
  0x0002800010000a00024001380001000060000400028004f001160000c00028000500012000040044,
  0xff84002e7ffe3000a5fff8c002a7ffe70009200004000380001000020000400007fff90002a00004,
  0x0f1ffb2c00de7ff09002e20004400078003d0009a0009400338028f0063a000ac006d8002d00195f,
  0x030001e0000400078000efffd60003c00198000f000660005bffdc80001000860000c00227ff1f00,
  0x97ff390032e00003ffff800010000600004000180000ffff1ffffc00047ffff000120000bfff8800,
  0x3ff687ff7d000d9ff58c004e7fc16ff9a2064040a4d7fe1f00a21ffa6401d67fee1004e1ffc7c010,
  0xfe5d407237df890069e0000400037ffff00029fffdc00137ffe30004200014004f7ff5f001020089,
  0x016a00b9bfe088004f007f1ff90c048c7f3a103c8602c1c115a8364b0548204ffc01da8081b00491,
  0xff7019ce00004000180002ffff60004c00008001f00011ffffbffc47ff72ff709faae4075f7fd3f0,
  0xf77fffb00001ffffc00007fffeffed200003fffe80000ffff9ffffc002780024ffff5fffe3fffe7f,
  0xdc00187fff300055ffff4000180005000020000400008000100019fffd40000800010000200003ff,
  0x1ffef4000e8002100055ffe63ffd980012ff76e000abffc98000efff260002400187fff10005dfff,
  0xfffb6000fbffea8000efffaa00044000380071000360001c0013800170035e001ac01067ffa50038,
  0x0005000020000400008000100002000340002800010000600003fffd80018ffffa00003fffd80002,
  0x114800c0ffb99ff524128b8063700d6e002ec01fe8003b0064a0005c013580015004260005400008,
  0x4dc000080004ffff60007bffff80028fffda0010bffdb8008effff5ffe9c005c8002afffe9ffeac0,
  0xcdff9bc00607fc5500921fd0cbfd727f130fd7c1fc10c00177fd26ff8f1ffe3400f57fb0b0189200,
  0x0ffffe0001bfffe80000ffff1ffffbffff8001d000420067401c57fe15000e5fff9c00508023afff,
  0x7ffff00096001fc0000800010000200003fffb80075000060000c00007fffeff3ea0206c00008000,
  0xffdf8008f0000200004000080000ffff20004c000080001000020000400048002700002000040000,
  0x0044000b8002100016000b400138009efffda000cbfff88002afffde000b3fff980024fff7e0026b,
  0xffe0003400008000cffffdfffcc0001800130000600053fff880020fffde00153fffa800470007a0,
  0x01000020000400007ffff000020000c00008000300001ffff4000080005000020001400007fffeff,
  0x67fe250133e01863ffff80170fffd200433fffa800aafffde00263fffb8006f00002000040000800,
  0x4000180000ffffa0000bfff67ffe4fffea0006bffc88005d00345ffaa3ffd88005efff360029bfed,
  0x00923fe1280875004c20206c08a880c6301cc1ffaf4012e8017effac20159bfa888023b000020000,
  0x000a00004000380000ffffdfff23ffdf7fe90fe8b60205bff3f8006300622001bc000d80114fff3e,
  0xf6cffffa0000400018000100002001340012800030000a00004000180d0900002000040001800010,
  0xdf80001000020000400008000afffe60000400008000100001fffbbfffd80001000020000400007f,
  0x44000c7ffcf00035ffe84001480008ffff600043fffa80008ffff60003bfffa80030fff6a000c3ff,
  0x9ffff400038000b0002e0002400038000b00012000a4000e8002b0001a0009400067ffcb0000dfff,
  0x0000200004000180001000020000400007ffff0000a0000400017ffff00005ffffc00057fffd0000,
  0x046b0013a0036c000680082ffff60018c000080050ffff6001040001800010000200004000080001,
  0x005800010001e000240013800070005a000abffda7ff530017a0006bffdb7ffaf0005a0028c00108,
  0x6fc0344803210123a025f4044a7fb310060600653ffc77ff4d00345febf4004a8000100005ffffc0,
  0x05fffebffff7ffff000060000bffa3800baff96a000abffec7ff73002da0003400727ff8500475ff,
  0x0ffffa00003ffff7fff30016200003ffff80002ffff9fddd405b380001000020000c000080001000,
  0x8000100001fffc4001280001000020000400008000d0006a00004000080000ffffe001a4005e8000,
  0x000d7fffb00049ffdf4000e7fff50004dfffc400157ff870020dffe24007680003000220001c0005,
  0xffec000380025000be0002c00048000b00016000f4002e800390001a000c400057ff17001560001c,
  0x00200004000380001000020000400007fff900031ffffc00017ffff00005ffff400137fffb0000df,
  0xfd009660037c00828007d000d2000ec0037800530005e0007c0028800010000a0000400008000100,
  0x07fffd00005fffabfff37fff700035ffddc0042801c0ffd31ffe64003e7ff3b0002dff5bbff1080a,
  0xc02e48013b00966033fc045c80e9cffbf6006a400ba7fdd1008c9fdd94006a80001000020000c000,
  0x00003ffff7fffefff99fff13ff727f55b011c9ffa540036802a6ffdda00054005c7ffcb002ddff49,
  0x000200004000080003000da000d4000080003000020000c092d80001000020000c00008000300006,
  0x0030000200004000b7ffe90000200004000080000fffd1fffe40000800010000200003ff977ffff0,
  0xf77ffd8fffc1fffa3ffe48003700015fffdc000080005000adffe04002a7ff8efffee00044000180,
  0x13ffff80005000b2001b400077fffd0001dffff4002380023000220004400078000effb8e001c3ff,
  0x2000040000800070000200004000080002fffee0005bffff80002ffffe0000c000280020ffffe000,
  0x00c66007a400638006100105fff0c000b80031000c1fff2400018003300002000140000800010000,
  0x000cffffe0004c00018002d00016000d3ffef8001efff3a00273ffec80006ffd55ffa4bfffd8000f,
  0x0597fec4fffa5ffd3bfe637fdeaff6c2003cbffbf7ff6700131ffa8c00f27fca10000200013ffff8,
  0x004000080001000020002c00068003f006c1ffdec00327fffaffca5ff483fffd7ffdd0000dfff140,
  0x100002000040000800010000200]

private def axisW20 : ℕ := chunks [
  0x000080001000020012c004180000ffffe0000400007fff7000f20000400008000100001fe7cc0408,
  0xffe4000f7fff70003dfffec000e7fff900039fffe400098000100002000040000800090004e00004,
  0x039fffac00297fff10008a000f40008800170004a0002c00158002f00129ffee400517ffbb00125f,
  0x010000a00004000280000ffffe0000400068000100019ffffbfff980001000220000c00097ffed00,
  0xa7fff1000d6000040000800010000200004000080000ffffe000040001800010000600003fffe800,
  0x3ff557ffb5000c5ffe6400517fdaeffc7e023bc02ec7ffed002c9fff7c00827ffed00149fffa4004,
  0xff5b402b27f525004620000400008000300001ffff400007ffecfffc9fffdc000c7ff99000ca0069,
  0x00d200b03ffb88001b00225ffe7c01227fc29010d20096c04068113d018a20397bff63802630030d,
  0x003019fe00004000080003000020001400008000700001ffffbffe47ffbeffd1dfd254044e7fe810,
  0xf77fffb0000200004000080000ffed5ffffc0000800010000200004002680027000020000c000080,
  0xd400197ffbb00015fffec00028000300015ffff400018000500015fffd40000800010000200003ff,
  0x20001c0010800170004200014000e80004fff8a00013ffe58001afff9e00063ffda8001300065ffe,
  0xffffe00014000080003000020000bffff80008ffffe00013ffff8000500012000540004800050001,
  0xfff100085fffb400197fff7000020000400008000100002000040000800030000200004000080000,
  0x01e7ffc4ffe9e0033400157ffc2fff5a0008c00598006d0051dfff9c00557ffe9000d5fff8400277,
  0xccc00ce7ffa0ffeee0063bfdaa80079000020000bffff80009000020003400048002700012000a40,
  0x45ffa3400157ffeeffd45ffa340006800defff12008b3feeb8065700626023dc048c8084cff5ae00,
  0x10000200003fcf5808590000200004000180001000020000bfffd7fffeffffdffffbffff7ff47002,
  0x80001000120008c00008000100002000040024800790000200004000080000fffea001c400008000,
  0xffe480088ffffe0004c000080011000020004400018000effffe000a3ffff8002500002000040000,
  0x001c00028000d0000e0003c000d8002500036000f4000d800330000e00024000780000ffff20005b,
  0x0020000c0000800030000200004000080003000020000bfffe80006ffffa0002bfffe8000b0000a0,
  0xf3000ba0029400248006b0006e0016c0017800470000200004000080001000020000400008000100,
  0xc8000efffee000bbfff080009000f9fff33fff380006fffbe000fbff817ff09013460115c0057800,
  0xc036a8054d0075a000dc007780058ffe2e0076bfdf8800d3000020000bffff80008ffffe00033fff,
  0xfffbbfff67ff70ff91a00903ffc78001d00181fffec00058007cfff9a00463ff38803b70027a0103,
  0x000200134000e800010000200004000080d470000200004000080001000060000400028000100001,
  0x006ffff60000400008000100001fffc3fffd80001000020000400007ff6effff6000040000800010,
  0xff7fff50001e0000bffff8004efffb5ffff3ffff7fffeffffdffff3ffff7fffeffffe0001bfffd80,
  0x13fffe80004ffffa00003fffd7fffeffffdffff3fffe7ffe0fffe5fff6bfffc7ffdeffff1fffe3ff,
  0x20000400008000100002000040000800010000200003ffff800010000200004000080004ffffa000,
  0x000b5fee03ff4e7ff70fff79ffeb3ffeb7ffbefffcdfff3bfff57ffd6fffde000040000800010000,
  0x0000ffffa00003fffd80002ffff200023fff6800050000dfff8c0000800050000dfff5bfffa80055,
  0x02a7ff9b0021a001f400ae801bf002c5ffed40026800530000dfff6c00357fef2fffe20000400008,
  0x00400007ffff0000200003ffff7fffefffbdfff4bfff27fffcffffdfffcbffff8000300049fffbc0,
  0x6200004000080000ffffdfffbc005480000ffffe0000400007f75d0176e000040000800010000200,
  0xd00081ffff4001d80007000160001c00038000100002000440023800010000200004000080069001,
  0x800450002a000ec00097ff89000a20000c00007fff100029ffdb40022800050001e0000c00077fff,
  0x00017ffff00005fffec000c7fffb00011fffec000480015000720002400048000b000160010c0020,
  0x011c001a8000100006000040000800010000200004000280001000020000400007fffd0001e00004,
  0xf89fff7c00097ffbd00015ffbabff8380a410070a0049c005a800ab000a2001cc00248006b0004e0,
  0x3f00301ff30c002a8000100005ffffc00047ffff00019fffe400077fff70005dfff5c000b80088ff,
  0xf80098ffede00024002e7ffdd00195ffb340161800d3005ae0153401fe803c8fffde002c4002b7ff,
  0x409598000100002000040000800010000200004000080000fffe1fffbbffc67fced00505ffe64000,
  0xfffd40000800010000200003ff987fffd0000200004000080001000da000ac000080001000020000,
  0x00b5fff8bfffe7fffeffffa0000400077fff90001dfffe3fffd80000ffffa00004000080000fffc1,
  0xffcffffdffff3fffe7fffcfffc1fffc3ffea7fffafffb5fffebffeb80002ffff20002400027fffb0,
  0x0080001000020000400007ffff000020000400008000100009ffff400027ffff00009ffff400027f,
  0x23ffd37ffd8fff69fffb3ffe57ffeafff9dfffd40000800010000200004000080001000020000400,
  0x5fffe400047ffef000020003bfff37fffd0000200033ffe17ffd5000920016bfdcd7fecaffec9fff,
  0x001860023bffda80025000520000bfff980030ffef5ffe8400008000100001ffff400007fffd0000,
  0x000100001fffc400038001f000020000bffee7ffab0000200043fffc80024fffae001cc001d8009b,
  0xffa800770000200004000080000ff3ca0211c0000800010000200004000080001000020000400008,
  0x03400018000d0000600034000480025000020000400008000100096001fc0000800010000200003f,
  0x32000cc0003800090001e00003fffd80016fff9a0021bfffe8002affffa0009c00018000d0000600,
  0x2ffffe0001bfffe8000affffa0002c0002800050000a0003400038000f000320008c000d8003b000,
  0x8000100002000040000800010000200004000080003000020000c000080001000020000c00008000,
  0xffef8003cffe05ffc4c04b08044100152003bc002c800a30008a001a4001a8005b0005a001140000,
  0x03440000800030000200023ffff8000cffff20003bfffb8002efffc60002c003f7ffccfffd200023,
  0x016001f3ffe680116ffce600ecc009d8040b00da20151c01d880039001e600173ff8d801dcff7ea0,
  0x0100002000040001800010000a0000400007ffeefffd9ffdbbfe528026afff220007c00517ff9f00,
  0x08000100001ffdb3fffe80001000020000400008004d0003e0000400008000100002034e40000800,
  0x3ffec80006ffff60001bfffd7fffcffffdffff400007fffcffffdffff400007fff0ffff600004000,
  0xffffbffff7fffcffff9fff83fff97ffdafffedfff7bfffc7fff8ffffdfffd4000780002ffffe0014,
  0x000200004000080000ffffe000040000800010000200013fffe80004ffffa00013fffe80000ffff5,
  0xfaafffa9ffef3fff27ffccfffd1fff53fff780001000020000400008000100002000040000800010,
  0xfc80008fffda0001c00037ffe1000020001c00037ffd6fffea0015c00307fb5cffd1dffdb3ffdd7f,
  0xdc00ae7ffab000a20014c00037ffdd000d1ffbe3fff6800010000200003fffe80000ffff60000bff,
  0xdffffbffef7ffdb00015ffff400007ffe2fff8e0000c00127ffef000a9ffe7400848007b002b6006,
  0x000da00004000080000ffffdfe77c045380001000020000400008000100001ffffc000080000ffff,
  0x00010000a000040007800010001e00004000080001000020011c003880001000020000400007fff3,
  0x009800050001dffffc00027fffd00011fffec00067fff900049ffffc0004800010000dffffc00038,
  0x00400008000100006000040001800010000a0000c0001800030000a0000c000280005000160000c0,
  0x2a000040000800010000200004000080001000020000400008000100002000040000800010000200,
  0x700009fff7c00107ffb2fff66009cc009a800230008e0004400178000d0003e0002c000d80009000,
  0x7fd65000de00004000080001000060000400017ffff00005ffffc00067fff30000a000b3fff27fff,
  0x001c80007000a5fff74005d7ff03004da0038c01628045d006ce006ac0021800a30005dffdd40094,
  0x000400008000100002000040000800010000200003fffb7fff6fff4dff89c00757ffc70001a001ac,
  0x00200004000080000ffee5ffff40000800010000200004002680017000020000400008000101b2e0,
  0xfd00009ffff400067fffd0000200003ffff800010000200004000080000ffffe0000bffff8000300,
  0x08000100001ffffc00008000100001ffffbfffe7fffcffff9ffffbfffe7ffff00009ffffc00027ff,
  0x400008000100002000040000800010000200004000080001000020000400007ffff0000200004000,
  0xfff6bfff57fffafffe5ffff3fffb7fffeffff1ffffbfffd7ffff0000200004000080001000020000,
  0x0001ffffc00007ffff00001ffff400008000500009fffec00008000500011fffdc00008000affecd,
  0xf36fff55ffc03ff5c7feef00009fff23ffe78000100045ffedc005d7ffe100002000040000800010,
  0x0080001000020000c00018001b0008a0005c000380002fffe5fff4bffff7ffe70001dfff0400267f,
  0x10000200004000080001000020000400]

private def axisW30 : ℕ := chunks [
  0x0001800010000200234007380001000020000400007ffe90013a00004000080000ffffdfdd3c060b,
  0xfff400007fff900009fff3c00008000300009ffffc000380001000360000c000c800010000a0000c,
  0x005ffffc0001800150005600014000080005000020006c001080014ffffe0004bffff7ff7d00081f,
  0x010000200004000180001000020000400007fffd0001600004000080001000020000400087ffff00,
  0x8802ff001e20017c00178003affff600064000980026ffff20003c00088000100006000040000800,
  0x400018000100009ffff40001800010001dfff94000c8003cfffb9fffac000a7ffaefffa5ffe4bffd,
  0xffe34007e80045001e20081c00b6801c0fffba0010c00147ffb100135ffaa3ffd980001000020000,
  0x000200004000080000ffff1fffe3ffea7feab002c9fff44000880032ffed60001400107fff500089,
  0xffd0000200004000080001000e6000940000800010000200004098c8000100002000040000800010,
  0x0880003000020000400007fffeffffa00013fffe8000500001ffffc0000800010000200003ff727f,
  0xbbffff80000ffffe00003fffb7fff6ffff60000bfffd8000300085fffa40001800050000a0000c00,
  0x20000400008000100005ffff4000080001000020000400007fffb0000200004000080000fffedfff,
  0xfffda00033fffd7fffcfffe600023ffff7fffd0000200004000080001000020000400007ffff0000,
  0xffff00001ffff400047fff8ffff9ffffc00047fffb0004e00094000a8000cffe51fff33fff07fff8,
  0x01280020ffffe00014000480004ffffa00033fffa80053000020000400008000100001ffffc00007,
  0x00400007fffefffedfff2c00007ffff0002a0013c000080002ffffe0001bfffc80017000160006c0,
  0xe6001d40000800010000200003fcec8088f000020000400008000100002000040000800010000200,
  0x0ffffe0003c000080004ffffe0001c000080005000020001c0023800750000200004000080000fff,
  0x80005000060002c000080011000060003bfffe80004ffffa0002bfffd8000affffa00083ffff8001,
  0x0000800010000200004000080001000020000c000080003000020000c00018000300006000140001,
  0x00740003800190000a0004c000080001000020000400008000100002000040000800010000200004,
  0xfee0002400167ffe6ffff20001bffef8001efff69fff04010b8011300032000fc00068002b000120,
  0x490014e000cbffbe80124ffae6001ac000080001000020000c000080002ffffe0000c00008000cff,
  0x08013afff8e0003c00207ffaf0000e00143ffee800b8ffe0a00994006f802bd0089e00d6c00d1800,
  0x4000080001000020360c0000800010000200004000080001000020000400007fff6fffe9ffe93ff2,
  0x000040000800010000200004000080000ffffdffdcbffff80001000020000400008004f000320000,
  0xfffdffff400007fffd0000200013ffff80004ffffa00013fffe8000affffdffffc00017ffff00006,
  0x001000020000400008000100002000040000800010000200003ffff80001000020000400007fffcf,
  0x007fffb0000200004000080001000020000400008000100002000040000800010000200004000080,
  0x13fffc7ffff0000600023fffc8000100005ffe73fff77ffeeffffdfffdc00007fff900001fffec00,
  0xe0007bffdc800b0fffca000040000800010000200004000080000ffffe00003fffe7ffff00006000,
  0xffffe0002c00127fffefffce00033ffe08004affe79ffeb3ff827fec2ffdee0003bffe17ffccffff,
  0xf9c90123e000040000800010000200004000080001000020000400018000300036000e3fff280006,
  0x00180001000060000c0003800030000e0000400008000100001fffd4003580001000020000400017,
  0xffc00047ffff00011ffffc000180001000060000400028000500021ffffc00017ffff00005ffffc0,
  0x020000400008000100002000040001800010000600004000080001000060000400018000100009ff,
  0x10001600004000080001000020000400008000100002000040000800010000200004000080001000,
  0x7fffd00005fffcc00047ffe0fffca003b40042800070003e0000c000a800030001e0000c00068000,
  0x00337ff1f00042000040000800010000200004000180001000020000400027fffb0000a0004bfffb,
  0x008bfffc8000300039fffd4001f7ffab001a20012c0074801790024a0028c00098003700025fff44,
  0xc1a0000400008000100002000040000800010000200003fffe7fffcfffc1ffd5c00367ffeb0000e0,
  0x010000200003ffff80000ffffe000040000800010000200004002480011000020000400008000101,
  0x180001000060000400018000100001ffffc000080000ffff60000400008000100002000040000800,
  0x40000800010000200004000080001000020000400008000100002000040000800010000600004000,
  0x00004000080001000020000400008000100002000040000800010000200004000080001000020000,
  0x000200004000380000ffffdffffc000f8000100012000040002800010000a0000400018000100006,
  0xfed00061ffffc0000800010000200004000080001000020000400008000100002000040000800010,
  0x008000500001fffec00017fff300025fff43fff67ffc6fff61fff03fffd7fff6fffe9ffffc00047f,
  0xc400008000100002000040000800010000200004000080001000020001c000a7fff7000060000400,
  0x60002c00018000b00002000040000800010000200003fff3800e30000200004000080002fee56032,
  0x00015ffffc000480000fffbe00043fffe80002ffffa00013fff580001000020000bffff800030000,
  0x0001000020000400008000500002000040000800010000e000340001800010000600004000580009,
  0x00480005000020000400008000100002000040000800010000200004000080001000020000c00008,
  0xfd3fffd80006fffd9ffffbffee7ffe50021e0012400138000d0002e000040007800050001dffffc0,
  0xb200153ffa4800070000200004000080001000020000bffff800010000200013fffc8000700029ff,
  0x700031fff74000180014ffff2000bbffde8009f0006a002ac0095800e10015600014001580012fff,
  0x813bb0000200004000080001000020000400008000100001ffff3fffe7ffe8ffed6001ebfff68000,
  0x00007ffff00001ffffc0000800010000200004000080001000020025c00118000100002000040000,
  0x00040000800010000600004000080008ffffe0000bffff8000300002000040001800010000200004,
  0x0020000400008000100002000040000800010000200004000080000ffffe00004000080001000020,
  0x01000060000400008000100002000040000800010000200004000080001000020000400008000100,
  0x08000100002000040000800070000600003ffff800190001e000040002800010000a000040001800,
  0xbffff80006fffe2000a4000180001000020000400008000100002000040000800010000200004000,
  0x0000c0000800010001600003fffd80002fffea00043ffed7fff0fffa5ffefbffe67fff8ffff1fffd,
  0x0001fe70c047e80001000020000400008000100002000040000800010000200004000380010fffea,
  0x001000120000400038000100005ffffc000180001000060000400017fff5000e6000040000800010,
  0x0180001000060000400027ffff00011ffffc00037ffff00006000040001800010000a00014000880,
  0x04000080001000020000400008000100002000040000800010000600004000180001000020000400,
  0xa000040007800010001a000040005800010000200004000080001000020000400008000100002000,
  0x00009ffff4000280012fffedffff400027fff300011fff83fff3800df0010200014000f800030002,
  0x00a500026000e400097ffd1000cdffc7c001080001000020000400008000100005ffffc000080001,
  0xff07ff5d000e9fffac00038001afffce0000c000d7fff50007dffeac006780049001d2005e400918,
  0x04c000080001000020000406fa8000100002000040000800010000200004000080000ffff9ffff3f,
  0x0200003fffd800010000200004000080001000020000400008000100002000040000800010009a00,
  0x1000020000400008000100002000040001800010000600004000180001000060000400007ffff000,
  0x80001000020000400008000100002000040000800010000200004000080001000020000400008000,
  0x0004800010000a000040002800010000600004000180001000020000400008000100002000040000,
  0x0004000080001000020000400008000100002000040000800010000e00003ffff7ffff0004200004,
  0xfd9fff1bffd87ffc0ffff1fffd3fff97ffff00011fffb400187ffff0000200004000080001000020,
  0x01000020000400008000700029fffd4000180001000020002400007fffb00005fffcc00097ffd0ff,
  0x1000020000400008000100002000040000800]

private def axisW40 : ℕ := chunks [
  0x000180001000060000400018000100001ffffc00017ffff000060000400008000100001fe66c0500,
  0x0004000080001000060000400018000100005ffffc00008000100002000040001800010000e00004,
  0x00200004000080001000020000400008000100002000040000800010000200004000080001000020,
  0x010000e000040002800010000a000040000800010000200004000080001000020000400008000100,
  0x17ffff000060002bfffd7ffff00005fffec00027fff0fffe600174001a800030001a0000c0004800,
  0xc00008001500011fffb400147ffab0001a0000400008000100002000040000800010000200004000,
  0xffed400187fff7000060004c00018000100015ffff4000b7ffe1000960006400288008d000d60014,
  0x00020000400008000101de20000400008000100002000040000800010000200003ffff7fffefffe9,
  0x0010000200003ffff800010000200004000080001000020000400008000100002000040000800010,
  0x00800010000200004000080001000020000400008000100002000040000800010000200004000080,
  0x04000080001000020000400008000100002000040000800010000200004000080001000020000400,
  0x9ffffc00018000100006000040001800010000200004000080001000020000400008000100002000,
  0x00002000040000800010000200004000080000ffffe0000c00008000100002000040001800010000,
  0x00030000600013ffff80002fffe60001400007ffff00001ffffc0001800010000200004000080001,
  0x00080001000020000400008000100011fffe4000180000ffffe0000c000080001000020000400008,
  0x013ffff8000500002000040000800010000200003fcca809e7000020000400008000100002000040,
  0x0600004000180000fffea0001c0000800010000200003fffd800030000200004000080002ffffe00,
  0x10000200004000080003000020000400008000100006000140000800010000200004000180005000,
  0x80003000020000400008000100002000040000800010000200004000080001000020000400008000,
  0xfffe80002fffedffffbfff77fff3000d6000a40005800090000e0000c0001800050000a000040001,
  0x007bffe17ffff00002000040000800010000200004000080001000020000bfffe8000500015fffe3,
  0x01dfffd4000080006ffffe00033fff58002f0001a000b4003080045000a9fffe4000680008fffe60,
  0xdb0000200004000080001000020000400008000100001ffffbffff7fff8fff82000e3fffc8000300,
  0x07ffff0000200004000080001000020000c00008000300002000040000800010000200004000080e,
  0x40000800010000200004000080001000020000400008000100001ffffc0000800010000200004000,
  0x00004000080001000020000400008000100002000040000800010000200004000080001000020000,
  0x00020000c00008000100002000040000800010000200004000080001000020000400008000100002,
  0x001000020000400008000100001ffffc0001800010000200003ffff80003000020001bffff800030,
  0xfe7fff2ffff1fffcc00017fffeffffe0000bfffe80008ffffa000040000800010000200004000080,
  0x04000080001000060002bfffd8000300001ffff3ffff800010000200003ffff80002ffff5ffffbff,
  0x200004000080001000020000400007f995013c200004000080001000020000400008000100002000,
  0x000060000400017ffff0000200004000080001000060000400037ffff00005ffffc0001800010000,
  0x00010000200004000080001000020000400008000100002000040000800010000200004000180001,
  0x00280001000020000400008000100002000040000800010000200004000080001000020000400008,
  0xffc00017fffb00005fffc3fffa80057000620000c00068000100012000040003800010000a000040,
  0x51ffeac0006800010000200004000080001000020000400008000100005ffffc00018000affff5ff,
  0xeffff20000400057fffd0002dfff840025800190009e00234003580053000020005400047ffef000,
  0x8000100002000040000800010000200004000080000ffffdffffbfffa7ffb90006dfffdc00018000,
  0x000080000ffffe00004000080001000020000400008000100002000040000800010000200004076b,
  0x00040000800010000200004000080001000020000400008000100002000040000800010000200004,
  0x00200004000080001000020000400008000100002000040000800010000200004000080001000020,
  0xff000060000400018000100002000040000800010000200004000080001000020000400008000100,
  0x08000100002000040000800010000200003ffff800030000200004000080001000060000c00027ff,
  0xc000180004ffffe00003fff98000500001ffffc00017ffff00006000040000800010000200004000,
  0x00004000080001000020000400047fff90000600003fffe7ffff0000200004000080001000020000,
  0xff52001fbffd780078fff5a001b40008800eaff36a02414000080001000020000400008000100002,
  0x030ffeb200073ffa6800fcffee20034400b08002d0012e001cc0043800790030e00633ffd180094f,
  0x047ffe9000060002400018000900011fff7c00048001d0001200073fff07ff90fffe2000bbfff980,
  0x4bff6980228ffe42005e400007fffd000020000c00008000300001fffe3ffff80004ffffe0001400,
  0xe0089c04187f876ffce6008c3ff7e8026cfeb1dfe1bc0a3c81370ffaee01373ff16803c0ffd66009,
  0x00d2e01d1bfb228136cfb8660210c00007fffb0001dfff7bfff97ffd6fff41ffc5bffe87ffcaffb8,
  0x25b8ff2ba0072c079e80347000b200a73ffb8804c2fe922055fc01a280e3b0699a0866c23c67f399,
  0xfe17ffa0fffaa036b400018000300005ffff400067ffff000360000bfffd7ff1cffde5fee1be69b8,
  0x5bc00247ff2100001fff83ffbb7ff6100009ff21c00c580054fff5e0015bffdb8004cfff820014bf,
  0x11fff8400247ffd700045fff640012800310011e000a4000c800350005200604005d801a70009600,
  0x10000e000040001800010000600004000680003000060000c00017fff90003dffff400027fffb000,
  0x800e8ffea600d5c006c829d700f0201d8c007b804670007200d74001b802b30001a008cc00188000,
  0xfea0800010001dfffbc002680003000da0009c00917ffe10028a0053bff197fb9500b0e0034bff11,
  0xff7bffcb7ffc10000e00ef3fdd98017f00539fb513fbda7d48d01575ff6ebfda38048afed6a03c0b,
  0xffdffffc00028000100005ffff4000280005000f60024400cf81c5afd30600efbff777f6a2ffb95f,
  0xb10006e0024c00258017100325ffe8c00457ff9b00109ffeac00467ffb1000edfe6ac04887fffeff,
  0xe800090003a000c3fffd7fff900049fffec00137ff8f00071ffd44007b7ff7300199ffd2c0059800,
  0x4000180000ffffdffffc00027ffff00009ffffbffff80003000120000c00048000cffffa00024000,
  0x061040a7e7fdc900a65ff9a401bf7fe9300501ffc2400f87feff0035200004000080001000060000,
  0xffc5fffcbffee7ff9affe39fff4bffeb7fd6b00502021fbfc247fe23004e9ff7fc00717f4daff026,
  0x76101c1200044025b828ad02ec612053f8b08048300e1dfdd8c08477e2a9008f200003fffd8000cf,
  0xff8001f00009fffebff947fefeff8f5f3db413507f995003aa03bbc00ef800490033dfffb401317f,
  0xabfe4d80187000adffedc00317ffb3000a1ffec400287ffbb01b660000c000180000ffffa00033ff,
  0xa000d40011800210005e000c400a9800a30034a0013c00b68004b001c9ffe3bffe47ffaaffeae000,
  0x000060000c000180003000020002bfffe80004ffff600023ffee8002efffb20008bffec80024fffd,
  0x00ad0086a001c401bb8000f0050a000f4012780009000020000c000080001000020000c000080009,
  0x0158011efffbe004ec00ce7fde6ff6a6016bc008b7fde9003820028401f78012704d4a018c4038e8,
  0xaabfbc48005cfa8320326bffbf7fb7700731fe48c04c580077000020003bfff78004b000060019c0,
  0x06001c40043800cf034f5fa2fc01c77fee4fedc9ffbf3fff68006effeae0082400ad802050086a02,
  0xffffe00004000080005000060000bfffc80001000]

private def axisW50 : ℕ := chunks [
  0x005e7ff67001720029c00208008f000a20058c00b27ffa900119ffe7400457ffff0020dfe6a40487,
  0x002bffff800090003600024000d8002affff9fffe400117fff900045ffe34001c7ff57001c5ffddc,
  0x002000040001800010000600003ffff7ffff00009ffffc00027ffff000020000c000480003000120,
  0x13001fdfd3e3fc2f8165b027bdff70402787fe67006a9ffa5c012f7ff07003b1ffc0400c98000100,
  0xd80000ffff60003bfff07fff2fffb5ffe6bff8e7ffd4fffa1ff60c014380876ff0b5ff8e4013c7fe,
  0x400d87ffe300521fdcbc074b8005300afa0a6140c0f847c6fe37e012f403927f76d02185f894c025,
  0x00003fffe8000affffe0007400017fffaffe49ffbebfe317cf9d05045fe63c00f380e3affee20012,
  0xfeedfffd3ffed7ff82ffeba00033fe3d80183000a9ffebc002c7ffb4fff65fff2406da8000300006,
  0x044fffae0008bffec80025000460020c00138001b0006a000ac00be800bb0035e0012400bb80044f,
  0x0080003000020000c00008000d000060000c000180002ffff200073fffe80004ffff600023ffef80,
  0x6401b9800db0532201ce403b6800e3008da000fc01b68002b005660004c011f80027000020001c00,
  0x20003bfff78004d00006001ac001380122fffc20051400ad7fe20ff71201634006e7fe1500229ffe,
  0xfff56001cc019e7fd050041e0111bf7b57f984fa90e02c4bff0a7fb4f008a5fdcdc06eb7fded0000,
  0x0005000020000bfffd800030000a001e4004780173037d1fa42401db7fee8feda5ffa13fff07ffc4,
  0xfb5800b900156000fc004680051002a2005f3ffd18008afff3a0020bfcd28091cffffdffffc00008,
  0xffc00038001d0000e0006c00157fffeffff200093fffd80026fff2a000fbffaf800eaffefe0030bf,
  0x020000c00008000300001ffffbffff80004ffffe00013ffff80001000060002400008000900015ff,
  0xafe9d1fe0540c1981492ffbde0145bff408036cffd56009bbff8b801e6ffe1e00674000080001000,
  0x7fffb00019fff83fff97ffdafff35ffc73ffe87ffd4ffae2009dc043c7f84affc52009b3ff0b8010,
  0xfff08029efee3203b140030805a3053c606194240c7f1910096a01c53fba1810d6fc3fe013640000,
  0xfff400067ffff0003a00013fffd7ff28ffdfdff18be79882658ff3220074c07848024500092006db,
  0x07dffdd3fffa7ffd8fff09ffd7c00067fc8b002de0016bffd880058fff7a036dc00018000300005f,
  0xe100089fff6400107ffd9000460008c00408002700032000cc0014801770016e0069c00208016f00,
  0x38000100002000040001800010001a0000c00018000300005fffe4000e7fffd00009fffec00037ff,
  0xbffc78037f002360a00c0350807470018a0115c00148035d0003a00a9c0003802350003e00004000,
  0x0000400077ffef000960000c00358002700241fff8c00a08016affc5dfee1c02cc800eaffc3e0044,
  0xff7dffeb400338034eff9ba0080402127ef1aff291f5104059c7fe1cff6ba011d3fb9280e1effba6,
  0x0010000a0000400017fffb0000600014003a8008d002e60710bf546803b6ffdf5fd88bfe107ffe0f,
  0x777ff6b0018dffd240059800af0007200254002580183002f9ffff400827f99f0121dffffbffff80,
  0x0c00048000cffff600024000d8000900036000c3fffc7fff900045fffe400127ff8700065ffd1c00,
  0xe000040000800010000600004000180000ffff9ffffc00027ffff00009ffffbffff8000300012000,
  0x004fdff7f4006c7f4e6ff0ae05a540a2d7fd9f00a21ff94401b47fe81004e1ffbec00f27fef30033,
  0xe2f3008be00003fffd8000cfffc1fffcbffed7ff98ffe39fff53ffe87fd7b0051e021f3fc2b7fe31,
  0xfa78004700331fffbc012b7f77501bbe00014024a8285b02e4611f43f8c48048b00e3dfde1c083e7,
  0x00c000180000ffffa00033ffff8001f00009fffebff927fefaff8f5f3f44141c7f995003d2038cbf,
  0xaa0028c00d380051002de0013400737ff90fff95ffeabffab8002aff92e00623ffd87ffc301b6e00,
  0xaffffa00013fffd80008fffba000bbffec80022fffb200093fff680035000460008c001780031002,
  0x8003f004a20002c00008000300002000040000800030000200024000180003000060000c00008000,
  0xfdaa805ab00225ff79c00e0800a1007da0046c137a8064f00e4a002cc021c80075006f60004c0143,
  0xedd401c97f927012f6001ec00008000efffde0012c000180069000560047bffef8013d00335ff793,
  0x71dffb8bfb837ff78fffda001c3ffab8020d002ae00834021b80ab2fef36001abea1480c92ffef9f,
  0x8eff34202463ffff800010000200014000180002ffff2000040001800710010e0033c0d357e86d00,
  0x88002efffe6000c3ffac8001cffe9e003f3ffb8800d1002c6000b4004c800730010e001e400c2801,
  0x3ffff8000500011fffa4000180009000060002400047ffdf000120007400048001cfffc1ffe43fff,
  0x00f0bff5a80254ffdaa008abff908017b00001ffff4000080003000020000c00007fff8ffffe0001,
  0xff9dfff2bfee28022701065fe1d3ff388022effdfa009b3fac67f8690294a04e0bfebd804e0ffc5e,
  0x1a308f31fce54034b80746fec8204dbbee148084700001fffec00077ffdefffe5fff5bffd07ff16f,
  0x797fb84f9a6209623fcae801c901e9e00e34002c8029cffee20130bfa47815830068e038f41a6c82,
  0x7bffbd7ff6300009ff24c00bd80db5000060000c00017fffd00019ffffc000d80002ffff5ffc73ff,
  0x1fff640011800310011a0009c000b800350004e005ec005b801a10008a005ac00217ff2100001fff,
  0x0000600004000680003000060000c00017fff90003dffff400027fffb00011fff8400237ffd90004,
  0x289900e0e01d0c006e804570005200d3c0015802a90000a008a40014800010000e00004000180001,
  0x02680003000d60009c00917ffe3002860056bff1e7fb9500b2200373ff15800e6ffe9600d8400858,
  0xf2bfdca8017500505fb413fbc37d459015b1ff703fda9804a6fed4e03cebfe96800010001dfffbc0,
  0x05ffff4000180005000ee0023c00ce81ca4fd56a00efbff7e7f616ff7c5fff7bffca7ffc2ffffe00,
  0x5023d603f3c07b780480fffa601873fd2b7fdc300661f709417b57fffeffffdffffc000280001000,
  0x7ffb9001adff95c014a7fdc500711ff75c01d780149005b2006c401d28027d0093e03f6c066f8118,
  0x0a5c7ffff0004dffffc00127ffff0005600044002780019000b60005c002f7ffd90010dfff440057,
  0xf3cbfc3580671019d9f17f3de15b9fe32c8be166042520831a7062b609cf40fb881d950363e06574,
  0x691ee0ac109b8000500165ffd7401ca7ff8900aa5ff93404ac7fba302641ff78bfca080e9f01789f,
  0x44feb520037406737f9af04045f6f54305a822a50f036250b4449981e91041520407bfe707eee503,
  0x47ffff00011fffd40009800a8fffea00514004080014ffde9ffae3f99e7d6af02f7dfeb44007b801,
  0xbfe607ffceff7fdffb13ed0d7f5a6fac1e023abee23806ad04d35fd14401988065f014c1ffb642d2,
  0x0002bffe4800030024dff1a400367fffd00109fff3c01517f8cd006fdffbec01b67fec0ff341fbbd,
  0x520e01bcbe0747ff98f94060190beba37fe1cffff1ffd73ffff7fff6ffffdfffc400067fe98fff8e,
  0x8bf007e1fc9bc01488058eff435fcf1c01a88064cfe92a009ac12de83088a04cde39f3b7ea7f4e6f,
  0xd68a18b0656202fa414c780e2afd266101a3ba6880d1effffdffde400427fd3f0007dff03c008a7f,
  0xebff0f7ee52f7f060ad63fbd38023d0068dfadcc009980f96ff26e08a0be780876db0611222aa46e,
  0x10000a00023fffd7ff8f000f5ffff400978008500065ff9]

private def axisW60 : ℕ := chunks [
  0x00178004d00156003d400ca7ff73002e5ffe4400c380015002ce0031c00747fcef00815fd61c05df,
  0xfffc00057fffd0002a0000c00067fff90003dfff940023800010005a00024002380015000f5fffbc,
  0x8960022401eb80125003620020c0142800b300342000040001800010000a0000400047ffff00011f,
  0xeefffae001ac008d7fea2ffee600ff3fdf57ff04fffcdfdcd404f57fa6cff0060a0bc0a808021b00,
  0xb941c71ff86118040fbc8314501249f6a7c289b74231041460000c00027ffff00021fff9400187ff,
  0xbfefc7fdb2fccade55dc0c107f38300262061e41168801c9030ddfd3341c627b66317246121bc6e6,
  0xffe5400278006500b11ff9bc01727fda7026d60000400078002effffe00044000d7ffaafff7dfff5,
  0x0041fff5bfffb7ff8effff5fff9bffed7ffdeffe69ffabbffd37ffc6ffce5ffefbffd07fed700015,
  0x0bf00001fffd400007fffeffffdffffc00027ffe500005fffdc00028000500035ffef400047fff50,
  0xe8801f70136dff6a3fc8e7fe16ffb6a015bbfe7f801f8ffca60081bff7580118ffe3a007abffee80,
  0xd43ba87f52700001fffd400077ffd500015ffebbffcf7ff36ffe8dffc0bffc38023500b79fee23ff,
  0x9f89b3ff747eebd01131f5a0c181d77f06f8fe5d682397f87526b026b5f667bef6b800bd02959f48,
  0x00005fffe3ffee7ffff00005fffac00318003900036002bc005c810410426a05fdc018980118ff63,
  0x001cfffc20003400708016d00066001dbff5f800e4ffe5600383ff738009f001160035bfa4c80c3b,
  0xfff80004ffffa00043ffff80007000060001bfff480040ffff60005c00098000f0005e0015400118,
  0x333febe801daffd5a0076bff99800f4ffd72003abffd37ffd9000020000c000080007000020000bf,
  0xce00043fff17ffd500186002ec0022800eb00791ff51c0030800e6fedda02403fde47fe92ffe1e01,
  0xb08e36365ec9cb98f98307dba08dec190080aa8fbc5a13dd3a4c581e17000060000c00037fff6fff,
  0x7ffb4fffa1ff693feac7e64ef3dda10103f9c18031900ca9f8d1400dd817ecfea060de9bdc238b50,
  0xfffa80038ffe9600424007b800a30001a0178bff4581401000060003c00157fffb000120006bffce,
  0x0063ffe08001efffbe0001bfffe7ffe6fff49fff1400007ffe500011ffcf3ff647fe7cfffcdfff03,
  0x47dfff7400fa8001d0027600003fffb7fffeffffe00004000080004fffce00014000380002ffff20,
  0x25001f6017b3fd2e7feab0024602793ff347f7f0ff1120823c098c800ed00806001a40242800f300,
  0x67de3effeea04693e9de870fcfee7200003fffb8000afffd20002bffe57ffa8ffe6dffbfbffa97fe,
  0x3fadc80316ffef6029d40c2b7fef4fde56021b3ebbb82e9cf050df244bae717371ceaf860665beb1,
  0xffc8c002d7cf2b01dea0000bfffc7ffe1000020002bfff5800710008200084007b80107020820653,
  0x003a001d4016d800150003a0004c00108074b0139a00373ffc9800cefff3200ebc01ae7fefd000b1,
  0x009000b1ffffc00057ffff00015fffac00477fffb00021fffec00087ff2300411fffc4000d7fff10,
  0x767e0b0fccd1faf8bfb34853e104fb2013ec0480803e0ff629fefd4025a803e6ff6f5ff0a4025180,
  0xc3e47b7ffff00045ffffc00227ffcb0011dffd84002d800e90037dfe0a4045a80a98ff265fe59c03,
  0x20011400ce7fff3004b5fdddc06bb7ff35007960a44c09f484af2fe33a00cd402e07f74501dedf6a,
  0x0000dfffec00017fff8ffffa00023fff97fff6ffd61ff9f3fde57d07d0a92dfe1fc01ff7ff82f873,
  0x0000fffd5ffffbfc447f78affe66002abffa2800aaff9b9ff8cc007b80019001aa0000c19a780007,
  0x0017fff90002dffe2c00037fff10000dfffbc006a7fe350001dfffd400067fff4ffef5ff65bfff48,
  0xde3ed157f274ff829ff47bfdfb807c50073dff5f3fe048060d006f5ff36bfffc7ffb500005fffec0,
  0x21ffe9c00117ff5f00031ffb1bff6f7fe7500a09fe97c00147fdd100929ff01c0e6081bbd00ad9ff,
  0x0ff1fa042f4030a8123503c9206a6c07b78007900bf200e7bfe2c80a7afeb920fdc400027ffdd000,
  0x80007000160001c00008001300021ff81bf7a07e462ffdb9ffad408218332f000660086bff92804b,
  0x000c7ffbb0000a00103fffd800b0ffe02001bbff5580194ff2b2021d3ffff7ffff00015ffff4000a,
  0xfff3ffff8000afffee0006400017fff1000020003c00058003100025fffa400098002d000ba002ac,
  0xc160142bff46803a6ffdae009b3ffb080274ffee20078400007ffff000020000bffff8000900001f,
  0x26fffc60008400028009effec60021c010e7fedcfff02001c3feaf8009eff849ff3ac0c3881472ff,
  0x1822a706c160a86409d1803cf0102a0092bfcc280e34fbf7a00d0c000080006ffffe00053fffb800,
  0x3ffff7ff86ffee1fee23f55680f9cffa72002fc01587fb130009e00fdbff2280912fe75e078a4058,
  0x0006c0001800770007a0076c003880240fff4e0372400008000300005fffec0009800010003e0002,
  0x00020003bfff97fffb00031ffff3ffff7ffe8ffff9fff5c00207ffcf00021ffcf4000980007000e2,
  0x4130009a00cec000f801ef00066006940017800010000a000040000800030000a000040007800050,
  0x217ffb700129fffb3ffcd800bd00039fffa3ffd18021f001adff6fbfe888267900d6201b84006880,
  0xbbf83e8007affa05ff1d3ffc0801ccff63a0301400a78000100009fffec000f7ffff00051fffbc00,
  0xe0008c00cd80344ff95e001d3ffeb80137008b9fff9bff39800beff8be011fbfa2c7faf0fe299fb0,
  0x0016a00014001f7ff03000e1fe4b4044980001000020000400037fffd00001fffe3ffff800010003,
  0xffff000160000bfff88000b0006200004000780012fffd2001740057800130005600063ffdd7fffb,
  0x2067ff0f00561ffbdc00f07ff17002e200003ffff7ffff0001200004000180000ffff9fffdc000d7,
  0x014004f7ff5f0010600893ff687ff7d000d9ff57400517fc16ff9a2063ec0a597fe1500a31ffb640,
  0x8204ffc01da8081b00491fe5d407237df890069e0000400037ffff00029fffdc00137ffe30004200,
  0x2ff709faae4075f7fd3f0016a00b9bfe088004f007f1ff90c048c7f3a103c8602c1c115a8364b054,
  0x8002d0004e0003c00ea8006b01be200004000180002ffff60004c00008001f00011ffffbffc47ff7,
  0x000280000ffff600063fff57fffaffff600003ffeb80040ffe7a0003bffe8800110000a001c40035,
  0x0134016180025005520003c01268000b0000200014000180005000020000400008000d0001dfffcc,
  0xf7200243fffd7ffa700172000abfffa7ffab0043a0033bfee67fd4904a3e01894035e800bb007020,
  0x430005dff49bfe3c7ff8d003d5fec2c0624801370000200013fffd8001effffe000a3fff680042ff,
  0x08019d00715ff85400397ffe700142008ebfff37fe6f00181ff15402487f432ff5c9fc4c3f5f07f0,
  0x10000200003ffff80006ffffa00003fffc7fffeffffe00074001]

private def axisW70 : ℕ := chunks [
  0x00048000100012001c400638000d0003600034000c7ffff001620003400178000d00059fdd6405bc,
  0xfe5400697ffff0001e0000400018000100005fffd4000c7ffff00015ffffc00058000b0007600004,
  0xdb9ffe64002c7fdab00249ff163fe7c8197102039fffdc01ea7ff3f003d1ffd9400a37ff8500225f,
  0x0f01e9df74e402488000100009ffffc00097fff700045fff94000e8000500131ffdf400338020cff,
  0x880304ff9060015402297fe19013d5fca8c106f80c2304c060ea5416ea813ef008e202364012f7f9,
  0x4098480001000060001bffff8000f0000a0003400007fffefff09ffdc3fd987e9f301cbdff4b4005,
  0x0006bfffe80000ffff60000bff868004efff9a00053ffe780017001720034400107fffd0005a0003,
  0x05d20001c01228004d0000600034000080001000020000c00087ffff0000a00004000280002fffba,
  0xfe9001e600023ffdc7ffdd002c9ffeabfea17fd0104e6e02394031a801690096e000fc01bf800570,
  0x747ff6300585fe38408947fe69000020001bfffd80020ffffe000b3fff480048fff720026bffdb7f,
  0x1c004e7ffef000ca004bbffec7fdaf0023dfea3403567ee96ff0f9fa82bf1607e8950011dfedfbfd,
  0x60002bfcfc8082100001ffffbfffe80004ffff9ffffc000080003000020009400158025500a65ffb,
  0x000120009c00007fffd000020000400258008100001ffffc000080006fffea001ebfffe7fff50000,
  0x0110fffea002a3ffde80102fff92003040000800010000200003fffc800130000200004000080001,
  0xffa8001afff220017400d17fea8fff620017bffcb800aaffb59ff89404ce8061effffa005c3fff38,
  0x18c07307febd004ba005fbfeb080566fea22008ec0000800010000600003fffe80002fffd9fff93f,
  0x7dffa43fa2d80816ffcfe0018c01888006f0003600453ffcf80248ff84a021d401308081b022a203,
  0x9000560002c000a80007000160343400008000100006000040002800010000e00003ffff7ffc8fff,
  0x80001000060000400017ffeeffff5ffffc00028000100005ffdabffff7ffff00015ffff400038004,
  0x0050800dd0001200203fffe80066ffffa001cbffde80060fffa200004000080001000020002bfffa,
  0x00040007800090004e0001c00168002afff69ffd4c005e8001afff6dffeb40017800a300042011a4,
  0xd1200c84048e8097d01129fecc4018180194fff1dffd3400d17fafd0012a0000400017ffff000160,
  0xfaffffdffffc000180002ffe8e002ebfe5a8002afffb1ffdcc00b68000d001c9ffe14011d7fdbf00,
  0x080000ffffdfffdc003f800010000dffff3fff97f9f50102a00004000080003000020000400017ff,
  0x400007fff9000260000400008000100002000240013800010000200003fffe8004b0010600004000,
  0xffe5400537fdaeffc7e023bc02ee7ffe9002d1ffec400b37ffc5001d1fffe4003180003000820000,
  0x04620000400008000300001ffff400017ffecfffc9fffdc000c7ff99000ca00693ff557ffb5000c5,
  0x01b00225ffe7c01227fc29010d20096c04068113d018a20397bff63802630030dff5b402b27f5250,
  0x0080003000020001400008000700001ffffbffe47ffbeffd1dfd254044e7fe81000d200b03ffb880,
  0x0bffff80004ffed600004000080002ffffe0002400258002affffe0001c00048001301a020000400,
  0x5fff2400188000d000560002c00008000100015fffd4000080001000020000bfff77fffb00002000,
  0x00079fff13ffa7800cd00055fff0bffd58002300166001b401487ffe500151fffb400457ffa9000d,
  0x033300339ffe7bffbb8018eff6aa001e4000080002ffffe0002400008000d000120009c000580029,
  0x0917fe8d00055fffbbff517fe8d0001a0037bffc48022cffbae0195c0189808f70123202133fd6b8,
  0xffbfffd7fffefef4a02e7c0000800010000600004000080002ffff5ffffbffff7fffeffffdffd1c0,
  0x02000040006800390000200004000080001000c60032bffff7fffeffffdffff3fff7800c8ffff5ff,
  0x1015b2014e400508012d0016dfff2c003780001000edfff5c002280008fffe20009c000080001000,
  0x80000ffffa0000bfff57ffe6ffff20006bffbb8008500381ffa63ffcc8007cffe7200063feb77fe2,
  0xfe93805c900276012cc067f808b901d39ff7ec00d480174ffba201193fbb2800d500002000040001,
  0x000c00007fffeffffdfff33ffe27fee4feab602393ff4a8006d0054dffbb4000a800b8fff96005bb,
  0x02a0000400018000100006001c4002a7ffff00011ffffc0004812850000200004000180001000060,
  0x4affff5fff94003180016fffda0000400008000100001fff9bffff80001000060000400017ff2700,
  0xf7ff9d00139fff6400037feaaffd29fffec00078064b0032e003bc00238005b0003dfffb4003c800,
  0xbffb380098ffd4600793fe508000100009ffffc00067ffff000260000c00168000b00069fff7c000,
  0x00193fffd7fe52ffa41fffebffee80006fff8a002cbff627ffd2ffe9dff31bfef57fb61001e5ffdf,
  0x0011fe79c042d80001000020000400008000100002000040000800010001600034001f80360ffef6,
  0x0090004a000040000800010000600124003d80001000020000400017fff5000e5ffffc00027fffd0,
  0x84809a3008b2002bc00798005b0014e00124003580033000e6000ac002c800010000200004000080,
  0xfc00047ffff00019fffe400077fff70005dfff8400048007cfff95fff9c00037ffdd00081ffc0bff,
  0x1ff9c401db8013d0081e01b5402a6803ad0006e003bc002c7ff17003b5fefc4006a8000100005fff,
  0x0000200014000080000fffddfffb3ffb87fc8d00481ffe3c000e800c0ffff60002c003e7ffcd0023,
  0xfffb00001ffffc0000800010009a0007400027fffd00009ffff406a4800010000200004000080003,
  0xfdf7ffe6fffadfff9bffee7ffed0000200004000080000fffe1fffec0000800010000200003ffb67,
  0xfb4000280006fffc600004000280006fffadfffd4002a8005aff701ffa7bffb77ffbcfff59fff5bf,
  0x6a00134002980006fffb6001abff797ffef000020000400007fffd00001fffec00017fff900011ff,
  0xefffa5fff93fffe80000fffe5ffffc000180024fffde00153ffcd8010d000fa0057400df80162fff,
  0x100002000040000800010000200003ffff8000100001ffffbffff7ffd]

private def axisW80 : ℕ := chunks [
  0x000080001000020012c003f80001000060000400007fff5000f20000400017ffff00009fe78c0425,
  0x258c0220800a7001e200154005b80043000f2000d400288002d0007a000040000800090004a00004,
  0x011ffffc00067fff90001dfffdc00177ffe300016001fbffe67ffe900011fff6c00207ff02ffe260,
  0x7300766004ec0205806d100a8e00ec4001c800f3000b9ffc6c00ee7fbf5001a20000400018000100,
  0x0800050000200003fff77ffecffeddff29401357ff910003e0028bffcf8000b000f9fff34008b7fe,
  0x400008000100001ffffc00268001f000020000400027fffd01a7600004000080001000020000c000,
  0xfff43ffe17ffe2fff91fffabffe97ffef0000200003fff87fffb0000200004000080000ffed9ffff,
  0x0011fffb4000380006fffc200004000380006fffadfffcc002b80060ff6b9ffa3bffb57ffbafff65,
  0x15cfff5600144002980006fffba001a3ff7c7ffed000020000400007fffd00001fffec00017fff90,
  0xff7ffdefffb60002bfffe80000fffc5fff1c000180024fffde00153ffce80109000f60056c00db80,
  0xcc000080000ffffe00003fbad80bbd00002000040000800010000200003ffff8000100001ffffbff,
  0xa0004c002580025000220012400008000100002000040034800b50000200004000080000fffda002,
  0x00111fff13ffef80012fff720003bff757ff070147e00e64008f800bd0015a000bc003a80031000d,
  0x0056ffe7e00603fe6180055000020000bffff80008ffffe00033fffc8000effff2000c3ffec80017,
  0xfcc8001f00131ffdbc00048005cfffba0032bff66802c3001a600b5402a6803fd00791fffbc00588,
  0x0040000812b50000200004000080001000020000400008000100001fffc3fff77ff8cff9da00a0bf,
  0xedfff83fffa80001000020000400007ff30ffff60000400008000100002001b40015800010000200,
  0x100019fff0bffea80049000b5fee7bff607ff68fff8dffe6bffee7ffaafffe1fff13fff67ffc6fff,
  0x7ff7afff4200004000080000ffffa00003fffe80002ffff200023fff7800010001dfff9bfffe8000,
  0xffd58000100021fffe400127ffd7000e6000ec004d800c30011dffed400128002900005fffcc0018,
  0x000400008000100002000040000800010000200004000080000fffe20001c000f8000100005fff73,
  0x00200004000080047000e20000400008000100001fffcc003680001000020000400007f9df0114e0,
  0xdf00041ffecbffd9802730026e0008c002280011000620003c000f8000b0004600024000e8000100,
  0x780001000020000400018000100005ffffc00017ffff00019fffcc00028002cfffc9fffdc00027ff,
  0xc00297ffdd00175ffc0c0136800e30058a0117401b3801ab000860028c00177ff7500251ff594003,
  0x000040000800010000200004000080000fffedfffdbffd37fe27001d5fff1c00068006b000720001,
  0x000200003ffb97fffd00002000040000800010009a0005c000080001000020000406cb8000100002,
  0xff7000020002bffb47ffd8fffd5fffebfffa7fffcfffedffffbfffb80000ffff2000040000800010,
  0x0080001000020000400007ffff00001ffffc00007fffd000020001400027fffb000020001400047f,
  0x9c00077ffc100099ffcdbffd57ff00ffd71ffbbc00027ffc8fff9e0000400117ffb700175fff8400,
  0x2000040000800010000200004000080003000060006c0022800170000e0000bfff97ffd2ffffdfff,
  0x0008e001d40000800010000200003fff9800750000200004000080000ff3b20223c0000800010000,
  0x001efff69fff04010b801150003200104000580033000120008c0003800150000e0003c000080001,
  0x00080001000020000c000080002ffffe0000c00008000cfffee0002400167ffe6ffff200023ffef8,
  0x143ffee800b8ffe0a00994006f802bd0089e00d6c00d1800490014e000cbffbe80124ffae6001ac0,
  0x0200004000080001000020000400007fff6fffe9ffe93ff208013afff8e0003c00207ffaf0000e00,
  0x100001ffdcbffff80001000020000400008004f0003200004000080001000020360c000080001000,
  0x80008ffff20000400017ff9cfffddfffc3fffe7fff500005fffe400017fffaffffdffff400008000,
  0xfff28000100002000040000800010000200003ffff80000ffff9ffffc000180004ffff1ffffc0001,
  0xfffbfff38000cfff820012bff9e7ffacffe09ffb0bff7b8000efff85fff33ffff8001efff72002c3,
  0x002000040000800010000200004000080001000060000c000d80038fffca0001bffff8000b00049f,
  0x0d0001a00234007480001000020000400007ffe90013e0000400008000100005fdd34060c8000100,
  0xe7ffeb00029ffeb3ffea7ff92fff6200bfc007c8005d00066000e3fff780019000160009bfff8800,
  0x4004d7fea8fff6600004000080001000060000400027fffd000060000400077ffe500032000f3ffe,
  0x000cbffb58000500041fffd400227ff8d001fa00114007880207002da00703ffee8004300051ffec,
  0x26320000400008000100002000040000800010000200003fffc7fff8fffa9ffaac00b27ffd100022,
  0xff8fffe60001bffff7fffaffdc9fffec000080001000020000400398002500002000040000800010,
  0x047fff8ffff9ffffc00047fffb0004e00094000a8000cffe51fff3bffef7fff8fffda00023fffe7f,
  0x14000480004ffffa00033fffa80053000020000400008000100001ffffc00007ffff00001ffff400,
  0xdfff2c00007ffff0002a0013c000080002ffffe0001bfffc80017000160006c001280020ffffe000,
  0x100002000040000800010000200004000080001000020000400007fffefffe]

private def axisW90 : ℕ := chunks [
  0x000780003000220000c000680001000020000400007fff5000d60000400018000100001fe724048f,
  0xffec000280012fffedffff400017fff300011fff83fff2800eb0010e0001c000f800030002a0000c,
  0x026000dc00097ffd1000cdffc7c0010800010000200004000080001000060000400008000100009f,
  0x57000d9fffac000380022ffff20000c000e7fff50007dffeac00688004b001d2005e40092800a300,
  0x080001000020000407068000100002000040000800010000200004000080000ffff9ffff3fff07ff,
  0x40004800010000a00004000280001000060000400018000100002000040000800010009200044000,
  0x00004000080001000020000400008000100002000040000800010000e00003ffff7ffff0003e0000,
  0xffd9fff1bffd87ffc0ffff5fffdbfffa7ffff00011fffb400187ffff000020000400008000100002,
  0x001000020000400008000700029fffdc000180001000020001400007fffb00005fffcc00097ffd0f,
  0x0080000fffea001cc000080001000020000bfce1808fd00002000040000800010000200004000080,
  0x13fff980008fffc1fff9c006f800810000a0007c000180019000060004400008000b000020002400,
  0xe000840000800010000200004000080002ffffe00004000080004ffffa0001400097fff6ffffa000,
  0x000060006bfffa8003efff560033c0024800e9002f20048c005280013000720004bffe880066ffe3,
  0x00010000200004000080001000020000400007fffcffff9fff83ffae80074fffd60001c000d7ffe7,
  0x000800030000200014000080003000020000400008004d000260000400008000100002037d400008,
  0x0040000800010000200004000080001000020001c00007fffeffffe0008400008000900002000140,
  0x81fffe3fffa7fff2ffffe00023fff680030ffffe0000400008000100002000040000800010000200,
  0x10000e00053fffa800030000200004000480000ffff60000bfff980012fffa1fffb3ffe37ffb0fff,
  0x80001000020000400007f72b01962000040000800010000200004000080001000020000400008000,
  0xffff7ffdcfffca0043c0025800270001e00053fffc8000b000020003bfffd8000700005fff9c0071,
  0x0004000080001000020000400017ffff000020000400027fff90000e00053fffa7fffb0000dfffab,
  0x029fffe400177ffbd0013e000d400558012b001c2002ac00028002b00025fff64002a7ff490000e0,
  0x0100002000040000800010000200003fffe7fffcfffd1ffdac003d7ffed0000e00063ffee8000300,
  0x180005000060000c0000800030000600004004b80023000020000400008000102776000040000800,
  0x40000800010000200004000080001000020000400038000300001ffffc000b8000f0000200014000,
  0xfff33fffc7fff8fffedffffc00037fff1000520000c0000800010000200004000080001000020000,
  0x00020001c00087fff5000060000400008000b00001fffec00017fff500021fff6bfff87ffd2fff7d,
  0x0050000200004000080000ff33602804000080001000020000400008000100002000040000800010,
  0xff80002ffff600013fff87fff3000ba000d400018000d0000200024000080006ffffe00013ffff80,
  0xa3ffd58000d00002000040000800010000200004000080001000020000bffff8000300015fffebff,
  0x60000c00008000affffa0005bfff08004b000320014400468006b000a600004000a80008fffda000,
  0x0000200004000080001000020000400008000100001ffffbffff7fff4fff6a000c3fffb800030002,
  0x0006ffffe0000c000080003000020000c00008000300002000040000800010000200004000080ef1,
  0x000800010000200004000080001000020000400007ffff0000600004000080001000020000c00008,
  0x00400018000300009ffffc00017fff30000a00003ffff80000ffffe0000c00008000100002000040,
  0x02000040000800010000200004000080008ffff20000c00007ffff00006000040000800010000200,
  0xf00011ffffc0003800030000a0000400028000100001fe65404f0800010000200004000080001000,
  0x8000100005ffffc00018000affff5ffffc00017fffb00009fffc3fffa80057000620000c00067fff,
  0x003580053000020005400047ffef00051ffeac000680001000020000400008000100002000040000,
  0xfffbfffa7ffb90006dfffdc00018000effff20000400057fffd0002dfff840025800190009e00234,
  0x002000040000800010000200004076b8000100002000040000800010000200004000080000ffffdf,
  0x00ffffe0000c000080001000020000400018000300009ffffc000180001000060000400018000100,
  0x07ffff00005ffffc0001800010000200004000080001000020000400008000100002000040000800,
  0x4000180000ffff9ffffc00008000100002000040000800030000600013ffff80000fffe600014000,
  0x100002000040000800010000200004000080001000020000400008000100011fffe]

private def axisW100 : ℕ := chunks [
  0xffff7ffeefffe6001a400158000b0001200024000080005000060001400008000300005fe65404f3,
  0x00040000800010000200004000080001000020000400017fffd0000a0002bfffc7fffd00005fffdb,
  0x00dffffc00067ffeb0005e000340016800610008a00153fffc8000d00011fffcc000f7ffc2ffffe0,
  0x0100002000040000800010000200003ffff7fffeffff1fff04001c7fff9000060003bfffa8000100,
  0x18000100011ffffc0001800010000600004000080001000020000400008000101db6000040000800,
  0x400008000100002000040000800010000200004000080000ffffe0000c00008000100001ffffc000,
  0xffffc00017fffaffffdffff3fff97fff8fffe60000bffff7ffff00005ffff400047fffd000020000,
  0x000200004000080001000020000400008000300015fffec000180000ffff9ffffc00008000100001,
  0x81303082053cbfee88052affcd600de3ff4a8027affeba00963fcb0809b300002000040000800010,
  0x067ffe2fffe5fff73ffcd7ff1cfffa5fff5bfeb580281010fdfe123ff1180274ffbf2003abfa6d7f,
  0x8bfbb080e0900022012dc14568176309029fc58402418070efeec60423bf1548047b00001fffec00,
  0x9ffffc000f80004ffff5ffca3ff7f7fc7af9eda09a83fcca801d501dde0077c00248019efffda009,
  0x0024e09a9403198071b0015e010d4003c8037b0001e007ac002880ec9000060000c00007fffd0001,
  0xffef000960000c00348002b0023dfff84009e8019cffbcdfed5402d780116ffbd2006cc0056803ef,
  0x1048015b0040a010d405557f789000b9f5064064d7ff7eff6ee00e63fc918098b000ee0000400077,
  0x00c00017fff9000020000c0038800870019e069ebf45f80390ffdc9fdb93ff7e7ffed000ddffd5c0,
  0xe9fd63bfc378147b026c5ff5ec026d7fe3100789ffaec01287f95301415ffffc0000800010000a00,
  0x0ffff60003bffef7fff2fffadffe83ff8c7ffd0fff95ff71c011380832ff0edff9cc01187fef7004,
  0x7ff7100985fd2440abf8034501c760d33410cd8478cfe73201a5c03a37f645026d9f70cc04228000,
  0xfffe8000cffffe0006c00017fffaffe39ffbcbfdc37cd3704b71fe57400e580f3d0068e00164014e,
  0xf88c006e7ff5f006ae0036414ec8078500eca003cc023380037006b6000d4077980003000060000b,
  0xe05ff50c00008000efffde0013400008006d0004e0048bfff0801470029dff8cbfdcb80587001a5f,
  0xcafffbdffe5bffe08000700779feecc00bf8029cfda89fded3ea4680abaffb75fed1c02457f6b501,
  0xf7fffeffffe00014000080002ffffa0001400028007b001220067c0e2d7e98300781ffbb3fb517fd,
  0x4043f7f856ffc62009fbfefb800e0fe9cdfe15c0b4b8144affb420144bff50803c2ff23602873fff,
  0x01c7bfbc38107cfc5e60117c00007fffb00019fff83fff97ffdafff31ffc73ffea7ffd2ffaf600a4,
  0xf32a007a407197ff4f0008e00663fff780256feeea0377c000280495050b605c8c23e87f18900916,
  0x3a90011603ddc00018000300001ffff400067ffff0003e00013fffd7ff24ffdf5ff1ebe7e882838f,
  0x8f7ffdf0027a0066bfef27fb5500b560044bfef3801b30015e00fb4008d826f500ca201c94005a80,
  0x6c00357d42901925ffdfbfdb980392ff24e025ec003e800010001dfffbc002580003000d2000ac00,
  0x20021c006781a6afd0da00e43ff707f706ffef1fffb400387ff570041a0055c01068043701565fde,
  0xff0d20529409ba7fd81009b9fe40c05807ffff000020000400028000300005fffe4000080003000e,
  0x000efffbdfffcbffeb7ffa0ffe2dfff43ffe57fdc50044e020cbfc3a7fe710045dffbdc013a7f58c,
  0x2617f48f02b0600d1c071e834d90434611e63f9ca8069700e8dfd90409b87dc290108e00003fffd8,
  0x033ffff8001b00005fffebff8e7fef2ff709f34c412c47f95d0039203d3c01c68005900539ffdc40,
  0x2a01644006e7fe2b001b5ffd6401b08010b0513601c1c03a0800e301fc20000c000180002ffffa00,
  0x30094dfda9c079d7fd2d000020003bfff78004d00006001ac001380122fffca0051400ad7fe3eff7,
  0x7fefcfec2dfef8bffef7ff94fff85ffffc01e57fb95002ea00a0bf6827f786fa8b202b63fee07fb5,
  0xffffdffffbffff80005000020000bfffe800030000a001dc00478019d03949faad401e0]

private def axisW110 : ℕ := chunks [
  0xff8e7ffd4fffa1ff60c014380876ff0b5ff8e4013c7fe0d00209fd3e3fc2f81677027a9fe3bc05dd,
  0xa6140c0f847c6fe37e012f403927f76d02185f8954025d80000ffff60003bfff07fff2fffb5ffe6b,
  0xe49ffbebfe317cf9b05045fe64400f380e3affee20012400d87ffe300521fdcbc074b8005300afa0,
  0x1500211ffe9401b9800db052c201e3408fa800030000600003fffe8000affffe0007400017fffaff,
  0xb7fded000020003bfff78004d00006001b4001380122fffc20051400ad7fe20ff71201634006f7fe,
  0x3fff07ffc4fff56001cc019e7fd050041e0111bf7b57f984fa90e02c4bff0b7fb4f008a5fdcdc06e,
  0xffffc000080005000020000bfffd800030000a001e4004780173037d1fa42401db7fee8feda5ffa1,
  0xff35ffc73ffe97ffd4ffae2009dc043c7f84affc52009b3ff0880110fe9d1fe0540b2a81a7effffd,
  0x5a3053c606194240c7f1910096a01c4bfba1810d8fc4020136400007fffb00019fff83fff97ffdaf,
  0xfd7ff28ffdfdff18be79882658ff3220074407848024500092006dbfff08029efee3203b14003080,
  0x1c02cc800eaffc3e00413ffcd8037f002360b0b400018000300005ffff400067ffff0003a00013ff,
  0xa011d3fb9280e1effbaa0000400077ffef000960000c00358002700245fff9400a18016affc5dfee,
  0xffdf5fd88bfe107ffe0fff7dffeb400338034eff9ba0080402127ef1aff28df5104059d7fe1cff6b,
  0xe5eb0a0b5ffffbffff800010000a0000400017fffb0000600014003a8008d002e60710bf546803b6,
  0x0377fff5002c9ffeb401427fd3f0128e00ca405428225f0344a0244c159581b3901d7200433fb167,
  0x954037080739006d601384162e7d478ff4c1dd5643e4981f8303d4a0fd33f8fd860a0fcd0e000140,
  0xa5fff9bfffb7fffcfff39ffe2bfba97f6b6fe6ca2984dd4927f9dd058a59aac12e8b7ffad002c1ff,
  0xf010aa02b7bfd4a80956fc001f9a73bb12853b8fbf49fa25c06487fb3d1601600074000a7ff96fff,
  0x8a74ce2971f67821c028adf2f1915f0fcbf7b578a9516eadfa56bfff48007affde200a8c00828036,
  0xffa77f18afdbedfd4b1e4c5ab78ceeb66083b4efd898872ffbca00f23fa2b81c9d0554e00f942aa6,
  0x08340031800d90015e000dc0027800acfdf0a043ec000c8002effe79ffe63ffe67ffe900029ffdc3,
  0x49a0a17c172e8089cfbfda125f3ab4d81ca3000060002bfffe80016fffb200164000e80075002a60,
  0x4efe1622a45bfd2f807770546e06a1400ce81724fea360d98bde108ae6b08d52358ac93a08ef1d04,
  0xe8002100261ffe9400d581c62ffffa0003400147fffd0000600073ffcb7ffd8ffff200374007b83f,
  0xbff788173cf938a22063f97e7fffeffffe0001bfffd8002efffb9fff0c00017fdcafffc1ffed4012,
  0xfe36c01b97b75efa1e1ffb03f7108086cfac160d2dbbc927c952eb639c67a3a4167e3acfc6f1f639,
  0x0191fda9c05f180008ffff9fff4bfffd7fff4fffd20012c00017ffeaffa39ff2e3e7c47d27107d45,
  0xc5900ba9fecac017f7ffff0000e0000c0006800070003dfffc400217ff6900245ffb74018e8006b0,
  0x8d80e36f852600044008b7ff7d0052dff424040980345014ca0316405de80011006f5ff9f402a77f,
  0x4c09a9800050000dfffcbfffc7fff6ffffdfffd3fff37ffe6ffc65ff77c02277adfd12c45fcbb403,
  0x9ff904012e7fe1100005ffffc00008000efffee00043fff1800570012dfff6c011f7ffed000fe006,
  0xfb09df8d44000080003000020004c00107ffe4fff5a002f3ffbd7ff22ffe5e011dc02557febd009d,
  0xffffdffffc0003800050000e0000c00038000d000160034400847fe4309539f5d3c04b27fe0c]

private def axisW120 : ℕ := chunks [
  0x00287ffb900015ffffc00097ffe90008e0005c0037800b90036dffffc00c7800d700281fc8e406c6,
  0x757bf5a580005004b5ff95c03597fc7f0201602c440f2f80c2b02649f24fc09e98001500071fffb4,
  0xb460000400027fff2fffe9fffec00007fff4fffd1fffa3ff2f7fe3100701fb64c542f7f98700fedf,
  0x1b003b600c73ff1e8008d0000a0000c000e7ffd6fffb5fff73ff607ff910013a0000400428018502,
  0x27fd5300325f02cc00057feef001f9ff22c00497f91aff229fbecbffe87f8c705b79fd94c01ae803,
  0xbfb5680c6900005ffffc00038000500002000040002800090001600294005e7fee5028d5f1eb401e,
  0x0072bfe42804ecffb8a00a640167801c1000020001c00018000b0000e0007bfff880042ffece0048,
  0x9d522edf3facd808e4fcfa1fbb93ffff8000effff2000ac00078004d0003e0037bff9780118ffd1e,
  0xfe1000ae00273ffef8136b0000600013fff97fff8fffedffff3fffc7ffe4fffc5ff76bfec980080f,
  0x6580aa301052001a402df8062effdf600eac00807fbd2ffe5e0000c0000800010001dfffdc00097f,
  0x3c008a80143002e20bac3dbbe80718ff92dfe2b3decf80011001c5ffe5c010f7fd9100cf60096404,
  0x60003c00178006d00175fffdc005b7f7790166600003ffff80007000060001c0001800030001a000,
  0x00349ff8c402838023d00d8601edc036d7fe33004d60034400a27ff17004c1ff1cc009d7fff50003,
  0xfffd00001fffebfffc7fffafff2dffe2400e87f55b05635ff6cc01047fb34fe8da0002c00577ffab,
  0xfa3802a4ff2720023400087ffeefffd1ffff3ff9680005000d20012409158000100005ffff3ffff7,
  0xe8400b37fcbd00022003cbffc78023cffa8201c7c016f808db017f60268c00938021f004fdfffdbf,
  0xd202db40000800010000a00004000180002ffffa0000400018003900086009bc03c17f8970021dff,
  0x5005be00ae3ff13801d30015a002440012800c8ffe3a000b4000680037000d6002e3fff9800aafee,
  0x7ffd6fffa600273ff90812f2ffed200393fdb87f2b50000a0012bffed800b8ffea200854007c8031,
  0x00127ffe8fffedffcb3fffe8006d0006a0497c000080000ffffdffffbffff80000ffffdffffbffff,
  0x000c00147ffe9000cdffe940090800a700352005ec00bb7fe490009dfffdbffe17ff9b00065ffc24,
  0x002000040000800010000200004000080001000060000c00307fef4fff65fff93fffe8015f00f360,
  0x090051dffebc00628008500071fff0c00647fe7100086001a4005a7fff10014dfdd7c05d98000100,
  0xb7fff50014dffd6403497ffc30009dffcfbfea88000500085fff84004e7ff4d003ca00344013c803,
  0x400697ffe4ffe61fffec00368002b0256600004000080001000020000400007fffeffffe00003fff,
  0x0022bffff7ffe500019fff0c00297ff32fff65ffc3bff4a7fee6fff35fff5bffdd7fff50003dffe9,
  0x000200004000080001000020000400008000100001ffff3fffe7ffb6fff2e0007bfff980002fffa2,
  0x10]

private def axisW130 : ℕ := chunks [
  0x0045800450019200314005a7ff79000ae00084000a7fff500065ffea400077fff100159fdd2c060e,
  0x0004000080000ffff5fffe400167ffa100669fff8400137ff7affde60000400097fff70005dfff4c,
  0x075fffb3fffe800030000dfffdc000d7ffff000d60008c0990800010000200004000080001000020,
  0xf500029ffe3400037fffb0000dffee400007fffb00009fffcc00067ffdafffd5fff1bffe77ffd100,
  0xe80014fffc20001bfb9780cb900002000040000800010000200004000080001000020000400007ff,
  0xbffea7ff91000020001bfffe80010fffde000c4000b800450009200103fff28001d0001a00023fff,
  0x04ef40000800010000200004000080001000020000400007fffeffffa00043ffe780138fffe60003,
  0x00020000400017ffff0000a0000c00028000b0000e00024000080003000020000400017fffb00002,
  0x00100002000040000800010000200004000080001000060004bffec80004ffffe00013fffd800010,
  0x367bc0d15d2a11ac46b2b927a11de9a08a54142782de101259f820c2476755c5037fa00004000080,
  0x0c000e7ff96fffb1fffe4006e800f707e9dfc33454817f95b011460a8dc0d438019d02e55fd4641b,
  0xdde46be49975b2ce31f1d23dbf1ef7e440fb311ffc040b9b7ca5911771ffff4000680028ffffa000,
  0x000960000bfff57fd1cff971f3e23e92c83eb4ff36a009a3dbaf7d0f0ffd7dfb88404387d60d0699,
  0x082100676029fc060480c49000ae00fcbff568059efe9da0366400047fffcfffa5fffebfffa7ffe9,
  0xffa7ffe6fffcdff8cbfeef8044ef5bfa2588bf9778071701c6df0a54000880118ffefe00a73fe868,
  0x07bfff27ffb90017dffe93ff677fed70082e0101bff7b814a50000a0001bfff97fff8fffedffffbf,
  0x060001c00068000b001a200423ff2184a9efae9e02573ff0b7d84efc6a200003ffff7ffff0002a00,
  0xb0006200044002e80015001f1ffb8c00d27fed70047dfd4ac06b67fffeffffe0001c000280007000,
  0x7fff6ffff9fffe3fff27ffe2ffbb5ff64c00407ceab176f9fd644046f7e7d0fddc5ffffc00097fff,
  0x0008800defff2e00883fec780679004ca0232c0564807d30001a0158c0aac8000300009fffcbfffc,
  0xfffc0003800030000e0000c00018000d0001e0045400a18017105d5deddfc038d7fc8eff159ef67c,
  0x100001f]

private def axisW140 : ℕ := chunks [
  0x542f7f98700fe5f757bf5a580003004c5ff92c036a7fc8d0207a02dd40f7a80bcf026adf1a7c0a59,
  0xbf1c00177f8cd067aa0000400027fff2fffe9fffec00007fff4fffd1fffa3ff2f7fe3100701fb64c,
  0x01600294005e7fee5028d5f1eb401de7fd5d00325f02cc00067fef500219ff1ec003c7f916ff091f,
  0xc8fff6e0075bff4d805bd0044a01cfc0095811f900005ffffc000380005000020000400028000900,
  0xe7fffeffffa00003fffd7fff8ffff5ffe5bffc4801d0feab60ac6bfed68020eff669fd1b3ffff800,
  0x3fc4a80102fff5e0059bfe5e80021001c1ffdd4011b7fc6f00e2600d1c047b818fb000020000bfff,
  0xffd1401567f87b01ac600004000080005000020000c00017fffd000020000c001c80043004de01e1,
  0x0001ffffbffff7fffefffadfff4c004e7ff21025e5ffd9c00747fb70fe56a00044003f80045002dd,
  0xfb2fffc9ffff400af8079afffd60007bff8b80063000220055409578000100001ffffbffff7ffff0,
  0xe880142fed82031dc000080001000020000400008000100002000040000800030000600183ff7a7f,
  0x04000080000ffffdffffc00007fff6fffea0029bffac80692fff820014bff9f7fd51000da003d3ff,
  0x9ffff3ffdb7ff970003dfffd400007ffd100115ffcbbfff08007afffda04b7400008000100002000,
  0x00051ffdebff797fff10017dfdd0406188000100002000040000800010000200004000080000ffff,
  0x001d026460000400008000100002000040000800010000200003fffd7fff900059ffe84019a7ffe1,
  0x000800010000200004000080001000020000400007fff500029ffe3400037fffb0000dffee400358,
  0x100002000040]

private def axisW150 : ℕ := chunks [
  0x0000800010000200004000080000ffffdffff400087ffcf00271fffcc00077ffd4fff21fdcbc065e,
  0x0004000080001000020000400008000300025fff6400017ffff00009fffec09de800010000200004,
  0x005ffebbffd47fa16ff679fade56da7bf88706d5e0c06268eac049d0000200004000080001000020,
  0x1b0001dffd5c0077803aafdf66ec834ea8785cf902c5b74343ffe77ffe70002e0001400078000500,
  0x88003100846011e42b9785fd90daedfad6461b17f0eb02525ffee3fff180009000160001c0002800,
  0xc00037ffdcfffc1ff3fbfe5d7bfd2f5316022544607800d503f1a0000400017fff4ffff9fffec001,
  0x0000bfffa7fffcffff6000c4001880423008f215cbc2fec86d76fd356312abfffd7fffd000120000,
  0xec01fc7cf92ce7fffaffffa00024000180006fffb9fff83fe7f7fcbaf7fa5ea62c044a88f9300002,
  0x00d0000dfffcbff9d7ff3900115fc52f92ad7fffaffff60004400057fffefffd5fffebffcd8004ef,
  0xfffe5fffec000880]

private def axisW160 : ℕ := chunks [
  0x00037fffaffe95fffe400ae800d1e5d3a0003400017fffefffe9fffdc0007800d2fffb1ff28f955c,
  0x004c00017ff4efffee0055c006bf2e9effffdfffd3fff980013001b2001e3fea8f31510000a0001c,
  0x1fbcbb44007380086ffaebcc56bffa67fff9002620032f97497ffd50000e002e400387fd47e62aa0,
  0x1e5f65ff96798ca8019d00]

private def axisBits (i : ℕ) : ℕ :=
  let s := match i / 10 with
    | 0 => axisW0
    | 1 => axisW10
    | 2 => axisW20
    | 3 => axisW30
    | 4 => axisW40
    | 5 => axisW50
    | 6 => axisW60
    | 7 => axisW70
    | 8 => axisW80
    | 9 => axisW90
    | 10 => axisW100
    | 11 => axisW110
    | 12 => axisW120
    | 13 => axisW130
    | 14 => axisW140
    | 15 => axisW150
    | 16 => axisW160
    | _ => 0
  let a := i / 10 * 10
  s >>> (19 * ((i - a) * (341 - a - i) / 2))

private def branchW0 : ℕ := chunks [
  0xfced8084cfee6a019dbfc4980064fed160073bfec480192ffc29ffbabff7e7f1bcfd6ee017ec1849,
  0xfffbffe17fffefff85fff43ffdd7ff6effe95ffdbbffa580090ff7f5ffebbff6a7ffb0ffdae002bb,
  0x465ff133fc247fd52ff81e00003fffd80000ffff600043ffc88000efffb20003bffec7fffefff01f,
  0xdcfe49600ef3fdf37fd26ffc720072bff797e612fbe01fea2400ed7fca500599fff9bffa97fd9500,
  0x27fee2ffcfa00383fcc87fef0ffd15ffca3feb78010efecd5ffdabfedf81014fde46004cbf89380a,
  0xbfff880018ffe660000bfff98001cfff61fffe3ff8d8001cfff660000bffba7ffc6ffe51fffebffc,
  0xfbc14087e77deef56c1fd794047b8008aff9e5fe233f9f27fb1aff56dffe6c03027fd3900dea0000,
  0xad5602503d2e37f3c2e9e3a0a31bc05f964c6e11b2c4d73791e86a52f278df0c1c16047ccd303f79,
  0xfa2fd7aa06a33d85f81a24f649602493cbec80d0cebcca02743b4657e954ea9d9d0a634d8b767a0d,
  0x467959703d221a96c215774b891eb72100f3fb217a0cf117ca002bbec70800f0fd31e003bbf4f17f,
  0xc3ebde82ae0fc152090fc0b937642aef46de2ac3bef579e54da2a2128d406117f7e159ed8f051d30,
  0x200fdbff68803f8ff51a005240149807c30052601efc05007d03301fea0154407f18053f04591f08,
  0xfc8c5f10b3f6107e15cfffda0037bfff6800e100269ff01bffc180180fff0600603ff6c7f90affda,
  0x2fc0eb5c9b93eb301d84180ddfadee11c04de7f14eea5d1eba33f7377c7e4fa4b201d5c02bf7d8e4,
  0x173809bf01ab1f02ec024b80e010293dfe94c18577af9f04eb2044bbe2ce83ceb02e81d0ef3e71f8,
  0x4b4007d7f82efffd60064bffa58022effd39fd4e3ff99802c6ffd9e01093fddf7f45aff98601fcc0,
  0x4196d0bf2cc7f930cfcbde1613c2bc8182af89d1efde3f2357d6cef825212fa40c4c7e12efffb600,
  0x30dc65fce9c72e288c0b1195a107fc155570ff8ec74a0b3ebf3578108c88131f9c237e095b4d0daf,
  0x8036efed1607ed3fb5781f1eff36dfe39bef0785d48fc08a15b140cfd7e35108df61ec641cf38664,
  0xfff1801310be59deb8bcd7a8867307ac9f7843e60a84f6b000520066c001a80cb10006a03223fdb6,
  0xce74100f80fc9033fe037e406c37f3e4ffffdfd423ffc07f74500881fa07bea8f82d8aff4ca05cfb,
  0xf5e00273ffd78009f00139fee83fe46803fcff91e00fe3ff797f9a70060600c1c017f802feffeb5f,
  0x1b0362600ffc0b038018f000020009c000080026fffe5ffa9c00168005b0005a0016c001b7fec2ff,
  0x682156ed8e238f6bdcb6805071aefdca243f9e8813b3217f26175c302184617078de0a5ac147d820,
  0x4005a80d25005f9fad43fdde7fd6f03a2a0bf1c04e77e52afb421f772c0c1d81e7d024c1f2533f1c,
  0x0038c00417fdbafffc1ffddbffe6801d8fffe1ff574000f7ffb2ff92a01fe3ff247fea5007b9fea7,
  0xaee9c238c15c180e5d409364a2440fe28545f059a9f4eb3fa0081cb1026b1fd89403b58021d00036,
  0xd6f071edf1c6441f88c434e8a1de969bd3da79ea4d51b227adbaf8784040d5e262562b9aac8c8135,
  0x407fa2efe9da09183fb2c81b5afea8e0690bf6c585a39017220895c0e1c7e32d0ab622c89c184085,
  0xe3a8378ca7f119a9f9043ba918d546f767de6743faff7916f003aa00a64000480bc6ffe560184bff,
  0xe00c14037f7d22affe0df6d53ff467e8ff01bca0303c036e80b9500bc2058fbffe8857baee87e4d8,
  0x0021a00213ffcb80084fff2e00363ff0f803eeffa9600fabfea68004501469fedc3fef77fb74ffbe,
  0xbf7aff775f540c09df7dbd30163dffffbfff47fffefffd1fff5c00257ffc4fffd5fff13fff57ffd1,
  0xb6c816f2fe0fa1cc1ba1e484326f8191d71044f0e8232f009957ed03e1f777632fe261e8e43febd7,
  0x3f402547fe84feeb1ffdc4013080247008c5fa93beda37f72b0002a074ec0de07f09efdef5faea40,
  0xd5fffb3ffb27feeaffa8a0006400468002effdc60000bff587ffe70019e00a6bfcfd80518fe0c5ff,
  0x4e57a57a60c581b84fad05381a430b860d80934f507df2e13f9047fd5cfaba5fe88c0b757f43502f,
  0x815170af95f75dbcae26fd08ea70e0896c2c417282b136a9973443b31826c70695e60e5379dd9230,
  0x006780558fc661ff614013a7fc7d0128601433f80882d40f9e4e05453fde080720fcffe0286c1893,
  0x9cf4a7e28765cef3f9fb60c5a487fe9f0210a1afec2cf87cbb518785ffdcbfa1f7fe64ff879ffc6c,
  0x155ffb4400548081901ebdfb28c04eb7f0b50105a0065404618017b00366005dc00b27c60906a01c,
  0xe100039ffedc00958002900066000ac00197fd75010ea006cbfffb801b2fffee003d401f37fed100,
  0xf7d42b04e5dff033fdf08023506e39ffcfc0e527fffd0000dffff400038006b00405fff84000e7ff,
  0xc02277fcbeff70e00b0403dd7e8f8ffe15f881bef5080528fcb7dfeb8bffe970bff1d409fa59c046,
  0x01033f79f8001b0001dffdac00e680048ff52dffbe400b880441006720011bfc3c7feeaffcf601fd,
  0x0d2a00f8403e58000300049ffccbfe347ffff0002dffff400407fff4ffbddfffec004a7ff970016a,
  0x9fcfe461fe6e3fb6480b90fe3b9fedf3ff0685b16fefba073bbfdb48005efca3dff6cbfc0e808770,
  0xd87fff100891ffc5401bd80b34fcefa0115c020b7fcc4ffe5a007c3ef7e7eced01801ff25c04a87a,
  0xd3fffe7fff0fffd9fff93fd478000b0008e00024002c8026efdb0a00333ff998015affd3600eebf4,
  0x2010ec2a5a7d93f0ef81feb1c0504828c7067c5f8abc1e41812eb0000dfc7840eaa7ffa6ff3f1fff,
  0xffd8a0054c004f800130013e0004bfc5a7fe8f01151fd5c4035b7f71100516017c3fe8d80570ffb1,
  0xffab00029ffe6c000a7ff9b00092000d3fff080018fffc20006400ac7fd2effee5ffe33ffb97ff8c,
  0x16f7cd15002fe01b7407507f426ff90601f9403837fedb00ba1ffd1400027fffb00009fffe3ffdf7,
  0xf4bff507ff92fff79ff2bbffb880695000e1ff1b4051780c4d02d0a010b404c2807f700545fffa42,
  0x11fff0c000f7ffbcffe760106c000e7ffaf00035ffd13ffc9803010003dffc6bff387ffc2ffc7200,
  0xefffca00a9bffb37fb90ffa01ffeec00017ffef000520041400017ffed0000dfff440009800c7000,
  0x7feaaffa8dff9ac20497ff6aff88e0626c0c0680725009c9fffc3f4457ff10ff7adff92c000a8064,
  0x00367ffdeffcee0281c009d8012700145ffd43fbfd808f2ffc32006fbfc257fbf4ff0ca0502c01e0,
  0xaaec0004802430000e0006c00007fff30004e007d3ffed80054fffca0003bffcc806c0fff660052c,
  0xcc600593fed9804e4fd42a04423e6cc7edb6febd200edbf50f81dcd023a5f983bf7278058b01535f,
  0x5b00082000f40041800d300066000bc0027800e90069e00d5c001880082fface00843ff5c80144ff,
  0x0800050000600044000180014ffff600043fffa8001effff60005bfffc80028fff5a002cbfff7800,
  0xbff678004300199ffb1bf69b81d74ff8d6017abfe9f8048effd4200a03ffab80491001ea00274000,
  0x0016c00db802850003dffbb4000c800b6ffeba00623ffa37feccffcfa0072bfb0280b1effabdff02,
  0xfff60008bfffe7ffceffff60006bffe88007300099ffaabfffd8002b0007a0028c00197ff170003a,
  0xb83002d5ff91bff547fb38ffc21ffc7c00267ffe4ffdda0058c00018000efffe5ffeb4000080006f,
  0x9383554ffade0424c0c257f934ffc31ff6abf71a816dcf3ad2095c3fd47800a8fff7e0004bfec77f,
  0xe3ff4782100fcfa20fac3f54683826fff92112ac158783d3f046a60c02bfc2e853670e2d21ba3c17,
  0x5da22bd4ac8479b0a015e6223ffa4811030010201d3c003a806f8ffb3205603fd31812a2ff50e047,
  0x0010e003dbff3980167002be000f4003d802aaffc9209963cb5a89274fe09a03e13c99798ffb1303,
  0x0008fffe2001dbffb080004fffddfffa3ffe97ff68fff0dfff3c00467ff9cfff25fe9f3ff5680021,
  0x0d37ffe2fffbdff7bc010280000ffff9fffebfffc800010000a00013fff48000f0001dffffbfffd8,
  0x5b3ffdb803af000aa00853feab80a50ff0e9ffb34009c7f84b021b6004d4002c800930068a003e40,
  0x55ffebbfffc7fffeffe51ffe5bffdc7ff9efff79fff53ff467fe5affc8e00c5bff9b80072ffd4600,
  0x0ffffdfffebffe180000ffff20001bfffd80000fff9200023fff980006fffce000b3ff9a8002afff,
  0x81be4ff99200683ff8381c9901b0201284011380192ffbf20016c0003801ed001a20029c00c98000,
  0xed1280810f6759e995bd58e7d332fa37a000fbf4b57e39f0149dff4bc023380980fdb2a126c3f736,
  0x07bbf6858047afe27e01193f8c680122fc67a04edbe6e681254fa3460064be0af7ddf0fa2d9f8d63,
  0x3f5fff73feb385e76dd92ddf6bc4638843dcf9349ef3fc2b33800a6fe1f5ffe63fd157ff9aff4920,
  0x330005e00d3c01ac8004b001ba000c400427fe2500335ff72400e87fe63002c9fa71c08bf7fbacfc,
  0xa7fff50003dfffec00087fffb0002dffeb400597fff900051fffbc002c80083001a600104001e800,
  0x40ee87fd7d00921ff95c01197fda5005ca0041401867fefb006b60000c0008800010000a0000c000,
  0x000dc0067800d10049a00013ff087ff83004edfd82c05477fd7eff5c5ffb7bffe57ff0d001fdfb36,
  0x003dfff34003d80052ffcedfffe4001880013001a6000a3ff5e7fff50010e0076c015380018ffc9e,
  0xfbcffe8a009fc00ac80057005960000c00087fff0fff360000400047fffd0004dffffbffdf7fffd0,
  0xea7fff2ffab1f788c0fe27ac2505551f845c0ad980278ffbd20809c06e680673002ae003d3fdcc7f,
  0x4c1eb6800f108b760bbc421a18276706ef9feaac2a21870d50e6520df2c211c7f9c1019ee026f3fc,
  0x1ffd5c08d98007b00f7e001ec03d27fd6f02c0dfe7640a1b7f9f1027c5ff81c119f7e785083e9fa4,
  0x00151ff92c001e8007904cf1dafe4356c7f22700a71e2eacc1cf896eeec659eb1e4251484ca4f400,
  0xfff100009fffbbffb47ff86fffd1fff4bffe78008cff4f9ffab3ffd07ff9b000420021c00ce8011d,
  0x01c7fed2ffff5fffe400007fffd000020001400078000d00009fffa3ffff7fffb000edffd8400047,
  0x34c00ff7fe5101495fe33c00247ff5aff27a044b4000e8021cffa1a0079c00277fe82ffbe60069c0,
  0x0dffdd3ffdc7ff92fff01ffe83ffec7ff10ffc7dff8bc00ef7fe8efffa1ffd0400477ff250075a00,
  0x100001fffdc00027fff6ffffdfff6400037ffef00015fff8400137ff6100059ffe9bffe87ffd1000,
  0x800daffea1ff7dc00327ff8afff41ff68bff777ffe500021ffe5bffba8006100001ffff3fffd7ffd,
  0xd36c7a738f97c5f1b5401ae7ec7efdfe602713fdce804ad02e35f982c1e997e9ff062e5fabe3ffa9,
  0xbfa402727efef00329f856409fb7cb0b02729f34b4004b7c07cfb551f315beff37d3d900c3decbdb,
  0x999bdbfbbf56890f508269f1debdfef8501100131fc19bffce7f9ccfff29fe6dc01087ec9b009e1f,
  0x103fb200e33ff26806210c]

private def branchW10 : ℕ := chunks [
  0xffaa800f8ffeaa009ec03a17ff6cfff91ffdb3ffe4800dd00f0dfd9f400207f8670002df539c11d4,
  0x0003fffc7ffd700185fffbc00177ffef0005dffe9c008680016fffba0005bffee800750029e003e3,
  0x929ffe44005b781930fdfdfb90406bf7ebf502409fe214025880af70420e01dd4087d80000ffff20,
  0xc90042dffd13feda7fe74ffdfe00f5400a47fe0b0017e0043401ac7f75100fb1feddbf7d5808fefe,
  0x980000ffe7600004001c7ffcf000aa00763fc6e80022fffc9fff24005f8000effc55ffe04003a801,
  0x3fe3d80068fe7b1ffa03fe8b804710022a001ec02158000300019ffe8bff42800010000600004001,
  0xfc36400377dd4d01e49fdf3c04287f432fefb9fd69404bc8191eff1be01294009c826caff4260388,
  0xfc6dffb0c043d7ffeb00cc6008fc004d808f1023ea0197c06c58017aff9b601ddc074e7f92f00579,
  0xa1100c460111bfd747ffc8fff91fffec00907fff3001e5fffabffb97fecf007a1ffb6c01ca800b8f,
  0x4480003007e9ff9f404b88006d00f1e001f424df7e26305975fdf4c046c8031107d8e01234036f7f,
  0xe4003f7ff4afffe200053fff880014ffdea000cbff8f80090ffe420023bfda67fdd9001120000c00,
  0x5ff42402aa7ff1afde25fe6e3f9347fd13000020001c0000800070009e0011c00077fff90001dfff,
  0x002ddff7bbff4c80054ff68e02393fea78056101065fe1e3ff477ffff0691dfb23405b97fe0d011a,
  0x01e700051ffef4000b8006100021fff9bfff67ffad001ce006ac00537ffdcffd19ff9f40032800c1,
  0x0387fe77000020001c001080056ffffdfffe3ffff8000900006000a400017ffeafffca0011bffb78,
  0x0ebfc368079d038f5fd883fe657fe5d01dd603e6bfebe8055b00506007ec00108028afff65ffb840,
  0x49fe76bfe477f88f004e9ff8bc021f800a4ff411fdcec05047f6a702011fee73fec57fd98fded603,
  0xf00005ffddbfff87ffc5000fdffa8400457fe4afff31ffcdbffd07fdf300165ff033ffe97fbc6ff9,
  0x8086f00f49fcd6bfd02806b3011f1f718bf9fc80b9d0013dfd9abfe2d7fe0500049ffdbc00057ffa,
  0xfffb8000d00042000840034800a30000e0015c000580046fffe6002dc004580056ffc9a005c3fca0,
  0x08e4000080002ffffe00024000180008ffffa0002bfffb80018ffffa0004400008000f00016000c3,
  0xaa9feaf4029e7f94f00196005cbf39782494ffa92012e3fe6280536ffde6008cbffb080434ffe8e0,
  0x5cfff96000c4008b8018100061ff6bbff8b7ff490026e005bbfff37fd34ffefa00783fd4f8057cff,
  0x080000ffffe00063ffff7ffa10000200043fff180045000cdff854000b7ffecfffe60022c001a7fe,
  0x409e28065b008d6001ec00027fa82ffdadffc4400c180110ffffe0086400008000afffddffdf4000,
  0x035e3fd3f8042cfde62003b3eac381008fef7201bf3fc1e7fd0cff3e201354085d7fa2300d6e00b0,
  0xfd7600f53ffc8802beffe3e0227bfffa806ef004d2005cc04dd8136900e8e03c0400ed7fc9500a12,
  0x01d0058e0122bfd60805210054dff19c0002800b2fffee004c3fff88010cfffe9ffecbff5780414f,
  0x127fff0ffeb2000abfffe8007900071ffe43ff8680330fff760388bec0983bc4ff1f601da4001083,
  0xfbfff4800050000200043fffa80006fffd1fffebffff7ffe8ffffa0003bffe17ffb700045ffc8c00,
  0xa0841bfed880797001b601623ff9c802f10014e008abfe8e801f0ffcda0000400008000300009fff,
  0x00011ff9a3ff41800b50015200493ff5d7fec500119febac04f57fdaf007ee023ebfc157fe70fff8,
  0x0002fffe1fff8400257ffa100282000abffde80015000ca0002bfff57ffe4fff6e003ec00e780071,
  0x09480013004aa00063ff568006affd6a0000c00038001500075ffffbfffc7ffff0001600004000e8,
  0xe13fd597fd94ffb09fc14c063e7f48501476078e3fb1b7fc58ffc060420c06807fed10093200a640,
  0xa5ffffbfed07ffaaffc7dff6e3fd917fd66ff2ea0074400c48083d0085dfecf3fc3e80a86fefb604,
  0xeff32e00053fff580010fffc60001bffd27ffd90010600173ff8c8006affd7dffeebffe37fec4fff,
  0x8000b0008a0022c002b7f90301112020dbf8247f96100e82014abf4ef7f9c700b95ff4fbfc5b7ff8,
  0x00057fffd000220002c0018800010001dfffdc0006800690014600084001080007000adfffcc005b,
  0xf0f402397fe8d0035dffd6c021c7ff4d00461ffffc000480001000060000c00047fff700031ffff4,
  0x2d9fff93fe9b7ff7b003b9fea7c02be7fd52ff586014f3fca7800cd002d1f9d3c125d7fd5100985f,
  0x66ffc2e0005bfff67fff300116000d3ff2f7ffcd0005e0045c00c080030ffb61ffc5bffa38013300,
  0x57fffb004260000400057ffeeffefa0000400007ffff00031ffffbffd08000100021fff8c0022800,
  0xbfe787f9bf0098604443fcee806ad0058e04d5c03038045f000d9ffffbfd3f7fed2ffe1e005f4008,
  0x026c409aa8073b01dd60074bfe4b8050d01ad5fe98c02017ef3b001fdf56e408037f7b100dfdfe1c,
  0x025dfffc400857fff6fff65ffac402077febd0079dffe4c015c7ff1f01129fffe4036f80265002ea,
  0xf0d01cfdf62841e2b7f8f500f1a000d4181a802cd00929fead4028b802b2ff8920000c00587fff70,
  0xf47fffcffff5ffffc00077ffc2ffe460009bffdb80020fffe1ffd64003c8003900055ffff3ffc87f,
  0x0c01197fd17003d1ff9e40001800050000200003ffff7ffe900021fffd40002800010000dfffa3ff,
  0xa0024bfd75809e6ffb6200fb4047e7f824ffcc5fff6410687fdad00eea003c4033b7fefb0072e002,
  0x000260019c00047ffe8fffc5ffee4007e801d1000e20000bff357fe8300182002bc00957feb4ffd9,
  0x00070002a000e3ffff7fff8ffffe0002c00008001b00005fffc3fff08004afff42004fc00157ffbf,
  0xeb07f6e8ff8e1ff7c408d280d9effdf2012cc01558012d000420095c00157febb000edffb0400018,
  0x6d400f28018f0106e01153fdc27f8e9014cdfdeec09847fab6ffb49ff60bf7e580cc6fea020299c0,
  0xb200224002c7ff27000c9ffb3bffdb7ffdaffd85fffb3fff97fdcefff69ff91bfeec7fb54ffb11fe,
  0x8ff2de01bac02767e978ff37a0167bfeac7f8ccffee5fe75c000a7fff100021fff9c00037ffaafff,
  0x7ffcd004fa012bc00147ff9700051ffe5c00238032cfffa9ffde3ffea7ff78fb4ca085dc03677eef,
  0xfd9380c2700001fffe400007fff8ffe36007d400007ffed00001fffb40039801750000dfff340003,
  0x0cf3fece7f78d008a1fe99bff9c7ffd6f7ee20fe73fbd4805aefead2025abfe6c8017eff6ce05ca3,
  0xff1ffd5bffde80031001a20037bffc47ff28ffe85ffddc01188004affdba00434006f80162ff8120,
  0x3b000020000400008001900005ffe8400008001cfffd60008c00827fc2300021fffc3ffef8004eff,
  0xb7ff5902655feddc03b07fdf30009dfe84bffb37fe870049a001a4002b801f5000020001bffe67ff,
  0x4007c801a4ff909ff883ff457fd3eff90e00b5bff088024cff2e5ff023fe50803f301751ff34bffe,
  0x000b3fffe8001d00155ff21400088003900101ffe3400447fd11000aa005cbfff0800a100195ff1d,
  0x0b12040dbfe78808b500096001a3ffa880130fffc9ffbebffff80008ffff9fffdc00017ff1effff2,
  0xb06fff5a0008c001d80023000760049c019a7ffef000cdfffbc003384436fe802034fbfe2e803970,
  0x8b7ffff00005ffffc000180164ffd95ffff4000c7fffd00031ffcabffea800050003600014000d7f,
  0x0c00ad80008ffea1fffb4001880c90feeea00a5bff5a801ecffdd600533ffab80508fed820123bfd,
  0xa00013ffff8001d0005200103ffeb7fffafffd1fff0c002a8005affe61ffe9c00107ff4d00065ffb,
  0x000020000400017ffff0001200003ffff7ffff00015fff64004280002ffffe0001c00088000afffc,
  0x010d0059dffc3c00838003f001160003c002a7ffbd0002e000abffd2800010000600024000b80001,
  0x08f8000f0006e00033ff837fe3b0011dffe1c00057fb8b00391ffdfbffaa800e6ffdaa0004400228,
  0xfbc001b7ffd300131fff5400537ffe5001020009c00138009100206001b40059800a100052003f40,
  0x05ffce400428004effe35ffef3fff8800090005200004000b8000100025fffec000e7ffed0007dff,
  0x0ffff60000400037fff50010200003ffff8000300019fe7cc041080570fff5e001340028800baff7,
  0x8000100001fffe4000980000ffffe000040000800090004e00004000080001000060012c00428000,
  0xff7780214ffb95fffc4000f7fc6501249fff8400ad7ff7f00319fff1c007680009001120000c0022,
  0xffc400028005b0011600053ffae7ffa2fff6a001d400278000effe41fff5400377fe3d004c1ffd0b,
  0x00200004000380000fffd20000400017fff7000320004bffcf8000afffedffff4001580010fff19f,
  0x150055200424003680022ffd31ffea3fff5800650005dfffec00408000100005ffffbfff18000100,
  0xa7ff2d000e5ffb2bff2d7fc4100395ff994006a7fca3001adfef74017e8066affc1e002640000806,
  0x400517ffe700111ffdac01047ffbd002d6001b40016801b10063a004b4010880080fffda00dcc021,
  0x005b4006a7fd85003a20050bfef4800010005e0000c00208000100065fffc400147ffc900171fff3,
  0x0001ffff3fffe800090009e000cc00007fff30001600034068d7ed81028edff31401707ff6502272,
  0xfeb000020000400057fff500001ffffc000080002fffddfffec000080001000020000bffb3800070,
  0xcf8006d000edffdf3ffff8000d0063dffec40054800230013dffec400337ffd70005a0002c001f7f,
  0x2400017ffff0004a000ec000680014fffd5fffbbfff28003100029fffdbffe280026ffe6600463ff,
  0x2000040000800030000200014000080000ffffa0002bfffc8002100005ffffc00038000f00002000,
  0x00152002b3ffe08005d0006e000a3ffff8003cfffe5fff4c00037ffcf000020000c0001800070000,
  0x05990033e00883ffce8012d0005a0004bffb77fffeffbf200813fd92801ef003d1ffc4c000a8002d,
  0xfdb800f0fffc60075bff678033effe0a00b140000803a50049e00d9400eb80284fff8a0115c02c98,
  0x1f4035e7f89aff7e6008bc01e27fa64ffff2003a40003800630000a0016bfff180118fff66003fbf,
  0x100845ffb1bffcd800deff6a203]

private def branchW20 : ℕ := chunks [
  0x000080001000020012c0042800010000600003fffd7fff50010200004000380000ffffdfe7cc0410,
  0xff1c00597fff5000b60002c00438000100091fffe40009800010000200003ffff800090004e00004,
  0x0a20004bff8e7ffdb000e1ff8f4012f7ff42ffdd60085bfee47ffe90004dff15404a17ffcb002edf,
  0x12fff3a0002bfffb7fffd000560003bffc57ffef0000a0016c004580014ffeb5ffe8bffda8007d00,
  0xa800010010e0000400017fffefffc6000040000800010000e00003fff48000100005fffdc000c800,
  0xc007e7fc1b00626017fbff34800a4ffff201aac017680121000f2000bbff4c7ffaefffd6001bc001,
  0x0070c019b8013f004620022bfffa8037100891ffd4c00557febaffc9dff00c00e67fe6d001a5ff17,
  0x008600004001a7fff100055fff1c00607ffcb00155fff9400497ff6900431ffedc00c0800730006a,
  0xff301a35fb32409e97fccd00569ffd0c087e8016900171ff64c00ed80134ffc0e0000c0018800030,
  0xf77fffb000020000c000080000ffece0001c00008000300001ffff4002780032ffffa0002400007f,
  0x8c00637fffb0010200084001d8003f0008dfffcc00108001300015fffd400008000100001ffffbff,
  0x5fffc3fffa800390003dfffbbffe88002effe6600443ffd080061000edffde3fff58002700645ffe,
  0xffffa0002bfffc8001f00005ffffc00028001100002000140000800010004e000f400068000cfffd,
  0x003f00019fff94000b7ffdf000020000c00018000700002000040000800030000200014000080000,
  0xfc17fffaffa82009abfde78022b0018a000140019800130046e0060bfffc80081000a2000bc00088,
  0xc040006803b1004f600eac0102802d8fffc20118402c6805cf0040600ad3ffb980102fff0a0006bf,
  0xf6003c40003800670000e00183fff08011efff5a0044bffd780106fffba007c3ff6580362ffdea00,
  0x700035fff9bee6281fb90046dff3f3ffd780066ff5f602fc403577f85eff82e0093401ce7fabcfff,
  0x7ffff0018a00b3bffff80002ffffe0000c015a804590000dfffbc00037ffeefffde00b5c000d7ffe,
  0xffc68000cfc65e07fdbfe1d80384ff70a011e3ff3480142ffe7201f83ff7f8041f00001ffffc0000,
  0x02bbffed7ff82ffee1ffe44008f80052fff3e000d4001b800daffaaa00b5bff3e7fc4f00675ff0d3,
  0x001fff4c00008000cfffe20007400397fe450001dfffc3fff98003900009ffe3bffee80015001160,
  0x85000f5ff44bffdb7ff830025600054001e800d70000200013fff57ffa5000020000400008000f00,
  0x97fe64ff98a0085bff1980162ff5d1ffd73fe8d8030701329ff45c000e7ffcd0179dffcf401ce7ff,
  0x3ffec800c9000760008c00327fecb0017e0071c0026800e500151ffa0400c380224ffaedffaebff7,
  0xffdfbfff27ff74fffe9ffe7c00008001affffe00023fffe7ffa8fffd600153fff68004100079ffad,
  0x000a004dc00c180008ffffa00023fffe83f9affac2010c3fecf802a90062e01913ff2280476fff29,
  0x122ffeee0000400008000100001ffa4bff7b80001000060000400017faf0ffd8a000040002800010,
  0x5a800530008dffac4009f80028ffffa00cbbfd0c80060ffe1e0017bffa68003afff1a0054bff8180,
  0xf4000f8000900005fff5bffdf8000100036000ec00187ffc4fffc9fffdc000e80014fff9a0033bff,
  0xa00004000080000ffffe000040004800010000200013fffb7fff70005dfffec000480000fffddfff,
  0x0003dff313ff947ff78fff7dffee400368000cfffd1fff34000c7fff2fffe600003ffff800030001,
  0xff6effee200444006f7ffc50018200003ffdd800a6fffa6006b3ffa08011effd6dfef1c00a680019,
  0xfff7ffff00011ffffc001c8000efffd1fff9c00197ffed000edffff3fff08001b00065fff0400317,
  0xba4009480110ffcfe000c4006280031000e600004000c80000ffffe000040003800030002e00003f,
  0xfe00003ffff8000100005fffd4003c80000fffedfffec00057f9e101095fff64004b800f4ffdedff,
  0x3001760011c003b8003500076000ac000d800010000200024001280000ffffe0000400018004b000,
  0x80026ffeb5ffef400317fe61004b5ffcebffde80222ffb99fff9c0018800eb00afa002b400738005,
  0xfff08000afffea0000400138000afff71fffd3fffe800530010600063ffd07ffa0fff5a0012c002a,
  0x003c0013800010000600003fffa80000ffffe00004000380000fffea0000400007fff70002e0000b,
  0x2d5ff43401308070effb4600224001280585005da00214005f8005effe91fff44001880040ffff60,
  0x570051a0038400c98008afffd200964018b7fe92fff75ffb7bff7d7fc2f00381ff954005e7fc6f00,
  0x97ffff00045fffdc000b7ffd500125fff64003d7ffe300101ffe7400c37ffef001da0015c0014801,
  0x4069e7fa3100ff1ff75c01278007300b91fffec00937fe80ffffa00263ff19800030004e00004001,
  0xfffec0000800030000200003ffb67fffd000020000c0000800010009a0007bffff800070000dffff,
  0x003dfffd3fed57feecffeb5fff0bffc87ffe6fff7dfff73ffe880024fffb60004c000080000fffe1,
  0xfc8fffea0005c00198002efffc5fff8bfff28003d00045fff8c00537fee1000a1fff3bff738010b0,
  0x0080003000020000c00027fff70000dfffcbfffd80008ffffdfffcbffff800130000e0001bfff07f,
  0x1bffdf8001700011fff3bfff780016fffea00034000080000ffffe0000400008000100001ffffc00,
  0x60035400177ffc100131fffac00d97ff150016dffc3bfe27801370001a00043fec97fe70fffe5ffe,
  0x000020003bffee8004cfffde002340009800050005600123ffd98008cfff81ffefc0083800e6fff7,
  0x00f7000ea00073fffe80017000020000c000080009000020006bfffe80008ffffa0004c00058001d,
  0xffa80079000020000c00007fff6ff3c20212c000f7fffd001a9ffc5bff64802c3002f5ff913fff68,
  0x16c001b80039000520007c000480025000020000400007ffff00096001fc00008000300001ffffbf,
  0x7e0018bff3080258ffe75ffeec01117fdcafffca000d400758058500156003a4002c8008b0008e00,
  0x5000020009c00057ffb8fffe9ffffc00298008300031ffe83ffd07ffad0009e0015400147ff58fff,
  0x8000300001fffd400007ffff000020001c00007fff50000200003fffb8001700005fff8400057fff,
  0x03737fdc50011a0008c02de803050011e0030c00317ff48fffaa000c400227fffd00022000a40000,
  0x067c00477ffed004b200c7bff507ffceffdb1ffbdbfe0b801c0ffcae002f3fe2a8017affa4a009a4,
  0xfee00063ffe980094fffae001fbfff180084fff3600633fff5800f5000b2000b400ae80297001d20,
  0xbcffbb2008f40033805b0ffff20046bff428000100125ff8f400028002700002000cbffff80024ff,
  0x08000100005ffdb3fffe80001000020000400018004d0003e0000400007ffff0000e034f3fcf6807,
  0x3fffa7fdacffdd9ffd7bffdf7ff84fffddffed3fff27ffd500045fff64000a7fff0ffff600004000,
  0xfffd4000b800330005dfff8bfff27ffe50007a00093fff1800a6ffdc200143ffe77fee7002160007,
  0x000200004000180004fffee0001bfff97fffb00011ffffbfff97ffff000260001400037ffe0fff91,
  0xfc10002e0002bffe77fff100031fffdc00078000100001ffffc0000800010000200003ffff800010,
  0x6880020fff8600263fff5801a4ffe3a0030bff897fc39002920003c00077fdb0ffd01fffdbffc47f,
  0xfc00087ffdb000a1fffbc00468001700012000b400277ffb500119fff03ffe18010f001e5ffedc00,
  0x6001c400117fffd0002e000040001800010001600004000e7fffd00011fffec000a8000b0003dfff,
  0x0044e0000bfffb80002fffedf8cec0dd57fff8fffb20035bff867fec300572005ebff207fff1001f,
  0x003afff2a002e401da8006d003d600003ffff80000ffffe0143402b97ffff00005ffffc00017ff39,
  0x02c8004300081ffcbc00467ff46ffb9a00363ff6a7ffdb00011fde2404b37ffb300019ff98400d78,
  0x013fffd7fff900025fffe3fffa7fff100012000b400167ffe4fffa9fff73ffee8008100031ffea40,
  0xf20000400017fff2fffa6000040000800010000e00003fff6800010000dffff4000380042ffe1a00,
  0x70014a0085bffbd800230000201193ff63801c4ffeee0001bff4b7ffdcfff3a00234001180019000,
  0x80011000c2000cbff897ffe100079ffcd3ffd97ff32fff49ff8fc007f7ff9500135ff9b3ff547ffb,
  0x000080002fff8dfffec000b7fffb00026000abff96800130002200093fff980020ffee2000b40049,
  0xfb9c01487ff810013e005c4018c7ff390042e0015400067ffbf0011dfffe3ffe18000100009ffffc,
  0x00200004000080000fee05ffa1400008000100002000040114800e9000020000400008000106c11f,
  0x72fffc6000ec00047fffd0002dffdc3ffd28005300041fff23ffda8004afff01fff4bffcd7ffeb00,
  0x180000ffff1fffe400028000b0000a00023fff47fff900029fffc3fff97fff700055fffd4001c800,
  0x400007ffff000020001400007ffff00001ffffbfffa80033000020000c00017fffd00009ffffc000,
  0x000dbffd580019000020011c000380014fffcdfffdbfffc7ffeb000020000400018000b000020000,
  0x005a0005c00188001b000f9fff0c00097ffe3000f60014bfff480000fff7600063fffb7fffaffe3e,
  0xffeffff2000d3fffb8000afffea00033fffd8002affffdfffac00017fff0fffe2001240014800130,
  0x2b7ff66fff960005400147ffb90000600044000080001000020000bffff8001300001ffffc00007f,
  0xfff85ffe5c00027ffecfff1dfffc400]

private def branchW30 : ℕ := chunks [
  0x000580001000020011c003a80001000020000400007fff3000ea0000400008000100001fe7640447,
  0xff33fff080074fff05ffffc00057ffd70033e0005c002280005000760002400118000b0003a0002c,
  0xfd9ffffc000080017000460001bfff27ffecfffe200044000b80006fffa9fffbc000d7ff8d00131f,
  0x010000200004000180000ffffa0000400007ffff0000e0000bfff980002ffffe00004000580002ff,
  0x5801410013a0009c001280010fff89fffc400038001100006000040008800010000200003fffe800,
  0x400c98000f000c5ffeb3fff17ff33000c5ffe6c00167ff0d000e5ffa5400678017cffefa00094000,
  0xfffb400217fff7000bdffeec006c7ffd3001560005c0047800a900232001fc00638001300132005a,
  0x097a004bbff907fefd0013a00303ff6a80001000560000c000d800010002dfffec00177ffeb00091,
  0xfff00002000040000800010009e00064000080001000020000406c17fd77006c5ffd7c00537ff410,
  0x0180000fff69fffb3fff77fff8fffe60000bfffc7fffeffff600003fffd800030000200003ffb97f,
  0xe3ffff800010000a0000c00007fffcffffe0001400037fffd00039fff6c00067fff8fffda0005400,
  0x20000400008000100001ffffc00007ffff000020000400007ffff0000200004000080000ffff9fff,
  0xffff60000400017fffb0000200014000080005000020000400008000100002000040000800010000,
  0xfff4fffb20002400078000500089fff0c004c7ffbcfff7200074000280000fffb5fff9400027fff4,
  0x0117ffa900039ffee400007ffa4fff8dffeb3ffe97ffc700009ffe33ffad7ff62fffa9fff2bfffd7,
  0xef3ffcc8009b00001fffa400007fff700001fffdc00027ffe300011fff9c00047ffe900009fff4c0,
  0xe6001d40000800010000200003fcec8088f0002dffec4000e7ffdd00101ff983ffa5800bf000edff,
  0x3000320010c0004800290000e0006c0007800190000e000440023800750000200004000080000fff,
  0x7fff10002a0006400047ffd4fffe200073ffc680098fff99fff74003a7ff80ffff20003bffeb801a,
  0xffff8000700005fffcc00017ffff000020002c00017ffeaffffa00004000b800230000dfff93fff6,
  0x001c000b800070000a0004c00008000100001ffff4000080001000020000c00007fffd0000200003,
  0xf3e000abff7480086ffd6a0036c00a27ffad000560001400c6800c300066000ac000a7ffc6fffea0,
  0xb700032002440059801270010e0035c000b8009b002ce0067400108007efff49fff6bff8980064ff,
  0x08002d0000600074000080018ffff2000c3fff48004cfffd60011bfffb80062fff7200383ffe7800,
  0x4000080001000020360bfe8b8030cffec60023bff988049f00259ffc4bff82800a100171ffb94000,
  0xfffcbffff7fffaffff5fffe400017fffcffffdffdcbffff80001000020000400008004f000320000,
  0xfff5ffff4000380004ffff600073ffed8000cffff5fffb4000b80004ffffdffed3fff67ffecffff5,
  0x000ffffe00004000080000ffffe0000400018000100001fffebfffc7ffff000060001400017fffef,
  0x017ffff0000600004000080001000020000400008000100002000040000800010000200003ffff80,
  0x63ffdc80084fff6dfff6400018000100009ffeb3ffe67fffcfffe1fffe4000080000ffff5ffffc00,
  0x5fff03ffd37ffccfff7a0000bffc67ff5cffeb5fff23ffdd7fffeffff1fffac00048000d0000a001,
  0xfffee00003fffb80004fffc600023fff280008fffce00013ffe780022fff4a0007bffd87fffefff4,
  0xea9702cae0013bfff28001afffd60022bff387ff4b0018a001cbffdd7ff9d0012200003fff480000,
  0x0437ffe100026000a4008680015001160000400008000100001ffd24017c800010000e0000400037,
  0xfc400088000d0002dffecc00227ffccfff0a00133ffcf7ffeeffffdff2d401c47ffa10009dffddc0,
  0x920000bffff7ffff0000e00003fffc7fffd000060004400097fffcfffe9fffcbfffb8002300011ff,
  0x9000360000400007fffcfffea000040000800010000600003fffe8000100005ffffc000180010fff,
  0x7ff7d000ca00313ffe67fff2fffe600553ffe980072fffd600033ffd47fff8fffde0009400028000,
  0x0019800130003a0003c000a80073000ddfffcc000280008fffa60005c00097ffe700031ffd4bfffa,
  0x000400027ffff0000dffff400077fffd0001a00023fff17ffed00061fffdc000f80007000120007c,
  0x391ffe3c004d7ffc5000820004400d0800370002dfff3400128002cfff81ffffbffff800010000e0,
  0x00ffffe0001bffee8000afffc60001c000080001000020000401267fff900001ffffc00007ffff05,
  0x17ffff0000200003fffc800070000dffffc00047fff3000020000c00048001300002000240002800,
  0x4000080001000020000400008000100002000040001800010000200003ffff7ffff0000600004000,
  0x0000c000080001000020000400008000100002000040000800010000200004000080001000020000,
  0x0021fffe400147ffed0000e0000c00098000b000060000c00017ffff000020000c00017ffff00002,
  0xffaffff5fffec00017ffe2fffc5fffa3fff27ffeafffe9ffff3ffec80010fffee0001c00047fff90,
  0x007ffff00005fffec00007fffd00001ffff400007fff90000dfffcc00047fff300005fffabfffd7f,
  0xf400037fff8ffff60002400137ff9cfff9e000dc000a7ffe8fffd60005c00007fffb00001ffffc00,
  0xa0007c000180010ffffe0003bffff800090000200003fffa800730000200004000080002ff386023,
  0x00005fffb3fffd8000cfffaa000e3fff57ffed00061fff2c000080006fff820032400018001effff,
  0xfff9000020000400008000500005fffdbffff80001000120003c00017fff2ffff1fffec00048000b,
  0x00080009000020000400007ffff000020000400008000100001ffffc000080001000020000c00017,
  0x06bffcd8004100131fff34000c800090011e0010c000a8000f0000dfff93fffd80001000120000c0,
  0x7a001bc00168004f0001a0004c002f8007cfffde0006bffe47fff2ffed200103ffe88001cfff4e00,
  0x90000200023ffff80008ffff20006bfffc80018ffffa0006bfff780044fffee000d400068001d000,
  0x80df4ffdee005a3ffe18003efffc2005e4001e7ffeafff7a000a400167ffb7000020002c00008000,
  0x000080006ffffe00014000080002ffffa0000bffff80001000020013400098000100002000040000,
  0x0004000080003000020000400007ffff000120000400038000affff5ffffc00008002cfffe60002c,
  0x0020000400018000100002000040000800010000200004000080001000060000400007fffeffffe0,
  0x00ffffe00003ffff8000100002000040000800010000200004000080001000020000400008000100,
  0xe7fff70001600014000280020fffedfffebfffe8000d00019ffffc0002800030000a000040001800,
  0x3fff97fff4fffd9fffdbfff680002fffedfffdbfff87fff4fffde00043fffa8001efffee00003fff,
  0x00003ffff80000ffffe00003ffff80002ffff60000bfffd80000ffff60000bfffa80004fffe60000,
  0x0001fe70c047e8001cfffa1ffff4000280016fff45fff84000f8000cfffd9fffcc000580000ffffa,
  0xfc3001920000c000f7fff900029ffffc00057ffff0001dffffc00047fff5000e6000040000800010,
  0xf97fff8ffff600024000580002fffd9fffec00067ffd500071fffabfff680030fff960000400037f,
  0x0400007ffff000060000bfffc800010000200004000280002fffedffffc0000800090001e0000bff,
  0x9fffec0000800090000a0000c0005800010000200003ffff800010000200004000080000ffffe000,
  0x00081fff4c000e7ffa100039ffe84002180090fffaa0006400048009b0008e0005c000780006fffc,
  0xfff70006e00034000f8003f000e2000bc00288000d0002a0017c003f7fff30003dfff1bfff87ff65,
  0xfdc80001000160000400048000100011ffffc00047fff900035fffe4000c7fffd00035fffbc00237,
  0x04c000080001000020000406fa7fee9002b9fff14001e7ffdf002e6000f3fff47ffbd00056000b3f,
  0x15fffebffff8000100059fffc400048000100011ffffc00028000100005ffff400017ffff0009a00,
  0x1000020000c000080000ffffdffffc0000800010000600004000080000ffffe00024000080007000,
  0x80001000020000400008000100002000040000800030000200004000080001000020000400008000,
  0xffff80005000060001400008000300001ffffc00007ffff000020000400008000100002000040000,
  0xffb400087fff50003dfffdc00007fffcfffee0002c00018000500041fffdbfffd7ffff0001600033,
  0x001fffec00017fff500009fffcbffff7fff2fffe9fffb3fffb7ffed00005fffd3fffb7fff0fffe9f,
  0x1f00019fffb3fff98000b00001ffff400007ffff00001ffffc00007ffff00005fffec00017fffb00,
  0x10003dfff4bfffe8000700031ffe93fff0800]

private def branchW40 : ℕ := chunks [
  0x00c17ffd90003dfff0c001e7fff500009fffec003f7fff7000860000400008000100001fe65c0519,
  0xffebfffe8001100009fffe400038000700015fff8c000d7ffeafff8e00083ffeb7fffb00001ffa4c,
  0x00200004000180006fffce000040000800010000600003fffe7ffff000060001c00037fffeffff5f,
  0xfcfffee000440002800030001e0000400007fffeffff6000040000800010000200003ffff8000100,
  0xd7fff100025fff13fff47ffe50003e00163fff380002ffffe0023bfff480032fffea0000bffeb7ff,
  0xc000180004fffe200024000a800050001a00023fff58000f0002dfffa3fffb7fff0fffd9fff64000,
  0x00003fffd800010000200004000080000ffff6000040002800010000600013fff67ffff000120000,
  0x00020000400008000101e55ffeec00307ffe70003a0009c003c7ffef00071ffffc00027ffff0000a,
  0xfff00002000040000800010004dfff9400057fffb00009ffffc00037fffd00011fffdc00047fffb0,
  0x00800010000200004000080001000020000400008000100002000040000800010000200003ffff7f,
  0x04000080001000020000400008000100002000040000800010000200004000080001000020000400,
  0x60000400008000100002000040000800010000200004000080001000020000400008000100002000,
  0x0000200003ffff80000ffffa0000c000080000ffffdffffc00018000100002000040000800010000,
  0x00010000200004000080001000020000400008000100002000040000800010000200003ffff7ffff,
  0xfff8000300005ffffbffff8000300002000040000800010000200004000080001000020000400008,
  0x02c000080007000060001c0001800030000200003fcca809e100025fffdc00018000100005fffd3f,
  0x01fffe3ffff80004fffde0005bfffc7fffb00025fffb4000080002fffde0012400018000cffffe00,
  0xf000020000400008000300001ffff40000800010000a0001c00007fffaffff9ffffc000280005000,
  0x80005000020000400008000100002000040000800010000200004000080001000020000400007fff,
  0xffec8001b0007dfffac0003800030006e0006c00048000700005fffdbffff80001000060000c0000,
  0x00940007800190000a0001c00128002cffff60001bfff97fff6fffaa00053fff880008fffba00033,
  0x0020000c000080002ffffe00023ffff80008ffffe00023fffd80018ffffa000440002800090002a0,
  0xd6fff1a00243fff38001afffee00234000a7fffcfffce0003c00087ffe7000020001400008000300,
  0x080001000020002bfffd80003000020000bffff8000300002000040000800010000200004000080e,
  0x40000800010000200004000080001000020000400008000100002000040001800010000600004000,
  0x00004000080001000020000400008000100002000040000800010000200004000080001000020000,
  0x00020000400018000100002000040000800010000200004000080001000020000400008000100002,
  0x0030000600013ffff8000100001ffffc00027fffd000060000c00008000100002000040001800010,
  0x017ffff00006000040001800010000a0000c00018000300006000040003800070000a0000c000180,
  0xf4000080004ffff60000400008000100002000040000800010000600004000080001000020000400,
  0x20000c0002800030000a0000400017f995013c200043fff88000100001ffff4000180006ffff1fff,
  0xffff1ffffc00027ffef0002dfffe3fffc80012fffd60000400017ffef000920000c0006800010001,
  0x00010000200004000180000ffffa000040000800050000e00003fffd7fffcffffe00014000280002,
  0x002800010000200004000080001000020000400008000100002000040000800010000200003ffff8,
  0xf6c000d80038fffde0002400018003d0003a00024000380002fffedffffc00008000500006000040,
  0x4a0003c000d800070000e0009400177fffb00011fffc3fffb7ffd300029fffc400047ffd900019ff,
  0x1000060000400017ffff00011ffffc00047ffff00011fffec000c7fffd0002600014000480015000,
  0x7ff8500115fff9c000c7fff70011600053fffe7ffe90001e0003bfff3800010000a0000400018000,
  0x000080001000020000400057fffb000060000400018000100002000040000800010000200004076b,
  0x0004000080001000020000400008000100002000040000800010000200004000080003000020000c,
  0x00200004000080001000020000400008000100002000040000800010000200004000080001000020,
  0x03000020000400008000300002000040000800010000200004000080001000020000400008000100,
  0x180003000060000c00027ffff0000200003ffff80004ffffa0000c00018000100002000040001800,
  0x4000080002ffffe0000bffff800030000200014000180003000060000c0000800070000e00014000,
  0xfffe3fffe8000100009fffec0000800010000200004000080001000020000c000080001000020000,
  0xf81a0152bfd90805caffc6a0086bffae80750ff2ae02b6c00077fff10000200003fffe800030000d,
  0xf1d0046e00243ffe37fd0d0006a0052bfd7c80524ffaadfe6cc02e77f8d8fff09fffd3ef6b82b68f,
  0xf18003b00109ff65c000c7ffe2fffbe001d4001b7fe24fff6e0007c0084801550003dff563ff7e7f,
  0xb400e280148fffde00a3c000080008fffd1ffd7c000080001000020005bffff7ff91000060003bff,
  0x6009bbfb507fd58ff6da014fc08aa7fab5001a1ffb840a7b8057b00aadfffcbffe27f988ffd51ffa,
  0x002c1fdbcbffb5800d6ffdd5ffe74013b7f516fff96003dbfd027fc00ffe45fd5f3fc0d80454ff8f,
  0xfe28ffff9fff83fffb7ffc300019ff77c000e7ffbf00045ffe5c00137fc4b00169ffafc00a97fdbf,
  0x03d8030d0016a03cbbd6bc84ed2fe9860213c04d48239efe932057d4008c801c0ff68a01abc00067,
  0xa2400b17f9cf01459ff2dc012580936fee41ffcdc007e814e3012820192400bf803db0021200c040,
  0x8600064004380000ffff5fff8bffea80133004160017400127fe60ffd12001fc00b7800deffea9ff,
  0x30001200024000b7fffeffff1ffff4000a800010001a00003fffd7ffdd000adfff6400388002cfff,
  0x81f7efea2e00454008d814c10177e000fc022a802e1000ba0009401138008affd5a002a3ff6a8000,
  0x028e801c30092e0262c05d97f9caffb19ff40400217f55100aa1fe5b401007ef9f01435fd624048e,
  0xff6400997ff5300471ffd9400e67ff8500629ff8a403247ff8d0074200294022d805230124e00d54,
  0xb59ff44c0349801fafd8c200283fedd7fae6ff33600cf3fa5180007002820001c00637fffd00109f,
  0x54ff37e01733fc6f7ff98fffb5f7b6c15b17fbff00ab5fec5402f37fe410042dfe6bc06a382f88fb,
  0x47ffb90003a0041c00a98001effac1ffbebff8e8022700111ffefbfe8a8002b00285febe402957fd,
  0x40000800010002dffffbffc8800030001dfff8c001d80084ffb3600063fff17ffe1000e6000dbff1,
  0x04db402558051efff9dffeabfcc27fe96ffd56006b4009c7ffdf004fa0000400047ffe8ffec20000,
  0x0185fe68bfdb77ff4cfeb4dfe2fc02267fc67004e5fdd63fe7a7fac500a06049dbfce2800b0ffdf2,
  0x028fff02000b3fe18800b8ffd360058bfec180152fedcdffcfc00487febcffe9200973fa867ffd10,
  0x167f4a702c62003dc00d17fb6b00cb200033ff107fffcfffb5fffdbffdd8000effbb20008bffd680,
  0x73ff9280111029be02514032a80171007ca003c4017b8007f01f01ebd84284a7f4af01186027fc12,
  0x600834002e8001effcc1ffa24004680177001cdffd33ff498016aff39e0289bfe5c8023f01271fdc,
  0x000020003400007fffafffba0015bffec8006f00059fff0c000b8008900001fffe3fff07ffd70026,
  0x0471005ee0017c001a8022900141ffaec005b7fee10000600024000480014ffffdfffe3fffe80015,
  0xe6e8001efe98a0155bfcbf801fefde06029c3fb0b8094f03d11fd78400978010502c1e031bc00378,
  0xca3ff1380666ffefa00f5400588046500a920258401bd80565003b20127c04c380bdeff439ff823f,
  0x0dfe6cc018d7f4eb0000e0051c0003800caffffa0022bffeb80138ffe9e0091bffaf801e0ffefe00,
  0x105bd9f70bbfe928062f00365fafa4004a7fd88ff6]

private def branchW50 : ℕ := chunks [
  0x00737fbdb00ae5ffaa3fe118052cff4e1fff7bfffc7f1d903485ff8c402347febb006f1fe59c0506,
  0xffb400328003affcadfff2c0006800db0027e000dbfecf7ff18ffe7e00654003c80016ff99dfff6c,
  0x00dfffe3ffce80000ffffe0000400087fffefff5e0000c00037ffe70006e000d3ff6680016fffcdf,
  0xccff6ea0047bff8980f1f00dd200cac00407ffacff659ffae3ff988011f001fdffebc01068000100,
  0x7801b6ff36e0112402b27fc58ffce1ffbebfbc57f993006f1ff25400e07f9c4fff2dfdf6c036780f,
  0xbff877ffdd0010dfff94002c7ffdeffde1ffea400b98005700076004dbfd7180149006920020c00c,
  0xfd1bc0432802fd06189ff09406557fcab00955ffc7c00928000effe760000400187fffd00021fffc,
  0xf3ca02803fe4f802c701225fdcd3ff9c801030300e019ac036b80119007ae002cc07ab7a9cb0a251,
  0x08500009fffcbfff27ffd30025a0081c00358001affccdffa2c003380177001f5ffc6bff3b8015cf,
  0x068001effffdfffe3fffe80013000020004400007fff8fffba0015bffe5800a700055fff0c000d80,
  0x3c008a80121028ba031abffef8048d005c60026c00168023b000ddffadc00567febd000060002400,
  0x200ffc046f80b02ff339ff523fe947ffdefea2a0154bfcba801f2fde7a02943fb1d808a103e5dfd4,
  0xffeba00863ffb6801b0ffef600c03ff27805e2fff5600d2c0055803d5009ba0230c018e804d1003d,
  0x06770056dfa53bffb97fed8ff721fe45c014b7f57900016004ac0003800baffffa001ebffed80110,
  0xda3804eeffae1feb8c02ba7f948fff5dfffabf3f18234effa9a01263fbd980b5905f31f77ebfe9a8,
  0x1bc001d7fe28fff820005c007b8014500071ff573ff857ff23003ce0023bfff97fcb3000020048bf,
  0xe1ffde40000800010000200053ffff7ff9b0000600033fff280039000c1ff87c000c7ffe4fffca00,
  0xd0019dffc5408dd805f100856000f3ffd37fa2cffd41ffb7c00b18013afffae0091c000080008fff,
  0x7f4e0ffeea001d3fcdc7fb74ffeb1fd5fbfc2580446ff8de00923fbb97fd90ff69e011fc08d87f9d,
  0x00127ffa500055ffde400087fc8d00191ff9e400b67fd6f002adfdb2bff988007affd6dffcf40139,
  0x226c04fd821d0fe83e05954009d8015eff62a01ae400097fe2cffff5fff63fffb7ffb90001dff754,
  0x251fe98c05387fda9007ae0235bfc187ff610021e081f3ff5d80799001e204353d753851bcfe9a20,
  0x21000fa0000c000d7ffeefff960045c010080069000a5ff9cbff5080021002c600463ff997fe5700,
  0x48001300079ffffbfffc7fffd0001e00004001080000fffe9fff7c002a7ffa700272000abffe2800,
  0x3fb34801570023e04894069f7ff070098e00ba400b98003f00502000d3ff4280088ffd1a0000c000,
  0x00524040c80cf501e65fef5bffe77fcd900335fd8ac02517f99500301fc4d406047f34f0152e0765,
  0x0435ffc84016d7ff33004d9ffd3c02837fd5b010cdffb0402d48009100e9a01a8c0591804a300d8e,
  0xce100c8dff32bfafc8063cfed4dfded3fdf180602fe1820001c01078000b0020e0000c00627ffc50,
  0x687ffdb001cdfef6c02b97fea8ff84a014b3fd387ffe0fffedfc7ec0d357f94b016f20adebeebe7f,
  0x5bfff37ffed000c6000ebff2c7ffcb0001a0036c009f80036ffb3dffc63ff9f80193000ee0005bfe,
  0xa0000400037fff8fff3a00003ffff8000100021ffffbffd7800030000dfff9c001b80034ffd9a000,
  0x00d9203fa3fdaf8011cffe2a03bec036a80327000f9ffeabfd957feb6ffe6200474007e7ffad0041,
  0x007f0030e006cbfcdb8044b00ac1ff143ff317fefefef1dfe68c01bc7fc9300381fe753ffc67f7cb,
  0x0077fff2ffe19fff7c00437ffe5000adfff7bff777ffa9002de00164001a80136ff5c20051401a18,
  0x7dc28a97f46d010de00c1418677fc250195dff29c02547ff230023a0003bff9d8000100061ffff40,
  0xe6005f4007f7ff14ffcfe00583fcf2809fcff94200af4048a7f730ffe56004540be58066502335ea,
  0x6fff960029400157ffc3000320021c00027fff0fffc9fff54009780207000d600053ff337fe8b000,
  0x7fec10016dffb1c0001800090001a0007bffff7fffaffffa0004c00008000f00001fffe3ffee8005,
  0xf76080a96fed5a023240f357f5b100252004440ab480cf70000e01294017a8009d00072008f4003f,
  0x0f7c027d808f10067a0142c00fd80405011b602c9bfcf07fdacffa15fff13fa5280556ff306007c3,
  0x00e002fbfffe8007efffb600453ffac80226ffed2006fbffba80312ffc9a017f3ffd0803730016a0,
  0x02fcb5e0939c17277dcc8ffa860189c013e7e8eeffed1ffabbfdd47f92b004f9fd6cc00058013100,
  0xc7fd54ffe15ffc9400fa80096ffff1ff2ac00058012aff68e013a3feb87fad700ae9fe513ffce800,
  0x400018000cfffca000e400307fe1d00031fff93fff18007100075ff893ffdf80019001ee0051c001,
  0xfe8c3ff597fee1002f200523fff2802550000200023fff87ff790000200004000080014ffffdffe6,
  0xef6a01133fe4080244fed99ff7b3fdf3804b502151feadc00767feff0264601ab4022f8005cfff7d,
  0xe9b002b9ff69400b17f6d4ffeb2002e3ff717ff8b00515fd3abffb7800a4ff425fefebff997f55af,
  0x788070700025ff8d3fffd7ffdcfffedffefc00067fddb0003dffed400127ff8d00015ff29400637f,
  0xa401ec808d6ff061ffd8c008582566f59da1408bfa72808310135a0853bfa098161d002b6005e3fd,
  0x9fffbbffe58011700402001ac00297fe72ffd420007c00b080118ffe69ff95400947fa63014e1ff6,
  0xffff1ffff40007800010004600003fffa7ffdf000a9ffe9c009c8002afff8a00084003e800030003,
  0x11e301a31ffbf40260802e5002e6000f4014080030ffd020021bff4580003000120004c001f7fffe,
  0x7957fbc6fff6dff38400d17f64700941fe64400c07f153017edfcccc054581dc6fec820054c00918,
  0xcd401347ff5100a05ff57404307fec500b3e0023c03a58069b0162e0126c035c801450102e033dc0,
  0x1e018fbfb587f7aeff7ba0182bf858800070041e0002c00828000300185fff14010c7ff23005adff,
  0x4fe1e205cec0773800eafe91600bbbf35d80238fec95f5f7c185682bccfbb95ff374032d7fcd8fec,
  0x7ffbd00101ff19c02157ff24ff155ff1a401fa8031500619ffe2bf9728027700486082ec08708109,
  0x0f9c8000100051fffc3ff378000100052000bc002f8003affd0a000bc002c7ffad0014600293fdb8,
  0xfc1c2a9e5d48d38fea0ae640735b08d1339da1bfcc22cc833f901392096e401fa831510403e07f14,
  0x76e124344f5383900f8cbdea8c4158389a7f2025de9a9bcfa16691709b220c4a40d286af0912ac65,
  0x0701741ffa0bfcf37f62b03805fd43411d67f51b0354a027ac14057ee7b0af1a0722bf0ff842cf0f,
  0x774f312858e26b63aa8d8069afa7f5f3164172c8a113087a9e9a2c82a4801df00511ffca4031a800,
  0x40144806f0ff74dffb73e68e802a6fc89a0441bee458011701d4e01bcc0da17fe5d01856017342e1,
  0x004cbffdf7fffd0012dffe7c005c7fed10010dfff0c021e7fd8b0007602a14021b7fdc6ff601ff83,
  0x672a092a3e36880ffcf86adfd683e7707f936ffff9fffa3ffee80072ffffdfffa3ffdf7fff4fff9a,
  0xa70d180e2edf3bfb384d9d30a9dbcff3a5ca788e73e7a59e174283782a5ca255e06a1b9c0b8050ef,
  0x477f807059a1f40c403af7e7250330e17bf400c8822a0fbaede53f3d5b57d082e1cc1cf7d393dc89,
  0x5405a579834ffef1fd0e3ff8b800ceffcc9ff11402ab7e30eff8e20262bfec580257009e1fc1740b,
  0xe87b251ec3b5e18a7410b55631343dbb9898faf65a5f41]

private def branchW60 : ℕ := chunks [
  0x00447fff5002b6012a4026b7fc2b003ddff6b401937ff47001d5ff9a400f58030d00285f90f4098e,
  0xffec00187fff10004e00004000e7fff9000d9ffe24007a8005d0003a00084006a800bb0022200074,
  0x771ff7dc0410800f90014dffa1c00f57fe81003660000400027ffff0005a00014000c7fff900021f,
  0x470211e0548bfafc80770ff715fb96c0b717b717040f5f09e40fa57ffd300041fe9640fdc7f98300,
  0xa7e91307911fa53c1d367ffd7088ea0a8fc1d848246b065b1fe17c29a0867cb0cffa0f814222a7fd,
  0x4277e84c84f519dffd2408808007700e26001fc039a7fd9902aedfe9bc09267fa79024a5ffa1c108,
  0xffc4c0097801990045a0086bff417ffe9054d5e53ec49987febaffe71e3594c7c489bd6ec2d1ecda,
  0x0131ffc7bffe97fff0fffae0005bff9a7ff46fff9200034001c7ffd6ff259ff54c010e7fe73001a5,
  0x19100001ffffc00017fffaffff5fffcc00037ffe900001fffb400098000900001ffffbfffd7fff70,
  0x217ef17046e5fe27c00d47ff0d0291606b5bfe0e807a7002d20013bff0b8032f003ae0090400bd80,
  0x53f19b7d9bd01025ece7bd3ca7ac12fa251f3e5c00197e964fc7a202bc3fe038046501325fb65423,
  0x1fe8fc00f77ed09008f1fc53c02337f17f00241f8d0c09c77ce1d02509f452c00cc7c14efbc21f47,
  0xff7adf87f3fef47ff9b0be95bb34bbe9088d8108509f2283deb8854390014dfc3e3ffcc7fa34fff3,
  0x0014fff2e0060404378102cffda20020bf58580b7b0016a0261bf8098090affa0600acbe084837f4,
  0xfed8002efff6a0060bffee800250003200193febd8085500062000e400f6800470014a0157400ea8,
  0x8ebc61885582ffc1e13d8bfdc28224afcd0a015f4006a7ec1affffa00034003580242ffff60001bf,
  0x32010f4006b7de7efcf420365c0140803b6f5739fcab403317f4c2fe2a9ffc93fe217feacf9fa64c,
  0x70044dfb90c00c87fe830020dffc74021c7e7eafff7e0139bffe98045f01691f9893ff6a80237006,
  0x83adb02f8600bebf7e282532fff6dfe7b3fff77ffeefffe5ffff3fff37fa3900002001a400018005,
  0x005480954fe6be00b7c0313807bafeb160083c029085c34faeca1e81400ac802a104dce0d89bf1ca,
  0xffd3fff28014affb39fff5c00127ff5affe39ffb0c00937ff70ffed1ffedbff9e7f7fcffd3e0030c,
  0x86e029fbfa067f8610135200013fff87ffc0fff5e00013fffb80018fff020013c001680016ffef9f,
  0x2effd2a100abffa780ad102b41fdf840c8b804b6fff9603e93dd4e825bcfc67a0202bfc5e806c4ff,
  0xb7fe5d014ca002d3ffb08013100219fdfe4049e7f8e2ffb3a0040c02937f8a30285200c5bfdf0802,
  0xc012280000fffe60001c000d800250040dfff9c00067ffdd0009dffe9c034b8005efffe5ffe8c00a,
  0xff47c01727e57d027fdf33c3f6c47fe3eff491f9a3c0e6481436fc2f1fd03404f7808b8fe8060001,
  0x005e0029400a280042fffda00124002e8045f00a0e0017c001d80001001cdff7ac01667fe5d001c9,
  0x00500036000140009800010000dfffc400187fff900025fffe4000c7ff8d001fdfff94002f800010,
  0x677e21102a1600a2bfefc8119b05959fe6b404568017100785ff954022480040ffec5ff784011880,
  0x9c1bb17faab0a84a1c39439b4837790837dfe69406758096aff46dfffcbfe727de4903f99eaf1c15,
  0x5ff5bc0aff7f9d70287dfe7c409ee7fe010469df9e0c21047e91f07aaa003f422c982ef9086f209d,
  0x0d60dfc78402c378bdb307c625b23b1bb7ac4f093f2132a3cfde7ff5902362001ec03e08007b00f4,
  0x00dcfffbdffec3fccb7fd64fffba0032bffdc7ff8b003c5fffe40007801230030dff4f4148a76be5,
  0x0007fffb00025ffff40000800070000dfff7c00477ff23000160000c00037ffe6ffe95ffc93ffdd8,
  0x384009b8103cff8fe00c2bfe628034f00041ffadbfed5801990011dff983fffd7fff0ffffe0003c0,
  0xc1e89a3eb5a7d1c70068dfb1f3f6df80759004be00cfc0b967e60b09fa9f995c045880144ffeb600,
  0x9009b5fc0c400c87e165029bdf25dc09567ced70013df0183ed087cab0fc161f5794030f7b2e2f3f,
  0x6f69ef02d222ef424427ccdcf7aa616f94004d7f064fff29fe683ffce7f9e500421fb254027c7efa,
  0x000e800670011e0014bfffa800beffbea0074bffad80098ff2360222c0f4e8040901191fe9143049,
  0x0033fffd80012fffea0006bffff80016fffea0004400058003300052000bc00038005d000de002ac,
  0xc06026abff8680702ffe0a00c33ff7080250ffeee004e4000080003000060002bffff80008ffffa0,
  0x20fde0e00393e9c780e84ff9c601603fc367fd1300fae008abf93a80a9b00d9a00b4c03f982f6efe,
  0x3802d4fff9e01debffa68081f004f2004e404a78125500fc6041f400ee7fc68fff8a0280c013d80c,
  0x400188091500172014d40002800b0fffe200443fffb8012cfffedffe9bff5a803eaffd6601003ffc,
  0xffe43ff84800750005600e13ffb880178ffd9e03893eb8883c4b00181ffa83fe88830110097a0034,
  0xffc600043fff97fffcffff600043ffde7ffe8ffff1ffebc000b7fff2ffe91ffc74000d8001efffc9,
  0x3c0ff79e00bdbff0f803630016a007e400aa8000100001ffffbfff2800030000a0001bffff80006f,
  0xf581116fedde019ebfe267f031018ea0369c02a07e70b02915ff12bfefb8282cfeede03613feb180,
  0xebfed17feb8ffff1ffe93ff2a7fce4ff149ff9bbfe27801d100335ffbd3febe809fb00f3602a4bfb,
  0x1ff0bc04c880014fffda0001bffd280010fffc5fff6400438006affd6e0016bff8e7ffbefff7dfff,
  0x01179fff0c000d7f56effff9f4b1c13ad806b4fe15601e6bfb967ff52fd1e1ff663ff3b8071f0002,
  0xffed0007e0007bffe5800750025a0003bfff180116ffe5200944043f80114ffe99ffccbffbc800e9,
  0x72f8055302675fcc7bfe227f754ff70a00003fffa7ffd3001d200003fffc7ffed00065ffe6400a07,
  0x43407047fffb008e5fd42bfbfe80a5900b5dfb244085e8050d00315f8a9c51777cb510491a022e41,
  0xd5ffc2c03f68027efff620218c087b8075901f1e0060bfe147ff57013e6012c406dc7f0370007df6,
  0x700fe5fff43ffe07fff3001f1fffe4008e7ffecffe89ffb4401d77fed10078e0025bff487ffd700d,
  0x7fdf9000c5ffef405368006909c2df8204171a80332ff7fdffb741fd380723003fa0087c05e38014,
  0x00087fff2fffda00063ff7f8004cfffea00033ff848009cff689ff71bff848008b00152000540229,
  0xd93bfa417fc4701ad20082c0577801450000200024002880043000020001c00087fff900129ffd24,
  0xc49fdf9c02c37fce0fde4e030cc07ab80306fd40e047bbfe557fe450619df877c0a4d7f98afe0b5f,
  0xeafff05ff8f3ffe27fbfaff7c1fddc3febe7fb33004e5ff96bfded7fa6d00f26014ec05167f6bd01,
  0x680c9900045ffdbc00017ff7500015ffec3fff87ffcd0011dff904003e7fea4fff41ffc84005b7fb,
  0x100cc1fce1c03857f7fb00719f6d4bfbc4804c701345ff4bbfca]

private def branchW70 : ℕ := chunks [
  0x0009800010002a001c4005780007000c20009c0015800010019e0022c002d80013000a9fe2e40456,
  0xfc4c00597ffff000120000c00058000100005fffd4000e7fffb00025ffff400068000b00069fffd4,
  0x9f201ffc01047f20b0157e01b14016d807bb05e99fd81404ce7febd00da1ffb7401737fe5100359f,
  0x410247201f6c0837801d4ff8d5ffea404ef8029101855fbc4c007b7d3b701ce9ff3ec02bd7f8a2ff,
  0x77fff700255fffdbffd37feb7007c9ffad401fe7ff890059dfff4c03b57ff4d0102e009d4009c809,
  0xc07597d799079be003b3ff467fd0f0604e0133c00608004701246002e402a7800050015dfffc4008,
  0xfffec00087ffbaffff9fffebff8d80020fffe9ffd03ffd780017000ee000cbffca7feff00031fff8,
  0x086a00204014f801310000600013ffff7ffe5000020000400087fff50000dfff8c00037fffefffd1,
  0xc58fdf56032fc06a380598fd02a050cbfe307fde505185fe01406c97fd7700859fed8c01947fe130,
  0xd77fe5cffa19fe3b3ff447fc75003ca0068bffa07fddd0138601e1405397f7cb02169fdc4c031d7f,
  0xcc00037ffa900021fff9bffec8008b000cdffb1c002b7ff2afff75fff43fff67fdd0ffd6e00043ff,
  0x9fffdbfcfe8083100ab9fbd5403977f762ffe91fa24bfeb67fe8b00dc5fff9bfe178094500029fff,
  0x00012000a400008000300001ffff4002580083000060001c00007fffefffee001f40002800110001,
  0x0158ffff20023bffea8010afff960034400008000100001ffffbfffc80013000020000400007ffff,
  0xdc480111001060015bfe56800d70035200773fce0804f90013a00014028d80b5effd460088bffff8,
  0x633ffba801ed000e20008400c18029f002da00acc00417ffe50028e00ae40144803d4ffd85ff96bf,
  0xee0065c00018002d00002000cc000180040fffe20009bffe6800a4fff96002dbfff38008cfff6600,
  0x1000660001c00027fffafffea034b3f68e814a30000dffcc3ff0b8112100485ffce3ffe58037b000,
  0x80001000060000400007ffeeffff600004000180002ffff9ffd9400047ffff0000e00003fffc8005,
  0xff628014afff320014bffe680064fff86001a3ffde80050fffaa00004000080000ffffe0002bfffa,
  0x0d4401ef7ff9f0025dfff93ffd380074fffb1ff7dc01027fe0b002b9fee340148800130005600c7b,
  0x1f5fff8c00eb7fef3005f9ffb8401847ffff0074e008dc018e801f5005adfff14022c80481009aa0,
  0x2cfef89ff454018380360ff879fffe4007480005000b60001c00307ffe300231ffed4007a7ffb500,
  0x680030fff0a0013401dd8002efff29ffef3ffa97d9e10474e00fd3ff698013effe09fea940630807,
  0x3fffb7ff0d0044e00003fffc7fffefffda0021400c97fffefffe20002bffe280299009960000bffe,
  0xfe04403a28000efff09fc01c28707e43902699fe84c0e937facd018bdffb23fdf380030ff7a20000,
  0x03060033bfe0b7fd5afff460063c01707fe34ffa45fe9dc013e801b5000d9fe793fe0e805c300491,
  0x002ffe0dfffe400107fff7000620025bfe5b8008cfff1a00084001a800aaff92a00064008b800510,
  0x028015affbe600ee408597fe0900d4200f5c016f7fdf900de1fff9bff7b7fffafffedffffc000480,
  0x6400018001eff5f1fff8400028001b000460010c008c803690003a000fc00008007908a79fcc7407,
  0x5ff013feac80388ffe3e0045bffff80005002ddffb73ffff80004ffffa0006bff927ffeaffffa000,
  0xfffb2000c3fdb9801c700115ffc6bff428002f0000e000f404157f5170093dff81c02a97f6bd0086,
  0x00a100042000e40042800d3000ee003540050800390014a00324005d800f50003dffc33ff2880040,
  0x00380029000020004c000080016ffff600083fff780036fffde000f3ffeb8008efffbe0022bffe98,
  0xff4000180006ff3fa020ac02b87ff93001d9ffe7400387fb5affede00084005d7ff70fff3a0027c0,
  0x020000400048002900001ffffc000080001000960021c00007fffd000020000bfffb8008300005ff,
  0xd00ade02f0bff59802270002200353ffff800630000200143fffc80040ffff20004c00007ffff000,
  0x802eb004da00f2bff597fe4cff6ae0048c00318005cff8ce003fc00bc80208ff48e0133c00547fff,
  0xffe3800bcfffc60025bffd6801a4ffeea007ec003a800270032e00b0c00bc802c700115fffac00b7,
  0x439c01177ff3cfff5a00d94003c8016d00006000c4000080037000060010bfff880028fff92002bb,
  0x01600003fffe80001000060013c001b80002fffd9ffff4000580d20fd8da04ff3ffe77ff4cffc1a0,
  0x690002a000a4001f8000afffea00003ffff8000100001fffbbfffe80000ffffe0000400017ff6500,
  0x47fd3d004d5ff62400ea7fcf900436000cc000980432ffe7a00503fff08007cfffca000e4000c800,
  0x401d98026d006fa0085c01857ffe1008c6013a402ab8030700781ffdd400817ff5cfffae0007bfff,
  0x0001c003180007000cdfff84008f7ffaf00215ffebc00867ffdd003ddffb84019e7fedf006560003,
  0xffe5fe79c042e8021cffa06002abffa67fa93017be01bcbfbee7fcc50059e00d8bfdea7fffb001e2,
  0x0090004a00004000180000ffffe00124003d800010000600003fffb7fff3000e5fffec000580000f,
  0x138072500c92001ac009080065000fa00124001880057000fe000dc0035800010000200003fffe80,
  0x8400c48020b0067dffb63ff7e7fb81001e6001ec00297fc71002d600c0c009a7fa03009920022c00,
  0x9fff5400487ffe300105fff9c00827ffa3002ea00164001180127004060048c011d8008afffca000,
  0x00b4a00373ffbb800d70036dfff2400fd800050004dffffc00128000100061fffdc000b7ffd7000f,
  0xfffb0000200003ffff800090009a0007400037fffd000060004406a57f9cf0103a004cbff417ff17,
  0xfe180012fff65fff6bffe87ffd50000200004000080002fffe1fffec000080001000020000bffb67,
  0x0abffc98001500365ffc53feec7ff9f00531ff70c000680012ff76dffc6bff857ffe4fff56000c3f,
  0x0200023fff78008d000560012c00057fff6fff6600234006880080ffeb1ffcc3ffdd800d3000f600,
  0x8ffffa0005c000080009000020000c00008001affffa0004bfffe800090001600073ffee8004d000,
  0x100099fffbbff9b800eaffee600b6c00867ff16ffd9a00084006b7fe4]

private def branchW80 : ℕ := chunks [
  0xffff7ffff0000600c3402727ffff0000a00023fff480017005fe00013fff780020fffb9f6efc108b,
  0xf21c14447f3d701249ffb44059b7fedb0096dffa3bffba7ff64ffdfe00003fffe800cd0062a00003,
  0x0a600734017b7fecaffcb1fede400b9801230008dfec63ffb0804c300331fe404030680034fffc1f,
  0xe9000aa000d3ff648003d0005dfff8c006080074ffd1a0021400a5800a70035a002abff2b7fe9500,
  0xb7ff4d0050e00a4400d17fecf00895fffdbffce7fffd0001600004000d7fffefff39fffb400217ff,
  0xc000080002ffffe0001c00a0801bd0000200014000480001082adff30c0246801dcffbba005dc033,
  0xff9ec00777ff5afff01fffabffd87ffdb0000200003ff3c7ff010000200004000080002ff4e5ffad,
  0x00da0008bffb6800210034dffd0bfee47ff5d00629ff54c000b8001cffbe9fe36400977fea500271,
  0x0310001dfff9bfff5800810002e000a3fffb7ffd4fff82001a4005880048ffe41ffbbbffe5800c10,
  0x537fe55000020006400008000700001ffffc000180018ffffe0002400007ffff00002000dbfff280,
  0xec00007fff7000020000bfcf18084b0002a00203ff8a80114fff4e004b4004a7ff6affdc1fff3c00,
  0x20015c001b8004f000120009400007fffd000020000400258007f00001ffffc000080002fffea001,
  0xff8b2005ec017880146ff466012e400478002300e8e01994003680127000ce0017c00228002d000b,
  0x00270025e008440093802430011dfffa400178019d0040200cebff697fef6ff6de003e4003780054,
  0xfff8002500002000cbfffb80016fffae00203ffea80092fffc20021bfff28010efff46005ec002d8,
  0x004000080d3cff31a01f84008f7fe8cffe2601634006a7ff7900196006bbffe4801ed0000a0009bf,
  0xb9fffc3fffd80001000060000400007ff6cffffa000040001800010000200134000f7ffff0001200,
  0xefff5200ad3fedd8001100021fef3bff917ff08fffd5ffeac00197ffbd00031ffeabfff07ffc6fff,
  0x8000effff5ffed40046800d900115ffd53ff977ffb70019e001c400177ff8b0002e00693ff8e7fdc,
  0x00018000100039fffec000a7fffd000120002c000f7ffdb000a60000400057ffef0011a000bc0028,
  0x00a3ffe57ff2b001e1ffdc4016880108ffe31ffb1c000e800d8ffc81ffff4000b800010001600004,
  0x00200004000080047000e20000400008000100001fffcc0036800010000200003fffe7f9df011520,
  0x370029200094000580175003c9fffd4002b800110006e0004400088000b0004a0001c000e8000100,
  0x8800130012e003640098800ed00289ffeabfff17ff07000620009400077ff0f000e60004c00417fe,
  0xc00177ffeb00085fffac00237fff7000bdfff34005c7ffbf0019a0005c00468009d001ee0023c007,
  0x000dbffd97feeb0096a005a3ff5a7ff950021600233ffe3800010005600004000b8000300035fffe,
  0x000200003ffb97fffd00002000040000800010009a0005c000080001000020000406cb7fd5d006da,
  0xfa70000a00003ffcc7fffefffc200013fffc80002fffee0001bfffb80000ffff5ffffc0000800010,
  0x027ff8cfff01ffdf3ffcd7ff90ffff5fffd3fff180016fffda0002c00227ffc300069fff4400487f,
  0x8c00047ffe900011fffa400027ffd30003dffecc00107ffaf00001ffe93ffe47ffb6fff9dffeec00,
  0xe00074004b7fe62ffe760036c00287ffa0fff4e0017400007ffe900001fffdc00007fff700009fff,
  0x00a8a017dc00007fffeffffe0000bffa780268ffffe0000c00017fff8fc57e07104000e7ffaefffc,
  0x0141000560001bff9280c0cff6e200e7c00458049300082007cbff957ff8b00065ffadc00007ffff,
  0x01a7ff04ffe8dfff94000880084ffe51ffe6bfef5800eb000620013bff3e7feb5002860016bff618,
  0xf0bfffd80014ffff60005c00137ff390004dfffcc000a800110004dffd6c0011800810004a002240,
  0xb5ffea4009080326ffece006ec007880076fff0a00623fffd7ffc2ffffe00003ffff8000500005ff,
  0x100001fda9bff4b8000100002000040000801fb0024a00004000080001000020db83ff62802ab000,
  0x8001afffcdfffdbfffc7ff62ffea6001bbffbe7ff78fff85ffe83fff380050fffc9fff94002a8000,
  0xfff67ffef00096000e4000e80012ffffa000c4000e80086fff8e0000bfff4800790009dffeec0005,
  0x0004000980000ffffe00003ffff7fff900065fffd400077fff700015fffec001780000fffda00003,
  0xf29fffac00047ff98fffe200143ffb87ffb900012000bbffce800030002200004000180001000020,
  0x050002e0011c003a80001000020000400007fff3000ea0000400008000100001fe76404477ffc4ff,
  0x37fffb00135ff9f400988002b0000e0069c01027fff5000c20005c0013800090002e0003c0009800,
  0xc008580095001f60005c004c800ed002920037c009f7ffa2fffb5ffbb4001d8001500025ffbac004,
  0x0000c000d7fff900061fffac00247ffeb00095fffdc00327ffc900189ffefc0069800190011e0029,
  0x1b05ff40c018a8001afff81ffb9c024c8015cffd71ffe14007f8008cfff660000400168000100032,
  0xffefffe9ffffbfffe7fffaffee5ffffc000080001000020000400278001900002000040000800010,
  0xfb80009000b1ffee400227ffc3000cdffed4000080004ffef5fffbbfff07fffefffe60001bfffd7f,
  0xabffff7ffa2fff85ffeb3ffe57ffb500005ffe33ffba7ff6cfff45ffe4bffff7fff8fffe60004bff,
  0x1fffa400007fff700001fffdc00027ffe300011fff9c00047ffe700009fff3c00107ffab00041ffe,
  0x1000a1fff8bfffb8001500131ff9cbffa1800d7000b1ffe9bffd3800690000]

private def branchW90 : ℕ := chunks [
  0x0006800050002600014000780001000020000400007fff5000d60000400018000100005fe724048f,
  0x001400087ffa7000360009c00137ff67000ea00064000480087001e9fffa40017800010003a00004,
  0x08200034000e80039000c6000cc002f8000d00026000ac002c80041000d9fff1bfff97ff590005e0,
  0x01000160000400048000100011ffffc00047fff900031fffe4000d7fffd00035fffdc001c7fff100,
  0x080001000020000407067feed002da0004bfff37ffc1002ea00143ffe27fff3000a60006c0008800,
  0x400097fffb00009fffe400027ffff0000a0000400018000300002000040000800010009200044000,
  0xfffec00087fff500039fffd400047fffcfffee0002c000c80000fffe200043fffd7fffd00055fffa,
  0x0001fffec00027fff300005fffd3ffff7fff2fffe9fffabfffb7fff100005fffdbfff77ffeb00001,
  0x01900029fffcbfff88001900001ffff400007ffff00001ffffc00007ffff00005fffec00017fffb0,
  0x0080000ffe6e00ca4000080001000020001bf53b815cb00035fff4400047fff700025ffe8bfff280,
  0x0bffa480098fffe9fffd3ffc080486ffd0e0046c000d801670001600263ffde7ffe2fffd1fff2400,
  0x6000bc00078000d0005a00114002a8006300005fff43fff98000900055fffebffac7fff50005e001,
  0xffffe00013fffe8000cffffa0003c00047ffe4fffee0008bfff78002d0001200004000c800290003,
  0x00a70004dfff4bfff7801a700095fffb400088005700026000cbffff7ffff0000200014000080006,
  0x0057ffe30000a0005bfffe8000d0000a0000400008026cffff200004000080000ffffe0a673ffc08,
  0xf5c00067ffff0000a00023fffc8002afffe9fffc40006800070000600064000c8000700001fff6c0,
  0xe20001bfffa80002fffd5fffe3fffc7fffaffffa00013fff17ffd8fffc1fffd3fffc7fff4ffff9ff,
  0x70005200003fffd80000ffffe00003ffff80002ffff200003fffe80000ffffa00003fffb80008fff,
  0x80001000020000400007f9c3011fa00013fffc80008ffff200083ffce7ffd3000620007bfff87ffe,
  0x00388001b000120023c007d7ffe90006200004000c7ffff00016000040004800010000dfffd40039,
  0x003400098002f000ba000fc00357ffc6fffe1ffd5400178000100021ffe84000e8002500055ffdc4,
  0x011fffe4000c7fff900035ffff4000e7fff500075fffc400218000d0003a000ec003280035000c20,
  0x0efffd1fff0400b880050fff89fffc400288001b0001a00004000580001000120000400047ffff00,
  0x27fff900009ffff40003800010000a00004002680013000020000400008000101be9ffb7c00b0800,
  0x4000e7fff500011fffebfffb8000b0003600003fff780010ffff5ffffc00147ffe700025fffec000,
  0xfffcc00017fff4ffffdfffcbfff97ffe8fffedfffc400017fff6fffddfffac00017fffb00021fffd,
  0xffe20006400007fffd00001ffffc00007ffff00001ffffc00017fffb00005fffec00007fffb00009,
  0x0050000200004000080000ff33602804000e7ffd300011fffdc00097ffa2fffca00064000a7fff2f,
  0x088000efff86000bc0003800030006e00163fffd80011000060002c000180004ffffe0001bffff80,
  0x7c00088001f0000a0001c00088001f00036000a3fff87fff6fff9e00034000280004fffba0003400,
  0x20000c000080002ffffe00023ffff80008ffffe00023fffe80012ffff60005c00028000900026000,
  0xfff120024c00037fff6fffd600234000e7ffecffffa0007c00048000b00002000140000800030000,
  0x0006ffff200013ffff80002ffffe0000400008000300002000040000800010000200004000080ef0,
  0x002800050000a0000c000180004ffffe0000400007ffff00009ffffc00017fffd0000a0000400008,
  0x00400008000100005ffffc00017ffff0000600004000280003000060000c0001800010000e000140,
  0x060001bfffb7ffff0000600013fffe80001000020000400008000100002000040001800010000200,
  0x500149fffcc00237ffeefffe200003fff28000100001fe644050d80010fffe20000bffff7fffb000,
  0x7ffcb0002e0003400037ffc6fffd2000ac00087ffc1000720000bffff7ffc5003ddffd6c003e7fff,
  0x000180001000120001bfff780007000220001c000980008fffd1fffcc00028001100039fffbbfff6,
  0xffd4001880000ffff6000040000800010000200003fffd800010000a00004000280004fffda0000c,
  0xffe0001400017ffff000020000407897ffb5000ce0003bfff880017000f9fffe400148001b0002df,
  0x00ffffdffffc000180001000060000400008000100029fff7c00057fffd00015fffd400047fffaff,
  0x08000100002000040000800010000200003ffff7fffeffffe00003ffff80000ffffe0000c0000800,
  0x40000800010000200004000080001000020000400008000100002000040000800010000200004000,
  0x100025fffdc00018000100005fffd3ffff8000300005ffffbffff80003000020000]

private def branchW100 : ℕ := chunks [
  0x00168000900006000ec002d7fffb00022000140004800030000a0000c00028000300009fe65404f0,
  0x001c000380011000420006400147fff0fffedfff3400068000300009fff6c00068000f00021fff24,
  0x005ffffc00047ffff00011ffffc00047fffd00029fffec000b80005000120004c001080011000420,
  0x04fffedfffac00458001afffddffff4000f800090001200004000280001000060000400018000100,
  0x08000100011fffe400027ffff00005ffffc000080001000020000400008000101dadffe040045800,
  0xc0002800050000a0001400018000300009ffffc000080000ffffe00013ffff80002ffffa0000c000,
  0x00004000080001000020000bffff80002ffffe0000c000080005000060000c000180003000020001,
  0xfff60000c00037fff6ffffe0000c00027fffd0000200004000080001000020000400008000300002,
  0xf1f013260885bfd95805baffdb600c5bff85801570000600933fcc2809f90001dfffc400017fffef,
  0x95801f30086601943ff6e7f788fefa20075c00c98007eff3c5ffe6402ba8042efe43e02e9c00977f,
  0x73ffee80084fffb1ffbfc002a80050fff62005a400a17fabd001ba008a4008c803070036dfe66bff,
  0x60c273ff0c808ef003fe02243fe9f809c300021ffce3fffe8001100002000c3fff97ff06fffc6001,
  0x0023609afc0152809270016e00fbbff98802f4fff2e0099c005b80eecf51b21465bfe087ffc4fffe,
  0xff690088a0222c06467fd2afffd5fc9e400d08028b0010dfbcac052780fc300731f9cc409e48010d,
  0x0dc7ff5f0041dffdec017f7ff8b0075dff98c02d2800a9007b60102403268042d00f5e007a402027,
  0x343f43c80348feef60165c00447ff2500b620002c00957fffd000fa0001c005c7ffdb00221ffdac0,
  0x5a0039bff93806ab05b5dfd94404927feb500cddffbac01557f953014420b81bef3880ba0fec51ff,
  0x4fe96dfe863fe75801df00729ffcc3fabb7f6510056a006bc00657f7a0ffb2e025ec00e37f2cf015,
  0x80028ffef60008bffd380008ff946005f3fea7800c0ffd4a0059bfb487fec2ffebdffd5c00608027,
  0xffd2806d904381fd8840941806c700acdfe47407d980014ffc55fffdbffdc7fffafffb20003bfee5,
  0x168bf34f8149d002920044c149c7f8cd01a89ff74c02077fc590061dff9dc07d27ada30a485ff303,
  0xb560267400a4808290076e02224054280edeff9ca006abf9df800e7004e600113f88a80c03018b20,
  0x02fff8a00873ff9880278ffe4a00b33ffa9804feffd1e018ebfebe807fd0011601d8c02e8808a900,
  0xd7dde101619fd90bfb7c7f50f01415fbd7400c5803350054a002ac00038021100006003240005801,
  0x3fb6f7fd650123a00a8bf9ca80adb001ddffbe402298388cfe4f202f23ff4580a80ff1f602d0c14f,
  0xfdaa3ff817ffd6fff0e0043c013c7f4e0ff529ff66c00eb803beffde1fd5c3fb04802f30033a0033,
  0xffedfff03fffd7ffe100019ff74400107ff9900035fff04000e7fc67002c9ff69400587fee3002e9,
  0x4d30014203f23d63884f68ff8c9ffeb40356823aafecfa0496403398059eff2b603d5c00077fe24f,
  0x257f29d0033a00ab4003f7ef930143203dd402007e6a90288600444008b8255700c8201f9400b580,
  0xa402067fe4100c0200294022d8044b00d5e011a40402801c300931fffbc026e808ef01a09ff3fc00,
  0xdffeec028d8000700281ffff400438000700189fff6400997ff63003adffd5c01167ff8300629ffd,
  0xffe2200d2c1bfc7f27701721fe49407d482deefbc5a02ee3fb037fc00fd7220120bfb24805150024,
  0xfa2cffa320088401ee7ff18feb35fda340160801f30017dfde5bfe7f8099d00459fc8b405a7800ce,
  0xfc180020fff5e0008bfe2680174ffaca002cbff6180166fed39ffb33ffbb7ff65001b60097bfa6b7,
  0xafc12187f6b70248201b1402eb7f95901f7e0003bff0e7fff6fff75fffebffee8000effb96000a3f,
  0xee029bc078480464fcfb604f8400958010104c7201af403f38019d02119eb91428997fcf6ffece01,
  0x5008f201c04024280831003b60128400238054d01162033abfe6d80028fe4560071c01328008afdd,
  0x8008d0000e00323ffeb80138ffeba007a3ffa88023cffefe00cabffad80440ffc7e0187400588046,
  0x1058c5f72a4059e7f642ff7e5fac7c02297f65d009a2003dbffdd804c30000e0051bffff]

private def branchW110 : ℕ := chunks [
  0xfaa87f5d7005c20058c006c7f6faffbea0241c01197f415014860040bff88807b705c7dfc9ac06db,
  0x05b3fec4800beffd86005cbfb4e7fef2fff6dffdd400788028cfe981fe9dbfeb08019b006f5ffc2b,
  0xa65fe47c07aa80014ffc61fffdbffdf7fffafffba00033fee780022fff1e00073ffdb80002ff9720,
  0x8efccc2052c400a280117051b5fe3840b037abf90a145ff0ebfff2806c90428dfd7ac094c8067d00,
  0x2809930028a020a401d2808730152203b8bfe75801b0fe7aa00374014080042fe26602fc40637805,
  0xbffe28021cffe62009d3ff92802c8ffea6013ebff498062effafa01fdc00448076100b8e0226402d,
  0xf78bc05927f636fedf9fd494050a7ef590033200cfc0152800bb0000e0083c0001800c7000160040,
  0xfdc1fde33fbee801d300336001f3fcf97ff8f00afe01093f8ff80bb100255ffc8403cc8258305491,
  0xefd000ae0012bffd88016700281feaec006b8021f0022e00c0c00da7f99affe46007a4021d80654f,
  0x0380894ffa7e0273400087ff38ffffa0004400008002efffe5ffc13fff28005afffba00213ffec7f,
  0xbc054980f6b007d1fa09409bd80121002120ae9bd482851c0ff839ffefbfffa830a6ffc3e023ac01,
  0xa010b403478044500fa6007ec02057ffb10093a02164063c7fd0cfff9dfc87400e08025100121fba,
  0x001020001c005e7ffdb0022dffd9c00e37ff5b00435ffddc01887ff7f007b1ff98c02dd800b3007c,
  0xee3707d660b32bee9d80b3efecb1ff313f40f80322fef160158400307ff2500ad60002c00987fffd,
  0x9ee7b780f87ddf610befea7f952fe2d5ec2941fa58078504322062c3e6d3833e8fc132045cbf7a97,
  0x963fc538024eff1820042bf44381078fbdca03e73f0a38026af959dfaec3fa617ed90fef0a0154bd,
  0x962ba9473af7e6ff14b8e1698c051a7f2ff0b95e001f3f9a57ff90ff905ffe43fe498020efdca200,
  0xada3da2adb2ca648b34af377a1017430657ca0f0af0dfa3cc12ed7f82f10afec3d765f3087143079,
  0x8374f00bae14abc03aa84d9f0277a14b043be98e6550c01a300140011802eaf83de11593ddc583ca,
  0xdf207e284fc60df501bfffd81170ffdf603143ff7d80c210032a001e3f7a383014fdf0e0bc73fd2e,
  0xcf1c039f7fa50fde56077c3dcbb82066f738206ed2006271bc4f14d1fd15bb8d56bca4f915deaf73,
  0x04e0f593ffbd84b03058ae0f4b4133d83530fefd616b9c352986ac5083ca11e0bfd94816a502d01f,
  0x0affe8e04a0c003d807610010a01e3bfebf8171aff44e04c83fd1581334ffc6a091d3f41383f1efd,
  0x781238fd3be0e6e3f60684712f1e7a282d3ffef7fe3cf06f25d66c4faf7541af5eee1327426ca7a3,
  0xbe27c7dc9cf9e01f83dbeab680638f7055ea933d57f7c7a0f903e00a43f7cd7ef09011a9feb94032,
  0xffe83fd0c7ff92ff3ee007f3f6d4804aefe14e012c3f8638015efc6e204c63e6cb8135af9d6a0014,
  0x3be5e61c40fb5817fb009cdfebd4048286218dd1c9dfc0c467483fb2f8f25f08fc264780096fe2c5,
  0xd690801e0947418dd7f7e90b5de1d93c392082f5b06b8dfecd40b4f81986feed9ff48bfe487ef2b0,
  0xd58007900e8dff5fc0b8f7fa1302715fe8fc09667fe37048ddf9a7c20e97e9bb0750dffddc258882,
  0x742ed47912d1401dfba3c08e878a132ec7e26af3ae4e7a43508a8a1497bc8477ff47025060021c03,
  0x9f32f3f1347d82f00c71ee083cef37a65cfb3d5f576401447ef9cfda020207401428016102475fa7,
  0xfff41fe8bc00fe7eda500989fc1f4024d7f0e9002bdf8dd40a4a7cb2f023a9f4524002a7c4ecfb6d,
  0x102c82015ec05357f7810bad5ba3dbc1a18860708f39f268bde1d85a3300131fc58bffc97f9de]

private def branchW120 : ℕ := chunks [
  0x0e8e8130102fa20245c1e81826d50515a04b740bb97fd1f02e4dfe46bfc3e7fa14ff58de60042027,
  0x00ac01b67fea7018fdff3fc04b47fd0b01281ff3140c117f5e3039c9fda4c0d707ffb9058a60597c,
  0x9adee33c8fd37fe7101cf9f5363940b80370f8459fbbe3f377802c2fbeea00014059a8002b006f60,
  0x24fee1dfccfbfc407f58cfe771fb9ebf69a7ee22fecc5fd8540064806bd00d5dff7b4007e7ff250f,
  0x97fe8efffe5ffa4c00657fc6900275fef34009a7fbd100369fe47402097f48b00799fd58bff327f5,
  0xbfb15809b2fe429f8a2bfeec7fe80feaf218b14078c7f9c2feca203f4403a47faf6fffbdff343fff,
  0x023140090809a1013ea04824042980f690003e018e4021380b8afff6e01ff3f7c280ad4fba8a02e5,
  0xfff200913fffc80140ffff200503fff580194ffd3e010bbff4e80426ffeee016ebff538094affdce,
  0xf2afebb20763bfc0780fb8fcffa18dcbffba80518fed460590c04ac7f4acff3c6013e4027d7f948f,
  0x7080126ff04200383fc597ff0efee51fdd83f87d7f86efe74dffff3fce77fcb6fecce0031bfcfb80,
  0x4bfff17fd5b0109200023fefa80006ffde600023ff7e80014ffd1a004bbfe3d80134ff906001e3fd,
  0xe00fa405e57fff700f7dfbe1405697daff0196e0cbe404c780619000620362405677fbf301b9e01c,
  0x00879ffa94020d7ff7700b75ffadc04b07fed90115a0048404d080a37024e20201407768001f00c6,
  0xf6cd02cba025d3fa587f9970088e01233fc837fff900489fffe400a27fff900275fffac00ca7fe99,
  0xb6c7f11eff1f9fce33fffe7f9ceffa95fdacbfff47f93301e55fd75c11337e7f70c6e9ffeb4026c7,
  0xbe400037fef700029ffa34009c7fc7300255ff234003c7fae100215fe0c4007e7f8a2ffe1dfdca3f,
  0xe20c10c19848098b00b220032c06a980adeff6e60389c03ba7ff8affc6e01e2c00047fdf500011ff,
  0xaff56604ad3fd908116b003a20900c08418179301bba04d73feba823710229605d8c037180e36f8d,
  0x7fd6901601f74dbffc5807030002200934000880242ffe5201f0bfedd8070effb8a01be4000880d3,
  0xf90e805aafe69dfdc03f85f7fd4cfecb21556bf49c89a31001be01f0be6037bb4d029b5f084bf245,
  0x0323fe408017cff722005dbfdd07ff6eff2e600a2bfa718024cfeb49fea8bf8887f4cafde4dfda9b,
  0xe0a0155bfff882a5701e2a002cc0de5816f2ff9be002d407f980068ffa7dffffbff4d7fffeffd420,
  0x8100329fff3c00fe8000d00366004f400f6800ff0041dfff9400e38021f004edfee6c04d9830b2ff,
  0xf80164ffd8dffff400368000300065fffec00217fff3000f5fff5400457ffdf0015dfffc400737ff,
  0xc00e980248fff5e00dd402198043101cf1fd28c10217ff99002f1ff614069e80348ffaa9ff824015,
  0x00103fff4800e6fff8a0031bffd9800befffde005a3ff8780284ffcee009c3fffe802e500386009f,
  0x0e6e0014c009b7ff8eff78203d4c03817f908ffa8e00b2c01c67fc14ffff2002e400028004d00022,
  0x10]

private def branchW130 : ℕ := chunks [
  0x00437fff1001cdfff1c010e7ff8d002e60003400da80135004ce003fc00c37ffe50038dff49c055e,
  0x0be3fed17fe13003b2006e3fef67fffd000ddfffec00228000300061fffcc003d7ffdf00165fff5c,
  0xe420094bfffe802e50043600aec00b8801fefff5e00dd407cd7f4ab04081ffd5c00e17fd8101ac20,
  0x9cffff2002e40008800430000a0012bfff4800e8fff660030bffe3800c2fffde005a3ff34802a0ff,
  0x5804c3006f200f7bec458295f00e9e0012c00338007aff84203d0c037a7f950ff94200bf401ce7fb,
  0xc0005800a3000ae010fbffb6801c0ffede006f4014c80898ffbf2015cbff0d8050afff32037dc020,
  0x11623f9a88431d0002600d8bf9ae7c9f701cbdf8ae3fd127fa5d00fbdfbfc3ff768045d000160029,
  0xff4e00013ffff80004ffffdfebc3ffbe8002cfff6e000b3ffde8013f00401ffe9bffd67ffb2fff7a,
  0x104fff720021c04de7f7e3012c20014c00887fba100a76005d3ff527fffeffff5ffffbfffd7ff26f,
  0x1a8003900159fffec001f7ffe5000fdfff6400728000b000c6001ac00667fa63011ce0297bfd3980,
  0x8c034180158fff8dfff640086800a2fffd600004000e800010002200024001a7ffff00031fffc400,
  0xe0010bfffc8007efff9200324000c800d900016003c400588010f01b2200bcc08f9800c7001ae000,
  0x00219ff803ff838004f00119ffb73ffff8003b0000200063fff880012ffff6000f3fff48004affea,
  0x0032ffff6000fbffeb800f4fffd2001bc000580060ff4f2023cbfd9f7fbfcffed9fff13ff208006d,
  0x0a47ffdcfff960036400587ffb100002000740004800350000200043ffff8001900076002c3fff88,
  0xfa400247fff9000fe0005400747ffcf001760002c007880d93005ee047c40056800f70005a01a2c0,
  0xd60043bff027fef3000a20021bff6a7ffff00075fffc400098000100031fffec001e7ff550008dff,
  0x9001b9ffeec006e8001d00999ffc6401407ff29004a5f6d7411db7fb3eff7f9ffd6bffeb7fe4d000,
  0x7f93efcf6601443f9bd7fcd4ffb1e00b23fc91800bd0086e000140028800050009e00bdc031e7ffb,
  0xfd397fe98ffff20006bfffc800190026a006fc000480021000120008420b58028d045060042c00e0,
  0xe3c3ffb17ffa4ffe3a0113bff7080124ffed6002c3ffaf80096ffcf5ffbbc000080007000020001b,
  0xff795f]

private def branchW140 : ℕ := chunks [
  0x0017800010002a0012400427fffb0006dfffc4001b7ffe300145fffec002d7ffc900145fe6bc0474,
  0xff74000e7ffbf01b49ffd2402e88002100069ffbf4023b80190ffd21ffd2c006e800c2ffe75ffffc,
  0x0a1ffe9bffd08006700001fffb400007fff8ffee1fffd400017ffe70000dfffbc00298000500005f,
  0x36fffc6002abfff880034ffff60016bfcd2808d4fff55ffd8bfff480007000f5ff87bff9e800bd00,
  0xd80060ffe1a011ec00c17fea6ffe660030400677ff08ffffe000bc0024800890000200053fffd800,
  0x3fff67ff72fffee00003fffc80002fffce00154000380006fffde0000bffee80d92ffe9e0173bfff,
  0xfff94002c7e2b503925ffea3ffb17fffefffd6001c3ff0f7ff410016600183ffd47ff9b000f60000,
  0xef460040bfe327fef4ffe460024bff068054100c9a0000c000f800010003dffd24015f7ffe5000b1,
  0xe9500001ffff400007fffd003f60049400027fff500009fffd41b727ff4b016d6000b400497fdb2f,
  0xfd80014ff3860249bffc37fecafffd9fffc4000b800e100121ffe9c00008002300099fff2bfb527f,
  0x73ffdf80133000d1ffe8bffe98003d0006dfff3c00008000f000020001bfffa80070ffffe00043ff,
  0x9fffc4000d80000ffff600003ffff800490001e00003fffd80002ffff20383bffd58027900012000,
  0x000f20000400037ffff00021fe6f4048280046fffc20001c000080024fffa1fff84001680016fffe,
  0xfffb01bedffeac013c8000300045fff0c009a80066fff51fff2c001880034fff820000400077fff5,
  0x0047ffff00045fff43fff08002d00031fffd3fff88001b00001fffec00268000f00001ffffc00007,
  0x10008dfff840]

private def branchW150 : ℕ := chunks [
  0x00197febeffbe200353ff117ff56fffca001cbff7a7ff35006a60000c00068000300019fa9cc0af0,
  0xfe7bfffa8002b00055fffa3fffd8001b004d9fffd400007ffff00001ffffc14ce7ffe7007b20004c,
  0x049fff8bfff78001700021fffc4000080005000020000bfccd80a010004a0008c0002800030008df,
  0x06ffff9ffffc000180004ffffe000040000800010000203bc3ffea800f9000060002bfff58007900,
  0xc80020fffc9fffbc000a80012fffda0000400027f997013c20005bfff880002ffffdffffc0006800,
  0x3ffff8000d0000dffff3ffff8000300005ffff400008000101dadfff54007c800010001dfffac003,
  0x00704000280016fff51ffb6400237ff5cfffadfff9400137ffa6ff31e0288c000b7fff1000060000,
  0x030dfded4056780018fffce0000bffff8000700021fffcc000a8000500001fffe4000580f12fffaa,
  0xfbd00a3e059b404457fe730024e00b6407ff7bcf10ee1dfee6402c98008301121fea440357800d90,
  0x10af41fe2fc04b57f]

private def branchW160 : ℕ := chunks [
  0x05017ff9b00fe2000c4016a8024b01ff5eecb438b47fae300b75ff4ac11658014f00449fe04c05dd,
  0x5e73fc6080992fff1a0126c0b3a8128af7a0a1dc23fd758065900216022dbfae180c6f0b23dff62c,
  0xf2204f33de5687c36fed1e031d42c967fd870130a000ac091b7bb2b0e2d1febec02cf7f8a304a0e1,
  0x10b60deee8c3e50858d6ff]

private def branchBits (i : ℕ) : ℕ :=
  let s := match i / 10 with
    | 0 => branchW0
    | 1 => branchW10
    | 2 => branchW20
    | 3 => branchW30
    | 4 => branchW40
    | 5 => branchW50
    | 6 => branchW60
    | 7 => branchW70
    | 8 => branchW80
    | 9 => branchW90
    | 10 => branchW100
    | 11 => branchW110
    | 12 => branchW120
    | 13 => branchW130
    | 14 => branchW140
    | 15 => branchW150
    | 16 => branchW160
    | _ => 0
  let a := i / 10 * 10
  s >>> (19 * ((i - a) * (341 - a - i) / 2))

private def rootW0 : ℕ := chunks [
  0x0026800450005a00114001580045000560146401c28051d006860147401877fe96ff97dfbb4c0df2,
  0x000c000480003000120000c00047fff900021fffe400087fff900021fff1400267ffc500099fff14,
  0xa4dff3a402b27fccd00a2a0000400018000100006000040001800010000a00004000280001000060,
  0x650005e01c6c025f806fd008c601b4c02127fe00ff6cdff29c02c57fc8900a71ff32402bb7fcab00,
  0x57fff500029fffd4000a7fff500029ffeac00327ffab000c9ffeac0032800650005e001940017800,
  0x40002800010000a000040002800010000a000040002800010000a000140005800050001600014000,
  0x0296c032b7fc86ff021febf4041c7fae300f45fed4403f07fb3900ea1fee8403c87fb8700e120000,
  0x0035ffdac00477ff6b0011dffdac0048800c30001a0030c0006800c10001a02f1403a080afb00d9a,
  0x0030000a0000c0002800030000a0001c0006800070001a0001c00067ffeb00035fffb4000d7ffed0,
  0xfa7f64701c65fddb4070f7f79101949fe20406547f891016d5ffffc00027ffff00009ffffc000280,
  0x93de51acb7edfcc21b63bcacf83bb4f77cdee84c1b5280f6b04276042f40d187a240f551dfd82c07,
  0xdfcb43e9fb7f2c2fa895fcafbea857ad30e7fe9ecb7ba6597b80ceb2aa06febd85282138f6f8e091,
  0x01361f2d9403df7d2b900c2e00423fc5f80108ff17e0041bfc6a80b02fbdfa02bf3ef8880adefbec,
  0x01cefdbc2028c3f737808aefddca01df4028b7fd6707dc49570c9d7e752a702fd1e82b407247b893,
  0x018800490006200124001880047001c60033c0071800cf001c600333ff1c801daffc7a00753ff208,
  0x0140000800050000200013fffd8000effff60003bfffd8000efffda000bbfff68002efffda000bc0,
  0x220292c03967fc530053dfefac015b7fc2700509fefe4014e7fc37004d9ff02401417fc430000200,
  0xf0029e004f400a78013d002a600503feab802d2ffaba00b23feb3802befcb6603b5bf3bb80c06fd1,
  0x80016ffff20005bfffc80016fffca00113fff280044fffc60011c00248006d00092001b400248006,
  0x01fe7fa610074dfe8dc01de7fa9f006ddfe9dc01c17fad900002000240000800090000200023fffc,
  0x0a8bfd59805d4ff592016dbfd6d8059cf9ef606dabeb4081466fb75a03e0c062c7f9ab007c9fe7d4,
  0xf8e0023bffe380090fff8e002440047800e500122003a40047800e70051600a740148802a90051e0,
  0xc700bb9fdb3c02ed7f7af00006000440001800110000600043fff88002cfffe2000b3fff88002cff,
  0x57e14c5bdce287b3bc3e832e2f56ca0667438eb7bbe300f69fd13403c57f59900d55fd6dc034d7f6,
  0xc3c998caed0e58a2f2cc36708af1d3ba9a91b3cc2889df83290a665513bb3d7dcc8f8295f761be62,
  0x046c40047811b10011a045e3f94882c46fe5320b0abf95b82b8ef98662414be63f88f18f9a2e2337,
  0x004e00043fc6f808a4f97c204c2bfd4d8017effa16003a3fee48009effcbe001fbff4c800630011e,
  0x0190001a0007c00068001f0001a0007c003d8008f000f600234003d8008b000520004c0014800130,
  0x0080003000020000c000080002ffffe0001bffff80006ffffe0001bfffa80018fffea00063fffa80,
  0x54003b8008d000e20025c003b8008f000e60025c003c80091000020000c000080003000020000c00,
  0x20001c00188003700062000d4001580034fffe6000dbfffb8002f000c1ffecbfebe8030d000e2002,
  0x000020000c000080003000020000bfffe8000affffa0002bfffd800090000e0003c00038000f0000,
  0x00350005e000c400188002f00002000040000800010000200004000080003000020000c000080001,
  0x02d80066fffce00174003c7ffb90004a00053fdd78054300062000cc00178003500066000cc00188,
  0x013fffb80012fffee0004bfffb800130001e0006c000380013000160005c002f8006b000b2001a40,
  0x02000040000800010000200004000080003000020000c000080002ffffe00014000080004ffffe00,
  0x900611ffccbf5ad838a5000b6001ac003280061000be0018400308005d000c60017c003180061000,
  0x8104cfe35dfefebf98d7fd86fe841ffab3e0cb8347500a62072dc048e815b9061a1fe80402697fe5,
  0xffa2802b6ffe8a00ad3ffa3802ad0053a00644014e80191005320061c01c38129300612045c4014c,
  0x92ac3845841d707d3a0a5d4177481bb30456a05bb40ee5811a8fffbe001cbffef80072fffbe001cb,
  0xff1fffc3fffc7ff1900021ffc6400087ff1b000220012400288004b000960012c002280eed16526c,
  0xff000020000c000080003000020000c000080010ffff200043fffc80010ffff1fffc3fffc7fff0ff,
  0xc7ff2d0002dffce4000a7ff310002600004000080001000020000400007ffff00001ffffc00007ff,
  0x400037ffad0000e000c3fff98002efffedfff4c002e8054500001ffccc000e7ff2b00031ffcdc000,
  0x00004000080006ffffa0001bfffe80006ffffdfffe3fffd7fff8ffff5ffffc00017ffa90000dffea,
  0x00160000400008000100002000040000800010000200004000080001000020000400008000100002,
  0xfd7000ca0006c00098091700001ffebc00077ffaf00011ffec400067ffb10000dffed400057ffb30,
  0xfd8000cffff5fffcbfffa7fff8ffff9fffdbfffc7ff5100015ffd5c00057ff550001200153ffed7f,
  0x040000800010000200004000080001000020000bffff80003000020000c00008000cffff200033ff,
  0x1ffd8c000a7ff5b00021ffda400087ff6700011ffdb400027ff6effffa0000400008000100002000,
  0x03e95f44040fbb5c4f3155bde5de41f307bfbd047fe1ce4bf1af8050cfe39e003abfaef871a90001,
  0xf7fb02e42034e40d6b80d410354a034f40d1683e43111960e8b43fd1836710ed1df3e440fab7d035,
  0xccf7e2aaff785fa96bfe377ed62ffa95ffcac025b7ff2b0096dffcac02527f7e102ecdfdf940bac7,
  0xeb400437ffad00109fff9c004a7ffaf0022dffedc007b7f9870100199b93c6cc7b920fec55f636bf,
  0x0e0000400037fff700036000140007800050001e0002c0014800070003e0001c000f8005b0012dff,
  0x100159fffc400518000100002000040000800010000a0000400018000100005ffffc000480001000,
  0x7ff0900241ffc7c00797ff31001a6000e3ffde7ffb500121fffdc001e7ffb700121fffe4001e7fff,
  0x000480005000120000c00048000d0003200034000c8000d00031fff8c00177ffe30005dfff940017,
  0x00040000800010000200004000180001000060000400017ffff00009ffffc00027ffff0000a00014,
  0x281ffff400017ffe500071fff94001a7ffe90006dfff9c00197ffeb00069fffa4001880001000020,
  0x1d000660007400198001d00065fff3c00327ffcf000c5fff3c00307fe21003f9ff9fc00c47feb900,
  0x2800010000a0000400027ffff00015ffffc00057ffff000160001c000880007000220001c0008800,
  0x400357ffdb000d5fff7400307ffe3000c1fff94002c8000100006000040001800010000600004000,
  0x033a3fd5b801aaffb5600323ff3d7bf4301519fea54021b7fd0100551fff6400097ffd3000edfff5,
  0x0bfdff48c02f87fd2b00bb200e1402b48035900a0e00cbc0255818150358204f840aec810f9024a6,
  0x1a10085a0058c019d8000f001660003c00598000f00161ffe9400ae7ffa5002b5ffe9400aa7fd1f0,
  0x1e7ffaf000ca0006c001b7ffa700069ffecc069c7b24312b5a01444060e802e700f26008b4028980,
  0x0400067fff2ffff9ffff3fffe7fffcfffd9fffe3fffe7fffaffff9fffebffb07fff90007dffebc00,
  0xe0016c000080001000020000400008000100001ffff400007fffd000060001400008000100002000,
  0x00251ffdfc008d7ff92fff8a0010c00037fff6fff9a000e400037fff6fff9a000e400128005f0004,
  0xfffcffff9ffff3fff87fff2fffe1fffcbfff87fff30003dfff8c000f7ffe30003dfff8c009e7ff5f,
  0x000800010000200004000080001000020000400017ffff00005ffffc00017fffcffff9ffff3fffe7,
  0x033ffe580056fff9200143ffe780052fff9a00133ffe88004efffa20012400008000100002000040,
  0xc1fff8bfff07ffe300069ffeec001a7ffbd00065ffef401227fed1003ddffc8c00d97ff5afffde00,
  0xf00001ffffc00017fffb00005fffec00017fffaffff5fffd3fffd7fff4ffff5fffd3fff17ffe2fff,
  0x8008afff3e001f3ffd48007afff52001bc000080001000020000400008000100001ffffc00007fff,
  0xffa380246fffca0064c1eac7f82d00c65ff5d401eb7fea8ffede0020bffc78009efff2200233ffce,
  0xe91401507fa5cff8a1fe93bfe407fab6ff959fec63f4ad7e6a8fdaa9fad2bf8097eea0fed96012db,
  0xc01ffd2bfffa7ff54fffe9ffd53fffa7ff57000c5ffa7400317fe9f000c5ffa9401557fa3900551f,
  0x94fff5a0020bffd780116ff30202033f1897e004ff0d1ff573fde57fe54ff9b1ffb8bfed67ff12ff,
  0x0800070000a0003c0005800290000a0003c00038001f000b60025c00038001efff5a0021bfff3800,
  0xc0000800010000200014000080001000020000bffff80009000020000c000080006fffee0006c000,
  0x003d3ff99800d0fffc200093fffc80044fff6a0023bfff7800aefffde00293ffdd8008effffa000e,
  0x00060002c00078001b0001e0006c00078001afffd2000dbfff480034fffd6000d3ff8480120ffe42,
  0x001000020000c000080003000020000bffff80004ffffe00013ffff80005000060002c00018000b0,
  0xf58003efffd6000ebfff68003cfffda000e3fff78003afffde000dc0000800010000200004000080,
  0xc4000d80030fff960017bffe58005efff9600173ff0f801feffcfa0062bff5d8013f0005dfff1bff,
  0x20000bffff8000affffe0002bffff8000b0000e000440003800110000e00044000d8003100036000,
  0xfffb20016bffef8005cfffbe0014c000080003000020000c000080003000020000c0000800030000,
  0xfdab00191ff9ebdfa180a8cff526010e3fe82802a4fffb20004bffe780070fffa200193ffeb80064,
  0xe95805d90070a015a401ac805070065e012ac0c0a81ac1027c205764087c81253019d1feadc00d57,
  0xcec0007800b30001e002cc0007800b0fff4a00573ffd28015afff4a00553fe8f805feffa46017c3f,
  0x32000f3ffd780036fff4e034ebd921895ad00a22030740173807930045a0144c00d08042d002c600,
  0x100001ffff3fffe7ffecffff1ffff3fffe7fffcffff5ffd83fffc7fffeffffa000fbffd780065000,
  0x8000100002000040000800010000200003fffe800030000600003fffe800010000200033fff98000,
  0xffbe80118fff260003bfff57ffcd0007200013fffa80023000be00094002d80008fffedfff3c001c,
  0xfffbfffd7fff0fffe5fffc3fff97fff0fffe600063ffee80018fffba00063ffef8013affeba0049b,
  0x00200003ffff80000ffffe00004000080002ffffa0000bfffe80002ffff9ffffbfffd7fffeffff5f,
  0xc5000a1fff1400257ffc900099fff1c00237ffcd00091fff2c002280001000020000400008000100,
  0x17ffe2fffc6000e3ffdf80036fff7e000dbffe080244ffd9e007c3ff91801b2ffeb9fff14001f7ff,
  0x3ffff80002ffff60000bfffd80002ffff5fffebfffb7fffafffedfffebfffb7ffe2fffc5fff8bfff,
  0xffe84003f7ffad000fdffeb400398000100002000040000800010000200003ffff80000ffffe0000,
  0x048dfff9400c983d58ff05a018d3feb9803d2ffd59ffdbc00417ff9300145ffe5400487ffa10011d,
  0x2a0ff4b9ff143fd277fc80ff56dff2b3fd8c7e95afcd51fb553f5a57f012fdd41fdb2c025b7ff470,
  0xa57fff4ffea9fffd3ffaa7fff4ffeae0018bff4e80062ffd3e0018bff52802aaff47200aa3fd2280,
  0xb400427ffad00105fe5e4040d7e312fc009fe1a3feae7fbcaffca9ff363ff717fdacffe25ff803ff,
  0xe0000400038000b00052000140007800050001e0016c004b800070003e0001c000f7ffe50012dffe,
  0x0011a00004000280001000020000400007ffff000120000400018000100005fffdc000d800010000,
  0xff21001e9ffccc00687ffe100049fffb400577ffed0014dffff400227ffb900119ffffc00217ffbb,
  0x00580003000160003c000d8000f000360003c000d7ffe90006dfffa4001a7ffeb00069ffc2400907,
  0x004000080001000060000400018000100005ffffc00027ffff00009ffffc000280003000160000c0,
  0x7dfffac001f7ffeb00075fffb4001e7ffed00071fffbc001d7ffef0006e000040000800010000200,
  0xd000660007400197ffd3000d1fff4c00337ffd3000c9ff88401007fe8100311ffafc009f7ffcb000,
  0x8000100009ffffc00057ffff00015ffffc0005800050002600014000980005000260007400198001,
  0x00377ffe1000c9fff9c00327ffe9000ba0000400018000100006000040001800010000a000040002,
  0x06abfed5800c8ffcf5efd0c05487fa970086dff41401537ffd900025fff5c003d7ffd9000ddfff7c,
  0xbe1ff4ac02ec8038500ad200d6402838032f009560605c0d60813e102bb2043e4092980ce8ff5720,
  0x63006760003c00598000f001660003c00587ffa5002b9ffe9400ad7ffa5002a9ff47c02ff7fd2300,
  0x38001900079ffebc001e7ffaf01a75ec90c4ad6805110183a00b9c03c98022d00a26006840216801,
  0xc0000800010000200003fff67fff8ffff9ffff3fffe7fffcffec1fffe3fffe7fffaffffdffff4003,
  0x000e400037fff50000200004000080001000020000400018000300001ffff400007fffd00019fffc,
  0x0275ffd7400937ff7d00231ffe4c00077ffeb000460017c00128005afff9a000e400037fff4fff9e,
  0xffaffffdfffebffff7fffafffe1fffcbfff87fff2fffe1fffcc000c7ffdd00031fff74000c7ffdf0,
  0x0080001000020000400007ffff00001ffffc00008000100005ffff400017fffd00005ffff3ffff7f,
  0x74000c7ffdafff8a00143ffe28004afff9200133ffe380046fff9a00123ffe580045000020000400,
  0x1fff83fff07ffe0fffc1fff8400187ffb700061ffee400187ffb900489ffb3400f67ff230035dffd,
  0x00001ffffc00007ffff00005fffec00017fffb00005fffebfffd7fff4ffff5fffd3fffd7fff4fffc,
  0x0088fff320021bffcd80078fff4a001e3ffd28006d0000200004000080001000020000400007ffff,
  0xb65804b6ffe8e0091bfff28019307ab1fe0ac03187fd75007a5ffaabffb780082fff160026bffc68,
  0x8e401547fa4500541fe96bfe287fa4eff901feadbfe557fb16fd2b5f9a9bf6aa7eb4afe025fba7bf,
  0x59ffc4bff007ff4afffe9ffd53fffa7ff54fffe9ffd5c00317fe9d000c5ffa7c00317fea500555fe,
  0xfc629f8013fc347fd5cff795ff953fe6c7fee2ffb]

private def rootW10 : ℕ := chunks [
  0x00018000300006001340042800050000e0001400037fffd000f1fffcc000e7fff300039fe77c03fd,
  0x00040000800010000e0000400018000100005fffe400098000100002000040000800090004a0000c,
  0x0460007c00187fff500049fffcc00117fff500049fffd40011800470012e0012c004780001000020,
  0x030000a0000c00028000300009fffec00067fffb00019fffec00067ffe700065fffa400157ffef00,
  0x08000100002000040000800010000200004000080001000020000400018000100006000040001800,
  0xc000a7fff700029fffdc000a7fff900029fffe400098000100002000040000800010000200004000,
  0xfffdc000b7fff70002dfffdc000b7ffcb000adfff6c00207ffe100072000d400297fff70002dfffd,
  0x00060000400018000100006000040002800010000a00004000280005000120001400048000500011,
  0xff300045fffcc000f800010000200004000080001000020000400008000100002000040000800010,
  0x7b8000efff81fff8bffec7ffe4fffbe0125c01b77ffed00055fffb400137fff10004dfffc400117f,
  0x940472803a10109a00d9403dc7fff100a15ffdec023a7ff310081df82ac059e7fb2f00941ff57c01,
  0xdfffd4002f7fff5000b9ffdfc00c77ff7f00319ffdfc00c4800730049a001cc0123800730047a00f,
  0x00021fffe4067e7e3cf08bfa00e2402d6802010071a0060401308011f003ee003d400c27fff5000b,
  0x0000fffddfffe3ffff7fffeffffdffffbffb57fffcffffdfffebffff7fffb000a20007c00087fff9,
  0xfb18000d00002000040000800010000600014000080001000020000400067fff3000020000400008,
  0xfd4000d7fff700039fffcbffdf7ffff0000e0000400047ffff0000e0000400047fffeffed20003bf,
  0x0200004000080000ffffe00003ffff80000ffffdffffc00037fffd0000dffff400037fffd00035ff,
  0x10000200004000080001000020000400008000100002000040000800010000200004000080001000,
  0x80002ffffe00023ffff80008ffffe00023ffff80008ffffe00023ffff80007000020000400008000,
  0xffff7fffeffffdffffc00077fffb0001dfffec00067fffb00065fffa400187ffe90004dfffcbffc6,
  0x000400008000100002000040000800010000200003ffff80000ffffe00003ffff80000ffffdffffb,
  0xffe0003bffff8000effffe0003bffff8000d00002000040000800010000200004000080001000020,
  0x1d00a15ff4b401917fe66fffd2002dc002a8007b000a20018bfd3380010ffffa00043fffe8000eff,
  0xc7fe30fff31ff8e3fe517f8d2ff9b5fe53bfe867f9c9000a5ff0c400527fc9d001b5ff39c0d817f8,
  0x4005d8001900015ffedc00057ffb700015ffedc00377febd000ddffaf400367fec0fff31ff8b3ffc,
  0x001ec000280006fffe600073fcef807fb0209a0104c01638005b00312000ec009380027001b20008,
  0x0002000140000800010001200094000080001000060000c002680087000060000c000280006ffffa,
  0x097000920023bfffb80024fffea0008c000080001000020001c000080001000020000bfffc800130,
  0xfd8000cffff600033fff380032fffd2000abfff7800230003e000bbfff980024fffe60008c002280,
  0x04000080001000020000c000080003000020000c0001800050000600014000180004ffff600033ff,
  0x20004c00008000100002000040000800010000200004000080001000020000400008000100002000,
  0xfffb60010bfff0800390006a0014bfffb80016fffee00053fffb80014fffee00053fffc80014ffff,
  0x000500002000140002800090000a00024000280008fffee0005bfffb80016fffee0005bffe580056,
  0x0008000100002000040000800010000200004000080003000020000c000080003000020001400008,
  0xdbbfff68002afffda0009bfff880026fffe20008bfff980022fffe60007c00008000100002000040,
  0xfa011d3ff988040efc15a02cf3fd97804a0ffabe00bdc00077ffc0fffc5fff63fff27ffdf0092e00,
  0xcffefe0062400398024d000e60091c00398023d007ca0239401d08084d006ca01ee3fff88050affe,
  0x8038d0030200984008f801f7001ea00613fffa8005efffea0017bfffa8005cffefe0063bffbf8018,
  0xffff7fffeffffdffffbfffd8005100041ffffbfffd80010ffff2033e3f1e7845fd00712016b40100,
  0x00040000800010000200033fff980001000020000400007ffeeffff60000400007fffeffffdffdab,
  0x00600023ffff8000700001ffdac00077ff630001a00023ffff8000affffa000040000800030000a0,
  0xff00001ffffbffff80006ffffa0001bfffe80006ffffe0006bfffa8001afffee00073fff97ffbd00,
  0x08000100002000040000800010000200004000080001000020000400008000100001ffffc00007ff,
  0xc00047ffff00011ffffc00047ffff000120000400008000100002000040000800010000200004000,
  0x00033fffd8000cffff6000cbfff480030fffd20009bfff97ff8f00001ffffc00047ffff00011ffff,
  0x00020000400007ffff00001ffffc00007ffff00001ffffbffff7fffeffffdffffbffff8000effff6,
  0xfff0001a000040000800010000200004000080001000020000400008000100002000040000800010,
  0x5b80053000f60014400317fa6700021ffff400087fffd0001dffff400077ffff00019ffffc00067f,
  0x63fca77fd0cff3920014bfe18800a4ff93a0036bfe7381b02ff03a0142bfe9680322ffccdfffa400,
  0xe0002bffdb8006effd7a001bbff5e8006cffd81ffe63ff167ff98ffc61ffe63ff1c7fca2ff1a5ff3,
  0x00ff6041340209802c7000b600624001d801270004e003640010800bb000320002bffdb8000afff6,
  0x0001000020000400008004d0010e0000c00018000300005ffff4003d800050000e0001400037f9df,
  0x0127fff70004600004000380001000020000400007fff900026000040001800010000a0002400128,
  0xf9c00197ffe900055fffbc00118001f0005e00114004b800490011dfffd400127fff500045fffdc0,
  0x0600004000180001000060000c0002800030000a0000c00027fffb00019fffec00067fffb00019ff,
  0x10000200004000080001000020000400008000100002000040000800010000200004000080001000,
  0x80035000a1fffdc000b7fff700029fffdc000a7fff700029fffe4000a7fff9000260000400008000,
  0x000480005000120001400047fff70002dfffdc000b7fff70002dfff2c002b7ffdb00081fff84001c,
  0x0004000080001000020000400018000100006000040001800010000a000040002800010000a00014,
  0x04dfffc400137fff100045fffcc00117fff30003e000040000800010000200004000080001000020,
  0xad01679fecbc02507fd5f005ee0003bffe07ffe2fffadfff93ffef80497006d9fffb400157ffed00,
  0x6800730048e001cc011e803e5011ca00e8404268036500f71fffc402857ff7b008e9ffcc402077e0,
  0xc00fb800f500309fffd4002f7fff5000bdfffd4002e7ff7f0031dffdfc00c67ff7f00312001cc012,
  0xffffc002880020ffffdfffebffff7fffb019f5f8f3c22fe8038900b5a0080401c680181004c20047,
  0x0019fffcc0000800010000200003fff77fffb0000200004000080000ffed5ffffbffff7fffeffffd,
  0x00effec60003400057fffd00011ffffc00057fffd00011ffffc00018000500002000040000800010,
  0xff7ffff0000dffff400037fffd0000dffffc000d7fff500035fffdc000e7fff2fff7a0000bffb580,
  0x04000080001000020000400008000100002000040000800010000200003ffff80000ffffe00003ff,
  0xe00023ffff80008ffffe000240000800010000200004000080001000020000400008000100002000,
  0x0001dfffec00197ffe900061fffa400147fff2fff1600013ffff80008ffffe00023ffff80008ffff,
  0x0000ffffe00003ffff80000ffffe00003ffff7fffeffffdffffbffff7ffff0001dfffec00077fffb,
  0x00080001000020000400008000100002000040000800010000200004000080001000020000400008,
  0x1ec002880062ff4ce00043fffe80010ffffa0003bffff8000effffe0003bffff8000effffe000340,
  0x19fe72400297fc3100149ff274006d7fce703605fe07402857fd2d00645ff99bfff4800b7000aa00,
  0x7000ddffaf400377febd000d9ffb03ffcc7fe2cfff31ff8c3ffcc7fe38ff945fe34bfe6c7f94effa,
  0x804130058e0016c00c48003b0024e0009c006c80021001760006400057ffb700015ffedc00057ffb,
  0x00007ffff00096001fc0000800010000200003fffb8007300001ffffc00007fffeff3be020c40826,
  0x020bffde8007d0000200004000080000ffff20004c000080001000020000400048002500001ffffc,
  0x00e0005c000380015000120004c000080004fffee00053fffc80012fffee00053fffc80012fff7e0,
  0x010000200004000080001000020000c000080003000020000c000080005000020001400008000500,
  0x08000100002000040000800010000200004000080001000020000400008000100002000040000800,
  0x3ffff80008fffea0005bfffa80014fffea00053fffa80014fffee00053fffb800130000200004000,
  0x000140000800050000200014000080007000020001c000080007000120009c00058001f000160007,
  0x00020000400008000100002000040000800010000200004000080003000020000c00008000300002,
  0x026fffda0009bfff680022fffde0008bfff78001f000020000400008000100002000040000800010,
  0x7b80084fffd6000fbfffe8002cffe26001cc00098004300032000d4000d80056fffd2000abfff480,
  0xcbfffd80032ffff6000c4001a8007b00062001cc00178006b000c2002a400248008f00076001f3ff,
  0xa0028400028007d000020001c000080007000020001bfffd80016ffff60005bfffd80016ffff6000,
  0x00002001340012800010000200004000080d32fde42059f40002801d10000e0048c0002800c30000,
  0x000afffe60000400008000100001fffbbfffd80001000020000400007ff6affffa00004000080001,
  0x00180004ffffe0001bfffd80002ffffe0001bfffd8002efff72000bbffde80001000020000400008,
  0x00c00008000100001ffffc00017ffff00005ffffc00017ffed00009fffb400017ffef00005ffffc0,
  0x02000040000800010000200004000080001000020000400008000100002000040000800030000200,
  0x6fffee0001bfffb80006fffee0001bfffc8000100002000040000800010000200004000080001000,
  0x7ffff00009ffffc00027ffdd00011fff8c00027ffe500005fffe4000480006fffee0001bfffb8000,
  0x00008000100002000040000800010000200004000080003000060000c00008000300001ffffc0002,
  0x002bfff9800010000200004000080001000020000400008000100002000040000800010000200004,
  0x095ffeac00097ffc700009fff5c00298000efffda0003bfff78000cfffde00033fff88000afffe20,
  0x2d000a2000ac00258011d00286003ac0084800c7001be0018bfffd8001f0000a0005c00037fd1100,
  0x48000100011fffec000a7fffb00029fffec00097ffe100095fff8400257ffe100096000bc002b800,
  0x404138079d0042e005440017800bb0003e00234000a8006700022001640006800010001200004000,
  0x00004000080000ffffe00134004180000ffffe0000400007fff7000f200004000080000ffffdfe77,
  0x0105ffef4003e7fffb00025ffff400088000100001fffe400098000100002000040000800090004a,
  0x0010000a000040002800070002e0001c000a8000900025ffffc00037fff900025fffdc000a7ffbf0,
  0x00800010000200004000080001000020000400008000100006000040001800010000600004000280,
  0xdc000980001000020000400008000100002000040000800010000200004000080001000020000400,
  0xe0002c000f8000b00039ffffc00047fff50002dfffd4000a7fff500029fffd4000a7fff700029fff,
  0x00006000040001800010000a000040002800010000a000040003800010000e000040003800090004,
  0x00010000200004000080001000020000400008000100002000040000800010000200004000180001,
  0x02b7ffe900055fffa400137ffed0004dfffb400117ffef00045fffbc000f80001000020000400008,
  0x12400478003b000f9ffbdc00427ffeb00081ffff400167ff13000e600044002180019000660006c0,
  0x2dfffec000b7fffb00065fffec00197fffb00062000d4003d80031000e6000bc0035800610015200,
  0x700246000140061800050014200014003e800010000e000040003800010000dfffec000b7fffb000,
  0x7ffff00002000040000800010009a0009c000080001000020000406947ef2102cfa0001400e88000,
  0x00027fffb000020000400057fff50000200004000080000fffddfffec0000800010000200003ffb5,
  0x0013fff780002fffde0000bfffd800070000dfffec00027ffff0005dffee400177ffbd00005ffffc,
  0x0020000400008000100006000040001800010000600004000080003000020000c000080002fffda0,
  0x01000020000400008000100002000040000800010000200004000080001000020000400008000100,
  0xe8000500011fffdc00047fff70000dfffdc00037fff90000dfffdc00037fff900002000040000800,
  0x40001800010000600003ffff80004ffffe0000bffff80002fffba00023fff180004fffca0000bfff,
  0x00004000080001000020000400008000100002000040000800010000200004000080001000060000,
  0x0019fffbc00067fff100015fffc400057fff30000200004000080001000020000400008000100002,
  0xffb0003e00014000b80006ffa220012bffd480012fff8e00013ffeb800530001dfffb400077ffef0,
  0xf08004afffc20012c0017800570005a0014400158004b0023a0050c0075801090018e0037c00317f,
  0x44002c8000d00002000240000800090000200023fffd80014ffff600053fffd80014fffc20012bff,
  0x100f3a0085c00a88002f001760007c004680015000ce000]

private def rootW20 : ℕ := chunks [
  0x0000800010000200134004180000ffffe00003ffff7fff7000f20000400008000100001fe7740413,
  0xffec00097fffb00025ffff400087fffb00025fffe400098000100002000040000800090004a00004,
  0x00a000040002800010000a0001c000b800070002a0002400097ffff0000dffefc00427ffbd000f9f,
  0x01000020000400008000100002000040000800010000200004000180001000060000400018000100,
  0xa7fff700026000040000800010000200004000080001000020000400008000100002000040000800,
  0x400138000b0003e0002c000e7ffff00011fffd4000b7fff500029fffd4000a7fff500029fffdc000,
  0x0000400018000100006000040002800010000a000040002800010000e000040003800010000e0002,
  0x00020000400008000100002000040000800010000200004000080001000020000400008000100006,
  0x01b000adfffa400157ffe90004dfffb400137ffed00045fffbc00117ffef0003e000040000800010,
  0x55800490011e000ec003e7fef700109fffac001f7fffd00059ffc4c0039800130008600064001980,
  0xec000b7fffb0002dfffec00197fffb00065fffec001880035000f6000c400398002f000d60018400,
  0x20001c0091800050018600014005080005000fa000040003800010000e0000400037fffb0002dfff,
  0xffed5ffffc0000800010000200004002680027000020000400008000101a51fbc840b3e80005003a,
  0xffff00009fffec00017ffff00015fffd40000800010000200003fff77fffb0000200004000080000,
  0x00080002fffda00013fff780002fffde0000bfffd800070005dffee400187ffbd00009fffec00017,
  0x004000080001000020000400008000100006000040001800010000600004000080003000020000c0,
  0x02000040000800010000200004000080001000020000400008000100002000040000800010000200,
  0x4fffca0000bfffb8000b00011fffdc00047fff70000dfffdc00037fff90000dfffdc00037fff9000,
  0x80001000060000c000180003000060000bffff80004ffffe00013ffff80004fffba00023fff18000,
  0x00008000100002000040000800010000200004000080001000020000400008000100002000040000,
  0xffb400077ffef00019fffbc00067fff100015fffc400057fff300002000040000800010000200004,
  0x18e0037c00317fffb0003e00014000b80006ffa220012bffd580012fff8e00013ffeb800530001df,
  0x14fffc20012bfff08004afffc20012c0017800570005a0014400158004b0023a0050c00758010900,
  0x680015000ce00044002c8000d00002000240000800090000200023fffd80014ffff600053fffd800,
  0x4000080000fffea001c40000800010000200003fcea8087500f3a0085c00a88002f001760007c004,
  0x0007bfffe8001d00002000040000800010001200094000080001000020000400258007b000020000,
  0x0002000240000800070000200013fffe80008ffffe0001c000080007000020001c000080006ffffa,
  0x001000020000400008000100002000040000800010000200004000080003000020000c0000800030,
  0x00800010000200004000080001000020000400008000100002000040000800010000200004000080,
  0x23fffc8000cffffe0001bffff80004ffffe0001bffff80004ffffe00013ffff80005000020000400,
  0x20000c000080003000020000c000080003000020000c000080002ffffe0003400008000900002000,
  0x00002000040000800010000200004000080001000020000400008000100002000040000800010000,
  0x000affffa0002bfffe80008ffffa00023ffff8000900002000040000800010000200004000080001,
  0xf828009cffff60014400058003afff960006c0002800110000e00033fff58008cffffa0002bfffe8,
  0x07c00008001f0000200074001180061000420016c000f800550003a00154000a800490001a00103f,
  0x9a0016c00218004500002000140000800050000200013fffe80010ffffa00043fffe800110000200,
  0x10000200134000e800010000200004000080d74ffa920319c007a80103001120028c00338006d000,
  0x8000affffa0000400008000100001fffc3fffd80001000020000400007ff6cffff60000400008000,
  0x00017ffff00001ffff4000180006ffffe000040000800010000200004000080001000020002bfffe,
  0x000400008000100002000040000800010000200004000080001000020000400008000100001ffff4,
  0x00200004000080001000020000400008000100002000040000800010000200004000080001000020,
  0x08ffffa00003ffff80000ffffe00003ffff80000ffffe00003ffff80001000020000400008000100,
  0x080001000020000400007ffff00001ffffc00007ffff00001fffec00017fffb00005ffff40001800,
  0x40000800010000200004000080001000020000400008000100002000040000800010000200004000,
  0x00003ffff80000ffffe00003ffff80000ffffe000040000800010000200004000080001000020000,
  0x0071ffefc00067ffd300005ffe2c00037fff0ffffdfffd3ffff80056fffae00003ffff80000ffffe,
  0x0010003e00004000f8002d000aa000ac002780029000960009c002b8001b000920005400207fee70,
  0xf77ffe4fffe6000040002800010000a0000400027fffb00021fffec00087fffb0002200004000f80,
  0xd4003c80001000020000400007f9d1010c5ffbebfed37ff9afff9dfff23fff07ffd6fffd9fff83ff,
  0xe000040003800010000200024001280001000020000400008004b001020000400008000100001fff,
  0x000120000400038000100009fffec0004800010000dffffc00037fffb0003dfffec000e800010000,
  0x00010000200004000080001000020000400008000100002000040001800010000600004000180001,
  0x00080001000020000400008000100002000040000800010000200004000080001000020000400008,
  0xfe400067ffff0000dffffc00027ffff0000dffffc00027ffff00009ffffc00028000100002000040,
  0x06000040001800010000600004000180001000060000400017ffff0001a0000400048000100011ff,
  0x10000200004000080001000020000400008000100002000040000800010000200004000080001000,
  0x7fffd00015ffff400047fffd00011ffffc0004800010000200004000080001000020000400008000,
  0x004e7fffb000a20002c001d7ffcb000360001400088000700019fffac00467fffd00015ffff40005,
  0x0004000f800010003a0008c003080021000b60007c002a8001d000aa0005400248000d00081ffc14,
  0x0b60010c0022800010000a0000400028000100009ffff400087fffd00021ffff40008800010003e0,
  0x010009e0007c000080001000020000406b47fd49018ce003d4008180089001460019c00368004d00,
  0x0800010000200004000080000fffe1fffec0000800010000200003ffb57fffd00002000040000800,
  0x3fffe80002ffffe00003fffe800030000dffffc000080001000020000400047fffd00015ffff4000,
  0x00004000080001000020000400008000100002000040000800010000200004000080001000020000,
  0x00020000400008000100002000040000800010000200004000080001000020000400008000100002,
  0x00300011ffff400007ffff00001ffffc00007ffff00001ffffc00007ffff00002000040000800010,
  0x00800010000200004000080000ffffe00003ffff80000ffffe00003fffd80002ffff60000bfffe80,
  0x04000080001000020000400008000100002000040000800010000200004000080001000020000400,
  0x1ffffc00007ffff00001ffffc00007ffff00001ffffc000080001000020000400008000100002000,
  0xffdce000e3ffdf8000cfffa60000bffc580006fffe1ffffbfffa7ffff000adfff5c00007ffff0000,
  0x001f000020007c00008001f0005a0015400158004f000520012c0013800570003600124000a80040,
  0xff07ffeefffc9fffcc0000800050000200014000080004ffff600043fffd80010ffff60004400008,
  0x003fffa800790000200004000080000ff3a20218bff7d7fda6fff35fff3bffe47ffe0fffadfffb3f,
  0x020001c000080007000020001c000480025000020000400008000100096002040000800010000200,
  0x3000020000c000080009000020001c000080004ffff600023fffd8001effff600074000080007000,
  0x80001000020000400008000100002000040000800010000200004000080001000020000c00008000,
  0x00008000100002000040000800010000200004000080001000020000400008000100002000040000,
  0x0024000080008ffff20003bffff80006ffffe00013ffff80006ffffe00013ffff80004ffffe00014,
  0x00200004000080003000020000c000080003000020000c000080003000020000bffff8000d000020,
  0x01000020000400008000100002000040000800010000200004000080001000020000400008000100,
  0xe8000affffa0002bfffe8000affffa00023ffff80008ffffe0002400008000100002000040000800,
  0x4000680040ffe0a00273fffd8005100016000ebffe58001b0000a0004400038000cfffd600233fff,
  0x0004400008001f000020007c00008001d000460018400108005b0003e00154000e800550002a0012,
  0x00ce001b400268005b00086001140000800050000200014000080004ffffa00043fffe80010ffffa,
  0x001000020000400008004f0003e0000400008000100002035a3fea480c67001ea0040c0044800a30,
  0xfe800010000200004000080001000020000400007fff0ffff60000400008000100001ffdabfffe80,
  0x04000080001000020000400007fffd00005ffffc00007fffd000060001bffff80008ffffa0002bff,
  0x20000400008000100002000040000800010000200004000080001000020000400008000100002000,
  0xffffe000040000800010000200004000080001000020000400008000100002000040000800010000,
  0xfffb00005fffec00017fffd0000600023fffe80000ffffe00003ffff80000ffffe00003ffff80000,
  0x000800010000200004000080001000020000400008000100001ffffc00007ffff00001ffffc00007,
  0x00400008000100002000040000800010000200004000080001000020000400008000100002000040,
  0xfe0015bffeb80000ffffe00003ffff80000ffffe00003ffff80000ffffe00003ffff800010000200,
  0x7000ae0006c00248001500081ffb9c001c7ffbf00019fff4c00017ff8b0000dfffc3ffff7fff4fff,
  0x7fffb00021fffec0008800010003e00004000f800010003e000b4002a8002b0009e000a400258002,
  0xffe77ffc8fffc1fff5bfff67ffe0fffddfff93fff9800010000a0000400028000100009fffec0008,
  0x0124003880001000020000400007fff3000de0000400008000100001fe72404637fefaffb4dffe6b,
  0x005ffffc000180001000060000400018000100006000040006800010001600004000080001000020,
  0x010000200004000080001000020000400008000100001ffffc00027ffff00009ffffc00028000100,
  0x08000100002000040000800010000200004000080001000020000400008000100002000040000800,
  0x40001800010000600004000180001000060000400008000100002000040000800010000200004000,
  0x0000400018000100005ffff400047fffd0000dffffc00037ffff0000600004000180001000060000,
  0x00020000400008000100002000040000800010000200004000080001000020000400008000100006,
  0xfff00006000040000800010000200004000080001000020000400008000100002000040000800010,
  0x0f7fff70001dffff400048000300041ffffc00027ffff00009ffffc00027ffff00009ffffc00027f,
  0x4c0013800110004a000ec00298002f0008a0009c001d7ffc500041ffff400088000100019ffda400,
  0x60000400017ffff00011ffffc00047ffff00011fffec000b7fffb0002dfffec000b8001500056000,
  0x01b8dff95c022a8003b000b60008c001c800190004e0004c000f8001100032000040001800010000,
  0x00030000200004000080000ffee1ffff400008000100002000040027800170000200004000080001,
  0x00180001000060000400008000100002000040000800010000200004000080000ffffe0000bffff8,
  0x00400008000100002000040000800010000200004000080001000020000400008000100006000040,
  0x02000040000800010000200004000080001000020000400008000100002000040000800010000200,
  0x10000200004000080001000020000400008000100002000040000800010000200004000080001000,
  0x800010000200004000080001000020000400008000100005ffffc00017ffff00005ffffc00018000,
  0x00008000100002000040000800010000200004000080001000020000400008000100002000040000,
  0x00040000800010000200004000080001000020000400008000100002000040000800010000200004,
  0xfee0001bfffd80003000adfffd400047fffd00009ffffc00057fffd0000200004000080001000020,
  0xfb00009fffec000080003000020000c000080002fffc1fff8bfff27ffe8fffd1fffb3ffe78000eff,
  0xd7fffd00002000040000800010000200004000080001000020000400008000100009fffec00027ff,
  0xfff8dffd8bfff37fff4fffe5fffe3fffb7fffaffff1ffff3fff]

private def rootW30 : ℕ := chunks [
  0x0001800010000200124003a80001000020000400007fff3000ee0000400008000100001fe70c0456,
  0xfffc00027ffff00009ffffc00018000100005ffffc00017ffff0001a000040005800010000600004,
  0x0020000400008000100002000040000800010000200004000080001000020000400007ffff00009f,
  0x01000020000400008000100002000040000800010000200004000080001000020000400008000100,
  0x18000100006000040001800010000600004000180001000060000400018000100002000040000800,
  0x40000800010000200004000180001000060000400017fffd00011ffff400037ffff0000a00004000,
  0x00004000080001000020000400008000100002000040000800010000200004000080001000020000,
  0x0009ffffc00027ffff00009ffffc0001800010000200004000080001000020000400008000100002,
  0xffd000220000400067ff690003dfffdc00077fffd000120000c00107ffff00009ffffc00027ffff0,
  0x0b7fffb0002e000540015800130004e0004400128003b000a6000bc00228002700075fff1400107f,
  0x44000c80001000060000400018000100005ffffc00047ffff00011ffffc00047fffb0002dfffec00,
  0xe0006c000080001000020000406d97fe57008aa000ec002d8002300072000640013800130003e000,
  0xffffe0000bffff8000300002000040000800010000200003ffb87ffff00002000040000800010009,
  0x00010000200004000080001000060000400018000100006000040000800010000200004000080000,
  0x00080001000020000400008000100002000040000800010000200004000080001000020000400008,
  0x00400008000100002000040000800010000200004000080001000020000400008000100002000040,
  0x05ffffc00017ffff0000600004000080001000020000400008000100002000040000800010000200,
  0x10000200004000080001000020000400008000100002000040000800010000200004000080001000,
  0x80001000020000400008000100002000040000800010000200004000080001000020000400008000,
  0x00057fffd00002000040000800010000200004000080001000020000400008000100002000040000,
  0xff8bfff27ffe8fffd1fffb3ffe78000efffee0001bfffd80003000adfffd400047fffd00009ffffc,
  0x0020000400008000100009fffec00027fffb00009fffec000080003000020000c000080002fffc1f,
  0xf4fffe5fffe3fffb7fffaffff1ffff3fffd7fffd0000200004000080001000020000400008000100,
  0x4800750000200004000080000fffe6001dc0000800010000200003fce1808acfff8dffd8bfff37ff,
  0x3ffff80004ffffe0000bffff8000cffffe0002c000080003000020000c000080003000020000c002,
  0x00004000080001000020000400008000100002000040000800010000200003ffff80004ffffe0001,
  0x00020000400008000100002000040000800010000200004000080001000020000400008000100002,
  0x003000020000c000080003000020000c000080003000020000c00008000100002000040000800010,
  0x0080001000020000c000080003000020000bfffe80008ffffa0001bffff80004ffffe00014000080,
  0x04000080001000020000400008000100002000040000800010000200004000080001000020000400,
  0xe00013ffff80004ffffe0000c0000800010000200004000080001000020000400008000100002000,
  0x0000200033ffb48001efffee0003bfffe800090000600083ffff80004ffffe00013ffff80004ffff,
  0x00170002a000ac0009800270002200094001d800530005e0011400138003afff8a00083fffe80011,
  0x00080003000020000c000080002ffffe00023ffff80008ffffe00023fffd80016ffff60005bfffd8,
  0x00400008000100002036cbff2b80455000760016c001180039000320009c00098001f00022000640,
  0x0600004000080001000020000400008000100001ffdc3ffff80001000020000400008004f0003600,
  0x10000200004000080001000020000c000080003000020000c00008000100001ffffc00017ffff000,
  0x80001000020000400008000100002000040000800010000200004000080001000020000400008000,
  0x00008000100002000040000800010000200004000080001000020000400008000100002000040000,
  0x000bffff80002ffffe0000c000080003000020000400008000100002000040000800010000200004,
  0x00200004000080001000020000400008000100002000040000800010000200004000080001000020,
  0x01000020000400008000100002000040000800010000200004000080001000020000400008000100,
  0xf8000affffa000040000800010000200004000080001000020000400008000100002000040000800,
  0x3fff17ffe4fffd1fffa3fff67ffcf0001dfffdc00037fffb000060015bfffa80008ffffa00013fff,
  0x000040000800010000200013fffd80004ffff600013fffd80001000060000400018000100005fff8,
  0xffe9fffcbfffc7fff6ffff5fffe3fffe7fffaffffa00004000080001000020000400008000100002,
  0x0030000a0000400008000100001fffd4003680001000020000400007f9b30127dfff1bffb17ffe6f,
  0x0180001000060000400018000100002000040000800010000200004000080001000020000c000380,
  0x04000080001000020000400008000100002000040000800010000200004000080001000020000400,
  0x20000400008000100002000040000800010000200004000080001000020000400008000100002000,
  0x00006000040000800010000200004000080001000020000400008000100002000040000800010000,
  0x00010000200004000080001000020000400008000100001ffffc0001800010000600004000180001,
  0x00080001000020000400008000100002000040000800010000200004000080001000020000400008,
  0x00400018000100006000040001800010000600004000080001000020000400008000100002000040,
  0x45fffd400077fffb00015fff8400037ffff000060000400018000b00022000040001800010000600,
  0x1000160000400058000d0003e00034000e8000d0003600034000e80009000320001c000b7ffad000,
  0x800070001600004000180001000060000400017ffff0000dffffc00037ffff0000e0000400058000,
  0x002580011000020000400008000101c7dffd2c00e5800190004e0003c000c8000b00022000240006,
  0x000400008000100002000040000800010000200003ffff80000ffffe000040000800010000200004,
  0x00200004000080001000020000400008000100002000040000800010000200004000080001000020,
  0x01000020000400008000100002000040000800010000200004000080001000020000400008000100,
  0x08000100002000040000800010000200004000080001000020000400008000100002000040000800,
  0x40000800010000200004000080001000020000400008000100002000040000800010000200004000,
  0x00004000080001000020000400008000100002000040000800010000200004000080001000020000,
  0x00020000400008000100002000040000800010000200004000080001000020000400008000100002,
  0x0010000600004000180000ffff1ffffc000080001000020000400008000100002000040000800010,
  0xfd7fff6ffff9fffdbfffe7fff6ffffdfffe3ffff7fff900049fffdc00037fffd00009ffffc000680,
  0x0400008000100001ffffc00007ffff00001ffffc00007fffd00001ffff400007fffcffff5fffd3ff,
  0xa02474000e7ffe100001ffffc00007ffff00001ffffc000080001000020000400008000100002000,
  0x000020001c00018000500002000040000800010000200003fffa800730000200004000080000ff35,
  0x00010000200004000080001000020000c000080003000020000c0000800010000200004000080001,
  0x00080001000020000400008000100002000040000800010000200004000080001000020000400008,
  0x00400008000100002000040000800010000200004000080001000020000400008000100002000040,
  0xfe0000c000080003000020000c000080003000020000400008000100002000040000800010000200,
  0x10000200004000080001000020000400008000100002000040000800010000200004000080000fff,
  0x80001000020000400008000100002000040000800010000200004000080001000020000400008000,
  0x000580011000020000c000080003000020000c000080003000020000c00008000300002000040000,
  0x00740004800190000e0005bffd680022fffea0003bfffd8000afffc20001bffff80003000020000c,
  0xffe0001bffff80007000020002c00008000b000020002c00068001f0001a0007400068001b0001a0,
  0x270001e00064000580011000120003400038000b000020000c000080003000020000bffff80006ff,
  0x080001000020000400008000100002001340009800010000200004000080e26ffe960072c000c800,
  0x400008000100002000040000800010000200004000080001000020000400007ffff00001ffffc000,
  0x00004000080001000020000400008000100002000040000800010000200004000080001000020000,
  0x00020000400008000100002000040000800010000200004000080001000020000400008000100002,
  0x00100002000040000800010000200004000080001000020000400008000100002000040000800010,
  0x00800010000200004000080001000020000400008000100002000040000800010000200004000080,
  0x04000080001000020000400008000100002000040000800010000200004000080001000020000400,
  0x20000400008000100002000040000800010000200004000080001000020000400008000100002000,
  0xffff200093fffa80006ffffa00013ffff8000d000020000c00008000300001fffe3ffff800010000,
  0x0000ffffa00003fffe80000ffff9fffebfffa7fffafffedffff3fffb7fffcfffedffffbfffc7fffe,
  0xfff80001000020000400008000100002000040000800010000200003ffff80000ffffe00003ffff8,
  0x00400007fff5000e60000400008000100001fe6b4048e8001cfffc200003ffff80000ffffe00003f,
  0x060000400018000100006000040000800010000e0000c00028000100002000040000800010000200,
  0x10000200004000080001000020000400008000100002000040000800010000200004000080001000,
  0x80001000020000400008000100002000040000800010000200004000080001000020000400008000,
  0x00018000100002000040000800010000200004000080001000020000400008000100002000040000,
  0x00040000800010000200004000080001000020000400007ffff00006000040001800010000600004,
  0x00200004000080001000020000400008000100002000040000800010000200004000080001000020,
  0x01000060000400018000100006000040001800010000200004000080001000020000400008000100,
  0x17fff50001dfffec00057ffe10000dffffc000180001000060002c00088000100006000040001800,
  0x40005800010001600034000f8000d0003a00034000d8000d0003a00024000c800070002dffeb4001,
  0x0001c000580001000060000400018000100005ffffc00037ffff0000dffffc000380001000160000,
  0x009a0004c000080001000020000407137ff4b003960006400138000f000320002c0008800090001a,
  0x0010000200004000080000ffffe00003ffff80001000020000400008000100002000040000800010,
  0x00800010000200004000080001000020000400008000100002000040000800010000200004000080,
  0x04000080001000020000400008000100002000040000800010000200004000080001000020000400,
  0x20000400008000100002000040000800010000200004000080001000020000400008000100002000,
  0x00002000040000800010000200004000080001000020000400008000100002000040000800010000,
  0x00010000200004000080001000020000400008000100002000040000800010000200004000080001,
  0x00080001000020000400008000100002000040000800010000200004000080001000020000400008,
  0xff400027ffff0001a000040001800010000600003fffc7ffff000020000400008000100002000040,
  0x01ffff3fffd7fff4ffff5fffdbfffe7fff6ffff9fffdbffff7fff8ffffdfffe400127fff50000dff,
  0x10000200004000080001000020000400007ffff00001ffffc00007ffff00001ffff400007fffd000,
  0x100039fff8400007ffff00001ffffc00007ffff000020000400008000]

private def rootW40 : ℕ := chunks [
  0x000080001000020000400008000100001ffffc00007ffff000020000400008000100001fe6140512,
  0x00040000800010000200004000080001000020000400008000100002000040000800010000200004,
  0x00200004000080001000020000400008000100002000040000800010000200004000080001000020,
  0x01000020000400008000100002000040000800010000200004000080001000020000400008000100,
  0x08000100002000040001800010000200004000080001000020000400008000100002000040000800,
  0x40000800010000200004000080001000020000400008000100002000040000800010000200004000,
  0x00004000080001000020000400008000100002000040000800010000200004000080001000020000,
  0x0006000040001800030000a000040000800010000200004000080001000020000400008000100002,
  0x0030000e0001c000580005000120001400037fff100011ffffc00028000100005fffcc0002800010,
  0x0080001000060000400018000100006000040001800010000600004000180005000120000c000380,
  0x9c0058800070001e000140004800030000e0000c0002800030000a00004000080001000020000400,
  0x20000400008000100002000040000800010000200004000080001000020000400008000101e4dffe,
  0x00002000040000800010000200004000080001000020000400008000100002000040000800010000,
  0x00010000200004000080001000020000400008000100002000040000800010000200004000080001,
  0x00080001000020000400008000100002000040000800010000200004000080001000020000400008,
  0x00400008000100002000040000800010000200004000080001000020000400008000100002000040,
  0x02000040000800010000200004000080001000020000400008000100002000040000800010000200,
  0x10000200004000080001000020000400008000100002000040000800010000200004000080001000,
  0x80001000020000400008000100002000040000800010000200004000080001000020000400008000,
  0x0000800010000200004000080001000020000400027ffff0000200004000080000ffffe000040000,
  0x00040000800010000200004000080001000020000400008000100002000040000800010000200004,
  0x02dfffdc000180001000060000400008000100002000040000800010000200004000080001000020,
  0x010000200004000080000ffffe0000bffff8000100002000040000800010000200003fcbf80a0500,
  0x08000100002000040000800010000200004000080001000020000400008000100002000040000800,
  0x40000800010000200004000080001000020000400008000100002000040000800010000200004000,
  0x00004000080001000020000400008000100002000040000800010000200004000080001000020000,
  0x000200004000080001000020000c0000800010000200004000080001000020000400008000100002,
  0x00100002000040000800010000200004000080001000020000400008000100002000040000800010,
  0x00800010000200004000080001000020000400008000100002000040000800010000200004000080,
  0x14000080003000020000c00018000500002000040000800010000200004000080001000020000400,
  0x60001c0001800070000e0002c0002800090000a0001bfff880008ffffe00014000080002fffe6000,
  0x0000200004000080003000020000c000080003000020000c000080003000020000c0002800090000,
  0x0f0afff4e002c400038000f0000a0002400018000700006000140001800050000200004000080001,
  0x00080001000020000400008000100002000040000800010000200004000080001000020000400008,
  0x00400008000100002000040000800010000200004000080001000020000400008000100002000040,
  0x02000040000800010000200004000080001000020000400008000100002000040000800010000200,
  0x10000200004000080001000020000400008000100002000040000800010000200004000080001000,
  0x80001000020000400008000100002000040000800010000200004000080001000020000400008000,
  0x00008000100002000040000800010000200004000080001000020000400008000100002000040000,
  0x00040000800010000200004000080001000020000400008000100002000040000800010000200004,
  0x001ffffc000080001000020000400008000100002000040000800010000200004000080001000020,
  0x01000020000400008000100002000040000800010000200004000080004ffffe0000400008000100,
  0x08000100002000040000800010000200004000080001000020000400008000100002000040000800,
  0x400007f97f0140a0005bfffb80003000020000c00008000100002000040000800010000200004000,
  0x00004000080001000020000400007ffff00005ffffc0000800010000200004000080001000020000,
  0x00020000400008000100002000040000800010000200004000080001000020000400008000100002,
  0x00100002000040000800010000200004000080001000020000400008000100002000040000800010,
  0x00800010000200004000080001000020000400008000100002000040000800010000200004000080,
  0x04000080001000020000400008000100002000040000800010000600004000080001000020000400,
  0x20000400008000100002000040000800010000200004000080001000020000400008000100002000,
  0x00002000040000800010000200004000080001000020000400008000100002000040000800010000,
  0xffff0000a0000400017fff30000a00004000180001000060000c0002800010000200004000080001,
  0x0018000100006000140004800030000e0000c00038000700016000140004800050000dfffc400047,
  0x00c00028000100002000040000800010000200004000180001000060000400018000100006000040,
  0x0200004000080001000020000407857ffa7001620001c000780005000120000c0003800030000a00,
  0x10000200004000080001000020000400008000100002000040000800010000200004000080001000,
  0x80001000020000400008000100002000040000800010000200004000080001000020000400008000,
  0x00008000100002000040000800010000200004000080001000020000400008000100002000040000,
  0x00040000800010000200004000080001000020000400008000100002000040000800010000200004,
  0x00200004000080001000020000400008000100002000040000800010000200004000080001000020,
  0x01000020000400008000100002000040000800010000200004000080001000020000400008000100,
  0x08000100002000040000800010000200004000080001000020000400008000100002000040000800,
  0x400008000100009ffffc0000800010000200003ffff8000100002000040000800010000200004000,
  0x00004000080001000020000400008000100002000040000800010000200004000080001000020000,
  0x00020000400008000100002000040000800010000200004000080001000020000400008000100002,
  0x014fffca00043fff180010fffc200044001d80088ff37a023f4000b7fff700006000040001800010,
  0xfe80009000020002c00008000b000020002c00218005b0008a0014400238004900011fffebfff180,
  0x04000080003000020000c000080003000020000c000080003000020000bffff80008ffffe00023ff,
  0x200193ffe380068fff8e001840000800010000200004000080001000020000400008000100002000,
  0x000060004c00348008f000d6001ec00338007100015fffebffdf80070fff7a001a3ffe18006cfff8,
  0x000300002000140000800050000200013fffe8000cffffa00033fffe8000d000060004c000180013,
  0x00080001000020000400008000100002000040000800010000200004000080003000020000c00008,
  0x4740065800e9000cdffe8bffbe800dafff020030bffc8800c2fff26002bbffcf800aefff3e0027c0,
  0x0a0002bfffc80026fffee0008bfffa8001efffee00013ffff80002ffffe00004001a801a9001b200,
  0x3000020000c000080003000020000c000080007000020001c0000800070000a0003400028000d000,
  0x84cdeff72e018a3fed0803d4ffc7200a43ff598021affdc20068c000080003000020000c00008000,
  0xffeb7ffd2fffa5fff4c001680014fffc20005bfff180014fffca00063fff17ff66fffe2036fbd382,
  0x0004000080002ffffa0000bfffe80002ffffa0000bffff80002ffffe0000bffff7ffccfffa1fff33,
  0x00200004000080001000020000400008000100002000040000800010000200004000080001000020,
  0x2efff76000bbffe08002afff7e000b3ffe180028fff82000a3ffe380001000020000400008000100,
  0xd80004ffff600013fffe80004ffffa00013fffe7ffacfff6dffedbffdb7ffb6fff85ffec40026800,
  0x4000080001000020000400008000100002000040000800010000200004000080004ffff600013fff,
  0x0013bffcb80046fff2e00113ffd18000100002000040000800010000200004000080001000020000,
  0x0232003a400737fff8ffe25ffe1bffb27ff90fff01ff7bc01a48005affef600163ffc58004efff16,
  0xffb00025fff9c00247ffe500089fff8c00208003900082000bc001a800290005a0022c00ce800f90,
  0xff8000100006000040001800010000600004000480001000120000400047fffb00025fffec00097f,
  0x8c000a7ffe500021fe6ec0480843eeffbf6025fbfff68053cffffa00fb3fffe802e500002009f3ff,
  0x600004000580001000160010c002d80045000a20011c002480008ffff5fff8c00087ffe100021fff,
  0x0000600004000180001000060000400018000100005ffffc00047ffff00011ffff40004800010001,
  0xffc7000c200004000080001000020000400008000100002000040000800010000200004000180001,
  0x0478006b000f60019c00388000efffe9ffefc00387ffbd000d1fff0c00367ffc1000c9fff1c00347,
  0x00400028000100009ffff400067fffd00019ffff4000680001000260000400098000100022001a40,
  0x02000040000800010000200004000080001000020000400018000100006000040001800010000a00,
  0x6fff45ffdf4006d7ff8100185ffe4400617ff930015dffe7c00577ff9f0013a00004000080001000,
  0x7fff700045fffd4000f7fff700009ffffc00017ffff00002000d400d4800d90023a0032c00748006,
  0x00018000100006000040003800010000e000040003800050001a0001400068000500015fffe40012,
  0xf68401ea7fe3900521ffacc010d7fee1003460000400018000100006000040001800010000600004,
  0xfa5fff4bffe98002d00029fff94000c7ffe300029fff84000a7ffe301b85e9c14266f7fb9700c51f,
  0x0100005ffff400017fffd00005ffff400017ffff00005ffffc00017fffefff99fff43ffe67ffd6ff,
  0x08000100002000040000800010000200004000080001000020000400008000100002000040000800,
  0xc00177ffc100055ffefc00167ffc300051fff0400147ffc700002000040000800010000200004000,
  0xfffec00027ffff00009ffffc00027fffefff59ffedbffdb7ffb6fff6dfff0bffd6800510005dffee,
  0x0002000040000800010000200004000080001000020000400008000100009fffec00027fffb00009,
  0xf970008dffe5c00227ffa30000200004000080001000020000400008000100002000040000800010,
  0x74800e6ffff1ffc4bffc37ff64fff21ffe03fef780349000b5ffdec002c7ff8b0009dffe2c00277f,
  0x4bfff380048fffca00113fff180041000720010400178003500052000b400458019d001f20046400,
  0x20000c000080003000020000c0000800090000200024000080008ffff60004bfffd80012ffff6000,
  0x1087ddff7ec04bf7ffed00a79ffff401f67fffd005ca00004013e7ffff0000]

private def rootW50 : ℕ := chunks [
  0x000580045000b6001140028800470009200013ffff7ffe500025fff84000a8003b00111fe6f4047e,
  0x0004000180001000060000400017ffff00011ffffc00047ffff00012000040006800010001a00004,
  0x00200004000080001000020000400008000100002000040000800010000600004000180001000060,
  0x67000e200033fffc7ffbf000e1ffef400347ffc3000d9fff0c00327ffc7000d1fff1c00308000100,
  0x27fffd00019ffff400067fffd0001a0000c000980003000260000c0009800690011e001ac003d800,
  0x40000800010000200004000080001000060000400018000100006000040002800010000a00004000,
  0xffe0400617ff9100185ffe4c00577ff9f0015dffe7c004e800010000200004000080001000020000,
  0x003dfffdc00027ffff00005ffffc0000800350035200364008e800cb001d20019bffd17ff7d001b5,
  0x0010000e000040003800010000e000140006800050001a0001400057fff90004dfffdc00117fff50,
  0x487feb300435ffb8400d180001000060000400018000100006000040001800010000600004000180,
  0x4bffe98002d00029fff84000b7ffe2ffed1fffbc06df7a705099bdfee5c03147fda1007a9ff8e401,
  0x5ffff400017fffd00005ffff400017ffff00005ffffc00017fffefff99fff43ffe67ffd6fffa5fff,
  0x00002000040000800010000200004000080001000020000400008000100002000040000800010000,
  0xffc100055ffefc00167ffc300051fff0400147ffc700002000040000800010000200004000080001,
  0x0027fffd00009ffff400027fffcfff59ffedbffdb7ffb6fff6dfff0bffd88004d0005dffeec00177,
  0x0040000800010000200004000080001000020000400008000100009fffec00027fffb00009fffec0,
  0x8dffe5c00227ffa30000200004000080001000020000400008000100002000040000800010000200,
  0x6ffff1ffc4bffc37ff64fff21ffe03fef780349000b5ffdec002c7ff8b0009dffe2c00277ff97000,
  0x80048fffca00113fff180041000720010400178003500052000b400458019d001f2004640074800e,
  0x000080003000020000c0000800090000200024000080008ffff60004bfffd80012ffff60004bfff3,
  0x0043fcdd80901087ddff7ec04bf7ffed00a79ffff401f67fffd005ca00004013e7ffff000020000c,
  0x0020002c00008000b000020002c00218005b0008a0014400238004900011fffebfff180010fffc20,
  0x03000020000c000080003000020000c000080003000020000bffff80008ffffe00023fffe8000900,
  0x380068fff8e001840000800010000200004000080001000020000400008000100002000040000800,
  0x400348008f000d6001ec0033800710001dfffd3ffdf80070fff7a001a3ffe18006cfff8200193ffe,
  0x000140000800050000200013fffe8000cffffa00033fffe8000d000020004c000080013000020004,
  0x00020000400008000100002000040000800010000200004000080003000020000c00008000300002,
  0x0e9000cdffe8bffbe800dafff020030bffc8800c2fff26002bbffcf800aefff3e002740000800010,
  0xfc80024fffee0008bfffa8001efffee00013ffff80002ffffe00004001a801a9001b200474006580,
  0x0c000080003000020000c000080007000020001c0000800070000a0003400028000d0000a0002bff,
  0xe018a3fed0803d4ffc7200a43ff598021affdc20068c000080003000020000c00008000300002000,
  0xffffdfff33ffe87ffccfffadfff4bffe97ffcf0006200063fff080016fffce0370bd38284cdeff72,
  0x00010000200004000080001000020000bfffe80002ffffa0000bfffe80002ffffe0000bffff80002,
  0x00080001000020000400008000100002000040000800010000200004000080001000020000400008,
  0xedbffe17ffaf0009e000bbffde8002efff82000abffdf8002cfff8a000a3ffe08002afff8e000040,
  0x0200013fffd80004ffff600013fffd80004ffffa00013ffff80004ffffdffeb3ffdb7ffb6fff6dff,
  0x10000200004000080001000020000400008000100002000040000800010000200004000080001000,
  0x80058fff160013bffc58004efff2e0011bffcb80044fff4600004000080001000020000400008000,
  0x00168008b0033a003e4008c800e9001cdfffe3ff897ff86ffec9ffe43ffc07fdef006920016bffbd,
  0xffec00097fffb00025fffec00097ffe700091fff9400227ffe300082000e400208002f0006a000a4,
  0xffa00b9400008027cffffe000040001800010000600004000180001000120000400048000100011f,
  0x45000a20011c002480004ffffe000ec00457f9bd011fa10fbbfefd8097efffda014f3fffe803ecff,
  0x18000100005ffffc00047ffff00011ffffc0004800010001a000040006800010001600114002d800,
  0x40000800010000200004000080001000020000400018000100006000040001800010000600004000,
  0xffefc00387ffbd000d1fff0c00367ffc3000c9fff1c00347ffc7000c200004000080001000020000,
  0x0019ffff4000680003000260000c00098000300022001a400478006b000f60019c00388000cfffed,
  0x001000020000400018000100006000040001800010000a0000400028000100009ffff400067fffd0,
  0x617ff930015dffe7c00577ff9f0013a0000400008000100002000040000800010000200004000080,
  0xfc00017ffff00002000d400d4800d90023a0032c007480066fff45ffdf4006d7ff8100185ffe4400,
  0xe000040003800050001a0001400068000500015fffe400137fff700045fffd4000f7fff700009fff,
  0x00346000040001800010000600004000180001000060000400018000100006000040003800010000,
  0xffd2fffa6000b3ffb47ffef01b7de9c14266f7fb9700c51ff68401ea7fe3900521ffacc010d7fee1,
  0x0017fffd00005ffff400017fffd00005ffffc00017ffff00005ffffbffe67ffd0fff99fff5bffe97,
  0x00400008000100002000040000800010000200004000080001000020000400008000100002000040,
  0x5dfff0400157ffbf00059fff0c00147ffc100051fff1c00008000100002000040000800010000200,
  0xb00009ffffc00027ffff00009ffffbffd67ffb6fff6dffedbffdb7ffc2fff5a0014400177ffbb000,
  0x8000100002000040000800010000200004000080001000020000400027fffb00009fffec00027fff,
  0x00237ff9700089ffe8c0000800010000200004000080001000020000400008000100002000040000,
  0x039bfffc7ff12fff0dffd93ffc87ff80ffbde00d24002d7ff7b000b1ffe2c00277ff8b0009dffe5c,
  0xfce00123fff280044fffc600104001c800410005e000d400148002d0011600674007c80119001d20,
  0x03000020000c00008000300002000240000800090000200023fffd80012ffff60004bfffd80012ff,
  0x47fffaff3760240421f77fdfb012fdfffb4029e7fffd007d9ffff4017280001004f9ffffc0000800,
  0x3ffff80008ffffa0002400008000b000020002c00008000b000860016c0022800510008e00124000,
  0x00004000080001000020000c000080003000020000c000080003000020000c000080002ffffe0002,
  0xff86001b3ffe080064fff8e001a3ffe3800610000200004000080001000020000400008000100002,
  0x013000060004c000180013000d20023c00358007b000ce001c400057fffafff7e001c3ffde80068f,
  0x0080003000020000c0000800050000200014000080004ffffa00033fffe8000cffffa00034000180,
  0xbbffcf8009d000020000400008000100002000040000800010000200004000080001000020000c00,
  0xa006a4006c8011d00196003a400337ffa2ffefa0036bffc0800c2fff220030bffc9800aefff3e002,
  0x0000a0003400028000affff20009bfffb80022fffea0007bfffb80004ffffe0000bffff800010006,
  0x0003000020000c000080003000020000c000080003000020001c000080007000020001c00028000d,
  0x01880dc2f4e0a1337bfdcb80628ffb4200f53ff1c80290ffd660086bff70801a3000020000c00008,
  0x00bfffe80002ffffa0000bffff80002ffffe0000bffff7ffccfffa1fff33ffeb7ffd2fffa5fff3c0,
  0x0200004000080001000020000400008000100002000040000800010000200004000080002ffffa00,
  0xafff7e000b3ffe280028fff82000abffe38000100002000040000800010000200004000080001000,
  0x80004ffffa00013ffff7ffacfff6dffedbffdb7ffb6fff85ffebc00278002efff7a000bbffe08002,
  0x00008000100002000040000800010000200004000080004ffff600013fffd80004ffff600013fffe,
  0x0113ffd1800010000200004000080001000020000400008000100002000040000800010000200004,
  0xe25ffe1bffb27ff90fff01ff7bc01a48005affef600163ffc58004efff160013bffcb80046fff2e0,
  0xe500089fff8c00208003900082000bc001a800290005a0022c00ce800f900232003a400737fff8ff,
  0x1800010000600004000480001000120000400047fffb00025fffec00097fffb00025fff9c00247ff,
  0xc0494843eeffbf6025fbfff68053cffffa00fb3fffe802e500002009f3ffff800010000600004000,
  0x0004400118000f000420022c004f800890013a00224004e800230003e00084000e80042fffe9fe1c,
  0x00060000400017ffff0000dffffc00037ffff0000dfffcc000e7fff300039fffcc000d8001100046,
  0x0830014a00224004e800830014a0022c004d80001000060000400018000100006000040001800010,
  0x358005b000d20016400347ffe7000ba000d4000180074fff71feebc02a1800810014a0021c004e80,
  0xfc00028000100009fffdc00097fff700025fffdc00088000f000360002c000b80007000260017c00,
  0xe0018c002e8000100002000040000800010000200004000180001000060000400017ffff00009fff,
  0xff41a01443ff1380368ffd9dfad6c1c528005f000d200184003280061000c200184003080061000b,
  0x0309022e200a6408257f1b0ff7fdfcc6bfec37f41cffd51f06641a3a80531039720246c0adc830c0,
  0x0397ffdf000e5ffd14015b7ff4500569ffd1c01568029d0032600a7400c8802990030e00e2409498,
  0x16c07e88b293649561c22420ec83e9f052e20bb940dda822b502dce0772408d47ffdf000e5fff7c0,
  0xddfffdbfff77fff6fffe1fffe3ff7d80012ffdfa00043ff7f80011000a60011400298003f0006a00,
  0x0ffffe00003ffff8000100005ffffc00017ffff000060000400097fff700025fffdc00097fff6fff,
  0x80018ffe3e0005bff8b80012ffe4a00043ff8d8000d00002000040000800010000200003ffff8000,
  0xffa88000affeaa0002bffab80009000a9fff6c000880024fffae00184048b80000ffe320007bff88,
  0xfffc000180001000060000400067fff900019fffec00067fffafffe5fffd3fffb7fff8ffff1ffff3,
  0xede0001bffb68000100002000040000800010000200004000080001000020000400008000100005f,
  0xff0e73df8d54026c7f1f700131fd8cc38d480008ffebe0005bffaf8000cffece0003bffb480004ff,
  0x1888c90745a1fe941b388768ef9f1a07d4be81a81f4cfa20a07deae2798aadcf2ef20f983dfdf823,
  0xbff95804b6ffe5601293fbf081766fefca05d63fbfd8172101a7206b5406a081aa501a76068bc1f2,
  0xccdc9e3663dc917f628fb1b1fe68bf1567fbc0fd4b5ff1cbf6b27fd4cffe56012d]

private def rootW60 : ℕ := chunks [
  0x00138000b0004e0017c004e7ffa300129ffe8c00497ffdd00141ffd6c00b27ff7100265fe56c0409,
  0x000400017ffff000120000400048000100011fffdc000e80007000220001c00088000d0005a0002c,
  0x095ffec4004f7fff50008dfffb4005c7ffed0015a000040001800010000600004000280001000060,
  0xcf000c9fff3c00317ffcf000c1ff88400fe7fe7d00319ffaf4009e7fffd00005ffeac00517ffef00,
  0x57ffff00015ffffc000580007000220001c000880007000220007400198001d000660006c00187ff,
  0xc00307ffe5000b20000400018000100006000040001800010000a0000400028000100009ffffc000,
  0xefd0c05467fa9900869ff41401527ffd900025fff4c003b7ffd5000d5fff6c00357ffdd000c1fff8,
  0x0ad200d6402838032f00956060540d60813e102bb2043e4092980ce8ff572006abfed5800c8ffcf5,
  0x00f001660003c00587ffa5002b9ffe9400ad7ffa5002a9ff47c02ff7fd2300be1ff4ac02ec803850,
  0x477ff8b01ac9ec90c4ad6805110183a00b9c03c98022d00a2600684021680163006760003c005980,
  0xebfff67fff6ffff1fffdbfffc7fff6ffeb5fffcc00247ffa50008dffe9400378001100139ffdcc00,
  0x20000400007fffd00001ffff4000180005000020000400008000100019fffc3fffe7fffaffff9fff,
  0xfffea00053ffdd80052fffee00043ffde800510002a001dc000b8006f00002000040000800010000,
  0xffe2fffc1fff8c001a7ffbb00069ffef400197ffbd00489ffb4400f77ff2300365ffd6bfff78000c,
  0x0007ffff00005fffec00017fffb00005fffebfffd7fff4ffff5fffd3fffd7fff4fffc5fff8bfff07,
  0x22bffcf8007cfff52001ebffd48006f0000200004000080001000020000400007ffff00001ffffc0,
  0x8e0091bfff28019307ab1fe0b403197fd75007adffaa3ffb780082fff1e0027bffc88008cfff3a00,
  0x500541fe973fe287fa4eff901feadbfe567fb18fd2b5f9aa3f6aa7eb4afe025fba83fb65804b6ffe,
  0x7ff4afffe9ffd53fffa7ff54fffe9ffd5c00317fe9d000c5ffa7c00317fea500555fe8e401547fa4,
  0xffd380092ffeb60059bfca880822fc625f8013fc347fd5cff795ff953fe6c7fee2ffb59ffc4bff00,
  0x00240003800110001a000b4000380011000160009c00308009f000160009bffd280096fffbe00293,
  0x0020000c000080005000020000c000080002ffffe000240000800030000200023fffb8001d000020,
  0x8affd760050400177ffc6fffe600163ffd78009efffd6002fbfff5800b2fff720026bfffd8004500,
  0x38001100036000c4000d8003100036000c3ffe58005efff9600173ffe58005cffc3e007fbff3f801,
  0xc000080003000020000c000080002ffffe0002bffff8000affffe0002c0003800110000e00044000,
  0x001c3ffe880064fffae00193ffec8005afffbe00173ffef80055000020000c000080003000020000,
  0x21f20494c06747fab700355ff6ac00647fe7af7e8602a33fd4980438ffa0a00a93ffec80012fff9e,
  0x154ffa3e017fbfe91805f0ffa560176401c280569006b20141c0197804ab0302a06b0409f0815d90,
  0x168051300342010b400b18033b0001e002cc0007800b30001e002c3ffd28015cfff4a0056bffd280,
  0xe3fffb80046fff46001b4000680044fff4600273ffb980d68f6486256b4028880c1d005ce01e4c01,
  0xa0000400008000cfffe20000400007fffcffff5fffb3fffb7fffcffff5fffe3fffb7ff5afffe9fff,
  0x000e1fffe400067ffbd0009a000040000800010000200004000080000ffffa0000c000180000ffff,
  0x0036fff8200913ff67801eeffe4a006d3ffac7ffc50007dffee400297fff10001600044003b80013,
  0xffd7fffafffedfffebfffb7fffafffedfff8bfff17ffe2fffc5fff8bfff180038fff7e000dbffdf8,
  0x0040000800010000200004000080000ffffe00003ffff80000ffffe0000bfffd80002ffff60000bf,
  0xe200f5bff547ff6f00105ffe4c00517ff9500121ffe8400477ffa1000fdffeac003f7ffad000e600,
  0xcff631fa56bf3547ed54fd695fc04bf7507f6cb0096dffd1c01237ffe5003260f55bfc1680636ffa,
  0x80062ffd3a0018bff4f80062ffd4a00aabfd1c802a8ff48a00a83fd2e7fc50ff49dff203fd5b7fca,
  0xf0027f868ffab9fef2bff2a7fcd8ffdc5ff6b3ff897fe00ffe95fffd3ffaa7fff4ffea9fffd3ffab,
  0x001c0008800610013e0002c00138000b0004dfff7400537ffa500129ffe9c00497f93d01071f8c4b,
  0x005ffffc000480001000060000400017fff700039ffffc0004800010001200034001680007000220,
  0xe500185fff9c005b7fff9000a9ffed4004d7fffd000a1ffee4004b800010000a0000400018000100,
  0x98001d00065fff4c00347ffd3000cdfff4c00327fe2100401ffa0400c47febd0027dfff2c001f7ff,
  0x400027ffff00015ffffc00057ffff0001600014000980005000260001400098001d0006600074001,
  0xfff8400327ffe7000c9fffa4002e80001000060000400018000100006000040002800010000a0000,
  0xfb5600323ff3d7bf430151dfea5c021c7fd0500551fff6400097ffd7000f5fff6400377ffdf000dd,
  0xd2b00bb200e1402b48035900a0e00cbc0255818170358204f840aed810f9024a6033a3fd5c801aaf,
  0x9d8000f001660003c00598000f00161ffe9400ae7ffa5002b5ffe9400aa7fd1f00bfdff48c02f87f,
  0x2c00227ffa300089ffe8c06b77b24312b5a01444060e802e700f26008b40289801a10085a0058c01,
  0x200004000080000fffd9fffdbfffe7fffaffff9fffebffad7fff4ffff1fffdbfffc7fff7000de000,
  0xfffee0001c0000800010000200004000080001000060000c00007fffd00001ffff400067fff10000,
  0xfecd003d5ffc9400d87ff5b00031fff6c00078007900022001cbffde80050fffea00023ffdf8004e,
  0xffd7fff4ffff5fffd3fff07ffe0fffc1fff83fff07ffe100061ffedc00187ffb900061ffee401227,
  0x00400008000100001ffffc00007ffff00001ffffc00017fffb00005fffec00017fffaffff5fffd3f,
  0xde0020bffc58009afff1a00223ffcd80086fff36001e3ffd280078fff4a001ac0000800010000200,
  0x6fdaa5fad2bf8097ee9efed96012dbffa380246fffca0064c1eac7f82b00c65ff5cc01eb7fea6ffe,
  0x7fe9f000c5ffa9401557fa3900551fe91401507fa5aff8a1fe93bfe407fab6ff955fec5bf4ad7e6a,
  0xfde57fe54ff9b1ffb8bfed67ff12ffc01ffd2bfffa7ff54fffe9ffd53fffa7ff57000c5ffa740031,
  0x02140003800090000e00023fffe80078fffe600083fff980020ff3ba01ff3f18a7e004ff0d1ff573,
  0x0020000c000080002ffff20004c0000800010000200004000480025000060000c0001800030009a0,
  0x2afffe2000a3fff980028fffe20009c00228009b000920024c000080001000020000400008000700,
  0x280008fffee0005bfffb80016fffee0005bffe580056fffb20010bfff1800370006a0014bfff8800,
  0x4000080003000020000c000080003000020001400008000500002000140002800090000a00024000,
  0x0008bfff980022fffe60007c00008000100002000040000800010000200004000080001000020000,
  0xfabe00bdc00077ffc0fffc5fff5bfff37ffdd0092e00dbbfff68002afffda0009bfff880026fffe2,
  0x23d007ca0239401d08084d006ca01ee3fff88050affef6011d3ff988040cfc15a02cf3fd97804a0f,
  0xfa8005efffea0017bfffa8005cffefe0063bffbf8018cffefe0062400398024d000e60091c003980,
  0x4bfffb80012fffee033fbf1e7845fd00712016b401008038d002fe00984008f801f7001ea00613ff,
  0xe00003ffff7ffeeffff1ffffbffff7fffeffffdffdabfffe7fffeffff5ffffbfffd800510003e000,
  0x00021ffd8c00068000100002000040000800030000a000040000800010000200033fff980000ffff,
  0x0032fffd2000b3fff68002afffddffe340001800070000a000240000800070000a0002400007ff69,
  0x0007ffff00001ffffc00007fffeffffdffffbffff7fffeffffe0003bfffd8000effff600033fffd8,
  0x00400008000100002000040000800010000200004000080001000020000400008000100001ffffc0,
  0xbdfe99c00087fffd00021ffff400077ffff0001dffffc00077ffff0001dffffc0006800010000200,
  0x2ff86200293fe4e800daff9ce06c0bfc0e8050affa5a00c8bff337ffe90016e0015c003c80055000,
  0x8006effd7a001b3ff607ff98ffc59ffe63ff187ff98ffc71ff28bfc697fcdaff29dff433fce48005,
  0x002d80189000760049c0014800d900042002ec000c8000afff6e0002bffdb8000afff6e001bbff5e,
  0x0134004380003000060001c00047fffd000fa0001c00037fff100041fe77403fd8104d0082600b1c,
  0x00e0000400008000100005fffe40009800010000a000040000800090004a00004000080003000060,
  0x35000a5fffc400157fff1000520010c004e8004700125fffd400137fff50004a0000400008000100,
  0x480005000120001400047fff70002dfffdc000b7fff70002dfff2c002b7ffd900085fff84001b800,
  0x4000080001000020000400018000100006000040001800010000a000040002800010000a00014000,
  0xfffc400137fff100045fffcc00117fff30003e000040000800010000200004000080001000020000,
  0x1679fecbc02507fd5f005ee0003bffe07ffe2fffadfff9bffee80497006ddfffb400157ffed0004d,
  0x0730048e001cc011e803e5011ca00e8404268036500f71fffc402857ff7b008e9ffcc402067e0ad0,
  0xfb800f500309fffd4002f7fff5000bdfffd4002e7ff7f0031dffdfc00c67ff7f00312001cc012680,
  0xec002880020ffffdfffec00097fff7019f5f8f3c22fe8038900b5a0080401c68017f004c20047c00,
  0x9fffcc0000800010000200003fff77fffb0000200003ffff7fffeffed5ffffbffff7fffeffffdfff,
  0xffed600043ffb18000d00011ffffc00067fffd000020000400018000500002000040000800010001,
  0xfffb0001dfffec00067fffb00065fffa400167ffed00055fffbbffc780001000120000c000380004,
  0x000800010000200003ffff80000ffffe00003ffff80000ffffdffffbffff7fffeffffdffffc00077,
  0x033ffff8000d00002000040000800010000200004000080001000020000400008000100002000040,
  0xd2002dc002b80079000aa0017bfd3380010ffffa00043fffe8000effffe0003bffff8000effffe00,
  0x2ff9b1fe53bfe867f9c9000a5ff0c400527fc9d001b5ff39c0d817f81d00a15ff4b401917fe66fff,
  0x7ffb700015ffedc00377febd000ddffaf400367fec0fff31ff8b3ffcc7fe30fff31ff8e3fe517f8d,
  0x10209a0104c01638005b00312000ec009380029001b200084005d8001900015ffedc0005]

private def rootW70 : ℕ := chunks [
  0x0000800010000200134004380003000060000c00017fffd000fa0001c0004800070000dfe77403fd,
  0xffd40012800010000e0000400008000100001fffe400098000100006000040002800090004a00004,
  0x0adfff6400217ffe30006e000d40028800410013e00114004a7fff300051fffcc00137fff500051f,
  0x010000a00004000280005000120001400048000500011fffdc000b7fff70002dfffdc000b7ffcb00,
  0x08000100002000040000800010000200004000080001000060000400018000100006000040002800,
  0xc01b67ffed00055fffb400137fff10004dfffc400117fff300045fffcc000f800010000200004000,
  0xffdec023a7ff310081df82b4059e7fb2f00941ff57c017b8000efff81fff8bffeb7ffe6fffba0125,
  0x0319ffdfc00c4800730049a001cc0123800730047a00f940472803a10109a00d9403dc7fff100a15,
  0x2010071a005fc01308011f003ee003d400c27fff5000bdfffd4002f7fff5000b9ffdfc00c77ff7f0,
  0xb57fffeffffdffffbffff7ffff000a200083ffff7fffaffffdfffec067d7e3cf08bfa00e2402d680,
  0x14000080001000020000400067fff30000200004000080000fffddfffec0000800010000200003ff,
  0x5fffbbffc580004ffed600043ffb28000d00019ffff400057ffff00015ffff400048000100006000,
  0xffffdffffbffff7fffeffffdffffc00077fffb0001dfffec00077fffb00065fffa400177ffed0005,
  0x0001000020000400008000100002000040000800010000200003ffff80000ffffe00003ffff80000,
  0xffe8000effffe0003bffff8000effffe0003bffff8000d0000200004000080001000020000400008,
  0x39c0d817f81d00a15ff4b401917fe66fffd2002dc002b80079000aa0017bfd3380010ffffa00043f,
  0x31ff8b3ffcc7fe30fff31ff8e3fe517f8d2ff9b1fe53bfe867f9c9000a5ff0c400527fc9d001b5ff,
  0x9001b200084005d8001900015ffedc00057ffb700015ffedc00377febd000ddffaf400367fec0fff,
  0x80000fffee001cc00007ffff00001ffffbfcef808310209a0104c01638005b00312000ec00938002,
  0xfffc800130000200004000080001000120009400007ffff00001ffffc00258007f00002000040000,
  0x0023fff98001cfffea00063fffa8001afffea0005bffde80088fff76001fc0000800010000200003,
  0x00200014000080005000020001c000080007000020001c000480027000160008400068001affffe0,
  0x0100002000040000800010000200004000080001000020000c000080003000020000c00008000500,
  0x680026fffda0008bfff780022fffde0007c000080001000020000400008000100002000040000800,
  0x3fff58003effffa000b3ff8980073000260010c000c80033000360015bfff48002afffd20009bfff,
  0x000cbfffd800310006a001ec0018800730005e001ac0030800ab000920023c001d8007cffdee0021,
  0x000a001f4000080007000020001c000080006ffff60005bfffd80016ffff60005bfffc80032ffff6,
  0x04d0004a0000400018000100006034cbf7908167d0000a007440003801230000a0030c0002800a10,
  0xf980001000020000400007ffeeffff60000400008000100001ffdabfffe800010000200004000080,
  0x1bfffd80008fffee00013fffd80008ffff2000bbffdb80030fff7600004000080001000020002bff,
  0x60000c00007ffff00009ffffc00027ffff00009fff7400047ffe300009fff9400017fff900012000,
  0x000020000400008000100002000040000800010000200004000080001000020000c0001800030000,
  0x000cfffe20002bfff88000afffe60000400008000100002000040000800010000200004000080001,
  0x002800170000dff44400257ffab00021fff2400027ffd7000a60003bfff68000efffde00033fff78,
  0xf8400258002f000ae000b400288002b000960047400a1800eb002120031c006f80062ffff60007c0,
  0x1a00004000480001000120000400047fffb00029fffec000a7fffb00025fff8400257ffe100095ff,
  0x1000020000400007f9dd0105201e74010b801510005e002ec000f8008d0002a0019c000880059000,
  0x8000100002000240012800010000200003ffff8004d0010600003ffff8000100001fffdc003c8000,
  0x000d7fff300035ffeec00447ffbb000fdfffe4000b7fffb000260000400007fff900026000040000,
  0x00040002800010000e000040003800010000e0002400138000b0003e00034000d7ffff00011fffd4,
  0x002000040000800010000200004000080001000060000400018000100006000040002800010000a0,
  0xed00045fffbc00117ffef0003e000040000800010000200004000080001000020000400008000100,
  0x07fffd00059ffc4c003980013000860006400198001b000adfffa400157ffe90004dfffb400137ff,
  0xc001880035000f6000c400398002f000d6001840055800490011e000ec003e7fef700109fffac002,
  0x000040003800010000e0000400037fffb0002dfffec000b7fffb0002dfffec00197fffb00065fffe,
  0x00020000400008000301a51fbc840b3e80005003a20001c0091800050018600014005080005000fa,
  0x0010000200003fff77fffb0000200004000080000ffed5ffffc00008000100002000040026800270,
  0x047fff70000dfffec00187ffb700061ffef400017ffff0000dfffec00008000100015fffd4000080,
  0x04000180000ffffe00013ffff80002ffffe0000bffee80008fffc600013fff280002ffffa0001400,
  0x20000400008000100002000040000800010000200004000080001000020000400018000100006000,
  0x00019fffc400057fff100015fffcc000080001000020000400008000100002000040000800010000,
  0x00050002e0001bfe888004afff560004bffe480004fffae0014c00077ffed0001dfffbc00067ffef,
  0xff08004b0005e0015c001680051000560012c008e80143001d6004240063800df000c5fffec000f8,
  0x0340000800090000200024000080008ffff600053fffd80014ffff600053fff08004afffc20012bf,
  0x0200004000080000ff3ba020a403ce80217002a2000bc005d8001f0011a00054003380011000b200,
  0x1000020000400048002500002000040000800010009a0020c00007ffff00001ffffbfffb80079000,
  0x80008fff760022bffdc80080ffff600053fffc80014ffff600053fffc80014ffff20004c00008000,
  0x0000800050000200014000080007000020001c000080007000120009c00058001f0001a0006bffff,
  0x000400008000100002000040000800010000200004000080003000020000c0000800030000200014,
  0xfda0009bfff680022fffde0008bfff78001f00002000040000800010000200004000080001000020,
  0x84fffd600103fffe8002cffe26001cc00098004300032000cc000d80056fffd2000abfff480026ff,
  0xd80032ffff6000c4001a8007b00062001cc00178006b000c2002ac00248008f00076001f3ff7b800,
  0x400028007d000020001c000080007000020001bfffd80016ffff60005bfffd80016ffff6000cbfff,
  0x001340013800010000200004000080d28fde42059f40002801d10000e0048c0002800c30000a0028,
  0xffea0000400008000100001fffbbfffd80001000020000400007ff6affffe0000400008000100002,
  0xfe500005fffdc000580030fff6e000c3ffdd80006ffff60000bffff80006ffff60000bffff8000af,
  0x0080003000060000c00018000300005ffffc00027ffff00009ffffc00027ffdd00011fff8c00027f,
  0x04000080001000020000400008000100002000040000800010000200004000080001000020000400,
  0xa0003bfff78000cfffe200033fff88000afffe20002bfff980001000020000400008000100002000,
  0x001be0018bfffd8001f0000a0005c00037fd1100095ffeac00087ffc900009fff5c00298000efffd,
  0xffe100095fff8400257ffe100096000bc002b8002d000a2000ac00258011d00286003ac0084800c7,
  0x00a800670002200164000680001000120000400048000100011fffec000a7fffb00029fffec000a7,
  0x00400007fff5000e20000400008000100001fe754043a8079d0042e005440017800bb0003e002340,
  0x41fffec000f8000100002000040000800090004a00004000080001000020012c003d800010000200,
  0xf0001a0000400058000100011fffe400067ffff00011ffffc00037ffff00011ffffc00037fffb000,
  0x80001000020000400008000100006000040001800010000600004000180001000060000400017fff,
  0x00008000100002000040000800010000200004000080001000020000400008000100002000040000,
  0xffac00467fffd00015ffff400057fffd00015ffff400047fffd00011ffffc0004800010000200004,
  0x0aa0005400248000d00081ffc14004e7fffb000a20002c001d7ffcb000360001400088000700019f,
  0xfd00021ffff40008800010003e00004000f800010003a0008c003080021000b60007c002a8001d00,
  0x180089001460019c00368004d000b60010c0022800010000a0000400028000100009ffff400087ff,
  0x3ffb67fffb00002000040000800010009a00074000080001000020000406ba7fd49018ce003d4008,
  0x0000400008000100015ffff400057fffd0000200004000080000fffe1fffec000080001000020000,
  0xfffe00003ffff80000ffff60000bfffd80002ffffa0000c00047fffd000020000400007ffff00002,
  0x0010000200004000080001000020000400008000100002000040000800010000200003ffff80000f,
  0x007ffff0000200004000080001000020000400008000100002000040000800010000200004000080,
  0x1bfff87fffefffe9ffffc002b7ffd700001ffffc00007ffff00001ffffc00007ffff00001ffffc00,
  0x60013c00148004b0004e0015c000d800490002a00103ff7380038fff7e00033ffe980002fff16000,
  0x0000200013fffd80010ffff600043fffd80011000020007c00008001f000020007c0016800550005,
  0xffdf5ff69bffcd7ffcefff91fff83ffeb7ffecfffc1fffbbfff27fff30000200014000080005]

private def rootW80 : ℕ := chunks [
  0x000080001000020012c004080001000020000400007fff5000f20000400008000100001fe7440431,
  0xfffc00047ffff00011fffec00107fffb0003e000040004800010000e000040000800090004a00004,
  0x00600004000180001000060000400018000100005ffffc000680001000160000400047fff900019f,
  0x01000020000400008000100002000040000800010000200004000080001000020000400018000100,
  0x57fffd00011ffff400047ffff0001200004000080001000020000400008000100002000040000800,
  0xc00288000b00075fff2c000d80005000220001c00067ffeb00119ffff400057fffd00015ffff4000,
  0x00004000e80023000c200084002d8001f000aa00074002a80015000920003400207ff0500139fffe,
  0x008a000040002800010000a0000400027fffd00021ffff400087fffd0002200004000f800010003e,
  0x01f000020000400008000101ad1ff5240633800f50020600224005180067000da00134002d800430,
  0x00800010000200003fff87fffb0000200004000080000ffed5ffff40000800010000200004002780,
  0x0bfffd80002ffffa0000c00047fffd00001ffffc00008000100011ffff400057fffd000020000400,
  0x20000400008000100002000040000800010000200003ffff80000ffffe00003ffff80000ffff6000,
  0x00002000040000800010000200004000080001000020000400008000100002000040000800010000,
  0xffd700001ffffc00007ffff00001ffffc00007ffff00001ffffc00007ffff0000200004000080001,
  0x00d800490002a00103ff7380038fff7e00033ffe980002fff160001bfff87fffefffe9ffffc002b7,
  0x043fffd80011000020007c00008001f000020007c001680055000560013c00148004b0004e0015c0,
  0x91fff83ffeb7ffecfffc1fffbbfff27fff300002000140000800050000200013fffd80010ffff600,
  0x10000200004000080000fffea001e40000800010000200003fce880862ffdf5ff69bffcd7ffcefff,
  0x8001f000020001c000080007000020001c0000800070001200094000080001000020000400258008,
  0x000080003000020000c000080002ffffe0003400008000b0000200023fffc8000effff600083fffd,
  0x000400008000100002000040000800010000200004000080001000020000c000080003000020000c,
  0xffe00023ffff80009000020000400008000100002000040000800010000200004000080001000020,
  0x3afff960006c0002800110000e00033fff58008cffffa0002bfffe8000affffa0002bfffe80008ff,
  0x180061000420016c000f800550003a00154000a800490001a00103ff828009cffff6001440005800,
  0x40000800050000200013fffe80010ffffa00043fffe80011000020007c00008001f0000200074001,
  0x00004000080d68ffa920319c007a80103001120028c00338006d0009a0016c002180045000020001,
  0x0001fffc3fffd80001000020000400007ff6affffa00004000080001000020013c000f8000100002,
  0xffb00005ffff4000180008ffffa00023fffe8000affffa0000400008000100002000040000800010,
  0x00800010000200004000080001000020000400007ffff00001ffffc00007ffff00001fffec00017f,
  0x04000080001000020000400008000100002000040000800010000200004000080001000020000400,
  0xe00003ffff80000ffffe00003ffff80000ffffe00003ffff80000ffffe0000400008000100002000,
  0x000920005400207fee700071ffefc00067ffd300005ffe2c00037fff0ffffdfffd3ffff80056fffa,
  0xfffb0002200004000f800010003e00004000f8002d000aa000ac002780029000960009c002b8001b,
  0xff07ffd6fffd9fff83fff77ffe4fffe6000040002800010000a0000400027fffb00021fffec00087,
  0x00400008000100001fffcc003780001000020000400007f9c90118dffbebfed37ff9afff9dfff23f,
  0x0a0000400017ffff0000a0000400017ffff00019ffffc0006800010000200004000080049000e200,
  0x10000200004000180001000060000400017fffd00011ffff400037ffff00009ffffc00017ffff000,
  0x80001000020000400008000100002000040000800010000200004000080001000020000400008000,
  0x00027ffff00009ffffc0001800010000200004000080001000020000400008000100002000040000,
  0x000400067ff690003dfffdc00077fffd000120000c00107ffff00009ffffc00027ffff00009ffffc,
  0x02e000540015800130004e0004400128003b000a6000bc00228002700075fff1400107fffd000220,
  0x01000060000400018000100005ffffc00047ffff00011ffffc00047fffb0002dfffec000b7fffb00,
  0x080001000020000406e37fe57008aa000ec002d8002300072000640013800130003e00044000c800,
  0x3ffff80004ffffe0000c0000800010000200003ffb87fffd00002000040000800010009e0005c000,
  0x0000400017ffff00005ffffc00018000100006000040000800010000200004000080001000020000,
  0x00020000400008000100002000040000800010000200004000080001000020000400008000100002,
  0x00100002000040000800010000200004000080001000020000400008000100002000040000800010,
  0x027ffff00015ffff4000080001000020000400008000100002000040000800010000200004000080,
  0x0bfff07ffe2fffc9fffa3fff47ffecfff9e0003bfffb80006ffff60000c002b7fff500011ffff400,
  0x200004000080001000020000400027fffb00009fffec00027fffb000020000c00008000300002000,
  0xfffcdfffd3fff97fff8fffedfffebfffc7fffcffff5ffff400008000100002000040000800010000,
  0x000100092001d40000800010000200003fff9800770000200004000080000ff386022b3ffe37ff62,
  0xfff80005000020000c000080002ffffe00013ffff8000cffffe00034000080005000020000c00008,
  0x0040000800010000200004000080001000020000c000080003000020000bfffe80008ffffa0001bf,
  0x02000040000800010000200004000080001000020000400008000100002000040000800010000200,
  0x4ffffe00013ffff80004ffffe00013ffff80004ffffe0000c0000800010000200004000080001000,
  0x8003afff8a00083fffe800110000200033ffb48001efffee0003bfffe800090000600083ffff8000,
  0xfffd80016ffff60005bfffd800170002a000ac0009800270002200094001d800530005e001140013,
  0x009c00098001f0002200064000080003000020000c000080002ffffe00023ffff80008ffffe00023,
  0x0020000400008004f000360000400008000100002036cbff2b80455000760016c001180039000320,
  0x01000020000400007ffff00005ffffc000180001000020000400008000100001ffdc3ffff8000100,
  0x08000100002000040000800010000200004000080002ffffe0000bffff8000300002000040000800,
  0x40000800010000200004000080001000020000400008000100002000040000800010000200004000,
  0x00004000080001000020000400008000100002000040000800010000200004000080001000020000,
  0x000dfffec000180056fffea00023fffe80004ffffe0002bfffe80001000020000400008000100002,
  0x004ffff600004000180001000060000400017ffe0fffc5fff93fff47ffe8fffd9fff3c00077fff70,
  0xfe80001000020000400008000100002000040000800010000200004000080004ffff600013fffd80,
  0x0400008000100001fe70c04567ffc6ffec5fff9bfffa7fff2ffff1fffdbfffd7fff8ffff9fffebff,
  0xa000040001800010000a000040001800010000a00124003a80001000020000400007fff3000ee000,
  0x000060000400018000100005ffff400047fffd0000dffffc00027ffff00009ffffc00067ffff0001,
  0x00010000200004000080001000020000400008000100002000040000800010000200004000080001,
  0x0027ffff000060000400008000100002000040000800010000200004000080001000020000400008,
  0xda4000f7fff70001dffff400048000300041ffffc00027ffff00009ffffc00027ffff00009ffffc0,
  0x560004c0013800110004a000ec00298002f0008a0009c001d7ffc500041ffff400088000100019ff,
  0x1000060000400017ffff00011ffffc00047ffff00011fffec000b7fffb0002dfffec000b80015000,
  0x8000101b65ff95c022a8003b000b60008c001c800190004e0004c000f80011000320000400018000,
  0x0000800010000200004000080000ffee1ffffc000080001000020000400278001b00002000040000,
  0x000400008000100005ffffc00017ffff0000600004000180000ffffe0000bffff800030000200004,
  0x00200004000080001000020000400008000100002000040000800010000200004000080001000020,
  0x01000020000400008000100002000040000800010000200004000080001000020000400008000100,
  0x47fffd00009ffffc00057fffd0000200004000080001000020000400008000100002000040000800,
  0xc000080002fffc1fff8bfff27ffe8fffd1fffb3ffe78000efffee0001bfffd80003000adfffd4000,
  0x00004000080001000020000400008000100009fffec00027fffb00009fffec000080003000020000,
  0xff8dffd8bfff37fff4fffe5fffe3fffb7fffaffff1ffff3fffd7fffd000020000400008000100002,
  0xf]

private def rootW90 : ℕ := chunks [
  0x0000800030000e0000c000380001000020000400007fff5000da0000400008000100001fe6cc049f,
  0x000400007ffff0000600004000180001000060000400018000100002000040000800010000200004,
  0x00200004000080001000020000400008000100002000040000800010000200004000080001000020,
  0x01000020000400008000100002000040000800010000200004000080001000020000400008000100,
  0x180001000060002c0008800010000600004000180001000060000400018000100006000040001800,
  0x4000d8000d0003a00024000c800070002dffeb400117fff50001dfffec00057ffe10000dffffc000,
  0xffffc00037ffff0000dffffc00038000100016000040005800010001600034000f8000d0003a0003,
  0x03960006400138000f000320002c0008800090001a0001c000580001000060000400018000100005,
  0x000ffffe00003ffff80001000020000400008000100096000440000800010000200004071f7ff4b0,
  0x00800010000200004000080001000020000400008000100002000040000800010000200004000080,
  0x04000080001000020000400008000100002000040000800010000200004000080001000020000400,
  0x20000400008000100002000040000800010000200004000080001000020000400008000100002000,
  0x0000600003fffc7ffff0000200004000080001000020000400008000100002000040000800010000,
  0xfff6ffff9fffdbffff7fff8ffffdfffe400127fff70000dffff400027ffff0001a00004000180001,
  0x0007ffff00001ffffc00007ffff00001ffff400007fffd00001ffff3fffd7fff4ffff5fffdbfffe7,
  0xf8400007ffff00001ffffc00007ffff0000200004000080001000020000400008000100002000040,
  0x020001c0000800010000200004000080000fffea001cc0000800010000200003fcd68091d00039ff,
  0x10000200003ffff80003000020000c000080003000020000c0000800010000200004000080007000,
  0x80001000020000400008000100002000040000800010000200004000080001000020000400008000,
  0x00008000100002000040000800010000200004000080001000020000400008000100002000040000,
  0x000c0000800030001600044000080003000020000c000080003000020000c000080003000020000c,
  0x01a0006c00068001d0001200064000380016fff5a0008bfffa8000effff60002bfff080006ffffe0,
  0x02ffffe0001bffff80006ffffe0001c00008000b000020002c00008000b0001a0007c00068001d00,
  0x5801cb000320009c000780019000160004400048000d0000e0002c000080003000020000c0000800,
  0xc00007ffff0000200004000080001000020000400008004d0002600004000080001000020389bffa,
  0x0000400008000100002000040000800010000200004000080001000020000400008000100001ffff,
  0x00020000400008000100002000040000800010000200004000080001000020000400008000100002,
  0x00100002000040000800010000200004000080001000020000400008000100002000040000800010,
  0x0080003000020000c00007fff8ffffe0000400008000100002000040000800010000200004000080,
  0xebfffb7fffcfffedffff3fffb7fffeffff1ffffbfffc80024fffea0001bfffe80004ffffe0003400,
  0x200004000080000ffffe00003ffff80000ffffe00003fffe80000ffffa00003fffe7fffafffe9fff,
  0x0123a00073fff080000ffffe00003ffff80000ffffe0000400008000100002000040000800010000,
  0x00010000e00004000080001000020000400008000100001fffd4003980001000020000400007f9ad,
  0x00080001000020000400008000100001ffffc0001800010000600004000180001000060000400038,
  0x00400008000100002000040000800010000200004000080001000020000400008000100002000040,
  0x06000040001800010000600004000080001000020000400008000100002000040000800010000200,
  0xb00015fff8400037ffff000060000400018000b00022000040001800010000600004000180001000,
  0x8000d0003e00034000e8000d0003600034000e80009000320001c000b7ffad00045fffd400077fff,
  0x000180001000060000400017ffff0000dffffc00037ffff0000e0000400058000100016000040005,
  0x000400008000101c4dffd2c00e5800190004e0003c000c8000b00022000240006800070001600004,
  0x00200003ffff80000ffffe0000400008000100002000040000800010000200004002680013000020,
  0x01000020000400008000100002000040000800010000200004000080001000020000400008000100,
  0x08000100002000040000800010000200004000080001000020000400008000100002000040000800,
  0x40000800010000200004000080001000020000400008000100002000040000800010000200004000,
  0xfffd400037fffd00009ffffc0006800010000600004000180000ffff1ffffc000080001000020000,
  0x0001ffff400007fffcffff5fffd3fffd7fff6ffff9fffdbfffe7fff6ffffdfffe3ffff7fff900049,
  0x0010000200004000080001000020000400008000100001ffffc00007ffff00001ffffc00007fffd0,
  0xff800010000200004000080000ff30a02894000e7ffe100001ffffc00007ffff00001ffffc000080,
  0x0c000080001000020000400008000100002000040000800010000200004000080000ffffe00003ff,
  0x20000400008000100002000040000800010000200004000080001000020000400008000100002000,
  0x00002000040000800010000200004000080001000020000400008000100002000040000800010000,
  0x00050000200004000080001000020000400008000100002000040000800010000200004000080001,
  0x002800090000a0001bfff880008ffffe00014000080002fffe600014000080003000020000c00018,
  0x00c000080003000020000c000080003000020000c000280009000060001c0001800070000e0002c0,
  0x0a000240001800070000600014000180005000020000400008000100002000040000800030000200,
  0x1000020000400008000100002000040000800010000200004000080f26fff4e002c400038000f000,
  0x80001000020000400008000100002000040000800010000200004000080001000020000400008000,
  0x00008000100002000040000800010000200004000080001000020000400008000100002000040000,
  0x00040000800010000200004000080001000020000400008000100002000040000800010000200004,
  0x00200004000080001000020000400008000100002000040000800010000200004000080001000020,
  0x01000020000400008000100002000040000800010000200013ffff80001000020000400007ffff00,
  0x08000100002000040000800010000200004000080001000020000400008000100002000040000800,
  0xc050280016fffee0000c000080003000020000400008000100002000040000800010000200004000,
  0x00004000080001000020000400007ffff00005ffffc000180001000020000400008000100001fe5f,
  0x00020000400008000100002000040000800010000200004000080001000060000400008000100002,
  0x00100002000040000800010000200004000080001000020000400008000100002000040000800010,
  0x00800010000200004000080001000020000400008000100002000040000800010000200004000080,
  0xc400047ffff0000a0000400017fff30000a00004000180001000060000c000280001000020000400,
  0x60000400018000100006000140004800030000e0000c00038000700016000140004800050000dfff,
  0x0000a0000c0002800010000200004000080001000020000400018000100006000040001800010000,
  0x00010000200004000080001000020000407857ffa7001620001c000780005000120000c000380003,
  0x00080001000020000400008000100002000040000800010000200004000080001000020000400008,
  0x00400008000100002000040000800010000200004000080001000020000400008000100002000040,
  0x02000040000800010000200004000080001000020000400008000100002000040000800010000200,
  0x10000200004000080001000020000400008000100002000040000800010000200004000080001000,
  0x800010000200004000080001000020000400027ffff0000200004000080000ffffe0000400008000,
  0x00008000100002000040000800010000200004000080001000020000400008000100002000040000,
  0xffdc0001800010000600004000080001000020000400008000100002000040000800010000200004,
  0x10002df]

private def rootW100 : ℕ := chunks [
  0x00008000100001ffffc00017ffff0000600004000080001000020000400008000100001fe5fc0502,
  0x00040000800010000200004000080001000020000400008000100002000040001800010000200004,
  0x00200004000080001000020000400008000100002000040000800010000200004000080001000020,
  0x01000020000400008000100002000040000800010000200004000080001000020000400008000100,
  0x37fff100011ffffc00028000100005fffcc00028000100006000040001800030000a000040000800,
  0x40001800010000600004000180005000120000c0003800030000e0001c0005800050001200014000,
  0x0000c0002800030000a0000400008000100002000040000800010000600004000180001000060000,
  0x000200004000080001000020000400008000101e15ffe9c0058800070001e000140004800030000e,
  0x00100002000040000800010000200004000080001000020000400008000100002000040000800010,
  0x00800010000200004000080001000020000400008000100002000040000800010000200004000080,
  0x04000080001000020000400008000100002000040000800010000200004000080001000020000400,
  0xe0000400008000100002000040000800010000200004000080001000020000400008000100002000,
  0x00002000040000800010000200004000080001000020000400027ffff0000200004000080000ffff,
  0x00010000200004000080001000020000400008000100002000040000800010000200004000080001,
  0xcd6809090002dfffdc00018000100006000040000800010000200004000080001000020000400008,
  0x23c00348007d000d2001bc00057fffafff9a000ebffe780032fff9e000cbffe68003100052002abf,
  0x0200014000080004ffffa00033fffe8000cffffa00034000180013000060004c000180013000d200,
  0x100002000040000800010000200004000080001000020000c000080003000020000c000080005000,
  0x7ffa2ffefa0036bffc0800c2fff220030bffc9800aefff3e002bbffd08009d000020000400008000,
  0xfffb80022fffea0007bfffb80004ffffe0000bffff800010006a006a4006d8011d0019a0039c0033,
  0x000c000080003000020001c000080007000020001c00028000d0000a0003400028000affff20009b,
  0xb4200f4bff1c80290ffd660086bff70801a3000020000c000080003000020000c000080003000020,
  0xb10009a00093ffe480024fff9e0008bffe880024fffa1ffdcbffee80dc4f4e0a1337bfdcb80628ff,
  0xd80004ffff600013fffd80004ffffa00013fffe80004ffff9ffeb3ffdb7ffb4fff75ffeebffdf7ff,
  0x40000800010000200004000080001000020000400008000100002000040000800010000200013fff,
  0x0013bffc58004efff2e0011bffcb80044fff46000040000800010000200004000080001000020000,
  0x033a003e4008c800e9001cdfffdbff897ff8affec5ffe53ffbe7fdef006920016bffbd80058fff16,
  0xffb00025fffec00097ffe700091fff9400227ffe300082000e400208002f0006a000a400168008b0,
  0x008027cffffe000040001800010000600004000180001000120000400048000100011fffec00097f,
  0x2c00197ffcf00071fff4400187f9ad0121a10fbbfefd8097efffda014f3fffe803ecffffa00b9400,
  0xa0000400098000100026000040008800690011e001a4003e80069000de0003bfffa7ffcd00069fff,
  0x000060000400018000100006000040002800010000a0000400027fffd00019ffff400067fffd0001,
  0xff9f0015dffe7c004e80001000020000400008000100002000040000800010000200004000080001,
  0x00080035003520036c008e800cd001ce0019bffd17ff7d001b5ffe0400617ff9100185ffe4c00577,
  0x0140006800050001a0001400057fff90004dfffdc00117fff50003dfffdc00027ffff00005ffffc0,
  0x0600004000180001000060000400018000100006000040001800010000e000040003800010000e00,
  0xd00045fff4406e47a705099bdfee5c03147fda1007a5ff8e401487feb300435ffb8400d180001000,
  0x7ffff00009ffffbffd67ffb6fff69ffeebffdd7ffbcfff5a0014400127ffcf00051fff3c00117ffc,
  0x0000800010000200004000080001000020000400027fffb00009fffec00027fffb00009ffffc0002,
  0xfe8c0000800010000200004000080001000020000400008000100002000040000800010000200004,
  0xf15ffd8bffca7ff7cffbde00d24002d7ff7b000b1ffe2c00277ff8b0009dffe6400237ff9700089f,
  0x44fffc600104001c800410005e000d400148002d0011600674007c80119001d20039bfffb7ff12ff,
  0x08000300002000240000800090000200023fffd80012ffff60004bfffd80012fffce00123fff2800,
  0x421f77fdfb012fdfffb4029e7fffd007d9ffff4017280001004f9ffffc000080003000020000c000,
  0x0004c00348008f000d2001f400348006f00019fffe3ffe780036fff96000dc0013800acff3560242,
  0x0002000140000800050000200013fffe8000cffffa00033fffe8000d000060004c00018001300006,
  0x001000020000400008000100002000040000800010000200004000080003000020000c0000800030,
  0x66800e7000cdffe8bffbe800dafff020030bffc8800c2fff26002bbffcf800aefff3e00274000080,
  0x2bfffc80026fffee0008bfffa8001efffee00013ffff80002ffffe00004001a801a9001b60047400,
  0x20000c000080003000020000c000080007000020001c0000800070000a0003400028000d0000a000,
  0xff72e018a3fed0803d2ffc7200a43ff598021affdc20068c000080003000020000c0000800030000,
  0xffacfff6dffed3ffdd7ffbafff7dffec4002680024fff9600093ffe77ff76fffb203713d38284cde,
  0x000800010000200004000080004ffff600013fffd80004ffff600013fffe80004ffffa00013fffe7,
  0x00400008000100002000040000800010000200004000080001000020000400008000100002000040,
  0xf9ff7bc01a48005affef600163ffc58004efff160013bffcb80046fff2e00113ffd1800010000200,
  0x900082000bc001a800290005a0022c00ce800f900232003a400737fff6ffe25ffe2bffb17ff94ffe,
  0x80001000120000400047fffb00025fffec00097fffb00025fff9c00247ffe500089fff8c00208003,
  0xfff68053cffffa00fb3fffe802e500002009f3ffff80001000060000400018000100006000040004,
  0x01a4004780069000fa001a400378000efffe9fff34001b7ffcb00065fe6ac0487843eeffbf6025fb,
  0x00a0000400028000100009ffff400067fffd00019ffff40006800010002600004000980001000220,
  0x01000020000400008000100002000040000800010000200004000180001000060000400018000100,
  0x380066fff45ffdf4006d7ff8100185ffe4400617ff930015dffe7c00577ff9f0013a000040000800,
  0x400137fff700045fffd4000f7fff700009ffffc00017ffff00002000d400d4800db0023a00334007,
  0x0000400018000100006000040003800010000e000040003800050001a0001400068000500015fffe,
  0x0c51ff68401e97fe3900521ffacc010d7fee10034600004000180001000060000400018000100006,
  0xffefff59ffedbffda7ffbafff75ffefbffd78004f0004dfff2c00127ffd301b91e9c14266f7fb970,
  0x0080001000020000400008000100009fffec00027fffb00009fffec00027fffd00009ffffc00027f,
  0x04000080001000020000400008000100002000040000800010000200004000080001000020000400,
  0x9ffdf3fef780349000b5ffdec002c7ff8b0009dffe2c00277ff970008dffe5c00227ffa300002000,
  0x000720010400178003500052000b400458019d001f2004640074800e6fffedffc4bffc57ff62fff2,
  0x00090000200024000080008ffff60004bfffd80012ffff60004bfff380048fffca00113fff180041,
  0x4bf7ffed00a79ffff401f67fffd005ca00004013e7ffff000020000c000080003000020000c00008,
  0x1087ddff7ec0]

private def rootW110 : ℕ := chunks [
  0x000980003000260000c0009800690011e001a4003e80069000de00033fffb800250015dfe6ac0484,
  0x000400018000100006000040002800010000a0000400027fffd00019ffff400067fffd0001a0000c,
  0x15dffe7c004e80001000020000400008000100002000040000800010000200004000080001000060,
  0x35003520036c008e800cd001ce0019bffd17ff7d001b5ffe0400617ff9100185ffe4c00577ff9f00,
  0x6800050001a0001400057fff90004dfffdc00117fff50003dfffdc00027ffff00005ffffc0000800,
  0x4000180001000060000400018000100006000040001800010000e000040003800010000e00014000,
  0xfff5c06e37a705099bdfee5c03147fda1007a5ff8e401487feb300435ffb8400d180001000060000,
  0x0009fffec00027ffff00009ffffc00027fffefff59ffedbffda7ffbafff75ffef3ffd680050ffef1,
  0x00100002000040000800010000200004000080001000020000400008000100009fffec00027fffb0,
  0x277ff970008dffe5c00227ffa3000020000400008000100002000040000800010000200004000080,
  0x640074800e6fffedffc4bffc57ff62fff29ffdf3fef780349000b5ffdec002c7ff8b0009dffe2c00,
  0x60004bfff380048fffca00113fff180041000720010400178003500052000b400458019d001f2004,
  0x000020000c000080003000020000c0000800090000200024000080008ffff60004bfffd80012ffff,
  0x006f00015fffebfcd38090f087ddff7ec04bf7ffed00a79ffff401f67fffd005ca00004013e7ffff,
  0xffe8000cffffa00033fffe8000d000060004c000180013000060004c00348008f000d2001f400348,
  0x0040000800010000200004000080003000020000c00008000300002000140000800050000200013f,
  0x020030bffc8800c2fff26002bbffcf800aefff3e0027400008000100002000040000800010000200,
  0xefffee00013ffff80002ffffe00004001a801a9001b6004740066800e7000cdffe8bffbe800dafff,
  0x80007000020001c0000800070000a0003400028000d0000a0002bfffc80026fffee0008bfffa8001,
  0xff598021affdc20068c000080003000020000c000080003000020000c000080003000020000c0000,
  0xfeb3ffdb7ffb4fff75ffeebffdf7ffaf0009e0372bd38284cdeff72e018a3fed0803d2ffc7200a43,
  0x002000040000800010000200013fffd80004ffff600013fffd80004ffffa00013fffe80004ffffdf,
  0x01000020000400008000100002000040000800010000200004000080001000020000400008000100,
  0xe7fdef006920016bffbd80058fff160013bffc58004efff2e0011bffcb80044fff46000040000800,
  0x400208002f0006a000a400168008b0033a003e4008c800e9001cdfffdbff897ff8affec5ffe53ffb,
  0x0000400048000100011fffec00097fffb00025fffec00097ffe700091fff9400227ffe300082000e,
  0xffda014f3fffe803ecffffa00b9400008027cffffe00004000180001000060000400018000100012,
  0x0b9001a2002d40067800b5001960004c001e80056fffda00133fff97f7590151210fbbfefd8097ef,
  0x047ffff00011ffffc00047ffef00049fffb400127ffed000460005c001780013000560004c001580,
  0xe40065800bf001820000400018000100006000040001800010000a0000400028000100009ffffc00,
  0x20c303fd0680548ffbde00c23ff997eb5b0714a002b4006d800b900196002cc0068800bb0018a002,
  0x0252600c2408b88029902099fc6c3fdff7f316ffb05fd083ff567c199068ea014b40e5c8091d02b7,
  0xffdf000e5fff7c00397ff450056dffd14015a7ff470055a00a7400c98029d0031e00a6400c380389,
  0x017800530245e2ca4d92558708d083aa0fa7414b782ee70376208adc0b7481dc902359fff7c00397,
  0xfcbfff47fff0fffd5fffd3fff67fff4ffd460005bff5480014ffd560004c00368001f0005a001740,
  0xfe00003ffff80000ffffe0000400027ffff00005ffffc00017ffff00031fffcc000d7fff300031ff,
  0x2ffd860005bff6c80010ffda600013ff7280000ffdbdfffdc0000800010000200004000080000fff,
  0x81f76b89e62ab73cbbd83e60f7f7a08ffc39cf7e35500951fc89c00757f5df0e35200023ff658002,
  0x069c81ad501a8206a94069e81a2d07c86223241d1687fa506ce21da3be7c681f52fa07207d43e880,
  0xef13f52c7fc70fdac9ff523ff95804b6ffe56012dbff95804a4fefc205d9bfbf281758feff605c84,
  0xf16002fbffe2800ccffcda008cbff63801baff206020d3337278d98f723dfd8b3ec6d7f9a4fc559f,
  0x0cfffea00084000480019000120006400078003300032000f4000c8003d000da002d3ffc4800c2ff,
  0x4800c5000020000c0000800030000200013ffff80004ffffe00013ffff80008ffffe00033ffff800,
  0x3fd4a80436ffa0200aa3ffec80012fff2a00363ffee80078fff460031bfff580068fffca0035bfff,
  0x0141c0197804ab0302a06b0409f0815d9021f20494c06747fab700355ff6ac00647fe7af7e8602a3,
  0x001e002c3ffd28015cfff4a0056bffd280154ffa3e017fbfe91805f0ffa560176401c280569006b2,
  0xdc0f6486256b4028880c1d005ce01e4c01168051300342010b400b18033b0001e002cc0007800b30,
  0xf87ffe8fffcdfffa3fff37ff4cfffc600183ffc080060fff060021bfff7801acffdc20059bff9580,
  0x03fffe80000ffffa0000c000180002ffffa0000bfffe8000efffddfffe3fffa7fff8fffe9fffa3ff,
  0x1ffe0c004a7ffc9000a1ffe3c00447ffed00155fffc4004e80001000020000400008000100002000,
  0xfdd41fdb2c025b7ff470048dfff9400c983d56ff05a018dbfeb9803d6ffd51ffdbc00417ffbd000c,
  0x02aaff47200aa3fd22802a0ff4b9ff143fd277fc80ff56dff2b3fd8c7e95afcd51fb553f5a57f012,
  0xf717fdacffe25ff803ffa57fff4ffea9fffd3ffaa7fff4ffeae0018bff4e80062ffd3e0018bff528,
  0xe2400617ffc30019dffe34005e7fe6d00465fe35404297e312fc009fe1a3feae7fbcaffca9ff363f,
  0x19fffd400107ffff0001a00024000c8000f0006a00024000c800190007a001b4005a8001900079ff,
  0x100169fffdc002d80001000060000400028000100005ffffc00027ffff00015ffffc00027ffff000,
  0x7bf4301519fea64021a7fd0500549fff6400097ffd900121ffe6400657ffdb001c9fff7c00687ffb,
  0x02b48035900a0e00cbc0255818150358204f840aec810f9024a6033a3fd5c801aaffb5600323ff3d,
  0x003c00598000f00161ffe9400ae7ffa5002b5ffe9400aa7fd1f00bfdff48c02f87fd2b00bb200e14,
  0x359ffb8406ec7b24312b5a01444060e802e700f26008b40289801a10085a0058c019d8000f001660,
  0xf4fffd1fffc3fffc7fff4fffd1fff9bffa67ffe4fffd5fff9c00307ff8100111fffac002f7ff8300,
  0x080001000020000400007fffd000060000c00007fffb00005ffff400077ffef00005ffff3fffc7ff,
  0x3ffb780082fff0600283ffdf8004efffc6002e3fff3800a6fffa60010bffcc8007b0000200004000,
  0xf9aa3f6aa7eb4afe025fba83fb65804b6ffe8e0091bfff28019307ab1fe0b403197fd73007a5ffab,
  0x00c5ffa7c00317fea500555fe8e401547fa4500541fe973fe287fa4eff901feadbfe567fb18fd2b5,
  0xd5cff795ff953fe6c7fee2ffb59ffc4bff007ff4afffe9ffd53fffa7ff54fffe9ffd5c00317fe9d0,
  0xfc625f8013fc347f]

private def rootW120 : ℕ := chunks [
  0x000d8000900032001bc005b800190007a00064001e7ffc7001b1ffe3c00627ff9100181fe22c0441,
  0x000400017ffff00015ffffc00027ffff00009fffd400107ffff00019ffffc00068000f0006a00024,
  0x025fff44007e7ffd7001c5fffbc003f7ffad00179fffe400377ffb70016200004000280001000060,
  0xe102bb6043e4092980ce8ff572006abfed6800c8ffcf5efd0c05477fa9700871ff41401537ffd900,
  0xd7ffa5002a9ff47c02ff7fd2300be1ff4ac02ec8038500ad200d6402838032f009560605c0d60813,
  0xc03c98022d00a2600684021680163006760003c00598000f001660003c00587ffa5002b9ffe9400a,
  0xfff93fff47ffe4fffd1fff9c00437ffe5000b9ffdf4002d7ff7f01bf9ec90c4ad6805110183a00b9,
  0x0001ffff400007fffb0001dfffbc00017fffd00005ffff3fff47fff0ffff1fffd3fffc7fff4ffe95,
  0x0b0fff1a0022bffe38003cfff2a001fbffe780033000020000400008000100002000040001800030,
  0x65804b6ffe8e0091bfff28019307ab1fe0ac031a7fd71007a5ffaabffb780082fffaa00313ffec80,
  0xe401547fa4500541fe96bfe287fa4eff901feadbfe557fb16fd2b5f9a9bf6a97eb48fe025fba7bfb,
  0x9ffc4bff007ff4afffe9ffd53fffa7ff54fffe9ffd5c00317fe9d000c5ffa7c00317fea500555fe8,
  0xffffe001f3fff680028fffda000a3fced80800fc629f8013fc347fd5cff795ff953fe6c7fee2ffb5,
  0x0013000020000c00008000300012000940001800050000600014002680087000120003400048000c,
  0xff6800330007e0029c0022800990000200004000080001000020001c0000800050000200013fffc8,
  0x283feaf802f70001dfff03fff27ffd6fffc9fff7c024b8036efffce000fbfff380038fffd6000e3f,
  0xe6008f401f2808e5007420213401b2807b8fffe20142bffbd80474ffe620103bf05680b3cff65e01,
  0x4fffea0017bfffa8005efffea00173ffbf8018effefe00633ffbf80189000e600934003980247000,
  0x8001afffe60006bfffa80d02fc79e117f401c4805ad0040200e3400bf802610023e007dc007a8018,
  0xffff80000ffffdfffbbfffc7fffeffffdffffbffff7ff6affff9ffff3fffc7fffcffff200144000e,
  0xfda4000a7ff650002200004000080001000020000c000280001000020000400008000cfffe600003,
  0xccdfffa4005b80059000ee0014400317fa670002200014000680007000120001400058000700011f,
  0xa2ff1a5ff363fca77fd0cff3920014bfe18800a4ff93a0036bfe7381b02ff03a0142bfe9680322ff,
  0xb8000afff6e0002bffdb8006effd7a001bbff5e8006cffd81ffe63ff167ff98ffc61ffe63ff1c7fc,
  0x400147f9d900ffe041340209802c7000b600624001d801270004e003640010800bb000360002bffd,
  0x00024001280001000060000c00028004f001120000c00028000900019ffffc00408000900015fffb,
  0x005dfffcc0016800010000200004000380001000020000400027fff9000260000400028000100006,
  0x00efff81fff93ffeb7ffe4fffbe0125c01b77ffe70007dfffa4001c8003b001560010c004e7fff30,
  0x72803a10109a00d9403dc7fff100a15ffdec023a7ff310081df82b4059e7fb2f00941ff57c017b80,
  0xd4002f7fff5000b9ffdfc00c77ff7f00319ffdfc00c4800730049a001cc0123800730047a00f9404,
  0x5fffcc067f7e3cf08bfa00e2402d6802010071a005fc01308011f003ee003d400c27fff5000bdfff,
  0xfffddfffec00007fffeffffdffffbffb57fffeffffdffffbfffe7fff9000a20007bfffe7fff90003,
  0x00010001dffffc000080001000060000c000080001000020000400067fff3000020000400007fffe,
  0xff4800b7000b2001dc002880062ff4ce0004400038000b0000a0002bffb480014ffeca0003c00058,
  0x34bfe6c7f94effa19fe72400297fc3100149ff274006d7fce703605fe07402857fd2d00645ff99bf,
  0x15ffedc00057ffb7000ddffaf400377febd000d9ffb03ffcc7fe2cfff31ff8c3ffcc7fe38ff945fe,
  0xaff3b201ffc0826804130058e0016c00c48003b0024e0009c006c80021001760006c00057ffb7000,
  0x80025000020000c0000800030009e002240001800050000600013ffff80081000120003400038000,
  0xfff980030fffe6000ac0000800070000200004000080000ffff20004c00008000500002000140004,
  0x0bdc00077ffc0fffc9fff5bfff27ffdf0092e00db4001b800b10007a0028bfff780034fffe2000bb,
  0x7ca0239401d08084f006ca01ee3fff88050affef6011d3ff988040efc15a02cf3fd97804a0ffabe0,
  0x5efffea0017bfffa8005cffefe0063bffbf8018cffefe0062400398024d000e60091c00398023d00,
  0xc7fffcffff2033fbf1e7845fd00712016b401008038d002fe00984008f801f7001ea00613fffa800,
  0x400007ffeeffff600003ffff80000ffffdffdabffff7fffeffffdffffbffff800510003dffff3fff,
  0x0003400008000effffe0003400018000300006000040000800010000200033fff980001000020000,
  0xfa5a00c8bff337ffe90016e00164003b80051000c5fe99c00087ff6900029ffd9400078000effffe,
  0xf98ffc71ff28bfc697fcd8ff29dff433fce480052ff86200293fe4e800daff9ce06c0bfc0e8050af,
  0x0d8000afff6e0002bffdb8000afff6e001bbff5e8006effd7a001b3ff607ff98ffc59ffe63ff187f,
  0x0400008000100001fe78404188104d0082600b1c002d80189000760049c0013800d900042002ec00,
  0x2000040000800090004a00003ffff80000ffffe0012c003f80001000020000400007fff7000e6000,
  0x00051fffac00157ffed00049ffed400497ffb70010a0000400008000100001fffe40009800010000,
  0xfef700109fffac001f7fffd00059ffc4c0039800130008600064001a8001b000adfff9c00187ffeb,
  0x0197fffb00065fffec001880035000f6000c400398002f000d6001840055800490011e000ec003e7,
  0x014005080005000fa000040003800010000e0000400037fffb0002dfffec000b7fffb0002dfffe40,
  0x0200004002680025000060000c00018000301a65fbc840b3e80005003a20001c0091800050018600,
  0x100015fffcc0000800010000200003fff77fffb0000200004000080000ffed5ffff4000080001000,
  0x8005300019fffc400087ffef00015fffcc00077fff100069ffec4001a7ffb9000020000400008000,
  0x0075801090018e0037c00317fffb0003e00014000b80006ffa220012bffd580010fff8e00013ffeb,
  0x0053fffd80012fffc20012bfff08004afffc20012c0017800570005a0014400158004b0023a0050c,
  0x1760007c004680015000ce00044002c8000d00002000240000800090000200023fffd80014ffff60,
  0x100f3a0085c00a88002f00]

private def rootW130 : ℕ := chunks [
  0x000080000ffffe00134004180000ffffe0000400007fff7000f20000400008000100001fe77c0414,
  0xfed400437fff700039fffe4000c8000100001fffe400098000100002000040000800090004a00004,
  0x081ffff400167ff13000e60004c002180019000660006c002b7ffe90005dfffa400167ffb30012df,
  0xfb00062000d4003d80031000e6000bc003580061001560012400478003b000f9ffbdc00427ffeb00,
  0xe800010000e000040003800010000dfffec000b7fffb0002dfffec000b7fffb00065fffec00197ff,
  0xc000080001000060000c06947ef2102cfa0001400e88000700246000140061800050014200014003,
  0x00004000080000fffddfffec0000800010000200003ffb57ffff00002000040000800010009e0009,
  0x0021fffb400067fff300069ffec4001a7ffb900009ffff400047fff9000020000400057fff500002,
  0x1090018e0037c00317fffb0003e00014000b80006ffa220012bffd580010fff8e00013ffeb800530,
  0xfd80014fffc20012bfff08004afffc20012c0017800570005a0014400158004b0023a0050c007580,
  0x7c004680015000ce00044002c8000d00002000240000800090000200023fffd80014ffff600053ff,
  0x1ffffc00007fffefffee001e40000800010000200003fcef8082900f3a0085c00a88002f00176000,
  0xfffee0006bfffc800130000200004000080001000120009400008000100002000040026800830000,
  0x0073000260010c000c80033000360015bffd78009afff620022bfffb8001cfffea00073fffc8001a,
  0x018800730005e001ac0030800ab000920023c001d8007cffdee00213fff580040ffffa000b3ff898,
  0x01c000080006ffff60005bfffd80016ffff60005bfffd80032ffff6000cbfffd800310006a001ec0,
  0x02034a3f7908167d0000a007440003801230000a0030c0002800a10000a001f40000800070000200,
  0xeffff60000400008000100001ffdabffff80001000020000400008004f0004e00004000080001000,
  0x80036fff7200023fffc80004ffffa00023fffc80004ffffa0002bfffa80001000020000400007ffe,
  0x006f80062ffff60007c0002800170000dff44400257ffab00021fff1c00027ffd7000a6000dbffd7,
  0xff8400257ffe100095fff8400258002f000ae000b400288002b000960047400a1800eb002120031c,
  0x02a0019c0008800590001a00004000480001000120000400047fffb00029fffec000a7fffb00029f,
  0x0100001fffd4003880001000020000400007f9d5010ea01e74010b801510005e002ec000f8008d00,
  0x17fffb00042000040000800010000200024001280001000020000400008004b000f6000040000800,
  0xc000d800050001e0001c00067ffeb00119ffff400077fffd00019ffff400067ffff00015fffec001,
  0x00084002d8001f000aa00074002a80015000920003400207ff0500139fffec00288000b00075fff2,
  0x000a0000400027fffd00021ffff400087fffd0002200004000f800010003e00004000e80023000c2,
  0x00101ae9ff5240633800f50020600224005180067000da00134002d800430008a000040002800010,
  0xf87fffb0000200004000080000ffed9fffec000080001000020000400268001d0000200004000080,
  0x5c00007ffff00001ffffc00007ffff00001ffffc00057fffb00015ffff40000800010000200003ff,
  0x600124000a80040ffdce000e3ffdf8000cfffa60000bffc580006fffe1ffffbfffa7ffff000adfff,
  0xffff60004400008001f000020007c00008001f0005a0015400158004f000520012c0013800570003,
  0xffe0fffadfffb3fff07ffeefffc9fffcc0000800050000200014000080004ffff600043fffd80010,
  0x000800010000200003fffa800790000200004000080000ff3a202193ff7d7fda6fff35fff3bffe47,
  0x08bfffd80021000020002c0000800090000200004000480025000020000400008000100096002040,
  0xf60014400058003afff960006c00028000f0000e00033fff58008cffffa00033fffe8000cffff200,
  0xf0000200074001180061000420016c000f800550003a00154000a800490001a00103ff828009cfff,
  0x8004500002000140000800050000200013fffe80010ffffa00043fffe80011000020007c00008001,
  0x000f800010000200004000080d68ffa920319c007a80103001120028c00338006d0009a0016c0021,
  0x0003ffff8000100001fffc3fffd80001000020000400007ff6affffa00004000080001000020013c,
  0x00dfffc3ffff7fff4ffffe0015bffeb80000ffffe00003ffff8000affff60002bfffe80001000020,
  0x2b0009e000a4002580027000ae0006c00248001500081ffb9c001c7ffbf00019fff4c00017ff8b00,
  0x28000100009fffec00087fffb00021fffec0008800010003e00004000f800010003e000b4002a800,
  0x404327fefaffb4dffe6bffe77ffc8fffc1fff5bfff67ffe0fffddfff93fff9800010000a00004000,
  0x00004000080001000020012c004080001000020000400007fff5000f20000400008000100001fe74,
  0x0019fffac00467fff900049fffe400108000100015ffffc00048000100012000040004800090004a,
  0x01d000aa0005400248000d00081ffc14004e7fffb000a20002c001d7ffcb00036000140007800070,
  0x087fffd00021ffff40008800010003e00004000f800010003a0008c003080021000b60007c002a80,
  0xd4008180089001460019c00368004d000b60010c0022800010000a0000400028000100009ffff400,
  0x200003ffb57fffd00002000040000800010009e0007c000080001000020000406b47fd49018ce003,
  0x00015fffec00057fffd00001ffffc00008000100001ffffc000080000fffe1fffec0000800010000,
  0x00490002a00103ff7380038fff7e00033ffe980002fff160001bfff87fffefffe9ffffc002b7ffd7,
  0xffd80011000020007c00008001f000020007c001680055000560013c00148004b0004e0015c000d8,
  0xf83ffeb7ffecfffc1fffbbfff27fff300002000140000800050000200013fffd80010ffff600043f,
  0xffdf5ff69bffcd7ffcefff91ff]

private def rootW140 : ℕ := chunks [
  0x0000800010000200124003880001000020000400007fff3000de0000400008000100001fe7240463,
  0xfff400048000300041ffffc00037ffff00009ffffc00027ffff00009ffffc00077ffff0001a00004,
  0x04a000ec00298002f0008a0009c001d7ffc500041ffff400088000100019ffda4000f7fff700019f,
  0xff00011ffffc00047ffff00011fffec000b7fffb0002dfffec000b80015000560004c00138001100,
  0xa8003b000b60008c001c800190004e0004c000f800110003200004000180001000060000400017ff,
  0x4000080000ffee1ffff40000800010000200004002780017000020000400008000101b8dff95c022,
  0xffffc00057fffd00002000040000800010000200004000080000ffffe00013ffff80003000020000,
  0xffc1fff8bfff27ffe8fffd1fffb3ffe78000efffee0001bfffd80003000adfffd400047fffd00009,
  0x001000020000400008000100009fffec00027fffb00009fffec000080003000020000c000080002f,
  0xf37fff4fffe5fffe3fffb7fffaffff1ffff3fffd7fffd00002000040000800010000200004000080,
  0x040024800750000200004000080000fffe6001dc0000800010000200003fce1808acfff8dffd8bff,
  0xa00024000180020ffffe00013ffff80006ffffe0003bffff8000cffffe0001400008000300002000,
  0x000760014c0017800450004e000ebffe280020ffffa0004400008000cffed20007bfffb8000cffff,
  0x0008ffffe00023ffff80008ffff60005bfffd80016ffff60005c000a8002b000260009c000880025,
  0x01d8005b00046000e4000c80027000260007c000880019000020000c000080003000020000bffff8,
  0x00400007ff70ffffe00004000080001000020013c000d800010000200004000080db2ffcae011540,
  0xfa00013ffff8000affffa0000400008000100001ffffc00027ffff00006000040000800010000200,
  0x100005fff83fff17ffe4fffd1fffa3fff67ffcf0001dfffdc00037fffb000060015bfffa80008fff,
  0x8000100002000040000800010000200013fffd80004ffff600013fffd80001000060000400018000,
  0xffb17ffe6fffe9fffcbfffc7fff6ffff5fffe3fffe7fffaffffa0000400008000100002000040000,
  0x0004000280049000ea0000400008000100001fffcc003b80001000020000400007f9c301159fff1b,
  0x03dfffdc00077fffd000120000c00107ffff0001dffffc00068000100009ffffc0002800010000a0,
  0x130004e0004400128003b000a6000bc00228002700075fff1400107fffd000220000400067ff6900,
  0x18000100005ffffc00047ffff00011ffffc00047fffb0002dfffec000b7fffb0002e000540015800,
  0x406d97fe57008aa000ec002d8002300072000640013800130003e00044000c800010000600004000,
  0x000040000800010000200003ffb87ffff00002000040000800010009e0006c000080001000020000,
  0xfff60000c002b7fff500011ffff400027ffff00015ffff3ffff80004ffffe0000c00008000100002,
  0xffb000020000c000080003000020000bfff07ffe2fffc9fffa3fff47ffecfff9e0003bfffb80006f,
  0x008000100002000040000800010000200004000080001000020000400027fffb00009fffec00027f,
  0x04000080000ff366024fbffe37ff62fffcdfffd3fff97fff8fffedfffebfffc7fffcffff5ffff400,
  0xe0000bffff80002ffffe0000c000080007000060001c0000800010000200003fffa8006d00002000,
  0xfff5a0008bfffa8000effff60002bfff080006ffffe0000c0000800030001600043ffff80002ffff,
  0x000b000020002c00008000b0001a0007c00068001d0001a0006c00068001d0001200064000380016,
  0x0048000d0000e0002c000080003000020000c000080002ffffe0001bffff80006ffffe0001c00008,
  0x00400008004b000220000400008000100002038fbffa5801cb000320009c00078001900016000440,
  0x01fffe3ffff800010000200004000080001000020000400007ffff00001ffffc0000800010000200,
  0xcfffedffffbfffc7fffeffff200093fffb80006ffffa00013ffff8000d000020000c000080003000,
  0x80000ffffe00003ffff80000ffffa00003fffe80000ffff9fffebfffa7fffafffedffff3fffb7fff,
  0xffff80000ffffe00003ffff80001000020000400008000100002000040000800010000200003ffff,
  0x0004000180001000060000400007fff5000e60000400008000100001fe6b4048e8001cfffc200003,
  0x015fff8400037ffff000060000400018000b00021ffffc00017ffff00006000040003800010000e0,
  0x0d0003e00034000e8000d0003600034000e80009000320001c000b7ffad00045fffd400077fffb00,
  0x180001000060000400017ffff0000dffffc00037ffff0000e0000400058000100016000040005800,
  0x400008000101c4dffd2c00e5800190004e0003c000c8000b00022000240006800070001600004000,
  0x00004000080000ffffe00003ffff8000100002000040000800010000200004002680013000020000,
  0xfffdfffe400127fff50000dffff400027ffff0001a000040001800010000600003fffc7ffff00002,
  0xfff00001ffff400007fffd00001ffff3fffd7fff4ffff5fffdbfffe7fff6ffff9fffdbffff7fff8f,
  0x007ffff00002000040000800010000200004000080001000020000400007ffff00001ffffc00007f,
  0x100039fff8400007ffff00001ffffc00]

private def rootW150 : ℕ := chunks [
  0x0003800010000600004000180001000060000400017fff5000e60000400008000100001fe6b4048e,
  0xfeb400117fff50001dfffec00057ffe10000dffffc000180001000060002c0008800010000e00004,
  0x016000040005800010001600034000f8000d0003a00034000d8000d0003a00024000c800070002df,
  0x090001a0001c000580001000060000400018000100005ffffc00037ffff0000dffffc00038000100,
  0x0800010009a0004c000080001000020000407137ff4b003960006400138000f000320002c0008800,
  0x40001800010000600003fffc7fffeffffe00003ffff8000100002000040000800010000200004000,
  0xfffdbfffe7fff6ffff9fffdbffff7fff8ffffdfffe400127fff50000dffff400027ffff0001a0000,
  0x00020000400007ffff00001ffffc00007ffff00001ffff400007fffd00001ffff3fffd7fff4ffff5,
  0xa2500039fff8400007ffff00001ffffc00007ffff000020000400008000100002000040000800010,
  0x008000100002000040000800010000200003ffff80002ffffe0000c0000800010000200003fcc280,
  0x24000280006fffe200023ffff80005000020000bfff980005000020000c000080003000060001400,
  0x20000c000080003000020000c0000800030000a00024000180007000060001c00038000b0000a000,
  0x000060001c00018000500006000140000800010000200004000080001000020000c0000800030000,
  0x0001000020000400008000100002000040000800010000203c9bffd3800b10000e0003c000280009,
  0x0008000100001ffffc00008000100002000040000800010000200004000080001000020000400008,
  0x004000080001000020000400008000100002000040000800010000200004000080004ffffe000040,
  0x02000040000800010000200004000080001000020000400008000100002000040000800010000200,
  0x1000020000400007f97f0140a0005bfffb80003000020000c0000800010000200004000080001000,
  0x8000100006000040001800030000a0000400008000100001ffffc00017ffff000060000400008000,
  0x0003800030000e0001c000580005000120001400037fff100011ffffc00028000100005fffcc0002,
  0x0004000080001000060000400018000100006000040001800010000600004000180005000120000c,
  0xe15ffe9c0058800070001e000140004800030000e0000c0002800030000a00004000080001000020,
  0x01000020000400008000100002000040000800010000200004000080001000020000400008000101,
  0x080001000020000400008000100009ffffc0000800010000200003ffff8000100002000040000800,
  0x40000800010000200004000080001000020000400008000100002000040000800010000200004000,
  0x00004000180001000020000400008000100002000040000800010000200004000080001000020000,
  0xfffe0000bffff8000300002000040000800010000200004000080000ff2fe02814000b7fff700006,
  0x0090000a0001bfff880008ffffe00014000080002fffe600014000080003000020000c000180004f,
  0x0080003000020000c000080003000020000c000280009000060001c0001800070000e0002c000280,
  0x24000180007000060001400018000500002000040000800010000200004000080003000020000c00,
  0x20000400008000100002000040000800010000200004000080f0afff4e002c400038000f0000a000,
  0x0000200013ffff80001000020000400007ffff000020000400008000100002000040000800010000,
  0x00010000200004000080001000020000400008000100002000040000800010000200004000080001,
  0x00080001000020000400008000100002000040000800010000200004000080001000020000400008,
  0xe4400487ff9b00119ffe6c003f7fffd001edfe62c049080016fffee0000c00008000300002000040,
  0x3dfffdc00027ffff00005ffffc000080035003520036c008d800cb001d20019bffd17ff8b0014dff,
  0x10000e000040003800010000e000140006800050001a0001400057fff90004dfffdc00117fff5000,
  0x7feb300435ffb8400d18000100006000040001800010000600004000180001000060000400018000,
  0x00277ff970008dffe6c00247ffa2fff25ffeb406ea7a705099bdfee5c03147fda1007a5ff8e40148,
  0x00b400458019d001f2004640074800e6fffedffc4bffc67ff60fff21ffe03fef780349000a1ffe24,
  0xff60004bfffd80012ffff60004bfff380048fffca00113fff1800410007200104001780035000520,
  0xfd005ca00004013e7ffff000020000c000080003000020000c0000800090000200024000080008ff,
  0x1087ddff7ec04c07ffed00a79ffff401f67ff]

private def rootW160 : ℕ := chunks [
  0x00d4800db002360032c007480066fff45ffe2c00507ff8d00121ffe6c00497ff9d000fdfe61c0495,
  0x001400068000500015fffe400137fff700045fffd4000f7fff700009ffffc00017ffff00002000d4,
  0x00600004000180001000060000400018000100006000040003800010000e000040003800050001a0,
  0xa301bade9c14266f7fb9700c51ff68401e97fe3900521ffacc010d7fee1003460000400018000100,
  0x4800e6fffedffc4bffc67ff60fff21ffe03fef780349000a1ffe3400297ff970008dffe5c00237ff,
  0xbfff380048fffca00113fff180041000720010400178003500052000b400458019d001f200464007,
  0x0000c000080003000020000c0000800090000200024000080008ffff60004bfffd80012ffff60004,
  0xffe20041bfcc180925087ddff7ec04c07ffed00a79ffff401f67fffd005ca00004013e7ffff00002,
  0x004ffffe0000bffff800010006a006a4006d8011b00196003a400337ffa2fff1e0028bffc680094f,
  0x0080007000020001c00028000d0000a0003400028000affff20009bfffb80022fffea0007bfffb80,
  0x6bff70801a3000020000c000080003000020000c000080003000020000c000080003000020001c00,
  0x200143ffc480050fff2dffe6bffd080dd8f4e0a1337bfdcb80628ffb4200f4bff1c80290ffd66008,
  0x0006a000a400168008b0033a003e4008c800e9001cdfffdbff897ff8cffec1ffe43ffc07fdef0069,
  0x000100011fffec00097fffb00025fffec00097ffe700091fff9400227ffe300082000e400208002f,
  0xffe803ecffffa00b9400008027cffffe000040001800010000600004000180001000120000400048,
  0x36c008d800cb001d20019bffd17ff8b00141ffe3400477f97d0125e10fbbfefd80980fffda014f3f,
  0x1a0001400057fff90004dfffdc00117fff50003dfffdc00027ffff00005ffffc0000800350035200,
  0x1000060000400018000100006000040001800010000e000040003800010000e00014000680005000,
  0x7a705099bdfee5c03147fda1007a5ff8e401487feb300435ffb8400d180001000060000400018000,
  0x007c80119001d20039bfffb7ff12fff19ffd83ffc87ff80ffbde00d24002a7ff8b000a1ffe6c06ee,
  0x004bfffd80012fffce00123fff280044fffc600104001c800410005e000d400148002d0011600674,
  0x4f9ffffc000080003000020000c00008000300002000240000800090000200023fffd80012ffff60,
  0xe9000cdffe8bfff18011aff2ee024a421f77fdfb01301fffb4029e7fffd007d9ffff401728000100,
  0xc80026fffee0008bfffa8001efffee00013ffff80002ffffe00004001a801a9001b60046c0065800,
  0xc000080003000020000c000080007000020001c0000800070000a0003400028000d0000a0002bfff,
  0x018a3fed0803d2ffc7200a43ff598021affdc20068c000080003000020000c000080003000020000,
  0x0232003a400737fff6ffe25ffe33ffb07ff90fff01ff7bc01a47ffa6fff2603773d38284cdeff72e,
  0xffb00025fff9c00247ffe500089fff8c00208003900082000bc001a800290005a0022c00ce800f90,
  0xff8000100006000040001800010000600004000480001000120000400047fffb00025fffec00097f,
  0x2c007480066fff45fe5c4049b843eeffbf602603fff68053cffffa00fb3fffe802e500002009f3ff,
  0x5fffe400137fff700045fffd4000f7fff700009ffffc00017ffff00002000d400d4800db00236003,
  0x000060000400018000100006000040003800010000e000040003800050001a000140006800050001,
  0xfb9700c51ff68401e97fe3900521ffacc010d7fee100346000040001800010000600004000180001,
  0x0458019d001f2004640074800e6fffedffc4bffc67ff60fff21ffe03fef78034901bc1e9c14266f7,
  0x04bfffd80012ffff60004bfff380048fffca00113fff180041000720010400178003500052000b40,
  0xca00004013e7ffff000020000c000080003000020000c0000800090000200024000080008ffff600,
  0x1087ddff7ec04c07ffed00a79ffff401f67fffd005]

private def rootW170 : ℕ := chunks [
  0xfebd7f41cffd45f069c1a39805330396e0247c0adc830d2ff3b6013ebff0380314ffdf1fad2c1c58,
  0xfd1c01568029d0031e00a7400c6802990030600e14094680307022d600a5408237f1aaff7e1fcc53,
  0x2e60bba40dd9822b702dd60772c08d57ffdf000e1fff7c00387ffdf000e5ffd14015a7ff4500569f,
  0xe6f2ee60f98bdfdc824010e72df8df402757f211001bdfd83c38dd8b2a36498a1c24420ec83ea105,
  0x081aa901a7a068c41f24888d5074621febc1b3a87698f9f2207d7be81b81f56fa20607e02e2678aa,
  0x3f6b17fd4affe56012dbff95804b6ffe5601293fbef81768fefc605d6bfbfd8172301a7206b6406a,
  0xffa13dfc180aaeff5620113bfbd3808b4ccd8de3613dc8c7f628fb1adfe683f1547fbc2fd4b1ff1c,
  0x0712015a401ae80505006720130c0c0781abb027b20575408a2812bb019bdfea9400ce7fd9f001e1,
  0x0b30001e002cc0007800b2fff4600573ffd28015afff4a0056bfe90805feffa4a017c3fe91805ed0,
  0xf380606ffa8603c63d91b895b100a8202f940165807b1004a60138c00d980469002e600da4000780,
  0x03fd597fc9cff621fa57bf3547ed58fd695fbdfbf7537f6d700929ffcec01197fffb003ca0f473fb,
  0x9fffd3ffab80062ffd360018bff4d80062ffd5200aabfd1d802a6ff48e00ab3fd277fc50ff495ff2,
  0x0128df8c73f0017f840ffb15fef8bff1c7fcb8ffe15ff77bffa97fe2cffef5fffd3ffaa7fff4ffea,
  0x0333009520603c0d5d8142b02c8204394091e80cdeff54a00733fedb800b0ffce5efe1405577f5b1,
  0x0587ffa3002b9ffe8c00b07ffa5002a9ff48402ff7fd1b00c09ff4ac02ec8038900ad200d8c028f8,
  0x9144ad8804e1018aa00be403e48023900a6e005e402188017f005ee0003c00598000f0016a0003c0,
  0x59fec53f4af7e6a8fd981fad53f8107eeaafedae01253ffae80290fffba005ac1e8e7f7e7020f9ec,
  0x7000c5ffa6c00327fea1000c5ffa8401557fa3b00565fe8e401507fa5cff8a1fe92bfe387faaeff9,
  0x7e002ff121ff4b3fdfd7fe8cff9f9ffc23fed67fed6ffb99ffd5bfffa7ff54fffe9ffd53fffa7ff5,
  0x0199804a9030be06c8c09e4815c1021ca048f4067a7fad100315ff68c00587fe72f7c7202f0bf188,
  0x02c3ffd180160fff4a0056bffd280154ffa2e0184bfe92805f0ffa560176401c780583006b60140c,
  0x486256f4028980c1f005e601cf400fc8051d0036e00fb4009b8034f0001e002d40007800b30001e0,
  0x80ff565ff2b3fd8a7e8c8fcd6dfb58bf5ab7f020fdd55fdb9c02787ff4d00421fff7400b583fd0f6,
  0xa7fff4ffeae00193ff5080062ffd360018bff50802b6ff45600a9bfd23802a0ff4b9ff103fd237fc,
  0x404897e320fc025fe1b3feae7fb86ffc6dff363ff4a7fd78ffe21ff823ff867fff4ffea9fffd3ffa,
  0x00fa4046d803a50108a00ec404167ffeb009edffde402327ff25008d5f831405827fb1b008fdfdf9,
  0x00b9fffd4002e7fff5000c5ffdf400c77ff7f0031dffddc00cc8007300492001cc01228007d004ba,
  0x84500a3dff51c07547e3cd08bfe00e2402d6802010071a005fc013080167004b6004cc00e97fff50,
  0xcc7fe30fff0dff8cbfe4f7f8d8ff9adfe54bfe3a7f9cd000adff0dc00547fca10025dff41c0d827f,
  0xbc00208002500015ffedc00057ffb700015ffeec00377febf000ddffafc003c7feb2fff31ff8b3ff,
  0x10209e0104c0164800590030e000f400938002700096000]

private def rootW180 : ℕ := chunks [
  0x011d803e9011b600fbc04618036300f4dfffac027b7ff6f009a5ffc9c01f97e0c701605fd86404d8,
  0xffd4002e7fff5000c5fffd4002e7ff7d0031dffddc00ce7ff7f00316001cc01248007d004ce001d4,
  0x1adff3840d827f84301f81f8f3422ff8038900b5a0090c01f5801b10053e003ec00e1800d5002b9f,
  0xc2fff31ff8b3ffc37fe2afff31ff8e3fe4f7f8d8ff885fe553fe857f9d1000adff0d4007d7fcbd00,
  0x2800310023e0006c007c8001300015ffedc00057ffb900015ffedc00377febd000f5ffac400377fe,
  0xc01b1807a6fffc60158bffb780456ffe4e00fcbef2980c6d0209e0104c01628005d0020e00124006,
  0x00173ffba8019effefe0063bffbf8018b000f6009ac003980245000ea008ec02198095b00742020e,
  0xc7ba1185c01c7805af0038200ccc00a880223001f60070c006b8015cfffea0018bfffa8005cfffea,
  0xf98ffc61ffe63ff1c7fc0cff1b5ff363fcab7fd0aff3a20029bfe28800a0ff92a0035bfe7082036f,
  0x0c800f70002a0002bffdc8000afff6e0002bffdb8007affd62001bbff5f8006effd85ffe1bff147f,
  0x8c006a8005d001320012400407fa450113e040bc01fe802bf000b200824001680185000420048400,
  0x1fffec000b7fffb0002e0000c001d7fffb00061fffec0017800450015e000d4003a80031000da000,
  0x02cfa0001c00e780007002460001c00607ffd100209fff5c0064800010000e0000400037fff90003,
  0x004cfffc20012bffa5800450005e0015c001680051000ea001b4008c80141001ce0041c06cb7ef1f,
  0x0467ffd5000f1fff7c000080009000020002400067fffcffff600053fffd80014fffd600033fff08,
  0x1d40013800e1000560017c002e80098ff4b2022a403ce80217002a6000b4005c800210011a0004c0,
  0xf200064000080006ffff60005c00018003affff60005bfffd800310008a002cbfffd8002d0006a00,
  0x90028203673f7908167d0000a0074bffeb8017cfffc2003fc000f8006f0003600154000080006fff,
  0x7ffeb0001dfffec000a7ffe100099ffd2c00247ffe100096000bc002b80079000ea000a400248011,
  0x0018800dcfffd200293fff880055000620012c0011800010001200033fffe8000100011fffec000a,
  0x011400597fffb0005dfffec00168002b001d2000bc00338002b000bdfe9e404628079d004320053c,
  0x10e0008400368001b000adfffe4000c800010000e0000400038000300075fffec000b7fffb0002e0,
  0x4afffc20012c003d80079000560013400148004901b6dfbc540b4080005003a2000dc00638002900,
  0x38002700019ffff40000800090000200023fff58000effff600053fffd80014ffe9200123fff0800,
  0x100f4a0085c00a98002f001360015400388003b000ae000bc002]

private def rootW190 : ℕ := chunks [
  0x00087fffd00022001140045800010003a00004000e7fff50011a0008c002e80021000adfe7ec0457,
  0x03d4008180089001460019c003680049000de000fc002b800010000a0000400028000900051ffff4,
  0xff600043ffb38000b000020007c00008001f0009a000e4001680055000560013c06c47fd49018ce0,
  0xcefff8dfff83ffeb7ffecfffd5fffb3fff67fff10000200014000080004fffe1ffffbfffd80010ff,
  0x380090ffffa0004400008001cfffea0025400008001b0004600173fcfc808a0ffdf5ff69bffcd7ff,
  0xc0042800b7000ca001ec0027800510008a000f400008000500012000a4000080004ffffa00044002,
  0xffd9c00067fffb0002200004000f8004f0007a00004000e8002d000aa035f3fea480c67001ea0040,
  0xff9dfff3bffef7ffdcfffd5fff73fff87ffe2fffea0000400027fff0ffffe0000400027fffb00021,
  0x04700121ffff400087fffd00021fffd4004a800010003600004000d7f9fd0114dffbebfed37ff9af,
  0x34800f50020600234004780069000c20013c0027800430007e000240014800010000a00004000280,
  0x14000080004ffece00033fffd80010ffff60004400278003d000020007c00008001d01afdff51c06,
  0xa0233bff7e7fda6fff35fff3bffe07ffe4fffa1fffbbffee7fff0fffc5fffd3fff87ffff00002000,
  0x000020000c00008000300092001d3ffff80008ffffe00023fff880076ffff600053fffd80014ff38,
  0x0004ffff600013fffd80dc8ffcae01154001e8005b00042000e4000d8002700026000a400088001f,
  0xffd7fff6ffffdfffe3ffff80001000020000400007ff70ffffa00004000080001000020013c000b8,
  0xffc00047fff1000fdffffc00047fffb00029fe6fc045a7ffc6ffec5fff9bfffa7fff2ffff1fffdbf,
  0xaa000ec002d8002100082000640015800130003a00044000a800010000600124003c8000100005ff,
  0xd0000200003ffb87fffd00002000040000800010009e0006400008000100009fffec06da7fe57008,
  0xfff8dffd8bfff37fff2fffe1fffebfffa7fffcffff5fffebfffd7fff]

private def rootW200 : ℕ := chunks [
  0x000d800110002e00124003c80001000060000400017fff1000fdffffc00047ffff00011fe6fc045b,
  0x0004002780019000020000400008000101b69ff95c022a8003b000b60008c001880019000460004c,
  0xf8dffd8bfff37fff4fffe9fffdbfffb7fff8ffff1fffebfffd7fffcffee1ffff4000080001000020,
  0x11000160004400048000d000020000c000080002fffea001b3ffff80006ffffe0001bfcd880940ff,
  0x080001000020012c000880000ffffe00003ffff80e3effe960072c000c800270001e000640005800,
  0xc00037f9ab0123e00073fff080000ffffe00003ffff80000ffffdffffc0000800010000200004000,
  0x0006400138000f000360002c000980007000160001c00048000100005fffd4003a8000100005ffff,
  0x0001ffffc00008000100002000040000800010009a0004400008000100001ffffc07137ff4b00396,
  0x00b0000e00023fffa80075000020000c000080002ff3560247c000e7ffe100001ffffc00007ffff0,
  0x008004d0002200004000080001000020389bffa5801cb000320009c000680015000120003c000380,
  0x0400008000100001fe61405128001afffc200003ffff80002ffffe00003ffff80001000020000400,
  0x20000400008000101e4dffe9c0058800070001e000140004800030000e000040003800010000a000,
  0x10002dfffdc000180001000060000400008000100002000040000800010000]

private def rootW210 : ℕ := chunks [
  0x07857ffa7001620001c000780003000160000c0003800030000a0000c00028000100001fe5fc0502,
  0x0013fcbf80a050002dfffdc000180001000060000400018000100002000040000800010000200004,
  0x002000040000800010000203c2bffd3800b10000e0003c0003800090000a0001c000180005000060,
  0x9900c4dff67c01e87fe3700521ffc0c01427f935013920005bfffb80003000020000400008000100,
  0xd80290ff2460287421f67fdfb012fdfffb4029e80001007ddfffec01248000d01e21e9c1c266d7fb,
  0xc0522843ecffbf602603fff48053affff600fabfffd80f3cf4e0e13363fdcb8062affb4200f5bff1,
  0x1087d9ff7ec04bf7ffed0095a0002407f47a709099b5fee5403157fde700865fe33]

private def rootW220 : ℕ := chunks [
  0xfef181390f4e32133d3fb8480c55087d9ff7ec04bf7ffef02129e9c1c266c7fb9700c51fe214058d,
  0x4234b7a5d5099fe10f2b]

private def rootBits (i : ℕ) : ℕ :=
  let s := match i / 10 with
    | 0 => rootW0
    | 1 => rootW10
    | 2 => rootW20
    | 3 => rootW30
    | 4 => rootW40
    | 5 => rootW50
    | 6 => rootW60
    | 7 => rootW70
    | 8 => rootW80
    | 9 => rootW90
    | 10 => rootW100
    | 11 => rootW110
    | 12 => rootW120
    | 13 => rootW130
    | 14 => rootW140
    | 15 => rootW150
    | 16 => rootW160
    | 17 => rootW170
    | 18 => rootW180
    | 19 => rootW190
    | 20 => rootW200
    | 21 => rootW210
    | 22 => rootW220
    | _ => 0
  let a := i / 10 * 10
  s >>> (19 * ((i - a) * (453 - a - i) / 2))

set_option maxHeartbeats 2000000 in
-- The 15 batches share the product of the root matrix with the packed witness.
private theorem rootCheck :
    inBatches 226 (checkRow 226 rootAct rootBits 755762742445031244000000000000000000000) =
      true := by decide +kernel

set_option maxHeartbeats 2000000 in
-- Evaluate the 11 batches together to share the packed axis product.
private theorem axisCheck :
    inBatches 170 (checkRow 170 axisAct axisBits 735156176519151576000000000000000000000) =
      true := by decide +kernel

set_option maxHeartbeats 2000000 in
-- Evaluate the 11 batches together to share the packed branch product.
private theorem branchCheck :
    inBatches 170 (checkRow 170 branchAct branchBits 735156176519151576000000000000000000000) =
      true := by decide +kernel

private lemma Valid.positive {n : ℕ} {A : Table} {F : Op} {b d : ℤ} {W : ℕ → ℕ}
    (h : Valid n A F b)
    (hn : n ≤ 256) (hb : b ≤ 2 ^ 116) (hd : (n + 2 : ℤ) * 2 ^ 121 < d) (hd' : d ≤ 2 ^ 130)
    (hc : inBatches n (checkRow n F W d) = true) : (scaled n A row13Den).PosDef :=
  posDef_of_sparseCongruence (by decide +kernel) hn hd hd' h.action h.symm
    (fun i hi j hj => (h.bound i hi j hj).trans hb) (batches_sound hc)

end Row13Tree

theorem row13_axis_posDef : row13Axis.PosDef :=
  Row13Tree.axis_valid.positive (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) Row13Tree.axisCheck

theorem row13_branch_posDef : row13Branch.PosDef :=
  Row13Tree.branch_valid.positive (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) Row13Tree.branchCheck

theorem row13_root_posDef : row13Root.PosDef :=
  Row13Tree.root_valid.positive (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) Row13Tree.rootCheck

open Quartet
open scoped Matrix.Norms.Elementwise

/-- All finite, interval and continuous signed tests for Row 13 at `c = 0.6148`. -/
theorem row13_complete_certificate_bundle :
    (1 / 2 < row13C ∧ row13C < 1 ∧ 0 ≤ row13Theta ∧ 0 < row13Beta ∧ 0 < row13Pen ∧
      (row13Beta / 8) ^ 2 <
        (row13Alpha - 3 / 4 * row13C * (1 - row13C) * row13Beta) * row13Pen) ∧
    row13R.PosDef ∧
    (row13R - ∫ t in (-2 : ℝ)..2, semicircleDensity t • row13V (t / 2)).PosDef ∧
    row13Axis.PosDef ∧ row13Branch.PosDef ∧ row13Root.PosDef ∧
    ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      (row13T s).PosDef ∧ (row13Interior s).PosDef ∧ (row13Exterior s).PosDef ∧
      (row13SignedChain s).PosDef ∧
      (∀ y ∈ Set.Icc (-2 : ℝ) 2, (row13DEval s + row13T s - y • row13Coupling).PosDef) ∧
      ((row13T s)⁻¹ - ∫ x in (-2 : ℝ)..2, ∫ y in (-2 : ℝ)..2,
        (semicircleDensity x * semicircleDensity y) •
          (row13DEval s + row13T s - ((x + y) / 2) • row13Coupling)⁻¹).PosDef :=
  ⟨row13_params_valid, row13_R_posDef, row13_R_sub_semicircle_posDef, row13_axis_posDef,
    row13_branch_posDef, row13_root_posDef, fun s hs =>
      ⟨row13_T_posDef s hs, row13_interior_posDef s hs, row13_exterior_posDef s hs,
        row13_signedChain_posDef s hs, row13_continuous_signed_bound s hs⟩⟩

end Paley.Higher
