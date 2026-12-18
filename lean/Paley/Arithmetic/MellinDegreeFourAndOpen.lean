/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinAndOpenWordSealing
public import Paley.Arithmetic.MellinHigherDegree
public import Paley.Arithmetic.MellinSealing
public import Paley.Arithmetic.Toolkit.MellinSheafStep
public import Paley.FreeProb.AmalgamatedCenteringBookkeeping
import all Paley.Arithmetic.MellinAndOpenWordSealing
import all Paley.Arithmetic.MellinHigherDegree
import all Paley.Arithmetic.MellinSealing
import all Paley.Arithmetic.MellinMixedMiddle
import all Paley.Arithmetic.MellinPhaseAndMixed
import all Paley.Arithmetic.NecklaceKatzSealing

/-!
# Zero-phase tests and masked Mellin words

The minus sign in the fourth power sums makes the forced fourth moments positive.
If the mixed cubic survives, the two null vectors in the degree-four Gram form
force a four-point law up to simultaneous reflection. This determines each
signed peripheral coefficient at zero phase and rules out all unit roots at
nonzero phase. The fifth axis gives a separate test of the cubic index.

For the full unit-circle problem, the even tests on one axis and the sign of
one multiplicity in bidegree (2,2) are necessary and sufficient. The remaining
weight estimates in `remainingMixedHigh_of_even_and_sign` concern interior roots.

Simultaneous dilation gives open-word estimates for multiple Mellin insertions
with one or two translated quadratic masks or a final nonidentity permutation.
For a single insertion, a run of conference labels 1 and 3 can be treated in
arbitrary bidegree by the two-mask estimate and a pure Jacobi phase bound.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

open AlgebraicGeometry

namespace Paley.Arithmetic.MellinMultConv

open Filter Topology FiniteField NecklaceSealing Paley.FreeProb.AmalgamatedCentering

variable {K : Type} [Field K] [Fintype K]

local notation "q" => Fintype.card K
local notation "L" i:max => galoisExtension K i
local notation "χ" => MulChar.ringHomComp (quadraticChar K) (Int.castRingHom ℂ)
attribute [local instance] extensionFintype extensionDecidableEq

private abbrev Test := ℝ → ℝ → ℝ

private def leftU (m : ℕ) : Test := fun x _ ↦ chebUHalf m x
private def rightU (n : ℕ) : Test := fun _ y ↦ chebUHalf n y

private lemma left_zero : leftU 0 = 1 := by ext; simp [leftU, chebUHalf]
private lemma right_zero : rightU 0 = 1 := by ext; simp [rightU, chebUHalf]

private def average [DecidableEq K] (hq : q % 4 = 1) : Test →ₗ[ℝ] ℝ := by
  classical
  let _ := Fintype.ofFinite (MulChar K ℂ)
  let x (η : MulChar K ℂ) := (mellinSignedSum K hq η).re
  exact
    { toFun := fun f ↦ (Fintype.card (MulChar K ℂ) : ℝ)⁻¹ * ∑ η, f (x η) (x (η * χ))
      map_add' := by intros; simp [Finset.sum_add_distrib, mul_add]
      map_smul' := by intros; simp [← Finset.mul_sum, mul_left_comm] }

private lemma avg_mono [DecidableEq K] (hq : q % 4 = 1) {f g : Test}
    (h : ∀ x y : ℝ, |x| ≤ 2 → |y| ≤ 2 → f x y ≤ g x y) : average hq f ≤ average hq g := by
  classical
  let _ := Fintype.ofFinite (MulChar K ℂ)
  have hx (η : MulChar K ℂ) : |(mellinSignedSum K hq η).re| ≤ 2 :=
    (Complex.abs_re_le_norm _).trans (norm_mellinSignedSum_le_two hq η)
  simp only [average, LinearMap.coe_mk, AddHom.coe_mk]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ h _ _ (hx _) (hx _)) (by positivity)

private lemma avg_one [DecidableEq K] (hq : q % 4 = 1) : average hq 1 = 1 := by
  classical
  let _ := Fintype.ofFinite (MulChar K ℂ)
  simp [average]

private def tower (hq : q % 4 = 1) (i : ℕ) : Test →ₗ[ℝ] ℝ :=
  if hi : i = 0 then average (K := L 1) (extension_card hq one_ne_zero)
  else average (K := L i) (extension_card hq hi)

private lemma tower_one (hq : q % 4 = 1) (i : ℕ) : tower hq i 1 = 1 := by
  unfold tower
  split <;> exact avg_one _

variable [Fact (ringChar K ≠ 2)] (ι : PadicAlgCl 2 →+* ℂ)
local notation "S" m:max n:max j:max => marginalSpectrum K ι m n j
local notation "A" m:max n:max i:max =>
  ι (combinationPowerTrace (marginalTerms K ι m n 0) i)

private lemma avg_eq [DecidableEq K] (hq : q % 4 = 1) (m n : ℕ) :
    (average hq (leftU m * rightU n) : ℂ) = sumTrace ι (marginalTerms K ι m n 0) 1 := by
  classical
  let _ := Fintype.ofFinite (MulChar K ℂ)
  simp only [average, LinearMap.coe_mk, AddHom.coe_mk, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_natCast]
  apply (inv_mul_eq_iff_eq_mul₀ (by positivity : (Fintype.card (MulChar K ℂ) : ℂ) ≠ 0)).mpr
  exact real_zero_average ι hq m n

private lemma tower_abs (hq : q % 4 = 1) (m n : ℕ) {i : ℕ} (hi : i ≠ 0) :
    |tower hq i (leftU m * rightU n)| = ‖A m n i‖ := by
  have he := extension_card hq hi
  have : Fact (ringChar (L i) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four he⟩
  rw [tower, dite_eq_right hi, ← Real.norm_eq_abs, ← Complex.norm_real, avg_eq ι,
    norm_extension ι _ _ _ hi]

private lemma tower_zero (hq : q % 4 = 1) (m n : ℕ)
    (h : ∀ z ∈ (S m n 0).support, ‖z‖ < 1) :
    Tendsto (fun i ↦ tower hq i (leftU m * rightU n)) atTop (𝓝 0) := by
  have ht := marginal_tendsto_zero ι hq m n 0 (by
    rintro ⟨z, hz, hu⟩
    exact (h z hz).ne hu)
  rw [tendsto_zero_iff_norm_tendsto_zero] at ht ⊢
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with i hi
  rw [Real.norm_eq_abs, tower_abs ι hq _ _ hi.ne']

/-! ## Testing a possible equality in Cauchy–Schwarz -/

private lemma tower_gap (hq : q % 4 = 1) (m n : ℕ) {c : ℝ} (hc : c < 1) (hp : 0 ≤ c)
    (h : ∀ᶠ i in atTop, |tower hq i (leftU m * rightU n)| ≤ c) :
    ∀ z ∈ (S m n 0).support, ‖z‖ < 1 := by
  intro z hz
  refine (marginalSpectrum_support ι hq m n 0 hz).2.lt_of_ne fun he ↦ ?_
  have ht := mean_le (marginalSpectrum_mean_square ι hq m n 0)
    (tendsto_const_nhds (x := c ^ 2) (f := atTop (α := ℕ))).cesaro (by
      filter_upwards [h, eventually_gt_atTop 0] with i hi hi'
      rw [tower_abs ι hq _ _ hi'.ne'] at hi
      exact pow_le_pow_left₀ (norm_nonneg _) hi 2)
  have hu := (Finset.single_le_sum (f := fun w ↦ ((S m n 0) w : ℝ) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_filter.mpr ⟨hz, he⟩)).trans ht
  have ha : 1 ≤ |((S m n 0) z : ℝ)| := by
    exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.mp hz)
  nlinarith [sq_abs ((S m n 0) z : ℝ)]

private lemma u_bound (m : ℕ) {x : ℝ} (hx : |x| ≤ 2) :
    |chebUHalf m x| ≤ m + (1 : ℝ) := by
  simpa only [Nat.cast_add, Nat.cast_one, chebUHalf] using
    (AppendixAAdmissible.abs_chebyshev_U_eval_le m (t := x / 2)
      (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith))

omit [Fact (ringChar K ≠ 2)] in
private lemma compare_squares (hq : q % 4 = 1) (i m n : ℕ) (v : Test) (B : ℝ)
    (hv : ∀ x y : ℝ, |x| ≤ 2 → |y| ≤ 2 → |v x y| ≤ B) (t : ℝ) :
    let E := tower hq i
    let p := leftU m
    let r := rightU n
    2 * |E (p * r)| ≤ E (p ^ 2) + E (r ^ 2) - t * E (v * (p ^ 2 - r ^ 2)) +
      (t * (B * (m + 1 + (n + 1 : ℝ)))) ^ 2 / 4 := by
  intro E p r
  let C := B * (m + 1 + (n + 1 : ℝ))
  have h (s : ℝ) (hs : s = 1 ∨ s = -1) :
      E ((2 * s) • (p * r)) ≤
        E (p ^ 2 + r ^ 2 - t • (v * (p ^ 2 - r ^ 2)) + ((t * C) ^ 2 / 4) • 1) := by
    have step (x y : ℝ) (hx : |x| ≤ 2) (hy : |y| ≤ 2) :
        2 * s * (p x y * r x y) ≤ p x y ^ 2 + r x y ^ 2 -
          t * (v x y * (p x y ^ 2 - r x y ^ 2)) + (t * C) ^ 2 / 4 * 1 := by
      have hb : |v x y * (p x y + s * r x y)| ≤ C := by
        rw [abs_mul]
        refine mul_le_mul (hv x y hx hy) ((abs_add_le _ _).trans
          (add_le_add (u_bound m hx) ?_)) (abs_nonneg _) ((abs_nonneg _).trans (hv x y hx hy))
        rw [abs_mul, show |s| = 1 by rcases hs with rfl | rfl <;> norm_num, one_mul]
        exact u_bound n hy
      have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hb 2) (sq_nonneg t)
      rw [sq_abs] at ht
      have hh := sq_nonneg (p x y - s * r x y - t * (v x y * (p x y + s * r x y)) / 2)
      rcases hs with rfl | rfl <;> linarith only [ht, hh]
    unfold E tower
    split <;> apply avg_mono <;> exact step
  simp only [map_smul, smul_eq_mul, map_add, map_sub, show E 1 = 1 from tower_one hq i,
    mul_one] at h
  change _ ≤ _ + (t * C) ^ 2 / 4
  rcases le_total 0 (E (p * r)) with he | he
  · rw [abs_of_nonneg he]
    simpa only [mul_one] using h 1 (.inl rfl)
  rw [abs_of_nonpos he]
  linarith only [h (-1) (.inr rfl)]

private lemma gap_of_witness (hq : q % 4 = 1) (m n : ℕ) (v : Test) (B : ℝ)
    (hv : ∀ x y : ℝ, |x| ≤ 2 → |y| ≤ 2 → |v x y| ≤ B)
    (hp : Tendsto (fun i ↦ tower hq i (leftU m ^ 2)) atTop (𝓝 1))
    (hr : Tendsto (fun i ↦ tower hq i (rightU n ^ 2)) atTop (𝓝 1))
    {d : ℝ} (hd : d ≠ 0)
    (hw : Tendsto (fun i ↦ tower hq i (v * (leftU m ^ 2 - rightU n ^ 2))) atTop (𝓝 d)) :
    ∀ z ∈ (S m n 0).support, ‖z‖ < 1 := by
  let C := B * (m + 1 + (n + 1 : ℝ))
  let t := d / (C ^ 2 + 1)
  let b := 1 + 1 - t * d + (t * C) ^ 2 / 4
  have hb : b < 2 := by
    have he : t * d = t ^ 2 * (C ^ 2 + 1) := by unfold t; field_simp
    have ht : t ≠ 0 := div_ne_zero hd (by positivity)
    unfold b
    rw [he]
    nlinarith only [sq_pos_of_ne_zero ht, sq_nonneg (t * C)]
  obtain ⟨c, hc, hc'⟩ := exists_between (show max 0 (b / 2) < 1 by
    exact max_lt (by norm_num) (by linarith))
  obtain ⟨h₀, h₁⟩ := max_lt_iff.mp hc
  refine tower_gap ι hq m n hc' h₀.le ?_
  have hl := ((hp.add hr).sub (hw.const_mul t)).add_const ((t * C) ^ 2 / 4)
  filter_upwards [hl.eventually_le_const (show b < 2 * c by linarith)] with i hi
  exact (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)).mp
    ((compare_squares hq i m n v B hv t).trans hi)

/-! ## Chebyshev orthogonality from even moments -/

private lemma u_square (f : ℕ → Test) (hf : f = leftU ∨ f = rightU) (m : ℕ) :
    f m ^ 2 = ∑ r ∈ Finset.range (m + 1), f (2 * r) := by
  have h (x : ℝ) : chebUHalf m x ^ 2 = ∑ r ∈ Finset.range (m + 1), chebUHalf (2 * r) x := by
    rw [Finset.sum_range_succ']
    have he := even_sum m 0 x
    simp only [realTest, uVal, Nat.cast_zero, Polynomial.Chebyshev.U_zero,
      Polynomial.eval_one, one_mul] at he
    simp only [chebUHalf, mul_add, mul_one, mul_zero, Nat.cast_zero, Polynomial.Chebyshev.U_zero,
      Polynomial.eval_one, he]
    ring
  ext x y
  simp only [Pi.pow_apply, Finset.sum_apply]
  rcases hf with rfl | rfl
  · exact h x
  exact h y

private lemma u_product (f : ℕ → Test) (hf : f = leftU ∨ f = rightU) (m n : ℕ) :
    f m * f n = ∑ j ∈ Finset.range (min m n + 1), f (m + n - 2 * j) := by
  ext x y
  simp only [Pi.mul_apply, Finset.sum_apply]
  rcases hf with rfl | rfl
  · exact chebUHalf_mul_eq_sum m n x
  exact chebUHalf_mul_eq_sum m n y

section Orthogonality

variable {R : ℕ} (hq : Fintype.card K % 4 = 1)
  (ha : ∀ r : ℕ, 2 ≤ r → r ≤ R → ∀ z ∈ (marginalSpectrum K ι (2 * r) 0 0).support, ‖z‖ < 1)

include hq ha

private lemma axis_limit (f : ℕ → Test) (hf : f = leftU ∨ f = rightU) (r : ℕ) (hr : r ≤ R) :
    Tendsto (fun i ↦ tower hq i (f (2 * r))) atTop (𝓝 (if r = 0 then 1 else 0)) := by
  by_cases he : r = 0
  · subst r
    rcases hf with rfl | rfl <;> simp [left_zero, right_zero, tower_one]
  rw [ite_eq_right he]
  have h : ∀ z ∈ (marginalSpectrum K ι (2 * r) 0 0).support, ‖z‖ < 1 := by
    by_cases hr' : r = 1
    · subst r
      intro z hz
      refine (marginalSpectrum_through_cubic_axis ι hq 2 0 0 (by decide)
        (.inl (by decide)) z hz).trans_lt ?_
      rw [div_lt_one (by positivity), Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1), one_pow]
      exact_mod_cast Fintype.one_lt_card (α := K)
    exact ha r (by omega) hr
  rcases hf with rfl | rfl
  · simpa only [right_zero, mul_one] using tower_zero ι hq _ _ h
  simpa only [left_zero, one_mul] using tower_zero ι hq _ _ (spectrum_swap ι hq _ _ _ h)

private lemma axis_inner (f : ℕ → Test) (hf : f = leftU ∨ f = rightU) (r s : ℕ)
    (h : r + s ≤ R) :
    Tendsto (fun i ↦ tower hq i (f (2 * r) * f (2 * s))) atTop
      (𝓝 (if r = s then 1 else 0)) := by
  simp only [u_product f hf, map_sum]
  have ht := tendsto_finsetSum (Finset.range (min (2 * r) (2 * s) + 1))
    fun j _ ↦ axis_limit ι hq ha f hf (r + s - j) (by omega)
  simp only [Nat.mul_sub, Nat.mul_add] at ht
  convert ht using 2
  symm
  by_cases he : r = s
  · subst s
    rw [Finset.sum_eq_single (2 * r)]
    · simp [show r + r - 2 * r = 0 by omega]
    · intro j hj hne
      simp only [Finset.mem_range] at hj
      exact ite_eq_right (by omega)
    simp
  rw [ite_eq_right he]
  exact Finset.sum_eq_zero fun j hj ↦ ite_eq_right (by
    simp only [Finset.mem_range] at hj
    omega)

private lemma axis_square (f : ℕ → Test) (hf : f = leftU ∨ f = rightU) (m : ℕ)
    (hm : m ≤ R) : Tendsto (fun i ↦ tower hq i (f m ^ 2)) atTop (𝓝 1) := by
  simp only [u_square f hf, map_sum]
  have ht := tendsto_finsetSum (Finset.range (m + 1)) fun r hr ↦
    axis_limit ι hq ha f hf r (by simp only [Finset.mem_range] at hr; omega)
  simpa using ht

private lemma axis_weighted (f : ℕ → Test) (hf : f = leftU ∨ f = rightU) (m r : ℕ)
    (hm : m + r ≤ R) (hr : r ≤ m) :
    Tendsto (fun i ↦ tower hq i (f (2 * r) * f m ^ 2)) atTop (𝓝 1) := by
  simp only [u_square f hf, Finset.mul_sum, map_sum]
  have ht := tendsto_finsetSum (Finset.range (m + 1)) fun j hj ↦
    axis_inner ι hq ha f hf r j (by simp only [Finset.mem_range] at hj; omega)
  simpa [hr] using ht

private lemma axis_fourth (f : ℕ → Test) (hf : f = leftU ∨ f = rightU) (m : ℕ)
    (hm : 2 * m ≤ R) :
    Tendsto (fun i ↦ tower hq i (f m ^ 2 * f m ^ 2)) atTop (𝓝 ((m : ℝ) + 1)) := by
  have ht := tendsto_finsetSum (Finset.range (m + 1)) fun r hr ↦
    axis_weighted ι hq ha f hf m r (by simp only [Finset.mem_range] at hr; omega)
      (by simp only [Finset.mem_range] at hr; omega)
  have he : f m ^ 2 * f m ^ 2 = ∑ r ∈ Finset.range (m + 1), f (2 * r) * f m ^ 2 := by
    rw [← Finset.sum_mul, ← u_square f hf]
  simpa only [he, map_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, mul_one] using ht

/-- A unit root in unequal bidegrees forces an exception among the even tests
on one axis, up to four times the larger degree. The two fourth moments of
the individual Chebyshev factors would otherwise be different. -/
theorem marginalSpectrum_lt_one_of_unequal (m n : ℕ) (hne : m ≠ n)
    (hm : 2 * m ≤ R) (hn : 2 * n ≤ R) : ∀ z ∈ (S m n 0).support, ‖z‖ < 1 := by
  let p := leftU m
  let r := rightU n
  have hv (x y : ℝ) (hx : |x| ≤ 2) (hy : |y| ≤ 2) :
      |(p ^ 2 + r ^ 2) x y| ≤ ((m : ℝ) + 1) ^ 2 + ((n : ℝ) + 1) ^ 2 := by
    simp only [Pi.add_apply, Pi.pow_apply]
    refine (abs_add_le _ _).trans ?_
    rw [abs_pow, abs_pow]
    exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) (u_bound m hx) _)
      (pow_le_pow_left₀ (abs_nonneg _) (u_bound n hy) _)
  have hd : (m : ℝ) + 1 - (n + 1) ≠ 0 := sub_ne_zero.mpr (by simpa using hne)
  refine gap_of_witness ι hq m n _ _ hv (axis_square ι hq ha leftU (.inl rfl) m (by omega))
    (axis_square ι hq ha rightU (.inr rfl) n (by omega)) hd ?_
  have he : (p ^ 2 + r ^ 2) * (p ^ 2 - r ^ 2) = p ^ 2 * p ^ 2 - r ^ 2 * r ^ 2 := by ring
  unfold p r at he
  simpa only [p, r, ← map_sub, ← he] using (axis_fourth ι hq ha leftU (.inl rfl) m hm).sub
    (axis_fourth ι hq ha rightU (.inr rfl) n hn)

private lemma gap_of_row (m n : ℕ) (hm : m ≤ R) (hn : n + 1 ≤ R) (hn' : 0 < n)
    (hrow : ∀ r : ℕ, 1 ≤ r → r ≤ m →
      ∀ z ∈ (marginalSpectrum K ι (2 * r) 2 0).support, ‖z‖ < 1) :
    ∀ z ∈ (S m n 0).support, ‖z‖ < 1 := by
  have hv (x y : ℝ) (_ : |x| ≤ 2) (hy : |y| ≤ 2) : |rightU 2 x y| ≤ (2 : ℕ) + (1 : ℝ) :=
    u_bound 2 hy
  refine gap_of_witness ι hq m n _ _ hv (axis_square ι hq ha leftU (.inl rfl) m hm)
    (axis_square ι hq ha rightU (.inr rfl) n (by omega)) (show (0 : ℝ) - 1 ≠ 0 by norm_num) ?_
  have ht (r : ℕ) (hr : r ∈ Finset.range (m + 1)) :
      Tendsto (fun i ↦ tower hq i (leftU (2 * r) * rightU 2)) atTop (𝓝 0) := by
    by_cases h : r = 0
    · subst r
      simpa [left_zero] using axis_limit ι hq ha rightU (.inr rfl) 1 (by omega)
    exact tower_zero ι hq _ _ (hrow r (by omega) (by simp only [Finset.mem_range] at hr; omega))
  have ht' : Tendsto (fun i ↦ tower hq i (rightU 2 * leftU m ^ 2)) atTop (𝓝 0) := by
    simpa only [mul_comm (rightU 2), u_square leftU (.inl rfl), Finset.sum_mul, map_sum,
      Finset.sum_const_zero] using tendsto_finsetSum _ ht
  simp only [mul_sub, map_sub]
  exact ht'.sub (axis_weighted ι hq ha rightU (.inr rfl) n 1 hn hn')

/-- The even tests through degree `2R` and the test `(2,2)` suffice in the
whole range `m + n < R`, at every phase. Only `(2,4)` needs the
fourth-moment comparison. All other rows use the witness `U₂(y/2)`. -/
theorem marginalSpectrum_lt_one_of_even_and_cross
    (hc : ∀ z ∈ (S 2 2 0).support, ‖z‖ < 1)
    (hR : 8 ≤ R) (m n : ℕ) (j : ℤ) (hmn : m + n < R) (hd : 0 < m + n) :
    ∀ z ∈ (S m n j).support, ‖z‖ < 1 := by
  by_cases hj : j = 0
  · subst j
    have h₄ := marginalSpectrum_lt_one_of_unequal ι hq ha 4 2 (by decide) (by omega) (by omega)
    have h₂ (r : ℕ) (hr : 1 ≤ r) (hr' : 2 * r < R) :
        ∀ z ∈ (marginalSpectrum K ι (2 * r) 2 0).support, ‖z‖ < 1 := by
      refine spectrum_swap ι hq _ _ _ (gap_of_row ι hq ha 2 (2 * r)
        (by omega) hr' (by omega) ?_)
      intro s hs hs'
      rcases (by omega : s = 1 ∨ s = 2) with rfl | rfl
      · exact hc
      exact h₄
    have aux (a b : ℕ) (hab : a ≤ b) (hb : a + b < R) (hp : 0 < b) :
        ∀ z ∈ (S a b 0).support, ‖z‖ < 1 := by
      refine gap_of_row ι hq ha a b (by omega) (by omega) hp ?_
      intro r hr hr'
      exact h₂ r hr (by omega)
    rcases le_total m n with h | h
    · exact aux m n h hmn (by omega)
    exact spectrum_swap ι hq _ _ _ (aux n m h (by omega) (by omega))
  exact fun _ hz ↦ marginalSpectrum_lt_one_of_even_axis ι hq m n j hj
    (fun r hr hr' ↦ ha r hr (by omega)) hz

end Orthogonality

omit [Fact (ringChar K ≠ 2)] in
private lemma cross_bounds (hq : q % 4 = 1) (i : ℕ) :
    let E := tower hq i
    let p := leftU 2
    let r := rightU 2
    2 * E (p * r) ≤ E (p ^ 2) + E (r ^ 2) ∧
    (E (p * p ^ 2) + E (r * r ^ 2)) / 400 ≤
      E (p ^ 2) + E (r ^ 2) + 2 * E (p * r) + 729 / 640000 := by
  intro E p r
  have ub : E (2 • (p * r)) ≤ E (p ^ 2 + r ^ 2) := by
    unfold E tower
    split <;> apply avg_mono <;> intro x y _ _ <;>
      simp only [two_smul, Pi.add_apply, Pi.mul_apply, Pi.pow_apply] <;>
      linarith only [sq_nonneg (p x y - r x y)]
  have step (x y : ℝ) (hx : |x| ≤ 2) (hy : |y| ≤ 2) :
      p x y * p x y ^ 2 + r x y * r x y ^ 2 ≤
        400 * (p x y ^ 2 + r x y ^ 2 + (p x y * r x y + p x y * r x y)) +
          729 / 1600 * 1 := by
    have hp : |p x y| ≤ 3 := (u_bound 2 hx).trans (by norm_num)
    have hr : |r x y| ≤ 3 := (u_bound 2 hy).trans (by norm_num)
    let b := p x y ^ 2 - p x y * r x y + r x y ^ 2
    have hb : |b| ≤ 27 := by
      have hs := mul_le_mul hp hr (abs_nonneg _) (by norm_num)
      rw [← abs_mul] at hs
      unfold b
      exact abs_le.mpr (by constructor <;>
        nlinarith [abs_le.mp hs, abs_le.mp hp, abs_le.mp hr])
    have hh := sq_nonneg (800 * (p x y + r x y) - b)
    have ht : b ^ 2 ≤ 729 := by nlinarith [abs_le.mp hb]
    unfold b at hh ht
    linarith only [hh, ht]
  have lb : E (p * p ^ 2 + r * r ^ 2) ≤
      E ((400 : ℝ) • (p ^ 2 + r ^ 2 + (p * r + p * r)) + ((729 / 1600 : ℝ) • 1)) := by
    unfold E tower
    split <;> apply avg_mono <;> exact step
  simp only [two_smul, map_smul, smul_eq_mul, map_add, show E 1 = 1 from tower_one hq i,
    mul_one] at ub lb
  constructor <;> linarith only [ub, lb]

private lemma cross_mean (hq : q % 4 = 1) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, (A 2 2 i).re)
      atTop (𝓝 (-((S 2 2 0) 1 : ℝ))) := by
  classical
  let c := S 2 2 0
  have ht := tendsto_finsetSum c.support fun z hz ↦
    mean_geometric (c z : ℂ) z (marginalSpectrum_support ι hq 2 2 0 hz).2
  have hl : (∑ z ∈ c.support, if z = 1 then (c z : ℂ).re else 0) = (c 1 : ℝ) := by
    by_cases he : 1 ∈ c.support
    · simp [he]
    simp [he, Finsupp.notMem_support_iff.mp he]
  rw [hl] at ht
  refine ht.neg.congr' (Eventually.of_forall fun N ↦ ?_)
  dsimp only
  rw [← Finset.mul_sum, Finset.sum_comm, ← mul_neg, ← Finset.sum_neg_distrib]
  apply congrArg ((N : ℝ)⁻¹ * ·)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Complex.re_sum, show c = S 2 2 0 from rfl, ← marginalSpectrum_powers]
  norm_num

/-- The sign of just one integer suffices for the mixed fourth test if
the fourth and sixth moments on the axis decay. A third moment of one
for each quadratic factor keeps the negative correlation away from −1. -/
theorem marginalSpectrum_cross_of_sign (hq : q % 4 = 1)
    (ha : ∀ r : ℕ, 2 ≤ r → r ≤ 3 → ∀ z ∈ (marginalSpectrum K ι (2 * r) 0 0).support, ‖z‖ < 1)
    (hc : 0 ≤ (S 2 2 0) 1) : ∀ z ∈ (S 2 2 0).support, ‖z‖ < 1 := by
  have hs := (axis_square ι hq ha leftU (.inl rfl) 2 (by decide)).add
    (axis_square ι hq ha rightU (.inr rfl) 2 (by decide))
  have ht := (axis_weighted ι hq ha leftU (.inl rfl) 2 1 (by decide) (by decide)).add
    (axis_weighted ι hq ha rightU (.inr rfl) 2 1 (by decide) (by decide))
  have hu : ∀ᶠ i : ℕ in atTop, ‖A 2 2 i‖ ^ 2 ≤
      11 / 10000 * (A 2 2 i).re + 9990999 / 10000000 := by
    filter_upwards [hs.eventually_le_const (by norm_num : (1 : ℝ) + 1 < 20001 / 10000),
      ht.eventually_const_le (by norm_num : (199 : ℝ) / 100 < 1 + 1),
      eventually_gt_atTop 0] with i h₂ h₃ hi
    have he := extension_card hq hi.ne'
    have : Fact (ringChar (L i) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four he⟩
    have hh : A 2 2 i = (tower hq i (leftU 2 * rightU 2) : ℂ) := by
      rw [tower, dite_eq_right hi.ne', avg_eq ι, fourth_extension ι 2 2 rfl hi.ne']
    rw [hh, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_re]
    let x := tower hq i (leftU 2 * rightU 2)
    have hb := cross_bounds hq i
    change _ + _ ≤ _ at h₂
    change _ ≤ tower hq i (leftU 2 * leftU 2 ^ 2) + tower hq i (rightU 2 * rightU 2 ^ 2) at h₃
    have hl : -(999 / 1000) ≤ x := by unfold x; linarith only [hb.2, h₂, h₃]
    have hr : x ≤ 10001 / 10000 := by unfold x; linarith only [hb.1, h₂]
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]
  have hg := ((cross_mean ι hq).const_mul (11 / 10000)).add
    (tendsto_const_nhds (f := atTop (α := ℕ)) (x := (9990999 / 10000000 : ℝ))).cesaro
  have hb := mean_le (marginalSpectrum_mean_square ι hq 2 2 0) (g := fun i ↦
    11 / 10000 * (A 2 2 i).re + 9990999 / 10000000) (by
      simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add,
        mul_left_comm (11 / 10000 : ℝ)] using hg) hu
  intro z hz
  refine (marginalSpectrum_support ι hq 2 2 0 hz).2.lt_of_ne fun he ↦ ?_
  have hl := (Finset.single_le_sum (f := fun w ↦ ((S 2 2 0) w : ℝ) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_filter.mpr ⟨hz, he⟩)).trans hb
  have h₁ : 1 ≤ |((S 2 2 0) z : ℝ)| := by
    exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.mp hz)
  have h₀ : (0 : ℝ) ≤ (S 2 2 0) 1 := by exact_mod_cast hc
  nlinarith only [h₀, h₁, hl, sq_abs ((S 2 2 0) z : ℝ)]

/-- Over a fixed field the entire unit-circle problem reduces to the even
tests on one axis and a single sign at the root +1 in bidegree (2,2). -/
theorem marginalSpectrum_lt_one_iff_even_and_sign (hq : q % 4 = 1) :
    (∀ m n : ℕ, 3 ≤ m + n → ∀ j : ℤ, ∀ z ∈ (S m n j).support, ‖z‖ < 1) ↔
    (∀ r : ℕ, 2 ≤ r → ∀ z ∈ (marginalSpectrum K ι (2 * r) 0 0).support, ‖z‖ < 1) ∧
      0 ≤ (S 2 2 0) 1 := by
  constructor
  · intro h
    refine ⟨fun r hr ↦ h _ _ (by omega) 0, ?_⟩
    exact le_of_eq (Finsupp.notMem_support_iff.mp fun hz ↦
      (h 2 2 (by decide) 0 1 hz).ne norm_one).symm
  rintro ⟨ha, hc⟩ m n hm j
  have hs := marginalSpectrum_cross_of_sign ι hq (fun r hr _ ↦ ha r hr) hc
  exact marginalSpectrum_lt_one_of_even_and_cross ι hq (R := m + n + 8)
    (fun r hr _ ↦ ha r hr) hs (by omega) m n j (by omega) (by omega)

/-- The reduction to even tests also applies in the size range of
`RemainingMixedHigh`. The remaining absolute estimates concern only
interior roots. The cubic axes at phase zero need no such estimate. -/
theorem remainingMixedHigh_of_even_and_sign {C : ℝ} (hq : q % 4 = 1) (hC : 0 ≤ C)
    (ha : ∀ m n : ℕ, n ≤ m → 4 ≤ m + n →
      24 * (1 + (3 + C)) * marginalCost m n 0 < Real.sqrt q →
      ∀ r : ℕ, 2 ≤ r → r ≤ max 8 (m + n + 1) →
        ∀ z ∈ (marginalSpectrum K ι (2 * r) 0 0).support, ‖z‖ < 1)
    (hs : 24 * (1 + (3 + C)) * 12 < Real.sqrt q → 0 ≤ (S 2 2 0) 1)
    (hc : ∀ m n : ℕ, ∀ j : ℤ, n ≤ m → 0 ≤ j → m + n = 3 → (n ≠ 0 ∨ j ≠ 0) →
      24 * (1 + (3 + C)) * marginalCost m n j < Real.sqrt q →
      rawLoss K ι m n j ≤ C * marginalCost m n j * ((m + 1 : ℝ) * (n + 1 : ℝ)))
    (he : ∀ m n : ℕ, ∀ j : ℤ, n ≤ m → 0 ≤ j → 4 ≤ m + n →
      24 * (1 + (3 + C)) * marginalCost m n j < Real.sqrt q →
      interiorExcess q (S m n j) ≤
        (2 + C) * marginalCost m n j * ((m + 1 : ℝ) * (n + 1 : ℝ))) :
    RemainingMixedHigh K ι (3 + C) := by
  refine remainingMixedHigh_of_fourth_test ι hq hC hc ?_ ?_ he
  · intro h
    refine ⟨2, 2, rfl, 1, norm_one, ?_⟩
    rw [ite_eq_left rfl]
    have := hs h
    omega
  intro m n hn hd h
  rcases h with h | ⟨r, rfl, rfl, h⟩
  · have hl : 12 ≤ marginalCost m n 0 := by
      norm_num [marginalCost]
      have hm : 4 ≤ (m : ℝ) + n := by exact_mod_cast hd
      nlinarith [sq_nonneg ((m : ℝ) - n)]
    have hh := ha m n hn hd h
    have h₀ := hs (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hl (by positivity)) h)
    have hc' := marginalSpectrum_cross_of_sign ι hq (fun r hr hr' ↦ hh r hr (by omega)) h₀
    exact marginalSpectrum_lt_one_of_even_and_cross ι hq hh hc' (by omega) m n 0
      (by omega) (by omega)
  have h' : 24 * (1 + (3 + C)) * marginalCost r r 0 < Real.sqrt q := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity)) h
    norm_num [marginalCost]
  exact ha r r le_rfl (by omega) h' r (by omega) (by omega)

/-! ## The two null vectors of the limiting Gram matrix -/

private def nullSum (s : ℝ) : Test := fun x y ↦
  (x * y - s * (x + y)) ^ 2 + (x ^ 2 - y ^ 2 + s * (x - y)) ^ 2

private lemma null_expand (s : ℝ) (hs : s = 1 ∨ s = -1) :
    nullSum s = (7 : ℝ) • (1 : Test) + leftU 4 + rightU 4 - leftU 2 * rightU 2 +
      (4 : ℝ) • (leftU 2 + rightU 2) +
      (2 * s) • (leftU 3 + rightU 3 -
        (2 : ℝ) • (leftU 2 * rightU 1 + leftU 1 * rightU 2)) := by
  have hu (x : ℝ) : chebUHalf 1 x = x ∧ chebUHalf 2 x = x ^ 2 - 1 ∧
      chebUHalf 3 x = x ^ 3 - 2 * x ∧ chebUHalf 4 x = x ^ 4 - 3 * x ^ 2 + 1 := by
    obtain ⟨h₃, -, -, h₂, -, -, h₁, -⟩ := cubic_polys x 0
    have h₄ := (higher_polys x 0).1
    simpa only [chebUHalf, realTest, Nat.cast_zero, Polynomial.Chebyshev.U_zero,
      Polynomial.eval_one, mul_one] using And.intro h₁ (And.intro h₂ (And.intro h₃ h₄))
  ext x y
  simp only [nullSum, leftU, rightU, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply,
    Pi.one_apply, smul_eq_mul, (hu x).1, (hu x).2.1, (hu x).2.2.1, (hu x).2.2.2,
    (hu y).1, (hu y).2.1, (hu y).2.2.1, (hu y).2.2.2]
  rcases hs with rfl | rfl <;> ring

omit [Fact (ringChar K ≠ 2)] in
include ι in
private lemma tower_symm (hq : q % 4 = 1) (m n i : ℕ) :
    tower hq i (leftU m * rightU n) = tower hq i (leftU n * rightU m) := by
  have h {F : Type} [Field F] [Fintype F] [DecidableEq F] (he : Fintype.card F % 4 = 1) :
      average he (leftU m * rightU n) = average he (leftU n * rightU m) := by
    have : Fact (ringChar F ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four he⟩
    apply Complex.ofReal_injective
    rw [avg_eq ι, avg_eq ι, sumTrace_marginalTerms_comm ι he]
  unfold tower
  split <;> exact h _

private lemma null_limit (hq : q % 4 = 1) (hi : cubicIndex K ι ≠ 0)
    {l : Filter ℕ} (hl : l ≤ atTop) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hm : Tendsto (fun i ↦ tower hq i (leftU 2 * rightU 1)) l (𝓝 s)) :
    Tendsto (fun i ↦ tower hq i (nullSum s)) l (𝓝 0) := by
  have h₄ (m n : ℕ) (hd : m + n = 4) :
      Tendsto (fun i ↦ tower hq i (leftU m * rightU n)) l (𝓝 1) := by
    have hh := (fourth_spectrum_of_cubicIndex_ne_zero ι hq hi m n hd).2
    refine ((Complex.continuous_re.tendsto _).comp hh).mono_left hl |>.congr' ?_
    filter_upwards [(eventually_gt_atTop 0).filter_mono hl] with i ht
    have he := extension_card hq ht.ne'
    have : Fact (ringChar (L i) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four he⟩
    simp only [Function.comp_apply, fourth_extension ι m n hd ht.ne', tower,
      dite_eq_right ht.ne', ← avg_eq ι he, Complex.ofReal_re]
  have h₂ (m n : ℕ) (hd : m + n = 2 ∨ m + n = 3 ∧ min m n = 0) :
      Tendsto (fun i ↦ tower hq i (leftU m * rightU n)) l (𝓝 0) := by
    refine (tower_zero ι hq m n (fun z hz ↦ ?_)).mono_left hl
    refine (marginalSpectrum_through_cubic_axis ι hq m n 0 (by omega)
      (by omega) z hz).trans_lt ?_
    rw [div_lt_one (by positivity), Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1), one_pow]
    exact_mod_cast Fintype.one_lt_card (α := K)
  have ht := (((((tendsto_const_nhds (x := (7 : ℝ))).add (h₄ 4 0 rfl)).add
    (h₄ 0 4 rfl)).sub (h₄ 2 2 rfl)).add
    (((h₂ 2 0 (.inl rfl)).add (h₂ 0 2 (.inl rfl))).const_mul 4)).add
    ((((h₂ 3 0 (by decide)).add (h₂ 0 3 (by decide))).sub
      ((hm.add hm).const_mul 2)).const_mul (2 * s))
  simp only [null_expand s hs, map_add, map_sub, map_smul, smul_eq_mul, tower_one, mul_one,
    tower_symm ι hq 1 2]
  rcases hs with rfl | rfl <;> norm_num [left_zero, right_zero] at ht ⊢ <;> exact ht

/-- The positive root of the quadratic governing the two asymmetric atoms. -/
def cubicLawRoot : ℝ := (-1 + Real.sqrt 5) / 2
/-- The other root of the same quadratic. -/
def cubicLawConjugate : ℝ := -1 - cubicLawRoot

private lemma root_sq : cubicLawRoot ^ 2 = 1 - cubicLawRoot := by
  unfold cubicLawRoot
  linarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

private lemma null_points {x y : ℝ} (h : nullSum 1 x y = 0) :
    x = 0 ∧ y = 0 ∨ x = 2 ∧ y = 2 ∨ x = cubicLawRoot ∧ y = cubicLawConjugate ∨
      x = cubicLawConjugate ∧ y = cubicLawRoot := by
  unfold nullSum at h
  simp only [one_mul] at h
  have h₁ : x * y - (x + y) = 0 := by
    nlinarith only [h, sq_nonneg (x ^ 2 - y ^ 2 + (x - y))]
  have h₂ : (x - y) * (x + y + 1) = 0 := by
    nlinarith only [h, sq_nonneg (x * y - (x + y)),
      sq_nonneg (x ^ 2 - y ^ 2 + (x - y))]
  rcases mul_eq_zero.mp h₂ with he | he
  · obtain rfl := sub_eq_zero.mp he
    have hh : x * (x - 2) = 0 := by linarith
    rcases mul_eq_zero.mp hh with h₀ | h₀
    · exact .inl ⟨h₀, h₀⟩
    exact .inr (.inl ⟨sub_eq_zero.mp h₀, sub_eq_zero.mp h₀⟩)
  have hh : (x - cubicLawRoot) * (x - cubicLawConjugate) = 0 := by
    unfold cubicLawConjugate
    linear_combination x * he - h₁ - root_sq - he
  right
  right
  unfold cubicLawConjugate at *
  rcases mul_eq_zero.mp hh with h₀ | h₀
  · exact .inl ⟨sub_eq_zero.mp h₀, by linarith⟩
  exact .inr ⟨sub_eq_zero.mp h₀, by linarith⟩

/-- The four-atom law forced by saturation of the mixed cubic with sign `s`.
The two unequal coordinates before scaling are the roots of `t² + t - 1`. -/
def cubicLaw (s : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  f 0 0 / 2 + f (2 * s) (2 * s) / 10 + f (s * cubicLawRoot) (s * cubicLawConjugate) / 5 +
    f (s * cubicLawConjugate) (s * cubicLawRoot) / 5

/-- The six-dimensional Gram form for the tests 1, x, y, x²−1, xy, y²−1
has rank four. Each of the last three diagonal entries is two, and every
pair among the last three tests has inner product one. This factorization
also checks the consistency of the signs in degrees three and four. -/
theorem cubicLaw_gram {s : ℝ} (hs : s = 1 ∨ s = -1) (a b c d e f : ℝ) :
    cubicLaw s (fun x y ↦ (a + b * x + c * y + d * (x ^ 2 - 1) + e * (x * y) +
      f * (y ^ 2 - 1)) ^ 2) =
      a ^ 2 + (b + s * (e + f)) ^ 2 + (c + s * (d + e)) ^ 2 + (d + f) ^ 2 := by
  have ht : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hr : cubicLawConjugate ^ 2 = 1 - cubicLawConjugate := by
    unfold cubicLawConjugate
    linarith only [root_sq]
  have hp : cubicLawRoot * cubicLawConjugate = -1 := by
    unfold cubicLawConjugate
    linarith only [root_sq]
  dsimp only [cubicLaw]
  rw [mul_pow, mul_pow, mul_pow, ht, mul_mul_mul_comm s cubicLawRoot,
    mul_mul_mul_comm s cubicLawConjugate, ← sq s, ht, hp,
    mul_comm cubicLawConjugate, hp, root_sq, hr]
  unfold cubicLawConjugate
  rcases hs with rfl | rfl <;> ring_nf <;> rw [root_sq] <;> ring

/-- Positivity persists for arbitrary polynomial degrees and in fact
for all real tests on the support. -/
theorem cubicLaw_sq_nonneg (s : ℝ) (f : ℝ → ℝ → ℝ) :
    0 ≤ cubicLaw s (fun x y ↦ f x y ^ 2) := by
  unfold cubicLaw
  positivity

private def interpolate (s : ℝ) (f : Test) : Test :=
  let c := cubicLaw s f
  let u := f (2 * s) (2 * s)
  let v := f (s * cubicLawRoot) (s * cubicLawConjugate)
  let w := f (s * cubicLawConjugate) (s * cubicLawRoot)
  c • (1 : Test) + (s * (u + cubicLawRoot * v + cubicLawConjugate * w) / 5) • leftU 1 +
    (s * (u + cubicLawConjugate * v + cubicLawRoot * w) / 5 - s * (c - f 0 0)) • rightU 1 +
    (c - f 0 0) • leftU 2

private lemma interp_at (s : ℝ) (hs : s = 1 ∨ s = -1) (f : Test)
    {x y : ℝ} (h : nullSum s x y = 0) : interpolate s f x y = f x y := by
  have he : nullSum 1 (s * x) (s * y) = 0 := by
    unfold nullSum at h ⊢
    rcases hs with rfl | rfl <;> linarith only [h]
  have inv (x y : ℝ) (h : s * x = y) : x = s * y := by
    rcases hs with rfl | rfl <;> linarith
  have e₁ (x : ℝ) : chebUHalf 1 x = x := by norm_num [chebUHalf]; ring
  have e₂ (x : ℝ) : chebUHalf 2 x = x ^ 2 - 1 := by
    norm_num [chebUHalf, Polynomial.Chebyshev.U_two]
    ring
  have ht : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  rcases null_points he with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
    rw [inv x _ hx, inv y _ hy] <;>
    simp only [interpolate, cubicLaw, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply,
      leftU, rightU, e₁, e₂, mul_zero, mul_comm s 2, mul_pow, ht, cubicLawConjugate] <;>
    ring_nf <;> simp only [root_sq, ht] <;> ring

private lemma null_majorant (s : ℝ) (f : Test)
    (hf : Continuous (fun p : ℝ × ℝ ↦ f p.1 p.2))
    (hz : ∀ x y, nullSum s x y = 0 → f x y = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ x y : ℝ, |x| ≤ 2 → |y| ≤ 2 → |f x y| ≤ ε + C * nullSum s x y := by
  let I := Set.Icc (-2 : ℝ) 2
  let B := I ×ˢ I
  have hB : IsCompact B := isCompact_Icc.prod isCompact_Icc
  let region := B ∩ {p | ε ≤ |f p.1 p.2|}
  have hA : IsCompact region := hB.inter_right (isClosed_le continuous_const hf.abs)
  have hh (x y : ℝ) : 0 ≤ nullSum s x y := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hp (p : ℝ × ℝ) (h : p ∈ region) : nullSum s p.1 p.2 ≠ 0 := by
    intro he
    have h' := h.2
    change ε ≤ |f p.1 p.2| at h'
    rw [hz _ _ he, abs_zero] at h'
    exact hε.not_ge h'
  let g (p : ℝ × ℝ) := |f p.1 p.2| / nullSum s p.1 p.2
  have hg : ContinuousOn g region := hf.abs.continuousOn.div
    (by unfold nullSum; fun_prop) hp
  obtain ⟨c, hc⟩ := (hA.image_of_continuousOn hg).bddAbove
  refine ⟨max c 0, fun x y hx hy ↦ ?_⟩
  rcases le_total ε |f x y| with h | h
  · have ha : (x, y) ∈ region := ⟨⟨abs_le.mp hx, abs_le.mp hy⟩, h⟩
    have hl := (div_le_iff₀ ((hh x y).lt_of_ne (hp _ ha).symm)).mp
      (show |f x y| / nullSum s x y ≤ max c 0 from
        (hc (Set.mem_image_of_mem g ha)).trans (le_max_left _ _))
    exact hl.trans (le_add_of_nonneg_left hε.le)
  exact h.trans (le_add_of_nonneg_right (mul_nonneg (le_max_right _ _) (hh x y)))

private def weighted [DecidableEq K] (hq : q % 4 = 1) (d : ℕ) : Test →ₗ[ℝ] ℝ := by
  classical
  let _ := Fintype.ofFinite (MulChar K ℂ)
  let x (η : MulChar K ℂ) := (mellinSignedSum K hq η).re
  let z (η : MulChar K ℂ) := (jacobiPhase K hq η ^ d).re
  exact
    { toFun := fun f ↦ (Fintype.card (MulChar K ℂ) : ℝ)⁻¹ * ∑ η, f (x η) (x (η * χ)) * z η
      map_add' := by intros; simp [Finset.sum_add_distrib, mul_add, add_mul]
      map_smul' := by intros; simp [mul_assoc, ← Finset.mul_sum, mul_left_comm] }

private def phaseTower (hq : q % 4 = 1) (d i : ℕ) : Test →ₗ[ℝ] ℝ :=
  if hi : i = 0 then weighted (K := L 1) (extension_card hq one_ne_zero) d
  else weighted (K := L i) (extension_card hq hi) d

omit [Fact (ringChar K ≠ 2)] in
private lemma weighted_bound [DecidableEq K] (hq : q % 4 = 1) (d : ℕ) (f g : Test)
    (h : ∀ x y : ℝ, |x| ≤ 2 → |y| ≤ 2 → |f x y| ≤ g x y) :
    |weighted hq d f| ≤ average hq g := by
  classical
  let _ := Fintype.ofFinite (MulChar K ℂ)
  have hx (η : MulChar K ℂ) : |(mellinSignedSum K hq η).re| ≤ 2 :=
    (Complex.abs_re_le_norm _).trans (norm_mellinSignedSum_le_two hq η)
  simp only [weighted, average, LinearMap.coe_mk, AddHom.coe_mk]
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (Fintype.card (MulChar K ℂ) : ℝ)⁻¹)]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun η _ ↦ ?_)) (by positivity)
  rw [abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (h _ _ (hx _) (hx _))
  exact (Complex.abs_re_le_norm _).trans (by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (norm_jacobiPhase_le_one hq η))

omit [Fact (ringChar K ≠ 2)] in
private lemma phaseTower_eq (hq : q % 4 = 1) (m n d : ℕ) {i : ℕ} (hi : i ≠ 0)
    [Fact (ringChar (L i) ≠ 2)] :
    (phaseTower hq d i (leftU m * rightU n) : ℂ) =
      sumTrace ι (marginalTerms (L i) ι m n d) 1 := by
  classical
  let _ := Fintype.ofFinite (MulChar (L i) ℂ)
  rw [phaseTower, dite_eq_right hi]
  simp only [weighted, LinearMap.coe_mk, AddHom.coe_mk, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_natCast]
  apply (inv_mul_eq_iff_eq_mul₀ (by positivity : (Fintype.card (MulChar (L i) ℂ) : ℂ) ≠ 0)).mpr
  exact real_test_average ι (extension_card hq hi) m n d

private lemma phaseTower_abs (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) {i : ℕ} (hi : i ≠ 0) :
    |phaseTower hq j.natAbs i (leftU m * rightU n)| =
      ‖ι (combinationPowerTrace (marginalTerms K ι m n j) i)‖ := by
  have he := extension_card hq hi
  have : Fact (ringChar (L i) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four he⟩
  rw [← Real.norm_eq_abs, ← Complex.norm_real, phaseTower_eq ι hq m n _ hi,
    norm_extension ι _ _ _ hi, Int.natCast_natAbs]
  rcases le_total 0 j with hj | hj
  · rw [abs_of_nonneg hj]
  rw [abs_of_nonpos hj, sumTrace_marginalTerms_neg ι he]

include ι in
private lemma phaseTower_low (hq : q % 4 = 1) (d m n : ℕ) (hm : m + n ≤ 2)
    (hne : m ≠ 0 ∨ n ≠ 0 ∨ d ≠ 0) :
    Tendsto (fun i ↦ phaseTower hq d i (leftU m * rightU n)) atTop (𝓝 0) := by
  have ht := low_decay ι hq m n (d : ℤ) hm (by omega)
  rw [tendsto_zero_iff_norm_tendsto_zero] at ht ⊢
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with i hi
  rw [← phaseTower_abs ι hq _ _ _ hi.ne', Real.norm_eq_abs, Int.natAbs_natCast]

private lemma interp_limit (hq : q % 4 = 1) (hi : cubicIndex K ι ≠ 0)
    {l : Filter ℕ} (hl : l ≤ atTop) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hm : Tendsto (fun i ↦ tower hq i (leftU 2 * rightU 1)) l (𝓝 s))
    (d : ℕ) (f : Test) (hf : Continuous (fun p : ℝ × ℝ ↦ f p.1 p.2)) :
    Tendsto (fun i ↦ phaseTower hq d i f) l
      (𝓝 (if d = 0 then cubicLaw s f else 0)) := by
  have h₀ : Tendsto (fun i ↦ phaseTower hq d i 1) atTop (𝓝 (if d = 0 then 1 else 0)) := by
    by_cases h : d = 0
    · subst d
      simp only [↓reduceIte]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with i hi
      rw [phaseTower, dite_eq_right hi.ne']
      simp [weighted]
    simpa [left_zero, right_zero, h] using phaseTower_low ι hq d 0 0 (by decide) (by omega)
  have hx := phaseTower_low ι hq d 1 0 (by decide) (by omega)
  have hy := phaseTower_low ι hq d 0 1 (by decide) (by omega)
  have hx₂ := phaseTower_low ι hq d 2 0 (by decide) (by omega)
  simp only [left_zero, right_zero, one_mul, mul_one] at hx hy hx₂
  have hF : Tendsto (fun i ↦ phaseTower hq d i (interpolate s f)) l
      (𝓝 (if d = 0 then cubicLaw s f else 0)) := by
    unfold interpolate
    dsimp only
    simp only [map_add, map_smul, smul_eq_mul]
    apply Tendsto.mono_left _ hl
    convert (((h₀.const_mul _).add (hx.const_mul _)).add (hy.const_mul _)).add
      (hx₂.const_mul _) using 2
    split <;> ring
  have hg : Continuous (fun p : ℝ × ℝ ↦ (f - interpolate s f) p.1 p.2) := by
    simp only [Pi.sub_apply, interpolate, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply,
      leftU, rightU, chebUHalf]
    exact hf.sub (by fun_prop)
  have herr : Tendsto (fun i ↦ phaseTower hq d i (f - interpolate s f)) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨C, hC⟩ := null_majorant s _ hg (fun x y h ↦ by
      rw [Pi.sub_apply, Pi.sub_apply, interp_at s hs f h, sub_self]) (half_pos hε)
    have ht := (null_limit ι hq hi hl hs hm).const_mul C
    rw [mul_zero] at ht
    filter_upwards [ht.eventually_lt_const (half_pos hε)] with i h
    rw [Real.dist_eq, sub_zero]
    have hb : |phaseTower hq d i (f - interpolate s f)| ≤
        tower hq i ((ε / 2) • (1 : Test) + C • nullSum s) := by
      unfold tower phaseTower
      split <;> apply weighted_bound <;> simpa only [Pi.add_apply, Pi.smul_apply, Pi.one_apply,
        smul_eq_mul, mul_one] using hC
    rw [map_add, map_smul, map_smul, tower_one, smul_eq_mul, smul_eq_mul, mul_one] at hb
    linarith only [hb, h]
  simpa only [map_sub, sub_add_cancel, zero_add] using herr.add hF

private lemma split_sign (u : ℕ → ℝ) (hu : Tendsto (fun i ↦ |u i|) atTop (𝓝 1))
    {v : ℕ → ℝ} {a : ℝ} (h : ∀ l : Filter ℕ, l ≤ atTop → ∀ s : ℝ, s = 1 ∨ s = -1 →
      Tendsto u l (𝓝 s) → Tendsto v l (𝓝 a)) : Tendsto v atTop (𝓝 a) := by
  let P := {i | 0 ≤ u i}
  have e : (atTop ⊓ principal P) ⊔ (atTop ⊓ principal Pᶜ) = atTop := by
    rw [← inf_sup_left, sup_principal, Set.union_compl_self, principal_univ, inf_top_eq]
  rw [← e]
  refine Tendsto.sup (h _ inf_le_left 1 (.inl rfl) ?_) (h _ inf_le_left (-1) (.inr rfl) ?_)
  · refine (hu.mono_left inf_le_left).congr' ?_
    exact (eventually_mem_set.mpr (show P ∈ atTop ⊓ principal P from
      mem_inf_of_right (mem_principal_self P))).mono fun _ h ↦ abs_of_nonneg h
  refine (hu.neg.mono_left inf_le_left).congr' ?_
  filter_upwards [show Pᶜ ∈ atTop ⊓ principal Pᶜ from mem_inf_of_right (mem_principal_self _)]
    with i hi
  rw [abs_of_neg (lt_of_not_ge (show ¬ 0 ≤ u i from hi)), neg_neg]

private lemma abs_mixed_tendsto (hq : q % 4 = 1) (hi : cubicIndex K ι ≠ 0) :
    Tendsto (fun i ↦ |tower hq i (leftU 2 * rightU 1)|) atTop (𝓝 1) := by
  rcases cubic_zero_norm_dichotomy ι hq 2 1 rfl with h | h
  · exact (hi ((cubicIndex_eq_mixed ι hq).trans (zero_at_signs _ h))).elim
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with i h
  rw [tower_abs ι hq _ _ h.ne']

/-- If the mixed cubic survives, every nonzero phase decays in every
bidegree. The four atoms are distinguished by tests of degree at most two. -/
theorem marginalSpectrum_lt_one_of_cubicIndex_ne_zero (hq : q % 4 = 1)
    (hi : cubicIndex K ι ≠ 0) (m n : ℕ) (j : ℤ) (hj : j ≠ 0) :
    ∀ z ∈ (S m n j).support, ‖z‖ < 1 := by
  have ht : Tendsto (fun i ↦ phaseTower hq j.natAbs i (leftU m * rightU n)) atTop (𝓝 0) := by
    refine split_sign _ (abs_mixed_tendsto ι hq hi) ?_
    intro l hl s hs hm
    have hf : Continuous (fun p : ℝ × ℝ ↦ (leftU m * rightU n) p.1 p.2) :=
      ((continuous_chebUHalf m).comp continuous_fst).mul
        ((continuous_chebUHalf n).comp continuous_snd)
    simpa [hj] using interp_limit ι hq hi hl hs hm j.natAbs _ hf
  intro z hz
  refine (marginalSpectrum_support ι hq m n j hz).2.lt_of_ne fun he ↦
    no_unit ι hq m n j ?_ ⟨z, hz, he⟩
  filter_upwards [ht.abs.eventually_le_const (by norm_num : |(0 : ℝ)| < 99 / 100),
    eventually_gt_atTop 0] with i h hi
  rw [← phaseTower_abs ι hq _ _ _ hi.ne']
  exact h

private lemma cheb_neg (m : ℕ) (x : ℝ) :
    chebUHalf m (-x) = (-1 : ℝ) ^ m * chebUHalf m x := by
  rw [chebUHalf, neg_div, Polynomial.Chebyshev.U_eval_neg, chebUHalf,
    Int.cast_negOnePow_natCast]

private lemma law_neg (m n : ℕ) :
    cubicLaw (-1) (leftU m * rightU n) =
      (-1 : ℝ) ^ (m + n) * cubicLaw 1 (leftU m * rightU n) := by
  let f := leftU m * rightU n
  have h (x y : ℝ) : f (-x) (-y) = (-1 : ℝ) ^ (m + n) * f x y := by
    simp only [f, leftU, rightU, Pi.mul_apply, cheb_neg, pow_add]
    ring
  have h₀ := h 0 0
  rw [neg_zero] at h₀
  have he : cubicLaw (-1) f = (-1 : ℝ) ^ (m + n) * cubicLaw 1 f := by
    simp only [cubicLaw, mul_neg_one, neg_one_mul, mul_one, one_mul, h]
    linear_combination h₀ / 2
  exact he

private lemma law_sign (m n : ℕ) :
    |cubicLaw (-1) (leftU m * rightU n)| = |cubicLaw 1 (leftU m * rightU n)| := by
  rw [law_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- The absolute limit in every bidegree at zero phase if the cubic index
survives. The law also gives a positive semidefinite moment matrix of every
order, so extending just the positivity tests cannot refute it. -/
theorem norm_tendsto_cubicLaw (hq : q % 4 = 1) (hi : cubicIndex K ι ≠ 0) (m n : ℕ) :
    Tendsto (fun i ↦ ‖A m n i‖) atTop
      (𝓝 |cubicLaw 1 (fun x y ↦ chebUHalf m x * chebUHalf n y)|) := by
  have ht : Tendsto (fun i ↦ |phaseTower hq 0 i (leftU m * rightU n)|) atTop
      (𝓝 |cubicLaw 1 (leftU m * rightU n)|) := by
    refine split_sign _ (abs_mixed_tendsto ι hq hi) ?_
    intro l hl s hs hm
    have hf : Continuous (fun p : ℝ × ℝ ↦ (leftU m * rightU n) p.1 p.2) :=
      ((continuous_chebUHalf m).comp continuous_fst).mul
        ((continuous_chebUHalf n).comp continuous_snd)
    have hh := (interp_limit ι hq hi hl hs hm 0 _ hf).abs
    rcases hs with rfl | rfl <;> simpa only [ite_true, law_sign] using hh
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with i hi
  exact phaseTower_abs ι hq m n 0 hi.ne'

/-- Every mismatch in the total squared multiplicity on the circle rules
out the mixed cubic. The formula is valid also when the predicted mass is zero. -/
theorem unit_mass_of_cubicIndex_ne_zero (hq : q % 4 = 1) (hi : cubicIndex K ι ≠ 0)
    (m n : ℕ) :
    (∑ z ∈ (S m n 0).support with ‖z‖ = 1, ((S m n 0) z : ℝ) ^ 2) =
      cubicLaw 1 (fun x y ↦ chebUHalf m x * chebUHalf n y) ^ 2 := by
  have h := ((norm_tendsto_cubicLaw ι hq hi m n).pow 2).cesaro
  rw [sq_abs] at h
  exact tendsto_nhds_unique (marginalSpectrum_mean_square ι hq m n 0) h

/-- In particular, a nonzero cubic index forces *decay* at degree six on
the axes, in contrast with the forced unit root at degree four. -/
theorem marginalSpectrum_six_of_cubicIndex_ne_zero (hq : q % 4 = 1)
    (hi : cubicIndex K ι ≠ 0) (j : ℤ) : ∀ z ∈ (S 6 0 j).support, ‖z‖ < 1 := by
  by_cases hj : j = 0
  · subst j
    have h := norm_tendsto_cubicLaw ι hq hi 6 0
    have hu (x : ℝ) : chebUHalf 6 x = x ^ 6 - 5 * x ^ 4 + 6 * x ^ 2 - 1 := by
      change uVal 6 x = _
      rw [u_step 4, u_step 3, u_step 2, u_step 1, u_step 0]
      norm_num [uVal]
      ring
    have he : cubicLaw 1 (fun x y ↦ chebUHalf 6 x * chebUHalf 0 y) = 0 := by
      have hz (y : ℝ) : chebUHalf 0 y = 1 := by simp [chebUHalf]
      simp only [cubicLaw, hu, hz, cubicLawConjugate]
      linear_combination (2 * cubicLawRoot ^ 4 + 4 * cubicLawRoot ^ 3 +
        3 * cubicLawRoot ^ 2 + cubicLawRoot - 1) / 5 * root_sq
    rw [he, abs_zero] at h
    intro z hz
    exact (marginalSpectrum_support ι hq 6 0 0 hz).2.lt_of_ne fun h' ↦
      no_unit ι hq 6 0 0 (h.eventually_le_const (by norm_num)) ⟨z, hz, h'⟩
  exact marginalSpectrum_lt_one_of_cubicIndex_ne_zero ι hq hi _ _ _ hj

/-! ## Recovering the signed coefficient at each frequency -/

private lemma unit_coefficient (hq : q % 4 = 1) (m n : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N,
      (momentSeq K ι m n 0 i * (z⁻¹) ^ i).re) atTop (𝓝 ((S m n 0) z : ℝ)) := by
  classical
  let c := S m n 0
  have hz₀ := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero : ‖z‖ ≠ 0)
  have ht := tendsto_finsetSum c.support fun w hw ↦
    mean_geometric (c w : ℂ) (w * z⁻¹) (by
      rw [norm_mul, norm_inv, hz, inv_one, mul_one]
      exact (marginalSpectrum_support ι hq m n 0 hw).2)
  have he : (∑ w ∈ c.support, if w * z⁻¹ = 1 then (c w : ℂ).re else 0) = (c z : ℝ) := by
    simp only [← div_eq_mul_inv, div_eq_one_iff_eq hz₀]
    by_cases h : z ∈ c.support
    · simp [h]
    simp [h, Finsupp.notMem_support_iff.mp h]
  rw [he] at ht
  refine ht.congr fun N ↦ ?_
  simp only [momentSeq, marginalSpectrum_powers, Finset.sum_mul, Complex.re_sum,
    mul_pow, ← mul_assoc, ← Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma zero_phase_ext (hq : q % 4 = 1) (m n : ℕ) {i : ℕ} (hi : i ≠ 0) :
    momentSeq K ι m n 0 i =
      -((-1 : ℂ) ^ (m + n)) ^ i * (tower hq i (leftU m * rightU n) : ℂ) := by
  have he := extension_card hq hi
  have : Fact (ringChar (L i) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four he⟩
  rw [tower, dite_eq_right hi, avg_eq ι, moment_ext ι hi, ← pow_mul, mul_comm (i + 1),
    pow_mul, pow_succ _ i, Int.natAbs_zero, Nat.add_zero, pow_succ]
  have h : ((-1 : ℂ) ^ (m + n)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  linear_combination -((-1 : ℂ) ^ (m + n)) ^ i * sumTrace ι
    (marginalTerms (L i) ι m n 0) 1 * h

private lemma coefficient_compare (hq : q % 4 = 1) (m n a b : ℕ) (C : ℝ)
    (hp : (-1 : ℂ) ^ (m + n) = (-1 : ℂ) ^ (a + b))
    (h : Tendsto (fun i ↦ tower hq i (leftU m * rightU n) - C * tower hq i (leftU a * rightU b))
      atTop (𝓝 0)) {z : ℂ} (hz : ‖z‖ = 1) :
    ((S m n 0) z : ℝ) = C * ((S a b 0) z : ℝ) := by
  have ht : Tendsto (fun i ↦ (momentSeq K ι m n 0 i * (z⁻¹) ^ i).re -
      C * (momentSeq K ι a b 0 i * (z⁻¹) ^ i).re) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.mp h)
    filter_upwards [eventually_gt_atTop 0] with i hi
    rw [zero_phase_ext ι hq m n hi.ne', zero_phase_ext ι hq a b hi.ne', hp, Real.norm_eq_abs,
      ← Complex.re_ofReal_mul, ← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans_eq ?_
    rw [← mul_assoc (C : ℂ), mul_left_comm (C : ℂ), ← sub_mul, ← mul_sub, norm_mul, norm_mul,
      norm_neg, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_pow, one_mul, norm_pow,
      norm_inv, hz, inv_one, one_pow, mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      Complex.norm_real]
  have he := (unit_coefficient ι hq m n hz).sub ((unit_coefficient ι hq a b hz).const_mul C)
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique he ?_
  simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub, mul_left_comm C] using ht.cesaro

/-- The full peripheral spectrum in all degrees under a surviving cubic.
Even degrees have only the frequency +1. Odd degrees are proportional
to the same signed frequency as the mixed cubic. The proportionality
constant in each case is the corresponding four-point integral. -/
theorem unit_coefficient_of_cubicIndex_ne_zero (hq : q % 4 = 1) (hi : cubicIndex K ι ≠ 0)
    (m n : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ((S m n 0) z : ℝ) = cubicLaw 1 (fun x y ↦ chebUHalf m x * chebUHalf n y) *
      (if Even (m + n) then (if z = 1 then -1 else 0) else ((S 2 1 0) z : ℝ)) := by
  classical
  let f := leftU m * rightU n
  have hf : Continuous (fun p : ℝ × ℝ ↦ f p.1 p.2) :=
    ((continuous_chebUHalf m).comp continuous_fst).mul
      ((continuous_chebUHalf n).comp continuous_snd)
  have hlim {l : Filter ℕ} (hl : l ≤ atTop) {s : ℝ} (hs : s = 1 ∨ s = -1)
      (hm : Tendsto (fun i ↦ tower hq i (leftU 2 * rightU 1)) l (𝓝 s)) :
      Tendsto (fun i ↦ tower hq i f) l (𝓝 (cubicLaw s f)) := by
    have ht := interp_limit ι hq hi hl hs hm 0 f hf
    rw [ite_eq_left rfl] at ht
    refine ht.congr fun i ↦ ?_
    unfold phaseTower tower
    split <;> simp [weighted, average]
  by_cases hp : Even (m + n)
  · have h₀ : ((S 0 0 0) z : ℝ) = if z = 1 then -1 else 0 := by
      have ht := unit_coefficient ι hq 0 0 hz
      have hh := mean_geometric (-1) z⁻¹ (by rw [norm_inv, hz, inv_one])
      rw [moment_empty ι hq] at ht
      simp only [Pi.smul_apply, smul_eq_mul, one_pow, mul_one] at ht
      simpa using tendsto_nhds_unique ht hh
    rw [ite_eq_left hp, ← h₀]
    refine coefficient_compare ι hq m n 0 0 (cubicLaw 1 f) (by simp [hp.neg_one_pow]) ?_ hz
    refine split_sign _ (abs_mixed_tendsto ι hq hi) ?_
    intro l hl s hs hm
    have he : cubicLaw s f = cubicLaw 1 f := by
      rcases hs with rfl | rfl
      · rfl
      rw [show f = leftU m * rightU n from rfl, law_neg, hp.neg_one_pow, one_mul]
    simpa only [he, left_zero, right_zero, mul_one, tower_one, sub_self] using
      (hlim hl hs hm).sub_const (cubicLaw 1 f)
  rw [ite_eq_right hp]
  have ho := Nat.not_even_iff_odd.mp hp
  refine coefficient_compare ι hq m n 2 1 (cubicLaw 1 f) (by norm_num [ho.neg_one_pow]) ?_ hz
  refine split_sign _ (abs_mixed_tendsto ι hq hi) ?_
  intro l hl s hs hm
  have he : cubicLaw s f = cubicLaw 1 f * s := by
    rcases hs with rfl | rfl
    · rw [mul_one]
    rw [show f = leftU m * rightU n from rfl, law_neg, ho.neg_one_pow, mul_comm]
  simpa only [he, sub_self] using (hlim hl hs hm).sub (hm.const_mul (cubicLaw 1 f))

/-! ## The mixed cubic after subtracting its two possible frequencies -/

private lemma split_cubic_sum (hq : q % 4 = 1) {V : Type} [AddCommMonoid V] (f : ℂ → V)
    (hf : ∀ z, (S 2 1 0) z = 0 → f z = 0) :
    ∑ z ∈ (S 2 1 0).support, f z =
      (∑ z ∈ (S 2 1 0).support with ‖z‖ < 1, f z) + (f 1 + f (-1)) := by
  classical
  let c := S 2 1 0
  let s := c.support.filter (fun z ↦ ¬ ‖z‖ < 1)
  have hs : s ⊆ {1, -1} := by
    intro z hz
    obtain ⟨hz, hu⟩ := Finset.mem_filter.mp hz
    have he := ((marginalSpectrum_support ι hq 2 1 0 hz).2).eq_of_not_lt hu
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      (cubic_zero_unit_spectrum ι hq 2 1 rfl hz he).1
  rw [← Finset.sum_filter_add_sum_filter_not c.support (fun z ↦ ‖z‖ < 1) f]
  congr 1
  rw [Finset.sum_subset hs]
  · rw [Finset.sum_insert (by norm_num), Finset.sum_singleton]
  intro z hz hn
  apply hf
  apply Finsupp.notMem_support_iff.mp
  intro hm
  refine hn (Finset.mem_filter.mpr ⟨hm, ?_⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl <;> simp

/-- The zero-phase mixed cubic is within an explicit radius of a signed
integer. This estimate needs no unit-root exclusion. Its only loss beyond
signed rank comes from the interior spectrum of the ordered pair (2,1). -/
theorem norm_mixed_cubic_centered_le (hq : q % 4 = 1) (m n : ℕ)
    (hd : m + n = 3) (hm : min m n = 1) :
    ‖sumTrace ι (marginalTerms K ι m n 0) 1 - (((S 2 1 0) 1 - (S 2 1 0) (-1) : ℤ) : ℂ)‖ ≤
      (16 - (cubicIndex K ι : ℝ) + interiorExcess q (S 2 1 0)) / Real.sqrt q := by
  have he : sumTrace ι (marginalTerms K ι m n 0) 1 =
      sumTrace ι (marginalTerms K ι 2 1 0) 1 := by
    rcases (by omega : m = 2 ∧ n = 1 ∨ m = 1 ∧ n = 2) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    exact sumTrace_marginalTerms_comm ι hq 1 2 0
  let c := S 2 1 0
  have hp := marginalSpectrum_powers ι (K := K) 2 1 0 1
  rw [map_combinationPowerTrace, split_cubic_sum ι hq _ (by intro z hz; simp [hz])] at hp
  have hs : (∑ z ∈ c.support with ‖z‖ < 1, (c z : ℝ)) = 16 - (cubicIndex K ι : ℝ) := by
    have hh := marginalSpectrum_mass ι (K := K) 2 1 0
    rw [split_cubic_sum ι hq _ (by intro z hz; exact hz), ← cubicIndex_eq_mixed ι hq] at hh
    norm_num [rankBound, Nat.choose] at hh
    exact_mod_cast eq_sub_of_add_eq hh
  have hh : sumTrace ι (marginalTerms K ι 2 1 0) 1 - ((c 1 - c (-1) : ℤ) : ℂ) =
      ∑ z ∈ c.support with ‖z‖ < 1, (c z : ℂ) * z := by
    norm_num at hp
    unfold c
    push_cast
    linear_combination hp
  rw [he, hh, le_div_iff₀' (by positivity), ← hs, interiorExcess, ← Finset.sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.sqrt_nonneg _)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  rw [norm_mul, Complex.norm_intCast, mul_comm |(c z : ℝ)|, ← mul_assoc]
  exact sub_le_iff_le_add'.mp (le_max_right _ _)

/-- Removing the ordering restriction on the cubic criterion gives all
four bidegrees and all phases from the same index. -/
theorem marginalSpectrum_lt_one_of_cubic (hq : q % 4 = 1) (hi : cubicIndex K ι = 0)
    (m n : ℕ) (hd : m + n = 3) (j : ℤ) : ∀ z ∈ (S m n j).support, ‖z‖ < 1 := by
  have hs := (cubicIndex_spec ι hq).2.mp hi
  rcases le_total n m with h | h
  · exact hs m n hd h j
  exact spectrum_swap ι hq n m j (hs n m (by omega) h j)

/-- The fifth axis alone suffices to test the cubic obstruction. Only
the sum of the multiplicities at the two signs is needed. -/
theorem cubicIndex_eq_zero_of_fifth (hq : q % 4 = 1)
    (h : (S 5 0 0) 1 + (S 5 0 0) (-1) = 0) : cubicIndex K ι = 0 := by
  by_contra hi
  have hu (x : ℝ) : chebUHalf 5 x = x ^ 5 - 4 * x ^ 3 + 3 * x := by
    change uVal 5 x = _
    rw [u_step 3, u_step 2, u_step 1, u_step 0]
    norm_num [uVal]
    ring
  have he : cubicLaw 1 (fun x y ↦ chebUHalf 5 x * chebUHalf 0 y) = 1 := by
    have hz (y : ℝ) : chebUHalf 0 y = 1 := by simp [chebUHalf]
    simp only [cubicLaw, hu, hz, cubicLawConjugate]
    linear_combination (-cubicLawRoot ^ 2 - cubicLawRoot + 2 / 5) * root_sq
  have hs (z : ℂ) (hz : ‖z‖ = 1) : (S 5 0 0) z = (S 2 1 0) z := by
    have ht := unit_coefficient_of_cubicIndex_ne_zero ι hq hi 5 0 hz
    rw [he, one_mul, ite_eq_right (by decide)] at ht
    exact_mod_cast ht
  rw [hs 1 norm_one, hs (-1) (by simp), ← cubicIndex_eq_mixed ι hq] at h
  exact hi h

/-- A scalar error estimate for both mixed orders. For a bounded interior
loss it separates the two alternatives for the norm, near zero and near one. -/
theorem norm_mixed_cubic_index_le (hq : q % 4 = 1) (m n : ℕ)
    (hd : m + n = 3) (hm : min m n = 1) :
    |‖sumTrace ι (marginalTerms K ι m n 0) 1‖ - abs (cubicIndex K ι : ℝ)| ≤
      (17 + rawLoss K ι 2 1 0) / Real.sqrt q := by
  let c := S 2 1 0
  have h : ‖((c 1 - c (-1) : ℤ) : ℂ)‖ = |(cubicIndex K ι : ℝ)| := by
    rw [Complex.norm_intCast, cubicIndex_eq_mixed ι hq]
    by_cases h₁ : c 1 = 0
    · simp [← show c = S 2 1 0 from rfl, h₁]
    have h₂ : c (-1) = 0 := by
      apply Finsupp.notMem_support_iff.mp
      intro h₂
      have ha := (cubic_zero_unit_spectrum ι hq 2 1 rfl
        (Finsupp.mem_support_iff.mpr h₁) norm_one).2.2 (-1) h₂ (by norm_num)
      simp at ha
    simp [← show c = S 2 1 0 from rfl, h₂]
  rw [← h]
  refine (abs_norm_sub_norm_le _ _).trans ((norm_mixed_cubic_centered_le ι hq m n hd hm).trans
    (div_le_div_of_nonneg_right ?_ (by positivity)))
  have hi : |(cubicIndex K ι : ℝ)| ≤ 1 := by exact_mod_cast (cubicIndex_spec ι hq).1
  have ht := interiorExcess_cubic_le ι hq 2 1 0 rfl (by decide)
  norm_num at ht
  linarith only [(abs_le.mp hi).1, ht]

/-- In the small-loss range, a single base-field comparison decides
whether the entire cubic band has open-disk spectrum. -/
theorem cubicIndex_eq_zero_iff_mixed_lt_half (hq : q % 4 = 1)
    (hs : 2 * (17 + rawLoss K ι 2 1 0) < Real.sqrt q) :
    cubicIndex K ι = 0 ↔ ‖sumTrace ι (marginalTerms K ι 2 1 0) 1‖ < 1 / 2 := by
  have he := abs_lt.mp ((norm_mixed_cubic_index_le ι hq 2 1 rfl rfl).trans_lt
    (show (17 + rawLoss K ι 2 1 0) / Real.sqrt q < 1 / 2 by
      rw [div_lt_iff₀ (by positivity)]
      linarith))
  constructor
  · intro h
    simpa only [h, Int.cast_zero, abs_zero, sub_zero] using he.2
  intro h
  by_contra hi
  have hl : 1 ≤ |(cubicIndex K ι : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  linarith only [he.1, hl, h]

end Paley.Arithmetic.MellinMultConv

namespace Paley.Arithmetic.MellinOpenWord

open AppendixAAdmissible AppendixAMellinStep AppendixAL2 MellinMultConv
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics Paley.FreeProb.Row5DetRuleAndCenterComplete
open NonRetainedDetSheafPush
open scoped Matrix

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
local notation "q" => Fintype.card K
local notation "D₁" => maskMat K false true
local notation "σ" b:max x:max => maskVal K b false x

/-! ## Dilation of paths with arbitrary Mellin insertions -/

/-- Letters whose matrices change under simultaneous dilation of both
indices by at most the quadratic character. -/
def dilationLetter : OpenLetter → Prop
  | .mellin _ _ => True
  | .det .confStep => True
  | .det (.mask _ false) => True
  | _ => False

/-- The parity of the number of conference steps and `d₀` factors. -/
def dilationParity : OpenPath → Bool
  | [] => false
  | .det .confStep :: w | .det (.mask true false) :: w => !dilationParity w
  | _ :: w => dilationParity w

private def scales (M : Matrix Kˣ Kˣ ℝ) (b : Bool) : Prop :=
  ∀ t x y : Kˣ, M (x * t) (y * t) = σ b t * M x y

private lemma sigma_sq (t : Kˣ) : (quadraticChar K t.val : ℝ) ^ 2 = 1 := by
  exact_mod_cast quadraticChar_sq_one t.ne_zero

private lemma sigma_mul (b c : Bool) (t : Kˣ) :
    σ (b ^^ c) t = σ b t * σ c t := by
  cases b <;> cases c <;> simp [maskVal, ← sq, show (quadraticCharFun K t.val : ℝ) ^ 2 = 1 from
    sigma_sq t]

private lemma scales.mul {M N : Matrix Kˣ Kˣ ℝ} {b c : Bool}
    (hM : scales M b) (hN : scales N c) : scales (M * N) (b ^^ c) := by
  intro t x y
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, sigma_mul]
  symm
  refine Fintype.sum_equiv (Equiv.mulRight t) _ _ fun z ↦ ?_
  rw [Equiv.coe_mulRight, hM, hN]
  ring

private lemma scales_one : scales (1 : Matrix Kˣ Kˣ ℝ) false := by
  intro t x y
  simp [maskVal, Matrix.one_apply]

private lemma scales_mask (b : Bool) : scales (maskMat K b false) b := by
  intro t x y
  by_cases h : x = y
  · subst y
    cases b <;> simp [maskMat, maskVal, Units.val_mul, map_mul, mul_comm]
  simp [maskMat, h]

private lemma scales_conf (hq : q % 4 = 1) : scales (confTorusOp K) true := by
  intro t x y
  simp only [AppendixASheaf.confTorusOp_apply hq, Units.val_mul, ← sub_mul, map_mul,
    Int.cast_mul, maskVal, ↓reduceIte, Bool.false_eq_true, mul_one]
  ring

private lemma scales_mellin (hq : q % 4 = 1) (a b : ℕ) : scales (mellinOp K hq a b) false := by
  intro t x y
  rw [mellinOp_eq_convMat_mellinKernel, convMat_apply, convMat_apply,
    show y * t * (x * t)⁻¹ = y * x⁻¹ by group]
  simp [maskVal]

private lemma scales_path (hq : q % 4 = 1) (w : OpenPath) (hw : ∀ a ∈ w, dilationLetter a) :
    scales (evalOpenPath K hq w) (dilationParity w) := by
  induction w with
  | nil => exact scales_one
  | cons s w ih =>
    obtain ⟨hs, hw⟩ := List.forall_mem_cons.mp hw
    specialize ih hw
    cases s with
    | ordinary d => exact False.elim hs
    | mellin a b => simpa [dilationParity, evalOpenPath, evalOpenLetter] using
        (scales_mellin hq a b).mul ih
    | det l =>
      cases l with
      | perm π => exact False.elim hs
      | confStep => simpa [dilationParity, evalOpenPath, evalOpenLetter, evalDetLetter] using
          (scales_conf hq).mul ih
      | mask a b =>
        cases b
        · have hh := (scales_mask a).mul ih
          cases a <;> simpa [dilationParity, evalOpenPath, evalOpenLetter, evalDetLetter] using hh
        exact False.elim hs

private lemma scales.diag {M : Matrix Kˣ Kˣ ℝ} {b : Bool} (hM : scales M b) (t : Kˣ) :
    M t t = σ b t * M 1 1 := by simpa only [one_mul] using hM t 1 1

private lemma diag_bound {M : Matrix Kˣ Kˣ ℝ} {a : ℝ} (h : Quartet.matOpNormLe M a) :
    |M 1 1| ≤ a := by
  simpa using h.abs_dotProduct_mulVec_le (Pi.single 1 1) (Pi.single 1 1)

private lemma abs_trace_d1 (hq : q % 4 = 1) {M : Matrix Kˣ Kˣ ℝ} {a : ℝ} {b : Bool}
    (hM : scales M b) (hop : Quartet.matOpNormLe M a) (c : Bool) :
    |(M * maskMat K c true).trace| ≤ a := by
  have he : (M * maskMat K c true).trace =
      (maskMat K (b ^^ c) true).trace * M 1 1 := by
    rw [Matrix.trace, maskMat, maskMat, Matrix.trace_diagonal, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_diagonal, hM.diag]
    have h (e : Bool) : maskVal K e true t = σ e t * (quadraticChar K (1 - t.val) : ℝ) := by
      simp [maskVal]
    rw [h, h, sigma_mul]
    ring
  have ht : |(maskMat K (b ^^ c) true).trace| ≤ 1 := by
    rw [← maskOf_maskToFin4]
    apply abs_trace_maskOf_le hq
    cases b ^^ c <;> decide
  rw [he, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans (diag_bound hop)

/-- One `d₁` mask permits arbitrarily many Mellin letters of arbitrary
degrees, interspersed with any number of conference steps and `d₀` masks.
The normalized bound has denominator `q - 1`. -/
theorem abs_openPathNormTrace_one_d1 (hq : q % 4 = 1) (u v : OpenPath) (b : Bool)
    (hu : ∀ a ∈ u, dilationLetter a) (hv : ∀ a ∈ v, dilationLetter a) :
    let w := u ++ [.det (.mask b true)] ++ v
    |openPathNormTrace K hq w| ≤ 2 ^ wordComplexity w / (Fintype.card Kˣ : ℝ) := by
  have ht := abs_trace_d1 hq (scales_path hq (v ++ u) (fun a ha ↦
    (List.mem_append.mp ha).elim (hv a) (hu a)))
    (matOpNormLe_evalOpenPath_uncond hq _) b
  dsimp only [openPathNormTrace]
  rw [evalOpenPath_append, Matrix.trace_mul_comm, evalOpenPath_append, ← Matrix.mul_assoc,
    ← evalOpenPath_append, abs_div, abs_of_pos card_units_real_pos]
  simp only [evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_one]
  refine div_le_div_of_nonneg_right (ht.trans ((openPathNormBound_le_two_pow_complexity _).trans
    (pow_le_pow_right₀ (by norm_num) ?_))) (by positivity)
  simp only [wordComplexity_append]
  omega

/-! ## Two masks and the diagonal correction -/

private def maskCorr (b : Bool) (t : Kˣ) : ℝ :=
  ∑ x : Kˣ, σ b x * maskVal K false true (t * x) * maskVal K false true x

private lemma corr_odd (hq : q % 4 = 1) (t : Kˣ) :
    maskCorr true t = (quadraticChar K t.val : ℝ) *
      (LegendreSymPower.legendreV K (t⁻¹).val * Real.sqrt q) := by
  rw [LegendreSymPower.legendreV, div_mul_cancel₀ _ (by positivity),
    AppendixAS3.sum_eq_zero_add_sum_units]
  simp only [zero_mul, MulChar.map_zero, Int.cast_zero, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have ht : 1 - (t * x).val = t.val * ((t⁻¹).val - x.val) := by
    rw [mul_sub, ← Units.val_mul, mul_inv_cancel, Units.val_one, Units.val_mul]
  simp only [maskVal, ↓reduceIte, Bool.false_eq_true, mul_one, one_mul, ht,
    Basic.quadraticChar_sub_comm hq (t⁻¹).val x.val, Basic.quadraticChar_sub_comm hq 1 x.val,
    map_mul, Int.cast_mul]
  ring

private lemma corr_even (hq : q % 4 = 1) {t : Kˣ} (ht : t ≠ 1) :
    maskCorr false t = -(quadraticChar K t.val : ℝ) - 1 := by
  have hne : (1 : K) ≠ (t⁻¹).val := by
    intro h
    exact ht (inv_eq_one.mp (Units.ext h.symm))
  have hs : (∑ x : K, (quadraticChar K (1 - x) : ℝ) * quadraticChar K (x - (t⁻¹).val)) =
      -1 := by exact_mod_cast Basic.sum_quadraticChar_mul_sub hq hne
  have he : (∑ x : K, (quadraticChar K (1 - x) : ℝ) * quadraticChar K (1 - t.val * x)) =
      -(quadraticChar K t.val : ℝ) := by
    rw [← mul_neg_one (quadraticChar K t.val : ℝ), ← hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [show 1 - t.val * x = t.val * ((t⁻¹).val - x) by
      rw [mul_sub, ← Units.val_mul, mul_inv_cancel, Units.val_one], map_mul,
      Basic.quadraticChar_sub_comm hq (t⁻¹).val x, Int.cast_mul]
    ring
  rw [AppendixAS3.sum_eq_zero_add_sum_units] at he
  simp only [mul_zero, sub_zero, map_one, Int.cast_one, mul_one] at he
  rw [← he, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [maskVal, Bool.false_eq_true, ↓reduceIte, one_mul, Units.val_mul, mul_comm]

private lemma maskCorr_bound (hq : q % 4 = 1) (b : Bool) (t : Kˣ) :
    |maskCorr b t| ≤ 2 * Real.sqrt q + if b = false ∧ t = 1 then (q : ℝ) else 0 := by
  cases b
  · by_cases ht : t = 1
    · rw [ite_eq_left ⟨rfl, ht⟩]
      refine le_add_of_nonneg_of_le (by positivity) ?_
      have h (x : Kˣ) : |σ false x * maskVal K false true (t * x) * maskVal K false true x| ≤
          1 := by
        simp only [maskVal, Bool.false_eq_true, ↓reduceIte, one_mul, abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (by
          simpa only [maskVal, Bool.false_eq_true, ↓reduceIte, one_mul] using
            abs_maskVal_le_one false true x)).trans (by
          simpa only [maskVal, Bool.false_eq_true, ↓reduceIte, one_mul] using
            abs_maskVal_le_one false true (t * x))
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ ↦ h x).trans ?_)
      simp [Fintype.card_units]
    rw [ite_eq_right (fun h ↦ ht h.2), add_zero, corr_even hq ht]
    rcases quadraticChar_dichotomy t.ne_zero with he | he <;> rw [he] <;>
      norm_num
    exact Fintype.card_pos
  rw [ite_eq_right (by simp), add_zero, corr_odd hq, abs_mul, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _), ← AppendixASheaf.torusVertexV_eq_legendreV hq]
  have h : |(quadraticChar K t.val : ℝ)| = 1 := by
    rcases quadraticChar_dichotomy t.ne_zero with he | he <;> simp [he]
  rw [h, one_mul]
  gcongr
  exact abs_torusVertexV_le_two hq _

private lemma row_col_le {M N : Matrix Kˣ Kˣ ℝ} {a b : ℝ}
    (hm : Quartet.matOpNormLe M a) (hn : Quartet.matOpNormLe N b) :
    ∑ t : Kˣ, |M 1 t * N t 1| ≤ a * b := by
  have h₁ := (matOpNormLe_transpose hm).2 (Pi.single 1 1)
  have h₂ := hn.2 (Pi.single 1 1)
  simp only [Matrix.mulVec_single_one, single_dotProduct, Pi.single_eq_same, mul_one] at h₁ h₂
  have h := Quartet.abs_dotProduct_le_sqrt (fun x ↦ |M 1 x|) (fun x ↦ |N x 1|)
  simp only [dotProduct, ← abs_mul, abs_of_nonneg (mul_self_nonneg (_ : ℝ)),
    Matrix.col_apply, Matrix.transpose_apply] at h h₁ h₂
  refine (le_abs_self _).trans (h.trans ?_)
  exact mul_le_mul ((Real.sqrt_le_sqrt h₁).trans_eq (Real.sqrt_sq hm.1))
    ((Real.sqrt_le_sqrt h₂).trans_eq (Real.sqrt_sq hn.1)) (by positivity) hm.1

private lemma trace_pair_d1 {M N : Matrix Kˣ Kˣ ℝ} {c d : Bool}
    (hM : scales M c) (hN : scales N d) :
    (M * D₁ * N * D₁).trace = ∑ t : Kˣ, M 1 t * N t 1 * maskCorr (c ^^ d) t := by
  have he (x : Kˣ) : (M * D₁ * N * D₁) x x =
      ∑ y : Kˣ, M x y * maskVal K false true y * N y x * maskVal K false true x := by
    rw [maskMat, Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul]
    simp only [Matrix.mul_diagonal]
  simp only [Matrix.trace, Matrix.diag_apply, he, maskCorr, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  symm
  refine Fintype.sum_equiv (Equiv.mulRight x) _ _ fun t ↦ ?_
  have hm : M x (t * x) = σ c x * M 1 t := by simpa only [one_mul] using hM x 1 t
  have hn : N (t * x) x = σ d x * N t 1 := by simpa only [one_mul] using hN x t 1
  rw [Equiv.coe_mulRight, hm, hn, sigma_mul]
  ring

private lemma pair_d1_bound (hq : q % 4 = 1) {M N : Matrix Kˣ Kˣ ℝ} {c d : Bool}
    {a b : ℝ} (hM : scales M c) (hN : scales N d)
    (hm : Quartet.matOpNormLe M a) (hn : Quartet.matOpNormLe N b) :
    |(M * D₁ * N * D₁).trace| ≤
      2 * Real.sqrt q * (a * b) + if c = d then (q : ℝ) * |M 1 1 * N 1 1| else 0 := by
  rw [trace_pair_d1 hM hN]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun t _ ↦ (abs_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left (maskCorr_bound hq (c ^^ d) t) (abs_nonneg _)))).trans ?_
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  gcongr 1
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (row_col_le hm hn) (by positivity)
  cases c <;> cases d <;> simp [mul_comm]

/-- Any number of Mellin insertions and two masks `d₁` give square-root
cancellation when the intervening paths have opposite parities under dilation.
For matching parities the only extra term is the product of two diagonal entries. -/
theorem abs_openPathNormTrace_two_d1 (hq : q % 4 = 1) (u v : OpenPath)
    (hu : ∀ a ∈ u, dilationLetter a) (hv : ∀ a ∈ v, dilationLetter a) :
    let w := u ++ [.det (.mask false true)] ++ v ++ [.det (.mask false true)]
    |openPathNormTrace K hq w| ≤ 2 ^ wordComplexity w / Real.sqrt q +
      if dilationParity u = dilationParity v then
        2 * |evalOpenPath K hq u 1 1 * evalOpenPath K hq v 1 1| else 0 := by
  have h := pair_d1_bound hq (scales_path hq _ hu) (scales_path hq _ hv)
    (matOpNormLe_evalOpenPath_uncond hq _) (matOpNormLe_evalOpenPath_uncond hq _)
  let a := openPathNormBound u * openPathNormBound v
  have ha : 0 ≤ a := mul_nonneg (openPathNormBound_nonneg _) (openPathNormBound_nonneg _)
  dsimp only [openPathNormTrace]
  simp only [evalOpenPath_append, evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_one,
    wordComplexity_append, wordComplexity_cons, wordComplexity_nil, OpenLetter.complexity,
    add_zero, pow_add, pow_one, abs_div, abs_of_pos (card_units_real_pos (K := K))]
  refine (div_le_div_of_nonneg_right h (by positivity)).trans ?_
  rw [add_div]
  apply add_le_add
  · rw [mul_right_comm]
    have h₁ := openPathNormBound_le_two_pow_complexity u
    have h₂ := openPathNormBound_le_two_pow_complexity v
    have hm := mul_le_mul h₁ h₂ (openPathNormBound_nonneg v) (by positivity)
    have he := normalize_trace hq (A := 2 * a) (R := 0) (s := 2 * a * Real.sqrt q)
      (by positivity) le_rfl (by rw [abs_of_nonneg (by positivity), add_zero])
    rw [abs_div, abs_of_nonneg (by positivity), abs_of_pos card_units_real_pos, add_zero] at he
    apply he.trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold a
    linarith only [hm]
  split
  · rw [div_le_iff₀ card_units_real_pos, card_units_real hq]
    have hq₅ := five_le_card hq
    nlinarith only [mul_nonneg (sub_nonneg.mpr hq₅) (abs_nonneg
      (evalOpenPath K hq u 1 1 * evalOpenPath K hq v 1 1)),
      abs_nonneg (evalOpenPath K hq u 1 1 * evalOpenPath K hq v 1 1)]
  simp

/-! ## A run of conference labels 1 and 3 in the cyclic normal form -/

private lemma conf_append (p r : List (Fin 4)) :
    confWordMat K (p ++ r) = confWordMat K p * confWordMat K r := by
  induction p with
  | nil => simp [confWordMat]
  | cons a p ih => simp only [List.cons_append, confWordMat, ih, Matrix.mul_assoc]

private lemma conf_scales (hq : q % 4 = 1) {w : List (Fin 4)}
    (hw : ∀ d ∈ w, d = 0 ∨ d = 2) : ∃ b, scales (confWordMat K w) b := by
  induction w with
  | nil => exact ⟨false, scales_one⟩
  | cons a w ih =>
    obtain ⟨ha, hw⟩ := List.forall_mem_cons.mp hw
    obtain ⟨b, hb⟩ := ih hw
    rw [confWordMat]
    rcases ha with rfl | rfl
    · rw [confLetter_zero]
      exact ⟨_, (scales_conf hq).mul hb⟩
    rw [confLetter, maskOf_two]
    exact ⟨_, (((scales_mask true).mul (scales_conf hq)).mul (scales_mask true)).mul hb⟩

private lemma conf_diag (hq : q % 4 = 1) (w : List (Fin 4)) (hr : ReducedWord w)
    (hw : ∀ d ∈ w, d = 0 ∨ d = 2) (hne : w ≠ []) :
    |confWordMat K w 1 1| ≤ (w.length : ℝ) / Real.sqrt q := by
  have hm : mellinOp K hq 0 0 = 1 := by
    refine (mellinOp_eq_convMat_of hq 0 0 unitDelta ?_).trans convMat_unitDelta
    intro η
    rw [sum_mulChar_unitDelta]
    simp [mellinMult]
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  have : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  have he := abs_mellin_conf_diag ι hq 0 0 w hr hw 1
  rw [hm, Matrix.one_mul] at he
  rw [he]
  have ht := norm_phasePower_one ι hq (w.length : ℤ) (by simp [hne])
  refine (Complex.abs_re_le_norm _).trans ?_
  simpa [sumTrace, marginalTerms, chebyshev] using
    ht.trans (div_le_div_of_nonneg_right (show ((w.length : ℤ).natAbs : ℝ) - 1 ≤ w.length by
      simp) (Real.sqrt_nonneg _))

private lemma odd_run_near (hq : q % 4 = 1) (w : List (Fin 4)) :
    Near (confWordMat K (w.map (xorFin4 1))) (D₁ * confWordMat K w * D₁)
      (2 * (w.length : ℝ) + 1) := by
  have h := (near_maskOf_mul_confWordMat hq 1 w).mul_right_one (matOpNormLe_maskOf 1)
  have hh := (near_maskOf_mul_maskOf 1 1).mul_left_one
    (matOpNormLe_confWordMat hq (w.map (xorFin4 1)))
  rw [show xorFin4 1 1 = 0 by decide, maskOf_zero, Matrix.mul_one, ← Matrix.mul_assoc] at hh
  exact (h.trans hh).symm

private lemma odd_run_bound (hq : q % 4 = 1) {M : Matrix Kˣ Kˣ ℝ} {c : Bool} {B : ℝ}
    (hM : scales M c) (hop : Quartet.matOpNormLe M B)
    (w : List (Fin 4)) (hr : ReducedWord w) (hw : ∀ d ∈ w, d = 0 ∨ d = 2) (hne : w ≠ []) :
    |(M * confWordMat K (w.map (xorFin4 1))).trace| ≤
      16 * (1 + (w.length : ℝ)) * B * Real.sqrt q := by
  obtain ⟨b, hb⟩ := conf_scales hq hw
  have h := pair_d1_bound hq hM hb hop (matOpNormLe_confWordMat hq w)
  have hd : (if c = b then (q : ℝ) * |M 1 1 * confWordMat K w 1 1| else 0) ≤
      w.length * B * Real.sqrt q := by
    have hB := hop.1
    split
    · rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul (diag_bound hop) (conf_diag hq w hr hw hne)
        (abs_nonneg _) hB) (Nat.cast_nonneg q)).trans_eq ?_
      rw [← mul_div_assoc, ← mul_div_assoc, div_eq_iff (by positivity), mul_assoc _ (Real.sqrt _),
        ← sq, Real.sq_sqrt (by positivity)]
      ring
    positivity
  have he := abs_trace_sub_le_of_near ((odd_run_near hq w).mul_left hop)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc] at he
  have hs : 1 ≤ Real.sqrt q := by
    rw [Real.le_sqrt (by norm_num) (by positivity), one_pow]
    exact_mod_cast Fintype.card_pos
  have hB := hop.1
  have hh := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ B * (2 * (w.length : ℝ) + 1) by positivity)
  have he' := (abs_sub_abs_le_abs_sub _ _).trans he
  linarith only [he', hh, h, hd, mul_nonneg hB (Real.sqrt_nonneg (q : ℝ)),
    show 0 ≤ w.length * B * Real.sqrt q by positivity]

local notation "B" a:max b:max => (((a : ℝ) + 1) * ((b : ℝ) + 1))

private lemma odd_run_nf (hq : q % 4 = 1) (a b : ℕ) (nf : DetNormalForm)
    (hp : nf.perm = 1) (hm : nf.mask = 0 ∨ nf.mask = 2) (p w r : List (Fin 4))
    (hl : nf.confWord = p ++ w.map (xorFin4 1) ++ r)
    (he : ∀ d ∈ p ++ w ++ r, d = 0 ∨ d = 2) (hr : ReducedWord w) (hne : w ≠ []) :
    |(mellinOp K hq a b * nfMat K nf).trace| ≤
      16 * (1 + (nf.confWord.length : ℝ)) * B a b * Real.sqrt q := by
  simp only [List.forall_mem_append] at he
  obtain ⟨c, hc⟩ := conf_scales hq he.1.1
  obtain ⟨d, hd⟩ := conf_scales hq he.2
  have hs : ∃ e, scales (maskOf K nf.mask) e := by
    rcases hm with h | h
    · rw [h, maskOf_zero]
      exact ⟨false, scales_one⟩
    rw [h, maskOf_two]
    exact ⟨true, scales_mask true⟩
  obtain ⟨e, hs⟩ := hs
  let X := confWordMat K r * maskOf K nf.mask * mellinOp K hq a b * confWordMat K p
  have hop : Quartet.matOpNormLe X (B a b) := by
    simpa only [X, one_mul, mul_one] using Quartet.matOpNormLe_mul (Quartet.matOpNormLe_mul
      (Quartet.matOpNormLe_mul (matOpNormLe_confWordMat hq r) (matOpNormLe_maskOf nf.mask))
      (op_bound hq a b)) (matOpNormLe_confWordMat hq p)
  have ht := odd_run_bound hq (((hd.mul hs).mul (scales_mellin hq a b)).mul hc)
    hop w hr he.1.2 hne
  have ht' : (mellinOp K hq a b * nfMat K nf).trace =
      (X * confWordMat K (w.map (xorFin4 1))).trace := by
    rw [nfMat, hp, AppendixAS3.permTorusMat_one_eq, Matrix.mul_one, hl, conf_append, conf_append]
    unfold X
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [ht', hl]
  refine ht.trans ?_
  gcongr
  simp
  omega

/-- Transfer an estimate in the cyclic normal form to the original path,
including the error from the punctures at the marked points. -/
theorem abs_openPathNormTrace_of_nf (hq : q % 4 = 1) (g₁ g₂ : List DetLetter) (a b : ℕ)
    (ht : let nf := detNormalForm (g₂ ++ g₁)
          |(mellinOp K hq a b * nfMat K nf).trace| ≤
            16 * (1 + (nf.confWord.length : ℝ)) * B a b * Real.sqrt q) :
    let w := g₁.map OpenLetter.det ++ [.mellin a b] ++ g₂.map OpenLetter.det
    |openPathNormTrace K hq w| ≤ 54 * 4 ^ wordComplexity w / Real.sqrt q := by
  let g := g₂ ++ g₁
  have hr := abs_trace_sub_le_of_near ((near_evalDetPath_nfMat hq g).mul_left
    (op_bound hq a b))
  have hl : ((detNormalForm g).confWord.length : ℝ) ≤ g.length := by
    exact_mod_cast length_detNormalForm_confWord_le g
  have hlen (l : List DetLetter) : wordComplexity (l.map OpenLetter.det) = l.length := by
    induction l with
    | nil => rfl
    | cons d l ih => rw [List.map_cons, wordComplexity_cons, ih, List.length_cons, add_comm]; rfl
  dsimp only [openPathNormTrace]
  rw [evalOpenPath_append, evalOpenPath_append, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm, ← evalOpenPath_append, ← List.map_append,
    wordComplexity_append, wordComplexity_append, hlen, hlen, wordComplexity_cons,
    wordComplexity_nil, show g₁.length + ((OpenLetter.mellin a b).complexity + 0) + g₂.length =
      g.length + (OpenLetter.mellin a b).complexity by simp [g]; omega]
  simp only [evalOpenPath, evalOpenLetter, Matrix.mul_one]
  refine le_trans ?_ (div_le_div_of_nonneg_right (growth a b g.length) (by positivity))
  apply normalize_trace hq (by positivity) (by positivity)
  have h (X Y : ℝ) {u v : ℝ} (h₁ : |X - Y| ≤ v) (h₂ : |Y| ≤ u) : |X| ≤ u + v := by
    linarith only [abs_sub_abs_le_abs_sub X Y, h₁, h₂]
  refine (h _ _ hr ht).trans ?_
  gcongr

/-- A single Mellin insertion of any bidegree with a nonempty alternating
run of conference labels 1 and 3, preceded and followed by arbitrary runs
on 0 and 2. Here the terminal mask uses only the quadratic character and
the permutation is trivial. There is no marginal trace hypothesis. -/
theorem abs_openPathNormTrace_single_mellin_odd_run (hq : q % 4 = 1)
    (g₁ g₂ : List DetLetter) (a b : ℕ) (p w r : List (Fin 4))
    (hp : (detNormalForm (g₂ ++ g₁)).perm = 1)
    (hm : (detNormalForm (g₂ ++ g₁)).mask = 0 ∨ (detNormalForm (g₂ ++ g₁)).mask = 2)
    (hl : (detNormalForm (g₂ ++ g₁)).confWord = p ++ w.map (xorFin4 1) ++ r)
    (he : ∀ d ∈ p ++ w ++ r, d = 0 ∨ d = 2) (hr : ReducedWord w) (hne : w ≠ []) :
    let u := g₁.map OpenLetter.det ++ [.mellin a b] ++ g₂.map OpenLetter.det
    |openPathNormTrace K hq u| ≤ 54 * 4 ^ wordComplexity u / Real.sqrt q :=
  abs_openPathNormTrace_of_nf hq g₁ g₂ a b (odd_run_nf hq a b _ hp hm p w r hl he hr hne)

private lemma odd_tail_nf (hq : q % 4 = 1) (a b : ℕ) (nf : DetNormalForm)
    (hp : nf.perm = 1) (hm : nf.mask = 1 ∨ nf.mask = 3) (p w : List (Fin 4))
    (hl : nf.confWord = p ++ w.map (xorFin4 nf.mask))
    (he : ∀ d ∈ p ++ w, d = 0 ∨ d = 2) :
    |(mellinOp K hq a b * nfMat K nf).trace| ≤
      16 * (1 + (nf.confWord.length : ℝ)) * B a b * Real.sqrt q := by
  obtain ⟨hu, hv⟩ := List.forall_mem_append.mp he
  obtain ⟨c, hc⟩ := conf_scales hq hu
  obtain ⟨d, hd⟩ := conf_scales hq hv
  let X := mellinOp K hq a b * confWordMat K p
  have hop : Quartet.matOpNormLe X (B a b) := by
    simpa only [X, mul_one] using
      Quartet.matOpNormLe_mul (op_bound hq a b) (matOpNormLe_confWordMat hq p)
  have ho : Quartet.matOpNormLe (confWordMat K w * X) (B a b) := by
    simpa only [one_mul] using Quartet.matOpNormLe_mul (matOpNormLe_confWordMat hq w) hop
  have ht : |(X * (maskOf K nf.mask * confWordMat K w)).trace| ≤ B a b := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    obtain ⟨e, he⟩ : ∃ e, maskOf K nf.mask = maskMat K e true := by
      rcases hm with h | h
      · rw [h]
        exact ⟨false, rfl⟩
      rw [h]
      exact ⟨true, rfl⟩
    rw [he]
    exact abs_trace_d1 hq (hd.mul ((scales_mellin hq a b).mul hc)) ho e
  have h := abs_trace_sub_le_of_near
    ((near_maskOf_mul_confWordMat hq nf.mask w).symm.mul_left hop)
  have hh := (abs_sub_abs_le_abs_sub _ _).trans h
  rw [nfMat, hp, AppendixAS3.permTorusMat_one_eq, Matrix.mul_one, hl, conf_append,
    Matrix.mul_assoc (confWordMat K p), ← Matrix.mul_assoc]
  refine le_trans (b := B a b * (2 * (w.length : ℝ)) + B a b) ?_ ?_
  · exact sub_le_iff_le_add.mp hh |>.trans (add_le_add le_rfl ht)
  have hs : 1 ≤ Real.sqrt q := by
    rw [Real.le_sqrt (by norm_num) (by positivity), one_pow]
    exact_mod_cast Fintype.card_pos
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hs)
  rw [← mul_add_one, mul_comm (B a b)]
  gcongr
  simp only [List.length_append, List.length_map, Nat.cast_add]
  linarith [Nat.cast_nonneg (α := ℝ) p.length, Nat.cast_nonneg (α := ℝ) w.length]

/-- A final run of conference labels 1 and 3 allows either terminal mask
1 or 3, with no degree restriction. Moving this mask across the run leaves
only labels 0 and 2. The run can also be empty. -/
theorem abs_openPathNormTrace_single_mellin_odd_tail (hq : q % 4 = 1)
    (g₁ g₂ : List DetLetter) (a b : ℕ) (p w : List (Fin 4))
    (hp : (detNormalForm (g₂ ++ g₁)).perm = 1)
    (hm : (detNormalForm (g₂ ++ g₁)).mask = 1 ∨ (detNormalForm (g₂ ++ g₁)).mask = 3)
    (hl : (detNormalForm (g₂ ++ g₁)).confWord =
      p ++ w.map (xorFin4 (detNormalForm (g₂ ++ g₁)).mask))
    (he : ∀ d ∈ p ++ w, d = 0 ∨ d = 2) :
    let u := g₁.map OpenLetter.det ++ [.mellin a b] ++ g₂.map OpenLetter.det
    |openPathNormTrace K hq u| ≤ 54 * 4 ^ wordComplexity u / Real.sqrt q :=
  abs_openPathNormTrace_of_nf hq g₁ g₂ a b (odd_tail_nf hq a b _ hp hm p w hl he)

private lemma scales.ratio {M : Matrix Kˣ Kˣ ℝ} {b : Bool} (hM : scales M b) (x t : Kˣ) :
    |M x (t⁻¹ * x)| = |M t 1| := by
  have h := hM (t⁻¹ * x) t 1
  rw [mul_inv_cancel_left, one_mul] at h
  have hs : |σ b (t⁻¹ * x)| = 1 := by
    cases b
    · simp [maskVal]
    simp only [maskVal, Bool.false_eq_true, ↓reduceIte, mul_one]
    rcases quadraticChar_dichotomy (t⁻¹ * x).ne_zero with hh | hh <;> rw [hh] <;> norm_num
  rw [h, abs_mul, hs, one_mul]

/-- A nonidentity permutation after arbitrary Mellin letters, conference
steps and quadratic masks allows any final mask on the left of the permutation. -/
theorem abs_openPathNormTrace_dilation_perm (hq : q % 4 = 1) (u : OpenPath)
    (hu : ∀ a ∈ u, dilationLetter a) (b c : Bool) (π : Equiv.Perm (Fin 3)) (hp : π ≠ 1) :
    let w := u ++ [.det (.mask b c), .det (.perm π)]
    |openPathNormTrace K hq w| ≤ 2 ^ wordComplexity w / Real.sqrt q := by
  have h := perm_trace_bound (matOpNormLe_evalOpenPath_uncond hq u)
    (scales_path hq u hu).ratio (maskToFin4 b c) π hp
  rw [maskOf_maskToFin4, mul_comm (Real.sqrt _), ← mul_assoc] at h
  have hh : (Fintype.card Kˣ : ℝ) ≤ q := by
    rw [Fintype.card_units]
    exact_mod_cast Nat.sub_le _ _
  have ht := h.trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (openPathNormBound_le_two_pow_complexity u) (by norm_num)) (Real.sqrt_le_sqrt hh)
    (by positivity) (by positivity))
  dsimp only [openPathNormTrace]
  simp only [evalOpenPath_append, evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_one,
    ← Matrix.mul_assoc, wordComplexity_append, wordComplexity_cons, wordComplexity_nil,
    OpenLetter.complexity, pow_add, pow_one, pow_zero]
  rw [show (2 : ℝ) ^ wordComplexity u * (2 * (2 * 1)) =
    2 * (2 * 2 ^ wordComplexity u) + 0 by ring]
  exact normalize_trace hq (by positivity) le_rfl (by rw [add_zero]; exact ht)

end Paley.Arithmetic.MellinOpenWord
