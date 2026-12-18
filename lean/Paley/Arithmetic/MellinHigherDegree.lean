/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinSealing
import all Paley.Arithmetic.MellinSealing
import all Paley.Arithmetic.MellinMixedGeneral
import all Paley.Arithmetic.MellinMixedMiddle
import all Paley.Arithmetic.MellinPhaseAndMixed
import all Paley.Arithmetic.MellinMultConv
import all Paley.Arithmetic.NecklaceKatzSealing

/-!
# Higher Mellin moments with a Jacobi phase

The high-degree unit-circle problem is equivalent to its restriction to
zero phase and total degree at least four. See
`marginalSpectrum_lt_one_iff_zero_phase`.

For a nonzero Jacobi frequency, take a monic polynomial in the first variable
whose square is at most 1 + 2x². The square of the second Chebyshev factor
is a sum of even tests. A positive trigonometric polynomial then rules out a
largest exceptional frequency inductively. When the smaller degree is at most
one, no further hypotheses are needed. The exponential rate can depend on the field.

At zero phase the two cubics together have at most one simple unit root
after ordering the degrees. Its signed multiplicity is detected by
`tendsto_cubicIndex`. The fourth and fifth tests on one axis suffice to eliminate it.

The raw convolution has an explicit Euler characteristic in every degree.
A linear functional on power traces separates its interior roots. The middle
degree costs nothing in the resulting bound. The uniform estimates for the
other degrees and the remaining zero-phase tests in
`remainingMixedHigh_of_interior` are open.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

open AlgebraicGeometry

namespace Paley.Arithmetic.MellinMultConv

open Polynomial Chebyshev Filter Topology FiniteField NecklaceMC MellinModTwoEuler
open LegendreSymPower MellinSheaf NecklaceSealing QuadraticKummer

variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
  (ι : PadicAlgCl 2 →+* ℂ)

local notation "q" => Fintype.card K
local notation "E" => PadicAlgCl 2
local notation "L" i:max => galoisExtension K i
local notation "χ" => MulChar.ringHomComp (quadraticChar K) (Int.castRingHom ℂ)
local notation "M" m:max n:max j:max => marginalTerms K ι m n j
local notation "A" m:max n:max j:max i:max => ι (combinationPowerTrace (M m n j) i)
local notation "S₀" m:max n:max j:max => marginalSpectrum K ι m n j
attribute [local instance] extensionFintype extensionDecidableEq

section Majorant

private def uVal (k : ℕ) (x : ℝ) : ℝ := (U ℝ k).eval (x / 2)

private lemma u_step (k : ℕ) (x : ℝ) :
    uVal (k + 2) x = x * uVal (k + 1) x - uVal k x := by
  unfold uVal
  push_cast
  rw [U_add_two, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X]
  ring

private lemma u_energy (k : ℕ) (x : ℝ) :
    uVal k x ^ 2 + uVal (k + 1) x ^ 2 - x * uVal k x * uVal (k + 1) x = 1 := by
  induction k with
  | zero => norm_num [uVal]; ring
  | succ k ih =>
    rw [u_step k]
    linear_combination ih

/-- Twice the first-kind polynomial plus the one two degrees below has a square
bounded by a single quadratic in every degree. -/
private lemma monic_square (k : ℕ) (x : ℝ) (hx : |x| ≤ 2) :
    (uVal (k + 4) x - uVal (k + 2) x / 2 - uVal k x / 2) ^ 2 ≤ 1 + 2 * x ^ 2 := by
  have h : x ^ 2 ≤ 4 := by
    have h := pow_le_pow_left₀ (abs_nonneg x) hx 2
    norm_num [sq_abs] at h
    exact h
  have h₀ := mul_nonneg (sub_nonneg.mpr h)
    (sq_nonneg (uVal (k + 3) x + uVal (k + 1) x / 2))
  have he : (uVal (k + 4) x - uVal (k + 2) x / 2 - uVal k x / 2) ^ 2 +
      (4 - x ^ 2) * (uVal (k + 3) x + uVal (k + 1) x / 2) ^ 2 = 1 + 2 * x ^ 2 := by
    rw [u_step (k + 2), u_step (k + 1), u_step k]
    linear_combination (1 + 2 * x ^ 2) * u_energy k x
  linarith only [he, h₀]

private def correction (k : ℕ) : ℝ := if k = 0 then 0 else 1 / 2


private lemma u_add (m n : ℕ) (x : ℝ) :
    uVal (m + n + 2) x = uVal (m + 1) x * uVal (n + 1) x - uVal m x * uVal n x := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [Nat.add_zero, u_step m]
    norm_num [uVal]
    ring
  | one =>
    rw [u_step (m + 1), u_step m]
    norm_num [uVal, U_two]
    ring
  | more n ih ih' =>
    rw [← Nat.add_assoc, u_step (m + n + 2), show m + n + 2 + 1 = m + (n + 1) + 2 by omega,
      ih', ih, u_step (n + 1), u_step n]
    ring

private lemma even_sum (n : ℕ) (x y : ℝ) :
    ∑ r ∈ Finset.range n, realTest 0 (2 * r + 2) x y = uVal n y ^ 2 - 1 := by
  induction n with
  | zero => norm_num [uVal]
  | succ n ih =>
    have he : realTest 0 (2 * n + 2) x y = uVal (n + n + 2) y := by
      simp [realTest, uVal, two_mul]
    rw [Finset.sum_range_succ, ih, he, u_add n n]
    ring

private lemma strip_majorant (k n : ℕ) (x y : ℝ) (hx : |x| ≤ 2) :
    |realTest (k + 2) n x y - correction k * realTest k n x y -
      correction (k - 1) * realTest (k - 2) n x y| ≤
      7 / 4 + realTest 2 0 x y / 2 + ∑ r ∈ Finset.range n, realTest 0 (2 * r + 2) x y := by
  let a := uVal (k + 2) x - correction k * uVal k x - correction (k - 1) * uVal (k - 2) x
  let b := uVal n y
  have h : a ^ 2 ≤ 1 + 2 * x ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg x) hx 2
    norm_num [sq_abs] at h
    unfold a correction
    match k with
    | 0 =>
      norm_num [uVal, U_two]
      linarith only [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg x)]
    | 1 =>
      have ht := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (x ^ 2 - 1 / 2))
      rw [u_step 1, u_step 0]
      norm_num [uVal]
      linarith only [ht]
    | k + 2 =>
      simpa only [show k + 2 - 1 ≠ 0 by omega, Nat.succ_ne_zero, ↓reduceIte,
        Nat.add_sub_cancel, one_div, inv_mul_eq_div] using monic_square k x hx
  have he : realTest (k + 2) n x y - correction k * realTest k n x y -
      correction (k - 1) * realTest (k - 2) n x y = a * b := by
    unfold realTest a b uVal
    ring
  have hx' : realTest 2 0 x y = x ^ 2 - 1 := by norm_num [realTest, U_two]; ring
  rw [he, even_sum, hx']
  change |a * b| ≤ 7 / 4 + (x ^ 2 - 1) / 2 + (b ^ 2 - 1)
  exact abs_le.mpr ⟨by linarith [sq_nonneg (a + 2 * b)], by linarith [sq_nonneg (a - 2 * b)]⟩

end Majorant

section Strip

private lemma harmonic_sum {I : Type} [Fintype I] (F G : I → ℝ) (z : I → ℂ)
    (h : ∀ i, |F i| ≤ G i) (hz : ∀ i, ‖z i‖ ≤ 1)
    (u v : ℕ → ℝ) (hu : ∀ k, u k = ∑ i, F i * (z i ^ k).re)
    (hv : ∀ k, v k = ∑ i, G i * (z i ^ k).re) :
    |50 * u 1 + 20 * u 3 + 2 * u 5| ≤ 28 * v 0 + 36 * v 2 + 8 * v 4 := by
  simp only [hu, hv, Finset.mul_sum, ← Finset.sum_add_distrib, pow_one, pow_zero,
    Complex.one_re, mul_one]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have ht := mul_le_mul (h i) (disk_odd (z i) (hz i)) (abs_nonneg _) ((abs_nonneg _).trans (h i))
  rw [← abs_mul] at ht
  convert ht using 1
  · congr 1
    ring
  ring

private lemma strip_small {I : Type} [Fintype I] (x y : I → ℝ) (z : I → ℂ)
    (hx : ∀ i, |x i| ≤ 2) (hz : ∀ i, ‖z i‖ ≤ 1) (k n : ℕ)
    (R : ℕ → ℕ → ℕ → ℝ)
    (eR : ∀ a b t, R a b t = ∑ i, realTest a b (x i) (y i) * (z i ^ t).re)
    (hR : ∀ a b t, t ≤ 5 → a + b ≤ 2 → a ≠ 0 ∨ b ≠ 0 ∨ t ≠ 0 →
      |R a b t| ≤ Fintype.card I / (10000 : ℝ))
    (hy : ∀ t, t ≤ 5 → |∑ r ∈ Finset.range n, R 0 (2 * r + 2) t| ≤
      Fintype.card I / (10000 : ℝ))
    (hL : ∀ t ∈ ({1, 3, 5} : Finset ℕ), ∀ a ∈ ({k, k - 2} : Finset ℕ),
      |R a n t| ≤ Fintype.card I / (10000 : ℝ))
    (h₃ : |R (k + 2) n 3| ≤ Fintype.card I / (10000 : ℝ))
    (h₅ : |R (k + 2) n 5| ≤ Fintype.card I / (10000 : ℝ)) :
    |R (k + 2) n 1| ≤ (Fintype.card I : ℝ) * (99 / 100) := by
  let F i := realTest (k + 2) n (x i) (y i) - correction k * realTest k n (x i) (y i) -
    correction (k - 1) * realTest (k - 2) n (x i) (y i)
  let G i := 7 / 4 + realTest 2 0 (x i) (y i) / 2 +
    ∑ r ∈ Finset.range n, realTest 0 (2 * r + 2) (x i) (y i)
  let u t := R (k + 2) n t - correction k * R k n t - correction (k - 1) * R (k - 2) n t
  let v t := 7 / 4 * R 0 0 t + R 2 0 t / 2 + ∑ r ∈ Finset.range n, R 0 (2 * r + 2) t
  have huv := harmonic_sum F G z (fun i ↦ strip_majorant k n _ _ (hx i)) hz u v
    (fun t ↦ by
      simp only [u, F, eR, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring)
    (fun t ↦ by
      have h0 (a b : ℝ) : realTest 0 0 a b = 1 := by simp [realTest]
      unfold v G
      simp only [eR, h0, Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.range n), ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul]; ring)
  let N : ℝ := Fintype.card I
  have hu (t : ℕ) (ht : t ∈ ({1, 3, 5} : Finset ℕ)) : |u t - R (k + 2) n t| ≤ 2 * (N / 10000) := by
    have h (a b : ℕ) (ha : a ∈ ({k, k - 2} : Finset ℕ)) :
        |correction b * R a n t| ≤ N / 10000 := by
      rw [abs_mul]
      have hc : |correction b| ≤ 1 := by unfold correction; split <;> norm_num
      exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (hL t ht a ha)
    unfold u
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp (h k k (by simp)),
      abs_le.mp (h (k - 2) (k - 1) (by simp))]
  have hv (t : ℕ) (ht : t ≤ 5) : v t ≤ 7 / 4 * R 0 0 t + 2 * (N / 10000) := by
    unfold v N
    linarith only [abs_le.mp (hy t ht),
      abs_le.mp (hR 2 0 t ht (by decide) (by omega)), Nat.cast_nonneg (α := ℝ) (Fintype.card I)]
  have h0 : R 0 0 0 = N := by simp [eR, realTest, N]
  have ht := hv 0 (by decide)
  rw [h0] at ht
  have hv' (t : ℕ) (h : t ≤ 5) (hne : t ≠ 0) : v t ≤ 4 * (N / 10000) := by
    have hh : R 0 0 t ≤ N / 10000 := (abs_le.mp (hR 0 0 t h (by decide) (by omega))).2
    linarith only [hv t h, hh, show 0 ≤ N by unfold N; positivity]
  change |R (k + 2) n 1| ≤ N * (99 / 100)
  change _ ≤ N / 10000 at h₃ h₅
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp huv, ht, hv' 2 (by decide) (by decide),
    hv' 4 (by decide) (by decide), abs_le.mp (hu 1 (by simp)), abs_le.mp (hu 3 (by simp)),
    abs_le.mp (hu 5 (by simp)), abs_le.mp h₃, abs_le.mp h₅,
    show 0 ≤ N by unfold N; positivity]

local notation "T₀" m:max n:max j:max => sumTrace ι (M m n j) 1

private lemma strip_push (hq : q % 4 = 1) (m n d : ℕ)
    (hd : d ≠ 0) (hq' : 50000 * (1 + 5 * (d : ℝ)) ≤ Real.sqrt q)
    (hy : ∀ t : ℕ, t ≤ 5 → ∀ r < n, ‖T₀ 0 (2 * r + 2) (↑(d * t) : ℤ)‖ ≤
      1 / (10000 * (n + 1 : ℝ)))
    (hL : ∀ t ∈ ({1, 3, 5} : Finset ℕ), ∀ a ∈ ({m, m - 2} : Finset ℕ),
      ‖sumTrace ι (marginalTerms K ι a n (↑(d * t) : ℤ)) 1‖ ≤ 1 / 10000)
    (h₃ : ‖sumTrace ι (marginalTerms K ι (m + 2) n (↑(d * 3) : ℤ)) 1‖ ≤ 1 / 10000)
    (h₅ : ‖sumTrace ι (marginalTerms K ι (m + 2) n (↑(d * 5) : ℤ)) 1‖ ≤ 1 / 10000) :
    ‖T₀ (m + 2) n (d : ℤ)‖ ≤ 99 / 100 := by
  classical
  let := Fintype.ofFinite (MulChar K ℂ)
  let x (η : MulChar K ℂ) := (mellinSignedSum K hq η).re
  let y (η : MulChar K ℂ) := x (η * χ)
  let z (η : MulChar K ℂ) := jacobiPhase K hq η ^ d
  let R (a b k : ℕ) := ∑ η, realTest a b (x η) (y η) * (z η ^ k).re
  let N : ℝ := Fintype.card (MulChar K ℂ)
  have hr (a b k : ℕ) : |R a b k| = N * ‖T₀ a b (↑(d * k) : ℤ)‖ := by
    have h := congrArg norm (real_test_average ι hq a b (d * k))
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_natCast] at h
    simp only [pow_mul] at h
    exact h
  have hx (η : MulChar K ℂ) : |x η| ≤ 2 :=
    (Complex.abs_re_le_norm _).trans (norm_mellinSignedSum_le_two hq η)
  have hz (η : MulChar K ℂ) : ‖z η‖ ≤ 1 := by
    unfold z
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (norm_jacobiPhase_le_one hq η)
  have hN : 0 < N := by unfold N; positivity
  apply (mul_le_mul_iff_right₀ hN).mp
  rw [← mul_one d, ← hr]
  refine strip_small x y z hx hz m n R (fun _ _ _ ↦ rfl) ?_ ?_ ?_ ?_ ?_
  · intro a b k hk hab hne
    rw [hr]
    change N * _ ≤ N / 10000
    rw [← mul_one_div]
    apply mul_le_mul_of_nonneg_left _ hN.le
    have ht : |((↑(d * k) : ℤ) : ℝ)| ≤ 5 * (d : ℝ) := by
      rw [Int.cast_natCast, abs_of_nonneg (by positivity), Nat.cast_mul, mul_comm]
      gcongr
      exact_mod_cast hk
    suffices h : ‖T₀ a b (↑(d * k) : ℤ)‖ ≤ 5 * (1 + 5 * (d : ℝ)) / Real.sqrt q from
      h.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
    rcases (by omega : a + b = 2 ∨ a + b = 1 ∨ a = 0 ∧ b = 0) with h | h | ⟨rfl, rfl⟩
    · exact (norm_quadratic_sumTrace ι hq a b _ h).trans (by gcongr)
    · exact (norm_sumTrace_single_legendre ι hq a b _ h).trans
        (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
    have hi : (↑(d * k) : ℤ) ≠ 0 := by exact_mod_cast mul_ne_zero hd (by omega : k ≠ 0)
    have h := mixed_low_bound ι hq 0 0 _ (Or.inr (Or.inr hi)) (by omega)
    rw [rankBound_phase, Int.natAbs_natCast] at h
    rw [Int.cast_natCast, abs_of_nonneg (by positivity)] at ht
    exact h.trans (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  · intro t ht
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ ↦ N * (1 / (10000 * (n + 1 : ℝ)))) fun r hr' ↦
      (hr 0 (2 * r + 2) t).le.trans
        (mul_le_mul_of_nonneg_left (hy t ht r (Finset.mem_range.mp hr')) hN.le)).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    change _ ≤ N / 10000
    field_simp
    linarith
  · intro t ht a ha
    rw [hr]
    simpa only [N, mul_one_div] using mul_le_mul_of_nonneg_left (hL t ht a ha) hN.le
  · rw [hr]
    simpa only [N, mul_one_div] using mul_le_mul_of_nonneg_left h₃ hN.le
  rw [hr]
  simpa only [N, mul_one_div] using mul_le_mul_of_nonneg_left h₅ hN.le

private lemma tower_growth (K : Type) [Field K] [Fintype K] :
    Tendsto (fun i : ℕ ↦ Real.sqrt ((Fintype.card K : ℝ) ^ i)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt
    (by exact_mod_cast Fintype.one_lt_card (α := K)))

private lemma low_decay (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    (hm : m + n ≤ 2) (hne : m ≠ 0 ∨ n ≠ 0 ∨ j ≠ 0) :
    Tendsto (fun i ↦ A m n j i) atTop (𝓝 0) := by
  let b := (rankBound m n j : ℝ) + 5 * (1 + |(j : ℝ)|)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun i ↦ norm_nonneg _)
    ?_ (tendsto_const_nhds (x := b) |>.div_atTop (tower_growth K))
  filter_upwards [eventually_gt_atTop 0] with i hi
  have he := extension_card hq hi.ne'
  have : Fact (ringChar (L i) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four he⟩
  rw [norm_extension ι m n j hi.ne']
  change _ ≤ b / Real.sqrt ((q : ℝ) ^ i)
  rw [← Nat.cast_pow, ← ext_card (K := K) hi.ne']
  rcases hm.eq_or_lt with hm | hm
  · exact (norm_quadratic_sumTrace ι he m n j hm).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (Real.sqrt_nonneg _))
  exact (mixed_low_bound ι he m n j hne (.inl (by omega))).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.sqrt_nonneg _))

private lemma strip_no_unit_pos (hq : q % 4 = 1) (m n : ℕ)
    (hy : ∀ r < n, ∀ j : ℤ, Tendsto (fun i ↦ A 0 (2 * r + 2) j i) atTop (𝓝 0))
    (hlow : ∀ a ≤ 1, ∀ j : ℤ, 0 < j → Tendsto (fun i ↦ A a n j i) atTop (𝓝 0))
    (k : ℤ) (hk : 0 < k) : ¬ ∃ z ∈ (S₀ m n k).support, ‖z‖ = 1 := by
  induction m using Nat.strong_induction_on generalizing k with
  | ind m ih =>
    by_cases hm : m ≤ 1
    · exact no_unit ι hq m n k ((tendsto_zero_iff_norm_tendsto_zero.mp
        (hlow m hm k hk)).eventually_le_const (by norm_num))
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
    let s : Set ℤ := {j | ∃ z ∈ (S₀ (r + 2) n j).support, ‖z‖ = 1}
    have hs : s.Finite := by
      by_contra hi
      obtain ⟨t, ht, he⟩ := Set.Infinite.exists_subset_card_eq hi (((r + 2 + 1) * (n + 1)) ^ 2 + 1)
      have h := card_unit_phases_le ι hq (r + 2) n t (fun _ hj ↦ ht hj)
      omega
    intro h
    obtain ⟨j, hj, hmax⟩ := hs.toFinset.exists_max_image id ⟨k, hs.mem_toFinset.mpr h⟩
    have hj' : 0 < j := hk.trans_le (hmax k (hs.mem_toFinset.mpr h))
    obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hj'.le
    have hb (b : ℕ) (h : 1 < b) :
        ∀ᶠ i in atTop, ‖A (r + 2) n (↑(d * b) : ℤ) i‖ ≤ 1 / 10000 := by
      have hne : (↑(d * b) : ℤ) ∉ s := by
        intro hh
        have h₁ : (↑(d * b) : ℤ) ≤ d := hmax _ (hs.mem_toFinset.mpr hh)
        have h₂ : d < d * b := by simpa using Nat.mul_lt_mul_of_pos_left h (by omega : 0 < d)
        omega
      exact (tendsto_zero_iff_norm_tendsto_zero.mp
        (marginal_tendsto_zero ι hq (r + 2) n _ hne)).eventually_le_const (by norm_num)
    have hl : ∀ᶠ i in atTop, ∀ t ∈ ({1, 3, 5} : Finset ℕ), ∀ a ∈ ({r, r - 2} : Finset ℕ),
        ‖A a n (↑(d * t) : ℤ) i‖ ≤ 1 / 10000 := by
      refine (eventually_all_finset _).mpr fun t ht ↦ (eventually_all_finset _).mpr fun a ha ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht ha
      have hp : 0 < (↑(d * t) : ℤ) := by
        exact_mod_cast Nat.mul_pos (by omega : 0 < d) (by omega : 0 < t)
      exact (tendsto_zero_iff_norm_tendsto_zero.mp
        (marginal_tendsto_zero ι hq a n _ (ih a (by omega) _ hp))).eventually_le_const
          (by norm_num)
    have hy' : ∀ᶠ i in atTop, ∀ t ∈ Finset.range 6, ∀ a ∈ Finset.range n,
        ‖A 0 (2 * a + 2) (↑(d * t) : ℤ) i‖ ≤ 1 / (10000 * (n + 1 : ℝ)) := by
      refine (eventually_all_finset _).mpr fun t _ ↦ (eventually_all_finset _).mpr fun a ha ↦ ?_
      exact (tendsto_zero_iff_norm_tendsto_zero.mp
        (hy a (Finset.mem_range.mp ha) _)).eventually_le_const (by positivity)
    refine no_unit ι hq (r + 2) n d ?_ (hs.mem_toFinset.mp hj)
    filter_upwards [hb 3 (by decide), hb 5 (by decide), hl, hy', eventually_gt_atTop 0,
      (tower_growth K).eventually (eventually_ge_atTop (50000 * (1 + 5 * (d : ℝ))))] with
      i h₃ h₅ hL hY hi hq'
    have he := extension_card hq hi.ne'
    have : Fact (ringChar (L i) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four he⟩
    rw [norm_extension ι _ _ _ hi.ne'] at h₃ h₅ ⊢
    refine strip_push ι he r n d (by omega)
      (by rw [ext_card hi.ne', Nat.cast_pow]; exact hq') ?_ ?_ h₃ h₅
    · intro t ht a ha
      rw [← norm_extension ι _ _ _ hi.ne']
      exact hY t (Finset.mem_range.mpr (by omega)) a (Finset.mem_range.mpr ha)
    intro t ht a ha
    rw [← norm_extension ι _ _ _ hi.ne']
    exact hL t ht a ha

private lemma strip_decay (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) (hj : j ≠ 0)
    (hy : ∀ r < min m n, ∀ t : ℤ, Tendsto (fun i ↦ A 0 (2 * r + 2) t i) atTop (𝓝 0))
    (hlow : ∀ a ≤ 1, ∀ t : ℤ, 0 < t → Tendsto (fun i ↦ A a (min m n) t i) atTop (𝓝 0)) :
    Tendsto (fun i ↦ A m n j i) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht := tendsto_zero_iff_norm_tendsto_zero.mp (marginal_tendsto_zero ι hq
    (max m n) (min m n) |j| (strip_no_unit_pos ι hq _ _ hy hlow _ (abs_pos.mpr hj)))
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with i hi
  have he := extension_card hq hi.ne'
  have : Fact (ringChar (L i) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four he⟩
  rw [norm_extension ι _ _ _ hi.ne', norm_extension ι _ _ _ hi.ne']
  have ha (a b : ℕ) : sumTrace ι (marginalTerms (L i) ι a b |j|) 1 =
      sumTrace ι (marginalTerms (L i) ι a b j) 1 := by
    rcases le_total 0 j with h | h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h, sumTrace_marginalTerms_neg ι he]
  rw [ha]
  rcases le_total m n with h | h
  · rw [max_eq_right h, min_eq_left h, sumTrace_marginalTerms_comm ι he]
  rw [max_eq_left h, min_eq_right h]

/-- On either strip of width two, every nonzero Jacobi frequency dies over extensions.
The two axes and the tests with one extra quadratic twist are included in every degree. -/
theorem marginal_tendsto_zero_of_min_le_one (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    (hm : min m n ≤ 1) (hj : j ≠ 0) :
    Tendsto (fun i ↦ A m n j i) atTop (𝓝 0) := by
  exact strip_decay ι hq m n j hj
    (fun r hr t ↦ low_decay ι hq _ _ t (by omega) (by omega))
    (fun a ha t ht ↦ low_decay ι hq _ _ t (by omega) (by omega))

/-- Every surviving root has modulus strictly below one in the same range. -/
theorem marginalSpectrum_lt_one_of_min_le_one (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    (hm : min m n ≤ 1) (hj : j ≠ 0) {z : ℂ} (hz : z ∈ (S₀ m n j).support) :
    ‖z‖ < 1 := by
  refine (marginalSpectrum_support ι hq m n j hz).2.lt_of_ne fun he ↦ ?_
  exact no_unit ι hq m n j ((tendsto_zero_iff_norm_tendsto_zero.mp
    (marginal_tendsto_zero_of_min_le_one ι hq m n j hm hj)).eventually_le_const
      (by norm_num)) ⟨z, hz, he⟩

/-- For fixed parameters on either strip the decay is exponential in the
extension degree. Neither constant here is asserted to be uniform. -/
theorem marginal_exponential_of_min_le_one (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    (hm : min m n ≤ 1) (hj : j ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∃ B : ℝ, ∀ i : ℕ, i ≠ 0 → ‖A m n j i‖ ≤ B * r ^ i := by
  classical
  let s := insert (0 : ℂ) (S₀ m n j).support
  obtain ⟨z, hz, hmax⟩ := s.exists_max_image norm (Finset.insert_nonempty _ _)
  have he : ‖z‖ < 1 := by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · norm_num
    exact marginalSpectrum_lt_one_of_min_le_one ι hq m n j hm hj hz
  obtain ⟨r, hr, hr'⟩ := exists_between he
  have hp := (norm_nonneg z).trans_lt hr
  refine ⟨r, hp, hr', (marginalSpectrum_radius_iff ι m n j hp).mp ?_⟩
  exact fun w hw ↦ (hmax w (Finset.mem_insert_of_mem hw)).trans hr.le

private lemma decay_swap (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    (hs : ∀ z ∈ (S₀ m n j).support, ‖z‖ < 1) :
    Tendsto (fun i ↦ A n m j i) atTop (𝓝 0) := by
  have h := marginal_tendsto_zero ι hq m n j (by
    rintro ⟨z, hz, he⟩
    exact (hs z hz).ne he)
  rw [tendsto_zero_iff_norm_tendsto_zero] at h ⊢
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with i hi
  have he := extension_card hq hi.ne'
  have : Fact (ringChar (L i) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four he⟩
  rw [norm_extension ι _ _ _ hi.ne', norm_extension ι _ _ _ hi.ne',
    sumTrace_marginalTerms_comm ι he]

private lemma spectrum_swap (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    (hs : ∀ z ∈ (S₀ m n j).support, ‖z‖ < 1) : ∀ z ∈ (S₀ n m j).support, ‖z‖ < 1 := by
  intro z hz
  refine (marginalSpectrum_support ι hq n m j hz).2.lt_of_ne fun he ↦ ?_
  have h := tendsto_zero_iff_norm_tendsto_zero.mp (decay_swap ι hq m n j hs)
  exact no_unit ι hq n m j (h.eventually_le_const (by norm_num)) ⟨z, hz, he⟩

/-- Nonzero phases in every bidegree reduce to even tests on just one axis
at phase zero. The largest test needed has degree twice the smaller index. -/
theorem marginalSpectrum_lt_one_of_even_axis (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    (hj : j ≠ 0)
    (ha : ∀ r : ℕ, 2 ≤ r → r ≤ min m n → ∀ z ∈ (S₀ (2 * r) 0 0).support, ‖z‖ < 1)
    {z : ℂ} (hz : z ∈ (S₀ m n j).support) : ‖z‖ < 1 := by
  have hy (r : ℕ) (hr : r < min m n) (t : ℤ) :
      Tendsto (fun i ↦ A 0 (2 * r + 2) t i) atTop (𝓝 0) := by
    by_cases ht : t = 0
    · subst t
      by_cases hr' : r = 0
      · exact low_decay ι hq _ _ _ (by omega) (by omega)
      rw [show 2 * r + 2 = 2 * (r + 1) by omega]
      exact decay_swap ι hq _ _ _ (ha (r + 1) (by omega) (by omega))
    exact marginal_tendsto_zero_of_min_le_one ι hq _ _ t (by omega) ht
  have h := strip_decay ι hq m n j hj hy (fun a ha t ht ↦
    marginal_tendsto_zero_of_min_le_one ι hq _ _ t (by omega) ht.ne')
  refine (marginalSpectrum_support ι hq m n j hz).2.lt_of_ne fun he ↦ ?_
  exact no_unit ι hq m n j ((tendsto_zero_iff_norm_tendsto_zero.mp h).eventually_le_const
    (by norm_num)) ⟨z, hz, he⟩

end Strip

section CubicZero

private lemma cubic_polys (x y : ℝ) :
    realTest 3 0 x y = x ^ 3 - 2 * x ∧ realTest 2 1 x y = (x ^ 2 - 1) * y ∧
    realTest 1 2 x y = (y ^ 2 - 1) * x ∧ realTest 2 0 x y = x ^ 2 - 1 ∧
    realTest 0 2 x y = y ^ 2 - 1 ∧ realTest 1 1 x y = x * y ∧
    realTest 1 0 x y = x ∧ realTest 0 1 x y = y := by
  have h : uVal 3 x = x ^ 3 - 2 * x := by
    rw [u_step 1]
    norm_num [uVal, U_two]
    ring
  unfold uVal at h
  norm_num at h
  norm_num [realTest, U_two, h]
  repeat' first | constructor | ring1

private lemma cubic_zero_small {I : Type} [Fintype I] (x y : I → ℝ) (hx : ∀ i, |x i| ≤ 2)
    (R : ℕ → ℕ → ℝ) (hr : ∀ a b, R a b = ∑ i, realTest a b (x i) (y i))
    (hc : R 1 2 = R 2 1) (hx₁ : R 1 0 = 0) (hy₁ : R 0 1 = 0)
    (hx₂ : R 2 0 ≤ Fintype.card I / (100 : ℝ)) (hy₂ : R 0 2 ≤ Fintype.card I / (100 : ℝ))
    (hxy : R 1 1 ≤ Fintype.card I / (100 : ℝ)) :
    |R 3 0| ≤ Fintype.card I * (8 / 5 : ℝ) ∧ |R 2 1| ≤ Fintype.card I * (8 / 5 : ℝ) := by
  let N : ℝ := Fintype.card I
  have hp : 0 ≤ N := by unfold N; positivity
  have ht : |R 3 0 + R 1 0 / 4| ≤ 3 / 2 * N + R 2 0 := by
    rw [hr, hr, hr, show 3 / 2 * N = ∑ _i : I, (3 / 2 : ℝ) by simp [N, mul_comm],
      Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    obtain ⟨ha, _, _, hb, _, _, hc, _⟩ := cubic_polys (x i) (y i)
    rw [ha, hb, hc]
    obtain ⟨hl, hu⟩ := abs_le.mp (hx i)
    apply abs_le.mpr
    constructor
    · linarith [mul_nonneg (show 0 ≤ 2 + x i by linarith) (sq_nonneg (x i - 1/2))]
    linarith [mul_nonneg (show 0 ≤ 2 - x i by linarith) (sq_nonneg (x i + 1/2))]
  have hs : |R 3 0 + 4 * R 2 1 + 4 * R 1 2 + 6 * R 1 0 + 4 * R 0 1| ≤
      10 * N + 2 * R 2 0 + 8 * R 0 2 + 8 * R 1 1 := by
    simp only [hr, show 10 * N = ∑ _i : I, (10 : ℝ) by simp [N, mul_comm],
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    obtain ⟨ha, hb, hc, hd, he, hf, hg, hh⟩ := cubic_polys (x i) (y i)
    rw [ha, hb, hc, hd, he, hf, hg, hh]
    convert mul_le_mul_of_nonneg_right (hx i) (sq_nonneg (x i + 2 * y i)) using 1
    · rw [← abs_of_nonneg (sq_nonneg (x i + 2 * y i)), ← abs_mul]
      congr 1
      ring
    ring
  unfold N at ht hs hp
  constructor
  · linarith only [ht, hx₁, hx₂, hp, show |R 3 0 + R 1 0 / 4| = |R 3 0| by rw [hx₁]; ring_nf]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp ht, abs_le.mp hs, hx₁, hy₁, hc, hp, hx₂, hy₂, hxy]

private lemma real_zero_average [DecidableEq K] [Fintype (MulChar K ℂ)]
    (hq : q % 4 = 1) (a b : ℕ) :
    ((∑ η : MulChar K ℂ, realTest a b (mellinSignedSum K hq η).re
      (mellinSignedSum K hq (η * χ)).re : ℝ) : ℂ) =
      Fintype.card (MulChar K ℂ) * sumTrace ι (M a b 0) 1 := by
  simpa using real_test_average ι hq a b 0

private lemma joint_plus (x y : ℝ) (hx : |x| ≤ 2) :
    |x ^ 3 + 2 * (x ^ 2 - 1) * y + (y ^ 2 - 1) * x - 3 * x / 4| ≤
      7 / 2 + (x ^ 2 - 1) + 2 * (y ^ 2 - 1) + 3 * (x * y) := by
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  apply abs_le.mpr
  constructor
  · linarith only [mul_nonneg (show 0 ≤ 2 + x by linarith) (sq_nonneg (x + y - 1/2))]
  linarith only [mul_nonneg (show 0 ≤ 2 - x by linarith) (sq_nonneg (x + y + 1/2))]

private lemma joint_minus (x y : ℝ) (hx : |x| ≤ 2) (hy : |y| ≤ 2) :
    |4 * x ^ 3 + 4 * y ^ 3 - 8 * (x ^ 2 * y) - 8 * (y ^ 2 * x)| ≤
      20 + 10 * (x ^ 2 - 1) + 10 * (y ^ 2 - 1) - 4 * (x * y) := by
  have h (u : ℝ) (hu : |u| ≤ 2) : 0 ≤ u ^ 2 * (4 - u ^ 2) := by
    have h' := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs] at h'
    exact mul_nonneg (sq_nonneg _) (by linarith)
  apply abs_le.mpr
  constructor
  · linarith only [h x hx, h y hy, sq_nonneg (x ^ 2 - y ^ 2 + 2 * (x - y)),
      sq_nonneg (x * y - (x + y))]
  linarith only [h x hx, h y hy, sq_nonneg (x ^ 2 - y ^ 2 - 2 * (x - y)),
    sq_nonneg (x * y + (x + y))]

private lemma joint_small {I : Type} [Fintype I] (x y : I → ℝ)
    (hx : ∀ i, |x i| ≤ 2) (hy : ∀ i, |y i| ≤ 2)
    (R : ℕ → ℕ → ℝ) (hr : ∀ a b, R a b = ∑ i, realTest a b (x i) (y i))
    (hc : ∀ a b, R a b = R b a) (hx₁ : R 1 0 = 0)
    (hx₂ : R 2 0 ≤ Fintype.card I / (100 : ℝ))
    (hxy : |R 1 1| ≤ Fintype.card I / (100 : ℝ)) :
    |R 3 0| ≤ Fintype.card I * (9 / 10 : ℝ) ∨ |R 2 1| ≤ Fintype.card I * (9 / 10 : ℝ) := by
  let N : ℝ := Fintype.card I
  have hp : 0 ≤ N := by unfold N; positivity
  have ht : |R 3 0 + 2 * R 2 1 + R 1 2 + 5 / 4 * R 1 0| ≤
      7 / 2 * N + R 2 0 + 2 * R 0 2 + 3 * R 1 1 := by
    simp only [hr, show 7 / 2 * N = ∑ _i : I, (7 / 2 : ℝ) by simp [N, mul_comm],
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    obtain ⟨ha, hb, hc, hd, he, hf, hg, _⟩ := cubic_polys (x i) (y i)
    rw [ha, hb, hc, hd, he, hf, hg]
    convert joint_plus (x i) (y i) (hx i) using 2
    ring
  have hs : |4 * R 3 0 + 4 * R 0 3 - 8 * R 2 1 - 8 * R 1 2| ≤
      20 * N + 10 * R 2 0 + 10 * R 0 2 - 4 * R 1 1 := by
    simp only [hr, show 20 * N = ∑ _i : I, (20 : ℝ) by simp [N, mul_comm],
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    obtain ⟨ha, hb, hc, hd, he, hf, _, _⟩ := cubic_polys (x i) (y i)
    have he' : realTest 0 3 (x i) (y i) = realTest 3 0 (y i) (x i) := mul_comm _ _
    rw [ha, hb, hc, hd, he, hf, he', (cubic_polys (y i) (x i)).1]
    convert joint_minus (x i) (y i) (hx i) (hy i) using 2
    ring
  rw [hc 1 2, hc 0 2, hx₁] at ht
  rw [hc 0 3, hc 1 2, hc 0 2] at hs
  unfold N at ht hs hp
  by_contra! hn
  rcases lt_abs.mp hn.1 with h | h <;> rcases lt_abs.mp hn.2 with h' | h' <;>
    linarith only [h, h', abs_le.mp ht, abs_le.mp hs, hx₂, abs_le.mp hxy, hp]

private lemma higher_polys (x y : ℝ) :
    realTest 4 0 x y = x ^ 4 - 3 * x ^ 2 + 1 ∧
    realTest 5 0 x y = x ^ 5 - 4 * x ^ 3 + 3 * x := by
  change uVal 4 x * uVal 0 y = _ ∧ uVal 5 x * uVal 0 y = _
  rw [u_step 3, u_step 2, u_step 1, u_step 0]
  norm_num [uVal]
  constructor <;> ring

private lemma axis_small {I : Type} [Fintype I] (x y : I → ℝ) (hx : ∀ i, |x i| ≤ 2)
    (R : ℕ → ℕ → ℝ) (hr : ∀ a b, R a b = ∑ i, realTest a b (x i) (y i))
    (hc : ∀ a b, R a b = R b a) (hx₁ : R 1 0 = 0)
    (hx₂ : R 2 0 ≤ Fintype.card I / (100 : ℝ))
    (hxy : R 1 1 ≤ Fintype.card I / (100 : ℝ))
    (h₄ : R 4 0 ≤ Fintype.card I / (100 : ℝ))
    (h₅ : |R 5 0| ≤ Fintype.card I / (100 : ℝ)) :
    |R 3 0| ≤ Fintype.card I * (99 / 100 : ℝ) ∧
      (|R 3 0| ≤ Fintype.card I / (100 : ℝ) →
        |R 2 1| ≤ Fintype.card I * (99 / 100 : ℝ)) := by
  let N : ℝ := Fintype.card I
  have hp : 0 ≤ N := by unfold N; positivity
  have ht : |R 5 0 + 7 * R 3 0 + 8 * R 1 0| ≤ 6 * N + 4 * R 4 0 + 8 * R 2 0 := by
    simp only [hr, show 6 * N = ∑ _i : I, (6 : ℝ) by simp [N, mul_comm],
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    obtain ⟨ha, _, _, hb, _, _, hd, _⟩ := cubic_polys (x i) (y i)
    obtain ⟨he, hf⟩ := higher_polys (x i) (y i)
    rw [ha, hb, hd, he, hf]
    obtain ⟨hl, hu⟩ := abs_le.mp (hx i)
    apply abs_le.mpr
    constructor
    · linarith only [mul_nonneg (show 0 ≤ 2 + x i by linarith)
        (sq_nonneg (x i ^ 2 + x i - 1))]
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (x i ^ 2 - x i - 1))]
  have hs : |2 * R 3 0 + 2 * R 0 3 - 6 * R 2 1 - 6 * R 1 2 - 2 * R 1 0 - 2 * R 0 1| ≤
      10 * N + R 4 0 + R 0 4 + 6 * R 2 0 + 6 * R 0 2 + 2 * R 1 1 := by
    simp only [hr, show 10 * N = ∑ _i : I, (10 : ℝ) by simp [N, mul_comm],
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have e (k : ℕ) : realTest 0 k (x i) (y i) = realTest k 0 (y i) (x i) := mul_comm _ _
    obtain ⟨ha, hb, hc, hd, he, hf, hg, hh⟩ := cubic_polys (x i) (y i)
    rw [ha, hb, hc, hd, he, hf, hg, hh, e 3, e 4, (cubic_polys (y i) (x i)).1,
      (higher_polys (x i) (y i)).1, (higher_polys (y i) (x i)).1]
    apply abs_le.mpr
    constructor
    · linarith only [sq_nonneg (x i ^ 2 - y i ^ 2 + (x i - y i)),
        sq_nonneg (x i * y i - (x i + y i))]
    linarith only [sq_nonneg (x i ^ 2 - y i ^ 2 - (x i - y i)),
      sq_nonneg (x i * y i + (x i + y i))]
  rw [hc 0 3, hc 1 2, hc 0 1, hc 0 4, hc 0 2] at hs
  unfold N at ht hs hp
  constructor
  · apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp ht, abs_le.mp h₅, h₄, hx₁, hx₂, hp]
  intro h₃
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp hs, abs_le.mp h₃, h₄, hx₁, hx₂, hxy, hp]

private lemma cubic_zero_bounds (hq : q % 4 = 1) (hQ : 500 ≤ Real.sqrt q) :
    (‖sumTrace ι (M 3 0 0) 1‖ ≤ 8 / 5 ∧ ‖sumTrace ι (M 2 1 0) 1‖ ≤ 8 / 5) ∧
    (‖sumTrace ι (M 3 0 0) 1‖ ≤ 9 / 10 ∨ ‖sumTrace ι (M 2 1 0) 1‖ ≤ 9 / 10) ∧
    (‖sumTrace ι (M 4 0 0) 1‖ ≤ 1 / 100 → ‖sumTrace ι (M 5 0 0) 1‖ ≤ 1 / 100 →
      ‖sumTrace ι (M 3 0 0) 1‖ ≤ 99 / 100 ∧
      (‖sumTrace ι (M 3 0 0) 1‖ ≤ 1 / 100 → ‖sumTrace ι (M 2 1 0) 1‖ ≤ 99 / 100)) := by
  classical
  let := Fintype.ofFinite (MulChar K ℂ)
  let x (η : MulChar K ℂ) := (mellinSignedSum K hq η).re
  let y (η : MulChar K ℂ) := x (η * χ)
  let R (a b : ℕ) := ∑ η, realTest a b (x η) (y η)
  let N : ℝ := Fintype.card (MulChar K ℂ)
  have hp : 0 < N := by unfold N; positivity
  have hr (a b : ℕ) : |R a b| = N * ‖sumTrace ι (M a b 0) 1‖ := by
    have h := congrArg norm (real_zero_average ι hq a b)
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_natCast] at h
    exact h
  have hc (a b : ℕ) : R a b = R b a := by
    apply Complex.ofReal_injective
    exact (real_zero_average ι hq a b).trans (by
      rw [sumTrace_marginalTerms_comm ι hq, ← real_zero_average ι hq])
  have hl (a b : ℕ) (h : a + b = 2) : |R a b| ≤ N / 100 := by
    rw [hr, ← mul_one_div]
    refine mul_le_mul_of_nonneg_left ((norm_quadratic_sumTrace ι hq a b 0 h).trans ?_) hp.le
    norm_num
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h₁ : R 1 0 = 0 := by
    rw [← abs_eq_zero, hr, sumTrace_marginalTerms_first, norm_zero, mul_zero]
  have hx (η : MulChar K ℂ) : |x η| ≤ 2 :=
    (Complex.abs_re_le_norm _).trans (norm_mellinSignedSum_le_two hq η)
  have hl' (a b : ℕ) (h : a + b = 2) := (le_abs_self _).trans (hl a b h)
  have small (a : ℕ) (h : ‖sumTrace ι (M a 0 0) 1‖ ≤ 1 / 100) : |R a 0| ≤ N / 100 := by
    rw [hr, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left h hp.le
  constructor
  · obtain ⟨ha, hb⟩ := cubic_zero_small x y hx R (fun _ _ ↦ rfl) (hc 1 2) h₁
      ((hc 0 1).trans h₁) (hl' 2 0 rfl) (hl' 0 2 rfl) (hl' 1 1 rfl)
    rw [hr] at ha hb
    exact ⟨(mul_le_mul_iff_right₀ hp).mp ha, (mul_le_mul_iff_right₀ hp).mp hb⟩
  constructor
  · have hh := joint_small x y hx (fun η ↦ hx (η * χ)) R (fun _ _ ↦ rfl) hc h₁
      (hl' 2 0 rfl) (hl 1 1 rfl)
    rw [hr, hr] at hh
    exact hh.imp (mul_le_mul_iff_right₀ hp).mp (mul_le_mul_iff_right₀ hp).mp
  intro h₄ h₅
  obtain ⟨ha, hb⟩ := axis_small x y hx R (fun _ _ ↦ rfl) hc h₁ (hl' 2 0 rfl) (hl' 1 1 rfl)
    ((le_abs_self _).trans (small 4 h₄)) (small 5 h₅)
  rw [hr] at ha
  refine ⟨(mul_le_mul_iff_right₀ hp).mp ha, fun h₃ ↦ ?_⟩
  have h := hb (small 3 h₃)
  rw [hr] at h
  exact (mul_le_mul_iff_right₀ hp).mp h

/-- The third moments are separated from two even with the trivial phase.
For the cross term use the second moment of the sum of the two coordinates
with coefficients one and two. -/
theorem norm_cubic_zero_le (hq : q % 4 = 1) (m n : ℕ) (hm : m + n = 3)
    (hQ : 500 ≤ Real.sqrt q) : ‖sumTrace ι (M m n 0) 1‖ ≤ 8 / 5 := by
  obtain ⟨ha, hb⟩ := (cubic_zero_bounds ι hq hQ).1
  rcases (by omega : m = 3 ∧ n = 0 ∨ m = 2 ∧ n = 1 ∨ m = 1 ∧ n = 2 ∨ m = 0 ∧ n = 3)
    with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ha
  · exact hb
  · rwa [sumTrace_marginalTerms_comm ι hq]
  rwa [sumTrace_marginalTerms_comm ι hq]

/-- The two cubic moments cannot both approach absolute value one.
The two signs of their relative product require different polynomial inequalities. -/
theorem cubic_zero_separation (hq : q % 4 = 1) (hQ : 500 ≤ Real.sqrt q) :
    ‖sumTrace ι (M 3 0 0) 1‖ ≤ 9 / 10 ∨ ‖sumTrace ι (M 2 1 0) 1‖ ≤ 9 / 10 := by
  exact (cubic_zero_bounds ι hq hQ).2.1

end CubicZero

section Peripheral

/-- A finite change in the terms does not change the Cesàro limit. -/
private lemma mean_le {f g : ℕ → ℝ} {a b : ℝ}
    (hf : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, f i) atTop (𝓝 a))
    (hg : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, g i) atTop (𝓝 b))
    (he : ∀ᶠ i in atTop, f i ≤ g i) : a ≤ b := by
  have h : Tendsto (fun i ↦ max (f i - g i) 0) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he] with i hi
    exact (max_eq_right (sub_nonpos.mpr hi)).symm
  rw [← sub_nonpos]
  refine le_of_tendsto_of_tendsto (hf.sub hg) h.cesaro (Eventually.of_forall fun N ↦ ?_)
  dsimp only
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ le_max_left _ _) (by positivity)

private lemma oscillation (t : ℂ) (ht : ‖t‖ = 1) (hne : t ≠ 1)
    (c : ℝ) (hc : c ^ 2 = 1) :
    ¬ ∀ᶠ i : ℕ in atTop, c * (t ^ i).re ≤ 9 / 20 := by
  intro hu
  let f (i : ℕ) := ((t ^ 2) ^ i).re
  let g (i : ℕ) := ((-(11 / 10 * c : ℝ) : ℂ) * t ^ i).re - 1 / 10
  have hf : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, f i)
      atTop (𝓝 (if t ^ 2 = 1 then 1 else 0)) := by
    simpa only [f, one_mul, Complex.one_re] using
      mean_geometric 1 (t ^ 2) (by rw [norm_pow, ht, one_pow])
  have hg : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, g i)
      atTop (𝓝 (0 - 1 / 10)) := by
    have h := mean_geometric (-(11 / 10 * c : ℝ) : ℂ) t ht.le
    rw [ite_eq_right hne] at h
    simpa only [g, Finset.sum_sub_distrib, mul_sub] using
      h.sub (tendsto_const_nhds (x := (1 / 10 : ℝ)) (f := atTop (α := ℕ))).cesaro
  suffices h : (if t ^ 2 = 1 then (1 : ℝ) else 0) ≤ 0 - 1 / 10 by split at h <;> norm_num at h
  refine mean_le hf hg ?_
  filter_upwards [hu] with i hi
  have hnorm : ‖t ^ i‖ = 1 := by rw [norm_pow, ht, one_pow]
  have hs : (t ^ i).re ^ 2 + (t ^ i).im ^ 2 = 1 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hnorm, one_pow]
  have ha : -1 ≤ c * (t ^ i).re := by
    nlinarith [show (c * (t ^ i).re) ^ 2 ≤ 1 by
      rw [mul_pow, hc, one_mul]; linarith [sq_nonneg (t ^ i).im]]
  have hb := mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 1 + c * (t ^ i).re by linarith)
  unfold f g
  rw [← pow_mul, mul_comm 2, pow_mul, sq, Complex.mul_re, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im, neg_zero,
    zero_mul, sub_zero]
  linear_combination 2 * hb - hs - 2 * (t ^ i).re ^ 2 * hc

private lemma two_roots (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hne : z ≠ w)
    (a b : ℤ) (ha : |a| = 1) (hb : |b| = 1) :
    ¬ ∀ᶠ i : ℕ in atTop, ‖(a : ℂ) * z ^ i + (b : ℂ) * w ^ i‖ ≤ 17 / 10 := by
  intro h
  have ha' : (a : ℝ) ^ 2 = 1 := by
    rw [← sq_abs, show |(a : ℝ)| = 1 by exact_mod_cast ha, one_pow]
  have hb' : (b : ℝ) ^ 2 = 1 := by
    rw [← sq_abs, show |(b : ℝ)| = 1 by exact_mod_cast hb, one_pow]
  have hw' : w * star w = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
    norm_num
  refine oscillation (z * star w) (by rw [norm_mul, norm_star, hz, hw, one_mul])
    (fun e ↦ hne (mul_right_cancel₀ (show star w ≠ 0 by
      rw [← norm_pos_iff, norm_star, hw]; norm_num) (e.trans hw'.symm)))
    (a * (b : ℝ)) (by rw [mul_pow, ha', hb', one_mul]) ?_
  filter_upwards [h] with i hi
  have hh := pow_le_pow_left₀ (norm_nonneg _) hi 2
  have he : (a : ℂ) * z ^ i * star ((b : ℂ) * w ^ i) =
      ((a : ℝ) * (b : ℝ) : ℝ) * (z * star w) ^ i := by
    simp only [star_mul', star_pow, star_intCast, Complex.ofReal_mul, Complex.ofReal_intCast,
      mul_pow]
    ring
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, norm_mul, norm_mul, norm_pow, norm_pow,
    Complex.norm_intCast, Complex.norm_intCast, hz, hw, ← Complex.star_def, he,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hh
  simp only [one_pow, mul_one, sq_abs, ha', hb'] at hh
  linarith

private def unitRoots (c : ℂ →₀ ℤ) : Finset ℂ := c.support.filter fun z ↦ ‖z‖ = 1

private lemma unit_approx (c : ℂ →₀ ℤ) (h : ∀ z ∈ c.support, ‖z‖ ≤ 1) :
    Tendsto (fun i : ℕ ↦ (∑ z ∈ c.support, (c z : ℂ) * z ^ i) -
      ∑ z ∈ unitRoots c, (c z : ℂ) * z ^ i) atTop (𝓝 0) := by
  have hs : unitRoots c ⊆ c.support := Finset.filter_subset _ _
  simp_rw [← Finset.sum_sdiff_eq_sub hs]
  rw [← show (∑ _z ∈ c.support \ unitRoots c, (0 : ℂ)) = 0 by simp]
  refine tendsto_finsetSum _ fun z hz ↦ ?_
  obtain ⟨hz, hn⟩ := Finset.mem_sdiff.mp hz
  have ht := (h z hz).lt_of_ne fun he ↦ hn (Finset.mem_filter.mpr ⟨hz, he⟩)
  simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ht).const_mul (c z : ℂ)

private lemma unit_count (c : ℂ →₀ ℤ) (h : ∀ z ∈ c.support, ‖z‖ ≤ 1)
    (hb : ∀ᶠ i : ℕ in atTop, ‖∑ z ∈ c.support, (c z : ℂ) * z ^ i‖ ≤ 8 / 5) :
    (unitRoots c).card ≤ 1 ∧ ∀ z ∈ unitRoots c, |c z| = 1 := by
  have he : ∑ z ∈ unitRoots c, (c z : ℝ) ^ 2 ≤ (8 / 5 : ℝ) ^ 2 := by
    refine mean_le (mean_square c.support c h)
      (tendsto_const_nhds (x := (8 / 5 : ℝ) ^ 2) (f := atTop (α := ℕ))).cesaro ?_
    filter_upwards [hb] with i hi
    exact pow_le_pow_left₀ (norm_nonneg _) hi 2
  have hm (z : ℂ) (hz : z ∈ unitRoots c) : |c z| = 1 := by
    have hz' := Int.one_le_abs (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hz).1)
    by_contra hn
    have hp : (2 : ℝ) ≤ |(c z : ℝ)| := by exact_mod_cast (by omega : 2 ≤ |c z|)
    have hi := (Finset.single_le_sum (f := fun w ↦ (c w : ℝ) ^ 2)
      (fun _ _ ↦ sq_nonneg _) hz).trans he
    nlinarith [sq_abs (c z : ℝ)]
  refine ⟨?_, hm⟩
  have ht : ((unitRoots c).card : ℝ) ≤ (8 / 5 : ℝ) ^ 2 := by
    refine le_trans ?_ he
    simpa using (Finset.sum_le_sum (s := unitRoots c) (f := fun _ ↦ (1 : ℝ))
      (g := fun z ↦ (c z : ℝ) ^ 2) fun z hz ↦ by
        rw [← sq_abs, show |(c z : ℝ)| = 1 by exact_mod_cast hm z hz, one_pow])
  by_contra hn
  have h₃ : (unitRoots c).card < 3 := by
    exact_mod_cast (show ((unitRoots c).card : ℝ) < 3 by linarith)
  obtain ⟨z, w, hne, hzw⟩ := Finset.card_eq_two.mp (by omega : (unitRoots c).card = 2)
  have hz : z ∈ unitRoots c := by simp [hzw]
  have hw : w ∈ unitRoots c := by simp [hzw]
  refine two_roots z w (Finset.mem_filter.mp hz).2 (Finset.mem_filter.mp hw).2 hne
    (c z) (c w) (hm z hz) (hm w hw) ?_
  have hsmall := (tendsto_zero_iff_norm_tendsto_zero.mp
    (unit_approx c h)).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 10)
  filter_upwards [hb, hsmall] with i hi hs
  rw [hzw, Finset.sum_insert (by simpa using hne), Finset.sum_singleton, norm_sub_rev] at hs
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add hs hi).trans (by norm_num))

private lemma single_real (u : ℕ → ℂ) (hu : ∀ᶠ i in atTop, star (u i) = u i)
    (a : ℂ) (ha : ‖a‖ = 1) (z : ℂ) (hz : ‖z‖ = 1)
    (h : Tendsto (fun i ↦ u i - a * z ^ i) atTop (𝓝 0)) : z = 1 ∨ z = -1 := by
  let d (i : ℕ) := a * z ^ i - star (a * z ^ i)
  have hd : Tendsto d atTop (𝓝 0) := by
    have ht := h.star.sub h
    rw [star_zero, sub_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hu] with i hi
    change star (u i - a * z ^ i) - (u i - a * z ^ i) = a * z ^ i - star (a * z ^ i)
    rw [star_sub, hi]
    ring
  have ht := ((hd.comp (tendsto_add_atTop_nat 1)).sub (hd.mul_const (star z))).norm
  rw [zero_mul, sub_zero, norm_zero] at ht
  have he : Tendsto (fun _ : ℕ ↦ ‖z - star z‖) atTop (𝓝 0) := by
    refine ht.congr fun i ↦ ?_
    change ‖d (i + 1) - d i * star z‖ = _
    rw [show d (i + 1) - d i * star z = (a * z ^ i) * (z - star z) by
      unfold d; rw [pow_succ, ← mul_assoc, star_mul']; ring,
      norm_mul, norm_mul, norm_pow, ha, hz, one_pow, one_mul, one_mul]
  have hs := sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds he))
  apply sq_eq_one_iff.mp
  rw [sq, show z * z = z * star z from congrArg (z * ·) hs, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, hz]
  norm_num

private lemma real_sumTrace_zero (hq : q % 4 = 1) (m n : ℕ) :
    star (sumTrace ι (M m n 0) 1) = sumTrace ι (M m n 0) 1 := by
  classical
  let := Fintype.ofFinite (MulChar K ℂ)
  apply mul_left_cancel₀ (by positivity : (Fintype.card (MulChar K ℂ) : ℂ) ≠ 0)
  have h := real_zero_average ι hq m n
  calc
    _ = star ((Fintype.card (MulChar K ℂ) : ℂ) * sumTrace ι (M m n 0) 1) := by
      rw [star_mul', star_natCast]
    _ = _ := by rw [← h, Complex.star_def, Complex.conj_ofReal]

/-- In the four cubic cases the trivial phase can leave at most one simple root
on the unit circle. Such a root has to be a sign. -/
theorem cubic_zero_unit_spectrum (hq : q % 4 = 1) (m n : ℕ) (hm : m + n = 3)
    {z : ℂ} (hz : z ∈ (S₀ m n 0).support) (hu : ‖z‖ = 1) :
    (z = 1 ∨ z = -1) ∧ |(S₀ m n 0) z| = 1 ∧
      ∀ w ∈ (S₀ m n 0).support, w ≠ z → ‖w‖ < 1 := by
  let c := S₀ m n 0
  let f (i : ℕ) := ∑ w ∈ c.support, (c w : ℂ) * w ^ i
  have hs (w : ℂ) (hw : w ∈ c.support) : ‖w‖ ≤ 1 :=
    (marginalSpectrum_support ι hq m n 0 hw).2
  have he (i : ℕ) : f i = A m n 0 i := by
    unfold f c
    rw [← marginalSpectrum_powers, hm]
    norm_num
  have hb : ∀ᶠ i in atTop, ‖f i‖ ≤ 8 / 5 := by
    filter_upwards [eventually_gt_atTop 0, (tower_growth K).eventually
      (eventually_ge_atTop 500)] with i hi hq'
    have h₁ := extension_card hq hi.ne'
    have : Fact (ringChar (L i) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four h₁⟩
    rw [he, norm_extension ι _ _ _ hi.ne']
    exact norm_cubic_zero_le ι h₁ m n hm (by rw [ext_card hi.ne', Nat.cast_pow]; exact hq')
  have hr : ∀ᶠ i in atTop, star (f i) = f i := by
    filter_upwards [eventually_gt_atTop 0] with i hi
    have h₁ := extension_card hq hi.ne'
    have : Fact (ringChar (L i) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four h₁⟩
    rw [he, combinationPowerTrace_extension ι hi.ne', star_mul', real_sumTrace_zero ι h₁,
      star_pow, star_pow, star_neg, star_one]
  obtain ⟨hc, ha⟩ := unit_count c hs hb
  have hz' : z ∈ unitRoots c := Finset.mem_filter.mpr ⟨hz, hu⟩
  have heq (w : ℂ) (hw : w ∈ unitRoots c) := Finset.card_le_one.mp hc w hw z hz'
  refine ⟨?_, ha z hz', fun w hw hn ↦ (hs w hw).lt_of_ne fun h ↦
    hn (heq w (Finset.mem_filter.mpr ⟨hw, h⟩))⟩
  refine single_real f hr (c z) (by rw [Complex.norm_intCast]; exact_mod_cast ha z hz') z hu ?_
  have ht := unit_approx c hs
  simpa only [Finset.eq_singleton_iff_unique_mem.mpr ⟨hz', heq⟩, Finset.sum_singleton] using ht

/-- For a cubic with zero phase, failure of decay would force the absolute moment
to converge to one along the entire extension tower. -/
theorem cubic_zero_norm_dichotomy (hq : q % 4 = 1) (m n : ℕ) (hm : m + n = 3) :
    (∀ z ∈ (S₀ m n 0).support, ‖z‖ < 1) ∨
      Tendsto (fun i ↦ ‖A m n 0 i‖) atTop (𝓝 1) := by
  classical
  by_cases hu : ∃ z ∈ (S₀ m n 0).support, ‖z‖ = 1
  · right
    obtain ⟨z, hz, he⟩ := hu
    obtain ⟨-, ha, hs⟩ := cubic_zero_unit_spectrum ι hq m n hm hz he
    have ht := unit_approx (S₀ m n 0) (fun w hw ↦ (marginalSpectrum_support ι hq m n 0 hw).2)
    have hr : unitRoots (S₀ m n 0) = {z} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨Finset.mem_filter.mpr ⟨hz, he⟩, fun w hw ↦ ?_⟩
      obtain ⟨hw, he⟩ := Finset.mem_filter.mp hw
      exact by_contra fun hn ↦ (hs w hw hn).ne he
    simp only [hr, Finset.sum_singleton, ← marginalSpectrum_powers, hm] at ht
    norm_num at ht
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm (fun i ↦ ?_) (tendsto_zero_iff_norm_tendsto_zero.mp ht)
    have he' : ‖((S₀ m n 0) z : ℂ) * z ^ i‖ = 1 := by
      rw [norm_mul, norm_pow, he, one_pow, mul_one, Complex.norm_intCast]
      exact_mod_cast ha
    rw [Real.norm_eq_abs, ← he']
    exact abs_norm_sub_norm_le _ _
  exact .inl fun z hz ↦ (marginalSpectrum_support ι hq m n 0 hz).2.lt_of_ne fun h ↦ hu ⟨z, hz, h⟩

end Peripheral

section JointCubic

/-- At least one symmetric pair of cubic tests has no surviving unit roots,
simultaneously for all phases. The choice of pair may depend on the base field. -/
theorem cubic_pair_decay (hq : q % 4 = 1) :
    (∀ j : ℤ, ∀ z ∈ (S₀ 3 0 j).support, ‖z‖ < 1) ∨
    (∀ j : ℤ, ∀ z ∈ (S₀ 2 1 j).support, ‖z‖ < 1) := by
  have lift (m n : ℕ) (hm : m + n = 3) (h : ∀ z ∈ (S₀ m n 0).support, ‖z‖ < 1) :
      ∀ j : ℤ, ∀ z ∈ (S₀ m n j).support, ‖z‖ < 1 := by
    intro j z hz
    by_cases hj : j = 0
    · exact h z (hj ▸ hz)
    exact cubic_spectrum_lt_one ι hq m n j hm hj hz
  rcases cubic_zero_norm_dichotomy ι hq 3 0 rfl with h | ha
  · exact .inl (lift 3 0 rfl h)
  rcases cubic_zero_norm_dichotomy ι hq 2 1 rfl with h | hb
  · exact .inr (lift 2 1 rfl h)
  exfalso
  have ht := (ha.eventually (lt_mem_nhds (by norm_num : (9 : ℝ) / 10 < 1))).and
    (hb.eventually (lt_mem_nhds (by norm_num : (9 : ℝ) / 10 < 1)))
  obtain ⟨i, ⟨h₁, h₂⟩, hi, hQ⟩ := (ht.and ((eventually_gt_atTop 0).and
    ((tower_growth K).eventually (eventually_ge_atTop 500)))).exists
  have he := extension_card hq hi.ne'
  have : Fact (ringChar (L i) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four he⟩
  change 9 / 10 < ‖A 3 0 0 i‖ at h₁
  change 9 / 10 < ‖A 2 1 0 i‖ at h₂
  rw [norm_extension ι _ _ _ hi.ne'] at h₁ h₂
  exact (cubic_zero_separation ι he (by rw [ext_card hi.ne', Nat.cast_pow]; exact hQ)).elim
    h₁.not_ge h₂.not_ge

end JointCubic

section RawEuler

private lemma cert_iterate {B : Kernel K 2} (hB : Step B 2)
    {C : WeilComplex K 2 (gmScheme K)} {s t : E} (hC : Certified (extFn C) s (s * (1 - t)))
    (m : ℕ) : Certified (extFn (iteratedMultConv (List.replicate m B) C))
      ((-2) ^ m * s) ((-2) ^ m * s * (1 - (m + t))) := by
  induction m with
  | zero => simpa [iteratedMultConv] using hC
  | succ m ih =>
    rw [List.replicate_succ]
    have hh := cert_congr (g := extFn (iteratedMultConv (B :: List.replicate m B) C))
      (hB ih) (fun n hn z ↦ (traceFunction_multConv _ _ hn z).symm)
    convert hh using 1 <;> push_cast <;> ring

private lemma cert_raw (m n : ℕ) (j : ℤ) :
    Certified (extFn (rawProduct K ι m n j))
      ((-1) ^ (m + n + j.natAbs) * 2 ^ (m + n))
      ((-1) ^ (m + n + j.natAbs) * 2 ^ (m + n) * (1 - (m + n + j.natAbs : E))) := by
  have hh := cert_iterate (step_legendre ι).1
    (cert_iterate (step_legendre ι).2 (cert_power (K := K) ι j j.natAbs) n) m
  unfold rawProduct phasePower
  convert hh using 1 <;> rw [show (-2 : E) = -1 * 2 by ring] <;> simp only [mul_pow, pow_add] <;>
    ring

/-- The Euler characteristic of the actual convolution before Chebyshev subtraction.
In particular the two cubic monomials have the same signed rank at one. -/
theorem stalkEuler_rawProduct (m n : ℕ) (j : ℤ) :
    stalkEuler (rawProduct K ι m n j) =
      (-1 : ℤ) ^ (m + n + j.natAbs) * 2 ^ (m + n) * (1 - (m + n + j.natAbs : ℤ)) := by
  classical
  obtain ⟨u, a, b, hp, _, hb, _, h₀, he⟩ := cert_raw (K := K) ι m n j 1
  obtain ⟨g, hg, h₁, hf⟩ := paired_at hp 1
  simp only [off, ite_true, zero_mul, sub_zero] at h₀
  obtain ⟨hs, hz⟩ := series_at (rawProduct K ι m n j) 1
  have h := hs.eq_zero (hg.add hb) (fun n hn ↦ by rw [hf n hn, (he n hn).2, sub_add_cancel])
  rw [hz, h₁, zero_add, h₀] at h
  change stalkEulerAt _ 1 = _
  exact_mod_cast h

/-- Away from one there is no drop in the alternating dimension of the raw product. -/
theorem stalkEulerAt_rawProduct_of_ne_one (m n : ℕ) (j : ℤ) {x : Kˣ} (hx : x ≠ 1) :
    stalkEulerAt (rawProduct K ι m n j) x =
      (-1 : ℤ) ^ (m + n + j.natAbs + 1) * 2 ^ (m + n) * (m + n + j.natAbs : ℤ) := by
  classical
  obtain ⟨u, a, b, hp, _, hb, _, h₀, he⟩ := cert_raw (K := K) ι m n j x
  obtain ⟨g, hg, h₁, hf⟩ := paired_at hp x
  obtain ⟨hs, hz⟩ := series_at (rawProduct K ι m n j) x
  have h := hs.eq_zero (hg.add hb) (fun n hn ↦ by rw [hf n hn, (he n hn).2, sub_add_cancel])
  rw [hz, h₁, zero_add, h₀, off, ite_eq_right hx] at h
  apply Int.cast_injective (α := E)
  rw [h]
  push_cast
  rw [← Int.natCast_natAbs, Int.cast_natCast]
  ring

end RawEuler

section RootTests

/-- Dedekind independence lets us apply an arbitrary function to every root of
a power sum, including power zero. Linearity keeps all cancellations intact. -/
theorem exists_power_test (φ : ℂ → ℂ) :
    ∃ F : (ℕ → ℂ) →ₗ[ℂ] ℂ, ∀ z : ℂ, F (fun i ↦ z ^ i) = φ z := by
  let v (z : ℂ) : Multiplicative ℕ →* ℂ :=
    { toFun := fun n ↦ z ^ n.toAdd
      map_one' := pow_zero _
      map_mul' := fun _ _ ↦ pow_add _ _ _ }
  have hv : Function.Injective v := by
    intro z w he
    simpa [v] using DFunLike.congr_fun he (Multiplicative.ofAdd 1)
  let w (z : ℂ) (i : ℕ) := z ^ i
  have hi : LinearIndependent ℂ w := (linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp v hv
  obtain ⟨g, hg⟩ := (Finsupp.linearCombination ℂ w).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨(Finsupp.linearCombination ℂ φ).comp g, fun z ↦ ?_⟩
  have he := LinearMap.congr_fun hg (Finsupp.single z 1)
  simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul,
    LinearMap.id_apply] at he
  change Finsupp.linearCombination ℂ φ (g (w z)) = _
  rw [he, Finsupp.linearCombination_single, one_smul]

private lemma test_trace (F : (ℕ → ℂ) →ₗ[ℂ] ℂ) (φ : ℂ → ℂ)
    (hf : ∀ z : ℂ, F (fun i ↦ z ^ i) = φ z) (V : FrobeniusModule.{1} E) :
    F (fun i ↦ ι (LinearMap.trace E _ (V.frobeniusEnd ^ i))) =
      (V.frobeniusEnd.charpoly.roots.map fun x ↦ φ (ι x)).sum := by
  simp_rw [LinearMap.trace_pow_eq_sum_pow_roots_charpoly, map_multiset_sum, Multiset.map_map]
  generalize V.frobeniusEnd.charpoly.roots = s
  induction s using Multiset.induction_on with
  | empty => exact map_zero F
  | cons x s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Function.comp_apply, map_pow] at ih ⊢
    rw [← Pi.add_def, map_add, hf, ih]

/-- A root of the indicated sign pays only its excess over signed dimension. -/
def interiorRootLoss (p : ℕ) (ε : ℤ) (z : ℂ) : ℝ :=
  if ‖z‖ < 1 then max 0 (Real.sqrt p * ‖z‖ - ε) else 0

private def testValue (p : ℕ) (c : ℂ →₀ ℤ) (z : ℂ) : ℝ :=
  if c z < 0 then -interiorRootLoss p (-1) z else interiorRootLoss p 1 z

private lemma rootLoss_nonneg (p : ℕ) (ε : ℤ) (z : ℂ) : 0 ≤ interiorRootLoss p ε z := by
  unfold interiorRootLoss
  split <;> simp

private lemma testValue_le (p : ℕ) (ε : ℤˣ) (c : ℂ →₀ ℤ) (z : ℂ) :
    (ε.val : ℝ) * testValue p c z ≤ interiorRootLoss p ε.val z := by
  have hn := rootLoss_nonneg p 1 z
  have hp := rootLoss_nonneg p (-1) z
  rcases Int.units_eq_one_or ε with rfl | rfl <;>
    unfold testValue <;> split <;> norm_num <;> linarith

/-- The part of the spectral excess carried strictly inside the unit circle. -/
def interiorExcess (p : ℕ) (c : ℂ →₀ ℤ) : ℝ :=
  ∑ z ∈ c.support with ‖z‖ < 1, max 0 (Real.sqrt p * ‖z‖ * |(c z : ℝ)| - (c z : ℝ))

/-- An integral weight gives a full step from the open unit disk. The real
upper bound in `HasWeightsAtMost` alone does not supply this hypothesis. -/
theorem sqrt_mul_norm_le_one_of_integral_weight {p : ℕ} (hp : 1 < p) {z : ℂ}
    (hz : ‖z‖ < 1) (hw : ∃ w : ℤ, ‖z‖ ^ 2 = (p : ℝ) ^ w) :
    Real.sqrt p * ‖z‖ ≤ 1 := by
  obtain ⟨w, hw⟩ := hw
  have h : (1 : ℝ) < p := by exact_mod_cast hp
  have hn : w < 0 := by
    rw [← zpow_lt_zpow_iff_right₀ h, ← hw, zpow_zero]
    nlinarith [norm_nonneg z]
  have he := zpow_le_zpow_right₀ h.le (show w ≤ -1 by omega)
  rw [← hw, zpow_neg_one, ← one_div, le_div_iff₀ (by positivity)] at he
  have hs : (Real.sqrt p * ‖z‖) ^ 2 ≤ 1 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm]
    exact he
  nlinarith

/-- For integral interior weights the only cost beyond signed dimension
is at most twice the negative multiplicity strictly inside the disk. -/
theorem interiorExcess_le_of_integral_weights {p : ℕ} (hp : 1 < p) (c : ℂ →₀ ℤ)
    (hw : ∀ z ∈ c.support, ‖z‖ < 1 → ∃ w : ℤ, ‖z‖ ^ 2 = (p : ℝ) ^ w) :
    interiorExcess p c ≤ 2 * ∑ z ∈ c.support with ‖z‖ < 1, max 0 (-(c z : ℝ)) := by
  rw [interiorExcess, Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz ↦ max_le (by positivity) ?_
  obtain ⟨hz, hn⟩ := Finset.mem_filter.mp hz
  have h := mul_le_of_le_one_left (abs_nonneg (c z : ℝ))
    (sqrt_mul_norm_le_one_of_integral_weight hp hn (hw z hz hn))
  rcases le_total 0 (c z : ℝ) with ha | ha
  · rw [abs_of_nonneg ha] at h ⊢
    linarith [le_max_left (0 : ℝ) (-(c z : ℝ))]
  rw [abs_of_nonpos ha] at h ⊢
  linarith [le_max_right (0 : ℝ) (-(c z : ℝ))]

private lemma test_spectrum (p : ℕ) (c : ℂ →₀ ℤ) (F : (ℕ → ℂ) →ₗ[ℂ] ℂ)
    (hf : ∀ z : ℂ, F (fun i ↦ z ^ i) = (testValue p c z : ℂ)) :
    (F (fun i ↦ ∑ z ∈ c.support, (c z : ℂ) * z ^ i)).re = interiorExcess p c := by
  have he : (fun i : ℕ ↦ ∑ z ∈ c.support, (c z : ℂ) * z ^ i) =
      ∑ z ∈ c.support, (c z : ℂ) • (fun i : ℕ ↦ z ^ i) := by
    ext1 i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [he, map_sum, Complex.re_sum, interiorExcess, Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [map_smul, hf, smul_eq_mul, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.ofReal_re, zero_mul, sub_zero, testValue]
  split
  next hn =>
    have h : (c z : ℝ) < 0 := by exact_mod_cast hn
    rw [abs_of_neg h, interiorRootLoss]
    split
    · have hp := mul_nonneg (Real.sqrt_nonneg p) (norm_nonneg z)
      rw [Int.cast_neg, Int.cast_one, max_eq_right (by linarith only [hp]),
        max_eq_right (by linarith only [h, mul_nonneg hp (neg_nonneg.mpr h.le)])]
      ring
    simp
  next hn =>
    have h : 0 ≤ (c z : ℝ) := by exact_mod_cast not_lt.mp hn
    rw [abs_of_nonneg h, interiorRootLoss]
    split
    · rw [Int.cast_one, mul_max_of_nonneg _ _ h, mul_zero]
      congr 1
      ring
    simp

/-- The excess contributed by one cohomological degree, counting only roots of
modulus strictly less than one. The sign includes the shift of the convolution. -/
def degreeLoss (p : ℕ) (ι : E →+* ℂ) (ε : ℤˣ) (V : FrobeniusModule.{1} E) : ℝ :=
  (V.frobeniusEnd.charpoly.roots.map fun x ↦ interiorRootLoss p ε.val (ι x)).sum

private lemma test_trace_le (p : ℕ) (c : ℂ →₀ ℤ) (F : (ℕ → ℂ) →ₗ[ℂ] ℂ)
    (hf : ∀ z : ℂ, F (fun i ↦ z ^ i) = (testValue p c z : ℂ))
    (ε : ℤˣ) (V : FrobeniusModule.{1} E) :
    ((ε.val : ℂ) * F (fun i ↦ ι (LinearMap.trace E _ (V.frobeniusEnd ^ i)))).re ≤
      degreeLoss p ι ε V := by
  rw [test_trace ι F _ hf, degreeLoss]
  generalize V.frobeniusEnd.charpoly.roots = s
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons,
      mul_add, Complex.add_re]
    refine add_le_add ?_ ih
    simpa only [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re,
      zero_mul, sub_zero] using testValue_le p ε c (ι x)

private lemma loss_nonneg (p : ℕ) (ε : ℤˣ) (V : FrobeniusModule.{1} E) :
    0 ≤ degreeLoss p ι ε V := by
  refine Multiset.sum_nonneg ?_
  intro a ha
  obtain ⟨x, -, rfl⟩ := Multiset.mem_map.mp ha
  exact rootLoss_nonneg _ _ _

/-- At weight at most minus one the positive sign is free. The negative sign
costs at most twice the dimension. -/
theorem degreeLoss_of_weights {p : ℕ} (hp : 0 < p) (ε : ℤˣ) (V : FrobeniusModule.{1} E)
    (hw : V.HasWeightsAtMost ι p (-1)) :
    degreeLoss p ι ε V ≤ (Module.finrank E V.carrier : ℝ) * (1 - (ε.val : ℝ)) := by
  unfold degreeLoss
  refine (Multiset.sum_le_card_nsmul _ (1 - (ε.val : ℝ)) fun a ha ↦ ?_).trans_eq ?_
  · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp ha
    have he := hw x ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
      (Polynomial.isRoot_of_mem_roots hx))
    rw [neg_div, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← one_div,
      le_div_iff₀' (by positivity)] at he
    have h : 0 ≤ 1 - (ε.val : ℝ) := by
      rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
    unfold interiorRootLoss
    split
    · exact max_le h (by linarith only [he])
    exact h
  rw [nsmul_eq_mul, Multiset.card_map, LinearMap.card_roots_charpoly]

/-- Sum of the losses of the individual degrees. The term at the middle degree
vanishes unconditionally, regardless of its dimension. -/
def rawLoss (K : Type) [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
    (ι : E →+* ℂ) (m n : ℕ) (j : ℤ) : ℝ :=
  ∑ᶠ i : ℤ, degreeLoss (Fintype.card K) ι
    (((m + n + j.natAbs + 1 : ℕ) : ℤ).negOnePow * i.negOnePow)
    (stalkOne (rawProduct K ι m n j) i)

/-- All degrees through the middle of its parity cost zero, by the weight theorem
for the actual complex. -/
theorem degreeLoss_raw_zero (m n : ℕ) (j : ℤ) (i : ℤ)
    (hi : i < (m + n + j.natAbs : ℕ))
    (hε : ((m + n + j.natAbs + 1 : ℕ) : ℤ).negOnePow * i.negOnePow = 1) :
    degreeLoss q ι (((m + n + j.natAbs + 1 : ℕ) : ℤ).negOnePow * i.negOnePow)
      (stalkOne (rawProduct K ι m n j) i) = 0 := by
  rw [hε]
  refine le_antisymm ?_ (loss_nonneg ι _ _ _)
  have hw : (stalkOne (rawProduct K ι m n j) i).HasWeightsAtMost ι q (-1) := by
    have h := (mixed_rawProduct (K := K) ι m n j i).hasWeightsAtMost
      (WeilSheaf.finitePointOfFieldPoint (gmBasePoint K 1))
    rw [Scheme.Hom.residueCard, degree_one, pow_one, Nat.card_eq_fintype_card] at h
    apply h.mono Fintype.card_pos
    have h' : (i : ℝ) + 1 ≤ ((m + n + j.natAbs : ℕ) : ℝ) := by
      have ht := Int.cast_le (R := ℝ) |>.mpr
        (show i + 1 ≤ ((m + n + j.natAbs : ℕ) : ℤ) by omega)
      simpa only [Int.cast_add, Int.cast_one, Int.cast_natCast] using ht
    linarith
  simpa using degreeLoss_of_weights ι Fintype.card_pos 1 _ hw

/-- It suffices that roots inside the disk occur through the middle and with
the middle sign. Degrees carrying only roots of modulus at least one are harmless. -/
theorem rawLoss_eq_zero_of_interior (m n : ℕ) (j : ℤ)
    (h : ∀ i : ℤ, ∀ x ∈ (stalkOne (rawProduct K ι m n j) i).frobeniusEnd.charpoly.roots,
      ‖ι x‖ < 1 → i < (m + n + j.natAbs : ℕ) ∧
        ((m + n + j.natAbs + 1 : ℕ) : ℤ).negOnePow * i.negOnePow = 1) :
    rawLoss K ι m n j = 0 := by
  unfold rawLoss
  refine (finsum_congr (g := fun _ ↦ (0 : ℝ)) fun i ↦ ?_).trans (by simp)
  let s := (stalkOne (rawProduct K ι m n j) i).frobeniusEnd.charpoly.roots
  by_cases he : ∃ x ∈ s, ‖ι x‖ < 1
  · obtain ⟨x, hx, hn⟩ := he
    exact degreeLoss_raw_zero ι m n j i (h i x hx hn).1 (h i x hx hn).2
  unfold degreeLoss
  refine le_antisymm ?_ (loss_nonneg ι _ _ _)
  refine (Multiset.sum_map_le_sum_map _ (fun _ ↦ (0 : ℝ)) fun x hx ↦ ?_).trans_eq (by simp)
  exact le_of_eq (ite_eq_right fun hn ↦ he ⟨x, hx, hn⟩)

private def rawPowers (K : Type) [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
    (ι : E →+* ℂ) (m n : ℕ) (j : ℤ) (i : ℕ) : ℂ :=
  (-1 : ℂ) ^ (m + n + j.natAbs + 1) *
    ι ((rawProduct K ι m n j).traceFunction i (gmPoint K i 1))

private lemma test_raw (m n : ℕ) (j : ℤ) (c : ℂ →₀ ℤ) (F : (ℕ → ℂ) →ₗ[ℂ] ℂ)
    (hf : ∀ z : ℂ, F (fun i ↦ z ^ i) = (testValue q c z : ℂ)) :
    (F (rawPowers K ι m n j)).re ≤ rawLoss K ι m n j := by
  let C := rawProduct K ι m n j
  let ε (r : ℤ) := ((m + n + j.natAbs + 1 : ℕ) : ℤ).negOnePow * r.negOnePow
  let V (r : ℤ) := stalkOne C r
  let t (r : ℤ) (i : ℕ) := ι (LinearMap.trace E _ ((V r).frobeniusEnd ^ i))
  obtain ⟨s, hs⟩ := C.exists_finset_isZero_homologySheaf
  have he : rawPowers K ι m n j = ∑ r ∈ s, ((ε r).val : ℂ) • t r := by
    funext i
    change (-1 : ℂ) ^ (m + n + j.natAbs + 1) * ι (C.traceFunction i (gmPoint K i 1)) = _
    rw [WeilComplex.traceFunction, finsum_eq_sum_of_support_subset _ (s := s)]
    · rw [map_sum, Finset.mul_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [WeilSheaf.traceFunction_eq_trace, finitePoint_one, degree_one, Nat.div_one,
        zsmul_eq_mul, map_mul, map_intCast, Pi.smul_apply, smul_eq_mul]
      unfold ε
      rw [Units.val_mul, Int.coe_negOnePow_natCast, Int.cast_mul, Int.cast_pow, Int.cast_neg,
        Int.cast_one, mul_assoc]
      rfl
    intro r hr
    by_contra hn
    exact hr (by simp only [WeilSheaf.traceFunction_eq_zero_of_isZero _ (hs r hn), smul_zero])
  rw [he, map_sum, Complex.re_sum, rawLoss, finsum_eq_sum_of_support_subset _ (s := s)]
  · refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    exact test_trace_le ι q c F hf (ε r) (V r)
  intro r hr
  by_contra hn
  have : Subsingleton (V r).carrier := WeilSheaf.subsingleton_stalk_of_isZero (hs r hn) _
  have hz : (V r).frobeniusEnd.charpoly.roots = 0 := by
    rw [← Multiset.card_eq_zero, LinearMap.card_roots_charpoly, Module.finrank_zero_of_subsingleton]
  apply hr
  change degreeLoss q ι (ε r) (V r) = 0
  rw [degreeLoss, hz, Multiset.map_zero, Multiset.sum_zero]

private lemma test_low (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) (hm : m + n = 1)
    (c : ℂ →₀ ℤ) (F : (ℕ → ℂ) →ₗ[ℂ] ℂ)
    (hf : ∀ z : ℂ, F (fun i ↦ z ^ i) = (testValue q c z : ℂ)) :
    -(F (momentSeq K ι m n j)).re ≤ 4 * (j.natAbs : ℝ) := by
  obtain ⟨V, hw, hd, he⟩ := mixed_low_stalk_model ι hq m n j (by omega) (.inl hm.le)
  have hi : momentSeq K ι m n j = fun i ↦ ι (LinearMap.trace E _ (V.frobeniusEnd ^ i)) := by
    funext i
    rw [momentSeq, he, map_mul, map_pow, map_neg, map_one, ← mul_assoc, ← sq, ← pow_mul,
      mul_comm _ 2, pow_mul]
    simp
  have ht := (test_trace_le ι q c F hf (-1) V).trans
    (degreeLoss_of_weights ι Fintype.card_pos (-1) V hw)
  have hV : Module.finrank E V.carrier = 2 * j.natAbs := by
    rcases (by omega : m = 1 ∧ n = 0 ∨ m = 0 ∧ n = 1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num [rankBound, Nat.choose] at hd <;> omega
  rw [hi]
  norm_num [hV] at ht ⊢
  linarith only [ht]

private lemma moment_cubics (j : ℤ) :
    momentSeq K ι 3 0 j = rawPowers K ι 3 0 j - momentSeq K ι 1 0 j - momentSeq K ι 1 0 j ∧
    momentSeq K ι 2 1 j = rawPowers K ι 2 1 j - momentSeq K ι 0 1 j := by
  let a (m n i : ℕ) := (rawProduct K ι m n j).traceFunction i (gmPoint K i 1)
  let f (x : E) := ((1 : ℤ) : E) * x
  let g (x : E) := ((-1 : ℤ) : E) * x
  let e (k : ℕ) := (-1 : ℂ) ^ (k + j.natAbs + 1)
  have he : e 3 = e 1 := by
    change (-1 : ℂ) ^ (1 + 2 + j.natAbs + 1) = _
    simp only [e, pow_add]
    ring
  constructor
  · funext i
    change e 3 * ι (f (a 3 0 i) + (g (a 1 0 i) + (g (a 1 0 i) + 0))) =
      e 3 * ι (a 3 0 i) - e 1 * ι (f (a 1 0 i) + 0) - e 1 * ι (f (a 1 0 i) + 0)
    simp only [he, f, g, Int.cast_neg, Int.cast_one, one_mul, neg_mul, add_zero, map_add, map_neg]
    ring
  funext i
  change e 3 * ι (f (a 2 1 i) + (g (a 0 1 i) + 0)) =
    e 3 * ι (a 2 1 i) - e 1 * ι (f (a 0 1 i) + 0)
  simp only [he, f, g, Int.cast_neg, Int.cast_one, one_mul, neg_mul, add_zero, map_add, map_neg]
  ring

/-- The contraction terms in each cubic are effective single-factor traces.
Only the interior losses from the raw cohomology remain, at any phase. -/
theorem interiorExcess_cubic_le (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    (hm : m + n = 3) (hn : n ≤ m) :
    interiorExcess q (S₀ m n j) ≤ rawLoss K ι m n j + (8 - 4 * (n : ℝ)) * j.natAbs := by
  let c := S₀ m n j
  obtain ⟨F, hf⟩ := exists_power_test (fun z ↦ (testValue q c z : ℂ))
  have he : (F (momentSeq K ι m n j)).re = interiorExcess q c := by
    unfold momentSeq
    simp_rw [marginalSpectrum_powers]
    exact test_spectrum q c F hf
  rw [← he]
  have ht := test_raw ι m n j c F hf
  rcases (by omega : m = 3 ∧ n = 0 ∨ m = 2 ∧ n = 1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [(moment_cubics ι j).1, map_sub, map_sub, Complex.sub_re, Complex.sub_re, Nat.cast_zero]
    linarith only [ht, test_low ι hq 1 0 j rfl c F hf]
  rw [(moment_cubics ι j).2, map_sub, Complex.sub_re, Nat.cast_one]
  linarith only [ht, test_low ι hq 0 1 j rfl c F hf]

end RootTests

section Residual

private lemma excess_eq_interior {p : ℕ} {c : ℂ →₀ ℤ}
    (h : ∀ z ∈ c.support, ‖z‖ < 1) :
    spectralExcess p c = interiorExcess p c := by
  rw [interiorExcess, Finset.filter_true_of_mem h, spectralExcess]

/-- Once there are no unit roots, the cubic bound reduces to losses from the
actual raw product outside the middle, with no cost for roots of modulus at least one
in the individual cohomology groups. -/
theorem norm_cubic_le_of_no_unit (m n : ℕ) (j : ℤ) (hq : q % 4 = 1)
    (hm : m + n = 3) (hn : n ≤ m) (hu : ∀ z ∈ (S₀ m n j).support, ‖z‖ < 1) :
    ‖sumTrace ι (M m n j) 1‖ ≤
      (16 + (12 - 2 * (n : ℝ)) * j.natAbs + rawLoss K ι m n j) / Real.sqrt q := by
  have hi := interiorExcess_cubic_le ι hq m n j hm hn
  refine (norm_marginal_le_of_spectrum ι m n j).trans ?_
  rw [excess_eq_interior hu]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  rcases (by omega : m = 3 ∧ n = 0 ∨ m = 2 ∧ n = 1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num [rankBound, Nat.choose] at hi ⊢ <;> linarith only [hi]

/-- In every nonzero phase the only outstanding cubic term comes from eigenvalues
of modulus strictly below one outside the middle degree. -/
theorem norm_cubic_nonzero_le (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    (hm : m + n = 3) (hn : n ≤ m) (hj : j ≠ 0) :
    ‖sumTrace ι (M m n j) 1‖ ≤
      (16 + (12 - 2 * (n : ℝ)) * j.natAbs + rawLoss K ι m n j) / Real.sqrt q :=
  norm_cubic_le_of_no_unit ι m n j hq hm hn
    (fun _ hz ↦ cubic_spectrum_lt_one ι hq m n j hm hj hz)

/-- The sum of the four possible signed multiplicities for the ordered cubics.
At most one summand is nonzero. -/
def cubicIndex (K : Type) [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
    (ι : E →+* ℂ) : ℤ :=
  marginalSpectrum K ι 3 0 0 1 + marginalSpectrum K ι 3 0 0 (-1) +
    (marginalSpectrum K ι 2 1 0 1 + marginalSpectrum K ι 2 1 0 (-1))

private lemma cubic_even (hq : q % 4 = 1) (m n : ℕ) (hm : m + n = 3) :
    Tendsto (fun i : ℕ ↦ A m n 0 (2 * i)) atTop
      (𝓝 (((S₀ m n 0) 1 + (S₀ m n 0) (-1) : ℤ) : ℂ)) := by
  classical
  let c := S₀ m n 0
  have hs : unitRoots c ⊆ {1, -1} := by
    intro z hz
    obtain ⟨hz, he⟩ := Finset.mem_filter.mp hz
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      (cubic_zero_unit_spectrum ι hq m n hm hz he).1
  have he (i : ℕ) : ∑ z ∈ unitRoots c, (c z : ℂ) * z ^ (2 * i) =
      ((c 1 + c (-1) : ℤ) : ℂ) := by
    rw [Finset.sum_subset hs]
    · norm_num [pow_mul]
    intro z hz hn
    have h : ‖z‖ = 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp
    have h₀ : c z = 0 :=
      Finsupp.notMem_support_iff.mp fun hz' ↦ hn (Finset.mem_filter.mpr ⟨hz', h⟩)
    rw [h₀, Int.cast_zero, zero_mul]
  have ht : Tendsto (fun i : ℕ ↦ 2 * i) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun i ↦ by dsimp; omega) tendsto_id
  have hh := (unit_approx c (fun _ hz ↦ (marginalSpectrum_support ι hq m n 0 hz).2)).comp ht
  rw [← tendsto_sub_nhds_zero_iff]
  simp only [Function.comp_def, he] at hh
  unfold c at hh
  simp only [← marginalSpectrum_powers, hm] at hh
  norm_num at hh ⊢
  exact hh

/-- The cubic unit-root obstruction is the limit of one scalar sequence on the
even extension tower. There is no averaging in this formula. -/
theorem tendsto_cubicIndex (hq : q % 4 = 1) :
    Tendsto (fun i : ℕ ↦ A 3 0 0 (2 * i) + A 2 1 0 (2 * i)) atTop (𝓝 (cubicIndex K ι : ℂ)) := by
  simpa only [cubicIndex, Int.cast_add] using
    (cubic_even ι hq 3 0 rfl).add (cubic_even ι hq 2 1 rfl)

private lemma cubic_index_part (hq : q % 4 = 1) (m n : ℕ) (hm : m + n = 3) :
    ((S₀ m n 0) 1 + (S₀ m n 0) (-1) = 0 ∧
      ∀ z ∈ (S₀ m n 0).support, ‖z‖ < 1) ∨
      |(S₀ m n 0) 1 + (S₀ m n 0) (-1)| = 1 := by
  let c := S₀ m n 0
  have he (x : ℂ) (hx : ‖x‖ = 1) (h : x ∈ c.support → ‖x‖ < 1) : c x = 0 :=
    Finsupp.notMem_support_iff.mp fun hh ↦ (h hh).ne hx
  by_cases h : ∃ z ∈ c.support, ‖z‖ = 1
  · right
    obtain ⟨z, hz, hu⟩ := h
    obtain ⟨h₁, h₂, ht⟩ := cubic_zero_unit_spectrum ι hq m n hm hz hu
    change |c 1 + c (-1)| = 1
    rcases h₁ with rfl | rfl
    · rw [he (-1) (by simp) (fun hw ↦ ht _ hw (by norm_num)), add_zero]
      exact h₂
    rw [he 1 norm_one (fun hw ↦ ht _ hw (by norm_num)), zero_add]
    exact h₂
  have hs (z : ℂ) (hz : z ∈ c.support) := (marginalSpectrum_support ι hq m n 0 hz).2.lt_of_ne
    (fun hu ↦ h ⟨z, hz, hu⟩)
  exact .inl ⟨by change c 1 + c (-1) = 0; rw [he 1 norm_one (hs 1),
    he (-1) (by simp) (hs (-1)), add_zero], hs⟩

private lemma zero_at_signs (c : ℂ →₀ ℤ) (hc : ∀ z ∈ c.support, ‖z‖ < 1) :
    c 1 + c (-1) = 0 := by
  have h (z : ℂ) (hz : ‖z‖ = 1) : c z = 0 :=
    Finsupp.notMem_support_iff.mp fun h ↦ (hc z h).ne hz
  rw [h 1 norm_one, h (-1) (by simp), add_zero]

/-- Only one integer in the range from minus one to one needs to vanish to
eliminate all the cubic unit roots, including the zero phase. -/
theorem cubicIndex_spec (hq : q % 4 = 1) :
    |cubicIndex K ι| ≤ 1 ∧
      (cubicIndex K ι = 0 ↔ ∀ m n : ℕ, m + n = 3 → n ≤ m →
        ∀ j : ℤ, ∀ z ∈ (S₀ m n j).support, ‖z‖ < 1) := by
  have h := (cubic_pair_decay ι hq).imp
    (fun ha ↦ zero_at_signs _ (ha 0)) (fun hb ↦ zero_at_signs _ (hb 0))
  unfold cubicIndex
  have ha := cubic_index_part ι hq 3 0 rfl
  have hb := cubic_index_part ι hq 2 1 rfl
  constructor
  · rcases h with h | h
    · rw [h, zero_add]
      rcases hb with ⟨hb, -⟩ | hb <;> rw [hb]; norm_num
    rw [h, add_zero]
    rcases ha with ⟨ha, -⟩ | ha <;> rw [ha]; norm_num
  constructor
  · intro hz m n hm hn j z hs
    have h₁ : (S₀ 3 0 0) 1 + (S₀ 3 0 0) (-1) = 0 := by
      rcases h with h | h
      · exact h
      rwa [h, add_zero] at hz
    rw [h₁, zero_add] at hz
    by_cases hj : j = 0
    · subst j
      rcases (by omega : m = 3 ∧ n = 0 ∨ m = 2 ∧ n = 1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (ha.resolve_right (by rw [h₁]; norm_num)).2 z hs
      exact (hb.resolve_right (by rw [hz]; norm_num)).2 z hs
    exact cubic_spectrum_lt_one ι hq m n j hm hj hs
  intro hall
  rw [zero_at_signs _ (hall 3 0 rfl (by decide) 0), zero_at_signs _ (hall 2 1 rfl (by decide) 0),
    add_zero]

/-- Decay of the fourth and fifth moments on one axis rules out every cubic
unit root. The first inequality bounds the pure cubic. Once it decays,
the second inequality bounds the mixed cubic. -/
theorem cubicIndex_eq_zero_of_axis (hq : q % 4 = 1)
    (h₄ : ∀ z ∈ (S₀ 4 0 0).support, ‖z‖ < 1)
    (h₅ : ∀ z ∈ (S₀ 5 0 0).support, ‖z‖ < 1) : cubicIndex K ι = 0 := by
  have small (m : ℕ) (h : ∀ z ∈ (S₀ m 0 0).support, ‖z‖ < 1) :
      ∀ᶠ i in atTop, ‖A m 0 0 i‖ ≤ 1 / 100 :=
    (tendsto_zero_iff_norm_tendsto_zero.mp (marginal_tendsto_zero ι hq m 0 0 (by
      rintro ⟨z, hz, he⟩
      exact (h z hz).ne he))).eventually_le_const (by norm_num)
  have hh : ∀ᶠ i in atTop, ‖A 3 0 0 i‖ ≤ 99 / 100 ∧
      (‖A 3 0 0 i‖ ≤ 1 / 100 → ‖A 2 1 0 i‖ ≤ 99 / 100) := by
    filter_upwards [small 4 h₄, small 5 h₅, eventually_gt_atTop 0,
      (tower_growth K).eventually (eventually_ge_atTop 500)] with i ha hb hi hQ
    have he := extension_card hq hi.ne'
    have : Fact (ringChar (L i) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four he⟩
    simp only [norm_extension ι _ _ _ hi.ne'] at ha hb ⊢
    exact (cubic_zero_bounds ι he (by rw [ext_card hi.ne', Nat.cast_pow]; exact hQ)).2.2 ha hb
  have h₃ : ∀ z ∈ (S₀ 3 0 0).support, ‖z‖ < 1 := fun z hz ↦
    (marginalSpectrum_support ι hq 3 0 0 hz).2.lt_of_ne fun hu ↦
      no_unit ι hq 3 0 0 (hh.mono fun _ hi ↦ hi.1) ⟨z, hz, hu⟩
  have h₂ : ∀ z ∈ (S₀ 2 1 0).support, ‖z‖ < 1 := fun z hz ↦
    (marginalSpectrum_support ι hq 2 1 0 hz).2.lt_of_ne fun hu ↦
      no_unit ι hq 2 1 0 ((hh.and (small 3 h₃)).mono fun _ hi ↦ hi.1.2 hi.2) ⟨z, hz, hu⟩
  rw [cubicIndex, zero_at_signs _ h₃, zero_at_signs _ h₂, add_zero]

/-- Over each field, excluding unit roots in every high degree is equivalent
to excluding them at phase zero in ordered bidegrees of total degree at least four. -/
theorem marginalSpectrum_lt_one_iff_zero_phase (hq : q % 4 = 1) :
    (∀ m n : ℕ, 3 ≤ m + n → ∀ j : ℤ, ∀ z ∈ (S₀ m n j).support, ‖z‖ < 1) ↔
    (∀ m n : ℕ, n ≤ m → 4 ≤ m + n → ∀ z ∈ (S₀ m n 0).support, ‖z‖ < 1) := by
  refine ⟨fun h m n _ hm ↦ h m n (by omega) 0, fun h ↦ ?_⟩
  have hi := cubicIndex_eq_zero_of_axis ι hq (h 4 0 (by decide) (by decide))
    (h 5 0 (by decide) (by decide))
  have ordered (m n : ℕ) (hm : 3 ≤ m + n) (hn : n ≤ m) (j : ℤ) :
      ∀ z ∈ (S₀ m n j).support, ‖z‖ < 1 := by
    by_cases ht : m + n = 3
    · exact (cubicIndex_spec ι hq).2.mp hi m n ht hn j
    by_cases hj : j = 0
    · subst j
      exact h m n hn (by omega)
    exact fun _ hz ↦ marginalSpectrum_lt_one_of_even_axis ι hq m n j hj
      (fun r hr _ ↦ h (2 * r) 0 (by omega) (by omega)) hz
  intro m n hm j
  rcases le_total n m with hn | hn
  · exact ordered m n hm hn j
  exact spectrum_swap ι hq n m j (ordered n m (by omega) hn j)

local notation "D" m:max n:max => ((m + 1 : ℝ) * (n + 1 : ℝ))

/-- Only zero phase in degree at least four needs a unit-circle test.
The extra ranges on the axes come from the least expensive cubic (cost 12)
and the pair (r,r) at phase one. In degree three the interior estimate
can be made directly on the raw convolution outside its middle degree. -/
theorem remainingMixedHigh_of_interior {C : ℝ} (hq : q % 4 = 1)
    (hC : 0 ≤ C)
    (hc : ∀ m n : ℕ, ∀ j : ℤ, n ≤ m → 0 ≤ j → m + n = 3 →
      24 * (1 + (3 + C)) * marginalCost m n j < Real.sqrt q →
      rawLoss K ι m n j ≤ C * marginalCost m n j * D m n)
    (hu : ∀ m n : ℕ, n ≤ m → 4 ≤ m + n →
      (24 * (1 + (3 + C)) * marginalCost m n 0 < Real.sqrt q ∨
        ((m = 4 ∨ m = 5) ∧ n = 0 ∧ 24 * (1 + (3 + C)) * 12 < Real.sqrt q) ∨
        ∃ r : ℕ, m = 2 * r ∧ n = 0 ∧
          24 * (1 + (3 + C)) * marginalCost r r 1 < Real.sqrt q) →
      ∀ z ∈ (S₀ m n 0).support, ‖z‖ < 1)
    (he : ∀ m n : ℕ, ∀ j : ℤ, n ≤ m → 0 ≤ j → 4 ≤ m + n →
      24 * (1 + (3 + C)) * marginalCost m n j < Real.sqrt q →
      interiorExcess q (S₀ m n j) ≤ (2 + C) * marginalCost m n j * D m n) :
    RemainingMixedHigh K ι (3 + C) := by
  rw [show 3 + C = 1 + (2 + C) by ring] at *
  apply remainingMixedHigh_of_spectralExcess
  intro m n j hn hj hm hs
  by_cases ht : m + n = 3
  · have hs' : 24 * (1 + (1 + (2 + C))) * 12 < Real.sqrt q := by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity)) hs
      rcases (by omega : m = 3 ∧ n = 0 ∨ m = 2 ∧ n = 1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        norm_num [marginalCost] <;> linarith [abs_nonneg (j : ℝ)]
    have hi := cubicIndex_eq_zero_of_axis ι hq
      (hu 4 0 (by decide) (by decide) (.inr (.inl ⟨.inl rfl, rfl, hs'⟩)))
      (hu 5 0 (by decide) (by decide) (.inr (.inl ⟨.inr rfl, rfl, hs'⟩)))
    rw [excess_eq_interior ((cubicIndex_spec ι hq).2.mp hi m n ht hn j)]
    refine (interiorExcess_cubic_le ι hq m n j ht hn).trans ?_
    have hb := hc m n j hn hj ht hs
    rcases (by omega : m = 3 ∧ n = 0 ∨ m = 2 ∧ n = 1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num [marginalCost] at hb ⊢ <;> linarith only [hb, abs_nonneg (j : ℝ)]
  have hd : 4 ≤ m + n := by omega
  have h : ∀ z ∈ (S₀ m n j).support, ‖z‖ < 1 := by
    by_cases hb : j = 0
    · subst j
      exact hu m n hn hd (.inl hs)
    have ha (r : ℕ) (hr : 2 ≤ r) (hr' : r ≤ min m n) :
        ∀ z ∈ (S₀ (2 * r) 0 0).support, ‖z‖ < 1 := by
      refine hu _ _ (by omega) (by omega)
        (.inr (.inr ⟨r, rfl, rfl, lt_of_le_of_lt ?_ hs⟩))
      have h₁ : (1 : ℝ) ≤ |(j : ℝ)| := (by exact_mod_cast Int.one_le_abs hb)
      obtain ⟨hrm, hrn⟩ := le_min_iff.mp hr'
      unfold marginalCost
      rw [Int.cast_one, abs_one]
      gcongr
    exact fun _ hz ↦ marginalSpectrum_lt_one_of_even_axis ι hq m n j hb ha hz
  rw [excess_eq_interior h]
  exact he m n j hn hj hd hs

end Residual

end Paley.Arithmetic.MellinMultConv
