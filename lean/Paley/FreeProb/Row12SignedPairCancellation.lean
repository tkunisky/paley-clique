/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Row12CenteredCycleExpansion
public import Paley.Arithmetic.Toolkit.S3AndMCChiStep
public import Paley.FreeProb.Row5RuleAndCenterClosing

/-!
# Cancellation of the signed pair in Row 12

Permuting the three anchors reduces the trace to a square term and a cross term.
The two ratios parametrize the distinct pairs in the local chart.
Their signed indicator splits into two products of one-variable masks and two
conference matrix terms.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Row12SignedPairCancellationPush

open Finset Filter Topology
open Matrix hiding scalar
open Polynomial hiding expand
open Polynomial.Chebyshev
open Paley.Arithmetic.AppendixAS3 Paley.Arithmetic.LegendreSymPower
open Paley.Spectral Paley.Quartet Row12CenteredCycleExpansionPush
open Row12GrowingShiftedMomentsBridge Row12SecondMomentPush Row12FromOpenWordBridge
open FiveFaceCliqueBridge TwoCopiesRowLimitBridge Row12TwoCopyOperatorBridge
open Row12SpectralTailAndAnchorBridge Row12IndependentMarkBridge Row12DistinctTripleRepair
open CliqueFrameArithmeticBridge ChartToOpenPathComparison QuartetFreeMoments

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

local notation "χ" => quadraticChar K
local notation "q" => (Fintype.card K : ℝ)
local notation "R" => Real.sqrt q
local notation "V" => legendreV K

def squares (K : Type) [Field K] [Fintype K] [DecidableEq K] : Finset K :=
  ((univ.erase 0).erase 1).filter fun a => quadraticChar K a = 1

def signAt (a : K) : ℝ := χ (1 - a)

def weight (a b : K) : ℝ :=
  signAt a + signAt b + χ (a - b) + signAt a * signAt b * χ (a - b)

def admissible (a b : K) : Prop :=
  a ≠ b ∧ χ (1 - a) = χ (a - b) ∧ χ (1 - b) = χ (a - b)

private lemma nz {x : K} (h : χ x = 1) : x ≠ 0 := by
  rintro rfl
  simp at h

private lemma memQ {a : K} : a ∈ squares K ↔ a ≠ 1 ∧ χ a = 1 := by
  simp only [squares, mem_filter, mem_erase, mem_univ, and_true]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, nz h.2⟩, h.2⟩⟩

private lemma memD (hq : Fintype.card K % 4 = 1) {x : K} :
    x ∈ localSet K ↔ χ x = 1 ∧ χ (1 - x) = 1 := by
  simp only [localSet, mem_filter, mem_univ, true_and, Basic.quadraticChar_sub_comm hq x 1]

private lemma div_char {x y : K} (hy : χ y = 1) : χ (x / y) = χ x := by
  simpa [map_mul, hy] using congrArg χ (div_mul_cancel₀ x (nz hy))

def ratios (p : localSet K × localSet K) : K × K :=
  (p.2.val / p.1.val, (1 - p.2.val) / (1 - p.1.val))

def recover (a b : K) : K := (1 - b) / (a - b)

theorem ratios_spec (hq : Fintype.card K % 4 = 1) (x y : localSet K) (hne : x ≠ y) :
    let a := y.val / x.val
    let b := (1 - y.val) / (1 - x.val)
    a ∈ squares K ∧ b ∈ squares K ∧ admissible a b ∧
      recover a b = x.val ∧ a * x.val = y.val ∧ χ (x.val - y.val) = χ (1 - a) := by
  intro a b
  obtain ⟨hx, hx'⟩ := (memD hq).mp x.property
  obtain ⟨hy, hy'⟩ := (memD hq).mp y.property
  have h : x.val ≠ y.val := fun e => hne (Subtype.ext e)
  have ha : a * x.val = y.val := div_mul_cancel₀ _ (nz hx)
  have hb : b * (1 - x.val) = 1 - y.val := div_mul_cancel₀ _ (nz hx')
  have ha1 : a ≠ 1 := by intro e; rw [e, one_mul] at ha; exact h ha
  have hb1 : b ≠ 1 := by intro e; rw [e, one_mul] at hb; exact h (sub_right_inj.mp hb)
  have he : (a - b) * x.val = 1 - b := by linear_combination ha + hb
  have hab : a ≠ b := by
    intro e
    rw [e, sub_self, zero_mul] at he
    exact hb1 (sub_eq_zero.mp he.symm).symm
  have hs : χ (1 - b) = χ (a - b) := by rw [← he, map_mul, hx, mul_one]
  have ht : χ (1 - a) = χ (a - b) := by
    rw [show 1 - a = (b - a) * (1 - x.val) by linear_combination -he,
      map_mul, hx', mul_one, Basic.quadraticChar_sub_comm hq]
  refine ⟨memQ.mpr ⟨ha1, (div_char hx).trans hy⟩, memQ.mpr ⟨hb1, (div_char hx').trans hy'⟩,
    ⟨hab, ht, hs⟩, (div_eq_iff (sub_ne_zero.mpr hab)).mpr (he.symm.trans (mul_comm _ _)), ha, ?_⟩
  rw [show x.val - y.val = (1 - a) * x.val by linear_combination ha, map_mul, hx, mul_one]

private lemma same_div {x y : K} (h : χ x = χ y) (hy : y ≠ 0) : χ (x / y) = 1 := by
  apply mul_right_cancel₀ (show χ y ≠ 0 by
    rcases quadraticChar_dichotomy hy with e | e <;> simp [e])
  rw [← map_mul, div_mul_cancel₀ _ hy, h, one_mul]

theorem recover_spec (hq : Fintype.card K % 4 = 1) {a b : K}
    (ha : a ∈ squares K) (hb : b ∈ squares K) (h : admissible a b) :
    let x := recover a b
    let y := a * x
    x ∈ localSet K ∧ y ∈ localSet K ∧ x ≠ y ∧ y / x = a ∧ (1 - y) / (1 - x) = b := by
  intro x y
  obtain ⟨hab, ea, eb⟩ := h
  have hn := sub_ne_zero.mpr hab
  have he : x * (a - b) = 1 - b := div_mul_cancel₀ _ hn
  have hx : χ x = 1 := same_div eb hn
  have hx' : χ (1 - x) = 1 := by
    rw [show 1 - x = (a - 1) / (a - b) by
      apply (eq_div_iff hn).mpr
      linear_combination -he]
    exact same_div ((Basic.quadraticChar_sub_comm hq a 1).trans ea) hn
  have ey : 1 - y = b * (1 - x) := by unfold y; linear_combination -he
  have hy : y / x = a := mul_div_cancel_right₀ _ (nz hx)
  refine ⟨(memD hq).mpr ⟨hx, hx'⟩, (memD hq).mpr ⟨?_, ?_⟩, ?_, hy, ?_⟩
  · rw [show y = a * x from rfl, map_mul, (memQ.mp ha).2, hx, one_mul]
  · rw [ey, map_mul, (memQ.mp hb).2, hx', one_mul]
  · intro e
    rw [← e, div_self (nz hx)] at hy
    exact (memQ.mp ha).1 hy.symm
  · rw [ey, mul_div_cancel_right₀ _ (nz hx')]

theorem ratios_bijective (hq : Fintype.card K % 4 = 1) :
    Set.BijOn (ratios (K := K)) {p | p.1 ≠ p.2}
      {p | p.1 ∈ squares K ∧ p.2 ∈ squares K ∧ admissible p.1 p.2} := by
  have left (p : localSet K × localSet K) (hp : p.1 ≠ p.2) :
      (recover (ratios p).1 (ratios p).2,
        (ratios p).1 * recover (ratios p).1 (ratios p).2) = (p.1.val, p.2.val) := by
    obtain ⟨_, _, _, e, f, _⟩ := ratios_spec hq p.1 p.2 hp
    simp only [ratios, e, f]
  constructor
  · intro p hp
    obtain ⟨u, v, w, _⟩ := ratios_spec hq p.1 p.2 hp
    exact ⟨u, v, w⟩
  constructor
  · intro p hp t ht e
    have l := left p hp
    rw [e, left t ht] at l
    exact Prod.ext (Subtype.ext (congrArg Prod.fst l.symm)) (Subtype.ext (congrArg Prod.snd l.symm))
  · rintro ⟨a, b⟩ ⟨ha, hb, h⟩
    obtain ⟨hx, hy, hn, e, f⟩ := recover_spec hq ha hb h
    exact ⟨(⟨_, hx⟩, ⟨_, hy⟩), fun he => hn (congrArg Subtype.val he), Prod.ext e f⟩

theorem signed_indicator {a b : K} (ha : a ∈ squares K) (hb : b ∈ squares K)
    (hne : a ≠ b) [Decidable (admissible a b)] :
    (if admissible a b then signAt a else 0) = weight a b / 4 := by
  classical
  obtain ea | ea := quadraticChar_dichotomy (sub_ne_zero.mpr (memQ.mp ha).1.symm)
  all_goals
    obtain eb | eb := quadraticChar_dichotomy (sub_ne_zero.mpr (memQ.mp hb).1.symm)
    all_goals
      obtain ed | ed := quadraticChar_dichotomy (sub_ne_zero.mpr hne)
      all_goals norm_num [admissible, weight, signAt, ea, eb, ed, hne]

private lemma mask_split (f : K → ℝ) (t : Bool) :
    2 * (∑ a ∈ squares K, f a * maskFun false t a) =
      (∑ a ∈ (univ.erase (0 : K)).erase 1, f a * maskFun false t a) +
      ∑ a ∈ (univ.erase (0 : K)).erase 1, f a * maskFun true t a := by
  rw [squares, sum_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  have hn := (mem_erase.mp (mem_erase.mp ha).2).1
  rcases quadraticChar_dichotomy hn with e | e <;>
    cases t <;> norm_num [maskFun, e] <;> ring

theorem sum_signAt (hq : Fintype.card K % 4 = 1) :
    ∑ a ∈ squares K, signAt a = -1 := by
  let _ : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  have h := mask_split (fun _ : K => 1) true
  simp only [one_mul, sum_punctured_maskFun hq false true (.inr rfl),
    sum_punctured_maskFun hq true true (.inl rfl)] at h
  simp only [maskFun, Bool.false_eq_true, ↓reduceIte, one_mul] at h
  unfold signAt
  linarith

theorem card_squares (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K) :
    2 * ((squares K).card : ℝ) = q - 3 := by
  let _ : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  have h := mask_split (fun _ : K => 1) false
  simp only [one_mul, sum_punctured_maskFun hq true false (.inl rfl)] at h
  simp only [maskFun, Bool.false_eq_true, ↓reduceIte, sum_const, nsmul_eq_mul,
    mul_one, card_erase_of_mem (mem_erase.mpr ⟨one_ne_zero, mem_univ (1 : K)⟩),
    card_erase_of_mem (mem_univ (0 : K)), card_univ] at h
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h
  push_cast at h
  linarith

private lemma masked (hq : Fintype.card K % 4 = 1) (k : ℕ) (hk : 1 ≤ k) (t : Bool) :
    |∑ a ∈ squares K, (U ℝ k).eval (V a / 2) * maskFun false t a| ≤ (k + 1 : ℝ) * R := by
  let _ : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  have h := (abs_add_le _ _).trans (add_le_add
    (abs_sum_chebyshev_maskFun_le hq k hk false t) (abs_sum_chebyshev_maskFun_le hq k hk true t))
  rw [← mask_split (fun a => (U ℝ k).eval (V a / 2)), abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    at h
  linarith

private lemma firstU (z : ℝ) : (U ℝ (↑(1 : ℕ))).eval (z / 2) = z := by
  simp only [Nat.cast_one, U_one, eval_mul, eval_ofNat, eval_X]
  ring

theorem abs_sum_V (hq : Fintype.card K % 4 = 1) :
    |∑ a ∈ squares K, V a| ≤ 2 * R := by
  have h := masked hq 1 le_rfl false
  simp only [firstU] at h
  norm_num [maskFun] at h
  exact h

theorem abs_sum_signed_V (hq : Fintype.card K % 4 = 1) :
    |∑ a ∈ squares K, signAt a * V a| ≤ 2 * R := by
  have h := masked hq 1 le_rfl true
  simp only [firstU] at h
  norm_num [maskFun] at h
  simpa [signAt, mul_comm] using h

theorem abs_sum_signed_sq (hq : Fintype.card K % 4 = 1) :
    |∑ a ∈ squares K, signAt a * V a ^ 2| ≤ 3 * R + 1 := by
  have he (a : K) : (U ℝ (↑(2 : ℕ))).eval (V a / 2) * maskFun false true a =
      signAt a * V a ^ 2 - signAt a := by
    norm_num [U_two, maskFun, signAt]
    ring
  have h := masked hq 2 (by decide) true
  simp only [he, sum_sub_distrib, sum_signAt hq] at h
  norm_num at h
  rw [abs_le] at h ⊢
  constructor <;> linarith

private lemma hasse (hq : Fintype.card K % 4 = 1) {a : K} (ha : a ∈ squares K) :
    |V a| ≤ 2 := by
  let _ : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  obtain ⟨h, e⟩ := memQ.mp ha
  have u := abs_chebyshev_legendreV_le 1 (nz e) h
  rw [firstU] at u
  norm_num at u
  exact u

private lemma energy (f : K → ℝ) (A : ℝ) (hf : ∀ a ∈ squares K, |f a| ≤ A) :
    let u : squares K → ℝ := fun a => f a.val
    u ⬝ᵥ u ≤ (squares K).card * A ^ 2 := by
  intro u
  calc
    _ ≤ ∑ _ : squares K, A ^ 2 := by
      refine sum_le_sum fun a _ => ?_
      rw [← sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf _ a.property) _
    _ = _ := by simp

private lemma bilinear (hq : Fintype.card K % 4 = 1) (f g : K → ℝ) (A B : ℝ)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hf : ∀ a ∈ squares K, |f a| ≤ A)
    (hg : ∀ b ∈ squares K, |g b| ≤ B) :
    |∑ a ∈ squares K, ∑ b ∈ squares K, f a * (χ (a - b) * g b)| ≤
      (squares K).card * R * (A * B) := by
  have hc : matOpNormLe (projConfR K) R := by
    refine ⟨by positivity, fun v => ?_⟩
    rw [dotProduct_mulVec, ← mulVec_transpose, (projConfR_isSymm hq).eq,
      mulVec_mulVec, projConfR_mul_self hq, Real.sq_sqrt (by positivity)]
    rw [smul_mulVec, one_mulVec, smul_dotProduct, smul_eq_mul]
  have hm := matOpNormLe_submatrix hc (fun a : squares K => some a.val)
    (fun _ _ h => Subtype.ext (Option.some.inj h))
  have h := hm.abs_dotProduct_mulVec_le (fun a => f a.val) (fun b => g b.val)
  refine le_trans ?_ (show _ ≤ ((squares K).card : ℝ) * R * (A * B) from
    (h.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (energy f A hf))
      (by positivity)) (Real.sqrt_le_sqrt (energy g B hg)) (by positivity) (by positivity))).trans
        (le_of_eq ?_))
  · simp only [dotProduct, mulVec, submatrix_apply, projConfR_some_some hq, mul_sum]
    rw [← sum_coe_sort (squares K) (fun a => ∑ b ∈ squares K, f a * (χ (a - b) * g b))]
    apply le_of_eq
    congr 1
    exact sum_congr rfl fun a _ => (sum_coe_sort (squares K)
      (fun b => f a.val * (χ (a.val - b) * g b))).symm
  · rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity : 0 ≤
      ((squares K).card : ℝ)), Real.sqrt_sq ha, Real.sqrt_sq hb]
    generalize (squares K).card = n
    linear_combination R * A * B * Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ))

local notation "S" => squares K
local notation "N" => (Finset.card (squares K) : ℝ)

private lemma signed_bound {f : K → ℝ} {A : ℝ} (hf : ∀ a ∈ S, |f a| ≤ A)
    (a : K) (ha : a ∈ S) : |signAt a * f a| ≤ A := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Row5FiniteFieldChart.abs_quadraticChar_le_one
    (1 - a))).trans (hf a ha)

/-- The last summand pays for deleting the diagonal after expanding the weight. -/
private lemma weighted_bound (hq : Fintype.card K % 4 = 1) (f g : K → ℝ) (A B : ℝ)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hf : ∀ a ∈ S, |f a| ≤ A) (hg : ∀ b ∈ S, |g b| ≤ B) :
    |∑ a ∈ S, ∑ b ∈ (S).erase a, weight a b * (f a * g b)| ≤
      |∑ a ∈ S, signAt a * f a| * |∑ b ∈ S, g b| +
      |∑ a ∈ S, f a| * |∑ b ∈ S, signAt b * g b| +
      N * R * (A * B) + N * R * (A * B) + N * (2 * (A * B)) := by
  have diag : |∑ a ∈ S, weight a a * (f a * g a)| ≤ N * (2 * (A * B)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun a h => ?_
    rw [show weight a a * (f a * g a) = 2 * ((signAt a * f a) * g a) by
      simp only [weight, sub_self, quadraticChar_zero, Int.cast_zero]; ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (signed_bound hf a h) (hg a h)
      (abs_nonneg _) ha) (by norm_num)
  have split (a : K) (h : a ∈ S) :
      ∑ b ∈ (S).erase a, weight a b * (f a * g b) =
        ∑ b ∈ S, weight a b * (f a * g b) - weight a a * (f a * g a) :=
    eq_sub_of_add_eq (sum_erase_add _ _ h)
  rw [sum_congr rfl split, sum_sub_distrib]
  refine (abs_sub _ _).trans (add_le_add ?_ diag)
  have term (a b : K) : weight a b * (f a * g b) =
      signAt a * f a * g b + f a * (signAt b * g b) +
      f a * (χ (a - b) * g b) + signAt a * f a * (χ (a - b) * (signAt b * g b)) := by
    unfold weight
    ring
  simp only [term, sum_add_distrib]
  refine (abs_add_le _ _).trans (add_le_add ?_
    (bilinear hq _ _ A B ha hb (signed_bound hf) (signed_bound hg)))
  refine (abs_add_le _ _).trans (add_le_add ?_ (bilinear hq f g A B ha hb hf hg))
  simp only [← mul_sum, ← sum_mul, ← abs_mul]
  exact abs_add_le _ _

def kernel (a b : K) : ℝ := 3 * V a ^ 2 + 6 * V a * V b

def numerator (K : Type) [Field K] [Fintype K] [DecidableEq K] : ℝ :=
  ∑ a ∈ squares K, ∑ b ∈ (squares K).erase a, weight a b * kernel a b

private lemma numerator_bound (hq : Fintype.card K % 4 = 1) :
    |numerator K| ≤ 81 * N * R + 87 * N + 48 * q := by
  have hv : ∀ a ∈ S, |V a| ≤ 2 := fun _ h => hasse hq h
  have hs : ∀ a ∈ S, |V a ^ 2| ≤ 4 := by
    intro a h
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hv a h) 2).trans (by norm_num)
  have hh : |∑ a ∈ S, V a ^ 2| ≤ N * 4 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa using sum_le_sum hs
  have h₁ := weighted_bound hq (fun a => V a ^ 2) (fun _ => 1) 4 1
    (by norm_num) (by norm_num) hs (by simp)
  simp only [mul_one, sum_const, nsmul_eq_mul, sum_signAt hq, abs_neg, abs_one,
    Nat.abs_cast] at h₁
  have h₂ := weighted_bound hq V V 2 2 (by norm_num) (by norm_num) hv hv
  have h₃ := mul_le_mul (abs_sum_signed_V hq) (abs_sum_V hq) (abs_nonneg _) (by positivity)
  have e (a b : K) : weight a b * kernel a b =
      3 * (weight a b * V a ^ 2) + 6 * (weight a b * (V a * V b)) := by unfold kernel; ring
  simp only [numerator, e, sum_add_distrib, ← mul_sum]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul 6, abs_of_pos (by norm_num : (0 : ℝ) < 3),
    abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  linarith only [h₁, h₂, h₃, hh, mul_le_mul_of_nonneg_right (abs_sum_signed_sq hq)
    (by positivity : 0 ≤ N), Real.sq_sqrt (by positivity : 0 ≤ q)]

private def anchor (i j : Fin 3) (x y : localSet K) : ℝ :=
  quartetV K (refMark i) (refMark j) (some x.val) (some y.val)

private def edge (x y : localSet K) : ℝ := projConfR K (some x.val) (some y.val)

private lemma anchor_affine (hq : Fintype.card K % 4 = 1) (u x y : K)
    (hx : χ (x - u) = 1) :
    quartetV K none (some u) (some x) (some y) = V ((y - u) / (x - u)) := by
  rw [quartetV, Fintype.sum_option, legendreV, one_div, div_eq_inv_mul]
  simp only [projConfR_diag hq, zero_mul, zero_add]
  congr 1
  symm
  refine Fintype.sum_equiv ((Equiv.mulLeft₀ (x - u) (nz hx)).trans (Equiv.addRight u)) _ _
    fun t => ?_
  let z := (x - u) * t + u
  change _ = projConfR K none (some z) * projConfR K (some u) (some z) *
    projConfR K (some x) (some z) * projConfR K (some y) (some z)
  rw [projConfR_none_some hq, projConfR_some_some hq, projConfR_some_some hq,
    projConfR_some_some hq, Basic.quadraticChar_sub_comm hq u z,
    Basic.quadraticChar_sub_comm hq x z, Basic.quadraticChar_sub_comm hq y z,
    show z - u = (x - u) * t by unfold z; ring,
    show z - x = (x - u) * (t - 1) by unfold z; ring,
    show z - y = (x - u) * (t - (y - u) / (x - u)) by
      rw [mul_sub, mul_div_cancel₀ _ (nz hx)]; unfold z; ring]
  simp only [map_mul, hx, one_mul, Int.cast_mul]

private lemma anchors (hq : Fintype.card K % 4 = 1) (x y : localSet K) :
    anchor 0 1 x y = V (y.val / x.val) ∧
    anchor 0 2 x y = V ((1 - y.val) / (1 - x.val)) := by
  obtain ⟨hx, hx'⟩ := (memD hq).mp x.property
  constructor
  · simpa only [anchor, refMark, sub_zero] using anchor_affine hq 0 x.val y.val (by rwa [sub_zero])
  · have e := anchor_affine hq 1 x.val y.val (by rw [Basic.quadraticChar_sub_comm hq]; exact hx')
    rwa [← neg_sub 1 y.val, ← neg_sub 1 x.val, neg_div_neg_eq] at e

private theorem edge_perm (hq : Fintype.card K % 4 = 1) (σ : Equiv.Perm (Fin 3))
    (x y : Spectral.localSet K) :
    Spectral.projConfR K (some (Quartet.permLocal hq σ x).val)
        (some (Quartet.permLocal hq σ y).val) =
      Spectral.projConfR K (some x.val) (some y.val) := by
  obtain ⟨G, hG⟩ := Matrix.ProjGenLinGroup.mk_surjective (Quartet.permPGL (K := K) σ)
  obtain ⟨hd, hs⟩ := Quartet.permPGL_switch_const hq σ G hG
  rw [← Quartet.permLocal_spec hq, ← Quartet.permLocal_spec hq, ← hG,
    Spectral.projConfR_switching hq, hd, one_mul,
    hs _ (.inr (.inr (.inr ⟨x, rfl⟩))), hs _ (.inr (.inr (.inr ⟨y, rfl⟩))), ← sq]
  have he : (quadraticChar K (Spectral.switchScale G (Quartet.refMark (σ⁻¹ 0)) : K) : ℝ) ^ 2 =
      1 := by
    exact_mod_cast quadraticChar_sq_one (Spectral.switchScale G (Quartet.refMark (σ⁻¹ 0))).ne_zero
  rw [he, one_mul]

private lemma rotate (hq : Fintype.card K % 4 = 1) (σ : Equiv.Perm (Fin 3))
    (i j : Fin 3) (x y : localSet K) :
    anchor (σ i) (σ j) (permLocal hq σ x) (permLocal hq σ y) = anchor i j x y := by
  have hm (k : Fin 3) : refMark (K := K) k = none ∨ refMark k = some (0 : K) ∨
      refMark k = some (1 : K) ∨ ∃ z : localSet K, refMark k = some z.val := by
    fin_cases k <;> simp [refMark]
  have h := quartetV_perm_invariance hq σ (hm i) (hm j)
    (c := some x.val) (d := some y.val) (.inr (.inr (.inr ⟨x, rfl⟩)))
    (.inr (.inr (.inr ⟨y, rfl⟩)))
  simp only [pgl2Act_permPGL, permLocal_spec hq] at h
  exact h

private def moment (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (i j k l : Fin 3) : ℝ :=
  ∑ x : localSet K, ∑ y : localSet K, edge x y * anchor i j x y * anchor k l x y

private lemma moment_perm (hq : Fintype.card K % 4 = 1) (σ : Equiv.Perm (Fin 3))
    (i j k l : Fin 3) :
    moment K i j k l = moment K (σ i) (σ j) (σ k) (σ l) := by
  let e := Equiv.ofBijective (permLocal hq σ)
    (Finite.injective_iff_bijective.mp (Row5FiniteFieldChart.permLocal_injective hq σ))
  refine Fintype.sum_equiv e _ _ fun x => Fintype.sum_equiv e _ _ fun y => ?_
  simp only [e, Equiv.ofBijective_apply, edge, edge_perm hq, rotate hq]

private lemma moment_swap (i j k l : Fin 3) :
    moment K i j k l = moment K j i k l := by
  have h (x y : localSet K) : anchor i j x y = anchor j i x y := by
    unfold anchor quartetV
    simp only [mul_comm (projConfR K (refMark i) _) (projConfR K (refMark j) _)]
  simp only [moment, h]

open Row5RuleAndCenterClosing Row5PunctureAndRuleCombinatorics

private lemma third_anchor (hq : Fintype.card K % 4 = 1) (x y : localSet K) :
    anchor 1 2 x y = V ((y.val / x.val) / ((1 - y.val) / (1 - x.val))) := by
  let σ := permJ * permR * permJ
  have h (z : localSet K) : (permLocal hq σ z).val = (1 - z.val⁻¹)⁻¹ :=
    (pgl2Act_permJRJ_some_eq (nz ((memD hq).mp z.property).1) (permLocal_spec hq σ z)).2
  have e : anchor 1 2 x y = anchor 2 1 x y := by
    unfold anchor quartetV
    simp only [mul_comm (projConfR K (refMark 1) _) (projConfR K (refMark 2) _)]
  rw [e, ← rotate hq σ, show σ 2 = 0 by decide, show σ 1 = 1 by decide,
    (anchors hq _ _).1, h, h]
  congr 1
  have hx := nz ((memD hq).mp x.property).1
  have hy := nz ((memD hq).mp y.property).1
  have hy' := nz ((memD hq).mp y.property).2
  rw [inv_div_inv]
  rw [show 1 - x.val⁻¹ = -(1 - x.val) / x.val by field_simp; ring,
    show 1 - y.val⁻¹ = -(1 - y.val) / y.val by field_simp; ring]
  field_simp

theorem opB0_ratios (hq : Fintype.card K % 4 = 1) (x y : localSet K) (hne : x ≠ y) :
    let a := y.val / x.val
    let b := (1 - y.val) / (1 - x.val)
    opB0 K x y = 1 / (4 * R) * (V a + V b + V (a / b)) := by
  rw [opB0, of_apply, ite_eq_right hne]
  exact congrArg (fun t => 1 / (4 * R) * t) (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (anchors hq x y).1 (anchors hq x y).2) (third_anchor hq x y))

private lemma moment_flip (i j k l : Fin 3) :
    moment K i j k l = moment K k l i j := by
  unfold moment
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private lemma symmetry (hq : Fintype.card K % 4 = 1) :
    (∑ x : localSet K, ∑ y : localSet K, edge x y *
      (anchor 0 1 x y + anchor 0 2 x y + anchor 1 2 x y) ^ 2) =
    ∑ x : localSet K, ∑ y : localSet K, edge x y * kernel (y.val / x.val)
      ((1 - y.val) / (1 - x.val)) := by
  have e₁ : moment K 0 1 0 1 = moment K 0 2 0 2 := moment_perm hq permR 0 1 0 1
  have e₂ : moment K 0 2 0 2 = moment K 1 2 1 2 := moment_perm hq permJ 0 2 0 2
  have e₃ : moment K 0 1 0 2 = moment K 0 1 1 2 := by
    rw [moment_swap 0 1]
    exact moment_perm hq permJ 1 0 0 2
  have e₄ : moment K 0 1 1 2 = moment K 0 2 1 2 := by
    rw [moment_flip 0 1, moment_flip 0 2, moment_swap 1 2 0 1]
    exact moment_perm hq permR 2 1 0 1
  have expand (u a b c : ℝ) : u * (a + b + c) ^ 2 =
      u * a * a + u * b * b + u * c * c +
      2 * (u * a * b) + 2 * (u * a * c) + 2 * (u * b * c) := by ring
  have reduce (x y : localSet K) :
      edge x y * kernel (y.val / x.val) ((1 - y.val) / (1 - x.val)) =
      3 * (edge x y * anchor 0 1 x y * anchor 0 1 x y) +
      6 * (edge x y * anchor 0 1 x y * anchor 0 2 x y) := by
    rw [(anchors hq x y).1, (anchors hq x y).2, kernel]
    ring
  simp only [expand, reduce, sum_add_distrib, ← mul_sum]
  unfold moment at *
  linarith

private lemma reindex (hq : Fintype.card K % 4 = 1) :
    (∑ x : localSet K, ∑ y : localSet K, edge x y * kernel (y.val / x.val)
      ((1 - y.val) / (1 - x.val))) = numerator K / 4 := by
  classical
  let T := (S ×ˢ S).filter fun p => admissible p.1 p.2
  let U := (univ : Finset (localSet K × localSet K)).filter fun p => p.1 ≠ p.2
  let f (p : localSet K × localSet K) :=
    edge p.1 p.2 * kernel (ratios p).1 (ratios p).2
  let g (p : K × K) := signAt p.1 * kernel p.1 p.2
  have ht (p : K × K) : p ∈ T ↔ p.1 ∈ S ∧ p.2 ∈ S ∧ admissible p.1 p.2 := by
    simp only [T, mem_filter, mem_product, and_assoc]
  have hu (p : localSet K × localSet K) : p ∈ U ↔ p.1 ≠ p.2 := by simp [U]
  obtain ⟨hm, hi, hs⟩ := ratios_bijective hq
  calc
    _ = ∑ p ∈ U, f p := by
      rw [sum_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      by_cases h : x = y
      · subst y
        simp [edge, projConfR_diag hq]
      · rw [ite_eq_left h]
        rfl
    _ = ∑ p ∈ T, g p := by
      refine sum_bij (fun p _ => ratios p) (fun p hp => (ht _).mpr (hm ((hu p).mp hp)))
        (fun p hp t ht' e => hi ((hu p).mp hp) ((hu t).mp ht') e) ?_ ?_
      · intro p hp
        obtain ⟨t, h, e⟩ := hs ((ht p).mp hp)
        exact ⟨t, (hu t).mpr h, e⟩
      · intro p hp
        obtain ⟨_, _, _, _, _, e⟩ := ratios_spec hq p.1 p.2 ((hu p).mp hp)
        simp only [f, edge, projConfR_some_some hq, g, signAt, ratios, e]
    _ = _ := by
      rw [sum_filter, sum_product, numerator, sum_div]
      refine sum_congr rfl fun a ha => ?_
      rw [sum_div]
      rw [← sum_erase_add _ _ ha]
      have hn : ¬ admissible a a := fun h => h.1 rfl
      simp only [ite_eq_right hn, add_zero]
      refine sum_congr rfl fun b hb => ?_
      obtain ⟨h, hb'⟩ := mem_erase.mp hb
      have e := signed_indicator ha hb' h.symm
      change (if admissible a b then signAt a * kernel a b else 0) = _
      rw [show weight a b * kernel a b / 4 = weight a b / 4 * kernel a b by ring,
        ← e, ite_mul, zero_mul]

private lemma trace_term (hq : Fintype.card K % 4 = 1) (x y : localSet K) :
    opB0 K x y * opB1 K y x = 1 / (16 * q) * (edge x y *
      (anchor 0 1 x y + anchor 0 2 x y + anchor 1 2 x y) ^ 2) := by
  rw [(opB1_isSymm hq).apply]
  change opB0 K x y * (edge x y * opB0 K x y) = _
  by_cases h : x = y
  · subst y
    simp [edge, projConfR_diag hq]
  have e : opB0 K x y = 1 / (4 * R) *
      (anchor 0 1 x y + anchor 0 2 x y + anchor 1 2 x y) := by
    rw [opB0, of_apply, ite_eq_right h]
    rfl
  rw [e, show 1 / (16 * q) = (1 / (4 * R)) ^ 2 by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; norm_num]
  ring

/-- The factor 64 combines the squared entry normalization with the signed indicator. -/
theorem signedPair_formula (hq : Fintype.card K % 4 = 1) :
    evaluate K .signedPair = numerator K / (64 * q * (localSet K).card) := by
  simp only [evaluate, normTrace, trace, diag_apply, Matrix.mul_apply, trace_term hq,
    ← mul_sum, Fintype.card_coe]
  rw [symmetry hq, reindex hq]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

theorem formula_thirteen (hc : Fintype.card K = 13) :
    |numerator K / (64 * q * (localSet K).card)| = 9 / 676 := by
  rw [← signedPair_formula (by rw [hc] : Fintype.card K % 4 = 1)]
  exact signedPair_thirteen hc

theorem abs_signedPair_le (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K) :
    |evaluate K .signedPair| ≤ 7 / R := by
  have hq' : 13 ≤ q := by exact_mod_cast h13
  have hn := card_squares hq h13
  have hd : 4 * ((localSet K).card : ℝ) + 5 = q := by
    exact_mod_cast (show 4 * (localSet K).card + 5 = Fintype.card K by
      have := four_mul_card_localSet hq
      omega)
  have hp : 0 < ((localSet K).card : ℝ) := by linarith
  have hr : R ^ 2 = q := Real.sq_sqrt (by positivity)
  have hr' : 3 ≤ R := by nlinarith [Real.sqrt_nonneg q]
  have h : 36 * q ≤ 448 * ((localSet K).card : ℝ) - 81 * N := by linarith
  have ht : 81 * N * R + 87 * N + 48 * q ≤ 448 * (localSet K).card * R := by
    linarith only [mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg q),
      mul_le_mul_of_nonneg_left hr' (by positivity : 0 ≤ q), hn, hq']
  rw [signedPair_formula hq, abs_div, abs_of_pos (by positivity : 0 < 64 * q *
    ((localSet K).card : ℝ)), div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right ((numerator_bound hq).trans ht)
    (Real.sqrt_nonneg q)).trans (le_of_eq ?_)
  linear_combination 448 * ((localSet K).card : ℝ) * hr

section Limits

variable (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]

theorem tendsto_signedPair_zero (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hgrow : Tendsto (fun n => Fintype.card (F n)) atTop atTop) :
    Tendsto (fun n => evaluate (F n) .signedPair) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => Real.sqrt (Fintype.card (F n))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hgrow)
  refine squeeze_zero_norm' ?_ (ht.const_div_atTop 7)
  filter_upwards [hgrow.eventually (eventually_ge_atTop 13)] with n hn
  rw [Real.norm_eq_abs]
  exact abs_signedPair_le (hq n) hn

def ReducedCancellation : Prop :=
  ∀ w : CenteredWord, w ≠ .signedPair → Tendsto (fun n => evaluate (F n) w) atTop (𝓝 0)

theorem cancellation_of_reducedCancellation (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hgrow : Tendsto (fun n => Fintype.card (F n)) atTop atTop)
    (h : ReducedCancellation F) : Cancellation F := by
  intro w
  by_cases hw : w = .signedPair
  · subst w
    exact tendsto_signedPair_zero F hq hgrow
  exact h w hw

theorem centered_limsup_of_reducedCancellation (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hgrow : Tendsto (fun n => Fintype.card (F n)) atTop atTop)
    (h : ReducedCancellation F) (b : ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ (G : ChebMat4) (δ : ℝ), 0 ≤ δ → δ ≤ 1 → Approximates G δ →
      (∀ i j, G i j = G j i) →
      limsup (fun n => |normTrace (chartCompressed (K := F n) chartShift b ^ 2) -
        (knownSquare G + centeredCorrection b G)|) atTop ≤ 2 * r * (64 * δ) :=
  centered_limsup F hq hgrow (cancellation_of_reducedCancellation F hq hgrow h) b

theorem constant_mark_tendsto_zero (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hgrow : Tendsto (fun n => Fintype.card (F n)) atTop atTop) (b c a d : ℝ) :
    Tendsto (fun n => total (F n) (mark b c (C a) (C d)).words) atTop (𝓝 0) := by
  simp only [constant_mark_rest]
  simpa only [evaluate, mul_zero] using
    (tendsto_signedPair_zero F hq hgrow).const_mul (a * d * crossWeight b c)

/-- Constancy here concerns the slots after forming the cycle, including any lift factors. -/
inductive ConstantSlots : Cycle → Prop
  | zero : ConstantSlots .zero
  | mixed (a d : ℝ) : ConstantSlots (.mixed (C a) (C d))
  | triangle (a d e : ℝ) : ConstantSlots (.triangle (C a) (C d) (C e))
  | marked (a d : ℝ) : ConstantSlots (.marked (C a) (C d))
  | markedTwo (a d e : ℝ) : ConstantSlots (.markedTwo (C a) (C d) (C e))
  | four (a d e f : ℝ) : ConstantSlots (.four (C a) (C d) (C e) (C f))

private lemma constant_rest (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hgrow : Tendsto (fun n => Fintype.card (F n)) atTop atTop)
    (b : ℝ) {w : Cycle} (hw : ConstantSlots w) :
    Tendsto (fun n => (centeredReduceCycle b w).rest (F n)) atTop (𝓝 0) := by
  cases hw with
  | zero | mixed => exact tendsto_const_nhds
  | marked a d => exact constant_mark_tendsto_zero F hq hgrow b b a d
  | four a d e f =>
    change Tendsto (fun n =>
      (centeredReduceCycle 0 (.four (C a) (C d) (C e) (C f))).rest (F n)) _ _
    simp only [constant_quad_rest]
    exact tendsto_const_nhds
  | triangle a d e =>
    simp [centeredReduceCycle, expand, Expansion.estimate, tri, gap,
      Row12CenteredCycleExpansionPush.branch, plus, times,
      keep, scalar, total, evaluate, centered, centerPoly_C, value, pairing, D, normTrace]
  | markedTwo a d e =>
    have eqn (n : ℕ) :
        (centeredReduceCycle b (.markedTwo (C a) (C d) (C e))).rest (F n) =
          e * total (F n) (mark b 0 (C a) (C d)).words := by
      simp [centeredReduceCycle, expand, Expansion.estimate, doubleMark,
        Row12CenteredCycleExpansionPush.branch, plus,
        times, keep, cutMark, scalar, total, evaluate, centered, centerPoly_C, mean_C,
        value, pairing, sandwich, D, normTrace]
    simp only [eqn]
    simpa only [mul_zero] using (constant_mark_tendsto_zero F hq hgrow b 0 a d).const_mul e

theorem constant_cycle_limit (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hgrow : Tendsto (fun n => Fintype.card (F n)) atTop atTop)
    (b : ℝ) {w : Cycle} (hw : ConstantSlots w) :
    Tendsto (fun n => value (F n) b w) atTop (𝓝 (centeredReduceCycle b w).main) := by
  have ht : Tendsto (fun n => Real.sqrt (Fintype.card (F n))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hgrow)
  have hz := (ht.const_div_atTop (centeredReduceCycle b w).cost).add
    (constant_rest F hq hgrow b hw).abs
  rw [abs_zero, add_zero] at hz
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
  filter_upwards [hgrow.eventually (eventually_ge_atTop 13)] with n hn
  rw [Real.norm_eq_abs]
  exact (abs_sub_le _ ((centeredReduceCycle b w).main + (centeredReduceCycle b w).rest (F n))
    _).trans (by
      rw [← sub_sub, add_sub_cancel_left]
      exact add_le_add (centeredReduceCycle_valid (hq n) hn b w) le_rfl)

end Limits

end Paley.FreeProb.Row12SignedPairCancellationPush

end
