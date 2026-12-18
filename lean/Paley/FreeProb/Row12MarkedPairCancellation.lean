/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Row12SingleMarkPairCancellation
import Paley.FreeProb.Row12SignedPairCancellation
import all Paley.FreeProb.Row12SingleMarkPairCancellation
import all Paley.Arithmetic.Toolkit.MultiStepDilatedChains
import all Paley.Arithmetic.Toolkit.DilatedLegendreChains
import all Paley.Arithmetic.Toolkit.SymOnePresentedPartner
import all Paley.Arithmetic.LegendreSymPowerEuler
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.NecklaceLocalFourier
import all Paley.Arithmetic.MellinParityAndKatzMonodromy

/-!
# Cancellation for two marked vertices

The test polynomial z = U₂(V/2) separates the two factors in Cauchy–Schwarz.
The squared factor carrying Uₖ has limiting z-moment one for every k > 0.
The other squared factor has limiting z-moment zero. A sum of squares turns
this difference into a strict gap over extensions. Recurrence of the normalized
Frobenius eigenvalues then rules out top cohomology.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Row12MarkedPairCancellationPush

open Paley.Arithmetic Paley.Arithmetic.LegendreSymPower
open Row12SingleMarkPairCancellationPush AppendixAS3
open Finset Filter Topology Polynomial.Chebyshev

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
local notation "q" => (Fintype.card K : ℝ)
local notation "R" => Real.sqrt q
local notation "V" => legendreV K
local notation "χ" => quadraticChar K
local notation "T" x:max => ({0, 1, x} : Finset K)
local notation "Ω" x:max => (univ.filter (· ∉ T x))

section Geometry

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField
open TameCurveBound LegendreSheaf QuadraticGauss QuadraticKummer
open AppendixAAdmissible AppendixASheaf AppendixAL2 AppendixATameFourier
open AppendixAColumnL2 NecklaceMC NecklaceLocalFourier NecklaceSealing MellinModTwoEuler

local notation "E" => PadicAlgCl 2
local notation "L" n:max => galoisExtension K n
attribute [local instance] extensionFintype extensionDecidableEq

private lemma uRec (k : ℕ) (t : ℝ) : u (k + 2) t = -t * u (k + 1) t - u k t := by
  simp only [u, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, U_add_two, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, pow_add]
  ring

private lemma uDet (k : ℕ) (t : ℝ) :
    u (k + 1) t ^ 2 - u k t * u (k + 2) t = 1 := by
  induction k with
  | zero => rw [uZero, uOne, uTwo]; ring
  | succ k ih =>
    rw [uRec (k + 1)]
    linear_combination ih + u (k + 2) t * uRec k t

private lemma uAdd (i j : ℕ) (t : ℝ) :
    u (i + j + 2) t = u (i + 1) t * u (j + 1) t - u i t * u j t := by
  induction j using Nat.twoStepInduction with
  | zero => rw [Nat.add_zero, uRec, uOne, uZero]; ring
  | one => rw [uRec, uRec i, uTwo, uOne]; ring
  | more j h k =>
    rw [show i + (j + 2) + 2 = (i + j + 2) + 2 by omega, uRec,
      show i + j + 2 + 1 = i + (j + 1) + 2 by omega, k, h, uRec (j + 1), uRec j]
    ring

private lemma uDiff (i : ℕ) (t : ℝ) :
    u (i + 1) t ^ 2 = u i t ^ 2 + u (i + i + 2) t := by
  rw [uAdd]; ring

private lemma uTest (k : ℕ) (t : ℝ) :
    u 2 t * u (k + 1) t ^ 2 =
      u (k + 2) t ^ 2 + u (k + 1) t ^ 2 + u k t ^ 2 - 2 := by
  rw [uTwo]
  linear_combination -2 * uDet k t -
    (u (k + 2) t + u k t - t * u (k + 1) t) * uRec k t

variable [Fact (ringChar K ≠ 2)] {x : K}

/-- Orthogonality for two distinct dilations, including unequal degrees. -/
private lemma pair (hx : x ≠ 0) (hx' : x ≠ 1) (hq : 3 < Fintype.card K)
    (i j : ℕ) (hp : 0 < i + j) :
    |∑ y ∈ Ω x, u i (V (y / x)) * u j (V y)| ≤
      2 * ((i : ℝ) + 1) * (j + 1) * R := by
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  let a := Units.mk0 x hx
  have h₀ : (0 : K) ∈ T x := by simp
  have ha : a.val ∈ T x := by simp [a]
  have hb : (1 : Kˣ).val ∈ T x := by simp
  have hf := Row12SingleMarkPairCancellationPush.column ι h₀ ha i
  have hg := Row12SingleMarkPairCancellationPush.column ι h₀ hb j
  have hs : (T x).card = 3 := by simp [hx.symm, hx'.symm]
  have h := hf.bound hg hs hq (by
    by_cases e : i = j
    · subst j
      rintro ⟨e⟩
      obtain ⟨c, ⟨w⟩⟩ := hf.iso hg e
      obtain ⟨p⟩ := recoverCol _ (covers ι h₀ ha i)
      obtain ⟨v⟩ := recoverCol _ (covers ι h₀ hb i)
      have hn : a ≠ 1 := fun h ↦ hx' (congrArg Units.val h)
      exact dilatedLegendreDatum_not_geom_iso ι hn (s := i) (by omega) (liftIso p v w)
    exact moving_not_iso_of_rank_ne hf.rank hg.rank (by omega))
  simpa only [a, Units.val_mk0, Units.val_one, div_one, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, mul_assoc] using h

private def cost (i j : ℕ) : ℝ := 3 * ((i : ℝ) + 1) ^ 2 * (j + 1) ^ 2

private lemma energyBound (hx : x ≠ 0) (hx' : x ≠ 1) (hq : 3 < Fintype.card K)
    (i j : ℕ) :
    |(∑ y ∈ Ω x, u i (V (y / x)) ^ 2 * u j (V y) ^ 2) - q| ≤ cost i j * R := by
  have step (a b : ℕ) (ha : 0 < a) :
      |∑ y ∈ Ω x, u a (V (y / x)) * u b (V y) ^ 2| ≤
        2 * ((a : ℝ) + 1) * (b + 1) ^ 2 * R := by
    induction b with
    | zero => simpa [uZero] using pair hx hx' hq a 0 (by omega)
    | succ b ih =>
      simp only [uDiff b, mul_add, sum_add_distrib]
      refine (abs_add_le _ _).trans ((add_le_add ih
        (pair hx hx' hq a (b + b + 2) (by omega))).trans ?_)
      push_cast
      exact le_of_eq (by ring)
  induction i with
  | zero =>
    simp only [uZero, one_pow, one_mul]
    induction j with
    | zero =>
      have hs : (T x).card = 3 := by simp [hx.symm, hx'.symm]
      have hr := Real.one_le_sqrt.mpr (show 1 ≤ q by exact_mod_cast (by omega :
        1 ≤ Fintype.card K))
      simp only [uZero, one_pow, sum_const, nsmul_eq_mul, mul_one, cardOpen hs hq]
      norm_num [cost, abs_le]
      linarith
    | succ j ih =>
      have h := pair hx hx' hq 0 (j + j + 2) (by omega)
      simp only [uZero, one_mul] at h
      simp only [uDiff j, sum_add_distrib, add_sub_right_comm _ _ q]
      refine (abs_add_le _ _).trans ((add_le_add ih h).trans ?_)
      unfold cost
      push_cast
      nlinarith only [show 0 ≤ (2 * (j : ℝ) + 3) * R by positivity]
  | succ i ih =>
    simp only [uDiff i, add_mul, sum_add_distrib, add_sub_right_comm _ _ q]
    refine (abs_add_le _ _).trans ((add_le_add ih (step (i + i + 2) j (by omega))).trans ?_)
    unfold cost
    push_cast
    nlinarith only [show 0 ≤ (2 * (i : ℝ) + 3) * ((j : ℝ) + 1) ^ 2 * R by positivity]


private lemma strictCS (p r z : ℝ) (hz : |z| ≤ 3) :
    2592 * |p * r| ≤ 1314 * (p ^ 2 + r ^ 2) - 72 * z * (p ^ 2 - r ^ 2) := by
  have h : 0 ≤ (9 - z ^ 2) * (p ^ 2 + r ^ 2) := by
    apply mul_nonneg _ (by positivity)
    nlinarith [sq_abs z, abs_nonneg z]
  rw [abs_mul]
  have e := sq_nonneg ((36 - z) * |p| - (36 + z) * |r|)
  have d := sq_nonneg (z * (|p| - |r|))
  have w : 2592 * (|p| * |r|) ≤
      1314 * (|p| ^ 2 + |r| ^ 2) - 72 * z * (|p| ^ 2 - |r| ^ 2) := by
    rw [← sq_abs p, ← sq_abs r] at h
    linear_combination e + d + 2 * h
  rwa [sq_abs, sq_abs] at w

private def other (x : K) (s : Bool) (y : K) :=
  if s then V ((1 - y) / (1 - x)) else V (y / x)

private lemma otherEnergy (hq : Fintype.card K % 4 = 1) (hx : x ≠ 0) (hx' : x ≠ 1)
    (s : Bool) (i j : ℕ) :
    |(∑ y ∈ Ω x, u i (other x s y) ^ 2 * u j (V y) ^ 2) - q| ≤ cost i j * R := by
  have hn := Fintype.one_lt_card (α := K)
  cases s
  · exact energyBound hx hx' (by omega) i j
  have a := sub_ne_zero.mpr hx'.symm
  have b : 1 - x ≠ 1 := by simpa using hx
  refine le_trans (le_of_eq (congrArg (fun t ↦ |t - q|) ?_))
    (energyBound a b (by omega) i j)
  have hm (y : K) : 1 - y ∈ T(1 - x) ↔ y ∈ T x := by
    simp only [mem_insert, mem_singleton, sub_eq_zero, sub_eq_self, sub_right_inj,
      show 1 = y ↔ y = 1 from eq_comm]
    tauto
  refine sum_nbij' (1 - ·) (1 - ·) ?_ ?_ (fun y _ ↦ sub_sub_cancel _ _)
    (fun y _ ↦ sub_sub_cancel _ _) (fun y _ ↦ ?_)
  · simp only [mem_filter, mem_univ, true_and, hm, imp_self, implies_true]
  · intro y hy
    simpa only [mem_filter, mem_univ, true_and, ← hm, sub_sub_cancel] using hy
  · simp only [other, ↓reduceIte, legendreV_one_sub hq]

private def loss (i j k : ℕ) :=
  cost i (k + 2) + cost i (k + 1) + cost i k + cost i 0 + cost j 0 + cost j 1

/-- A uniform saving in the leading coefficient, sufficient to exclude top cohomology. -/
private lemma gap (hq : Fintype.card K % 4 = 1) (hx : x ≠ 0) (hx' : x ≠ 1)
    (s : Bool) (i j k : ℕ) :
    ∑ y ∈ Ω x, |u i (V (y / x)) * u (k + 1) (V y) * u j (other x s y)| ≤
      71 / 72 * q + loss i j k * R := by
  let a := fun y ↦ u i (V (y / x))
  let b := fun y ↦ u j (other x s y)
  let c := fun m y ↦ u m (V y)
  let A := fun m ↦ ∑ y ∈ Ω x, a y ^ 2 * c m y ^ 2
  let B := fun m ↦ ∑ y ∈ Ω x, b y ^ 2 * c m y ^ 2
  have ha (m) : |A m - q| ≤ cost i m * R := otherEnergy hq hx hx' false i m
  have hb (m) : |B m - q| ≤ cost j m * R := otherEnergy hq hx hx' s j m
  have e (y : K) (hy : y ∈ Ω x) :
      2592 * |a y * c (k + 1) y * b y| ≤
      1314 * (a y ^ 2 * c (k + 1) y ^ 2 + b y ^ 2 * c 0 y ^ 2) -
      72 * (a y ^ 2 * c (k + 2) y ^ 2 + a y ^ 2 * c (k + 1) y ^ 2 +
        a y ^ 2 * c k y ^ 2 - 2 * (a y ^ 2 * c 0 y ^ 2) -
        (b y ^ 2 * c 1 y ^ 2 - b y ^ 2 * c 0 y ^ 2)) := by
    have hy' : y ≠ 0 := fun h ↦ (mem_filter.mp hy).2 (by simp [h])
    have hz : |u 2 (V y)| ≤ 3 := by
      simpa [u, show (2 : ℝ) + 1 = 3 by norm_num] using abs_chebyshev_torus_le 2 (Units.mk0 y hy')
    refine (strictCS _ _ _ hz).trans (le_of_eq ?_)
    unfold c
    rw [uZero, uOne, mul_pow (a y)]
    have ht := uTest k (V y)
    rw [uTwo] at ht ⊢
    linear_combination -72 * a y ^ 2 * ht
  have h := sum_le_sum e
  simp only [← mul_sum, sum_add_distrib, sum_sub_distrib] at h
  change 2592 * _ ≤ 1314 * (A (k + 1) + B 0) -
    72 * (A (k + 2) + A (k + 1) + A k - 2 * A 0 - (B 1 - B 0)) at h
  change ∑ y ∈ Ω x, |a y * c (k + 1) y * b y| ≤ _
  unfold loss
  simp only [abs_le] at ha hb
  linarith only [h, ha (k + 2), ha (k + 1), ha k, ha 0, hb 0, hb 1]


/-- Along differences of two subsequences the phases tend to one, with the
differences tending to infinity. A strict gap therefore forces an empty spectrum. -/
private lemma emptySpectrum {α : Type*} [Fintype α] (z : α → Circle) {c r : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1)
    (h : ∀ n : ℕ, n ≠ 0 → ‖∑ i, (z i : ℂ) ^ n‖ ≤ 71 / 72 + c * r ^ n) :
    Fintype.card α = 0 := by
  obtain ⟨a, φ, hφ, ht⟩ := CompactSpace.tendsto_subseq (fun n : ℕ ↦ z ^ n)
  let d := fun n ↦ φ (n + n) - φ n
  have hd : Tendsto d atTop atTop := tendsto_atTop_mono
    (f := id) (fun n ↦ by have := hφ.add_le_nat n n; unfold d; simp only [id]; omega) tendsto_id
  have hu : Tendsto (fun n ↦ z ^ d n) atTop (𝓝 1) := by
    have h₂ : Tendsto (fun n : ℕ ↦ n + n) atTop atTop :=
      tendsto_atTop_mono (f := id) (fun n ↦ Nat.le_add_right _ _) tendsto_id
    have hp := (ht.comp h₂).div' ht
    rw [div_self'] at hp
    refine hp.congr fun n ↦ ?_
    change z ^ φ (n + n) / z ^ φ n = _
    rw [← Nat.sub_add_cancel (hφ.monotone (Nat.le_add_left n n)), pow_add,
      mul_div_cancel_right]
  have hc : Continuous (fun y : α → Circle ↦ ‖∑ i, (y i : ℂ)‖) :=
    (continuous_finsetSum _ fun i _ ↦ continuous_subtypeVal.comp (continuous_apply i)).norm
  have he := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').comp hd).const_mul c
  have hh := le_of_tendsto_of_tendsto (hc.continuousAt.tendsto.comp hu)
    (he.const_add (71 / 72)) (by
      filter_upwards [hd.eventually (eventually_gt_atTop 0)] with n hn
      exact h (d n) hn.ne')
  simp at hh
  by_contra hn
  have : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Nat.pos_of_ne_zero hn
  linarith

variable {S : Finset K} {ι : E →+* ℂ}
local notation "Y" => puncturedAffineLine K S

omit [DecidableEq K] in
private lemma noTop {F : WeilSheaf K 2 Y} (hl : F.IsLisse)
    (hw : F.IsPunctuallyPureOfWeight ι 0) (C : ℝ)
    (h : ∀ n : ℕ, n ≠ 0 → ‖ι (∑ᶠ y, F.traceFunction n y)‖ ≤
      71 / 72 * q ^ n + C * R ^ n) :
    Subsingleton (F.geometricCoinvariants hl).carrier := by
  classical
  let A := F.compactlySupportedCohomology 2
  let B := F.compactlySupportedCohomology 1
  have h₁ : B.HasWeightsAtMost ι (Nat.card K) 1 := by
    have h₀ := ((WeilComplex.isMixedOfWeightsAtMost_toComplex_iff _).mpr
      hw.isMixedOfWeightsAtMost).hasWeightsAtMostOver_compactlySupportedCohomology 1
    rw [Int.cast_one, zero_add] at h₀
    exact h₀
  have h₂ : A.IsPureOfWeight ι (Nat.card K) 2 := by
    have h₀ := isPureOfWeightOver_compactlySupportedCohomology_two ι F hl hw
    rw [zero_add] at h₀
    exact h₀
  let W := A.frobeniusEnd.charpoly.roots
  have ht (i : W) : ‖ι (i : E) / (Fintype.card K : ℂ)‖ = 1 := by
    have e := h₂ i ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
      ((Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).mp
        (Multiset.count_pos.mp (Nat.zero_lt_of_lt i.snd.isLt))))
    rw [norm_div, e, Complex.norm_natCast, Nat.card_eq_fintype_card]
    norm_num [Fintype.card_ne_zero]
  let z (i : W) : Circle := ⟨_, mem_sphere_zero_iff_norm.mpr (ht i)⟩
  have hq : 1 < q := by exact_mod_cast Fintype.one_lt_card
  obtain ⟨e⟩ := F.nonempty_equiv_compactlySupportedCohomology_two hl
  suffices ha : Subsingleton A.carrier from e.toLinearEquiv.symm.injective.subsingleton
  refine (Module.finrank_zero_iff («R» := E)).mp ?_
  rw [← LinearMap.card_roots_charpoly A.frobeniusEnd, ← Multiset.card_coe]
  refine emptySpectrum z (c := C + Module.finrank E B.carrier) (r := R / q)
    (by positivity) ((div_lt_one (by positivity)).mpr (by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_lt_self_of_one_lt hq (by norm_num))) ?_
  intro n hn
  have hb : ‖ι (LinearMap.trace E _ (B.frobeniusEnd ^ n))‖ ≤
      Module.finrank E B.carrier * R ^ n := by
    simpa only [Nat.card_eq_fintype_card, Real.sqrt_eq_rpow] using
      h₁.norm_map_trace_frobeniusEnd_pow_le n
  have he : ∑ i : W, ι (i : E) ^ n = ι (LinearMap.trace E _ (A.frobeniusEnd ^ n)) := by
    rw [LinearMap.trace_pow_eq_sum_pow_roots_charpoly, map_multiset_sum, Multiset.map_map]
    change _ = (W.map _).sum
    rw [← Multiset.map_univ]
    simp
  change ‖∑ i : W, (ι (i : E) / (Fintype.card K : ℂ)) ^ n‖ ≤ _
  simp only [div_pow, ← sum_div, he, norm_div, norm_pow, Complex.norm_natCast]
  rw [div_le_iff₀ (by positivity), add_mul, mul_assoc, div_mul_cancel₀ _ (by positivity)]
  have ha := h n hn
  rw [MellinMultConv.curve_trace F hl hn, map_sub] at ha
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add ha hb).trans ?_)
  exact le_of_eq (by ring)


private def Realizes (ι : E →+* ℂ) (S : Finset K) (r : ℕ) (f : K → ℝ)
    (g : ∀ n, L n → ℝ) : Prop :=
  ∃ F : WeilSheaf K 2 (puncturedAffineLine K S), F.IsLisse ∧ F.IsPunctuallyPureOfWeight ι 0 ∧
    (∀ z, Module.finrank E (F.stalk z).carrier = r) ∧ Paired F ∧
    (∀ t (ht : t ∉ S), ι (F.traceFunction 1 (puncturedAffineLinePoint K S t ht)) = f t) ∧
    ∀ n, n ≠ 0 → ∀ z, ι (F.traceFunction n z) =
      g n (puncturedAffineLinePointsEquiv K S (L n) z).val

omit [DecidableEq K] in
private lemma Realizes.mul {r t : ℕ} {f v : K → ℝ} {g w : ∀ n, L n → ℝ}
    (h : Realizes ι S r f g) (k : Realizes ι S t v w) :
    Realizes ι S (r * t) (fun y ↦ f y * v y) (fun n y ↦ g n y * w n y) := by
  obtain ⟨F, hl, hp, hr, ⟨_, h₁, e₁⟩, hf, hg⟩ := h
  obtain ⟨G, hm, hq, hs, ⟨_, h₂, e₂⟩, hv, hw⟩ := k
  refine ⟨F.tensorObj G hl, hl.tensorObj hm, ?_, fun z ↦ ?_, ⟨_, h₂.mul h₁,
    fun n hn z ↦ by rw [traceFunction_tensorObj, e₂ n hn, e₁ n hn]⟩, fun y hy ↦ ?_,
    fun n hn z ↦ ?_⟩
  · simpa only [add_zero] using hp.tensorObj hl hq
  · rw [KatzMC.finrank_stalk_tensorObj, hr, hs]
  · rw [traceFunction_tensorObj, map_mul, hv, hf, Complex.ofReal_mul, mul_comm]
  · rw [traceFunction_tensorObj, map_mul, hw n hn, hg n hn, Complex.ofReal_mul, mul_comm]

omit [DecidableEq K] in
private lemma symExtension (ι : E →+* ℂ) {n : ℕ} (hn : n ≠ 0) (k : ℕ)
    (z : (legendreBase K ↘ Spec (.of K)).fieldPoints (L n)) :
    ι ((normSymPower ι k).traceFunction n z) =
      u k (legendreV (L n) (AppendixASymOne.coord n z)) := by
  rw [sym_value ι hn]
  have h : ι ((MellinMultConv.halfTwist K 2 ι : E) ^ n *
      AppendixASymOne.legFn (AppendixASymOne.coord n z)) =
      ↑(-legendreV (L n) (AppendixASymOne.coord n z)) := by
    rw [map_mul, map_pow, MellinMultConv.map_halfTwist, AppendixASymOne.legFn,
      LegendreSymEuler.legSum, legendreV, ← Nat.card_eq_fintype_card (α := L n),
      nat_card_galoisExtension K _ hn, Nat.card_eq_fintype_card, Nat.cast_pow,
      NecklaceSealing.sqrt_power (by positivity)]
    simp only [LegendreSymEuler.cubic, map_neg, map_intCast, Int.cast_sum, Complex.ofReal_neg,
      map_sum, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sum,
      Complex.ofReal_intCast, Complex.ofReal_pow,
      div_eq_inv_mul, inv_pow, mul_neg]
  rw [map_symTrace ι _ _ h (show ι 1 = ((1 : ℝ) : ℂ) by simp) one_pos, Real.sqrt_one,
    mul_one, Real.one_rpow, one_mul, neg_div, U_eval_neg, Int.cast_negOnePow_natCast, u]

private lemma dilation (ι : E →+* ℂ) {a : Kˣ} (h₀ : (0 : K) ∈ S) (ha : a.val ∈ S)
    (k : ℕ) :
    Realizes ι S (k + 1) (fun y ↦ u k (V (y / a.val)))
      (fun n y ↦ u k (legendreV (L n) (y / algebraMap K _ a.val))) := by
  have h := Row12SingleMarkPairCancellationPush.column ι h₀ ha k
  refine ⟨_, h.geom.1, h.pure, h.rank, h.paired, h.value, fun n hn z ↦ ?_⟩
  let y := (puncturedAffineLinePointsEquiv K S (L n) z).val
  have hy := (puncturedAffineLinePointsEquiv K S (L n) z).property
  let b := algebraMap K (L n) a.val
  have hb : b ≠ 0 := (map_ne_zero _).mpr a.ne_zero
  have ht : ∀ t ∈ punctures K, y / b ≠ algebraMap K (L n) t := by
    intro t ht
    rw [ne_eq, div_eq_iff hb]
    rcases (mem_punctures_iff _).mp ht with rfl | rfl
    · simpa using hy 0 h₀
    · simpa [b] using hy a ha
  let e := puncturedAffineLinePointsEquiv K (punctures K) (L n)
  let w := e.symm ⟨_, ht⟩
  let hl : (normSymPower (K := K) ι k).IsLisse := (dilatedLegendreDatum ι a k).lisse
  have hv := direct_trace hl n w
  rw [show puncturedAffineLinePointsEquiv K _ _ w = _ from e.apply_symm_apply _] at hv
  have he := dilateDatum_trace a (puncturedDatum _ _ hl) n (y / b)
  rw [show algebraMap K (L n) a.val * (y / b) = y from mul_div_cancel₀ _ hb] at he
  rw [col, column_all, dilatedLegendreDatum, he, hv, symExtension ι hn,
    AppendixASymOne.coord, show puncturedAffineLinePointsEquiv K _ _ w = _
      from e.apply_symm_apply _]


open MvPolynomial in
private lemma reflect {r : ℕ} {f : K → ℝ} {g : ∀ n, L n → ℝ} (hx : x ≠ 0) (hx' : x ≠ 1)
    (h : Realizes ι (T(1 - x)) r f g) :
    Realizes ι (T x) r (fun y ↦ f (1 - y)) (fun n y ↦ g n (1 - y)) := by
  have ha : 1 - x ∉ punctures K := by simp [punctures, hx, sub_ne_zero.mpr hx'.symm]
  have hb : x ∉ punctures K := by simp [punctures, hx, hx']
  obtain ⟨e, i, j, oe, oi, oj, ci, cj, ce⟩ := movingPermIso permRr ha hb
    (by rw [permPGL_permRr, pgl2Act_oneSubGL, sub_sub_cancel])
  rw [show permRr⁻¹ = permRr by simp [permRr], mobiusPerm_permRr] at ce
  have hc (n : ℕ) (z : (puncturedAffineLine K (T x) ↘ Spec (.of K)).fieldPoints (L n)) :
      (puncturedAffineLinePointsEquiv K (T(1 - x)) _ (e.hom.mapFieldPoints _ z)).val =
        1 - (puncturedAffineLinePointsEquiv K (T x) _ z).val := by
    rw [← coord_incl cj, ← coord_incl ci, ← baseCoord_mobiusOneSub]
    exact congrArg (AppendixASheaf.baseCoord (L n)) (Subtype.ext (by
      simp only [Scheme.Hom.mapFieldPoints_coe, Category.assoc, ce]; rfl))
  obtain ⟨F, hl, hp, hr, ⟨v, ⟨w, a, p, hw⟩, hv⟩, hf, hg⟩ := h
  refine ⟨(upperStar e.hom).obj F, hl.upperStar _, hp.upperStar _,
    finrank_stalk_upperStar_of_const _ hr, ?_, fun y hy ↦ ?_, fun n hn z ↦ ?_⟩
  · obtain ⟨v', w', p', he⟩ := graph_pair p (X (some ()) - (1 - X none))
    have ht (n : ℕ) (y : L n) := he n y (1 - y) (fun t ↦ by
      rw [map_sub, aeval_X, map_sub, map_one, aeval_X, sub_eq_zero]; rfl)
    refine ⟨_, ⟨_, a, p', fun n hn y hy ↦ ?_⟩, fun n hn z ↦ ?_⟩
    · let z := (puncturedAffineLinePointsEquiv K (T x) (L n)).symm ⟨y, hy⟩
      have hd := hc n z
      rw [show puncturedAffineLinePointsEquiv K _ _ z = _
        from Equiv.apply_symm_apply _ _] at hd
      rw [(ht n y).2, ← hd]
      exact hw n hn _ (puncturedAffineLinePointsEquiv K _ _ _).property
    rw [traceFunction_upperStar, hv n hn, hc, (ht n _).1]
  · have hy' : 1 - y ∉ T(1 - x) := by
      simp only [mem_insert, mem_singleton, not_or] at hy
      simp [hy.1, sub_ne_zero.mpr (Ne.symm hy.2.1), hy.2.2]
    rw [traceFunction_upperStar, ← hf _ hy']
    congr 2
    apply (puncturedAffineLinePointsEquiv K _ _).injective
    apply Subtype.ext
    have hpt (D : Finset K) (t : K) (ht : t ∉ D) :
        (puncturedAffineLinePointsEquiv K D (L 1) (puncturedAffineLinePoint K D t ht)).val =
          algebraMap K _ t := fieldPointsEquiv_puncturedAffineLinePoint _ _ _ _
    rw [hc, hpt, hpt, map_sub, map_one]
  · rw [traceFunction_upperStar, hg n hn, hc]

private lemma realization (ι : E →+* ℂ) (hx : x ≠ 0) (hx' : x ≠ 1) (s : Bool) (j : ℕ) :
    Realizes ι (T x) (j + 1) (fun y ↦ u j (other x s y))
      (fun n y ↦ u j (other (algebraMap K (L n) x) s y)) := by
  cases s
  · exact dilation ι (a := Units.mk0 x hx) (by simp) (by simp) j
  have h := reflect hx hx' (dilation ι (S := T(1 - x))
    (a := Units.mk0 (1 - x) (sub_ne_zero.mpr hx'.symm)) (by simp) (by simp) j)
  simpa only [Units.val_mk0, map_sub, map_one, other, ↓reduceIte] using h


private lemma Realizes.bound {r : ℕ} {f : K → ℝ} {g : ∀ n, L n → ℝ}
    (h : Realizes ι (T x) r f g) (hx : x ≠ 0) (hx' : x ≠ 1) (hq : 3 < Fintype.card K)
    (C : ℝ) (he : ∀ n, n ≠ 0 →
      ∑ y ∈ univ.filter (· ∉ ({0, 1, algebraMap K (L n) x} : Finset (L n))), |g n y| ≤
        71 / 72 * q ^ n + C * R ^ n)
    {Z : Finset K} (hz : Z ⊆ T x) :
    |∑ y ∈ Ω x, mask Z y * f y| ≤ 2 * (r : ℝ) * R := by
  obtain ⟨F, hl, hp, hr, hf, hv, hg⟩ := h
  let G := maskTwistOnPunctured (T x) Z hz F
  have hm : G.IsLisse := isLisse_maskTwistOnPunctured _ _ hz hl
  have hw := isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ hz hp
  have hc : Subsingleton (G.geometricCoinvariants hm).carrier := by
    refine noTop hm hw C fun n hn ↦ ?_
    classical
    let e := puncturedAffineLinePointsEquiv K (T x) (L n)
    let P := fun y : L n ↦ ∀ a ∈ T x, y ≠ algebraMap K (L n) a
    have mem (y : L n) : y ∈ univ.filter (· ∉ ({0, 1, algebraMap K (L n) x} :
        Finset (L n))) ↔ P y := by simp [P]
    let ft : Fintype (Subtype P) := inferInstance
    have h' := he n hn
    rw [sum_subtype _ (p := P) (F := ft) mem] at h'
    rw [← finsum_comp_equiv e.symm, finsum_eq_sum_of_fintype, map_sum]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun y _ ↦ ?_).trans h')
    have eq : G.traceFunction n (e.symm y) =
        (∏ a ∈ Z, (quadraticChar (L n) (y.val - algebraMap K _ a) : E)) *
          F.traceFunction n (e.symm y) := by
      unfold G
      rw [maskTwistOnPunctured, KatzMC.traceFunction_kummerTwist]
      have k := traceFunction_maskKummerOnPunctured_extension K 2 _ _ hz hn (e.symm y)
      rw [show puncturedAffineLinePointsEquiv K _ _ (e.symm y) = y from
        e.apply_symm_apply y] at k
      exact congrArg (· * _) k
    rw [eq, map_mul, hg n hn, show puncturedAffineLinePointsEquiv K _ _ (e.symm y) = y
      from e.apply_symm_apply y, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    apply mul_le_of_le_one_left (abs_nonneg _)
    rw [map_prod, norm_prod]
    refine prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun a _ ↦ ?_
    rw [map_intCast, Complex.norm_intCast]
    exact_mod_cast abs_quadraticChar_le_one _
  have hs : (T x).card = 3 := by simp [hx.symm, hx'.symm]
  obtain ⟨z, _, hz'⟩ := exists_mem_notMem_of_card_lt_card
    (show (T x).card < (univ : Finset K).card by rwa [card_univ, hs])
  have ht := pairedEuler hm (fun y ↦
    (finrank_stalk_maskTwistOnPunctured _ _ hz F y).trans (hr y)) (hf.mask _ hz) hz'
  have hd := norm_sum_puncturedAffineLine_le_of_eulerChar (by simp) hm hc hw ht
  rw [hs, Nat.card_eq_fintype_card, zero_add, ← Real.sqrt_eq_rpow, Nat.cast_mul,
    show ((↑(3 + 1 - 2 : ℕ)) : ℝ) = 2 by norm_num] at hd
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sum]
  refine le_trans (le_of_eq (congrArg norm (sum_congr rfl fun y hy ↦ ?_))) hd
  unfold G
  rw [dite_eq_left (mem_filter.mp hy).2, map_traceFunction_maskTwistOnPunctured, hv,
    Complex.ofReal_mul]

omit [Fact (ringChar K ≠ 2)] in
private lemma triple (hq : Fintype.card K % 4 = 1) (hx : x ≠ 0) (hx' : x ≠ 1)
    (s : Bool) (i j k : ℕ) {Z : Finset K} (hz : Z ⊆ T x) :
    |∑ y ∈ Ω x, mask Z y * (u i (V (y / x)) * u (k + 1) (V y) * u j (other x s y))| ≤
      2 * (((i + 1) * (k + 1 + 1) * (j + 1) : ℕ) : ℝ) * R := by
  let _ : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  have h := dilation ι (a := (1 : Kˣ)) (S := T x) (by simp) (by simp) (k + 1)
  simp only [Units.val_one, map_one, div_one] at h
  have a := realization ι hx hx' false i
  simp only [other, Bool.false_eq_true, ↓reduceIte] at a
  have ht := (a.mul h).mul (realization ι hx hx' s j)
  have := Fintype.one_lt_card (α := K)
  refine ht.bound hx hx' (by omega) (loss i j k) (fun n hn ↦ ?_) hz
  have hc : Fintype.card (L n) = Fintype.card K ^ n := by
    rw [← Nat.card_eq_fintype_card, nat_card_galoisExtension K _ hn, Nat.card_eq_fintype_card]
  have hq' : Fintype.card (L n) % 4 = 1 := by rw [hc, Nat.pow_mod, hq, one_pow]; rfl
  let _ : Fact (ringChar (L n) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq'⟩
  have hh := gap hq' ((map_ne_zero (algebraMap K (L n))).mpr hx)
    (by simpa using (algebraMap K (L n)).injective.ne hx') s i j k
  rw [hc, Nat.cast_pow, NecklaceSealing.sqrt_power (by positivity)] at hh
  exact hh

end Geometry


section Ratios

open Row5PunctureAndRuleCombinatorics

variable {x : K} {S D : Finset K} {f g : K → ℝ} {C : ℝ} {k : ℕ}

private def Masked (C : ℝ) (S : Finset K) (f : K → ℝ) : Prop :=
  ∀ Z ⊆ S, |∑ y ∈ univ.filter (· ∉ S), mask Z y * f y| ≤ C

private lemma Masked.congr (h : Masked C S f)
    (e : ∀ y ∉ S, f y = g y) : Masked C S g := by
  intro Z hz
  refine le_trans (le_of_eq (congrArg abs (sum_congr rfl fun y hy ↦ ?_))) (h Z hz)
  rw [e y (mem_filter.mp hy).2]

private lemma Masked.scale (h : Masked C S f) (a : K) :
    Masked C S fun y ↦ (χ a : ℝ) * f y := by
  intro Z hz
  simp only [mul_left_comm (mask Z _) (χ a : ℝ), ← mul_sum, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_quadraticChar_le_one a)).trans (h Z hz)

private lemma Masked.shift (h : Masked C S f) {a : K} (ha : a ∈ S) :
    Masked C S fun y ↦ (χ (y - a) : ℝ) * f y := by
  intro Z hz
  let W := if a ∈ Z then Z.erase a else insert a Z
  have hw : W ⊆ S := by
    unfold W
    split
    · exact (erase_subset _ _).trans hz
    exact insert_subset_iff.mpr ⟨ha, hz⟩
  refine le_trans (le_of_eq (congrArg abs (sum_congr rfl fun y hy ↦ ?_))) (h W hw)
  have hn : y ∉ insert a S := by rw [insert_eq_of_mem ha]; exact (mem_filter.mp hy).2
  rw [← mul_assoc, NecklaceSealing.mask_times_shift a hn]

private lemma Masked.pull (e : K ≃ K) (he : ∀ y, e y ∈ S ↔ y ∈ D)
    (hm : ∀ a ∈ S, ∀ v : K → ℝ, Masked C D v →
      Masked C D fun y ↦ (χ (e y - a) : ℝ) * v y)
    (hf : Masked C D fun y ↦ f (e y)) : Masked C S f := by
  intro Z hz
  have h : Masked C D fun y ↦ mask Z (e y) * f (e y) := by
    induction Z using Finset.induction_on with
    | empty => simpa only [mask, prod_empty, one_mul] using hf
    | insert a Z ha ih =>
      obtain ⟨ha', hz'⟩ := insert_subset_iff.mp hz
      simpa only [mask, prod_insert ha, mul_assoc] using hm a ha' _ (ih hz')
  have k := h ∅ (empty_subset _)
  simp only [mask, prod_empty, one_mul] at k
  refine le_trans (le_of_eq (congrArg abs ?_)) k
  symm
  refine sum_nbij' e e.symm ?_ ?_ (fun y _ ↦ e.symm_apply_apply y)
    (fun y _ ↦ e.apply_symm_apply y) (fun _ _ ↦ rfl)
  · simp [he]
  · simp [← he]

private lemma Masked.power (h : Masked C (base x) f) (k : ℕ) :
    Masked C (base x) fun y ↦ (χ y : ℝ) ^ k * f y := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    simpa only [sub_zero, pow_succ', mul_assoc] using ih.shift (a := 0) (by simp [base])

local notation "W" k:max y:max => Polynomial.eval (V y / 2) (U ℝ (k : ℕ))

private lemma invert (h : Masked C (base x⁻¹) (fun y ↦ W k y * f y))
    (e : ∀ y ∉ base x⁻¹, f y = g y⁻¹) :
    Masked C (base x) fun y ↦ W k y * g y := by
  refine Masked.pull (D := base x⁻¹) (Equiv.inv K) ?_ ?_ ((h.power k).congr ?_)
  · simp [base, inv_eq_iff_eq_inv]
  · intro a ha' v hv
    by_cases h₀ : a = 0
    · subst a
      refine (hv.shift (a := 0) (by simp [base])).congr fun y hy ↦ ?_
      have hy₀ : y ≠ 0 := fun e ↦ hy (by simp [base, e])
      simp only [Equiv.inv_apply, sub_zero, quadraticChar_inv_real _ hy₀]
    have hi : a⁻¹ ∈ base x⁻¹ := by
      simp only [base, mem_insert, mem_singleton] at ha'
      rcases ha' with e | e | e <;> simp [e, base]
    refine (((hv.shift hi).shift (a := 0) (by simp [base])).scale (-a)).congr fun y hy ↦ ?_
    have hy₀ : y ≠ 0 := fun e ↦ hy (by simp [base, e])
    simp only [Equiv.inv_apply, sub_zero,
      show y⁻¹ - a = -a * (y - a⁻¹) * y⁻¹ by field_simp; ring, map_mul, Int.cast_mul,
      quadraticChar_inv_real _ hy₀]
    ring
  · intro y hy
    have hy₀ : y ≠ 0 := fun e ↦ hy (by simp [base, e])
    rw [Equiv.inv_apply, invV hy₀, e y hy]
    rcases quadraticChar_dichotomy hy₀ with hχ | hχ
    · simp [hχ]
    simp only [hχ, Int.cast_neg, Int.cast_one, neg_one_mul, neg_div, U_eval_neg,
      Int.cast_negOnePow_natCast, mul_assoc]

private lemma reflectBound (hq : Fintype.card K % 4 = 1)
    (h : Masked C (base (1 - x)) (fun y ↦ W k y * f y))
    (e : ∀ y ∉ base (1 - x), f y = g (1 - y)) :
    Masked C (base x) fun y ↦ W k y * g y := by
  refine Masked.pull (D := base (1 - x)) (Equiv.subLeft 1) ?_ ?_ (h.congr ?_)
  · intro y
    simp only [Equiv.subLeft_apply, base, mem_insert, mem_singleton, sub_eq_zero,
      sub_eq_self, show 1 - y = x ↔ y = 1 - x by rw [eq_comm (a := y), sub_eq_iff_eq_add,
        sub_eq_iff_eq_add, add_comm x],
      show 1 = y ↔ y = 1 from eq_comm]
    tauto
  · intro z hz v hv
    have hm : 1 - z ∈ base (1 - x) := by
      simp only [base, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> simp [base]
    refine (hv.shift hm).congr fun y _ ↦ ?_
    rw [Equiv.subLeft_apply, Basic.quadraticChar_sub_comm hq y (1 - z),
      show 1 - z - y = 1 - y - z by ring]
  · intro y hy
    rw [Equiv.subLeft_apply, legendreV_one_sub hq, e y hy]

private lemma twist (hq : Fintype.card K % 4 = 1)
    (h : Masked C (base x) (fun y ↦ W k y * f y)) :
    Masked C (base x) fun y ↦ W k y *
      ((χ (y / x) : ℝ) * χ ((1 - y) / (1 - x)) * f y) := by
  have k := (((h.shift (a := 0) (by simp [base])).shift (a := 1) (by simp [base])).scale
    x⁻¹).scale (1 - x)⁻¹
  refine k.congr fun y _ ↦ ?_
  simp only [sub_zero, div_eq_mul_inv, map_mul, Int.cast_mul, Basic.quadraticChar_sub_comm hq 1 y]
  ring

private lemma unsigned (h : Masked C (base x) (fun y ↦ u k (V y) * f y)) :
    Masked C (base x) fun y ↦ W k y * f y := by
  intro Z hz
  have ht := h Z hz
  simpa only [u, mul_assoc, mul_left_comm (mask Z _) ((-1 : ℝ) ^ k), ← mul_sum,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using ht

local notation "M" d:max k:max => ((d : ℝ) * ((k : ℝ) + 1) * R)

private lemma firstCross (hq : Fintype.card K % 4 = 1) (hx : x ≠ 0) (hx' : x ≠ 1)
    (hk : 0 < k) : Masked (M 8 k) (base x)
      fun y ↦ W k y * (V (y / x) * V ((1 - y) / (1 - x))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  apply unsigned
  intro Z hz
  have h := triple hq hx hx' true 1 1 k hz
  simp only [other, ↓reduceIte, uOne, neg_mul, mul_neg, neg_neg, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one] at h
  refine le_trans (le_of_eq (congrArg abs (sum_congr rfl fun y _ ↦ ?_))) (h.trans_eq ?_)
  · ring
  · push_cast; ring

private lemma firstSquare (hq : Fintype.card K % 4 = 1) (hx : x ≠ 0) (hx' : x ≠ 1)
    (hk : 0 < k) : Masked (M 6 k) (base x)
      fun y ↦ W k y * (V (y / x) ^ 2 - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  apply unsigned
  intro Z hz
  have h := triple hq hx hx' false 0 2 k hz
  simp only [other, Bool.false_eq_true, ↓reduceIte, uZero, one_mul, uTwo, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one] at h
  exact h.trans_eq (by push_cast; ring)

private lemma secondSquare (hq : Fintype.card K % 4 = 1) (hx : x ≠ 0) (hx' : x ≠ 1)
    (hk : 0 < k) : Masked (M 6 k) (base x)
      fun y ↦ W k y * (V ((1 - y) / (1 - x)) ^ 2 - 1) :=
  reflectBound hq (firstSquare hq (sub_ne_zero.mpr hx'.symm) (by simpa using hx) hk)
    (by intros; rw [sub_sub_cancel])

private lemma thirdSquare (hq : Fintype.card K % 4 = 1) (hx : x ≠ 0) (hx' : x ≠ 1)
    (hk : 0 < k) : Masked (M 6 k) (base x)
      fun y ↦ W k y * (V ((y / x) / ((1 - y) / (1 - x))) ^ 2 - 1) := by
  have hb : x⁻¹ ≠ 1 := by simpa using hx'
  refine invert (secondSquare hq (inv_ne_zero hx) hb hk) fun y hy ↦ ?_
  have hy₀ : y ≠ 0 := fun e ↦ hy (by simp [base, e])
  have hy₁ : 1 - y ≠ 0 := sub_ne_zero.mpr fun e ↦ hy (by simp [base, ← e])
  have hn := div_ne_zero hy₁ (sub_ne_zero.mpr hb.symm)
  have hx₁ := sub_ne_zero.mpr hx'.symm
  rw [show (y⁻¹ / x) / ((1 - y⁻¹) / (1 - x)) = ((1 - y) / (1 - x⁻¹))⁻¹ by
        have hy' := sub_ne_zero.mp hy₁
        field_simp
        ring, invV hn, mul_pow, ← Int.cast_pow, quadraticChar_sq_one hn, Int.cast_one, one_mul]

private lemma secondCross (hq : Fintype.card K % 4 = 1) (hx : x ≠ 0) (hx' : x ≠ 1)
    (hk : 0 < k) : Masked (M 8 k) (base x)
      fun y ↦ W k y * (V (y / x) * V ((y / x) / ((1 - y) / (1 - x)))) := by
  have ha := inv_ne_zero hx
  have hb : x⁻¹ ≠ 1 := by simpa using hx'
  refine invert (twist hq (firstCross hq ha hb hk)) ?_
  · intro y hy
    have hy₀ : y ≠ 0 := fun e ↦ hy (by simp [base, e])
    have hy₁ : 1 - y ≠ 0 := sub_ne_zero.mpr fun e ↦ hy (by simp [base, ← e])
    have hx₁ := sub_ne_zero.mpr hx'.symm
    rw [show (y⁻¹ / x) / ((1 - y⁻¹) / (1 - x)) = ((1 - y) / (1 - x⁻¹))⁻¹ by
          have hy' := sub_ne_zero.mp hy₁
          field_simp
          ring,
      show y⁻¹ / x = (y / x⁻¹)⁻¹ by simp [div_eq_mul_inv, mul_comm],
      invV (div_ne_zero hy₀ ha), invV (div_ne_zero hy₁ (sub_ne_zero.mpr hb.symm))]
    ring

private lemma thirdCross (hq : Fintype.card K % 4 = 1) (hx : x ≠ 0) (hx' : x ≠ 1)
    (hk : 0 < k) : Masked (M 8 k) (base x)
      fun y ↦ W k y * (V ((1 - y) / (1 - x)) * V ((y / x) / ((1 - y) / (1 - x)))) := by
  have ha := sub_ne_zero.mpr hx'.symm
  have hb : 1 - x ≠ 1 := by simpa using hx
  refine reflectBound hq (twist hq (secondCross hq ha hb hk)) ?_
  · intro y hy
    have hy₀ : y ≠ 0 := fun e ↦ hy (by simp [base, e])
    have hy₁ : 1 - y ≠ 0 := sub_ne_zero.mpr fun e ↦ hy (by simp [base, ← e])
    have hz := div_ne_zero (div_ne_zero hy₀ ha) (div_ne_zero hy₁ hx)
    simp only [sub_sub_cancel]
    rw [← inv_div (y / (1 - x)) ((1 - y) / x), invV hz, div_eq_mul_inv (y / (1 - x)),
      map_mul, Int.cast_mul,
      quadraticChar_inv_real _ (div_ne_zero hy₁ hx)]
    ring

/-- All three masked products of distinct ratios, with the positive-degree mark. -/
theorem abs_sum_mask_weighted_cross_le (hq : Fintype.card K % 4 = 1)
    (hx : x ≠ 0) (hx' : x ≠ 1) (hk : 0 < k) {Z : Finset K} (hz : Z ⊆ T x) :
    let a := fun y : K ↦ y / x
    let b := fun y : K ↦ (1 - y) / (1 - x)
    let m := fun y ↦ mask Z y * W k y
    |∑ y ∈ Ω x, m y * (V (a y) * V (b y))| ≤ M 8 k ∧
    |∑ y ∈ Ω x, m y * (V (a y) * V (a y / b y))| ≤ M 8 k ∧
    |∑ y ∈ Ω x, m y * (V (b y) * V (a y / b y))| ≤ M 8 k := by
  simp only [mul_assoc (mask Z _)]
  exact ⟨firstCross hq hx hx' hk Z hz, secondCross hq hx hx' hk Z hz,
    thirdCross hq hx hx' hk Z hz⟩

/-- The centered squares are the second Chebyshev polynomials of the three ratios. -/
theorem abs_sum_mask_weighted_squares_le (hq : Fintype.card K % 4 = 1)
    (hx : x ≠ 0) (hx' : x ≠ 1) (hk : 0 < k) {Z : Finset K} (hz : Z ⊆ T x) :
    let a := fun y : K ↦ y / x
    let b := fun y : K ↦ (1 - y) / (1 - x)
    let m := fun y ↦ mask Z y * W k y
    |∑ y ∈ Ω x, m y * (V (a y) ^ 2 - 1)| ≤ M 6 k ∧
    |∑ y ∈ Ω x, m y * (V (b y) ^ 2 - 1)| ≤ M 6 k ∧
    |∑ y ∈ Ω x, m y * (V (a y / b y) ^ 2 - 1)| ≤ M 6 k := by
  simp only [mul_assoc (mask Z _)]
  exact ⟨firstSquare hq hx hx' hk Z hz, secondSquare hq hx hx' hk Z hz,
    thirdSquare hq hx hx' hk Z hz⟩

private lemma combined (hq : Fintype.card K % 4 = 1) (hx : x ≠ 0) (hx' : x ≠ 1)
    (hk : 0 < k) : Masked (M 72 k) (base x) fun y ↦ W k y *
      (V (y / x) + V ((1 - y) / (1 - x)) + V ((y / x) / ((1 - y) / (1 - x)))) ^ 2 := by
  have h₀ : Masked (M 2 k) (base x) (fun y ↦ W k y * 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    apply unsigned
    intro Z hz
    have ht := triple hq hx hx' false 0 0 k hz
    simp only [base, uZero, one_mul, mul_one, Nat.zero_add, Nat.cast_add, Nat.cast_one,
      Nat.succ_eq_add_one] at ht ⊢
    exact ht
  intro Z hz
  obtain ⟨a, b, c⟩ := abs_sum_mask_weighted_squares_le hq hx hx' hk hz
  obtain ⟨d, e, f⟩ := abs_sum_mask_weighted_cross_le hq hx hx' hk hz
  have g := h₀ Z hz
  have eq (m u v w : ℝ) : m * (u + v + w) ^ 2 =
      m * (u ^ 2 - 1) + m * (v ^ 2 - 1) + m * (w ^ 2 - 1) +
        2 * (m * (u * v)) + 2 * (m * (u * w)) + 2 * (m * (v * w)) + 3 * m := by ring
  simp only [← mul_assoc (mask Z _)]
  simp only [eq, sum_add_distrib, ← mul_sum]
  have combine {a b c d e f g : ℝ} (ha : |a| ≤ M 6 k) (hb : |b| ≤ M 6 k)
      (hc : |c| ≤ M 6 k) (hd : |d| ≤ M 8 k) (he : |e| ≤ M 8 k) (hf : |f| ≤ M 8 k)
      (hg : |g| ≤ M 2 k) :
      |a + b + c + 2 * d + 2 * e + 2 * f + 3 * g| ≤ M 72 k := by
    simp only [abs_le] at ha hb hc hd he hf hg ⊢
    constructor <;> linarith only [ha, hb, hc, hd, he, hf, hg]
  simp only [mul_one] at g
  exact combine a b c d e f g

open Paley.Spectral Paley.Quartet
local notation "D₀" => localSet K

private lemma localize (x : D₀) (s : Bool) (h : Masked C (base x.val) f) :
    |∑ y ∈ univ.erase x, flag s (y.val - x.val) * f y.val| ≤ C := by
  have ht : Masked C (poles x.val) (fun t ↦ f (t + x.val)) := by
    refine Masked.pull (D := base x.val) (Equiv.addRight (-x.val)) ?_ ?_ ?_
    · intro y
      simp only [Equiv.coe_addRight, ← sub_eq_add_neg, base, poles, mem_insert, mem_singleton,
        sub_eq_zero, sub_left_inj, sub_eq_neg_self]
      grind
    · intro a ha v hv
      have hm : a + x.val ∈ base x.val := by
        simp only [poles, mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl | rfl <;> simp [base]
      refine (hv.shift hm).congr fun y _ ↦ ?_
      rw [Equiv.coe_addRight, show y - (a + x.val) = y + -x.val - a by ring]
    · simpa only [Equiv.coe_addRight, neg_add_cancel_right] using h
  have hu := localMasks x s (fun t ↦ f (t + x.val)) 0 C
  simp only [ite_self, sub_zero, zero_div, mainTerm, sub_add_cancel] at hu
  exact hu ht

/-- Pointwise signed or unsigned row bound before polynomial expansion. -/
theorem abs_sum_cheb_opB0_sq_le (hq : Fintype.card K % 4 = 1) (x : D₀) (s : Bool)
    (hk : 0 < k) :
    |∑ y ∈ univ.erase x, (if s then (χ (y.val - x.val) : ℝ) else 1) *
      W k y.val * opB0 K x y ^ 2| ≤ 9 / 2 * ((k : ℝ) + 1) / R := by
  obtain ⟨ha, hb⟩ := (mem_filter.mp x.property).2
  have h := localize x s (combined hq (nz ha) (sub_ne_zero.mp (nz hb)) hk)
  have hr : 0 < q := by positivity
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 16 * R by positivity)
  rw [← mul_assoc, mul_right_comm _ _ R, mul_assoc 16 R R, ← sq, Real.sq_sqrt hr.le]
  convert h using 1
  · rw [← abs_of_pos (show 0 < 16 * q by positivity), ← abs_mul, mul_sum]
    congr 1
    refine sum_congr rfl fun y hy ↦ ?_
    have he := Row12SignedPairCancellationPush.opB0_ratios hq x y (mem_erase.mp hy).1.symm
    dsimp only at he
    rw [he, mul_pow, div_pow, mul_pow, Real.sq_sqrt hr.le]
    unfold flag
    field_simp
    ring
  · ring

end Ratios


open Paley.Spectral Paley.Quartet
open Row12CenteredCycleExpansionPush Row12GrowingShiftedMomentsBridge
open Row12SecondMomentPush Row12FromOpenWordBridge ChartToOpenPathComparison
open FiveFaceCliqueBridge TwoCopiesRowLimitBridge Row12TwoCopyOperatorBridge
open Row12SpectralTailAndAnchorBridge Row12IndependentMarkBridge Row12DistinctTripleRepair
open CliqueFrameArithmeticBridge QuartetFreeMoments

local notation "D₀" => localSet K

private lemma rowInterpolate (hq : Fintype.card K % 4 = 1) (x : D₀)
    (b c : ℝ) (f : D₀ → ℝ) {C : ℝ} (h : ∀ s : Bool,
      |∑ y ∈ univ.erase x, flag s (y.val - x.val) * f y * opB0 K x y ^ 2| ≤ C) :
    |∑ y ∈ univ.erase x, f y * opBb K b x y * opBb K c x y| ≤
      (|sameWeight b c| + |crossWeight b c|) * C := by
  let m (s : Bool) := ∑ y ∈ univ.erase x, flag s (y.val - x.val) * f y * opB0 K x y ^ 2
  have e : (∑ y ∈ univ.erase x, f y * opBb K b x y * opBb K c x y) =
      sameWeight b c * m false + crossWeight b c * m true := by
    unfold m
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun y hy ↦ ?_
    have hn : y.val ≠ x.val := fun e ↦ (mem_erase.mp hy).1 (Subtype.ext e)
    have he : (χ (y.val - x.val) : ℝ) ^ 2 = 1 := by
      exact_mod_cast quadraticChar_sq_one (sub_ne_zero.mpr hn)
    simp only [opBb, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, opB1,
      Matrix.of_apply, projConfR_some_some hq, sameWeight, crossWeight, flag,
      Bool.false_eq_true, ↓reduceIte]
    rw [Basic.quadraticChar_sub_comm hq x.val y.val]
    linear_combination b * c * f y * opB0 K x y ^ 2 * he
  rw [e, add_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul (crossWeight b c)]
  exact add_le_add (mul_le_mul_of_nonneg_left (h false) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (h true) (abs_nonneg _))

/-- Includes the two squares and the mixed product by specializing the parameters. -/
theorem abs_sum_cheb_opBb_le (hq : Fintype.card K % 4 = 1) (x : D₀)
    (b c : ℝ) {k : ℕ} (hk : 0 < k) :
    |∑ y ∈ univ.erase x, (U ℝ k).eval (V y.val / 2) * opBb K b x y * opBb K c x y| ≤
      (|sameWeight b c| + |crossWeight b c|) * (9 / 2 * ((k : ℝ) + 1) / R) :=
  rowInterpolate hq x b c _ fun s ↦ abs_sum_cheb_opB0_sq_le hq x s hk

private lemma rowList (hq : Fintype.card K % 4 = 1) (x : D₀) (s : Bool)
    (l : List (ℝ × ℕ)) :
    |∑ y ∈ univ.erase x, flag s (y.val - x.val) *
      (evalChebList l (V y.val) - chebListMean l) * opB0 K x y ^ 2| ≤ chebListErr l / R := by
  induction l with
  | nil => simp [chebListMean, chebListErr, evalChebList_nil]
  | cons p l ih =>
    rw [chebListErr_cons]
    by_cases hp : p.2 ≤ 1
    · simpa only [evalChebList_cons, chebListMean_cons, ite_eq_left hp,
        show p.2 - 1 = 0 by omega, Nat.cast_zero, U_zero, Polynomial.eval_one,
        mul_one, add_sub_add_left_eq_sub, zero_add] using ih
    rw [ite_eq_right hp, add_div]
    have he (y : D₀) : flag s (y.val - x.val) *
        (evalChebList (p :: l) (V y.val) - chebListMean (p :: l)) * opB0 K x y ^ 2 =
        p.1 * (flag s (y.val - x.val) * (U ℝ (↑(p.2 - 1 : ℕ))).eval (V y.val / 2) *
          opB0 K x y ^ 2) + flag s (y.val - x.val) *
          (evalChebList l (V y.val) - chebListMean l) * opB0 K x y ^ 2 := by
      rw [evalChebList_cons, chebListMean_cons, ite_eq_right hp]
      ring
    simp only [he, sum_add_distrib, ← mul_sum]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [abs_mul, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (abs_sum_cheb_opB0_sq_le hq x s (show 0 < p.2 - 1 by omega)).trans ?_
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    rw [Nat.cast_sub (by omega : 1 ≤ p.2), Nat.cast_one, sub_add_cancel]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- A field-independent row bound for any centered mark. -/
def markedRowCost (b c : ℝ) (r : Centered) : ℝ :=
  (|sameWeight b c| + |crossWeight b c|) * err r.val

theorem abs_marked_row_le (hq : Fintype.card K % 4 = 1) (x : D₀)
    (b c : ℝ) (r : Centered) :
    |∑ y ∈ univ.erase x, r.val.eval (V y.val) * opBb K b x y * opBb K c x y| ≤
      markedRowCost b c r / R := by
  rw [markedRowCost, mul_div_assoc]
  apply rowInterpolate hq x
  intro s
  have h := rowList hq x s (exists_chebList_eq_poly r.val).choose
  have hm : chebListMean (exists_chebList_eq_poly r.val).choose = 0 := r.property
  simp only [(exists_chebList_eq_poly r.val).choose_spec.2, hm, sub_zero] at h
  exact h

/-- The first mark contributes only its maximum on the Hasse interval. -/
def markedCost (b c : ℝ) (p r : Centered) : ℝ := markMax p * markedRowCost b c r

theorem abs_marked_le (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (b c : ℝ) (p r : Centered) :
    |evaluate K (.marked b c p r)| ≤ markedCost b c p r / R := by
  rw [evaluate, pairing, normTrace, Matrix.trace, markedCost, mul_div_assoc]
  apply averageBound hq h13
  intro x
  have e : (D K p * opBb K b * D K r * opBb K c).diag x =
      p.val.eval (vertexV K x) *
        ∑ y ∈ univ.erase x, r.val.eval (V y.val) * opBb K b x y * opBb K c x y := by
    rw [Matrix.diag_apply, Matrix.mul_apply, ← sum_erase_add _ _ (mem_univ x), mul_sum]
    have hz : opBb K c x x = 0 := by simp [opBb, opB1, opB0]
    rw [hz, mul_zero, add_zero]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [D, D, Matrix.mul_diagonal, Matrix.diagonal_mul, (opBb_isSymm hq c).apply y x,
      vertexV_eq_legendreV hq y]
    ring
  rw [e, abs_mul]
  have hp := abs_eval_le_markMax p (show |vertexV K x| ≤ 2 from
    abs_torusVertexV_le_two hq (localToUnit x))
  exact mul_le_mul hp (abs_marked_row_le hq x b c r) (abs_nonneg _) ((abs_nonneg _).trans hp)

section Limits

variable (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]

theorem tendsto_marked_zero (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hgrow : Tendsto (fun n => Fintype.card (F n)) atTop atTop) (b c : ℝ) (p r : Centered) :
    Tendsto (fun n => evaluate (F n) (.marked b c p r)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => Real.sqrt (Fintype.card (F n))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hgrow)
  refine squeeze_zero_norm' ?_ (ht.const_div_atTop (markedCost b c p r))
  filter_upwards [hgrow.eventually (eventually_ge_atTop 13)] with n hn
  rw [Real.norm_eq_abs]
  exact abs_marked_le (hq n) hn b c p r

/-- Only the six constructors involving at least three vertices remain. -/
def PostWave59JCancellation : Prop :=
  ∀ w : CenteredWord, w ≠ .signedPair → (∀ b c p, w ≠ .singleMarkPair b c p) →
    (∀ b c p r, w ≠ .marked b c p r) → Tendsto (fun n => evaluate (F n) w) atTop (𝓝 0)

theorem cancellation_of_postWave59JCancellation (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hgrow : Tendsto (fun n => Fintype.card (F n)) atTop atTop)
    (h : PostWave59JCancellation F) : Cancellation F := by
  apply cancellation_of_postWave59HCancellation F hq hgrow
  intro w hs hu
  by_cases he : ∃ b c p r, w = .marked b c p r
  · obtain ⟨b, c, p, r, rfl⟩ := he
    exact tendsto_marked_zero F hq hgrow b c p r
  exact h w hs hu (fun b c p r e ↦ he ⟨b, c, p, r, e⟩)

theorem centered_limsup_of_postWave59JCancellation (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hgrow : Tendsto (fun n => Fintype.card (F n)) atTop atTop)
    (h : PostWave59JCancellation F) (b : ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ (G : ChebMat4) (δ : ℝ), 0 ≤ δ → δ ≤ 1 → Approximates G δ →
      (∀ i j, G i j = G j i) →
      limsup (fun n => |normTrace (chartCompressed (K := F n) chartShift b ^ 2) -
        (knownSquare G + centeredCorrection b G)|) atTop ≤ 2 * r * (64 * δ) :=
  centered_limsup F hq hgrow (cancellation_of_postWave59JCancellation F hq hgrow h) b

end Limits

end Paley.FreeProb.Row12MarkedPairCancellationPush

end
