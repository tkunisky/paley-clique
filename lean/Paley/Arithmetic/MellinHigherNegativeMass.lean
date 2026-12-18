/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinRawCurvePerversity
public import Paley.Arithmetic.MellinParityAndKatzMonodromy
import all Paley.Arithmetic.MellinRawCurvePerversity
import all Paley.Arithmetic.MellinUniformRankBounds
import all Paley.Arithmetic.MellinSealing
import all Paley.Arithmetic.MellinCubicGoodTwistExclusion
import all Paley.Arithmetic.MellinCubicCharThreeAndIntegralWeights
import all Paley.Arithmetic.MellinHigherDegree
import all Paley.Arithmetic.MellinMixedMiddle
import all Paley.Arithmetic.MellinMultConv
import all Paley.Arithmetic.MellinModTwoEuler
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Mellin.PureMellinLaw

/-!
# Negative multiplicities of the higher Mellin marginals

A raw word of length $d$ has positive sign in degree $d-1$ and negative sign in
degree $d$ at the identity. Chebyshev subtraction reverses these signs on the
subtracted words. Counting both degrees before cancellation gives an explicit bound
in every bidegree. Its dependence on the phase is linear.

An idempotent on the raw product splits in the shifted perverse heart.
If its local traces agree with the marginal over every extension, interpolation at
closed points and specialization give the sharp bound $(m+1)(n+1)$ on negative mass.
The permutation action below is on the integration variables. Lifting it to the
complex would still leave a trace problem. At the trivial Mellin character the two
roots are both $1/q$, so the determinant is $1/q^2$. Neither choice of sign in the
degree-two cycle average gives the Chebyshev value there.

The fixed-polynomial law needs only even-axis parity on the smallest fields.
For the uniform marginal estimate we give two sufficient additional hypotheses,
each restricted to degrees at least five. One bounds negative mass on those same
fields. The other bounds the identity stalk dimension of a comparison complex
and allows discrepancies at the exceptional characters.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

open AlgebraicGeometry

namespace Paley.Arithmetic.MellinMultConv

open FiniteField QuadraticKummer LegendreSymPower MellinSheaf MellinModTwoEuler NecklaceSealing

attribute [local instance] extensionFintype extensionDecidableEq

local notation "E" => PadicAlgCl 2
local notation "pt" k:max => Spec (CommRingCat.of k)
variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)] (ι : E →+* ℂ)
local notation "q" => Fintype.card K
local notation "L" i:max => galoisExtension K i
local notation "G" => gmScheme K
local notation "spec" => marginalSpectrum K ι
local notation "terms" => marginalTerms K ι
local notation "dim₂" m:max n:max => ((m + 1 : ℝ) * (n + 1 : ℝ))

/-! ## The Chebyshev recurrence on traces -/

private def contract {A : Type*} [AddCommGroup A] : ℕ → (ℕ → A) → A
  | 0, f => f 0
  | 1, f => f 1
  | m + 2, f => contract (m + 1) (fun i ↦ f (i + 1)) - contract m f

private def evaluateWord {A : Type*} [AddCommGroup A] (f : WeilComplex K 2 G → A)
    (D : Combination K 2) : A :=
  (D.map fun d ↦ d.1 • f d.2).sum

private lemma evaluate_chebyshev {A : Type*} [AddCommGroup A] (B : Kernel K 2)
    (D : Combination K 2) (m : ℕ) (f : WeilComplex K 2 G → A) :
    evaluateWord f (chebyshev B D m) =
      contract m (fun i ↦
        evaluateWord (fun C ↦ f (iteratedMultConv (List.replicate i B) C)) D) := by
  induction m using Nat.twoStepInduction generalizing f with
  | zero => rfl
  | one => simp [chebyshev, contract, evaluateWord, prepend, iteratedMultConv, Function.comp_def]
  | more m ih ih' =>
    have ha (U V : Combination K 2) :
        evaluateWord f (prepend B U ++ negate V) =
          evaluateWord (fun C ↦ f (multConv B C)) U - evaluateWord f V := by
      simp only [evaluateWord, prepend, negate, sub_eq_add_neg, List.map_append,
        List.sum_append, List.map_map, Function.comp_def, neg_smul, add_right_inj]
      induction V with
      | nil => simp
      | cons x V ihV => simp [ihV, add_comm]
    rw [chebyshev, ha, ih, ih', contract]
    simp only [List.replicate_succ, iteratedMultConv, List.foldr_cons]

private lemma evaluate_marginal {A : Type*} [AddCommGroup A] (m n : ℕ) (j : ℤ)
    (f : WeilComplex K 2 G → A) :
    evaluateWord f (terms m n j) =
      contract m (fun a ↦ contract n (fun b ↦ f (rawProduct K ι a b j))) := by
  unfold marginalTerms
  simp only [evaluate_chebyshev]
  simp [evaluateWord, rawProduct]

/-- The absolute coefficients of $U_m(X/2)$ evaluated at $X=2$. -/
def pellWeight : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | m + 2 => 2 * pellWeight (m + 1) + pellWeight m

/-- The same sum with each monomial weighted by its degree. -/
def pellDegree : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | m + 2 => 2 * (pellDegree (m + 1) + pellWeight (m + 1)) + pellDegree m

private lemma norm_contract_le (m : ℕ) (f : ℕ → ℂ) (a b : ℝ)
    (h : ∀ i : ℕ, ‖f i‖ ≤ 2 ^ i * (a + b * i)) :
    ‖contract m f‖ ≤ a * pellWeight m + b * pellDegree m := by
  induction m using Nat.twoStepInduction generalizing f a b with
  | zero => simpa [contract, pellWeight, pellDegree] using h 0
  | one =>
    apply (h 1).trans
    norm_num [pellWeight, pellDegree]
    linarith
  | more m ih ih' =>
    rw [contract]
    have hs := ih' (fun i ↦ f (i + 1)) (2 * (a + b)) (2 * b) (fun i ↦ (h _).trans_eq (by
      push_cast
      ring))
    refine (norm_sub_le _ _).trans ((add_le_add hs (ih f a b h)).trans_eq ?_)
    rw [pellWeight, pellDegree]
    push_cast
    ring

private lemma eval_trace (f : WeilComplex K 2 G → E) (D : Combination K 2) :
    evaluateWord f D = (D.map fun d ↦ (d.1 : E) * f d.2).sum := by
  simp only [evaluateWord, zsmul_eq_mul]

private lemma eval_test (D : Combination K 2) (F : (ℕ → ℂ) →ₗ[ℂ] ℂ) :
    F (fun i ↦ ι (combinationPowerTrace D i)) =
      evaluateWord (fun C ↦ F (fun i ↦ ι (C.traceFunction i (gmPoint K i 1)))) D := by
  induction D with
  | nil => simp [combinationPowerTrace, evaluateWord, ← Pi.zero_def]
  | cons d D ih =>
    have h : (fun i ↦ ι (combinationPowerTrace (d :: D) i)) =
        (d.1 : ℂ) • (fun i ↦ ι (d.2.traceFunction i (gmPoint K i 1))) +
          (fun i ↦ ι (combinationPowerTrace D i)) := by
      funext i
      simp [combinationPowerTrace]
    rw [h, map_add, map_smul, ih]
    simp only [evaluateWord, smul_eq_mul, List.map_cons, List.sum_cons, zsmul_eq_mul]

private lemma norm_test_module (F : (ℕ → ℂ) →ₗ[ℂ] ℂ)
    (h : ∀ z : ℂ, ‖F (fun i ↦ z ^ i)‖ ≤ 1) (V : FrobeniusModule.{1} E) :
    ‖F (fun i ↦ ι (LinearMap.trace E _ (V.frobeniusEnd ^ i)))‖ ≤
      Module.finrank E V.carrier := by
  rw [test_trace ι F _ (fun _ ↦ rfl), ← LinearMap.card_roots_charpoly V.frobeniusEnd]
  generalize V.frobeniusEnd.charpoly.roots = t
  induction t using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add_one, add_comm]
    exact (norm_add_le _ _).trans (add_le_add ih (h _))

/-- The sum of stalk dimensions at the identity, before taking alternating signs. -/
def stalkBetti (C : WeilComplex K 2 G) : ℕ :=
  ∑ᶠ i : ℤ, Module.finrank E (stalkOne C i).carrier

private lemma norm_test_complex (C : WeilComplex K 2 G) (F : (ℕ → ℂ) →ₗ[ℂ] ℂ)
    (h : ∀ z : ℂ, ‖F (fun i ↦ z ^ i)‖ ≤ 1) :
    ‖F (fun i ↦ ι (C.traceFunction i (gmPoint K i 1)))‖ ≤ stalkBetti C := by
  let V (r : ℤ) := stalkOne C r
  let t (r : ℤ) (i : ℕ) := ι (LinearMap.trace E _ ((V r).frobeniusEnd ^ i))
  obtain ⟨s, hs⟩ := C.exists_finset_isZero_homologySheaf
  have he : (fun i ↦ ι (C.traceFunction i (gmPoint K i 1))) =
      ∑ r ∈ s, ((r.negOnePow : ℤ) : ℂ) • t r := by
    funext i
    rw [WeilComplex.traceFunction, finsum_eq_sum_of_support_subset _ (s := s)]
    · rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [WeilSheaf.traceFunction_eq_trace, finitePoint_one, degree_one, Nat.div_one,
        zsmul_eq_mul, map_mul, map_intCast, Pi.smul_apply, smul_eq_mul]
      rfl
    intro r hr
    by_contra hn
    exact hr (by simp only [WeilSheaf.traceFunction_eq_zero_of_isZero _ (hs r hn), smul_zero])
  have hb : stalkBetti C = ∑ r ∈ s, Module.finrank E (V r).carrier := by
    refine finsum_eq_sum_of_support_subset _ fun r hr ↦ ?_
    by_contra hn
    have : Subsingleton (V r).carrier := WeilSheaf.subsingleton_stalk_of_isZero (hs r hn) _
    exact hr (Module.finrank_zero_of_subsingleton (R := E) (M := (V r).carrier))
  rw [hb, Nat.cast_sum, he, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  rw [map_smul, norm_smul]
  rcases Int.units_eq_one_or r.negOnePow with hr | hr <;>
    simpa [hr, t] using norm_test_module ι F h (V r)

private lemma norm_test_raw (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    (F : (ℕ → ℂ) →ₗ[ℂ] ℂ) (h : ∀ z : ℂ, ‖F (fun i ↦ z ^ i)‖ ≤ 1) :
    ‖F (fun i ↦ ι ((rawProduct K ι m n j).traceFunction i (gmPoint K i 1)))‖ ≤
      2 ^ (m + n) * ((m : ℝ) + n + j.natAbs + 1) := by
  refine (norm_test_complex ι _ F h).trans ?_
  have hu := Nat.cast_le (α := ℝ) |>.mpr (rawBetti_le_unconditional ι hq m n j)
  push_cast at hu
  exact hu

/-- Count the raw Betti numbers with the unsigned Chebyshev coefficients. -/
def marginalBettiBound (m n : ℕ) (j : ℤ) : ℕ :=
  pellWeight m * pellWeight n * (j.natAbs + 1) +
    pellDegree m * pellWeight n + pellWeight m * pellDegree n

private lemma norm_test_marginal (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    (F : (ℕ → ℂ) →ₗ[ℂ] ℂ) (h : ∀ z : ℂ, ‖F (fun i ↦ z ^ i)‖ ≤ 1) :
    ‖F (fun i ↦ ι (combinationPowerTrace (terms m n j) i))‖ ≤ marginalBettiBound m n j := by
  rw [eval_test, evaluate_marginal]
  refine (norm_contract_le _ _ ((j.natAbs + 1 : ℝ) * pellWeight n + pellDegree n)
    (pellWeight n) ?_).trans_eq ?_
  · intro a
    refine (norm_contract_le _ _ (2 ^ a * (a + j.natAbs + 1 : ℝ)) (2 ^ a) ?_).trans_eq ?_
    · intro b
      refine (norm_test_raw ι hq a b j F h).trans_eq ?_
      rw [pow_add]
      ring
    ring
  unfold marginalBettiBound
  push_cast
  ring

/-- Total variation after cancellation is bounded by the sum before cancellation. -/
theorem marginalSpectrum_totalVariation_le (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) :
    ∑ z ∈ (spec m n j).support, |(spec m n j z : ℝ)| ≤ marginalBettiBound m n j := by
  let c := spec m n j
  let s (z : ℂ) : ℂ := if c z < 0 then -1 else 1
  obtain ⟨F, hf⟩ := exists_power_test s
  have ht := norm_test_marginal ι hq m n j F (by
    intro z
    rw [hf]
    unfold s
    split <;> simp)
  let ε := (-1 : ℂ) ^ (m + n + j.natAbs + 1)
  have he : ε • (fun i ↦ ι (combinationPowerTrace (terms m n j) i)) =
      ∑ z ∈ c.support, (c z : ℂ) • (fun i : ℕ ↦ z ^ i) := by
    funext i
    simp only [ε, Pi.smul_apply, smul_eq_mul, marginalSpectrum_powers, Finset.sum_apply]
    rfl
  have hv : (∑ z ∈ c.support, |(c z : ℝ)|) =
      (F (ε • (fun i ↦ ι (combinationPowerTrace (terms m n j) i)))).re := by
    rw [he, map_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [map_smul, hf, smul_eq_mul]
    by_cases hz : c z < 0
    · simp [s, hz, abs_of_neg (show (c z : ℝ) < 0 by exact_mod_cast hz)]
    simp [s, hz, abs_of_nonneg (show 0 ≤ (c z : ℝ) by exact_mod_cast not_lt.mp hz)]
  rw [hv, map_smul]
  refine (Complex.re_le_norm _).trans ?_
  simpa only [norm_smul, ε, norm_pow, norm_neg, norm_one, one_pow, one_mul] using ht

/-- The signed Euler formula recovers the negative part from total variation.
This estimate holds without any condition on unit roots. -/
theorem marginalSpectrum_negative_mass_le (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) :
    ∑ z ∈ (spec m n j).support, max 0 (-(spec m n j z : ℝ)) ≤
      ((marginalBettiBound m n j : ℝ) - rankBound m n j + dim₂ m n) / 2 := by
  have he := congrArg (Int.cast : ℤ → ℝ) (marginalSpectrum_mass (K := K) ι m n j)
  push_cast at he
  have h (x : ℝ) : max 0 (-x) = (|x| - x) / 2 := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, max_eq_left (neg_nonpos.mpr hx)]
      ring
    rw [abs_of_nonpos hx, max_eq_right (neg_nonneg.mpr hx)]
    ring
  simp_rw [h]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, he, sub_sub_eq_add_sub]
  linarith only [marginalSpectrum_totalVariation_le ι hq m n j]

/-- All five quartic estimates. The slope measures the subtracted quadratic terms. -/
theorem marginalSpectrum_negative_mass_quartic_le (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    (hd : m + n = 4) :
    ∑ z ∈ (spec m n j).support, max 0 (-(spec m n j z : ℝ)) ≤
      if min m n = 0 then 41 + 12 * |(j : ℝ)|
      else if min m n = 1 then 32 + 8 * |(j : ℝ)| else 33 + 8 * |(j : ℝ)| := by
  refine (marginalSpectrum_negative_mass_le ι hq m n j).trans_eq ?_
  rw [rankBound_cast_eq, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have : m ≤ 4 := by omega
  interval_cases m <;> obtain rfl : n = _ := Nat.eq_sub_of_add_eq' hd <;>
    norm_num [marginalBettiBound, pellDegree, pellWeight] <;> ring

/-! ## The exceptional determinant -/

section Determinant

open Polynomial Chebyshev

omit [Fact (ringChar K ≠ 2)] in
/-- The power traces at the trivial character have both roots equal to `1/q`. -/
theorem normLiftSum_trivial (hq : q % 4 = 1) (r : ℕ) :
    normLiftSum hq 1 r = 2 / (q : ℂ) ^ r := by
  by_cases hr : r = 0
  · simp [hr, normLiftSum]
  have ht : normLift (1 : MulChar K ℂ) r = 1 := by
    ext x
    change (1 : MulChar K ℂ) (Algebra.norm K x.val) = _
    rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr x.ne_zero)),
      MulChar.one_apply x.isUnit]
  rw [normLiftSum, dite_eq_right hr, ht, mellinSignedSum_one_eq, ext_card hr, Nat.cast_pow]

/-- The plus sign in the symmetric-square trace gives `3/q²`. The corresponding
Chebyshev value differs by `1/q² - 1` at the trivial character. -/
theorem marginal_square_trivial_correction [DecidableEq K] (hq : q % 4 = 1) :
    mellinTransform (sumTrace ι (terms 2 0 0)) 1 =
      (mellinSignedSum K hq 1 ^ 2 + normLiftSum hq 1 2) / 2 + (1 / (q : ℂ) ^ 2 - 1) := by
  rw [mellinTransform_marginalTerms, mellinTransform_phasePower ι _ hq,
    show twistedMellin ι (1 : MulChar K ℂ) = mellinSignedSum K hq 1 from
      (mellinSignedSum_eq_traceFunction ι hq 1).symm, mellinSignedSum_one_eq, normLiftSum_trivial]
  norm_num [U_two]
  ring

/-- Changing the sign of the transposition does not fix the trivial twist. The two
normalized cycle averages are respectively `3/q²` and `1/q²`. -/
theorem marginal_square_ne_cycle_average [DecidableEq K] (hq : q % 4 = 1) (ε : ℤˣ) :
    mellinTransform (sumTrace ι (terms 2 0 0)) 1 ≠
      (mellinSignedSum K hq 1 ^ 2 + ((ε : ℤ) : ℂ) * normLiftSum hq 1 2) / 2 := by
  rw [marginal_square_trivial_correction ι hq, normLiftSum_trivial, mellinSignedSum_one_eq]
  have := Fintype.one_lt_card (α := K)
  have hq' : 5 ≤ q := by omega
  have ht : (q : ℂ) ≠ 0 := by positivity
  intro he
  have hs : 25 ≤ q ^ 2 := by nlinarith
  rcases Int.units_eq_one_or ε with h | h <;> rw [h] at he <;>
    norm_num at he <;> field_simp at he
  · have : (q : ℂ) ^ 2 = 1 := by linear_combination -he
    have : q ^ 2 = 1 := by exact_mod_cast this
    omega
  have : (q : ℂ) ^ 2 = 3 := by linear_combination -he
  have : q ^ 2 = 3 := by exact_mod_cast this
  omega

private lemma scaled_U (N : ℕ) (hN : N ≠ 0) (m : ℕ) :
    ∃ t : ℤ, (N : ℂ) ^ m * (U ℂ m).eval (1 / (N : ℂ)) =
      2 ^ m + (N : ℂ) ^ 2 * (t : ℂ) := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  induction m using Nat.twoStepInduction with
  | zero => exact ⟨0, by simp⟩
  | one =>
    refine ⟨0, ?_⟩
    norm_num
    field_simp
  | more m ih ih' =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t, ht⟩ := ih'
    refine ⟨2 * t - (2 ^ m + N ^ 2 * s), ?_⟩
    have hu : (U ℂ (↑(m + 2 : ℕ))).eval (1 / (N : ℂ)) =
        2 / (N : ℂ) * (U ℂ (↑(m + 1 : ℕ))).eval (1 / (N : ℂ)) -
          (U ℂ m).eval (1 / (N : ℂ)) := by
      push_cast
      rw [U_add_two, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X]
      ring
    rw [hu, mul_sub, ← mul_assoc, pow_add (N : ℂ) m 2,
      show (N : ℂ) ^ m * N ^ 2 * (2 / N) = 2 * (N : ℂ) ^ (m + 1) by field_simp; ring,
      mul_assoc, ht, mul_right_comm, hs]
    push_cast
    ring

/-- The symmetric trace with the two actual trivial-twist roots differs from the
axis marginal in every degree at least two once the field is sufficiently large.
For the quartic axis the size condition holds since $q ≥ 5$. -/
theorem marginal_axis_ne_symmetric_trace [DecidableEq K] (hq : q % 4 = 1) (m : ℕ)
    (hm : 2 ≤ m) (hs : 2 ^ m < q ^ 2) :
    mellinTransform (sumTrace ι (terms m 0 0)) 1 ≠ (m + 1 : ℂ) / q ^ m := by
  have hn : (q : ℂ) ≠ 0 := by positivity
  obtain ⟨t, ht⟩ := scaled_U q (by positivity) m
  rw [mellinTransform_marginalTerms, mellinTransform_phasePower ι _ hq,
    show twistedMellin ι (1 : MulChar K ℂ) = mellinSignedSum K hq 1 from
      (mellinSignedSum_eq_traceFunction ι hq 1).symm, mellinSignedSum_one_eq]
  simp only [Nat.cast_zero, U_zero, eval_one, Int.natAbs_zero, pow_zero, mul_one,
    show (2 : ℂ) / q / 2 = 1 / q by ring]
  intro he
  rw [he, mul_div_cancel₀ _ (pow_ne_zero m hn)] at ht
  have hi : (m + 1 : ℤ) = 2 ^ m + (q : ℤ) ^ 2 * t := by exact_mod_cast ht
  have hb : ∀ i : ℕ, 2 ≤ i → i + 1 < 2 ^ i := by
    intro i h
    induction i, h using Nat.le_induction with
    | base => decide
    | succ i _ ih => rw [pow_succ]; omega
  have hb' : (m + 1 : ℤ) < 2 ^ m := by exact_mod_cast hb m hm
  have hs' : (2 : ℤ) ^ m < (q : ℤ) ^ 2 := by exact_mod_cast hs
  have hq' : 0 < (q : ℤ) ^ 2 := by positivity
  rcases le_or_gt 0 t with h | h
  · have := mul_nonneg hq'.le h
    omega
  have := mul_le_mul_of_nonneg_left (show t ≤ -1 by omega) hq'.le
  omega

end Determinant

/-! ## Permuting the integration variables -/

section Coordinates

/-- The two symmetric groups permute the Legendre and twisted Legendre coordinates.
The remaining phase coordinate is determined by the product constraint. -/
def rawFibreAction (A : Type) (m n : ℕ) :
    Equiv.Perm (Fin m) × Equiv.Perm (Fin n) →*
      Equiv.Perm ((Fin m → A) × (Fin n → A)) where
  toFun g := (g.1.arrowCongr (Equiv.refl A)).prodCongr (g.2.arrowCongr (Equiv.refl A))
  map_one' := rfl
  map_mul' _ _ := rfl

private lemma trace_repeated (B : Kernel K 2) (P : WeilComplex K 2 G)
    (m : ℕ) {r : ℕ} (hr : r ≠ 0) (t : (L r)ˣ) :
    extFn (iteratedMultConv (List.replicate m B) P) r t =
      ∑ x : Fin m → (L r)ˣ, (∏ i, extFn B.extend r (x i)) *
        extFn P r (t * (∏ i, x i)⁻¹) := by
  induction m generalizing t with
  | zero => simp [iteratedMultConv]
  | succ m ih =>
    rw [List.replicate_succ]
    change (multConv B _).traceFunction _ _ = _
    rw [traceFunction_multConv _ _ hr, ← Equiv.sum_comp (Fin.consEquiv _), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    change extFn B.extend r u * extFn (iteratedMultConv _ P) r (t * u⁻¹) = _
    rw [ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [Fin.prod_univ_succ, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero,
      Fin.cons_succ, mul_inv, mul_assoc]

/-- A summand of the raw trace, parametrized by all the free variables. -/
def rawFibreWeight (m n : ℕ) (j : ℤ) (r : ℕ) (t : (L r)ˣ)
    (x : (Fin m → (L r)ˣ) × (Fin n → (L r)ˣ)) : E :=
  let A := legendreKernel K 2 ι
  (∏ i, A.extend.traceFunction r (gmPoint K r (x.1 i))) *
    ((∏ i, (quadTwist A).extend.traceFunction r (gmPoint K r (x.2 i))) *
      (phasePower K ι j).traceFunction r (gmPoint K r
        (t * (∏ i, x.1 i)⁻¹ * (∏ i, x.2 i)⁻¹)))

/-- Fibre integration in all Legendre coordinates over every extension. -/
theorem traceFunction_rawProduct_eq_sum (m n : ℕ) (j : ℤ) {r : ℕ} (hr : r ≠ 0)
    (t : (L r)ˣ) :
    (rawProduct K ι m n j).traceFunction r (gmPoint K r t) =
      ∑ x, rawFibreWeight ι m n j r t x := by
  change extFn (rawProduct K ι m n j) r t = _
  rw [rawProduct, trace_repeated _ _ m hr, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [trace_repeated _ _ n hr, Finset.mul_sum]
  rfl

/-- The integrand is invariant under the product action. This concerns field points. -/
theorem rawFibreWeight_invariant (m n : ℕ) (j : ℤ) (r : ℕ) (t : (L r)ˣ)
    (g : Equiv.Perm (Fin m) × Equiv.Perm (Fin n)) (x : (Fin m → (L r)ˣ) × (Fin n → (L r)ˣ)) :
    rawFibreWeight ι m n j r t (rawFibreAction _ m n g x) = rawFibreWeight ι m n j r t x := by
  have hp {k : ℕ} {R : Type} [CommMonoid R] (e : Equiv.Perm (Fin k)) (f : Fin k → R) :
      ∏ i, f (e.symm i) = ∏ i, f i := Equiv.prod_comp e.symm f
  change rawFibreWeight ι m n j r t (x.1 ∘ g.1.symm, x.2 ∘ g.2.symm) = _
  unfold rawFibreWeight
  simp only [Function.comp_apply, hp g.1 x.1, hp g.2 x.2,
    hp g.1 (fun i ↦ (legendreKernel K 2 ι).extend.traceFunction r (gmPoint K r (x.1 i))),
    hp g.2 (fun i ↦ (quadTwist (legendreKernel K 2 ι)).extend.traceFunction r
      (gmPoint K r (x.2 i)))]

end Coordinates

/-! ## A geometric criterion with no rank assumption -/

section Perverse

open CategoryTheory Limits WeilSheaf WeilComplex

attribute [local instance 1100] CategoryTheory.instOverClass
attribute [local instance] gm_dense torus_smooth

local notation "π₀" => G ↘ pt K
local notation "one₀" => finitePointOfFieldPoint (gmBasePoint K 1)
local notation "H" i:max => WeilComplex.homologySheaf i
local notation "b₀" m:max n:max j:max => ((m + n + Int.natAbs j : ℕ) : ℤ)

/-- Evaluate the virtual convolution at any point of an extension field. -/
def marginalPointTrace (m n : ℕ) (j : ℤ) (r : ℕ) (x : (L r)ˣ) : E :=
  ((terms m n j).map fun d ↦ (d.1 : E) * d.2.traceFunction r (gmPoint K r x)).sum

private lemma pointTrace_contract (m n : ℕ) (j : ℤ) (r : ℕ) (x : (L r)ˣ) :
    marginalPointTrace ι m n j r x =
      contract m (fun a ↦ contract n (fun b ↦ extFn (rawProduct K ι a b j) r x)) := by
  rw [← evaluate_marginal ι m n j (fun C ↦ extFn C r x), eval_trace]
  rfl

private lemma tower_marginal {d r : ℕ} [Fact (ringChar (L d) ≠ 2)]
    (hd : d ≠ 0) (hr : r ≠ 0) (hr' : Even r)
    (e : L(d * r) ≃+* galoisExtension (L d) r) (m n : ℕ) (j : ℤ) (x : (L(d * r))ˣ) :
    marginalPointTrace ι m n j (d * r) x =
      extSum (marginalTerms (L d) ι m n j) r ((Units.mapEquiv e.toMulEquiv) x) := by
  change _ = marginalPointTrace ι m n j r _
  rw [pointTrace_contract, pointTrace_contract]
  simp_rw [tower_raw ι hd hr hr' e]

private lemma middle_sign (b : ℕ) :
    ((b : ℤ) - 1).negOnePow = -((b : ℤ).negOnePow) := by
  have h := Int.negOnePow_succ ((b : ℤ) - 1)
  rw [sub_add_cancel] at h
  rw [h, neg_neg]

private lemma marginal_rank_closed (m n : ℕ) (j : ℤ) (P : WeilComplex K 2 G)
    (hp : ∀ r : ℕ, r ≠ 0 → ∀ x : (L r)ˣ,
      P.traceFunction r (gmPoint K r x) = marginalPointTrace ι m n j r x)
    (y : (G).finitePoints) (hy : y ≠ one₀)
    (hz : ∀ i : ℤ, i ≠ b₀ m n j - 1 → Subsingleton ((((H i).obj P).stalk y).carrier)) :
    Module.finrank E (((H (b₀ m n j - 1)).obj P).stalk y).carrier = rankBound m n j := by
  let d := (π₀).degreeOver y.val
  have hd : d ≠ 0 := (π₀).degreeOver_ne_zero y.property
  obtain ⟨z, hz'⟩ := (π₀).exists_fieldPoints_base_eq_of_degreeOver_dvd hd y.property dvd_rfl
  let x := gmPointsEquiv K (L d) z
  have hx : finitePointOfFieldPoint (gmPoint K d x) = y := by
    rw [show gmPoint K d x = z from (gmPointsEquiv K _).symm_apply_apply _]
    exact Subtype.ext hz'
  have hx' : x ≠ 1 := by
    intro he
    apply hy
    rw [← hx, he, ← finitePoint_lift (1 : Kˣ) d]
    simp [liftUnit]
  have : Fact (ringChar (L d) ≠ 2) := ⟨by rw [← Algebra.ringChar_eq K]; exact Fact.out⟩
  let a := b₀ m n j - 1
  let F := ((H a).obj P).stalk y
  have hs := ((Series.trace F (R := ⊤) (fun _ _ ↦ trivial)).scale
    ((a.negOnePow : ℤ) : E)).dilate 2
  obtain ⟨ht, h₀⟩ := extSum_series (marginalTerms (L d) ι m n j) x
  have h := hs.eq_zero (ht.dilate 2) <| by
    intro i hi
    let r := 2 * i
    have hr : r ≠ 0 := mul_ne_zero (by decide) hi
    obtain ⟨e, he⟩ := extension_equiv (k := K) hd r hr
    let v := (Units.mapEquiv e.toMulEquiv).symm (liftUnit r x)
    have hv := gm_point_tower x e he
    rw [hx] at hv
    have ht' := tower_marginal ι hd hr (even_two_mul i) e m n j v
    rw [show Units.mapEquiv e.toMulEquiv v = liftUnit r x from
      (Units.mapEquiv e.toMulEquiv).apply_symm_apply _] at ht'
    rw [← ht', ← hp _ (mul_ne_zero hd hr), WeilComplex.traceFunction, finsum_eq_single _ a]
    · rw [WeilSheaf.traceFunction_eq_trace, hv,
        Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd), zsmul_eq_mul]
    intro t hne
    have := hz t hne
    rw [WeilSheaf.traceFunction_eq_trace, hv, Subsingleton.elim (_ ^ _) (0 : Module.End E
      (((H t).obj P).stalk y).carrier), map_zero, smul_zero]
  rw [mul_zero, h₀, combinationEulerAt_marginalTerms_of_ne_one ι m n j hx', pow_zero,
    LinearMap.trace_one, middle_sign, Units.val_neg, Int.coe_negOnePow_natCast, pow_succ,
    mul_neg_one] at h
  push_cast at h
  exact_mod_cast mul_left_cancel₀ (by simp : -((-1 : E) ^ (m + n + j.natAbs)) ≠ 0) h

private lemma trace_list (V : FrobeniusModule.{1} E) :
    ∃ u : Fin (Module.finrank E V.carrier) → ℂ, ∀ i : ℕ,
      ι (LinearMap.trace E _ (V.frobeniusEnd ^ i)) = ∑ x, u x ^ i := by
  simp_rw [LinearMap.trace_pow_eq_sum_pow_roots_charpoly, map_multiset_sum, Multiset.map_map]
  rw [← LinearMap.card_roots_charpoly V.frobeniusEnd]
  generalize V.frobeniusEnd.charpoly.roots = t
  induction t using Multiset.induction_on with
  | empty => rw [Multiset.card_zero]; exact ⟨Fin.elim0, by simp⟩
  | cons z t ih =>
    obtain ⟨v, hv⟩ := ih
    rw [Multiset.card_cons]
    refine ⟨Fin.cons (ι z) v, fun i ↦ ?_⟩
    rw [Fin.sum_univ_succ, Multiset.map_cons, Multiset.sum_cons, hv]
    simp

private lemma trace_sign_sub (d : ℕ) (x y : ℂ) :
    (-1 : ℂ) ^ (d + 1) * (-((-1 : ℂ) ^ d) * x + (-1 : ℂ) ^ d * y) = x - y := by
  have h : ((-1 : ℂ) ^ d) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [pow_succ]
  linear_combination (x - y) * h

private lemma two_degree_trace (P : WeilComplex K 2 G) (d : ℕ)
    (hz : ∀ k : ℤ, k ≠ (d : ℤ) - 1 → k ≠ (d : ℤ) → IsZero ((H k).obj P)) (i : ℕ) :
    (-1 : ℂ) ^ (d + 1) * ι (P.traceFunction i (gmPoint K i 1)) =
      ι (LinearMap.trace E _ ((stalkOne P ((d : ℤ) - 1)).frobeniusEnd ^ i)) -
        ι (LinearMap.trace E _ ((stalkOne P d).frobeniusEnd ^ i)) := by
  rw [WeilComplex.traceFunction,
    finsum_eq_sum_of_support_subset _ (s := {(d : ℤ) - 1, (d : ℤ)}) ?_,
    Finset.sum_pair (by omega), WeilSheaf.traceFunction_eq_trace, WeilSheaf.traceFunction_eq_trace,
    finitePoint_one, degree_one, Nat.div_one, zsmul_eq_mul, zsmul_eq_mul, map_add, map_mul,
    map_mul, middle_sign, Units.val_neg, Int.coe_negOnePow_natCast, map_intCast, map_intCast]
  · push_cast
    exact trace_sign_sub _ _ _
  intro k hk
  by_contra hn
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  exact hk (by simp only [WeilSheaf.traceFunction_eq_zero_of_isZero _ (hz k hn.1 hn.2), smul_zero])

omit [Fintype K] in
private lemma specialize_rank [Finite K] (F : WeilSheaf K 2 G)
    (hf : ∀ (A : WeilSheaf K 2 G) (i : A ⟶ F), Mono i → A.support.Finite → IsZero A)
    (S : Set (G).finitePoints) (hs : S.Finite) (r : ℕ)
    (hr : ∀ y ∉ S, Module.finrank E (F.stalk y).carrier = r) :
    Module.finrank E (F.stalk one₀).carrier ≤ r := by
  have : IsNoetherian G := isNoetherian_of_locallyOfFiniteType π₀
  obtain ⟨U, hd, ht⟩ := exists_dense_isLisse_upperStar F
  have : IsDominant U.ι := ⟨by rwa [DenseRange, Scheme.Opens.range_ι]⟩
  obtain ⟨a, ha⟩ := away U hd _ hs
  exact (rank_at_open U.ι F hf ht a one₀).trans_eq (hr _ ha)

private lemma marginal_rank_at_one (m n : ℕ) (j : ℤ) (P : WeilComplex K 2 G)
    (hl : P.IsCurvePerverseGE (b₀ m n j)) (hu : P.IsCurvePerverseLE (b₀ m n j))
    (hp : ∀ r : ℕ, r ≠ 0 → ∀ x : (L r)ˣ,
      P.traceFunction r (gmPoint K r x) = marginalPointTrace ι m n j r x) :
    Module.finrank E (stalkOne P (b₀ m n j - 1)).carrier ≤ rankBound m n j := by
  let b := b₀ m n j
  have hz (i : ℤ) (hi : i ≠ b - 1) (hi' : i ≠ b) : IsZero ((H i).obj P) := by
    rcases lt_or_gt_of_ne hi with h | h
    · exact hl.1 _ h
    exact hu.1 _ (by omega)
  unfold stalkOne
  refine specialize_rank _ hl.2 _ (hu.2.insert one₀) _ (fun y hy ↦ ?_)
  rw [Set.mem_insert_iff, not_or] at hy
  refine marginal_rank_closed ι m n j P hp y hy.1 ?_
  intro i hi
  by_cases hi' : i = b
  · subst i
    exact not_nontrivial_iff_subsingleton.mp hy.2
  exact subsingleton_stalk_of_isZero (hz i hi hi') _

private lemma pointTrace_one (m n : ℕ) (j : ℤ) (r : ℕ) :
    combinationPowerTrace (terms m n j) r = marginalPointTrace (K := K) ι m n j r 1 := by
  unfold combinationPowerTrace marginalPointTrace
  rfl

/-- A perverse realization on the torus gives the sharp bound. Agreement at all
points over positive extensions determines the generic rank by interpolation. -/
theorem marginalTracePair_of_perverse (m n : ℕ) (j : ℤ) (P : WeilComplex K 2 G)
    (hl : P.IsCurvePerverseGE (b₀ m n j)) (hu : P.IsCurvePerverseLE (b₀ m n j))
    (hp : ∀ r : ℕ, r ≠ 0 → ∀ x : (L r)ˣ,
      P.traceFunction r (gmPoint K r x) = marginalPointTrace ι m n j r x) :
    MarginalTracePair K ι m n j (rankBound m n j) := by
  let b := b₀ m n j
  have hz (i : ℤ) (hi : i ≠ b - 1) (hi' : i ≠ b) : IsZero ((H i).obj P) := by
    rcases lt_or_gt_of_ne hi with h | h
    · exact hl.1 _ h
    exact hu.1 _ (by omega)
  have hr := marginal_rank_at_one ι m n j P hl hu hp
  obtain ⟨u, h₁⟩ := trace_list ι (stalkOne P (b - 1))
  obtain ⟨v, h₂⟩ := trace_list ι (stalkOne P b)
  refine ⟨_, _, u, v, Nat.cast_le.mpr hr, fun i ↦ ?_⟩
  rw [pointTrace_one, ← hp _ (Nat.succ_ne_zero i), two_degree_trace ι P _ hz, ← h₁, ← h₂]

/-- A retract inherits both perverse bounds. No condition on its rank or on
the action of a permutation group on the stalk at one is needed. -/
theorem negative_mass_le_of_raw_retract (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    {P : WeilComplex K 2 G} (e : Retract P (rawProduct K ι m n j))
    (hp : ∀ r : ℕ, r ≠ 0 → ∀ x : (L r)ˣ,
      P.traceFunction r (gmPoint K r x) = marginalPointTrace ι m n j r x) :
    ∑ z ∈ (spec m n j).support, max 0 (-(spec m n j z : ℝ)) ≤ dim₂ m n := by
  have hl := (rawProduct_lower_and_compact ι hq m n j).1
  have hu := isCurvePerverseLE_rawProduct ι hq m n j
  refine (marginalTracePair_iff_negative_mass ι hq m n j).mp
    (marginalTracePair_of_perverse ι m n j P ⟨fun i hi ↦ (e.map (H i)).isZero (hl.1 i hi), ?_⟩
      ⟨fun i hi ↦ (e.map (H i)).isZero (hu.1 i hi), ?_⟩ hp)
  · intro A f hf hs
    exact hl.2 A (f ≫ (e.map (H (b₀ m n j - 1))).i) inferInstance hs
  exact hu.2.subset (support_subset_of_mono (e.map (H (b₀ m n j))).i)

end Perverse

section Splitting

open CategoryTheory Pretriangulated WeilComplex

attribute [local instance 1100] CategoryTheory.instOverClass
attribute [local instance] gm_dense torus_smooth

private lemma split_shift {C : Type*} [Category* C] (e : C ≌ C) (X : C) (p : X ⟶ X)
    {Y : C} (i : Y ⟶ e.functor.obj X) (r : e.functor.obj X ⟶ Y)
    (hi : i ≫ r = 𝟙 Y) (hr : r ≫ i = e.functor.map p) :
    ∃ (Z : C) (s : Retract Z X), s.r ≫ s.i = p := by
  refine ⟨e.inverse.obj Y,
    ⟨e.inverse.map i ≫ e.unitInv.app X, e.unit.app X ≫ e.inverse.map r, ?_⟩, ?_⟩
  · simp only [Category.assoc, e.unitIso.inv_hom_id_app_assoc, ← e.inverse.map_comp,
      hi, e.inverse.map_id]
  simp only [Category.assoc, ← e.inverse.map_comp_assoc, hr, Equivalence.inv_fun_map]
  simp

/-- Every idempotent on a raw product splits over the base field. Shift into the
perverse heart on the torus and transport its abelian splitting back. -/
theorem rawProduct_idempotent_splits (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    (p : rawProduct K ι m n j ⟶ rawProduct K ι m n j) (h : p ≫ p = p) :
    ∃ (P : WeilComplex K 2 G) (s : Retract P (rawProduct K ι m n j)), s.r ≫ s.i = p := by
  let b : ℤ := (m + n + j.natAbs : ℕ)
  let e := shiftEquiv (WeilComplex K 2 G) b
  obtain ⟨t, -, -, -, -, -, ht, ab, -⟩ :=
    exists_curvePerverse_tStructure (k₀ := K) (l := 2) (X := G)
  let _ := ab
  have hx : t.heart (e.functor.obj (rawProduct K ι m n j)) := by
    rw [ht]
    exact ⟨(isCurvePerverseLE_rawProduct ι hq m n j).shift b 0 (add_zero _),
      (isCurvePerverseGE_iff_isCurvePerverseLower_shift b _).mp
        (rawProduct_lower_and_compact ι hq m n j).1⟩
  let X : t.heart.FullSubcategory := ⟨_, hx⟩
  let f : X ⟶ X := ObjectProperty.homMk (e.functor.map p)
  have hf : f ≫ f = f :=
    ObjectProperty.hom_ext _ ((e.functor.map_comp p p).symm.trans (congrArg e.functor.map h))
  obtain ⟨Y, i, r, hi, hr⟩ := IsIdempotentComplete.idempotents_split X f hf
  exact split_shift e _ p i.hom r.hom (congrArg (fun g ↦ g.hom) hi)
    (congrArg (fun g ↦ g.hom) hr)

open WeilSheaf
local notation "π₀" => G ↘ pt K
local notation "H" i:max => WeilComplex.homologySheaf i

private def onStalk {A B : WeilSheaf K 2 G} (y : (G).finitePoints) (f : A ⟶ B) :
    (A.stalk y).carrier →ₗ[E] (B.stalk y).carrier :=
  stalkAtMap _ _
    (Scheme.Hom.geometricFiberPointOfFinitePoint_comp_geometricGaloisFrobenius_pow π₀ y) f

private lemma trace_split (A B : FrobeniusModule.{1} E)
    (i : A.carrier →ₗ[E] B.carrier) (r : B.carrier →ₗ[E] A.carrier)
    (hi : r ∘ₗ i = LinearMap.id) (hf : r ∘ₗ B.frobeniusEnd = A.frobeniusEnd ∘ₗ r) (k : ℕ) :
    LinearMap.trace E _ ((i ∘ₗ r) ∘ₗ B.frobeniusEnd ^ k) =
      LinearMap.trace E _ (A.frobeniusEnd ^ k) := by
  have hp : r ∘ₗ B.frobeniusEnd ^ k = (A.frobeniusEnd ^ k) ∘ₗ r := by
    induction k with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ k ih =>
      rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← LinearMap.comp_assoc, ih, LinearMap.comp_assoc, hf, LinearMap.comp_assoc]
  rw [LinearMap.comp_assoc, hp, LinearMap.trace_comp_comm', LinearMap.comp_assoc,
    hi, LinearMap.comp_id]

omit [Fintype K] in
private lemma trace_geometric [Finite K] {X : Scheme.{0}} [X.Over (pt K)]
    [LocallyOfFiniteType (X ↘ pt K)] {A B : WeilSheaf K 2 X} (s : Retract A B)
    (t : Spec (.of (AlgebraicClosure K)) ⟶ (X ↘ pt K).geometricFiber) (m : ℕ)
    (ht : t ≫ ((X ↘ pt K).geometricGaloisFrobenius ^ m).asIso.hom =
      (specGeometricFrobenius K ^ m).asIso.hom ≫ t) (k : ℕ) :
    LinearMap.trace E _ (stalkAtMap t m ht (s.r ≫ s.i) ∘ₗ
      (B.stalkAt t m ht).frobeniusEnd ^ k) =
      LinearMap.trace E _ ((A.stalkAt t m ht).frobeniusEnd ^ k) := by
  have hc {D F J : WeilSheaf K 2 X} (f : D ⟶ F) (g : F ⟶ J) :
      stalkAtMap t m ht (f ≫ g) = stalkAtMap t m ht g ∘ₗ stalkAtMap t m ht f :=
    LinearMap.ext (stalkAtMap_comp t m ht f g)
  rw [hc]
  refine trace_split (A.stalkAt t m ht) (B.stalkAt t m ht)
    (stalkAtMap t m ht s.i) (stalkAtMap t m ht s.r) ?_ ?_ k
  · rw [← hc, s.retract]
    exact LinearMap.ext (stalkAtMap_id t m ht A)
  exact LinearMap.ext (stalkAtMap_frobenius t m ht s.r)

/-- Alternating local trace with an endomorphism inserted before taking the trace. -/
def projectedPointTrace {P : WeilComplex K 2 G} (p : P ⟶ P) (r : ℕ) (x : (L r)ˣ) : E :=
  let y := finitePointOfFieldPoint (gmPoint K r x)
  ∑ᶠ a : ℤ, (a.negOnePow : ℤ) • LinearMap.trace E _
    (onStalk y ((H a).map p) ∘ₗ
      (((H a).obj P).stalk y).frobeniusEnd ^ (r / (π₀).degreeOver y.val))

private lemma projectedPointTrace_retract {A B : WeilComplex K 2 G} (s : Retract A B)
    (r : ℕ) (x : (L r)ˣ) :
    projectedPointTrace (s.r ≫ s.i) r x = A.traceFunction r (gmPoint K r x) := by
  unfold projectedPointTrace WeilComplex.traceFunction
  dsimp only
  refine finsum_congr fun a ↦ ?_
  rw [WeilSheaf.traceFunction_eq_trace, Functor.map_comp]
  exact congrArg (fun z : E ↦ (a.negOnePow : ℤ) • z) (trace_geometric
    (s.map (H a)) _ _
    (Scheme.Hom.geometricFiberPointOfFinitePoint_comp_geometricGaloisFrobenius_pow
      π₀ (finitePointOfFieldPoint (gmPoint K r x))) _)

/-- It suffices to construct an idempotent with the prescribed local traces.
Splitting, perversity of the image and the rank estimate are automatic. -/
theorem negative_mass_le_of_raw_projector (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    (p : rawProduct K ι m n j ⟶ rawProduct K ι m n j) (h : p ≫ p = p)
    (ht : ∀ r : ℕ, r ≠ 0 → ∀ x : (L r)ˣ,
      projectedPointTrace p r x = marginalPointTrace ι m n j r x) :
    ∑ z ∈ (spec m n j).support, max 0 (-(spec m n j z : ℝ)) ≤ dim₂ m n := by
  obtain ⟨P, s, hs⟩ := rawProduct_idempotent_splits ι hq m n j p h
  refine negative_mass_le_of_raw_retract ι hq m n j s fun r hr x ↦ ?_
  rw [← projectedPointTrace_retract s, hs, ht r hr x]

end Splitting

/-! ## Bounds for individual degrees -/

private lemma norm_marginal_power (m n : ℕ) (j : ℤ)
    (h : ∀ z ∈ (spec m n j).support, ‖z‖ < 1) (r : ℕ) :
    ‖ι (combinationPowerTrace (terms m n j) r)‖ ≤
      (∑ z ∈ (spec m n j).support, |(spec m n j z : ℝ)|) / Real.sqrt q ^ r := by
  have ht := norm_sum_le (spec m n j).support (fun z ↦ (spec m n j z : ℂ) * z ^ r)
  rw [← marginalSpectrum_powers, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at ht
  refine ht.trans ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun z hz ↦ ?_
  have hw := sqrt_mul_norm_le_one_of_integral_weight (Fintype.one_lt_card (α := K))
    (h z hz) (marginal_integral_weights_unconditional ι m n j hz)
  rw [norm_mul, norm_pow, Complex.norm_intCast, le_div_iff₀ (by positivity),
    mul_assoc, mul_comm (‖z‖ ^ r), ← mul_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (by positivity) hw)

/-- Once the unit roots vanish, the unsigned recurrence bounds the normalized
trace. Integral weights provide the full square-root saving. -/
theorem norm_marginal_le_betti_of_lt_one (m n : ℕ) (j : ℤ)
    (h : ∀ z ∈ (spec m n j).support, ‖z‖ < 1) :
    ‖sumTrace ι (terms m n j) 1‖ ≤
      (∑ z ∈ (spec m n j).support, |(spec m n j z : ℝ)|) / Real.sqrt q := by
  simpa only [map_combinationPowerTrace, pow_one] using norm_marginal_power ι m n j h 1

/-- Every quartic with $\min(m,n) ≤ 1$ and nonzero phase has an unconditional
square-root bound. -/
theorem norm_marginal_quartic_strip_le (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    (hd : m + n = 4) (hs : min m n ≤ 1) (hj : j ≠ 0) :
    ‖sumTrace ι (terms m n j) 1‖ ≤ (117 + 29 * |(j : ℝ)|) / Real.sqrt q := by
  refine (norm_marginal_le_betti_of_lt_one ι m n j (fun _ hz ↦
    marginalSpectrum_lt_one_of_min_le_one ι hq m n j hs hj hz)).trans ?_
  refine div_le_div_of_nonneg_right
    ((marginalSpectrum_totalVariation_le ι hq m n j).trans ?_) (Real.sqrt_nonneg _)
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have : m ≤ 4 := by omega
  interval_cases m <;> obtain rfl : n = _ := Nat.eq_sub_of_add_eq' hd <;>
    norm_num [marginalBettiBound, pellDegree, pellWeight] <;>
    linarith [abs_nonneg (j : ℝ)]

/-- A field-independent constant for a single character test. -/
def fixedMarginalBound (m n : ℕ) (j : ℤ) : ℝ :=
  48 * (dim₂ m n * marginalCost m n j) + 24 * (dim₂ m n + marginalBettiBound m n j)

private lemma fixed_nonneg (m n : ℕ) (j : ℤ) : 0 ≤ fixedMarginalBound m n j := by
  unfold fixedMarginalBound marginalCost
  positivity

section Parity

variable (hpar : ∀ p : ℕ, p.Prime → p ≠ 2 →
      ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Fact (ringChar F ≠ 2)) (τ : E →+* ℂ),
        Fintype.card F = (if p % 4 = 1 then p else p ^ 2) ∧
        ∀ r : ℕ, 2 ≤ r → EvenAxisParity F τ r)

include hpar in
private lemma high_gap (hq : q % 4 = 1) (m n : ℕ) (hd : 3 ≤ m + n) (j : ℤ) :
    ∀ z ∈ (spec m n j).support, ‖z‖ < 1 := by
  obtain ⟨F, _, _, _, τ, hb, ha⟩ := hpar (ringChar K) (CharP.char_is_prime K _) Fact.out
  exact marginalSpectrum_high_of_minimal_axis_parity ι hq hb τ ha m n hd j

open Polynomial Chebyshev
local notation "χ" => MulChar.ringHomComp (quadraticChar K) (Int.castRingHom ℂ)

include hpar in
omit [Fact (ringChar K ≠ 2)] in
/-- The implicit constant may depend on all three indices, uniformly over the field. -/
theorem norm_admissible_marginal_of_minimal_axis_parity [DecidableEq K]
    [Fintype (MulChar K ℂ)] [DecidableEq (MulChar K ℂ)]
    (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) (hne : m ≠ 0 ∨ n ≠ 0 ∨ j ≠ 0)
    (ha : (Finset.univ.filter (fun η : MulChar K ℂ ↦ η ^ 4 ≠ 1)).Nonempty) :
    let adm := Finset.univ.filter (fun η : MulChar K ℂ ↦ η ^ 4 ≠ 1)
    ‖(adm.card : ℂ)⁻¹ * ∑ η ∈ adm,
      (U ℂ m).eval (mellinSignedSum K hq η / 2) *
      (U ℂ n).eval (mellinSignedSum K hq (η * χ) / 2) * jacobiPhase K hq η ^ j‖ ≤
      fixedMarginalBound m n j / Real.sqrt q := by
  rcases le_or_gt (m + n) 2 with hd | hd
  · exact (norm_admissible_marginal_through_two hq m n j hne hd ha).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.sqrt_nonneg _))
  intro adm
  let : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  obtain ⟨e⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  let f := sumTrace e (marginalTerms K e m n j)
  have hs (η : MulChar K ℂ) (hη : η ∈ adm) :
      (U ℂ m).eval (mellinSignedSum K hq η / 2) *
        (U ℂ n).eval (mellinSignedSum K hq (η * χ) / 2) * jacobiPhase K hq η ^ j =
      mellinTransform f η := by
    unfold f
    rw [mellinTransform_marginalTerms,
      mellinTransform_phasePower_of_admissible e η hq j (Finset.mem_filter.mp hη).2,
      mellinSignedSum_eq_traceFunction e, mellinSignedSum_eq_traceFunction e]
    rfl
  rw [Finset.sum_congr rfl hs]
  have ht := (norm_marginal_le_betti_of_lt_one e m n j (high_gap e hpar hq m n hd j)).trans
    (div_le_div_of_nonneg_right (marginalSpectrum_totalVariation_le e hq m n j)
      (Real.sqrt_nonneg _))
  refine (norm_admissible_mean_le f (by positivity) (by positivity) ht
    (fun η _ ↦ norm_mellinTransform_marginalTerms_le e hq m n j η) ha).trans ?_
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by unfold marginalCost; positivity))
    (Real.sqrt_nonneg _)

/-! ## Fixed polynomials

We adapt the finite monomial expansion and integration argument of
`Paley.Mellin.PureMellinLaw`. Each summand now has its own constant.
-/

open Mellin MeasureTheory intervalIntegral

include hpar in
private lemma pure_monomial_of_parity (a b c : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (hq : Fintype.card K % 4 = 1),
        let _ : Fintype (MulChar K ℂ) := Fintype.ofFinite _
        let _ : DecidableEq (MulChar K ℂ) := Classical.decEq _
        let adm : Finset (MulChar K ℂ) := Finset.univ.filter (fun η => η ^ 4 ≠ 1)
        adm.Nonempty →
        let χℂ : MulChar K ℂ := (quadraticChar K).ringHomComp (Int.castRingHom ℂ)
        ‖(adm.card : ℂ)⁻¹ *
          (∑ η ∈ adm,
            mellinAdjEig K hq η ^ a * mellinSignedSum K hq η ^ b *
              mellinSignedSum K hq (η * χℂ) ^ c) -
          ∫ x in (-1 : ℝ)..1,
            ((1 / (Real.pi * Real.sqrt (1 - x ^ 2)) : ℝ) : ℂ) *
              ∫ y in (-2 : ℝ)..2,
                ((Real.sqrt (4 - y ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
                  ∫ z in (-2 : ℝ)..2,
                    ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
                      ((x : ℂ) ^ a * (y : ℂ) ^ b * (z : ℂ) ^ c)‖ ≤
          C / Real.sqrt (Fintype.card K : ℝ) := by
  let w : ℕ → ℕ → ℕ → ℝ := fun r m n =>
    (2 : ℝ)⁻¹ ^ a * (Nat.choose a r : ℝ) * (ballotCoeff b m : ℝ) * (ballotCoeff c n : ℝ) *
      fixedMarginalBound m n (2 * (r : ℤ) - (a : ℤ))
  let C : ℝ := 1 + ∑ r ∈ Finset.range (a + 1), ∑ m ∈ Finset.range (b + 1),
    ∑ n ∈ Finset.range (c + 1), w r m n
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ ∑ r ∈ Finset.range (a + 1), ∑ m ∈ Finset.range (b + 1),
        ∑ n ∈ Finset.range (c + 1), w r m n :=
      Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ => by
        dsimp only [w]; exact mul_nonneg (by positivity) (fixed_nonneg _ _ _)
    linarith
  refine ⟨C, hC_pos, fun K _ _ _ hq => ?_⟩
  intro _ _ adm hadm χℂ
  rw [triple_integral_monomial a b c]
  have hexp_η : ∀ η ∈ adm,
      mellinAdjEig K hq η ^ a * mellinSignedSum K hq η ^ b * mellinSignedSum K hq (η * χℂ) ^ c =
        ∑ r ∈ Finset.range (a + 1), ∑ m ∈ Finset.range (b + 1), ∑ n ∈ Finset.range (c + 1),
          ((2 : ℂ)⁻¹ ^ a * (Nat.choose a r : ℂ) * (ballotCoeff b m : ℂ) * (ballotCoeff c n : ℂ)) *
            ((Polynomial.Chebyshev.U ℂ (m : ℤ)).eval (mellinSignedSum K hq η / 2) *
             (Polynomial.Chebyshev.U ℂ (n : ℤ)).eval (mellinSignedSum K hq (η * χℂ) / 2) *
             (jacobiPhase K hq η) ^ (2 * (r : ℤ) - (a : ℤ))) := by
    intro η hη
    have hadm_η : η ^ 4 ≠ 1 := (Finset.mem_filter.mp hη).2
    have hζ_ne : jacobiPhase K hq η ≠ 0 := by
      intro h0
      have hmul : jacobiPhase K hq η * jacobiPhase K hq (η * χℂ) = 1 :=
        jacobiPhase_mul_twist K hq hadm_η
      rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
    have hpow_a : mellinAdjEig K hq η ^ a =
        (2 : ℂ)⁻¹ ^ a * ∑ r ∈ Finset.range (a + 1),
          (Nat.choose a r : ℂ) * (jacobiPhase K hq η) ^ (2 * (r : ℤ) - (a : ℤ)) := by
      rw [mellinAdjEig_eq_half_jacobiPhase_add_inv K hq hadm_η, div_eq_inv_mul, mul_pow, add_pow]
      congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      have hra : r ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hz : (jacobiPhase K hq η) ^ r * ((jacobiPhase K hq η)⁻¹) ^ (a - r) =
          (jacobiPhase K hq η) ^ (2 * (r : ℤ) - (a : ℤ)) := by
        rw [← zpow_natCast, inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hζ_ne]
        congr 1; omega
      rw [mul_comm _ (Nat.choose a r : ℂ), hz]
    have hpow_b := pow_eq_sum_chebyshev_U (halfY := mellinSignedSum K hq η / 2) (by ring) b
    have hpow_c := pow_eq_sum_chebyshev_U (halfY := mellinSignedSum K hq (η * χℂ) / 2) (by ring) c
    rw [hpow_a, hpow_b, hpow_c]
    have hprod3 : ∀ (c0 : ℂ) (f1 f2 f3 : ℕ → ℂ),
        (c0 * ∑ r ∈ Finset.range (a + 1), f1 r) * (∑ m ∈ Finset.range (b + 1), f2 m) *
          (∑ n ∈ Finset.range (c + 1), f3 n) =
        ∑ r ∈ Finset.range (a + 1), ∑ m ∈ Finset.range (b + 1), ∑ n ∈ Finset.range (c + 1),
          c0 * f1 r * f2 m * f3 n := fun c0 f1 f2 f3 => by
      rw [mul_assoc, mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [hprod3]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun m _ =>
      Finset.sum_congr rfl fun n _ => by ring
  have hcard_ne : (adm.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hadm).ne'
  have hdiff_eq :
      (adm.card : ℂ)⁻¹ *
          (∑ η ∈ adm, mellinAdjEig K hq η ^ a * mellinSignedSum K hq η ^ b *
            mellinSignedSum K hq (η * χℂ) ^ c) -
        ((2 : ℂ)⁻¹ ^ a * ∑ r ∈ Finset.range (a + 1),
            if (2 * (r : ℤ) - (a : ℤ)) = 0 then (Nat.choose a r : ℂ) else 0) *
          (ballotCoeff b 0 : ℂ) * (ballotCoeff c 0 : ℂ) =
      ∑ r ∈ Finset.range (a + 1), ∑ m ∈ Finset.range (b + 1), ∑ n ∈ Finset.range (c + 1),
        if m = 0 ∧ n = 0 ∧ 2 * (r : ℤ) - (a : ℤ) = 0 then 0
        else ((2 : ℂ)⁻¹ ^ a * (Nat.choose a r : ℂ) * (ballotCoeff b m : ℂ) *
              (ballotCoeff c n : ℂ)) *
          ((adm.card : ℂ)⁻¹ *
            ∑ η ∈ adm,
              (Polynomial.Chebyshev.U ℂ (m : ℤ)).eval (mellinSignedSum K hq η / 2) *
              (Polynomial.Chebyshev.U ℂ (n : ℤ)).eval (mellinSignedSum K hq (η * χℂ) / 2) *
              (jacobiPhase K hq η) ^ (2 * (r : ℤ) - (a : ℤ))) := by
    rw [Finset.sum_congr rfl hexp_η, Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := adm)]
    have hconst : ((2 : ℂ)⁻¹ ^ a * ∑ r ∈ Finset.range (a + 1),
          if (2 * (r : ℤ) - (a : ℤ)) = 0 then (Nat.choose a r : ℂ) else 0) *
        (ballotCoeff b 0 : ℂ) * (ballotCoeff c 0 : ℂ) =
      ∑ r ∈ Finset.range (a + 1), ∑ m ∈ Finset.range (b + 1), ∑ n ∈ Finset.range (c + 1),
        if m = 0 ∧ n = 0 ∧ 2 * (r : ℤ) - (a : ℤ) = 0 then
          (2 : ℂ)⁻¹ ^ a * (Nat.choose a r : ℂ) * (ballotCoeff b m : ℂ) * (ballotCoeff c n : ℂ)
        else 0 := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single 0]
        · by_cases h0 : 2 * (r : ℤ) - (a : ℤ) = 0 <;> simp [h0]
        · intro n _ hn; simp [hn]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ c)) h
      · intro m _ hm; simp [hm]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ b)) h
    rw [hconst, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h0 : m = 0 ∧ n = 0 ∧ 2 * (r : ℤ) - (a : ℤ) = 0
    · rcases h0 with ⟨rfl, rfl, hj⟩
      simp only [hj, true_and, ↓reduceIte, Nat.cast_zero, Polynomial.Chebyshev.U_zero,
        Polynomial.eval_one, zpow_zero, mul_one, Finset.sum_const, nsmul_eq_mul]
      field_simp [hcard_ne]; ring
    · simp only [h0, ↓reduceIte, sub_zero]
      refine Finset.sum_congr rfl fun η _ => by ring
  rw [hdiff_eq]
  refine (norm_sum_le _ _).trans ?_
  have hbound : ∑ r ∈ Finset.range (a + 1),
      ‖∑ m ∈ Finset.range (b + 1), ∑ n ∈ Finset.range (c + 1),
        if m = 0 ∧ n = 0 ∧ 2 * (r : ℤ) - (a : ℤ) = 0 then 0
        else ((2 : ℂ)⁻¹ ^ a * (Nat.choose a r : ℂ) * (ballotCoeff b m : ℂ) *
              (ballotCoeff c n : ℂ)) *
          ((adm.card : ℂ)⁻¹ *
            ∑ η ∈ adm,
              (Polynomial.Chebyshev.U ℂ (m : ℤ)).eval (mellinSignedSum K hq η / 2) *
              (Polynomial.Chebyshev.U ℂ (n : ℤ)).eval (mellinSignedSum K hq (η * χℂ) / 2) *
              (jacobiPhase K hq η) ^ (2 * (r : ℤ) - (a : ℤ)))‖ ≤
      (∑ r ∈ Finset.range (a + 1), ∑ m ∈ Finset.range (b + 1),
        ∑ n ∈ Finset.range (c + 1), w r m n) / Real.sqrt (Fintype.card K : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun r _ => (norm_sum_le _ _).trans ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun m _ => (norm_sum_le _ _).trans ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun n _ => ?_
    by_cases h0 : m = 0 ∧ n = 0 ∧ 2 * (r : ℤ) - (a : ℤ) = 0
    · rw [ite_eq_left h0, norm_zero]
      unfold w
      exact div_nonneg (mul_nonneg (by positivity) (fixed_nonneg _ _ _)) (by positivity)
    · rw [ite_eq_right h0, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_inv,
        Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_ofNat]
      have hne : m ≠ 0 ∨ n ≠ 0 ∨ 2 * (r : ℤ) - (a : ℤ) ≠ 0 := by tauto
      have hm := norm_admissible_marginal_of_minimal_axis_parity hpar hq m n
        (2 * (r : ℤ) - (a : ℤ)) hne hadm
      unfold w
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hm (by positivity)
  refine hbound.trans ?_
  exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

include hpar in
/-- The joint law for each fixed polynomial follows from the even-axis parities
on one minimal field in each odd characteristic, without a uniform rank estimate. -/
theorem pure_mellin_law_of_minimal_axis_parity :
    ∀ (f : MvPolynomial (Fin 3) ℂ), ∃ C : ℝ, 0 < C ∧
      ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K]
        (hq : Fintype.card K % 4 = 1),
        let _ : Fintype (MulChar K ℂ) := Fintype.ofFinite _
        let _ : DecidableEq (MulChar K ℂ) := Classical.decEq _
        let adm : Finset (MulChar K ℂ) := Finset.univ.filter (fun η => η ^ 4 ≠ 1)
        adm.Nonempty →
        let χℂ : MulChar K ℂ := (quadraticChar K).ringHomComp (Int.castRingHom ℂ)
        ‖(adm.card : ℂ)⁻¹ *
          (∑ η ∈ adm,
            MvPolynomial.eval
              ![mellinAdjEig K hq η, mellinSignedSum K hq η,
                mellinSignedSum K hq (η * χℂ)] f) -
          ∫ x in (-1 : ℝ)..1,
            ((1 / (Real.pi * Real.sqrt (1 - x ^ 2)) : ℝ) : ℂ) *
              ∫ y in (-2 : ℝ)..2,
                ((Real.sqrt (4 - y ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
                  ∫ z in (-2 : ℝ)..2,
                    ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
                      MvPolynomial.eval ![(x : ℂ), (y : ℂ), (z : ℂ)] f‖ ≤
          C / Real.sqrt (Fintype.card K : ℝ) := by
  classical
  intro f
  have hmono : ∀ d : Fin 3 →₀ ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (hq : Fintype.card K % 4 = 1),
        let _ : Fintype (MulChar K ℂ) := Fintype.ofFinite _
        let _ : DecidableEq (MulChar K ℂ) := Classical.decEq _
        let adm : Finset (MulChar K ℂ) := Finset.univ.filter (fun η => η ^ 4 ≠ 1)
        adm.Nonempty →
        let χℂ : MulChar K ℂ := (quadraticChar K).ringHomComp (Int.castRingHom ℂ)
        ‖(adm.card : ℂ)⁻¹ *
          (∑ η ∈ adm,
            mellinAdjEig K hq η ^ d 0 * mellinSignedSum K hq η ^ d 1 *
              mellinSignedSum K hq (η * χℂ) ^ d 2) -
          ∫ x in (-1 : ℝ)..1,
            ((1 / (Real.pi * Real.sqrt (1 - x ^ 2)) : ℝ) : ℂ) *
              ∫ y in (-2 : ℝ)..2,
                ((Real.sqrt (4 - y ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
                  ∫ z in (-2 : ℝ)..2,
                    ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
                      ((x : ℂ) ^ d 0 * (y : ℂ) ^ d 1 * (z : ℂ) ^ d 2)‖ ≤
          C / Real.sqrt (Fintype.card K : ℝ) := fun d =>
    pure_monomial_of_parity hpar (d 0) (d 1) (d 2)
  choose Cd hCd_pos hCd using hmono
  refine ⟨1 + ∑ d ∈ f.support, ‖f.coeff d‖ * Cd d,
    by have : 0 ≤ ∑ d ∈ f.support, ‖f.coeff d‖ * Cd d :=
        Finset.sum_nonneg fun d _ => mul_nonneg (norm_nonneg _) (hCd_pos d).le
       linarith, fun K _ _ _ hq => ?_⟩
  intro _ _ adm hadm χℂ
  have heval_eq : ∀ v : Fin 3 → ℂ,
      MvPolynomial.eval v f = ∑ d ∈ f.support, f.coeff d * (v 0 ^ d 0 * v 1 ^ d 1 * v 2 ^ d 2) := by
    intro v
    conv_lhs => rw [f.as_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_three]
  have hsum_avg : (adm.card : ℂ)⁻¹ *
      (∑ η ∈ adm, MvPolynomial.eval ![mellinAdjEig K hq η, mellinSignedSum K hq η,
          mellinSignedSum K hq (η * χℂ)] f) =
      ∑ d ∈ f.support, f.coeff d * ((adm.card : ℂ)⁻¹ * ∑ η ∈ adm,
        mellinAdjEig K hq η ^ d 0 * mellinSignedSum K hq η ^ d 1 *
          mellinSignedSum K hq (η * χℂ) ^ d 2) := by
    simp_rw [heval_eq]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.mul_sum]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    ring
  have hsum_int :
      ∫ x in (-1 : ℝ)..1, ((1 / (Real.pi * Real.sqrt (1 - x ^ 2)) : ℝ) : ℂ) *
        ∫ y in (-2 : ℝ)..2, ((Real.sqrt (4 - y ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ z in (-2 : ℝ)..2, ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
            MvPolynomial.eval ![(x : ℂ), (y : ℂ), (z : ℂ)] f =
      ∑ d ∈ f.support, f.coeff d *
        ∫ x in (-1 : ℝ)..1, ((1 / (Real.pi * Real.sqrt (1 - x ^ 2)) : ℝ) : ℂ) *
          ∫ y in (-2 : ℝ)..2, ((Real.sqrt (4 - y ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ z in (-2 : ℝ)..2, ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
              ((x : ℂ) ^ d 0 * (y : ℂ) ^ d 1 * (z : ℂ) ^ d 2) := by
    have heval3 : ∀ x y z : ℝ,
        MvPolynomial.eval ![(x : ℂ), (y : ℂ), (z : ℂ)] f =
          ∑ d ∈ f.support, f.coeff d * ((x : ℂ) ^ d 0 * (y : ℂ) ^ d 1 * (z : ℂ) ^ d 2) :=
      fun x y z => heval_eq ![(x : ℂ), (y : ℂ), (z : ℂ)]
    simp_rw [heval3]
    have hz_sum : ∀ x y : ℝ,
        ∫ z in (-2 : ℝ)..2, ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
          ∑ d ∈ f.support, f.coeff d * ((x : ℂ) ^ d 0 * (y : ℂ) ^ d 1 * (z : ℂ) ^ d 2) =
        ∑ d ∈ f.support, ∫ z in (-2 : ℝ)..2, ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
          (f.coeff d * ((x : ℂ) ^ d 0 * (y : ℂ) ^ d 1 * (z : ℂ) ^ d 2)) := fun x y => by
      simp_rw [Finset.mul_sum]
      exact intervalIntegral.integral_finsetSum fun d _ =>
        (by fun_prop : Continuous fun z : ℝ =>
          ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
            (f.coeff d * ((x : ℂ) ^ d 0 * (y : ℂ) ^ d 1 * (z : ℂ) ^ d 2))).intervalIntegrable _ _
    simp_rw [hz_sum]
    have hy_sum : ∀ x : ℝ,
        ∫ y in (-2 : ℝ)..2, ((Real.sqrt (4 - y ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
          ∑ d ∈ f.support, ∫ z in (-2 : ℝ)..2, ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
            (f.coeff d * ((x : ℂ) ^ d 0 * (y : ℂ) ^ d 1 * (z : ℂ) ^ d 2)) =
        ∑ d ∈ f.support, ∫ y in (-2 : ℝ)..2, ((Real.sqrt (4 - y ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ z in (-2 : ℝ)..2, ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
            (f.coeff d * ((x : ℂ) ^ d 0 * (y : ℂ) ^ d 1 * (z : ℂ) ^ d 2)) := fun x => by
      simp_rw [Finset.mul_sum]
      refine intervalIntegral.integral_finsetSum fun d _ => ?_
      have hconst_z : ∀ y : ℝ,
          ∫ z in (-2 : ℝ)..2, ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
            (f.coeff d * ((x : ℂ) ^ d 0 * (y : ℂ) ^ d 1 * (z : ℂ) ^ d 2)) =
          (f.coeff d * (x : ℂ) ^ d 0 * (y : ℂ) ^ d 1) *
            ∫ z in (-2 : ℝ)..2, ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) * (z : ℂ) ^ d 2 :=
        fun y => by
          rw [← intervalIntegral.integral_const_mul]
          congr 1; ext z; ring
      simp_rw [hconst_z]
      exact (by fun_prop : Continuous fun y : ℝ =>
        ((Real.sqrt (4 - y ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
          ((f.coeff d * (x : ℂ) ^ d 0 * (y : ℂ) ^ d 1) * _)).intervalIntegrable _ _
    simp_rw [hy_sum]
    have hx_pull : ∀ d : Fin 3 →₀ ℕ, ∀ x : ℝ,
        ∫ y in (-2 : ℝ)..2, ((Real.sqrt (4 - y ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ z in (-2 : ℝ)..2, ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
            (f.coeff d * ((x : ℂ) ^ d 0 * (y : ℂ) ^ d 1 * (z : ℂ) ^ d 2)) =
        f.coeff d *
          ∫ y in (-2 : ℝ)..2, ((Real.sqrt (4 - y ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ z in (-2 : ℝ)..2, ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
              ((x : ℂ) ^ d 0 * (y : ℂ) ^ d 1 * (z : ℂ) ^ d 2) := fun d x => by
      have h1 : ∀ y : ℝ,
          ∫ z in (-2 : ℝ)..2, ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
            (f.coeff d * ((x : ℂ) ^ d 0 * (y : ℂ) ^ d 1 * (z : ℂ) ^ d 2)) =
          f.coeff d * ∫ z in (-2 : ℝ)..2, ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
            ((x : ℂ) ^ d 0 * (y : ℂ) ^ d 1 * (z : ℂ) ^ d 2) := fun y => by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext z; ring
      simp_rw [h1, ← mul_assoc, mul_comm _ (f.coeff d), mul_assoc,
        intervalIntegral.integral_const_mul]
    simp_rw [Finset.mul_sum]
    have hint_x : ∀ d ∈ f.support, IntervalIntegrable
        (fun x : ℝ => ((1 / (Real.pi * Real.sqrt (1 - x ^ 2)) : ℝ) : ℂ) *
          ∫ y in (-2 : ℝ)..2, ((Real.sqrt (4 - y ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ z in (-2 : ℝ)..2, ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
              (f.coeff d * ((x : ℂ) ^ d 0 * (y : ℂ) ^ d 1 * (z : ℂ) ^ d 2)))
        volume (-1) 1 := by
      intro d _
      let Iy : ℂ := ∫ y in (-2 : ℝ)..2,
        ((Real.sqrt (4 - y ^ 2) / (2 * Real.pi) : ℝ) : ℂ) * (y : ℂ) ^ d 1
      let Iz : ℂ := ∫ z in (-2 : ℝ)..2,
        ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) * (z : ℂ) ^ d 2
      have hrew : (fun x : ℝ => ((1 / (Real.pi * Real.sqrt (1 - x ^ 2)) : ℝ) : ℂ) *
          ∫ y in (-2 : ℝ)..2, ((Real.sqrt (4 - y ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ z in (-2 : ℝ)..2, ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
              (f.coeff d * ((x : ℂ) ^ d 0 * (y : ℂ) ^ d 1 * (z : ℂ) ^ d 2))) =
          fun x : ℝ => (f.coeff d * Iy * Iz) *
            (((1 / (Real.pi * Real.sqrt (1 - x ^ 2)) : ℝ) : ℂ) * (x : ℂ) ^ d 0) := by
        ext x
        have h1 : ∀ y : ℝ,
            ∫ z in (-2 : ℝ)..2, ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
              (f.coeff d * ((x : ℂ) ^ d 0 * (y : ℂ) ^ d 1 * (z : ℂ) ^ d 2)) =
            (f.coeff d * (x : ℂ) ^ d 0 * (y : ℂ) ^ d 1) * Iz := fun y => by
          rw [← intervalIntegral.integral_const_mul]; congr 1; ext z; ring
        simp_rw [h1]
        have h2 : ∫ y in (-2 : ℝ)..2, ((Real.sqrt (4 - y ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
            ((f.coeff d * (x : ℂ) ^ d 0 * (y : ℂ) ^ d 1) * Iz) =
            (f.coeff d * (x : ℂ) ^ d 0 * Iz) * Iy := by
          rw [← intervalIntegral.integral_const_mul]; congr 1; ext y; ring
        rw [h2]; ring
      rw [hrew]
      refine IntervalIntegrable.const_mul ?_ _
      have hcont : ContinuousOn (fun x : ℝ => (x : ℂ) ^ d 0) (Set.uIcc (-1) 1) := by fun_prop
      have harcC : IntervalIntegrable
          (fun x : ℝ => ((1 / (Real.pi * Real.sqrt (1 - x ^ 2)) : ℝ) : ℂ)) volume (-1) 1 :=
        ⟨Complex.ofRealCLM.integrable_comp intervalIntegrable_arcsine_density.1,
         Complex.ofRealCLM.integrable_comp intervalIntegrable_arcsine_density.2⟩
      exact (harcC.continuousOn_mul hcont).congr_ae
        (Filter.Eventually.of_forall fun _ => by ring)
    rw [intervalIntegral.integral_finsetSum hint_x]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp_rw [hx_pull d, ← mul_assoc, mul_comm _ (f.coeff d), mul_assoc,
      intervalIntegral.integral_const_mul]
  rw [hsum_avg, hsum_int, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ d ∈ f.support, ‖f.coeff d * _ - f.coeff d * _‖
      = ∑ d ∈ f.support, ‖f.coeff d‖ * ‖_ - _‖ := Finset.sum_congr rfl fun d _ => by
          rw [← mul_sub, norm_mul]
    _ ≤ ∑ d ∈ f.support, ‖f.coeff d‖ * (Cd d / Real.sqrt (Fintype.card K : ℝ)) :=
        Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (hCd d K hq hadm) (norm_nonneg _)
    _ = (∑ d ∈ f.support, ‖f.coeff d‖ * Cd d) / Real.sqrt (Fintype.card K : ℝ) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun d _ => by ring
    _ ≤ (1 + ∑ d ∈ f.support, ‖f.coeff d‖ * Cd d) / Real.sqrt (Fintype.card K : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

end Parity

/-! ## Descent of the rank test to one field per characteristic -/

section Descent

variable {F : Type} [Field F] [Fintype F] [Fact (ringChar F ≠ 2)] (τ : E →+* ℂ)

local notation "liftE" e:max => Units.mapEquiv (RingEquiv.toMulEquiv e)

private lemma repeat_equiv (e : K ≃+* F) (A : Kernel K 2) (B : Kernel F 2)
    (P : WeilComplex K 2 G) (Q : WeilComplex F 2 (gmScheme F))
    (ha : ∀ x, trace ι A.extend x = trace τ B.extend ((liftE e) x))
    (hp : ∀ x, trace ι P x = trace τ Q ((liftE e) x)) (m : ℕ) (x : Kˣ) :
    trace ι (iteratedMultConv (List.replicate m A) P) x =
      trace τ (iteratedMultConv (List.replicate m B) Q) ((liftE e) x) := by
  classical
  induction m generalizing x with
  | zero => exact hp x
  | succ m ih =>
    rw [List.replicate_succ, List.replicate_succ]
    simp only [iteratedMultConv, List.foldr_cons, trace_multConv, conv]
    refine Fintype.sum_equiv (liftE e).toEquiv _ _ fun y ↦ ?_
    unfold iteratedMultConv at ih
    rw [ha, ih, map_mul, map_inv]
    rfl

private lemma raw_equiv (e : K ≃+* F) (m n : ℕ) (j : ℤ) (x : Kˣ) :
    trace ι (rawProduct K ι m n j) x = trace τ (rawProduct F τ m n j) ((liftE e) x) := by
  classical
  have hc (x : K) : ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) (e x) =
      ((quadraticChar K).ringHomComp (Int.castRingHom ℂ)) x := by
    rw [MulChar.ringHomComp_apply, MulChar.ringHomComp_apply, char_equiv]
  have ht (A : Kernel K 2) (B : Kernel F 2)
      (h : ∀ x, trace ι A.extend x = trace τ B.extend ((liftE e) x)) (y) :
      trace ι (quadTwist A).extend y = trace τ (quadTwist B).extend ((liftE e) y) := by
    rw [trace_quadTwist, trace_quadTwist, h, ← hc y.val]
    rfl
  have hcub (a : K) : cubic (e a) = cubic a := by
    symm
    refine Fintype.sum_equiv e.toEquiv _ _ fun t ↦ ?_
    simp only [RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv, ← e.map_one, ← map_sub,
      ← map_mul, hc]
  have hA (y) : trace ι (legendreKernel K 2 ι).extend y =
      trace τ (legendreKernel F 2 τ).extend ((liftE e) y) := by
    rw [trace_legendreKernel, trace_legendreKernel, ← hc (1 - y.val), ← hcub y.val, map_sub,
      map_one, Fintype.card_congr e.toEquiv]
    rfl
  have hB (y) : trace ι (jacobiKernel K 2 ι).extend y =
      trace τ (jacobiKernel F 2 τ).extend ((liftE e) y) := by
    rw [trace_jacobiKernel, trace_jacobiKernel, ← hc (1 - y.val), map_sub, map_one,
      Fintype.card_congr e.toEquiv]
    rfl
  have hP (y) : trace ι (phaseKernel K ι j).extend y =
      trace τ (phaseKernel F τ j).extend ((liftE e) y) := by
    unfold phaseKernel
    split
    · exact ht _ _ hB y
    exact hB y
  unfold rawProduct phasePower
  refine repeat_equiv ι τ e _ _ _ _ hA (repeat_equiv ι τ e _ _ _ _ (ht _ _ hA)
    (repeat_equiv ι τ e _ _ _ _ hP ?_ _) _) _ x
  intro y
  rw [trace_unitComplex, trace_unitComplex]
  simp only [delta, map_eq_one_iff _ (liftE e).injective]

private lemma marginal_contract (m n : ℕ) (j : ℤ) :
    sumTrace ι (terms m n j) 1 =
      contract m (fun a ↦ contract n (fun b ↦ trace ι (rawProduct K ι a b j) 1)) := by
  rw [← evaluate_marginal ι m n j (fun C ↦ trace ι C 1)]
  simp only [sumTrace, evaluateWord, zsmul_eq_mul]

private lemma marginal_equiv (h : q = Fintype.card F) (m n : ℕ) (j : ℤ) :
    sumTrace ι (terms m n j) 1 = sumTrace τ (marginalTerms F τ m n j) 1 := by
  rw [marginal_contract, marginal_contract]
  simp_rw [raw_equiv ι τ (FiniteField.ringEquivOfCardEq h), map_one]

private lemma tower_sign (a d i : ℕ) :
    ((-1 : ℂ) ^ (i + 1)) ^ a =
      (((-1 : ℂ) ^ (d + 1)) ^ a) ^ i * ((-1 : ℂ) ^ (d * i + 1)) ^ a := by
  rw [← pow_mul _ a i, mul_comm a i, pow_mul _ i a, ← mul_pow, ← pow_mul _ (d + 1) i,
    ← pow_add,
    show (d + 1) * i + (d * i + 1) = 2 * (d * i) + (i + 1) by ring,
    pow_add _ (2 * (d * i)), pow_mul, neg_one_sq, one_pow, one_mul]

/-- In any phase the map on roots is a power followed by a common sign.
The sign is negative exactly in odd total Legendre degree over an even extension. -/
theorem marginalSpectrum_base_change (hq : q % 4 = 1) (hf : Fintype.card F % 4 = 1)
    {d : ℕ} (hd : d ≠ 0) (he : Fintype.card F = q ^ d) (m n : ℕ) (j : ℤ) :
    marginalSpectrum F τ m n j =
      (spec m n j).mapDomain (fun z ↦ ((-1 : ℂ) ^ (d + 1)) ^ (m + n) * z ^ d) := by
  let s := ((-1 : ℂ) ^ (d + 1)) ^ (m + n)
  ext z
  by_cases hz : z = 0
  · subst z
    have hc : marginalSpectrum F τ m n j 0 = 0 :=
      (exists_marginalSpectrum τ (K := F) m n j).choose_spec.1
    rw [hc, Finsupp.mapDomain_apply, Finsupp.sum]
    symm
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    exact Finsupp.single_eq_of_ne (mul_ne_zero (by simp)
      (pow_ne_zero d (marginalSpectrum_support ι hq _ _ _ hw).1)).symm
  refine equal_of_powers _ _ (fun i hi ↦ ?_) hz
  have hdi := mul_ne_zero hd hi
  have : Fact (ringChar (L(d * i)) ≠ 2) :=
    ⟨Basic.ringChar_ne_two_of_card_mod_four (normLift_card hq hdi)⟩
  have : Fact (ringChar (galoisExtension F i) ≠ 2) :=
    ⟨Basic.ringChar_ne_two_of_card_mod_four (normLift_card hf hi)⟩
  have ht (c : ℂ →₀ ℤ) :
      powerEval i (c.mapDomain (fun w ↦ s * w ^ d)) = s ^ i * powerEval (d * i) c := by
    change (c.mapDomain _).sum (fun w a ↦ (a : ℂ) * w ^ i) = _
    rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
    change _ = s ^ i * ∑ w ∈ c.support, (c w : ℂ) * w ^ (d * i)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    dsimp only
    rw [mul_pow, pow_mul, mul_left_comm]
  have h₁ : powerEval i (marginalSpectrum F τ m n j) = momentSeq F τ m n j i :=
    (marginalSpectrum_powers τ m n j i).symm
  have h₂ : powerEval (d * i) (spec m n j) = momentSeq K ι m n j (d * i) :=
    (marginalSpectrum_powers ι m n j (d * i)).symm
  have hc : Fintype.card (galoisExtension F i) = Fintype.card (L(d * i)) := by
    rw [ext_card hi, ext_card hdi, he, pow_mul]
  rw [ht, h₁, h₂, moment_ext τ hi, moment_ext ι hdi, marginal_equiv τ ι hc, tower_sign _ d i]
  unfold s
  ring

end Descent

private lemma negative_map_le (c : ℂ →₀ ℤ) (f : ℂ → ℂ) :
    ∑ z ∈ (c.mapDomain f).support, max 0 (-((c.mapDomain f) z : ℝ)) ≤
      ∑ z ∈ c.support, max 0 (-(c z : ℝ)) := by
  let T (z : ℂ) (a : ℤ) : ℝ := if c.mapDomain f z < 0 then -(a : ℝ) else 0
  have he : ∑ z ∈ (c.mapDomain f).support, max 0 (-((c.mapDomain f) z : ℝ)) =
      (c.mapDomain f).sum T := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    unfold T
    split
    · rename_i h
      exact max_eq_right (neg_nonneg.mpr (by exact_mod_cast h.le))
    rename_i h
    exact max_eq_left (neg_nonpos.mpr (by exact_mod_cast not_lt.mp h))
  rw [he, Finsupp.sum_mapDomain_index (by simp [T]) (by
    intro z a b
    unfold T
    split <;> simp [add_comm])]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  dsimp only [T]
  split
  · exact le_max_right _ _
  exact le_max_left _ _

/-- Collisions under base change can only decrease the total negative multiplicity.
This also gives independence of the embedding when the cardinalities agree. -/
theorem marginalSpectrum_negative_mass_le_of_card_pow (hq : q % 4 = 1)
    {F : Type} [Field F] [Fintype F] [Fact (ringChar F ≠ 2)] (hf : Fintype.card F % 4 = 1)
    (τ : E →+* ℂ) {d : ℕ} (hd : d ≠ 0) (he : Fintype.card F = q ^ d)
    (m n : ℕ) (j : ℤ) :
    ∑ z ∈ (marginalSpectrum F τ m n j).support, max 0 (-(marginalSpectrum F τ m n j z : ℝ)) ≤
      ∑ z ∈ (spec m n j).support, max 0 (-(spec m n j z : ℝ)) := by
  rw [marginalSpectrum_base_change ι τ hq hf hd he]
  exact negative_map_le _ _

private lemma minimal_card (hq : q % 4 = 1) {u : ℕ}
    (hu : u = if ringChar K % 4 = 1 then ringChar K else ringChar K ^ 2) :
    u % 4 = 1 ∧ ∃ d : ℕ, d ≠ 0 ∧ q = u ^ d := by
  obtain ⟨e, hp, he⟩ := FiniteField.card K (ringChar K)
  split_ifs at hu with h
  · rw [hu]
    exact ⟨h, e, (Nat.ne_of_gt e.prop), he⟩
  have h₃ : ringChar K % 4 = 3 := by
    have hodd := hp.odd_of_ne_two (Fact.out : ringChar K ≠ 2)
    rw [Nat.odd_iff] at hodd
    omega
  have hev : (e : ℕ) = 2 * ((e : ℕ) / 2) := by
    by_contra hn
    rw [he, show (e : ℕ) = 2 * ((e : ℕ) / 2) + 1 by omega, odd_pow_mod_four h₃] at hq
    contradiction
  have hd : (e : ℕ) / 2 ≠ 0 := by
    intro h₀
    rw [h₀, mul_zero] at hev
    exact (Nat.ne_of_gt e.prop) hev
  refine ⟨by rw [hu, Nat.pow_mod, h₃], (e : ℕ) / 2, hd, ?_⟩
  rw [hu, ← pow_mul, ← hev, ← he]

/-! ## Allowing exceptional Mellin characters -/

section Approximation

open Filter Topology

private lemma sqrt_card_pow (Q i : ℕ) : Real.sqrt ((Q : ℝ) ^ i) = Real.sqrt Q ^ i := by
  rw [← Real.sqrt_sq (show 0 ≤ Real.sqrt Q ^ i by positivity), ← pow_mul, mul_comm i 2,
    pow_mul, Real.sq_sqrt (by positivity)]

private lemma radius_of_power_bound (c : ℂ →₀ ℤ) {R M : ℝ} (hR : 0 < R)
    (h : ∀ i : ℕ, i ≠ 0 → ‖powerEval i c‖ ≤ M / R ^ i) :
    ∀ z ∈ c.support, R * ‖z‖ ≤ 1 := by
  intro w hw
  obtain ⟨z, hz, hm⟩ := Finset.exists_max_image c.support norm ⟨w, hw⟩
  refine (mul_le_mul_of_nonneg_left (hm w hw) hR.le).trans ?_
  by_contra! ht
  have hp : 0 < ‖z‖ := pos_of_mul_pos_right (by linarith : 0 < R * ‖z‖) hR.le
  have hv : Tendsto (fun i ↦ (powerEval i c / z ^ i).re) atTop (𝓝 0) := by
    have ht' : Tendsto (fun i : ℕ ↦ M / (R * ‖z‖) ^ i) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt ht)
    refine squeeze_zero_norm' ?_ ht'
    filter_upwards [eventually_gt_atTop 0] with i hi
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_div, norm_pow, mul_pow, ← div_div]
    exact div_le_div_of_nonneg_right (h i hi.ne') (by positivity)
  have hc := tendsto_nhds_unique (coefficient_mean c hp hm) hv.cesaro
  exact Finsupp.mem_support_iff.mp hz (by exact_mod_cast hc)

/-- A nonuniform bound over all extensions controls the radius of the surviving
roots. Testing their powers replaces the unknown constant by the stalk dimension. -/
theorem norm_trace_le_stalkBetti (P : WeilComplex K 2 G) {M : ℝ}
    (h : ∀ i : ℕ, i ≠ 0 →
      ‖ι (P.traceFunction i (gmPoint K i 1))‖ ≤ M / Real.sqrt q ^ i) (d : ℕ) :
    ‖ι (P.traceFunction d (gmPoint K d 1))‖ ≤ (stalkBetti P : ℝ) / Real.sqrt q ^ d := by
  let t (i : ℕ) := ι (P.traceFunction i (gmPoint K i 1))
  obtain ⟨c, -, hc⟩ := IntegralPowers.stalk (ι := ι) P 1
  have h1 (i : ℕ) : liftUnit (k := K) i 1 = 1 := map_one _
  simp only [h1, extFn, Int.cast_one, one_mul] at hc
  have hr := radius_of_power_bound c (R := Real.sqrt q) (M := M) (by positivity)
    (fun i hi ↦ by rw [← show t i = powerEval i c from hc i]; exact h i hi)
  let R : ℂ := ↑(Real.sqrt q)
  let g (z : ℂ) := if Real.sqrt q * ‖z‖ ≤ 1 then (R * z) ^ d else 0
  obtain ⟨F, hf⟩ := exists_power_test g
  have hn : ‖R‖ = Real.sqrt q := Complex.norm_of_nonneg (Real.sqrt_nonneg _)
  have hb : ‖F t‖ ≤ stalkBetti P := by
    apply norm_test_complex
    intro z
    rw [hf]
    unfold g
    split
    · rw [norm_pow, norm_mul, hn]
      exact pow_le_one₀ (by positivity) (by assumption)
    simp
  have ht : t = ∑ z ∈ c.support, (c z : ℂ) • (fun i : ℕ ↦ z ^ i) := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact hc i
  have he : F t = R ^ d * t d := by
    rw [ht, map_sum, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [map_smul, hf, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm, ← mul_pow]
    rw [show g z = _ from ite_eq_left (hr z hz)]
  rw [he, norm_mul, norm_pow, hn, mul_comm] at hb
  exact (le_div_iff₀ (by positivity)).mpr hb

omit [Fact (ringChar K ≠ 2)] in
private lemma exceptional_bound [DecidableEq K] (hq : q % 4 = 1) (f : Kˣ → ℂ)
    {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ η : MulChar K ℂ, (η ^ 4 ≠ 1 → mellinTransform f η = 0) ∧
      (η ^ 4 = 1 → ‖mellinTransform f η‖ ≤ B)) :
    ‖f 1‖ ≤ 4 * B / Real.sqrt q := by
  classical
  let _ := Fintype.ofFinite (MulChar K ℂ)
  let bad := Finset.univ.filter (fun η : MulChar K ℂ ↦ η ^ 4 = 1)
  have : IsCyclic (MulChar K ℂ) :=
    (MulChar.mulEquiv_units K ℂ).some.isCyclic.mpr inferInstance
  have hc : bad.card ≤ 4 := IsCyclic.card_pow_eq_one_le (by decide)
  have ht := sum_mellinTransform f
  have he : ∑ η : MulChar K ℂ, mellinTransform f η = ∑ η ∈ bad, mellinTransform f η := by
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun η hη hn ↦
      (h η).1 fun he ↦ hn (Finset.mem_filter.mpr ⟨hη, he⟩)
  have hn : (Fintype.card (MulChar K ℂ) : ℝ) * ‖f 1‖ ≤ 4 * B := by
    rw [← Complex.norm_natCast, ← norm_mul, ← ht, he]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      fun η hη ↦ (h η).2 (Finset.mem_filter.mp hη).2).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hb
  have h₁ : Fintype.card (MulChar K ℂ) = q - 1 :=
    (Fintype.card_congr (MulChar.mulEquiv_units K ℂ).some.toEquiv).trans (Fintype.card_units K)
  have h₂ : 5 ≤ (q : ℝ) := by
    have := Fintype.one_lt_card (α := K)
    exact_mod_cast (show 5 ≤ q by omega)
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans hn
  rw [h₁, Nat.cast_sub (by exact Fintype.card_pos), Nat.cast_one, Real.sqrt_le_iff]
  constructor <;> nlinarith

/-- The discrepancy is supported on the fourth roots of unity in the character
group. This permits both the trivial determinant and its quadratic twist to differ. -/
def ExceptionalComparison (P : WeilComplex K 2 G) (m n : ℕ) (j : ℤ) (B : ℝ) : Prop :=
  ∀ r : ℕ, r ≠ 0 → ∀ η : MulChar (L r) ℂ,
    let f := fun x ↦ ι (P.traceFunction r (gmPoint K r x)) - ι (marginalPointTrace ι m n j r x)
    (η ^ 4 ≠ 1 → mellinTransform f η = 0) ∧ (η ^ 4 = 1 → ‖mellinTransform f η‖ ≤ B)

/-- A comparison away from the four exceptional characters is enough. Even if the
virtual trace has large total variation, the dimension term comes entirely from
the comparison complex. -/
theorem norm_marginal_of_exceptionalComparison (hq : q % 4 = 1)
    (m n : ℕ) (j : ℤ) (h : ∀ z ∈ (spec m n j).support, ‖z‖ < 1)
    (P : WeilComplex K 2 G) {B : ℝ} (hb : 0 ≤ B) (hp : ExceptionalComparison ι P m n j B)
    (d : ℕ) (hd : d ≠ 0) :
    ‖ι (combinationPowerTrace (terms m n j) d)‖ ≤
      ((stalkBetti P : ℝ) + 4 * B) / Real.sqrt q ^ d := by
  let f (i : ℕ) := ι (P.traceFunction i (gmPoint K i 1))
  let g (i : ℕ) := ι (combinationPowerTrace (terms m n j) i)
  have he (i : ℕ) (hi : i ≠ 0) : ‖f i - g i‖ ≤ 4 * B / Real.sqrt q ^ i := by
    have ht := exceptional_bound (normLift_card hq hi)
      (fun x ↦ ι (P.traceFunction i (gmPoint K i x)) - ι (marginalPointTrace ι m n j i x))
      hb (hp i hi)
    rw [ext_card hi, Nat.cast_pow, sqrt_card_pow] at ht
    exact ht
  have hu (i : ℕ) (hi : i ≠ 0) : ‖f i‖ ≤
      (4 * B + ∑ z ∈ (spec m n j).support, |(spec m n j z : ℝ)|) / Real.sqrt q ^ i := by
    rw [add_div]
    exact (norm_le_norm_sub_add (f i) (g i)).trans
      (add_le_add (he i hi) (norm_marginal_power ι m n j h i))
  rw [add_div]
  refine (norm_le_norm_sub_add (g d) (f d)).trans ?_
  rw [norm_sub_rev, add_comm]
  exact add_le_add (norm_trace_le_stalkBetti ι P hu d) (he d hd)

end Approximation

/-! ## The uniform estimate -/

/-- The sharp trace-pair reduction has no independent cross-sign hypothesis.
Only the indices in the nontrivial size range enter the mass assumption. -/
theorem remainingMixedHigh_of_axis_parity_and_mass (hq : q % 4 = 1)
    (ha : ∀ r : ℕ, 2 ≤ r → EvenAxisParity K ι r)
    (hr : ∀ m n : ℕ, ∀ j : ℤ, n ≤ m → 0 ≤ j → 4 ≤ m + n →
      120 * marginalCost m n j < Real.sqrt q →
      ∑ z ∈ (spec m n j).support, max 0 (-(spec m n j z : ℝ)) ≤ dim₂ m n) :
    RemainingMixedHigh K ι 4 := by
  have h := (marginalSpectrum_lt_one_iff_axis_parity ι hq).mpr ha
  obtain ⟨R, hR, he⟩ := exists_katz_rankBound
  refine remainingMixedHigh_of_even_sign_and_katz ι hq
    (fun _ _ _ _ _ r _ _ ↦ h _ _ (by omega) 0)
    (fun _ ↦ marginalSpectrum_cross_sign_of_fourth_axis ι hq (h 4 0 (by decide) 0)) hR ?_
  intro m n j hn hj hd hs
  rw [he, marginalTracePair_iff_negative_mass ι hq]
  apply hr m n j hn hj hd
  norm_num at hs
  exact hs

/-- The elementary bound already covers all cubic and quartic indices,
including arbitrarily large phases, with a common constant of six. -/
theorem marginalBettiBound_le_through_four (m n : ℕ) (j : ℤ) (hd : m + n ≤ 4) :
    (marginalBettiBound m n j : ℝ) ≤ 6 * marginalCost m n j * dim₂ m n := by
  have hm : m ≤ 4 := by omega
  have hn : n ≤ 4 := by omega
  interval_cases m <;> interval_cases n <;> first | omega | (
    norm_num [marginalBettiBound, pellWeight, pellDegree, marginalCost]
    linarith [abs_nonneg (j : ℝ)])

private lemma remaining_of_norm (hq : q % 4 = 1)
    {C : ℝ} (hC : 6 ≤ C)
    {F : Type} [Field F] [Fintype F] [Fact (ringChar F ≠ 2)]
    (hb : Fintype.card F = if ringChar K % 4 = 1 then ringChar K else ringChar K ^ 2)
    (τ : E →+* ℂ) (ha : ∀ r : ℕ, 2 ≤ r → EvenAxisParity F τ r)
    (hr : ∀ m n : ℕ, ∀ j : ℤ, n ≤ m → 0 ≤ j → 5 ≤ m + n →
      24 * (1 + C) * marginalCost m n j < Real.sqrt q →
      C * marginalCost m n j * dim₂ m n < marginalBettiBound m n j →
      (∀ z ∈ (spec m n j).support, ‖z‖ < 1) →
      ‖sumTrace ι (terms m n j) 1‖ ≤ C * marginalCost m n j * dim₂ m n / Real.sqrt q) :
    RemainingMixedHigh K ι C := by
  refine ⟨fun m n j hn hj hd hs ↦ ⟨MiddleWithError.ofNormLe ι ?_⟩⟩
  have h := marginalSpectrum_high_of_minimal_axis_parity ι hq hb τ ha m n hd j
  rcases le_or_gt (marginalBettiBound m n j : ℝ) (C * marginalCost m n j * dim₂ m n) with hl | hl
  · exact (norm_marginal_le_betti_of_lt_one ι m n j h).trans (div_le_div_of_nonneg_right
      ((marginalSpectrum_totalVariation_le ι hq m n j).trans hl) (Real.sqrt_nonneg _))
  have h₅ : 5 ≤ m + n := by
    by_contra! h'
    apply hl.not_ge
    refine (marginalBettiBound_le_through_four m n j (by omega)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC
      (by unfold marginalCost; positivity)) (by positivity)
  exact hr m n j hn hj h₅ hs hl h

/-- With a variable constant, the unresolved multiplicities can be restricted to
one field per characteristic and to degrees where the unsigned bound is too large.
The formula for signed mass converts a bound on total variation into this inequality. -/
theorem remainingMixedHigh_of_minimal_axis_parity_and_growth (hq : q % 4 = 1)
    {C : ℝ} (hC : 6 ≤ C)
    {F : Type} [Field F] [Fintype F] [Fact (ringChar F ≠ 2)]
    (hb : Fintype.card F = if ringChar K % 4 = 1 then ringChar K else ringChar K ^ 2)
    (τ : E →+* ℂ) (ha : ∀ r : ℕ, 2 ≤ r → EvenAxisParity F τ r)
    (hr : ∀ m n : ℕ, ∀ j : ℤ, n ≤ m → 0 ≤ j → 5 ≤ m + n →
      24 * (1 + C) * marginalCost m n j < Real.sqrt q →
      C * marginalCost m n j * dim₂ m n < marginalBettiBound m n j →
      let c := marginalSpectrum F τ m n j
      2 * (∑ z ∈ c.support, max 0 (-(c z : ℝ))) ≤
        C * marginalCost m n j * dim₂ m n - rankBound m n j + dim₂ m n) :
    RemainingMixedHigh K ι C := by
  refine remaining_of_norm ι hq hC hb τ ha fun m n j hn hj h₅ hs hl h ↦ ?_
  obtain ⟨hf, d, hd', he⟩ := minimal_card hq hb
  have ht := marginalSpectrum_negative_mass_le_of_card_pow τ hf hq ι hd' he m n j
  have hw := spectralExcess_le_of_weights q (spec m n j) (fun z hz ↦
    sqrt_mul_norm_le_one_of_integral_weight (Fintype.one_lt_card (α := K)) (h z hz)
      (marginal_integral_weights_unconditional ι m n j hz))
  have hu := (hw.trans (mul_le_mul_of_nonneg_left ht (by norm_num))).trans
    (hr m n j hn hj h₅ hs hl)
  exact (norm_marginal_le_of_spectrum ι m n j).trans
    (div_le_div_of_nonneg_right (by linarith only [hu]) (Real.sqrt_nonneg _))

/-- Uniform marginal estimate from parity and polynomial growth of the negative
multiplicities. Both inputs concern the same single field in each characteristic. -/
theorem mellin_marginal_of_minimal_axis_parity_and_growth {C : ℝ} (hC : 6 ≤ C)
    (h : ∀ p : ℕ, p.Prime → p ≠ 2 →
      ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Fact (ringChar F ≠ 2)) (τ : E →+* ℂ),
        Fintype.card F = (if p % 4 = 1 then p else p ^ 2) ∧
        (∀ r : ℕ, 2 ≤ r → EvenAxisParity F τ r) ∧
        ∀ m n : ℕ, ∀ j : ℤ, n ≤ m → 0 ≤ j → 5 ≤ m + n →
          C * marginalCost m n j * dim₂ m n < marginalBettiBound m n j →
          let c := marginalSpectrum F τ m n j
          2 * (∑ z ∈ c.support, max 0 (-(c z : ℝ))) ≤
            C * marginalCost m n j * dim₂ m n - rankBound m n j + dim₂ m n) :
    Mellin.MellinMarginalStmt := by
  refine mellin_marginal_of_high_only (C := C) (by linarith) fun k _ _ _ hk ↦ ?_
  let : Fact (ringChar k ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hk⟩
  obtain ⟨F, _, _, _, τ, hb, ha, hr⟩ := h (ringChar k) (CharP.char_is_prime k _) Fact.out
  exact ⟨τ, remainingMixedHigh_of_minimal_axis_parity_and_growth τ hk hC hb τ ha
    (fun m n j hn hj hd _ ↦ hr m n j hn hj hd)⟩

/-- An alternative uniform reduction which allows the comparison complex to have
different Mellin transforms at the exceptional characters. The dimension budget
concerns only its identity stalk. No bound on virtual negative mass is required. -/
theorem mellin_marginal_of_minimal_axis_parity_and_comparison {C : ℝ} (hC : 6 ≤ C)
    (h : ∀ p : ℕ, p.Prime → p ≠ 2 →
      ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Fact (ringChar F ≠ 2)) (τ : E →+* ℂ),
        Fintype.card F = (if p % 4 = 1 then p else p ^ 2) ∧
        (∀ r : ℕ, 2 ≤ r → EvenAxisParity F τ r) ∧
        ∀ m n : ℕ, ∀ j : ℤ, n ≤ m → 0 ≤ j → 5 ≤ m + n →
          C * marginalCost m n j * dim₂ m n < marginalBettiBound m n j →
          ∃ (P : WeilComplex F 2 (gmScheme F)) (B : ℝ), 0 ≤ B ∧
            (stalkBetti P : ℝ) + 4 * B ≤ C * marginalCost m n j * dim₂ m n ∧
            ExceptionalComparison τ P m n j B) :
    Mellin.MellinMarginalStmt := by
  refine mellin_marginal_of_high_only (C := C) (by linarith) fun k _ _ _ hk ↦ ?_
  let : Fact (ringChar k ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hk⟩
  obtain ⟨F, _, _, _, τ, hb, ha, hr⟩ := h (ringChar k) (CharP.char_is_prime k _) Fact.out
  refine ⟨τ, remaining_of_norm τ hk hC hb τ ha fun m n j hn hj hd _ hl _ ↦ ?_⟩
  obtain ⟨P, B, hB, hp, hc⟩ := hr m n j hn hj hd hl
  obtain ⟨hf, d, hd', he⟩ := minimal_card hk hb
  have hgap := (marginalSpectrum_lt_one_iff_axis_parity τ hf).mpr ha m n (by omega) j
  have ht := norm_marginal_of_exceptionalComparison τ hf m n j hgap P hB hc d hd'
  have : Fact (ringChar (galoisExtension F d) ≠ 2) :=
    ⟨Basic.ringChar_ne_two_of_card_mod_four (normLift_card hf hd')⟩
  have he' : Fintype.card k = Fintype.card (galoisExtension F d) := by
    rw [ext_card hd', he]
  rw [combinationPowerTrace_extension τ hd', norm_mul, norm_pow, norm_pow, norm_neg, norm_one,
    one_pow, one_pow, one_mul, ← sqrt_card_pow, ← Nat.cast_pow, ← he] at ht
  rw [marginal_equiv τ τ he']
  exact ht.trans (div_le_div_of_nonneg_right hp (Real.sqrt_nonneg _))

end Paley.Arithmetic.MellinMultConv
