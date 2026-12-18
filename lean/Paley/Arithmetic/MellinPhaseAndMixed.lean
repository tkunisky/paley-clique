/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinMultConv
public import Paley.Arithmetic.LegendreSecondMoment
public import WeilConjectures.ZetaLinearAlgebra.FrobeniusModule.Exact
import all Paley.Arithmetic.MellinMultConv
import all Paley.Arithmetic.MellinRankBound
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.FourierGeometricIrred
import all Paley.Arithmetic.MellinModTwoEuler
import WeilConjectures.WeilSheaf.DirectImageRestriction

/-!
# Mellin convolution at the identity

The signed Legendre kernel is the Jacobi convolution square times the sign of
the complement. Inversion fixes this kernel and twists the Jacobi kernel.
These identities reduce the quadratic marginals to ordinary and signed Legendre
second moments.

For phase powers, twist on the punctured line and apply the additive Fourier
transform twice. The two twists can change the trace at zero. After inversion
these changes contribute a constant and a multiple of the quadratic character.
The parity of the phase sum and its first moments rule out punctual transforms.
The negative Gauss sum is a Frobenius eigenvalue, so all the corrections come
from direct sums of rescaled Frobenius modules.

At one this gives a single module in every degree. Comparing at extension degree
zero with `stalkEuler_phasePower` gives the dimension. This argument controls
the alternating trace and leaves concentration of the original complex open.

For the mixed marginal we allow a bounded discrepancy between the virtual
trace and a Frobenius subquotient of the middle degree. Its weight bound follows
from the raw product. The remaining hypothesis concerns its rank and the size
of the discarded terms.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

open AlgebraicGeometry

namespace Paley.Arithmetic.MellinMultConv

open QuadraticKummer LegendreSymPower MellinSheaf LegendreSecondMoment LegendreSheaf

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  (ι : PadicAlgCl 2 →+* ℂ)

local notation "q" => Fintype.card K
local notation "χ" => MulChar.ringHomComp (quadraticChar K) (Int.castRingHom ℂ)
local notation "N" => trace ι (Kernel.extend (legendreKernel K 2 ι))
local notation "J" => trace ι (Kernel.extend (jacobiKernel K 2 ι))
local notation "D" m:max n:max => ((m + 1 : ℝ) * (n + 1 : ℝ))
local notation "T" m:max n:max j:max => sumTrace ι (marginalTerms K ι m n j)

section Quadratic

/-- The twist at the complement automatically removes the singular parameter one. -/
theorem trace_legendreKernel (x : Kˣ) :
    N x = χ (1 - x.val) * cubic x.val / q := by
  by_cases hx : x.val = 1
  · rw [legendreKernel, show x = 1 from Units.ext hx, trace_fromParameter_one]
    simp
  rw [legendreKernel, trace_fromParameter _ _ _ x hx, WeilSheaf.traceFunction_constantTwist,
    pow_one, Units.val_neg, Units.val_pow_eq_pow_val, KatzMC.traceFunction_kummerTwist,
    quadraticKummerPullback, WeilSheaf.traceFunction_upperStar, complementMap_point,
    traceFunction_quadraticKummerSheaf_one, map_mul, map_mul, map_neg, map_pow, map_halfTwist,
    inv_pow, sqrt_sq, map_intCast, map_traceFunction_legendreSheaf]
  simp only [cubic, MulChar.ringHomComp_apply, eq_intCast, Units.val_mk0]
  ring

omit [Fact (ringChar K ≠ 2)] in
private lemma complement_inv (hq : q % 4 = 1) (x : Kˣ) :
    χ (1 - (x⁻¹).val) = χ (1 - x.val) * χ x.val := by
  rw [show 1 - (x⁻¹).val = (x.val - 1) * x.val⁻¹ by
    rw [sub_mul, mul_inv_cancel₀ x.ne_zero, one_mul, Units.val_inv_eq_inv_val],
    map_mul, chi_inv, chi_sub hq x.val]

omit [Fact (ringChar K ≠ 2)] in
private lemma chi_unit_sq (x : Kˣ) : χ x.val ^ 2 = 1 := by
  rw [← map_pow]
  simp [quadraticChar_sq_one' x.ne_zero]

omit [DecidableEq K] in
theorem trace_legendreKernel_inv (hq : q % 4 = 1) (x : Kˣ) : N x⁻¹ = N x := by
  classical
  rw [trace_legendreKernel, complement_inv hq, cubic_inv, trace_legendreKernel]
  linear_combination χ (1 - x.val) * cubic x.val / (q : ℂ) * chi_unit_sq x

omit [Fact (ringChar K ≠ 2)] in
private lemma sum_punctured (f : K → ℂ) :
    ∑ x : Kˣ, χ (1 - x.val) ^ 2 * f x.val =
      ∑ a ∈ Finset.univ.filter (fun a : K ↦ a ≠ 0 ∧ a ≠ 1), f a := by
  rw [Finset.sum_filter]
  refine Fintype.sum_of_injective Units.val Units.val_injective _ _ ?_ ?_
  · intro a ha
    have hz : a = 0 := by
      by_contra he
      exact ha ⟨Units.mk0 a he, rfl⟩
    simp [hz]
  intro x
  by_cases hx : x.val = 1
  · simp [hx]
  rw [ite_eq_left ⟨x.ne_zero, hx⟩, ← map_pow]
  simp [quadraticChar_sq_one' (sub_ne_zero.mpr (Ne.symm hx))]

theorem sum_sq_trace_legendreKernel :
    ∑ x : Kˣ, N x ^ 2 = ((q : ℂ) ^ 2 - 2 * q - 3) / (q : ℂ) ^ 2 := by
  simp only [trace_legendreKernel, div_pow, mul_pow, ← Finset.sum_div]
  rw [sum_punctured (fun a ↦ cubic a ^ 2)]
  have h := congrArg (Int.cast : ℤ → ℂ) (sum_sq_legendreTraceSum_punctured
    (Fact.out : ringChar K ≠ 2))
  push_cast [legendreTraceSum] at h
  simp only [cubic, MulChar.ringHomComp_apply, eq_intCast]
  rw [h]

omit [DecidableEq K] in
/-- The subtraction of the convolution unit contributes exactly minus one. -/
theorem sumTrace_marginalTerms_two (hq : q % 4 = 1) :
    (T 2 0 0) 1 = -(2 * (q : ℂ) + 3) / (q : ℂ) ^ 2 := by
  classical
  change ((1 : ℤ) : ℂ) * trace ι (multConv (legendreKernel K 2 ι)
    (multConv (legendreKernel K 2 ι) (unitComplex K 2))) 1 +
    (((-1 : ℤ) : ℂ) * trace ι (unitComplex K 2) 1 + 0) = _
  rw [trace_multConv, trace_multConv, trace_unitComplex, conv_delta]
  simp only [conv, one_mul, trace_legendreKernel_inv ι hq, ← sq, sum_sq_trace_legendreKernel,
    delta, ↓reduceIte, Int.cast_neg, Int.cast_one]
  field_simp
  ring

omit [DecidableEq K] in
theorem sumTrace_marginalTerms_two_right (hq : q % 4 = 1) :
    (T 0 2 0) 1 = -(2 * (q : ℂ) + 3) / (q : ℂ) ^ 2 := by
  rw [sumTrace_marginalTerms_swap ι hq, neg_zero, sumTrace_marginalTerms_two ι hq]

private lemma punctured_cube_sq (hq : q % 4 = 1) :
    ∑ a ∈ Finset.univ.filter (fun a : K ↦ a ≠ 0 ∧ a ≠ 1), χ a * cubic a ^ 2 =
      ∑ x : Kˣ, χ x.val * cubic x.val ^ 2 - 1 := by
  have he : cubic (1 : K) = -1 := by
    simpa using (cubic_complement hq 0).trans (cubic_zero hq)
  have hs : ∑ x : Kˣ, χ x.val * cubic x.val ^ 2 =
      ∑ a : K, χ a * cubic a ^ 2 := by
    refine Fintype.sum_of_injective Units.val Units.val_injective _ _ ?_ (fun _ ↦ rfl)
    intro a ha
    have hz : a = 0 := by
      by_contra h
      exact ha ⟨Units.mk0 a h, rfl⟩
    simp [hz, MulChar.map_zero]
  have hp : Finset.univ.filter (fun a : K ↦ a ≠ 0 ∧ a ≠ 1) =
      (Finset.univ.erase (0 : K)).erase 1 := by
    ext a
    simp [and_comm]
  rw [hs, hp, Finset.sum_erase_eq_sub (by simp), Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  simp [he, MulChar.map_zero]

omit [DecidableEq K] in
/-- The removed parameter contributes exactly the square of the singular cubic sum. -/
theorem sumTrace_marginalTerms_cross (hq : q % 4 = 1) :
    (T 1 1 0) 1 = trace ι (phasePower K ι 4) 1 - 1 / (q : ℂ) ^ 2 := by
  classical
  let A := legendreKernel K 2 ι
  change ((1 : ℤ) : ℂ) * trace ι (multConv A (multConv (quadTwist A) (unitComplex K 2))) 1 +
    0 = _
  rw [trace_multConv, trace_multConv, trace_unitComplex, conv_delta, Int.cast_one, one_mul,
    add_zero, trace_phasePower_one, show (4 : ℤ).natAbs = 4 from rfl, jacobiPower_four_one ι hq,
    ← weighted_square hq, ← sub_div, ← punctured_cube_sq hq, ← sum_punctured]
  rw [conv, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  unfold A
  rw [one_mul, trace_quadTwist, trace_legendreKernel_inv ι hq, Units.val_inv_eq_inv_val,
    chi_inv, trace_legendreKernel]
  ring

omit [DecidableEq K] in
theorem norm_sumTrace_marginalTerms_cross (hq : q % 4 = 1) :
    ‖(T 1 1 0) 1‖ ≤ 5 / Real.sqrt q := by
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [sumTrace_marginalTerms_cross ι hq]
  refine (norm_sub_le _ _).trans ((add_le_add
    (norm_phasePower_one_le_four ι hq 4 (by decide) (by decide)) le_rfl).trans ?_)
  rw [norm_div, norm_one, norm_pow, Complex.norm_natCast]
  have hs : Real.sqrt q ≤ (q : ℝ) ^ 2 :=
    (Real.sqrt_le_self_iff.mpr (Or.inr hq')).trans (by nlinarith)
  rw [show (4 : ℤ).natAbs = 4 from rfl, Nat.cast_ofNat]
  calc
    _ ≤ 4 / Real.sqrt q + 1 / Real.sqrt q := by
      gcongr
    _ = _ := by ring

omit [DecidableEq K] in
theorem norm_sumTrace_marginalTerms_two (hq : q % 4 = 1) :
    ‖(T 2 0 0) 1‖ ≤ 5 / Real.sqrt q := by
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [sumTrace_marginalTerms_two ι hq, norm_div, norm_neg, norm_pow, Complex.norm_natCast]
  apply (div_le_div_of_nonneg_right (norm_add_le _ _) (sq_nonneg _)).trans
  rw [norm_mul, Complex.norm_natCast, Complex.norm_ofNat, Complex.norm_ofNat]
  calc
    _ ≤ (5 * (q : ℝ)) / (q : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = 5 / (q : ℝ) := by field_simp
    _ ≤ _ := by
      gcongr
      exact Real.sqrt_le_self_iff.mpr (Or.inr hq')

end Quadratic

section Symmetry

omit [DecidableEq K] in
/-- Inverting all characters reverses the phase even at the deleted characters. -/
theorem sumTrace_marginalTerms_neg (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) :
    (T m n (-j)) 1 = (T m n j) 1 := by
  classical
  let := Fintype.ofFinite (MulChar K ℂ)
  apply mul_left_cancel₀
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card (MulChar K ℂ) : ℂ) ≠ 0)
  rw [← sum_mellinTransform, ← sum_mellinTransform]
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun η ↦ ?_
  have hc : MulChar.IsQuadratic χ := (quadraticChar_isQuadratic K).comp _
  have ht (μ : MulChar K ℂ) : twistedMellin ι μ⁻¹ = twistedMellin ι μ := by
    have h (ν : MulChar K ℂ) : twistedMellin ι ν = mellinSignedSum K hq ν :=
      (mellinSignedSum_eq_traceFunction ι hq ν).symm
    rw [h, h, mellinSignedSum_inv]
  have hj (μ : MulChar K ℂ) : jacobiPhase K hq μ⁻¹ = jacobiPhase K hq (μ * χ) := by
    rw [jacobiPhase, jacobiPhase, jacobi_inv_twist hq]
  have he : η⁻¹ * χ = (η * χ)⁻¹ := by rw [mul_inv, hc.inv]
  rw [Equiv.inv_apply, mellinTransform_marginalTerms, mellinTransform_marginalTerms,
    he, ht, ht, mellinTransform_phasePower ι η hq, mellinTransform_phasePower ι η⁻¹ hq,
    Int.natAbs_neg]
  rcases lt_trichotomy j 0 with hj' | rfl | hj'
  · rw [ite_eq_right (by omega : ¬ -j < 0), ite_eq_left hj', he, hj, mul_assoc η, ← sq,
      hc.sq_eq_one, mul_one]
  · simp
  · rw [ite_eq_left (by omega : -j < 0), ite_eq_right (not_lt.mpr hj'.le), hj]

omit [DecidableEq K] in
theorem sumTrace_marginalTerms_comm (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) :
    (T m n j) 1 = (T n m j) 1 := by
  rw [sumTrace_marginalTerms_swap ι hq, sumTrace_marginalTerms_neg ι hq]

/-- The first Legendre factor converts either sign of the phase to the same sum. -/
theorem sumTrace_marginalTerms_one_phase (hq : q % 4 = 1) (j : ℤ) :
    (T 1 0 j) 1 = ∑ x : Kˣ, N x * trace ι (phasePower K ι j) x := by
  classical
  change ((1 : ℤ) : ℂ) * trace ι (multConv (legendreKernel K 2 ι) (phasePower K ι j)) 1 +
    0 = _
  rw [trace_multConv, conv, Int.cast_one, one_mul, add_zero]
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun x ↦ ?_
  rw [Equiv.inv_apply, one_mul, trace_legendreKernel_inv ι hq]

omit [Fact (ringChar K ≠ 2)] in
private lemma cubic_sum_zero (hq : q % 4 = 1) : ∑ x : K, cubic x = 0 := by
  have hc : ∑ a : K, χ a = 0 := by
    simp only [MulChar.ringHomComp_apply, ← map_sum,
      quadraticChar_sum_zero (Basic.ringChar_ne_two_of_card_mod_four hq), map_zero]
  unfold cubic
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  simp only [map_mul, ← Finset.mul_sum]
  rw [show ∑ i : K, χ (t - i) = 0 from ((Equiv.subLeft t).sum_comp χ).trans hc, mul_zero]

omit [DecidableEq K] in
theorem sumTrace_marginalTerms_one_one (hq : q % 4 = 1) :
    (T 1 0 1) 1 = 2 / ((q : ℂ) * Real.sqrt q) := by
  classical
  have hp : Finset.univ.filter (fun a : K ↦ a ≠ 0 ∧ a ≠ 1) =
      (Finset.univ.erase (0 : K)).erase 1 := by
    ext a
    simp [and_comm]
  have hs : ∑ x : Kˣ, χ (1 - x.val) ^ 2 * cubic x.val = 2 := by
    rw [sum_punctured, hp, Finset.sum_erase_eq_sub (by simp),
      Finset.sum_erase_eq_sub (Finset.mem_univ _), cubic_sum_zero hq,
      show cubic (1 : K) = -1 by simpa using (cubic_complement hq 0).trans (cubic_zero hq),
      cubic_zero hq]
    norm_num
  rw [sumTrace_marginalTerms_one_phase ι hq, ← hs, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [trace_legendreKernel, trace_phasePower, ite_eq_right (by decide : ¬ (1 : ℤ) < 0),
    show (1 : ℤ).natAbs = 1 from rfl, jacobiPower_one, trace_jacobiKernel]
  ring

omit [DecidableEq K] in
theorem sumTrace_marginalTerms_one_two (hq : q % 4 = 1) :
    (T 1 0 2) 1 = (T 1 1 0) 1 := by
  classical
  rw [sumTrace_marginalTerms_one_phase ι hq, sumTrace_marginalTerms_cross ι hq,
    trace_phasePower_one, show (4 : ℤ).natAbs = 4 from rfl, jacobiPower_four_one ι hq,
    ← weighted_square hq, ← sub_div, ← punctured_cube_sq hq, Finset.sum_div, Finset.sum_filter]
  refine Fintype.sum_of_injective (fun x : Kˣ ↦ 1 - x.val)
    ((Equiv.subLeft (1 : K)).injective.comp Units.val_injective) _ _ ?_ ?_
  · intro a ha
    have he : a = 1 := by
      by_contra h
      exact ha ⟨Units.mk0 (1 - a) (sub_ne_zero.mpr (Ne.symm h)), sub_sub_cancel _ _⟩
    simp [he]
  intro x
  rw [trace_legendreKernel]
  by_cases hx : x.val = 1
  · simp [hx, MulChar.map_zero]
  rw [ite_eq_left ⟨sub_ne_zero.mpr (Ne.symm hx), by simp⟩,
    cubic_complement hq, trace_phasePower, ite_eq_right (by decide : ¬ (2 : ℤ) < 0),
    show (2 : ℤ).natAbs = 2 from rfl, jacobiPower_two ι hq]
  change _ * (1 * ((q : ℂ)⁻¹ * cubic x.val)) = _
  ring

end Symmetry

section Geometry

local notation "E" => PadicAlgCl 2

/-- The top monomial in the two Chebyshev expansions, before Clebsch–Gordan splitting. -/
def rawProduct (K : Type) [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
    (ι : E →+* ℂ) (m n : ℕ) (j : ℤ) : WeilComplex K 2 (gmScheme K) :=
  let A := legendreKernel K 2 ι
  iteratedMultConv (List.replicate m A)
    (iteratedMultConv (List.replicate n (quadTwist A)) (phasePower K ι j))

theorem mellinTransform_rawProduct (m n : ℕ) (j : ℤ) (η : MulChar K ℂ) :
    mellinTransform (trace ι (rawProduct K ι m n j)) η =
      twistedMellin ι η ^ m * (twistedMellin ι (η * χ) ^ n *
        mellinTransform (trace ι (phasePower K ι j)) η) := by
  simp only [rawProduct, mellinTransform_iterated_multConv, List.map_replicate,
    List.prod_replicate, mellinTransform_legendreKernel, mellinTransform_twistedLegendreKernel]

omit [DecidableEq K] in
private lemma mixed_replicate {A : Kernel K 2} {B : WeilComplex K 2 (gmScheme K)}
    (ha : A.sheaf.IsPunctuallyPureOfWeight ι (-1)) {w : ℝ} (hb : B.IsMixedOfWeightsAtMost ι w)
    (m : ℕ) : (iteratedMultConv (List.replicate m A) B).IsMixedOfWeightsAtMost ι (w - m) := by
  induction m with
  | zero => simpa [iteratedMultConv] using hb
  | succ m ih =>
    rw [List.replicate_succ, Nat.cast_succ, show w - (m + 1 : ℝ) = -1 + (w - m) by ring]
    exact hasWeightsAtMost_multConv _ _ ha.isMixedOfWeightsAtMost ih

omit [DecidableEq K] in
theorem mixed_rawProduct (m n : ℕ) (j : ℤ) :
    (rawProduct K ι m n j).IsMixedOfWeightsAtMost ι (-((m + n + j.natAbs : ℕ) : ℝ)) := by
  have ha := isPure_legendreKernel (K := K) ι
  have hb := KatzMC.isPunctuallyPureOfWeight_kummerTwist (legendreKernel K 2 ι).inc ha
  rw [show -((m + n + j.natAbs : ℕ) : ℝ) = -(j.natAbs : ℝ) - n - m by push_cast; ring]
  exact mixed_replicate ι ha
    (mixed_replicate ι (A := quadTwist (legendreKernel K 2 ι)) hb (mixed_phasePower ι j) n) m

/-- The relevant Frobenius module, without requiring the other degrees to vanish. -/
def rawMiddle (K : Type) [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
    (ι : E →+* ℂ) (m n : ℕ) (j : ℤ) : FrobeniusModule.{1} E :=
  stalkOne (rawProduct K ι m n j) (↑(m + n + j.natAbs : ℕ) - 1)

omit [DecidableEq K] in
theorem weights_rawMiddle (m n : ℕ) (j : ℤ) :
    (rawMiddle K ι m n j).HasWeightsAtMost ι q (-1) := by
  let i : ℤ := ↑(m + n + j.natAbs : ℕ) - 1
  have h := (mixed_rawProduct (K := K) ι m n j i).hasWeightsAtMost
    (WeilSheaf.finitePointOfFieldPoint (gmBasePoint K 1))
  rw [Scheme.Hom.residueCard, degree_one, pow_one, Nat.card_eq_fintype_card] at h
  apply h.mono Fintype.card_pos
  dsimp only [i]
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_one]
  linarith

/-- A Frobenius-stable subquotient suffices. No equivariant splitting is needed. -/
structure MiddlePiece (V : FrobeniusModule.{1} E) where
  sub : FrobeniusModule.{1} E
  piece : FrobeniusModule.{1} E
  inc : sub.carrier →ₗ[E] V.carrier
  proj : sub.carrier →ₗ[E] piece.carrier
  inc_comm : ∀ x, inc (sub.frobenius x) = V.frobenius (inc x)
  proj_comm : ∀ x, proj (sub.frobenius x) = piece.frobenius (proj x)
  inj : Function.Injective inc
  surj : Function.Surjective proj

omit [DecidableEq K] in
theorem MiddlePiece.weights {m n : ℕ} {j : ℤ} (P : MiddlePiece (rawMiddle K ι m n j)) :
    P.piece.HasWeightsAtMost ι q (-1) :=
  (weights_rawMiddle ι m n j).of_subquotient P.inc P.inc_comm P.inj P.proj P.proj_comm P.surj

omit [DecidableEq K] [Fact (ringChar K ≠ 2)] in
theorem RealizesAtOne.bound {f : Kˣ → ℂ} {d : ℕ} (h : RealizesAtOne ι f d) :
    ‖f 1‖ ≤ (d : ℝ) / Real.sqrt q := by
  obtain ⟨M, hw, hr, he⟩ := h
  have ht := hw.norm_map_trace_frobeniusEnd_pow_le 1
  rw [pow_one, pow_one, neg_div, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
    ← div_eq_mul_inv] at ht
  rw [he]
  exact ht.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hr) (Real.sqrt_nonneg _))

/-- The discrepancy can include several punctual or lower-weight contributions.
The unit scalar accounts for shifts and the normalization of the middle term. -/
structure MiddleWithError (K : Type) [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
    (ι : E →+* ℂ) (C : ℝ) (m n : ℕ) (j : ℤ) where
  middle : MiddlePiece (rawMiddle K ι m n j)
  rank : Module.finrank E middle.piece.carrier ≤ rankBound m n j
  sign : ℂ
  unit : ‖sign‖ = 1
  error : ‖sumTrace ι (marginalTerms K ι m n j) 1 -
    sign * ι (LinearMap.trace E _ middle.piece.frobeniusEnd)‖ ≤
      C * D m n / Real.sqrt (Fintype.card K)

omit [DecidableEq K] in
theorem MiddleWithError.bound {C : ℝ} {m n : ℕ} {j : ℤ} (H : MiddleWithError K ι C m n j) :
    ‖(T m n j) 1‖ ≤ ((rankBound m n j : ℝ) + C * D m n) / Real.sqrt q := by
  let z := H.sign * ι (LinearMap.trace E _ H.middle.piece.frobeniusEnd)
  have h : RealizesAtOne ι (fun _ : Kˣ ↦ z) (rankBound m n j) :=
    ⟨_, H.middle.weights ι, H.rank, by simp only [z, norm_mul, H.unit, one_mul]⟩
  rw [add_div, add_comm]
  exact (norm_le_norm_sub_add _ z).trans (add_le_add H.error (h.bound ι))

/-- A discrepancy of size at most $D\sqrt q$ per deleted character costs at
most $5D/\sqrt q$ at one. The extra factor covers $q/(q-1)$. -/
theorem norm_exceptional_le (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) (f : Kˣ → ℂ)
    (he : ∀ η : MulChar K ℂ, η ^ 4 ≠ 1 →
      mellinTransform (T m n j) η = mellinTransform f η)
    (hb : ∀ η : MulChar K ℂ, η ^ 4 = 1 →
      ‖mellinTransform (T m n j) η - mellinTransform f η‖ ≤ D m n * Real.sqrt q) :
    ‖(T m n j) 1 - f 1‖ ≤ 5 * D m n / Real.sqrt q := by
  classical
  let := Fintype.ofFinite (MulChar K ℂ)
  let bad := Finset.univ.filter (fun η : MulChar K ℂ ↦ η ^ 4 = 1)
  have : IsCyclic (MulChar K ℂ) := (MulChar.mulEquiv_units K ℂ).some.isCyclic.mpr inferInstance
  have hc : (bad.card : ℝ) ≤ 4 := by
    exact_mod_cast (show bad.card ≤ 4 from IsCyclic.card_pow_eq_one_le (by decide))
  let δ := fun η ↦ mellinTransform (T m n j) η - mellinTransform f η
  have hs : (Fintype.card (MulChar K ℂ) : ℂ) * ((T m n j) 1 - f 1) = ∑ η ∈ bad, δ η := by
    rw [mul_sub, ← sum_mellinTransform, ← sum_mellinTransform, ← Finset.sum_sub_distrib]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun η h h' ↦ ?_
    exact sub_eq_zero.mpr (he η fun hη ↦ h' (Finset.mem_filter.mpr ⟨h, hη⟩))
  have hn : (Fintype.card (MulChar K ℂ) : ℝ) = q - 1 := by
    rw [Fintype.card_congr (MulChar.mulEquiv_units K ℂ).some.toEquiv, Fintype.card_units,
      Nat.cast_sub Fintype.one_lt_card.le, Nat.cast_one]
  apply (mul_le_mul_iff_right₀
    (by positivity : (0 : ℝ) < Fintype.card (MulChar K ℂ))).mp
  rw [← Complex.norm_natCast, ← norm_mul, hs, Complex.norm_natCast, hn]
  refine (norm_sum_le _ _).trans ?_
  have ht : ∑ η ∈ bad, ‖δ η‖ ≤ bad.card * (D m n * Real.sqrt q) := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum
      (fun η (h : η ∈ bad) ↦ hb η (Finset.mem_filter.mp h).2)
  refine ht.trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_assoc, mul_assoc,
    Real.mul_self_sqrt (by positivity)]
  have h5 : (5 : ℝ) ≤ q := by exact_mod_cast Basic.card_ge_five_of_card_mod_four hq
  nlinarith only [mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ D m n)]

omit [DecidableEq K] [Fact (ringChar K ≠ 2)] in
/-- A term of weight at most minus two admits a further factor of square root
of the field size in its rank budget. -/
theorem norm_lower_weight_le {C : ℝ} (m n : ℕ) (L : FrobeniusModule.{1} E)
    (hw : L.HasWeightsAtMost ι q (-2))
    (hr : (Module.finrank E L.carrier : ℝ) ≤ C * D m n * Real.sqrt q) :
    ‖ι (LinearMap.trace E _ L.frobeniusEnd)‖ ≤ C * D m n / Real.sqrt q := by
  have h := hw.norm_map_trace_frobeniusEnd_pow_le 1
  rw [pow_one, pow_one, show (-2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one,
    ← div_eq_mul_inv] at h
  refine h.trans ((div_le_div_of_nonneg_right hr (by positivity)).trans_eq ?_)
  rw [div_eq_div_iff (by positivity) (by positivity), mul_assoc, Real.mul_self_sqrt (by positivity)]

/-- It suffices to identify the transform off the four exceptional characters
and account for the lower-weight part at one. -/
def MiddleWithError.of_exceptional {C : ℝ} {m n : ℕ} {j : ℤ} (hq : q % 4 = 1)
    (P : MiddlePiece (rawMiddle K ι m n j))
    (hr : Module.finrank E P.piece.carrier ≤ rankBound m n j)
    (s : ℂ) (hs : ‖s‖ = 1) (f : Kˣ → ℂ)
    (he : ∀ η : MulChar K ℂ, η ^ 4 ≠ 1 →
      mellinTransform (T m n j) η = mellinTransform f η)
    (hb : ∀ η : MulChar K ℂ, η ^ 4 = 1 →
      ‖mellinTransform (T m n j) η - mellinTransform f η‖ ≤ D m n * Real.sqrt q)
    (hf : ‖f 1 - s * ι (LinearMap.trace E _ P.piece.frobeniusEnd)‖ ≤ C * D m n / Real.sqrt q) :
    MiddleWithError K ι (5 + C) m n j where
  middle := P
  rank := hr
  sign := s
  unit := hs
  error := by
    rw [add_mul, add_div]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (f 1) _).trans
      (add_le_add (norm_exceptional_le ι hq m n j f he hb) hf)

end Geometry

section Bounds

theorem rankBound_comm (m n : ℕ) (j : ℤ) : rankBound m n j = rankBound n m j := by
  unfold rankBound
  ring

theorem rankBound_le (m n : ℕ) (j : ℤ) :
    (rankBound m n j : ℝ) ≤ D m n *
      (|(j : ℝ)| + (m * (m + 2 : ℝ) + n * (n + 2 : ℝ)) / 3) := by
  apply clebschGordan_rank_bound (fun a b i ↦ (rankBound a b i : ℝ))
  · intro i
    rw [rankBound_phase, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  · intro i
    rw [rankBound_firstRight]
    push_cast
    exact le_rfl
  · intro a i
    have he := congrArg (Nat.cast : ℕ → ℝ) (rankBound_stepRight a i)
    push_cast at he
    linarith only [he]
  · intro b i
    rw [rankBound_firstLeft]
    push_cast
    exact le_rfl
  intro a b i
  have he := congrArg (Nat.cast : ℕ → ℝ) (rankBound_stepLeft a b i)
  push_cast at he
  linarith only [he]

omit [DecidableEq K] in
theorem realizesAtOne_marginalTerms_of_bound (m n : ℕ) (j : ℤ)
    (h : ‖(T m n j) 1‖ ≤ (rankBound m n j : ℝ) / Real.sqrt q) :
    RealizesAtOne ι (T m n j) (rankBound m n j) := by
  let a := ((marginalTerms K ι m n j).map fun d ↦ (d.1 : PadicAlgCl 2) *
    d.2.traceFunction 1 (gmBasePoint K 1)).sum
  refine realizesAtOne_of_bound ι (a := a) ?_ h
  simp [a, map_list_sum, sumTrace, trace, Function.comp_def]

omit [DecidableEq K] [Fact (ringChar K ≠ 2)] in
private lemma transfer {f g : Kˣ → ℂ} {d e : ℕ} (ht : f 1 = g 1) (hd : d = e)
    (h : RealizesAtOne ι g e) : RealizesAtOne ι f d := by
  obtain ⟨M, hw, hr, he⟩ := h
  exact ⟨M, hw, hd.symm ▸ hr, by rw [ht, he]⟩

omit [DecidableEq K] in
private theorem first_phase_small (hq : q % 4 = 1) (j : ℤ) (hj : 0 ≤ j) (hd : j ≤ 2) :
    RealizesAtOne ι (T 1 0 j) (rankBound 1 0 j) := by
  apply realizesAtOne_marginalTerms_of_bound
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · rw [sumTrace_marginalTerms_first, norm_zero]
    positivity
  · rw [sumTrace_marginalTerms_one_one ι hq, norm_div, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_natCast,
      Complex.norm_ofNat, ← div_div]
    exact div_le_div_of_nonneg_right ((div_le_self (by norm_num)
      (by exact_mod_cast Fintype.card_pos (α := K))).trans
      (by norm_num [rankBound])) (Real.sqrt_nonneg _)
  rw [sumTrace_marginalTerms_one_two ι hq]
  exact (norm_sumTrace_marginalTerms_cross ι hq).trans
    (div_le_div_of_nonneg_right (by norm_num [rankBound]) (Real.sqrt_nonneg _))

omit [DecidableEq K] in
/-- Unconditional mixed cases with one Legendre factor and phase up to two. -/
theorem realizesAtOne_first_phase (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    (h : m + n = 1) (hj : j.natAbs ≤ 2) :
    RealizesAtOne ι (T m n j) (rankBound m n j) := by
  have ha : RealizesAtOne ι (T 1 0 j) (rankBound 1 0 j) := by
    rcases le_total 0 j with h' | h'
    · exact first_phase_small ι hq j h' (by omega)
    exact transfer ι (sumTrace_marginalTerms_neg ι hq 1 0 j).symm
      (by simp [rankBound]) (first_phase_small ι hq (-j) (by omega) (by omega))
  rcases (by omega : m = 1 ∧ n = 0 ∨ m = 0 ∧ n = 1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ha
  exact transfer ι (sumTrace_marginalTerms_comm ι hq 0 1 j) (rankBound_comm 0 1 j) ha

omit [DecidableEq K] in
/-- All three second moments meet the original rank budget. -/
theorem realizesAtOne_second (hq : q % 4 = 1) (m n : ℕ) (h : m + n = 2) :
    RealizesAtOne ι (T m n 0) (rankBound m n 0) := by
  apply realizesAtOne_marginalTerms_of_bound
  have hb : ‖(T m n 0) 1‖ ≤ 5 / Real.sqrt q := by
    rcases (by omega : m = 2 ∧ n = 0 ∨ m = 0 ∧ n = 2 ∨ m = 1 ∧ n = 1) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact norm_sumTrace_marginalTerms_two ι hq
    · rw [sumTrace_marginalTerms_comm ι hq]
      exact norm_sumTrace_marginalTerms_two ι hq
    exact norm_sumTrace_marginalTerms_cross ι hq
  refine hb.trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have he : rankBound m n 0 = 8 := by
    rcases (by omega : m = 2 ∧ n = 0 ∨ m = 0 ∧ n = 2 ∨ m = 1 ∧ n = 1) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  norm_num [he]

end Bounds

section TwistProjection

omit [Fintype K] [DecidableEq K]
variable [Finite K]

open CategoryTheory Limits WeilSheaf

local notation "E" => PadicAlgCl 2

variable {X Y : Scheme} [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
  [LocallyOfFiniteType (X ↘ Spec (.of K))] [LocallyOfFiniteType (Y ↘ Spec (.of K))]
  (f : X ⟶ Y) [f.IsOver (Spec (.of K))] (L : WeilSheaf K 2 Y) (hl : L.IsLisse)

private def tensorForget :
    L.tensorLeft hl ⋙ (WeilSheaf.objectProperty K 2 Y).ι ≅
      (WeilSheaf.objectProperty K 2 Y).ι ⋙ ProEtaleWeilSheaf.ihomFunctor K 2 Y (L.dual hl).obj :=
  ObjectProperty.liftCompιIso _ _ _

private def pullTensor :
    L.tensorLeft hl ⋙ upperStar f ≅ upperStar f ⋙
      ((upperStar f).obj L).tensorLeft (hl.upperStar f) :=
  ((WeilSheaf.objectProperty K 2 X).fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (upperStarCompιIso f) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (tensorForget L hl) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (ProEtaleWeilSheaf.ihomFunctorDualCompUpperStarIso f L hl) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (upperStarCompιIso f).symm _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (tensorForget _ (hl.upperStar f)).symm ≪≫
      (Functor.associator _ _ _).symm)

variable [IsOpenImmersion f] [QuasiCompact f]

private def pushTensor (e : L.tensorObj L hl ≅ adicConstant K 2 Y) :
    lowerStar f ⋙ L.tensorLeft hl ≅
      ((upperStar f).obj L).tensorLeft (hl.upperStar f) ⋙ lowerStar f := by
  let M := (upperStar f).obj L
  let b : M.tensorObj M (hl.upperStar f) ≅ adicConstant K 2 X :=
    (upperStarTensorObjIso f L L hl).symm ≪≫ (upperStar f).mapIso e ≪≫ upperStarAdicConstantIso f
  let u := upperStarLowerStarAdjunction (k₀ := K) (l := 2) f
  exact conjugateIsoEquiv ((KatzMC.tensorLeftEquivalence hl e).toAdjunction.comp u)
    (u.comp (KatzMC.tensorLeftEquivalence (hl.upperStar f) b).toAdjunction)
    (pullTensor f L hl).symm

end TwistProjection

section TwistTrace

omit [Fintype K] [DecidableEq K]
variable [Finite K]

open CategoryTheory Limits WeilSheaf KatzMC FiniteField ProEtale

local notation "E" => PadicAlgCl 2
local notation "Ext" n:max => galoisExtension K n

private lemma restrict_trace {X Y U V : Scheme} [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
    [U.Over (Spec (.of K))] [V.Over (Spec (.of K))]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    [LocallyOfFiniteType (U ↘ Spec (.of K))]
    {j : U ⟶ X} {i : Y ⟶ X} {g : V ⟶ Y} {h : V ⟶ U}
    [IsOpenImmersion j] [QuasiCompact j] [j.IsOver (Spec (.of K))]
    [IsOpenImmersion i] [QuasiCompact i] [i.IsOver (Spec (.of K))]
    [IsOpenImmersion g] [QuasiCompact g] [g.IsOver (Spec (.of K))]
    [IsOpenImmersion h] [QuasiCompact h] [h.IsOver (Spec (.of K))]
    (hp : IsPullback g h i j) (F : WeilSheaf K 2 U)
    (n : ℕ) (y : (Y ↘ Spec (.of K)).fieldPoints (Ext n)) :
    ((directImage j).obj F).traceFunction n (i.mapFieldPoints _ y) =
      ((directImage g).obj ((upperStar h).obj F)).traceFunction n y := by
  let z := finitePointOfFieldPoint y
  let x := finitePointOfFieldPoint (i.mapFieldPoints _ y)
  have he : i.base z.val = x.val := rfl
  obtain ⟨a⟩ := nonempty_equiv_stalk_directImage_of_isPullback hp F z x he
  have hd : (Y ↘ Spec (.of K)).degreeOver z.val = (X ↘ Spec (.of K)).degreeOver x.val := by
    rw [← he, ← Scheme.Hom.degreeOver_comp_of_isIso i (X ↘ Spec (.of K)) z.val, comp_over i]
  rw [traceFunction_eq_trace_frobeniusEnd_stalk_pow _ _ _ x rfl,
    traceFunction_eq_trace_frobeniusEnd_stalk_pow _ _ _ z rfl, hd, a.trace_frobeniusEnd_pow]

private lemma twist_on_open {X U : Scheme} [X.Over (Spec (.of K))] [U.Over (Spec (.of K))]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] [LocallyOfFiniteType (U ↘ Spec (.of K))]
    (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j] [j.IsOver (Spec (.of K))]
    (L : WeilSheaf K 2 X) (hl : L.IsLisse) (e : L.tensorObj L hl ≅ adicConstant K 2 X)
    (F : WeilSheaf K 2 U) (n : ℕ) (y : (X ↘ Spec (.of K)).fieldPoints (Ext n)) :
    ((directImage j).obj (((upperStar j).obj L).tensorObj F (hl.upperStar j))).traceFunction n y =
      L.traceFunction n y * ((directImage j).obj F).traceFunction n y := by
  have a : L.tensorObj ((directImage j).obj F) hl ≅
      (directImage j).obj (((upperStar j).obj L).tensorObj F (hl.upperStar j)) :=
    (pushTensor j L hl e).app F
  rw [traceFunction_eq_of_iso a.symm, traceFunction_tensorObj, mul_comm]

private lemma restrict_composite {X Y U : Scheme} [X.Over (Spec (.of K))]
    [Y.Over (Spec (.of K))] [U.Over (Spec (.of K))]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    [LocallyOfFiniteType (U ↘ Spec (.of K))]
    {j : U ⟶ X} {i : Y ⟶ X} {f : U ⟶ Y}
    [IsOpenImmersion j] [QuasiCompact j] [j.IsOver (Spec (.of K))]
    [IsOpenImmersion i] [QuasiCompact i] [i.IsOver (Spec (.of K))]
    [IsOpenImmersion f] [QuasiCompact f] [f.IsOver (Spec (.of K))]
    (he : f ≫ i = j) (F : WeilSheaf K 2 U) (n : ℕ)
    (y : (Y ↘ Spec (.of K)).fieldPoints (Ext n)) :
    ((directImage j).obj F).traceFunction n (i.mapFieldPoints _ y) =
      ((directImage f).obj F).traceFunction n y := by
  have ht : IsPullback f (𝟙 _) i j := by
    apply IsOpenImmersion.isPullback
    · rw [Category.id_comp, he]
    rw [← he]
    ext x
    exact ⟨fun _ ↦ ⟨x, rfl⟩, fun _ ↦ ⟨f x, rfl⟩⟩
  exact (restrict_trace ht F n y).trans
    (traceFunction_eq_of_iso ((directImage f).mapIso ((upperStarIdIso _).app F)) n y)

private def twistedOpen (P : LisseOnDenseOpen K 2)
    {V : Scheme} [V.Over (Spec (.of K))] (j : V ⟶ P.U) [IsOpenImmersion j]
    [QuasiCompact j] [IsDominant j] [j.IsOver (Spec (.of K))]
    (f : V ⟶ gmScheme K) [f.IsOver (Spec (.of K))] : LisseOnDenseOpen K 2 :=
  { U := V
    j := j ≫ P.j
    sheaf := KatzMC.kummerTwist f ((upperStar j).obj P.sheaf)
    lisse := isLisse_kummerTwist f (P.lisse.upperStar j) }

private lemma pull_twist (P : LisseOnDenseOpen K 2)
    {V : Scheme} [V.Over (Spec (.of K))]
    (j : V ⟶ P.U) [IsOpenImmersion j] [QuasiCompact j] [IsDominant j]
    [j.IsOver (Spec (.of K))]
    (f : V ⟶ gmScheme K) [f.IsOver (Spec (.of K))]
    (h : IsPullback f j (gmOpen K).ι P.j)
    (n : ℕ) (y : (gmScheme K ↘ Spec (.of K)).fieldPoints (Ext n)) :
    (twistedOpen P j f).directImage.traceFunction n
        ((gmOpen K).ι.mapFieldPoints _ y) =
      (quadraticKummerSheaf K 2).traceFunction n y *
        P.directImage.traceFunction n ((gmOpen K).ι.mapFieldPoints _ y) := by
  have : LocallyOfFiniteType (V ↘ Spec (.of K)) := by
    rw [← comp_over j (Spec (.of K))]
    infer_instance
  have : IsOpenImmersion f := h.isOpenImmersion_fst
  have : QuasiCompact f := MorphismProperty.of_isPullback (P := @QuasiCompact) h.flip
    inferInstance
  have : LocallyOfFiniteType (gmScheme K ↘ Spec (.of K)) := (gmOpen K).locallyOfFiniteType
  obtain ⟨e⟩ := nonempty_iso_tensorSquare_quadraticKummerSheaf K 2
  let A := (upperStar j).obj P.sheaf
  let B := KatzMC.kummerTwist f A
  exact (restrict_composite h.w B n y).trans
    ((twist_on_open f _ (isLisse_quadraticKummerSheaf K 2) e A n y).trans
      (congrArg (_ * ·) (restrict_trace h P.sheaf n y).symm))

private lemma twist_aux (P : LisseOnDenseOpen K 2) {w : ℝ}
    (hg : P.sheaf.IsGeometricallyIrreducible) (hw : P.sheaf.IsPunctuallyPureOfWeight ι w)
    {V : Scheme} [V.Over (Spec (.of K))]
    (j : V ⟶ P.U) [IsOpenImmersion j] [QuasiCompact j] [IsDominant j]
    [j.IsOver (Spec (.of K))]
    (f : V ⟶ gmScheme K) [f.IsOver (Spec (.of K))]
    (h : IsPullback f j (gmOpen K).ι P.j) :
    ∃ B : LisseOnDenseOpen K 2, B.sheaf.IsGeometricallyIrreducible ∧
      B.sheaf.IsPunctuallyPureOfWeight ι w ∧
      ∀ n (y : (gmScheme K ↘ Spec (.of K)).fieldPoints (Ext n)),
        B.directImage.traceFunction n ((gmOpen K).ι.mapFieldPoints _ y) =
          (quadraticKummerSheaf K 2).traceFunction n y *
            P.directImage.traceFunction n ((gmOpen K).ι.mapFieldPoints _ y) := by
  have : LocallyOfFiniteType (V ↘ Spec (.of K)) := by
    rw [← comp_over j (Spec (.of K))]
    infer_instance
  have hs : Smooth (P.U ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  have : Smooth (P.U ↘ Spec (.of K)).geometricFiberToAlgebraicClosure :=
    inferInstanceAs (Smooth (Limits.pullback.snd (P.U ↘ Spec (.of K))
      (Scheme.specAlgebraicClosure K).hom))
  have := IsRegular.of_smooth (P.U ↘ Spec (.of K)).geometricFiberToAlgebraicClosure
  refine ⟨twistedOpen P j f, ?_, isPunctuallyPureOfWeight_kummerTwist f (hw.upperStar j),
    pull_twist P j f h⟩
  exact NecklaceMC.isGeometricallyIrreducible_kummerTwist f
    (IsIrreducibleAdicLocalSystem.adicUpperStar
      (Scheme.Hom.geometricFiberMap j (comp_over j (Spec (.of K))))
      (Scheme.Hom.dense_range_geometricFiberMap j j.denseRange) hg)

/-- Twisting changes the middle extension trace by the quadratic character at
every nonzero point, including singularities of the old sheaf. -/
theorem exists_twist_nonzero (P : LisseOnDenseOpen K 2) {w : ℝ}
    (hg : P.sheaf.IsGeometricallyIrreducible) (hw : P.sheaf.IsPunctuallyPureOfWeight ι w) :
    ∃ B : LisseOnDenseOpen K 2, B.sheaf.IsGeometricallyIrreducible ∧
      B.sheaf.IsPunctuallyPureOfWeight ι w ∧
      ∀ n, n ≠ 0 → ∀ [Fintype (Ext n)] [DecidableEq (Ext n)] (t : (Ext n)ˣ),
        B.directImage.affineLineTraceFunction n t.val =
          (quadraticChar (Ext n) t.val : E) * P.directImage.affineLineTraceFunction n t.val := by
  let f : (puncturedOpen P).toScheme ⟶ gmScheme K := puncturedCoordinate P
  have he : f ≫ (gmOpen K).ι = (puncturedOpen P).ι ≫ P.j := puncturedCoordinate_ι P
  have : f.IsOver (Spec (.of K)) := by
    constructor
    change f ≫ (gmOpen K).ι ≫ _ = _
    rw [← Category.assoc, he, Category.assoc, comp_over]
    rfl
  have hf : IsPullback f (puncturedOpen P).ι (gmOpen K).ι P.j :=
    IsOpenImmersion.isPullback _ _ _ _ he.symm (by simp [puncturedOpen])
  have := isDominant_puncturedOpen P
  obtain ⟨B, hi, hp, e⟩ := twist_aux ι P hg hw (puncturedOpen P).ι f hf
  refine ⟨B, hi, hp, ?_⟩
  intro n hn _ _ t
  let i := (gmOpen K).ι
  let y := gmPoint K n t
  have hy : (AffineSpace.fieldPointsEquiv K (Ext n)).symm t.val =
      i.mapFieldPoints _ y := by
    apply (Equiv.symm_apply_eq _).mpr
    exact (congrArg Units.val ((gmPointsEquiv K (Ext n)).apply_symm_apply t)).symm
  rw [affineLineTraceFunction, affineLineTraceFunction, hy,
    ← traceFunction_quadraticKummerSheaf K 2 hn t]
  exact e n y

end TwistTrace

section Parity

omit [Fact (ringChar K ≠ 2)] in
/-- Every phase sum distinguishes the identity modulo two. -/
theorem phaseSum_parity (hq : q % 4 = 1) (d : ℕ) (z : Kˣ) :
    (phaseSum (quadraticChar K) d z : ZMod 2) = (d : ZMod 2) + if z = 1 then 0 else 1 := by
  have hc (x : Kˣ) : (quadraticChar K (1 - x.val) : ZMod 2) =
      1 - if x = 1 then 1 else 0 := by
    by_cases h : x = 1
    · simp [h]
    rw [ite_eq_right h, sub_zero]
    rcases quadraticChar_dichotomy (sub_ne_zero.mpr
      (show (1 : K) ≠ x.val from fun e ↦ h (Units.ext e.symm))) with h' | h' <;>
      rw [h'] <;> decide
  induction d generalizing z with
  | zero =>
    rw [phaseSum_zero, hc, Nat.cast_zero, zero_add]
    split <;> simp
  | succ d ih =>
    rw [phaseSum_succ _ (quadraticChar_isQuadratic K), Int.cast_sum]
    have hf (x : Kˣ) : (if z * x⁻¹ = 1 then (0 : ZMod 2) else 1) =
        1 - if z = x then 1 else 0 := by
      simp only [mul_inv_eq_one]
      split <;> simp
    have he : (Fintype.card Kˣ : ZMod 2) = 0 := by
      rw [Fintype.card_units, ZMod.natCast_eq_zero_iff]
      omega
    simp only [Int.cast_mul, ih, hc, hf, sub_mul, one_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, he, zero_mul, ite_mul, one_mul]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Nat.cast_succ]
    generalize (d : ZMod 2) = b
    split <;> revert b <;> decide

omit [Fact (ringChar K ≠ 2)] in
theorem phaseSum_inv (hq : q % 4 = 1) (d : ℕ) (z : Kˣ) :
    phaseSum (quadraticChar K) d z⁻¹ = quadraticChar K z.val * phaseSum (quadraticChar K) d z := by
  have hc (x : Kˣ) : quadraticChar K (1 - (x⁻¹).val) =
      quadraticChar K (1 - x.val) * quadraticChar K x.val := by
    exact_mod_cast (show (quadraticChar K (1 - (x⁻¹).val) : ℂ) =
        (quadraticChar K (1 - x.val) : ℂ) * quadraticChar K x.val from complement_inv hq x)
  induction d generalizing z with
  | zero => rw [phaseSum_zero, phaseSum_zero, hc, mul_comm]
  | succ d ih =>
    rw [phaseSum_succ _ (quadraticChar_isQuadratic K), phaseSum_succ _
      (quadraticChar_isQuadratic K), Finset.mul_sum]
    symm
    refine Fintype.sum_equiv (Equiv.inv _) _ _ fun x ↦ ?_
    rw [Equiv.inv_apply, hc, ← mul_inv, ih, Units.val_mul, map_mul (quadraticChar K) z.val]
    have he : quadraticChar K x.val * quadraticChar K (x⁻¹).val = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    linear_combination -quadraticChar K z.val * quadraticChar K (1 - x.val) *
      phaseSum (quadraticChar K) d (z * x⁻¹) * he

end Parity

section PhaseMoments

omit [Fact (ringChar K ≠ 2)] in
private lemma reflected_sum (f : K → K) (hf : f 0 = 0) :
    ∑ x : Kˣ, f x.val * (quadraticChar K (1 - x.val) : K) =
      ∑ y : K, f (1 - y) * (quadraticChar K y : K) := by
  refine Fintype.sum_of_injective (fun x : Kˣ ↦ 1 - x.val)
    ((Equiv.subLeft (1 : K)).injective.comp Units.val_injective) _ _ ?_ ?_
  · intro a ha
    have he : a = 1 := by
      by_contra h
      exact ha ⟨Units.mk0 (1 - a) (sub_ne_zero.mpr (Ne.symm h)), sub_sub_cancel _ _⟩
    simp [he, hf]
  intro x
  rw [sub_sub_cancel]

omit [Fact (ringChar K ≠ 2)] in
private lemma phase_moment (f : K → K) (hm : ∀ x y, f (x * y) = f x * f y) (d : ℕ) :
    ∑ x : Kˣ, f x.val * (phaseSum (quadraticChar K) d x : K) =
      (∑ x : Kˣ, f x.val * (quadraticChar K (1 - x.val) : K)) ^ (d + 1) := by
  induction d with
  | zero => simp [phaseSum_zero]
  | succ d ih =>
    simp only [phaseSum_succ _ (quadraticChar_isQuadratic K) d, Int.cast_sum, Int.cast_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm, pow_succ' _ (d + 1), ← ih, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    symm
    refine Fintype.sum_equiv (Equiv.mulRight x) _ _ fun y ↦ ?_
    change _ = f (y * x).val * (↑_ * ↑(phaseSum _ d (y * x * x⁻¹)))
    rw [mul_inv_cancel_right, Units.val_mul, hm]
    ring

omit [Fact (ringChar K ≠ 2)] in
private lemma sum_inv_character (hq : q % 4 = 1) :
    ∑ x : Kˣ, x.val⁻¹ * (quadraticChar K (1 - x.val) : K) = ↑(q / 2) := by
  have hk := Basic.ringChar_ne_two_of_card_mod_four hq
  rw [reflected_sum (fun x ↦ x⁻¹) inv_zero]
  let r := q / 2
  have he (y : K) : (1 - y)⁻¹ * (quadraticChar K y : K) =
      (1 - y)⁻¹ - (∑ i ∈ Finset.range r, y ^ i) + if y = 1 then (r : K) else 0 := by
    by_cases h : y = 1
    · simp [h]
    rw [ite_eq_right h, add_zero, quadraticChar_eq_pow_of_char_ne_two' hk]
    have hn := sub_ne_zero.mpr (Ne.symm h)
    change _ * y ^ r = _
    field_simp
    linear_combination -geom_sum_mul y r
  have hs : ∑ y : K, (1 - y)⁻¹ = 0 := by
    refine ((Equiv.subLeft (1 : K)).sum_comp (fun y ↦ y⁻¹)).trans ?_
    refine (Equiv.sum_comp (Equiv.inv K) (fun x ↦ x)).trans ?_
    simpa using FiniteField.sum_pow_lt_card_sub_one K 1 (by
      have : 1 < q := Fintype.one_lt_card
      omega)
  have ht : ∑ y : K, ∑ i ∈ Finset.range r, y ^ i = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i hi ↦ FiniteField.sum_pow_lt_card_sub_one K i ?_
    have : i < q / 2 := Finset.mem_range.mp hi
    omega
  simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, hs, ht, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, sub_self, zero_add, r]

omit [Fact (ringChar K ≠ 2)] in
/-- The two inverse Mellin coefficients over the field have different vanishing behavior.
This excludes an inversion-invariant trace at every order. -/
theorem phaseSum_not_symmetric (hq : q % 4 = 1) (d : ℕ) :
    ¬ ∀ x : Kˣ, phaseSum (quadraticChar K) d x = phaseSum (quadraticChar K) d x⁻¹ := by
  have hq' : 1 < q := Fintype.one_lt_card
  have hk := Basic.ringChar_ne_two_of_card_mod_four hq
  have ha : ∑ x : Kˣ, x.val * (quadraticChar K (1 - x.val) : K) = 0 := by
    rw [reflected_sum (fun x ↦ x) rfl]
    simp only [quadraticChar_eq_pow_of_char_ne_two' hk, sub_mul, one_mul,
      ← pow_succ', Finset.sum_sub_distrib, FiniteField.sum_pow_lt_card_sub_one K (q / 2)
        (by omega), FiniteField.sum_pow_lt_card_sub_one K (q / 2 + 1) (by omega), sub_zero]
  have hb : (↑(q / 2) : K) ≠ 0 := by
    have hz : (q : K) = 0 := by
      simp
    have he := congrArg (Nat.cast : ℕ → K) (show q = 2 * (q / 2) + 1 by omega)
    push_cast at he
    intro h
    simp [hz, h] at he
  intro h
  apply pow_ne_zero (d + 1) hb
  rw [← sum_inv_character hq, ← phase_moment (fun x ↦ x⁻¹) (fun _ _ ↦ mul_inv _ _) d]
  have he : ∑ x : Kˣ, x.val * (phaseSum (quadraticChar K) d x : K) = 0 := by
    rw [phase_moment (fun x ↦ x) (fun _ _ ↦ rfl) d, ha, zero_pow (by omega : d + 1 ≠ 0)]
  refine Eq.trans ?_ he
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun x ↦ ?_
  rw [Equiv.inv_apply, Units.val_inv_eq_inv_val, ← h x]

end PhaseMoments

section Obstructions

local notation "E" => PadicAlgCl 2

omit [Fact (ringChar K ≠ 2)] in
private lemma different_parity (hq : q % 4 = 1) (d : ℕ) :
    (phaseSum (quadraticChar K) d 1 : ZMod 2) ≠
      (phaseSum (quadraticChar K) d (-1) : ZMod 2) := by
  have hn : (-1 : Kˣ) ≠ 1 := fun h ↦
    Ring.two_ne_zero (Basic.ringChar_ne_two_of_card_mod_four hq)
      (by rw [← one_add_one_eq_two, ← neg_eq_iff_add_eq_zero]; exact congrArg Units.val h)
  simp [phaseSum_parity hq, hn]

omit [Fact (ringChar K ≠ 2)] in
/-- A punctual sheaf together with the two exceptional Mellin characters cannot
give a phase power. The parity test pins down the possible support up to sign. -/
theorem phaseSum_not_punctual (hq : q % 4 = 1) (d : ℕ) (a : K) (b c : E) :
    ¬ ∀ x : Kˣ, x.val ≠ a →
      (phaseSum (quadraticChar K) d x : E) = b + c * quadraticChar K x.val := by
  intro h
  have ha : a = 1 ∨ a = -1 := by
    by_contra! hn
    have he := (h 1 (Ne.symm hn.1)).trans (Eq.trans (by
      rw [Units.val_one, Units.val_neg, Units.val_one, map_one,
        Basic.quadraticChar_neg_one_of_card_mod_four hq]) (h (-1) (Ne.symm hn.2)).symm)
    exact different_parity hq d (congrArg (Int.cast : ℤ → ZMod 2) (Int.cast_injective he))
  apply phaseSum_not_symmetric hq d
  intro x
  by_cases hx : x.val = a
  · have he : x⁻¹ = x := by
      rcases ha with rfl | rfl
      · rw [show x = 1 from Units.ext hx, inv_one]
      rw [show x = -1 from Units.ext hx, inv_neg, inv_one]
    rw [he]
  have hi : (x⁻¹).val ≠ a := by
    rw [Units.val_inv_eq_inv_val]
    intro h
    apply hx
    rw [← inv_inv x.val, h]
    rcases ha with rfl | rfl <;> simp
  apply Int.cast_injective (α := E)
  rw [h x hx, h x⁻¹ hi, Units.val_inv_eq_inv_val, ← MulChar.inv_apply',
    (quadraticChar_isQuadratic K).inv]

omit [Fact (ringChar K ≠ 2)] in
/-- A linear additive character cannot describe the preceding twist on a proper
extension. Its kernel would repeat the difference between one and minus one. -/
theorem phaseSum_not_linear (hq : q % 4 = 1) (d : ℕ)
    (ψ : AddChar K E) (hψ : ¬ Function.Injective ψ) (b c u : E) :
    ¬ ∀ x : Kˣ, (phaseSum (quadraticChar K) d x : E) =
      b + (c + u * ψ x.val) * quadraticChar K x.val := by
  intro h
  let S (x : Kˣ) := phaseSum (quadraticChar K) d x
  have hd (x : Kˣ) : ((S x - S (-x) : ℤ) : E) =
      u * (ψ x.val - ψ (-x.val)) * quadraticChar K x.val := by
    have he : quadraticChar K (-x.val) = quadraticChar K x.val := by
      rw [← neg_one_mul, map_mul, Basic.quadraticChar_neg_one_of_card_mod_four hq, one_mul]
    rw [Int.cast_sub]
    simp only [S, h, Units.val_neg, he]
    ring
  have hn : ψ 1 ≠ ψ (-1) := by
    intro he
    have hv := hd 1
    rw [Units.val_one, he, sub_self, mul_zero, zero_mul] at hv
    exact different_parity hq d (congrArg (Int.cast : ℤ → ZMod 2)
      (sub_eq_zero.mp (Int.cast_eq_zero.mp hv)))
  rw [Function.Injective] at hψ
  push Not at hψ
  obtain ⟨x, y, he, hne⟩ := hψ
  let t := 1 + (x - y)
  have ht : ψ t = ψ 1 := by
    unfold t
    rw [AddChar.map_add_eq_mul, sub_eq_add_neg, AddChar.map_add_eq_mul, he,
      ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, mul_one]
  have ht₀ : t ≠ 0 := by
    intro ht'
    have h' : ψ (-1) = ψ (-t) := by rw [AddChar.map_neg_eq_inv, AddChar.map_neg_eq_inv, ht]
    rw [ht', neg_zero] at h'
    rw [ht'] at ht
    exact hn (ht.symm.trans h'.symm)
  let z := Units.mk0 t ht₀
  have hz : z ≠ 1 := by
    intro he'
    have : 1 + (x - y) = 1 := congrArg Units.val he'
    exact hne (sub_eq_zero.mp (add_left_cancel (this.trans (add_zero (1 : K)).symm)))
  have hm : -z ≠ 1 := by
    intro he'
    have : t = -1 := congrArg Units.val (neg_eq_iff_eq_neg.mp he')
    exact hn (ht.symm.trans (congrArg ψ this))
  have hr : S z - S (-z) = (S 1 - S (-1)) * quadraticChar K z.val := by
    apply Int.cast_injective (α := E)
    rw [Int.cast_mul, hd z, hd 1, Units.val_one, map_one (quadraticChar K), Int.cast_one, mul_one,
      AddChar.map_neg_eq_inv, AddChar.map_neg_eq_inv, show ψ z.val = ψ 1 from ht]
  have hv := congrArg (Int.cast : ℤ → ZMod 2) hr
  simp only [Int.cast_sub, Int.cast_mul] at hv
  have he' : (quadraticChar K z.val : ZMod 2) = 1 := by
    rcases quadraticChar_dichotomy z.ne_zero with h' | h' <;> rw [h'] <;> decide
  rw [he', mul_one, show (S z : ZMod 2) = S (-z) by simp [S, phaseSum_parity hq, hz, hm],
    sub_self] at hv
  exact different_parity hq d (sub_eq_zero.mp hv.symm)

end Obstructions

section FourierInduction

open WeilSheaf FiniteField QuadraticGauss NecklaceMC FourierGeom MellinModTwoEuler
open NecklaceSealing TameCurveBound

local notation "E" => PadicAlgCl 2
local notation "Ext" n:max => galoisExtension K n
attribute [local instance] extensionFintype extensionDecidableEq

private abbrev lineTr (P : LisseOnDenseOpen K 2) (n : ℕ) :=
  P.directImage.affineLineTraceFunction n
local notation "sχ" x:max => (quadraticChar _ x : E)

omit [Fact (ringChar K ≠ 2)] [DecidableEq K] in
private lemma extension_card (hq : q % 4 = 1) {n : ℕ} (hn : n ≠ 0)
    [Fintype (Ext n)] : Fintype.card (Ext n) % 4 = 1 := by
  rw [← Nat.card_eq_fintype_card, nat_card_galoisExtension K n hn,
    Nat.card_eq_fintype_card, Nat.pow_mod, hq, one_pow]
  decide

private def initial (a : K) : LisseOnDenseOpen K 2 :=
  firstInput (Finset.empty_subset {a}) (Finset.mem_singleton_self a)

variable {ψ : AddChar K E}

omit [DecidableEq K] in
include ι in
private lemma initial_trace (hψ : ψ ≠ 1) (a : K) {n : ℕ} (hn : n ≠ 0)
    [Fintype (Ext n)] [DecidableEq (Ext n)] (x : Ext n) :
    lineTr (initial a) n x = sχ (x - algebraMap K (Ext n) a) := by
  classical
  have he (m : ℕ) (hm : m ≠ 0) [Fintype (Ext m)] [DecidableEq (Ext m)] (t : Ext m)
      (ht : t ≠ algebraMap K (Ext m) a) :
      lineTr (initial a) m t = sχ (t - algebraMap K (Ext m) a) := by
    apply ι.injective
    simpa [initial, mask] using first_trace (Finset.empty_subset {a})
      (Finset.mem_singleton_self a) (by simp) ι hm t (by simpa using ht)
  by_cases hx : x ≠ algebraMap K (Ext n) a
  · exact he n hn x hx
  obtain ⟨P, hp⟩ := exists_first_fourierPartner hψ (Finset.empty_subset {a})
    (Finset.mem_singleton_self a) (by simp)
  let A := initial a
  have e := (rational_series P.directImage 0).eq_zero
    ((rational_series A.directImage a).scale (-1)) (by
    intro m hm
    let y := algebraMap K (Ext m) a
    have hs : ∑ t, sχ (t - y) = 0 := by
      rw [← Int.cast_sum, ← show ∑ t, quadraticChar (Ext m) t =
        ∑ t, quadraticChar (Ext m) (t - y) from
          (Equiv.sum_comp (Equiv.subRight y) (quadraticChar (Ext m))).symm,
        quadraticChar_sum_zero (by rw [← Algebra.ringChar_eq K]; exact Fact.out), Int.cast_zero]
    have ht : ∑ t, lineTr A m t = lineTr A m y := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y)] at hs
      simp only [sub_self, quadraticChar_zero, Int.cast_zero, zero_add] at hs
      exact add_eq_left.mpr ((Finset.sum_congr rfl
        (fun t h ↦ he m hm t (Finset.mem_erase.mp h).1)).trans hs)
    rw [map_zero, KatzMC.affineLineTraceFunction_fourierPartner hp hm, neg_one_mul]
    simpa [FiniteField.fourierTransform, initial, A, y] using congrArg Neg.neg ht)
  rw [rational_zero, rational_zero, neg_one_mul] at e
  have hr : rationalStalkRank P.directImage 0 + rationalStalkRank A.directImage a = 0 := by
    exact_mod_cast (eq_neg_iff_add_eq_zero.mp e)
  rw [point_rank A.directImage] at hr
  have : Subsingleton (A.directImage.stalk (linePoint a)).carrier :=
    Module.finrank_zero_iff.mp (Nat.eq_zero_of_add_eq_zero_left hr)
  unfold lineTr
  rw [not_ne_iff.mp hx, sub_self, quadraticChar_zero, Int.cast_zero,
    affineLineTraceFunction, traceFunction_eq_trace, point_eq]
  exact (congrArg (LinearMap.trace E (A.directImage.stalk (linePoint a)).carrier)
    (Subsingleton.elim _ 0)).trans (map_zero _)

private structure GaussData (ψ : AddChar K E) (g : ℕ → E) : Prop where
  nontrivial : ψ ≠ 1
  eqn : ∀ n : ℕ, n ≠ 0 → g n = quadGaussSum (ψ.compTrace (Ext n))⁻¹
  powers : ∀ n, -g n = (-g 1) ^ n

omit [DecidableEq K] in
include ι in
private lemma gauss_data (_hq : q % 4 = 1) (hψ : ψ ≠ 1) : ∃ g, GaussData ψ g := by
  obtain ⟨g, hg, eg⟩ := gauss_series ψ
  refine ⟨g, hψ, eg, ?_⟩
  obtain ⟨P, hp⟩ := exists_first_fourierPartner (inv_ne_one.mpr hψ)
    (Finset.empty_subset {(0 : K)}) (Finset.mem_singleton_self _) (by simp)
  have et : ∀ n, n ≠ 0 →
      lineTr P n (algebraMap K (Ext n) 1) = -1 * g n := by
    intro n hn
    unfold lineTr
    classical
    rw [map_one, KatzMC.affineLineTraceFunction_fourierPartner hp hn, eg n hn, neg_one_mul]
    congr 1
    unfold FiniteField.fourierTransform quadGaussSum
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have ht := initial_trace ι hψ 0 hn t
    rw [map_zero, sub_zero] at ht
    simp only [initial] at ht
    simp only [ht, mul_one, AddChar.inv_apply, AddChar.compTrace_apply, map_neg]
  have he := (rational_series P.directImage 1).eq_zero (hg.scale (-1)) et
  rw [rational_zero, neg_one_mul] at he
  rcases sq_eq_one_iff.mp (gauss_square hψ hg eg) with h | h
  · rw [h, eq_neg_iff_add_eq_zero, ← Nat.cast_one (R := E), ← Nat.cast_add,
      Nat.cast_eq_zero] at he
    omega
  let V := P.directImage.stalk (linePoint 1)
  have hr : Module.finrank E V.carrier = 1 := by
    rw [point_rank, h, neg_neg] at he
    exact_mod_cast he
  obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp ((LinearMap.card_roots_charpoly
    V.frobeniusEnd).trans hr)
  have ht (n : ℕ) : -g n = x ^ n := by
    by_cases hn : n = 0
    · simp [hn, h]
    have hd := Nat.eq_one_of_dvd_one (degreeOver_finitePointOfFieldPoint_dvd
      ((AffineSpace.fieldPointsEquiv K (Ext 1)).symm (algebraMap K (Ext 1) 1)))
    rw [← neg_one_mul, ← et n hn, lineTr, affineLineTraceFunction, traceFunction_eq_trace,
      point_eq, hd, Nat.div_one]
    change LinearMap.trace E _ (V.frobeniusEnd ^ n) = _
    rw [LinearMap.trace_pow_eq_sum_pow_roots_charpoly, hx]
    simp
  exact fun n ↦ by rw [ht n, ht 1, pow_one]

omit [Fact (ringChar K ≠ 2)] in
private lemma sum_split (f : K → E) : ∑ t, f t = f 0 + ∑ x : Kˣ, f x.val := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
  congr 1
  rw [Finset.sum_subtype _ (p := fun z : K ↦ z ≠ 0) (by simp)]
  exact (Equiv.sum_comp (unitsEquivNeZero : Kˣ ≃ {z : K // z ≠ 0}) fun z ↦ f z.val).symm

omit [Fact (ringChar K ≠ 2)] in
private lemma sign_conv (hq : q % 4 = 1) (z : Kˣ) :
    ∑ x : Kˣ, sχ x.val * sχ (z.val - x.val) = -1 := by
  have h := sum_quadraticChar_mul_sub_eq (Basic.ringChar_ne_two_of_card_mod_four hq) 0 z.val
  rw [ite_eq_right z.ne_zero.symm] at h
  have ht := congrArg (Int.cast : ℤ → E) h
  simp only [Int.cast_sum, map_mul, Int.cast_mul, Int.cast_neg, Int.cast_one] at ht
  rw [sum_split] at ht
  simpa only [Basic.quadraticChar_sub_comm hq 0, sub_zero, MulChar.map_zero,
    Int.cast_zero, zero_mul, zero_add] using ht

omit [Fact (ringChar K ≠ 2)] in
private lemma phase_conv (hq : q % 4 = 1) (d : ℕ) (z : Kˣ) :
    (phaseSum (quadraticChar K) (d + 1) z : E) =
      ∑ x : Kˣ, sχ x.val * (phaseSum (quadraticChar K) d x : E) * sχ (z.val - x.val) := by
  rw [phaseSum_succ _ (quadraticChar_isQuadratic K), Int.cast_sum]
  symm
  refine Fintype.sum_equiv (Equiv.divLeft z) _ _ fun x ↦ ?_
  change _ = ((quadraticChar K (1 - (z / x).val) *
    phaseSum (quadraticChar K) d (z * (z / x)⁻¹) : ℤ) : E)
  rw [show z * (z / x)⁻¹ = x by rw [← div_eq_mul_inv, div_div_cancel],
    div_eq_mul_inv, Units.val_mul, Units.val_inv_eq_inv_val,
    show 1 - z.val * x.val⁻¹ = (x.val - z.val) * x.val⁻¹ by
      rw [sub_mul, mul_inv_cancel₀ x.ne_zero], map_mul, ← MulChar.inv_apply',
    (quadraticChar_isQuadratic K).inv, Basic.quadraticChar_sub_comm hq x.val, Int.cast_mul,
    Int.cast_mul]
  ring

omit [Fact (ringChar K ≠ 2)] in
private lemma transform_step (hq : q % 4 = 1) (d : ℕ) (g a b : E) (f : K → E)
    (hf : ∀ x : Kˣ, f x.val = sχ x.val *
      (g ^ d * (phaseSum (quadraticChar K) d x : E) - a - b * sχ x.val)) (z : Kˣ) :
    g ^ (d + 1) * (phaseSum (quadraticChar K) (d + 1) z : E) =
      g * (∑ t, f t * sχ (z.val - t)) - g * a - g * (b + f 0) * sχ z.val := by
  have hs : ∑ x : Kˣ, sχ (z.val - x.val) = -sχ z.val := by
    have he : ∑ t, sχ (z.val - t) = 0 := by
      rw [← Int.cast_sum, show ∑ t, quadraticChar K (z.val - t) = ∑ t, quadraticChar K t
          from Equiv.sum_comp (Equiv.subLeft z.val) (quadraticChar K),
        quadraticChar_sum_zero (Basic.ringChar_ne_two_of_card_mod_four hq), Int.cast_zero]
    rw [sum_split, sub_zero] at he
    exact eq_neg_of_add_eq_zero_right he
  have ht (x : Kˣ) : f x.val * sχ (z.val - x.val) =
      g ^ d * (sχ x.val * (phaseSum (quadraticChar K) d x : E) * sχ (z.val - x.val)) -
      a * (sχ x.val * sχ (z.val - x.val)) - b * sχ (z.val - x.val) := by
    rw [hf]
    have hh : sχ x.val ^ 2 = 1 := by rw [← Int.cast_pow, quadraticChar_sq_one x.ne_zero]; simp
    linear_combination -b * sχ (z.val - x.val) * hh
  rw [sum_split, sub_zero, phase_conv hq]
  simp only [ht, Finset.sum_sub_distrib, ← Finset.mul_sum, hs, sign_conv hq]
  ring

variable {g : ℕ → E}

omit [DecidableEq K] [Fact (ringChar K ≠ 2)] in
private lemma GaussData.square (hg : GaussData ψ g) (hq : q % 4 = 1)
    {n : ℕ} (hn : n ≠ 0) : g n ^ 2 = (q : E) ^ n := by
  rw [hg.eqn n hn, quadGaussSum_sq_of_card_mod_four (extension_card hq hn)
    (inv_ne_one.mpr (AddChar.compTrace_ne_one hg.nontrivial)),
    ← Nat.card_eq_fintype_card, nat_card_galoisExtension K n hn,
    Nat.card_eq_fintype_card, Nat.cast_pow]

omit [DecidableEq K] [Fact (ringChar K ≠ 2)] in
private lemma GaussData.ne (hg : GaussData ψ g) (hq : q % 4 = 1)
    {n : ℕ} (hn : n ≠ 0) (d : ℕ) : g n ^ d ≠ 0 := by
  apply pow_ne_zero
  intro e
  have h := hg.square hq hn
  rw [e, zero_pow (by decide : 2 ≠ 0)] at h
  exact (pow_ne_zero n (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) h.symm

omit [Fintype K] [DecidableEq K] in
private lemma rank_punctual [Finite K] (hψ : ψ ≠ 1) {B : LisseOnDenseOpen K 2}
    (hi : B.sheaf.IsGeometricallyIrreducible)
    (G : WeilSheaf K 2 (affineLine K)) (hG : G.support.Finite)
    (e : (AlgebraicGeometry.fourierTransform ψ).obj B.middleExtension ≅ toComplex.obj G) :
    Module.finrank E (B.directImage.stalk (affineLine.origin K)).carrier ≤ 1 := by
  have hb := isIrreducibleLisse_of_geometricallyIrreducible hi
  obtain ⟨x, -⟩ := B.sheaf.exists_nontrivial_stalk_of_not_isZero hb.2.1
  refine (finrank_stalk_directImage_le B x _).trans ?_
  obtain ⟨b, h⟩ := B.exists_hasLinearArtinSchreierConstituent_of_iso ψ hψ hb.2.1 G hG e
  by_contra! hr
  exact isNonexceptional_of_geometricallyIrreducible_of_two_le_finrank («D» := B) hi hr ψ b h

omit [DecidableEq K] in
private lemma forward (hq : q % 4 = 1) (hg : GaussData ψ g) {B : LisseOnDenseOpen K 2}
    (hi : B.sheaf.IsGeometricallyIrreducible) (d : ℕ) (a b : E)
    (hf : ∀ x : (Ext 2)ˣ, lineTr B 2 x.val = sχ x.val *
      (g 2 ^ d * (phaseSum (quadraticChar (Ext 2)) d x : E) - a - b * sχ x.val)) :
    ∃ Q, B.IsFourierPartner ψ Q := by
  rcases exists_fourierPartner_or_punctual hg.nontrivial
    (isIrreducibleLisse_of_geometricallyIrreducible hi) with h | ⟨G, hG, ⟨e⟩⟩
  · exact h
  have hr := rank_punctual hg.nontrivial hi G hG e
  obtain ⟨u, hu⟩ := trace_punctual_inverse («D» := B) G hG (inv_ne_one.mpr hg.nontrivial)
    (by rw [inv_inv]; exact e) hr (n := 2) (by decide)
  let φ := ((ψ⁻¹).compTrace (Ext 2)).mulShift u
  have ht : ¬ Function.Injective φ := by
    intro h
    have hj : Function.Injective (fun x : Ext 2 ↦ Algebra.trace K (Ext 2) (u * x)) :=
      fun _ _ he ↦ h (congrArg (⇑(ψ⁻¹)) he)
    have hc := Fintype.card_le_of_injective _ hj
    rw [← Nat.card_eq_fintype_card, nat_card_galoisExtension K 2 (by decide),
      Nat.card_eq_fintype_card, sq] at hc
    exact (Nat.lt_mul_self_iff.mpr Fintype.one_lt_card).not_ge hc
  exfalso
  apply phaseSum_not_linear (extension_card hq (by decide : 2 ≠ 0)) d φ ht
    (a / g 2 ^ d) (b / g 2 ^ d) (lineTr B 2 0 / g 2 ^ d)
  intro x
  have h : lineTr B 2 0 * φ x.val = _ := (hu x.val).symm.trans (hf x)
  have hh : sχ x.val ^ 2 = 1 := by rw [← Int.cast_pow, quadraticChar_sq_one x.ne_zero]; simp
  have hn := hg.ne hq (by decide : 2 ≠ 0) d
  field_simp
  linear_combination -sχ x.val * h -
    (g 2 ^ d * (phaseSum (quadraticChar (Ext 2)) d x : E) - a - b * sχ x.val) * hh

omit [DecidableEq K] in
private lemma backward (hq : q % 4 = 1) (hg : GaussData ψ g) {R : LisseOnDenseOpen K 2}
    (hi : R.sheaf.IsGeometricallyIrreducible) (d : ℕ) (a b : E)
    (hf : ∀ x : (Ext 1)ˣ, g 1 ^ d * (phaseSum (quadraticChar (Ext 1)) d x : E) =
      -FiniteField.fourierTransform ψ⁻¹ (lineTr R 1) x.val + a + b * sχ x.val) :
    ∃ W, R.IsFourierPartner ψ⁻¹ W := by
  have hn := inv_ne_one.mpr hg.nontrivial
  rcases exists_fourierPartner_or_punctual hn
    (isIrreducibleLisse_of_geometricallyIrreducible hi) with h | ⟨G, hG, ⟨e⟩⟩
  · exact h
  have hr := rank_punctual hn hi G hG e
  obtain ⟨u, hu⟩ := single_trace G hG ((punctual_rank G hG hg.nontrivial e).trans_le hr) 1
  exfalso
  apply phaseSum_not_punctual (extension_card hq one_ne_zero) d u (a / g 1 ^ d) (b / g 1 ^ d)
  intro x hx
  have h : (toComplex.obj G).affineLineTraceFunction 1 x.val =
      -FiniteField.fourierTransform ψ⁻¹ (R.middleExtension.affineLineTraceFunction 1) x.val :=
    (WeilComplex.traceFunction_congr e.symm 1 _).trans
      (WeilComplex.traceFunction_fourierTransform ψ⁻¹ R.middleExtension one_ne_zero x.val)
  rw [KatzMC.affineLineTraceFunction_middleExtension, FiniteField.fourierTransform_neg,
    neg_neg] at h
  have he := (WeilComplex.traceFunction_toComplex G 1 _).symm.trans h
  have ht := hf x
  unfold lineTr at ht
  have hz := hu x.val hx
  unfold affineLineTraceFunction at hz
  rw [← he, hz, neg_zero, zero_add] at ht
  rw [div_mul_eq_mul_div, ← add_div, eq_div_iff (hg.ne hq one_ne_zero d), mul_comm, ht]

omit [DecidableEq K] in
private lemma step_eq (hq : q % 4 = 1) (hg : GaussData ψ g)
    {B Q R : LisseOnDenseOpen K 2} (hp : B.IsFourierPartner ψ Q)
    {n : ℕ} (hn : n ≠ 0) (hr : ∀ t : (Ext n)ˣ, lineTr R n t.val = sχ t.val * lineTr Q n t.val)
    (d : ℕ) (a b : E) (hf : ∀ x : (Ext n)ˣ, lineTr B n x.val = sχ x.val *
      (g n ^ d * (phaseSum (quadraticChar (Ext n)) d x : E) - a - b * sχ x.val))
    (z : (Ext n)ˣ) :
    g n ^ (d + 1) * (phaseSum (quadraticChar (Ext n)) (d + 1) z : E) =
      -FiniteField.fourierTransform ψ⁻¹ (lineTr R n) z.val + (lineTr R n 0 - g n * a) +
        (-g n * (b + lineTr B n 0)) * sχ z.val := by
  let f := fun t ↦ sχ t * FiniteField.fourierTransform ψ (lineTr B n) t
  have he : FiniteField.fourierTransform ψ⁻¹ (lineTr R n) z.val =
      lineTr R n 0 - FiniteField.fourierTransform ψ⁻¹ f z.val := by
    have ht (x : (Ext n)ˣ) : lineTr R n x.val = -f x.val := by
      rw [hr]
      unfold f lineTr
      rw [KatzMC.affineLineTraceFunction_fourierPartner hp hn, mul_neg]
    have h0 : f 0 = 0 := by simp [f]
    unfold FiniteField.fourierTransform
    rw [sum_split, sum_split (fun t ↦ f t * ψ⁻¹ (Algebra.trace K (Ext n) (t * z.val)))]
    simp only [ht, h0, zero_mul, map_zero, AddChar.map_zero_eq_one, mul_one, zero_add, neg_mul,
      Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [transform_step (extension_card hq hn) d (g n) a b _ hf, he]
  unfold f
  rw [fourierTransform_mul_quadraticChar_fourierTransform_galoisExtension Fact.out,
    ← hg.eqn n hn]
  ring

/-- A single module controls all powers. In particular each correction contributes
its actual dimension at degree zero. -/
private def Controlled (p : ℕ) (ι : E →+* ℂ) (w : ℝ) (a : ℕ → E) : Prop :=
  ∃ M : FrobeniusModule.{1} E, M.HasWeightsAtMost ι p w ∧
    ∀ n, a n = LinearMap.trace E _ (M.frobeniusEnd ^ n)

variable {w : ℝ} {a b : ℕ → E} {p : ℕ}

private lemma Controlled.zero : Controlled p ι w (fun _ ↦ 0) := by
  let M := scalarModule (1 : E) one_ne_zero 0
  have : Subsingleton M.carrier := Module.finrank_zero_iff.mp (finrank_scalarModule _ _ 0)
  refine ⟨M, fun _ he ↦ ?_, fun n ↦ ?_⟩
  · obtain ⟨x, hx⟩ := he.exists_hasEigenvector
    exact (hx.2 (Subsingleton.elim x 0)).elim
  rw [Subsingleton.elim (M.frobeniusEnd ^ n) 0, map_zero]

private lemma Controlled.add (ha : Controlled p ι w a) (hb : Controlled p ι w b) :
    Controlled p ι w (fun n ↦ a n + b n) := by
  obtain ⟨M, hm, em⟩ := ha
  obtain ⟨L, hl, el⟩ := hb
  refine ⟨M.prod L, ?_, fun n ↦ ?_⟩
  · intro x hx
    have h : (M.prod L).frobeniusEnd.charpoly =
        M.frobeniusEnd.charpoly * L.frobeniusEnd.charpoly := by
      rw [← LinearMap.charpoly_prodMap]
      rfl
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, h, Polynomial.IsRoot,
      Polynomial.eval_mul, mul_eq_zero] at hx
    rcases hx with hx | hx
    · exact hm x ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr hx)
    exact hl x ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr hx)
  rw [FrobeniusModule.trace_frobeniusEnd_prod_pow, ← em, ← el]

omit [DecidableEq K] [Fact (ringChar K ≠ 2)] in
private lemma Controlled.raise (ha : Controlled q ι w a) :
    Controlled q ι (w + 1) a := by
  obtain ⟨M, h, e⟩ := ha
  exact ⟨M, h.mono Fintype.card_pos (by linarith), e⟩

private lemma rescale_weight {M : FrobeniusModule.{1} E} (hw : M.HasWeightsAtMost ι p w)
    {c : E} (hc : c ≠ 0) {v : ℝ} (he : ‖ι c‖ * (p : ℝ) ^ (w / 2) = (p : ℝ) ^ (v / 2)) :
    (M.rescale c).HasWeightsAtMost ι p v := by
  intro y hy
  obtain ⟨x, rfl⟩ : ∃ x, y = c * x := ⟨c⁻¹ * y, by field_simp⟩
  rw [map_mul, norm_mul, ← he]
  exact mul_le_mul_of_nonneg_left
    (hw x ((FrobeniusModule.hasEigenvalue_frobeniusEnd_rescale_iff hc x).mp hy)) (norm_nonneg _)

omit [DecidableEq K] [Fact (ringChar K ≠ 2)] in
private lemma gauss_norm (hq : q % 4 = 1) (hg : GaussData ψ g) :
    ‖ι (g 1)‖ = Real.sqrt q := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← norm_pow, ← map_pow, hg.square hq one_ne_zero,
    pow_one, map_natCast, Complex.norm_natCast]

omit [DecidableEq K] [Fact (ringChar K ≠ 2)] in
private lemma Controlled.gauss (ha : Controlled q ι w a) (hq : q % 4 = 1)
    (hg : GaussData ψ g) : Controlled q ι (w + 1) (fun n ↦ -g n * a n) := by
  obtain ⟨M, hw, e⟩ := ha
  have hc : -g 1 ≠ 0 := neg_ne_zero.mpr (by simpa using hg.ne hq one_ne_zero 1)
  refine ⟨M.rescale (-g 1), rescale_weight ι hw hc ?_, fun n ↦ ?_⟩
  · rw [map_neg, norm_neg, gauss_norm ι hq hg, add_div,
      Real.rpow_add (by positivity : (0 : ℝ) < q), ← Real.sqrt_eq_rpow, mul_comm]
  rw [FrobeniusModule.trace_frobeniusEnd_rescale_pow _ hc, ← e, ← hg.powers]

omit [DecidableEq K] in
private lemma controlled_point {P : LisseOnDenseOpen K 2}
    (hw : P.sheaf.IsPunctuallyPureOfWeight ι w) (x : K) :
    Controlled q ι w (fun n ↦ lineTr P n (algebraMap K (Ext n) x)) := by
  let y := (AffineSpace.fieldPointsEquiv K (Ext 1)).symm (algebraMap K (Ext 1) x)
  have hd := Nat.eq_one_of_dvd_one (degreeOver_finitePointOfFieldPoint_dvd y)
  refine ⟨P.directImage.stalk (linePoint x), ?_, fun n ↦ ?_⟩
  · have h := P.hasWeightsAtMost_directImage hw.hasWeightsAtMost (finitePointOfFieldPoint y)
    rw [Scheme.Hom.residueCard, hd, pow_one, Nat.card_eq_fintype_card] at h
    exact h
  dsimp only
  rw [lineTr, affineLineTraceFunction, traceFunction_eq_trace, point_eq, hd, Nat.div_one]
  rfl

omit [DecidableEq K] in
private lemma decompose (hq : q % 4 = 1) (hg : GaussData ψ g) (d : ℕ) :
    ∃ (P : LisseOnDenseOpen K 2) (a b : ℕ → E), P.sheaf.IsGeometricallyIrreducible ∧
      P.sheaf.IsPunctuallyPureOfWeight ι (2 * d) ∧
      Controlled q ι (2 * d - 1) a ∧ Controlled q ι (2 * d - 1) b ∧
      ∀ n, n ≠ 0 → ∀ z : (Ext n)ˣ,
        g n ^ d * (phaseSum (quadraticChar (Ext n)) d z : E) =
          lineTr P n z.val + a n + b n * sχ z.val := by
  induction d with
  | zero =>
    have hz : Controlled q ι (2 * (↑(0 : ℕ) : ℝ) - 1) (fun _ ↦ 0) :=
      Controlled.zero ι
    refine ⟨initial 1, _, _, first_geometric _ _, ?_, hz, hz, ?_⟩
    · rw [Nat.cast_zero, mul_zero]
      exact first_pure _ _ _
    intro n hn z
    rw [initial_trace ι hg.nontrivial 1 hn, phaseSum_zero, map_one,
      Basic.quadraticChar_sub_comm (extension_card hq hn) 1, pow_zero, one_mul, add_zero,
      zero_mul, add_zero]
  | succ d ih =>
    obtain ⟨P, a, b, hi, hw, ha, hb, e⟩ := ih
    have ha := ha.raise ι
    have hb := hb.raise ι
    rw [sub_add_cancel] at ha hb
    obtain ⟨B, hiB, hwB, hB⟩ := exists_twist_nonzero ι P hi hw
    have hf (n : ℕ) (hn : n ≠ 0) (x : (Ext n)ˣ) :
        lineTr B n x.val = sχ x.val *
          (g n ^ d * (phaseSum (quadraticChar (Ext n)) d x : E) - a n - b n * sχ x.val) := by
      rw [e n hn]
      exact (hB n hn x).trans (congrArg (_ * ·) (by ring))
    obtain ⟨Q, hp⟩ := forward hq hg hiB d _ _ (hf 2 (by decide))
    have hiQ := isGeometricallyIrreducible_fourierPartner hg.nontrivial hiB hp
    have hwQ := pure_fourierPartner hg.nontrivial
      (isIrreducibleLisse_of_geometricallyIrreducible hiB) hwB hp
    obtain ⟨R, hiR, hwR, hR⟩ := exists_twist_nonzero ι Q hiQ hwQ
    have es (n : ℕ) (hn : n ≠ 0) :=
      step_eq hq hg (R := R) hp hn (hR n hn) d (a n) (b n) (hf n hn)
    obtain ⟨W, hW⟩ := backward hq hg hiR (d + 1) _ _ (es 1 one_ne_zero)
    have hψ := inv_ne_one.mpr hg.nontrivial
    have hB₀ : Controlled q ι (2 * d) (fun n ↦ lineTr B n 0) := by
      simpa only [map_zero] using controlled_point ι hwB 0
    have hR₀ : Controlled q ι (2 * d + 1) (fun n ↦ lineTr R n 0) := by
      simpa only [map_zero] using controlled_point ι hwR 0
    rw [show 2 * (↑(d + 1 : ℕ) : ℝ) = 2 * d + 1 + 1 by push_cast; ring,
      add_sub_cancel_right]
    refine ⟨W, _, _, isGeometricallyIrreducible_fourierPartner hψ hiR hW,
      pure_fourierPartner hψ (isIrreducibleLisse_of_geometricallyIrreducible hiR) hwR hW,
      hR₀.add ι (ha.gauss ι hq hg), (hb.add ι hB₀).gauss ι hq hg, ?_⟩
    intro n hn z
    rw [es n hn z, ← KatzMC.affineLineTraceFunction_fourierPartner hW hn, sub_eq_add_neg,
      ← neg_mul]

omit [DecidableEq K] in
/-- The additive Fourier construction on every nonzero fibre. After Gauss
normalization, the main term is a geometrically irreducible middle extension.
The constant and quadratic corrections have strictly lower weight. -/
theorem phase_fourier_decomposition (hq : q % 4 = 1) (d : ℕ) :
    ∃ (u : E) (P : LisseOnDenseOpen K 2) (A B : FrobeniusModule.{1} E),
      ‖ι u‖ = Real.sqrt q ∧ P.sheaf.IsGeometricallyIrreducible ∧
      P.sheaf.IsPunctuallyPureOfWeight ι (2 * d) ∧
      A.HasWeightsAtMost ι q (2 * d - 1) ∧ B.HasWeightsAtMost ι q (2 * d - 1) ∧
      ∀ n : ℕ, n ≠ 0 → ∀ [Fintype (Ext n)] [DecidableEq (Ext n)] (z : (Ext n)ˣ),
        (-(u ^ n)) ^ d * (phaseSum (quadraticChar (Ext n)) d z : E) =
          P.directImage.affineLineTraceFunction n z.val +
            LinearMap.trace E _ (A.frobeniusEnd ^ n) +
            LinearMap.trace E _ (B.frobeniusEnd ^ n) * sχ z.val := by
  obtain ⟨ψ, hψ⟩ := AddChar.exists_ne_one_of_isAlgClosed K E (by
    rw [ringChar.eq_zero]
    exact (CharP.char_is_prime K (ringChar K)).ne_zero.symm)
  obtain ⟨g, hg⟩ := gauss_data ι hq hψ
  obtain ⟨P, a, b, hi, hw, ⟨A, ha, ea⟩, ⟨B, hb, eb⟩, e⟩ := decompose ι hq hg d
  refine ⟨-g 1, P, A, B, by rw [map_neg, norm_neg, gauss_norm ι hq hg], hi, hw, ha, hb, ?_⟩
  intro n hn i j z
  cases Subsingleton.elim i (extensionFintype K n)
  cases Subsingleton.elim j (extensionDecidableEq K n)
  rw [← hg.powers, neg_neg, ← ea, ← eb]
  exact e n hn z

omit [DecidableEq K] in
private lemma phase_model_pos (hq : q % 4 = 1) (d : ℕ) :
    ∃ M : FrobeniusModule.{1} E, M.HasWeightsAtMost ι q (-1) ∧
      ∀ n : ℕ, n ≠ 0 →
        (phasePower K ι (↑(d + 1 : ℕ))).traceFunction n (gmPoint K n 1) =
          (-1 : E) ^ d * LinearMap.trace E _ (M.frobeniusEnd ^ n) := by
  obtain ⟨u, P, A, B, hu, _, hw, ha, hb, e⟩ := phase_fourier_decomposition ι hq d
  have hp : Controlled q ι (2 * d) (fun n ↦ lineTr P n 1) := by
    simpa only [map_one] using controlled_point ι hw 1
  have hA : Controlled q ι (2 * d) (fun n ↦ LinearMap.trace E _ (A.frobeniusEnd ^ n)) :=
    ⟨A, ha.mono Fintype.card_pos (by linarith), fun _ ↦ rfl⟩
  have hB : Controlled q ι (2 * d) (fun n ↦ LinearMap.trace E _ (B.frobeniusEnd ^ n)) :=
    ⟨B, hb.mono Fintype.card_pos (by linarith), fun _ ↦ rfl⟩
  obtain ⟨M, hm, em⟩ := (hp.add ι hA).add ι hB
  let c := (halfTwist K 2 ι : E) ^ (d + 1) / u ^ d
  have hg₁ : u ≠ 0 := by
    intro he
    rw [he, map_zero, norm_zero] at hu
    exact (by positivity : 0 < Real.sqrt q).ne hu
  have hc : c ≠ 0 := div_ne_zero (pow_ne_zero _ (halfTwist K 2 ι).ne_zero) (pow_ne_zero _ hg₁)
  refine ⟨M.rescale c, rescale_weight ι hm hc ?_, ?_⟩
  · rw [show (2 * (d : ℝ)) / 2 = d by ring, Real.rpow_natCast, neg_div,
      Real.rpow_neg (by positivity : (0 : ℝ) ≤ q), ← Real.sqrt_eq_rpow]
    unfold c
    rw [map_div₀, map_pow, map_pow, norm_div, norm_pow, norm_pow,
      map_halfTwist, hu, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), pow_succ, inv_pow,
      show (q : ℝ) ^ d = ((Real.sqrt q) ^ d) ^ 2 by
        rw [← pow_mul, mul_comm d, pow_mul, Real.sq_sqrt (by positivity)]]
    have : 0 < Real.sqrt q := by positivity
    field_simp
  intro n hn
  have he := e n hn (1 : (Ext n)ˣ)
  simp only [Units.val_one, map_one, Int.cast_one, mul_one] at he
  dsimp only [lineTr] at em
  rw [traceFunction_phasePower K ι hn, FrobeniusModule.trace_frobeniusEnd_rescale_pow _ hc,
    ← em, ← he]
  unfold c
  rw [div_pow, ← pow_mul u, mul_comm d n, pow_mul u, ← neg_one_mul (u ^ n), mul_pow]
  field_simp
  rw [← pow_mul, mul_comm d 2, pow_mul]
  simp

omit [DecidableEq K] in
/-- One Frobenius module for all extension degrees. Its trace is the signed
alternating trace of the actual convolution at one. Interpolation at degree zero
gives its exact dimension, without asserting vanishing in the derived category. -/
theorem phase_stalk_model (hq : q % 4 = 1) (d : ℕ) :
    ∃ M : FrobeniusModule.{1} E, M.HasWeightsAtMost ι q (-1) ∧
      Module.finrank E M.carrier = d ∧
      ∀ n : ℕ, (phasePower K ι (↑(d + 1 : ℕ))).traceFunction n (gmPoint K n 1) =
        (-1 : E) ^ d * LinearMap.trace E _ (M.frobeniusEnd ^ n) := by
  obtain ⟨M, hw, he⟩ := phase_model_pos ι hq d
  obtain ⟨s, hs, h₀, h⟩ := series_stalk (phasePower K ι (↑(d + 1 : ℕ)))
  have hz := hs.eq_zero
    ((Series.trace M (R := ⊤) (fun _ _ ↦ trivial)).scale ((-1 : E) ^ d))
    (fun n hn ↦ (h n).trans (he n hn))
  refine ⟨M, hw, ?_, fun n ↦ ?_⟩
  · rw [h₀, stalkEuler_phasePower, pow_zero, LinearMap.trace_one, Int.cast_mul,
      Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast] at hz
    exact Nat.cast_injective (R := E)
      (mul_left_cancel₀ (pow_ne_zero d (by norm_num : (-1 : E) ≠ 0)) hz.symm)
  by_cases hn : n = 0
  · exact hn ▸ ((h 0).symm.trans hz)
  exact he n hn

omit [DecidableEq K] in
private lemma phase_realizes_exact (hq : q % 4 = 1) (j : ℤ) (hj : j ≠ 0) :
    RealizesAtOne ι (trace ι (phasePower K ι j)) (j.natAbs - 1) := by
  classical
  obtain ⟨d, hd⟩ : ∃ d, j.natAbs = d + 1 := ⟨j.natAbs - 1, by omega⟩
  obtain ⟨M, hw, hr, he⟩ := phase_stalk_model ι hq d
  refine ⟨M, hw, by omega, ?_⟩
  have ht : trace ι (phasePower K ι j) 1 =
      trace ι (phasePower K ι (↑(d + 1 : ℕ))) 1 := by
    rw [trace_phasePower_one, trace_phasePower_one, hd, Int.natAbs_natCast]
  rw [ht, trace, gmBasePoint, map_one, he, pow_one, map_mul, map_pow, map_neg, map_one,
    norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

omit [DecidableEq K] in
/-- All nonzero powers, with one less than the original rank budget. -/
theorem norm_phasePower_one (hq : q % 4 = 1) (j : ℤ) (hj : j ≠ 0) :
    ‖trace ι (phasePower K ι j) 1‖ ≤ ((j.natAbs : ℝ) - 1) / Real.sqrt q := by
  simpa only [Nat.cast_sub (show 1 ≤ j.natAbs by omega), Nat.cast_one] using
    (phase_realizes_exact ι hq j hj).bound ι

omit [DecidableEq K] in
/-- The phase part of the Mellin marginal needs no geometric hypothesis. -/
theorem phase_realizesAtOne_unconditional (hq : q % 4 = 1) (j : ℤ) (hj : j ≠ 0) :
    RealizesAtOne ι (trace ι (phasePower K ι j)) j.natAbs := by
  obtain ⟨M, hw, hr, he⟩ := phase_realizes_exact ι hq j hj
  exact ⟨M, hw, hr.trans (Nat.sub_le _ _), he⟩

end FourierInduction

section Reduction

omit [DecidableEq K] in
/-- Unconditional identity estimate for all phases, all moments of total degree
at most two, and one Legendre factor with phase of absolute degree two. -/
theorem realizesAtOne_low (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    (hne : m ≠ 0 ∨ n ≠ 0 ∨ j ≠ 0)
    (hl : m + n = 0 ∨ (m + n = 1 ∧ j.natAbs ≤ 2) ∨ (m + n = 2 ∧ j = 0)) :
    RealizesAtOne ι (T m n j) (rankBound m n j) := by
  rcases hl with h | ⟨h, hj⟩ | ⟨h, rfl⟩
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp h
    have ht : (T 0 0 j) = trace ι (phasePower K ι j) := by
      funext x
      simp [marginalTerms, chebyshev, sumTrace]
    rw [ht, rankBound_phase]
    exact phase_realizesAtOne_unconditional ι hq j (by omega)
  · exact realizesAtOne_first_phase ι hq m n j h hj
  exact realizesAtOne_second ι hq m n h

/-- Only the ordered, higher mixed cases remain.
The constant is fixed before choosing the field. -/
structure MiddleConvolutionWithError (K : Type) [Field K] [Fintype K]
    [Fact (ringChar K ≠ 2)] (ι : PadicAlgCl 2 →+* ℂ) (C : ℝ) : Prop where
  mixed : ∀ (m n : ℕ) (j : ℤ), n ≤ m → 0 ≤ j → 0 < m →
    (m + n = 1 → 2 < j) → (m + n = 2 → 0 < j) →
    (rankBound m n j : ℝ) + C * D m n < D m n * Real.sqrt (Fintype.card K) →
    Nonempty (MiddleWithError K ι C m n j)

variable {C : ℝ}

omit [DecidableEq K] in
private lemma ordered_bound (hq : q % 4 = 1) (hc : 0 ≤ C)
    (H : MiddleConvolutionWithError K ι C) (m n : ℕ) (j : ℤ) (hn : n ≤ m) (hj : 0 ≤ j)
    (hne : m ≠ 0 ∨ n ≠ 0 ∨ j ≠ 0) :
    ‖(T m n j) 1‖ ≤ ((rankBound m n j : ℝ) + C * D m n) / Real.sqrt q := by
  classical
  by_cases hb : D m n * Real.sqrt q ≤ (rankBound m n j : ℝ) + C * D m n
  · exact (norm_one_le_of_mellinTransform
      (norm_mellinTransform_marginalTerms_le ι hq m n j)).trans
      ((le_div_iff₀ (by positivity)).mpr hb)
  by_cases hl : m + n = 0 ∨ (m + n = 1 ∧ j.natAbs ≤ 2) ∨ (m + n = 2 ∧ j = 0)
  · exact ((realizesAtOne_low ι hq m n j hne hl).bound ι).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.sqrt_nonneg _))
  obtain ⟨H'⟩ := H.mixed m n j hn hj (by omega) (by omega) (by omega) (lt_of_not_ge hb)
  exact H'.bound ι

omit [DecidableEq K] in
theorem norm_sumTrace_of_middle_with_error (hq : q % 4 = 1) (hc : 0 ≤ C)
    (H : MiddleConvolutionWithError K ι C) (m n : ℕ) (j : ℤ) (hne : m ≠ 0 ∨ n ≠ 0 ∨ j ≠ 0) :
    ‖(T m n j) 1‖ ≤ ((rankBound m n j : ℝ) + C * D m n) / Real.sqrt q := by
  have h (i : ℤ) (hi : 0 ≤ i) (ha : m ≠ 0 ∨ n ≠ 0 ∨ i ≠ 0) :
      ‖(T m n i) 1‖ ≤ ((rankBound m n i : ℝ) + C * D m n) / Real.sqrt q := by
    rcases le_total n m with hn | hn
    · exact ordered_bound ι hq hc H m n i hn hi ha
    rw [sumTrace_marginalTerms_comm ι hq, rankBound_comm, mul_comm (m + 1 : ℝ)]
    exact ordered_bound ι hq hc H n m i hn hi (by omega)
  rcases le_total 0 j with hj | hj
  · exact h j hj hne
  rw [← sumTrace_marginalTerms_neg ι hq m n j,
    show rankBound m n j = rankBound m n (-j) by simp [rankBound]]
  exact h (-j) (by omega) (by omega)

open Polynomial Chebyshev

/-- Mellin inversion with an explicit allowance for discarded terms, at a single triple. -/
theorem norm_admissible_marginal_le [Fintype (MulChar K ℂ)] [DecidableEq (MulChar K ℂ)]
    (hq : q % 4 = 1) (hc : 0 ≤ C) (m n : ℕ) (j : ℤ)
    (hid : 24 * (1 + C) * (1 + |(j : ℝ)| + m * (m + 2 : ℝ) + n * (n + 2 : ℝ)) <
      Real.sqrt q → ‖(T m n j) 1‖ ≤ ((rankBound m n j : ℝ) + C * D m n) / Real.sqrt q)
    (ha : (Finset.univ.filter (fun η : MulChar K ℂ ↦ η ^ 4 ≠ 1)).Nonempty) :
    let adm := Finset.univ.filter (fun η : MulChar K ℂ ↦ η ^ 4 ≠ 1)
    ‖(adm.card : ℂ)⁻¹ * ∑ η ∈ adm,
      (U ℂ m).eval (mellinSignedSum K hq η / 2) *
      (U ℂ n).eval (mellinSignedSum K hq (η * χ) / 2) * jacobiPhase K hq η ^ j‖ ≤
      24 * (1 + C) * (D m n * (1 + |(j : ℝ)| + m * (m + 2 : ℝ) + n * (n + 2 : ℝ))) /
        Real.sqrt q := by
  intro adm
  have hs : (∑ η ∈ adm,
      (U ℂ m).eval (mellinSignedSum K hq η / 2) *
      (U ℂ n).eval (mellinSignedSum K hq (η * χ) / 2) * jacobiPhase K hq η ^ j) =
      ∑ η ∈ adm, mellinTransform (T m n j) η := by
    refine Finset.sum_congr rfl fun η hη ↦ ?_
    rw [mellinTransform_marginalTerms,
      mellinTransform_phasePower_of_admissible ι η hq j (Finset.mem_filter.mp hη).2,
      mellinSignedSum_eq_traceFunction ι, mellinSignedSum_eq_traceFunction ι]
    rfl
  rw [hs]
  by_cases hb : 24 * (1 + C) * (1 + |(j : ℝ)| + m * (m + 2 : ℝ) + n * (n + 2 : ℝ)) <
      Real.sqrt q
  swap
  · have ht : ‖∑ η ∈ adm, mellinTransform (T m n j) η‖ ≤ adm.card * D m n := by
      apply (norm_sum_le _ _).trans
      simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum
        (fun η (_ : η ∈ adm) ↦ norm_mellinTransform_marginalTerms_le ι hq m n j η)
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hd : 0 < (adm.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ha)
    refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
    rw [inv_mul_cancel_left₀ hd.ne', le_div_iff₀ (by positivity), mul_left_comm (24 * _)]
    exact mul_le_mul_of_nonneg_left (le_of_not_gt hb) (by positivity)
  specialize hid hb
  refine (norm_admissible_mean_le (T m n j) (by positivity) (by positivity) hid
    (fun η _ ↦ norm_mellinTransform_marginalTerms_le ι hq m n j η) ha).trans ?_
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [mul_assoc 24]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have h1 : 0 ≤ (m : ℝ) * (m + 2) := by positivity
  have h2 : 0 ≤ (n : ℝ) * (n + 2) := by positivity
  have h3 : 0 ≤ C * (|(j : ℝ)| + m * (m + 2 : ℝ) + n * (n + 2 : ℝ)) := by positivity
  calc
    _ ≤ D m n + (D m n * (|(j : ℝ)| + (m * (m + 2 : ℝ) + n * (n + 2 : ℝ)) / 3) +
        C * D m n) := by gcongr; exact rankBound_le m n j
    _ = D m n * (1 + (|(j : ℝ)| + (m * (m + 2 : ℝ) + n * (n + 2 : ℝ)) / 3 + C)) := by
      ring
    _ ≤ _ := by
      rw [mul_left_comm (1 + C)]
      exact mul_le_mul_of_nonneg_left (by linarith only [h1, h2, h3]) (by positivity)

omit [Fact (ringChar K ≠ 2)] in
/-- The marginal in the unconditional ranges, with the four exceptional
characters removed. For large degrees the triangle inequality suffices. -/
theorem norm_admissible_marginal_unconditional [Fintype (MulChar K ℂ)] [DecidableEq (MulChar K ℂ)]
    (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) (hne : m ≠ 0 ∨ n ≠ 0 ∨ j ≠ 0)
    (hl : m + n = 0 ∨ (m + n = 1 ∧ j.natAbs ≤ 2) ∨ (m + n = 2 ∧ j = 0) ∨
      Real.sqrt q ≤ 24 * (1 + |(j : ℝ)| + m * (m + 2 : ℝ) + n * (n + 2 : ℝ)))
    (ha : (Finset.univ.filter (fun η : MulChar K ℂ ↦ η ^ 4 ≠ 1)).Nonempty) :
    let adm := Finset.univ.filter (fun η : MulChar K ℂ ↦ η ^ 4 ≠ 1)
    ‖(adm.card : ℂ)⁻¹ * ∑ η ∈ adm,
      (U ℂ m).eval (mellinSignedSum K hq η / 2) *
      (U ℂ n).eval (mellinSignedSum K hq (η * χ) / 2) * jacobiPhase K hq η ^ j‖ ≤
      24 * (D m n * (1 + |(j : ℝ)| + m * (m + 2 : ℝ) + n * (n + 2 : ℝ))) /
        Real.sqrt q := by
  let : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  obtain ⟨e⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  suffices h : 24 * (1 + |(j : ℝ)| + m * (m + 2 : ℝ) + n * (n + 2 : ℝ)) < Real.sqrt q →
      ‖sumTrace e (marginalTerms K e m n j) 1‖ ≤ (rankBound m n j : ℝ) / Real.sqrt q by
    simpa only [add_zero, mul_one] using
      norm_admissible_marginal_le e hq (le_refl 0) m n j
        (by simpa only [add_zero, zero_mul, mul_one] using h) ha
  intro h
  have := h.not_ge
  exact (realizesAtOne_low e hq m n j hne (by tauto)).bound e

/-- A single uniform error constant suffices across all fields and degrees. -/
theorem mellin_marginal_of_middle_with_error (hc : 0 ≤ C)
    (h : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F % 4 = 1),
      letI : Fact (ringChar F ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
      ∃ e : PadicAlgCl 2 →+* ℂ, MiddleConvolutionWithError F e C) :
    Mellin.MellinMarginalStmt := by
  refine ⟨24 * (1 + C), by positivity, ?_⟩
  intro F _ _ _ hq
  let : Fact (ringChar F ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  obtain ⟨e, he⟩ := h F hq
  let : Fintype (MulChar F ℂ) := Fintype.ofFinite _
  let : DecidableEq (MulChar F ℂ) := Classical.decEq _
  intro _ _ adm ha m n j hne _
  exact norm_admissible_marginal_le e hq hc m n j
    (fun _ ↦ norm_sumTrace_of_middle_with_error e hq hc he m n j hne) ha

/-- The same uniform discrepancy gives the joint polynomial law. -/
theorem pure_mellin_law_of_middle_with_error (hc : 0 ≤ C)
    (h : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F % 4 = 1),
      letI : Fact (ringChar F ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
      ∃ e : PadicAlgCl 2 →+* ℂ, MiddleConvolutionWithError F e C) :
    ∀ (f : MvPolynomial (Fin 3) ℂ), ∃ C : ℝ, 0 < C ∧
      ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K]
        (hq : Fintype.card K % 4 = 1),
        let _ : Fintype (MulChar K ℂ) := Fintype.ofFinite _
        let _ : DecidableEq (MulChar K ℂ) := Classical.decEq _
        let adm : Finset (MulChar K ℂ) := Finset.univ.filter (fun η ↦ η ^ 4 ≠ 1)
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
          C / Real.sqrt (Fintype.card K : ℝ) :=
  Mellin.pure_mellin_law_of_marginal
    (mellin_marginal_of_middle_with_error hc h)

end Reduction

end Paley.Arithmetic.MellinMultConv
