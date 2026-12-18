/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinMixedMiddle
import all Paley.Arithmetic.MellinMixedMiddle
import all Paley.Arithmetic.MellinPhaseAndMixed
import all Paley.Arithmetic.MellinMultConv

/-!
# The quadratic band of mixed Mellin moments

For two Legendre factors the trace at the identity is a pairing.
`sumTrace_marginalTerms_two_eq_pairing` and `sumTrace_marginalTerms_cross_eq_pairing`
pair the Legendre kernel, with or without the quadratic twist, with the object of
one Legendre factor and `j` Jacobi factors. For `(2,0,j)` the convolution unit in
the Chebyshev polynomial contributes the phase trace.

The Legendre kernel is the cubic sum times the character at the complement, and
the cubic sum is two quadratic middle convolution steps applied to a point mass.
`bandPairing_eq_chiStep` therefore writes the band as the value at one of two such
steps, applied to the first object twisted at zero and at one. Numerically
there is no linear identity reducing the band with `|j| ≥ 2` to known moments,
as there is for `|j| = 1`. The geometric input still missing is a rank bound for
the first convolution after the twist at one.

`MiddleWithError.ofNormLe` shows that a direct bound gives a middle piece with
error. With it, `remainingMixedMiddle_of_high` replaces the band in
`RemainingMixedMiddle` by the pairing bound `QuadraticBand`, leaving
`RemainingMixedHigh` with at least three Legendre factors.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

open AlgebraicGeometry

namespace Paley.Arithmetic.MellinMultConv

open QuadraticKummer LegendreSymPower MellinSheaf LegendreSheaf TameCurveBound
open WeilSheaf FiniteField QuadraticGauss NecklaceMC FourierGeom MellinModTwoEuler
open NecklaceSealing

variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
  (ι : PadicAlgCl 2 →+* ℂ)

local notation "q" => Fintype.card K
local notation "E" => PadicAlgCl 2
local notation "T" m:max n:max j:max => sumTrace ι (marginalTerms K ι m n j)
local notation "D" m:max n:max => ((m + 1 : ℝ) * (n + 1 : ℝ))

section Packaging

/-- The zero Frobenius module. -/
def zeroModule : FrobeniusModule.{1} E := scalarModule (1 : E) one_ne_zero 0

theorem finrank_zeroModule : Module.finrank E zeroModule.carrier = 0 :=
  finrank_scalarModule _ _ 0

instance : Subsingleton zeroModule.carrier :=
  Module.finrank_zero_iff.mp finrank_zeroModule

/-- The zero subquotient of any Frobenius module. -/
def zeroPiece (V : FrobeniusModule.{1} E) : MiddlePiece V where
  sub := zeroModule
  piece := zeroModule
  inc := 0
  proj := LinearMap.id
  inc_comm _ := by rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  proj_comm _ := rfl
  inj _ _ _ := Subsingleton.elim _ _
  surj := Function.surjective_id

theorem trace_zeroModule : LinearMap.trace E _ zeroModule.frobeniusEnd = 0 := by
  rw [Subsingleton.elim zeroModule.frobeniusEnd 0, map_zero]

variable {m n : ℕ} {j : ℤ} {C C' : ℝ}

/-- A direct bound is itself a middle piece with error, taking the zero subquotient. -/
def MiddleWithError.ofNormLe (h : ‖(T m n j) 1‖ ≤ C * D m n / Real.sqrt q) :
    MiddleWithError K ι C m n j where
  middle := zeroPiece _
  rank := by
    change Module.finrank E zeroModule.carrier ≤ _
    rw [finrank_zeroModule]
    exact Nat.zero_le _
  sign := 1
  unit := by simp
  error := by
    change ‖_ - 1 * ι (LinearMap.trace E _ zeroModule.frobeniusEnd)‖ ≤ _
    rwa [trace_zeroModule, map_zero, mul_zero, sub_zero]

/-- The error constant may always be enlarged. -/
def MiddleWithError.mono (hc : C ≤ C') (H : MiddleWithError K ι C m n j) :
    MiddleWithError K ι C' m n j :=
  { H with
    error := H.error.trans (by gcongr) }

end Packaging

section Band

variable [DecidableEq K]

local notation "χ" => MulChar.ringHomComp (quadraticChar K) (Int.castRingHom ℂ)
local notation "N" => trace ι (Kernel.extend (legendreKernel K 2 ι))

/-- The object with one Legendre factor and the phase power. -/
abbrev firstObject (j : ℤ) : Kˣ → ℂ := trace ι (rawProduct K ι 1 0 j)

omit [Fact (ringChar K ≠ 2)] in
private lemma conv_one_inv (f g : Kˣ → ℂ) : conv f g 1 = ∑ x, f x⁻¹ * g x := by
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun x ↦ ?_
  rw [Equiv.inv_apply, inv_inv, one_mul]

theorem trace_rawProduct_first (j : ℤ) :
    firstObject ι j = conv N (trace ι (phasePower K ι j)) := by
  simp [firstObject, rawProduct, iteratedMultConv, trace_multConv]

/-- With two equal Legendre factors one copy pairs with the first object.
The convolution unit in the Chebyshev polynomial contributes the phase trace. -/
theorem sumTrace_marginalTerms_two_eq_pairing (hq : q % 4 = 1) (j : ℤ) :
    (T 2 0 j) 1 = ∑ x : Kˣ, N x * firstObject ι j x - trace ι (phasePower K ι j) 1 := by
  change ((1 : ℤ) : ℂ) * trace ι (multConv (legendreKernel K 2 ι)
    (multConv (legendreKernel K 2 ι) (phasePower K ι j))) 1 +
    (((-1 : ℤ) : ℂ) * trace ι (phasePower K ι j) 1 + 0) = _
  rw [trace_multConv, trace_multConv, ← trace_rawProduct_first, conv_one_inv]
  simp only [trace_legendreKernel_inv ι hq, Int.cast_one, one_mul, Int.cast_neg, neg_one_mul,
    add_zero, sub_eq_add_neg]

/-- With one factor of each kind the twisted factor pairs with the first object. -/
theorem sumTrace_marginalTerms_cross_eq_pairing (hq : q % 4 = 1) (j : ℤ) :
    (T 1 1 j) 1 = ∑ x : Kˣ, χ x.val * N x * firstObject ι j x := by
  change ((1 : ℤ) : ℂ) * trace ι (multConv (legendreKernel K 2 ι)
    (multConv (quadTwist (legendreKernel K 2 ι)) (phasePower K ι j))) 1 + 0 = _
  rw [trace_multConv, trace_multConv, Int.cast_one, one_mul, add_zero, ← conv_assoc,
    conv_comm N, conv_assoc, ← trace_rawProduct_first, conv_one_inv]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [trace_quadTwist, trace_legendreKernel_inv ι hq, Units.val_inv_eq_inv_val, chi_inv]

/-- The Legendre kernel, twisted by a power of the quadratic character,
paired with the first object. -/
def bandPairing (K : Type) [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
    (ι : PadicAlgCl 2 →+* ℂ) (c : ℕ) (j : ℤ) : ℂ :=
  ∑ x : Kˣ, (MulChar.ringHomComp (quadraticChar K) (Int.castRingHom ℂ)) x.val ^ c *
    trace ι (Kernel.extend (legendreKernel K 2 ι)) x * firstObject ι j x

theorem sumTrace_marginalTerms_two_eq_bandPairing (hq : q % 4 = 1) (j : ℤ) :
    (T 2 0 j) 1 = bandPairing K ι 0 j - trace ι (phasePower K ι j) 1 := by
  rw [sumTrace_marginalTerms_two_eq_pairing ι hq]
  simp [bandPairing]

theorem sumTrace_marginalTerms_cross_eq_bandPairing (hq : q % 4 = 1) (j : ℤ) :
    (T 1 1 j) 1 = bandPairing K ι 1 j := by
  rw [sumTrace_marginalTerms_cross_eq_pairing ι hq]
  simp [bandPairing]

end Band

section Chain

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {R : Type} [CommRing R]

local notation "sχ" x:max => (quadraticChar F x : R)

/-- One step of quadratic middle convolution on functions: twist by the
character, then convolve additively with it. -/
def chiStep (v : F → R) (z : F) : R := ∑ x : F, sχ x * v x * sχ (z - x)

/-- The cubic character sum of the Legendre family, with values in `R`. -/
def cubicSum (x : F) : R := ∑ t : F, sχ (t * (t - 1) * (t - x))

private lemma chi_pow_add_two (x : F) (c : ℕ) : sχ x ^ (c + 2 + 2) = sχ x ^ (c + 2) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [pow_add, show sχ x ^ 2 = 1 by rw [← Int.cast_pow, quadraticChar_sq_one hx, Int.cast_one],
    mul_one]

/-- The cubic sum is the value at one of two steps applied to a point mass,
so pairing with it is the value at one of two steps. -/
theorem sum_cubicSum_mul_eq_chiStep (hF : Fintype.card F % 4 = 1) (c : ℕ) (f : F → R) :
    ∑ x : F, sχ x ^ (c + 2) * sχ (1 - x) * cubicSum x * f x =
      chiStep (chiStep (fun x ↦ sχ x ^ (c + 3) * sχ (1 - x) * f x)) 1 := by
  have hc (x : F) : cubicSum x = ∑ y : F, sχ y * sχ (x - y) * sχ (1 - y) := by
    unfold cubicSum
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [show y * (y - 1) * (y - x) = y * (x - y) * (1 - y) by ring, map_mul, map_mul,
      Int.cast_mul, Int.cast_mul]
  simp only [hc, chiStep, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  have h := chi_pow_add_two (R := R) x c
  have hy : sχ (y - x) = sχ (x - y) := by
    rw [Basic.quadraticChar_sub_comm hF]
  rw [hy]
  linear_combination (-(sχ y * sχ (x - y) * sχ (1 - y) * sχ (1 - x) * f x)) * h

end Chain

section BandChain

variable [DecidableEq K]

local notation "χ" => MulChar.ringHomComp (quadraticChar K) (Int.castRingHom ℂ)
local notation "sχ" x:max => (quadraticChar K x : ℂ)

/-- Extension by zero from the units to the field. -/
def extendUnits (f : Kˣ → ℂ) (x : K) : ℂ := if h : x = 0 then 0 else f (Units.mk0 x h)

omit [Fact (ringChar K ≠ 2)] in
private lemma sum_units_eq (f : K → ℂ) (h : f 0 = 0) : ∑ x : Kˣ, f x.val = ∑ x : K, f x := by
  refine Fintype.sum_of_injective Units.val Units.val_injective _ _ (fun x hx ↦ ?_) fun _ ↦ rfl
  have hz : x = 0 := by
    by_contra h'
    exact hx ⟨Units.mk0 x h', rfl⟩
  rw [hz, h]

/-- The quadratic band is the value at one of two quadratic middle convolution
steps, applied to the first object twisted at zero and at one. -/
theorem bandPairing_eq_chiStep (hq : q % 4 = 1) (c : ℕ) (j : ℤ) :
    bandPairing K ι c j = (q : ℂ)⁻¹ * chiStep (chiStep (fun x : K ↦
      sχ x ^ (c + 3) * sχ (1 - x) * extendUnits (firstObject ι j) x)) 1 := by
  rw [← sum_cubicSum_mul_eq_chiStep hq, Finset.mul_sum, bandPairing,
    ← sum_units_eq (fun x : K ↦ (q : ℂ)⁻¹ * (sχ x ^ (c + 2) * sχ (1 - x) * cubicSum x *
      extendUnits (firstObject ι j) x)) (by simp)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hu : sχ x.val ^ 2 = 1 := by
    rw [← Int.cast_pow, quadraticChar_sq_one x.ne_zero, Int.cast_one]
  have hc : cubicSum (R := ℂ) x.val = cubic x.val := by
    simp [cubicSum, cubic, MulChar.ringHomComp_apply]
  have he : extendUnits (firstObject ι j) x.val = firstObject ι j x := by
    simp [extendUnits, x.ne_zero]
  rw [trace_legendreKernel, hc, he, pow_add, hu, mul_one]
  simp only [MulChar.ringHomComp_apply, eq_intCast]
  field_simp

end BandChain

section Residual

/-- What remains of the comparison problem once the quadratic band is replaced
by the pairing. Only products with at least three Legendre factors are left. -/
structure RemainingMixedHigh (K : Type) [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
    (ι : PadicAlgCl 2 →+* ℂ) (C : ℝ) : Prop where
  mixed : ∀ (m n : ℕ) (j : ℤ), n ≤ m → 0 ≤ j → 3 ≤ m + n →
    24 * (1 + C) * marginalCost m n j < Real.sqrt (Fintype.card K) →
    Nonempty (MiddleWithError K ι (C * marginalCost m n j) m n j)

/-- The bound for the two pairings in the quadratic band with phase at least two. -/
structure QuadraticBand (K : Type) [Field K] [Fintype K] [DecidableEq K]
    [Fact (ringChar K ≠ 2)] (ι : PadicAlgCl 2 →+* ℂ) (C : ℝ) : Prop where
  pairing : ∀ (c j : ℕ), c ≤ 1 → 2 ≤ j →
    ‖bandPairing K ι c j‖ ≤ C * (1 + j) / Real.sqrt (Fintype.card K)

variable [DecidableEq K] {C : ℝ}

private lemma band_two (hq : q % 4 = 1) (hC : 0 ≤ C) (k : ℕ) (hk : 2 ≤ k)
    (hb : ‖bandPairing K ι 0 k‖ ≤ C * (1 + k) / Real.sqrt q) :
    ‖(T 2 0 k) 1‖ ≤ (C + 1) * marginalCost 2 0 k * D (2 : ℕ) (0 : ℕ) / Real.sqrt q := by
  rw [sumTrace_marginalTerms_two_eq_bandPairing ι hq]
  have hp := norm_phasePower_one ι hq (k : ℤ) (by omega)
  refine (norm_sub_le _ _).trans ((add_le_add hb hp).trans ?_)
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have hk' : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  simp only [marginalCost, Int.cast_natCast, Int.natAbs_natCast, abs_of_nonneg hk']
  push_cast
  nlinarith [mul_nonneg hC hk']

private lemma band_cross (hq : q % 4 = 1) (hC : 0 ≤ C) (k : ℕ)
    (hb : ‖bandPairing K ι 1 k‖ ≤ C * (1 + k) / Real.sqrt q) :
    ‖(T 1 1 k) 1‖ ≤ (C + 1) * marginalCost 1 1 k * D (1 : ℕ) (1 : ℕ) / Real.sqrt q := by
  rw [sumTrace_marginalTerms_cross_eq_bandPairing ι hq]
  refine hb.trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have hk' : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  simp only [marginalCost, Int.cast_natCast, abs_of_nonneg hk']
  push_cast
  nlinarith [mul_nonneg hC hk']

/-- The pairing bound and the cases with three or more Legendre factors give
the full comparison problem, with the constant raised by one. -/
theorem remainingMixedMiddle_of_high (hq : q % 4 = 1) (hC : 0 ≤ C)
    (H : RemainingMixedHigh K ι C) (B : QuadraticBand K ι C) :
    RemainingMixedMiddle K ι (C + 1) := by
  refine ⟨fun m n j hnm hj h2 hband hs ↦ ?_⟩
  have hp : 0 ≤ marginalCost m n j := by unfold marginalCost; positivity
  by_cases h3 : 3 ≤ m + n
  · have hs' : 24 * (1 + C) * marginalCost m n j < Real.sqrt q :=
      lt_of_le_of_lt (by gcongr; linarith) hs
    obtain ⟨M⟩ := H.mixed m n j hnm hj h3 hs'
    exact ⟨M.mono ι (by nlinarith)⟩
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hj
  have hk : 2 ≤ k := by have := hband (by omega); omega
  rcases (by omega : m = 2 ∧ n = 0 ∨ m = 1 ∧ n = 1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨MiddleWithError.ofNormLe ι
      (band_two ι hq hC k hk (B.pairing 0 k (by decide) hk))⟩
  exact ⟨MiddleWithError.ofNormLe ι (band_cross ι hq hC k (B.pairing 1 k le_rfl hk))⟩

/-- The marginal from the pairing bound and the cases with three or more
Legendre factors. -/
theorem mellin_marginal_of_high (hC : 0 ≤ C)
    (h : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F % 4 = 1),
      letI : Fact (ringChar F ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
      ∃ e : PadicAlgCl 2 →+* ℂ, RemainingMixedHigh F e C ∧ QuadraticBand F e C) :
    Mellin.MellinMarginalStmt :=
  mellin_marginal_of_remaining_mixed (C := C + 1) (by linarith) fun F _ _ _ hq ↦ by
    let : Fact (ringChar F ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
    obtain ⟨e, h₁, h₂⟩ := h F hq
    exact ⟨e, remainingMixedMiddle_of_high e hq hC h₁ h₂⟩

/-- The joint polynomial law under the same hypotheses. -/
theorem pure_mellin_law_of_high (hC : 0 ≤ C)
    (h : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F % 4 = 1),
      letI : Fact (ringChar F ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
      ∃ e : PadicAlgCl 2 →+* ℂ, RemainingMixedHigh F e C ∧ QuadraticBand F e C) :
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
  Mellin.pure_mellin_law_of_marginal (mellin_marginal_of_high hC h)

end Residual

end Paley.Arithmetic.MellinMultConv
