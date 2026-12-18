/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinCubicGoodTwistExclusion
public import Paley.Arithmetic.MellinDegreeFourAndOpen
public import Paley.Arithmetic.MellinAndOpenWordSealing
public import Paley.Arithmetic.MellinHigherDegree
public import Paley.Arithmetic.MellinSealing
public import Paley.Arithmetic.MellinMultConv
public import Paley.Arithmetic.MellinPhaseAndMixed
public import WeilConjectures.DeligneLaumon.Reduction.MixedWeightsIn
public import Paley.Arithmetic.NecklaceTwistedOrigin
import all Paley.Arithmetic.NecklaceTwistedOrigin
import WeilConjectures.DeligneLaumon.Reduction.RelativeAffineLine
import WeilConjectures.WeilSheaf.UnramifiedBoundaryPurity
import all Paley.Arithmetic.MellinCubicGoodTwistExclusion
import all Paley.Arithmetic.MellinDegreeFourAndOpen
import all Paley.Arithmetic.MellinAndOpenWordSealing
import all Paley.Arithmetic.MellinHigherDegree
import all Paley.Arithmetic.MellinSealing
import all Paley.Arithmetic.MellinMixedMiddle
import all Paley.Arithmetic.MellinPhaseAndMixed
import all Paley.Arithmetic.MellinMultConv

/-!
# The cubic index in characteristic three modulo four and integral weights

For fields of order $1$ modulo $4$ in characteristic $3$ modulo $4$, the cubic
index vanishes and every cubic marginal spectrum lies in the open unit disk.
These results are unconditional. Inversion kills the mixed cubic trace in odd
degrees over the prime field. Quadratic base change sends $z$ to $-z^2$, so
opposite roots contribute even multiplicity. The bound by one forces vanishing.

The second result is conditional. Suppose that for a lisse sheaf of weight zero
on a dense open of the affine line, the ordinary direct image to the projective
line has integral weights at all missing points, including infinity. Localization
and purity of middle cohomology then give integral weights on affine curves.
Fibrewise base change and induction on complexes give integral weights for all
raw products, in every degree and for every phase. This supplies both weight
conditions in the count reduction. The even-axis, sign and count bounds remain open.

Integral weights at ramified punctures and unconditional cubic vanishing in
characteristic $1$ modulo $4$ remain open here. The last theorem shows that a
nonzero index would force a ramified puncture of nonintegral negative weight
over the prime field.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

open AlgebraicGeometry

namespace Paley.Arithmetic.MellinMultConv

open FiniteField MellinSheaf MellinModTwoEuler NecklaceSealing WeilSheaf

variable {K : Type} [Field K] [Fintype K]

local notation "q" => Fintype.card K
local notation "E" => PadicAlgCl 2
local notation "L" n:max => galoisExtension K n
attribute [local instance] extensionFintype extensionDecidableEq

/-! ## The odd traces and quadratic base change -/

private lemma odd_pow_mod_four {p : ℕ} (hp : p % 4 = 3) (d : ℕ) :
    p ^ (2 * d + 1) % 4 = 3 := by
  have hs : p ^ 2 ≡ 1 [MOD 4] := by
    change p ^ 2 % 4 = 1
    rw [Nat.pow_mod, hp]
  rw [pow_succ, pow_mul]
  have h := (hs.pow d).mul_right p
  rw [one_pow, one_mul] at h
  exact Eq.trans h hp

variable [Fact (ringChar K ≠ 2)] (ι : E →+* ℂ)

section Inversion

variable [DecidableEq K]

local notation "χ" => MulChar.ringHomComp (quadraticChar K) (Int.castRingHom ℂ)
local notation "N" => trace ι (Kernel.extend (legendreKernel K 2 ι))
local notation "B" => trace ι (Kernel.extend (quadTwist (legendreKernel K 2 ι)))

omit [DecidableEq K] in
/-- Inversion negates the normalized kernel if minus one is a nonsquare. -/
theorem trace_legendreKernel_inv_of_card_three (hq : q % 4 = 3) (x : Kˣ) :
    N x⁻¹ = -N x := by
  classical
  have hm : χ (-1) = -1 := by
    rw [MulChar.ringHomComp_apply, quadraticChar_neg_one_iff_not_isSquare.mpr
      (by rw [FiniteField.isSquare_neg_one_iff]; exact not_not.mpr hq), map_neg, map_one]
  have hc : χ (1 - (x⁻¹).val) = -1 * χ (1 - x.val) * χ x.val := by
    rw [show 1 - (x⁻¹).val = -1 * (1 - x.val) * x.val⁻¹ by
      rw [neg_one_mul, neg_sub, sub_mul, mul_inv_cancel₀ x.ne_zero, one_mul,
        Units.val_inv_eq_inv_val], map_mul, map_mul, hm, chi_inv]
  rw [trace_legendreKernel, hc, cubic_inv, trace_legendreKernel]
  linear_combination -χ (1 - x.val) * cubic x.val / (q : ℂ) * chi_unit_sq x

omit [Fact (ringChar K ≠ 2)] in
private lemma inv_conv_sign (f g : Kˣ → ℂ) (a b : ℂ) (hf : ∀ x, f x⁻¹ = a * f x)
    (hg : ∀ x, g x⁻¹ = b * g x) (y : Kˣ) :
    conv f g y⁻¹ = a * b * conv f g y := by
  rw [conv, conv, Finset.mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun x ↦ ?_
  rw [Equiv.inv_apply, hf, ← mul_inv, hg]
  ring

omit [DecidableEq K] in
/-- The mixed cubic at phase zero vanishes for every field of order three modulo four. -/
theorem sumTrace_two_one_zero_of_card_three (hq : q % 4 = 3) :
    sumTrace ι (marginalTerms K ι 2 1 0) 1 = 0 := by
  classical
  have hn : ∀ x, N x⁻¹ = -1 * N x := by
    intro x
    rw [neg_one_mul, trace_legendreKernel_inv_of_card_three ι hq]
  have hb : ∀ x, B x⁻¹ = -1 * B x := by
    intro x
    rw [trace_quadTwist, trace_quadTwist, Units.val_inv_eq_inv_val, chi_inv, hn, mul_left_comm]
  have h := inv_conv_sign _ _ _ _ hn (inv_conv_sign _ _ _ _ hn hb) 1
  have h₁ := hb 1
  rw [inv_one] at h h₁
  have he : phasePower K ι 0 = unitComplex K 2 := rfl
  simp only [sumTrace, marginalTerms, chebyshev, prepend, negate, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.sum_cons, List.sum_nil, add_zero,
    Int.cast_neg, Int.cast_one, one_mul, trace_multConv, he, trace_unitComplex, conv_delta]
  linear_combination h / 2 - h₁ / 2

end Inversion

local notation "S" k:max => marginalSpectrum k ι 2 1 0

private lemma mixed_powers (i : ℕ) :
    powerEval i (S K) = momentSeq K ι 2 1 0 i :=
  (marginalSpectrum_powers ι 2 1 0 i).symm

private lemma odd_mixed_powers (hq : q % 4 = 3) (d : ℕ) :
    powerEval (2 * d + 1) (S K) = 0 := by
  have hi : 2 * d + 1 ≠ 0 := Nat.succ_ne_zero _
  have : Fact (ringChar (L (2 * d + 1)) ≠ 2) :=
    ⟨by rw [← Algebra.ringChar_eq K]; exact Fact.out⟩
  rw [mixed_powers, moment_ext ι hi, sumTrace_two_one_zero_of_card_three ι
    (by rw [ext_card hi]; exact odd_pow_mod_four hq d), mul_zero, mul_zero]

private lemma square_mixed_powers {F : Type} [Field F] [Fintype F]
    [Fact (ringChar F ≠ 2)] (hf : Fintype.card F % 4 = 1) (he : Fintype.card F = q ^ 2)
    {i : ℕ} (hi : i ≠ 0) :
    powerEval i (S F) = (-1 : ℂ) ^ i * powerEval (2 * i) (S K) := by
  have hi' := mul_ne_zero (by decide : (2 : ℕ) ≠ 0) hi
  have hc : Fintype.card (L (2 * i)) = Fintype.card (galoisExtension F i) := by
    rw [ext_card hi', ext_card hi, he, pow_mul]
  have hq' : Fintype.card (L (2 * i)) % 4 = 1 := hc ▸ normLift_card hf hi
  have : Fact (ringChar (L (2 * i)) ≠ 2) :=
    ⟨Basic.ringChar_ne_two_of_card_mod_four hq'⟩
  rw [mixed_powers, mixed_powers, zero_phase_ext ι hf _ _ hi, tower, dite_eq_right hi,
    ← average_transfer hq' _ hc, avg_eq ι, moment_ext ι hi']
  norm_num [pow_succ, pow_mul]

private lemma extract_pair (c : ℂ →₀ ℤ) {w : ℂ} (hw : w ≠ 0)
    (T : (ℕ → ℂ) →ₗ[ℂ] ℂ) (ht : ∀ z : ℂ, T (fun i ↦ z ^ i) = if z = -w ^ 2 then 1 else 0)
    (r : ℕ) :
    T (fun i ↦ (-1 : ℂ) ^ i * powerEval (2 * i + r) c) =
      (c w : ℂ) * w ^ r + (c (-w) : ℂ) * (-w) ^ r := by
  classical
  have he : (fun i ↦ (-1 : ℂ) ^ i * powerEval (2 * i + r) c) =
      ∑ z ∈ c.support, ((c z : ℂ) * z ^ r) • (fun i : ℕ ↦ (-z ^ 2) ^ i) := by
    funext i
    simp only [powerEval, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.sum, Finset.mul_sum,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [pow_add, pow_mul, neg_pow]
    ring
  have hp (z : ℂ) : T (fun i ↦ (-z ^ 2) ^ i) =
      (if z = w then 1 else 0) + if z = -w then 1 else 0 := by
    simp only [ht, neg_inj, sq_eq_sq_iff_eq_or_eq_neg]
    have hn : -w ≠ w := mt neg_eq_self.mp hw
    split_ifs <;> grind
  rw [he, map_sum]
  simp only [map_smul, hp, smul_eq_mul, mul_add, mul_ite, mul_one, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_eq']
  split_ifs with h h' h' <;> simp_all only [Finsupp.notMem_support_iff, Int.cast_zero, zero_mul]

/-- Odd powers detect the difference of opposite multiplicities, even powers their sum. -/
private lemma even_of_square_powers (c d : ℂ →₀ ℤ)
    (ho : ∀ i, powerEval (2 * i + 1) c = 0)
    (he : ∀ i, i ≠ 0 → powerEval i d = (-1 : ℂ) ^ i * powerEval (2 * i) c)
    {w : ℂ} (hw : w ≠ 0) : Even (d (-w ^ 2)) := by
  obtain ⟨T, ht⟩ := exists_power_test (fun z ↦ if z = -w ^ 2 then 1 else 0)
  have h₁ := extract_pair c hw T ht 1
  simp only [ho, mul_zero, show (fun _ : ℕ ↦ (0 : ℂ)) = 0 from rfl, map_zero, pow_one,
    mul_neg, ← sub_eq_add_neg] at h₁
  have hcw := mul_right_cancel₀ hw (sub_eq_zero.mp h₁.symm)
  have h₂ := extract_pair c hw T ht 2
  have h₃ := extract_coeff d (RingEquiv.refl ℂ) (-w ^ 2) T ht
  have h (i : ℕ) : powerEval (i + 1) d = -((-1 : ℂ) ^ i * powerEval (2 * i + 2) c) := by
    rw [he (i + 1) (Nat.succ_ne_zero _), mul_add, mul_one, pow_succ]
    ring
  simp only [RingEquiv.refl_apply, h, ← Pi.neg_def, map_neg, h₂, neg_sq, ← hcw,
    mul_neg, neg_inj, ← add_mul] at h₃
  exact ⟨c w, Int.cast_injective (α := ℂ) (by
    rw [Int.cast_add]
    exact mul_right_cancel₀ (pow_ne_zero 2 hw) h₃.symm)⟩

/-- On the square field, every nonzero root of the mixed cubic has even multiplicity. -/
theorem even_marginalSpectrum_two_one_of_card_sq (hq : q % 4 = 3)
    {F : Type} [Field F] [Fintype F] [Fact (ringChar F ≠ 2)]
    (he : Fintype.card F = q ^ 2) {z : ℂ} (hz : z ≠ 0) :
    Even ((S F) z) := by
  have hf : Fintype.card F % 4 = 1 := by rw [he, Nat.pow_mod, hq]
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (-z) (by decide : 0 < (2 : ℕ))
  have hn : w ≠ 0 := by rintro rfl; simp [hz] at hw
  simpa only [hw, neg_neg] using even_of_square_powers (S K) (S F) (odd_mixed_powers ι hq)
    (fun _ hi ↦ square_mixed_powers ι hf he hi) hn

/-- The bound by one rules out a nonzero even index on the square field. -/
theorem cubicIndex_eq_zero_of_card_sq (hq : q % 4 = 3)
    {F : Type} [Field F] [Fintype F] [Fact (ringChar F ≠ 2)]
    (he : Fintype.card F = q ^ 2) : cubicIndex F ι = 0 := by
  have hf : Fintype.card F % 4 = 1 := by rw [he, Nat.pow_mod, hq]
  have hl := (cubicIndex_spec ι hf).1
  have ha : Even (cubicIndex F ι) := by
    rw [cubicIndex_eq_mixed ι hf]
    exact (even_marginalSpectrum_two_one_of_card_sq ι hq he one_ne_zero).add
      (even_marginalSpectrum_two_one_of_card_sq ι hq he (neg_ne_zero.mpr one_ne_zero))
  rw [abs_le] at hl
  obtain ⟨a, ha⟩ := ha
  omega

/-- Unconditional vanishing over all even-degree extensions of prime fields of order
three modulo four. -/
theorem cubicIndex_eq_zero_of_ringChar_three (hq : q % 4 = 1) (hp : ringChar K % 4 = 3) :
    cubicIndex K ι = 0 := by
  obtain ⟨n, hn, he⟩ := FiniteField.card K (ringChar K)
  let p := ringChar K
  have : Fact p.Prime := ⟨hn⟩
  let k := ZMod p
  have hk : Fintype.card k % 4 = 3 := by rw [ZMod.card]; exact hp
  have : Fact (ringChar k ≠ 2) := ⟨by rw [ZMod.ringChar_zmod_n]; exact Fact.out⟩
  let F := galoisExtension k 2
  have : Fact (ringChar F ≠ 2) := ⟨by rw [← Algebra.ringChar_eq k]; exact Fact.out⟩
  have hs : Fintype.card F = Fintype.card k ^ 2 := ext_card (by decide)
  have hf : Fintype.card F % 4 = 1 := by rw [hs, Nat.pow_mod, hk]
  have hn' : (n : ℕ) = 2 * ((n : ℕ) / 2) := by
    by_contra h
    rw [he, show (n : ℕ) = 2 * ((n : ℕ) / 2) + 1 by omega, odd_pow_mod_four hp] at hq
    contradiction
  have hd : (n : ℕ) / 2 ≠ 0 := by
    intro h
    rw [h, mul_zero] at hn'
    exact (Nat.ne_of_gt n.prop) hn'
  have hc : q = Fintype.card F ^ ((n : ℕ) / 2) := by
    rw [hs, ZMod.card, ← pow_mul, ← hn']
    exact he
  exact (cubicIndex_eq_of_card_pow ι hf hq ι hd hc).trans (cubicIndex_eq_zero_of_card_sq ι hk hs)

/-- All four cubic bidegrees and every Jacobi phase have spectrum in the open disk
in characteristic three modulo four. -/
theorem marginalSpectrum_lt_one_of_ringChar_three (hq : q % 4 = 1)
    (hp : ringChar K % 4 = 3) (m n : ℕ) (hd : m + n = 3) (j : ℤ) :
    ∀ z ∈ (marginalSpectrum K ι m n j).support, ‖z‖ < 1 :=
  marginalSpectrum_lt_one_of_cubic ι hq (cubicIndex_eq_zero_of_ringChar_three ι hq hp) m n hd j

/-! ## Localization on the projective line -/

open CategoryTheory Limits NecklaceTwistedOrigin
open scoped ProEtale

attribute [local instance 1100] CategoryTheory.instOverClass

local notation "pt" k:max => Spec (CommRingCat.of k)
local notation "IW" => Set.range ((↑) : ℤ → ℝ)

section Curves

variable {k : Type} [Field k] [Finite k] [Fact (ringChar k ≠ 2)]

variable (hb : ∀ D : LisseOnDenseOpen k 2, D.sheaf.IsPunctuallyPureOfWeight ι 0 →
  ∀ x : (ProjectiveLine (pt k)).finitePoints, x.val ∉ Set.range (D.j ≫ chart k).base →
    ∀ a, ((completion D).stalk x).frobeniusEnd.HasEigenvalue a →
      ∃ w : ℤ, ‖ι a‖ = ((ProjectiveLine (pt k) ↘ pt k).residueCard x.val : ℝ) ^
        ((w : ℝ) / 2))

private lemma finite_boundary {X Z : Scheme} [X.Over (pt k)] [Z.Over (pt k)]
    [IsFinite (Z ↘ pt k)] (i : Z ⟶ X) [IsClosedImmersion i] [i.IsOver (pt k)]
    (G : WeilSheaf k 2 X)
    (h : ∀ x : X.finitePoints, x.val ∈ Set.range i.base → ∀ a,
      (G.stalk x).frobeniusEnd.HasEigenvalue a →
        ∃ w : ℤ, ‖ι a‖ = ((X ↘ pt k).residueCard x.val : ℝ) ^ ((w : ℝ) / 2))
    (a : E) (ha : (((upperStar i).obj G).compactlySupportedCohomology 0).frobeniusEnd.HasEigenvalue
      a) : ∃ w : ℤ, ‖ι a‖ = (Nat.card k : ℝ) ^ ((w : ℝ) / 2) := by
  obtain ⟨z, hz⟩ :=
    exists_hasEigenvalue_stalk_of_hasEigenvalue_compactlySupportedCohomology_zero ha
  let x : X.finitePoints := ⟨i z.val, i.map_mem_finitePoints z.property⟩
  have : IsIso (i.residueFieldMap z.val) := Scheme.Hom.isIso_residueFieldMap i _
  have hd : (Z ↘ pt k).degreeOver z.val = (X ↘ pt k).degreeOver x.val := by
    rw [← comp_over i, Scheme.Hom.degreeOver_comp_of_isIso]
  obtain ⟨e⟩ := nonempty_equiv_stalk_upperStar i G z x rfl hd
  obtain ⟨w, hw⟩ := h x ⟨z.val, rfl⟩ _ (e.hasEigenvalue hz)
  refine ⟨w, (pow_left_inj₀ (norm_nonneg _) (by positivity)
    (Scheme.Hom.degreeOver_ne_zero (Z ↘ pt k) z.property)).mp ?_⟩
  rw [← norm_pow, ← map_pow, hw, Scheme.Hom.residueCard, hd, Nat.cast_pow,
    Real.rpow_pow_comm (Nat.cast_nonneg _)]

private lemma curve_h1 {U C : Scheme} [U.Over (pt k)] [C.Over (pt k)]
    [IsSeparated (U ↘ pt k)] [QuasiCompact (U ↘ pt k)] [LocallyOfFiniteType (U ↘ pt k)]
    [IsProper (C ↘ pt k)] [SmoothOfRelativeDimension 1 (U ↘ pt k)]
    [SmoothOfRelativeDimension 1 (C ↘ pt k)]
    (j : U ⟶ C) [IsOpenImmersion j] [j.IsOver (pt k)] [QuasiCompact j] [IsDominant j]
    (F : WeilSheaf k 2 U) (hl : F.IsLisse) (hw : F.IsPunctuallyPureOfWeight ι 0)
    (h : ∀ x : C.finitePoints, x.val ∉ Set.range j.base → ∀ a,
      (((directImage j).obj F).stalk x).frobeniusEnd.HasEigenvalue a →
        ∃ w : ℤ, ‖ι a‖ = ((C ↘ pt k).residueCard x.val : ℝ) ^ ((w : ℝ) / 2))
    (a : E) (ha : (F.compactlySupportedCohomology 1).frobeniusEnd.HasEigenvalue a) :
    ∃ w : ℤ, ‖ι a‖ = (Nat.card k : ℝ) ^ ((w : ℝ) / 2) := by
  obtain ⟨Z, _, i, _, _, _, _, hi⟩ :=
    exists_isReduced_isClosedImmersion_range_eq_compl_of_curve (k₀ := k) j
  obtain ⟨⟨f, g, he, _, hf, hg⟩, -⟩ :=
    exists_exact_compactlySupportedCohomology_boundary j i hi F hl
  rcases FrobeniusModule.hasEigenvalue_of_exact f g hf hg he ha with hz | hm
  · refine finite_boundary ι i _ (fun x hx ↦ h x ?_) a hz
    rwa [hi] at hx
  exact ⟨1, by rw [Int.cast_one]; exact pure_middle_h1 j hl hw a hm⟩

include hb in
private lemma open_zero_weight (D : LisseOnDenseOpen k 2)
    (hw : D.sheaf.IsPunctuallyPureOfWeight ι 0) (r : ℤ)
    (a : E) (ha : (D.sheaf.compactlySupportedCohomology r).frobeniusEnd.HasEigenvalue a) :
    ∃ w : ℤ, ‖ι a‖ = (Nat.card k : ℝ) ^ ((w : ℝ) / 2) := by
  by_cases h : r = 1
  · subst r
    exact curve_h1 ι (D.j ≫ chart k) D.sheaf D.lisse hw (hb D hw) a ha
  by_cases h' : r = 2
  · subst r
    refine ⟨2, ?_⟩
    simpa using hw.isPureOfWeightOver_compactlySupportedCohomology_two D.lisse a ha
  have := subsingleton_compactlySupportedCohomology_of_isLisse_of_isAffine
    D.lisse (r := r) (by omega)
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  exact (hv.2 (Subsingleton.elim _ _)).elim

include hb in
private lemma open_integral (D : LisseOnDenseOpen k 2) (w : ℤ)
    (hw : D.sheaf.IsPunctuallyPureOfWeight ι w) (r : ℤ)
    (a : E) (ha : (D.sheaf.compactlySupportedCohomology r).frobeniusEnd.HasEigenvalue a) :
    ∃ v : ℤ, ‖ι a‖ = (Nat.card k : ℝ) ^ ((v : ℝ) / 2) := by
  let _ := Fintype.ofFinite k
  let b := halfTwist k 2 ι ^ w
  have hn : ‖ι (b : E)‖ = (Nat.card k : ℝ) ^ (-(w : ℝ) / 2) := by
    rw [show (b : E) = (halfTwist k 2 ι : E) ^ w from Units.val_zpow_eq_zpow_val _ _,
      map_zpow₀, norm_zpow, map_halfTwist, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, Nat.card_eq_fintype_card,
      ← Real.rpow_neg (by positivity), ← Real.rpow_mul_intCast (by positivity)]
    ring_nf
  let D' : LisseOnDenseOpen k 2 :=
    ⟨D.U, D.j, D.sheaf.constantTwist b, isLisse_constantTwist.mpr D.lisse⟩
  obtain ⟨e⟩ := nonempty_equiv_compactlySupportedCohomology_constantTwist D.sheaf b r
  have h := e.symm.hasEigenvalue
    ((FrobeniusModule.hasEigenvalue_frobeniusEnd_rescale_iff b.ne_zero a).mpr ha)
  obtain ⟨v, hv⟩ := open_zero_weight ι hb D' (hw.constantTwist_zero hn) r _ h
  rw [map_mul, norm_mul, hn] at hv
  have hq : 0 < (Nat.card k : ℝ) := by exact_mod_cast Nat.card_pos
  refine ⟨v + w, mul_left_cancel₀ (by positivity :
    (Nat.card k : ℝ) ^ (-(w : ℝ) / 2) ≠ 0) ?_⟩
  rw [hv, ← Real.rpow_add (by positivity), Int.cast_add]
  ring_nf

open Pretriangulated in
include hb in
private lemma line_integral (F : WeilSheaf k 2 (affineLine k)) (w : ℤ)
    (hw : F.IsPunctuallyPureOfWeight ι w) (r : ℤ) (a : E)
    (ha : (F.compactlySupportedCohomology r).frobeniusEnd.HasEigenvalue a) :
    ∃ v : ℤ, ‖ι a‖ = (Nat.card k : ℝ) ^ ((v : ℝ) / 2) := by
  obtain ⟨U, hd, hl⟩ := exists_dense_isLisse_upperStar F
  have := isNoetherian_of_locallyOfFiniteType (affineLine k ↘ pt k)
  have : IsDominant U.ι := ⟨by rwa [DenseRange, Scheme.Opens.range_ι]⟩
  let D : LisseOnDenseOpen k 2 := ⟨U, U.ι, (upperStar U.ι).obj F, hl⟩
  obtain ⟨_, ⟨s, hs⟩, h⟩ := AffineSpace.exists_basicOpen_forall_exists_mem_and_finite U hd.nonempty
  have hfin : ((U : Set (affineLine k))ᶜ).Finite :=
    (h s hs).2.subset fun _ hx ↦ ⟨hx, Subsingleton.elim _ _⟩
  obtain ⟨Z, _, i, _, _, hi, _⟩ := U.exists_isClosedImmersion_isFinite_compl (k₀ := k) hfin
  have : LocallyOfFiniteType (U.toScheme ↘ pt k) := D.locallyOfFiniteType
  have : IsSeparated (U.toScheme ↘ pt k) := D.isSeparated
  have : QuasiCompact (U.toScheme ↘ pt k) := D.quasiCompact_over
  obtain ⟨f, g, t, ht⟩ := WeilComplex.exists_distTriang_derivedLowerShriek_structure_openClosed
    U.ι i (by rwa [Scheme.Opens.range_ι]) (toComplex.obj F)
  have he := WeilComplex.exact_cohomologyMap (Triangle.mk f g t) r ht
  rcases FrobeniusModule.hasEigenvalue_of_exact _ _ (WeilComplex.cohomologyMap_frobenius f r)
      (WeilComplex.cohomologyMap_frobenius g r) he ha with hu | hz
  · let e := WeilComplex.cohomologyEquivOfIso
      ((WeilComplex.derivedLowerShriek k 2 (U.toScheme ↘ pt k)).mapIso
        ((toComplexCompUpperStarIso U.ι).app F)) r
    exact open_integral ι hb D w (hw.upperStar U.ι) r a (e.hasEigenvalue hu)
  let e := WeilComplex.cohomologyEquivOfIso
    ((WeilComplex.derivedLowerShriek k 2 (Z ↘ pt k)).mapIso
      ((toComplexCompUpperStarIso i).app F)) r
  have hz' : (((upperStar i).obj F).compactlySupportedCohomology r).frobeniusEnd.HasEigenvalue a :=
    e.hasEigenvalue hz
  by_cases hr : r = 0
  · rw [hr] at hz'
    exact ⟨w, (hw.upperStar i).compactlySupportedCohomology_zero a hz'⟩
  have := subsingleton_compactlySupportedCohomology_of_isFinite ((upperStar i).obj F) hr
  obtain ⟨v, hv⟩ := hz'.exists_hasEigenvector
  exact (hv.2 (Subsingleton.elim _ _)).elim

include hb in
/-- Conditional on integral weights at the punctures of the projective line, compact
cohomology preserves integral weights for pure sheaves on any affine curve.
A finite map to the line removes both the smoothness and the lissity restrictions. -/
theorem integral_weights_affine_curve {X : Scheme} [X.Over (pt k)] [IsAffine X]
    [LocallyOfFiniteType (X ↘ pt k)] (hd : ringKrullDim Γ(X, ⊤) ≤ 1)
    (F : WeilSheaf k 2 X) (w : ℤ) (hw : F.IsPunctuallyPureOfWeight ι w) (r : ℤ)
    (a : E) (ha : (F.compactlySupportedCohomology r).frobeniusEnd.HasEigenvalue a) :
    ∃ v : ℤ, ‖ι a‖ = (Nat.card k : ℝ) ^ ((v : ℝ) / 2) := by
  obtain ⟨f, _, hf⟩ := AffineSpace.exists_isFinite_of_ringKrullDim_le_one (k := k) X hd
  have : f.IsOver (pt k) := ⟨hf⟩
  obtain ⟨e⟩ := nonempty_equiv_compactlySupportedCohomology_higherLowerShriek_zero f F r
  exact line_integral ι hb _ w (hw.higherLowerShriek_zero_of_quasiFinite f) r a
    (e.hasEigenvalue ha)

include hb in
private lemma relative_integral {X Y : Scheme} [X.Over (pt k)] [Y.Over (pt k)]
    [IsSeparated (Y ↘ pt k)] [LocallyOfFiniteType (Y ↘ pt k)] [QuasiCompact (Y ↘ pt k)]
    (f : X ⟶ Y) [f.IsOver (pt k)] [SmoothOfRelativeDimension 1 f] [IsSeparated f]
    [LocallyOfFiniteType f] [QuasiCompact f] (hf : ∀ y, IsAffine (f.fiber y))
    (F : WeilSheaf k 2 X) (w : ℤ) (hw : F.IsPunctuallyPureOfWeight ι w) (r : ℕ) :
    ((higherLowerShriek k 2 f r).obj F).HasWeightsIn ι IW := by
  intro y a ha
  obtain ⟨X', _, g, _, _, _, _, _, _, hd, he⟩ :=
    exists_fiber_charpolyRev_higherLowerShriek (k₀ := k) (l := 2) f hf y
  obtain ⟨b, hb', rfl⟩ := LinearMap.exists_hasEigenvalue_pow_eq_of_charpolyRev_eq_expand
    _ _ (Scheme.Hom.degreeOver_ne_zero (Y ↘ pt k) y.property) (he F r).symm ha
      (FrobeniusModule.ne_zero_of_hasEigenvalue ha)
  obtain ⟨v, hv⟩ := integral_weights_affine_curve ι hb hd _ w (hw.upperStar g) r b hb'
  refine ⟨v, ⟨v, rfl⟩, ?_⟩
  rw [Scheme.Hom.residueCard, map_pow, norm_pow, hv, Nat.cast_pow,
    ← Real.rpow_pow_comm (Nat.cast_nonneg _)]

/-! ## From pure sheaves to bounded complexes -/

open WeilComplex Pretriangulated

variable {X Y : Scheme} [X.Over (pt k)] [Y.Over (pt k)]
  [LocallyOfFiniteType (X ↘ pt k)] [LocallyOfFiniteType (Y ↘ pt k)]

private lemma zero_integral {G : WeilSheaf k 2 X} (h : IsZero G) :
    G.IsMixedOfWeightsIn ι IW :=
  (isPunctuallyPureOfWeight_of_isZero h 0).isMixedOfWeightsIn ⟨0, Int.cast_zero⟩

private lemma map_integral_sheaf (Φ : WeilComplex k 2 X ⥤ WeilComplex k 2 Y)
    [Φ.CommShift ℤ] [Φ.IsTriangulated]
    (hp : ∀ (F : WeilSheaf k 2 X) (w : ℤ), F.IsPunctuallyPureOfWeight ι w →
      ∀ r, ((homologySheaf r).obj (Φ.obj (toComplex.obj F))).IsMixedOfWeightsIn ι IW)
    {F : WeilSheaf k 2 X} (h : F.IsMixedOfWeightsIn ι IW) (r : ℤ) :
    ((homologySheaf r).obj (Φ.obj (toComplex.obj F))).IsMixedOfWeightsIn ι IW := by
  induction h with
  | of_isZero hz =>
    exact zero_integral ι ((homologySheaf r).map_isZero (Φ.map_isZero (toComplex.map_isZero hz)))
  | of_mono i _ hi ih =>
    obtain ⟨_, ⟨w, rfl⟩, hw⟩ := hi
    have hs := ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel i)
      inferInstance inferInstance
    exact IsMixedOfWeightsIn.of_exact (homologySheaf_exact₂ _ r
      (Φ.map_distinguished _ (singleTriangle_distinguished hs))) ih (hp _ w hw r)

open _root_.DerivedCategory in
private lemma map_integral_complex (Φ : WeilComplex k 2 X ⥤ WeilComplex k 2 Y)
    [Φ.CommShift ℤ] [Φ.IsTriangulated]
    (hp : ∀ (F : WeilSheaf k 2 X) (w : ℤ), F.IsPunctuallyPureOfWeight ι w →
      ∀ r, ((homologySheaf r).obj (Φ.obj (toComplex.obj F))).IsMixedOfWeightsIn ι IW)
    (D : WeilComplex k 2 X) (h : ∀ r, ((homologySheaf r).obj D).IsMixedOfWeightsIn ι IW)
    (r : ℤ) : ((homologySheaf r).obj (Φ.obj D)).IsMixedOfWeightsIn ι IW := by
  suffices H : ∀ (n : ℕ) (a : ℤ) (B : WeilComplex k 2 X), B.obj.IsGE a →
      B.obj.IsLE (a + n - 1) → (∀ i, ((homologySheaf i).obj B).IsMixedOfWeightsIn ι IW) →
      ((homologySheaf r).obj (Φ.obj B)).IsMixedOfWeightsIn ι IW by
    obtain ⟨⟨a, ha⟩, ⟨b, hh⟩⟩ := D.property.1
    exact H (b - a + 1).toNat a D ha (TStructure.t.isLE_of_le _ b _ (by omega)) h
  intro n
  induction n with
  | zero =>
    intro a B ha hh _
    have : B.obj.IsLE (a - 1) := by simpa using hh
    have hz : IsZero B := by
      refine IsZero.of_full_of_faithful_of_isZero (WeilComplex.objectProperty k 2 X).ι _ ?_
      exact TStructure.t.isZero B.obj (a - 1) a (by omega)
    exact zero_integral ι ((homologySheaf r).map_isZero (Φ.map_isZero hz))
  | succ n ih =>
    intro a B ha hh hB
    let b := a + n
    have hh' : B.obj.IsLE b := TStructure.t.isLE_of_le _ (a + ↑(n + 1) - 1) _
      (by unfold b; omega)
    obtain ⟨A, Z, f, g, t, ht, hA, hZ, hA', hZ'⟩ := exists_distTriang_truncLT B b
    let T := Triangle.mk f g t
    have h₁ (i : ℤ) : ((homologySheaf i).obj A).IsMixedOfWeightsIn ι IW := by
      by_cases hi : i < b
      · exact IsMixedOfWeightsIn.of_exact (homologySheaf_exact₁ T (i - 1) i ht (by omega))
          (zero_integral ι ((isZero_homologySheaf_obj_iff _ Z).mpr
            (isZero_of_isGE _ b _ (by omega)))) (hB i)
      exact zero_integral ι ((isZero_homologySheaf_obj_iff _ A).mpr
        (isZero_of_isLE _ (b - 1) _ (by omega)))
    have h₂ : ((homologySheaf b).obj Z).IsMixedOfWeightsIn ι IW :=
      IsMixedOfWeightsIn.of_exact (homologySheaf_exact₃ T b (b + 1) ht rfl) (hB b)
        (zero_integral ι ((isZero_homologySheaf_obj_iff _ A).mpr
          (isZero_of_isLE _ (b - 1) _ (by omega))))
    refine IsMixedOfWeightsIn.of_exact (homologySheaf_exact₂ _ r (Φ.map_distinguished T ht))
      (ih a A (hA' a ha) hA h₁) ?_
    have := hZ' b hh'
    obtain ⟨F, ⟨e⟩, ⟨d⟩⟩ := exists_iso_singleComplex Z b
    have hw := h₂.of_iso (ObjectProperty.isoMk _ d : (homologySheaf b).obj Z ≅ F)
    let u := Φ.mapIso (e ≪≫ singleComplexIsoShift b F) ≪≫ (Φ.commShiftIso (-b)).app _
    exact (map_integral_sheaf ι Φ hp hw (-b + r)).of_iso
      (((homologySheaf r).mapIso u) ≪≫ homologySheafShiftIso _ (-b) r _ rfl).symm

section Geometry

open QuadraticKummer

variable {k' : Type} [Field k'] {U : Scheme} [U.Over (pt k')]
  (j : U ⟶ gmScheme k')

private lemma coord_mulAlong {T : Scheme} (a : T ⟶ torusProduct k' U) :
    (a ≫ mulAlong k' j).appTop (gmCoord k') =
      (a ≫ fst k' U ≫ j).appTop (gmCoord k') * (a ≫ snd k' U).appTop (gmCoord k') := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, mulAlong_coord, map_mul,
    Scheme.Hom.comp_appTop a (fst k' U ≫ j), Scheme.Hom.comp_appTop a (snd k' U)]
  rfl

/-- The projection to the first factor and multiplication exhibit a second product
structure. Over a prescribed product the second factor is uniquely determined. -/
theorem isPullback_mulAlong :
    IsPullback (fst k' U) (mulAlong k' j) (U ↘ pt k') (gmScheme k' ↘ pt k') := by
  refine IsPullback.mk' (by rw [comp_over, comp_over]) ?_ ?_
  · intro T a b hf hm
    apply pullback.hom_ext (f := U ↘ pt k') (g := gmScheme k' ↘ pt k') hf
    change a ≫ snd k' U = b ≫ snd k' U
    apply gm_ext k' (by
      simp only [Category.assoc, comp_over]
      exact congrArg (· ≫ U ↘ pt k') hf)
    have h := congrArg (fun g ↦ g.appTop (gmCoord k')) hm
    dsimp only at h
    rw [coord_mulAlong, coord_mulAlong, ← Category.assoc, hf, Category.assoc] at h
    exact ((gmCoord_unit k').map (b ≫ fst k' U ≫ j).appTop.hom).mul_left_cancel h
  intro T a b h
  let _ : T.Over (pt k') := ⟨b ≫ gmScheme k' ↘ pt k'⟩
  have : a.IsOver (pt k') := ⟨h⟩
  have : b.IsOver (pt k') := ⟨rfl⟩
  let c := a ≫ j ≫ gmInv k'
  let d := gmOfUnit k' _ (((gmCoord_unit k').map c.appTop.hom).mul
    ((gmCoord_unit k').map b.appTop.hom))
  let e : T ⟶ torusProduct k' U := pullback.lift a d (by rw [comp_over, comp_over])
  have he : e ≫ fst k' U = a := pullback.lift_fst _ _ _
  have he' : e ≫ snd k' U = d := pullback.lift_snd _ _ _
  refine ⟨e, he, gm_ext k' ?_ ?_⟩
  · rw [Category.assoc, comp_over, show torusProduct k' U ↘ pt k' =
      fst k' U ≫ U ↘ pt k' from rfl, ← Category.assoc, he, h]
  rw [coord_mulAlong, ← Category.assoc, he, he', gmOfUnit_coord]
  change (a ≫ j).appTop _ * ((a ≫ j ≫ gmInv k').appTop _ * b.appTop _) = _
  rw [← Category.assoc, Scheme.Hom.comp_appTop (a ≫ j) (gmInv k'), CommRingCat.comp_apply,
    ← mul_assoc, ← map_mul, gmInv_coord, map_one, one_mul]

end Geometry

open QuadraticKummer

include hb in
/-- With integral boundary weights, direct image with compact supports along a smooth
family of affine curves preserves integral weights in every cohomological degree. -/
theorem integral_weights_relative_curve [QuasiCompact (Y ↘ pt k)] [IsSeparated (Y ↘ pt k)]
    (f : X ⟶ Y) [f.IsOver (pt k)] [SmoothOfRelativeDimension 1 f] [IsSeparated f]
    [LocallyOfFiniteType f] [QuasiCompact f] (hf : ∀ y, IsAffine (f.fiber y))
    (D : WeilComplex k 2 X) (hD : ∀ i, ((homologySheaf i).obj D).IsMixedOfWeightsIn ι IW)
    (i : ℤ) :
    ((homologySheaf i).obj ((derivedLowerShriek k 2 f).obj D)).IsMixedOfWeightsIn ι IW := by
  refine map_integral_complex ι _ ?_ D hD i
  intro F w hw r
  rcases le_or_gt 0 r with hr | hr
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, r = n := ⟨r.toNat, (Int.toNat_of_nonneg hr).symm⟩
    have h := ((WeilComplex.isMixedOfWeightsAtMost_toComplex_iff F).mpr
      hw.isMixedOfWeightsAtMost).derivedLowerShriek f
    exact (h n).isMixed.isMixedOfWeightsIn (relative_integral ι hb f hf F w hw n)
  exact zero_integral ι (isZero_homologySheaf_derivedLowerShriek_of_neg F hr)

private lemma integral_exact (Φ : WeilSheaf k 2 X ⥤ WeilSheaf k 2 Y) [Φ.Additive]
    [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
    (hp : ∀ (F : WeilSheaf k 2 X) (w : ℤ), F.IsPunctuallyPureOfWeight ι w →
      (Φ.obj F).IsMixedOfWeightsIn ι IW)
    {F : WeilSheaf k 2 X} (h : F.IsMixedOfWeightsIn ι IW) :
    (Φ.obj F).IsMixedOfWeightsIn ι IW := by
  induction h with
  | of_isZero hz => exact zero_integral ι (Φ.map_isZero hz)
  | of_mono i _ hi ih =>
    obtain ⟨_, ⟨w, rfl⟩, hw⟩ := hi
    exact ih.of_mono_cokernel (Φ.map i) ((hp _ w hw).of_epi (PreservesCokernel.iso Φ i).hom)

omit [LocallyOfFiniteType (X ↘ pt k)] in
private lemma integral_tensorPullbacks {T : Scheme} [T.Over (pt k)]
    [LocallyOfFiniteType (T ↘ pt k)] (f : T ⟶ X) (s : T ⟶ Y)
    [f.IsOver (pt k)] [s.IsOver (pt k)] (F : WeilSheaf k 2 X) (hl : F.IsLisse)
    (ha : F.IsPunctuallyPureOfWeight ι (-1)) (B : WeilComplex k 2 Y)
    (hB : ∀ i, ((homologySheaf i).obj B).IsMixedOfWeightsIn ι IW) (i : ℤ) :
    ((homologySheaf i).obj (tensorPullbacks f s F hl B)).IsMixedOfWeightsIn ι IW := by
  have hu := integral_exact ι (WeilSheaf.upperStar s)
    (fun G w hw ↦ (hw.upperStar s).isMixedOfWeightsIn ⟨w, rfl⟩) (hB i)
  have he := hu.of_iso (homologySheafUpperStarIso s i B).symm
  have ht := integral_exact ι (tensorLeft _ (hl.upperStar f)) (fun G w hw ↦
    ((ha.upperStar f).tensorObj (hl.upperStar f) hw).isMixedOfWeightsIn
      ⟨-1 + w, by simp⟩) he
  exact ht.of_iso (homologySheafTensorLisseIso _ (hl.upperStar f)
    ((WeilComplex.upperStar s).obj B) i).symm

include hb in
/-- The single-step propagation theorem applies to any pure weight minus one kernel
on a smooth affine curve immersed in the torus. -/
theorem integral_weights_multConv (A : Kernel k 2) [IsAffine A.X]
    [SmoothOfRelativeDimension 1 (A.X ↘ pt k)] (ha : A.sheaf.IsPunctuallyPureOfWeight ι (-1))
    (B : WeilComplex k 2 (gmScheme k)) (hB : ∀ i, ((homologySheaf i).obj B).IsMixedOfWeightsIn ι IW)
    (i : ℤ) : ((homologySheaf i).obj (multConv A B)).IsMixedOfWeightsIn ι IW := by
  have : SmoothOfRelativeDimension 1 (mulAlong k A.inc) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback
      (isPullback_mulAlong A.inc) inferInstance
  refine integral_weights_relative_curve ι hb (mulAlong k A.inc) ?_ (boxTensor A B)
    (integral_tensorPullbacks ι (fst k A.X) (snd k A.X) A.sheaf A.lisse ha B hB) i
  intro y
  have : IsAffineHom (mulAlong k A.inc) :=
    MorphismProperty.of_isPullback (isPullback_mulAlong A.inc)
      (inferInstance : IsAffineHom (A.X ↘ pt k))
  let t := (gmScheme k).fromSpecResidueField y
  have : IsAffineHom (pullback.snd (mulAlong k A.inc) t) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (mulAlong k A.inc) t) this
  exact @isAffine_of_isAffineHom _ _ (pullback.snd (mulAlong k A.inc) t) this inferInstance

end Curves

/-! ## The raw and marginal spectra -/

section Products

open QuadraticKummer WeilComplex

variable (hb : ∀ D : LisseOnDenseOpen K 2, D.sheaf.IsPunctuallyPureOfWeight ι 0 →
  ∀ x : (ProjectiveLine (pt K)).finitePoints, x.val ∉ Set.range (D.j ≫ chart K).base →
    ∀ a, ((completion D).stalk x).frobeniusEnd.HasEigenvalue a →
      ∃ w : ℤ, ‖ι a‖ = ((ProjectiveLine (pt K) ↘ pt K).residueCard x.val : ℝ) ^
        ((w : ℝ) / 2))

include hb in
private lemma integral_repeat (A : Kernel K 2) [IsAffine A.X]
    [SmoothOfRelativeDimension 1 (A.X ↘ pt K)] (ha : A.sheaf.IsPunctuallyPureOfWeight ι (-1))
    (B : WeilComplex K 2 (gmScheme K)) (hB : ∀ i, ((homologySheaf i).obj B).IsMixedOfWeightsIn ι IW)
    (n : ℕ) (i : ℤ) :
    ((homologySheaf i).obj (iteratedMultConv (List.replicate n A) B)).IsMixedOfWeightsIn ι IW := by
  induction n generalizing i with
  | zero => exact hB i
  | succ n ih =>
    rw [List.replicate_succ]
    exact integral_weights_multConv ι hb A ha _ ih i

include hb in
private lemma integral_repeat_twist (A : Kernel K 2) [IsAffine A.X]
    [SmoothOfRelativeDimension 1 (A.X ↘ pt K)] (ha : A.sheaf.IsPunctuallyPureOfWeight ι (-1))
    (B : WeilComplex K 2 (gmScheme K)) (hB : ∀ i, ((homologySheaf i).obj B).IsMixedOfWeightsIn ι IW)
    (n : ℕ) (i : ℤ) :
    ((homologySheaf i).obj (iteratedMultConv (List.replicate n (quadTwist A)) B)
      ).IsMixedOfWeightsIn ι IW := by
  have : IsAffine (quadTwist A).X := inferInstanceAs (IsAffine A.X)
  have : SmoothOfRelativeDimension 1 ((quadTwist A).X ↘ pt K) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (A.X ↘ pt K))
  exact integral_repeat ι hb (quadTwist A) (KatzMC.isPunctuallyPureOfWeight_kummerTwist
    A.inc ha) B hB n i

private lemma integral_unit (i : ℤ) :
    ((homologySheaf i).obj (unitComplex K 2)).IsMixedOfWeightsIn ι IW := by
  let F := adicConstant K 2 (pt K)
  rcases le_or_gt 0 i with hi | hi
  · obtain ⟨r, rfl⟩ : ∃ n : ℕ, i = n := ⟨i.toNat, (Int.toNat_of_nonneg hi).symm⟩
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have h : F.IsPunctuallyPureOfWeight ι 0 := isPunctuallyPureOfWeight_adicConstant
      exact (h.higherLowerShriek_zero_of_quasiFinite (gmOne K)).isMixedOfWeightsIn
        ⟨0, Int.cast_zero⟩
    exact zero_integral ι (isZero_higherLowerShriek_of_quasiFinite (gmOne K) r hr F)
  exact zero_integral ι (isZero_homologySheaf_derivedLowerShriek_of_neg (f := gmOne K) F hi)

include hb in
private lemma integral_phase (j : ℤ) (i : ℤ) :
    ((homologySheaf i).obj (phasePower K ι j)).IsMixedOfWeightsIn ι IW := by
  let A := jacobiKernel K 2 ι
  have : IsAffine A.X := inferInstanceAs (IsAffine (LegendreSheaf.legendreBase K))
  have : SmoothOfRelativeDimension 1 (A.X ↘ pt K) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (LegendreSheaf.legendreBase K ↘ pt K))
  unfold phasePower phaseKernel
  split
  · exact integral_repeat_twist ι hb A (isPure_jacobiKernel ι) _ (integral_unit ι) _ i
  exact integral_repeat ι hb A (isPure_jacobiKernel ι) _ (integral_unit ι) _ i

include hb in
/-- A weight-zero boundary theorem on the projective line over the base field suffices
for every cohomology sheaf of every raw product, at all closed points. -/
theorem rawProduct_integral_weights_of_boundary (m n : ℕ) (j i : ℤ) :
    ((homologySheaf i).obj (rawProduct K ι m n j)).IsMixedOfWeightsIn ι IW := by
  let A := legendreKernel K 2 ι
  have ha := isPure_legendreKernel (K := K) ι
  have : IsAffine A.X := inferInstanceAs (IsAffine (LegendreSheaf.legendreBase K))
  have : SmoothOfRelativeDimension 1 (A.X ↘ pt K) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (LegendreSheaf.legendreBase K ↘ pt K))
  exact integral_repeat ι hb A ha _
    (integral_repeat_twist ι hb A ha _ (integral_phase ι hb j) n) m i

include hb in
/-- The eigenvalue form at one has no restriction on the degree or on the eigenvalue. -/
theorem raw_integral_weights_of_boundary (m n : ℕ) (j i : ℤ) {x : E}
    (hx : (stalkOne (rawProduct K ι m n j) i).frobeniusEnd.HasEigenvalue x) :
    ∃ w : ℤ, ‖ι x‖ ^ 2 = (q : ℝ) ^ w := by
  obtain ⟨_, ⟨w, rfl⟩, h⟩ := (rawProduct_integral_weights_of_boundary ι hb m n j i).hasWeightsIn
    (finitePointOfFieldPoint (gmBasePoint K 1)) x hx
  rw [Scheme.Hom.residueCard, degree_one, pow_one, Nat.card_eq_fintype_card] at h
  refine ⟨w, ?_⟩
  rw [h, ← Real.rpow_mul_natCast (by positivity), Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num),
    Real.rpow_intCast]

include hb in
/-- Every surviving marginal root has integral weight under the same boundary hypothesis.
This includes the interior roots in the higher-degree multiplicity test. -/
theorem marginal_integral_weights_of_boundary (m n : ℕ) (j : ℤ) {z : ℂ}
    (hz : z ∈ (marginalSpectrum K ι m n j).support) :
    ∃ w : ℤ, ‖z‖ ^ 2 = (q : ℝ) ^ w := by
  obtain ⟨F, hf⟩ := exists_power_test fun w ↦ if w = z then 1 else 0
  obtain ⟨d, hd, hp⟩ := positive_member ι _ _ _ F (positive_test ι m n j hz F hf)
  obtain ⟨a, b, r, s, ha, hb', _, hh⟩ := marginal_member ι m n j hd
  have ht : shiftedTrace ι (m + n + j.natAbs + 1) d.2 = rawPowers K ι a b j := by
    funext u
    rw [shiftedTrace, hh, rawPowers, show m + n + j.natAbs + 1 =
      2 * (r + s) + (a + b + j.natAbs + 1) by omega, pow_add, pow_mul]
    simp
  rw [ht] at hp
  obtain ⟨i, x, hx, rfl, -⟩ := raw_root_of_positive_test ι a b j _ z F hf hp
  exact raw_integral_weights_of_boundary ι hb a b j i hx

include hb in
/-- Conditional cubic vanishing over a nonsquare base. -/
theorem cubicIndex_eq_zero_of_boundary (hq : q % 4 = 1) (hns : ¬IsSquare q) :
    cubicIndex K ι = 0 := by
  by_contra hi
  obtain ⟨a, i, x, _, _, _, hx, _, _, _, hw⟩ :=
    raw_nonintegral_of_cubicIndex_ne_zero ι hq hns hi
  exact hw (raw_integral_weights_of_boundary ι hb (2 * a) 0 0 i hx)

include hb in
/-- The boundary test over a nonsquare base covers the entire tower, even over square fields. -/
theorem marginalSpectrum_lt_one_of_base_boundary (hq : q % 4 = 1) (hns : ¬IsSquare q)
    {F : Type} [Field F] [Fintype F] [Fact (ringChar F ≠ 2)] (hf : Fintype.card F % 4 = 1)
    (τ : E →+* ℂ) {d : ℕ} (hd : d ≠ 0) (he : Fintype.card F = q ^ d)
    (m n : ℕ) (hm : m + n = 3) (j : ℤ) :
    ∀ z ∈ (marginalSpectrum F τ m n j).support, ‖z‖ < 1 :=
  marginalSpectrum_lt_one_of_cubic τ hf
    ((cubicIndex_eq_of_card_pow ι hq hf τ hd he).trans
      (cubicIndex_eq_zero_of_boundary ι hb hq hns)) m n hm j

include hb in
/-- Under the boundary hypothesis the two weight conditions in the count reduction
drop out. The even-axis, sign and multiplicity bounds remain assumptions. -/
theorem remainingMixedHigh_of_boundary_and_counts {C : ℝ} (hq : q % 4 = 1) (hC : 0 ≤ C)
    (ha : ∀ m n : ℕ, n ≤ m → 4 ≤ m + n →
      24 * (1 + (3 + C)) * marginalCost m n 0 < Real.sqrt q →
      ∀ r : ℕ, 2 ≤ r → r ≤ max 8 (m + n + 1) →
        ∀ z ∈ (marginalSpectrum K ι (2 * r) 0 0).support, ‖z‖ < 1)
    (hs : 24 * (1 + (3 + C)) * 12 < Real.sqrt q → 0 ≤ marginalSpectrum K ι 2 2 0 1)
    (hc : ∀ m n : ℕ, ∀ j : ℤ, n ≤ m → 0 ≤ j → m + n = 3 → (n ≠ 0 ∨ j ≠ 0) →
      24 * (1 + (3 + C)) * marginalCost m n j < Real.sqrt q →
      2 * (rawNegativeRank K ι m n j : ℝ) ≤
        C * marginalCost m n j * ((m + 1 : ℝ) * (n + 1 : ℝ)))
    (he : ∀ m n : ℕ, ∀ j : ℤ, n ≤ m → 0 ≤ j → 4 ≤ m + n →
      24 * (1 + (3 + C)) * marginalCost m n j < Real.sqrt q →
      let c := marginalSpectrum K ι m n j
      2 * (∑ z ∈ c.support with ‖z‖ < 1, max 0 (-(c z : ℝ))) ≤
        (2 + C) * marginalCost m n j * ((m + 1 : ℝ) * (n + 1 : ℝ))) :
    RemainingMixedHigh K ι (3 + C) := by
  refine remainingMixedHigh_of_even_and_counts ι hq hC ha hs ?_ ?_
  · intro m n j hn hj hd hx hl
    refine ⟨?_, hc m n j hn hj hd hx hl⟩
    intro i _ x h _
    exact raw_integral_weights_of_boundary ι hb m n j i (NecklaceTwistedOrigin.eigen h)
  intro m n j hn hj hd hl
  exact ⟨fun _ hz _ ↦ marginal_integral_weights_of_boundary ι hb m n j hz,
    he m n j hn hj hd hl⟩

end Products

/-! ## What would a nonzero index force at a puncture? -/

local notation "P" k:max => ProjectiveLine (pt k)

/-- The sheaf is lisse on no neighbourhood of the point. -/
def RamifiedAtPoint {k : Type} [Field k] [Finite k] [Fact (ringChar k ≠ 2)]
    {C : Scheme} [C.Over (pt k)] (G : WeilSheaf k 2 C) (x : C.finitePoints) : Prop :=
  ∀ V : C.Opens, x.val ∈ V → ¬((WeilSheaf.upperStar V.ι).obj G).IsLisse

private lemma ramified_of_nonintegral {k : Type} [Field k] [Finite k] [Fact (ringChar k ≠ 2)]
    {U C : Scheme} [U.Over (pt k)] [C.Over (pt k)]
    [SmoothOfRelativeDimension 1 (C ↘ pt k)] [GeometricallyConnected (C ↘ pt k)]
    [LocallyOfFiniteType (C ↘ pt k)] (j : U ⟶ C) [IsOpenImmersion j] [j.IsOver (pt k)]
    [QuasiCompact j] [IsDominant j] {F : WeilSheaf k 2 U} (hl : F.IsLisse)
    (hw : F.IsPunctuallyPureOfWeight ι 0) (x : C.finitePoints) (a : E)
    (ha : (((directImage j).obj F).stalk x).frobeniusEnd.HasEigenvalue a)
    (hn : ¬∃ w : ℤ, ‖ι a‖ = ((C ↘ pt k).residueCard x.val : ℝ) ^ ((w : ℝ) / 2)) :
    ‖ι a‖ < 1 ∧ RamifiedAtPoint ((directImage j).obj F) x := by
  have hh : ‖ι a‖ ≠ 1 := fun he ↦ hn ⟨0, by simp [he]⟩
  constructor
  · have h := IsLisse.hasWeightsAtMost_directImage j j.denseRange hl hw.hasWeightsAtMost x a ha
    exact lt_of_le_of_ne (by simpa only [zero_div, Real.rpow_zero] using h) hh
  intro V hx hl
  have h := hw.isPureOfWeight_stalk_directImage_of_isLisse j x V.ι
    (by rwa [Scheme.Opens.range_ι]) hl a ha
  exact hh (by simpa only [zero_div, Real.rpow_zero] using h)

/-- Failure of integral weights for an eigenvalue of norm less than one at a puncture
where the ordinary direct image is lisse on no neighbourhood. -/
def HasRamifiedNonintegralBoundary (k : Type) [Field k] [Finite k] [Fact (ringChar k ≠ 2)] :
    Prop :=
  ∃ (D : LisseOnDenseOpen k 2) (x : (P k).finitePoints) (a : E),
    D.sheaf.IsPunctuallyPureOfWeight ι 0 ∧ x.val ∉ Set.range (D.j ≫ chart k).base ∧
    RamifiedAtPoint (completion D) x ∧
    ((completion D).stalk x).frobeniusEnd.HasEigenvalue a ∧ ‖ι a‖ < 1 ∧
    ¬∃ w : ℤ, ‖ι a‖ = ((P k ↘ pt k).residueCard x.val : ℝ) ^ ((w : ℝ) / 2)

private lemma ramified_on_base (hq : q % 4 = 1) (hns : ¬IsSquare q)
    (hi : cubicIndex K ι ≠ 0) : HasRamifiedNonintegralBoundary ι K := by
  by_contra hn
  apply hi
  refine cubicIndex_eq_zero_of_boundary ι ?_ hq hns
  intro D hw x hx a ha
  by_contra h
  have : GeometricallyConnected (P K ↘ pt K) :=
    GeometricallyConnected.of_geometricallyIrreducible _
  have hr := ramified_of_nonintegral ι (D.j ≫ chart K) D.lisse hw x a ha h
  exact hn ⟨D, x, a, hw, hx, hr.2, ha, hr.1, h⟩

/-- A nonzero cubic index in any characteristic forces a ramified puncture with a
nonintegral negative weight over the prime field. The prime must be one modulo four.
Here ramification means that the direct image is lisse on no neighbourhood of the point. -/
theorem ramified_boundary_of_cubicIndex_ne_zero (hq : q % 4 = 1) (hi : cubicIndex K ι ≠ 0) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (_ : Fact (ringChar (ZMod p) ≠ 2)),
      p = ringChar K ∧ p % 4 = 1 ∧ HasRamifiedNonintegralBoundary ι (ZMod p) := by
  obtain ⟨n, hp, he⟩ := FiniteField.card K (ringChar K)
  have h₃ : ringChar K % 4 ≠ 3 := fun h ↦ hi (cubicIndex_eq_zero_of_ringChar_three ι hq h)
  have h₁ : ringChar K % 4 = 1 := by
    have h := hp.odd_of_ne_two Fact.out
    rw [Nat.odd_iff] at h
    omega
  let p := ringChar K
  have hprime : Fact p.Prime := ⟨hp⟩
  have hchar : Fact (ringChar (ZMod p) ≠ 2) := ⟨by rw [ZMod.ringChar_zmod_n]; exact Fact.out⟩
  have hc : Fintype.card (ZMod p) % 4 = 1 := by rw [ZMod.card]; exact h₁
  have hs : ¬IsSquare (Fintype.card (ZMod p)) := by rw [ZMod.card]; exact hp.prime.not_isSquare
  have he' : q = Fintype.card (ZMod p) ^ (n : ℕ) := by rw [ZMod.card]; exact he
  refine ⟨p, hprime, hchar, rfl, h₁, ramified_on_base ι hc hs ?_⟩
  rw [← cubicIndex_eq_of_card_pow ι hc hq ι (Nat.ne_of_gt n.prop) he']
  exact hi

end Paley.Arithmetic.MellinMultConv
