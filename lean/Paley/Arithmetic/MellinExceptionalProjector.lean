/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinHigherNegativeMass
public import Paley.Arithmetic.MellinFourthAxisAndMonodromy
import all Paley.Arithmetic.MellinHigherNegativeMass
import all Paley.Arithmetic.MellinRawCurvePerversity
import all Paley.Arithmetic.MellinMixedMiddle
import all Paley.Arithmetic.MellinMultConv
import all Paley.Arithmetic.MellinSealing
import all Paley.Arithmetic.MellinModTwoEuler
import all Paley.Arithmetic.MellinCubicGoodTwistExclusion
import all Paley.Arithmetic.MellinRankBound
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.TameRiemannHurwitz
import all Paley.Arithmetic.LegendreSymPower
import WeilConjectures.WeilSheaf.ArtinSchreierNormalization

/-!
# Symmetric convolution and its two exceptional characters

The signed permutation average `symFibre` is an explicit finite-field function. Its Mellin
transform is the symmetric character times the extension sign `legendreSign` already present
in the raw Legendre factors. Inverting the discrepancies at the trivial and quadratic
characters gives polynomial corrections. Their value at degree zero on even towers determines
the generic rank and the jump at one for any perverse realization of the average.

The coordinate permutations on raw summation variables act on finite sets. To realize
the average using `symRawProduct`, one still needs an action on the raw Weil complex with
the nonidentity traces in `HasRawCycleTraces`. The last two theorems separate this geometric
input from the fourth coefficient on minimal fields.

There is also a numerical reduction. The signed average at one has an integral spectrum
of signed mass $(m+1)(n+1)(m+n+|j|-1)$. Bounding its negative mass by $(m+1)(n+1)$
suffices for the marginal estimate together with the fourth coefficient. Every perverse
realization gives this bound.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

open AlgebraicGeometry

namespace Paley.Arithmetic.MellinMultConv

open FiniteField QuadraticKummer LegendreSymPower MellinSheaf MellinModTwoEuler NecklaceSealing
open Polynomial Chebyshev

attribute [local instance] extensionFintype extensionDecidableEq

local notation "E" => PadicAlgCl 2
local notation "pt" k:max => Spec (CommRingCat.of k)
variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)] (ι : E →+* ℂ)
local notation "q" => Fintype.card K
local notation "L" i:max => galoisExtension K i
local notation "G" => gmScheme K
local notation "χ" k:max => MulChar.ringHomComp (quadraticChar k) (Int.castRingHom ℂ)
local notation "D" m:max n:max => ((m + 1 : ℝ) * (n + 1 : ℝ))

/-! ## The two-root character and the polynomial at the trivial twist -/

/-- The discrepancy from using both actual roots at the trivial character. -/
def exceptionalDefect (m : ℕ) : ℂ[X] := C (m + 1 : ℂ) * X ^ m - U ℂ m

theorem exceptionalDefect_one (m : ℕ) : (exceptionalDefect m).eval 1 = 0 := by
  simp [exceptionalDefect, U_eval_one]

theorem exceptionalDefect_derivative (m : ℕ) :
    (derivative (exceptionalDefect m)).eval 1 = -(m * (m + 1) * (m - 1 : ℂ)) / 3 := by
  rw [exceptionalDefect, derivative_sub, derivative_C_mul, derivative_X_pow,
    eval_sub, eval_mul, eval_C, derivative_U_eval_one_eq_div]
  simp only [eval_mul, eval_C, Polynomial.eval_pow, eval_X, one_pow, Int.cast_natCast]
  ring

theorem one_sub_X_dvd_exceptionalDefect (m : ℕ) : 1 - X ∣ exceptionalDefect m := by
  rw [← neg_dvd, neg_sub, ← map_one (C : ℂ →+* ℂ[X]), dvd_iff_isRoot]
  exact exceptionalDefect_one m

theorem sq_one_sub_X_not_dvd_exceptionalDefect {m : ℕ} (hm : 2 ≤ m) :
    ¬ (1 - X) ^ 2 ∣ exceptionalDefect m := by
  rintro ⟨p, hp⟩
  have ht : (derivative (exceptionalDefect m)).eval 1 = 0 := by
    rw [hp, sq, derivative_mul, derivative_mul]
    simp
  rw [exceptionalDefect_derivative] at ht
  have hne : (m : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show m ≠ 1 by omega))
  have hpos : 0 < m := by omega
  have hmul : (m : ℂ) * (m + 1) ≠ 0 := by
    exact_mod_cast (show m * (m + 1) ≠ 0 by positivity)
  exact (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hmul hne)) (by norm_num)) ht

/-- The polynomial that remains after dividing the discrepancy by the torus order. -/
def exceptionalCorrection (m : ℕ) : ℂ[X] := X * (exceptionalDefect m / (1 - X))

private lemma defect_factor (m : ℕ) :
    (1 - X) * (exceptionalDefect m / (1 - X)) = exceptionalDefect m :=
  EuclideanDomain.mul_div_cancel' (by
      intro h
      have he := congrArg (eval (0 : ℂ)) h
      simp at he)
    (one_sub_X_dvd_exceptionalDefect m)

theorem exceptionalCorrection_one (m : ℕ) :
    (exceptionalCorrection m).eval 1 = m * (m + 1) * (m - 1 : ℂ) / 3 := by
  have h := congrArg (fun p : ℂ[X] ↦ (derivative p).eval 1) (defect_factor m)
  rw [derivative_mul, derivative_sub, derivative_one, derivative_X,
    exceptionalDefect_derivative] at h
  simp only [eval_add, eval_mul, eval_sub, eval_neg, eval_one, eval_X, sub_self, zero_mul,
    add_zero, zero_sub, neg_one_mul, neg_div, neg_inj] at h
  rw [exceptionalCorrection, eval_mul, eval_X, one_mul, h]

theorem exceptionalCorrection_cancel (m : ℕ) {Q : ℂ} (hQ : Q ≠ 0) :
    (Q - 1) * (exceptionalCorrection m).eval Q⁻¹ = (exceptionalDefect m).eval Q⁻¹ := by
  have h := congrArg (eval Q⁻¹) (defect_factor m)
  rw [exceptionalCorrection, eval_mul, eval_X, ← mul_assoc, sub_mul, mul_inv_cancel₀ hQ, one_mul]
  simpa only [eval_mul, eval_sub, eval_one, eval_X] using h

private lemma symTrace_unit (t : ℂ) (m : ℕ) :
    symTrace t 1 m = (U ℂ m).eval (t / 2) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [symTrace]
  | one => norm_num [symTrace]; ring
  | more m ih ih' =>
    rw [symTrace, ih, ih']
    push_cast
    rw [U_add_two, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X]
    ring

section Arithmetic

variable [DecidableEq K]

/-- The determinant is read off from the second norm lift. -/
def symMellin (hq : q % 4 = 1) (η : MulChar K ℂ) (m : ℕ) : ℂ :=
  let t := mellinSignedSum K hq η
  symTrace t ((t ^ 2 - normLiftSum hq η 2) / 2) m

omit [Fact (ringChar K ≠ 2)] in
theorem symMellin_of_ne_one (hq : q % 4 = 1) {η : MulChar K ℂ} (hη : η ≠ 1) (m : ℕ) :
    symMellin hq η m = (U ℂ m).eval (mellinSignedSum K hq η / 2) := by
  unfold symMellin
  dsimp only
  rw [mellinSignedSum_sq_sub_normLiftSum_two hq hη, div_self two_ne_zero, symTrace_unit]

omit [Fact (ringChar K ≠ 2)] in
theorem symMellin_one (hq : q % 4 = 1) (m : ℕ) :
    symMellin hq 1 m = (m + 1 : ℂ) * (q : ℂ)⁻¹ ^ m := by
  let u := (q : ℂ)⁻¹
  unfold symMellin
  dsimp only
  rw [mellinSignedSum_one_eq, normLiftSum_trivial,
    show ((2 / (q : ℂ)) ^ 2 - 2 / (q : ℂ) ^ 2) / 2 = u * u by unfold u; ring,
    show 2 / (q : ℂ) = u + u by unfold u; ring, symTrace_eq_twoSum, twoSum]
  refine (Finset.sum_congr rfl (g := fun _ ↦ u ^ m) fun i hi ↦ ?_).trans ?_
  · rw [← pow_add, Nat.add_sub_of_le (Finset.mem_range.mp hi |> Nat.le_of_lt_succ)]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add_one]

omit [Fact (ringChar K ≠ 2)] in
/-- Both roots also give every higher cycle trace, including the repeated root. -/
theorem exists_mellin_roots (hq : q % 4 = 1) (η : MulChar K ℂ) :
    ∃ a b : ℂ, mellinSignedSum K hq η = a + b ∧
      ∀ i, normLiftSum hq η i = a ^ i + b ^ i := by
  by_cases h : η = 1
  · subst η
    refine ⟨(q : ℂ)⁻¹, (q : ℂ)⁻¹, ?_, fun i ↦ ?_⟩
    · rw [mellinSignedSum_one_eq]; ring
    rw [normLiftSum_trivial]; ring
  obtain ⟨a, _, ha, he⟩ := mellinSignedSum_unit_pair_of_ne_one hq h
  exact ⟨a, a⁻¹, ha, he⟩

omit [Fact (ringChar K ≠ 2)] in
theorem symMellin_eq_twoSum (hq : q % 4 = 1) (η : MulChar K ℂ) (a b : ℂ)
    (ht : mellinSignedSum K hq η = a + b) (hp : ∀ i, normLiftSum hq η i = a ^ i + b ^ i)
    (m : ℕ) : symMellin hq η m = twoSum a b m := by
  unfold symMellin
  dsimp only
  rw [ht, hp, show ((a + b) ^ 2 - (a ^ 2 + b ^ 2)) / 2 = a * b by ring,
    symTrace_eq_twoSum]

end Arithmetic

/-! ## The character of the symmetric group on binary tensors -/

local notation "S" m:max => Equiv.Perm (Fin m)

/-- Diagonal trace in the tensor basis. Only words fixed by the permutation contribute. -/
def binaryPermutationTrace {m : ℕ} (a b : ℂ) (σ : S m) : ℂ :=
  ∑ w : Fin m → Fin 2, if w ∘ σ = w then a ^ ones w * b ^ (m - ones w) else 0

private lemma sum_fixed_weight {m : ℕ} (f : ℕ → ℂ) (w : Fin m → Fin 2) :
    (∑ σ : S m, if w ∘ σ = w then f (ones w) else 0) =
      ∑ i : Fin (m + 1), ∑ σ : S m,
        if word i ∘ σ = w then f i else 0 := by
  let k : Fin (m + 1) := ⟨ones w, Nat.lt_succ_of_le (ones_le w)⟩
  rw [Finset.sum_eq_single k]
  · obtain ⟨τ, ht⟩ := perm_of_ones (w := w)
      (u := word k) (ones_word k).symm
    refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_
    simp only [Equiv.coe_mulLeft, Equiv.Perm.coe_mul, ← Function.comp_assoc, ← ht]
    rfl
  · intro i hi h
    refine Finset.sum_eq_zero fun σ _ ↦ ite_eq_right fun he ↦ h (Fin.ext ?_)
    exact (ones_word i).symm.trans ((ones_perm _ σ).symm.trans (congrArg ones he))
  simp

theorem sum_binaryPermutationTrace (m : ℕ) (a b : ℂ) :
    ∑ σ : S m, binaryPermutationTrace a b σ = Fintype.card (S m) * twoSum a b m := by
  unfold binaryPermutationTrace
  rw [Finset.sum_comm]
  simp_rw [sum_fixed_weight (m := m) (fun i ↦ a ^ i * b ^ (m - i))]
  rw [Finset.sum_comm, twoSum, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]

section Characters

variable [DecidableEq K]

/-- The Jacobi factor uses the quadratic twist for negative exponents. -/
def symPhase (hq : q % 4 = 1) (j : ℤ) (η : MulChar K ℂ) : ℂ :=
  (jacobiPhase K hq (if j < 0 then η * χ K else η)) ^ j.natAbs

/-- The symmetric tensor character in the normalization of the extension field. -/
def symCharacter (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) (η : MulChar K ℂ) : ℂ :=
  symMellin hq η m * symMellin hq (η * χ K) n * symPhase hq j η

/-- The character of the virtual Chebyshev word. -/
def chebCharacter (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) (η : MulChar K ℂ) : ℂ :=
  (U ℂ m).eval (mellinSignedSum K hq η / 2) *
    (U ℂ n).eval (mellinSignedSum K hq (η * χ K) / 2) * symPhase hq j η

theorem chebCharacter_eq_transform (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) (η : MulChar K ℂ) :
    chebCharacter hq m n j η =
      mellinTransform (sumTrace ι (marginalTerms K ι m n j)) η := by
  rw [mellinTransform_marginalTerms, mellinTransform_phasePower ι _ hq,
    chebCharacter, symPhase, mellinSignedSum_eq_traceFunction ι hq,
    mellinSignedSum_eq_traceFunction ι hq]
  rfl

omit [Fact (ringChar K ≠ 2)] in
theorem symCharacter_eq_cheb (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) {η : MulChar K ℂ}
    (h : η ≠ 1) (h' : η ≠ χ K) :
    symCharacter hq m n j η = chebCharacter hq m n j η := by
  have ht : η * χ K ≠ 1 := fun e ↦ h' ((eq_inv_of_mul_eq_one_left e).trans chi_quad.inv)
  rw [symCharacter, symMellin_of_ne_one hq h, symMellin_of_ne_one hq ht, chebCharacter]

omit [Fact (ringChar K ≠ 2)] in
private lemma symPhase_bad (hq : q % 4 = 1) (j : ℤ) :
    symPhase hq j 1 = (-1 / (Real.sqrt q : ℂ)) ^ j.natAbs ∧
    symPhase hq j (χ K) = (-1 / (Real.sqrt q : ℂ)) ^ j.natAbs := by
  have hc := chi_ne_one hq
  have hs := jacobiSum_nontrivial_inv hc
  rw [chi_quad.inv, MulChar.ringHomComp_apply, Basic.quadraticChar_neg_one_of_card_mod_four hq,
    map_one] at hs
  unfold symPhase jacobiPhase
  split_ifs <;> simp only [one_mul, ← sq, chi_quad.sq_eq_one, hs, jacobiSum_one_nontrivial hc,
    and_self]

omit [Fact (ringChar K ≠ 2)] in
theorem symCharacter_trivial_sub (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) :
    symCharacter hq m n j 1 - chebCharacter hq m n j 1 =
      (exceptionalDefect m).eval (q : ℂ)⁻¹ *
        (U ℂ n).eval (mellinSignedSum K hq (χ K) / 2) *
        (-1 / (Real.sqrt q : ℂ)) ^ j.natAbs := by
  rw [symCharacter, chebCharacter, one_mul, symMellin_one,
    symMellin_of_ne_one hq (chi_ne_one hq), mellinSignedSum_one_eq,
    show 2 / (q : ℂ) / 2 = (q : ℂ)⁻¹ by ring, (symPhase_bad hq j).1,
    exceptionalDefect, eval_sub, eval_mul, eval_C, Polynomial.eval_pow, eval_X]
  ring

omit [Fact (ringChar K ≠ 2)] in
theorem symCharacter_quadratic_sub (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) :
    symCharacter hq m n j (χ K) - chebCharacter hq m n j (χ K) =
      (exceptionalDefect n).eval (q : ℂ)⁻¹ *
        (U ℂ m).eval (mellinSignedSum K hq (χ K) / 2) *
        (-1 / (Real.sqrt q : ℂ)) ^ j.natAbs := by
  rw [symCharacter, chebCharacter, ← sq, chi_quad.sq_eq_one, symMellin_one,
    symMellin_of_ne_one hq (chi_ne_one hq), mellinSignedSum_one_eq,
    show 2 / (q : ℂ) / 2 = (q : ℂ)⁻¹ by ring, (symPhase_bad hq j).2,
    exceptionalDefect, eval_sub, eval_mul, eval_C, Polynomial.eval_pow, eval_X]
  ring

omit [Fact (ringChar K ≠ 2)] in
private lemma norm_symMellin_le (hq : q % 4 = 1) (η : MulChar K ℂ) (m : ℕ) :
    ‖symMellin hq η m‖ ≤ m + 1 := by
  by_cases h : η = 1
  · rw [h, symMellin_one, norm_mul, norm_pow, norm_inv, Complex.norm_natCast,
      ← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
    have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := K)).le
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hq'))
  rw [symMellin_of_ne_one hq h]
  exact norm_eval_U_le (mellinSignedSum_real_of_quad hq η) (norm_mellinSignedSum_le_two hq η) m

omit [Fact (ringChar K ≠ 2)] in
theorem norm_symCharacter_sub_le (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) (η : MulChar K ℂ) :
    ‖symCharacter hq m n j η - chebCharacter hq m n j η‖ ≤ 2 * D m n := by
  have hp : ‖symPhase hq j η‖ ≤ 1 := by
    rw [symPhase, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (norm_jacobiPhase_le_one hq _)
  have hc (ξ : MulChar K ℂ) (d : ℕ) :=
    norm_eval_U_le (mellinSignedSum_real_of_quad hq ξ) (norm_mellinSignedSum_le_two hq ξ) d
  rw [two_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [symCharacter, norm_mul, norm_mul]
    exact (mul_le_of_le_one_right (by positivity) hp).trans
      (mul_le_mul (norm_symMellin_le hq η m) (norm_symMellin_le hq _ n)
        (norm_nonneg _) (by positivity))
  rw [chebCharacter, norm_mul, norm_mul]
  exact (mul_le_of_le_one_right (by positivity) hp).trans
    (mul_le_mul (hc η m) (hc _ n) (norm_nonneg _) (by positivity))

end Characters

/-! ## Inverting the two exceptional coefficients -/

section Inversion

variable [DecidableEq K]

omit [Fact (ringChar K ≠ 2)] in
private lemma invert_pair (hq : q % 4 = 1) (f : Kˣ → ℂ)
    (h : ∀ η : MulChar K ℂ, η ≠ 1 → η ≠ χ K → mellinTransform f η = 0) (x : Kˣ) :
    ((q : ℂ) - 1) * f x =
      mellinTransform f 1 + (χ K) (x⁻¹ : Kˣ) * mellinTransform f (χ K) := by
  classical
  let _ := Fintype.ofFinite (MulChar K ℂ)
  let g (u : Kˣ) := f (x * u)
  have hg (η : MulChar K ℂ) : mellinTransform g η = η (x⁻¹ : Kˣ) * mellinTransform f η := by
    rw [mellinTransform, mellinTransform, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun u ↦ ?_
    rw [Equiv.coe_mulLeft, ← mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel_left]
  have hc : Fintype.card (MulChar K ℂ) = q - 1 :=
    (Fintype.card_congr (MulChar.mulEquiv_units K ℂ).some.toEquiv).trans (Fintype.card_units K)
  have hs := sum_mellinTransform g
  rw [hc, Nat.cast_sub Fintype.card_pos, Nat.cast_one, show g 1 = f x by simp [g]] at hs
  rw [← hs, ← Finset.sum_subset (Finset.subset_univ {1, χ K}) ?_,
    Finset.sum_pair (chi_ne_one hq).symm, hg, hg, MulChar.one_apply (Units.isUnit _), one_mul]
  intro η _ hη
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hη
  rw [hg, h η hη.1 hη.2, mul_zero]

/-- The local correction for a point with quadratic value `c`. -/
def pointCorrection (m n : ℕ) (j : ℤ) (u t v c : ℂ) : ℂ :=
  ((exceptionalCorrection m).eval u * (U ℂ n).eval (t / 2) +
    c * (exceptionalCorrection n).eval u * (U ℂ m).eval (t / 2)) * (-1 / v) ^ j.natAbs

omit [Fact (ringChar K ≠ 2)] in
theorem invert_symCharacter_sub (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) (s : ℂ) (f : Kˣ → ℂ)
    (h : ∀ η : MulChar K ℂ,
      mellinTransform f η = s * (symCharacter hq m n j η - chebCharacter hq m n j η))
    (x : Kˣ) :
    f x = s * pointCorrection m n j (q : ℂ)⁻¹ (mellinSignedSum K hq (χ K))
      (Real.sqrt q) ((χ K) (x⁻¹ : Kˣ)) := by
  have hq' : (q : ℂ) ≠ 1 := by exact_mod_cast (Fintype.one_lt_card (α := K)).ne'
  apply mul_left_cancel₀ (sub_ne_zero.mpr hq')
  rw [invert_pair hq f (fun η h₁ h₂ ↦ by rw [h, symCharacter_eq_cheb hq m n j h₁ h₂,
    sub_self, mul_zero]), h, h, symCharacter_trivial_sub, symCharacter_quadratic_sub,
    ← exceptionalCorrection_cancel m (by positivity : (q : ℂ) ≠ 0),
    ← exceptionalCorrection_cancel n (by positivity : (q : ℂ) ≠ 0), pointCorrection]
  ring

end Inversion

/-- The sign of the constant normalization twist on the Legendre factors. -/
def legendreSign (m n r : ℕ) : ℂ := ((-1 : ℂ) ^ (r + 1)) ^ (m + n)

theorem legendreSign_eq_one {m n r : ℕ} (h : Odd r ∨ Even (m + n)) :
    legendreSign m n r = 1 := by
  unfold legendreSign
  rcases h with hr | hm
  · rw [hr.add_one.neg_pow, one_pow, one_pow]
  rw [← pow_mul, mul_comm, pow_mul, hm.neg_pow, one_pow, one_pow]

private lemma matches_at {r : ℕ} [Fact (ringChar (L r) ≠ 2)]
    {A : Combination K 2} {B : Combination (L r) 2} {s : ℂ}
    (h : Matches ι r s A B) (x : (L r)ˣ) :
    ι (extSum A r x) = s * sumTrace ι B x := by
  induction h with
  | nil => simp [extSum, sumTrace]
  | @cons a b d e h _ ih =>
    change ι (a.1 * extFn a.2 r x + extSum d r x) = s * (b.1 * trace ι b.2 x + sumTrace ι e x)
    rw [map_add, map_mul, map_intCast, h.1, h.2, ih, mul_add, mul_left_comm]

theorem marginalPointTrace_transform (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    {r : ℕ} (hr : r ≠ 0) (η : MulChar (L r) ℂ) :
    mellinTransform (fun x ↦ ι (marginalPointTrace ι m n j r x)) η =
      legendreSign m n r * chebCharacter (normLift_card hq hr) m n j η := by
  have : Fact (ringChar (L r) ≠ 2) := ⟨by rw [← Algebra.ringChar_eq K]; exact Fact.out⟩
  have hs : ((-1 : ℂ) ^ (r + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have h : Matches ι r 1 [(1, phasePower K ι j)] [(1, phasePower (L r) ι j)] :=
    .cons ⟨rfl, fun x ↦ by rw [ext_phase ι hr, one_mul]⟩ .nil
  have hn := match_chebyshev ι hr (ext_twisted ι _ _ hr (ext_legendre ι hr)) hs h n
  have hm := match_chebyshev ι hr (ext_legendre ι hr) hs hn m
  rw [mul_one, ← pow_add] at hm
  rw [chebCharacter_eq_transform ι, mellinTransform, mellinTransform, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mul_left_comm (legendreSign m n r)]
  exact congrArg (η x.val * ·) (matches_at ι hm x)

omit [Fact (ringChar K ≠ 2)] in
private lemma signed_discrepancy (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    {r : ℕ} (hr : r ≠ 0) (η : MulChar (L r) ℂ) :
    let h := normLift_card hq hr
    let δ := legendreSign m n r * (symCharacter h m n j η - chebCharacter h m n j η)
    (η ^ 4 ≠ 1 → δ = 0) ∧ (η ^ 4 = 1 → ‖δ‖ ≤ 2 * D m n) := by
  dsimp only
  constructor
  · intro h
    have h₁ : η ≠ 1 := fun e ↦ h (by rw [e, one_pow])
    have h₂ : η ≠ χ (L r) := fun e ↦ h (by
      rw [e, show 4 = 2 * 2 from rfl, pow_mul, chi_quad.sq_eq_one, one_pow])
    rw [symCharacter_eq_cheb _ _ _ _ h₁ h₂, sub_self, mul_zero]
  intro _
  rw [norm_mul, legendreSign, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_pow, one_mul]
  exact norm_symCharacter_sub_le _ _ _ _ _

section Comparison

variable (hq : Fintype.card K % 4 = 1) (m n : ℕ) (j : ℤ) (P : WeilComplex K 2 (gmScheme K))
  (ht : ∀ (r : ℕ) (hr : r ≠ 0) (η : MulChar (galoisExtension K r) ℂ),
    mellinTransform (fun x ↦ ι (P.traceFunction r (gmPoint K r x))) η =
      legendreSign m n r * symCharacter (normLift_card hq hr) m n j η)
include ht

theorem symCharacter_difference {r : ℕ} (hr : r ≠ 0) (η : MulChar (L r) ℂ) :
    mellinTransform (fun x ↦ ι (P.traceFunction r (gmPoint K r x)) -
      ι (marginalPointTrace ι m n j r x)) η =
      legendreSign m n r * (symCharacter (normLift_card hq hr) m n j η -
        chebCharacter (normLift_card hq hr) m n j η) := by
  rw [mul_sub, ← ht r hr, ← marginalPointTrace_transform ι hq m n j hr]
  simp only [mellinTransform, mul_sub, Finset.sum_sub_distrib]

theorem exceptionalComparison_of_symCharacter :
    ExceptionalComparison ι P m n j (2 * D m n) := by
  intro r hr η
  dsimp only
  rw [symCharacter_difference ι hq m n j P ht hr]
  exact signed_discrepancy hq m n j hr η

theorem pointTrace_sub_of_symCharacter {r : ℕ} (hr : r ≠ 0) (x : (L r)ˣ) :
    ι (P.traceFunction r (gmPoint K r x)) - ι (marginalPointTrace ι m n j r x) =
      legendreSign m n r * pointCorrection m n j (Fintype.card (L r) : ℂ)⁻¹
        (mellinSignedSum (L r) (normLift_card hq hr) (χ (L r)))
        (Real.sqrt (Fintype.card (L r))) ((χ (L r)) (x⁻¹ : (L r)ˣ)) :=
  invert_symCharacter_sub _ _ _ _ _ _ (symCharacter_difference ι hq m n j P ht hr) x

end Comparison

/-! ## Integral power sums and the even towers -/

open TameRH

private lemma map_series {f : ℕ → E} (h : Series ⊤ f) :
    PowerSum fun i ↦ ι (f i) := by
  obtain ⟨s, hs, he⟩ := h
  simp_rw [he, map_multiset_sum, Multiset.map_map, Function.comp_def, map_mul, map_pow]
  clear he
  induction s using Multiset.induction_on with
  | empty => simpa using (PowerSum.zero («E» := ℂ))
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (PowerSum.term _ ((_root_.map_ne_zero ι).mpr (hs a (Multiset.mem_cons_self _ _)).1)).add
      (ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb))

/-- The recurrence displays integrality after division by the torus order. -/
theorem exceptionalCorrection_add_two (m : ℕ) (u : ℂ) :
    (exceptionalCorrection (m + 2)).eval u =
      2 * u * (exceptionalCorrection (m + 1)).eval u - (exceptionalCorrection m).eval u +
        (m + 1 : ℂ) * u ^ (m + 1) * (1 + u) := by
  by_cases hu : u = 1
  · subst u
    simp only [exceptionalCorrection_one, one_pow]
    push_cast
    ring
  have he (k : ℕ) : (1 - u) * (exceptionalCorrection k).eval u =
      u * ((k + 1 : ℂ) * u ^ k - (U ℂ k).eval u) := by
    rw [exceptionalCorrection, eval_mul, eval_X, mul_left_comm]
    have h := congrArg (eval u) (defect_factor k)
    rw [eval_mul, eval_sub, eval_one, eval_X] at h
    rw [h, exceptionalDefect, eval_sub, eval_mul, eval_C, Polynomial.eval_pow, eval_X]
  apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hu))
  rw [he, mul_add, mul_sub (1 - u), mul_left_comm (1 - u) (2 * u), he, he]
  push_cast
  rw [U_add_two, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X]
  ring

private def IntegerPowers (f : ℕ → ℂ) : Prop :=
  ∃ c : ℂ →₀ ℤ, c 0 = 0 ∧ ∀ i, f i = powerEval i c

namespace IntegerPowers

variable {f g : ℕ → ℂ}

private lemma single (z : ℂ) (a : ℤ) (i : ℕ) :
    powerEval i (Finsupp.single z a) = (a : ℂ) * z ^ i := by
  change (Finsupp.single z a).sum (fun w b ↦ (b : ℂ) * w ^ i) = _
  rw [Finsupp.sum_single_index (by simp)]

private lemma base {z : ℂ} (hz : z ≠ 0) : IntegerPowers (fun i ↦ z ^ i) := by
  refine ⟨Finsupp.single z 1, Finsupp.single_eq_of_ne hz.symm, fun i ↦ ?_⟩
  rw [single]; simp

private lemma const (a : ℤ) : IntegerPowers (fun _ ↦ (a : ℂ)) := by
  refine ⟨Finsupp.single 1 a, Finsupp.single_eq_of_ne zero_ne_one, fun i ↦ ?_⟩
  rw [single]; simp

private lemma add (hf : IntegerPowers f) (hg : IntegerPowers g) :
    IntegerPowers (fun i ↦ f i + g i) := by
  obtain ⟨c, hc, he⟩ := hf
  obtain ⟨d, hd, ht⟩ := hg
  exact ⟨c + d, by simp [hc, hd], by simp [he, ht]⟩

private lemma sub (hf : IntegerPowers f) (hg : IntegerPowers g) :
    IntegerPowers (fun i ↦ f i - g i) := by
  obtain ⟨c, hc, he⟩ := hf
  obtain ⟨d, hd, ht⟩ := hg
  exact ⟨c - d, by simp [hc, hd], by simp [he, ht]⟩

private lemma mul (hf : IntegerPowers f) (hg : IntegerPowers g) :
    IntegerPowers (fun i ↦ f i * g i) := by
  obtain ⟨c, hc, he⟩ := hf
  obtain ⟨d, hd, ht⟩ := hg
  refine ⟨∑ z ∈ c.support, ∑ w ∈ d.support, Finsupp.single (z * w) (c z * d w), ?_, fun i ↦ ?_⟩
  · simp only [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun z hz ↦ Finset.sum_eq_zero fun w hw ↦ ?_
    exact Finsupp.single_eq_of_ne (mul_ne_zero
      (fun h ↦ Finsupp.mem_support_iff.mp hz ((congrArg c h).trans hc))
      (fun h ↦ Finsupp.mem_support_iff.mp hw ((congrArg d h).trans hd))).symm
  dsimp only
  rw [he, ht, map_sum]
  change (∑ z ∈ c.support, (c z : ℂ) * z ^ i) * (∑ w ∈ d.support, (d w : ℂ) * w ^ i) = _
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [single, Int.cast_mul, mul_pow]
  ring

private lemma pow (hf : IntegerPowers f) (k : ℕ) :
    IntegerPowers (fun i ↦ (f i) ^ k) := by
  induction k with
  | zero => simpa using const 1
  | succ k ih => simp only [pow_succ]; exact ih.mul hf

private lemma cheb (hf : IntegerPowers f) (k : ℕ) :
    IntegerPowers (fun i ↦ (U ℂ k).eval (f i / 2)) := by
  induction k using Nat.twoStepInduction with
  | zero => simpa using const 1
  | one => simpa [show ∀ z : ℂ, 2 * (z / 2) = z by intro z; ring] using hf
  | more k ih ih' =>
    push_cast
    simp only [U_add_two, eval_sub, eval_mul, eval_ofNat, eval_X,
      show ∀ z : ℂ, 2 * (z / 2) = z by intro z; ring]
    push_cast at ih'
    exact (hf.mul ih').sub ih

private lemma correction (hf : IntegerPowers f) (k : ℕ) :
    IntegerPowers (fun i ↦ (exceptionalCorrection k).eval (f i)) := by
  induction k using Nat.twoStepInduction with
  | zero => simpa [exceptionalCorrection, exceptionalDefect] using const 0
  | one =>
    have h : exceptionalDefect 1 = 0 := by
      simp [exceptionalDefect, one_add_one_eq_two, map_ofNat]
    simpa [exceptionalCorrection, h] using const 0
  | more k ih ih' =>
    simp_rw [exceptionalCorrection_add_two]
    simpa only [Int.cast_ofNat, Int.cast_add, Int.cast_natCast, Int.cast_one] using
      ((((const 2).mul hf).mul ih').sub ih).add
        (((const ((k : ℤ) + 1)).mul (hf.pow (k + 1))).mul ((const 1).add hf))

private lemma dilate (hf : IntegerPowers f) (d : ℕ) :
    PowerSum (fun i ↦ f (d * i)) := by
  obtain ⟨c, hc, he⟩ := hf
  simp_rw [he]
  change PowerSum (fun i ↦ ∑ z ∈ c.support, (c z : ℂ) * z ^ (d * i))
  induction c.support using Finset.induction_on with
  | empty => simpa using (PowerSum.zero («E» := ℂ))
  | @insert z s hz ih =>
    simp only [Finset.sum_insert hz, pow_mul]
    by_cases h : z = 0
    · simp only [h, hc, Int.cast_zero, zero_mul, zero_add]
      simpa only [pow_mul] using ih
    exact (PowerSum.term _ (pow_ne_zero d h)).add (by simpa only [pow_mul] using ih)

end IntegerPowers

section Tower

variable [DecidableEq K]

/-- Identity-fibre correction in every degree, extended to degree zero. -/
def identityCorrection (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) (i : ℕ) : ℂ :=
  legendreSign m n i * pointCorrection m n j ((q : ℂ)⁻¹ ^ i)
    (normLiftSum hq (χ K) i) ((Real.sqrt q : ℂ) ^ i) 1

omit [Fact (ringChar K ≠ 2)] in
private lemma identityCorrection_integral (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) :
    IntegerPowers (identityCorrection hq m n j) := by
  obtain ⟨a, ha, _, he⟩ := mellinSignedSum_unit_pair_of_ne_one hq (chi_ne_one hq)
  have ha' : a ≠ 0 := norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero)
  have hu := IntegerPowers.base (by positivity : (q : ℂ)⁻¹ ≠ 0)
  have hv := IntegerPowers.base (by positivity : (Real.sqrt q : ℂ)⁻¹ ≠ 0)
  have ht := (IntegerPowers.base ha').add (IntegerPowers.base (inv_ne_zero ha'))
  have hn : IntegerPowers (fun _ ↦ (-1 : ℂ)) := by simpa using IntegerPowers.const (-1)
  have hs := ((IntegerPowers.base (show (-1 : ℂ) ≠ 0 by simp)).mul hn).pow (m + n)
  have hx := (hn.mul hv).pow j.natAbs
  simp only [inv_pow, ← div_eq_mul_inv] at hx
  unfold identityCorrection legendreSign pointCorrection
  simp only [he, one_mul, pow_succ (-1 : ℂ)]
  exact hs.mul ((((hu.correction m).mul (ht.cheb n)).add
    ((hu.correction n).mul (ht.cheb m))).mul hx)

/-- The correction on the tower of even extensions of a point of degree `d`.
Its zeroth term records the change of Euler characteristic. -/
def evenCorrection (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) (d i : ℕ) : ℂ :=
  let r := d * (2 * i)
  (-1) ^ (m + n) * pointCorrection m n j ((q : ℂ)⁻¹ ^ r)
    (normLiftSum hq (χ K) r) ((Real.sqrt q : ℂ) ^ r) 1

omit [Fact (ringChar K ≠ 2)] in
private lemma correction_powers (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) (d : ℕ) :
    PowerSum (evenCorrection hq m n j d) := by
  have h := (identityCorrection_integral hq m n j).dilate (d * 2)
  unfold evenCorrection
  simpa only [identityCorrection, legendreSign, mul_assoc, pow_succ (-1 : ℂ),
    ((even_two_mul _).mul_left d).neg_pow, one_pow, one_mul] using h

omit [Fact (ringChar K ≠ 2)] in
theorem evenCorrection_powers (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) (d : ℕ) :
    ∃ s : Multiset (ℂ × ℂˣ), ∀ i, evenCorrection hq m n j d i =
      (s.map fun a ↦ a.1 * (a.2 : ℂ) ^ i).sum :=
  correction_powers hq m n j d

omit [Fact (ringChar K ≠ 2)] in
theorem evenCorrection_zero (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) (d : ℕ) :
    evenCorrection hq m n j d 0 = (-1 : ℂ) ^ (m + n + j.natAbs) *
      ((rankBound m n j : ℂ) - (m + 1 : ℂ) * (n + 1) * (m + n + (j.natAbs : ℂ))) := by
  have hr := congrArg Complex.ofReal (rankBound_cast_eq m n j)
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at hr
  push_cast at hr
  simp only [evenCorrection, pointCorrection, mul_zero, pow_zero, normLiftSum,
    dite_true, div_self (two_ne_zero (α := ℂ)), exceptionalCorrection_one, U_eval_one,
    Int.cast_natCast, div_one]
  rw [hr, pow_add _ (m + n)]
  ring

omit [Fact (ringChar K ≠ 2)] in
private lemma quad_lift_trace (hq : q % 4 = 1) {r : ℕ} (hr : r ≠ 0) :
    mellinSignedSum (L r) (normLift_card hq hr) (χ (L r)) = normLiftSum hq (χ K) r := by
  rw [normLiftSum, dite_eq_right hr]
  congr 1
  ext z
  simp only [normLift, MulChar.compLocalHom_apply, MulChar.ringHomComp_apply,
    NecklaceMC.char_norm (Basic.ringChar_ne_two_of_card_mod_four hq)]

end Tower

open CategoryTheory Limits WeilComplex WeilSheaf

attribute [local instance 1100] CategoryTheory.instOverClass
attribute [local instance] gm_dense torus_smooth

local notation "π₀" => G ↘ pt K
local notation "H" i:max => WeilComplex.homologySheaf i
local notation "one₀" => finitePointOfFieldPoint (gmBasePoint K 1)
local notation "b₀" m:max n:max j:max => ((m + n + Int.natAbs j : ℕ) : ℤ)
local notation "projRank" m:max n:max j:max => ((m + 1) * (n + 1) * (m + n + Int.natAbs j) : ℕ)

omit [Fintype K] in
private lemma quadratic_even [Finite K] {d i : ℕ} (hi : 2 * i ≠ 0)
    (e : L(d * (2 * i)) ≃+* galoisExtension (L d) (2 * i)) (x : (L d)ˣ) :
    (χ (L(d * (2 * i))))
      (((Units.mapEquiv e.toMulEquiv).symm (liftUnit (2 * i) x))⁻¹ : (L(d * (2 * i)))ˣ) = 1 := by
  have hk : ringChar (L d) ≠ 2 := by rw [← Algebra.ringChar_eq K]; exact Fact.out
  rw [← map_inv, liftUnit, ← map_inv, MulChar.ringHomComp_apply]
  change (Int.castRingHom ℂ) (quadraticChar _ (e.symm
    (algebraMap (L d) _ (x⁻¹ : (L d)ˣ)))) = 1
  rw [char_equiv, ← NecklaceMC.char_norm hk, Algebra.norm_algebraMap,
    finrank_galoisExtension _ _ hi, mul_comm 2, pow_mul,
    quadraticChar_sq_one' (pow_ne_zero i (x⁻¹).ne_zero), map_one]

omit [Fintype K] in
private lemma closed_two [Finite K] (P : WeilComplex K 2 G) (b : ℕ)
    (hz : ∀ k : ℤ, k ≠ (b : ℤ) - 1 → k ≠ (b : ℤ) → IsZero ((H k).obj P))
    (r : ℕ) (x : (L r)ˣ) (y : (G).finitePoints)
    (hy : finitePointOfFieldPoint (gmPoint K r x) = y) :
    P.traceFunction r (gmPoint K r x) =
      (-1 : E) ^ b * (LinearMap.trace E _
        ((((H (b : ℤ)).obj P).stalk y).frobeniusEnd ^ (r / (π₀).degreeOver y.val)) -
        LinearMap.trace E _ ((((H ((b : ℤ) - 1)).obj P).stalk y).frobeniusEnd ^
          (r / (π₀).degreeOver y.val))) := by
  rw [WeilComplex.traceFunction,
    finsum_eq_sum_of_support_subset _ (s := {(b : ℤ) - 1, (b : ℤ)}) ?_,
    Finset.sum_pair (by omega), WeilSheaf.traceFunction_eq_trace, WeilSheaf.traceFunction_eq_trace,
    hy, zsmul_eq_mul, zsmul_eq_mul, middle_sign, Units.val_neg, Int.coe_negOnePow_natCast]
  · push_cast
    ring
  intro k hk
  by_contra hn
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  exact hk (by simp only [WeilSheaf.traceFunction_eq_zero_of_isZero _ (hz k hn.1 hn.2), smul_zero])

section Rank

variable (hq : Fintype.card K % 4 = 1) (m n : ℕ) (j : ℤ) (P : WeilComplex K 2 (gmScheme K))
  (ht : ∀ (r : ℕ) (hr : r ≠ 0) (η : MulChar (galoisExtension K r) ℂ),
    mellinTransform (fun x ↦ ι (P.traceFunction r (gmPoint K r x))) η =
      legendreSign m n r * symCharacter (normLift_card hq hr) m n j η)
include ht

private lemma even_tower_trace [DecidableEq K] {d i : ℕ} (hd : d ≠ 0) (hi : i ≠ 0)
    [Fact (ringChar (L d) ≠ 2)] (x : (L d)ˣ)
    (e : L(d * (2 * i)) ≃+* galoisExtension (L d) (2 * i)) :
    ι (P.traceFunction (d * (2 * i)) (gmPoint K _
      ((Units.mapEquiv e.toMulEquiv).symm (liftUnit (2 * i) x)))) -
      ι (extSum (marginalTerms (L d) ι m n j) (2 * i) (liftUnit (2 * i) x)) =
        evenCorrection hq m n j d i := by
  have hi' : 2 * i ≠ 0 := mul_ne_zero two_ne_zero hi
  have hr := mul_ne_zero hd hi'
  let v := (Units.mapEquiv e.toMulEquiv).symm (liftUnit (2 * i) x)
  have hm := tower_marginal ι hd hi' (even_two_mul i) e m n j v
  rw [show Units.mapEquiv e.toMulEquiv v = liftUnit (2 * i) x from
    (Units.mapEquiv e.toMulEquiv).apply_symm_apply _] at hm
  rw [← hm, pointTrace_sub_of_symCharacter ι hq m n j P ht hr, quadratic_even hi' e x,
    quad_lift_trace hq hr, ext_card hr, Nat.cast_pow, Nat.cast_pow, sqrt_card_pow,
    Complex.ofReal_pow, ← inv_pow, legendreSign, pow_succ, ((even_two_mul i).mul_left d).neg_pow,
    one_pow, one_mul]
  rfl

local notation "rk" P:max i:max y:max =>
  Module.finrank E (FrobeniusModule.carrier
    (WeilSheaf.stalk (CategoryTheory.Functor.obj (H i) P) y))

private lemma corrected_euler [DecidableEq K]
    (hz : ∀ k : ℤ, k ≠ b₀ m n j - 1 → k ≠ b₀ m n j → IsZero ((H k).obj P))
    (y : (G).finitePoints) {d : ℕ} (hd : d ≠ 0) (hdeg : (π₀).degreeOver y.val = d)
    [Fact (ringChar (L d) ≠ 2)] (x : (L d)ˣ)
    (hx : finitePointOfFieldPoint (gmPoint K d x) = y) :
    (-1 : ℂ) ^ (m + n + j.natAbs) * ((rk P (b₀ m n j) y : ℂ) -
      rk P (b₀ m n j - 1) y) - (combinationEulerAt (marginalTerms (L d) ι m n j) x : ℂ) =
        evenCorrection hq m n j d 0 := by
  let b := b₀ m n j
  let F (a : ℤ) := ((H a).obj P).stalk y
  have hs (a : ℤ) := Series.trace (F a) (R := ⊤) (fun _ _ ↦ trivial)
  have hp := (((hs b).sub (hs (b - 1))).scale ((-1 : E) ^ (m + n + j.natAbs))).dilate 2
  obtain ⟨hu, h₀⟩ := extSum_series (marginalTerms (L d) ι m n j) x
  have he := (map_series ι (hp.sub (hu.dilate 2))).eq_at_zero
    (correction_powers hq m n j d) <| by
      intro i hi
      have hi' : 2 * i ≠ 0 := mul_ne_zero two_ne_zero hi
      obtain ⟨e, he⟩ := extension_equiv (k := K) hd _ hi'
      have hv := gm_point_tower x e he
      rw [hx] at hv
      rw [← even_tower_trace ι hq m n j P ht hd hi x e, closed_two P _ hz _ _ _ hv,
        hdeg, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd), map_sub]
  rw [mul_zero, h₀, pow_zero, pow_zero, LinearMap.trace_one, LinearMap.trace_one,
    map_sub, map_mul, map_sub, map_pow, map_neg, map_one, map_intCast, map_natCast,
    map_natCast] at he
  exact he

/-- The projected generic rank is the dimension times the word length. -/
theorem symCharacter_rank_closed
    (hz : ∀ k : ℤ, k ≠ b₀ m n j - 1 → k ≠ b₀ m n j → IsZero ((H k).obj P))
    (y : (G).finitePoints) (hy : y ≠ one₀)
    (hy' : Subsingleton ((((H (b₀ m n j)).obj P).stalk y).carrier)) :
    rk P (b₀ m n j - 1) y = projRank m n j := by
  classical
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
  have h := corrected_euler ι hq m n j P ht hz y hd rfl x hx
  rw [combinationEulerAt_marginalTerms_of_ne_one ι m n j hx', evenCorrection_zero,
    Module.finrank_zero_of_subsingleton, pow_succ] at h
  push_cast at h
  apply Nat.cast_injective (R := ℂ)
  apply mul_left_cancel₀ (by simp : (-1 : ℂ) ^ (m + n + j.natAbs) ≠ 0)
  push_cast
  linear_combination -h

/-- At one the jump in the Euler characteristic is still exactly the dimension. -/
theorem symCharacter_rank_one
    (hz : ∀ k : ℤ, k ≠ b₀ m n j - 1 → k ≠ b₀ m n j → IsZero ((H k).obj P)) :
    rk P (b₀ m n j) one₀ + projRank m n j =
      rk P (b₀ m n j - 1) one₀ + (m + 1) * (n + 1) := by
  classical
  have : Fact (ringChar (L 1) ≠ 2) := ⟨by rw [← Algebra.ringChar_eq K]; exact Fact.out⟩
  have h := corrected_euler ι hq m n j P ht hz one₀ (d := 1) one_ne_zero
    degree_one 1 (finitePoint_one _ _)
  have he : combinationEulerAt (marginalTerms (L 1) ι m n j) 1 =
      combinationEuler (marginalTerms (L 1) ι m n j) := rfl
  rw [he, combinationEuler_marginalTerms, evenCorrection_zero] at h
  push_cast at h
  apply Nat.cast_injective (R := ℂ)
  apply mul_left_cancel₀ (by simp : (-1 : ℂ) ^ (m + n + j.natAbs) ≠ 0)
  push_cast
  linear_combination h

/-- Perversity bounds the lower stalk by the generic rank. The Euler jump then
bounds the top stalk by the dimension. -/
theorem stalkBetti_le_of_symCharacter (hl : P.IsCurvePerverseGE (b₀ m n j))
    (hu : P.IsCurvePerverseLE (b₀ m n j)) :
    stalkBetti P ≤ (m + 1) * (n + 1) * (m + n + j.natAbs + 1) := by
  let b := b₀ m n j
  have hz (i : ℤ) (hi : i ≠ b - 1) (hi' : i ≠ b) : IsZero ((H i).obj P) := by
    rcases lt_or_gt_of_ne hi with h | h
    · exact hl.1 _ h
    exact hu.1 _ (by omega)
  have hr : rk P (b - 1) one₀ ≤ projRank m n j := by
    refine specialize_rank _ hl.2 _ (hu.2.insert one₀) _ (fun y hy ↦ ?_)
    rw [Set.mem_insert_iff, not_or] at hy
    exact symCharacter_rank_closed ι hq m n j P ht hz y hy.1
      (not_nontrivial_iff_subsingleton.mp hy.2)
  have he := symCharacter_rank_one ι hq m n j P ht hz
  have hb : stalkBetti P = rk P (b - 1) one₀ + rk P b one₀ := by
    rw [stalkBetti, finsum_eq_sum_of_support_subset _ (s := {b - 1, b}) ?_,
      Finset.sum_pair (by omega)]
    · rfl
    intro i hi
    by_contra hn
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    have : Subsingleton (stalkOne P i).carrier := subsingleton_stalk_of_isZero (hz i hn.1 hn.2) _
    exact hi Module.finrank_zero_of_subsingleton
  rw [hb, Nat.mul_succ]
  refine Nat.add_le_add hr ?_
  exact Nat.le_of_add_le_add_right (he.trans_le (by rw [add_comm]; exact Nat.add_le_add_left hr _))

end Rank

/-! ## Averaging and splitting on the raw complex -/

omit [Fact (ringChar K ≠ 2)] [Fintype K] in
private lemma inv_scalar [Finite K] (X : ProEtaleWeilSheaf K 2 G) {n : ℕ} (hn : n ≠ 0) :
    IsIso (n • 𝟙 X) := by
  have ne : (n : E) ≠ 0 := by exact_mod_cast hn
  have he := ProEtaleWeilSheaf.sum_smulEnd (Finset.range n) (fun _ ↦ (1 : E)) X
  rw [Finset.sum_const, Finset.sum_const, Finset.card_range,
    ProEtaleWeilSheaf.smulEnd_one, nsmul_eq_mul, mul_one] at he
  rw [he]
  exact ⟨ProEtaleWeilSheaf.smulEnd (n : E)⁻¹ X, by
    rw [ProEtaleWeilSheaf.smulEnd_smulEnd, inv_mul_cancel₀ ne, ProEtaleWeilSheaf.smulEnd_one],
    by rw [ProEtaleWeilSheaf.smulEnd_smulEnd, mul_inv_cancel₀ ne,
      ProEtaleWeilSheaf.smulEnd_one]⟩

omit [Fintype K] in
theorem isIso_nsmul_id_weilComplex [Finite K] (X : WeilComplex K 2 G) {n : ℕ} (hn : n ≠ 0) :
    IsIso (n • 𝟙 X) := by
  let Y : (WeilComplex.objectProperty K 2 G).FullSubcategory := X
  let F := (WeilComplex.objectProperty K 2 G).ι
  have : IsIso (F.map (n • 𝟙 Y)) := by
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, DerivedCategory.isIso_iff]
    intro i
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
    exact inv_scalar _ hn
  exact isIso_of_reflects_iso (n • 𝟙 Y) F

section Average

variable {k : Type} [Field k] [Finite k] [Fact (ringChar k ≠ 2)]
variable {A : Type} [Group A] [Fintype A] {P : WeilComplex k 2 (gmScheme k)}

/-- Average an action by inverting multiplication by the group order in the derived category. -/
def weilAverage (ρ : A →* CategoryTheory.End P) : P ⟶ P :=
  have := isIso_nsmul_id_weilComplex P (Fintype.card_ne_zero (α := A))
  (∑ g : A, (ρ g).asHom) ≫ inv (Fintype.card A • 𝟙 P)

private lemma cancel_card {X : WeilComplex k 2 (gmScheme k)} (n : ℕ) (hn : n ≠ 0)
    {f g : X ⟶ X} (h : n • f = n • g) : f = g := by
  have := isIso_nsmul_id_weilComplex X hn
  apply (cancel_mono (n • 𝟙 X)).mp
  rw [Preadditive.comp_nsmul, Preadditive.comp_nsmul, Category.comp_id, Category.comp_id, h]

theorem card_smul_weilAverage (ρ : A →* CategoryTheory.End P) :
    Fintype.card A • weilAverage ρ = ∑ g : A, (ρ g).asHom := by
  have := isIso_nsmul_id_weilComplex P (Fintype.card_ne_zero (α := A))
  rw [← Category.comp_id (weilAverage ρ), ← Preadditive.comp_nsmul, weilAverage,
    Category.assoc, IsIso.inv_hom_id, Category.comp_id]

theorem weilAverage_idempotent (ρ : A →* CategoryTheory.End P) :
    weilAverage ρ ≫ weilAverage ρ = weilAverage ρ := by
  have h (g : A) : weilAverage ρ ≫ (ρ g).asHom = weilAverage ρ := by
    apply cancel_card _ (Fintype.card_ne_zero (α := A))
    rw [← Preadditive.nsmul_comp, card_smul_weilAverage, Preadditive.sum_comp]
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun x ↦ ?_
    rw [Equiv.coe_mulLeft, map_mul, End.mul_asHom]
  apply cancel_card _ (Fintype.card_ne_zero (α := A))
  rw [← Preadditive.comp_nsmul, card_smul_weilAverage, Preadditive.comp_sum]
  simp only [h, Finset.sum_const, Finset.card_univ, card_smul_weilAverage]

end Average

local notation "W" m:max n:max => (S m × S n)

/-- The Koszul sign for permutations of two blocks of odd factors. -/
def rawKoszul {m n : ℕ} (g : W m n) : ℤˣ :=
  Equiv.Perm.sign g.1 * Equiv.Perm.sign g.2

section Projector

variable {m n : ℕ} {j : ℤ}

/-- Twist the unshifted action by both signs before averaging. -/
def koszulAction (ρ : W m n →* CategoryTheory.End (rawProduct K ι m n j)) :
    W m n →* CategoryTheory.End (rawProduct K ι m n j) where
  toFun g := (rawKoszul g : ℤ) • ρ g
  map_one' := by simp [rawKoszul]
  map_mul' g h := by
    have hs : rawKoszul (g * h) = rawKoszul g * rawKoszul h := by
      simp only [rawKoszul, Prod.fst_mul, Prod.snd_mul, map_mul]
      ac_rfl
    rw [hs, Units.val_mul, map_mul, mul_smul]
    simp only [smul_mul_assoc, mul_smul_comm]
    exact smul_comm _ _ _

/-- The projector on the raw convolution attached to a lift of the coordinate action. -/
def rawSymmetrizer (ρ : W m n →* CategoryTheory.End (rawProduct K ι m n j)) :
    rawProduct K ι m n j ⟶ rawProduct K ι m n j :=
  weilAverage (koszulAction ι ρ)

theorem rawSymmetrizer_idempotent
    (ρ : W m n →* CategoryTheory.End (rawProduct K ι m n j)) :
    rawSymmetrizer ι ρ ≫ rawSymmetrizer ι ρ = rawSymmetrizer ι ρ :=
  weilAverage_idempotent _

/-- The split image of the signed average. The argument `ρ` is the action on complexes. -/
def symRawProduct (hq : q % 4 = 1)
    (ρ : W m n →* CategoryTheory.End (rawProduct K ι m n j)) : WeilComplex K 2 G :=
  (rawProduct_idempotent_splits ι hq m n j _ (rawSymmetrizer_idempotent ι ρ)).choose

end Projector

private lemma projected_add (P : WeilComplex K 2 G) (r : ℕ) (x : (L r)ˣ) (p t : P ⟶ P) :
    projectedPointTrace (p + t) r x =
      projectedPointTrace p r x + projectedPointTrace t r x := by
  let y := finitePointOfFieldPoint (gmPoint K r x)
  obtain ⟨s, hs⟩ := P.exists_finset_isZero_homologySheaf
  let T (f : P ⟶ P) (i : ℤ) := (i.negOnePow : ℤ) • LinearMap.trace E _
    (MellinMultConv.onStalk y ((H i).map f) ∘ₗ
      (((H i).obj P).stalk y).frobeniusEnd ^ (r / (π₀).degreeOver y.val))
  have he (f : P ⟶ P) : projectedPointTrace f r x = ∑ i ∈ s, T f i := by
    change ∑ᶠ i, T f i = _
    refine finsum_eq_sum_of_support_subset _ fun i hi ↦ ?_
    by_contra hn
    have := subsingleton_stalk_of_isZero (hs i hn) y
    exact hi (by rw [show T f i = 0 by
      unfold T
      rw [LinearMap.trace_eq_zero_of_subsingleton, smul_zero]])
  rw [he, he, he, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have ha {A : WeilSheaf K 2 G} (f g : A ⟶ A) :
      MellinMultConv.onStalk y (f + g) =
        MellinMultConv.onStalk y f + MellinMultConv.onStalk y g :=
    LinearMap.ext (stalkAtMap_add _ _
      (Scheme.Hom.geometricFiberPointOfFinitePoint_comp_geometricGaloisFrobenius_pow π₀ y) f g)
  unfold T
  rw [Functor.map_add, ha, LinearMap.add_comp, map_add, smul_add]

/-- The Mellin transform with a complex endomorphism inserted is additive in that map. -/
def endMellin (P : WeilComplex K 2 G) (r : ℕ) (η : MulChar (L r) ℂ) : (P ⟶ P) →+ ℂ :=
  AddMonoidHom.mk' (fun p ↦ mellinTransform (fun x ↦ ι (projectedPointTrace p r x)) η)
    (by intro p t; simp only [mellinTransform, projected_add, map_add, mul_add,
      Finset.sum_add_distrib])

/-! ## Permutation cycles and norm lifts -/

section Cycles

variable {m : ℕ}

local notation "cycles" σ:max => Quotient (Equiv.Perm.SameCycle.setoid σ)

/-- Product over the cycles, including all cycles of length one. -/
def cycleProduct (σ : S m) (p : ℕ → ℂ) : ℂ := by
  classical
  let π : Fin m → cycles σ := Quotient.mk _
  exact ∏ c : cycles σ, p (Fintype.card {i // π i = c})

private lemma binary_weight (a b : ℂ) (w : Fin m → Fin 2) :
    (∏ i, if w i = 1 then a else b) = a ^ ones w * b ^ (m - ones w) := by
  have he := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i ↦ w i = 1)
  rw [Finset.card_univ, Fintype.card_fin] at he
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, ones, Finset.sum_boole]
  simp only [Nat.cast_id]
  congr 2
  omega

/-- Assigning one of the two eigenvalues to each orbit is equivalent to choosing a fixed word. -/
theorem cycleProduct_two (σ : S m) (a b : ℂ) :
    cycleProduct σ (fun i ↦ a ^ i + b ^ i) = binaryPermutationTrace a b σ := by
  classical
  let π : Fin m → cycles σ := Quotient.mk _
  let f (c : cycles σ) (j : Fin 2) := (if j = 1 then a else b) ^ Fintype.card {i // π i = c}
  have h : cycleProduct σ (fun i ↦ a ^ i + b ^ i) = ∏ c, ∑ j, f c j := by
    unfold cycleProduct
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    simp [f, π, Fin.sum_univ_two, add_comm]
  rw [h, Fintype.prod_sum, binaryPermutationTrace, ← Finset.sum_filter]
  refine Finset.sum_bij (fun w _ ↦ w ∘ π) ?_ ?_ ?_ ?_
  · intro w _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i ↦ congrArg w ?_⟩
    exact Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr .rfl)
  · intro w _ v _ he
    exact funext fun c ↦ Quotient.inductionOn c (fun i ↦ congrFun he i)
  · intro w hw
    have hf := (Finset.mem_filter.mp hw).2
    have he (i j : Fin m) (hij : σ.SameCycle i j) : w i = w j := by
      obtain ⟨n, rfl⟩ := hij.exists_nat_pow_eq
      clear hij
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact ih.trans (congrFun hf _).symm
    exact ⟨Quotient.lift w he, Finset.mem_univ _, rfl⟩
  intro w _
  rw [← binary_weight]
  simp only [Function.comp_apply]
  rw [← Fintype.prod_fiberwise' π (fun c ↦ if w c = 1 then a else b)]
  simp only [f, Finset.prod_const, Finset.card_univ]

omit [Fact (ringChar K ≠ 2)] in
/-- Frobenius traces at the cycle lengths average to the ordinary symmetric power. -/
theorem sum_cycleProduct_normLiftSum [DecidableEq K] (hq : q % 4 = 1) (η : MulChar K ℂ) :
    ∑ σ : S m, cycleProduct σ (normLiftSum hq η) = Fintype.card (S m) * symMellin hq η m := by
  obtain ⟨a, b, h, ht⟩ := exists_mellin_roots hq η
  rw [symMellin_eq_twoSum hq η a b h ht, funext ht]
  simp_rw [cycleProduct_two]
  exact sum_binaryPermutationTrace m a b

end Cycles

omit [Fact (ringChar K ≠ 2)] in
theorem symCharacter_regular [DecidableEq K] (hq : q % 4 = 1)
    (m n : ℕ) (j : ℤ) {η : MulChar K ℂ} (h : η ≠ 1) (h' : η ≠ χ K) :
    symCharacter hq m n j η =
      (U ℂ m).eval (mellinSignedSum K hq η / 2) *
        (U ℂ n).eval (mellinSignedSum K hq (η * χ K) / 2) * jacobiPhase K hq η ^ j := by
  rw [symCharacter_eq_cheb hq m n j h h', chebCharacter, symPhase]
  split_ifs with hj
  · have hr : ringChar ℂ ≠ ringChar K := by
      simpa only [ringChar.eq_zero] using (CharP.ringChar_ne_zero_of_finite K).symm
    have hm : η * χ K ≠ 1 := fun he ↦ h' ((eq_inv_of_mul_eq_one_left he).trans chi_quad.inv)
    have ht := jacobiSum_mul_jacobiSum_inv hr h (chi_ne_one hq) hm
    rw [chi_quad.inv, jacobi_inv_twist hq] at ht
    have hi : jacobiPhase K hq (η * χ K) = (jacobiPhase K hq η)⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      rw [jacobiPhase, jacobiPhase, div_mul_div_comm, ht, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast, div_self (by positivity)]
    rw [hi, inv_pow, ← zpow_natCast, Int.natCast_natAbs, abs_of_neg hj, zpow_neg, inv_inv]
  rw [← zpow_natCast, Int.natCast_natAbs, abs_of_nonneg (not_lt.mp hj)]

omit [Fact (ringChar K ≠ 2)] in
private lemma cycle_id [DecidableEq K] (hq : q % 4 = 1) (η : MulChar K ℂ) (m : ℕ) :
    cycleProduct (1 : S m) (normLiftSum hq η) = mellinSignedSum K hq η ^ m := by
  obtain ⟨a, b, h, ht⟩ := exists_mellin_roots hq η
  rw [funext ht, cycleProduct_two, h, binaryPermutationTrace]
  have he : ∏ _i : Fin m, ∑ k : Fin 2, (if k = 1 then a else b) = (a + b) ^ m := by
    simp [Fin.sum_univ_two, add_comm]
  rw [← he, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [binary_weight, ite_eq_left (by rfl)]

private lemma raw_extension {r : ℕ} (hr : r ≠ 0) [Fact (ringChar (L r) ≠ 2)]
    (m n : ℕ) (j : ℤ) (z : (L r)ˣ) :
    ι (extFn (rawProduct K ι m n j) r z) =
      legendreSign m n r * trace ι (rawProduct (L r) ι m n j) z := by
  unfold legendreSign
  induction m generalizing z with
  | zero =>
    rw [zero_add]
    induction n generalizing z with
    | zero =>
      rw [pow_zero, one_mul]
      exact ext_phase ι hr j z
    | succ n ih =>
      rw [pow_succ']
      have h := ext_convolution ι hr _ _ _ _ (ext_twisted ι _ _ hr (ext_legendre ι hr)) ih z
      simpa only [rawProduct, List.replicate_succ, iteratedMultConv, List.foldr_cons,
        List.replicate_zero, List.foldr_nil] using h
  | succ m ih =>
    rw [Nat.succ_add, pow_succ']
    have h := ext_convolution ι hr _ _ _ _ (ext_legendre ι hr) ih z
    simpa only [rawProduct, List.replicate_succ, iteratedMultConv, List.foldr_cons] using h

section Lift

variable {m n : ℕ} {j : ℤ} (hq : Fintype.card K % 4 = 1)
  (ρ : W m n →* CategoryTheory.End (rawProduct K ι m n j))

/-- Expected trace of an unshifted permutation on the raw word. -/
def rawCycleTrace (hq : q % 4 = 1) (j : ℤ) (g : W m n)
    {r : ℕ} (hr : r ≠ 0) (η : MulChar (L r) ℂ) : ℂ :=
  let h := normLift_card hq hr
  (rawKoszul g : ℤ) • (legendreSign m n r * (cycleProduct g.1 (normLiftSum h η) *
    cycleProduct g.2 (normLiftSum h (η * χ (L r))) * symPhase h j η))

/-- The ordinary trace formula gives the cycle identity for the identity permutation. -/
theorem rawCycleTrace_one {r : ℕ} (hr : r ≠ 0) (η : MulChar (L r) ℂ) :
    endMellin ι (rawProduct K ι m n j) r η (ρ 1).asHom =
      rawCycleTrace hq j (1 : W m n) hr η := by
  have : Fact (ringChar (L r) ≠ 2) := ⟨by rw [← Algebra.ringChar_eq K]; exact Fact.out⟩
  let A := rawProduct K ι m n j
  have hp (x : (L r)ˣ) : projectedPointTrace (ρ 1).asHom r x = extFn A r x := by
    have h := projectedPointTrace_retract (Retract.refl A) r x
    rw [map_one]
    change projectedPointTrace (𝟙 A) r x = A.traceFunction r (gmPoint K r x)
    simpa only [Retract.refl, Category.id_comp] using h
  have hq' := normLift_card hq hr
  have he : endMellin ι A r η (ρ 1).asHom = legendreSign m n r *
      mellinTransform (trace ι (rawProduct (L r) ι m n j)) η := by
    change mellinTransform (fun x ↦ ι (projectedPointTrace (ρ 1).asHom r x)) η = _
    rw [mellinTransform, mellinTransform, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hp, raw_extension ι hr, mul_left_comm]
  have hj (ξ : MulChar (L r) ℂ) : twistedMellin ι ξ = mellinSignedSum (L r) hq' ξ :=
    (mellinSignedSum_eq_traceFunction ι hq' ξ).symm
  rw [he, mellinTransform_rawProduct, mellinTransform_phasePower ι η hq', hj, hj]
  simp only [rawCycleTrace, rawKoszul, Prod.fst_one, Prod.snd_one, map_one,
    one_mul, Units.val_one, one_smul, cycle_id, symPhase, mul_assoc]

/-- The missing geometric condition on the action. Each nonidentity permutation
must give the product of the norm-lift traces over its cycles. -/
def HasRawCycleTraces (hq : q % 4 = 1)
    (ρ : W m n →* CategoryTheory.End (rawProduct K ι m n j)) : Prop :=
  ∀ g : W m n, g ≠ 1 → ∀ (r : ℕ) (hr : r ≠ 0) (η : MulChar (L r) ℂ),
    endMellin ι _ r η (ρ g).asHom = rawCycleTrace hq j g hr η

/-- No geometric trace input is needed if both blocks have at most one factor. -/
theorem hasRawCycleTraces_of_le_one (hm : m ≤ 1) (hn : n ≤ 1) :
    HasRawCycleTraces ι hq ρ := by
  have : Subsingleton (Fin m) := ⟨fun a b ↦ Fin.ext (by omega)⟩
  have : Subsingleton (Fin n) := ⟨fun a b ↦ Fin.ext (by omega)⟩
  exact fun g hg ↦ (hg (Subsingleton.elim g 1)).elim

theorem symRawProduct_split :
    ∃ s : Retract (symRawProduct ι hq ρ) (rawProduct K ι m n j),
      s.r ≫ s.i = rawSymmetrizer ι ρ :=
  (rawProduct_idempotent_splits ι hq m n j _ (rawSymmetrizer_idempotent ι ρ)).choose_spec

theorem symRawProduct_perverse :
    (symRawProduct ι hq ρ).IsCurvePerverseGE (b₀ m n j) ∧
      (symRawProduct ι hq ρ).IsCurvePerverseLE (b₀ m n j) := by
  obtain ⟨e, _⟩ := symRawProduct_split ι hq ρ
  have hl := (rawProduct_lower_and_compact ι hq m n j).1
  have hu := isCurvePerverseLE_rawProduct ι hq m n j
  refine ⟨⟨fun i hi ↦ (e.map (H i)).isZero (hl.1 i hi), ?_⟩,
    ⟨fun i hi ↦ (e.map (H i)).isZero (hu.1 i hi), ?_⟩⟩
  · intro A f hf hs
    exact hl.2 A (f ≫ (e.map (H (b₀ m n j - 1))).i) inferInstance hs
  exact hu.2.subset (support_subset_of_mono (e.map (H (b₀ m n j))).i)

end Lift

/-! ## The unshifted cycle formula on the fibres -/

section Sign

open Equiv.Perm

local notation "orbits" σ:max => Quotient (Equiv.Perm.SameCycle.setoid σ)

open Classical in
private lemma orbit_count {m : ℕ} (σ : S m) :
    Fintype.card (orbits σ) = m - σ.cycleType.sum + σ.cycleType.card := by
  let B := Function.fixedPoints σ ⊕ σ.cycleFactorsFinset
  let f (i : Fin m) : B :=
    if hi : i ∈ σ.support then
      Sum.inr ⟨σ.cycleOf i, cycleOf_mem_cycleFactorsFinset_iff.mpr hi⟩
    else Sum.inl ⟨i, notMem_support.mp hi⟩
  have hf (i k : Fin m) : f i = f k ↔ σ.SameCycle i k := by
    unfold f
    split_ifs with hi hk hk
    · rw [Sum.inr.injEq, Subtype.mk.injEq, sameCycle_iff_cycleOf_eq_of_mem_support hi hk]
    · exact iff_of_false (by simp) fun h ↦ hk (h.mem_support_iff.mp hi)
    · exact iff_of_false (by simp) fun h ↦ hi (h.mem_support_iff.mpr hk)
    erw [Sum.inl.injEq, Subtype.mk.injEq]
    refine ⟨fun he ↦ he.sameCycle _, fun h ↦ ?_⟩
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h hk
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, Equiv.Perm.mul_apply, notMem_support.mp hi, ← ih]
  let g : orbits σ → B := Quotient.lift f fun i k ↦ (hf i k).mpr
  have hg : Function.Bijective g := by
    constructor
    · intro u v
      induction u using Quotient.inductionOn with
      | _ i =>
        induction v using Quotient.inductionOn with
        | _ k => exact fun he ↦ Quotient.sound ((hf i k).mp he)
    rintro (⟨i, hi⟩ | ⟨c, hc⟩)
    · exact ⟨Quotient.mk _ i, dite_eq_right (notMem_support.mpr hi)⟩
    obtain ⟨i, hi⟩ := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
    have he := cycle_is_cycleOf hi hc
    have hi' := mem_cycleFactorsFinset_support_le hc hi
    refine ⟨Quotient.mk _ i, ?_⟩
    change f i = _
    simp only [f, dite_eq_left hi', ← he]
  rw [Fintype.card_of_bijective hg]
  change Fintype.card (Function.fixedPoints σ ⊕ σ.cycleFactorsFinset) = _
  rw [Fintype.card_sum, card_fixedPoints, Fintype.card_fin, Fintype.card_coe,
    cycleType_def, Multiset.card_map]
  rfl

/-- A cycle of length `k` contributes the extension sign `(-1)^(k+1)`.
Their product is precisely the Koszul sign. -/
theorem cycleProduct_sign {m : ℕ} (σ : S m) (p : ℕ → ℂ) :
    cycleProduct σ (fun k ↦ (-1) ^ (k + 1) * p k) =
      (Equiv.Perm.sign σ : ℤ) • cycleProduct σ p := by
  classical
  let π : Fin m → orbits σ := Quotient.mk _
  have hl : ∑ c : orbits σ, Fintype.card {i // π i = c} = m := by
    simpa using Fintype.sum_fiberwise' π (fun _ ↦ (1 : ℕ))
  have hs := sum_cycleType_le σ
  rw [Fintype.card_fin] at hs
  unfold cycleProduct
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib,
    hl, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, orbit_count,
    zsmul_eq_mul, sign_of_cycleType, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  push_cast
  rw [show m + (m - σ.cycleType.sum + σ.cycleType.card) =
    2 * (m - σ.cycleType.sum) + (σ.cycleType.sum + σ.cycleType.card) by omega,
    pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

end Sign

section Fibres

local notation "orbits" σ:max => Quotient (Equiv.Perm.SameCycle.setoid σ)

variable {m : ℕ} [DecidableEq K]

/-- Length of a cycle, including fixed points. -/
def orbitLength (σ : S m) (c : orbits σ) : ℕ := by
  classical
  exact Fintype.card {i // Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i = c}

private lemma orbitLength_ne_zero (σ : S m) (c : orbits σ) : orbitLength σ c ≠ 0 := by
  classical
  unfold orbitLength
  exact (Fintype.card_pos_iff.mpr ⟨⟨c.out, c.out_eq⟩⟩).ne'

omit [DecidableEq K] in
private lemma orbit_letter (hq : q % 4 = 1) (η ξ : MulChar K ℂ) {k : ℕ} (hk : k ≠ 0) :
    (∑ x : (L k)ˣ, η (Algebra.norm K x.val) * (ξ (Algebra.norm K x.val) *
      ι (extFn (legendreKernel K 2 ι).extend k x))) =
      (-1) ^ (k + 1) * normLiftSum hq (η * ξ) k := by
  have : Fact (ringChar (L k) ≠ 2) := ⟨by rw [← Algebra.ringChar_eq K]; exact Fact.out⟩
  have h := normLift_card hq hk
  have he : mellinSignedSum (L k) h (normLift (η * ξ) k) =
      twistedMellin ι (normLift (η * ξ) k) := mellinSignedSum_eq_traceFunction ι h _
  rw [normLiftSum, dite_eq_right hk, he, ← mellinTransform_legendreKernel,
    mellinTransform, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ext_legendre ι hk]
  change _ = _ * ((η * ξ) (Algebra.norm K x.val) * _)
  rw [MulChar.mul_apply]
  ring

/-- A free variable on each cycle is defined over the extension of its length.
The product constraint uses the norm of each such variable. -/
def cycleIntegrate (σ : S m) (ξ : MulChar K ℂ) (f : Kˣ → ℂ) (t : Kˣ) : ℂ := by
  classical
  let N (c : orbits σ) := Units.map (Algebra.norm K : L(orbitLength σ c) →* K)
  exact ∑ x : (c : orbits σ) → (L(orbitLength σ c))ˣ,
    (∏ c, ξ (N c (x c)) * ι ((legendreKernel K 2 ι).extend.traceFunction
      (orbitLength σ c) (gmPoint K _ (x c)))) *
      f (t * (∏ c, N c (x c))⁻¹)

theorem mellinTransform_cycleIntegrate (hq : q % 4 = 1) (σ : S m)
    (ξ : MulChar K ℂ) (f : Kˣ → ℂ) (η : MulChar K ℂ) :
    mellinTransform (cycleIntegrate ι σ ξ f) η =
      ((Equiv.Perm.sign σ : ℤ) • cycleProduct σ (normLiftSum hq (η * ξ))) *
        mellinTransform f η := by
  classical
  let N (c : orbits σ) := Units.map (Algebra.norm K : L(orbitLength σ c) →* K)
  let w (c : orbits σ) (x : (L(orbitLength σ c))ˣ) :=
    ξ (N c x) * ι (extFn (legendreKernel K 2 ι).extend (orbitLength σ c) x)
  have he : (Equiv.Perm.sign σ : ℤ) • cycleProduct σ (normLiftSum hq (η * ξ)) =
      ∏ c : orbits σ, ∑ x : (L(orbitLength σ c))ˣ, η (N c x) * w c x := by
    rw [← cycleProduct_sign, cycleProduct]
    exact Finset.prod_congr rfl fun c _ ↦ (orbit_letter ι hq η ξ (orbitLength_ne_zero σ c)).symm
  rw [he, Fintype.prod_sum, Finset.sum_mul, mellinTransform, mellinTransform]
  unfold cycleIntegrate
  conv_lhs => simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  let u := ∏ c, N c (x c)
  symm
  refine Fintype.sum_equiv (Equiv.mulRight u) _ _ fun y ↦ ?_
  change _ = η ↑(y * u) * ((∏ c, w c (x c)) * f (y * u * u⁻¹))
  rw [Finset.prod_mul_distrib, mul_inv_cancel_right, Units.val_mul, map_mul,
    show (u : K) = ∏ c, (N c (x c) : K) from Units.coe_prod _ _, map_prod]
  ring

end Fibres

section FixedPoints

variable {m n : ℕ}

/-- The same permutation action as on the integration variables, now on the two
binary tensor bases. Fixed pairs factor into fixed words in the two blocks. -/
theorem rawFibreAction_fixed_sum (g : W m n) (a b c d : ℂ) :
    (∑ w : (Fin m → Fin 2) × (Fin n → Fin 2),
      if rawFibreAction (Fin 2) m n g⁻¹ w = w then
        a ^ ones w.1 * b ^ (m - ones w.1) * (c ^ ones w.2 * d ^ (n - ones w.2)) else 0) =
      cycleProduct g.1 (fun i ↦ a ^ i + b ^ i) * cycleProduct g.2 (fun i ↦ c ^ i + d ^ i) := by
  rw [cycleProduct_two, cycleProduct_two, binaryPermutationTrace, binaryPermutationTrace,
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have he : rawFibreAction (Fin 2) m n g⁻¹ (u, v) = (u ∘ g.1, v ∘ g.2) := rfl
  rw [he]
  by_cases hu : u ∘ g.1 = u <;> by_cases hv : v ∘ g.2 = v <;> simp [hu, hv]

/-- The unshifted fibre sum for a permutation. A cycle contributes one free
extension variable. Its norm acts on the last coordinate. -/
def cycleFibre (j : ℤ) (g : W m n) (r : ℕ) (x : (L r)ˣ) : ℂ := by
  have : Fact (ringChar (L r) ≠ 2) := ⟨by rw [← Algebra.ringChar_eq K]; exact Fact.out⟩
  exact legendreSign m n r * cycleIntegrate ι g.1 1
    (cycleIntegrate ι g.2 (χ (L r)) (trace ι (phasePower (L r) ι j))) x

theorem mellinTransform_cycleFibre (hq : q % 4 = 1) (j : ℤ) (g : W m n)
    {r : ℕ} (hr : r ≠ 0) (η : MulChar (L r) ℂ) :
    mellinTransform (cycleFibre ι j g r) η = rawCycleTrace hq j g hr η := by
  have : Fact (ringChar (L r) ≠ 2) := ⟨by rw [← Algebra.ringChar_eq K]; exact Fact.out⟩
  have hs (s : ℂ) (f : (L r)ˣ → ℂ) :
      mellinTransform (fun x ↦ s * f x) η = s * mellinTransform f η := by
    rw [mellinTransform, mellinTransform, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  have h := normLift_card hq hr
  unfold cycleFibre
  rw [hs, mellinTransform_cycleIntegrate ι h, mellinTransform_cycleIntegrate ι h,
    mul_one, mellinTransform_phasePower ι η h, rawCycleTrace, rawKoszul, Units.val_mul]
  simp only [symPhase, zsmul_eq_mul, Int.cast_mul]
  ring

omit [Fact (ringChar K ≠ 2)] in
private lemma recover_trace [DecidableEq K] (hq : q % 4 = 1) {f g : Kˣ → ℂ}
    (h : ∀ η : MulChar K ℂ, mellinTransform f η = mellinTransform g η) : f = g := by
  have he (η : MulChar K ℂ) : mellinTransform (fun x ↦ f x - g x) η = 0 := by
    simpa only [mellinTransform, mul_sub, Finset.sum_sub_distrib] using sub_eq_zero.mpr (h η)
  funext x
  have hc := invert_pair hq _ (fun η _ _ ↦ he η) x
  rw [he, he, mul_zero, add_zero] at hc
  have hn : (q : ℂ) ≠ 1 := by exact_mod_cast (Fintype.one_lt_card (α := K)).ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left (sub_ne_zero.mpr hn))

/-- For the identity this recovers the original integral on the raw fibre. -/
theorem cycleFibre_one (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) {r : ℕ}
    (hr : r ≠ 0) (x : (L r)ˣ) :
    cycleFibre ι j (1 : W m n) r x = ι (∑ w, rawFibreWeight ι m n j r x w) := by
  let A := rawProduct K ι m n j
  let ρ : W m n →* CategoryTheory.End A := 1
  have h : cycleFibre ι j (1 : W m n) r = fun x ↦ ι (projectedPointTrace (𝟙 A) r x) := by
    apply recover_trace (normLift_card hq hr)
    intro η
    rw [mellinTransform_cycleFibre ι hq j _ hr, ← rawCycleTrace_one ι hq ρ hr]
    rfl
  have hp := projectedPointTrace_retract (Retract.refl A) r x
  simp only [Retract.refl, Category.id_comp] at hp
  exact (congrFun h x).trans (congrArg ι (hp.trans
    (traceFunction_rawProduct_eq_sum ι m n j hr x)))

/-- The geometric condition can be stated just on each fibre, with no reference
to Mellin characters, determinants, or symmetric powers. -/
theorem hasRawCycleTraces_iff_fibres (hq : q % 4 = 1) {j : ℤ}
    (ρ : W m n →* CategoryTheory.End (rawProduct K ι m n j)) :
    HasRawCycleTraces ι hq ρ ↔ ∀ g : W m n, g ≠ 1 → ∀ r : ℕ, r ≠ 0 → ∀ x : (L r)ˣ,
      ι (projectedPointTrace (ρ g).asHom r x) = cycleFibre ι j g r x := by
  constructor
  · intro h g hg r hr
    apply congrFun
    apply recover_trace (normLift_card hq hr)
    intro η
    rw [mellinTransform_cycleFibre ι hq j g hr]
    exact h g hg r hr η
  intro h g hg r hr η
  change mellinTransform (fun x ↦ ι (projectedPointTrace (ρ g).asHom r x)) η = _
  rw [funext (h g hg r hr), mellinTransform_cycleFibre ι hq j g hr]

end FixedPoints

/-- The signed cycle average as a finite-field function, defined without any action
on the complex. -/
def symFibre (m n : ℕ) (j : ℤ) (r : ℕ) (x : (L r)ˣ) : ℂ :=
  (Fintype.card (W m n) : ℂ)⁻¹ *
    ∑ g : W m n, (rawKoszul g : ℤ) • cycleFibre ι j g r x

omit [Fact (ringChar K ≠ 2)] in
theorem sum_signed_rawCycleTrace (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) {r : ℕ}
    (hr : r ≠ 0) (η : MulChar (L r) ℂ) :
    (∑ g : W m n, (rawKoszul g : ℤ) • rawCycleTrace hq j g hr η) =
      Fintype.card (W m n) * (legendreSign m n r *
        symCharacter (normLift_card hq hr) m n j η) := by
  simp only [rawCycleTrace, smul_smul, ← Units.val_mul, Int.units_mul_self,
    Units.val_one, one_smul]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, sum_cycleProduct_normLiftSum,
    Fintype.card_prod, Nat.cast_mul, symCharacter]
  ring

/-- The symmetric character formula for the fibre sum holds before geometric realization. -/
theorem mellinTransform_symFibre (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) {r : ℕ}
    (hr : r ≠ 0) (η : MulChar (L r) ℂ) :
    mellinTransform (symFibre ι m n j r) η =
      legendreSign m n r * symCharacter (normLift_card hq hr) m n j η := by
  have hc : (Fintype.card (W m n) : ℂ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hc
  rw [← sum_signed_rawCycleTrace hq m n j hr η, mellinTransform, Finset.mul_sum]
  simp_rw [symFibre, mul_left_comm (Fintype.card (W m n) : ℂ) (η _), mul_inv_cancel_left₀ hc,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [← mellinTransform_cycleFibre ι hq j g hr, mellinTransform, Finset.smul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ mul_smul_comm _ _ _

/-- With the extension sign removed the signed fibre average gives the required product
on every character other than the trivial and quadratic characters. -/
theorem mellinTransform_symFibre_regular (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    {r : ℕ} (hr : r ≠ 0) {η : MulChar (L r) ℂ}
    (h : η ≠ 1) (h' : η ≠ χ(L r)) :
    let hq' := normLift_card hq hr
    legendreSign m n r *
        mellinTransform (symFibre ι m n j r) η =
      (U ℂ m).eval (mellinSignedSum (L r) hq' η / 2) *
        (U ℂ n).eval (mellinSignedSum (L r) hq' (η * χ (L r)) / 2) *
        jacobiPhase (L r) hq' η ^ j := by
  dsimp only
  rw [mellinTransform_symFibre ι hq m n j hr, ← mul_assoc, ← sq, legendreSign, ← pow_mul,
    mul_comm (m + n) 2, pow_mul, ← pow_mul (-1 : ℂ) (r + 1) 2, mul_comm (r + 1) 2,
    pow_mul, neg_one_sq,
    one_pow, one_pow, one_mul, symCharacter_regular _ _ _ _ h h']

/-- Mellin inversion leaves exactly two explicit polynomial corrections on the fibres. -/
theorem symFibre_sub_marginalPointTrace (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    {r : ℕ} (hr : r ≠ 0) (x : (L r)ˣ) :
    symFibre ι m n j r x - ι (marginalPointTrace ι m n j r x) =
      legendreSign m n r * pointCorrection m n j (Fintype.card (L r) : ℂ)⁻¹
        (mellinSignedSum (L r) (normLift_card hq hr) (χ (L r)))
        (Real.sqrt (Fintype.card (L r))) ((χ (L r)) (x⁻¹ : (L r)ˣ)) := by
  refine invert_symCharacter_sub _ _ _ _ _
    (fun y ↦ symFibre ι m n j r y - ι (marginalPointTrace ι m n j r y)) ?_ x
  intro η
  rw [mul_sub, ← mellinTransform_symFibre ι hq m n j hr,
    ← marginalPointTrace_transform ι hq m n j hr]
  simp only [mellinTransform, mul_sub, Finset.sum_sub_distrib]

/-! ## The signed spectrum at the identity -/

private lemma budget_of_betti (m n : ℕ) (j : ℤ) (t : ℕ)
    (ht : t ≤ (m + 1) * (n + 1) * (m + n + j.natAbs + 1)) :
    (t : ℝ) + 4 * (2 * D m n) ≤
      9 * marginalCost m n j * D m n := by
  have hb := Nat.cast_le (α := ℝ) |>.mpr ht
  push_cast at hb
  have hj : (j.natAbs : ℝ) = |(j : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [hj] at hb
  refine (add_le_add_left hb _).trans ?_
  rw [← mul_assoc (4 : ℝ), mul_comm (D m n), ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold marginalCost
  nlinarith [abs_nonneg (j : ℝ)]

section Identity

local notation "M₀" m:max n:max j:max => marginalTerms K ι m n j
local notation "ε" m:max n:max j:max => ((-1 : ℂ) ^ (m + n + Int.natAbs j + 1))

theorem symFibre_one_sub (hq : q % 4 = 1) [DecidableEq K] (m n : ℕ) (j : ℤ)
    {i : ℕ} (hi : i ≠ 0) :
    symFibre (K := K) ι m n j i 1 - ι (combinationPowerTrace (M₀ m n j) i) =
      identityCorrection hq m n j i := by
  have h := symFibre_sub_marginalPointTrace ι hq m n j hi 1
  rw [inv_one, Units.val_one, map_one, quad_lift_trace hq hi, ext_card hi,
    Nat.cast_pow, Nat.cast_pow, sqrt_card_pow, Complex.ofReal_pow, ← inv_pow] at h
  exact h

/-- A signed sum of powers with integral multiplicities exists without a geometric lift.
The extension to degree zero fixes its mass. -/
theorem exists_symFibreSpectrum (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) :
    ∃ c : ℂ →₀ ℤ, c 0 = 0 ∧
      (∑ z ∈ c.support, c z) = ((projRank m n j : ℕ) : ℤ) - (m + 1 : ℤ) * (n + 1) ∧
      ∀ i : ℕ, i ≠ 0 → ε m n j * symFibre (K := K) ι m n j i 1 =
        ∑ z ∈ c.support, (c z : ℂ) * z ^ i := by
  classical
  have ha : IntegerPowers (fun i ↦ ε m n j * ι (combinationPowerTrace (M₀ m n j) i)) :=
    exists_marginalSpectrum ι m n j
  have hs : IntegerPowers (fun _ ↦ ε m n j) := by
    simpa using IntegerPowers.const ((-1 : ℤ) ^ (m + n + j.natAbs + 1))
  obtain ⟨c, hc, he⟩ := ha.add (hs.mul (identityCorrection_integral hq m n j))
  refine ⟨c, hc, ?_, fun i hi ↦ ?_⟩
  · have h := he 0
    change _ + _ = ∑ z ∈ c.support, (c z : ℂ) * z ^ 0 at h
    have hc₀ : identityCorrection hq m n j 0 = evenCorrection hq m n j 1 0 := by
      simp [identityCorrection, evenCorrection, legendreSign]
    rw [hc₀, evenCorrection_zero, marginalSpectrum_powers] at h
    simp only [pow_zero, mul_one, ← Int.cast_sum, marginalSpectrum_mass] at h
    apply Int.cast_injective (α := ℂ)
    rw [← h]
    push_cast
    rw [pow_succ, mul_right_comm, ← mul_assoc ((-1 : ℂ) ^ (m + n + j.natAbs)), ← sq,
      ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow,
      ← Int.natCast_natAbs, Int.cast_natCast]
    ring
  rw [← sub_add_cancel (symFibre (K := K) ι m n j i 1) (ι (combinationPowerTrace (M₀ m n j) i)),
    symFibre_one_sub ι hq m n j hi, add_comm (identityCorrection _ _ _ _ _), mul_add]
  exact he i

/-- The unique multiplicities of the shifted signed average over all extensions. -/
def symFibreSpectrum (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) : ℂ →₀ ℤ :=
  (exists_symFibreSpectrum ι hq m n j).choose

variable (hq : Fintype.card K % 4 = 1) (m n : ℕ) (j : ℤ)
local notation "c₀" => symFibreSpectrum ι hq m n j

theorem symFibreSpectrum_mass :
    (∑ z ∈ (c₀).support, c₀ z) = ((projRank m n j : ℕ) : ℤ) - (m + 1 : ℤ) * (n + 1) :=
  (exists_symFibreSpectrum ι hq m n j).choose_spec.2.1

theorem symFibreSpectrum_powers {i : ℕ} (hi : i ≠ 0) :
    ε m n j * symFibre (K := K) ι m n j i 1 = ∑ z ∈ (c₀).support, (c₀ z : ℂ) * z ^ i :=
  (exists_symFibreSpectrum ι hq m n j).choose_spec.2.2 i hi

theorem symFibreSpectrum_unique {c : ℂ →₀ ℤ} (hc : c 0 = 0)
    (he : ∀ i : ℕ, i ≠ 0 → ε m n j * symFibre (K := K) ι m n j i 1 =
      ∑ z ∈ c.support, (c z : ℂ) * z ^ i) : c = c₀ := by
  ext z
  by_cases hz : z = 0
  · rw [hz, hc, symFibreSpectrum, (exists_symFibreSpectrum ι hq m n j).choose_spec.1]
  exact equal_of_powers _ _ (fun i hi ↦
    (he i hi).symm.trans (symFibreSpectrum_powers ι hq m n j hi)) hz

include hq in
private lemma symFibre_one_bound {i : ℕ} (hi : i ≠ 0) :
    ‖symFibre (K := K) ι m n j i 1 - ι (combinationPowerTrace (M₀ m n j) i)‖ ≤
      4 * (2 * D m n) / Real.sqrt q ^ i := by
  have h := normLift_card hq hi
  let f (x : (L i)ˣ) := symFibre ι m n j i x - ι (marginalPointTrace ι m n j i x)
  have he (η : MulChar (L i) ℂ) :
      mellinTransform f η = legendreSign m n i * (symCharacter h m n j η -
        chebCharacter h m n j η) := by
    rw [mul_sub, ← mellinTransform_symFibre ι hq m n j hi,
      ← marginalPointTrace_transform ι hq m n j hi]
    simp only [f, mellinTransform, mul_sub, Finset.sum_sub_distrib]
  have hu : ‖f 1‖ ≤ 4 * (2 * D m n) / Real.sqrt (Fintype.card (L i)) := by
    apply exceptional_bound h f (by positivity)
    intro η
    rw [he]
    exact signed_discrepancy hq m n j hi η
  rw [ext_card hi, Nat.cast_pow, sqrt_card_pow] at hu
  exact hu

local notation "spec" => marginalSpectrum K ι

/-- Strict decay of the original marginal controls the radius of the corrected roots. -/
theorem symFibreSpectrum_radius (h : ∀ z ∈ (spec m n j).support, ‖z‖ < 1) :
    ∀ z ∈ (c₀).support, Real.sqrt q * ‖z‖ ≤ 1 := by
  refine radius_of_power_bound c₀ (M := 4 * (2 * D m n) +
    ∑ z ∈ (spec m n j).support, |(spec m n j z : ℝ)|) (by positivity) ?_
  intro i hi
  change ‖∑ z ∈ (c₀).support, (c₀ z : ℂ) * z ^ i‖ ≤ _
  rw [← symFibreSpectrum_powers ι hq m n j hi, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul, add_div]
  exact (norm_le_norm_sub_add _ _).trans
    (add_le_add (symFibre_one_bound ι hq m n j hi) (norm_marginal_power ι m n j h i))

/-- The Euler jump converts the negative multiplicity bound at one into a bound
on all surviving roots, counting multiplicity. -/
theorem symFibreSpectrum_variation_iff :
    (∑ z ∈ (c₀).support, |(c₀ z : ℝ)|) ≤
        (((m + 1) * (n + 1) * (m + n + j.natAbs + 1) : ℕ) : ℝ) ↔
      (∑ z ∈ (c₀).support, max 0 (-(c₀ z : ℝ))) ≤ D m n := by
  have he := congrArg (Int.cast : ℤ → ℝ) (symFibreSpectrum_mass ι hq m n j)
  have h (x : ℝ) : |x| = x + 2 * max 0 (-x) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, max_eq_left (neg_nonpos.mpr hx)]; ring
    rw [abs_of_nonpos hx, max_eq_right (neg_nonneg.mpr hx)]
    ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  push_cast at he ⊢
  rw [he, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  constructor <;> intro ht <;> linarith only [ht]

/-- A perverse realization forces the sharp bound on the negative multiplicities
of the corrected spectrum, even without any decay assumption. -/
theorem symFibreSpectrum_negative_mass_of_perverse (P : WeilComplex K 2 G)
    (hl : P.IsCurvePerverseGE (b₀ m n j)) (hu : P.IsCurvePerverseLE (b₀ m n j))
    (ht : ∀ r : ℕ, r ≠ 0 → ∀ x : (L r)ˣ,
      ι (P.traceFunction r (gmPoint K r x)) = symFibre ι m n j r x) :
    (∑ z ∈ (c₀).support, max 0 (-(c₀ z : ℝ))) ≤ D m n := by
  have hg (r : ℕ) (hr : r ≠ 0) (η : MulChar (L r) ℂ) :
      mellinTransform (fun x ↦ ι (P.traceFunction r (gmPoint K r x))) η =
        legendreSign m n r * symCharacter (normLift_card hq hr) m n j η := by
    rw [funext (ht r hr), mellinTransform_symFibre ι hq m n j hr]
  apply (symFibreSpectrum_variation_iff ι hq m n j).mp
  refine le_trans ?_ (Nat.cast_le.mpr (stalkBetti_le_of_symCharacter ι hq m n j P hg hl hu))
  obtain ⟨c, hc, he⟩ := IntegralPowers.stalk (ι := ι) P ((-1) ^ (m + n + j.natAbs + 1))
  have h1 (i : ℕ) : liftUnit (k := K) i 1 = 1 := map_one _
  simp only [h1, extFn, map_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, map_pow,
    map_neg, map_one] at he
  have ec : c = c₀ := symFibreSpectrum_unique ι hq m n j hc (fun i hi ↦ by
    rw [← ht i hi]; exact he i)
  rw [← ec]
  let s (z : ℂ) : ℂ := if c z < 0 then -1 else 1
  obtain ⟨F, hf⟩ := exists_power_test s
  have hF := norm_test_complex ι P F (by
    intro z
    rw [hf]
    unfold s
    split <;> simp)
  let t (i : ℕ) := ι (P.traceFunction i (gmPoint K i 1))
  have hp : ε m n j • t = ∑ z ∈ c.support, (c z : ℂ) • (fun i : ℕ ↦ z ^ i) := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    exact he i
  have hv : (∑ z ∈ c.support, |(c z : ℝ)|) = (F (ε m n j • t)).re := by
    rw [hp, map_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [map_smul, hf, smul_eq_mul]
    by_cases hz : c z < 0
    · simp [s, hz, abs_of_neg (show (c z : ℝ) < 0 by exact_mod_cast hz)]
    simp [s, hz, abs_of_nonneg (show 0 ≤ (c z : ℝ) by exact_mod_cast not_lt.mp hz)]
  rw [hv, map_smul]
  refine (Complex.re_le_norm _).trans ?_
  simpa only [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul] using hF

/-- At the identity it suffices to control the negative multiplicities of the
explicit cycle average. The positive multiplicities then follow from the signed mass. -/
theorem norm_marginal_of_symFibre_negative_mass
    (h : ∀ z ∈ (spec m n j).support, ‖z‖ < 1)
    (hn : (∑ z ∈ (c₀).support, max 0 (-(c₀ z : ℝ))) ≤ D m n) {d : ℕ} (hd : d ≠ 0) :
    ‖ι (combinationPowerTrace (M₀ m n j) d)‖ ≤
      9 * marginalCost m n j * D m n / Real.sqrt q ^ d := by
  have hr := symFibreSpectrum_radius ι hq m n j h
  have hv := (symFibreSpectrum_variation_iff ι hq m n j).mpr hn
  have ht : ‖symFibre (K := K) ι m n j d 1‖ ≤
      (∑ z ∈ (c₀).support, |(c₀ z : ℝ)|) / Real.sqrt q ^ d := by
    have he := norm_sum_le (c₀).support (fun z ↦ (c₀ z : ℂ) * z ^ d)
    rw [← symFibreSpectrum_powers ι hq m n j hd, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul] at he
    refine he.trans ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun z hz ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_intCast, le_div_iff₀ (by positivity),
      mul_assoc, mul_comm (‖z‖ ^ d), ← mul_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (by positivity) (hr z hz))
  refine (norm_le_norm_sub_add _ (symFibre (K := K) ι m n j d 1)).trans ?_
  rw [norm_sub_rev, add_comm]
  refine (add_le_add ht (symFibre_one_bound ι hq m n j hd)).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right
    ((add_le_add_left hv _).trans (budget_of_betti m n j _ le_rfl)) (by positivity)

end Identity

section Image

variable {m n : ℕ} {j : ℤ} (hq : Fintype.card K % 4 = 1)
  (ρ : W m n →* CategoryTheory.End (rawProduct K ι m n j))
  (hρ : HasRawCycleTraces ι hq ρ)
include hρ

/-- The exact projected transform on the entire character group. -/
theorem endMellin_rawSymmetrizer {r : ℕ} (hr : r ≠ 0) (η : MulChar (L r) ℂ) :
    endMellin ι _ r η (rawSymmetrizer ι ρ) =
      legendreSign m n r * symCharacter (normLift_card hq hr) m n j η := by
  apply mul_left_cancel₀ (by positivity : (Fintype.card (W m n) : ℂ) ≠ 0)
  rw [← sum_signed_rawCycleTrace hq m n j hr η, ← nsmul_eq_mul, ← map_nsmul,
    rawSymmetrizer, card_smul_weilAverage, map_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  change endMellin ι _ r η ((rawKoszul g : ℤ) • (ρ g).asHom) = _
  rw [map_zsmul]
  by_cases hg : g = 1
  · subst g
    rw [rawCycleTrace_one ι hq ρ hr]
  rw [hρ g hg r hr η]

theorem projectedPointTrace_rawSymmetrizer {r : ℕ} (hr : r ≠ 0) (x : (L r)ˣ) :
    ι (projectedPointTrace (rawSymmetrizer ι ρ) r x) = symFibre ι m n j r x := by
  have h : (fun y ↦ ι (projectedPointTrace (rawSymmetrizer ι ρ) r y)) = symFibre ι m n j r := by
    apply recover_trace (normLift_card hq hr)
    intro η
    rw [mellinTransform_symFibre ι hq m n j hr]
    exact endMellin_rawSymmetrizer ι hq ρ hρ hr η
  exact congrFun h x

/-- The projected trace realizes the signed cycle average. -/
theorem symRawProduct_trace {r : ℕ} (hr : r ≠ 0) (x : (L r)ˣ) :
    ι ((symRawProduct ι hq ρ).traceFunction r (gmPoint K r x)) = symFibre ι m n j r x := by
  obtain ⟨e, he⟩ := symRawProduct_split ι hq ρ
  rw [← projectedPointTrace_retract e, he]
  exact projectedPointTrace_rawSymmetrizer ι hq ρ hρ hr x

/-- Splitting the idempotent preserves its local trace over every positive extension. -/
theorem symRawProduct_transform (r : ℕ) (hr : r ≠ 0) (η : MulChar (L r) ℂ) :
    mellinTransform (fun x ↦ ι ((symRawProduct ι hq ρ).traceFunction r (gmPoint K r x))) η =
      legendreSign m n r * symCharacter (normLift_card hq hr) m n j η := by
  obtain ⟨e, he⟩ := symRawProduct_split ι hq ρ
  rw [← endMellin_rawSymmetrizer ι hq ρ hρ hr, ← he]
  simp_rw [← projectedPointTrace_retract e]
  rfl

/-- With the constant Legendre twist removed this is the desired product even
at characters of order four. -/
theorem symRawProduct_regular {r : ℕ} (hr : r ≠ 0) {η : MulChar (L r) ℂ}
    (h : η ≠ 1) (h' : η ≠ χ(L r)) :
    let hq' := normLift_card hq hr
    legendreSign m n r *
        mellinTransform (fun x ↦ ι ((symRawProduct ι hq ρ).traceFunction r (gmPoint K r x))) η =
      (U ℂ m).eval (mellinSignedSum (L r) hq' η / 2) *
        (U ℂ n).eval (mellinSignedSum (L r) hq' (η * χ (L r)) / 2) *
        jacobiPhase (L r) hq' η ^ j := by
  have ht := funext (symRawProduct_trace ι hq ρ hρ hr)
  dsimp only
  rw [ht]
  exact mellinTransform_symFibre_regular ι hq m n j hr h h'

theorem symRawProduct_comparison :
    ExceptionalComparison ι (symRawProduct ι hq ρ) m n j (2 * D m n) :=
  exceptionalComparison_of_symCharacter ι hq m n j _ (symRawProduct_transform ι hq ρ hρ)

theorem symRawProduct_betti :
    stalkBetti (symRawProduct ι hq ρ) ≤ (m + 1) * (n + 1) * (m + n + j.natAbs + 1) := by
  obtain ⟨hl, hu⟩ := symRawProduct_perverse ι hq ρ
  exact stalkBetti_le_of_symCharacter ι hq m n j _ (symRawProduct_transform ι hq ρ hρ) hl hu

theorem symRawProduct_budget :
    (stalkBetti (symRawProduct ι hq ρ) : ℝ) + 4 * (2 * D m n) ≤
      9 * marginalCost m n j * D m n :=
  budget_of_betti m n j _ (symRawProduct_betti ι hq ρ hρ)

end Image

/-! ## Reductions over the minimal fields -/

private lemma minimal_card_mod_four {p a : ℕ} (hp : p.Prime) (hn : p ≠ 2)
    (hb : a = if p % 4 = 1 then p else p ^ 2) : a % 4 = 1 := by
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two hn)
  split_ifs at hb with h₁
  · rw [hb, h₁]
  rw [hb, Nat.pow_mod, show p % 4 = 3 by omega]

/-- A numerical alternative to constructing the complex. The only extra input
beyond the fourth coefficient is the negative mass at the identity on the minimal
field, for the spectrum of the corrected fibre sum. -/
theorem mellin_marginal_of_minimal_fourth_and_symFibre_negative_mass
    (h : ∀ p : ℕ, p.Prime → p ≠ 2 →
      ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Fact (ringChar F ≠ 2)) (τ : E →+* ℂ),
        Fintype.card F = (if p % 4 = 1 then p else p ^ 2) ∧
        marginalSpectrum F τ 4 0 0 1 = 0 ∧
        ∀ (hf : Fintype.card F % 4 = 1) (m n : ℕ) (j : ℤ), n ≤ m → 0 ≤ j → 5 ≤ m + n →
          9 * marginalCost m n j * D m n < marginalBettiBound m n j →
          let c := symFibreSpectrum τ hf m n j
          (∑ z ∈ c.support, max 0 (-(c z : ℝ))) ≤ D m n) :
    Mellin.MellinMarginalStmt := by
  refine mellin_marginal_of_high_only (C := 9) (by norm_num) fun k _ _ _ hk ↦ ?_
  let : Fact (ringChar k ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hk⟩
  obtain ⟨F, _, _, _, τ, hb, hz, ha⟩ := h (ringChar k) (CharP.char_is_prime k _) Fact.out
  obtain ⟨hf, d, hd, he⟩ := minimal_card hk hb
  have hgap := (marginalSpectrum_lt_one_iff_fourth_one τ hf).mpr hz
  have hp := (marginalSpectrum_lt_one_iff_axis_parity τ hf).mp hgap
  refine ⟨τ, remaining_of_norm τ hk (by norm_num) hb τ hp fun m n j hn hj h₅ _ hl _ ↦ ?_⟩
  have ht := norm_marginal_of_symFibre_negative_mass τ hf m n j (hgap m n (by omega) j)
    (ha hf m n j hn hj h₅ hl) hd
  have : Fact (ringChar (galoisExtension F d) ≠ 2) :=
    ⟨Basic.ringChar_ne_two_of_card_mod_four (normLift_card hf hd)⟩
  have he' : Fintype.card k = Fintype.card (galoisExtension F d) := by
    rw [ext_card hd, he]
  rw [combinationPowerTrace_extension τ hd, norm_mul, norm_pow, norm_pow, norm_neg, norm_one,
    one_pow, one_pow, one_mul, ← sqrt_card_pow, ← Nat.cast_pow, ← he] at ht
  rw [marginal_equiv τ τ he']
  exact ht

/-- It suffices to realize the signed cycle average as a perverse trace on minimal
fields in the range where the previous bound does not already suffice. -/
theorem mellin_marginal_of_minimal_fourth_and_symFibre
    (h : ∀ p : ℕ, p.Prime → p ≠ 2 →
      ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Fact (ringChar F ≠ 2)) (τ : E →+* ℂ),
        Fintype.card F = (if p % 4 = 1 then p else p ^ 2) ∧
        marginalSpectrum F τ 4 0 0 1 = 0 ∧
        ∀ (m n : ℕ) (j : ℤ), n ≤ m → 0 ≤ j → 5 ≤ m + n →
          9 * marginalCost m n j * D m n < marginalBettiBound m n j →
          ∃ P : WeilComplex F 2 (gmScheme F),
            P.IsCurvePerverseGE (b₀ m n j) ∧ P.IsCurvePerverseLE (b₀ m n j) ∧
            ∀ r : ℕ, r ≠ 0 → ∀ x : (galoisExtension F r)ˣ,
              τ (P.traceFunction r (gmPoint F r x)) = symFibre τ m n j r x) :
    Mellin.MellinMarginalStmt := by
  apply mellin_marginal_of_minimal_axis_parity_and_comparison (C := 9) (by norm_num)
  intro p hp hn
  obtain ⟨F, _, _, _, τ, hb, hz, ha⟩ := h p hp hn
  have hf := minimal_card_mod_four hp hn hb
  refine ⟨F, _, _, _, τ, hb, (marginalSpectrum_lt_one_iff_axis_parity τ hf).mp
    ((marginalSpectrum_lt_one_iff_fourth_one τ hf).mpr hz), ?_⟩
  intro m n j hnm hj hd hsize
  obtain ⟨P, hl, hu, ht⟩ := ha m n j hnm hj hd hsize
  have hg (r : ℕ) (hr : r ≠ 0) (η : MulChar (galoisExtension F r) ℂ) :
      mellinTransform (fun x ↦ τ (P.traceFunction r (gmPoint F r x))) η =
        legendreSign m n r * symCharacter (normLift_card hf hr) m n j η := by
    rw [funext (ht r hr), mellinTransform_symFibre τ hf m n j hr]
  exact ⟨P, 2 * D m n, by positivity,
    budget_of_betti m n j _ (stalkBetti_le_of_symCharacter τ hf m n j P hg hl hu),
    exceptionalComparison_of_symCharacter τ hf m n j P hg⟩

/-- On each minimal field it remains to realize the coordinate permutations on the
raw complex with the indicated nonidentity cycle traces. The fourth coefficient
supplies all the parity conditions. No rank or Betti hypothesis is needed. -/
theorem mellin_marginal_of_minimal_fourth_and_cycle_traces
    (h : ∀ p : ℕ, p.Prime → p ≠ 2 →
      ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Fact (ringChar F ≠ 2)) (τ : E →+* ℂ),
        Fintype.card F = (if p % 4 = 1 then p else p ^ 2) ∧
        marginalSpectrum F τ 4 0 0 1 = 0 ∧
        ∀ (hf : Fintype.card F % 4 = 1) (m n : ℕ) (j : ℤ), n ≤ m → 0 ≤ j → 5 ≤ m + n →
          9 * marginalCost m n j * D m n < marginalBettiBound m n j →
          ∃ ρ : W m n →* CategoryTheory.End (rawProduct F τ m n j), HasRawCycleTraces τ hf ρ) :
    Mellin.MellinMarginalStmt := by
  apply mellin_marginal_of_minimal_fourth_and_symFibre
  intro p hp hn
  obtain ⟨F, _, _, _, τ, hb, hz, ha⟩ := h p hp hn
  have hf := minimal_card_mod_four hp hn hb
  refine ⟨F, _, _, _, τ, hb, hz, ?_⟩
  intro m n j hnm hj hd hsize
  obtain ⟨ρ, hρ⟩ := ha hf m n j hnm hj hd hsize
  obtain ⟨hl, hu⟩ := symRawProduct_perverse τ hf ρ
  exact ⟨symRawProduct τ hf ρ, hl, hu, fun _ hr x ↦ symRawProduct_trace τ hf ρ hρ hr x⟩

end Paley.Arithmetic.MellinMultConv
