/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Rows9And11PhysicalComparison
public import Paley.Spectral.OutlierBound
import all Paley.Spectral.OutlierBound
import Paley.FreeProb.QuartetUnconditionalMellin
import Paley.FreeProb.Row10AndRow7OpenWordBridge
import Paley.Frozen.Theorems.NecklaceEstimate
import Mathlib.Tactic

/-!
# Rows 9 and 11: the marked-letter variance and a subalgebra-restricted expectation

code review 33 found two obstructions in `Rows9And11PhysicalComparisonFix`.
: on the chart, the marked-letter word `Y_p = 1 - b B_1` (at `β₀ = 0`, `β₁ = b`) has
`τ_D(Y_pᵀ Y_p) = 1 + b² τ_D(B_0²) → 1 + 3 b² / 64`, which forces
`‖1 - b B_1‖ ≥ √(1 + 3 b² / 64)` on any comparison space; the semicircle witness with
`B_1 = 0` fails this for `b ≠ 0`.
: a vacuum-preserving `DetExpectation` defined on all bounded operators, with the vector
state tracial on its fixed algebra, forces `τ(D²) = τ(D)²` for every fixed `D`.
This module proves both obstructions, adds the variance test to the regressions, and builds
concrete objects that pass the new tests.

* Section 1, the variance on the chart. `trace_pow_eq_sum_eigenvalues`,
 `abs_trace_transferM_pow_le` (the two-sided version of the `NecklaceAtTwo` bound on
 `Tr(M^m)` in `Spectral.OutlierBound`) and the exact identity
 `τ_D((X² - 1/4)²) = 3/64 + Tr(M⁴)/(256 |D|) - 9/(16 q) - 3/(128 |D|)`
 (`normTrace_centered_sq_eq`, from the Chebyshev trace formula at `r = 2`).
 With the sealed `Paley.necklace_estimate` and the `O(1/q)` comparison of
 `QuartetUnconditionalMellin`, this gives `|τ_D(B_0²) - 3/64| ≤ C / √q` for all fields with
 `q ≡ 1 (mod 4)`, `q ≥ 13` (`exists_abs_normTrace_opB0_sq_sub_le`) and
 `τ_D(B_0²) → 3/64` along primes (`tendsto_normTrace_opB0_sq`). The exact finite-field
 identity `τ_D(Y_pᵀ Y_p) = 1 + b² τ_D(B_0²)` is `tau_markedObstruction_sq_eq`; it uses
 `τ_D(B_1) = 0` and `Tr(B_1²) = Tr(B_0²)`.
* Section 2, the variance test. `sqrt_one_add_variance_le_norm`: if `‖ξ‖ = 1`,
 `⟪ξ, B_1 ξ⟫ = 0` and `‖B_1 ξ‖² ≥ 3/64`, then `√(1 + 3 b²/64) ≤ ‖1 - b B_1‖`.
 `hasMarkedVariance S` is the test on a physical space, and
 `sqrt_variance_le_norm_markedObstruction` the bound for its marked word.
 `semicirclePhysical b` fails the test (`semicirclePhysical_not_hasMarkedVariance`), and for
 `b ≠ 0` its marked word has norm below `√(1 + 3 b²/64)`
 (`norm_markedObstruction_semicirclePhysical_lt`).
* Section 3, a physical space with positive variance. On `ℝ² ⊗ ℝ² = ℝ⁴`,
 `variancePhysical b` has `X = (σ_x / 2) ⊗ 1`, `B_0 = 0`, `B_1 = (√3/8) (1 ⊗ σ_z) ≠ 0`,
 `ξ = e₀ ⊗ (e₀ + e₁)/√2` and the vertex algebra acting by evaluation at `0`. It passes all
 three regressions at once (`variancePhysical_regressions`): the null word vanishes,
 `⟪ξ, B_1 ξ⟫ = 0` with `‖B_1 ξ‖² = 3/64`, and `√(1 + 3 b²/64) ≤ ‖x_marked‖`.
* Section 4, expectations on a subalgebra. `SubalgDetExpectation τ 𝒜` is a conditional
 expectation defined only on a represented subalgebra `𝒜`. Every `DetExpectation` is one on
 `⊤` (`detExpectationToSubalg`). The obstruction holds whenever `|ξ⟩⟨ξ| ∈ 𝒜`
 (`SubalgDetExpectation.vectorState_sq_eq`, and `detExpectation_vectorState_sq_eq` on all
 bounded operators). `subalg_conditional_resolvent_le` and
 `innerTest_of_subalg_conditional_resolvent` lift `conditional_resolvent_le` and
 `innerTest_of_conditional_resolvent` to the restricted expectation.
* Section 5, non-vacuity. On `physAlg = alg⟨σ_x ⊗ 1, 1 ⊗ σ_z⟩`, the twirl by `1 ⊗ σ_x`
 restricts to `physExpectation`, with `E(a ⊗ b) = a ⊗ τ₂(b)`. It fixes the symmetric
 non-scalar `D = σ_x ⊗ 1` with `τ(D) = 0 < 1 = τ(D²)`, the vector state is tracial on its
 fixed algebra, and `|ξ⟩⟨ξ| ∉ physAlg` (`physExpectation_nonvacuous`). On all bounded
 operators no `DetExpectation` with these properties exists
 (`not_exists_full_detExpectation`), so the restriction to `𝒜` is what removes the
 obstruction.
* Section 6, the deterministic surplus (P3.2). The lower bound on the marked part of the
 deterministic comparison letters is `d₀ - ∑_{j=1}^8 |d_j|`, exactly
 `28985621912 · 10²⁴ / 1016183833979606137537058711169612817 ∈ (0.028523, 0.028524)` for
 Row 9 (`row9_detSurplus`) and
 `63530545876 · 10²³ / 206848752824056293112405161912781241 ∈ (0.030713, 0.030714)` for
 Row 11 (`row11_detSurplus`).
* Section 7, the rows with the variance test. `Row9PhysicalVarianceHypothesis` and
 `Row11PhysicalVarianceHypothesis` add `hasMarkedVariance S` to the physical hypotheses, imply
 them, and give the same row bounds; every witness passes all three regressions
 (`physicalVariance_regressions`).

## What is not proved

The certificates, as before: no physical space is shown to carry a `Row9Certificate` or a
`Row11Certificate`, and `variancePhysical` carries none. Note the distinction between the
operator-norm bound `‖1 - b B₁‖ ≥ √(1 + 3 b²/64)` and the stronger vector condition
`hasMarkedVariance S`: `hasMarkedVariance S` is a sufficient condition on a chosen vacuum vector
whose necessity does not follow from the moment comparison, whereas the operator-norm bound (and
the unmarked bound `‖B₀‖ ≥ √3/8`) are proved necessary from the moment bounds in
`Rows9And11UnmarkedRegressionAndSubspace`. `physExpectation` is a toy model of the represented
reduced algebra: it shows that restricting the domain removes the rank-one obstruction, not that
the Row 5 amalgamated algebra carries such an expectation compatible with the Row 9 and Row 11
subordination.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.FreeProb.Rows9And11PhysicalVarianceFix

open MeasureTheory Filter Topology TopologicalSpace Set
open Paley.FreeProb Paley.Tree Paley.FreeProb.Rows9And11PhysicalComparisonFix
open Paley.FreeProb.FiveFaceCliqueBridge
open Paley.FreeProb.CliqueFrameArithmeticBridge Paley.FreeProb.Row9DilatedFaceBridge
open Paley.FreeProb.Row9DilatedComplete Paley.FreeProb.Row9BocaFreeProductRepair
open scoped Matrix RealInnerProductSpace

/-! ## Section 1: the variance of the marked letter on the chart -/

section ChartVariance

open Paley.Spectral

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem abs_trace_transferM_pow_le {Cn : ℝ} (hCn_pos : 0 < Cn)
    (hCn : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K], Fintype.card K % 4 = 1 →
      ∀ (B : Finset K), B.card ≤ 2 → ∀ (k : ℕ) (hk : 1 ≤ k) (Z : Fin k → Finset K),
      (∀ i, (Z i).Nonempty ∧ Z i ⊆ B) →
      |∑ x : Fin k → K, ∏ i : Fin k, (∏ z ∈ Z i, (quadraticChar K (x i - z) : ℝ)) *
        (quadraticChar K (x ⟨(i.val + 1) % k,
          Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)⟩ - x i) : ℝ)| ≤
        Cn * ((2 + 1 : ℝ) ^ (k - 2)) * (Fintype.card K : ℝ) ^ (((k : ℝ) + 1) / 2))
    (hq : Fintype.card K % 4 = 1) {m : ℕ} (hm : 1 ≤ m) :
    |Matrix.trace (transferM K ^ m)| ≤
      (3 : ℝ) ^ m * (Cn * (3 : ℝ) ^ (m - 2) * Real.sqrt (Fintype.card K : ℝ) + 8 * (m : ℝ)) := by
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  have hM_expand : transferM K ^ m =
      ∑ w : Fin m → Fin 3,
        (List.ofFn fun i : Fin m => projU K * Matrix.diagonal (projMaskVal K (w i))).prod := by
    have h1 : transferM K = ∑ t : Fin 3, projU K * Matrix.diagonal (projMaskVal K t) := by
      rw [transferM, four_localProj_sub_one_eq_sum, Matrix.mul_sum]
    rw [h1]; clear h1 hm
    induction m with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ih, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 3) _ _ fun ⟨t, w⟩ => ?_
      rw [List.ofFn_succ, List.prod_cons]; simp
  have hword : ∀ w : Fin m → Fin 3,
      |Matrix.trace ((List.ofFn fun i : Fin m =>
          projU K * Matrix.diagonal (projMaskVal K (w i))).prod)| ≤
        Cn * (3 : ℝ) ^ (m - 2) * Real.sqrt (Fintype.card K : ℝ) + 8 * (m : ℝ) := by
    intro w
    have hdiff := abs_trace_word_diff_le hq m w
    have hneck_w := hCn K hq {0, 1} (by simp) m hm
      (fun i => maskFinset K (w i))
      (fun i => by generalize hwi : w i = t; fin_cases t <;> simp [maskFinset])
    have haff_le : |Matrix.trace ((List.ofFn fun i : Fin m => affU K * affMaskDiag K (w i)).prod)| ≤
        Cn * (3 : ℝ) ^ (m - 2) * Real.sqrt (Fintype.card K : ℝ) := by
      rw [trace_affWord_eq_necklace hm w, abs_mul, abs_of_nonneg (pow_nonneg (by positivity) m)]
      have hprod := mul_le_mul_of_nonneg_left hneck_w
        (pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt (Fintype.card K : ℝ)) m)
      refine hprod.trans_eq ?_
      have hrpow : (Fintype.card K : ℝ) ^ (((m : ℝ) + 1) / 2) =
          (Real.sqrt (Fintype.card K : ℝ)) ^ m * Real.sqrt (Fintype.card K : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le,
          ← Real.rpow_add hq_pos]
        congr 1; ring
      rw [hrpow, show (2 + 1 : ℝ) = 3 by norm_num, one_div_pow]
      have hne : Real.sqrt (Fintype.card K : ℝ) ^ m ≠ 0 :=
        pow_ne_zero m (ne_of_gt (Real.sqrt_pos.mpr hq_pos))
      field_simp [hne]
    have htri := abs_sub_abs_le_abs_sub
      (Matrix.trace ((List.ofFn fun i : Fin m =>
          projU K * Matrix.diagonal (projMaskVal K (w i))).prod))
      (Matrix.trace ((List.ofFn fun i : Fin m => affU K * affMaskDiag K (w i)).prod))
    linarith [hCn_pos]
  rw [hM_expand, Matrix.trace_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ w : Fin m → Fin 3,
        |Matrix.trace ((List.ofFn fun i : Fin m =>
            projU K * Matrix.diagonal (projMaskVal K (w i))).prod)|
      ≤ ∑ _w : Fin m → Fin 3,
          (Cn * (3 : ℝ) ^ (m - 2) * Real.sqrt (Fintype.card K : ℝ) + 8 * (m : ℝ)) :=
        Finset.sum_le_sum fun w _ => hword w
    _ = (3 : ℝ) ^ m * (Cn * (3 : ℝ) ^ (m - 2) * Real.sqrt (Fintype.card K : ℝ) + 8 * (m : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- `T₄(t) = 8 t⁴ - 8 t² + 1`. -/
theorem evalT_four (t : ℝ) : (Polynomial.Chebyshev.T ℝ 4).eval t =
    8 * t ^ 4 - 8 * t ^ 2 + 1 := by
  have h2 := Polynomial.Chebyshev.T_add_two ℝ 0
  have h3 := Polynomial.Chebyshev.T_add_two ℝ 1
  have h4 := Polynomial.Chebyshev.T_add_two ℝ 2
  norm_num at h2 h3 h4
  simp [h4, h3, h2]; ring

/-- Power traces of a Hermitian matrix are power sums of its eigenvalues. -/
theorem trace_pow_eq_sum_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (k : ℕ) :
    (A ^ k).trace = ∑ i, hA.eigenvalues i ^ k := by
  conv_lhs => rw [hA.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, Matrix.diagonal_pow,
    Matrix.trace_diagonal]
  simp

open Paley.FreeProb in
/-- Exact identity linking the centered fourth moment of `X` to `Tr(M⁴)`. -/
theorem normTrace_centered_sq_eq (hq : Fintype.card K % 4 = 1) (hq13 : 13 ≤ Fintype.card K) :
    normTrace ((localX K ^ 2 - (1 / 4 : ℝ) • 1) ^ 2) =
      3 / 64 + Matrix.trace (transferM K ^ 4) / (256 * (localSet K).card)
        - 9 / (16 * Fintype.card K) - 3 / (128 * (localSet K).card) := by
  have hX := localX_isHermitian hq
  have h4 := four_mul_card_localSet hq
  have hN : (0 : ℝ) < (localSet K).card := by exact_mod_cast (by omega : 0 < (localSet K).card)
  have hNq : (4 : ℝ) * (localSet K).card = Fintype.card K - 5 := by
    have : 4 * (localSet K).card + 5 = Fintype.card K := by omega
    have : (4 : ℝ) * (localSet K).card + 5 = Fintype.card K := by exact_mod_cast this
    linarith
  have hcheb := chebyshev_trace_M_pow hq (by omega) 2
  have hT : ∀ j : localSet K, (Polynomial.Chebyshev.T ℝ 4).eval
      (2 * hX.eigenvalues j / Real.sqrt 3) =
      128 / 9 * hX.eigenvalues j ^ 4 - 32 / 3 * hX.eigenvalues j ^ 2 + 1 := by
    intro j
    rw [evalT_four, div_pow, div_pow, mul_pow, mul_pow,
      show Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]
    ring
  have hcheb' : Matrix.trace (transferM K ^ 4) =
      256 * (localX K ^ 4).trace - 192 * (localX K ^ 2).trace + 20 * (localSet K).card + 6 := by
    rw [trace_pow_eq_sum_eigenvalues hX, trace_pow_eq_sum_eigenvalues hX]
    have := hcheb
    rw [show (2 * ((2 : ℕ) : ℤ)) = 4 by norm_num, show 2 * 2 = 4 by norm_num] at this
    simp only [hT] at this
    rw [this]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_coe]
    ring
  have hsq : (localX K ^ 2 - (1 / 4 : ℝ) • 1) ^ 2 =
      localX K ^ 4 - (1 / 2 : ℝ) • localX K ^ 2 + (1 / 16 : ℝ) • 1 := by
    rw [sq, sub_mul, mul_sub, mul_sub, ← pow_add, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      smul_smul]
    module
  have hX2 := Row10AndRow7OpenWordBridge.normTrace_localX_sq hq hq13
  rw [← sq] at hX2
  unfold normTrace at hX2 ⊢
  rw [hsq, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_one, hcheb', Fintype.card_coe]
  rw [Fintype.card_coe] at hX2
  have hq0 : (0 : ℝ) < Fintype.card K := by linarith
  field_simp
  field_simp at hX2
  rw [smul_eq_mul, smul_eq_mul]
  nlinarith [hX2]

open Paley.FreeProb in
/-- Uniform rate: `|τ_D(B₀²) - 3/64| ≤ C / √q` for every field of order `q ≡ 1 (mod 4)`,
`q ≥ 13`. -/
theorem exists_abs_normTrace_opB0_sq_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      Fintype.card K % 4 = 1 → 13 ≤ Fintype.card K →
      |normTrace (Quartet.opB0 K ^ 2) - 3 / 64| ≤ C / Real.sqrt (Fintype.card K) := by
  obtain ⟨Cn, hCn_pos, hCn⟩ := Paley.necklace_estimate 2
  refine ⟨19 * Cn + 78, by positivity, fun K _ _ _ hq hq13 => ?_⟩
  have hCn' : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K], Fintype.card K % 4 = 1 →
      ∀ (B : Finset K), B.card ≤ 2 → ∀ (k : ℕ) (hk : 1 ≤ k) (Z : Fin k → Finset K),
      (∀ i, (Z i).Nonempty ∧ Z i ⊆ B) →
      |∑ x : Fin k → K, ∏ i : Fin k, (∏ z ∈ Z i, (quadraticChar K (x i - z) : ℝ)) *
        (quadraticChar K (x ⟨(i.val + 1) % k,
          Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)⟩ - x i) : ℝ)| ≤
        Cn * ((2 + 1 : ℝ) ^ (k - 2)) * (Fintype.card K : ℝ) ^ (((k : ℝ) + 1) / 2) := by
    intro K _ _ _ hq B hB k hk Z hZ
    simpa using hCn K hq B hB k hk Z hZ
  have hM := abs_trace_transferM_pow_le hCn_pos hCn' hq (m := 4) (by norm_num)
  norm_num at hM
  have hid := normTrace_centered_sq_eq hq hq13
  have hcmp := QuartetUnconditionalMellin.abs_trace_centered_sq_sq_sub_trace_opB0_sq_le hq
  have h4 := four_mul_card_localSet hq
  set q : ℝ := (Fintype.card K : ℝ) with hqdef
  set N : ℝ := ((localSet K).card : ℝ) with hNdef
  set T : ℝ := Matrix.trace (transferM K ^ 4)
  set s : ℝ := Real.sqrt q with hsdef
  have hq13' : (13 : ℝ) ≤ q := by rw [hqdef]; exact_mod_cast hq13
  have hNq : 4 * N = q - 5 := by
    have h' : 4 * (localSet K).card + 5 = Fintype.card K := by omega
    have : (4 : ℝ) * N + 5 = q := by rw [hNdef, hqdef]; exact_mod_cast h'
    linarith
  have hs2 : s ^ 2 = q := Real.sq_sqrt (by linarith)
  have hs3 : 3 ≤ s := by nlinarith [Real.sqrt_nonneg q]
  have hN : 2 * s ^ 2 ≤ 13 * N := by nlinarith
  have hNpos : 0 < N := by nlinarith
  unfold normTrace at hid
  rw [Fintype.card_coe] at hid
  have hB : normTrace (Quartet.opB0 K ^ 2) =
      (Quartet.opB0 K ^ 2).trace / N := by
    unfold normTrace; rw [Fintype.card_coe]
  rw [hB]
  have e1 : |T| / (256 * N) ≤ (19 * Cn + 66) / s := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : |T| * s ≤ 81 * (9 * Cn * s + 32) * s := by
      nlinarith
    nlinarith
  have e2 : 81 / (8 * q) + 3 / (128 * N) ≤ 12 / s := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity), ← hs2]
    have hsN : 0 < s * N := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hs3 hsN.le, mul_le_mul_of_nonneg_left hN
      (by positivity : (0 : ℝ) ≤ s)]
  have habsT : |T / (256 * N)| = |T| / (256 * N) := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 256 * N)]
  have h153 : 153 / (16 * q) = 153 / 16 / q := by ring
  calc |(Quartet.opB0 K ^ 2).trace / N - 3 / 64|
      ≤ |(Quartet.opB0 K ^ 2).trace / N - ((localX K ^ 2 - (1 / 4 : ℝ) • 1) ^ 2).trace / N| +
          |((localX K ^ 2 - (1 / 4 : ℝ) • 1) ^ 2).trace / N - 3 / 64| := abs_sub_le _ _ _
    _ ≤ 153 / (16 * q) + (|T| / (256 * N) + 9 / (16 * q) + 3 / (128 * N)) := by
        gcongr
        · rw [abs_sub_comm]; exact hcmp
        · rw [hid, ← habsT]
          have := abs_sub (T / (256 * N)) (9 / (16 * q) + 3 / (128 * N))
          rw [abs_of_pos (by positivity : 0 < 9 / (16 * q) + 3 / (128 * N))] at this
          calc _ = |T / (256 * N) - (9 / (16 * q) + 3 / (128 * N))| := by ring_nf
            _ ≤ _ := by linarith
    _ = |T| / (256 * N) + (81 / (8 * q) + 3 / (128 * N)) := by ring
    _ ≤ (19 * Cn + 66) / s + 12 / s := add_le_add e1 e2
    _ = (19 * Cn + 78) / s := by ring

open Paley.FreeProb Paley.FreeProb.Rows9And11PhysicalComparisonFix
  Paley.FreeProb.CliqueFrameArithmeticBridge in
/-- The exact finite-field variance identity for the marked-letter word at `β₀ = 0`,
`β₁ = b`. -/
theorem tau_markedObstruction_sq_eq (hq : Fintype.card K % 4 = 1)
    (hn : 0 < Fintype.card (localSet K)) (b : ℝ) :
    normTrace ((chartWordMat K 0 b (markedObstructionWord b))ᵀ *
        chartWordMat K 0 b (markedObstructionWord b)) =
      1 + b ^ 2 * normTrace (Quartet.opB0 K ^ 2) := by
  have hY : chartWordMat K 0 b (markedObstructionWord b) = 1 - b • Quartet.opB1 K := by
    rw [chartWordMat_markedObstructionWord]
    simp only [Quartet.opBb]
    module
  have hsym : (Quartet.opB1 K)ᵀ = Quartet.opB1 K := (Quartet.opB1_isSymm hq).eq
  have hdiag : (Quartet.opB1 K).trace = 0 := by
    simp [Matrix.trace, Quartet.opB1, Quartet.opB0]
  have hgram : (1 - b • Quartet.opB1 K)ᵀ * (1 - b • Quartet.opB1 K) =
      1 - (2 * b) • Quartet.opB1 K + b ^ 2 • Quartet.opB1 K ^ 2 := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, hsym,
      pow_two (Quartet.opB1 K),
      sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    module
  have hN : (0 : ℝ) < Fintype.card (localSet K) := by exact_mod_cast hn
  rw [hY, hgram]
  unfold normTrace
  rw [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_smul,
    Matrix.trace_smul, hdiag, smul_eq_mul, smul_eq_mul,
    QuartetUnconditionalMellin.trace_opB1_sq_eq_trace_opB0_sq hq]
  field_simp
  ring

open Paley.FreeProb in
/-- `τ_D(B₀²) → 3 / 64` along every sequence of primes `p ≡ 1 (mod 4)` tending to infinity. -/
theorem tendsto_normTrace_opB0_sq {p : ℕ → {q : ℕ // q.Prime ∧ q % 4 = 1}}
    (hp_top : Filter.Tendsto (fun n => (p n).val) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n =>
      letI : Fact (p n).val.Prime := ⟨(p n).property.1⟩
      normTrace (Quartet.opB0 (ZMod (p n).val) ^ 2)) Filter.atTop (nhds (3 / 64)) := by
  obtain ⟨C, -, hC⟩ := exists_abs_normTrace_opB0_sq_sub_le
  have hsqrt : Filter.Tendsto (fun n => Real.sqrt ((p n).val : ℝ)) Filter.atTop
      Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hp_top)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero' (g := fun n => C / Real.sqrt ((p n).val : ℝ))
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_nhds (x := C)).div_atTop hsqrt)
  filter_upwards [hp_top.eventually (Filter.eventually_ge_atTop 13)] with n hn
  let : Fact (p n).val.Prime := ⟨(p n).property.1⟩
  have h := hC (ZMod (p n).val) (by simpa [ZMod.card] using (p n).property.2)
    (by simpa [ZMod.card] using hn)
  simpa [Real.norm_eq_abs, ZMod.card] using h


end ChartVariance

section Variance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem norm_sq_one_sub_smul_apply {B₁ : H →L[ℝ] H} {ξ : H} (hξ : ‖ξ‖ = 1)
    (hc : ⟪ξ, B₁ ξ⟫ = 0) (b : ℝ) :
    ‖(1 - b • B₁) ξ‖ ^ 2 = 1 + b ^ 2 * ‖B₁ ξ‖ ^ 2 := by
  have hc' : ⟪B₁ ξ, ξ⟫ = 0 := by rw [real_inner_comm]; exact hc
  have hs : ⟪ξ, ξ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hξ, one_pow]
  rw [sub_apply, one_apply_eq_self, smul_apply, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    hc, hc', hs]
  ring

theorem sqrt_one_add_variance_le_norm {B₁ : H →L[ℝ] H} {ξ : H} (hξ : ‖ξ‖ = 1)
    (hc : ⟪ξ, B₁ ξ⟫ = 0) (hv : 3 / 64 ≤ ‖B₁ ξ‖ ^ 2) (b : ℝ) :
    Real.sqrt (1 + 3 * b ^ 2 / 64) ≤ ‖1 - b • B₁‖ := by
  have h1 := norm_sq_one_sub_smul_apply hξ hc b
  have h2 : ‖(1 - b • B₁) ξ‖ ≤ ‖1 - b • B₁‖ := by
    simpa [hξ] using (1 - b • B₁).le_opNorm ξ
  calc Real.sqrt (1 + 3 * b ^ 2 / 64) ≤ Real.sqrt (‖(1 - b • B₁) ξ‖ ^ 2) :=
        Real.sqrt_le_sqrt (by rw [h1]; nlinarith [sq_nonneg b])
    _ = ‖(1 - b • B₁) ξ‖ := Real.sqrt_sq (norm_nonneg _)
    _ ≤ _ := h2

end Variance

/-- The variance test of . -/
def hasMarkedVariance (S : PhysicalSpace) : Prop := 3 / 64 ≤ ‖S.B₁ S.ξ‖ ^ 2

theorem sqrt_variance_le_norm_markedObstruction (S : PhysicalSpace)
    (hv : hasMarkedVariance S) :
    Real.sqrt (1 + 3 * S.b ^ 2 / 64) ≤ ‖S.L (markedObstructionWord S.b)‖ := by
  change _ ≤ ‖compWord S.Z S.X S.B₀ ((1 - S.b) • S.B₀ + S.b • S.B₁) (markedObstructionWord S.b)‖
  rw [compWord_markedObstructionWord]
  exact sqrt_one_add_variance_le_norm S.norm_ξ S.centered hv S.b

theorem semicirclePhysical_not_hasMarkedVariance (b : ℝ) :
    ¬ hasMarkedVariance (semicirclePhysical b) := by
  intro h
  have h0 : (semicirclePhysical b).B₁ = 0 := rfl
  rw [hasMarkedVariance, h0, zero_apply, norm_zero] at h
  norm_num at h

theorem norm_markedObstruction_semicirclePhysical_lt {b : ℝ} (hb : b ≠ 0) :
    ‖(semicirclePhysical b).L (markedObstructionWord b)‖ < Real.sqrt (1 + 3 * b ^ 2 / 64) := by
  have h : (semicirclePhysical b).L (markedObstructionWord b) = 1 := by
    change compWord _ _ _ ((1 - b) • _ + b • (semicirclePhysical b).B₁) _ = 1
    rw [compWord_markedObstructionWord]
    change 1 - b • (0 : _ →L[ℝ] _) = 1
    rw [smul_zero, sub_zero]
  rw [h]
  have hb2 : 0 < b ^ 2 := by positivity
  calc ‖(1 : (semicirclePhysical b).G →L[ℝ] (semicirclePhysical b).G)‖ ≤ 1 :=
        ContinuousLinearMap.norm_id_le
    _ < _ := by
        rw [Real.lt_sqrt (by norm_num)]
        nlinarith

section Concrete

/-- `σ_x ⊗ 1` on `ℝ² ⊗ ℝ²`, in the coordinates `2 i + j`. -/
def swapMat : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]

/-- `1 ⊗ σ_z`. -/
def signMat : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1]

/-- `1 ⊗ σ_x`. -/
def flipMat : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]

theorem swapMat_mul_self : swapMat * swapMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [swapMat, Matrix.mul_apply, Fin.sum_univ_four]

theorem signMat_mul_self : signMat * signMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [signMat, Matrix.mul_apply, Fin.sum_univ_four]

theorem flipMat_mul_self : flipMat * flipMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [flipMat, Matrix.mul_apply, Fin.sum_univ_four]

theorem swapMat_mul_signMat : swapMat * signMat = signMat * swapMat := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [swapMat, signMat, Matrix.mul_apply, Fin.sum_univ_four]

theorem swapMat_mul_flipMat : swapMat * flipMat = flipMat * swapMat := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [swapMat, flipMat, Matrix.mul_apply, Fin.sum_univ_four]

theorem flipMat_signMat_flipMat : flipMat * signMat * flipMat = -signMat := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [signMat, flipMat, Matrix.mul_apply, Fin.sum_univ_four]

theorem swapMat_transpose : swapMatᵀ = swapMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [swapMat]

theorem signMat_transpose : signMatᵀ = signMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [signMat]

theorem flipMat_transpose : flipMatᵀ = flipMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [flipMat]

/-- The coordinate space `ℝ² ⊗ ℝ² = ℝ⁴`. -/
abbrev Q4 : Type := EuclideanSpace ℝ (Fin 4)

theorem symOp_toEuclideanCLM {A : Matrix (Fin 4) (Fin 4) ℝ} (h : Aᵀ = A) :
    SymOp (Matrix.toEuclideanCLM (𝕜 := ℝ) A : Q4 →L[ℝ] Q4) := by
  intro x y
  rw [real_inner_comm, Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h, dotProduct_comm]

/-- `σ_x ⊗ 1`. -/
def swapOp : Q4 →L[ℝ] Q4 := Matrix.toEuclideanCLM (𝕜 := ℝ) swapMat
/-- `1 ⊗ σ_z`. -/
def signOp : Q4 →L[ℝ] Q4 := Matrix.toEuclideanCLM (𝕜 := ℝ) signMat
/-- `1 ⊗ σ_x`. -/
def flipOp : Q4 →L[ℝ] Q4 := Matrix.toEuclideanCLM (𝕜 := ℝ) flipMat

theorem swapOp_mul_self : swapOp * swapOp = 1 := by
  rw [swapOp, ← map_mul, swapMat_mul_self, map_one]
theorem signOp_mul_self : signOp * signOp = 1 := by
  rw [signOp, ← map_mul, signMat_mul_self, map_one]
theorem flipOp_mul_self : flipOp * flipOp = 1 := by
  rw [flipOp, ← map_mul, flipMat_mul_self, map_one]
theorem swapOp_mul_signOp : swapOp * signOp = signOp * swapOp := by
  rw [swapOp, signOp, ← map_mul, ← map_mul, swapMat_mul_signMat]
theorem swapOp_mul_flipOp : swapOp * flipOp = flipOp * swapOp := by
  rw [swapOp, flipOp, ← map_mul, ← map_mul, swapMat_mul_flipMat]

theorem swapOp_symm : SymOp swapOp := symOp_toEuclideanCLM swapMat_transpose
theorem signOp_symm : SymOp signOp := symOp_toEuclideanCLM signMat_transpose
theorem flipOp_symm : SymOp flipOp := symOp_toEuclideanCLM flipMat_transpose

/-- The product unit vector `e₀ ⊗ (e₀ + e₁)/√2`. -/
def ξ₄ : Q4 := WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0, 0]

theorem norm_ξ₄ : ‖ξ₄‖ = 1 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp [ξ₄, Fin.sum_univ_four, inv_pow, h]
  norm_num

theorem inner_ξ₄_self : ⟪ξ₄, ξ₄⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_ξ₄, one_pow]

theorem inner_ξ₄_swapOp : ⟪ξ₄, swapOp ξ₄⟫ = 0 := by
  rw [swapOp, Matrix.inner_toEuclideanCLM]
  simp [ξ₄, swapMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem inner_ξ₄_signOp : ⟪ξ₄, signOp ξ₄⟫ = 0 := by
  rw [signOp, Matrix.inner_toEuclideanCLM]
  simp [ξ₄, signMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem flipOp_ξ₄ : flipOp ξ₄ = ξ₄ := by
  rw [flipOp, ξ₄, Matrix.toEuclideanCLM_toLp]
  congr 1
  ext i; fin_cases i <;> simp [flipMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

end Concrete

section ConcretePhysical

/-- Evaluation at `0`, as a scalar representation of the vertex algebra. -/
def vertexEval (G : Type) [NormedAddCommGroup G] [InnerProductSpace ℝ G] :
    VertexAlgebra →ₐ[ℝ] (G →L[ℝ] G) :=
  (Algebra.ofId ℝ (G →L[ℝ] G)).comp
    (ContinuousMap.evalAlgHom ℝ ℝ (⟨0, by norm_num⟩ : Set.Icc (-2 : ℝ) 2))

theorem vertexEval_symm (G : Type) [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (f : VertexAlgebra) : SymOp (vertexEval G f) := by
  intro x y
  simp only [vertexEval, AlgHom.comp_apply, Algebra.ofId_apply,
    Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, real_inner_smul_left,
    real_inner_smul_right]

/-- A physical space with a centered marked letter of positive variance: on `ℝ² ⊗ ℝ²`,
`X = (σ_x / 2) ⊗ 1`, `B_0 = 0`, `B_1 = (√3 / 8) (1 ⊗ σ_z)` and `ξ = e₀ ⊗ (e₀ + e₁)/√2`. -/
def variancePhysical (b : ℝ) : PhysicalSpace where
  G := Q4
  Z := vertexEval Q4
  Z_symm := vertexEval_symm Q4
  X := (1 / 2 : ℝ) • swapOp
  B₀ := 0
  B₁ := (Real.sqrt 3 / 8) • signOp
  b := b
  limit := by
    rw [smul_mul_smul, swapOp_mul_self, add_zero]
    norm_num
  ξ := ξ₄
  norm_ξ := norm_ξ₄
  centered := by
    rw [smul_apply, real_inner_smul_right, inner_ξ₄_signOp, mul_zero]

theorem variancePhysical_B₁ (b : ℝ) :
    (variancePhysical b).B₁ = (Real.sqrt 3 / 8) • signOp := rfl

theorem variancePhysical_ξ (b : ℝ) : (variancePhysical b).ξ = ξ₄ := rfl

theorem norm_sq_markedLetter_ξ₄ : ‖((Real.sqrt 3 / 8) • signOp) ξ₄‖ ^ 2 = 3 / 64 := by
  rw [← real_inner_self_eq_norm_sq, smul_apply,
    real_inner_smul_left, real_inner_smul_right, signOp_symm, ← mul_apply_eq_comp,
    signOp_mul_self, one_apply_eq_self, inner_ξ₄_self]
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  nlinarith

/-- `‖B_1 ξ‖² = 3 / 64` exactly. -/
theorem norm_sq_variancePhysical (b : ℝ) :
    ‖(variancePhysical b).B₁ (variancePhysical b).ξ‖ ^ 2 = 3 / 64 :=
  norm_sq_markedLetter_ξ₄

theorem variancePhysical_B₁_ne_zero (b : ℝ) : (variancePhysical b).B₁ ≠ 0 := by
  intro h
  have h' : ((Real.sqrt 3 / 8) • signOp : Q4 →L[ℝ] Q4) = 0 := h
  have := norm_sq_markedLetter_ξ₄
  rw [h', zero_apply, norm_zero] at this
  norm_num at this

theorem hasMarkedVariance_variancePhysical (b : ℝ) :
    hasMarkedVariance (variancePhysical b) :=
  (norm_sq_variancePhysical b).ge

/-- All three regressions on one physical space with `B_1 ≠ 0`. -/
theorem variancePhysical_regressions (b : ℝ) :
    (variancePhysical b).L nullTestWord = 0 ∧
      ⟪(variancePhysical b).ξ, (variancePhysical b).B₁ (variancePhysical b).ξ⟫ = 0 ∧
      ‖(variancePhysical b).B₁ (variancePhysical b).ξ‖ ^ 2 = 3 / 64 ∧
      (variancePhysical b).B₁ ≠ 0 ∧
      1 ≤ ‖(variancePhysical b).L (markedObstructionWord b)‖ ∧
      Real.sqrt (1 + 3 * b ^ 2 / 64) ≤ ‖(variancePhysical b).L (markedObstructionWord b)‖ :=
  ⟨(variancePhysical b).L_nullTestWord, (variancePhysical b).centered,
    norm_sq_variancePhysical b, variancePhysical_B₁_ne_zero b,
    (variancePhysical b).one_le_norm_markedObstruction,
    sqrt_variance_le_norm_markedObstruction _ (hasMarkedVariance_variancePhysical b)⟩

end ConcretePhysical

section SubalgExpectation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The vector state `T ↦ ⟪ξ, T ξ⟫`. -/
def vectorState (ξ : H) : (H →L[ℝ] H) →L[ℝ] ℝ :=
  (innerSL ℝ ξ).comp (ContinuousLinearMap.apply ℝ H ξ)

theorem vectorState_apply (ξ : H) (T : H →L[ℝ] H) : vectorState ξ T = ⟪ξ, T ξ⟫ := rfl

/-- The rank-one operator `|ξ⟩⟨ξ|`. -/
def rankOne (ξ : H) : H →L[ℝ] H := (innerSL ℝ ξ).smulRight ξ

theorem rankOne_apply (ξ x : H) : rankOne ξ x = ⟪ξ, x⟫ • ξ := rfl

/-- A trace-preserving conditional expectation defined only on a represented subalgebra
`𝒜` of the bounded operators. -/
structure SubalgDetExpectation (τ : (H →L[ℝ] H) →L[ℝ] ℝ)
    (𝒜 : Subalgebra ℝ (H →L[ℝ] H)) where
  E : 𝒜 →ₗ[ℝ] 𝒜
  positive : ∀ X : 𝒜, PosOp (X : H →L[ℝ] H) → PosOp (E X : H →L[ℝ] H)
  symm : ∀ X : 𝒜, SymOp (X : H →L[ℝ] H) → SymOp (E X : H →L[ℝ] H)
  unital : E 1 = 1
  idem : ∀ X, E (E X) = E X
  left : ∀ D, E D = D → ∀ X, E (D * X) = D * E X
  right : ∀ D, E D = D → ∀ X, E (X * D) = E X * D
  trace : ∀ X, τ (E X) = τ X

variable {τ : (H →L[ℝ] H) →L[ℝ] ℝ}

/-- Every `DetExpectation` on all bounded operators is a `SubalgDetExpectation` on `⊤`. -/
def detExpectationToSubalg (C : DetExpectation τ) : SubalgDetExpectation τ ⊤ where
  E :=
    { toFun := fun X => ⟨C.E X, Algebra.mem_top⟩
      map_add' := fun X Y => Subtype.ext (map_add C.E (X : H →L[ℝ] H) (Y : H →L[ℝ] H))
      map_smul' := fun c X => Subtype.ext (map_smul C.E c (X : H →L[ℝ] H)) }
  positive X h := C.positive X h
  symm X h := C.symm X h
  unital := Subtype.ext C.unital
  idem X := Subtype.ext (C.idem X)
  left D hD X := Subtype.ext (C.left D (congrArg Subtype.val hD) X)
  right D hD X := Subtype.ext (C.right D (congrArg Subtype.val hD) X)
  trace X := C.trace X

/-- The obstruction of , on any domain containing `|ξ⟩⟨ξ|`: if the vector
state is tracial on the fixed algebra, every fixed `D` has `τ(D²) = τ(D)²`. -/
theorem SubalgDetExpectation.vectorState_sq_eq {𝒜 : Subalgebra ℝ (H →L[ℝ] H)} {ξ : H}
    (C : SubalgDetExpectation (vectorState ξ) 𝒜) (hξ : ‖ξ‖ = 1) (hP : rankOne ξ ∈ 𝒜)
    (htr : ∀ A B : 𝒜, C.E A = A → C.E B = B →
      vectorState ξ ((A * B : 𝒜) : H →L[ℝ] H) = vectorState ξ ((B * A : 𝒜) : H →L[ℝ] H))
    {D : 𝒜} (hD : C.E D = D) :
    vectorState ξ ((D * D : 𝒜) : H →L[ℝ] H) = vectorState ξ (D : H →L[ℝ] H) ^ 2 := by
  set P : 𝒜 := ⟨rankOne ξ, hP⟩
  set F : 𝒜 := C.E P
  have hF : C.E F = F := C.idem P
  have hFD : C.E (F * D) = F * D := by rw [C.right D hD, hF]
  have hDD : C.E (D * D) = D * D := by rw [C.left D hD, hD]
  have hs : ⟪ξ, ξ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hξ, one_pow]
  have k1 : vectorState ξ ((D * (P * D) : 𝒜) : H →L[ℝ] H) =
      vectorState ξ (D : H →L[ℝ] H) ^ 2 := by
    simp only [vectorState_apply, Subalgebra.coe_mul, mul_apply_eq_comp, P, rankOne_apply,
      map_smul, real_inner_smul_right]
    ring
  have k2 : vectorState ξ ((P * (D * D) : 𝒜) : H →L[ℝ] H) =
      vectorState ξ ((D * D : 𝒜) : H →L[ℝ] H) := by
    simp only [vectorState_apply, Subalgebra.coe_mul, mul_apply_eq_comp, P, rankOne_apply,
      real_inner_smul_right, hs, mul_one]
  calc vectorState ξ ((D * D : 𝒜) : H →L[ℝ] H)
      = vectorState ξ (C.E (P * (D * D)) : H →L[ℝ] H) := by rw [C.trace, k2]
    _ = vectorState ξ ((F * D * D : 𝒜) : H →L[ℝ] H) := by
        rw [C.right _ hDD, mul_assoc]
    _ = vectorState ξ ((D * (F * D) : 𝒜) : H →L[ℝ] H) := htr (F * D) D hFD hD
    _ = vectorState ξ (C.E (D * (P * D)) : H →L[ℝ] H) := by
        rw [C.left D hD, C.right D hD]
    _ = _ := by rw [C.trace, k1]

/-- The obstruction for `DetExpectation`, defined on all bounded operators. -/
theorem detExpectation_vectorState_sq_eq {ξ : H} (C : DetExpectation (vectorState ξ))
    (hξ : ‖ξ‖ = 1)
    (htr : ∀ A B : H →L[ℝ] H, C.E A = A → C.E B = B →
      vectorState ξ (A * B) = vectorState ξ (B * A))
    {D : H →L[ℝ] H} (hD : C.E D = D) :
    vectorState ξ (D * D) = vectorState ξ D ^ 2 :=
  (detExpectationToSubalg C).vectorState_sq_eq (D := ⟨D, Algebra.mem_top⟩) hξ Algebra.mem_top
    (fun A B hA hB => htr A B (congrArg Subtype.val hA) (congrArg Subtype.val hB))
    (Subtype.ext hD)

variable {𝒜 : Subalgebra ℝ (H →L[ℝ] H)}

/-- The conditional resolvent inequality for an expectation restricted to `𝒜`. -/
theorem subalg_conditional_resolvent_le {C : SubalgDetExpectation τ 𝒜} {dₘ A T : H →L[ℝ] H}
    {R : 𝒜} {energy : (H →L[ℝ] H) → (H →L[ℝ] H)} (ha : SymOp A) (hp : PosOp A)
    (ht : ∀ x, A (T x) = x)
    (hsub : ∀ x, (A + dₘ - energy (C.E R)) ((C.E R : H →L[ℝ] H) x) = x)
    (hmajor : OpLe (energy (C.E R)) dₘ) : OpLe (C.E R : H →L[ℝ] H) T := by
  apply op_inverse_antitone ha hp ht hsub
  intro x
  rw [sub_apply, add_apply, inner_sub_right, inner_add_right]
  linarith only [hmajor x]

/-- The inner test for the restricted conditional resolvent. -/
theorem innerTest_of_subalg_conditional_resolvent {C : SubalgDetExpectation τ 𝒜}
    {dₘ A T X P₁ : H →L[ℝ] H} {R : 𝒜} {energy : (H →L[ℝ] H) → (H →L[ℝ] H)}
    {N : Matrix (Fin 2) (Fin 2) ℝ} (ha : SymOp A) (hp : PosOp A) (ht : ∀ x, A (T x) = x)
    (hsub : ∀ x, (A + dₘ - energy (C.E R)) ((C.E R : H →L[ℝ] H) x) = x)
    (hmajor : OpLe (energy (C.E R)) dₘ)
    (hT : ∀ v, let w := diagAct P₁ v
      ⟪sourceRow X w, T (sourceRow X w)⟫ ≤ ⟪w, matrixLift N w⟫) :
    ∀ v, let w := diagAct P₁ v
      ⟪sourceRow X w, (C.E R : H →L[ℝ] H) (sourceRow X w)⟫ ≤ ⟪w, matrixLift N w⟫ :=
  innerTest_of_opLe (subalg_conditional_resolvent_le ha hp ht hsub hmajor) hT

end SubalgExpectation

section ConcreteSubalg

/-- Conjugation by the involution `1 ⊗ σ_x`. -/
def flipConj : (Q4 →L[ℝ] Q4) →ₐ[ℝ] (Q4 →L[ℝ] Q4) where
  toFun T := flipOp * T * flipOp
  map_one' := by rw [mul_one, flipOp_mul_self]
  map_mul' S T := by
    rw [show flipOp * (S * T) * flipOp = flipOp * S * (flipOp * flipOp) * T * flipOp by
      rw [flipOp_mul_self, mul_one]; noncomm_ring]
    noncomm_ring
  map_zero' := by rw [mul_zero, zero_mul]
  map_add' S T := by rw [mul_add, add_mul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc,
      flipOp_mul_self]

theorem flipConj_apply (T : Q4 →L[ℝ] Q4) : flipConj T = flipOp * T * flipOp := rfl

theorem flipConj_flipConj (T : Q4 →L[ℝ] Q4) : flipConj (flipConj T) = T := by
  rw [flipConj_apply, flipConj_apply,
    show flipOp * (flipOp * T * flipOp) * flipOp = (flipOp * flipOp) * T * (flipOp * flipOp) by
      noncomm_ring, flipOp_mul_self, one_mul, mul_one]

theorem flipConj_swapOp : flipConj swapOp = swapOp := by
  rw [flipConj_apply, ← swapOp_mul_flipOp, mul_assoc, flipOp_mul_self, mul_one]

theorem flipConj_signOp : flipConj signOp = -signOp := by
  rw [flipConj_apply, flipOp, signOp, ← map_mul, ← map_mul, flipMat_signMat_flipMat, map_neg]

/-- The represented physical algebra `𝒜 = alg⟨σ_x ⊗ 1, 1 ⊗ σ_z⟩`. -/
def physAlg : Subalgebra ℝ (Q4 →L[ℝ] Q4) := Algebra.adjoin ℝ {swapOp, signOp}

theorem swapOp_mem : swapOp ∈ physAlg := Algebra.subset_adjoin (by simp)

theorem signOp_mem : signOp ∈ physAlg := Algebra.subset_adjoin (by simp)

theorem flipConj_mem {T : Q4 →L[ℝ] Q4} (hT : T ∈ physAlg) : flipConj T ∈ physAlg := by
  have h : physAlg.map flipConj ≤ physAlg := by
    rw [physAlg, AlgHom.map_adjoin]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨y, hy, rfl⟩
    rcases hy with rfl | rfl
    · rw [flipConj_swapOp]; exact swapOp_mem
    · rw [flipConj_signOp]; exact neg_mem signOp_mem
  exact h ⟨T, hT, rfl⟩

/-- `physAlg` is commutative. -/
theorem physAlg_commute {A B : Q4 →L[ℝ] Q4} (hA : A ∈ physAlg) (hB : B ∈ physAlg) :
    Commute A B := by
  have hgen : ∀ x ∈ ({swapOp, signOp} : Set (Q4 →L[ℝ] Q4)), ∀ y ∈ physAlg, Commute y x := by
    intro x hx y hy
    refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hy fun z hz => ?_).symm
    rcases hx with rfl | rfl <;> rcases hz with rfl | rfl
    · exact Commute.refl _
    · exact swapOp_mul_signOp
    · exact swapOp_mul_signOp.symm
    · exact Commute.refl _
  exact Algebra.commute_of_mem_adjoin_of_forall_mem_commute hB fun x hx => hgen x hx A hA

/-- The twirl `T ↦ (T + F T F) / 2` by `F = 1 ⊗ σ_x`. -/
def twirl (T : Q4 →L[ℝ] Q4) : Q4 →L[ℝ] Q4 := (1 / 2 : ℝ) • (T + flipConj T)

theorem twirl_mem {T : Q4 →L[ℝ] Q4} (hT : T ∈ physAlg) : twirl T ∈ physAlg :=
  Subalgebra.smul_mem _ (add_mem hT (flipConj_mem hT)) _

theorem flipConj_twirl (T : Q4 →L[ℝ] Q4) : flipConj (twirl T) = twirl T := by
  rw [twirl, map_smul, map_add, flipConj_flipConj, add_comm]

theorem flipConj_of_twirl {T : Q4 →L[ℝ] Q4} (h : twirl T = T) : flipConj T = T := by
  rw [← h, flipConj_twirl]

set_option synthInstance.maxHeartbeats 200000 in
-- The search for `Module ℝ physAlg` through `EuclideanSpace` exceeds the default budget.
/-- The expectation `E(a ⊗ b) = a ⊗ τ₂(b)` on `physAlg`, restricted from the twirl. -/
def physExpectation : SubalgDetExpectation (vectorState ξ₄) physAlg where
  E :=
    { toFun := fun X => ⟨twirl X, twirl_mem X.property⟩
      map_add' := fun X Y => Subtype.ext (by
        change twirl (X + Y : Q4 →L[ℝ] Q4) = twirl X + twirl Y
        rw [twirl, twirl, twirl, map_add]; module)
      map_smul' := fun c X => Subtype.ext (by
        change twirl (c • (X : Q4 →L[ℝ] Q4)) = c • twirl X
        rw [twirl, twirl, map_smul]; module) }
  positive X h x := by
    change 0 ≤ ⟪x, twirl (X : Q4 →L[ℝ] Q4) x⟫
    rw [twirl, smul_apply, add_apply, flipConj_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      real_inner_smul_right, inner_add_right, ← flipOp_symm]
    have := h x
    have := h (flipOp x)
    positivity
  symm X h x y := by
    change ⟪twirl (X : Q4 →L[ℝ] Q4) x, y⟫ = ⟪x, twirl (X : Q4 →L[ℝ] Q4) y⟫
    have e1 : ⟪flipOp ((X : Q4 →L[ℝ] Q4) (flipOp x)), y⟫ =
        ⟪x, flipOp ((X : Q4 →L[ℝ] Q4) (flipOp y))⟫ := by
      rw [flipOp_symm, h, flipOp_symm]
    simp only [twirl, smul_apply, add_apply, flipConj_apply, mul_apply_eq_comp,
      real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right, e1, h x y]
  unital := Subtype.ext (by
    change twirl 1 = 1
    rw [twirl, map_one]; module)
  idem X := Subtype.ext (by
    change twirl (twirl X) = twirl X
    rw [show twirl (twirl X) = (1 / 2 : ℝ) • (twirl X + flipConj (twirl X)) from rfl,
      flipConj_twirl]
    module)
  left D hD X := Subtype.ext (by
    have hD' : twirl (D : Q4 →L[ℝ] Q4) = D := congrArg Subtype.val hD
    change twirl ((D : Q4 →L[ℝ] Q4) * X) = (D : Q4 →L[ℝ] Q4) * twirl X
    rw [twirl, twirl, map_mul, flipConj_of_twirl hD', ← mul_add]
    exact (ContinuousLinearMap.comp_smul _ _ _).symm)
  right D hD X := Subtype.ext (by
    have hD' : twirl (D : Q4 →L[ℝ] Q4) = D := congrArg Subtype.val hD
    change twirl ((X : Q4 →L[ℝ] Q4) * D) = twirl X * (D : Q4 →L[ℝ] Q4)
    rw [twirl, twirl, map_mul, flipConj_of_twirl hD', ← add_mul]
    exact (ContinuousLinearMap.smul_comp _ _ _).symm)
  trace X := by
    change vectorState ξ₄ (twirl X) = vectorState ξ₄ X
    rw [twirl, map_smul, map_add, vectorState_apply, vectorState_apply, flipConj_apply,
      mul_apply_eq_comp, mul_apply_eq_comp, flipOp_ξ₄, ← flipOp_symm, flipOp_ξ₄, smul_eq_mul]
    ring

theorem twirl_swapOp : twirl swapOp = swapOp := by
  rw [twirl, flipConj_swapOp]; module

theorem physExpectation_swapOp :
    physExpectation.E ⟨swapOp, swapOp_mem⟩ = ⟨swapOp, swapOp_mem⟩ :=
  Subtype.ext twirl_swapOp

theorem vectorState_swapOp : vectorState ξ₄ swapOp = 0 := inner_ξ₄_swapOp

theorem vectorState_swapOp_sq : vectorState ξ₄ (swapOp * swapOp) = 1 := by
  rw [swapOp_mul_self, vectorState_apply, one_apply_eq_self, inner_ξ₄_self]

/-- `|ξ⟩⟨ξ|` is not in the represented algebra: it does not commute with `σ_x ⊗ 1`. -/
theorem rankOne_not_mem_physAlg : rankOne ξ₄ ∉ physAlg := by
  intro hP
  have h := congrArg (fun T : Q4 →L[ℝ] Q4 => T ξ₄) (physAlg_commute hP swapOp_mem).eq
  simp only [mul_apply_eq_comp, rankOne_apply, inner_ξ₄_swapOp, inner_ξ₄_self, zero_smul,
    one_smul] at h
  have h1 : ⟪swapOp ξ₄, swapOp ξ₄⟫ = 1 := by
    rw [swapOp_symm, ← mul_apply_eq_comp, swapOp_mul_self, one_apply_eq_self, inner_ξ₄_self]
  rw [← h, inner_zero_left] at h1
  norm_num at h1

/-- The vector state is tracial on all of `physAlg`, in particular on its fixed algebra. -/
theorem physAlg_tracial (A B : physAlg) :
    vectorState ξ₄ ((A * B : physAlg) : Q4 →L[ℝ] Q4) =
      vectorState ξ₄ ((B * A : physAlg) : Q4 →L[ℝ] Q4) := by
  rw [Subalgebra.coe_mul, Subalgebra.coe_mul, (physAlg_commute A.property B.property).eq]

/-- Non-vacuity of `SubalgDetExpectation` with a non-scalar deterministic operator: the twirl
expectation on `physAlg` fixes the symmetric operator `D = σ_x ⊗ 1`, the vector state is
tracial on its fixed algebra, `τ(D) = 0 < 1 = τ(D²)`, and `|ξ⟩⟨ξ| ∉ physAlg`. -/
theorem physExpectation_nonvacuous :
    physExpectation.E ⟨swapOp, swapOp_mem⟩ = ⟨swapOp, swapOp_mem⟩ ∧ SymOp swapOp ∧
      (∀ A B : physAlg, physExpectation.E A = A → physExpectation.E B = B →
        vectorState ξ₄ ((A * B : physAlg) : Q4 →L[ℝ] Q4) =
          vectorState ξ₄ ((B * A : physAlg) : Q4 →L[ℝ] Q4)) ∧
      vectorState ξ₄ swapOp = 0 ∧ vectorState ξ₄ (swapOp * swapOp) = 1 ∧
      vectorState ξ₄ swapOp ^ 2 < vectorState ξ₄ (swapOp * swapOp) ∧
      rankOne ξ₄ ∉ physAlg := by
  refine ⟨physExpectation_swapOp, swapOp_symm, fun A B _ _ => physAlg_tracial A B,
    vectorState_swapOp, vectorState_swapOp_sq, ?_, rankOne_not_mem_physAlg⟩
  rw [vectorState_swapOp, vectorState_swapOp_sq]
  norm_num

/-- On all bounded operators the obstruction bites: no `DetExpectation` for the same vector
state, tracial on its fixed algebra, fixes `σ_x ⊗ 1`. -/
theorem not_exists_full_detExpectation :
    ¬ ∃ C : DetExpectation (vectorState ξ₄),
      (∀ A B : Q4 →L[ℝ] Q4, C.E A = A → C.E B = B →
        vectorState ξ₄ (A * B) = vectorState ξ₄ (B * A)) ∧ C.E swapOp = swapOp := by
  rintro ⟨C, htr, hD⟩
  have h := detExpectation_vectorState_sq_eq C norm_ξ₄ htr hD
  rw [vectorState_swapOp, vectorState_swapOp_sq] at h
  norm_num at h

end ConcreteSubalg

section Surplus

/-- (P3.2), Row 9: `d₀ - ∑_{j=1}^8 |d_j| ≈ 0.028524`. -/
theorem row9_detSurplus :
    Paley.Tree.WeightedTree.d 0 - ∑ j ∈ Finset.range 8, |Paley.Tree.WeightedTree.d (j + 1)| =
      28985621912000000000000000000000000 / 1016183833979606137537058711169612817 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Paley.Tree.WeightedTree.d]
  norm_num [abs_of_pos]

/-- (P3.2), Row 11: `d₀ - ∑_{j=1}^8 |d_j| ≈ 0.030714`. -/
theorem row11_detSurplus :
    Paley.Tree.Degree8.d 0 - ∑ j ∈ Finset.range 8, |Paley.Tree.Degree8.d (j + 1)| =
      6353054587600000000000000000000000 / 206848752824056293112405161912781241 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Paley.Tree.Degree8.d]
  norm_num [abs_of_pos]

theorem row9_detSurplus_bounds :
    (28523 / 1000000 : ℚ) <
        Paley.Tree.WeightedTree.d 0 -
          ∑ j ∈ Finset.range 8, |Paley.Tree.WeightedTree.d (j + 1)| ∧
      Paley.Tree.WeightedTree.d 0 -
          ∑ j ∈ Finset.range 8, |Paley.Tree.WeightedTree.d (j + 1)| < 28524 / 1000000 := by
  rw [row9_detSurplus]; norm_num

theorem row11_detSurplus_bounds :
    (30713 / 1000000 : ℚ) <
        Paley.Tree.Degree8.d 0 - ∑ j ∈ Finset.range 8, |Paley.Tree.Degree8.d (j + 1)| ∧
      Paley.Tree.Degree8.d 0 - ∑ j ∈ Finset.range 8, |Paley.Tree.Degree8.d (j + 1)| <
        30714 / 1000000 := by
  rw [row11_detSurplus]; norm_num

end Surplus



/-! ## Section 7: Rows 9 and 11 with the variance test -/

section Rows

/-- Row 9 input with the variance test: `Row9PhysicalBocaHypothesis` with the added condition
`hasMarkedVariance S` on the physical space. -/
def Row9PhysicalVarianceHypothesis : Prop :=
  ∀ (seq : PrimeCliqueSeq) (ν : ProbabilityMeasure (Fin 5 → ℝ)), StrictMono seq.p →
    Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop
      (𝓝 (65785 / 100000)) →
    Tendsto seq.fiveFaceProb atTop (𝓝 ν) →
    ∃ M : PointedModel, M.Centered ∧ M.LimitRelation ∧
      ∃ (S : PhysicalSpace) (_ : Row9Certificate S) (T : PhysicalStageComparison S),
        hasMarkedVariance S ∧ ∀ n, BocaFrameMomentBounds seq (stageAlphabet n) M 0 S.b (T.L n)

theorem row9PhysicalBocaHypothesis_of_variance (h : Row9PhysicalVarianceHypothesis) :
    Row9PhysicalBocaHypothesis := by
  intro seq ν hmono hratio hν
  obtain ⟨M, hc, hl, S, C, T, -, hb⟩ := h seq ν hmono hratio hν
  exact ⟨M, hc, hl, S, C, T, hb⟩

/-- Row 9 (`0.65785`) against a certified physical space that passes the variance test. -/
theorem paleyCliqueConst_lt_65785_of_physical_variance (h : Row9PhysicalVarianceHypothesis) :
    paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_65785_of_physical_boca_moments (row9PhysicalBocaHypothesis_of_variance h)

/-- Row 11 input with the variance test. -/
def Row11PhysicalVarianceHypothesis : Prop :=
  ∀ (seq : PrimeCliqueSeq) (ν : ProbabilityMeasure (Fin 5 → ℝ)), StrictMono seq.p →
    Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop
      (𝓝 (63299 / 100000)) →
    Tendsto seq.fiveFaceProb atTop (𝓝 ν) →
    ∃ (β₀ : ℝ) (S : PhysicalSpace) (_ : Row11Certificate S),
      hasMarkedVariance S ∧ CliqueFrameSecondMoment.ChartWordMomentBounds seq S.L β₀ S.b

theorem row11PhysicalChartHypothesis_of_variance (h : Row11PhysicalVarianceHypothesis) :
    Row11PhysicalChartHypothesis := by
  intro seq ν hmono hratio hν
  obtain ⟨β₀, S, C, -, hb⟩ := h seq ν hmono hratio hν
  exact ⟨β₀, S, C, hb⟩

/-- Row 11 (`0.63299`) against a certified physical space that passes the variance test. -/
theorem paleyCliqueConst_lt_63299_of_physical_variance (h : Row11PhysicalVarianceHypothesis) :
    paleyCliqueConst < ((63299 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_63299_of_physical_chart_moments
    (row11PhysicalChartHypothesis_of_variance h)

/-- The three regressions on every physical space that passes the variance test, hence on the
physical space of every witness of the two hypotheses above. -/
theorem physicalVariance_regressions (S : PhysicalSpace) (hv : hasMarkedVariance S) :
    S.L nullTestWord = 0 ∧ 1 ≤ ‖S.L (markedObstructionWord S.b)‖ ∧
      Real.sqrt (1 + 3 * S.b ^ 2 / 64) ≤ ‖S.L (markedObstructionWord S.b)‖ :=
  ⟨S.L_nullTestWord, S.one_le_norm_markedObstruction,
    sqrt_variance_le_norm_markedObstruction S hv⟩

end Rows

end Paley.FreeProb.Rows9And11PhysicalVarianceFix
