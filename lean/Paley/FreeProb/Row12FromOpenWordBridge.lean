/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Row12DistinctTripleRepair
public import Paley.FreeProb.Row10AndRow7OpenWordBridge

import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Tactic

/-!
# Row 12 (`5 / 8`): prime-uniform shifted moments, open-path lifts and the Rows 5–12 cascade

Reduces Row 12 (`paleyCliqueConst < 5 / 8`, which in turn implies Rows 5–11 of Table 1) from
clique-sequence `ChartShiftedMoments` (`Row12DistinctTripleRepair`) to clique-independent,
prime-uniform shifted moments and to prime-uniform open-path trace bounds matching
`Row10AndRow7OpenWordBridge.OpenComboShiftMoments`.

* Section 1 (`PrimeUniformMoments`): `PrimeUniformRow12ShiftedMoments b` removes the clique witness
 `seq` from `ChartShiftedMoments chartShift b seq`, quantifying only over primes `p ≡ 1 (mod 4)`,
 `p ≥ N`. It immediately implies `ChartShiftedMoments chartShift b seq` for every prime clique
 sequence (`chartShiftedMoments_of_primeUniform`), giving
 `paleyCliqueConst_lt_fiveEighths_of_primeUniform_shiftedMoments`. Non-vacuity and spectral
 compatibility: if all eigenvalues of `chartCompressed chartShift b` lie in `[0, 2 M]`, then
 `τ((M I - 𝓓* T_p 𝓓)^(2m)) ≤ M^(2m)` (`normTrace_shift_pow_le_of_spectrum_in_Icc`), and at
 `M = 1 / 2` this matches the interval `[0, 1]` containing the numerical spectrum
 `[0.0228, 0.7374]` (`primeUniform_at_half_of_spectrum_in_unit`).
* Section 2 (`ChartOpDecomposition`): exact block expansion of `chartCompressed d b` into
 `row12CompressedRHS` and `row12CompressedLHS` in terms of `1`, `D(V)`, `X`, `X D(V)`, `B_b` and
 `diag(G_{a,b}(V))`. For any two `4 × 4` kernels `G₁, G₂` on the chart: pointwise PSD domination
 `G₁(x) ⪯ G₂(x)` gives `row12Op(G₂) ⪯ row12Op(G₁)` (`row12Op_sub_posSemidef`), and entrywise
 distance `≤ δ` gives operator-norm difference `≤ 64 δ` (`abs_quad_row12Op_sub_le`).
* Section 3 (`ChebPolyApprox`): exact expansion of every real polynomial in the monic Chebyshev
 basis `U_{d-1}(t / 2)` (`exists_chebList_eq_poly`), and Weierstrass approximation of the
 continuous resolvent kernel `row12G(t) = R - R Q(clamp₂ t)⁻¹ R` on `[-2, 2]` by symmetric
 Chebyshev-`U` polynomial matrices `ChebMat4` (`exists_chebMat4_approx`), including exact
 one-sided upper approximants `row12G(t) ⪯ evalChebMat4 G t` (`exists_chebMat4_upper_approx`).
* Section 4 (`Row12PolyWordLift`): for every `G : ChebMat4`, the polynomial chart operator
 `row12PolyOp K b G` is an exact `PolyWord` (`chartWordMat_row12PolyWord`), and its shifted
 powers `(M I - row12PolyOp K b G)^k` lift uniformly over all finite fields with `q ≡ 1 (mod 4)`
 to open-path combinations with exponential remainder `row12PowRem`, lift norm `row12PowNorm`,
 weight `row12PowWeight` and linear complexity `row12PowCplx` (`exists_row12_shift_pow_lift`).
* Section 5 (`Row12OpenComboMoments`): `Row12OpenComboShiftMoments b M e G` asks for the
 prime-uniform open-path trace bound `torusFactor p · ∑ c_w τ_T(w) ≤ e^(2m) + C^(2m) / √p` at
 `m = ⌈K log log p⌉₊`. Absorbing the `O(R_k / (p - 1))` lifting remainder into `D^k / √p`
 (`row12PolyShiftedMoments_of_openCombo`) yields `paleyCliqueConst < 5 / 8` both from a single
 dominating `G : ChebMat4` (`paleyCliqueConst_lt_fiveEighths_of_openCombo_moments`) and without
 assuming a positive spectral gap, from arbitrary-tolerance approximants
 (`paleyCliqueConst_lt_fiveEighths_of_approx_openCombo_moments`).
* Section 6 (`Row12LowMoments`): unconditional low-order trace estimates (separate from the open
 shifted-moment bounds) over every finite field with `q ≡ 1 (mod 4)`, `q ≥ 13`:
 `τ_D(chartAplus b) = fiveCertZ` and `τ_D(chartAminus) = 5/4 - 9/(4q)` identically;
 `τ_D(chartCompressed d b)` is independent of `b` (`normTrace_chartCompressed_indep_b`);
 `|τ_D(row12CompressedRHS b) - row12RHSLimitTrace| ≤ 40/√q`; a quantitative `k = 1` polynomial
 trace approximation `|τ_D(row12PolyOp b G) - row12PolyLimitTrace G| ≤ C(G) / √q` for every
 `G : ChebMat4`; and a uniform `k = 1, 2` operator-norm bound on `chartCompressed chartShift b`.
* Section 7 (`Table1Cascade`): immediate cascade corollaries deducing the decimal bounds for
 Rows 5–11 of Table 1 (Row 5 in decimal form, without its radical conjunction) from
 `paleyCliqueConst < 5 / 8`, hence from `PrimeUniformRow12ShiftedMoments` or
 `Row12OpenComboShiftMoments`.

## What remains open

The prime-uniform shifted-moment / open-path trace bound (`PrimeUniformRow12ShiftedMoments`, or
`Row12OpenComboShiftMoments`) is not proved here: as in `Row10AndRow7OpenWordBridge`, the general
polynomial lifts use the trivial path predicate, so `OpenWordCancellationStmt` (`thm:open`) does
not yet apply directly to multi-insertion powers.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Row12FromOpenWordBridge

open Finset Filter Matrix Topology
open Paley.Tree Paley.FreeProb.FiveFaceCliqueBridge Paley.FreeProb.TwoCopiesRowLimitBridge
open Paley.FreeProb.Row12TwoCopyOperatorBridge Paley.FreeProb.Row12SpectralTailAndAnchorBridge
open Paley.FreeProb.Row12IndependentMarkBridge Paley.FreeProb.Row12DistinctTripleRepair
open Paley.FreeProb.CliqueFrameArithmeticBridge Paley.FreeProb.ChartToOpenPathComparison
open Paley.FreeProb.Row10AndRow7OpenWordBridge Paley.FreeProb.AmalgamatedCentering
open Paley.FreeProb.Row5DetAndAltOpenPaths Paley.FreeProb.Row5PunctureAndRuleCombinatorics
open Paley.Arithmetic.AppendixAAdmissible
open scoped BigOperators Kronecker

/-! ## Section 1: prime-uniform, clique-independent shifted moments for Row 12 -/

section PrimeUniformMoments

/-- Prime-uniform even shifted-moment bound for Row 12's compressed chart operator
`𝓓* T_p 𝓓` at `D(t) = t - 5/8` and shift `M`: independent of any clique witness, quantified over
all primes `p ≡ 1 (mod 4)`, `p ≥ N`. -/
def PrimeUniformRow12ShiftedMomentsAt (b M : ℝ) : Prop :=
  ∀ K : ℝ, 0 < K → ∃ C : ℝ, ∃ N : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], N ≤ p → p % 4 = 1 →
      normTrace ((M • (1 : ChartMat (ZMod p)) - chartCompressed (K := ZMod p) chartShift b) ^
          (2 * llExp K (p : ℝ))) ≤
        M ^ (2 * llExp K (p : ℝ)) +
          C ^ (2 * llExp K (p : ℝ)) / Real.sqrt (p : ℝ)

/-- Prime-uniform shifted-moment hypothesis for Row 12: some shift `M ≥ 0` satisfies
`PrimeUniformRow12ShiftedMomentsAt b M`. -/
def PrimeUniformRow12ShiftedMoments (b : ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ PrimeUniformRow12ShiftedMomentsAt b M

/-- Prime-uniform shifted moments imply `ChartShiftedMoments chartShift b seq` along every prime
clique sequence with `seq.p → ∞`. -/
theorem chartShiftedMoments_of_primeUniform {b : ℝ} (h : PrimeUniformRow12ShiftedMoments b)
    (seq : PrimeCliqueSeq) (hp_top : Tendsto seq.p atTop atTop) :
    ChartShiftedMoments chartShift b seq := by
  obtain ⟨M, hM, hAt⟩ := h
  refine ⟨M, hM, fun K hK => ?_⟩
  obtain ⟨C, N, hN⟩ := hAt K hK
  refine ⟨C, ?_⟩
  filter_upwards [hp_top.eventually (eventually_ge_atTop N)] with k hk
  have : Fact (seq.p k).Prime := seq.prime k
  exact hN (seq.p k) hk (seq.mod_four k)

/-- **Row 12 (`5 / 8`) from clique-independent prime-uniform shifted moments.** -/
theorem paleyCliqueConst_lt_fiveEighths_of_primeUniform_shiftedMoments {b : ℝ}
    (h : PrimeUniformRow12ShiftedMoments b) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) :=
  paleyCliqueConst_lt_fiveEighths_of_chartShiftedMoments_only b
    fun seq _ hp_top _ => chartShiftedMoments_of_primeUniform h seq hp_top

/-- Row 12 (`5 / 8`) from prime-uniform shifted moments at an explicit shift `M ≥ 0`. -/
theorem paleyCliqueConst_lt_fiveEighths_of_primeUniform_shiftedMomentsAt {b M : ℝ} (hM : 0 ≤ M)
    (h : PrimeUniformRow12ShiftedMomentsAt b M) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) :=
  paleyCliqueConst_lt_fiveEighths_of_primeUniform_shiftedMoments ⟨M, hM, h⟩

/-- Spectral compatibility: if a real symmetric matrix `A` has all eigenvalues in `[0, 2 M]` with
`M ≥ 0`, then `τ((M I - A)^(2m)) ≤ M^(2m)` for every `m : ℕ`. -/
theorem normTrace_shift_pow_le_of_spectrum_in_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {M : ℝ} (hM : 0 ≤ M)
    (hspec : ∀ i, 0 ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ 2 * M) (m : ℕ) :
    normTrace ((M • 1 - A) ^ (2 * m)) ≤ M ^ (2 * m) := by
  rw [normTrace_shift_pow hA]
  by_cases hcard : Fintype.card ι = 0
  · simp only [hcard, Nat.cast_zero, _root_.inv_zero, zero_mul]
    exact pow_nonneg hM _
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
  have hterm : ∀ i : ι, (M - hA.eigenvalues i) ^ (2 * m) ≤ M ^ (2 * m) := fun i => by
    rw [← (even_two_mul m).pow_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
    rw [abs_le]
    exact ⟨by linarith [(hspec i).2], by linarith [(hspec i).1]⟩
  calc (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (M - hA.eigenvalues i) ^ (2 * m)
      ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, M ^ (2 * m) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm i) (inv_nonneg.mpr hpos.le)
    _ = M ^ (2 * m) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hpos.ne']

/-- Non-vacuity check: if for all large primes `p ≡ 1 (mod 4)` the spectrum of
`chartCompressed chartShift b` lies in `[0, 2 M]` (`M ≥ 0`), then
`PrimeUniformRow12ShiftedMomentsAt b M` holds (with `C = 1`). -/
theorem primeUniform_of_spectrum_in_Icc {b M : ℝ} (hM : 0 ≤ M) {N : ℕ}
    (hspec : ∀ (p : ℕ) [Fact p.Prime], N ≤ p → ∀ hp : p % 4 = 1,
      ∀ i, 0 ≤ (chartCompressed_isHermitian (Row5SineDiagonalization.card_zmod_mod_four p hp)
          chartShift b).eigenvalues i ∧
        (chartCompressed_isHermitian (Row5SineDiagonalization.card_zmod_mod_four p hp)
          chartShift b).eigenvalues i ≤ 2 * M) :
    PrimeUniformRow12ShiftedMomentsAt b M := by
  intro K _
  refine ⟨1, N, fun p _ hNp hp => ?_⟩
  have h1 := normTrace_shift_pow_le_of_spectrum_in_Icc
    (chartCompressed_isHermitian (Row5SineDiagonalization.card_zmod_mod_four p hp) chartShift b)
    hM (hspec p hNp hp) (llExp K (p : ℝ))
  have h2 : (0 : ℝ) ≤ (1 : ℝ) ^ (2 * llExp K (p : ℝ)) / Real.sqrt (p : ℝ) := by positivity
  linarith

/-- Specialization to `M = 1 / 2`: any spectral containment in `[0, 1]` (matching the numerical
range `[0.0228, 0.7374]` at `b ≈ 0.5886313163`) satisfies
`PrimeUniformRow12ShiftedMomentsAt b (1 / 2)`. -/
theorem primeUniform_at_half_of_spectrum_in_unit {b : ℝ} {N : ℕ}
    (hspec : ∀ (p : ℕ) [Fact p.Prime], N ≤ p → ∀ hp : p % 4 = 1,
      ∀ i, 0 ≤ (chartCompressed_isHermitian (Row5SineDiagonalization.card_zmod_mod_four p hp)
          chartShift b).eigenvalues i ∧
        (chartCompressed_isHermitian (Row5SineDiagonalization.card_zmod_mod_four p hp)
          chartShift b).eigenvalues i ≤ 1) :
    PrimeUniformRow12ShiftedMomentsAt b (1 / 2) :=
  primeUniform_of_spectrum_in_Icc (by norm_num) fun p _ hNp hp i => by
    simpa [two_mul] using hspec p hNp hp i

end PrimeUniformMoments

/-! ## Section 2: exact block decomposition and kernel comparison of `chartCompressed` -/

section ChartOpDecomposition

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The resolvent kernel `G(t) = R - R Q(clamp₂ t)⁻¹ R` of Row 12 as a function on `ℝ`. -/
def row12G (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  twoCopiesG fiveCertR (fiveCertQ (clamp2 t))⁻¹

theorem row12G_eq_energyCoeff_add (t : ℝ) : row12G t = energyCoeff t + fiveCertH := by
  unfold row12G energyCoeff
  abel

theorem continuous_row12G : Continuous row12G := by
  have he : row12G = fun t => energyCoeff t + fiveCertH := funext row12G_eq_energyCoeff_add
  rw [he]
  exact continuous_energyCoeff.add continuous_const

theorem row12G_isSymm (t : ℝ) : (row12G t).IsSymm := by
  have hR : fiveCertRᵀ = fiveCertR := (isSymm_of_isHermitian fiveCertR_posDef.isHermitian).eq
  have hQ := (isSymm_of_isHermitian
    (fiveCertQ_posDef (neg_two_le_clamp2 t) (clamp2_le_two t)).isHermitian).eq
  rw [row12G, twoCopiesG, IsSymm, transpose_sub, transpose_mul, transpose_mul, hR,
    transpose_nonsing_inv, hQ, Matrix.mul_assoc]

theorem row12G_vertexV (x : Spectral.localSet K) : row12G (Quartet.vertexV K x) = chartG K x :=
  rfl

/-- The compressed RHS `(chartLift d)ᵀ * chartRHS K b * chartLift d`. -/
def row12CompressedRHS (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : ℝ → ℝ) (b : ℝ) :
    ChartMat K :=
  (chartLift d)ᵀ * chartRHS K b * chartLift d

/-- The compressed LHS `(chartLift d)ᵀ * twoCopyLHS X G * chartLift d` for a general `4 × 4`
vertex-dependent kernel `G`. -/
def row12CompressedLHS (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : ℝ → ℝ)
    (G : Spectral.localSet K → Matrix (Fin 4) (Fin 4) ℝ) : ChartMat K :=
  (chartLift d)ᵀ * twoCopyLHS (Spectral.localX K) G * chartLift d

/-- The compressed two-copy operator with a general `4 × 4` kernel `G`. -/
def row12Op (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : ℝ → ℝ) (b : ℝ)
    (G : Spectral.localSet K → Matrix (Fin 4) (Fin 4) ℝ) : ChartMat K :=
  row12CompressedRHS K d b - row12CompressedLHS K d G

theorem chartCompressed_eq_row12Op (d : ℝ → ℝ) (b : ℝ) :
    chartCompressed (K := K) d b = row12Op K d b (chartG K) := by
  simp only [chartCompressed, chartTp, row12Op, row12CompressedRHS, row12CompressedLHS, chartLHS,
    Matrix.mul_sub, Matrix.sub_mul]

/-- The two lift columns `D₀ = 1` and `D₁ = diagF K d`. -/
def liftCol (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : ℝ → ℝ) : Fin 2 → ChartMat K :=
  ![1, diagF K d]

/-- The four frame columns `(1, D(V), X, X D(V))`. -/
def frameCol (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : ℝ → ℝ) : Fin 4 → ChartMat K :=
  ![1, diagF K d, Spectral.localX K, Spectral.localX K * diagF K d]

/-- The four transposed frame columns `(1, D(V), X, D(V) X)`. -/
def frameColT (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : ℝ → ℝ) : Fin 4 → ChartMat K :=
  ![1, diagF K d, Spectral.localX K, diagF K d * Spectral.localX K]

theorem chartLift_transpose_kronecker_chartLift (d : ℝ → ℝ) (A : ChartMat K)
    (P : Matrix (Fin 2) (Fin 2) ℝ) :
    (chartLift d)ᵀ * (A ⊗ₖ P) * chartLift d =
      ∑ i : Fin 2, ∑ j : Fin 2, P i j • (liftCol K d i * A * liftCol K d j) := by
  ext x y
  simp only [Fin.sum_univ_two, liftCol, diagF, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.one_mul, Matrix.mul_one, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, chartLift, Matrix.of_apply,
    kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Exact scalar-matrix expansion of the compressed RHS. -/
theorem row12CompressedRHS_eq (d : ℝ → ℝ) (b : ℝ) :
    row12CompressedRHS K d b =
      ∑ i : Fin 2, ∑ j : Fin 2,
        (fiveCertP i j • (liftCol K d i * chartAplus K b * liftCol K d j) +
          fiveCertN i j • (liftCol K d i * chartAminus K * liftCol K d j)) := by
  rw [row12CompressedRHS, chartRHS, twoCopyRHS, Matrix.mul_add, Matrix.add_mul,
    chartLift_transpose_kronecker_chartLift, chartLift_transpose_kronecker_chartLift,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]

theorem frameMat_transpose_mul_chartLift_apply (hq : Fintype.card K % 4 = 1) (d : ℝ → ℝ)
    (z : Spectral.localSet K) (a : Fin 4) (x : Spectral.localSet K) :
    ((frameMat (Spectral.localX K))ᵀ * chartLift (K := K) d) (z, a) x = frameCol K d a z x := by
  have hXs : ∀ u v, Spectral.localX K u v = Spectral.localX K v u := fun u v => by
    rw [← Matrix.transpose_apply (Spectral.localX K) v u, (Spectral.localX_isSymm hq).eq]
  fin_cases a <;>
    simp [Matrix.mul_apply, Function.swap, frameMat, frameSel₀, frameSel₁, chartLift,
      frameCol, diagF, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply,
      Matrix.diagonal_apply, hXs, eq_comm]
  split_ifs with h
  · subst h; rfl
  · rfl

theorem chartLift_transpose_mul_frameMat_apply (hq : Fintype.card K % 4 = 1) (d : ℝ → ℝ)
    (x : Spectral.localSet K) (z : Spectral.localSet K) (a : Fin 4) :
    ((chartLift (K := K) d)ᵀ * frameMat (Spectral.localX K)) x (z, a) = frameColT K d a x z := by
  have hXs : ∀ u v, Spectral.localX K u v = Spectral.localX K v u := fun u v => by
    rw [← Matrix.transpose_apply (Spectral.localX K) v u, (Spectral.localX_isSymm hq).eq]
  fin_cases a <;>
    simp [Matrix.mul_apply, Function.swap, frameMat, frameSel₀, frameSel₁, chartLift,
      frameColT, diagF, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply,
      Matrix.diagonal_apply, hXs, mul_comm, eq_comm]

/-- Exact scalar-matrix expansion of the compressed LHS for any kernel `G`. -/
theorem row12CompressedLHS_eq (hq : Fintype.card K % 4 = 1) (d : ℝ → ℝ)
    (G : Spectral.localSet K → Matrix (Fin 4) (Fin 4) ℝ) :
    row12CompressedLHS K d G =
      ∑ a : Fin 4, ∑ b : Fin 4,
        frameColT K d a * Matrix.diagonal (fun x => G x a b) * frameCol K d b := by
  ext x y
  have hassoc : row12CompressedLHS K d G =
      ((chartLift (K := K) d)ᵀ * frameMat (Spectral.localX K)) *
        Row12TwoCopyOperatorBridge.blockDiag G *
        ((frameMat (Spectral.localX K))ᵀ * chartLift (K := K) d) := by
    simp only [row12CompressedLHS, twoCopyLHS, Matrix.mul_assoc]
  rw [hassoc]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Row12TwoCopyOperatorBridge.blockDiag,
    chartLift_transpose_mul_frameMat_apply hq, frameMat_transpose_mul_chartLift_apply hq,
    Matrix.sum_apply, Matrix.diagonal_apply, mul_ite, mul_zero]
  have hstep : ∀ (b : Fin 4) (z : Spectral.localSet K),
      (∑ z' : Spectral.localSet K, ∑ a : Fin 4,
          if z' = z then frameColT K d a x z' * G z' a b else 0) =
        ∑ a : Fin 4, frameColT K d a x z * G z a b := fun b z => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [hstep, Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  calc ∑ z : Spectral.localSet K, ∑ b : Fin 4, ∑ a : Fin 4,
          frameColT K d a x z * G z a b * frameCol K d b z y
      = ∑ z : Spectral.localSet K, ∑ a : Fin 4, ∑ b : Fin 4,
          frameColT K d a x z * G z a b * frameCol K d b z y :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a : Fin 4, ∑ z : Spectral.localSet K, ∑ b : Fin 4,
          frameColT K d a x z * G z a b * frameCol K d b z y := Finset.sum_comm
    _ = ∑ a : Fin 4, ∑ b : Fin 4, ∑ z : Spectral.localSet K,
          frameColT K d a x z * G z a b * frameCol K d b z y :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem row12Op_isSymm (hq : Fintype.card K % 4 = 1) (d : ℝ → ℝ) (b : ℝ)
    {G : Spectral.localSet K → Matrix (Fin 4) (Fin 4) ℝ} (hG : ∀ x, (G x).IsSymm) :
    (row12Op K d b G).IsSymm := by
  have hR : (row12CompressedRHS K d b).IsSymm := by
    rw [row12CompressedRHS, IsSymm, transpose_mul, transpose_mul, transpose_transpose,
      (chartRHS_isSymm hq b).eq, Matrix.mul_assoc]
  have hL : (row12CompressedLHS K d G).IsSymm := by
    have hT : (twoCopyLHS (Spectral.localX K) G).IsSymm := by
      rw [twoCopyLHS, IsSymm, transpose_mul, transpose_mul, transpose_transpose,
        (blockDiag_isSymm hG).eq, ← Matrix.mul_assoc]
    rw [row12CompressedLHS, IsSymm, transpose_mul, transpose_mul, transpose_transpose,
      hT.eq, Matrix.mul_assoc]
  rw [row12Op, IsSymm, transpose_sub, hR.eq, hL.eq]

theorem row12Op_sub_eq (d : ℝ → ℝ) (b : ℝ)
    (G₁ G₂ : Spectral.localSet K → Matrix (Fin 4) (Fin 4) ℝ) :
    row12Op K d b G₁ - row12Op K d b G₂ =
      row12CompressedLHS K d (fun x => G₂ x - G₁ x) := by
  have hsub : Row12TwoCopyOperatorBridge.blockDiag G₂ - Row12TwoCopyOperatorBridge.blockDiag G₁ =
      Row12TwoCopyOperatorBridge.blockDiag (fun x => G₂ x - G₁ x) := by
    ext p q
    simp only [Matrix.sub_apply, Row12TwoCopyOperatorBridge.blockDiag]
    split_ifs <;> simp
  have hL : row12CompressedLHS K d G₂ - row12CompressedLHS K d G₁ =
      row12CompressedLHS K d (fun x => G₂ x - G₁ x) := by
    simp only [row12CompressedLHS, twoCopyLHS]
    rw [← hsub]
    simp only [Matrix.mul_sub, Matrix.sub_mul]
  rw [row12Op, row12Op]
  calc row12CompressedRHS K d b - row12CompressedLHS K d G₁ -
        (row12CompressedRHS K d b - row12CompressedLHS K d G₂)
      = row12CompressedLHS K d G₂ - row12CompressedLHS K d G₁ := by abel
    _ = _ := hL

theorem blockDiag_posSemidef {G : Spectral.localSet K → Matrix (Fin 4) (Fin 4) ℝ}
    (hG : ∀ x, (G x).PosSemidef) : (Row12TwoCopyOperatorBridge.blockDiag G).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · rw [isHermitian_iff_isSymm]
    exact blockDiag_isSymm fun x => isSymm_of_isHermitian (hG x).isHermitian
  · intro w
    simpa only [star_trivial, dotProduct_blockDiag] using
      Finset.sum_nonneg fun x _ => by
        simpa only [star_trivial] using (hG x).dotProduct_mulVec_nonneg (fun a => w (x, a))

/-- **One-sided PSD monotonicity**: if `G₁(x) ⪯ G₂(x)` at every chart point `x`, then
`row12Op d b G₂ ⪯ row12Op d b G₁` (because `G` enters `T_p` with a minus sign). -/
theorem row12Op_sub_posSemidef (d : ℝ → ℝ) (b : ℝ)
    {G₁ G₂ : Spectral.localSet K → Matrix (Fin 4) (Fin 4) ℝ}
    (hG : ∀ x, (G₂ x - G₁ x).PosSemidef) :
    (row12Op K d b G₁ - row12Op K d b G₂).PosSemidef := by
  rw [row12Op_sub_eq, row12CompressedLHS, twoCopyLHS]
  set W := (frameMat (Spectral.localX K))ᵀ * chartLift d
  have hEq : (chartLift d)ᵀ * (frameMat (Spectral.localX K) *
        Row12TwoCopyOperatorBridge.blockDiag (fun x => G₂ x - G₁ x) *
        (frameMat (Spectral.localX K))ᵀ) * chartLift d =
      Wᴴ * Row12TwoCopyOperatorBridge.blockDiag (fun x => G₂ x - G₁ x) * W := by
    simp only [W, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hEq]
  exact (blockDiag_posSemidef hG).conjTranspose_mul_mul_same W

/-- Quadratic form of the compressed LHS: `⟨v, LHS(G) v⟩ = ∑_x ⟨w(x), G(x) w(x)⟩` where
`w = (frameMat X)ᵀ * chartLift d *ᵥ v`. -/
theorem dotProduct_row12CompressedLHS (d : ℝ → ℝ)
    (G : Spectral.localSet K → Matrix (Fin 4) (Fin 4) ℝ) (v : Spectral.localSet K → ℝ) :
    v ⬝ᵥ row12CompressedLHS K d G *ᵥ v =
      ∑ x, (fun a => (((frameMat (Spectral.localX K))ᵀ * chartLift d) *ᵥ v) (x, a)) ⬝ᵥ
        G x *ᵥ (fun a => (((frameMat (Spectral.localX K))ᵀ * chartLift d) *ᵥ v) (x, a)) := by
  set W := (frameMat (Spectral.localX K))ᵀ * chartLift d
  have hEq : row12CompressedLHS K d G = Wᵀ * Row12TwoCopyOperatorBridge.blockDiag G * W := by
    simp only [row12CompressedLHS, twoCopyLHS, W, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  rw [hEq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, dotProduct_blockDiag]

/-- Squared norm of the four-column lift `W v = (v, D(V) v, X v, X D(V) v)` at `D(t) = t - 5/8`:
`‖W v‖² ≤ 16 ‖v‖²` on every finite field with `q ≡ 1 (mod 4)`. -/
theorem dotProduct_frameLift_le (hq : Fintype.card K % 4 = 1) (v : Spectral.localSet K → ℝ) :
    ∑ x : Spectral.localSet K, ∑ a : Fin 4,
        (((frameMat (Spectral.localX K))ᵀ * chartLift chartShift) *ᵥ v) (x, a) ^ 2 ≤
      16 * (v ⬝ᵥ v) := by
  have hcol : ∀ (a : Fin 4) (x : Spectral.localSet K),
      (((frameMat (Spectral.localX K))ᵀ * chartLift chartShift) *ᵥ v) (x, a) =
        (frameCol K chartShift a *ᵥ v) x := fun a x => by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun y _ => by rw [frameMat_transpose_mul_chartLift_apply hq]
  have hd : Quartet.matOpNormLe (diagF K chartShift) (21 / 8) := by
    refine Quartet.matOpNormLe_diagonal (by norm_num) fun x => ?_
    have hV : |Quartet.vertexV K x| ≤ 2 := abs_torusVertexV_le_two hq (localToUnit x)
    rw [chartShift, abs_le] at *
    constructor <;> linarith [hV.1, hV.2]
  have hX := Quartet.matOpNormLe_localX hq
  have hXd := Quartet.matOpNormLe_mul hX hd
  have hsum : ∀ a : Fin 4, ∑ x : Spectral.localSet K, (frameCol K chartShift a *ᵥ v) x ^ 2 =
      (frameCol K chartShift a *ᵥ v) ⬝ᵥ (frameCol K chartShift a *ᵥ v) := fun a => by
    simp only [dotProduct, sq]
  have h0 : (frameCol K chartShift 0 *ᵥ v) ⬝ᵥ (frameCol K chartShift 0 *ᵥ v) = v ⬝ᵥ v := by
    simp [frameCol]
  have h1 := hd.2 v
  have h2 := hX.2 v
  have h3 := hXd.2 v
  have hvv : 0 ≤ v ⬝ᵥ v := Quartet.dotProduct_self_nonneg v
  calc ∑ x, ∑ a : Fin 4,
        (((frameMat (Spectral.localX K))ᵀ * chartLift chartShift) *ᵥ v) (x, a) ^ 2
      = ∑ a : Fin 4, ∑ x, (frameCol K chartShift a *ᵥ v) x ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => by rw [hcol]
    _ = ∑ a : Fin 4, (frameCol K chartShift a *ᵥ v) ⬝ᵥ (frameCol K chartShift a *ᵥ v) := by
        exact Finset.sum_congr rfl fun a _ => hsum a
    _ ≤ (1 + (21 / 8) ^ 2 + 1 ^ 2 + (1 * (21 / 8)) ^ 2) * (v ⬝ᵥ v) := by
        simp only [Fin.sum_univ_four, frameCol, Matrix.cons_val] at h0 ⊢
        linarith
    _ ≤ 16 * (v ⬝ᵥ v) := by nlinarith

theorem abs_quad_fin4_le {M : Matrix (Fin 4) (Fin 4) ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hM : ∀ a b, |M a b| ≤ δ) (u : Fin 4 → ℝ) :
    |u ⬝ᵥ M *ᵥ u| ≤ 4 * δ * (u ⬝ᵥ u) := by
  have h1 := abs_dotProduct_mulVec_le hM u u
  have hcs : (∑ a : Fin 4, |u a|) ^ 2 ≤ 4 * ∑ a : Fin 4, u a ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4)) (fun _ => (1 : ℝ))
      (fun a => |u a|)
    simpa [sq_abs] using h
  have hdot : ∑ a : Fin 4, u a ^ 2 = u ⬝ᵥ u := by simp [dotProduct, sq]
  rw [← sq] at h1
  rw [hdot] at hcs
  exact h1.trans (by nlinarith)

/-- **Uniform operator perturbation**: if `|G₂(x)_{a,b} - G₁(x)_{a,b}| ≤ δ` everywhere on the
chart, then `|⟨v, (row12Op G₁ - row12Op G₂) v⟩| ≤ 64 δ ‖v‖²` on every finite field with
`q ≡ 1 (mod 4)`. -/
theorem abs_quad_row12Op_sub_le (hq : Fintype.card K % 4 = 1) (b : ℝ)
    {G₁ G₂ : Spectral.localSet K → Matrix (Fin 4) (Fin 4) ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hG : ∀ x a b, |G₂ x a b - G₁ x a b| ≤ δ) (v : Spectral.localSet K → ℝ) :
    |v ⬝ᵥ (row12Op K chartShift b G₁ - row12Op K chartShift b G₂) *ᵥ v| ≤
      64 * δ * (v ⬝ᵥ v) := by
  rw [row12Op_sub_eq, dotProduct_row12CompressedLHS]
  set w : Spectral.localSet K → Fin 4 → ℝ := fun x a =>
    (((frameMat (Spectral.localX K))ᵀ * chartLift chartShift) *ᵥ v) (x, a)
  have hpt : ∀ x, |w x ⬝ᵥ (G₂ x - G₁ x) *ᵥ w x| ≤ 4 * δ * ∑ a : Fin 4, w x a ^ 2 := fun x => by
    have h := abs_quad_fin4_le (M := G₂ x - G₁ x) hδ (fun a b => hG x a b) (w x)
    simpa only [dotProduct, sq] using h
  calc |∑ x, w x ⬝ᵥ (G₂ x - G₁ x) *ᵥ w x|
      ≤ ∑ x, |w x ⬝ᵥ (G₂ x - G₁ x) *ᵥ w x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, 4 * δ * ∑ a : Fin 4, w x a ^ 2 := Finset.sum_le_sum fun x _ => hpt x
    _ = 4 * δ * ∑ x, ∑ a : Fin 4, w x a ^ 2 := by rw [Finset.mul_sum]
    _ ≤ 4 * δ * (16 * (v ⬝ᵥ v)) :=
        mul_le_mul_of_nonneg_left (dotProduct_frameLift_le hq v) (by positivity)
    _ = 64 * δ * (v ⬝ᵥ v) := by ring

/-- Two-sided PSD perturbation from entrywise kernel distance `≤ δ`. -/
theorem row12Op_sub_add_smul_posSemidef (hq : Fintype.card K % 4 = 1) (b : ℝ)
    {G₁ G₂ : Spectral.localSet K → Matrix (Fin 4) (Fin 4) ℝ}
    (h1 : ∀ x, (G₁ x).IsSymm) (h2 : ∀ x, (G₂ x).IsSymm) {δ : ℝ} (hδ : 0 ≤ δ)
    (hG : ∀ x a b, |G₂ x a b - G₁ x a b| ≤ δ) :
    (row12Op K chartShift b G₁ - row12Op K chartShift b G₂ + (64 * δ) • 1).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · rw [isHermitian_iff_isSymm, IsSymm, transpose_add, transpose_sub, transpose_smul,
      transpose_one, (row12Op_isSymm hq chartShift b h1).eq,
      (row12Op_isSymm hq chartShift b h2).eq]
  · intro v
    have h := (abs_le.mp (abs_quad_row12Op_sub_le hq b hδ hG v)).1
    simp only [star_trivial, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    linarith

end ChartOpDecomposition

/-! ## Section 3: Chebyshev-`U` polynomial matrices and Weierstrass approximation -/

section ChebPolyApprox

open Polynomial Polynomial.Chebyshev

/-- A `4 × 4` matrix whose entries are finite linear combinations of `U_{d-1}(t / 2)`. -/
abbrev ChebMat4 := Fin 4 → Fin 4 → List (ℝ × ℕ)

/-- Evaluate a Chebyshev-`U` list `∑ (c, d) ∈ l, c · U_{d-1}(t / 2)` at `t : ℝ`. -/
def evalChebList (l : List (ℝ × ℕ)) (t : ℝ) : ℝ :=
  (l.map fun p => p.1 * (U ℝ ((p.2 - 1 : ℕ) : ℤ)).eval (t / 2)).sum

/-- Evaluate a `4 × 4` Chebyshev-`U` matrix at `t : ℝ`. -/
def evalChebMat4 (G : ChebMat4) (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b => evalChebList (G a b) t

theorem evalChebList_nil (t : ℝ) : evalChebList [] t = 0 := rfl

theorem evalChebList_cons (p : ℝ × ℕ) (l : List (ℝ × ℕ)) (t : ℝ) :
    evalChebList (p :: l) t =
      p.1 * (U ℝ ((p.2 - 1 : ℕ) : ℤ)).eval (t / 2) + evalChebList l t := rfl

theorem evalChebList_append (l₁ l₂ : List (ℝ × ℕ)) (t : ℝ) :
    evalChebList (l₁ ++ l₂) t = evalChebList l₁ t + evalChebList l₂ t := by
  simp [evalChebList]

theorem evalChebMat4_isSymm {G : ChebMat4} (hG : ∀ a b, G a b = G b a) (t : ℝ) :
    (evalChebMat4 G t).IsSymm := by
  ext a b
  simp [evalChebMat4, hG b a]

/-- The monic degree-`n` polynomial realizing `t ↦ U_n(t / 2)`. -/
theorem exists_monic_chebU_half (n : ℕ) :
    ∃ q : ℝ[X], q.Monic ∧ q.natDegree = n ∧ ∀ t : ℝ, q.eval t = (U ℝ (n : ℤ)).eval (t / 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      refine ⟨1, Polynomial.monic_one, Polynomial.natDegree_one, fun t => ?_⟩
      simp
    | 1 =>
      refine ⟨Polynomial.X, Polynomial.monic_X, Polynomial.natDegree_X, fun t => ?_⟩
      simp [U_one]
      ring
    | k + 2 =>
      obtain ⟨q₁, hm₁, hd₁, he₁⟩ := ih (k + 1) (by omega)
      obtain ⟨q₀, _, hd₀, he₀⟩ := ih k (by omega)
      refine ⟨Polynomial.X * q₁ - q₀, ?_, ?_, fun t => ?_⟩
      · have hXq₁ : (Polynomial.X * q₁).Monic := Polynomial.monic_X.mul hm₁
        have hdXq₁ : (Polynomial.X * q₁).natDegree = k + 2 := by
          rw [Polynomial.natDegree_X_mul hm₁.ne_zero, hd₁]
        exact hXq₁.sub_of_left (Polynomial.degree_lt_degree (by omega))
      · have hdXq₁ : (Polynomial.X * q₁).natDegree = k + 2 := by
          rw [Polynomial.natDegree_X_mul hm₁.ne_zero, hd₁]
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega), hdXq₁]
      · have hU := U_add_two ℝ (k : ℤ)
        have hcast : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
        have hcast1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
        rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, he₁, he₀, hcast, hU]
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
          Polynomial.eval_X, hcast1]
        ring

/-- Every real polynomial has an exact finite expansion in the basis `{U_{d-1}(t / 2) : d ≥ 1}`. -/
theorem exists_chebList_eq_poly (p : ℝ[X]) :
    ∃ l : List (ℝ × ℕ), (∀ e ∈ l, 1 ≤ e.2) ∧ ∀ t : ℝ, evalChebList l t = p.eval t := by
  suffices ∀ n : ℕ, ∀ p : ℝ[X], p.natDegree ≤ n →
      ∃ l : List (ℝ × ℕ), (∀ e ∈ l, 1 ≤ e.2) ∧ ∀ t : ℝ, evalChebList l t = p.eval t from
    this p.natDegree p le_rfl
  intro n
  induction n with
  | zero =>
    intro p hp
    refine ⟨[(p.coeff 0, 1)], fun e he => by rcases List.mem_singleton.mp he with rfl; exact le_rfl,
      fun t => ?_⟩
    rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hp)]
    simp [evalChebList]
  | succ n ih =>
    intro p hp
    by_cases hdeg : p.natDegree ≤ n
    · exact ih p hdeg
    have heq : p.natDegree = n + 1 := by omega
    obtain ⟨q, hmq, hdq, heq_eval⟩ := exists_monic_chebU_half (n + 1)
    set c := p.leadingCoeff
    set r := p - Polynomial.C c * q
    have hlt : r.natDegree ≤ n := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro m hm
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      by_cases hmn : m = n + 1
      · subst hmn
        have hp_lc : p.coeff (n + 1) = c := by rw [← heq]; rfl
        have hq_lc : q.coeff (n + 1) = 1 := by rw [← hdq]; exact hmq.leadingCoeff
        rw [hp_lc, hq_lc, mul_one, sub_self]
      · have hgt : n + 1 < m := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, sub_zero]
    obtain ⟨l, hl1, hleval⟩ := ih r hlt
    refine ⟨(c, n + 2) :: l, fun e he => ?_, fun t => ?_⟩
    · rcases List.mem_cons.mp he with rfl | he'
      · omega
      · exact hl1 e he'
    · rw [evalChebList_cons, hleval t, show n + 2 - 1 = n + 1 by omega, ← heq_eval t]
      simp only [r, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
      ring

/-- **Uniform Chebyshev-`U` approximation of `row12G` on `[-2, 2]`**: for every `δ > 0`, there is
a symmetric `G : ChebMat4` within `δ` of `row12G` entrywise on `[-2, 2]`. -/
theorem exists_chebMat4_approx {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : ChebMat4, (∀ a b, G a b = G b a) ∧
      ∀ t ∈ Set.Icc (-2 : ℝ) 2, ∀ a b : Fin 4, |evalChebMat4 G t a b - row12G t a b| ≤ δ := by
  have hpoly : ∀ a b : Fin 4, ∃ p : ℝ[X],
      ∀ t ∈ Set.Icc (-2 : ℝ) 2, |p.eval t - row12G t a b| < δ := fun a b =>
    exists_polynomial_near_of_continuousOn (-2) 2 (fun t => row12G t a b)
      (continuous_row12G.matrix_elem a b).continuousOn δ hδ
  choose p hp using hpoly
  let q : Fin 4 → Fin 4 → ℝ[X] := fun a b => (1 / 2 : ℝ) • (p a b + p b a)
  have hq_symm : ∀ a b, q a b = q b a := fun a b => by simp only [q, add_comm]
  have hq_approx : ∀ a b, ∀ t ∈ Set.Icc (-2 : ℝ) 2, |(q a b).eval t - row12G t a b| ≤ δ := by
    intro a b t ht
    have hsym : row12G t b a = row12G t a b := by
      rw [← Matrix.transpose_apply (row12G t) a b, (row12G_isSymm t).eq]
    have h1 := hp a b t ht
    have h2 := hp b a t ht
    rw [hsym] at h2
    have he : (q a b).eval t - row12G t a b =
        (1 / 2 : ℝ) * ((p a b).eval t - row12G t a b) +
          (1 / 2 : ℝ) * ((p b a).eval t - row12G t a b) := by
      simp only [q, Polynomial.eval_smul, Polynomial.eval_add, smul_eq_mul]
      ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  choose l _ hl using fun a b => exists_chebList_eq_poly (q a b)
  let G : ChebMat4 := fun a b => if a ≤ b then l a b else l b a
  refine ⟨G, fun a b => ?_, fun t ht a b => ?_⟩
  · dsimp only [G]
    by_cases hab : a ≤ b
    · by_cases hba : b ≤ a
      · have h : a = b := le_antisymm hab hba
        subst h; rfl
      · simp [hab, hba]
    · have hba : b ≤ a := le_of_not_ge hab
      simp [hab, hba]
  · simp only [evalChebMat4, Matrix.of_apply, G]
    split_ifs with hab
    · rw [hl a b t]
      exact hq_approx a b t ht
    · rw [hl b a t, hq_symm b a]
      exact hq_approx a b t ht

/-- **One-sided upper Chebyshev-`U` approximation**: for every `δ > 0`, there is a symmetric
`G : ChebMat4` with `row12G(t) ⪯ evalChebMat4 G t` on `[-2, 2]` and entrywise gap at most `5 δ`. -/
theorem exists_chebMat4_upper_approx {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : ChebMat4, (∀ a b, G a b = G b a) ∧
      (∀ t ∈ Set.Icc (-2 : ℝ) 2, (evalChebMat4 G t - row12G t).PosSemidef) ∧
      (∀ t ∈ Set.Icc (-2 : ℝ) 2, ∀ a b : Fin 4,
        |evalChebMat4 G t a b - row12G t a b| ≤ 5 * δ) := by
  obtain ⟨G₀, hsym, happ⟩ := exists_chebMat4_approx hδ
  let G : ChebMat4 := fun a b => if a = b then (4 * δ, 1) :: G₀ a b else G₀ a b
  have hG_eval : ∀ t, evalChebMat4 G t = evalChebMat4 G₀ t + (4 * δ) • 1 := fun t => by
    ext a b
    simp only [evalChebMat4, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, G]
    split_ifs with h
    · rw [evalChebList_cons]
      simp [add_comm]
    · simp
  refine ⟨G, fun a b => ?_, fun t ht => ?_, fun t ht a b => ?_⟩
  · dsimp only [G]
    by_cases h : a = b
    · subst h; rfl
    · simp [h, Ne.symm h, hsym a b]
  · rw [hG_eval t]
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · rw [isHermitian_iff_isSymm, IsSymm, transpose_sub, transpose_add, transpose_smul,
        transpose_one, (evalChebMat4_isSymm hsym t).eq, (row12G_isSymm t).eq]
    · intro u
      have hq := (abs_le.mp (abs_quad_fin4_le (M := evalChebMat4 G₀ t - row12G t)
        hδ.le (happ t ht) u)).1
      have he : evalChebMat4 G₀ t + (4 * δ) • 1 - row12G t =
          (evalChebMat4 G₀ t - row12G t) + (4 * δ) • 1 := by abel
      rw [he]
      simp only [star_trivial, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      linarith
  · rw [hG_eval t]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have h1 := happ t ht a b
    split_ifs
    · have he : evalChebMat4 G₀ t a b + 4 * δ * 1 - row12G t a b =
          (evalChebMat4 G₀ t a b - row12G t a b) + 4 * δ := by ring
      rw [he]
      exact (abs_add_le _ _).trans (by rw [abs_of_pos (mul_pos (by norm_num) hδ)]; linarith)
    · simp only [mul_zero, add_zero]
      linarith

end ChebPolyApprox

/-! ## Section 4: `PolyWord` realization and field-uniform open-path lift of Row 12 -/

section Row12PolyWordLift

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The polynomial chart operator for Row 12 with a `4 × 4` Chebyshev-`U` kernel `G`. -/
def row12PolyOp (K : Type) [Field K] [Fintype K] [DecidableEq K] (b : ℝ) (G : ChebMat4) :
    ChartMat K :=
  row12Op K chartShift b (fun x => evalChebMat4 G (Quartet.vertexV K x))

theorem row12PolyOp_isSymm (hq : Fintype.card K % 4 = 1) (b : ℝ) {G : ChebMat4}
    (hG : ∀ a b, G a b = G b a) : (row12PolyOp K b G).IsSymm :=
  row12Op_isSymm hq chartShift b fun x => evalChebMat4_isSymm hG (Quartet.vertexV K x)

theorem row12PolyOp_isHermitian (hq : Fintype.card K % 4 = 1) (b : ℝ) {G : ChebMat4}
    (hG : ∀ a b, G a b = G b a) : (row12PolyOp K b G).IsHermitian :=
  isHermitian_iff_isSymm.mpr (row12PolyOp_isSymm hq b hG)

/-- One-sided PSD comparison: if `row12G(t) ⪯ evalChebMat4 G t` on `[-2, 2]`, then
`row12PolyOp K b G ⪯ chartCompressed chartShift b` on every finite field with `q ≡ 1 (mod 4)`. -/
theorem chartCompressed_sub_row12PolyOp_posSemidef (hq : Fintype.card K % 4 = 1) (b : ℝ)
    {G : ChebMat4}
    (hdom : ∀ t ∈ Set.Icc (-2 : ℝ) 2, (evalChebMat4 G t - row12G t).PosSemidef) :
    (chartCompressed (K := K) chartShift b - row12PolyOp K b G).PosSemidef := by
  rw [chartCompressed_eq_row12Op, row12PolyOp]
  refine row12Op_sub_posSemidef chartShift b fun x => ?_
  have hV : Quartet.vertexV K x ∈ Set.Icc (-2 : ℝ) 2 :=
    abs_le.mp (abs_torusVertexV_le_two hq (localToUnit x))
  exact hdom _ hV

/-- Formal scalar multiple of a `PolyWord`. -/
def polyWordSmul (r : ℝ) (w : PolyWord) : PolyWord := .mul (.const r) w

/-- Formal difference of two `PolyWord`s. -/
def polyWordSub (u v : PolyWord) : PolyWord := .add u (polyWordSmul (-1) v)

/-- Formal sum of a list of `PolyWord`s. -/
def polyWordSum : List PolyWord → PolyWord
  | [] => .const 0
  | w :: l => .add w (polyWordSum l)

theorem chartWordMat_polyWordSmul (β₀ β₁ r : ℝ) (w : PolyWord) :
    chartWordMat K β₀ β₁ (polyWordSmul r w).toChartWord =
      r • chartWordMat K β₀ β₁ w.toChartWord := by
  simp [polyWordSmul, PolyWord.toChartWord, Algebra.algebraMap_eq_smul_one]

theorem chartWordMat_polyWordSub (β₀ β₁ : ℝ) (u v : PolyWord) :
    chartWordMat K β₀ β₁ (polyWordSub u v).toChartWord =
      chartWordMat K β₀ β₁ u.toChartWord - chartWordMat K β₀ β₁ v.toChartWord := by
  simp [polyWordSub, PolyWord.toChartWord, chartWordMat_polyWordSmul, sub_eq_add_neg]

theorem chartWordMat_polyWordSum (β₀ β₁ : ℝ) (l : List PolyWord) :
    chartWordMat K β₀ β₁ (polyWordSum l).toChartWord =
      (l.map fun w => chartWordMat K β₀ β₁ w.toChartWord).sum := by
  induction l with
  | nil => simp [polyWordSum, PolyWord.toChartWord]
  | cons w l ih => simp [polyWordSum, PolyWord.toChartWord, ih]

theorem chartWordMat_chebComboWord_eq_diag (β₀ β₁ : ℝ) (l : List (ℝ × ℕ)) :
    chartWordMat K β₀ β₁ (chebComboWord l).toChartWord =
      Matrix.diagonal (fun x => evalChebList l (Quartet.vertexV K x)) := by
  rw [chartWordMat_chebComboWord]
  induction l with
  | nil => simp [evalChebList]
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, chartCheb, diagF,
      evalChebList_cons, smul_eq_mul]
    split_ifs <;> ring

/-- Formal word for `D(V) = V - 5 / 8`. -/
def shiftVWord : PolyWord := .add vWord (.const (-(5 / 8)))

theorem chartWordMat_shiftVWord (β₀ β₁ : ℝ) :
    chartWordMat K β₀ β₁ shiftVWord.toChartWord = diagF K chartShift := by
  rw [shiftVWord, PolyWord.toChartWord, map_add, chartWordMat_vWord, PolyWord.toChartWord,
    AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  ext x y
  simp only [Matrix.add_apply, Quartet.opV, diagF, chartShift, Matrix.diagonal_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Formal words for the two lift columns `(1, D(V))`. -/
def liftColWord : Fin 2 → PolyWord := ![.const 1, shiftVWord]

/-- Formal words for the four frame columns `(1, D(V), X, X D(V))`. -/
def frameColWord : Fin 4 → PolyWord := ![.const 1, shiftVWord, .edge, .mul .edge shiftVWord]

/-- Formal words for the four transposed frame columns `(1, D(V), X, D(V) X)`. -/
def frameColTWord : Fin 4 → PolyWord := ![.const 1, shiftVWord, .edge, .mul shiftVWord .edge]

theorem chartWordMat_liftColWord (β₀ β₁ : ℝ) (i : Fin 2) :
    chartWordMat K β₀ β₁ (liftColWord i).toChartWord = liftCol K chartShift i := by
  fin_cases i
  · simp [liftColWord, liftCol, PolyWord.toChartWord]
  · simp [liftColWord, liftCol, chartWordMat_shiftVWord]

theorem chartWordMat_frameColWord (β₀ β₁ : ℝ) (a : Fin 4) :
    chartWordMat K β₀ β₁ (frameColWord a).toChartWord = frameCol K chartShift a := by
  fin_cases a
  · simp [frameColWord, frameCol, PolyWord.toChartWord]
  · simp [frameColWord, frameCol, chartWordMat_shiftVWord]
  · simp [frameColWord, frameCol, PolyWord.toChartWord]
  · simp [frameColWord, frameCol, PolyWord.toChartWord, chartWordMat_shiftVWord]

theorem chartWordMat_frameColTWord (β₀ β₁ : ℝ) (a : Fin 4) :
    chartWordMat K β₀ β₁ (frameColTWord a).toChartWord = frameColT K chartShift a := by
  fin_cases a
  · simp [frameColTWord, frameColT, PolyWord.toChartWord]
  · simp [frameColTWord, frameColT, chartWordMat_shiftVWord]
  · simp [frameColTWord, frameColT, PolyWord.toChartWord]
  · simp [frameColTWord, frameColT, PolyWord.toChartWord, chartWordMat_shiftVWord]

/-- Formal word for `A_+ = z' I - B_b - λ' X`. -/
def aplusWord : PolyWord :=
  polyWordSub (polyWordSub (.const fiveCertZ) .marked₀) (polyWordSmul fiveCertLam .edge)

/-- Formal word for `A_- = I + X²`. -/
def aminusWord : PolyWord := .add (.const 1) (.mul .edge .edge)

theorem chartWordMat_aplusWord (b β₁ : ℝ) :
    chartWordMat K b β₁ aplusWord.toChartWord = chartAplus K b := by
  simp [aplusWord, chartAplus, chartWordMat_polyWordSub, chartWordMat_polyWordSmul,
    PolyWord.toChartWord, Algebra.algebraMap_eq_smul_one]

theorem chartWordMat_aminusWord (b β₁ : ℝ) :
    chartWordMat K b β₁ aminusWord.toChartWord = chartAminus K := by
  simp [aminusWord, chartAminus, PolyWord.toChartWord]

/-- Formal word for the compressed RHS of Row 12. -/
def row12RHSWord : PolyWord :=
  polyWordSum ((List.finRange 2).flatMap fun i => (List.finRange 2).map fun j =>
    .add (polyWordSmul (fiveCertP i j) (.mul (.mul (liftColWord i) aplusWord) (liftColWord j)))
      (polyWordSmul (fiveCertN i j) (.mul (.mul (liftColWord i) aminusWord) (liftColWord j))))

/-- Formal word for the compressed LHS of Row 12 with kernel `G : ChebMat4`. -/
def row12LHSWord (G : ChebMat4) : PolyWord :=
  polyWordSum ((List.finRange 4).flatMap fun a => (List.finRange 4).map fun b =>
    .mul (.mul (frameColTWord a) (chebComboWord (G a b))) (frameColWord b))

/-- Exact `PolyWord` of `row12PolyOp K b G`. -/
def row12PolyWord (G : ChebMat4) : PolyWord :=
  polyWordSub row12RHSWord (row12LHSWord G)

/-- Exact `PolyWord` of `M I - row12PolyOp K b G`. -/
def row12ShiftWord (M : ℝ) (G : ChebMat4) : PolyWord :=
  polyWordSub (.const M) (row12PolyWord G)

/-- Exact `PolyWord` of `(M I - row12PolyOp K b G)^k`. -/
def row12ShiftPowWord (M : ℝ) (G : ChebMat4) (k : ℕ) : PolyWord :=
  wordPow (row12ShiftWord M G) k

private theorem list_sum_flatMap {α β : Type*} [AddCommMonoid β] (l : List α) (f : α → List β) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

private theorem list_sum_flatMap_finRange {α : Type*} [AddCommMonoid α] (n : ℕ)
    (f : Fin n → Fin n → α) :
    (((List.finRange n).flatMap fun i => (List.finRange n).map fun j => f i j)).sum =
      ∑ i : Fin n, ∑ j : Fin n, f i j := by
  rw [list_sum_flatMap]
  simp only [Fin.sum_univ_def]

theorem chartWordMat_row12RHSWord (b β₁ : ℝ) :
    chartWordMat K b β₁ row12RHSWord.toChartWord = row12CompressedRHS K chartShift b := by
  rw [row12RHSWord, chartWordMat_polyWordSum, List.map_flatMap]
  simp only [List.map_map, Function.comp_def, PolyWord.toChartWord, map_add, map_mul,
    chartWordMat_polyWordSmul, chartWordMat_liftColWord, chartWordMat_aplusWord,
    chartWordMat_aminusWord]
  rw [list_sum_flatMap_finRange, row12CompressedRHS_eq]

theorem chartWordMat_row12LHSWord (hq : Fintype.card K % 4 = 1) (b β₁ : ℝ) (G : ChebMat4) :
    chartWordMat K b β₁ (row12LHSWord G).toChartWord =
      row12CompressedLHS K chartShift (fun x => evalChebMat4 G (Quartet.vertexV K x)) := by
  rw [row12LHSWord, chartWordMat_polyWordSum, List.map_flatMap]
  simp only [List.map_map, Function.comp_def, PolyWord.toChartWord, map_mul,
    chartWordMat_frameColTWord, chartWordMat_frameColWord, chartWordMat_chebComboWord_eq_diag]
  rw [list_sum_flatMap_finRange, row12CompressedLHS_eq hq]
  simp only [evalChebMat4, Matrix.of_apply]

/-- **Exact `PolyWord` realization of `row12PolyOp K b G`** on every finite field with
`q ≡ 1 (mod 4)`. -/
theorem chartWordMat_row12PolyWord (hq : Fintype.card K % 4 = 1) (b β₁ : ℝ) (G : ChebMat4) :
    chartWordMat K b β₁ (row12PolyWord G).toChartWord = row12PolyOp K b G := by
  rw [row12PolyWord, chartWordMat_polyWordSub, chartWordMat_row12RHSWord,
    chartWordMat_row12LHSWord hq, row12PolyOp, row12Op]

/-- Exact `PolyWord` realization of `(M I - row12PolyOp K b G)^k`. -/
theorem chartWordMat_row12ShiftPowWord (hq : Fintype.card K % 4 = 1) (b β₁ M : ℝ)
    (G : ChebMat4) (k : ℕ) :
    chartWordMat K b β₁ (row12ShiftPowWord M G k).toChartWord =
      (M • (1 : ChartMat K) - row12PolyOp K b G) ^ k := by
  rw [row12ShiftPowWord, toChartWord_wordPow, map_pow, row12ShiftWord, chartWordMat_polyWordSub,
    PolyWord.toChartWord, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
    chartWordMat_row12PolyWord hq]

/-- Per-factor norm constant `c ≥ 1` of `M I - row12PolyOp K b G`, independent of `K`. -/
def row12ShiftConst (b M : ℝ) (G : ChebMat4) : ℝ :=
  1 + (row12ShiftWord M G).opNorm b b + (row12ShiftWord M G).liftNorm b b

/-- Exponential remainder budget of `(M I - row12PolyOp K b G)^k`, independent of `K`. -/
def row12PowRem (b M : ℝ) (G : ChebMat4) (k : ℕ) : ℝ :=
  (1 / 2 + k * (row12ShiftWord M G).rem b b) * row12ShiftConst b M G ^ k

/-- Exponential lift-norm budget of `(M I - row12PolyOp K b G)^k`, independent of `K`. -/
def row12PowNorm (b M : ℝ) (G : ChebMat4) (k : ℕ) : ℝ :=
  row12ShiftConst b M G ^ k

/-- Exponential `l¹`-weight budget of `(M I - row12PolyOp K b G)^k`, independent of `K`. -/
def row12PowWeight (b M : ℝ) (G : ChebMat4) (k : ℕ) : ℝ :=
  (row12ShiftWord M G).weight b b ^ k

/-- Linear path complexity budget of `(M I - row12PolyOp K b G)^k`, independent of `K` and `M`. -/
def row12PowCplx (G : ChebMat4) (k : ℕ) : ℕ :=
  1 + k * (row12ShiftWord 0 G).cplx

theorem cplx_row12ShiftWord (M : ℝ) (G : ChebMat4) :
    (row12ShiftWord M G).cplx = (row12ShiftWord 0 G).cplx := by
  simp [row12ShiftWord, polyWordSub, polyWordSmul, PolyWord.cplx]

theorem one_le_row12ShiftConst (b M : ℝ) (G : ChebMat4) : 1 ≤ row12ShiftConst b M G := by
  have := opNorm_nonneg b b (row12ShiftWord M G)
  have := liftNorm_nonneg b b (row12ShiftWord M G)
  unfold row12ShiftConst
  linarith

/-- **Field-uniform open-path lift of Row 12's shifted operator powers**: on every finite field
with `q ≡ 1 (mod 4)`, `(M I - row12PolyOp K b G)^k` lifts to an `OpenCombo` with exponential
remainder `row12PowRem`, lift norm `row12PowNorm`, weight `row12PowWeight` and linear complexity
`row12PowCplx`, none depending on `K`. -/
theorem exists_row12_shift_pow_lift (b M : ℝ) (G : ChebMat4) (hq : Fintype.card K % 4 = 1)
    (k : ℕ) :
    ∃ L : OpenCombo,
      LocalOpenLift hq ((M • (1 : ChartMat K) - row12PolyOp K b G) ^ k) L
          (row12PowRem b M G k) (row12PowNorm b M G k) ∧
        ComboBound (fun _ => True) L (row12PowWeight b M G k) (row12PowCplx G k) ∧
        Quartet.matOpNormLe ((M • (1 : ChartMat K) - row12PolyOp K b G) ^ k)
          (row12PowNorm b M G k) := by
  obtain ⟨L, hL, hB, hn⟩ := PolyWord.exists_localOpenLift b b hq (row12ShiftPowWord M G k)
  rw [chartWordMat_row12ShiftPowWord hq] at hL hn
  have hc1 := one_le_row12ShiftConst b M G
  have hn1 : (row12ShiftWord M G).opNorm b b ≤ row12ShiftConst b M G := by
    have := liftNorm_nonneg b b (row12ShiftWord M G)
    unfold row12ShiftConst; linarith
  have ha1 : (row12ShiftWord M G).liftNorm b b ≤ row12ShiftConst b M G := by
    have := opNorm_nonneg b b (row12ShiftWord M G)
    unfold row12ShiftConst; linarith
  have hnk : (row12ShiftPowWord M G k).opNorm b b ≤ row12PowNorm b M G k := by
    rw [row12ShiftPowWord, opNorm_wordPow, row12PowNorm]
    exact pow_le_pow_left₀ (opNorm_nonneg b b _) hn1 k
  have hak : (row12ShiftPowWord M G k).liftNorm b b ≤ row12PowNorm b M G k := by
    rw [row12ShiftPowWord, liftNorm_wordPow, row12PowNorm]
    exact pow_le_pow_left₀ (liftNorm_nonneg b b _) ha1 k
  refine ⟨L, hL.mono (rem_wordPow_le b b _ hc1 hn1 ha1 k) hak, ?_, matOpNormLe_mono hn hnk⟩
  rw [row12ShiftPowWord, weight_wordPow, cplx_wordPow, cplx_row12ShiftWord] at hB
  exact hB

/-- Prime-field specialization of `exists_row12_shift_pow_lift`. -/
theorem exists_row12_shift_pow_lift_zmod (b M : ℝ) (G : ChebMat4) (p : ℕ) [Fact p.Prime]
    (hp : p % 4 = 1) (k : ℕ) :
    ∃ L : OpenCombo,
      LocalOpenLift (Row5SineDiagonalization.card_zmod_mod_four p hp)
          ((M • (1 : ChartMat (ZMod p)) - row12PolyOp (ZMod p) b G) ^ k) L
          (row12PowRem b M G k) (row12PowNorm b M G k) ∧
        ComboBound (fun _ => True) L (row12PowWeight b M G k) (row12PowCplx G k) := by
  obtain ⟨L, hL, hB, -⟩ :=
    exists_row12_shift_pow_lift (K := ZMod p) b M G
      (Row5SineDiagonalization.card_zmod_mod_four p hp) k
  exact ⟨L, hL, hB⟩

end Row12PolyWordLift

/-! ## Section 5: from prime-uniform open-path moments to Row 12 (`< 5 / 8`) -/

section Row12OpenComboMoments

/-- Prime-uniform even shifted-moment bound for the polynomial operator `row12PolyOp` at shift
`M` and edge `e`. -/
def PrimeUniformRow12PolyShiftedMoments (b M e : ℝ) (G : ChebMat4) : Prop :=
  ∀ K : ℝ, 0 < K → ∃ C : ℝ, ∃ N : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], N ≤ p → p % 4 = 1 →
      let m := llExp K (p : ℝ)
      normTrace ((M • (1 : ChartMat (ZMod p)) - row12PolyOp (ZMod p) b G) ^ (2 * m)) ≤
        e ^ (2 * m) + C ^ (2 * m) / Real.sqrt (p : ℝ)

/-- Prime-uniform, clique-independent open-path moment hypothesis for Row 12, matching
`Row10AndRow7OpenWordBridge.OpenComboShiftMoments`: at `k = 2 ⌈K log log p⌉₊`, some lift of
`(M I - row12PolyOp)^k` within `row12PowRem` and `row12PowNorm` satisfies
`torusFactor p · ∑ c_w τ_T(w) ≤ e^k + C^k / √p`. -/
def Row12OpenComboShiftMoments (b M e : ℝ) (G : ChebMat4) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ K : ℝ, 0 < K → ∃ N : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], N ≤ p → ∀ hp : p % 4 = 1,
      let k := 2 * llExp K (p : ℝ)
      ∃ L : OpenCombo,
        LocalOpenLift (Row5SineDiagonalization.card_zmod_mod_four p hp)
            ((M • (1 : ChartMat (ZMod p)) - row12PolyOp (ZMod p) b G) ^ k) L
            (row12PowRem b M G k) (row12PowNorm b M G k) ∧
          torusFactor p * evalLin (openPathNormTrace (ZMod p)
              (Row5SineDiagonalization.card_zmod_mod_four p hp)) L ≤
            e ^ k + C ^ k / Real.sqrt (p : ℝ)

/-- The exponential base absorbing the lifting remainder `6 row12PowRem / (p - 1)` into `D^k/√p`. -/
def row12RemBase (b M : ℝ) (G : ChebMat4) : ℝ :=
  2 * (1 + (row12ShiftWord M G).rem b b) * row12ShiftConst b M G

theorem row12RemBase_nonneg (b M : ℝ) (G : ChebMat4) : 0 ≤ row12RemBase b M G := by
  have := rem_nonneg b b (row12ShiftWord M G)
  have := one_le_row12ShiftConst b M G
  unfold row12RemBase
  positivity

theorem six_mul_row12PowRem_div_le (b M : ℝ) (G : ChebMat4) {p : ℕ} (hp : 40 ≤ p) {k : ℕ}
    (hk : k ≠ 0) :
    6 * (row12PowRem b M G k / ((p : ℝ) - 1)) ≤ row12RemBase b M G ^ k / Real.sqrt (p : ℝ) := by
  set R := (row12ShiftWord M G).rem b b
  set c := row12ShiftConst b M G
  have hR : 0 ≤ R := rem_nonneg b b _
  have hc : 1 ≤ c := one_le_row12ShiftConst b M G
  have hp' : (40 : ℝ) ≤ p := by exact_mod_cast hp
  have hsp : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hk2 : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self.le
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hRk : 1 / 2 + k * R ≤ (1 + R) ^ k * 2 ^ k := by
    have h1 : 1 / 2 + k * R ≤ (1 + R) * 2 ^ k := by nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) hk) (by positivity))
  have hrem : row12PowRem b M G k ≤ row12RemBase b M G ^ k := by
    have hck : 0 ≤ c ^ k := by positivity
    calc row12PowRem b M G k = (1 / 2 + k * R) * c ^ k := rfl
      _ ≤ (1 + R) ^ k * 2 ^ k * c ^ k := mul_le_mul_of_nonneg_right hRk hck
      _ = row12RemBase b M G ^ k := by unfold row12RemBase; rw [mul_pow, mul_pow]; ring
  have h6 : 6 / ((p : ℝ) - 1) ≤ 1 / Real.sqrt (p : ℝ) := by
    rw [div_le_div_iff₀ hp1 hsp]
    linarith [six_mul_sqrt_le_sub_one hp]
  have hrem0 : 0 ≤ row12PowRem b M G k := by unfold row12PowRem; positivity
  calc 6 * (row12PowRem b M G k / ((p : ℝ) - 1))
      = row12PowRem b M G k * (6 / ((p : ℝ) - 1)) := by ring
    _ ≤ row12RemBase b M G ^ k * (1 / Real.sqrt (p : ℝ)) :=
        mul_le_mul hrem h6 (by positivity) (pow_nonneg (row12RemBase_nonneg b M G) _)
    _ = row12RemBase b M G ^ k / Real.sqrt (p : ℝ) := by ring

/-- **Open-path traces of the lifted powers give the prime-uniform polynomial shifted moments**,
absorbing `6 R_k / (p - 1)` into `D^k / √p`. -/
theorem row12PolyShiftedMoments_of_openCombo {b M e : ℝ} {G : ChebMat4}
    (h : Row12OpenComboShiftMoments b M e G) :
    PrimeUniformRow12PolyShiftedMoments b M e G := by
  obtain ⟨C, hC, h⟩ := h
  have hD := row12RemBase_nonneg b M G
  intro K hK
  obtain ⟨N, hN⟩ := h K hK
  refine ⟨C + row12RemBase b M G, max N 40, fun p _ hNp hp4 => ?_⟩
  have hp40 : 40 ≤ p := le_of_max_le_right hNp
  set m := llExp K (p : ℝ)
  set k := 2 * m
  obtain ⟨L, hL, htr⟩ := hN p (le_of_max_le_left hNp) hp4
  have hm_pos : 0 < m :=
    Nat.ceil_pos.mpr (mul_pos hK (Real.log_pos (one_lt_log_of_forty_le hp40)))
  have hk0 : k ≠ 0 := by omega
  have hdiff := abs_le.mp (abs_normTrace_sub_evalLin_le hp4 hL)
  have hfac := torusFactor_le_six hp4 (by omega : 13 ≤ p)
  have hrem := six_mul_row12PowRem_div_le b M G hp40 hk0
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (40 : ℝ) ≤ p := by exact_mod_cast hp40
    linarith
  have hfR := mul_le_mul_of_nonneg_right hfac (div_nonneg hL.1.nonneg hp1.le)
  have hpow := pow_add_pow_le hC.le hD hk0
  have hsum : C ^ k / Real.sqrt (p : ℝ) + row12RemBase b M G ^ k / Real.sqrt (p : ℝ) ≤
      (C + row12RemBase b M G) ^ k / Real.sqrt (p : ℝ) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right hpow (Real.sqrt_nonneg _)
  linarith [hdiff.2]

/-- General operator lower bound from polynomial shifted moments at `(M, e)` and a PSD gap `δ`:
if `chartCompressed + δ I ⪰ row12PolyOp` and `0 ≤ e < M + ε - δ`, then eventually
`chartOperatorForm chartShift b (seq.S k) ≥ -2 ε`. -/
private theorem eventually_chartOperatorForm_ge_of_polyOp (b M e δ : ℝ) {G : ChebMat4}
    (hGsym : ∀ a b, G a b = G b a) (hM : 0 ≤ M) (he : 0 ≤ e)
    (hgap : ∀ (p : ℕ) [Fact p.Prime] (_hp : p % 4 = 1),
      (chartCompressed (K := ZMod p) chartShift b - row12PolyOp (ZMod p) b G + δ • 1).PosSemidef)
    (hmom : PrimeUniformRow12PolyShiftedMoments b M e G)
    (seq : PrimeCliqueSeq) (hp_top : Tendsto seq.p atTop atTop)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 (5 / 8)))
    {ε : ℝ} (hε : 0 < ε) (hδlt : δ < ε) (helt : e < M + (ε - δ)) :
    ∀ᶠ k in atTop,
      have : Fact (seq.p k).Prime := seq.prime k
      chartOperatorForm chartShift b (seq.S k) ≥ -(2 * ε) := by
  obtain ⟨CF, hCF, hF⟩ :=
    CliqueFrameSecondMoment.tau_cliqueFrame_sq_le_unconditional (1 / 2) (by norm_num)
  have : ∀ k, Fact (seq.p k).Prime := seq.prime
  set ε₁ := ε - δ with hε₁def
  have hε₁ : 0 < ε₁ := by linarith
  have hMε : 0 < M + ε₁ := by linarith
  have hr0 : 0 ≤ e / (M + ε₁) := div_nonneg he hMε.le
  have hr1 : e / (M + ε₁) < 1 := (div_lt_one hMε).mpr helt
  obtain ⟨K, hK, hdecay⟩ := exists_llExp_decay hr0 hr1
  obtain ⟨C, N, hC⟩ := hmom K hK
  set η' := ε ^ 2 / (CF * (M + ε₁) ^ 2) with hη'
  have hη'0 : 0 < η' := by positivity
  have hpR : Tendsto (fun k => (seq.p k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hp_top
  have hdk := hpR.eventually (hdecay (C / (M + ε₁)) η' hη'0)
  have hN := hp_top.eventually (eventually_ge_atTop N)
  have hsix : ∀ᶠ k in atTop, 6 ≤ (seq.S k).card :=
    seq.card_tendsto.eventually (eventually_ge_atTop 6)
  have hhalf : ∀ᶠ k in atTop, (1 / 2 : ℝ) < ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ) :=
    hratio.eventually (lt_mem_nhds (by norm_num))
  filter_upwards [hN, hdk, hsix, hhalf] with k hNk hdk hk6 hkh
  obtain ⟨hm1, hdec⟩ := hdk
  have hq : Fintype.card (ZMod (seq.p k)) % 4 = 1 := by
    rw [ZMod.card]; exact seq.mod_four k
  set m := llExp K (seq.p k : ℝ)
  have hCk := hC (seq.p k) hNk (seq.mod_four k)
  obtain ⟨j, hj⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have h2m : 2 * m = 2 * j + 2 := by omega
  obtain ⟨E, hEs, hEpos, hEle⟩ :=
    exists_tail_majorant (row12PolyOp_isHermitian hq b hGsym) hM hε₁.le j
  rw [← h2m] at hEle
  have hEpos' : (chartCompressed (K := ZMod (seq.p k)) chartShift b + ε • 1 + E).PosSemidef := by
    have hsplit : chartCompressed (K := ZMod (seq.p k)) chartShift b + ε • 1 + E =
        (chartCompressed (K := ZMod (seq.p k)) chartShift b -
          row12PolyOp (ZMod (seq.p k)) b G + δ • 1) +
        (row12PolyOp (ZMod (seq.p k)) b G + ε₁ • 1 + E) := by
      rw [hε₁def, sub_smul]
      abel
    rw [hsplit]
    exact (hgap (seq.p k) (seq.mod_four k)).add hEpos
  have hE0 := normTrace_mul_self_nonneg hEs
  have hpow : 0 < (M + ε₁) ^ (2 * m) := pow_pos hMε _
  have hsqrtp : 0 < Real.sqrt (seq.p k : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (seq.prime k).out.pos)
  have hEtau : normTrace (E * E) ≤ (M + ε₁) ^ 2 * ((e / (M + ε₁)) ^ (2 * m) +
      (C / (M + ε₁)) ^ (2 * m) / Real.sqrt (seq.p k : ℝ)) := by
    calc normTrace (E * E)
        ≤ (M + ε₁) ^ 2 *
            normTrace ((M • 1 - row12PolyOp (ZMod (seq.p k)) b G) ^ (2 * m)) /
            (M + ε₁) ^ (2 * m) := (le_div_iff₀ hpow).mpr hEle
      _ ≤ (M + ε₁) ^ 2 * (e ^ (2 * m) + C ^ (2 * m) / Real.sqrt (seq.p k : ℝ)) /
            (M + ε₁) ^ (2 * m) := by gcongr
      _ = _ := by rw [div_pow, div_pow]; field_simp
  have hcard : (1 / 2 : ℝ) * Real.sqrt (seq.p k : ℝ) ≤ (seq.S k).card := by
    rw [lt_div_iff₀ hsqrtp] at hkh
    exact hkh.le
  have hFk := hF (seq.p k) (seq.mod_four k) (seq.S k) (seq.clique k) hk6 hcard
  rw [sq] at hFk
  have hlogp : 0 ≤ Real.log (seq.p k : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (seq.prime k).out.one_lt.le)
  have hbound : normTrace (Spectral.cliqueFrame (seq.S k) * Spectral.cliqueFrame (seq.S k)) *
      normTrace (E * E) ≤ ε ^ 2 := by
    calc _ ≤ CF * Real.log (seq.p k : ℝ) * normTrace (E * E) :=
          mul_le_mul_of_nonneg_right hFk hE0
      _ ≤ CF * Real.log (seq.p k : ℝ) * ((M + ε₁) ^ 2 * ((e / (M + ε₁)) ^ (2 * m) +
          (C / (M + ε₁)) ^ (2 * m) / Real.sqrt (seq.p k : ℝ))) :=
          mul_le_mul_of_nonneg_left hEtau (by positivity)
      _ = CF * (M + ε₁) ^ 2 * (Real.log (seq.p k : ℝ) * ((e / (M + ε₁)) ^ (2 * m) +
          (C / (M + ε₁)) ^ (2 * m) / Real.sqrt (seq.p k : ℝ))) := by ring
      _ ≤ CF * (M + ε₁) ^ 2 * η' := mul_le_mul_of_nonneg_left hdec (by positivity)
      _ = ε ^ 2 := by rw [hη']; field_simp
  have hroot : Real.sqrt (normTrace (Spectral.cliqueFrame (seq.S k) *
      Spectral.cliqueFrame (seq.S k)) * normTrace (E * E)) ≤ ε := by
    rw [Real.sqrt_le_left hε.le]
    exact hbound
  have hlow := neg_sub_sqrt_le_chartOperatorForm hq (seq.clique k) (by omega) hEs hEpos'
  linarith

/-- Contradiction assembly from an arbitrary-`η` lower bound on `chartOperatorForm`. -/
private theorem paleyCliqueConst_lt_fiveEighths_of_eventually_ge (b : ℝ)
    (hop : ∀ seq : PrimeCliqueSeq,
      StrictMono seq.p →
      Tendsto seq.p atTop atTop →
      Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 (5 / 8)) →
      ∀ η > 0, ∀ᶠ k in atTop,
        have : Fact (seq.p k).Prime := seq.prime k
        chartOperatorForm chartShift b (seq.S k) ≥ -η) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) := by
  by_contra! hle
  obtain ⟨seq, hmono, hp_top, hratio⟩ :=
    Higher.SignedChainBridge.exists_primeCliqueSeq_of_le_paleyCliqueConst (by norm_num) hle
  have : ∀ k, Fact (seq.p k).Prime := seq.prime
  have hint := eventually_finiteInteriorEnergy_le seq hp_top hratio
  have hext := eventually_cleanFiniteExteriorEnergy_le seq hp_top hratio
  refine fiveEighths_no_primeCliqueSeq_of_cleanEnergy seq hp_top hratio
    (tendsto_max_zero_iff.2 fun ε hε => ?_)
  filter_upwards [hint (ε / 3) (by positivity), hext (ε / 3) (by positivity),
    hop seq hmono hp_top hratio (ε / 3) (by positivity)] with k h1 h2 h3
  have hq : Fintype.card (ZMod (seq.p k)) % 4 = 1 := by rw [ZMod.card]; exact seq.mod_four k
  have hle' := chartTwoCopyEnergy_le hq (seq.clique k) chartShift b
  have hsplit := chartTwoCopyEnergy_eq_split hq (seq.clique k) chartShift
  simp only at h1 h2 h3 ⊢
  linarith

/-- **Row 12 (`5 / 8`) from prime-uniform shifted moments of a single dominating polynomial
operator `row12PolyOp`**: if `G : ChebMat4` is symmetric with `row12G(t) ⪯ evalChebMat4 G t` on
`[-2, 2]` (such `G` exist for every tolerance by `exists_chebMat4_upper_approx`), then
`PrimeUniformRow12PolyShiftedMoments b M M G` implies `paleyCliqueConst < 5 / 8`. -/
theorem paleyCliqueConst_lt_fiveEighths_of_polyOp_shiftedMoments {b M : ℝ} (hM : 0 ≤ M)
    {G : ChebMat4} (hGsym : ∀ a b, G a b = G b a)
    (hdom : ∀ t ∈ Set.Icc (-2 : ℝ) 2, (evalChebMat4 G t - row12G t).PosSemidef)
    (h : PrimeUniformRow12PolyShiftedMoments b M M G) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) := by
  refine paleyCliqueConst_lt_fiveEighths_of_eventually_ge b fun seq _ hp_top hratio η hη => ?_
  have hgap : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1),
      (chartCompressed (K := ZMod p) chartShift b - row12PolyOp (ZMod p) b G +
        (0 : ℝ) • 1).PosSemidef := by
    intro p _ hp
    simpa only [zero_smul, add_zero] using
      chartCompressed_sub_row12PolyOp_posSemidef
        (Row5SineDiagonalization.card_zmod_mod_four p hp) b hdom
  have hge := eventually_chartOperatorForm_ge_of_polyOp b M M 0 hGsym hM hM hgap h
    seq hp_top hratio (ε := η / 2) (by positivity) (by positivity) (by linarith)
  simpa [show 2 * (η / 2) = η by ring] using hge

/-- **Row 12 (`5 / 8`) from prime-uniform open-path moments** for a single dominating polynomial
approximant `G : ChebMat4` (`row12G(t) ⪯ evalChebMat4 G t` on `[-2, 2]`). -/
theorem paleyCliqueConst_lt_fiveEighths_of_openCombo_moments {b M : ℝ} (hM : 0 ≤ M)
    {G : ChebMat4} (hGsym : ∀ a b, G a b = G b a)
    (hdom : ∀ t ∈ Set.Icc (-2 : ℝ) 2, (evalChebMat4 G t - row12G t).PosSemidef)
    (h : Row12OpenComboShiftMoments b M M G) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) :=
  paleyCliqueConst_lt_fiveEighths_of_polyOp_shiftedMoments hM hGsym hdom
    (row12PolyShiftedMoments_of_openCombo h)

/-- **Gap-free Row 12 (`5 / 8`) from arbitrary-tolerance open-path moments**: without requiring a
positive spectral gap of `chartCompressed`, if for every `δ > 0` some symmetric `δ`-approximant
`G : ChebMat4` satisfies `Row12OpenComboShiftMoments b M (M + 64 * δ) G`, then
`paleyCliqueConst < 5 / 8`. -/
theorem paleyCliqueConst_lt_fiveEighths_of_approx_openCombo_moments {b M : ℝ} (hM : 0 ≤ M)
    (h : ∀ δ : ℝ, 0 < δ → ∃ G : ChebMat4, (∀ a b, G a b = G b a) ∧
      (∀ t ∈ Set.Icc (-2 : ℝ) 2, ∀ a b : Fin 4, |evalChebMat4 G t a b - row12G t a b| ≤ δ) ∧
      Row12OpenComboShiftMoments b M (M + 64 * δ) G) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) := by
  refine paleyCliqueConst_lt_fiveEighths_of_eventually_ge b fun seq _ hp_top hratio η hη => ?_
  set δ := η / 512 with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨G, hGsym, happ, hopen⟩ := h δ hδ
  have hgap : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1),
      (chartCompressed (K := ZMod p) chartShift b - row12PolyOp (ZMod p) b G +
        (64 * δ) • 1).PosSemidef := fun p _ hp => by
    have hq := Row5SineDiagonalization.card_zmod_mod_four p hp
    rw [chartCompressed_eq_row12Op, row12PolyOp]
    exact row12Op_sub_add_smul_posSemidef hq b (fun x => row12G_isSymm _)
      (fun x => evalChebMat4_isSymm hGsym _) hδ.le fun x a c =>
        happ _ (abs_le.mp (abs_torusVertexV_le_two hq (localToUnit x))) a c
  have hge := eventually_chartOperatorForm_ge_of_polyOp b M (M + 64 * δ) (64 * δ) hGsym
    hM (by positivity) hgap (row12PolyShiftedMoments_of_openCombo hopen)
    seq hp_top hratio (ε := η / 2) (by positivity) (by rw [hδdef]; linarith)
    (by rw [hδdef]; linarith)
  simpa [show 2 * (η / 2) = η by ring] using hge

end Row12OpenComboMoments

/-! ## Section 6: unconditional low chart moments (`k = 1`, `k = 2`) for Row 12 -/

section Row12LowMoments

open Polynomial.Chebyshev

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- Every diagonal entry of `X²` on the chart is identically `1/4 - 9/(4q)`. -/
theorem localX_sq_diag (hq : Fintype.card K % 4 = 1) (x : Spectral.localSet K) :
    (Spectral.localX K * Spectral.localX K) x x = 1 / 4 - 9 / (4 * Fintype.card K : ℝ) := by
  have h := congrFun (congrFun (opB0_eq_localX_sq hq) x) x
  have hB0 : Quartet.opB0 K x x = 0 := by simp [Quartet.opB0]
  have hJ : ChartToOpenPathComparison.chartOnes K x x = 1 := rfl
  simp only [hB0, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, hJ, smul_eq_mul,
    mul_one] at h
  have hq0 : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  field_simp at h ⊢
  linarith

/-- Exact `k = 1` chart trace of `A_+`: `τ_D(chartAplus K b) = fiveCertZ` identically. -/
theorem normTrace_chartAplus (hq : Fintype.card K % 4 = 1) (hq13 : 13 ≤ Fintype.card K) (b : ℝ) :
    normTrace (chartAplus K b) = fiveCertZ := by
  rw [chartAplus, sub_eq_add_neg, sub_eq_add_neg, normTrace_add', normTrace_add',
    normTrace_smul', normTrace_one' hq hq13, normTrace, normTrace, Matrix.trace_neg,
    Matrix.trace_neg, Matrix.trace_smul, trace_opBb, trace_localX hq]
  simp

/-- Exact `k = 1` chart trace of `A_-`: `τ_D(chartAminus K) = 5/4 - 9/(4q)` identically. -/
theorem normTrace_chartAminus (hq : Fintype.card K % 4 = 1) (hq13 : 13 ≤ Fintype.card K) :
    normTrace (chartAminus K) = 5 / 4 - 9 / (4 * Fintype.card K : ℝ) := by
  rw [chartAminus, normTrace_add', normTrace_one' hq hq13, normTrace_localX_sq hq hq13]
  ring

/-- `τ_D(chartCompressed d b)` is identically independent of `b` (since `B_b` has zero diagonal
and `D(V)` is diagonal). -/
theorem normTrace_chartCompressed_indep_b (d : ℝ → ℝ) (b₁ b₂ : ℝ) :
    normTrace (chartCompressed (K := K) d b₁) = normTrace (chartCompressed (K := K) d b₂) := by
  have hRHS : (row12CompressedRHS K d b₁).trace = (row12CompressedRHS K d b₂).trace := by
    rw [row12CompressedRHS_eq, row12CompressedRHS_eq]
    simp only [Matrix.trace_sum, Matrix.trace_add, Matrix.trace_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 2
    have hdiag : ∀ x, (liftCol K d i * chartAplus K b₁ * liftCol K d j) x x =
        (liftCol K d i * chartAplus K b₂ * liftCol K d j) x x := fun x => by
      have hBb : ∀ β, Quartet.opBb K β x x = 0 := fun β => by
        simp [Quartet.opBb, Quartet.opB0, Quartet.opB1]
      fin_cases i <;> fin_cases j <;>
        simp [liftCol, diagF, chartAplus, Matrix.mul_diagonal, Matrix.diagonal_mul, hBb]
    simp only [Matrix.trace, Matrix.diag, hdiag]
  rw [chartCompressed_eq_row12Op, chartCompressed_eq_row12Op, row12Op, row12Op, normTrace,
    normTrace, Matrix.trace_sub, Matrix.trace_sub, hRHS]

/-- The exact semicircle limit of `τ_D(row12CompressedRHS K chartShift b)`. -/
def row12RHSLimitTrace : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    (fiveCertZ * fiveCertP i j + (5 / 4) * fiveCertN i j) *
      (!![1, -(5 / 8); -(5 / 8), 89 / 64] : Matrix (Fin 2) (Fin 2) ℝ) i j

theorem normTrace_diagF_chartShift (hq : Fintype.card K % 4 = 1) (hq13 : 13 ≤ Fintype.card K) :
    normTrace (diagF K chartShift) = normTrace (Quartet.opV K) - 5 / 8 := by
  have h : diagF K chartShift = Quartet.opV K + (-(5 / 8) : ℝ) • (1 : ChartMat K) := by
    ext x y
    simp only [diagF, chartShift, Quartet.opV, Matrix.add_apply, Matrix.diagonal_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [h, normTrace_add', normTrace_smul', normTrace_one' hq hq13]
  ring

theorem normTrace_diagF_chartShift_sq (hq : Fintype.card K % 4 = 1) (hq13 : 13 ≤ Fintype.card K) :
    normTrace (diagF K chartShift * diagF K chartShift) =
      normTrace (Quartet.opV K ^ 2) - (5 / 4) * normTrace (Quartet.opV K) + 25 / 64 := by
  have h : diagF K chartShift * diagF K chartShift =
      Quartet.opV K ^ 2 + (-(5 / 4) : ℝ) • Quartet.opV K + (25 / 64 : ℝ) • (1 : ChartMat K) := by
    ext x y
    simp only [diagF, chartShift, Quartet.opV, Matrix.diagonal_mul_diagonal, Matrix.diagonal_pow,
      Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, Pi.pow_apply,
      smul_eq_mul]
    split_ifs <;> ring
  rw [h, normTrace_add', normTrace_add', normTrace_smul', normTrace_smul', normTrace_one' hq hq13]
  ring

private theorem trace_liftCol_diag_const (d : ℝ → ℝ) (i j : Fin 2)
    (A : ChartMat K) (c : ℝ) (hA : ∀ x, A x x = c) :
    (liftCol K d i * A * liftCol K d j).trace = c * (liftCol K d i * liftCol K d j).trace := by
  have h1 : ∀ x, (liftCol K d i * A * liftCol K d j) x x =
      c * (liftCol K d i * liftCol K d j) x x := fun x => by
    fin_cases i <;> fin_cases j <;>
      simp [liftCol, diagF, Matrix.mul_diagonal, Matrix.diagonal_mul, hA x] <;> ring
  simp only [Matrix.trace, Matrix.diag, h1, Finset.mul_sum]

/-- Exact finite-field formula for `τ_D(row12CompressedRHS K chartShift b)` in terms of `τ_D(V)`,
`τ_D(V²)` and `q`. -/
theorem normTrace_row12CompressedRHS_eq (hq : Fintype.card K % 4 = 1) (b : ℝ) :
    normTrace (row12CompressedRHS K chartShift b) =
      ∑ i : Fin 2, ∑ j : Fin 2,
        (fiveCertZ * fiveCertP i j +
          (5 / 4 - 9 / (4 * Fintype.card K : ℝ)) * fiveCertN i j) *
          normTrace (liftCol K chartShift i * liftCol K chartShift j) := by
  have hAp : ∀ x, chartAplus K b x x = fiveCertZ := fun x => by
    have hX : Spectral.localX K x x = 0 := by
      simp [Spectral.localX, Spectral.projU, Spectral.projConfR_diag hq]
    have hB : Quartet.opBb K b x x = 0 := by simp [Quartet.opBb, Quartet.opB0, Quartet.opB1]
    simp [chartAplus, hX, hB]
  have hAm : ∀ x, chartAminus K x x = 5 / 4 - 9 / (4 * Fintype.card K : ℝ) := fun x => by
    simp only [chartAminus, Matrix.add_apply, Matrix.one_apply_eq, localX_sq_diag hq]
    ring
  rw [row12CompressedRHS_eq, normTrace]
  simp only [Matrix.trace_sum, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    trace_liftCol_diag_const _ _ _ _ _ hAp, trace_liftCol_diag_const _ _ _ _ _ hAm,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [normTrace]
  ring

/-- **Unconditional `k = 1` chart trace of `row12CompressedRHS`**: for every finite field with
`q ≡ 1 (mod 4)`, `q ≥ 13`, and every `b : ℝ`,
`|τ_D(row12CompressedRHS K chartShift b) - row12RHSLimitTrace| ≤ 40 / √q`. -/
theorem abs_normTrace_row12CompressedRHS_sub_le (hq : Fintype.card K % 4 = 1)
    (hq13 : 13 ≤ Fintype.card K) (b : ℝ) :
    |normTrace (row12CompressedRHS K chartShift b) - row12RHSLimitTrace| ≤
      40 / Real.sqrt (Fintype.card K) := by
  have hqR : (13 : ℝ) ≤ Fintype.card K := by exact_mod_cast hq13
  set s := Real.sqrt (Fintype.card K) with hsdef
  have hsq : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hinvq : 1 / (Fintype.card K : ℝ) ≤ 1 / s := by
    rw [div_le_div_iff₀ (by linarith) hsq, one_mul, one_mul]
    have hss : s ^ 2 = Fintype.card K := Real.sq_sqrt (by linarith)
    nlinarith
  have h00 : normTrace (liftCol K chartShift 0 * liftCol K chartShift 0) = 1 := by
    simpa [liftCol] using normTrace_one' hq hq13
  have h01 : normTrace (liftCol K chartShift 0 * liftCol K chartShift 1) =
      normTrace (Quartet.opV K) - 5 / 8 := by
    simpa [liftCol] using normTrace_diagF_chartShift hq hq13
  have h10 : normTrace (liftCol K chartShift 1 * liftCol K chartShift 0) =
      normTrace (Quartet.opV K) - 5 / 8 := by
    simpa [liftCol] using normTrace_diagF_chartShift hq hq13
  have h11 : normTrace (liftCol K chartShift 1 * liftCol K chartShift 1) =
      normTrace (Quartet.opV K ^ 2) - 5 / 4 * normTrace (Quartet.opV K) + 25 / 64 := by
    simpa [liftCol] using normTrace_diagF_chartShift_sq hq hq13
  rw [normTrace_row12CompressedRHS_eq hq, row12RHSLimitTrace]
  simp only [Fin.sum_univ_two, h00, h01, h10, h11, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  set v1 := normTrace (Quartet.opV K)
  set v2 := normTrace (Quartet.opV K ^ 2) - 1
  set r := 1 / (Fintype.card K : ℝ)
  have hv1 : |v1| ≤ 14 / s := abs_normTrace_opV_le hq hq13
  have hv2 : |v2| ≤ 21 / s := abs_normTrace_opV_sq_sub_le hq hq13
  have h3 : (3 : ℝ) ≤ s := by rw [hsdef, Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hv1b : |v1| ≤ 5 :=
    hv1.trans ((div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3).trans (by norm_num))
  have hv2b : |v2| ≤ 7 :=
    hv2.trans ((div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3).trans (by norm_num))
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 / s := hinvq
  have hv2_eq : normTrace (Quartet.opV K ^ 2) = v2 + 1 := by ring
  rw [hv2_eq]
  simp only [fiveCertZ, fiveCertP, fiveCertN, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hqsplit : 9 / (4 * (Fintype.card K : ℝ)) = (9 / 4) * r := by simp only [r]; ring
  rw [hqsplit]
  set c1 : ℝ := (2 * (35893 / 100000 * (28116 / 100000) + 5 / 4 * (1629 / 100000)) -
      5 / 4 * (35893 / 100000 * (7907 / 100000) + 5 / 4 * (7497 / 100000)))
  set c2 : ℝ := 35893 / 100000 * (7907 / 100000) + 5 / 4 * (7497 / 100000)
  set qterm : ℝ := (9 / 4) * (354 / 100000 + 2 * (1629 / 100000) * (v1 - 5 / 8) +
      (7497 / 100000) * (v2 + 1 - 5 / 4 * v1 + 25 / 64))
  have hident :
      (35893 / 100000 * 1 + (5 / 4 - 9 / 4 * r) * (354 / 100000)) * 1 +
        (35893 / 100000 * (28116 / 100000) + (5 / 4 - 9 / 4 * r) * (1629 / 100000)) *
          (v1 - 5 / 8) +
      ((35893 / 100000 * (28116 / 100000) + (5 / 4 - 9 / 4 * r) * (1629 / 100000)) *
          (v1 - 5 / 8) +
        (35893 / 100000 * (7907 / 100000) + (5 / 4 - 9 / 4 * r) * (7497 / 100000)) *
          (v2 + 1 - 5 / 4 * v1 + 25 / 64)) -
      ((35893 / 100000 * 1 + 5 / 4 * (354 / 100000)) * 1 +
        (35893 / 100000 * (28116 / 100000) + 5 / 4 * (1629 / 100000)) * -(5 / 8) +
      ((35893 / 100000 * (28116 / 100000) + 5 / 4 * (1629 / 100000)) * -(5 / 8) +
        (35893 / 100000 * (7907 / 100000) + 5 / 4 * (7497 / 100000)) * (89 / 64))) =
      c1 * v1 + c2 * v2 - r * qterm := by
    simp only [c1, c2, qterm]; ring
  rw [hident]
  have hc1 : |c1| ≤ 1 := by simp only [c1]; norm_num
  have hc2 : |c2| ≤ 1 := by simp only [c2]; norm_num
  have hqt : |qterm| ≤ 5 := by
    have hv1' := abs_le.mp hv1b
    have hv2' := abs_le.mp hv2b
    simp only [qterm, abs_le]
    constructor <;> linarith
  have h1 : |c1 * v1| ≤ 14 / s := by
    rw [abs_mul]
    calc |c1| * |v1| ≤ 1 * (14 / s) := mul_le_mul hc1 hv1 (abs_nonneg _) zero_le_one
      _ = 14 / s := one_mul _
  have h2 : |c2 * v2| ≤ 21 / s := by
    rw [abs_mul]
    calc |c2| * |v2| ≤ 1 * (21 / s) := mul_le_mul hc2 hv2 (abs_nonneg _) zero_le_one
      _ = 21 / s := one_mul _
  have h3' : |r * qterm| ≤ 5 / s := by
    rw [abs_mul, abs_of_nonneg hr0]
    calc r * |qterm| ≤ (1 / s) * 5 := mul_le_mul hr1 hqt (abs_nonneg _) (by positivity)
      _ = 5 / s := by ring
  have h4 := (abs_sub (c1 * v1 + c2 * v2) (r * qterm)).trans
    (add_le_add (abs_add_le _ _) le_rfl)
  have hsum : 14 / s + 21 / s + 5 / s = 40 / s := by ring
  calc |c1 * v1 + c2 * v2 - r * qterm|
      ≤ |c1 * v1| + |c2 * v2| + |r * qterm| := h4
    _ ≤ 14 / s + 21 / s + 5 / s := by linarith [h1, h2, h3']
    _ = 40 / s := hsum

/-- Pointwise square of `localX`: `(X x y)^2 = 1 / q` off the diagonal and `0` on it. -/
theorem localX_apply_sq (hq : Fintype.card K % 4 = 1) (x y : Spectral.localSet K) :
    Spectral.localX K x y ^ 2 = if x = y then 0 else (Fintype.card K : ℝ)⁻¹ := by
  by_cases hxy : x = y
  · subst hxy
    simp [Spectral.localX, Spectral.projU, Spectral.projConfR_diag hq]
  · simp only [hxy, ↓reduceIte, Spectral.localX, Spectral.projU, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, mul_pow]
    have hne : (some x.val : Option K) ≠ some y.val := fun h =>
      hxy (Subtype.ext (Option.some.inj h))
    have hsq : Spectral.projConfR K (some x.val) (some y.val) ^ 2 = 1 := by
      rw [sq]; exact projConfR_sq_of_ne hq hne
    rw [hsq, mul_one, div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg (Fintype.card K)), one_div]

/-- Exact `X`-diagonal decoupling for `k = 1` traces:
`τ_D(diag(f) X diag(g) X) = (|D| / q) τ_D(diag f) τ_D(diag g) - q⁻¹ τ_D(diag(f g))`. -/
theorem normTrace_diag_X_diag_X (hq : Fintype.card K % 4 = 1) (f g : Spectral.localSet K → ℝ) :
    normTrace (Matrix.diagonal f * Spectral.localX K * Matrix.diagonal g * Spectral.localX K) =
      ((Spectral.localSet K).card / (Fintype.card K : ℝ)) *
          (normTrace (Matrix.diagonal f) * normTrace (Matrix.diagonal g)) -
        (Fintype.card K : ℝ)⁻¹ * normTrace (Matrix.diagonal fun x => f x * g x) := by
  have hXs : ∀ x y, Spectral.localX K y x = Spectral.localX K x y := fun x y => by
    rw [← Matrix.transpose_apply (Spectral.localX K) x y, (Spectral.localX_isSymm hq).eq]
  have htr : (Matrix.diagonal f * Spectral.localX K * Matrix.diagonal g * Spectral.localX K).trace =
      (Fintype.card K : ℝ)⁻¹ *
        ((∑ x, f x) * (∑ y, g y) - ∑ x, f x * g x) := by
    have hentry : ∀ x y,
        (Matrix.diagonal f * Spectral.localX K * Matrix.diagonal g) x y =
          f x * Spectral.localX K x y * g y := fun x y => by
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply, hentry, hXs]
    have hterm : ∀ x, ∑ y : Spectral.localSet K, f x * Spectral.localX K x y * g y *
        Spectral.localX K x y = (Fintype.card K : ℝ)⁻¹ *
          (f x * ∑ y : Spectral.localSet K, g y - f x * g x) := fun x => by
      have h1 : ∀ y, f x * Spectral.localX K x y * g y * Spectral.localX K x y =
          if x = y then 0 else (Fintype.card K : ℝ)⁻¹ * (f x * g y) := fun y => by
        have hsq := localX_apply_sq hq x y
        have hre : f x * Spectral.localX K x y * g y * Spectral.localX K x y =
            Spectral.localX K x y ^ 2 * (f x * g y) := by ring
        rw [hre, hsq]
        split_ifs <;> ring
      simp only [h1]
      have hsum : (∑ y : Spectral.localSet K,
          if x = y then (0 : ℝ) else (Fintype.card K : ℝ)⁻¹ * (f x * g y)) =
          (∑ y : Spectral.localSet K, (Fintype.card K : ℝ)⁻¹ * (f x * g y)) -
            (Fintype.card K : ℝ)⁻¹ * (f x * g x) := by
        have hadd := Finset.add_sum_erase Finset.univ
          (fun y => (Fintype.card K : ℝ)⁻¹ * (f x * g y)) (Finset.mem_univ x)
        have hite : (∑ y : Spectral.localSet K,
            if x = y then (0 : ℝ) else (Fintype.card K : ℝ)⁻¹ * (f x * g y)) =
            ∑ y ∈ Finset.univ.erase x, (Fintype.card K : ℝ)⁻¹ * (f x * g y) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x), ite_eq_left rfl, zero_add]
          refine Finset.sum_congr rfl fun y hy => ?_
          rw [ite_eq_right (Ne.symm (Finset.ne_of_mem_erase hy))]
        linarith
      rw [hsum, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    simp only [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have htd : ∀ h : Spectral.localSet K → ℝ, (Matrix.diagonal h).trace = ∑ x, h x := fun h =>
    Matrix.trace_diagonal h
  rw [normTrace, normTrace, normTrace, normTrace, htr, htd, htd, htd, Fintype.card_coe]
  by_cases hD : ((Spectral.localSet K).card : ℝ) = 0
  · rw [hD, div_zero, zero_div, zero_mul, div_zero, mul_zero, sub_self]
  · field_simp

/-- The semicircle expectation of a Chebyshev-`U` list `l` (sum of coefficients at `d ≤ 1`). -/
def chebListMean (l : List (ℝ × ℕ)) : ℝ :=
  (l.map fun p => if p.2 ≤ 1 then p.1 else 0).sum

/-- The `O(1/√q)` error constant of a Chebyshev-`U` list `l`. -/
def chebListErr (l : List (ℝ × ℕ)) : ℝ :=
  (l.map fun p => if p.2 ≤ 1 then 0 else |p.1| * (7 * (p.2 : ℝ))).sum

theorem chebListMean_cons (p : ℝ × ℕ) (l : List (ℝ × ℕ)) :
    chebListMean (p :: l) = (if p.2 ≤ 1 then p.1 else 0) + chebListMean l := rfl

theorem chebListErr_cons (p : ℝ × ℕ) (l : List (ℝ × ℕ)) :
    chebListErr (p :: l) = (if p.2 ≤ 1 then 0 else |p.1| * (7 * (p.2 : ℝ))) + chebListErr l := rfl

theorem chebListErr_nonneg (l : List (ℝ × ℕ)) : 0 ≤ chebListErr l := by
  unfold chebListErr
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons]
    refine add_nonneg ?_ ih
    split_ifs <;> positivity

/-- Unconditional chart trace bound for any Chebyshev-`U` list:
`|τ_D(diag(evalChebList l (V ·))) - chebListMean l| ≤ chebListErr l / √q`. -/
theorem abs_normTrace_evalChebList_sub_le (hq : Fintype.card K % 4 = 1)
    (hq13 : 13 ≤ Fintype.card K) (l : List (ℝ × ℕ)) :
    |normTrace (Matrix.diagonal fun x => evalChebList l (Quartet.vertexV K x)) -
        chebListMean l| ≤
      chebListErr l / Real.sqrt (Fintype.card K) := by
  induction l with
  | nil =>
    simp only [evalChebList_nil, chebListMean, chebListErr, List.map_nil, List.sum_nil,
      Matrix.diagonal_zero, normTrace, Matrix.trace_zero, zero_div, sub_zero, abs_zero, le_rfl]
  | cons p l ih =>
    have hsplit : (Matrix.diagonal fun x => evalChebList (p :: l) (Quartet.vertexV K x)) =
        p.1 • chartCheb K p.2 +
          Matrix.diagonal (fun x => evalChebList l (Quartet.vertexV K x)) := by
      ext x y
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, chartCheb, diagF,
        evalChebList_cons, smul_eq_mul]
      split_ifs <;> ring
    rw [hsplit, normTrace_add', normTrace_smul', chebListMean_cons, chebListErr_cons]
    by_cases hp1 : p.2 ≤ 1
    · have hch : chartCheb K p.2 = 1 := by
        have : p.2 - 1 = 0 := by omega
        simp [chartCheb, diagF, this]
      rw [ite_eq_left hp1, ite_eq_left hp1, hch, normTrace_one' hq hq13, mul_one, zero_add]
      have he : p.1 + normTrace (Matrix.diagonal fun x => evalChebList l (Quartet.vertexV K x)) -
          (p.1 + chebListMean l) =
          normTrace (Matrix.diagonal fun x => evalChebList l (Quartet.vertexV K x)) -
            chebListMean l := by ring
      rw [he]
      exact ih
    · have hp2 : 2 ≤ p.2 := by omega
      rw [ite_eq_right hp1, ite_eq_right hp1, zero_add, add_div]
      have hterm : |p.1 * normTrace (chartCheb K p.2)| ≤
          |p.1| * (7 * (p.2 : ℝ)) / Real.sqrt (Fintype.card K) := by
        rw [abs_mul, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (abs_normTrace_chartCheb_le hq hq13 hp2) (abs_nonneg _)
      have he : p.1 * normTrace (chartCheb K p.2) +
          normTrace (Matrix.diagonal fun x => evalChebList l (Quartet.vertexV K x)) -
          chebListMean l =
          p.1 * normTrace (chartCheb K p.2) +
          (normTrace (Matrix.diagonal fun x => evalChebList l (Quartet.vertexV K x)) -
            chebListMean l) := by ring
      rw [he]
      exact (abs_add_le _ _).trans (add_le_add hterm ih)

/-- Multiply a Chebyshev-`U` list by `t` using `t U_n(t/2) = U_{n+1}(t/2) + U_{n-1}(t/2)`. -/
def mulVarChebList : List (ℝ × ℕ) → List (ℝ × ℕ)
  | [] => []
  | (c, d) :: l =>
    (if d ≤ 1 then [(c, 2)] else [(c, d + 1), (c, d - 1)]) ++ mulVarChebList l

theorem evalChebList_mulVar (l : List (ℝ × ℕ)) (t : ℝ) :
    evalChebList (mulVarChebList l) t = t * evalChebList l t := by
  induction l with
  | nil => simp [mulVarChebList, evalChebList]
  | cons p l ih =>
    rcases p with ⟨c, d⟩
    rw [mulVarChebList, evalChebList_append, ih, evalChebList_cons, mul_add]
    congr 1
    by_cases hd : d ≤ 1
    · have h0 : d - 1 = 0 := by omega
      rw [ite_eq_left hd]
      simp [evalChebList, h0, U_one]
      ring
    · rw [ite_eq_right hd]
      obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
      have hU := U_add_two ℝ (k : ℤ)
      have h1 : ((k + 2 + 1 - 1 : ℕ) : ℤ) = (k : ℤ) + 2 := by omega
      have h2 : ((k + 2 - 1 - 1 : ℕ) : ℤ) = (k : ℤ) := by omega
      have h3 : ((k + 2 - 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
      simp only [evalChebList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        h1, h2, h3, hU, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X]
      ring

/-- Multiply a Chebyshev-`U` list by `chartShift t = t - 5 / 8`. -/
def mulShiftChebList (l : List (ℝ × ℕ)) : List (ℝ × ℕ) :=
  mulVarChebList l ++ l.map fun p => (-(5 / 8) * p.1, p.2)

theorem evalChebList_mulShift (l : List (ℝ × ℕ)) (t : ℝ) :
    evalChebList (mulShiftChebList l) t = chartShift t * evalChebList l t := by
  have hscale : evalChebList (l.map fun p => (-(5 / 8) * p.1, p.2)) t =
      -(5 / 8) * evalChebList l t := by
    induction l with
    | nil => simp [evalChebList]
    | cons p l ih =>
      simp only [List.map_cons, evalChebList_cons, ih]
      ring
  rw [mulShiftChebList, evalChebList_append, evalChebList_mulVar, hscale, chartShift]
  ring

/-- The semicircle limit of `τ_D(row12PolyOp K b G)`. -/
def row12PolyLimitTrace (G : ChebMat4) : ℝ :=
  row12RHSLimitTrace -
    (chebListMean (G 0 0) + chebListMean (mulShiftChebList (G 0 1)) +
      chebListMean (mulShiftChebList (G 1 0)) +
      chebListMean (mulShiftChebList (mulShiftChebList (G 1 1))) +
      (1 / 4) * (chebListMean (G 2 2) * 1 + chebListMean (G 2 3) * (-(5 / 8)) +
        chebListMean (G 3 2) * (-(5 / 8)) + chebListMean (G 3 3) * (89 / 64)))

private theorem normTrace_frameCol_term_zero_left (hq : Fintype.card K % 4 = 1)
    (g : Spectral.localSet K → ℝ) (a : Fin 2) (b : Fin 2) :
    normTrace (frameColT K chartShift ⟨a.val, by omega⟩ * Matrix.diagonal g *
        frameCol K chartShift ⟨b.val + 2, by omega⟩) = 0 ∧
      normTrace (frameColT K chartShift ⟨b.val + 2, by omega⟩ * Matrix.diagonal g *
        frameCol K chartShift ⟨a.val, by omega⟩) = 0 := by
  have hX : ∀ x, Spectral.localX K x x = 0 := fun x => by
    simp [Spectral.localX, Spectral.projU, Spectral.projConfR_diag hq]
  constructor
  · rw [normTrace]
    have htr : (frameColT K chartShift ⟨a.val, by omega⟩ * Matrix.diagonal g *
        frameCol K chartShift ⟨b.val + 2, by omega⟩).trace = 0 := by
      fin_cases a <;> fin_cases b <;>
        simp [frameColT, frameCol, diagF, Matrix.trace, Matrix.diag, Matrix.diagonal_mul,
          Matrix.mul_diagonal, hX]
    rw [htr, zero_div]
  · rw [normTrace]
    have htr : (frameColT K chartShift ⟨b.val + 2, by omega⟩ * Matrix.diagonal g *
        frameCol K chartShift ⟨a.val, by omega⟩).trace = 0 := by
      fin_cases a <;> fin_cases b <;>
        simp [frameColT, frameCol, diagF, Matrix.trace, Matrix.diag, Matrix.diagonal_mul,
          Matrix.mul_diagonal, hX]
    rw [htr, zero_div]

private theorem trace_diag_X_diag_X_symm (f g : Spectral.localSet K → ℝ) :
    (Matrix.diagonal g * Spectral.localX K * Matrix.diagonal f *
        (Spectral.localX K * Matrix.diagonal g)).trace =
      (Matrix.diagonal f * Spectral.localX K * Matrix.diagonal (fun x => g x ^ 2) *
        Spectral.localX K).trace := by
  have hsq : Matrix.diagonal g * Matrix.diagonal g = Matrix.diagonal (fun x => g x ^ 2) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext x; ring
  calc (Matrix.diagonal g * Spectral.localX K * Matrix.diagonal f *
          (Spectral.localX K * Matrix.diagonal g)).trace
      = (Matrix.diagonal g * (Spectral.localX K * Matrix.diagonal f * Spectral.localX K *
          Matrix.diagonal g)).trace := by simp only [Matrix.mul_assoc]
    _ = (Spectral.localX K * Matrix.diagonal f * Spectral.localX K *
          (Matrix.diagonal g * Matrix.diagonal g)).trace := by
        rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = (Spectral.localX K * (Matrix.diagonal f * Spectral.localX K *
          Matrix.diagonal (fun x => g x ^ 2))).trace := by
        rw [hsq]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.trace_mul_comm]

private theorem trace_diag_X_diag_X_left (f g : Spectral.localSet K → ℝ) :
    (Matrix.diagonal g * Spectral.localX K * Matrix.diagonal f * Spectral.localX K).trace =
      (Matrix.diagonal f * Spectral.localX K * Matrix.diagonal g * Spectral.localX K).trace := by
  calc (Matrix.diagonal g * Spectral.localX K * Matrix.diagonal f * Spectral.localX K).trace
      = (Matrix.diagonal g * (Spectral.localX K * Matrix.diagonal f *
          Spectral.localX K)).trace := by simp only [Matrix.mul_assoc]
    _ = (Spectral.localX K * (Matrix.diagonal f * Spectral.localX K *
          Matrix.diagonal g)).trace := by
        rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.trace_mul_comm]

private theorem normTrace_X_diag_X_diag (f h : Spectral.localSet K → ℝ) :
    normTrace (Spectral.localX K * Matrix.diagonal f * Spectral.localX K * Matrix.diagonal h) =
      normTrace (Matrix.diagonal f * Spectral.localX K * Matrix.diagonal h *
        Spectral.localX K) := by
  rw [normTrace, normTrace]
  refine congrArg (· / (Fintype.card (Spectral.localSet K) : ℝ)) ?_
  rw [Matrix.mul_assoc (Spectral.localX K) (Matrix.diagonal f) (Spectral.localX K),
    Matrix.mul_assoc (Spectral.localX K), Matrix.trace_mul_comm]

private theorem normTrace_lhs_22 (hq : Fintype.card K % 4 = 1) (hq13 : 13 ≤ Fintype.card K)
    (l : List (ℝ × ℕ)) :
    normTrace (frameColT K chartShift 2 *
        Matrix.diagonal (fun x => evalChebList l (Quartet.vertexV K x)) *
        frameCol K chartShift 2) =
      ((Spectral.localSet K).card / (Fintype.card K : ℝ)) *
          (normTrace (Matrix.diagonal fun x => evalChebList l (Quartet.vertexV K x)) * 1) -
        (Fintype.card K : ℝ)⁻¹ *
          normTrace (Matrix.diagonal fun x => evalChebList l (Quartet.vertexV K x)) := by
  have h1 : frameColT K chartShift 2 *
      Matrix.diagonal (fun x => evalChebList l (Quartet.vertexV K x)) *
      frameCol K chartShift 2 =
      Spectral.localX K * Matrix.diagonal (fun x => evalChebList l (Quartet.vertexV K x)) *
        Spectral.localX K * Matrix.diagonal (fun _ => (1 : ℝ)) := by
    simp [frameColT, frameCol]
  rw [h1, normTrace_X_diag_X_diag, normTrace_diag_X_diag_X hq, Matrix.diagonal_one,
    normTrace_one' hq hq13]
  simp

private theorem normTrace_lhs_23 (hq : Fintype.card K % 4 = 1) (l : List (ℝ × ℕ)) :
    normTrace (frameColT K chartShift 2 *
        Matrix.diagonal (fun x => evalChebList l (Quartet.vertexV K x)) *
        frameCol K chartShift 3) =
      ((Spectral.localSet K).card / (Fintype.card K : ℝ)) *
          (normTrace (Matrix.diagonal fun x => evalChebList l (Quartet.vertexV K x)) *
            normTrace (diagF K chartShift)) -
        (Fintype.card K : ℝ)⁻¹ *
          normTrace (Matrix.diagonal fun x =>
            evalChebList (mulShiftChebList l) (Quartet.vertexV K x)) := by
  have h1 : frameColT K chartShift 2 *
      Matrix.diagonal (fun x => evalChebList l (Quartet.vertexV K x)) *
      frameCol K chartShift 3 =
      Spectral.localX K * Matrix.diagonal (fun x => evalChebList l (Quartet.vertexV K x)) *
        Spectral.localX K * Matrix.diagonal (fun x => chartShift (Quartet.vertexV K x)) := by
    simp [frameColT, frameCol, diagF, Matrix.mul_assoc]
  rw [h1, normTrace_X_diag_X_diag, normTrace_diag_X_diag_X hq]
  have hfg : (fun x => evalChebList l (Quartet.vertexV K x) * chartShift (Quartet.vertexV K x)) =
      fun x => evalChebList (mulShiftChebList l) (Quartet.vertexV K x) := by
    funext x; rw [evalChebList_mulShift]; ring
  rw [hfg]; rfl

private theorem normTrace_lhs_32 (hq : Fintype.card K % 4 = 1) (l : List (ℝ × ℕ)) :
    normTrace (frameColT K chartShift 3 *
        Matrix.diagonal (fun x => evalChebList l (Quartet.vertexV K x)) *
        frameCol K chartShift 2) =
      ((Spectral.localSet K).card / (Fintype.card K : ℝ)) *
          (normTrace (Matrix.diagonal fun x => evalChebList l (Quartet.vertexV K x)) *
            normTrace (diagF K chartShift)) -
        (Fintype.card K : ℝ)⁻¹ *
          normTrace (Matrix.diagonal fun x =>
            evalChebList (mulShiftChebList l) (Quartet.vertexV K x)) := by
  have h1 : normTrace (frameColT K chartShift 3 *
      Matrix.diagonal (fun x => evalChebList l (Quartet.vertexV K x)) *
      frameCol K chartShift 2) =
      normTrace (Matrix.diagonal (fun x => evalChebList l (Quartet.vertexV K x)) *
        Spectral.localX K * Matrix.diagonal (fun x => chartShift (Quartet.vertexV K x)) *
        Spectral.localX K) := by
    rw [normTrace, normTrace]
    refine congrArg (· / (Fintype.card (Spectral.localSet K) : ℝ)) ?_
    have hT3 : frameColT K chartShift 3 = diagF K chartShift * Spectral.localX K := rfl
    have hC2 : frameCol K chartShift 2 = Spectral.localX K := rfl
    rw [hT3, hC2, diagF]
    exact trace_diag_X_diag_X_left
      (fun x => evalChebList l (Quartet.vertexV K x))
      (fun x => chartShift (Quartet.vertexV K x))
  rw [h1, normTrace_diag_X_diag_X hq]
  have hfg : (fun x => evalChebList l (Quartet.vertexV K x) * chartShift (Quartet.vertexV K x)) =
      fun x => evalChebList (mulShiftChebList l) (Quartet.vertexV K x) := by
    funext x; rw [evalChebList_mulShift]; ring
  rw [hfg]; rfl

private theorem normTrace_lhs_33 (hq : Fintype.card K % 4 = 1) (l : List (ℝ × ℕ)) :
    normTrace (frameColT K chartShift 3 *
        Matrix.diagonal (fun x => evalChebList l (Quartet.vertexV K x)) *
        frameCol K chartShift 3) =
      ((Spectral.localSet K).card / (Fintype.card K : ℝ)) *
          (normTrace (Matrix.diagonal fun x => evalChebList l (Quartet.vertexV K x)) *
            normTrace (diagF K chartShift * diagF K chartShift)) -
        (Fintype.card K : ℝ)⁻¹ *
          normTrace (Matrix.diagonal fun x =>
            evalChebList (mulShiftChebList (mulShiftChebList l)) (Quartet.vertexV K x)) := by
  have h1 : normTrace (frameColT K chartShift 3 *
      Matrix.diagonal (fun x => evalChebList l (Quartet.vertexV K x)) *
      frameCol K chartShift 3) =
      normTrace (Matrix.diagonal (fun x => evalChebList l (Quartet.vertexV K x)) *
        Spectral.localX K *
        Matrix.diagonal (fun x => chartShift (Quartet.vertexV K x) ^ 2) *
        Spectral.localX K) := by
    rw [normTrace, normTrace]
    refine congrArg (· / (Fintype.card (Spectral.localSet K) : ℝ)) ?_
    have hT3 : frameColT K chartShift 3 = diagF K chartShift * Spectral.localX K := rfl
    have hC3 : frameCol K chartShift 3 = Spectral.localX K * diagF K chartShift := rfl
    rw [hT3, hC3, diagF]
    exact trace_diag_X_diag_X_symm
      (fun x => evalChebList l (Quartet.vertexV K x))
      (fun x => chartShift (Quartet.vertexV K x))
  have hsqd : Matrix.diagonal (fun x => chartShift (Quartet.vertexV K x) ^ 2) =
      diagF K chartShift * diagF K chartShift := by
    rw [diagF, Matrix.diagonal_mul_diagonal]
    congr 1; funext x; ring
  rw [h1, normTrace_diag_X_diag_X hq, hsqd]
  have hfg : (fun x => evalChebList l (Quartet.vertexV K x) *
      chartShift (Quartet.vertexV K x) ^ 2) =
      fun x => evalChebList (mulShiftChebList (mulShiftChebList l)) (Quartet.vertexV K x) := by
    funext x; rw [evalChebList_mulShift, evalChebList_mulShift]; ring
  rw [hfg]

private theorem normTrace_row12CompressedLHS_poly (hq : Fintype.card K % 4 = 1)
    (hq13 : 13 ≤ Fintype.card K) (G : ChebMat4) :
    normTrace (row12CompressedLHS K chartShift
        (fun x => evalChebMat4 G (Quartet.vertexV K x))) =
      normTrace (Matrix.diagonal fun x => evalChebList (G 0 0) (Quartet.vertexV K x)) +
      normTrace (Matrix.diagonal fun x =>
        evalChebList (mulShiftChebList (G 0 1)) (Quartet.vertexV K x)) +
      normTrace (Matrix.diagonal fun x =>
        evalChebList (mulShiftChebList (G 1 0)) (Quartet.vertexV K x)) +
      normTrace (Matrix.diagonal fun x =>
        evalChebList (mulShiftChebList (mulShiftChebList (G 1 1))) (Quartet.vertexV K x)) +
      (((Spectral.localSet K).card / (Fintype.card K : ℝ)) *
          (normTrace (Matrix.diagonal fun x => evalChebList (G 2 2) (Quartet.vertexV K x)) * 1) -
        (Fintype.card K : ℝ)⁻¹ *
          normTrace (Matrix.diagonal fun x => evalChebList (G 2 2) (Quartet.vertexV K x))) +
      (((Spectral.localSet K).card / (Fintype.card K : ℝ)) *
          (normTrace (Matrix.diagonal fun x => evalChebList (G 2 3) (Quartet.vertexV K x)) *
            normTrace (diagF K chartShift)) -
        (Fintype.card K : ℝ)⁻¹ *
          normTrace (Matrix.diagonal fun x =>
            evalChebList (mulShiftChebList (G 2 3)) (Quartet.vertexV K x))) +
      (((Spectral.localSet K).card / (Fintype.card K : ℝ)) *
          (normTrace (Matrix.diagonal fun x => evalChebList (G 3 2) (Quartet.vertexV K x)) *
            normTrace (diagF K chartShift)) -
        (Fintype.card K : ℝ)⁻¹ *
          normTrace (Matrix.diagonal fun x =>
            evalChebList (mulShiftChebList (G 3 2)) (Quartet.vertexV K x))) +
      (((Spectral.localSet K).card / (Fintype.card K : ℝ)) *
          (normTrace (Matrix.diagonal fun x => evalChebList (G 3 3) (Quartet.vertexV K x)) *
            normTrace (diagF K chartShift * diagF K chartShift)) -
        (Fintype.card K : ℝ)⁻¹ *
          normTrace (Matrix.diagonal fun x =>
            evalChebList (mulShiftChebList (mulShiftChebList (G 3 3)))
              (Quartet.vertexV K x))) := by
  have htr_lhs : normTrace (row12CompressedLHS K chartShift
        (fun x => evalChebMat4 G (Quartet.vertexV K x))) =
      ∑ i : Fin 4, ∑ j : Fin 4, normTrace (frameColT K chartShift i *
        Matrix.diagonal (fun x => evalChebList (G i j) (Quartet.vertexV K x)) *
        frameCol K chartShift j) := by
    rw [row12CompressedLHS_eq hq, normTrace, Matrix.trace_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.trace_sum, Finset.sum_div]
    rfl
  have h00 : normTrace (frameColT K chartShift 0 *
        Matrix.diagonal (fun x => evalChebList (G 0 0) (Quartet.vertexV K x)) *
        frameCol K chartShift 0) =
      normTrace (Matrix.diagonal fun x => evalChebList (G 0 0) (Quartet.vertexV K x)) := by
    simp [frameColT, frameCol]
  have h01 : normTrace (frameColT K chartShift 0 *
        Matrix.diagonal (fun x => evalChebList (G 0 1) (Quartet.vertexV K x)) *
        frameCol K chartShift 1) =
      normTrace (Matrix.diagonal fun x =>
        evalChebList (mulShiftChebList (G 0 1)) (Quartet.vertexV K x)) := by
    congr 1; ext x y
    simp only [frameColT, frameCol, diagF, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.one_mul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, evalChebList_mulShift]
    split_ifs <;> ring
  have h10 : normTrace (frameColT K chartShift 1 *
        Matrix.diagonal (fun x => evalChebList (G 1 0) (Quartet.vertexV K x)) *
        frameCol K chartShift 0) =
      normTrace (Matrix.diagonal fun x =>
        evalChebList (mulShiftChebList (G 1 0)) (Quartet.vertexV K x)) := by
    congr 1; ext x y
    simp only [frameColT, frameCol, diagF, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.mul_one, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, evalChebList_mulShift]
  have h11 : normTrace (frameColT K chartShift 1 *
        Matrix.diagonal (fun x => evalChebList (G 1 1) (Quartet.vertexV K x)) *
        frameCol K chartShift 1) =
      normTrace (Matrix.diagonal fun x =>
        evalChebList (mulShiftChebList (mulShiftChebList (G 1 1))) (Quartet.vertexV K x)) := by
    congr 1; ext x y
    simp only [frameColT, frameCol, diagF, Matrix.cons_val, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply, evalChebList_mulShift]
    split_ifs <;> ring
  have hcross := fun i j => normTrace_frameCol_term_zero_left hq
    (fun x => evalChebList (G i j) (Quartet.vertexV K x))
  have hc02 : normTrace (frameColT K chartShift 0 *
      Matrix.diagonal (fun x => evalChebList (G 0 2) (Quartet.vertexV K x)) *
      frameCol K chartShift 2) = 0 := (hcross 0 2 0 0).1
  have hc03 : normTrace (frameColT K chartShift 0 *
      Matrix.diagonal (fun x => evalChebList (G 0 3) (Quartet.vertexV K x)) *
      frameCol K chartShift 3) = 0 := (hcross 0 3 0 1).1
  have hc12 : normTrace (frameColT K chartShift 1 *
      Matrix.diagonal (fun x => evalChebList (G 1 2) (Quartet.vertexV K x)) *
      frameCol K chartShift 2) = 0 := (hcross 1 2 1 0).1
  have hc13 : normTrace (frameColT K chartShift 1 *
      Matrix.diagonal (fun x => evalChebList (G 1 3) (Quartet.vertexV K x)) *
      frameCol K chartShift 3) = 0 := (hcross 1 3 1 1).1
  have hc20 : normTrace (frameColT K chartShift 2 *
      Matrix.diagonal (fun x => evalChebList (G 2 0) (Quartet.vertexV K x)) *
      frameCol K chartShift 0) = 0 := (hcross 2 0 0 0).2
  have hc21 : normTrace (frameColT K chartShift 2 *
      Matrix.diagonal (fun x => evalChebList (G 2 1) (Quartet.vertexV K x)) *
      frameCol K chartShift 1) = 0 := (hcross 2 1 1 0).2
  have hc30 : normTrace (frameColT K chartShift 3 *
      Matrix.diagonal (fun x => evalChebList (G 3 0) (Quartet.vertexV K x)) *
      frameCol K chartShift 0) = 0 := (hcross 3 0 0 1).2
  have hc31 : normTrace (frameColT K chartShift 3 *
      Matrix.diagonal (fun x => evalChebList (G 3 1) (Quartet.vertexV K x)) *
      frameCol K chartShift 1) = 0 := (hcross 3 1 1 1).2
  rw [htr_lhs]
  simp only [Fin.sum_univ_four]
  rw [h00, h01, h10, h11, normTrace_lhs_22 hq hq13, normTrace_lhs_23 hq, normTrace_lhs_32 hq,
    normTrace_lhs_33 hq, hc02, hc03, hc12, hc13, hc20, hc21, hc30, hc31]
  ring

private theorem abs_decoupled_term_sub_le {s r x y z x₀ y₀ Bx Bz ex ey : ℝ}
    (hs1 : 1 ≤ s) (hr : |r - 1 / 4| ≤ 2 / s) (hx : |x| ≤ Bx) (hz : |z| ≤ Bz)
    (hex : |x - x₀| ≤ ex / s) (hey : |y - y₀| ≤ ey / s) (hBx : 0 ≤ Bx) (hey0 : 0 ≤ ey) :
    |r * (x * y) - s⁻¹ * z - 1 / 4 * (x₀ * y₀)| ≤
      ((1 / 4) * |y₀| * ex + (1 / 4) * Bx * ey + 2 * Bx * (|y₀| + ey) + Bz) / s := by
  have hs0 : 0 < s := by linarith
  have hy : |y| ≤ |y₀| + ey := by
    have h1 := abs_sub_abs_le_abs_sub y y₀
    have h2 : ey / s ≤ ey := div_le_self hey0 hs1
    linarith
  have he : r * (x * y) - s⁻¹ * z - 1 / 4 * (x₀ * y₀) =
      (r - 1 / 4) * (x * y) + (1 / 4) * (x * (y - y₀)) + (1 / 4) * ((x - x₀) * y₀) -
        s⁻¹ * z := by ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  have h3 : |(r - 1 / 4) * (x * y) + 1 / 4 * (x * (y - y₀)) + 1 / 4 * ((x - x₀) * y₀)| ≤
      |(r - 1 / 4) * (x * y)| + |1 / 4 * (x * (y - y₀))| + |1 / 4 * ((x - x₀) * y₀)| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_inv,
    abs_of_pos hs0] at h3 ⊢
  have t1 : |r - 1 / 4| * (|x| * |y|) ≤ (2 / s) * (Bx * (|y₀| + ey)) :=
    mul_le_mul hr (mul_le_mul hx hy (abs_nonneg _) hBx) (by positivity) (by positivity)
  have t2 : 1 / 4 * (|x| * |y - y₀|) ≤ 1 / 4 * (Bx * (ey / s)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hx hey (abs_nonneg _) hBx) (by norm_num)
  have t3 : 1 / 4 * (|x - x₀| * |y₀|) ≤ 1 / 4 * ((ex / s) * |y₀|) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hex (abs_nonneg _)) (by norm_num)
  have t4 : s⁻¹ * |z| ≤ Bz / s := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hs0.le)
  have hsum : (2 / s) * (Bx * (|y₀| + ey)) + 1 / 4 * (Bx * (ey / s)) +
      1 / 4 * ((ex / s) * |y₀|) + Bz / s =
      ((1 / 4) * |y₀| * ex + (1 / 4) * Bx * ey + 2 * Bx * (|y₀| + ey) + Bz) / s := by ring
  linarith

/-- Explicit `O(1/√q)` error constant for `τ_D(row12PolyOp K b G)`. -/
def row12PolyTraceErr (G : ChebMat4) : ℝ :=
  let B := fun l => |chebListMean l| + chebListErr l
  40 + chebListErr (G 0 0) + chebListErr (mulShiftChebList (G 0 1)) +
    chebListErr (mulShiftChebList (G 1 0)) +
    chebListErr (mulShiftChebList (mulShiftChebList (G 1 1))) +
    ((1 / 4) * chebListErr (G 2 2) + 3 * B (G 2 2)) +
    ((1 / 4) * (5 / 8) * chebListErr (G 2 3) + (1 / 4) * B (G 2 3) * 14 +
      2 * B (G 2 3) * (5 / 8 + 14) + B (mulShiftChebList (G 2 3))) +
    ((1 / 4) * (5 / 8) * chebListErr (G 3 2) + (1 / 4) * B (G 3 2) * 14 +
      2 * B (G 3 2) * (5 / 8 + 14) + B (mulShiftChebList (G 3 2))) +
    ((1 / 4) * (89 / 64) * chebListErr (G 3 3) + (1 / 4) * B (G 3 3) * 40 +
      2 * B (G 3 3) * (89 / 64 + 40) + B (mulShiftChebList (mulShiftChebList (G 3 3))))

/-- **Unconditional `k = 1` chart trace of `row12PolyOp K b G`**: for every `G : ChebMat4`,
every finite field with `q ≡ 1 (mod 4)`, `q ≥ 13`, and every `b : ℝ`,
`|τ_D(row12PolyOp K b G) - row12PolyLimitTrace G| ≤ row12PolyTraceErr G / √q`. -/
theorem abs_normTrace_row12PolyOp_sub_le (hq : Fintype.card K % 4 = 1)
    (hq13 : 13 ≤ Fintype.card K) (b : ℝ) (G : ChebMat4) :
    |normTrace (row12PolyOp K b G) - row12PolyLimitTrace G| ≤
      row12PolyTraceErr G / Real.sqrt (Fintype.card K) := by
  set s := Real.sqrt (Fintype.card K) with hsdef
  have hqR : (13 : ℝ) ≤ Fintype.card K := by exact_mod_cast hq13
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs1 : 1 ≤ s := by rw [hsdef, Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hinvq : (Fintype.card K : ℝ)⁻¹ ≤ s⁻¹ := by
    rw [inv_le_inv₀ (by linarith) hs0]
    have hss : s ^ 2 = Fintype.card K := Real.sq_sqrt (by linarith)
    nlinarith
  have hDrat_sub : |((Spectral.localSet K).card : ℝ) / (Fintype.card K : ℝ) - 1 / 4| ≤ 2 / s := by
    have h4 := Spectral.four_mul_card_localSet hq
    have h5 := Paley.Basic.card_ge_five_of_card_mod_four hq
    have hN : (4 : ℝ) * ((Spectral.localSet K).card : ℝ) + 5 = Fintype.card K := by
      exact_mod_cast (show 4 * (Spectral.localSet K).card + 5 = Fintype.card K by omega)
    have hDrat : ((Spectral.localSet K).card : ℝ) / (Fintype.card K : ℝ) - 1 / 4 =
        -(5 / 4) * (Fintype.card K : ℝ)⁻¹ := by field_simp; linarith
    rw [hDrat, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4),
      abs_of_nonneg (inv_nonneg.mpr (by linarith))]
    calc 5 / 4 * (Fintype.card K : ℝ)⁻¹ ≤ 5 / 4 * s⁻¹ :=
          mul_le_mul_of_nonneg_left hinvq (by norm_num)
      _ ≤ 2 * s⁻¹ := mul_le_mul_of_nonneg_right (by norm_num) (inv_nonneg.mpr hs0.le)
      _ = 2 / s := (div_eq_mul_inv 2 s).symm
  have hdiag_b : ∀ l : List (ℝ × ℕ),
      |normTrace (Matrix.diagonal fun x => evalChebList l (Quartet.vertexV K x))| ≤
        |chebListMean l| + chebListErr l := fun l => by
    have h := abs_normTrace_evalChebList_sub_le hq hq13 l
    have hle : chebListErr l / s ≤ chebListErr l := div_le_self (chebListErr_nonneg l) hs1
    linarith [abs_sub_abs_le_abs_sub
      (normTrace (Matrix.diagonal fun x => evalChebList l (Quartet.vertexV K x))) (chebListMean l)]
  have hD1 : |normTrace (diagF K chartShift) - (-(5 / 8))| ≤ 14 / s := by
    rw [normTrace_diagF_chartShift hq hq13]
    simpa using abs_normTrace_opV_le hq hq13
  have hD2 : |normTrace (diagF K chartShift * diagF K chartShift) - 89 / 64| ≤ 40 / s := by
    rw [normTrace_diagF_chartShift_sq hq hq13]
    have h1 := abs_normTrace_opV_le hq hq13
    have h2 := abs_normTrace_opV_sq_sub_le hq hq13
    have he : normTrace (Quartet.opV K ^ 2) - 5 / 4 * normTrace (Quartet.opV K) + 25 / 64 -
        89 / 64 = (normTrace (Quartet.opV K ^ 2) - 1) - 5 / 4 * normTrace (Quartet.opV K) := by ring
    rw [he]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
    have : 21 / s + 5 / 4 * (14 / s) ≤ 40 / s := by
      have : (21 : ℝ) + 5 / 4 * 14 ≤ 40 := by norm_num
      calc _ = (21 + 5 / 4 * 14) / s := by ring
        _ ≤ 40 / s := div_le_div_of_nonneg_right this hs0.le
    linarith
  have hq_z : ∀ l : List (ℝ × ℕ),
      |(Fintype.card K : ℝ)⁻¹ *
        normTrace (Matrix.diagonal fun x => evalChebList l (Quartet.vertexV K x))| ≤
      s⁻¹ * (|chebListMean l| + chebListErr l) := fun l => by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (by linarith))]
    exact mul_le_mul hinvq (hdiag_b l) (abs_nonneg _) (inv_nonneg.mpr hs0.le)
  have hdec : ∀ (l l' : List (ℝ × ℕ)) (y y₀ ey : ℝ),
      |y - y₀| ≤ ey / s → 0 ≤ ey →
      |((Spectral.localSet K).card / (Fintype.card K : ℝ)) *
          (normTrace (Matrix.diagonal fun x => evalChebList l (Quartet.vertexV K x)) * y) -
          (Fintype.card K : ℝ)⁻¹ *
            normTrace (Matrix.diagonal fun x => evalChebList l' (Quartet.vertexV K x)) -
          1 / 4 * (chebListMean l * y₀)| ≤
        ((1 / 4) * |y₀| * chebListErr l + (1 / 4) * (|chebListMean l| + chebListErr l) * ey +
          2 * (|chebListMean l| + chebListErr l) * (|y₀| + ey) +
          (|chebListMean l'| + chebListErr l')) / s := fun l l' y y₀ ey hey hey0 => by
    set z := (s / (Fintype.card K : ℝ)) *
      normTrace (Matrix.diagonal fun x => evalChebList l' (Quartet.vertexV K x))
    have hz_eq : s⁻¹ * z = (Fintype.card K : ℝ)⁻¹ *
        normTrace (Matrix.diagonal fun x => evalChebList l' (Quartet.vertexV K x)) := by
      simp only [z]; field_simp
    have hz_le : |z| ≤ |chebListMean l'| + chebListErr l' := by
      have hsle : s / (Fintype.card K : ℝ) ≤ 1 := by
        rw [div_le_one (by linarith)]
        have hss : s ^ 2 = Fintype.card K := Real.sq_sqrt (by linarith)
        nlinarith
      rw [abs_mul, abs_of_nonneg (div_nonneg hs0.le (by linarith))]
      calc _ ≤ 1 * (|chebListMean l'| + chebListErr l') :=
            mul_le_mul hsle (hdiag_b l') (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    rw [← hz_eq]
    exact abs_decoupled_term_sub_le hs1 hDrat_sub (hdiag_b l) hz_le
      (abs_normTrace_evalChebList_sub_le hq hq13 l) hey
      (add_nonneg (abs_nonneg _) (chebListErr_nonneg l)) hey0
  have hRHS := abs_normTrace_row12CompressedRHS_sub_le hq hq13 b
  have h00 := abs_normTrace_evalChebList_sub_le hq hq13 (G 0 0)
  have h01 := abs_normTrace_evalChebList_sub_le hq hq13 (mulShiftChebList (G 0 1))
  have h10 := abs_normTrace_evalChebList_sub_le hq hq13 (mulShiftChebList (G 1 0))
  have h11 := abs_normTrace_evalChebList_sub_le hq hq13
    (mulShiftChebList (mulShiftChebList (G 1 1)))
  have h22 := hdec (G 2 2) (G 2 2) 1 1 0 (by simp) le_rfl
  have h23 := hdec (G 2 3) (mulShiftChebList (G 2 3))
    (normTrace (diagF K chartShift)) (-(5 / 8)) 14 hD1 (by norm_num)
  have h32 := hdec (G 3 2) (mulShiftChebList (G 3 2))
    (normTrace (diagF K chartShift)) (-(5 / 8)) 14 hD1 (by norm_num)
  have h33 := hdec (G 3 3) (mulShiftChebList (mulShiftChebList (G 3 3)))
    (normTrace (diagF K chartShift * diagF K chartShift)) (89 / 64) 40 hD2 (by norm_num)
  have hsub : normTrace (row12PolyOp K b G) =
      normTrace (row12CompressedRHS K chartShift b) -
        normTrace (row12CompressedLHS K chartShift
          (fun x => evalChebMat4 G (Quartet.vertexV K x))) := by
    rw [row12PolyOp, row12Op, normTrace, normTrace, normTrace, Matrix.trace_sub, sub_div]
  rw [hsub, normTrace_row12CompressedLHS_poly hq hq13 G, row12PolyLimitTrace]
  simp only [abs_one, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 8),
    abs_of_pos (by norm_num : (0 : ℝ) < 89 / 64), mul_zero, add_zero] at h22 h23 h32 h33
  have hre : ∀ r0 r1 a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : ℝ,
      r0 - (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7) -
        (r1 - (b0 + b1 + b2 + b3 + (b4 + b5 + b6 + b7))) =
      (r0 - r1) - ((a0 - b0) + (a1 - b1) + (a2 - b2) + (a3 - b3) +
        (a4 - b4) + (a5 - b5) + (a6 - b6) + (a7 - b7)) := by intros; ring
  have hdist : (1 / 4 : ℝ) * (chebListMean (G 2 2) * 1 + chebListMean (G 2 3) * (-(5 / 8)) +
      chebListMean (G 3 2) * (-(5 / 8)) + chebListMean (G 3 3) * (89 / 64)) =
      (1 / 4) * (chebListMean (G 2 2) * 1) + (1 / 4) * (chebListMean (G 2 3) * (-(5 / 8))) +
      (1 / 4) * (chebListMean (G 3 2) * (-(5 / 8))) +
      (1 / 4) * (chebListMean (G 3 3) * (89 / 64)) := by ring
  rw [hdist, hre]
  have htri : ∀ x y : ℝ, |x - y| ≤ |x| + |y| := fun x y => abs_sub x y
  have hadd8 : ∀ x0 x1 x2 x3 x4 x5 x6 x7 : ℝ,
      |x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7| ≤
        |x0| + |x1| + |x2| + |x3| + |x4| + |x5| + |x6| + |x7| :=
    fun x0 x1 x2 x3 x4 x5 x6 x7 => by
    linarith [abs_add_le (x0 + x1 + x2 + x3 + x4 + x5 + x6) x7,
      abs_add_le (x0 + x1 + x2 + x3 + x4 + x5) x6,
      abs_add_le (x0 + x1 + x2 + x3 + x4) x5, abs_add_le (x0 + x1 + x2 + x3) x4,
      abs_add_le (x0 + x1 + x2) x3, abs_add_le (x0 + x1) x2, abs_add_le x0 x1]
  refine (htri _ _).trans ((add_le_add le_rfl (hadd8 _ _ _ _ _ _ _ _)).trans ?_)
  have hsum : row12PolyTraceErr G / s =
      40 / s + chebListErr (G 0 0) / s + chebListErr (mulShiftChebList (G 0 1)) / s +
        chebListErr (mulShiftChebList (G 1 0)) / s +
        chebListErr (mulShiftChebList (mulShiftChebList (G 1 1))) / s +
        ((1 / 4) * chebListErr (G 2 2) + 3 * (|chebListMean (G 2 2)| + chebListErr (G 2 2))) / s +
        ((1 / 4) * (5 / 8) * chebListErr (G 2 3) +
          (1 / 4) * (|chebListMean (G 2 3)| + chebListErr (G 2 3)) * 14 +
          2 * (|chebListMean (G 2 3)| + chebListErr (G 2 3)) * (5 / 8 + 14) +
          (|chebListMean (mulShiftChebList (G 2 3))| +
            chebListErr (mulShiftChebList (G 2 3)))) / s +
        ((1 / 4) * (5 / 8) * chebListErr (G 3 2) +
          (1 / 4) * (|chebListMean (G 3 2)| + chebListErr (G 3 2)) * 14 +
          2 * (|chebListMean (G 3 2)| + chebListErr (G 3 2)) * (5 / 8 + 14) +
          (|chebListMean (mulShiftChebList (G 3 2))| +
            chebListErr (mulShiftChebList (G 3 2)))) / s +
        ((1 / 4) * (89 / 64) * chebListErr (G 3 3) +
          (1 / 4) * (|chebListMean (G 3 3)| + chebListErr (G 3 3)) * 40 +
          2 * (|chebListMean (G 3 3)| + chebListErr (G 3 3)) * (89 / 64 + 40) +
          (|chebListMean (mulShiftChebList (mulShiftChebList (G 3 3)))| +
            chebListErr (mulShiftChebList (mulShiftChebList (G 3 3))))) / s := by
    unfold row12PolyTraceErr
    ring
  rw [show ((1 / 4) * chebListErr (G 2 2) +
        3 * (|chebListMean (G 2 2)| + chebListErr (G 2 2))) / s =
      ((1 / 4) * 1 * chebListErr (G 2 2) + 2 * (|chebListMean (G 2 2)| + chebListErr (G 2 2)) * 1 +
        (|chebListMean (G 2 2)| + chebListErr (G 2 2))) / s by ring] at hsum
  rw [← hsdef] at hRHS h00 h01 h10 h11
  linarith [hRHS, h00, h01, h10, h11, h22, h23, h32, h33, hsum]

/-- Uniform operator-norm bound on `chartCompressed chartShift b` across all finite fields with
`q ≡ 1 (mod 4)`, giving unconditional `k = 1` and `k = 2` trace bounds. -/
theorem exists_chartCompressed_norm_bound (b : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K]
      (_hq : Fintype.card K % 4 = 1), 13 ≤ Fintype.card K →
      |normTrace (chartCompressed (K := K) chartShift b)| ≤ R ∧
        normTrace (chartCompressed (K := K) chartShift b ^ 2) ≤ R ^ 2 := by
  obtain ⟨G, -, happ⟩ := exists_chebMat4_approx (δ := 1) one_pos
  set R := (row12PolyWord G).opNorm b b + 64 with hRdef
  have hR0 : 0 ≤ R := by
    have := opNorm_nonneg b b (row12PolyWord G)
    linarith
  refine ⟨R, hR0, fun K _ _ _ hq hq13 => ?_⟩
  obtain ⟨_, -, -, hnG⟩ := PolyWord.exists_localOpenLift b b hq (row12PolyWord G)
  rw [chartWordMat_row12PolyWord hq] at hnG
  have hA := chartCompressed_isHermitian hq chartShift b
  have heig : ∀ i, |hA.eigenvalues i| ≤ R := fun i => by
    let v : Spectral.localSet K → ℝ := ⇑(hA.eigenvectorBasis i)
    have hv1 : v ⬝ᵥ v = 1 := by
      have h := hA.eigenvectorBasis.orthonormal.1 i
      rw [EuclideanSpace.norm_eq] at h
      have hsq := congrArg (fun r : ℝ => r ^ 2) h
      rw [Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _), one_pow] at hsq
      simpa [v, dotProduct, sq, Real.norm_eq_abs, sq_abs] using hsq
    have hquad : v ⬝ᵥ chartCompressed (K := K) chartShift b *ᵥ v = hA.eigenvalues i := by
      have hev : chartCompressed (K := K) chartShift b *ᵥ v = hA.eigenvalues i • v := by
        simpa [v] using hA.mulVec_eigenvectorBasis i
      rw [hev, dotProduct_smul, smul_eq_mul, hv1, mul_one]
    have hdiff := abs_quad_row12Op_sub_le hq b
      (G₁ := chartG K) (G₂ := fun x => evalChebMat4 G (Quartet.vertexV K x))
      zero_le_one (fun x a c =>
        happ _ (abs_le.mp (abs_torusVertexV_le_two hq (localToUnit x))) a c) v
    rw [← chartCompressed_eq_row12Op, ← row12PolyOp, mul_one, hv1, mul_one] at hdiff
    have hpoly : |v ⬝ᵥ row12PolyOp K b G *ᵥ v| ≤ (row12PolyWord G).opNorm b b := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (row12PolyOp K b G *ᵥ v)
      have h1 : (v ⬝ᵥ row12PolyOp K b G *ᵥ v) ^ 2 ≤
          (v ⬝ᵥ v) * ((row12PolyOp K b G *ᵥ v) ⬝ᵥ (row12PolyOp K b G *ᵥ v)) := by
        simpa only [dotProduct, sq] using hcs
      have h2 := hnG.2 v
      rw [hv1, one_mul] at h1
      rw [hv1, mul_one] at h2
      have h3 : (v ⬝ᵥ row12PolyOp K b G *ᵥ v) ^ 2 ≤ (row12PolyWord G).opNorm b b ^ 2 :=
        h1.trans h2
      exact abs_le_of_sq_le_sq h3 (opNorm_nonneg b b _)
    have hsplit : v ⬝ᵥ chartCompressed (K := K) chartShift b *ᵥ v =
        v ⬝ᵥ (chartCompressed (K := K) chartShift b - row12PolyOp K b G) *ᵥ v +
          v ⬝ᵥ row12PolyOp K b G *ᵥ v := by
      simp only [sub_mulVec, dotProduct_sub]; ring
    rw [← hquad, hsplit]
    exact (abs_add_le _ _).trans (by linarith)
  have h4 := Spectral.four_mul_card_localSet hq
  have hDpos : (0 : ℝ) < Fintype.card (Spectral.localSet K) := by
    rw [Fintype.card_coe]; exact_mod_cast (show 0 < (Spectral.localSet K).card by omega)
  constructor
  · have htr : normTrace (chartCompressed (K := K) chartShift b) =
        (Fintype.card (Spectral.localSet K) : ℝ)⁻¹ * ∑ i, hA.eigenvalues i := by
      rw [normTrace, div_eq_inv_mul]
      conv_lhs => rw [← specFun_id hA, trace_specFun]
      rfl
    rw [htr, abs_mul, abs_of_pos (inv_pos.mpr hDpos)]
    calc _ ≤ (Fintype.card (Spectral.localSet K) : ℝ)⁻¹ * ∑ i, |hA.eigenvalues i| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hDpos.le)
      _ ≤ (Fintype.card (Spectral.localSet K) : ℝ)⁻¹ * ∑ _i, R :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => heig i) (inv_nonneg.mpr hDpos.le)
      _ = R := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hDpos.ne']
  · have htr2 : normTrace (chartCompressed (K := K) chartShift b ^ 2) =
        (Fintype.card (Spectral.localSet K) : ℝ)⁻¹ * ∑ i, hA.eigenvalues i ^ 2 := by
      rw [normTrace, div_eq_inv_mul]
      conv_lhs => rw [← specFun_id hA, ← specFun_pow, trace_specFun]
      rfl
    rw [htr2]
    calc _ ≤ (Fintype.card (Spectral.localSet K) : ℝ)⁻¹ * ∑ _i, R ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_)
            (inv_nonneg.mpr hDpos.le)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (heig i) 2
      _ = R ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hDpos.ne']

end Row12LowMoments

/-! ## Section 7: Table 1 cascade (Rows 5–12 from Row 12 `< 5 / 8`) -/

section Table1Cascade

/-- Monotonicity of `paleyCliqueConst < c`: Row 12 (`5 / 8`) implies every bound `c ≥ 5 / 8`. -/
theorem paleyCliqueConst_lt_of_fiveEighths_le {c : ℝ} (hc : 5 / 8 ≤ c)
    (h : paleyCliqueConst < ((5 / 8 : ℝ) : EReal)) :
    paleyCliqueConst < ((c : ℝ) : EReal) :=
  h.trans_le (EReal.coe_le_coe_iff.mpr hc)

/-- Row 11 (`0.63299`) from Row 12 (`5 / 8`). -/
theorem row11_of_row12 (h : paleyCliqueConst < ((5 / 8 : ℝ) : EReal)) :
    paleyCliqueConst < ((63299 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_of_fiveEighths_le (by norm_num) h

/-- Row 10 (`0.64180`) from Row 12 (`5 / 8`). -/
theorem row10_of_row12 (h : paleyCliqueConst < ((5 / 8 : ℝ) : EReal)) :
    paleyCliqueConst < ((64180 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_of_fiveEighths_le (by norm_num) h

/-- Row 9 (`0.65785`) from Row 12 (`5 / 8`). -/
theorem row9_of_row12 (h : paleyCliqueConst < ((5 / 8 : ℝ) : EReal)) :
    paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_of_fiveEighths_le (by norm_num) h

/-- Row 8 (`0.66195`) from Row 12 (`5 / 8`). -/
theorem row8_of_row12 (h : paleyCliqueConst < ((5 / 8 : ℝ) : EReal)) :
    paleyCliqueConst < ((66195 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_of_fiveEighths_le (by norm_num) h

/-- Row 7 (`0.66605`) from Row 12 (`5 / 8`). -/
theorem row7_of_row12 (h : paleyCliqueConst < ((5 / 8 : ℝ) : EReal)) :
    paleyCliqueConst < ((66605 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_of_fiveEighths_le (by norm_num) h

/-- Row 6 (`0.68030`) from Row 12 (`5 / 8`). -/
theorem row6_of_row12 (h : paleyCliqueConst < ((5 / 8 : ℝ) : EReal)) :
    paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_of_fiveEighths_le (by norm_num) h

/-- Row 5 (`0.68634297`) from Row 12 (`5 / 8`). -/
theorem row5_of_row12 (h : paleyCliqueConst < ((5 / 8 : ℝ) : EReal)) :
    paleyCliqueConst < ((68634297 / 100000000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_of_fiveEighths_le (by norm_num) h

/-- Combined Table 1 cascade: `paleyCliqueConst < 5 / 8` gives the decimal bounds for Rows 5
through 12 at once (including the `0.66066` / `0.66936` checkpoints; Row 5 is stated in decimal
form, without the radical conjunction of its frozen anchor). -/
theorem rows5To12_of_row12 (h : paleyCliqueConst < ((5 / 8 : ℝ) : EReal)) :
    paleyCliqueConst < ((68634297 / 100000000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((66936 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((66605 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((66195 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((66066 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((64180 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((63299 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) :=
  ⟨row5_of_row12 h, row6_of_row12 h, paleyCliqueConst_lt_of_fiveEighths_le (by norm_num) h,
    row7_of_row12 h, row8_of_row12 h, paleyCliqueConst_lt_of_fiveEighths_le (by norm_num) h,
    row9_of_row12 h, row10_of_row12 h, row11_of_row12 h, h⟩

/-- Rows 5–12 from prime-uniform shifted moments of `chartCompressed chartShift b`. -/
theorem rows5To12_of_primeUniform_shiftedMoments {b : ℝ}
    (h : PrimeUniformRow12ShiftedMoments b) :
    paleyCliqueConst < ((68634297 / 100000000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((66936 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((66605 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((66195 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((66066 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((64180 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((63299 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) :=
  rows5To12_of_row12 (paleyCliqueConst_lt_fiveEighths_of_primeUniform_shiftedMoments h)

/-- Rows 5–12 from prime-uniform open-path moments of a single dominating polynomial approximant. -/
theorem rows5To12_of_openCombo_moments {b M : ℝ} (hM : 0 ≤ M) {G : ChebMat4}
    (hGsym : ∀ a b, G a b = G b a)
    (hdom : ∀ t ∈ Set.Icc (-2 : ℝ) 2, (evalChebMat4 G t - row12G t).PosSemidef)
    (h : Row12OpenComboShiftMoments b M M G) :
    paleyCliqueConst < ((68634297 / 100000000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((66936 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((66605 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((66195 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((66066 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((64180 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((63299 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) :=
  rows5To12_of_row12 (paleyCliqueConst_lt_fiveEighths_of_openCombo_moments hM hGsym hdom h)

end Table1Cascade

end Paley.FreeProb.Row12FromOpenWordBridge
