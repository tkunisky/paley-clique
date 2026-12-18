/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ReducedSourceOpenWordBridge
public import Paley.FreeProb.Row12IndependentMarkBridge
public import Paley.FreeProb.Row10AndRow7OpenWordBridge
public import Paley.FreeProb.ChartToOpenPathComparison

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chebyshev-`U` expansion and finite-field chart-operator trace bridge for `0.59395`

This module bridges `FinalPolynomialSourceInput` of `Paley.Higher.FinalReducedSourceOpenWordBridge`
directly to Chebyshev-`U` (`U_m(t / 2)`) chart-operator traces on `G_p`, matching the exact
`OpenLetter.ordinary (m + 1)` generator alphabet of `ChartToOpenPathComparison` and the
open-path cancellation framework.

## 1. Chebyshev-`U` matrix polynomials and uniform upper envelopes

* `ChebMat d` represents a `d × d` matrix polynomial in the rescaled Chebyshev-`U` basis
 `chebUHalf m t = U_m(t / 2)`, with evaluation `ChebMat.eval C t = ∑ m ≤ C.deg, U_m(t / 2) • C_m`
 and direct `PolyWord` / `chebComboWord` realization on `ChartMat K`
 (`ChebMat.chartWordMat_chebComboWord_toChebList`).
* Exact bidirectional basis conversion between `MatrixPoly d` and `ChebMat d` preserving symmetry
 (`exists_chebMat_eq_matrixPoly`, `exists_matrixPoly_eq_chebMat`).
* Unconditional `ε`-tight symmetric Chebyshev-`U` upper envelopes on `[-2, 2]` for
 `mega9InteriorMat`, `mega9DeviationMat`, `mega9ExteriorMat`
 (`exists_mega9Energy_cheb_upper_envelope`) and for the full `9 × 9` kernel `mega9Kernel`
 (`exists_mega9Kernel_cheb_upper_envelope`).
* Purely Chebyshev chart energy `chebChartEnergy C_I C_D C_E S c`, exact upper-envelope comparison
 `totalChartEnergy_le_chebChartEnergy`, tightness `chebChartEnergy_le_totalChartEnergy_add`, and
 exact mode expansion `chebChartEnergy_eq_cheb_sums`.

## 2. Explicit Chebyshev-`U` modes: uniform Hasse bounds and exact low-degree identities

For every degree `m : ℕ` and every prime clique `S ⊆ ℙ¹(ZMod p)` (`p ≡ 1 (mod 4)`, `4 ≤ |S|`):

* **Interior and deviation modes (`quartetChebMode`, `deviationChebMode`)**:
 - Uniform Hasse–Chebyshev bounds `|quartetChebMode S c m a b| ≤ (m + 1) (1 + cliqueM c)^2` and
 `|deviationChebMode S c m a b| ≤ (m + 1) (4 * cliqueM c^2)` (`abs_quartetChebMode_le`,
 `abs_deviationChebMode_le`).
 - Exact `S₄`-symmetry and Pythagorean triple-average identities for EVERY degree `m : ℕ`:
 `quartetChebMode_zero_zero_eq_tripleAvg`, `quartetChebMode_zero_succ_eq_tripleAvg`, and
 `quartetChebMode_add_deviationChebMode_eq_tripleAvg`.
 - Exact degree-`0` identities and unconditional limit to `tr.m 2`
 (`quartetChebMode_zero_zero_zero`, `quartetChebMode_zero_add_deviationChebMode_zero_eq`,
 `quartetChebMode_zero_one_one_add_dev_zero_eq`,
 `quartetChebMode_zero_one_one_add_dev_zero_tendsto`,
 `sum_quartetChebMode_zero_diag_le`, `sum_deviationChebMode_zero_diag_le`).
* **Exterior modes (`extChebMode`)**:
 - Uniform Hasse–Chebyshev bound `|extChebMode S c m a b| ≤ (m + 1) (1 + cliqueM c)^2`
 (`abs_extChebMode_le`).
 - Exact `m = 0, a = 0, b = 0` identity `(1 - c_p² + 3 H₄) / 4` and unconditional limit to
 `(1 - c² + 3 tr.m 1) / 4` (`extChebMode_zero_zero_zero`,
 `extChebMode_zero_zero_zero_tendsto`).
 - Exact `m = 1, a = 0, b = 0` identity `exteriorMeanModel S` and unconditional limit to `tr.m 57`
 (`extChebMode_one_zero_zero`, `extChebMode_one_zero_zero_tendsto`).
 - Exact `m = 0, a = 0, b = r + 1` formula (`extChebMode_zero_zero_wHi`).
 - Quantitative `O((m + 1) / √n)` `LastCross.pairMean` comparison at `a = 0, b = 4` for ALL
 `m : ℕ` (`abs_extChebMode_zero_four_sub_pairMean_le`).

## 3. Exact finite-field operator realization via `evalOpenPath K hq [.ordinary (m + 1)]`

For every finite field `K` with `|K| ≡ 1 (mod 4)`, every clique `S` (`4 ≤ |S|`), and every
degree `m : ℕ`:

* Pointwise identification of both `chebUHalf m (Quartet.quartetV K T.1 T.2.1 T.2.2 a)` (for
 interior points `a ∈ rest S T`) and `chebUHalf m (TwoCopies.outside T.1 T.2.1 T.2.2 z)` (for
 surviving exterior points `z ∈ Sᶜ`) with the diagonal entry
 `evalOpenPath K hq [.ordinary (m + 1)] (localToUnit x) (localToUnit x)`
 (`chebUHalf_quartetV_eq_evalOpenPath`, `chebUHalf_outside_eq_evalOpenPath`).
* Exact bilinear realization of `quartetChebMode`, `deviationChebMode`, and `extChebMode` as
 `orderedTriples S` averages of `⟨Eᵀ f_T, evalOpenPath K hq [.ordinary (m + 1)] (Eᵀ g_T)⟩`
 (`quartetChebMode_eq_evalOpenPath`, `deviationChebMode_eq_evalOpenPath`,
 `extChebMode_eq_evalOpenPath_of_ne_zero_zero`, `extChebMode_zero_zero_eq_evalOpenPath_add`).
 Over prime fields `ZMod p` (`p ≡ 1 (mod 4)`), the coincidence-triple remainder at `(0, 0)` is
 bounded unconditionally by `3 (m + 1) / |S|` (`abs_extChebModeCoinc_le`).
* Exact identification of the signed exterior chart vectors:
 `w₀^signed(x) = √((|S| - 3) / |S|) (X *ᵥ v_T)(x) + 3 / √(|S| |K|)` (`extSignedChartVec_zero_eq`),
 together with `X *ᵥ (D_r *ᵥ v_T)` (`extSignedChartVec_wHi_eq`) and `(X * X) *ᵥ v_T`
 (`extSignedChartVec_four_eq`), plus collapse of `quartetChebMode` at `(0, 0)`, `(0, r + 1)`, and
 `quartet + deviation` at `(r + 1, s + 1)` directly to `⟨Eᵀ v_T, evalOpenPath [.ordinary (m + 1)]
 (Eᵀ v_T)⟩`.

## 4. Lossless `FinalChebyshevChartTraceInput` interface and `Paley.main` (`0.59395`)

* `ChebyshevChartTraceBound a p H tr` and `FinalChebyshevChartTraceInput` express the entire source
 bound purely in terms of symmetric `ChebMat` envelopes `(C_I, C_D, C_E)` and the explicit
 Chebyshev-`U` modes `quartetChebMode`, `deviationChebMode`, `extChebMode`.
* Exact lossless equivalences `finalChebyshevChartTraceInput_iff_polynomialSourceInput` and
 `finalChebyshevChartTraceInput_iff_singleScalarSourceInput`.
* Direct wiring to `main_of_chebyshevChartTraceInput` (matching `@Paley.main` by `rfl`),
 `cliqueBound_c59395_of_chebyshevChartTraceInput`, `table1_cascade_of_chebyshevChartTraceInput`,
 and `row12_of_chebyshevChartTraceInput`.

## What remains open

All Chebyshev-`U` basis conversions, uniform upper-envelope theorems, uniform Hasse–Chebyshev
`L²` bounds, low-degree identities and limits (`m = 0, 1`, `LastCross`), exact
`evalOpenPath [.ordinary (m + 1)]` operator realizations, and lossless equivalences in this module
are proved unconditionally. `FinalChebyshevChartTraceInput` itself remains the open arithmetic and
operator-comparison hypothesis, where the open-path, marginal-law, and chart-transfer theorems
enter.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Higher.FinalChebyshevChartTraceBridge

open Filter Finset Matrix Polynomial Topology
open Paley.Spectral Paley.Tree Paley.Higher.Exterior
open Paley.Higher.FinalReducedSourceOpenWordBridge
open Paley.Higher.FinalHigherExteriorCoordsConstruction
open Paley.Higher.FinalCliqueFiniteFieldChartConstruction
open Paley.Higher.FinalFiniteFieldSpectralLimitBridge
open Paley.Higher.FinalStrictCompactnessRepair
open Paley.Higher.FinalOpenPathChartBridge
open Paley.Higher.FinalChartCoreAndRoundingBridge
open Paley.Higher.FinalBoxBoundsAndExteriorReduction
open Paley.Higher.FinalConcreteBoxes Paley.Higher.FinalExteriorDischarge
open Paley.Higher.FinalResidualBridge Paley.Higher.FinalSlotIdentification
open Paley.Higher.FinalCliqueChartBridge Paley.Higher.FinalAssembly
open Paley.Higher.FiniteFieldAnova Paley.Higher.SignedChainBridge
open Paley.FreeProb Paley.FreeProb.FiveFaceCliqueBridge
open Paley.FreeProb.AmalgamatedCentering
open Paley.FreeProb.ChartToOpenPathComparison
open Paley.FreeProb.Row10AndRow7OpenWordBridge
open Paley.FreeProb.Row12IndependentMarkBridge
open Paley.FreeProb.Row12SpectralTailAndAnchorBridge
open Paley.FreeProb.CliqueFrameArithmeticBridge
open Paley.Arithmetic.AppendixAAdmissible
open scoped BigOperators Polynomial

/-! ## Section 1: Chebyshev-`U` matrix polynomials and uniform upper envelopes -/

section ChebMatrixPoly

theorem chebUHalf_zero (t : ℝ) : chebUHalf 0 t = 1 := by
  simp [chebUHalf]

theorem chebUHalf_one (t : ℝ) : chebUHalf 1 t = t := by
  simp [chebUHalf, Polynomial.Chebyshev.U_one]
  ring

theorem chebUHalf_two (t : ℝ) : chebUHalf 2 t = t ^ 2 - 1 := by
  have h := Polynomial.Chebyshev.U_add_two ℝ (0 : ℤ)
  have hcast : ((2 : ℕ) : ℤ) = (0 : ℤ) + 2 := by norm_num
  rw [chebUHalf, hcast, h]
  simp [Polynomial.Chebyshev.U_one]
  ring

theorem chebUHalf_three (t : ℝ) : chebUHalf 3 t = t ^ 3 - 2 * t := by
  have h2 := chebUHalf_two t
  have h1 := chebUHalf_one t
  have h := Polynomial.Chebyshev.U_add_two ℝ (1 : ℤ)
  have hcast : ((3 : ℕ) : ℤ) = (1 : ℤ) + 2 := by norm_num
  rw [chebUHalf, hcast, h]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  change 2 * (t / 2) * chebUHalf 2 t - chebUHalf 1 t = _
  rw [h2, h1]
  ring

/-- Uniform Chebyshev-`U` bound `|U_m(t / 2)| ≤ m + 1` on `[-2, 2]`. -/
theorem abs_chebUHalf_le (m : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-2 : ℝ) 2) :
    |chebUHalf m t| ≤ (m : ℝ) + 1 := by
  have hhalf : |t / 2| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  simpa only [chebUHalf, Nat.cast_add, Nat.cast_one] using abs_chebyshev_U_eval_le m hhalf

/-- A `d × d` real matrix polynomial in the rescaled Chebyshev-`U` basis `U_m(t / 2)` of degree at
most `deg`. -/
structure ChebMat (d : ℕ) where
  deg : ℕ
  coeff : ℕ → Square d

namespace ChebMat

/-- Pointwise evaluation `∑ m ≤ C.deg, U_m(t / 2) • C.coeff m` of a Chebyshev-`U` matrix
polynomial. -/
def eval {d : ℕ} (C : ChebMat d) (t : ℝ) : Square d :=
  ∑ m ∈ Finset.range (C.deg + 1), chebUHalf m t • C.coeff m

/-- Symmetry predicate for a Chebyshev-`U` matrix polynomial: every coefficient matrix is
symmetric. -/
def IsSymm {d : ℕ} (C : ChebMat d) : Prop :=
  ∀ m, (C.coeff m)ᵀ = C.coeff m

theorem eval_apply {d : ℕ} (C : ChebMat d) (t : ℝ) (a b : Fin d) :
    C.eval t a b = ∑ m ∈ Finset.range (C.deg + 1), C.coeff m a b * chebUHalf m t := by
  simp only [eval, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]

theorem eval_isSymm {d : ℕ} {C : ChebMat d} (hC : C.IsSymm) (t : ℝ) :
    (C.eval t)ᵀ = C.eval t := by
  ext a b
  simp only [Matrix.transpose_apply, eval_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hm : C.coeff m b a = C.coeff m a b := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (hC m) a) b
  rw [hm]

/-- Entrywise `List (ℝ × ℕ)` representation matching `Row10AndRow7OpenWordBridge.chebComboWord`
(where index `m + 1` represents `U_m(t / 2)` and `OpenLetter.ordinary (m + 1)`). -/
def toChebList {d : ℕ} (C : ChebMat d) (a b : Fin d) : List (ℝ × ℕ) :=
  (List.range (C.deg + 1)).map fun m => (C.coeff m a b, m + 1)

theorem toChebList_symm {d : ℕ} {C : ChebMat d} (hC : C.IsSymm) (a b : Fin d) :
    C.toChebList a b = C.toChebList b a := by
  simp only [toChebList]
  refine List.map_congr_left fun m _ => ?_
  have hm : C.coeff m a b = C.coeff m b a := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (hC m) b) a
  rw [hm]

/-- Exact `PolyWord` realization of every `(a, b)` entry of `C : ChebMat d` on `ChartMat K`
via `Row10AndRow7OpenWordBridge.chebComboWord`. -/
theorem chartWordMat_chebComboWord_toChebList {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {d : ℕ} (β₀ β₁ : ℝ) (C : ChebMat d) (a b : Fin d) :
    chartWordMat K β₀ β₁ (chebComboWord (C.toChebList a b)).toChartWord =
      Matrix.diagonal (fun x => C.eval (Quartet.vertexV K x) a b) := by
  rw [chartWordMat_chebComboWord]
  have hsum : ∀ n : ℕ,
      (((List.range n).map fun m => (C.coeff m a b, m + 1)).map
          fun t => t.1 • chartCheb K t.2).sum =
        Matrix.diagonal fun x =>
          ∑ m ∈ Finset.range n, C.coeff m a b * chebUHalf m (Quartet.vertexV K x) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.map_append,
        List.map_singleton, List.sum_append, List.sum_singleton, ih]
      ext x y
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, chartCheb, diagF,
        chebUHalf, smul_eq_mul, Finset.sum_range_succ, Nat.add_sub_cancel]
      split_ifs <;> ring
  have h := hsum (C.deg + 1)
  simpa only [toChebList, C.eval_apply] using h

end ChebMat

/-- The monic degree-`n` polynomial realizing `t ↦ chebUHalf n t = U_n(t / 2)`. -/
theorem exists_monic_chebU_half (n : ℕ) :
    ∃ q : ℝ[X], q.Monic ∧ q.natDegree = n ∧ ∀ t : ℝ, q.eval t = chebUHalf n t := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      refine ⟨1, Polynomial.monic_one, Polynomial.natDegree_one, fun t => ?_⟩
      simp [chebUHalf_zero]
    | 1 =>
      refine ⟨Polynomial.X, Polynomial.monic_X, Polynomial.natDegree_X, fun t => ?_⟩
      simp [chebUHalf_one]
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
      · have hU := Polynomial.Chebyshev.U_add_two ℝ (k : ℤ)
        have hcast : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
        have hcast1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
        rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, he₁, he₀]
        simp only [chebUHalf, hcast, hU, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_ofNat, Polynomial.eval_X, hcast1]
        ring

/-- Every real polynomial `p : ℝ[X]` expands uniquely in the Chebyshev-`U` basis `chebUHalf m t`
with coefficients vanishing above `p.natDegree`. -/
theorem exists_chebCoeffs_eq_poly (p : ℝ[X]) :
    ∃ c : ℕ → ℝ, (∀ m, p.natDegree < m → c m = 0) ∧
      ∀ t : ℝ, ∑ m ∈ Finset.range (p.natDegree + 1), c m * chebUHalf m t = p.eval t := by
  suffices ∀ n : ℕ, ∀ p : ℝ[X], p.natDegree ≤ n →
      ∃ c : ℕ → ℝ, (∀ m, p.natDegree < m → c m = 0) ∧
        ∀ t : ℝ, ∑ m ∈ Finset.range (p.natDegree + 1), c m * chebUHalf m t = p.eval t from
    this p.natDegree p le_rfl
  intro n
  induction n with
  | zero =>
    intro p hp
    have hd0 : p.natDegree = 0 := Nat.le_zero.mp hp
    refine ⟨fun m => if m = 0 then p.coeff 0 else 0,
      fun m hm => ite_eq_right (by omega), fun t => ?_⟩
    rw [hd0, Finset.sum_range_one]
    simp only [↓reduceIte, chebUHalf_zero, mul_one]
    conv_rhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.eval_C]
  | succ n ih =>
    intro p hp
    by_cases hdeg : p.natDegree ≤ n
    · exact ih p hdeg
    have heq : p.natDegree = n + 1 := by omega
    obtain ⟨q, hmq, hdq, hqeval⟩ := exists_monic_chebU_half (n + 1)
    set lc := p.leadingCoeff
    set r := p - Polynomial.C lc * q
    have hlt : r.natDegree ≤ n := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro m hm
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      by_cases hmn : m = n + 1
      · subst hmn
        have hp_lc : p.coeff (n + 1) = lc := by rw [← heq]; rfl
        have hq_lc : q.coeff (n + 1) = 1 := by rw [← hdq]; exact hmq.leadingCoeff
        rw [hp_lc, hq_lc, mul_one, sub_self]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, sub_zero]
    obtain ⟨cr, hcr0, hcreval⟩ := ih r hlt
    refine ⟨fun m => if m = n + 1 then lc else cr m, fun m hm => ?_, fun t => ?_⟩
    · dsimp only
      rw [ite_eq_right (by omega)]
      exact hcr0 m (by omega)
    · rw [heq, Finset.sum_range_succ]
      dsimp only
      rw [ite_eq_left rfl]
      have hprefix : ∑ m ∈ Finset.range (n + 1), (if m = n + 1 then lc else cr m) * chebUHalf m t =
          ∑ m ∈ Finset.range (r.natDegree + 1), cr m * chebUHalf m t := by
        have hsub : Finset.range (r.natDegree + 1) ⊆ Finset.range (n + 1) :=
          Finset.range_mono (by omega)
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun m hm => ?_
          rw [Finset.mem_range] at hm
          rw [ite_eq_right (by omega)]
        · intro m hm hmr
          rw [Finset.mem_range] at hm hmr
          rw [ite_eq_right (by omega), hcr0 m (by omega), zero_mul]
      rw [hprefix, hcreval t]
      have hq' : chebUHalf (n + 1) t = q.eval t := (hqeval t).symm
      rw [hq']
      simp only [r, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
      ring

private def polyChebCoeff (p : ℝ[X]) : ℕ → ℝ :=
  Classical.choose (exists_chebCoeffs_eq_poly p)

private lemma polyChebCoeff_eq_zero (p : ℝ[X]) {m : ℕ} (hm : p.natDegree < m) :
    polyChebCoeff p m = 0 :=
  (Classical.choose_spec (exists_chebCoeffs_eq_poly p)).1 m hm

private lemma sum_polyChebCoeff_eq (p : ℝ[X]) {N : ℕ} (hN : p.natDegree ≤ N) (t : ℝ) :
    ∑ m ∈ Finset.range (N + 1), polyChebCoeff p m * chebUHalf m t = p.eval t := by
  have hsub : Finset.range (p.natDegree + 1) ⊆ Finset.range (N + 1) :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · exact (Classical.choose_spec (exists_chebCoeffs_eq_poly p)).2 t
  · intro m _ hmp
    rw [Finset.mem_range] at hmp
    rw [polyChebCoeff_eq_zero p (by omega), zero_mul]

/-- **Exact basis conversion (`MatrixPoly d → ChebMat d`)**: every `d × d` matrix polynomial `P`
equals a `ChebMat d` pointwise on `ℝ`, preserving symmetry (`Pᵀ = P → C.IsSymm`). -/
theorem exists_chebMat_eq_matrixPoly {d : ℕ} (P : MatrixPoly d) :
    ∃ C : ChebMat d, (Pᵀ = P → C.IsSymm) ∧ ∀ t : ℝ, C.eval t = evalMatrixPoly P t := by
  let N : ℕ := Finset.univ.sup fun ij : Fin d × Fin d => (P ij.1 ij.2).natDegree
  let C : ChebMat d := ⟨N, fun m => Matrix.of fun a b => polyChebCoeff (P a b) m⟩
  refine ⟨C, fun hsym m => ?_, fun t => ?_⟩
  · ext a b
    have hab : P b a = P a b := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hsym a) b
    simp [C, hab]
  · ext a b
    rw [C.eval_apply]
    have hle : (P a b).natDegree ≤ N :=
      Finset.le_sup (f := fun ij : Fin d × Fin d => (P ij.1 ij.2).natDegree)
        (Finset.mem_univ (a, b))
    exact sum_polyChebCoeff_eq (P a b) hle t

/-- **Exact reverse basis conversion (`ChebMat d → MatrixPoly d`)**: every `ChebMat d` equals a
`MatrixPoly d` pointwise on `ℝ`, preserving symmetry (`C.IsSymm → Pᵀ = P`). -/
theorem exists_matrixPoly_eq_chebMat {d : ℕ} (C : ChebMat d) :
    ∃ P : MatrixPoly d, (C.IsSymm → Pᵀ = P) ∧ ∀ t : ℝ, evalMatrixPoly P t = C.eval t := by
  let q : ℕ → ℝ[X] := fun m => Classical.choose (exists_monic_chebU_half m)
  have hq : ∀ m t, (q m).eval t = chebUHalf m t :=
    fun m t => (Classical.choose_spec (exists_monic_chebU_half m)).2.2 t
  let P : MatrixPoly d := Matrix.of fun a b =>
    (∑ m ∈ Finset.range (C.deg + 1), Polynomial.C (C.coeff m a b) * q m : ℝ[X])
  refine ⟨P, fun hsym => ?_, fun t => ?_⟩
  · refine Matrix.ext fun a b => ?_
    simp only [P, Matrix.transpose_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hm : C.coeff m b a = C.coeff m a b := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun (hsym m) a) b
    rw [hm]
  · ext a b
    rw [C.eval_apply]
    simp only [evalMatrixPoly, P, Matrix.of_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, hq]

/-- Predicate that a `ChebMat d` is a pointwise Loewner upper envelope of `M` on `[-2, 2]`. -/
def IsChebUpperEnvelope {d : ℕ} (M : ℝ → Square d) (C : ChebMat d) : Prop :=
  ∀ t ∈ Set.Icc (-2 : ℝ) 2, ∀ u : Fin d → ℝ, u ⬝ᵥ M t *ᵥ u ≤ u ⬝ᵥ C.eval t *ᵥ u

/-- Predicate that a `ChebMat d` is a pointwise `ε`-tight upper envelope of `M` on `[-2, 2]`:
`uᵀ M(t) u ≤ uᵀ C.eval(t) u ≤ uᵀ M(t) u + ε ‖u‖₂²`. -/
def IsEpsChebUpperEnvelope {d : ℕ} (M : ℝ → Square d) (C : ChebMat d) (ε : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (-2 : ℝ) 2, ∀ u : Fin d → ℝ,
    u ⬝ᵥ M t *ᵥ u ≤ u ⬝ᵥ C.eval t *ᵥ u ∧
    u ⬝ᵥ C.eval t *ᵥ u ≤ u ⬝ᵥ M t *ᵥ u + ε * sqNorm u

theorem IsEpsChebUpperEnvelope.toUpper {d : ℕ} {M : ℝ → Square d} {C : ChebMat d} {ε : ℝ}
    (h : IsEpsChebUpperEnvelope M C ε) : IsChebUpperEnvelope M C :=
  fun t ht u => (h t ht u).1

/-- **Unconditional uniform Chebyshev-`U` upper-envelope theorem**: every `ContinuousOn` matrix
function `M : ℝ → Square d` on `[-2, 2]` admits for every `ε > 0` a symmetric `C : ChebMat d`
satisfying `uᵀ M(t) u ≤ uᵀ C.eval(t) u ≤ uᵀ M(t) u + ε ‖u‖₂²` on `[-2, 2]`. -/
theorem exists_chebMat_upper_envelope {d : ℕ} {M : ℝ → Square d}
    (hM : ContinuousOn M (Set.Icc (-2 : ℝ) 2)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ChebMat d, C.IsSymm ∧ IsEpsChebUpperEnvelope M C ε := by
  obtain ⟨P, hPsym, hP⟩ := exists_matrixPoly_upper_envelope hM hε
  obtain ⟨C, hCsym, hCeq⟩ := exists_chebMat_eq_matrixPoly P
  refine ⟨C, hCsym hPsym, fun t ht u => ?_⟩
  rw [hCeq t]
  exact hP t ht u

/-- **Unconditional Chebyshev-`U` upper-envelope existence for all three `mega9Energy` blocks**
(`mega9InteriorMat`, `mega9DeviationMat`, `mega9ExteriorMat`) on `[-2, 2]`. -/
theorem exists_mega9Energy_cheb_upper_envelope {p : Mega9OuterParams}
    (hV : ∀ s ∈ Set.Icc (-1 : ℝ) 1, (p.V s).PosDef) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C_I : ChebMat 4) (C_D : ChebMat 3) (C_E : ChebMat 5),
      C_I.IsSymm ∧ C_D.IsSymm ∧ C_E.IsSymm ∧
      IsEpsChebUpperEnvelope (mega9InteriorMat p) C_I ε ∧
      IsEpsChebUpperEnvelope (mega9DeviationMat p) C_D ε ∧
      IsEpsChebUpperEnvelope (mega9ExteriorMat p) C_E ε := by
  obtain ⟨C_I, hIs, hI⟩ := exists_chebMat_upper_envelope (continuousOn_mega9InteriorMat hV) hε
  obtain ⟨C_D, hDs, hD⟩ := exists_chebMat_upper_envelope (continuousOn_mega9DeviationMat hV) hε
  obtain ⟨C_E, hEs, hE⟩ := exists_chebMat_upper_envelope (continuousOn_mega9ExteriorMat hV) hε
  exact ⟨C_I, C_D, C_E, hIs, hDs, hEs, hI, hD, hE⟩

/-- Unconditional existence of `ε`-tight symmetric `9 × 9` Chebyshev-`U` upper envelopes for
`mega9Kernel p` on `[-2, 2]`. -/
theorem exists_mega9Kernel_cheb_upper_envelope {p : Mega9OuterParams}
    (hV : ∀ s ∈ Set.Icc (-1 : ℝ) 1, (p.V s).PosDef) {ε : ℝ} (hε : 0 < ε) :
    ∃ C_K : ChebMat 9, C_K.IsSymm ∧ IsEpsChebUpperEnvelope (mega9Kernel p) C_K ε :=
  exists_chebMat_upper_envelope (continuousOn_mega9Kernel hV) hε

/-- Purely Chebyshev-`U` finite-field chart energy built from `(C_I, C_D, C_E)`. -/
def chebChartEnergy {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (C_I : ChebMat 4) (C_D : ChebMat 3) (C_E : ChebMat 5)
    (S : Finset (Option K)) (c : ℝ) : ℝ :=
  let y := quadY (cliqueTripleVec S c)
  let d := quadD (cliqueTripleVec S c)
  let w := cliqueExtVec S c
  (∑ q : quartetIndex S, quartetWeight S q *
    (mega9Lift (y q) ⬝ᵥ C_I.eval (quartetVal q) *ᵥ mega9Lift (y q))) +
  (∑ q : quartetIndex S, quartetWeight S q *
    (d q ⬝ᵥ C_D.eval (quartetVal q) *ᵥ d q)) +
  (∑ j : extIndex S, extWeight S j *
    (w j ⬝ᵥ C_E.eval (extVal j) *ᵥ w j))

theorem chebChartEnergy_eq_polyChartEnergy {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {C_I : ChebMat 4} {C_D : ChebMat 3} {C_E : ChebMat 5}
    {P_I : MatrixPoly 4} {P_D : MatrixPoly 3} {P_E : MatrixPoly 5}
    (hI : ∀ t, C_I.eval t = evalMatrixPoly P_I t)
    (hD : ∀ t, C_D.eval t = evalMatrixPoly P_D t)
    (hE : ∀ t, C_E.eval t = evalMatrixPoly P_E t)
    (S : Finset (Option K)) (c : ℝ) :
    chebChartEnergy C_I C_D C_E S c = polyChartEnergy P_I P_D P_E S c := by
  simp only [chebChartEnergy, polyChartEnergy, hI, hD, hE]

/-- Unconditional finite-field upper-envelope comparison `totalChartEnergy ≤ chebChartEnergy`. -/
theorem totalChartEnergy_le_chebChartEnergy {p₀ : ℕ} [Fact p₀.Prime] (hp4 : p₀ % 4 = 1)
    {p : Mega9OuterParams} {C_I : ChebMat 4} {C_D : ChebMat 3} {C_E : ChebMat 5}
    (hI : IsChebUpperEnvelope (mega9InteriorMat p) C_I)
    (hD : IsChebUpperEnvelope (mega9DeviationMat p) C_D)
    (hE : IsChebUpperEnvelope (mega9ExteriorMat p) C_E)
    (S : Finset (Option (ZMod p₀))) (c : ℝ) :
    totalChartEnergy p S c ≤ chebChartEnergy C_I C_D C_E S c := by
  obtain ⟨P_I, _, hPI⟩ := exists_matrixPoly_eq_chebMat C_I
  obtain ⟨P_D, _, hPD⟩ := exists_matrixPoly_eq_chebMat C_D
  obtain ⟨P_E, _, hPE⟩ := exists_matrixPoly_eq_chebMat C_E
  rw [chebChartEnergy_eq_polyChartEnergy (fun t => (hPI t).symm) (fun t => (hPD t).symm)
    (fun t => (hPE t).symm)]
  exact totalChartEnergy_le_polyChartEnergy hp4
    (fun t ht u => by rw [hPI t]; exact hI t ht u)
    (fun t ht u => by rw [hPD t]; exact hD t ht u)
    (fun t ht u => by rw [hPE t]; exact hE t ht u) S c

/-- Unconditional quantitative tightness of `chebChartEnergy` for `ε`-tight Chebyshev envelopes. -/
theorem chebChartEnergy_le_totalChartEnergy_add {p₀ : ℕ} [Fact p₀.Prime] (hp4 : p₀ % 4 = 1)
    {p : Mega9OuterParams} {C_I : ChebMat 4} {C_D : ChebMat 3} {C_E : ChebMat 5} {ε : ℝ}
    (hε : 0 ≤ ε)
    (hI : IsEpsChebUpperEnvelope (mega9InteriorMat p) C_I ε)
    (hD : IsEpsChebUpperEnvelope (mega9DeviationMat p) C_D ε)
    (hE : IsEpsChebUpperEnvelope (mega9ExteriorMat p) C_E ε)
    {S : Finset (Option (ZMod p₀))}
    (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR (ZMod p₀) a b = 1) (hS : 4 ≤ S.card) (c : ℝ) :
    chebChartEnergy C_I C_D C_E S c ≤ totalChartEnergy p S c + ε * chartTotalL2Bound c := by
  obtain ⟨P_I, _, hPI⟩ := exists_matrixPoly_eq_chebMat C_I
  obtain ⟨P_D, _, hPD⟩ := exists_matrixPoly_eq_chebMat C_D
  obtain ⟨P_E, _, hPE⟩ := exists_matrixPoly_eq_chebMat C_E
  rw [chebChartEnergy_eq_polyChartEnergy (fun t => (hPI t).symm) (fun t => (hPD t).symm)
    (fun t => (hPE t).symm)]
  exact polyChartEnergy_le_totalChartEnergy_add hp4 hε
    (fun t ht u => by rw [hPI t]; exact hI t ht u)
    (fun t ht u => by rw [hPD t]; exact hD t ht u)
    (fun t ht u => by rw [hPE t]; exact hE t ht u) hcl hS c

end ChebMatrixPoly

/-! ## Section 2: Explicit Chebyshev-`U` modes, uniform Hasse bounds, and low-degree identities -/

section ChebModes

/-- The `m`-th Chebyshev-`U` interior mode on `quartetIndex S`. -/
def quartetChebMode {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) (c : ℝ) (m : ℕ) (a b : Fin 4) : ℝ :=
  ∑ q : quartetIndex S,
    quartetWeight S q *
      (chebUHalf m (quartetVal q) *
        mega9Lift (quadY (cliqueTripleVec S c) q) a *
        mega9Lift (quadY (cliqueTripleVec S c) q) b)

/-- The `m`-th Chebyshev-`U` interior-deviation mode on `quartetIndex S`. -/
def deviationChebMode {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) (c : ℝ) (m : ℕ) (a b : Fin 3) : ℝ :=
  ∑ q : quartetIndex S,
    quartetWeight S q *
      (chebUHalf m (quartetVal q) *
        quadD (cliqueTripleVec S c) q a *
        quadD (cliqueTripleVec S c) q b)

/-- The `m`-th Chebyshev-`U` exterior mode on `extIndex S`. -/
def extChebMode {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) (c : ℝ) (m : ℕ) (a b : Fin 5) : ℝ :=
  ∑ j : extIndex S,
    extWeight S j *
      (chebUHalf m (extVal j) * cliqueExtVec S c j a * cliqueExtVec S c j b)

private lemma weighted_chebMat_sum_eq {α : Type*} [Fintype α] {d : ℕ}
    (C : ChebMat d) (wt : α → ℝ) (val : α → ℝ) (u : α → Fin d → ℝ) :
    ∑ x : α, wt x * (u x ⬝ᵥ C.eval (val x) *ᵥ u x) =
      ∑ m ∈ Finset.range (C.deg + 1), ∑ a : Fin d, ∑ b : Fin d,
        C.coeff m a b * (∑ x : α, wt x * (chebUHalf m (val x) * u x a * u x b)) := by
  have hpt : ∀ x : α,
      wt x * (u x ⬝ᵥ C.eval (val x) *ᵥ u x) =
        ∑ m ∈ Finset.range (C.deg + 1), ∑ a : Fin d, ∑ b : Fin d,
          C.coeff m a b * (wt x * (chebUHalf m (val x) * u x a * u x b)) := fun x => by
    simp only [dotProduct, Matrix.mulVec, C.eval_apply, Finset.mul_sum, Finset.sum_mul]
    calc ∑ a : Fin d, ∑ b : Fin d, ∑ m ∈ Finset.range (C.deg + 1),
            wt x * (u x a * (C.coeff m a b * chebUHalf m (val x) * u x b))
        = ∑ a : Fin d, ∑ m ∈ Finset.range (C.deg + 1), ∑ b : Fin d,
            wt x * (u x a * (C.coeff m a b * chebUHalf m (val x) * u x b)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ m ∈ Finset.range (C.deg + 1), ∑ a : Fin d, ∑ b : Fin d,
            wt x * (u x a * (C.coeff m a b * chebUHalf m (val x) * u x b)) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
  rw [Finset.sum_congr rfl fun x _ => hpt x, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum ..).symm

/-- **Exact Chebyshev-`U` mode expansion of `chebChartEnergy`**: expresses `chebChartEnergy`
identically as a finite linear combination of `quartetChebMode`, `deviationChebMode`, and
`extChebMode`. -/
theorem chebChartEnergy_eq_cheb_sums {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (C_I : ChebMat 4) (C_D : ChebMat 3) (C_E : ChebMat 5)
    (S : Finset (Option K)) (c : ℝ) :
    chebChartEnergy C_I C_D C_E S c =
      (∑ m ∈ Finset.range (C_I.deg + 1), ∑ a : Fin 4, ∑ b : Fin 4,
        C_I.coeff m a b * quartetChebMode S c m a b) +
      (∑ m ∈ Finset.range (C_D.deg + 1), ∑ a : Fin 3, ∑ b : Fin 3,
        C_D.coeff m a b * deviationChebMode S c m a b) +
      (∑ m ∈ Finset.range (C_E.deg + 1), ∑ a : Fin 5, ∑ b : Fin 5,
        C_E.coeff m a b * extChebMode S c m a b) := by
  unfold chebChartEnergy quartetChebMode deviationChebMode extChebMode
  dsimp only
  rw [weighted_chebMat_sum_eq C_I, weighted_chebMat_sum_eq C_D, weighted_chebMat_sum_eq C_E]

/-! ### Uniform Hasse–Chebyshev bounds on interior, deviation, and exterior modes -/

private lemma mega9Lift_zero (y : Fin 3 → ℝ) : mega9Lift y 0 = 1 := rfl

private lemma mega9Lift_succ (y : Fin 3 → ℝ) (r : Fin 3) : mega9Lift y r.succ = y r := by
  fin_cases r <;> rfl

/-- Unconditional uniform Hasse–Chebyshev bound on every interior mode `quartetChebMode`. -/
theorem abs_quartetChebMode_le {p₀ : ℕ} [Fact p₀.Prime] (hp4 : p₀ % 4 = 1)
    {S : Finset (Option (ZMod p₀))} (hS : 4 ≤ S.card) (c : ℝ) (m : ℕ) (a b : Fin 4) :
    |quartetChebMode S c m a b| ≤ ((m : ℝ) + 1) * (1 + cliqueM c) ^ 2 := by
  have hlift : ∀ (q : quartetIndex S) (i : Fin 4),
      |mega9Lift (quadY (cliqueTripleVec S c) q) i| ≤ 1 + cliqueM c := by
    intro q i
    have hM := cliqueM_nonneg c
    refine Fin.cases ?_ (fun r => ?_) i
    · rw [mega9Lift_zero, abs_one]
      linarith
    · rw [mega9Lift_succ]
      linarith [quadY_bound hp4 hS c q r]
  have hM1 : 0 ≤ 1 + cliqueM c := by linarith [cliqueM_nonneg c]
  unfold quartetChebMode
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ q : quartetIndex S, |quartetWeight S q * _|
      ≤ ∑ q : quartetIndex S, quartetWeight S q * (((m : ℝ) + 1) * (1 + cliqueM c) ^ 2) := by
        refine Finset.sum_le_sum fun q _ => ?_
        rw [abs_mul, abs_of_nonneg (quartetWeight_nonneg S q), abs_mul, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (quartetWeight_nonneg S q)
        have hU := abs_chebUHalf_le m (quartetVal_mem_Icc hp4 q)
        have h12 := mul_le_mul hU (hlift q a) (abs_nonneg _) (by positivity)
        have h123 := mul_le_mul h12 (hlift q b) (abs_nonneg _) (by positivity)
        simpa only [sq, mul_assoc] using h123
    _ = (∑ q : quartetIndex S, quartetWeight S q) * (((m : ℝ) + 1) * (1 + cliqueM c) ^ 2) :=
        (Finset.sum_mul ..).symm
    _ = ((m : ℝ) + 1) * (1 + cliqueM c) ^ 2 := by rw [quartetWeight_sum hS, one_mul]

/-- Unconditional uniform Hasse–Chebyshev bound on every deviation mode `deviationChebMode`. -/
theorem abs_deviationChebMode_le {p₀ : ℕ} [Fact p₀.Prime] (hp4 : p₀ % 4 = 1)
    {S : Finset (Option (ZMod p₀))} (hS : 4 ≤ S.card) (c : ℝ) (m : ℕ) (a b : Fin 3) :
    |deviationChebMode S c m a b| ≤ ((m : ℝ) + 1) * (4 * cliqueM c ^ 2) := by
  have hd : ∀ (q : quartetIndex S) (r : Fin 3),
      |quadD (cliqueTripleVec S c) q r| ≤ 2 * cliqueM c := fun q r =>
    (abs_sub _ _).trans (by linarith [quadZ₁_bound hp4 hS c q r, quadY_bound hp4 hS c q r])
  have hM := cliqueM_nonneg c
  unfold deviationChebMode
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ q : quartetIndex S, |quartetWeight S q * _|
      ≤ ∑ q : quartetIndex S, quartetWeight S q * (((m : ℝ) + 1) * (4 * cliqueM c ^ 2)) := by
        refine Finset.sum_le_sum fun q _ => ?_
        rw [abs_mul, abs_of_nonneg (quartetWeight_nonneg S q), abs_mul, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (quartetWeight_nonneg S q)
        have hU := abs_chebUHalf_le m (quartetVal_mem_Icc hp4 q)
        have h12 := mul_le_mul hU (hd q a) (abs_nonneg _) (by positivity)
        have h123 := mul_le_mul h12 (hd q b) (abs_nonneg _) (by positivity)
        linarith [show ((m : ℝ) + 1) * (2 * cliqueM c) * (2 * cliqueM c) =
          ((m : ℝ) + 1) * (4 * cliqueM c ^ 2) by ring]
    _ = (∑ q : quartetIndex S, quartetWeight S q) * (((m : ℝ) + 1) * (4 * cliqueM c ^ 2)) :=
        (Finset.sum_mul ..).symm
    _ = ((m : ℝ) + 1) * (4 * cliqueM c ^ 2) := by rw [quartetWeight_sum hS, one_mul]

private lemma weighted_cs {α : Type*} [Fintype α] {w f g : α → ℝ}
    (hw : ∀ i, 0 ≤ w i) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∑ i : α, w i * (f i) ^ 2 ≤ A ^ 2) (hg : ∑ i : α, w i * (g i) ^ 2 ≤ B ^ 2) :
    |∑ i : α, w i * (f i * g i)| ≤ A * B := by
  have h1 : |∑ i : α, w i * (f i * g i)| ≤
      ∑ i : α, (Real.sqrt (w i) * |f i|) * (Real.sqrt (w i) * |g i|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [abs_mul, abs_mul, abs_of_nonneg (hw i),
      show Real.sqrt (w i) * |f i| * (Real.sqrt (w i) * |g i|) =
        (Real.sqrt (w i) * Real.sqrt (w i)) * (|f i| * |g i|) by ring,
      Real.mul_self_sqrt (hw i)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : α => Real.sqrt (w i) * |f i|) (fun i : α => Real.sqrt (w i) * |g i|)
  have hsf : ∑ i : α, (Real.sqrt (w i) * |f i|) ^ 2 ≤ A ^ 2 :=
    (le_of_eq (Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (hw i), sq_abs])).trans
      hf
  have hsg : ∑ i : α, (Real.sqrt (w i) * |g i|) ^ 2 ≤ B ^ 2 :=
    (le_of_eq (Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (hw i), sq_abs])).trans
      hg
  have hsq : (∑ i : α, (Real.sqrt (w i) * |f i|) * (Real.sqrt (w i) * |g i|)) ^ 2 ≤
      (A * B) ^ 2 := by
    calc _ ≤ (∑ i : α, (Real.sqrt (w i) * |f i|) ^ 2) *
              (∑ i : α, (Real.sqrt (w i) * |g i|) ^ 2) := hcs
      _ ≤ A ^ 2 * B ^ 2 :=
          mul_le_mul hsf hsg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg A)
      _ = (A * B) ^ 2 := by ring
  refine h1.trans ?_
  have hnn : 0 ≤ ∑ i : α, (Real.sqrt (w i) * |f i|) * (Real.sqrt (w i) * |g i|) :=
    Finset.sum_nonneg fun _ _ => by positivity
  set S_fg := ∑ i : α, (Real.sqrt (w i) * |f i|) * (Real.sqrt (w i) * |g i|)
  nlinarith [sq_nonneg (S_fg - A * B), mul_nonneg hA hB]

/-- Coordinatewise `L²` bound on every entry of `cliqueExtVec S c`: each coordinate has weighted
squared norm at most `(1 + cliqueM c) ^ 2`. -/
theorem sum_extWeight_cliqueExtVec_coord_sq_le {p₀ : ℕ} [Fact p₀.Prime] (hp4 : p₀ % 4 = 1)
    {S : Finset (Option (ZMod p₀))}
    (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR (ZMod p₀) a b = 1) (hS : 4 ≤ S.card)
    (c : ℝ) (a : Fin 5) :
    ∑ j : extIndex S, extWeight S j * (cliqueExtVec S c j a) ^ 2 ≤ (1 + cliqueM c) ^ 2 := by
  have hq : Fintype.card (ZMod p₀) % 4 = 1 := by simpa [ZMod.card] using hp4
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hM := cliqueM_nonneg c
  have h1 : (1 : ℝ) ≤ (1 + cliqueM c) ^ 2 := by nlinarith
  have hM2 : cliqueM c ^ 2 ≤ (1 + cliqueM c) ^ 2 := by nlinarith
  fin_cases a
  · exact (sum_extWeight_w0_sq_le_one hq hcl hne).trans h1
  · exact (sum_extWeight_wHi_r_sq_le hp4 hS c 0).trans hM2
  · exact (sum_extWeight_wHi_r_sq_le hp4 hS c 1).trans hM2
  · exact (sum_extWeight_wHi_r_sq_le hp4 hS c 2).trans hM2
  · exact (sum_extWeight_w4_sq_le hq hS c).trans h1

/-- **Unconditional uniform Hasse–Chebyshev bound on every exterior mode `extChebMode`**:
`|extChebMode S c m a b| ≤ (m + 1) * (1 + cliqueM c) ^ 2` for all `a, b : Fin 5`. -/
theorem abs_extChebMode_le {p₀ : ℕ} [Fact p₀.Prime] (hp4 : p₀ % 4 = 1)
    {S : Finset (Option (ZMod p₀))}
    (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR (ZMod p₀) a b = 1) (hS : 4 ≤ S.card)
    (c : ℝ) (m : ℕ) (a b : Fin 5) :
    |extChebMode S c m a b| ≤ ((m : ℝ) + 1) * (1 + cliqueM c) ^ 2 := by
  have hM1 : 0 ≤ 1 + cliqueM c := by linarith [cliqueM_nonneg c]
  have hA : ∑ j : extIndex S,
      extWeight S j * (chebUHalf m (extVal j) * cliqueExtVec S c j a) ^ 2 ≤
        (((m : ℝ) + 1) * (1 + cliqueM c)) ^ 2 := by
    calc _ ≤ ∑ j : extIndex S,
            ((m : ℝ) + 1) ^ 2 * (extWeight S j * (cliqueExtVec S c j a) ^ 2) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hU := abs_chebUHalf_le m (extVal_mem_Icc hp4 j)
          have hUsq : chebUHalf m (extVal j) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hU 2
          rw [mul_pow]
          have hnn : 0 ≤ extWeight S j * (cliqueExtVec S c j a) ^ 2 :=
            mul_nonneg (extWeight_nonneg S j) (sq_nonneg _)
          calc extWeight S j * (chebUHalf m (extVal j) ^ 2 * (cliqueExtVec S c j a) ^ 2)
              = chebUHalf m (extVal j) ^ 2 * (extWeight S j * (cliqueExtVec S c j a) ^ 2) := by
                ring
            _ ≤ ((m : ℝ) + 1) ^ 2 * (extWeight S j * (cliqueExtVec S c j a) ^ 2) :=
                mul_le_mul_of_nonneg_right hUsq hnn
      _ = ((m : ℝ) + 1) ^ 2 * ∑ j : extIndex S, extWeight S j * (cliqueExtVec S c j a) ^ 2 :=
          (Finset.mul_sum ..).symm
      _ ≤ ((m : ℝ) + 1) ^ 2 * (1 + cliqueM c) ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_extWeight_cliqueExtVec_coord_sq_le hp4 hcl hS c a)
            (sq_nonneg _)
      _ = (((m : ℝ) + 1) * (1 + cliqueM c)) ^ 2 := by ring
  have hB := sum_extWeight_cliqueExtVec_coord_sq_le hp4 hcl hS c b
  have hcs := weighted_cs (extWeight_nonneg S) (by positivity : 0 ≤ ((m : ℝ) + 1) * (1 + cliqueM c))
    hM1 hA hB
  have hrew : extChebMode S c m a b =
      ∑ j : extIndex S,
        extWeight S j * ((chebUHalf m (extVal j) * cliqueExtVec S c j a) * cliqueExtVec S c j b) :=
    rfl
  rw [hrew]
  linarith [show ((m : ℝ) + 1) * (1 + cliqueM c) * (1 + cliqueM c) =
    ((m : ℝ) + 1) * (1 + cliqueM c) ^ 2 by ring]

/-! ### Exact `S₄`-symmetry, triple-average, and low-degree interior/deviation identities -/

section InteriorLowDegree

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

private lemma quartetV_perm4 (a b c d : Option K) :
    Quartet.quartetV K b a c d = Quartet.quartetV K a b c d ∧
    Quartet.quartetV K c a b d = Quartet.quartetV K a b c d ∧
    Quartet.quartetV K d a b c = Quartet.quartetV K a b c d := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (unfold Quartet.quartetV; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring)

private lemma tripleAvg_perm (S : Finset (Option K)) (φ : ℝ → ℝ) (a b c : Option K) :
    tripleAvg S φ b a c = tripleAvg S φ a b c ∧
    tripleAvg S φ a c b = tripleAvg S φ a b c := by
  have h1 : ((S.erase b).erase a).erase c = ((S.erase a).erase b).erase c :=
    congrArg (·.erase c) (Finset.erase_right_comm ..)
  have h2 : ((S.erase a).erase c).erase b = ((S.erase a).erase b).erase c :=
    Finset.erase_right_comm ..
  refine ⟨?_, ?_⟩
  · unfold tripleAvg
    rw [h1]
    congr 1
    refine Finset.sum_congr rfl fun w _ => congrArg φ ?_
    unfold Quartet.quartetV; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
  · unfold tripleAvg
    rw [h2]
    congr 1
    refine Finset.sum_congr rfl fun w _ => congrArg φ ?_
    unfold Quartet.quartetV; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring

private lemma cliqueTripleVec_symm (S : Finset (Option K)) (c : ℝ) (a b d : Option K) :
    cliqueTripleVec S c b a d = cliqueTripleVec S c a b d ∧
    cliqueTripleVec S c a d b = cliqueTripleVec S c a b d := by
  refine ⟨funext fun r => ?_, funext fun r => ?_⟩
  · fin_cases r
    · exact (tripleAvg_perm S (fun t => t - c) a b d).1
    · exact (tripleAvg_perm S (fun t => t ^ 2 - 1) a b d).1
    · exact (tripleAvg_perm S (fun t => t ^ 3 - 2 * t) a b d).1
  · fin_cases r
    · exact (tripleAvg_perm S (fun t => t - c) a b d).2
    · exact (tripleAvg_perm S (fun t => t ^ 2 - 1) a b d).2
    · exact (tripleAvg_perm S (fun t => t ^ 3 - 2 * t) a b d).2

private lemma quartet_face_swap_sum (S : Finset (Option K)) (c : ℝ) (φ : ℝ → ℝ)
    (G : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) (a : Fin 4) :
    ∑ q : quartetIndex S,
        quartetWeight S q *
          (φ (quartetVal q) *
            G (quadY (cliqueTripleVec S c) q) (tripleFace (cliqueTripleVec S c) q a)) =
      ∑ q : quartetIndex S,
        quartetWeight S q *
          (φ (quartetVal q) *
            G (quadY (cliqueTripleVec S c) q) (quadZ₁ (cliqueTripleVec S c) q)) := by
  let v := cliqueTripleVec S c
  have hperm : ∀ (σ : Option K × Option K × Option K × Option K →
      Option K × Option K × Option K × Option K)
      (hmem : ∀ q, q ∈ Quartet.orderedQuadruples S → σ q ∈ Quartet.orderedQuadruples S),
      (∀ q₁ q₂, σ q₁ = σ q₂ → q₁ = q₂) →
      (∀ q, q ∈ Quartet.orderedQuadruples S → ∃ q' ∈ Quartet.orderedQuadruples S, σ q' = q) →
      (∀ q : quartetIndex S,
        quartetVal (⟨σ q.val, hmem q.val q.property⟩ : quartetIndex S) = quartetVal q) →
      (∀ q : quartetIndex S,
        quadY v ⟨σ q.val, hmem q.val q.property⟩ = quadY v q) →
      (∀ q : quartetIndex S,
        quadZ₁ v ⟨σ q.val, hmem q.val q.property⟩ = tripleFace v q a) →
      ∑ q : quartetIndex S,
          quartetWeight S q * (φ (quartetVal q) * G (quadY v q) (tripleFace v q a)) =
        ∑ q : quartetIndex S,
          quartetWeight S q * (φ (quartetVal q) * G (quadY v q) (quadZ₁ v q)) := by
    intro σ hmem hinj hsurj hval hY hZ
    refine Finset.sum_bij (fun (q : quartetIndex S) _ => (⟨σ q.val, hmem q.val q.property⟩ :
        quartetIndex S)) (fun _ _ => Finset.mem_univ _) (fun q₁ _ q₂ _ h =>
          Subtype.ext (hinj q₁.val q₂.val (congrArg Subtype.val h))) (fun q _ => by
            obtain ⟨q', hq', hsq⟩ := hsurj q.val q.property
            exact ⟨⟨q', hq'⟩, Finset.mem_univ _, Subtype.ext hsq⟩) (fun q _ => by
              simp only [quartetWeight, hval q, hY q, hZ q])
  have hv_sym := cliqueTripleVec_symm S c
  fin_cases a
  · rfl
  · refine hperm (fun q => (q.2.1, q.1, q.2.2.1, q.2.2.2)) ?_ ?_ ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Quartet.orderedQuadruples, Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨hq.1.2.1, hq.1.1, hq.1.2.2.1, hq.1.2.2.2⟩, hq.2.1.symm, hq.2.2.2.2.1, hq.2.2.2.2.2.1,
        hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.2.2⟩
    · intro q₁ q₂ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2.1 (Prod.ext h.1 (Prod.ext h.2.2.1 h.2.2.2))
    · intro q hq
      refine ⟨(q.2.1, q.1, q.2.2.1, q.2.2.2), ?_, rfl⟩
      simp only [Quartet.orderedQuadruples, Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨hq.1.2.1, hq.1.1, hq.1.2.2.1, hq.1.2.2.2⟩, hq.2.1.symm, hq.2.2.2.2.1, hq.2.2.2.2.2.1,
        hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.2.2⟩
    · intro q; exact (quartetV_perm4 q.val.1 q.val.2.1 q.val.2.2.1 q.val.2.2.2).1
    · intro q
      ext r
      simp only [quadY, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Fin.sum_univ_four, tripleFace,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, v]
      rw [(hv_sym q.val.1 q.val.2.1 q.val.2.2.2).1, (hv_sym q.val.1 q.val.2.1 q.val.2.2.1).1]
      ring
    · intro q; rfl
  · refine hperm (fun q => (q.2.2.1, q.1, q.2.1, q.2.2.2)) ?_ ?_ ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Quartet.orderedQuadruples, Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨hq.1.2.2.1, hq.1.1, hq.1.2.1, hq.1.2.2.2⟩, hq.2.2.1.symm, hq.2.2.2.2.1.symm,
        hq.2.2.2.2.2.2, hq.2.1, hq.2.2.2.1, hq.2.2.2.2.2.1⟩
    · intro q₁ q₂ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2.1 (Prod.ext h.2.2.1 (Prod.ext h.1 h.2.2.2))
    · intro q hq
      refine ⟨(q.2.1, q.2.2.1, q.1, q.2.2.2), ?_, rfl⟩
      simp only [Quartet.orderedQuadruples, Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨hq.1.2.1, hq.1.2.2.1, hq.1.1, hq.1.2.2.2⟩, hq.2.2.2.2.1, hq.2.1.symm, hq.2.2.2.2.2.1,
        hq.2.2.1.symm, hq.2.2.2.2.2.2, hq.2.2.2.1⟩
    · intro q; exact (quartetV_perm4 q.val.1 q.val.2.1 q.val.2.2.1 q.val.2.2.2).2.1
    · intro q
      ext r
      have hcyc : ∀ x y z : Option K, cliqueTripleVec S c z x y = cliqueTripleVec S c x y z :=
        fun x y z => by rw [(hv_sym x z y).1, (hv_sym x y z).2]
      simp only [quadY, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Fin.sum_univ_four, tripleFace,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, v]
      rw [(hv_sym q.val.1 q.val.2.2.1 q.val.2.2.2).1, (hv_sym q.val.2.1 q.val.2.2.1 q.val.2.2.2).1,
        hcyc q.val.1 q.val.2.1 q.val.2.2.1]
      ring
    · intro q; rfl
  · refine hperm (fun q => (q.2.2.2, q.1, q.2.1, q.2.2.1)) ?_ ?_ ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Quartet.orderedQuadruples, Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨hq.1.2.2.2, hq.1.1, hq.1.2.1, hq.1.2.2.1⟩, hq.2.2.2.1.symm, hq.2.2.2.2.2.1.symm,
        hq.2.2.2.2.2.2.symm, hq.2.1, hq.2.2.1, hq.2.2.2.2.1⟩
    · intro q₁ q₂ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2.1 (Prod.ext h.2.2.1 (Prod.ext h.2.2.2 h.1))
    · intro q hq
      refine ⟨(q.2.1, q.2.2.1, q.2.2.2, q.1), ?_, rfl⟩
      simp only [Quartet.orderedQuadruples, Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨hq.1.2.1, hq.1.2.2.1, hq.1.2.2.2, hq.1.1⟩, hq.2.2.2.2.1, hq.2.2.2.2.2.1,
        hq.2.1.symm, hq.2.2.2.2.2.2, hq.2.2.1.symm, hq.2.2.2.1.symm⟩
    · intro q; exact (quartetV_perm4 q.val.1 q.val.2.1 q.val.2.2.1 q.val.2.2.2).2.2
    · intro q
      ext r
      have hcyc : ∀ x y z : Option K, cliqueTripleVec S c z x y = cliqueTripleVec S c x y z :=
        fun x y z => by rw [(hv_sym x z y).1, (hv_sym x y z).2]
      simp only [quadY, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Fin.sum_univ_four, tripleFace,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, v]
      rw [hcyc q.val.2.1 q.val.2.2.1 q.val.2.2.2, hcyc q.val.1 q.val.2.2.1 q.val.2.2.2,
        hcyc q.val.1 q.val.2.1 q.val.2.2.2]
      ring
    · intro q; rfl

/-- Exact triple-average formula for `quartetChebMode S c m 0 0` at every degree `m : ℕ`. -/
theorem quartetChebMode_zero_zero_eq_tripleAvg {S : Finset (Option K)} (hS : 4 ≤ S.card)
    (c : ℝ) (m : ℕ) :
    quartetChebMode S c m 0 0 =
      ((Spectral.orderedTriples S).card : ℝ)⁻¹ *
        ∑ t ∈ Spectral.orderedTriples S, tripleAvg S (chebUHalf m) t.1 t.2.1 t.2.2 := by
  have h := sum_quartet_val_mul_triple hS (chebUHalf m) (fun _ _ _ => (1 : ℝ))
  simpa only [quartetChebMode, mega9Lift_zero, mul_one] using h

/-- Exact triple-average formula for `quartetChebMode S c m 0 r.succ` at every degree `m : ℕ`. -/
theorem quartetChebMode_zero_succ_eq_tripleAvg {S : Finset (Option K)} (hS : 4 ≤ S.card)
    (c : ℝ) (m : ℕ) (r : Fin 3) :
    quartetChebMode S c m 0 r.succ =
      ((Spectral.orderedTriples S).card : ℝ)⁻¹ *
        ∑ t ∈ Spectral.orderedTriples S,
          tripleAvg S (chebUHalf m) t.1 t.2.1 t.2.2 *
            cliqueTripleVec S c t.1 t.2.1 t.2.2 r := by
  have hsym : ∀ a : Fin 4,
      ∑ q : quartetIndex S, quartetWeight S q *
          (chebUHalf m (quartetVal q) * tripleFace (cliqueTripleVec S c) q a r) =
        ∑ q : quartetIndex S, quartetWeight S q *
          (chebUHalf m (quartetVal q) * quadZ₁ (cliqueTripleVec S c) q r) := fun a =>
    quartet_face_swap_sum S c (chebUHalf m) (fun _ z => z r) a
  have havg : quartetChebMode S c m 0 r.succ =
      ∑ q : quartetIndex S, quartetWeight S q *
        (chebUHalf m (quartetVal q) * quadZ₁ (cliqueTripleVec S c) q r) := by
    unfold quartetChebMode
    simp only [mega9Lift_zero, mega9Lift_succ, mul_one, quadY, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply]
    have hpt : ∀ q : quartetIndex S,
        quartetWeight S q * (chebUHalf m (quartetVal q) *
            ((1 / 4 : ℝ) * ∑ a : Fin 4, tripleFace (cliqueTripleVec S c) q a r)) =
          (1 / 4 : ℝ) * ∑ a : Fin 4,
            quartetWeight S q *
              (chebUHalf m (quartetVal q) * tripleFace (cliqueTripleVec S c) q a r) := fun q => by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [Finset.sum_congr rfl fun q _ => hpt q, ← Finset.mul_sum, Finset.sum_comm,
      Finset.sum_congr rfl fun a _ => hsym a, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  rw [havg]
  exact sum_quartet_val_mul_triple hS (chebUHalf m)
    (fun a b d => cliqueTripleVec S c a b d r)

/-- **Exact `S₄`-Pythagorean orthogonality between `quadY` and `quadD`** for EVERY degree `m : ℕ`:
`quartetChebMode S c m r.succ s.succ + deviationChebMode S c m r s` equals the pure triple average
of `tripleAvg S (chebUHalf m) t * v_t(r) * v_t(s)`. -/
theorem quartetChebMode_add_deviationChebMode_eq_tripleAvg {S : Finset (Option K)}
    (hS : 4 ≤ S.card) (c : ℝ) (m : ℕ) (r s : Fin 3) :
    quartetChebMode S c m r.succ s.succ + deviationChebMode S c m r s =
      ((Spectral.orderedTriples S).card : ℝ)⁻¹ *
        ∑ t ∈ Spectral.orderedTriples S,
          tripleAvg S (chebUHalf m) t.1 t.2.1 t.2.2 *
            (cliqueTripleVec S c t.1 t.2.1 t.2.2 r * cliqueTripleVec S c t.1 t.2.1 t.2.2 s) := by
  let v := cliqueTripleVec S c
  have horth : ∀ (i j : Fin 3),
      ∑ q : quartetIndex S, quartetWeight S q *
          (chebUHalf m (quartetVal q) * (quadY v q i * quadD v q j)) = 0 := by
    intro i j
    have hswap : ∀ a : Fin 4,
        ∑ q : quartetIndex S, quartetWeight S q *
            (chebUHalf m (quartetVal q) * (quadY v q i * tripleFace v q a j)) =
          ∑ q : quartetIndex S, quartetWeight S q *
            (chebUHalf m (quartetVal q) * (quadY v q i * quadZ₁ v q j)) := fun a =>
      quartet_face_swap_sum S c (chebUHalf m) (fun y z => y i * z j) a
    have hsplit : ∑ q : quartetIndex S, quartetWeight S q *
          (chebUHalf m (quartetVal q) * (quadY v q i * quadD v q j)) =
        (∑ q : quartetIndex S, quartetWeight S q *
          (chebUHalf m (quartetVal q) * (quadY v q i * quadZ₁ v q j))) -
        (∑ q : quartetIndex S, quartetWeight S q *
          (chebUHalf m (quartetVal q) * (quadY v q i * quadY v q j))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [quadD, Pi.sub_apply]
      ring
    have hyy : ∑ q : quartetIndex S, quartetWeight S q *
          (chebUHalf m (quartetVal q) * (quadY v q i * quadY v q j)) =
        ∑ q : quartetIndex S, quartetWeight S q *
          (chebUHalf m (quartetVal q) * (quadY v q i * quadZ₁ v q j)) := by
      have hpt : ∀ q : quartetIndex S,
          quartetWeight S q * (chebUHalf m (quartetVal q) * (quadY v q i * quadY v q j)) =
            (1 / 4 : ℝ) * ∑ a : Fin 4, quartetWeight S q *
              (chebUHalf m (quartetVal q) * (quadY v q i * tripleFace v q a j)) := fun q => by
        simp only [quadY, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [Finset.sum_congr rfl fun q _ => hpt q, ← Finset.mul_sum, Finset.sum_comm,
        Finset.sum_congr rfl fun a _ => hswap a, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hsplit, hyy, sub_self]
  have hsum : ∑ q : quartetIndex S, quartetWeight S q *
        (chebUHalf m (quartetVal q) * (quadZ₁ v q r * quadZ₁ v q s)) =
      quartetChebMode S c m r.succ s.succ + deviationChebMode S c m r s +
      (∑ q : quartetIndex S, quartetWeight S q *
        (chebUHalf m (quartetVal q) * (quadY v q r * quadD v q s))) +
      (∑ q : quartetIndex S, quartetWeight S q *
        (chebUHalf m (quartetVal q) * (quadY v q s * quadD v q r))) := by
    unfold quartetChebMode deviationChebMode
    simp only [mega9Lift_succ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hz : ∀ k, quadZ₁ v q k = quadY v q k + quadD v q k := fun k => by
      simp [quadD]
    rw [hz r, hz s]
    ring
  rw [horth r s, horth s r, add_zero, add_zero] at hsum
  rw [← hsum]
  exact sum_quartet_val_mul_triple hS (chebUHalf m) (fun a b d => v a b d r * v a b d s)

/-- Exact degree-`0` interior `(0, 0)` mode: `quartetChebMode S c 0 0 0 = 1`. -/
theorem quartetChebMode_zero_zero_zero {S : Finset (Option K)} (hS : 4 ≤ S.card) (c : ℝ) :
    quartetChebMode S c 0 0 0 = 1 := by
  simp only [quartetChebMode, chebUHalf_zero, mega9Lift_zero, mul_one, quartetWeight_sum hS]

/-- Exact degree-`0` interior `(0, r + 1)` mode equals the `orderedTriples S` average of
`cliqueTripleVec S c`. -/
theorem quartetChebMode_zero_zero_succ {S : Finset (Option K)} (hS : 4 ≤ S.card)
    (c : ℝ) (r : Fin 3) :
    quartetChebMode S c 0 0 r.succ =
      ((Spectral.orderedTriples S).card : ℝ)⁻¹ *
        ∑ t ∈ Spectral.orderedTriples S, cliqueTripleVec S c t.1 t.2.1 t.2.2 r := by
  rw [quartetChebMode_zero_succ_eq_tripleAvg hS c 0 r]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have h1 : tripleAvg S (chebUHalf 0) t.1 t.2.1 t.2.2 = 1 := by
    unfold tripleAvg
    simp_rw [chebUHalf_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    obtain ⟨⟨h1, h2, h3⟩, h12, h13, h23⟩ := by
      simpa only [Spectral.orderedTriples, Finset.mem_filter, Finset.mem_product] using ht
    have hm2 : t.2.1 ∈ S.erase t.1 := Finset.mem_erase.mpr ⟨h12.symm, h2⟩
    have hm3 : t.2.2 ∈ (S.erase t.1).erase t.2.1 :=
      Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm, h3⟩⟩
    rw [Finset.card_erase_of_mem hm3, Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem h1,
      Nat.sub_sub, Nat.sub_sub, Nat.cast_sub (by omega : 3 ≤ S.card)]
    have hn3 : (S.card : ℝ) - 3 ≠ 0 := by
      have : (4 : ℝ) ≤ S.card := by exact_mod_cast hS
      linarith
    norm_num
    exact inv_mul_cancel₀ hn3
  rw [h1, one_mul]

/-- Exact degree-`0` Pythagorean Gram identity: `quartetChebMode S c 0 r.succ s.succ +
deviationChebMode S c 0 r s` equals the `orderedTriples S` Gram entry of `cliqueTripleVec S c`. -/
theorem quartetChebMode_zero_add_deviationChebMode_zero_eq {S : Finset (Option K)}
    (hS : 4 ≤ S.card) (c : ℝ) (r s : Fin 3) :
    quartetChebMode S c 0 r.succ s.succ + deviationChebMode S c 0 r s =
      ((Spectral.orderedTriples S).card : ℝ)⁻¹ *
        ∑ t ∈ Spectral.orderedTriples S,
          cliqueTripleVec S c t.1 t.2.1 t.2.2 r * cliqueTripleVec S c t.1 t.2.1 t.2.2 s := by
  rw [quartetChebMode_add_deviationChebMode_eq_tripleAvg hS c 0 r s]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have h1 : tripleAvg S (chebUHalf 0) t.1 t.2.1 t.2.2 = 1 := by
    unfold tripleAvg
    simp_rw [chebUHalf_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    obtain ⟨⟨h1, h2, h3⟩, h12, h13, h23⟩ := by
      simpa only [Spectral.orderedTriples, Finset.mem_filter, Finset.mem_product] using ht
    have hm2 : t.2.1 ∈ S.erase t.1 := Finset.mem_erase.mpr ⟨h12.symm, h2⟩
    have hm3 : t.2.2 ∈ (S.erase t.1).erase t.2.1 :=
      Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm, h3⟩⟩
    rw [Finset.card_erase_of_mem hm3, Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem h1,
      Nat.sub_sub, Nat.sub_sub, Nat.cast_sub (by omega : 3 ≤ S.card)]
    have hn3 : (S.card : ℝ) - 3 ≠ 0 := by
      have : (4 : ℝ) ≤ S.card := by exact_mod_cast hS
      linarith
    norm_num
    exact inv_mul_cancel₀ hn3
  rw [h1, one_mul]

/-- Exact finite-field `m = 0` chart identity linking `quartetChebMode S c 0 1 1 +
deviationChebMode S c 0 0 0` directly to `shareMoment (quartetFun S c) 3` via
`sum_quartet_z1_zero_sq_eq`. -/
theorem quartetChebMode_zero_one_one_add_dev_zero_eq {S : Finset (Option K)} (hS : 4 ≤ S.card)
    (c : ℝ) :
    quartetChebMode S c 0 1 1 + deviationChebMode S c 0 0 0 =
      ((S.card : ℝ) ^ 4 /
        (((S.card : ℝ) - 1) * ((S.card : ℝ) - 2) * ((S.card : ℝ) - 3) ^ 2)) *
        shareMoment (quartetFun S c) 3 := by
  have h1 := quartetChebMode_zero_add_deviationChebMode_zero_eq hS c 0 0
  have h2 := sum_quartet_of_triple hS
    (fun a b d => cliqueTripleVec S c a b d 0 * cliqueTripleVec S c a b d 0)
  have h3 := sum_quartet_z1_zero_sq_eq hS c
  have h1' : quartetChebMode S c 0 1 1 + deviationChebMode S c 0 0 0 =
      ((Spectral.orderedTriples S).card : ℝ)⁻¹ *
        ∑ t ∈ Spectral.orderedTriples S,
          cliqueTripleVec S c t.1 t.2.1 t.2.2 0 * cliqueTripleVec S c t.1 t.2.1 t.2.2 0 := h1
  rw [h1', ← h2, ← h3]
  refine Finset.sum_congr rfl fun q _ => ?_
  change quartetWeight S q * (quadZ₁ (cliqueTripleVec S c) q 0 * quadZ₁ (cliqueTripleVec S c) q 0) =
    quartetWeight S q * (quadZ₁ (cliqueTripleVec S c) q 0) ^ 2
  ring

/-- Unconditional asymptotic limit: along every strict trace bundle `tr`,
`quartetChebMode (tr.seq.S k) c 0 1 1 + deviationChebMode (tr.seq.S k) c 0 0 0 → tr.m 2`. -/
theorem quartetChebMode_zero_one_one_add_dev_zero_tendsto {a : Replay} {H : ℝ}
    (tr : StrictConvergentPrimeCliqueTraces a H) :
    Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      quartetChebMode (tr.seq.S k) (a.q.c : ℝ) 0 1 1 +
        deviationChebMode (tr.seq.S k) (a.q.c : ℝ) 0 0 0)
      atTop (𝓝 (tr.m 2)) := by
  refine (cliqueChart_tendsto tr).congr fun k => ?_
  have : Fact (tr.seq.p k).Prime := tr.seq.prime k
  have h4 : 4 ≤ (tr.seq.S k).card := by have := tr.seq.card_ge_five k; omega
  rw [quartetChebMode_zero_one_one_add_dev_zero_eq h4 (a.q.c : ℝ),
    sum_quartet_z1_zero_sq_eq h4 (a.q.c : ℝ)]

/-- Unconditional degree-`0` interior trace bound from `sum_quartet_lift_quadY_sqNorm_le`. -/
theorem sum_quartetChebMode_zero_diag_le {p₀ : ℕ} [Fact p₀.Prime] (hp4 : p₀ % 4 = 1)
    {S : Finset (Option (ZMod p₀))} (hS : 4 ≤ S.card) (c : ℝ) :
    ∑ a : Fin 4, quartetChebMode S c 0 a a ≤ 1 + 3 * cliqueM c ^ 2 := by
  have hrew : ∑ a : Fin 4, quartetChebMode S c 0 a a =
      ∑ q : quartetIndex S,
        quartetWeight S q * sqNorm (mega9Lift (quadY (cliqueTripleVec S c) q)) := by
    unfold quartetChebMode sqNorm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [chebUHalf_zero]
    ring
  rw [hrew]
  exact sum_quartet_lift_quadY_sqNorm_le hp4 hS c

/-- Unconditional degree-`0` deviation trace bound from `sum_quartet_quadD_sqNorm_le`. -/
theorem sum_deviationChebMode_zero_diag_le {p₀ : ℕ} [Fact p₀.Prime] (hp4 : p₀ % 4 = 1)
    {S : Finset (Option (ZMod p₀))} (hS : 4 ≤ S.card) (c : ℝ) :
    ∑ r : Fin 3, deviationChebMode S c 0 r r ≤ 12 * cliqueM c ^ 2 := by
  have hrew : ∑ r : Fin 3, deviationChebMode S c 0 r r =
      ∑ q : quartetIndex S, quartetWeight S q * sqNorm (quadD (cliqueTripleVec S c) q) := by
    unfold deviationChebMode sqNorm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [chebUHalf_zero]
    ring
  rw [hrew]
  exact sum_quartet_quadD_sqNorm_le hp4 hS c

end InteriorLowDegree

/-! ### Exact low-degree exterior identities, limits, and `LastCross` comparison -/

section ExteriorLowDegree

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Exact `m = 0, a = 0, b = 0` exterior mode: `(1 - c_p² + 3 H₄) / 4`. -/
theorem extChebMode_zero_zero_zero (hq : Fintype.card K % 4 = 1) {S : Finset (Option K)}
    (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1) (hS : S.Nonempty) (c : ℝ) :
    extChebMode S c 0 0 0 = (1 - cliqueCp S ^ 2 + 3 * moment S 2) / 4 := by
  rw [← sum_extWeight_w0_sq_eq hq hcl hS]
  unfold extChebMode
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [chebUHalf_zero, cliqueExtVec_zero]
  ring

/-- Unconditional asymptotic limit: along every strict trace bundle `tr`,
`extChebMode (tr.seq.S k) c 0 0 0 → (1 - c² + 3 tr.m 1) / 4`. -/
theorem extChebMode_zero_zero_zero_tendsto {a : Replay} {H : ℝ}
    (tr : StrictConvergentPrimeCliqueTraces a H) :
    Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      extChebMode (tr.seq.S k) (a.q.c : ℝ) 0 0 0)
      atTop (𝓝 ((1 - (a.q.c : ℝ) ^ 2 + 3 * tr.m 1) / 4)) := by
  have hx : Tendsto (fun k => ((tr.seq.S k).card : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tr.seq.card_real_tendsto
  have hcp : Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      cliqueCp (tr.seq.S k)) atTop (𝓝 (a.q.c : ℝ)) := by
    have h := tr.hratio.mul (hx.const_sub 1)
    rw [sub_zero, mul_one] at h
    refine h.congr fun k => ?_
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    have hn : (0 : ℝ) < (tr.seq.S k).card := by
      exact_mod_cast (by have := tr.seq.card_ge_five k; omega : 0 < (tr.seq.S k).card)
    simp only [cliqueCp, ZMod.card]
    field_simp
  have hH2 : Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      moment (tr.seq.S k) 2) atTop (𝓝 (tr.m 1)) := tendsto_pi_nhds.mp tr.raw_tendsto 1
  have hlim := (((hcp.pow 2).const_sub 1).add (hH2.const_mul 3)).div_const 4
  refine hlim.congr fun k => ?_
  have : Fact (tr.seq.p k).Prime := tr.seq.prime k
  have hq4 : Fintype.card (ZMod (tr.seq.p k)) % 4 = 1 := by
    simpa [ZMod.card] using tr.seq.mod_four k
  have hne : (tr.seq.S k).Nonempty := Finset.card_pos.mp (by have := tr.seq.card_ge_five k; omega)
  exact (extChebMode_zero_zero_zero hq4 (tr.seq.clique k) hne (a.q.c : ℝ)).symm

/-- Exact `m = 1, a = 0, b = 0` exterior mode: `extChebMode S c 1 0 0 = exteriorMeanModel S`. -/
theorem extChebMode_one_zero_zero (hq : Fintype.card K % 4 = 1) (S : Finset (Option K)) (c : ℝ) :
    extChebMode S c 1 0 0 = exteriorMeanModel S := by
  rw [← sum_extWeight_val_w0_sq_eq hq S]
  unfold extChebMode
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [chebUHalf_one, cliqueExtVec_zero]
  ring

/-- Unconditional asymptotic limit: along every strict trace bundle `tr`,
`extChebMode (tr.seq.S k) c 1 0 0 → tr.m 57`. -/
theorem extChebMode_one_zero_zero_tendsto {a : Replay} {H : ℝ}
    (tr : StrictConvergentPrimeCliqueTraces a H) :
    Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      extChebMode (tr.seq.S k) (a.q.c : ℝ) 1 0 0)
      atTop (𝓝 (tr.m 57)) := by
  refine (exteriorMeanModel_tendsto tr).congr fun k => ?_
  have : Fact (tr.seq.p k).Prime := tr.seq.prime k
  have hq4 : Fintype.card (ZMod (tr.seq.p k)) % 4 = 1 := by
    simpa [ZMod.card] using tr.seq.mod_four k
  exact (extChebMode_one_zero_zero hq4 (tr.seq.S k) (a.q.c : ℝ)).symm

/-- Exact `m = 0, a = 0, b = r + 1` exterior cross-moment formula from
`sum_extWeight_w0_mul_wHi_eq`. -/
theorem extChebMode_zero_zero_wHi (hq : Fintype.card K % 4 = 1) {S : Finset (Option K)}
    (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1) (hS : 4 ≤ S.card) (c : ℝ)
    (r : Fin 3) :
    extChebMode S c 0 0 r.castSucc.succ =
      (((S.card : ℝ) ^ 3 * Real.sqrt (S.card : ℝ) * Real.sqrt ((S.card : ℝ) - 3))⁻¹) *
        ∑ q ∈ Quartet.orderedQuadruples S,
          vertexPolyVec c (Quartet.quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2) r *
            ((1 - cliqueCp S ^ 2 +
              TwoCopies.scale S * TwoCopies.mean S q.1 q.2.1 q.2.2.2 +
              TwoCopies.scale S * TwoCopies.mean S q.1 q.2.2.1 q.2.2.2 +
              TwoCopies.scale S * TwoCopies.mean S q.2.1 q.2.2.1 q.2.2.2) / 4) := by
  rw [← sum_extWeight_w0_mul_wHi_eq hq hcl hS c r]
  unfold extChebMode
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [chebUHalf_zero, cliqueExtVec_zero, cliqueExtVec_succ, one_mul]

/-- **Quantitative `O((m + 1) / √n)` `LastCross.pairMean` comparison at `a = 0, b = 4` for ALL
`m : ℕ`**: directly specializes `abs_sum_extWeight_w0_w4_sub_pairMean_le` to `F = chebUHalf m`
with Hasse–Chebyshev bound `B = m + 1`. -/
theorem abs_extChebMode_zero_four_sub_pairMean_le {p₀ : ℕ} [Fact p₀.Prime] (hp4 : p₀ % 4 = 1)
    {S : Finset (Option (ZMod p₀))}
    (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR (ZMod p₀) a b = 1) (hS : 4 ≤ S.card)
    (κ c : ℝ) (m : ℕ) :
    let n : ℝ := S.card
    let fac : ℝ := (n - 1) * (n - 2) / n ^ 2
    |extChebMode S κ m 0 4 -
        fac * ((3 / 4 : ℝ) * (Real.sqrt n / Real.sqrt (n - 2)) *
          LastCross.pairMean S (chebUHalf m) c)| ≤
      ((m : ℝ) + 1) * Real.sqrt (6 / n) +
        (3 / 4 : ℝ) * LastCross.error ((m : ℝ) + 1) c (cliqueCp S) n := by
  have h := abs_sum_extWeight_w0_w4_sub_pairMean_le hp4 hcl hS κ c
    (F := chebUHalf m) (B := (m : ℝ) + 1) (by positivity)
    (fun t ht => abs_chebUHalf_le m ht)
  have hrew : extChebMode S κ m 0 4 =
      ∑ j : extIndex S,
        extWeight S j * (chebUHalf m (extVal j) * extW0 S j * cliqueExtWHi S κ j 3) := by
    unfold extChebMode
    refine Finset.sum_congr rfl fun j _ => ?_
    rfl
  simpa only [hrew] using h

end ExteriorLowDegree

end ChebModes

/-! ## Section 3: Exact finite-field operator realization via `evalOpenPath [.ordinary (m + 1)]` -/

section OpenPathOperatorRealization

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- Pointwise diagonal entry of `evalOpenPath K hq [.ordinary (m + 1)]` on `Kˣ`: equals
`chebUHalf m (torusVertexV K u)` identically. -/
theorem evalOpenPath_ordinary_diag (hq : Fintype.card K % 4 = 1) (m : ℕ) (u : Kˣ) :
    evalOpenPath K hq [.ordinary (m + 1)] u u = chebUHalf m (torusVertexV K u) := by
  simp [evalOpenPath, evalOpenLetter, ordinaryOp, chebUHalf]

/-- Pointwise diagonal entry of `evalOpenPath K hq [.ordinary (m + 1)]` on chart points
`x : Spectral.localSet K`: equals `chebUHalf m (Quartet.vertexV K x)` and `chartCheb K (m+1) x x`.
-/
theorem evalOpenPath_ordinary_localToUnit (hq : Fintype.card K % 4 = 1) (m : ℕ)
    (x : Spectral.localSet K) :
    evalOpenPath K hq [.ordinary (m + 1)] (localToUnit x) (localToUnit x) =
      chebUHalf m (Quartet.vertexV K x) := by
  rw [evalOpenPath_ordinary_diag, torusVertexV_localToUnit]

/-- **Exact full-torus bilinear form for `evalOpenPath K hq [.ordinary (m + 1)]`**: for any two
chart vectors `f, g : Spectral.localSet K → ℝ`, pairing their zero extensions `(localEmb K)ᵀ *ᵥ f`
and `(localEmb K)ᵀ *ᵥ g` against `evalOpenPath K hq [.ordinary (m + 1)]` equals both
`f ⬝ᵥ chartCheb K (m + 1) *ᵥ g` and `∑ x, chebUHalf m (Quartet.vertexV K x) * f x * g x`. -/
theorem dotProduct_evalOpenPath_ordinary_eq (hq : Fintype.card K % 4 = 1) (m : ℕ)
    (f g : Spectral.localSet K → ℝ) :
    ((localEmb K)ᵀ *ᵥ f) ⬝ᵥ evalOpenPath K hq [.ordinary (m + 1)] *ᵥ ((localEmb K)ᵀ *ᵥ g) =
      ∑ x : Spectral.localSet K, chebUHalf m (Quartet.vertexV K x) * f x * g x := by
  have hop : evalOpenPath K hq [.ordinary (m + 1)] = ordinaryOp K (m + 1) := by
    simp [evalOpenPath, evalOpenLetter]
  rw [hop]
  have hquad : ((localEmb K)ᵀ *ᵥ f) ⬝ᵥ ordinaryOp K (m + 1) *ᵥ ((localEmb K)ᵀ *ᵥ g) =
      f ⬝ᵥ localRestrict (ordinaryOp K (m + 1)) *ᵥ g := by
    conv_rhs =>
      rw [localRestrict, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hquad, ← chartCheb_eq_localRestrict]
  simp only [chartCheb, diagF, dotProduct, Matrix.mulVec_diagonal, chebUHalf]
  refine Finset.sum_congr rfl fun x _ => by simp only [Nat.add_sub_cancel]; ring

/-- **Pointwise interior identification**: for every clique `S`, triple `T ∈ orderedTriples S`,
and chart point `x` lying over `a = chartInv hT x ∈ rest S T`,
`chebUHalf m (Quartet.quartetV K T.1 T.2.1 T.2.2 a)` equals the diagonal entry
`evalOpenPath K hq [.ordinary (m + 1)] (localToUnit x) (localToUnit x)`. -/
theorem chebUHalf_quartetV_eq_evalOpenPath (hq : Fintype.card K % 4 = 1)
    {S : Finset (Option K)} (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1)
    {T : Option K × Option K × Option K} (hT : T ∈ Spectral.orderedTriples S) (m : ℕ)
    {x : Spectral.localSet K} (hx : chartInv hT x ∈ rest S T) :
    chebUHalf m (Quartet.quartetV K T.1 T.2.1 T.2.2 (chartInv hT x)) =
      evalOpenPath K hq [.ordinary (m + 1)] (localToUnit x) (localToUnit x) := by
  obtain ⟨haS, ha0, -, -⟩ := mem_rest.mp hx
  have hT0 : T.1 ∈ S := (anchors_mem hT).1.1
  rw [evalOpenPath_ordinary_localToUnit, vertexV_chart hq hcl hT x,
    hcl _ hT0 _ haS (Ne.symm ha0), one_mul]
  rfl

/-- **Pointwise exterior identification**: for every clique `S`, triple `T ∈ orderedTriples S`,
and chart point `x` lying over an exterior vertex `z = chartInv hT x ∈ Sᶜ` (which automatically
satisfies `SignsAgree T z`), `chebUHalf m (TwoCopies.outside T.1 T.2.1 T.2.2 z)` equals the
diagonal entry `evalOpenPath K hq [.ordinary (m + 1)] (localToUnit x) (localToUnit x)`. -/
theorem chebUHalf_outside_eq_evalOpenPath (hq : Fintype.card K % 4 = 1)
    {S : Finset (Option K)} (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1)
    {T : Option K × Option K × Option K} (hT : T ∈ Spectral.orderedTriples S) (m : ℕ)
    (x : Spectral.localSet K) :
    chebUHalf m (TwoCopies.outside T.1 T.2.1 T.2.2 (chartInv hT x)) =
      evalOpenPath K hq [.ordinary (m + 1)] (localToUnit x) (localToUnit x) := by
  set z := chartInv hT x
  have hz0 : z ≠ T.1 := (chartInv_ne_anchors hT x).1
  obtain ⟨e1, e2⟩ := (chart_signs hq hcl hT hz0).mp ⟨x, rfl⟩
  have hsq : projConfR K z T.1 * projConfR K z T.1 = 1 := projConfR_sq_of_ne hq hz0
  have hout : TwoCopies.outside T.1 T.2.1 T.2.2 z = Quartet.vertexV K x := by
    rw [TwoCopies.outside_eq hq, e1, e2, hsq, one_mul, projConfR_symm hq z T.1,
      vertexV_chart hq hcl hT x]
    rfl
  rw [hout, evalOpenPath_ordinary_localToUnit]

omit [Field K] [Fintype K] in
/-- Every `a ∈ rest S T` paired with `T ∈ orderedTriples S` forms a distinct ordered quadruple. -/
theorem mem_orderedQuadruples_of_rest {S : Finset (Option K)}
    {T : Option K × Option K × Option K} (hT : T ∈ Spectral.orderedTriples S)
    {a : Option K} (ha : a ∈ rest S T) :
    (a, T) ∈ Quartet.orderedQuadruples S := by
  obtain ⟨⟨h0, h1, h2⟩, h01, h02, h12⟩ := anchors_mem hT
  obtain ⟨haS, ha0, ha1, ha2⟩ := mem_rest.mp ha
  simp only [Quartet.orderedQuadruples, Finset.mem_filter, Finset.mem_product]
  exact ⟨⟨haS, h0, h1, h2⟩, ha0, ha1, ha2, h01, h02, h12⟩

/-- Interior chart vector on `D = Spectral.localSet K` for triple `T` and coordinate `a : Fin 4`:
`v_T(x) · (mega9Lift (quadY (a, T)))_a` on `chartSupp S T`, and `0` elsewhere. -/
def intChartVec (S : Finset (Option K)) (c : ℝ) {T : Option K × Option K × Option K}
    (hT : T ∈ Spectral.orderedTriples S) (a : Fin 4) (x : Spectral.localSet K) : ℝ :=
  if h : chartInv hT x ∈ rest S T then
    Spectral.cliqueChartVec S T x *
      mega9Lift (quadY (cliqueTripleVec S c) ⟨(chartInv hT x, T),
        mem_orderedQuadruples_of_rest hT h⟩) a
  else 0

/-- At `a = 0`, `intChartVec S c hT 0` is identically the canonical clique chart vector
`Spectral.cliqueChartVec S T`. -/
theorem intChartVec_zero (S : Finset (Option K)) (c : ℝ) {T : Option K × Option K × Option K}
    (hT : T ∈ Spectral.orderedTriples S) :
    intChartVec S c hT 0 = Spectral.cliqueChartVec S T := by
  funext x
  unfold intChartVec
  rw [cliqueChartVec_eq_ite hT x]
  split_ifs <;> simp [mega9Lift]

/-- Deviation chart vector on `D = Spectral.localSet K` for triple `T` and coordinate `r : Fin 3`:
`v_T(x) · (quadD (a, T))_r` on `chartSupp S T`, and `0` elsewhere. -/
def devChartVec (S : Finset (Option K)) (c : ℝ) {T : Option K × Option K × Option K}
    (hT : T ∈ Spectral.orderedTriples S) (r : Fin 3) (x : Spectral.localSet K) : ℝ :=
  if h : chartInv hT x ∈ rest S T then
    Spectral.cliqueChartVec S T x *
      quadD (cliqueTripleVec S c) ⟨(chartInv hT x, T), mem_orderedQuadruples_of_rest hT h⟩ r
  else 0

private lemma sum_quartet_by_triple_chart (hq : Fintype.card K % 4 = 1)
    {S : Finset (Option K)} (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1)
    (hS : 4 ≤ S.card) (m : ℕ)
    (f g : ∀ T ∈ Spectral.orderedTriples S, Spectral.localSet K → ℝ)
    (F G : quartetIndex S → ℝ)
    (hf : ∀ T (hT : T ∈ Spectral.orderedTriples S) x,
      f T hT x = if h : chartInv hT x ∈ rest S T then
        Spectral.cliqueChartVec S T x * F ⟨(chartInv hT x, T), mem_orderedQuadruples_of_rest hT h⟩
      else 0)
    (hg : ∀ T (hT : T ∈ Spectral.orderedTriples S) x,
      g T hT x = if h : chartInv hT x ∈ rest S T then
        Spectral.cliqueChartVec S T x * G ⟨(chartInv hT x, T), mem_orderedQuadruples_of_rest hT h⟩
      else 0) :
    ∑ q : quartetIndex S, quartetWeight S q * (chebUHalf m (quartetVal q) * F q * G q) =
      ((Spectral.orderedTriples S).card : ℝ)⁻¹ *
        ∑ T ∈ (Spectral.orderedTriples S).attach,
          ((localEmb K)ᵀ *ᵥ f T.val T.property) ⬝ᵥ
            evalOpenPath K hq [.ordinary (m + 1)] *ᵥ ((localEmb K)ᵀ *ᵥ g T.val T.property) := by
  have hn3 : (0 : ℝ) < (S.card : ℝ) - 3 := by
    have : (4 : ℝ) ≤ S.card := by exact_mod_cast hS
    linarith
  have hlevel_sq : chartLevel (K := K) S ^ 2 = ((S.card : ℝ) - 3)⁻¹ := by
    rw [chartLevel, inv_pow, Real.sq_sqrt (by positivity), Nat.cast_sub (by omega : 3 ≤ S.card),
      Nat.cast_ofNat]
  have htriple : ∀ T : {T // T ∈ Spectral.orderedTriples S},
      ((localEmb K)ᵀ *ᵥ f T.val T.property) ⬝ᵥ
          evalOpenPath K hq [.ordinary (m + 1)] *ᵥ ((localEmb K)ᵀ *ᵥ g T.val T.property) =
        ((S.card : ℝ) - 3)⁻¹ *
          ∑ a ∈ (rest S T.val).attach,
            chebUHalf m (Quartet.quartetV K a.val T.val.1 T.val.2.1 T.val.2.2) *
              F ⟨(a.val, T.val), mem_orderedQuadruples_of_rest T.property a.property⟩ *
              G ⟨(a.val, T.val), mem_orderedQuadruples_of_rest T.property a.property⟩ := by
    intro T
    rw [dotProduct_evalOpenPath_ordinary_eq]
    have hsupp : ∑ x : Spectral.localSet K,
          chebUHalf m (Quartet.vertexV K x) * f T.val T.property x * g T.val T.property x =
        ∑ x ∈ chartSupp S T.val,
          chebUHalf m (Quartet.vertexV K x) * f T.val T.property x * g T.val T.property x := by
      rw [chartSupp_eq T.property hS,
        ← Finset.sum_subset
          (Finset.filter_subset (fun x => chartInv T.property x ∈ rest S T.val) _)]
      intro x _ hx
      have hnr : chartInv T.property x ∉ rest S T.val := by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hx
      rw [hf T.val T.property x, dite_eq_right hnr, mul_zero, zero_mul]
    rw [hsupp, Finset.mul_sum]
    have hrest_eq : ∑ a ∈ (rest S T.val).attach,
          ((S.card : ℝ) - 3)⁻¹ *
            (chebUHalf m (Quartet.quartetV K a.val T.val.1 T.val.2.1 T.val.2.2) *
              F ⟨(a.val, T.val), mem_orderedQuadruples_of_rest T.property a.property⟩ *
              G ⟨(a.val, T.val), mem_orderedQuadruples_of_rest T.property a.property⟩) =
        ∑ a ∈ rest S T.val,
          if h : a ∈ rest S T.val then
            ((S.card : ℝ) - 3)⁻¹ *
              (chebUHalf m (Quartet.quartetV K a T.val.1 T.val.2.1 T.val.2.2) *
                F ⟨(a, T.val), mem_orderedQuadruples_of_rest T.property h⟩ *
                G ⟨(a, T.val), mem_orderedQuadruples_of_rest T.property h⟩)
          else 0 := by
      rw [← Finset.sum_attach (s := rest S T.val)]
      exact Finset.sum_congr rfl fun a _ => by rw [dite_eq_left a.property]
    rw [hrest_eq]
    refine sum_chartSupp_eq hq hcl T.property hS _ _ fun x hx => ?_
    rw [dite_eq_left hx, hf T.val T.property x, hg T.val T.property x, dite_eq_left hx,
      dite_eq_left hx, cliqueChartVec_eq_ite T.property x, ite_eq_left hx]
    have hrot : Quartet.quartetV K (chartInv T.property x) T.val.1 T.val.2.1 T.val.2.2 =
        Quartet.quartetV K T.val.1 T.val.2.1 T.val.2.2 (chartInv T.property x) := by
      unfold Quartet.quartetV; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
    have hV : Quartet.vertexV K x =
        Quartet.quartetV K T.val.1 T.val.2.1 T.val.2.2 (chartInv T.property x) := by
      obtain ⟨haS, ha0, -, -⟩ := mem_rest.mp hx
      rw [vertexV_chart hq hcl T.property x,
        hcl _ (anchors_mem T.property).1.1 _ haS (Ne.symm ha0), one_mul]
      rfl
    rw [hrot, ← hV, ← hlevel_sq]
    ring
  rw [Finset.sum_congr rfl fun T _ => htriple T, ← Finset.mul_sum, ← mul_assoc,
    ← mul_inv, mul_comm ((Spectral.orderedTriples S).card : ℝ),
    ← card_orderedQuadruples_eq_mul_orderedTriples hS]
  simp only [quartetWeight, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun (q : quartetIndex S) _ =>
      (⟨⟨q.val.2, ?_⟩, ⟨q.val.1, ?_⟩⟩ :
        Σ T : {T // T ∈ Spectral.orderedTriples S}, {a // a ∈ rest S T.val})) ?_ ?_ ?_ ?_
  · obtain ⟨⟨_, h1, h2, h3⟩, _, _, _, h12, h13, h23⟩ := by
      simpa only [Quartet.orderedQuadruples, Finset.mem_filter, Finset.mem_product] using q.property
    simp only [Spectral.orderedTriples, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨h1, h2, h3⟩, h12, h13, h23⟩
  · obtain ⟨⟨h0, _, _, _⟩, h01, h02, h03, _, _, _⟩ := by
      simpa only [Quartet.orderedQuadruples, Finset.mem_filter, Finset.mem_product] using q.property
    exact mem_rest.mpr ⟨h0, h01, h02, h03⟩
  · intro _ _; exact Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩
  · intro q₁ _ q₂ _ h
    have hT : q₁.val.2 = q₂.val.2 := congrArg (fun x => x.1.val) h
    have ha : q₁.val.1 = q₂.val.1 := congrArg (fun x => x.2.val) h
    exact Subtype.ext (Prod.ext ha hT)
  · intro ⟨T, a⟩ _
    refine ⟨⟨(a.val, T.val), mem_orderedQuadruples_of_rest T.property a.property⟩,
      Finset.mem_univ _, rfl⟩
  · intro q _; rfl

/-- **Exact `evalOpenPath [.ordinary (m + 1)]` realization of `quartetChebMode S c m a b`**:
every interior Chebyshev-`U` mode equals the `orderedTriples S` average of the full-torus bilinear
form `⟨Eᵀ (intChartVec a), evalOpenPath K hq [.ordinary (m + 1)] (Eᵀ (intChartVec b))⟩`. -/
theorem quartetChebMode_eq_evalOpenPath (hq : Fintype.card K % 4 = 1)
    {S : Finset (Option K)} (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1)
    (hS : 4 ≤ S.card) (c : ℝ) (m : ℕ) (a b : Fin 4) :
    quartetChebMode S c m a b =
      ((Spectral.orderedTriples S).card : ℝ)⁻¹ *
        ∑ T ∈ (Spectral.orderedTriples S).attach,
          ((localEmb K)ᵀ *ᵥ intChartVec S c T.property a) ⬝ᵥ
            evalOpenPath K hq [.ordinary (m + 1)] *ᵥ
              ((localEmb K)ᵀ *ᵥ intChartVec S c T.property b) :=
  sum_quartet_by_triple_chart hq hcl hS m
    (fun _ hT => intChartVec S c hT a) (fun _ hT => intChartVec S c hT b)
    (fun q => mega9Lift (quadY (cliqueTripleVec S c) q) a)
    (fun q => mega9Lift (quadY (cliqueTripleVec S c) q) b)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)

/-- **Pure clique-vector `evalOpenPath` realization at `(0, 0)`**: `quartetChebMode S c m 0 0`
equals the `orderedTriples S` average of `⟨Eᵀ v_T, evalOpenPath [.ordinary (m + 1)] (Eᵀ v_T)⟩`
with `v_T = Spectral.cliqueChartVec S T`. -/
theorem quartetChebMode_zero_zero_eq_evalOpenPath (hq : Fintype.card K % 4 = 1)
    {S : Finset (Option K)} (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1)
    (hS : 4 ≤ S.card) (c : ℝ) (m : ℕ) :
    quartetChebMode S c m 0 0 =
      ((Spectral.orderedTriples S).card : ℝ)⁻¹ *
        ∑ T ∈ Spectral.orderedTriples S,
          ((localEmb K)ᵀ *ᵥ Spectral.cliqueChartVec S T) ⬝ᵥ
            evalOpenPath K hq [.ordinary (m + 1)] *ᵥ
              ((localEmb K)ᵀ *ᵥ Spectral.cliqueChartVec S T) := by
  rw [quartetChebMode_eq_evalOpenPath hq hcl hS c m 0 0]
  congr 1
  rw [← Finset.sum_attach (s := Spectral.orderedTriples S)]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [intChartVec_zero]

/-- **Exact `evalOpenPath [.ordinary (m + 1)]` realization of `deviationChebMode S c m r s`**. -/
theorem deviationChebMode_eq_evalOpenPath (hq : Fintype.card K % 4 = 1)
    {S : Finset (Option K)} (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1)
    (hS : 4 ≤ S.card) (c : ℝ) (m : ℕ) (r s : Fin 3) :
    deviationChebMode S c m r s =
      ((Spectral.orderedTriples S).card : ℝ)⁻¹ *
        ∑ T ∈ (Spectral.orderedTriples S).attach,
          ((localEmb K)ᵀ *ᵥ devChartVec S c T.property r) ⬝ᵥ
            evalOpenPath K hq [.ordinary (m + 1)] *ᵥ
              ((localEmb K)ᵀ *ᵥ devChartVec S c T.property s) :=
  sum_quartet_by_triple_chart hq hcl hS m
    (fun _ hT => devChartVec S c hT r) (fun _ hT => devChartVec S c hT s)
    (fun q => quadD (cliqueTripleVec S c) q r)
    (fun q => quadD (cliqueTripleVec S c) q s)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)

/-- Exact single-triple quadratic-form formula for `tripleAvg S (chebUHalf m) T`: equals
`⟨Eᵀ v_T, evalOpenPath K hq [.ordinary (m + 1)] (Eᵀ v_T)⟩`. -/
theorem tripleAvg_chebUHalf_eq_evalOpenPath (hq : Fintype.card K % 4 = 1)
    {S : Finset (Option K)} (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1)
    (hS : 4 ≤ S.card) {T : Option K × Option K × Option K}
    (hT : T ∈ Spectral.orderedTriples S) (m : ℕ) :
    tripleAvg S (chebUHalf m) T.1 T.2.1 T.2.2 =
      ((localEmb K)ᵀ *ᵥ Spectral.cliqueChartVec S T) ⬝ᵥ
        evalOpenPath K hq [.ordinary (m + 1)] *ᵥ
          ((localEmb K)ᵀ *ᵥ Spectral.cliqueChartVec S T) := by
  have hlevel_sq : chartLevel (K := K) S ^ 2 = ((S.card : ℝ) - 3)⁻¹ := by
    rw [chartLevel, inv_pow, Real.sq_sqrt (by positivity), Nat.cast_sub (by omega : 3 ≤ S.card),
      Nat.cast_ofNat]
  rw [dotProduct_evalOpenPath_ordinary_eq]
  have hsupp : ∑ x : Spectral.localSet K,
        chebUHalf m (Quartet.vertexV K x) * Spectral.cliqueChartVec S T x *
          Spectral.cliqueChartVec S T x =
      ∑ x ∈ chartSupp S T,
        chebUHalf m (Quartet.vertexV K x) * Spectral.cliqueChartVec S T x *
          Spectral.cliqueChartVec S T x := by
    rw [chartSupp_eq hT hS,
      ← Finset.sum_subset (Finset.filter_subset (fun x => chartInv hT x ∈ rest S T) _)]
    intro x _ hx
    have hnr : chartInv hT x ∉ rest S T := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hx
    rw [cliqueChartVec_eq_ite hT x, ite_eq_right hnr, mul_zero]
  rw [hsupp, tripleAvg, Finset.mul_sum]
  have hrest_eq : ((S.erase T.1).erase T.2.1).erase T.2.2 = rest S T := by
    ext u
    simp only [Finset.mem_erase, mem_rest]
    tauto
  rw [hrest_eq]
  refine (sum_chartSupp_eq hq hcl hT hS _ _ fun x hx => ?_).symm
  rw [cliqueChartVec_eq_ite hT x, ite_eq_left hx]
  obtain ⟨haS, ha0, -, -⟩ := mem_rest.mp hx
  have hV : Quartet.vertexV K x = Quartet.quartetV K T.1 T.2.1 T.2.2 (chartInv hT x) := by
    rw [vertexV_chart hq hcl hT x, hcl _ (anchors_mem hT).1.1 _ haS (Ne.symm ha0), one_mul]
    rfl
  rw [hV, ← hlevel_sq]
  ring

/-- **Exact `evalOpenPath` formula for `quartetChebMode S c m 0 r.succ`** purely in terms of
`cliqueTripleVec` and `⟨Eᵀ v_T, evalOpenPath [.ordinary (m + 1)] (Eᵀ v_T)⟩`. -/
theorem quartetChebMode_zero_succ_eq_evalOpenPath (hq : Fintype.card K % 4 = 1)
    {S : Finset (Option K)} (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1)
    (hS : 4 ≤ S.card) (c : ℝ) (m : ℕ) (r : Fin 3) :
    quartetChebMode S c m 0 r.succ =
      ((Spectral.orderedTriples S).card : ℝ)⁻¹ *
        ∑ T ∈ Spectral.orderedTriples S,
          cliqueTripleVec S c T.1 T.2.1 T.2.2 r *
            (((localEmb K)ᵀ *ᵥ Spectral.cliqueChartVec S T) ⬝ᵥ
              evalOpenPath K hq [.ordinary (m + 1)] *ᵥ
                ((localEmb K)ᵀ *ᵥ Spectral.cliqueChartVec S T)) := by
  rw [quartetChebMode_zero_succ_eq_tripleAvg hS c m r]
  congr 1
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [tripleAvg_chebUHalf_eq_evalOpenPath hq hcl hS hT m, mul_comm]

/-- **Exact `evalOpenPath` formula for `quartetChebMode S c m r.succ s.succ +
deviationChebMode S c m r s`** purely in terms of `cliqueTripleVec` and
`⟨Eᵀ v_T, evalOpenPath [.ordinary (m + 1)] (Eᵀ v_T)⟩`. -/
theorem quartetChebMode_add_dev_eq_evalOpenPath (hq : Fintype.card K % 4 = 1)
    {S : Finset (Option K)} (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1)
    (hS : 4 ≤ S.card) (c : ℝ) (m : ℕ) (r s : Fin 3) :
    quartetChebMode S c m r.succ s.succ + deviationChebMode S c m r s =
      ((Spectral.orderedTriples S).card : ℝ)⁻¹ *
        ∑ T ∈ Spectral.orderedTriples S,
          (cliqueTripleVec S c T.1 T.2.1 T.2.2 r * cliqueTripleVec S c T.1 T.2.1 T.2.2 s) *
            (((localEmb K)ᵀ *ᵥ Spectral.cliqueChartVec S T) ⬝ᵥ
              evalOpenPath K hq [.ordinary (m + 1)] *ᵥ
                ((localEmb K)ᵀ *ᵥ Spectral.cliqueChartVec S T)) := by
  rw [quartetChebMode_add_deviationChebMode_eq_tripleAvg hS c m r s]
  congr 1
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [tripleAvg_chebUHalf_eq_evalOpenPath hq hcl hS hT m, mul_comm]

/-! ### Exterior chart vectors (`v_T`, `X v_T`, `X D_r v_T`, `X² v_T`) and `extChebMode` bridge -/

/-- Signed chart-exterior vector on `D = Spectral.localSet K` for a distinct anchor triple `T`
and coordinate `a : Fin 5`: equals `C_{T₀, z} · cliqueExtVec S c (T, z) a` on chart points lying
over `z = chartInv hT x ∈ Sᶜ`, and `0` on `chartSupp S T`. -/
def extSignedChartVec (S : Finset (Option K)) (c : ℝ) {T : Option K × Option K × Option K}
    (hT : T ∈ Spectral.orderedTriples S) (a : Fin 5) (x : Spectral.localSet K) : ℝ :=
  if h : chartInv hT x ∈ Sᶜ then
    projConfR K T.1 (chartInv hT x) *
      cliqueExtVec S c (⟨T.1, (anchors_mem hT).1.1⟩, ⟨T.2.1, (anchors_mem hT).1.2.1⟩,
        ⟨T.2.2, (anchors_mem hT).1.2.2⟩, ⟨chartInv hT x, h⟩) a
  else 0

private lemma localX_chart_eq (hq : Fintype.card K % 4 = 1)
    {S : Finset (Option K)} (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1)
    {T : Option K × Option K × Option K} (hT : T ∈ Spectral.orderedTriples S)
    (x y : Spectral.localSet K) :
    Spectral.localX K x y =
      projConfR K T.1 (chartInv hT x) * projConfR K T.1 (chartInv hT y) *
        projU K (chartInv hT x) (chartInv hT y) := by
  have hsw := Spectral.projConfR_chart_switching hq (chartMap_spec hT).1
    (chartMap_spec hT).2.1 (chartMap_spec hT).2.2
    (hcl _ (anchors_mem hT).1.1 _ (anchors_mem hT).1.2.1 (anchors_mem hT).2.1)
    (hcl _ (anchors_mem hT).1.1 _ (anchors_mem hT).1.2.2 (anchors_mem hT).2.2.1)
    (hcl _ (anchors_mem hT).1.2.1 _ (anchors_mem hT).1.2.2 (anchors_mem hT).2.2.2)
    (chartInv_ne_anchors hT x).1 (chartInv_ne_anchors hT y).1
  rw [chartMap_chartInv, chartMap_chartInv] at hsw
  simp only [Spectral.localX, Spectral.projU, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    hsw]
  ring

private lemma localX_mulVec_cliqueChartVec_apply (hq : Fintype.card K % 4 = 1)
    {S : Finset (Option K)} (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1)
    (hS : 4 ≤ S.card) {T : Option K × Option K × Option K}
    (hT : T ∈ Spectral.orderedTriples S) (x : Spectral.localSet K) :
    (Spectral.localX K *ᵥ Spectral.cliqueChartVec S T) x =
      projConfR K T.1 (chartInv hT x) *
        (projU K *ᵥ LastCross.tripleV S T.1 T.2.1 T.2.2) (chartInv hT x) := by
  rw [Matrix.mulVec, dotProduct, sum_mul_cliqueChartVec]
  have hterm : ∀ y : Spectral.localSet K, chartInv hT y ∈ rest S T →
      Spectral.localX K x y =
        projConfR K T.1 (chartInv hT x) * projU K (chartInv hT x) (chartInv hT y) := by
    intro y hy
    obtain ⟨hbS, hb0, -, -⟩ := mem_rest.mp hy
    rw [localX_chart_eq hq hcl hT x y, hcl _ (anchors_mem hT).1.1 _ hbS (Ne.symm hb0), mul_one]
  rw [sum_chartSupp_eq hq hcl hT hS _
    (fun b => projConfR K T.1 (chartInv hT x) * projU K (chartInv hT x) b) hterm,
    ← Finset.mul_sum]
  have hT_eq : (LastCross.remaining S T.1 T.2.1).erase T.2.2 = rest S T := by
    ext u; simp only [LastCross.remaining, Finset.mem_erase, mem_rest]; tauto
  have hcard : ((LastCross.remaining S T.1 T.2.1).erase T.2.2).card = S.card - 3 := by
    obtain ⟨⟨h0, h1, h2⟩, h01, h02, h12⟩ := anchors_mem hT
    have hm1 : T.2.1 ∈ S.erase T.1 := Finset.mem_erase.mpr ⟨h01.symm, h1⟩
    have hm2 : T.2.2 ∈ LastCross.remaining S T.1 T.2.1 :=
      Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_erase.mpr ⟨h02.symm, h2⟩⟩
    rw [Finset.card_erase_of_mem hm2, LastCross.remaining, Finset.card_erase_of_mem hm1,
      Finset.card_erase_of_mem h0]
    omega
  have hrhs : (projU K *ᵥ LastCross.tripleV S T.1 T.2.1 T.2.2) (chartInv hT x) =
      chartLevel (K := K) S * ∑ b ∈ rest S T, projU K (chartInv hT x) b := by
    rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ (rest S T))]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [LastCross.tripleV, cliqueVec, hT_eq, ite_eq_left hb, ← hT_eq, hcard, chartLevel, one_div]
      ring
    · intro b _ hb
      rw [LastCross.tripleV, cliqueVec, hT_eq, ite_eq_right hb, mul_zero]
  rw [hrhs]
  ring

/-- **Exact exterior coordinate-0 identification**: on exterior chart points
`z = chartInv hT x ∈ Sᶜ`, `extSignedChartVec S c hT 0 x` equals
`√((|S| - 3) / |S|) · (X *ᵥ v_T) x + 3 / √(|S| · q)`. -/
theorem extSignedChartVec_zero_eq (hq : Fintype.card K % 4 = 1)
    {S : Finset (Option K)} (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1)
    (hS : 4 ≤ S.card) {T : Option K × Option K × Option K}
    (hT : T ∈ Spectral.orderedTriples S) (c : ℝ) {x : Spectral.localSet K}
    (hx : chartInv hT x ∈ Sᶜ) :
    extSignedChartVec S c hT 0 x =
      Real.sqrt (((S.card - 3 : ℕ) : ℝ) / (S.card : ℝ)) *
          (Spectral.localX K *ᵥ Spectral.cliqueChartVec S T) x +
        3 / Real.sqrt ((S.card : ℝ) * (Fintype.card K : ℝ)) := by
  set z := chartInv hT x
  have hz0 : z ≠ T.1 := (chartInv_ne_anchors hT x).1
  obtain ⟨e1, e2⟩ := (chart_signs hq hcl hT hz0).mp ⟨x, rfl⟩
  have hsq : projConfR K z T.1 * projConfR K z T.1 = 1 := projConfR_sq_of_ne hq hz0
  have hmask : TwoCopies.mask T.1 T.2.1 T.2.2 z = 1 := by
    unfold TwoCopies.mask
    rw [e1, e2, hsq]
    ring
  have hT_eq : (LastCross.remaining S T.1 T.2.1).erase T.2.2 = rest S T := by
    ext u; simp only [LastCross.remaining, Finset.mem_erase, mem_rest]; tauto
  have hcard : ((LastCross.remaining S T.1 T.2.1).erase T.2.2).card = S.card - 3 := by
    obtain ⟨⟨h0, h1, h2⟩, h01, h02, h12⟩ := anchors_mem hT
    have hm1 : T.2.1 ∈ S.erase T.1 := Finset.mem_erase.mpr ⟨h01.symm, h1⟩
    have hm2 : T.2.2 ∈ LastCross.remaining S T.1 T.2.1 :=
      Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_erase.mpr ⟨h02.symm, h2⟩⟩
    rw [Finset.card_erase_of_mem hm2, LastCross.remaining, Finset.card_erase_of_mem hm1,
      Finset.card_erase_of_mem h0]
    omega
  have hsumS : ∑ b ∈ S, projConfR K z b =
      3 * projConfR K z T.1 + ∑ b ∈ rest S T, projConfR K z b := by
    obtain ⟨⟨h0, h1, h2⟩, h01, h02, h12⟩ := anchors_mem hT
    have hm1 : T.2.1 ∈ S.erase T.1 := Finset.mem_erase.mpr ⟨h01.symm, h1⟩
    have hm2 : T.2.2 ∈ (S.erase T.1).erase T.2.1 :=
      Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_erase.mpr ⟨h02.symm, h2⟩⟩
    have hrest : ((S.erase T.1).erase T.2.1).erase T.2.2 = rest S T := by
      ext u; simp only [Finset.mem_erase, mem_rest]; tauto
    rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ hm1,
      ← Finset.add_sum_erase _ _ hm2, hrest, e1, e2]
    ring
  have hznS : z ∉ S := Finset.mem_compl.mp hx
  have hextW : extW S z =
      (Real.sqrt ((S.card : ℝ) * (Fintype.card K : ℝ)))⁻¹ * ∑ b ∈ S, projConfR K z b := by
    rw [extW, Pi.sub_apply, Pi.smul_apply, cliqueVec, ite_eq_right hznS, smul_zero, sub_zero,
      Matrix.mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ S)]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [projU, Matrix.smul_apply, smul_eq_mul, cliqueVec, ite_eq_left hb,
        Real.sqrt_mul (Nat.cast_nonneg _), mul_inv, one_div, one_div]
      ring
    · intro b _ hb
      rw [cliqueVec, ite_eq_right hb, mul_zero]
  have htripleU : (projU K *ᵥ LastCross.tripleV S T.1 T.2.1 T.2.2) z =
      (Real.sqrt (((S.card - 3 : ℕ) : ℝ) * (Fintype.card K : ℝ)))⁻¹ *
        ∑ b ∈ rest S T, projConfR K z b := by
    rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ (rest S T))]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [projU, Matrix.smul_apply, smul_eq_mul, LastCross.tripleV, cliqueVec, hT_eq,
        ite_eq_left hb, ← hT_eq, hcard, Real.sqrt_mul (Nat.cast_nonneg _), mul_inv, one_div,
        one_div]
      ring
    · intro b _ hb
      rw [LastCross.tripleV, cliqueVec, hT_eq, ite_eq_right hb, mul_zero]
  have hs0 : Real.sqrt (S.card : ℝ) ≠ 0 := by
    have : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
    exact (Real.sqrt_pos.mpr this).ne'
  have hs3 : Real.sqrt ((S.card - 3 : ℕ) : ℝ) ≠ 0 := by
    have : (0 : ℝ) < ((S.card - 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < S.card - 3)
    exact (Real.sqrt_pos.mpr this).ne'
  have hsqq : Real.sqrt (Fintype.card K : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos (α := K))).ne'
  have hsqT : projConfR K T.1 z * projConfR K T.1 z = 1 := by
    rw [projConfR_symm hq T.1 z]
    exact hsq
  rw [extSignedChartVec, dite_eq_left hx, cliqueExtVec_zero, extW0, TwoCopies.weight, hmask,
    one_mul, hextW, hsumS, localX_mulVec_cliqueChartVec_apply hq hcl hS hT x, htripleU,
    Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_mul (Nat.cast_nonneg _), projConfR_symm hq z T.1]
  have hterm1 : projConfR K T.1 z * ((Real.sqrt (S.card : ℝ) * Real.sqrt (Fintype.card K : ℝ))⁻¹ *
        (3 * projConfR K T.1 z + ∑ b ∈ rest S T, projConfR K z b)) =
      (projConfR K T.1 z * projConfR K T.1 z) *
        (3 / (Real.sqrt (S.card : ℝ) * Real.sqrt (Fintype.card K : ℝ))) +
      projConfR K T.1 z *
        ((Real.sqrt (S.card : ℝ) * Real.sqrt (Fintype.card K : ℝ))⁻¹ *
          ∑ b ∈ rest S T, projConfR K z b) := by ring
  rw [hterm1, hsqT, one_mul]
  field_simp
  ring

/-- **Exact exterior coordinates `1, 2, 3` identification**: on exterior chart points
`z = chartInv hT x ∈ Sᶜ`, `extSignedChartVec S c hT r.castSucc.succ x` equals
`(X *ᵥ (diagF K (fun t => vertexPolyVec c t r) *ᵥ v_T)) x` identically. -/
theorem extSignedChartVec_wHi_eq (hq : Fintype.card K % 4 = 1)
    {S : Finset (Option K)} (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1)
    (hS : 4 ≤ S.card) {T : Option K × Option K × Option K}
    (hT : T ∈ Spectral.orderedTriples S) (c : ℝ) (r : Fin 3) {x : Spectral.localSet K}
    (hx : chartInv hT x ∈ Sᶜ) :
    extSignedChartVec S c hT r.castSucc.succ x =
      (Spectral.localX K *ᵥ
        (diagF K (fun t => vertexPolyVec c t r) *ᵥ Spectral.cliqueChartVec S T)) x := by
  set z := chartInv hT x
  have hz0 : z ≠ T.1 := (chartInv_ne_anchors hT x).1
  obtain ⟨e1, e2⟩ := (chart_signs hq hcl hT hz0).mp ⟨x, rfl⟩
  have hsq : projConfR K z T.1 * projConfR K z T.1 = 1 := projConfR_sq_of_ne hq hz0
  have hmask : TwoCopies.mask T.1 T.2.1 T.2.2 z = 1 := by
    unfold TwoCopies.mask
    rw [e1, e2, hsq]
    ring
  have hd : extDistinct (S := S) (⟨T.1, (anchors_mem hT).1.1⟩, ⟨T.2.1, (anchors_mem hT).1.2.1⟩,
      ⟨T.2.2, (anchors_mem hT).1.2.2⟩, ⟨z, hx⟩) := (anchors_mem hT).2
  have hT_eq : (LastCross.remaining S T.1 T.2.1).erase T.2.2 = rest S T := by
    ext u; simp only [LastCross.remaining, Finset.mem_erase, mem_rest]; tauto
  have hcard : ((LastCross.remaining S T.1 T.2.1).erase T.2.2).card = S.card - 3 := by
    obtain ⟨⟨h0, h1, h2⟩, h01, h02, h12⟩ := anchors_mem hT
    have hm1 : T.2.1 ∈ S.erase T.1 := Finset.mem_erase.mpr ⟨h01.symm, h1⟩
    have hm2 : T.2.2 ∈ LastCross.remaining S T.1 T.2.1 :=
      Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_erase.mpr ⟨h02.symm, h2⟩⟩
    rw [Finset.card_erase_of_mem hm2, LastCross.remaining, Finset.card_erase_of_mem hm1,
      Finset.card_erase_of_mem h0]
    omega
  rw [extSignedChartVec, dite_eq_left hx, cliqueExtVec_succ]
  have hw : cliqueExtWHi S c (⟨T.1, (anchors_mem hT).1.1⟩, ⟨T.2.1, (anchors_mem hT).1.2.1⟩,
      ⟨T.2.2, (anchors_mem hT).1.2.2⟩, ⟨z, hx⟩) r.castSucc =
      (projU K *ᵥ cliqueWeightedInput S c T.1 T.2.1 T.2.2 r) z := by
    fin_cases r <;> simp [cliqueExtWHi, hd, hmask]
  rw [hw]
  have hX_rhs : (Spectral.localX K *ᵥ
        (diagF K (fun t => vertexPolyVec c t r) *ᵥ Spectral.cliqueChartVec S T)) x =
      chartLevel (K := K) S * ∑ b ∈ rest S T,
        projConfR K T.1 z * projU K z b *
          vertexPolyVec c (Quartet.quartetV K T.1 T.2.1 T.2.2 b) r := by
    rw [Matrix.mulVec, dotProduct]
    have hrew : ∑ y : Spectral.localSet K, Spectral.localX K x y *
          (diagF K (fun t => vertexPolyVec c t r) *ᵥ Spectral.cliqueChartVec S T) y =
        ∑ y : Spectral.localSet K,
          (Spectral.localX K x y * vertexPolyVec c (Quartet.vertexV K y) r) *
            Spectral.cliqueChartVec S T y := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [diagF, Matrix.mulVec_diagonal]
      ring
    rw [hrew, sum_mul_cliqueChartVec]
    congr 1
    refine sum_chartSupp_eq hq hcl hT hS _ _ fun y hy => ?_
    obtain ⟨hbS, hb0, -, -⟩ := mem_rest.mp hy
    have hV : Quartet.vertexV K y = Quartet.quartetV K T.1 T.2.1 T.2.2 (chartInv hT y) := by
      rw [vertexV_chart hq hcl hT y, hcl _ (anchors_mem hT).1.1 _ hbS (Ne.symm hb0), one_mul]
      rfl
    rw [localX_chart_eq hq hcl hT x y, hcl _ (anchors_mem hT).1.1 _ hbS (Ne.symm hb0), mul_one, hV]
  rw [hX_rhs, Matrix.mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ (rest S T))]
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [cliqueWeightedInput, LastCross.tripleV, cliqueVec, hT_eq, ite_eq_left hb, ← hT_eq, hcard,
      chartLevel, one_div]
    ring
  · intro b _ hb
    rw [cliqueWeightedInput, LastCross.tripleV, cliqueVec, hT_eq, ite_eq_right hb, mul_zero,
      mul_zero]

/-- **Exact exterior coordinate-4 (`w₄ = X² v_T`) identification**: on exterior chart points
`z = chartInv hT x ∈ Sᶜ`, `extSignedChartVec S c hT 4 x` equals
`((Spectral.localX K * Spectral.localX K) *ᵥ Spectral.cliqueChartVec S T) x` identically. -/
theorem extSignedChartVec_four_eq (hq : Fintype.card K % 4 = 1)
    {S : Finset (Option K)} (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1)
    (hS : 4 ≤ S.card) {T : Option K × Option K × Option K}
    (hT : T ∈ Spectral.orderedTriples S) (c : ℝ) {x : Spectral.localSet K}
    (hx : chartInv hT x ∈ Sᶜ) :
    extSignedChartVec S c hT 4 x =
      ((Spectral.localX K * Spectral.localX K) *ᵥ Spectral.cliqueChartVec S T) x := by
  set z := chartInv hT x
  have hz0 : z ≠ T.1 := (chartInv_ne_anchors hT x).1
  have hz1 : z ≠ T.2.1 := (chartInv_ne_anchors hT x).2.1
  have hz2 : z ≠ T.2.2 := (chartInv_ne_anchors hT x).2.2
  obtain ⟨e1, e2⟩ := (chart_signs hq hcl hT hz0).mp ⟨x, rfl⟩
  have hsurv_z : LastCross.survives T.1 T.2.1 T.2.2 z :=
    ⟨hz0, hz1, hz2, e1.symm, e1.trans e2.symm⟩
  have hd : extDistinct (S := S) (⟨T.1, (anchors_mem hT).1.1⟩, ⟨T.2.1, (anchors_mem hT).1.2.1⟩,
      ⟨T.2.2, (anchors_mem hT).1.2.2⟩, ⟨z, hx⟩) := (anchors_mem hT).2
  rw [extSignedChartVec, dite_eq_left hx]
  have hw4 : cliqueExtVec S c (⟨T.1, (anchors_mem hT).1.1⟩, ⟨T.2.1, (anchors_mem hT).1.2.1⟩,
      ⟨T.2.2, (anchors_mem hT).1.2.2⟩, ⟨z, hx⟩) 4 =
      LastCross.secondImage T.1 T.2.1 T.2.2 (LastCross.tripleV S T.1 T.2.1 T.2.2) z := by
    simp [cliqueExtVec, extVec, cliqueExtWHi, hd]
  rw [hw4, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
  have hstep : ∀ y : Spectral.localSet K,
      Spectral.localX K x y * (Spectral.localX K *ᵥ Spectral.cliqueChartVec S T) y =
        projConfR K T.1 z * (projU K z (chartInv hT y) *
          (projU K *ᵥ LastCross.tripleV S T.1 T.2.1 T.2.2) (chartInv hT y)) := by
    intro y
    rw [localX_chart_eq hq hcl hT x y, localX_mulVec_cliqueChartVec_apply hq hcl hS hT y]
    have hsqy : projConfR K T.1 (chartInv hT y) * projConfR K T.1 (chartInv hT y) = 1 :=
      projConfR_sq_of_ne hq (chartInv_ne_anchors hT y).1.symm
    calc projConfR K T.1 z * projConfR K T.1 (chartInv hT y) * projU K z (chartInv hT y) *
            (projConfR K T.1 (chartInv hT y) *
              (projU K *ᵥ LastCross.tripleV S T.1 T.2.1 T.2.2) (chartInv hT y))
        = (projConfR K T.1 (chartInv hT y) * projConfR K T.1 (chartInv hT y)) *
            (projConfR K T.1 z * (projU K z (chartInv hT y) *
              (projU K *ᵥ LastCross.tripleV S T.1 T.2.1 T.2.2) (chartInv hT y))) := by ring
      _ = _ := by rw [hsqy, one_mul]
  rw [Finset.sum_congr rfl fun y _ => hstep y, ← Finset.mul_sum]
  rw [LastCross.secondImage, Pi.mul_apply, LastCross.keep, ite_eq_left hsurv_z, one_mul,
    LastCross.twoStep, Matrix.mulVec, dotProduct]
  congr 1
  classical
  have hkeep_eq : ∑ u : Option K, projU K z u *
        (LastCross.keep T.1 T.2.1 T.2.2 * (projU K *ᵥ LastCross.tripleV S T.1 T.2.1 T.2.2)) u =
      ∑ u ∈ Finset.univ.filter (LastCross.survives T.1 T.2.1 T.2.2),
        projU K z u * (projU K *ᵥ LastCross.tripleV S T.1 T.2.1 T.2.2) u := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Pi.mul_apply, LastCross.keep]
    split_ifs <;> ring
  rw [hkeep_eq]
  refine (Finset.sum_bij (fun (y : Spectral.localSet K) _ => chartInv hT y) ?_
    (fun y₁ _ y₂ _ h => chartInv_injective hT h) ?_ (fun _ _ => rfl)).symm
  · intro y _
    obtain ⟨n0, n1, n2⟩ := chartInv_ne_anchors hT y
    obtain ⟨s1, s2⟩ := (chart_signs hq hcl hT n0).mp ⟨y, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨n0, n1, n2, s1.symm, s1.trans s2.symm⟩⟩
  · intro u hu
    obtain ⟨n0, _, _, s1, s2⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨y, hy⟩ := (chart_signs hq hcl hT n0).mpr ⟨s1.symm, (s1.trans s2).symm⟩
    exact ⟨y, Finset.mem_univ _, hy⟩

private lemma extVec_eq_zero_of_not_signsAgree (hq : Fintype.card K % 4 = 1)
    {S : Finset (Option K)} {T : Option K × Option K × Option K}
    (hT : T ∈ Spectral.orderedTriples S) (c : ℝ) {z : Option K} (hz : z ∈ Sᶜ)
    (hns : ¬ SignsAgree T z) (a : Fin 5) :
    cliqueExtVec S c (⟨T.1, (anchors_mem hT).1.1⟩, ⟨T.2.1, (anchors_mem hT).1.2.1⟩,
      ⟨T.2.2, (anchors_mem hT).1.2.2⟩, ⟨z, hz⟩) a = 0 := by
  have hz0 : z ≠ T.1 := ne_of_mem_of_not_mem (anchors_mem hT).1.1 (Finset.mem_compl.mp hz) |>.symm
  have hz1 : z ≠ T.2.1 :=
    ne_of_mem_of_not_mem (anchors_mem hT).1.2.1 (Finset.mem_compl.mp hz) |>.symm
  have hz2 : z ≠ T.2.2 :=
    ne_of_mem_of_not_mem (anchors_mem hT).1.2.2 (Finset.mem_compl.mp hz) |>.symm
  have hmask : TwoCopies.mask T.1 T.2.1 T.2.2 z = 0 := by
    have h0 : projConfR K z T.1 = 1 ∨ projConfR K z T.1 = -1 :=
      sq_eq_one_iff.mp (projConfR_sq_eq_one_of_ne hq hz0)
    have h1 : projConfR K z T.2.1 = 1 ∨ projConfR K z T.2.1 = -1 :=
      sq_eq_one_iff.mp (projConfR_sq_eq_one_of_ne hq hz1)
    have h2 : projConfR K z T.2.2 = 1 ∨ projConfR K z T.2.2 = -1 :=
      sq_eq_one_iff.mp (projConfR_sq_eq_one_of_ne hq hz2)
    unfold SignsAgree at hns
    unfold TwoCopies.mask
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      simp [h0, h1, h2] at hns ⊢
  have hnsurv : ¬ LastCross.survives T.1 T.2.1 T.2.2 z := fun hs =>
    hns ⟨hs.2.2.2.1.symm, (hs.2.2.2.1.trans hs.2.2.2.2).symm⟩
  have hkeep : LastCross.keep T.1 T.2.1 T.2.2 z = 0 := by
    simp [LastCross.keep, hnsurv]
  have hd : extDistinct (S := S) (⟨T.1, (anchors_mem hT).1.1⟩, ⟨T.2.1, (anchors_mem hT).1.2.1⟩,
      ⟨T.2.2, (anchors_mem hT).1.2.2⟩, ⟨z, hz⟩) := (anchors_mem hT).2
  fin_cases a
  · simp [cliqueExtVec, extVec, extW0, TwoCopies.weight, hmask]
  · simp [cliqueExtVec, extVec, cliqueExtWHi, hd, hmask]
  · simp [cliqueExtVec, extVec, cliqueExtWHi, hd, hmask]
  · simp [cliqueExtVec, extVec, cliqueExtWHi, hd, hmask]
  · simp [cliqueExtVec, extVec, cliqueExtWHi, hd, LastCross.secondImage, hkeep]

private lemma ext_triple_chart_bilinear (hq : Fintype.card K % 4 = 1)
    {S : Finset (Option K)} (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1)
    (hS : 4 ≤ S.card) (c : ℝ) (m : ℕ) (a b : Fin 5)
    {T : Option K × Option K × Option K} (hT : T ∈ Spectral.orderedTriples S) :
    ∑ z : ↥(Sᶜ),
        chebUHalf m (extVal (⟨T.1, (anchors_mem hT).1.1⟩, ⟨T.2.1, (anchors_mem hT).1.2.1⟩,
          ⟨T.2.2, (anchors_mem hT).1.2.2⟩, z)) *
        cliqueExtVec S c (⟨T.1, (anchors_mem hT).1.1⟩, ⟨T.2.1, (anchors_mem hT).1.2.1⟩,
          ⟨T.2.2, (anchors_mem hT).1.2.2⟩, z) a *
        cliqueExtVec S c (⟨T.1, (anchors_mem hT).1.1⟩, ⟨T.2.1, (anchors_mem hT).1.2.1⟩,
          ⟨T.2.2, (anchors_mem hT).1.2.2⟩, z) b =
      ((localEmb K)ᵀ *ᵥ extSignedChartVec S c hT a) ⬝ᵥ
        evalOpenPath K hq [.ordinary (m + 1)] *ᵥ
          ((localEmb K)ᵀ *ᵥ extSignedChartVec S c hT b) := by
  rw [dotProduct_evalOpenPath_ordinary_eq]
  have hfilt : ∑ x : Spectral.localSet K,
        chebUHalf m (Quartet.vertexV K x) * extSignedChartVec S c hT a x *
          extSignedChartVec S c hT b x =
      ∑ x ∈ Finset.univ.filter (fun x => Spectral.cliqueChartVec S T x = 0),
        chebUHalf m (Quartet.vertexV K x) * extSignedChartVec S c hT a x *
          extSignedChartVec S c hT b x := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun x => Spectral.cliqueChartVec S T x = 0) _)]
    intro x _ hx
    have hne : Spectral.cliqueChartVec S T x ≠ 0 := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hx
    have hmem : chartInv hT x ∈ S := by
      rw [cliqueChartVec_eq_ite hT x] at hne
      by_contra hnS
      have hnr : chartInv hT x ∉ rest S T := fun hr => hnS (mem_rest.mp hr).1
      exact hne (ite_eq_right hnr)
    have hnc : chartInv hT x ∉ Sᶜ := by simpa using hmem
    rw [extSignedChartVec, dite_eq_right hnc, mul_zero, zero_mul]
  rw [hfilt]
  have hsum_z : ∑ z : ↥(Sᶜ),
        chebUHalf m (extVal (⟨T.1, (anchors_mem hT).1.1⟩, ⟨T.2.1, (anchors_mem hT).1.2.1⟩,
          ⟨T.2.2, (anchors_mem hT).1.2.2⟩, z)) *
        cliqueExtVec S c (⟨T.1, (anchors_mem hT).1.1⟩, ⟨T.2.1, (anchors_mem hT).1.2.1⟩,
          ⟨T.2.2, (anchors_mem hT).1.2.2⟩, z) a *
        cliqueExtVec S c (⟨T.1, (anchors_mem hT).1.1⟩, ⟨T.2.1, (anchors_mem hT).1.2.1⟩,
          ⟨T.2.2, (anchors_mem hT).1.2.2⟩, z) b =
      ∑ z ∈ Sᶜ.filter (SignsAgree T),
        if h : z ∈ Sᶜ then
          chebUHalf m (TwoCopies.outside T.1 T.2.1 T.2.2 z) *
          cliqueExtVec S c (⟨T.1, (anchors_mem hT).1.1⟩, ⟨T.2.1, (anchors_mem hT).1.2.1⟩,
            ⟨T.2.2, (anchors_mem hT).1.2.2⟩, ⟨z, h⟩) a *
          cliqueExtVec S c (⟨T.1, (anchors_mem hT).1.1⟩, ⟨T.2.1, (anchors_mem hT).1.2.1⟩,
            ⟨T.2.2, (anchors_mem hT).1.2.2⟩, ⟨z, h⟩) b
        else 0 := by
    symm
    rw [Finset.sum_subset (Finset.filter_subset (SignsAgree T) (Sᶜ))]
    · rw [← Finset.sum_attach (s := Sᶜ)]
      refine Finset.sum_congr rfl fun z _ => by rw [dite_eq_left z.property]; rfl
    · intro z hz hns
      rw [dite_eq_left hz]
      have hna : ¬ SignsAgree T z := fun h => hns (Finset.mem_filter.mpr ⟨hz, h⟩)
      rw [extVec_eq_zero_of_not_signsAgree hq hT c hz hna a, mul_zero, zero_mul]
  rw [hsum_z]
  refine (sum_chartExterior_eq hq hcl hT hS _ _ fun x hxS => ?_).symm
  have hxc : chartInv hT x ∈ Sᶜ := Finset.mem_compl.mpr hxS
  rw [dite_eq_left hxc, extSignedChartVec, dite_eq_left hxc, extSignedChartVec, dite_eq_left hxc]
  have hsq : projConfR K T.1 (chartInv hT x) * projConfR K T.1 (chartInv hT x) = 1 :=
    projConfR_sq_of_ne hq (chartInv_ne_anchors hT x).1.symm
  have hU : chebUHalf m (Quartet.vertexV K x) =
      chebUHalf m (TwoCopies.outside T.1 T.2.1 T.2.2 (chartInv hT x)) := by
    rw [← evalOpenPath_ordinary_localToUnit hq m x,
      ← chebUHalf_outside_eq_evalOpenPath hq hcl hT m x]
  rw [hU]
  set wa := cliqueExtVec S c (⟨T.1, (anchors_mem hT).1.1⟩, ⟨T.2.1, (anchors_mem hT).1.2.1⟩,
    ⟨T.2.2, (anchors_mem hT).1.2.2⟩, ⟨chartInv hT x, hxc⟩) a
  set wb := cliqueExtVec S c (⟨T.1, (anchors_mem hT).1.1⟩, ⟨T.2.1, (anchors_mem hT).1.2.1⟩,
    ⟨T.2.2, (anchors_mem hT).1.2.2⟩, ⟨chartInv hT x, hxc⟩) b
  calc chebUHalf m (TwoCopies.outside T.1 T.2.1 T.2.2 (chartInv hT x)) *
          (projConfR K T.1 (chartInv hT x) * wa) * (projConfR K T.1 (chartInv hT x) * wb)
      = (projConfR K T.1 (chartInv hT x) * projConfR K T.1 (chartInv hT x)) *
          (chebUHalf m (TwoCopies.outside T.1 T.2.1 T.2.2 (chartInv hT x)) * wa * wb) := by ring
    _ = chebUHalf m (TwoCopies.outside T.1 T.2.1 T.2.2 (chartInv hT x)) * wa * wb := by
          rw [hsq, one_mul]

/-- The coincidence-triple remainder of `extChebMode S c m 0 0` (the sum over non-distinct mark
triples `(i, j, k) ∈ S³` with `i = j ∨ i = k ∨ j = k`). -/
def extChebModeCoinc (S : Finset (Option K)) (m : ℕ) : ℝ :=
  ∑ j : extIndex S,
    if extDistinct j then 0
    else extWeight S j * (chebUHalf m (extVal j) * (extW0 S j) ^ 2)

/-- **Exact `evalOpenPath [.ordinary (m + 1)]` realization of `extChebMode S c m a b` for every
`(a, b) ≠ (0, 0)`**: equals `|S|⁻³` times the `orderedTriples S` sum of the full-torus bilinear
form `⟨Eᵀ (extSignedChartVec a), evalOpenPath K hq [.ordinary (m + 1)] (Eᵀ (extSignedChartVec b))⟩`.
-/
theorem extChebMode_eq_evalOpenPath_of_ne_zero_zero (hq : Fintype.card K % 4 = 1)
    {S : Finset (Option K)} (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1)
    (hS : 4 ≤ S.card) (c : ℝ) (m : ℕ) {a b : Fin 5} (hab : a ≠ 0 ∨ b ≠ 0) :
    extChebMode S c m a b =
      ((S.card : ℝ)⁻¹) ^ 3 *
        ∑ T ∈ (Spectral.orderedTriples S).attach,
          ((localEmb K)ᵀ *ᵥ extSignedChartVec S c T.property a) ⬝ᵥ
            evalOpenPath K hq [.ordinary (m + 1)] *ᵥ
              ((localEmb K)ᵀ *ᵥ extSignedChartVec S c T.property b) := by
  have hzero : ∀ j : extIndex S, ¬ extDistinct j →
      cliqueExtVec S c j a * cliqueExtVec S c j b = 0 := by
    intro j hnd
    rcases hab with ha | hb
    · obtain ⟨a', rfl⟩ := Fin.exists_succ_eq.mpr ha
      simp [cliqueExtVec_succ, cliqueExtWHi, hnd]
    · obtain ⟨b', rfl⟩ := Fin.exists_succ_eq.mpr hb
      simp [cliqueExtVec_succ, cliqueExtWHi, hnd]
  unfold extChebMode
  simp only [extWeight, ← Finset.mul_sum, Fintype.sum_prod_type]
  congr 1
  have hrew : ∑ i : ↥S, ∑ j : ↥S, ∑ k : ↥S, ∑ z : ↥(Sᶜ),
        chebUHalf m (extVal (i, j, k, z)) * cliqueExtVec S c (i, j, k, z) a *
          cliqueExtVec S c (i, j, k, z) b =
      ∑ i : ↥S, ∑ j : ↥S, ∑ k : ↥S,
        if i.val ≠ j.val ∧ i.val ≠ k.val ∧ j.val ≠ k.val then
          ∑ z : ↥(Sᶜ),
            chebUHalf m (extVal (i, j, k, z)) * cliqueExtVec S c (i, j, k, z) a *
              cliqueExtVec S c (i, j, k, z) b
        else 0 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hd
    · rfl
    · refine Finset.sum_eq_zero fun z _ => ?_
      have hnd : ¬ extDistinct (i, j, k, z) := hd
      rw [mul_assoc, hzero (i, j, k, z) hnd, mul_zero]
  rw [hrew]
  let F : Option K → Option K → Option K → ℝ := fun i j k =>
    if h : (i, j, k) ∈ Spectral.orderedTriples S then
      ((localEmb K)ᵀ *ᵥ extSignedChartVec S c h a) ⬝ᵥ
        evalOpenPath K hq [.ordinary (m + 1)] *ᵥ
          ((localEmb K)ᵀ *ᵥ extSignedChartVec S c h b)
    else 0
  have hF : ∑ i : ↥S, ∑ j : ↥S, ∑ k : ↥S,
        (if i.val ≠ j.val ∧ i.val ≠ k.val ∧ j.val ≠ k.val then
          ∑ z : ↥(Sᶜ),
            chebUHalf m (extVal (i, j, k, z)) * cliqueExtVec S c (i, j, k, z) a *
              cliqueExtVec S c (i, j, k, z) b
        else 0) = ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, F i j k := by
    have hbody : ∀ (i j k : ↥S),
        (if i.val ≠ j.val ∧ i.val ≠ k.val ∧ j.val ≠ k.val then
          ∑ z : ↥(Sᶜ),
            chebUHalf m (extVal (i, j, k, z)) * cliqueExtVec S c (i, j, k, z) a *
              cliqueExtVec S c (i, j, k, z) b
        else 0) = F i.val j.val k.val := by
      intro i j k
      by_cases hd : i.val ≠ j.val ∧ i.val ≠ k.val ∧ j.val ≠ k.val
      · have hT : (i.val, j.val, k.val) ∈ Spectral.orderedTriples S := by
          simp only [Spectral.orderedTriples, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨i.property, j.property, k.property⟩, hd⟩
        rw [ite_eq_left hd, show F i.val j.val k.val = _ from dite_eq_left hT]
        exact ext_triple_chart_bilinear hq hcl hS c m a b hT
      · have hT : (i.val, j.val, k.val) ∉ Spectral.orderedTriples S := by
          simp only [Spectral.orderedTriples, Finset.mem_filter, Finset.mem_product]
          exact fun h => hd h.2
        rw [ite_eq_right hd, show F i.val j.val k.val = 0 from dite_eq_right hT]
    simp_rw [hbody]
    refine (Finset.sum_congr rfl fun i _ => (Finset.sum_congr rfl fun j _ =>
      Finset.sum_coe_sort S (F i.val j.val)).trans
        (Finset.sum_coe_sort S (fun b => ∑ c ∈ S, F i.val b c))).trans
      (Finset.sum_coe_sort S (fun a => ∑ b ∈ S, ∑ c ∈ S, F a b c))
  rw [hF]
  have htrip : ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, F i j k =
      ∑ T ∈ Spectral.orderedTriples S, F T.1 T.2.1 T.2.2 := by
    rw [Spectral.orderedTriples, Finset.sum_filter, Finset.sum_product]
    simp_rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
      Finset.sum_congr rfl fun k hk => ?_
    split_ifs with hd
    · rfl
    · have hT : (i, j, k) ∉ Spectral.orderedTriples S := by
        simp only [Spectral.orderedTriples, Finset.mem_filter, Finset.mem_product]
        exact fun h => hd h.2
      exact dite_eq_right hT
  rw [htrip, ← Finset.sum_attach (s := Spectral.orderedTriples S)]
  refine Finset.sum_congr rfl fun T _ => dite_eq_left T.property

/-- **Exact `evalOpenPath [.ordinary (m + 1)]` split of `extChebMode S c m 0 0`**: equals the
distinct-triple `evalOpenPath` bilinear average plus the coincidence-triple remainder
`extChebModeCoinc S m`. -/
theorem extChebMode_zero_zero_eq_evalOpenPath_add (hq : Fintype.card K % 4 = 1)
    {S : Finset (Option K)} (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1)
    (hS : 4 ≤ S.card) (c : ℝ) (m : ℕ) :
    extChebMode S c m 0 0 =
      ((S.card : ℝ)⁻¹) ^ 3 *
        ∑ T ∈ (Spectral.orderedTriples S).attach,
          ((localEmb K)ᵀ *ᵥ extSignedChartVec S c T.property 0) ⬝ᵥ
            evalOpenPath K hq [.ordinary (m + 1)] *ᵥ
              ((localEmb K)ᵀ *ᵥ extSignedChartVec S c T.property 0) +
      extChebModeCoinc S m := by
  have hsplit : extChebMode S c m 0 0 - extChebModeCoinc S m =
      ∑ j : extIndex S,
        if extDistinct j then
          extWeight S j * (chebUHalf m (extVal j) * (extW0 S j) ^ 2)
        else 0 := by
    unfold extChebMode extChebModeCoinc
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cliqueExtVec_zero]
    split_ifs <;> ring
  rw [← sub_eq_iff_eq_add, hsplit]
  have hrew : ∑ j : extIndex S,
        (if extDistinct j then
          extWeight S j * (chebUHalf m (extVal j) * (extW0 S j) ^ 2)
        else 0) =
      ((S.card : ℝ)⁻¹) ^ 3 *
        ∑ i : ↥S, ∑ j : ↥S, ∑ k : ↥S,
          if i.val ≠ j.val ∧ i.val ≠ k.val ∧ j.val ≠ k.val then
            ∑ z : ↥(Sᶜ),
              chebUHalf m (extVal (i, j, k, z)) * cliqueExtVec S c (i, j, k, z) 0 *
                cliqueExtVec S c (i, j, k, z) 0
          else 0 := by
    simp only [Fintype.sum_prod_type, extWeight, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hd
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hdz : extDistinct (i, j, k, z) := hd
      rw [ite_eq_left hdz, cliqueExtVec_zero]
      ring
    · rw [mul_zero]
      refine Finset.sum_eq_zero fun z _ => ?_
      have hnd : ¬ extDistinct (i, j, k, z) := hd
      exact ite_eq_right hnd
  rw [hrew]
  congr 1
  let F : Option K → Option K → Option K → ℝ := fun i j k =>
    if h : (i, j, k) ∈ Spectral.orderedTriples S then
      ((localEmb K)ᵀ *ᵥ extSignedChartVec S c h 0) ⬝ᵥ
        evalOpenPath K hq [.ordinary (m + 1)] *ᵥ
          ((localEmb K)ᵀ *ᵥ extSignedChartVec S c h 0)
    else 0
  have hbody : ∀ (i j k : ↥S),
      (if i.val ≠ j.val ∧ i.val ≠ k.val ∧ j.val ≠ k.val then
        ∑ z : ↥(Sᶜ),
          chebUHalf m (extVal (i, j, k, z)) * cliqueExtVec S c (i, j, k, z) 0 *
            cliqueExtVec S c (i, j, k, z) 0
      else 0) = F i.val j.val k.val := by
    intro i j k
    by_cases hd : i.val ≠ j.val ∧ i.val ≠ k.val ∧ j.val ≠ k.val
    · have hT : (i.val, j.val, k.val) ∈ Spectral.orderedTriples S := by
        simp only [Spectral.orderedTriples, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨i.property, j.property, k.property⟩, hd⟩
      rw [ite_eq_left hd, show F i.val j.val k.val = _ from dite_eq_left hT]
      exact ext_triple_chart_bilinear hq hcl hS c m 0 0 hT
    · have hT : (i.val, j.val, k.val) ∉ Spectral.orderedTriples S := by
        simp only [Spectral.orderedTriples, Finset.mem_filter, Finset.mem_product]
        exact fun h => hd h.2
      rw [ite_eq_right hd, show F i.val j.val k.val = 0 from dite_eq_right hT]
  simp_rw [hbody]
  have hcoe : ∑ i : ↥S, ∑ j : ↥S, ∑ k : ↥S, F i.val j.val k.val =
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, F i j k :=
    (Finset.sum_congr rfl fun i _ => (Finset.sum_congr rfl fun j _ =>
      Finset.sum_coe_sort S (F i.val j.val)).trans
        (Finset.sum_coe_sort S (fun b => ∑ c ∈ S, F i.val b c))).trans
      (Finset.sum_coe_sort S (fun a => ∑ b ∈ S, ∑ c ∈ S, F a b c))
  rw [hcoe]
  have htrip : ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, F i j k =
      ∑ T ∈ Spectral.orderedTriples S, F T.1 T.2.1 T.2.2 := by
    rw [Spectral.orderedTriples, Finset.sum_filter, Finset.sum_product]
    simp_rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
      Finset.sum_congr rfl fun k hk => ?_
    split_ifs with hd
    · rfl
    · have hT : (i, j, k) ∉ Spectral.orderedTriples S := by
        simp only [Spectral.orderedTriples, Finset.mem_filter, Finset.mem_product]
        exact fun h => hd h.2
      exact dite_eq_right hT
  rw [htrip, ← Finset.sum_attach (s := Spectral.orderedTriples S)]
  refine Finset.sum_congr rfl fun T _ => dite_eq_left T.property

/-- **Unconditional `O((m + 1) / |S|)` bound on the coincidence-triple remainder**:
`|extChebModeCoinc S m| ≤ 3 * ((m : ℝ) + 1) / S.card`. -/
theorem abs_extChebModeCoinc_le {p₀ : ℕ} [Fact p₀.Prime] (hp4 : p₀ % 4 = 1)
    {S : Finset (Option (ZMod p₀))} (hS : 4 ≤ S.card) (m : ℕ) :
    |extChebModeCoinc S m| ≤ 3 * ((m : ℝ) + 1) / (S.card : ℝ) := by
  have hq : Fintype.card (ZMod p₀) % 4 = 1 := by simpa [ZMod.card] using hp4
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hmask_le : ∀ (i j k : ↥S) (z : ↥(Sᶜ)), TwoCopies.mask i.val j.val k.val z.val ^ 2 ≤ 1 := by
    intro i j k z
    rw [← keep_eq_mask_on_compl hq i.property j.property k.property z.property]
    unfold LastCross.keep
    split_ifs <;> norm_num
  have hnorm_extW : ∑ z : ↥(Sᶜ), (extW S z.val) ^ 2 ≤ 1 := by
    rw [Finset.sum_coe_sort (Sᶜ) (fun z => (extW S z) ^ 2)]
    have hpt : ∀ z ∈ Sᶜ, (extW S z) ^ 2 = ((projU (ZMod p₀) *ᵥ cliqueVec S) z) ^ 2 := by
      intro z hz
      rw [extW, Pi.sub_apply, Pi.smul_apply, cliqueVec, ite_eq_right (Finset.mem_compl.mp hz),
        smul_zero, sub_zero]
    rw [Finset.sum_congr rfl hpt]
    calc ∑ z ∈ Sᶜ, ((projU (ZMod p₀) *ᵥ cliqueVec S) z) ^ 2
        ≤ ∑ z : Option (ZMod p₀), ((projU (ZMod p₀) *ᵥ cliqueVec S) z) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ = cliqueVec S ⬝ᵥ cliqueVec S := by
          simpa only [dotProduct, sq] using dotProduct_projU_mulVec hq (cliqueVec S) (cliqueVec S)
      _ = 1 := dotProduct_cliqueVec_self hne
  have hinner : ∀ (i j k : ↥S),
      ∑ z : ↥(Sᶜ), |chebUHalf m (extVal (i, j, k, z)) * (extW0 S (i, j, k, z)) ^ 2| ≤
        (m : ℝ) + 1 := by
    intro i j k
    calc ∑ z : ↥(Sᶜ), |chebUHalf m (extVal (i, j, k, z)) * (extW0 S (i, j, k, z)) ^ 2|
        ≤ ∑ z : ↥(Sᶜ), ((m : ℝ) + 1) * (extW S z.val) ^ 2 := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [abs_mul, abs_of_nonneg (sq_nonneg (extW0 S (i, j, k, z))), extW0, TwoCopies.weight,
            mul_pow]
          have hU := abs_chebUHalf_le m (extVal_mem_Icc hp4 (i, j, k, z))
          have hmw : TwoCopies.mask i.val j.val k.val z.val ^ 2 * (extW S z.val) ^ 2 ≤
              (extW S z.val) ^ 2 := mul_le_of_le_one_left (sq_nonneg _) (hmask_le i j k z)
          exact mul_le_mul hU hmw (by positivity) (by positivity)
      _ = ((m : ℝ) + 1) * ∑ z : ↥(Sᶜ), (extW S z.val) ^ 2 := (Finset.mul_sum ..).symm
      _ ≤ ((m : ℝ) + 1) * 1 := mul_le_mul_of_nonneg_left hnorm_extW (by positivity)
      _ = (m : ℝ) + 1 := mul_one _
  have hcoinc_card :
      ((Finset.univ.filter fun t : ↥S × ↥S × ↥S =>
          ¬ (t.1.val ≠ t.2.1.val ∧ t.1.val ≠ t.2.2.val ∧ t.2.1.val ≠ t.2.2.val)).card : ℝ) ≤
        3 * (S.card : ℝ) ^ 2 := by
    have hsub :
        (Finset.univ.filter fun t : ↥S × ↥S × ↥S =>
          ¬ (t.1.val ≠ t.2.1.val ∧ t.1.val ≠ t.2.2.val ∧ t.2.1.val ≠ t.2.2.val)) ⊆
        (Finset.univ.filter fun t : ↥S × ↥S × ↥S => t.1 = t.2.1) ∪
        ((Finset.univ.filter fun t : ↥S × ↥S × ↥S => t.1 = t.2.2) ∪
          (Finset.univ.filter fun t : ↥S × ↥S × ↥S => t.2.1 = t.2.2)) := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at ht ⊢
      by_cases h1 : t.1 = t.2.1
      · exact Or.inl h1
      · by_cases h2 : t.1 = t.2.2
        · exact Or.inr (Or.inl h2)
        · by_cases h3 : t.2.1 = t.2.2
          · exact Or.inr (Or.inr h3)
          · exact absurd ⟨fun h => h1 (Subtype.ext h), fun h => h2 (Subtype.ext h),
              fun h => h3 (Subtype.ext h)⟩ ht
    have hc1 : (Finset.univ.filter fun t : ↥S × ↥S × ↥S => t.1 = t.2.1).card = S.card ^ 2 := by
      have hbi : (Finset.univ.filter fun t : ↥S × ↥S × ↥S => t.1 = t.2.1) =
          (Finset.univ : Finset (↥S × ↥S)).image fun p => (p.1, p.1, p.2) := by
        ext ⟨a, b, c⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq,
          Prod.exists]
        exact ⟨fun h => ⟨a, c, rfl, h, rfl⟩, fun ⟨x, y, hx, hy, _⟩ => hx ▸ hy⟩
      rw [hbi, Finset.card_image_of_injective _ (fun p₁ p₂ h => by
        simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.2)]
      simp [sq]
    have hc2 : (Finset.univ.filter fun t : ↥S × ↥S × ↥S => t.1 = t.2.2).card = S.card ^ 2 := by
      have hbi : (Finset.univ.filter fun t : ↥S × ↥S × ↥S => t.1 = t.2.2) =
          (Finset.univ : Finset (↥S × ↥S)).image fun p => (p.1, p.2, p.1) := by
        ext ⟨a, b, c⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq,
          Prod.exists]
        exact ⟨fun h => ⟨a, b, rfl, rfl, h⟩, fun ⟨x, y, hx, _, hz⟩ => hx ▸ hz⟩
      rw [hbi, Finset.card_image_of_injective _ (fun p₁ p₂ h => by
        simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1)]
      simp [sq]
    have hc3 : (Finset.univ.filter fun t : ↥S × ↥S × ↥S => t.2.1 = t.2.2).card = S.card ^ 2 := by
      have hbi : (Finset.univ.filter fun t : ↥S × ↥S × ↥S => t.2.1 = t.2.2) =
          (Finset.univ : Finset (↥S × ↥S)).image fun p => (p.1, p.2, p.2) := by
        ext ⟨a, b, c⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq,
          Prod.exists]
        exact ⟨fun h => ⟨a, b, rfl, rfl, h⟩, fun ⟨x, y, _, hy, hz⟩ => hy ▸ hz⟩
      rw [hbi, Finset.card_image_of_injective _ (fun p₁ p₂ h => by
        simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1)]
      simp [sq]
    have hnat : (Finset.univ.filter fun t : ↥S × ↥S × ↥S =>
        ¬ (t.1.val ≠ t.2.1.val ∧ t.1.val ≠ t.2.2.val ∧ t.2.1.val ≠ t.2.2.val)).card ≤
        3 * S.card ^ 2 := by
      calc _ ≤ ((Finset.univ.filter fun t : ↥S × ↥S × ↥S => t.1 = t.2.1) ∪
              ((Finset.univ.filter fun t : ↥S × ↥S × ↥S => t.1 = t.2.2) ∪
                (Finset.univ.filter fun t : ↥S × ↥S × ↥S => t.2.1 = t.2.2))).card :=
            Finset.card_le_card hsub
        _ ≤ _ := (Finset.card_union_le _ _).trans
            (Nat.add_le_add_left (Finset.card_union_le _ _) _)
        _ = 3 * S.card ^ 2 := by rw [hc1, hc2, hc3]; omega
    exact_mod_cast hnat
  unfold extChebModeCoinc
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsum_le :
      ∑ j : extIndex S,
          |if extDistinct j then 0
            else extWeight S j * (chebUHalf m (extVal j) * (extW0 S j) ^ 2)| ≤
        ((S.card : ℝ)⁻¹) ^ 3 *
          ∑ t : ↥S × ↥S × ↥S,
            if ¬ (t.1.val ≠ t.2.1.val ∧ t.1.val ≠ t.2.2.val ∧ t.2.1.val ≠ t.2.2.val) then
              (m : ℝ) + 1
            else 0 := by
    simp only [Fintype.sum_prod_type, extWeight, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
    by_cases hd : i.val ≠ j.val ∧ i.val ≠ k.val ∧ j.val ≠ k.val
    · have hnd : ¬ ¬ (i.val ≠ j.val ∧ i.val ≠ k.val ∧ j.val ≠ k.val) := not_not.mpr hd
      rw [ite_eq_right hnd, mul_zero]
      refine le_of_eq (Finset.sum_eq_zero fun z _ => ?_)
      have hdz : extDistinct (i, j, k, z) := hd
      simp [hdz]
    · rw [ite_eq_left hd]
      have hstep : ∑ z : ↥(Sᶜ),
            |if extDistinct (i, j, k, z) then 0
              else ((S.card : ℝ)⁻¹) ^ 3 *
                (chebUHalf m (extVal (i, j, k, z)) * (extW0 S (i, j, k, z)) ^ 2)| =
          ((S.card : ℝ)⁻¹) ^ 3 *
            ∑ z : ↥(Sᶜ), |chebUHalf m (extVal (i, j, k, z)) * (extW0 S (i, j, k, z)) ^ 2| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        have hndz : ¬ extDistinct (i, j, k, z) := hd
        rw [ite_eq_right hndz, abs_mul, abs_of_nonneg (by positivity)]
      rw [hstep]
      exact mul_le_mul_of_nonneg_left (hinner i j k) (by positivity)
  have hn : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
  calc _ ≤ ((S.card : ℝ)⁻¹) ^ 3 *
            ∑ t : ↥S × ↥S × ↥S,
              if ¬ (t.1.val ≠ t.2.1.val ∧ t.1.val ≠ t.2.2.val ∧ t.2.1.val ≠ t.2.2.val) then
                (m : ℝ) + 1
              else 0 := hsum_le
    _ = ((S.card : ℝ)⁻¹) ^ 3 *
          (((Finset.univ.filter fun t : ↥S × ↥S × ↥S =>
              ¬ (t.1.val ≠ t.2.1.val ∧ t.1.val ≠ t.2.2.val ∧ t.2.1.val ≠ t.2.2.val)).card : ℝ) *
            ((m : ℝ) + 1)) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((S.card : ℝ)⁻¹) ^ 3 * (3 * (S.card : ℝ) ^ 2 * ((m : ℝ) + 1)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcoinc_card (by positivity)) (by positivity)
    _ = 3 * ((m : ℝ) + 1) / (S.card : ℝ) := by
          field_simp

end OpenPathOperatorRealization

/-! ## Section 4: `FinalChebyshevChartTraceInput`, lossless equivalence, and `Paley.main` -/

section ChebyshevSourceInterface

/-- **Purely Chebyshev-`U` chart-trace source bound over a strict trace bundle `tr`.**
Compares the finite Chebyshev-`U` mode linear combination of symmetric upper-envelope matrices
`(C_I, C_D, C_E)` against `reducedSourceRHS` plus any finite second-root quadratic sum. -/
structure ChebyshevChartTraceBound (a : Replay) (p : Mega9OuterParams) (H : ℝ)
    (tr : StrictConvergentPrimeCliqueTraces a H) where
  ι : ℕ → Type
  [finRoot : ∀ k, Fintype (ι k)]
  x : ∀ k, ι k → Fin 5 → ℝ
  v : ∀ k, ι k → Fin 5 → ℝ
  res : ℕ → Fin 64 → ℝ
  l : ℕ → Fin 25 → ℝ
  upper_cheb : ∀ ε > 0,
    ∃ (C_I : ChebMat 4) (C_D : ChebMat 3) (C_E : ChebMat 5),
      C_I.IsSymm ∧ C_D.IsSymm ∧ C_E.IsSymm ∧
      IsChebUpperEnvelope (mega9InteriorMat p) C_I ∧
      IsChebUpperEnvelope (mega9DeviationMat p) C_D ∧
      IsChebUpperEnvelope (mega9ExteriorMat p) C_E ∧
      ∀ᶠ k in atTop,
        have : Fact (tr.seq.p k).Prime := tr.seq.prime k
        (∑ m ∈ Finset.range (C_I.deg + 1), ∑ i : Fin 4, ∑ j : Fin 4,
          C_I.coeff m i j * quartetChebMode (tr.seq.S k) (a.q.c : ℝ) m i j) +
        (∑ m ∈ Finset.range (C_D.deg + 1), ∑ i : Fin 3, ∑ j : Fin 3,
          C_D.coeff m i j * deviationChebMode (tr.seq.S k) (a.q.c : ℝ) m i j) +
        (∑ m ∈ Finset.range (C_E.deg + 1), ∑ i : Fin 5, ∑ j : Fin 5,
          C_E.coeff m i j * extChebMode (tr.seq.S k) (a.q.c : ℝ) m i j) ≤
          reducedSourceRHS p tr (res k) (l k) k +
          (∑ i : ι k, secondRootQuad p (x k i) (v k i)) + ε
  short : ∀ k, ∀ i ∈ residualFinset, a.source.val i ≠ 0 → |res k i| ≤ 4
  long : ∀ k, ∀ j : Fin 25, a.long j ≠ 0 → |l k j| ≤ 4

namespace ChebyshevChartTraceBound

attribute [instance] ChebyshevChartTraceBound.finRoot

variable {a : Replay} {p : Mega9OuterParams} {H : ℝ}
  {tr : StrictConvergentPrimeCliqueTraces a H}

/-- Constructor directly from `chebChartEnergy`. -/
def ofChebChartEnergy
    (ι : ℕ → Type) [∀ k, Fintype (ι k)]
    (x v : ∀ k, ι k → Fin 5 → ℝ)
    (res : ℕ → Fin 64 → ℝ) (l : ℕ → Fin 25 → ℝ)
    (short : ∀ k, ∀ i ∈ residualFinset, a.source.val i ≠ 0 → |res k i| ≤ 4)
    (long : ∀ k, ∀ j : Fin 25, a.long j ≠ 0 → |l k j| ≤ 4)
    (upper_energy : ∀ ε > 0,
      ∃ (C_I : ChebMat 4) (C_D : ChebMat 3) (C_E : ChebMat 5),
        C_I.IsSymm ∧ C_D.IsSymm ∧ C_E.IsSymm ∧
        IsChebUpperEnvelope (mega9InteriorMat p) C_I ∧
        IsChebUpperEnvelope (mega9DeviationMat p) C_D ∧
        IsChebUpperEnvelope (mega9ExteriorMat p) C_E ∧
        ∀ᶠ k in atTop,
          have : Fact (tr.seq.p k).Prime := tr.seq.prime k
          chebChartEnergy C_I C_D C_E (tr.seq.S k) (a.q.c : ℝ) ≤
            reducedSourceRHS p tr (res k) (l k) k +
            (∑ i : ι k, secondRootQuad p (x k i) (v k i)) + ε) :
    ChebyshevChartTraceBound a p H tr where
  ι := ι
  x := x
  v := v
  res := res
  l := l
  upper_cheb := fun ε hε => by
    obtain ⟨C_I, C_D, C_E, hIs, hDs, hEs, hI, hD, hE, hev⟩ := upper_energy ε hε
    refine ⟨C_I, C_D, C_E, hIs, hDs, hEs, hI, hD, hE, ?_⟩
    filter_upwards [hev] with k hk
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    dsimp only at hk ⊢
    rwa [← chebChartEnergy_eq_cheb_sums]
  short := short
  long := long

/-- Zero-residual, empty-second-root constructor for `ChebyshevChartTraceBound`. -/
def ofZeroResidual
    (upper_cheb : ∀ ε > 0,
      ∃ (C_I : ChebMat 4) (C_D : ChebMat 3) (C_E : ChebMat 5),
        C_I.IsSymm ∧ C_D.IsSymm ∧ C_E.IsSymm ∧
        IsChebUpperEnvelope (mega9InteriorMat p) C_I ∧
        IsChebUpperEnvelope (mega9DeviationMat p) C_D ∧
        IsChebUpperEnvelope (mega9ExteriorMat p) C_E ∧
        ∀ᶠ k in atTop,
          have : Fact (tr.seq.p k).Prime := tr.seq.prime k
          (∑ m ∈ Finset.range (C_I.deg + 1), ∑ i : Fin 4, ∑ j : Fin 4,
            C_I.coeff m i j * quartetChebMode (tr.seq.S k) (a.q.c : ℝ) m i j) +
          (∑ m ∈ Finset.range (C_D.deg + 1), ∑ i : Fin 3, ∑ j : Fin 3,
            C_D.coeff m i j * deviationChebMode (tr.seq.S k) (a.q.c : ℝ) m i j) +
          (∑ m ∈ Finset.range (C_E.deg + 1), ∑ i : Fin 5, ∑ j : Fin 5,
            C_E.coeff m i j * extChebMode (tr.seq.S k) (a.q.c : ℝ) m i j) ≤
            reducedSourceRHS p tr 0 0 k + ε) :
    ChebyshevChartTraceBound a p H tr where
  ι := fun _ => PEmpty
  x := fun _ => PEmpty.elim
  v := fun _ => PEmpty.elim
  res := fun _ => 0
  l := fun _ => 0
  upper_cheb := fun ε hε => by
    obtain ⟨C_I, C_D, C_E, hIs, hDs, hEs, hI, hD, hE, hev⟩ := upper_cheb ε hε
    refine ⟨C_I, C_D, C_E, hIs, hDs, hEs, hI, hD, hE, ?_⟩
    filter_upwards [hev] with k hk
    simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] using hk
  short := fun _ => zero_short_boxes
  long := fun _ => zero_long_boxes

/-- **Forward conversion (`ChebyshevChartTraceBound → PolynomialSourceBound`)**: pure exact
basis change from Chebyshev-`U` polynomials to monomial polynomials. -/
def toPolynomialSourceBound (B : ChebyshevChartTraceBound a p H tr) :
    PolynomialSourceBound a p H tr where
  ι := B.ι
  finRoot := B.finRoot
  x := B.x
  v := B.v
  res := B.res
  l := B.l
  upper_poly := fun ε hε => by
    obtain ⟨C_I, C_D, C_E, _, _, _, hI, hD, hE, hev⟩ := B.upper_cheb ε hε
    obtain ⟨P_I, _, hPI⟩ := exists_matrixPoly_eq_chebMat C_I
    obtain ⟨P_D, _, hPD⟩ := exists_matrixPoly_eq_chebMat C_D
    obtain ⟨P_E, _, hPE⟩ := exists_matrixPoly_eq_chebMat C_E
    refine ⟨P_I, P_D, P_E,
      fun t ht u => by rw [hPI t]; exact hI t ht u,
      fun t ht u => by rw [hPD t]; exact hD t ht u,
      fun t ht u => by rw [hPE t]; exact hE t ht u, ?_⟩
    filter_upwards [hev] with k hk
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    dsimp only at hk ⊢
    rw [← chebChartEnergy_eq_polyChartEnergy (fun t => (hPI t).symm) (fun t => (hPD t).symm)
      (fun t => (hPE t).symm), chebChartEnergy_eq_cheb_sums]
    exact hk
  short := B.short
  long := B.long

/-- Soundness (`ChebyshevChartTraceBound → SingleScalarSourceBound`). -/
def toSingleScalarSourceBound (hpc : p.c = a.q.c) (B : ChebyshevChartTraceBound a p H tr) :
    SingleScalarSourceBound a p H tr :=
  B.toPolynomialSourceBound.toSingleScalarSourceBound hpc

end ChebyshevChartTraceBound

private lemma exists_symm_chebMat_quad_eq {n : ℕ} (P : MatrixPoly n) :
    ∃ C : ChebMat n, C.IsSymm ∧
      ∀ t : ℝ, ∀ u : Fin n → ℝ, u ⬝ᵥ C.eval t *ᵥ u = u ⬝ᵥ evalMatrixPoly P t *ᵥ u := by
  let Ps : MatrixPoly n := Matrix.of fun i j => Polynomial.C (1 / 2 : ℝ) * (P i j + P j i)
  have hPs_symm : Psᵀ = Ps := by
    ext i j
    simp only [Ps, Matrix.transpose_apply, Matrix.of_apply, add_comm (P j i)]
  obtain ⟨C, hCsym, hCeq⟩ := exists_chebMat_eq_matrixPoly Ps
  refine ⟨C, hCsym hPs_symm, fun t u => ?_⟩
  rw [hCeq t]
  have heval : evalMatrixPoly Ps t =
      (1 / 2 : ℝ) • evalMatrixPoly P t + (1 / 2 : ℝ) • (evalMatrixPoly P t)ᵀ := by
    ext i j
    simp only [evalMatrixPoly, Ps, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
      Matrix.of_apply, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]
    ring
  have htr : u ⬝ᵥ (evalMatrixPoly P t)ᵀ *ᵥ u = u ⬝ᵥ evalMatrixPoly P t *ᵥ u := by
    simpa using Matrix.dotProduct_transpose_mulVec (evalMatrixPoly P t) u u
  rw [heval, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, htr]
  ring

/-- **Lossless reverse conversion (`PolynomialSourceBound → ChebyshevChartTraceBound`)**:
symmetrizes `(P_I, P_D, P_E)` without changing any quadratic form and converts identically to
symmetric Chebyshev-`U` matrices `(C_I, C_D, C_E)`. -/
def PolynomialSourceBound.toChebyshevChartTraceBound {a : Replay} {p : Mega9OuterParams} {H : ℝ}
    {tr : StrictConvergentPrimeCliqueTraces a H} (B : PolynomialSourceBound a p H tr) :
    ChebyshevChartTraceBound a p H tr where
  ι := B.ι
  finRoot := B.finRoot
  x := B.x
  v := B.v
  res := B.res
  l := B.l
  upper_cheb := fun ε hε => by
    obtain ⟨P_I, P_D, P_E, hI, hD, hE, hev⟩ := B.upper_poly ε hε
    obtain ⟨C_I, hIs, hCI⟩ := exists_symm_chebMat_quad_eq P_I
    obtain ⟨C_D, hDs, hCD⟩ := exists_symm_chebMat_quad_eq P_D
    obtain ⟨C_E, hEs, hCE⟩ := exists_symm_chebMat_quad_eq P_E
    refine ⟨C_I, C_D, C_E, hIs, hDs, hEs,
      fun t ht u => by rw [hCI t u]; exact hI t ht u,
      fun t ht u => by rw [hCD t u]; exact hD t ht u,
      fun t ht u => by rw [hCE t u]; exact hE t ht u, ?_⟩
    filter_upwards [hev] with k hk
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    dsimp only at hk ⊢
    rw [← chebChartEnergy_eq_cheb_sums]
    have hEq : chebChartEnergy C_I C_D C_E (tr.seq.S k) (a.q.c : ℝ) =
        polyChartEnergy P_I P_D P_E (tr.seq.S k) (a.q.c : ℝ) := by
      simp only [chebChartEnergy, polyChartEnergy, hCI, hCD, hCE]
    rw [hEq]
    exact hk
  short := B.short
  long := B.long

/-- Direct reverse conversion from `SingleScalarSourceBound` to `ChebyshevChartTraceBound`. -/
def SingleScalarSourceBound.toChebyshevChartTraceBound {a : Replay} {p : Mega9OuterParams} {H : ℝ}
    {tr : StrictConvergentPrimeCliqueTraces a H} (hpc : p.c = a.q.c)
    (hV : ∀ s ∈ Set.Icc (-1 : ℝ) 1, (p.V s).PosDef)
    (B : SingleScalarSourceBound a p H tr) :
    ChebyshevChartTraceBound a p H tr :=
  PolynomialSourceBound.toChebyshevChartTraceBound
    (FinalReducedSourceOpenWordBridge.SingleScalarSourceBound.toPolynomialSourceBound hpc hV B)

/-- **Purely Chebyshev-`U` chart-trace source input for `0.59395`.**
On each of the three intervals `low`, `mid`, `high`, every strict trace bundle carries a
`ChebyshevChartTraceBound` comparing symmetric Chebyshev-`U` chart-operator trace envelopes against
`reducedSourceRHS`. -/
structure FinalChebyshevChartTraceInput : Prop where
  low : ∀ {H : ℝ} (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.low H),
    H ∈ Set.Icc 0 (161 / 100000) →
    Nonempty (ChebyshevChartTraceBound FinalAssembly.low finalLow H tr)
  mid : ∀ {H : ℝ} (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.mid H),
    H ∈ Set.Icc (161 / 100000) (6 / 1000) →
    Nonempty (ChebyshevChartTraceBound FinalAssembly.mid finalMid H tr)
  high : ∀ {Hr : ℝ} (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.high Hr),
    6 / 1000 ≤ Hr →
    Nonempty (ChebyshevChartTraceBound FinalAssembly.high finalHigh Hr tr)

/-- `FinalChebyshevChartTraceInput` implies `FinalPolynomialSourceInput`. -/
theorem FinalChebyshevChartTraceInput.toPolynomialSourceInput
    (h : FinalChebyshevChartTraceInput) : FinalPolynomialSourceInput where
  low tr hH := (h.low tr hH).map ChebyshevChartTraceBound.toPolynomialSourceBound
  mid tr hH := (h.mid tr hH).map ChebyshevChartTraceBound.toPolynomialSourceBound
  high tr hH := (h.high tr hH).map ChebyshevChartTraceBound.toPolynomialSourceBound

/-- Reverse equivalence: `FinalPolynomialSourceInput` implies `FinalChebyshevChartTraceInput`. -/
theorem FinalPolynomialSourceInput.toChebyshevChartTraceInput
    (h : FinalPolynomialSourceInput) : FinalChebyshevChartTraceInput where
  low tr hH := (h.low tr hH).map PolynomialSourceBound.toChebyshevChartTraceBound
  mid tr hH := (h.mid tr hH).map PolynomialSourceBound.toChebyshevChartTraceBound
  high tr hH := (h.high tr hH).map PolynomialSourceBound.toChebyshevChartTraceBound

/-- **Exact lossless equivalence `FinalChebyshevChartTraceInput ↔ FinalPolynomialSourceInput`**. -/
theorem finalChebyshevChartTraceInput_iff_polynomialSourceInput :
    FinalChebyshevChartTraceInput ↔ FinalPolynomialSourceInput :=
  ⟨FinalChebyshevChartTraceInput.toPolynomialSourceInput,
    FinalPolynomialSourceInput.toChebyshevChartTraceInput⟩

/-- **Exact lossless equivalence `FinalChebyshevChartTraceInput ↔ FinalSingleScalarSourceInput`**.
-/
theorem finalChebyshevChartTraceInput_iff_singleScalarSourceInput :
    FinalChebyshevChartTraceInput ↔ FinalSingleScalarSourceInput :=
  finalChebyshevChartTraceInput_iff_polynomialSourceInput.trans
    finalPolynomialSourceInput_iff_singleScalarSourceInput

/-- `paleyCliqueConst < 0.59395` from `FinalChebyshevChartTraceInput`. -/
theorem cliqueBound_c59395_of_chebyshevChartTraceInput (h : FinalChebyshevChartTraceInput) :
    paleyCliqueConst < ((59395 / 100000 : ℝ) : EReal) :=
  cliqueBound_c59395_of_polynomialSourceInput h.toPolynomialSourceInput

/-- **The exact frozen statement of Theorem 1.1 (`Paley.main`)** from
`FinalChebyshevChartTraceInput`. -/
theorem main_of_chebyshevChartTraceInput (h : FinalChebyshevChartTraceInput) :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), P₀ ≤ p →
      let G := paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4)
      G.indepNum = G.cliqueNum ∧
        (G.cliqueNum : ℝ) ≤ (11879 : ℝ) / 20000 * Real.sqrt (p : ℝ) :=
  main_of_polynomialSourceInput h.toPolynomialSourceInput

/-- The seventeen coarser bounds of Table 1, Rows 6–22, from `FinalChebyshevChartTraceInput`. -/
theorem table1_cascade_of_chebyshevChartTraceInput (h : FinalChebyshevChartTraceInput) :
    paleyCliqueConst < ((59455 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((59525 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((59650 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((59760 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((59795 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((5989 / 10000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((5996 / 10000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((6055 / 10000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((6100 / 10000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((6148 / 10000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) ∧
    paleyCliqueConst < ((63299 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((64180 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((66195 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((66605 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal) :=
  table1_cascade_of_polynomialSourceInput h.toPolynomialSourceInput

/-- Row 12 (`5 / 8`) from `FinalChebyshevChartTraceInput`. -/
theorem row12_of_chebyshevChartTraceInput (h : FinalChebyshevChartTraceInput) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) :=
  row12_of_polynomialSourceInput h.toPolynomialSourceInput

end ChebyshevSourceInterface

end Paley.Higher.FinalChebyshevChartTraceBridge

end
