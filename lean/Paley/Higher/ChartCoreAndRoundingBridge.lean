/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.BoxBoundsAndExteriorReduction

import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-field uniform boundedness, compactness, and rounding bridge for `0.59395`

`FinalBoxBoundsAndExteriorReduction.FinalTighterConcreteInput` reduces `Paley.main` at `0.59395`
to `TighterChartState`, which combines `ChartCore`, `ExteriorTraceLimits` (nine exterior traces),
`hBT` (`cubeTrace → m 2`), `TighterGramLimits` (`m 0 = 1`, `traceDG → m 10`, three `FreeCIdx`
entries of `C_*`, four `FreeDIdx` entries of `D_*`, `Y₁₁ → m 25`, and the two `2 × 2` sample
matrices `hL`, `hM`), `hBG` (`traceBG → m 3`), `hT3` (`t₃ → m 22`), and the single scalar
rounding-budget inequality `residualRounding a m l`.

This file separates **limit existence** (now proved unconditionally by finite-field uniform
boundedness and compactness) from **chart realization and limit identification**:

* **Uniform finite-field bounds on all twenty-seven exterior and Gram traces:**
 At every finite field `K` with `p = |K| ≡ 1 (mod 4)` and every clique `S` of `ℙ¹(K)` with
 `n = |S| ≥ 2`, `r = n / √p`, `c_p = (n - 1) / √p`, and `H_{2j} = moment S j`:
 - `0 ≤ H₈ ≤ H₆ ≤ H₄ ≤ H₂ = 1 - c_p² ≤ 1`;
 - `0 ≤ BD ≤ H₄ / r²` (`BD_nonneg`, `BD_sq_le`, `BD_le_div_sq`) and `0 ≤ BB ≤ H₄ / r²`;
 - `0 ≤ Y₁₁ ≤ t₃ ≤ P₀ ≤ 1 - c_p²`, together with `Y₁₁ ≤ H₆ - (n² / p) BD ≤ H₆` and
 `t₃² ≤ BB · H₄² ≤ H₄³ / r²`;
 - `0 ≤ cubeTrace ≤ H₂ / r²` (`cubeTrace_nonneg`, `cubeTrace_le`);
 - `traceBG² ≤ BB · H₂²` and `|traceBG| ≤ H₂ / r`;
 - `traceDG² ≤ H₄ · Y₁₁`, `|traceDG| ≤ H₆`, and `|traceDG| ≤ H₂ H₄ / r`;
 - `cross(h)² ≤ rankRemainder(lowRows δ) · H₄ ≤ (quartetMeanSq + 6 / r² + 6) · H₄` for `n ≥ 3`,
 and `0 ≤ quartetMeanSq ≤ 4` for prime fields `ZMod p` by Hasse–Weil;
 - For the three `FreeCIdx` entries of `C_*`: `|C_*(0, 2)| ≤ 1 - c_p²`,
 `C_*(1, 2)² ≤ (H₆ - (n² / p) BD) · C_*(2, 2)`, `|C_*(1, 2)| ≤ 1 - c_p²`, and
 `0 ≤ C_*(2, 2) ≤ 1 - c_p²`;
 - For the four `FreeDIdx` entries of `D_*`: `0 ≤ D_*(2, 2) ≤ C_*(2, 2) ≤ 1 - c_p²`,
 `D_*(1, 2)² ≤ Y₁₁ · D_*(2, 2)`, `D_*(1, 3)² ≤ Y₁₁ · H₈`, `D_*(2, 3)² ≤ D_*(2, 2) · H₈`,
 and `|D_*(1, 3)| ≤ H₆`;
 - For the two-matrix sample Gram matrices `sampleLMat` (`hL`) and `sampleMMat` (`hM`):
 `0 ≤ L₀₀ ≤ BB`, `0 ≤ L₁₁ ≤ (H₄ / r)²`, `L₀₁² ≤ BB · (H₄ / r)²`,
 `0 ≤ M₀₀ ≤ (1 - c_p²) BB`, `0 ≤ M₁₁ ≤ (1 - c_p²) (H₄ / r)²`, and
 `M₀₁² ≤ (1 - c_p²)² BB · (H₄ / r)²`.
 Note that the seven free Gram slots (`4, 12, 13, 26, 27, 36, 37`) DO enter `ChartCore.upper`
 through `sourceCost` (via `value a.source m`, and for slot `4` also via `a.paths m`), so their
 finite-field trace limits remain live coordinates of `coreSlots`.
* **Exact `residualRounding` analysis and slot partition of `Fin 64`:**
 The sixty-four coordinates of `m : Fin 64 → ℝ` partition cleanly into:
 - twenty-eight `coreSlots` (`{0}` plus the twenty-seven trace-determined slots);
 - two dummy coordinates `{5, 6}`, which cancel identically out of `sourceCost` on all three
 intervals (`a.source.val i = a.post i` for `i ∈ {5, 6}`, `sourceCost_congr_five_six`);
 - twenty-eight `residualSlots` (twenty-four live and four dead on `low` and `mid`; twenty-two
 live and six dead on `high`);
 - six temporary exterior slots `58..63` (zero in `a.source` on all three intervals).
 The exact rational right-hand side `residualRoundingRHS a` of `residualRounding a m l` is
 kernel-bracketed on all three intervals (`≈ 2.253 × 10⁻⁹` on `low`, `≈ 2.510 × 10⁻⁹` on `mid`,
 and `≈ 6.937 × 10⁻¹³` on `high`), coming from the twenty-four (twenty-two on `high`) live short
 slots and all twenty-five live long slots.
* **Unconditional compactness & subsequential trace extraction:**
 - Along any filter of finite fields `(K i, S i)` with `1 / |S i| → 0`, `|S i| / √|K i| → c > 0`,
 and eventually bounded `quartetMeanSq`, passing to `Ultrafilter.of l` with the canonical cutoff
 `δ i = (|S i|⁻¹)^(1/4)` unconditionally yields `ExteriorTraceLimits`, `TighterGramLimits`,
 `hBT`, `hBG`, and `hT3` (`exists_ultrafilter_tighterTraces`).
 - Given any `LimitingCliqueLaw (a.q.c : ℝ) H`, `moment (seq.S k) 2 → H` and
 `quartetMeanSq (seq.S k) → (∫ v, (v 0 - c)² ∂ν) + 2 H + c²` hold unconditionally along the
 original prime clique sequence, and sequential compactness on a compact box in `ℝ²⁷` extracts
 a single strictly increasing prime subsequence (`atTop`, no ultrafilter needed) carrying a
 full `ConvergentPrimeCliqueTraces a H` bundle (`exists_convergentPrimeCliqueTraces`).
* **Reduction (`FinalCompactChartCoreInput`, `main_of_compactChartCore`):**
 `CompactChartState a p H tr` extends `ChartCore a p H` with only coordinate matching on the
 twenty-eight `coreSlots` (`m i = tr.m i`) and the scalar inequality `residualRounding a m l`,
 with zero trace-limit existence hypotheses.
 `FinalCompactChartCoreInput` implies `FinalTighterConcreteInput`, hence `Paley.main` at
 `0.59395`, the Table 1 cascade (Rows 6–22), and Row 12 (`5 / 8`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Higher.FinalChartCoreAndRoundingBridge

open Filter Finset Matrix MeasureTheory Topology
open Paley.Spectral Paley.Tree Paley.Higher.Exterior
open Paley.Higher.FinalBoxBoundsAndExteriorReduction
open Paley.Higher.FinalConcreteBoxes Paley.Higher.FinalExteriorDischarge
open Paley.Higher.FinalResidualBridge Paley.Higher.FinalSlotIdentification
open Paley.Higher.FinalCliqueChartBridge Paley.Higher.FinalAssembly
open Paley.Higher.SignedChainBridge Paley.FreeProb Paley.FreeProb.FiveFaceCliqueBridge
open scoped BigOperators

/-! ## Section 1: Uniform finite-field bounds on all twenty-seven traces -/

section FiniteFieldBounds

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] (S : Finset (Option K))

local notation "p" => (Fintype.card K : ℝ)
local notation "n" => (S.card : ℝ)
local notation "bf" => cliqueBias K S
local notation "h" => cliqueCorrH K S
local notation "C" => projConfR K
local notation "d" => biasSq S

/-- The sample second-moment `2 × 2` matrix behind `TighterGramLimits.hL` (slots `34, 46, 48`). -/
def sampleLMat : Matrix (Fin 2) (Fin 2) ℝ :=
  sampleMean fun j =>
    let L := twoImages (cliqueBMat S) (cliqueDMat S) (extSample S j)
    Lᵀ * L

/-- The mean-outer `2 × 2` matrix behind `TighterGramLimits.hM` (slots `28, 30, 38`). -/
def sampleMMat : Matrix (Fin 2) (Fin 2) ℝ :=
  let M := sampleMean fun j =>
    twoImages (cliqueBMat S) (cliqueDMat S) (extSample S j)
  Mᵀ * M

variable {S}

theorem abs_cliqueCorrH_le_one (hq : Fintype.card K % 4 = 1) (hs : S.Nonempty)
    (z u : Option K) : |h z u| ≤ 1 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hs.card_pos
  rw [cliqueCorrH, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn.le)]
  have hsum : |∑ a ∈ S, C z a * C u a| ≤ n := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a ∈ S, |C z a * C u a|
        ≤ ∑ _a ∈ S, (1 : ℝ) := Finset.sum_le_sum fun a _ => by
          rw [abs_mul]
          exact (mul_le_mul (conf_abs_le hq z a) (conf_abs_le hq u a) (abs_nonneg _) zero_le_one
            ).trans_eq (one_mul 1)
      _ = n := by simp
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn.le)).trans_eq (inv_mul_cancel₀ hn.ne')

theorem moment_le_one_sub_sq (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hs : S.Nonempty) :
    ∀ j : ℕ, 1 ≤ j → moment S j ≤ 1 - cliqueCp S ^ 2
  | 0, hj => absurd hj (by decide)
  | 1, _ => (moment_one hq hs hc).le
  | j + 2, _ => (moment_succ_le hq (j + 1)).trans
      (moment_le_one_sub_sq hq hc hs (j + 1) (Nat.succ_le_succ (Nat.zero_le _)))

theorem moment_le_one (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hs : S.Nonempty) (j : ℕ) (hj : 1 ≤ j) :
    moment S j ≤ 1 :=
  (moment_le_one_sub_sq hq hc hs j hj).trans (sub_le_self _ (sq_nonneg _))

/-- `BD ≥ 0` at every finite field, from `BD_eq_cubicRow`. -/
theorem BD_nonneg (hq : Fintype.card K % 4 = 1) : 0 ≤ BD S := by
  rw [BD_eq_cubicRow hq]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- `BD² ≤ H₄³ / (n / √p)⁴` at every finite field, from the `(1, 3)` minor of `sevenGram`. -/
theorem BD_sq_le (hq : Fintype.card K % 4 = 1) (hs : S.Nonempty) :
    BD S ^ 2 ≤ moment S 2 ^ 3 / (n / Real.sqrt p) ^ 4 := by
  have hp : (0 : ℝ) < p := by positivity
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hs.card_pos
  have hr : 0 < n / Real.sqrt p := div_pos hn (Real.sqrt_pos.mpr hp)
  have hminor := sq_le_of_posSemidef (sevenGram_posSemidef S 0 fun _ => 0) 1 3
  rw [sevenGram_B_D, sevenGram_B_B _ _ hp, sevenGram_D_D _ _ hs] at hminor
  calc BD S ^ 2
      ≤ BB S * (moment S 2 / (n / Real.sqrt p)) ^ 2 := hminor
    _ ≤ (moment S 2 / (n / Real.sqrt p) ^ 2) * (moment S 2 / (n / Real.sqrt p)) ^ 2 :=
        mul_le_mul_of_nonneg_right (BB_le_div hq hs) (sq_nonneg _)
    _ = moment S 2 ^ 3 / (n / Real.sqrt p) ^ 4 := by ring

/-- `BD ≤ H₄ / (n / √p)²` at every finite field. -/
theorem BD_le_div_sq (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hs : S.Nonempty) :
    BD S ≤ moment S 2 / (n / Real.sqrt p) ^ 2 := by
  have hH0 := moment_nonneg (S := S) hq 2
  have hH1 := moment_le_one hq hc hs 2 (by decide)
  have hsq : BD S ^ 2 ≤ (moment S 2 / (n / Real.sqrt p) ^ 2) ^ 2 := by
    refine (BD_sq_le hq hs).trans ?_
    calc moment S 2 ^ 3 / (n / Real.sqrt p) ^ 4
        ≤ moment S 2 ^ 2 / (n / Real.sqrt p) ^ 4 := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          calc moment S 2 ^ 3 = moment S 2 ^ 2 * moment S 2 := by ring
            _ ≤ moment S 2 ^ 2 * 1 := mul_le_mul_of_nonneg_left hH1 (sq_nonneg _)
            _ = moment S 2 ^ 2 := mul_one _
      _ = (moment S 2 / (n / Real.sqrt p) ^ 2) ^ 2 := by ring
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq (div_nonneg hH0 (sq_nonneg _)))

theorem Y₁₁_nonneg (S : Finset (Option K)) : 0 ≤ Y₁₁ S :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem t₃_nonneg (S : Finset (Option K)) : 0 ≤ t₃ S :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg (sq_nonneg _) (Finset.expect_nonneg fun _ _ => sq_nonneg _)

/-- `P₀ ≤ 1 - c_p²` at every finite field, from `power_total` and `0 ≤ f² ≤ 1`. -/
theorem P₀_le_one_sub_sq (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hs : S.Nonempty) :
    P₀ S ≤ 1 - cliqueCp S ^ 2 := by
  rw [P₀, ← power_total hq hs hc]
  calc ∑ z ∈ Sᶜ, d z * powerRow S Sᶜ z
      ≤ ∑ z ∈ Sᶜ, powerRow S Sᶜ z := Finset.sum_le_sum fun z _ =>
        mul_le_of_le_one_left (power_nonneg _ _ _) (biasSq_mem hq z).2
    _ ≤ ∑ z, powerRow S Sᶜ z := Finset.sum_le_univ_sum_of_nonneg fun z => power_nonneg _ _ _

/-- `Y₁₁ ≤ H₆ - (n² / p) BD` at every finite field, from `(C_* - D_*)(1, 1) ≥ 0`. -/
theorem Y₁₁_le_moment_three (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hs : S.Nonempty) :
    Y₁₁ S ≤ moment S 3 - n ^ 2 / p * BD S := by
  have hsub := gramCStar_sub_gramDStar_posSemidef (E := univ) (f := extBias S) (W := extProjW S)
    (a := condA S) (v := FinalConcreteBoxes.condV S) (fun z _ => extBias_sq_le hq z)
  have hdiag := hsub.diag_nonneg (i := 1)
  rw [Matrix.sub_apply, gramCStar_condA_condA hq hc hs, gramDStar_condA] at hdiag
  linarith only [hdiag]

/-- `Y₁₁ ≤ H₆` at every finite field. -/
theorem Y₁₁_le_moment_three' (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hs : S.Nonempty) :
    Y₁₁ S ≤ moment S 3 :=
  (Y₁₁_le_moment_three hq hc hs).trans
    (sub_le_self _ (mul_nonneg (by positivity) (BD_nonneg hq)))

/-- `t₃² ≤ BB · H₄²` at every finite field, from the `(1, 6)` minor of `sevenGram` with `pairN`. -/
theorem t₃_sq_le (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hs : S.Nonempty) :
    t₃ S ^ 2 ≤ BB S * moment S 2 ^ 2 := by
  have hp : (0 : ℝ) < p := by positivity
  have hminor := sq_le_of_posSemidef (sevenGram_posSemidef S 0 (pairN S)) 1 6
  rw [sevenGram_B_pairN hq hc hs, sevenGram_B_B _ _ hp] at hminor
  have hNN := sevenGram_pairN_pairN_le (S := S) hq hs 0
  have hL11 : 0 ≤ (sampleMean (fun j =>
      let L := twoImages (cliqueBMat S) (cliqueDMat S) (extSample S j)
      Lᵀ * L)) 1 1 := by
    have hpsd : (sampleMean (fun j =>
        let L := twoImages (cliqueBMat S) (cliqueDMat S) (extSample S j)
        Lᵀ * L)).PosSemidef := by
      refine (posSemidef_sum _ fun j _ => ?_).smul (by positivity)
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        posSemidef_conjTranspose_mul_self
          (twoImages (cliqueBMat S) (cliqueDMat S) (extSample S j))
    exact hpsd.diag_nonneg (i := 1)
  have h66 : sevenGram S 0 (pairN S) 6 6 ≤ moment S 2 ^ 2 := by
    have h4 : 0 ≤ n / p * moment S 4 := mul_nonneg (by positivity) (moment_nonneg hq 4)
    have hL : 0 ≤ n ^ 2 / p * (sampleMean (fun j =>
        let L := twoImages (cliqueBMat S) (cliqueDMat S) (extSample S j)
        Lᵀ * L)) 1 1 := mul_nonneg (by positivity) hL11
    linarith only [hNN, h4, hL]
  exact hminor.trans (mul_le_mul_of_nonneg_left h66 (BB_nonneg S))

/-- `t₃² ≤ H₄³ / (n / √p)²` at every finite field. -/
theorem t₃_sq_le_div (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hs : S.Nonempty) :
    t₃ S ^ 2 ≤ moment S 2 ^ 3 / (n / Real.sqrt p) ^ 2 := by
  refine (t₃_sq_le hq hc hs).trans ?_
  calc BB S * moment S 2 ^ 2
      ≤ (moment S 2 / (n / Real.sqrt p) ^ 2) * moment S 2 ^ 2 :=
        mul_le_mul_of_nonneg_right (BB_le_div hq hs) (sq_nonneg _)
    _ = moment S 2 ^ 3 / (n / Real.sqrt p) ^ 2 := by ring

/-- `cubeTrace ≥ 0` at every finite field, from `cubeTrace_eq_triRow`. -/
theorem cubeTrace_nonneg (hq : Fintype.card K % 4 = 1) : 0 ≤ cubeTrace S := by
  rw [cubeTrace_eq_triRow hq]
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) 3))
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- `cubeTrace ≤ H₂ / (n / √p)²` at every finite field, using `|h| ≤ 1` and the row energy
`∑_{u ∉ S} h_{zu}² ≤ p / n`. -/
theorem cubeTrace_le (hq : Fintype.card K % 4 = 1) (hs : S.Nonempty) :
    cubeTrace S ≤ moment S 1 / (n / Real.sqrt p) ^ 2 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hs.card_pos
  have hp : (0 : ℝ) < p := by positivity
  have hterm (z u : Option K) : bf z * bf u * h z u ^ 3 ≤ ((d z + d u) / 2) * h z u ^ 2 := by
    have hh : |h z u| ≤ 1 := abs_cliqueCorrH_le_one hq hs z u
    have h1 : |bf z * bf u * h z u ^ 3| ≤ |bf z * bf u| * h z u ^ 2 := by
      rw [abs_mul, show h z u ^ 3 = h z u * h z u ^ 2 by ring, abs_mul (h z u), abs_sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (abs_nonneg _) hh) (sq_nonneg _)
    have h2 : |bf z * bf u| ≤ (d z + d u) / 2 := by
      rw [abs_mul]
      have : 0 ≤ (|bf z| - |bf u|) ^ 2 := sq_nonneg _
      simp only [biasSq, sub_sq, sq_abs] at this ⊢
      linarith only [this]
    exact (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)))
  have hrow : ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, d z * h z u ^ 2 ≤ (p / n) * ∑ z ∈ Sᶜ, d z := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz => ?_
    rw [← Finset.mul_sum, mul_comm (p / n)]
    exact mul_le_mul_of_nonneg_left (sum_ext_corr_sq_le hq hs (mem_compl.mp hz)) (sq_nonneg _)
  have hcol : ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, d u * h z u ^ 2 = ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, d z * h z u ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => by rw [corr_symm]
  have hhalf : ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, ((d z + d u) / 2) * h z u ^ 2 =
      ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, d z * h z u ^ 2 := by
    have hsplit : ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, ((d z + d u) / 2) * h z u ^ 2 =
        ((∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, d z * h z u ^ 2) + ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, d u * h z u ^ 2) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun u _ => by ring
    rw [hsplit, hcol]
    ring
  rw [cubeTrace]
  calc (∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, bf z * bf u * h z u ^ 3) / p
      ≤ (∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, ((d z + d u) / 2) * h z u ^ 2) / p :=
        div_le_div_of_nonneg_right
          (Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun u _ => hterm z u) hp.le
    _ = (∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, d z * h z u ^ 2) / p := by rw [hhalf]
    _ ≤ ((p / n) * ∑ z ∈ Sᶜ, d z) / p := div_le_div_of_nonneg_right hrow hp.le
    _ = moment S 1 / (n / Real.sqrt p) ^ 2 := by
        simp only [moment, pow_one]
        rw [div_pow, Real.sq_sqrt hp.le]
        field_simp

/-- `traceBG² ≤ BB · H₂²` at every finite field, from the `(1, 5)` minor of `sevenGram`. -/
theorem traceBG_sq_le (hq : Fintype.card K % 4 = 1) (hs : S.Nonempty) :
    traceBG S ^ 2 ≤ BB S * moment S 1 ^ 2 := by
  have hp : (0 : ℝ) < p := by positivity
  have hminor := sq_le_of_posSemidef (sevenGram_posSemidef S 0 fun _ => 0) 1 5
  rw [sevenGram_B_G, sevenGram_B_B _ _ hp] at hminor
  exact hminor.trans (mul_le_mul_of_nonneg_left (sevenGram_G_G_le _ _ hq hs) (BB_nonneg S))

/-- `|traceBG| ≤ H₂ / (n / √p)` at every finite field. -/
theorem abs_traceBG_le (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hs : S.Nonempty) :
    |traceBG S| ≤ moment S 1 / (n / Real.sqrt p) := by
  have hp : (0 : ℝ) < p := by positivity
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hs.card_pos
  have hH1 : 0 ≤ moment S 1 := moment_nonneg hq 1
  have hH2 : moment S 2 ≤ 1 := moment_le_one hq hc hs 2 (by decide)
  have hsq : traceBG S ^ 2 ≤ (moment S 1 / (n / Real.sqrt p)) ^ 2 := by
    refine (traceBG_sq_le hq hs).trans ?_
    calc BB S * moment S 1 ^ 2
        ≤ (moment S 2 / (n / Real.sqrt p) ^ 2) * moment S 1 ^ 2 :=
          mul_le_mul_of_nonneg_right (BB_le_div hq hs) (sq_nonneg _)
      _ ≤ (1 / (n / Real.sqrt p) ^ 2) * moment S 1 ^ 2 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hH2 (sq_nonneg _)) (sq_nonneg _)
      _ = (moment S 1 / (n / Real.sqrt p)) ^ 2 := by ring
  exact abs_le_of_sq_le_sq hsq (div_nonneg hH1 (by positivity))

/-- `traceDG² ≤ H₄ · Y₁₁` at every finite field, from the `(0, 1)` minor of `gramDStar`. -/
theorem traceDG_sq_le_Y₁₁ (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hs : S.Nonempty) :
    traceDG S ^ 2 ≤ moment S 2 * Y₁₁ S := by
  have hminor := sq_le_of_posSemidef (gramDStar_posSemidef (E := univ) (f := extBias S)
    (W := extProjW S) (a := condA S) (v := FinalConcreteBoxes.condV S)) 0 1
  rw [← gramCStar_a_F_eq_gramDStar, gramCStar_condA_F_eq_sevenGram_D_G hq hc hs _ 0 (fun _ => 0),
    sevenGram_D_G, gramDStar_W_W _ _ hs, gramDStar_condA] at hminor
  exact hminor

/-- `|traceDG| ≤ H₆` at every finite field, from the `(1, 3)` minor of `gramCStar`. -/
theorem abs_traceDG_le_moment_three (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hs : S.Nonempty) :
    |traceDG S| ≤ moment S 3 := by
  have hminor := sq_le_of_posSemidef (gramCStar_posSemidef (E := univ) (f := extBias S)
    (W := extProjW S) (a := condA S) (v := FinalConcreteBoxes.condV S)) 1 3
  rw [gramCStar_condA_F_eq_sevenGram_D_G hq hc hs _ 0 (fun _ => 0), sevenGram_D_G,
    gramCStar_condA_condA hq hc hs, gramCStar_F_F _ _ hs] at hminor
  have h11 : moment S 3 - n ^ 2 / p * BD S ≤ moment S 3 :=
    sub_le_self _ (mul_nonneg (by positivity) (BD_nonneg hq))
  have hsq : traceDG S ^ 2 ≤ moment S 3 ^ 2 := by
    rw [sq (moment S 3)]
    exact hminor.trans (mul_le_mul_of_nonneg_right h11 (moment_nonneg hq 3))
  exact abs_le_of_sq_le_sq hsq (moment_nonneg hq 3)

/-- `|traceDG| ≤ H₂ H₄ / (n / √p)` at every finite field, from the `(3, 5)` minor of `sevenGram`. -/
theorem abs_traceDG_le_div (hq : Fintype.card K % 4 = 1) (hs : S.Nonempty) :
    |traceDG S| ≤ moment S 1 * moment S 2 / (n / Real.sqrt p) := by
  have hminor := sq_le_of_posSemidef (sevenGram_posSemidef S 0 fun _ => 0) 3 5
  rw [sevenGram_D_G, sevenGram_D_D _ _ hs] at hminor
  have hsq : traceDG S ^ 2 ≤ (moment S 1 * moment S 2 / (n / Real.sqrt p)) ^ 2 := by
    refine hminor.trans ?_
    calc (moment S 2 / (n / Real.sqrt p)) ^ 2 * sevenGram S 0 (fun _ => 0) 5 5
        ≤ (moment S 2 / (n / Real.sqrt p)) ^ 2 * moment S 1 ^ 2 :=
          mul_le_mul_of_nonneg_left (sevenGram_G_G_le _ _ hq hs) (sq_nonneg _)
      _ = (moment S 1 * moment S 2 / (n / Real.sqrt p)) ^ 2 := by ring
  exact abs_le_of_sq_le_sq hsq
    (div_nonneg (mul_nonneg (moment_nonneg hq 1) (moment_nonneg hq 2)) (by positivity))

theorem quartetMeanSq_nonneg (S : Finset (Option K)) : 0 ≤ quartetMeanSq S :=
  Finset.expect_nonneg fun _ _ => sq_nonneg _

/-- Over every prime field `ZMod p` with `p ≡ 1 (mod 4)`, Hasse–Weil gives `quartetMeanSq S ≤ 4`. -/
theorem quartetMeanSq_le_four_prime {q : ℕ} [Fact q.Prime] (hq4 : q % 4 = 1)
    (S : Finset (Option (ZMod q))) : quartetMeanSq S ≤ 4 := by
  rw [quartetMeanSq]
  by_cases hne : (Quartet.orderedQuadruples S).Nonempty
  · refine Finset.expect_le hne fun t ht => ?_
    have hmem := (Finset.mem_filter.mp ht).2
    have habs := TwoCopiesRowLimitBridge.abs_quartetV_le_two_of_distinct hq4
      hmem.1 hmem.2.1 hmem.2.2.2.1 hmem.2.2.1 hmem.2.2.2.2.1 hmem.2.2.2.2.2
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs] at hsq
    linarith only [hsq]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.expect_empty]
    norm_num

/-- `rankRemainder S L ≤ normalizedFourth (1 / n) (1 / p) (n² / p) (quartetMeanSq S)` for
`2 ≤ |S|`: every subtracted term in `extCubicRemainder` and `mixedCenteredSum` is nonnegative. -/
theorem rankRemainder_le_normalizedFourth (hn : 2 ≤ S.card) (L : Finset (Option K)) :
    rankRemainder S L ≤ normalizedFourth n⁻¹ p⁻¹ (n ^ 2 / p) (quartetMeanSq S) := by
  have hs : S.Nonempty := card_pos.mp (by omega)
  have hp : (0 : ℝ) < p := by positivity
  have hn1 : (0 : ℝ) ≤ n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hmix : 0 ≤ mixedCenteredSum K S :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hext : extCubicRemainder K S L ≤ centeredFourthTotal K S := by
    unfold extCubicRemainder
    have h1 : 0 ≤ n * (((n - 1) / n) ^ 2 - n⁻¹) ^ 2 +
        n * (n - 1) * (((n - 2) / n) ^ 2 - n⁻¹) ^ 2 := by positivity
    have h2 : 0 ≤ 2 * (n - 1) * (L.card : ℝ) ^ 2 / n ^ 3 := by positivity
    linarith only [h1, h2]
  rw [← normalizedFourth_eq hs, rankRemainder]
  have hdiv1 : extCubicRemainder K S L / p ≤ centeredFourthTotal K S / p :=
    div_le_div_of_nonneg_right hext hp.le
  have hdiv2 : 0 ≤ 2 * (mixedCenteredSum K S / p) := by positivity
  linarith only [hdiv1, hdiv2]

/-- Simple uniform upper bound `normalizedFourth x y r m ≤ m + 6 / r + 6` for `0 ≤ x ≤ 1 / 3`,
`0 ≤ y ≤ 1`, `0 < r`, and `0 ≤ m`. -/
theorem normalizedFourth_le {x y r m : ℝ} (hx0 : 0 ≤ x) (hx3 : x ≤ 1 / 3)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hr : 0 < r) (hm : 0 ≤ m) :
    normalizedFourth x y r m ≤ m + 6 / r + 6 := by
  unfold normalizedFourth
  have h1 : (1 - x) * (1 - 2 * x) * (1 - 3 * x) ≤ 1 := by
    have ha : 0 ≤ 1 - x := by linarith
    have hb : 0 ≤ 1 - 2 * x := by linarith
    have hc : 0 ≤ 1 - 3 * x := by linarith
    have hab : (1 - x) * (1 - 2 * x) ≤ 1 := by nlinarith
    nlinarith
  have h2 : 3 * (1 - x) * (1 - y) ^ 2 + x - 2 + (1 + y) ^ 2 ≤ 6 := by
    have h1y : (1 - y) ^ 2 ≤ 1 := by nlinarith
    have h2y : (1 + y) ^ 2 ≤ 4 := by nlinarith
    have h3 : 3 * (1 - x) * (1 - y) ^ 2 ≤ 3 := by nlinarith
    linarith
  have h3 : 6 * x * y * (1 - x) * (1 - 2 * x) ≤ 6 := by
    have ha : 0 ≤ 1 - x := by linarith
    have hb : 0 ≤ 1 - 2 * x := by linarith
    have hxy : 0 ≤ x * y := mul_nonneg hx0 hy0
    have hxy1 : x * y ≤ 1 := by nlinarith
    have hab : (1 - x) * (1 - 2 * x) ≤ 1 := by nlinarith
    nlinarith
  have hterm1 : (1 - x) * (1 - 2 * x) * (1 - 3 * x) * m ≤ m :=
    mul_le_of_le_one_left hm h1
  have hterm2 : (3 * (1 - x) * (1 - y) ^ 2 + x - 2 + (1 + y) ^ 2) / r ≤ 6 / r :=
    div_le_div_of_nonneg_right h2 hr.le
  linarith only [hterm1, hterm2, h3]

/-- `cross(h)² ≤ rankRemainder(lowRows δ) · H₄` at every finite field with `2 ≤ |S|`. -/
theorem cross_corrH_sq_le (hq : Fintype.card K % 4 = 1) (hn : 2 ≤ S.card)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (δ : ℝ) :
    cross S δ h ^ 2 ≤ rankRemainder S (lowRows S δ) * moment S 2 := by
  have hs : S.Nonempty := card_pos.mp (by omega)
  have hp : (0 : ℝ) < p := by positivity
  have hpsd := sevenGram_posSemidef S δ fun _ => 0
  have hminor := sq_le_of_posSemidef hpsd 0 2
  rw [sevenGram_A_C'] at hminor
  have h00 := sevenGram_A_A_le hq hn hc δ (fun _ => 0)
  have h22 : sevenGram S δ (fun _ => 0) 2 2 ≤ moment S 2 := by
    have hsum := sum_pairC'_sq_le hq hs
    have he : sevenGram S δ (fun _ => 0) 2 2 = (∑ t ∈ Sᶜ ×ˢ Sᶜ, pairC' S t ^ 2) / p := by
      simp [sevenGram, sevenVec, sq]
    rw [he]
    exact (div_le_div_of_nonneg_right hsum hp.le).trans_eq (mul_div_cancel_left₀ _ hp.ne')
  have h00_nn : 0 ≤ sevenGram S δ (fun _ => 0) 0 0 := hpsd.diag_nonneg (i := 0)
  have h22_nn : 0 ≤ sevenGram S δ (fun _ => 0) 2 2 := hpsd.diag_nonneg (i := 2)
  exact hminor.trans (mul_le_mul h00 h22 h22_nn (h00_nn.trans h00))

/-- Explicit finite-field bound for `cross(h)²` in terms of `quartetMeanSq` and `n² / p`. -/
theorem cross_corrH_sq_le_quartet (hq : Fintype.card K % 4 = 1) (hn : 3 ≤ S.card)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (δ : ℝ) :
    cross S δ h ^ 2 ≤ (quartetMeanSq S + 6 / (n ^ 2 / p) + 6) * moment S 2 := by
  have hs : S.Nonempty := card_pos.mp (by omega)
  have hp : (0 : ℝ) < p := by positivity
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast Fintype.card_pos (α := K)
  have hx3 : n⁻¹ ≤ 1 / 3 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hn3
  have hy1 : p⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
  have hr : 0 < n ^ 2 / p := by positivity
  refine (cross_corrH_sq_le hq (by omega) hc δ).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (moment_nonneg hq 2)
  exact (rankRemainder_le_normalizedFourth (by omega) (lowRows S δ)).trans
    (normalizedFourth_le (by positivity) hx3 (by positivity) hy1 hr (quartetMeanSq_nonneg S))

/-! ### Uniform finite-field bounds on the seven free entries of `C_*` and `D_*` -/

theorem gramCStar_condA_le (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hs : S.Nonempty) :
    gramCStar univ (extBias S) (extProjW S) (condA S) (FinalConcreteBoxes.condV S) 1 1 ≤
      moment S 3 := by
  rw [gramCStar_condA_condA hq hc hs]
  exact sub_le_self _ (mul_nonneg (by positivity) (BD_nonneg hq))

theorem gramCStar_22_mem (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hs : S.Nonempty) :
    0 ≤ gramCStar univ (extBias S) (extProjW S) (condA S) (FinalConcreteBoxes.condV S) 2 2 ∧
      gramCStar univ (extBias S) (extProjW S) (condA S) (FinalConcreteBoxes.condV S) 2 2 ≤
        1 - cliqueCp S ^ 2 :=
  ⟨(gramCStar_posSemidef (E := univ) (f := extBias S) (W := extProjW S) (a := condA S)
      (v := FinalConcreteBoxes.condV S)).diag_nonneg (i := 2),
    gramCStar_condV_le hq hc hs _ _⟩

theorem gramCStar_02_sq_le (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hs : S.Nonempty) :
    gramCStar univ (extBias S) (extProjW S) (condA S) (FinalConcreteBoxes.condV S) 0 2 ^ 2 ≤
      (1 - cliqueCp S ^ 2) *
        gramCStar univ (extBias S) (extProjW S) (condA S) (FinalConcreteBoxes.condV S) 2 2 := by
  have hminor := sq_le_of_posSemidef (gramCStar_posSemidef (E := univ) (f := extBias S)
    (W := extProjW S) (a := condA S) (v := FinalConcreteBoxes.condV S)) 0 2
  rwa [gramCStar_W_W _ _ hq hc hs] at hminor

theorem abs_gramCStar_02_le (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hs : S.Nonempty) :
    |gramCStar univ (extBias S) (extProjW S) (condA S) (FinalConcreteBoxes.condV S) 0 2| ≤
      1 - cliqueCp S ^ 2 := by
  have h0 : 0 ≤ 1 - cliqueCp S ^ 2 := by
    rw [← moment_one hq hs hc]; exact moment_nonneg hq 1
  refine abs_le_of_sq_le_sq ?_ h0
  rw [sq (1 - cliqueCp S ^ 2)]
  exact (gramCStar_02_sq_le hq hc hs).trans
    (mul_le_mul_of_nonneg_left (gramCStar_condV_le hq hc hs _ _) h0)

theorem gramCStar_12_sq_le (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hs : S.Nonempty) :
    gramCStar univ (extBias S) (extProjW S) (condA S) (FinalConcreteBoxes.condV S) 1 2 ^ 2 ≤
      (moment S 3 - n ^ 2 / p * BD S) *
        gramCStar univ (extBias S) (extProjW S) (condA S) (FinalConcreteBoxes.condV S) 2 2 := by
  have hminor := sq_le_of_posSemidef (gramCStar_posSemidef (E := univ) (f := extBias S)
    (W := extProjW S) (a := condA S) (v := FinalConcreteBoxes.condV S)) 1 2
  rwa [gramCStar_condA_condA hq hc hs] at hminor

theorem abs_gramCStar_12_le (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hs : S.Nonempty) :
    |gramCStar univ (extBias S) (extProjW S) (condA S) (FinalConcreteBoxes.condV S) 1 2| ≤
      1 - cliqueCp S ^ 2 := by
  have h0 : 0 ≤ 1 - cliqueCp S ^ 2 := by
    rw [← moment_one hq hs hc]; exact moment_nonneg hq 1
  have h22 := gramCStar_22_mem hq hc hs
  have h11 : moment S 3 - n ^ 2 / p * BD S ≤ 1 - cliqueCp S ^ 2 :=
    (sub_le_self _ (mul_nonneg (by positivity) (BD_nonneg hq))).trans
      (moment_le_one_sub_sq hq hc hs 3 (by decide))
  refine abs_le_of_sq_le_sq ?_ h0
  rw [sq (1 - cliqueCp S ^ 2)]
  exact (gramCStar_12_sq_le hq hc hs).trans (mul_le_mul h11 h22.2 h22.1 h0)

theorem gramDStar_22_le_CStar (hq : Fintype.card K % 4 = 1) :
    gramDStar univ (extBias S) (extProjW S) (condA S) (FinalConcreteBoxes.condV S) 2 2 ≤
      gramCStar univ (extBias S) (extProjW S) (condA S) (FinalConcreteBoxes.condV S) 2 2 := by
  have hsub := gramCStar_sub_gramDStar_posSemidef (E := univ) (f := extBias S) (W := extProjW S)
    (a := condA S) (v := FinalConcreteBoxes.condV S) (fun z _ => extBias_sq_le hq z)
  have hdiag := hsub.diag_nonneg (i := 2)
  rw [Matrix.sub_apply] at hdiag
  linarith only [hdiag]

theorem gramDStar_22_mem (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hs : S.Nonempty) :
    0 ≤ gramDStar univ (extBias S) (extProjW S) (condA S) (FinalConcreteBoxes.condV S) 2 2 ∧
      gramDStar univ (extBias S) (extProjW S) (condA S) (FinalConcreteBoxes.condV S) 2 2 ≤
        1 - cliqueCp S ^ 2 :=
  ⟨(gramDStar_posSemidef (E := univ) (f := extBias S) (W := extProjW S) (a := condA S)
      (v := FinalConcreteBoxes.condV S)).diag_nonneg (i := 2),
    (gramDStar_22_le_CStar hq).trans (gramCStar_condV_le hq hc hs _ _)⟩

theorem gramDStar_12_sq_le :
    gramDStar univ (extBias S) (extProjW S) (condA S) (FinalConcreteBoxes.condV S) 1 2 ^ 2 ≤
      Y₁₁ S *
        gramDStar univ (extBias S) (extProjW S) (condA S) (FinalConcreteBoxes.condV S) 2 2 := by
  have hminor := sq_le_of_posSemidef (gramDStar_posSemidef (E := univ) (f := extBias S)
    (W := extProjW S) (a := condA S) (v := FinalConcreteBoxes.condV S)) 1 2
  rwa [gramDStar_condA] at hminor

theorem abs_gramDStar_12_le (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hs : S.Nonempty) :
    |gramDStar univ (extBias S) (extProjW S) (condA S) (FinalConcreteBoxes.condV S) 1 2| ≤
      1 - cliqueCp S ^ 2 := by
  have h0 : 0 ≤ 1 - cliqueCp S ^ 2 := by
    rw [← moment_one hq hs hc]; exact moment_nonneg hq 1
  have h22 := gramDStar_22_mem hq hc hs
  have hY : Y₁₁ S ≤ 1 - cliqueCp S ^ 2 :=
    (Y₁₁_le_moment_three' hq hc hs).trans (moment_le_one_sub_sq hq hc hs 3 (by decide))
  refine abs_le_of_sq_le_sq ?_ h0
  rw [sq (1 - cliqueCp S ^ 2)]
  exact gramDStar_12_sq_le.trans (mul_le_mul hY h22.2 h22.1 h0)

theorem gramDStar_13_sq_le (hs : S.Nonempty) :
    gramDStar univ (extBias S) (extProjW S) (condA S) (FinalConcreteBoxes.condV S) 1 3 ^ 2 ≤
      Y₁₁ S * moment S 4 := by
  have hminor := sq_le_of_posSemidef (gramDStar_posSemidef (E := univ) (f := extBias S)
    (W := extProjW S) (a := condA S) (v := FinalConcreteBoxes.condV S)) 1 3
  rwa [gramDStar_condA, gramDStar_F_F _ _ hs] at hminor

theorem abs_gramDStar_13_le (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hs : S.Nonempty) :
    |gramDStar univ (extBias S) (extProjW S) (condA S) (FinalConcreteBoxes.condV S) 1 3| ≤
      moment S 3 := by
  refine abs_le_of_sq_le_sq ?_ (moment_nonneg hq 3)
  rw [sq (moment S 3)]
  exact (gramDStar_13_sq_le hs).trans (mul_le_mul (Y₁₁_le_moment_three' hq hc hs)
    (moment_succ_le hq 3) (moment_nonneg hq 4) (moment_nonneg hq 3))

theorem gramDStar_23_sq_le (hs : S.Nonempty) :
    gramDStar univ (extBias S) (extProjW S) (condA S) (FinalConcreteBoxes.condV S) 2 3 ^ 2 ≤
      gramDStar univ (extBias S) (extProjW S) (condA S) (FinalConcreteBoxes.condV S) 2 2 *
        moment S 4 := by
  have hminor := sq_le_of_posSemidef (gramDStar_posSemidef (E := univ) (f := extBias S)
    (W := extProjW S) (a := condA S) (v := FinalConcreteBoxes.condV S)) 2 3
  rwa [gramDStar_F_F _ _ hs] at hminor

theorem abs_gramDStar_23_le (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hs : S.Nonempty) :
    |gramDStar univ (extBias S) (extProjW S) (condA S) (FinalConcreteBoxes.condV S) 2 3| ≤
      1 - cliqueCp S ^ 2 := by
  have h0 : 0 ≤ 1 - cliqueCp S ^ 2 := by
    rw [← moment_one hq hs hc]; exact moment_nonneg hq 1
  have h22 := gramDStar_22_mem hq hc hs
  have h4 : moment S 4 ≤ 1 - cliqueCp S ^ 2 := moment_le_one_sub_sq hq hc hs 4 (by decide)
  refine abs_le_of_sq_le_sq ?_ h0
  rw [sq (1 - cliqueCp S ^ 2)]
  exact (gramDStar_23_sq_le hs).trans (mul_le_mul h22.2 h4 (moment_nonneg hq 4) h0)

/-! ### Uniform finite-field bounds on `sampleLMat` (`hL`) and `sampleMMat` (`hM`) -/

theorem sampleLMat_posSemidef (S : Finset (Option K)) : (sampleLMat S).PosSemidef := by
  refine (posSemidef_sum _ fun j _ => ?_).smul (by positivity)
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    posSemidef_conjTranspose_mul_self
      (twoImages (cliqueBMat S) (cliqueDMat S) (extSample S j))

theorem sampleMMat_posSemidef (S : Finset (Option K)) : (sampleMMat S).PosSemidef := by
  simpa only [sampleMMat, conjTranspose_eq_transpose_of_trivial] using
    posSemidef_conjTranspose_mul_self
      (sampleMean fun j => twoImages (cliqueBMat S) (cliqueDMat S) (extSample S j))

theorem sampleLMat_symm (S : Finset (Option K)) : sampleLMat S 1 0 = sampleLMat S 0 1 := by
  simpa only [star_trivial] using (sampleLMat_posSemidef S).isHermitian.apply 0 1

theorem sampleMMat_symm (S : Finset (Option K)) : sampleMMat S 1 0 = sampleMMat S 0 1 := by
  simpa only [star_trivial] using (sampleMMat_posSemidef S).isHermitian.apply 0 1

theorem sampleLMat_diag_le_gramHS (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hs : S.Nonempty) (i : Fin 2) :
    sampleLMat S i i ≤ gramHS (cliqueBMat S) (cliqueDMat S) i i := by
  have hproj := projU_two_matrix_projection_bound hq hc hs (cliqueBMat S) (cliqueDMat S)
  have hdiag := hproj.diag_nonneg (i := i)
  have h0 : 0 ≤ 1 - cliqueCp S ^ 2 := by
    rw [← moment_one hq hs hc]; exact moment_nonneg hq 1
  have hk : 0 ≤ cliqueCp S ^ 2 / (1 - cliqueCp S ^ 2) := div_nonneg (sq_nonneg _) h0
  have hm : 0 ≤ sampleMMat S i i := (sampleMMat_posSemidef S).diag_nonneg (i := i)
  change 0 ≤ gramHS (cliqueBMat S) (cliqueDMat S) i i -
      (sampleLMat S i i + cliqueCp S ^ 2 / (1 - cliqueCp S ^ 2) * sampleMMat S i i) at hdiag
  nlinarith only [hdiag, hk, hm]

theorem sampleLMat_00_le (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hs : S.Nonempty) :
    sampleLMat S 0 0 ≤ BB S := by
  have h1 := sampleLMat_diag_le_gramHS hq hc hs 0
  rw [gramHS_clique hq hs] at h1
  simp only [of_apply, cons_val', cons_val_zero, empty_val', cons_val_fin_one] at h1
  exact h1.trans (sub_le_self _ (div_nonneg (moment_nonneg hq 2) (Nat.cast_nonneg _)))

theorem sampleLMat_11_le (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hs : S.Nonempty) :
    sampleLMat S 1 1 ≤ (moment S 2 / (n / Real.sqrt p)) ^ 2 := by
  have h1 := sampleLMat_diag_le_gramHS hq hc hs 1
  rw [gramHS_clique hq hs] at h1
  simp only [of_apply, cons_val', cons_val_one, empty_val', cons_val_fin_one] at h1
  exact h1.trans (sub_le_self _ (div_nonneg (moment_nonneg hq 4) (Nat.cast_nonneg _)))

theorem sampleLMat_01_sq_le (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hs : S.Nonempty) :
    sampleLMat S 0 1 ^ 2 ≤ BB S * (moment S 2 / (n / Real.sqrt p)) ^ 2 := by
  have hpsd := sampleLMat_posSemidef S
  exact (sq_le_of_posSemidef hpsd 0 1).trans
    (mul_le_mul (sampleLMat_00_le hq hc hs) (sampleLMat_11_le hq hc hs)
      (hpsd.diag_nonneg (i := 1)) (BB_nonneg S))

private theorem sampleMean_twoImages_eq (hs : S.Nonempty) :
    sampleMean (fun j => twoImages (cliqueBMat S) (cliqueDMat S) (extSample S j)) =
      twoImages (cliqueBMat S) (cliqueDMat S) (extProjW S) := by
  rw [← extSample_mean hs]
  ext z i
  simp only [twoImages, of_apply, sampleMean, mulVec_smul, mulVec_sum, Pi.smul_apply,
    Finset.sum_apply, Matrix.smul_apply, Matrix.sum_apply]

/-- Cauchy–Schwarz Hilbert–Schmidt bound `M_ii ≤ (1 - c_p²) · gramHS_ii` for `sampleMMat`,
valid at every finite field with no division by `c_p²`. -/
theorem sampleMMat_diag_le (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hs : S.Nonempty) (i : Fin 2) :
    sampleMMat S i i ≤ (1 - cliqueCp S ^ 2) * gramHS (cliqueBMat S) (cliqueDMat S) i i := by
  have hmean := sampleMean_twoImages_eq hs
  have hnorm : ∑ u : ↥(Sᶜ), extProjW S u ^ 2 = 1 - cliqueCp S ^ 2 := by
    have h1 := extProjW_norm hq hc hs
    simpa only [dotProduct, ← sq] using h1
  have hcs (A : Matrix ↥(Sᶜ) ↥(Sᶜ) ℝ) :
      ∑ z : ↥(Sᶜ), (A *ᵥ extProjW S) z ^ 2 ≤
        (1 - cliqueCp S ^ 2) * ∑ z : ↥(Sᶜ), ∑ u : ↥(Sᶜ), A z u ^ 2 := by
    calc ∑ z : ↥(Sᶜ), (A *ᵥ extProjW S) z ^ 2
        ≤ ∑ z : ↥(Sᶜ), (∑ u : ↥(Sᶜ), A z u ^ 2) * ∑ u : ↥(Sᶜ), extProjW S u ^ 2 :=
          Finset.sum_le_sum fun z _ => Finset.sum_mul_sq_le_sq_mul_sq univ (A z) (extProjW S)
      _ = (1 - cliqueCp S ^ 2) * ∑ z : ↥(Sᶜ), ∑ u : ↥(Sᶜ), A z u ^ 2 := by
          rw [hnorm, ← Finset.sum_mul, mul_comm]
  rw [sampleMMat, hmean, Matrix.mul_apply]
  fin_cases i
  · simpa [twoImages, gramHS, ← sq] using hcs (cliqueBMat S)
  · simpa [twoImages, gramHS, ← sq] using hcs (cliqueDMat S)

theorem sampleMMat_00_le (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hs : S.Nonempty) :
    sampleMMat S 0 0 ≤ (1 - cliqueCp S ^ 2) * BB S := by
  have h0 : 0 ≤ 1 - cliqueCp S ^ 2 := by
    rw [← moment_one hq hs hc]; exact moment_nonneg hq 1
  have h1 := sampleMMat_diag_le hq hc hs 0
  rw [gramHS_clique hq hs] at h1
  simp only [of_apply, cons_val', cons_val_zero, empty_val', cons_val_fin_one] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (div_nonneg (moment_nonneg hq 2) (Nat.cast_nonneg _))) h0)

theorem sampleMMat_11_le (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hs : S.Nonempty) :
    sampleMMat S 1 1 ≤ (1 - cliqueCp S ^ 2) * (moment S 2 / (n / Real.sqrt p)) ^ 2 := by
  have h0 : 0 ≤ 1 - cliqueCp S ^ 2 := by
    rw [← moment_one hq hs hc]; exact moment_nonneg hq 1
  have h1 := sampleMMat_diag_le hq hc hs 1
  rw [gramHS_clique hq hs] at h1
  simp only [of_apply, cons_val', cons_val_one, empty_val', cons_val_fin_one] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (div_nonneg (moment_nonneg hq 4) (Nat.cast_nonneg _))) h0)

theorem sampleMMat_01_sq_le (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hs : S.Nonempty) :
    sampleMMat S 0 1 ^ 2 ≤
      (1 - cliqueCp S ^ 2) ^ 2 * (BB S * (moment S 2 / (n / Real.sqrt p)) ^ 2) := by
  have h0 : 0 ≤ 1 - cliqueCp S ^ 2 := by
    rw [← moment_one hq hs hc]; exact moment_nonneg hq 1
  have hpsd := sampleMMat_posSemidef S
  refine (sq_le_of_posSemidef hpsd 0 1).trans ?_
  calc sampleMMat S 0 0 * sampleMMat S 1 1
      ≤ ((1 - cliqueCp S ^ 2) * BB S) *
          ((1 - cliqueCp S ^ 2) * (moment S 2 / (n / Real.sqrt p)) ^ 2) :=
        mul_le_mul (sampleMMat_00_le hq hc hs) (sampleMMat_11_le hq hc hs)
          (hpsd.diag_nonneg (i := 1)) (mul_nonneg h0 (BB_nonneg S))
    _ = (1 - cliqueCp S ^ 2) ^ 2 * (BB S * (moment S 2 / (n / Real.sqrt p)) ^ 2) := by ring

end FiniteFieldBounds

/-! ## Section 2: `residualRounding` analysis, slot partition, and limit bounds -/

section RoundingAnalysis

/-- The twenty-seven slots of `Fin 64` determined by finite-field exterior and Gram traces. -/
def traceSlots : Finset ℕ :=
  {1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 21, 22, 25, 26, 27, 28, 30, 34, 36, 37, 38, 46, 48,
    55, 56, 57}

/-- The twenty-eight core slots: normalization `0` together with the twenty-seven `traceSlots`. -/
def coreSlots : Finset ℕ := insert 0 traceSlots

/-- Exact partition of `0..63`: `28` core slots, `2` cancelled path slots `{5, 6}`,
`28` residual slots, and `6` temporary exterior slots `58..63`. -/
theorem slot_partition :
    coreSlots.card = 28 ∧ residualSlots.card = 28 ∧
      Disjoint coreSlots ({5, 6} : Finset ℕ) ∧
      Disjoint coreSlots residualSlots ∧
      Disjoint coreSlots (Finset.Ico 58 64) ∧
      coreSlots ∪ {5, 6} ∪ residualSlots ∪ Finset.Ico 58 64 = Finset.range 64 := by
  decide +kernel

/-- The exact rational right-hand side of `residualRounding a m l`. -/
def residualRoundingRHS (a : Replay) : ℚ :=
  (∑ i ∈ residualFinset, |a.source.val i| * 4) + ∑ j : Fin 25, |a.long j| * 4

theorem residualRoundingRHS_cast (a : Replay) :
    (residualRoundingRHS a : ℝ) =
      (∑ i ∈ residualFinset, |(a.source.val i : ℝ)| * 4) + ∑ j : Fin 25, |(a.long j : ℝ)| * 4 := by
  simp only [residualRoundingRHS, Rat.cast_add, Rat.cast_sum, Rat.cast_mul, Rat.cast_abs,
    Rat.cast_ofNat]

/-- Kernel-checked tight rational brackets for `residualRoundingRHS` on all three intervals:
`≈ 2.253 × 10⁻⁹` on `low`, `≈ 2.510 × 10⁻⁹` on `mid`, and `≈ 6.937 × 10⁻¹³` on `high`. -/
theorem residualRoundingRHS_bounds :
    (225 / 10 ^ 11 < residualRoundingRHS low ∧ residualRoundingRHS low < 226 / 10 ^ 11) ∧
    (250 / 10 ^ 11 < residualRoundingRHS mid ∧ residualRoundingRHS mid < 251 / 10 ^ 11) ∧
    (69 / 10 ^ 14 < residualRoundingRHS high ∧ residualRoundingRHS high < 70 / 10 ^ 14) := by
  decide +kernel

/-- Exact counts of live short slots in `residualFinset` (`24`, `24`, `22`) and live long slots
(`25`, `25`, `25`) on the three intervals. -/
theorem residualRounding_live_counts :
    (residualFinset.filter fun i => low.source.val i ≠ 0).card = 24 ∧
    (residualFinset.filter fun i => mid.source.val i ≠ 0).card = 24 ∧
    (residualFinset.filter fun i => high.source.val i ≠ 0).card = 22 ∧
    (Finset.univ.filter fun j : Fin 25 => low.long j ≠ 0).card = 25 ∧
    (Finset.univ.filter fun j : Fin 25 => mid.long j ≠ 0).card = 25 ∧
    (Finset.univ.filter fun j : Fin 25 => high.long j ≠ 0).card = 25 := by
  decide +kernel

/-- On all three intervals, slots `5` and `6` satisfy `a.source.val i = a.post i`, so they cancel
identically out of `sourceCost`. -/
theorem source_eq_post_five_six :
    (low.source.val 5 = low.post 5 ∧ low.source.val 6 = low.post 6) ∧
    (mid.source.val 5 = mid.post 5 ∧ mid.source.val 6 = mid.post 6) ∧
    (high.source.val 5 = high.post 5 ∧ high.source.val 6 = high.post 6) := by
  decide +kernel

/-- Whenever `a.source.val 5 = a.post 5` and `a.source.val 6 = a.post 6`, `sourceCost` does not
depend on `m 5` or `m 6`. -/
theorem sourceCost_congr_five_six {a : Replay} {p : Mega9OuterParams}
    (h56 : a.source.val 5 = a.post 5 ∧ a.source.val 6 = a.post 6)
    {m₁ m₂ : Fin 64 → ℝ} (heq : ∀ i : Fin 64, i ≠ 5 → i ≠ 6 → m₁ i = m₂ i)
    (l : Fin 25 → ℝ) (I P E W : ℝ) :
    sourceCost a p m₁ l I P E W = sourceCost a p m₂ l I P E W := by
  have h1 : m₁ 1 = m₂ 1 := heq 1 (by decide) (by decide)
  have h3 : m₁ 3 = m₂ 3 := heq 3 (by decide) (by decide)
  have h4 : m₁ 4 = m₂ 4 := heq 4 (by decide) (by decide)
  have hdiff : value a.source m₁ - a.paths m₁ = value a.source m₂ - a.paths m₂ := by
    have hval : value a.source m₁ - value a.source m₂ =
        (a.source.val 5 : ℝ) * (m₁ 5 - m₂ 5) + (a.source.val 6 : ℝ) * (m₁ 6 - m₂ 6) := by
      simp only [value, dot, ← Finset.sum_sub_distrib]
      rw [← Finset.sum_subset (subset_univ ({5, 6} : Finset (Fin 64))) fun i _ hi => ?_]
      · simp only [Finset.sum_pair (by decide : (5 : Fin 64) ≠ 6)]
        ring
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rw [heq i hi.1 hi.2, sub_self]
    have hpaths : a.paths m₁ - a.paths m₂ =
        (a.post 5 : ℝ) * (m₁ 5 - m₂ 5) + (a.post 6 : ℝ) * (m₁ 6 - m₂ 6) := by
      simp only [Replay.paths, h4]
      ring
    rw [h56.1, h56.2] at hval
    linarith only [hval, hpaths]
  simp only [sourceCost, h1, h3]
  linarith only [hdiff]

/-- Setting `m` to `0` on `residualFinset` and `l = 0` trivially satisfies `residualRounding`. -/
theorem residualRounding_of_zero {a : Replay} {m : Fin 64 → ℝ} {l : Fin 25 → ℝ}
    (hm : ∀ i ∈ residualFinset, m i = 0) (hl : ∀ j : Fin 25, l j = 0) :
    residualRounding a m l := by
  refine residualRounding_of_live_boxes (fun i hi _ => ?_) (fun j _ => ?_)
  · rw [hm i hi, abs_zero]; norm_num
  · rw [hl j, abs_zero]; norm_num

/-- Sharp unconditional limit bounds on the seven free Gram slots (`4, 12, 13, 26, 27, 36, 37`)
and the five extra scalar traces (`2, 3, 10, 22, 25`) directly from the finite-field inequalities
passed to the limit. -/
theorem tighter_limit_bounds {a : Replay} {m : Fin 64 → ℝ} {e : ExteriorTraceLimits a m}
    (hc : 0 < (a.q.c : ℝ)) (g : TighterGramLimits a m e)
    (hBT : Tendsto (fun i => cubeTrace (e.S i)) e.l (𝓝 (m 2)))
    (hBG : Tendsto (fun i => traceBG (e.S i)) e.l (𝓝 (m 3)))
    (hT3 : Tendsto (fun i => t₃ (e.S i)) e.l (𝓝 (m 22))) :
    let c := (a.q.c : ℝ)
    (0 ≤ m 2 ∧ m 2 ≤ (1 - c ^ 2) / c ^ 2) ∧
    (m 3 ^ 2 ≤ m 8 * (1 - c ^ 2) ^ 2) ∧
    (0 ≤ m 25 ∧ m 25 ≤ m 22 ∧ m 22 ≤ m 21 ∧ m 21 ≤ 1 - c ^ 2) ∧
    (m 25 ≤ m 9 - c ^ 2 * m 7 ∧ m 22 ^ 2 ≤ m 8 * m 1 ^ 2) ∧
    (m 10 ^ 2 ≤ m 1 * m 25 ∧ |m 10| ≤ m 9) ∧
    (|m 4 - c ^ 3 - 2 * c * m 1| ≤ 1 - c ^ 2) ∧
    (|m 12 - c ^ 2 * m 1 - c ^ 2 * m 7 - c * m 10| ≤ 1 - c ^ 2) ∧
    (0 ≤ m 27 ∧ m 27 ≤ 1 - c ^ 2) ∧
    (m 26 ^ 2 ≤ m 25 * m 27 ∧ m 36 ^ 2 ≤ m 25 * m 55 ∧ |m 36| ≤ m 9 ∧
      m 37 ^ 2 ≤ m 27 * m 55) := by
  dsimp only
  set c := (a.q.c : ℝ) with hc_def
  have h1c : Tendsto (fun i => 1 - cliqueCp (e.S i) ^ 2) e.l (𝓝 (1 - c ^ 2)) :=
    (e.cliqueCp_tendsto.pow 2).const_sub 1
  have hm1 : Tendsto (fun i => moment (e.S i) 1) e.l (𝓝 (1 - c ^ 2)) := moment_one_tendsto' e
  have hr2 : Tendsto (fun i => (((e.S i).card : ℝ) / Real.sqrt (Fintype.card (e.K i))) ^ 2)
      e.l (𝓝 (c ^ 2)) := e.hr.pow 2
  have hb2 : 0 ≤ m 2 ∧ m 2 ≤ (1 - c ^ 2) / c ^ 2 :=
    ⟨ge_of_tendsto' hBT fun i => cubeTrace_nonneg (e.hq i),
      le_of_tendsto_of_tendsto' hBT (hm1.div hr2 (pow_ne_zero 2 hc.ne')) fun i =>
        cubeTrace_le (e.hq i) (e.nonempty i)⟩
  have hb3 : m 3 ^ 2 ≤ m 8 * (1 - c ^ 2) ^ 2 :=
    le_of_tendsto_of_tendsto' (hBG.pow 2) (e.h₂.mul (hm1.pow 2)) fun i =>
      traceBG_sq_le (e.hq i) (e.nonempty i)
  have hchain : 0 ≤ m 25 ∧ m 25 ≤ m 22 ∧ m 22 ≤ m 21 ∧ m 21 ≤ 1 - c ^ 2 :=
    ⟨ge_of_tendsto' g.hY fun i => Y₁₁_nonneg (e.S i),
      e.jensen g.hY hT3,
      le_of_tendsto_of_tendsto' hT3 e.hP fun i => t₃_le_P₀ (e.hq i) (e.nonempty i) (e.hcl i),
      le_of_tendsto_of_tendsto' e.hP h1c fun i =>
        P₀_le_one_sub_sq (e.hq i) (e.hcl i) (e.nonempty i)⟩
  have hY6 : m 25 ≤ m 9 - c ^ 2 * m 7 :=
    le_of_tendsto_of_tendsto' g.hY (e.h₆.sub ((sq_ratio_tendsto e).mul e.h₁)) fun i =>
      Y₁₁_le_moment_three (e.hq i) (e.hcl i) (e.nonempty i)
  have ht3_sq : m 22 ^ 2 ≤ m 8 * m 1 ^ 2 :=
    le_of_tendsto_of_tendsto' (hT3.pow 2) (e.h₂.mul (e.hH.pow 2)) fun i =>
      t₃_sq_le (e.hq i) (e.hcl i) (e.nonempty i)
  have hZ0 : m 10 ^ 2 ≤ m 1 * m 25 ∧ |m 10| ≤ m 9 :=
    ⟨le_of_tendsto_of_tendsto' (g.hZ₀.pow 2) (e.hH.mul g.hY) fun i =>
        traceDG_sq_le_Y₁₁ (e.hq i) (e.hcl i) (e.nonempty i),
      le_of_tendsto_of_tendsto' g.hZ₀.abs e.h₆ fun i =>
        abs_traceDG_le_moment_three (e.hq i) (e.hcl i) (e.nonempty i)⟩
  have hC02 : |m 4 - c ^ 3 - 2 * c * m 1| ≤ 1 - c ^ 2 := by
    have h := g.hC 0 2 (Or.inl ⟨rfl, rfl⟩)
    simp only [gramC, g.one, mul_one, of_apply, cons_val', cons_val_zero, cons_val_two,
      head_cons, tail_cons, empty_val', cons_val_fin_one] at h
    exact le_of_tendsto_of_tendsto' h.abs h1c fun i =>
      abs_gramCStar_02_le (e.hq i) (e.hcl i) (e.nonempty i)
  have hC12 : |m 12 - c ^ 2 * m 1 - c ^ 2 * m 7 - c * m 10| ≤ 1 - c ^ 2 := by
    have h := g.hC 1 2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    simp only [gramC, of_apply, cons_val', cons_val_one, cons_val_two,
      head_cons, tail_cons, empty_val', cons_val_fin_one] at h
    exact le_of_tendsto_of_tendsto' h.abs h1c fun i =>
      abs_gramCStar_12_le (e.hq i) (e.hcl i) (e.nonempty i)
  have hD22_lim : Tendsto (fun i => gramDStar univ (extBias (e.S i)) (extProjW (e.S i))
      (condA (e.S i)) (FinalConcreteBoxes.condV (e.S i)) 2 2) e.l (𝓝 (m 27)) := by
    simpa [gramD] using g.hD 2 2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hD12_lim : Tendsto (fun i => gramDStar univ (extBias (e.S i)) (extProjW (e.S i))
      (condA (e.S i)) (FinalConcreteBoxes.condV (e.S i)) 1 2) e.l (𝓝 (m 26)) := by
    simpa [gramD] using g.hD 1 2 (Or.inl ⟨rfl, rfl⟩)
  have hD13_lim : Tendsto (fun i => gramDStar univ (extBias (e.S i)) (extProjW (e.S i))
      (condA (e.S i)) (FinalConcreteBoxes.condV (e.S i)) 1 3) e.l (𝓝 (m 36)) := by
    simpa [gramD] using g.hD 1 3 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hD23_lim : Tendsto (fun i => gramDStar univ (extBias (e.S i)) (extProjW (e.S i))
      (condA (e.S i)) (FinalConcreteBoxes.condV (e.S i)) 2 3) e.l (𝓝 (m 37)) := by
    simpa [gramD] using g.hD 2 3 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  have h27 : 0 ≤ m 27 ∧ m 27 ≤ 1 - c ^ 2 :=
    ⟨ge_of_tendsto' hD22_lim fun i => (gramDStar_22_mem (e.hq i) (e.hcl i) (e.nonempty i)).1,
      le_of_tendsto_of_tendsto' hD22_lim h1c fun i =>
        (gramDStar_22_mem (e.hq i) (e.hcl i) (e.nonempty i)).2⟩
  have hDfree : m 26 ^ 2 ≤ m 25 * m 27 ∧ m 36 ^ 2 ≤ m 25 * m 55 ∧ |m 36| ≤ m 9 ∧
      m 37 ^ 2 ≤ m 27 * m 55 :=
    ⟨le_of_tendsto_of_tendsto' (hD12_lim.pow 2) (g.hY.mul hD22_lim) fun i => gramDStar_12_sq_le,
      le_of_tendsto_of_tendsto' (hD13_lim.pow 2) (g.hY.mul e.h₈) fun i =>
        gramDStar_13_sq_le (e.nonempty i),
      le_of_tendsto_of_tendsto' hD13_lim.abs e.h₆ fun i =>
        abs_gramDStar_13_le (e.hq i) (e.hcl i) (e.nonempty i),
      le_of_tendsto_of_tendsto' (hD23_lim.pow 2) (hD22_lim.mul e.h₈) fun i =>
        gramDStar_23_sq_le (e.nonempty i)⟩
  exact ⟨hb2, hb3, hchain, ⟨hY6, ht3_sq⟩, hZ0, hC02, hC12, h27, hDfree⟩

end RoundingAnalysis

/-! ## Section 3: Unconditional compactness & subsequential trace extraction -/

section CompactExtraction

/-- All twenty-seven finite-field exterior and Gram traces packed into a single `Fin 27 → ℝ`
vector for simultaneous compactness extraction. -/
def rawTraceVec {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) (δ : ℝ) : Fin 27 → ℝ := fun k =>
  match k.val with
  | 0 => quartetMeanSq S
  | 1 => moment S 2
  | 2 => moment S 3
  | 3 => moment S 4
  | 4 => BB S
  | 5 => BD S
  | 6 => P₀ S
  | 7 => cross S δ (cliqueCorrH K S)
  | 8 => cross S δ (fun z u => cliqueBias K S z * cliqueBias K S u)
  | 9 => cubeTrace S
  | 10 => traceBG S
  | 11 => t₃ S
  | 12 => traceDG S
  | 13 => Y₁₁ S
  | 14 => gramCStar univ (extBias S) (extProjW S) (condA S) (FinalConcreteBoxes.condV S) 0 2
  | 15 => gramCStar univ (extBias S) (extProjW S) (condA S) (FinalConcreteBoxes.condV S) 1 2
  | 16 => gramCStar univ (extBias S) (extProjW S) (condA S) (FinalConcreteBoxes.condV S) 2 2
  | 17 => gramDStar univ (extBias S) (extProjW S) (condA S) (FinalConcreteBoxes.condV S) 1 2
  | 18 => gramDStar univ (extBias S) (extProjW S) (condA S) (FinalConcreteBoxes.condV S) 1 3
  | 19 => gramDStar univ (extBias S) (extProjW S) (condA S) (FinalConcreteBoxes.condV S) 2 2
  | 20 => gramDStar univ (extBias S) (extProjW S) (condA S) (FinalConcreteBoxes.condV S) 2 3
  | 21 => sampleLMat S 0 0
  | 22 => sampleLMat S 0 1
  | 23 => sampleLMat S 1 1
  | 24 => sampleMMat S 0 0
  | 25 => sampleMMat S 0 1
  | 26 => sampleMMat S 1 1
  | _ => 0

/-- Map a `Fin 27 → ℝ` vector of trace limits at ratio `c` to its canonical `Fin 64 → ℝ` moment
vector (`m 0 = 1`, all twenty-seven `traceSlots` uniquely solved linearly, and `0` elsewhere). -/
def momentOfRawTraces (c : ℝ) (v : Fin 27 → ℝ) : Fin 64 → ℝ :=
  let h4 := v 1
  let h6 := v 2
  let m1 := v 5
  let z := v 10
  let z0 := v 12
  let t0 := v 8 + c * h6
  fun i => match i.val with
    | 0 => 1
    | 1 => h4
    | 2 => v 9
    | 3 => z
    | 4 => v 14 + c ^ 3 + 2 * c * h4
    | 7 => m1
    | 8 => v 4
    | 9 => h6
    | 10 => z0
    | 11 => t0
    | 12 => v 15 + c ^ 2 * h4 + c ^ 2 * m1 + c * z0
    | 13 => v 16 + c ^ 4 + 2 * c ^ 2 * h4 + c ^ 2 * m1 + 2 * c * t0 - c ^ 2 * h6
    | 21 => v 6
    | 22 => v 11
    | 25 => v 13
    | 26 => v 17
    | 27 => v 19
    | 28 => v 24
    | 30 => v 25
    | 34 => v 21
    | 36 => v 18
    | 37 => v 20
    | 38 => v 26
    | 46 => v 22
    | 48 => v 23
    | 55 => v 3
    | 56 => v 0 - 2 * h4 - c ^ 2
    | 57 => (v 7 + 3 * (c * h4 + z) + c * h6) / 4
    | _ => 0

theorem momentOfRawTraces_noncore (c : ℝ) (v : Fin 27 → ℝ) (i : Fin 64)
    (hi : i.val ∉ coreSlots) : momentOfRawTraces c v i = 0 := by
  fin_cases i <;> first | exact absurd (by decide) hi | rfl

/-- Any filter of finite-field cliques with `n⁻¹ → 0`, `n / √p → c > 0`, and eventually bounded
`quartetMeanSq` has all twenty-seven coordinates of `rawTraceVec` eventually uniformly bounded. -/
theorem rawTraceVec_eventually_bounded {ι : Type*} {l : Filter ι}
    {K : ι → Type*} [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    (S : ∀ i, Finset (Option (K i))) (δ : ι → ℝ) {c M : ℝ} (hc : 0 < c)
    (hq : ∀ i, Fintype.card (K i) % 4 = 1)
    (hn : ∀ i, 2 ≤ (S i).card)
    (hcl : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, x ≠ y → projConfR (K i) x y = 1)
    (hx : Tendsto (fun i => ((S i).card : ℝ)⁻¹) l (𝓝 0))
    (hr : Tendsto (fun i => ((S i).card : ℝ) / Real.sqrt (Fintype.card (K i))) l (𝓝 c))
    (hqm : ∀ᶠ i in l, quartetMeanSq (S i) ≤ M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in l, ∀ k : Fin 27, |rawTraceVec (S i) (δ i) k| ≤ B := by
  set M₀ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right M 0
  set r₀ := c / 2
  have hr₀ : 0 < r₀ := half_pos hc
  set B : ℝ := max (M₀ + 6 / r₀ ^ 2 + 6) (max (1 / r₀ ^ 2) (1 / r₀ + 1)) + 1
  have hB0 : 0 ≤ B := by positivity
  have hB1 : 1 ≤ B := by
    have : 0 ≤ max (M₀ + 6 / r₀ ^ 2 + 6) (max (1 / r₀ ^ 2) (1 / r₀ + 1)) :=
      le_trans (by positivity) (le_max_left _ _)
    linarith
  have hBM : M₀ ≤ B := by
    have h6 : 0 ≤ 6 / r₀ ^ 2 := by positivity
    linarith [le_max_left (M₀ + 6 / r₀ ^ 2 + 6) (max (1 / r₀ ^ 2) (1 / r₀ + 1))]
  have hBr2 : 1 / r₀ ^ 2 ≤ B := by
    linarith [le_max_right (M₀ + 6 / r₀ ^ 2 + 6) (max (1 / r₀ ^ 2) (1 / r₀ + 1)),
      le_max_left (1 / r₀ ^ 2) (1 / r₀ + 1)]
  have hBr1 : 1 / r₀ + 1 ≤ B := by
    linarith [le_max_right (M₀ + 6 / r₀ ^ 2 + 6) (max (1 / r₀ ^ 2) (1 / r₀ + 1)),
      le_max_right (1 / r₀ ^ 2) (1 / r₀ + 1)]
  have hBq : M₀ + 6 / r₀ ^ 2 + 6 ≤ B := by
    linarith [le_max_left (M₀ + 6 / r₀ ^ 2 + 6) (max (1 / r₀ ^ 2) (1 / r₀ + 1))]
  have hev_r : ∀ᶠ i in l, r₀ ≤ ((S i).card : ℝ) / Real.sqrt (Fintype.card (K i)) :=
    (tendsto_order.1 hr).1 r₀ (half_lt_self hc) |>.mono fun _ h => h.le
  have hev_n : ∀ᶠ i in l, 3 ≤ (S i).card := by
    filter_upwards [hx.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))] with i hi
    have hpos : (0 : ℝ) < (S i).card := by exact_mod_cast (lt_of_lt_of_le (by decide) (hn i))
    have h3 : (3 : ℝ) < (S i).card := by
      rw [inv_lt_comm₀ hpos (by norm_num)] at hi; linarith
    exact_mod_cast h3.le
  have hev_cent : ∀ᶠ i in l,
      ((Fintype.card (K i) : ℝ) + 1) / ((S i).card : ℝ) ^ 3 ≤ 1 := by
    have hinv_r : Tendsto (fun i => Real.sqrt (Fintype.card (K i)) / ((S i).card : ℝ))
        l (𝓝 c⁻¹) := (hr.inv₀ hc.ne').congr fun _ => inv_div _ _
    have hcent : Tendsto (fun i => ((Fintype.card (K i) : ℝ) + 1) / ((S i).card : ℝ) ^ 3)
        l (𝓝 0) := by
      have h := (hx.mul (hinv_r.pow 2)).add (hx.pow 3)
      rw [zero_mul, zero_add, zero_pow three_ne_zero] at h
      refine h.congr fun i => ?_
      have hpos : (0 : ℝ) < (S i).card := by exact_mod_cast (lt_of_lt_of_le (by decide) (hn i))
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      field_simp
    exact ((tendsto_order.1 hcent).2 1 zero_lt_one).mono fun _ h => h.le
  refine ⟨B, hB0, ?_⟩
  filter_upwards [hqm, hev_r, hev_n, hev_cent] with i hiM hir hin hicent k
  have hs : (S i).Nonempty := card_pos.mp (by omega)
  have hqi := hq i
  have hci := hcl i
  set r := ((S i).card : ℝ) / Real.sqrt (Fintype.card (K i))
  have hrpos : 0 < r := lt_of_lt_of_le hr₀ hir
  have hinv1 : 1 / r ≤ 1 / r₀ := one_div_le_one_div_of_le hr₀ hir
  have hinv2 : 1 / r ^ 2 ≤ 1 / r₀ ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos hr₀) (pow_le_pow_left₀ hr₀.le hir 2)
  have hr2eq : ((S i).card : ℝ) ^ 2 / (Fintype.card (K i) : ℝ) = r ^ 2 := by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have h1c : 1 - cliqueCp (S i) ^ 2 ≤ 1 := sub_le_self _ (sq_nonneg _)
  have hH1 : moment (S i) 1 ≤ 1 := moment_le_one hqi hci hs 1 (by decide)
  have hH2 : moment (S i) 2 ≤ 1 := moment_le_one hqi hci hs 2 (by decide)
  have hH3 : moment (S i) 3 ≤ 1 := moment_le_one hqi hci hs 3 (by decide)
  have hH4 : moment (S i) 4 ≤ 1 := moment_le_one hqi hci hs 4 (by decide)
  have hBB : BB (S i) ≤ 1 / r₀ ^ 2 :=
    (BB_le_div hqi hs).trans ((div_le_div_of_nonneg_right hH2 (sq_nonneg _)).trans hinv2)
  have hBD : BD (S i) ≤ 1 / r₀ ^ 2 :=
    (BD_le_div_sq hqi hci hs).trans ((div_le_div_of_nonneg_right hH2 (sq_nonneg _)).trans hinv2)
  have h1rB : 1 / r₀ ≤ B := by linarith
  fin_cases k <;> simp only [rawTraceVec]
  · rw [abs_of_nonneg (quartetMeanSq_nonneg _)]; exact hiM.trans ((le_max_left _ _).trans hBM)
  · rw [abs_of_nonneg (moment_nonneg hqi 2)]; exact hH2.trans hB1
  · rw [abs_of_nonneg (moment_nonneg hqi 3)]; exact hH3.trans hB1
  · rw [abs_of_nonneg (moment_nonneg hqi 4)]; exact hH4.trans hB1
  · rw [abs_of_nonneg (BB_nonneg _)]; exact hBB.trans hBr2
  · rw [abs_of_nonneg (BD_nonneg hqi)]; exact hBD.trans hBr2
  · rw [abs_of_nonneg (P₀_nonneg _)]
    exact ((P₀_le_one_sub_sq hqi hci hs).trans h1c).trans hB1
  · have hqnn : 0 ≤ quartetMeanSq (S i) + 6 / (((S i).card : ℝ) ^ 2 / Fintype.card (K i)) + 6 := by
      have := quartetMeanSq_nonneg (S i); positivity
    have hqle : quartetMeanSq (S i) + 6 / (((S i).card : ℝ) ^ 2 / Fintype.card (K i)) + 6 ≤
        M₀ + 6 / r₀ ^ 2 + 6 := by
      rw [hr2eq]
      have : 6 / r ^ 2 ≤ 6 / r₀ ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hr₀)
          (pow_le_pow_left₀ hr₀.le hir 2)
      linarith [le_max_left M 0]
    have hsq := (cross_corrH_sq_le_quartet hqi hin hci (δ i)).trans
      (mul_le_of_le_one_right hqnn hH2)
    have hsqB : cross (S i) (δ i) (cliqueCorrH (K i) (S i)) ^ 2 ≤ B ^ 2 :=
      hsq.trans (hqle.trans (hBq.trans (by nlinarith)))
    exact abs_le_of_sq_le_sq hsqB hB0
  · refine (abs_cross_bias_le hqi hs hci (δ i)).trans ?_
    have h1 : moment (S i) 2 / r ≤ 1 / r₀ :=
      (div_le_div_of_nonneg_right hH2 hrpos.le).trans hinv1
    have h2 : Real.sqrt (((Fintype.card (K i) : ℝ) + 1) / ((S i).card : ℝ) ^ 3) ≤ 1 :=
      Real.sqrt_le_one.mpr hicent
    change moment (S i) 2 / r + Real.sqrt (((Fintype.card (K i) : ℝ) + 1) / ((S i).card : ℝ) ^ 3) ≤
      B
    linarith only [h1, h2, hBr1]
  · rw [abs_of_nonneg (cubeTrace_nonneg hqi)]
    exact ((cubeTrace_le hqi hs).trans
      ((div_le_div_of_nonneg_right hH1 (sq_nonneg _)).trans hinv2)).trans hBr2
  · exact (abs_traceBG_le hqi hci hs).trans
      (((div_le_div_of_nonneg_right hH1 hrpos.le).trans hinv1).trans h1rB)
  · rw [abs_of_nonneg (t₃_nonneg _)]
    exact (((t₃_le_P₀ hqi hs hci).trans (P₀_le_one_sub_sq hqi hci hs)).trans h1c).trans hB1
  · exact (abs_traceDG_le_moment_three hqi hci hs).trans (hH3.trans hB1)
  · rw [abs_of_nonneg (Y₁₁_nonneg _)]
    exact (Y₁₁_le_moment_three' hqi hci hs).trans (hH3.trans hB1)
  · exact ((abs_gramCStar_02_le hqi hci hs).trans h1c).trans hB1
  · exact ((abs_gramCStar_12_le hqi hci hs).trans h1c).trans hB1
  · have h22 := gramCStar_22_mem hqi hci hs
    rw [abs_of_nonneg h22.1]; exact (h22.2.trans h1c).trans hB1
  · exact ((abs_gramDStar_12_le hqi hci hs).trans h1c).trans hB1
  · exact (abs_gramDStar_13_le hqi hci hs).trans (hH3.trans hB1)
  · have h22 := gramDStar_22_mem hqi hci hs
    rw [abs_of_nonneg h22.1]; exact (h22.2.trans h1c).trans hB1
  · exact ((abs_gramDStar_23_le hqi hci hs).trans h1c).trans hB1
  · rw [abs_of_nonneg ((sampleLMat_posSemidef _).diag_nonneg (i := 0))]
    exact ((sampleLMat_00_le hqi hci hs).trans hBB).trans hBr2
  · have hsq : sampleLMat (S i) 0 1 ^ 2 ≤ (1 / r₀ ^ 2) ^ 2 := by
      refine (sampleLMat_01_sq_le hqi hci hs).trans ?_
      have hdiv : (moment (S i) 2 / r) ^ 2 ≤ 1 / r₀ ^ 2 := by
        rw [div_pow]
        exact (div_le_div_of_nonneg_right
          (by nlinarith [moment_nonneg (S := S i) hqi 2, hH2]) (sq_nonneg _)).trans hinv2
      rw [sq (1 / r₀ ^ 2)]
      exact mul_le_mul hBB hdiv (sq_nonneg _) (by positivity)
    exact (abs_le_of_sq_le_sq hsq (by positivity)).trans hBr2
  · rw [abs_of_nonneg ((sampleLMat_posSemidef _).diag_nonneg (i := 1))]
    refine (sampleLMat_11_le hqi hci hs).trans ?_
    rw [div_pow]
    exact ((div_le_div_of_nonneg_right
      (by nlinarith [moment_nonneg (S := S i) hqi 2, hH2]) (sq_nonneg _)).trans hinv2).trans hBr2
  · rw [abs_of_nonneg ((sampleMMat_posSemidef _).diag_nonneg (i := 0))]
    exact ((sampleMMat_00_le hqi hci hs).trans
      (mul_le_of_le_one_left (BB_nonneg _) h1c)).trans (hBB.trans hBr2)
  · have hsq : sampleMMat (S i) 0 1 ^ 2 ≤ (1 / r₀ ^ 2) ^ 2 := by
      refine (sampleMMat_01_sq_le hqi hci hs).trans ?_
      have h1c0 : 0 ≤ 1 - cliqueCp (S i) ^ 2 := by
        rw [← moment_one hqi hs hci]; exact moment_nonneg hqi 1
      have h1csq : (1 - cliqueCp (S i) ^ 2) ^ 2 ≤ 1 := by nlinarith
      have hdiv : (moment (S i) 2 / r) ^ 2 ≤ 1 / r₀ ^ 2 := by
        rw [div_pow]
        exact (div_le_div_of_nonneg_right
          (by nlinarith [moment_nonneg (S := S i) hqi 2, hH2]) (sq_nonneg _)).trans hinv2
      refine (mul_le_of_le_one_left (mul_nonneg (BB_nonneg _) (sq_nonneg _)) h1csq).trans ?_
      rw [sq (1 / r₀ ^ 2)]
      exact mul_le_mul hBB hdiv (sq_nonneg _) (by positivity)
    exact (abs_le_of_sq_le_sq hsq (by positivity)).trans hBr2
  · rw [abs_of_nonneg ((sampleMMat_posSemidef _).diag_nonneg (i := 1))]
    refine (sampleMMat_11_le hqi hci hs).trans ?_
    refine (mul_le_of_le_one_left (sq_nonneg _) h1c).trans ?_
    rw [div_pow]
    exact ((div_le_div_of_nonneg_right
      (by nlinarith [moment_nonneg (S := S i) hqi 2, hH2]) (sq_nonneg _)).trans hinv2).trans hBr2

/-- The canonical small-bias cutoff `δ(S) = (|S|⁻¹)^{1/4}`: `δ → 0` while `(|S| δ²)⁻¹ → 0`. -/
def canonCutoff {α : Type*} (S : Finset α) : ℝ := Real.sqrt (Real.sqrt ((S.card : ℝ)⁻¹))

/-- The canonical cutoff `δ(S) = (|S|⁻¹)^{1/4}` meets all three cutoff hypotheses of
`ExteriorTraceLimits`. -/
theorem canonCutoff_props {ι : Type*} {l : Filter ι} {α : ι → Type*}
    (S : ∀ i, Finset (α i)) (hn : ∀ i, 2 ≤ (S i).card)
    (hx : Tendsto (fun i => ((S i).card : ℝ)⁻¹) l (𝓝 0)) :
    (∀ i, 0 < canonCutoff (S i)) ∧
    Tendsto (fun i => canonCutoff (S i)) l (𝓝 0) ∧
    Tendsto (fun i => (((S i).card : ℝ) * canonCutoff (S i) ^ 2)⁻¹) l (𝓝 0) := by
  have hpos (i : ι) : (0 : ℝ) < (S i).card := by
    exact_mod_cast (lt_of_lt_of_le (by decide) (hn i))
  refine ⟨fun i => Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (inv_pos.mpr (hpos i))), ?_, ?_⟩
  · simpa only [canonCutoff, Real.sqrt_zero] using hx.sqrt.sqrt
  · have hsqrt : Tendsto (fun i => Real.sqrt ((S i).card : ℝ)⁻¹) l (𝓝 0) := by
      simpa only [Real.sqrt_zero] using hx.sqrt
    refine hsqrt.congr fun i => ?_
    have hhi := hpos i
    have hsq : canonCutoff (S i) ^ 2 = Real.sqrt ((S i).card : ℝ)⁻¹ :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    rw [hsq, Real.sqrt_inv, mul_inv, inv_inv]
    have hsp : 0 < Real.sqrt ((S i).card : ℝ) := Real.sqrt_pos.mpr hhi
    field_simp
    rw [Real.sq_sqrt hhi.le]

/-- Build `ExteriorTraceLimits` directly from coordinatewise convergence of `rawTraceVec`
to `v : Fin 27 → ℝ` (at `m = momentOfRawTraces a.q.c v`). -/
def exteriorTraceLimitsOfRawTraceVec (a : Replay) {ι : Type} {l : Filter ι} [l.NeBot]
    {K : ι → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    (S : ∀ i, Finset (Option (K i))) (δ : ι → ℝ)
    (hq : ∀ i, Fintype.card (K i) % 4 = 1)
    (hn : ∀ i, 2 ≤ (S i).card)
    (hcl : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, x ≠ y → projConfR (K i) x y = 1)
    (hx : Tendsto (fun i => ((S i).card : ℝ)⁻¹) l (𝓝 0))
    (hr : Tendsto (fun i => ((S i).card : ℝ) / Real.sqrt (Fintype.card (K i))) l (𝓝 (a.q.c : ℝ)))
    (hd : Tendsto δ l (𝓝 0)) (hdp : ∀ i, 0 < δ i)
    (hcut : Tendsto (fun i => (((S i).card : ℝ) * δ i ^ 2)⁻¹) l (𝓝 0))
    {v : Fin 27 → ℝ}
    (hv : Tendsto (fun i => rawTraceVec (S i) (δ i)) l (𝓝 v)) :
    ExteriorTraceLimits a (momentOfRawTraces (a.q.c : ℝ) v) where
  ι := ι
  l := l
  K := K
  S := S
  δ := δ
  hq := hq
  hn := hn
  hcl := hcl
  hx := hx
  hr := hr
  hm := by
    have h0 : Tendsto (fun i => rawTraceVec (S i) (δ i) 0) l (𝓝 (v 0)) := tendsto_pi_nhds.mp hv 0
    have heq : momentOfRawTraces (a.q.c : ℝ) v 56 + 2 * momentOfRawTraces (a.q.c : ℝ) v 1 +
        (a.q.c : ℝ) ^ 2 = v 0 := by simp [momentOfRawTraces]; ring
    rw [heq]; exact h0
  hd := hd
  hdp := hdp
  hcut := hcut
  hH := tendsto_pi_nhds.mp hv 1
  h₆ := tendsto_pi_nhds.mp hv 2
  h₈ := tendsto_pi_nhds.mp hv 3
  h₂ := tendsto_pi_nhds.mp hv 4
  h₁ := tendsto_pi_nhds.mp hv 5
  hP := tendsto_pi_nhds.mp hv 6
  hac := by
    have h7 : Tendsto (fun i => rawTraceVec (S i) (δ i) 7) l (𝓝 (v 7)) := tendsto_pi_nhds.mp hv 7
    have heq : 4 * momentOfRawTraces (a.q.c : ℝ) v 57 -
        3 * ((a.q.c : ℝ) * momentOfRawTraces (a.q.c : ℝ) v 1 +
          momentOfRawTraces (a.q.c : ℝ) v 3) -
        (a.q.c : ℝ) * momentOfRawTraces (a.q.c : ℝ) v 9 = v 7 := by
      simp [momentOfRawTraces]; ring
    rw [heq]; exact h7
  hae := by
    have h8 : Tendsto (fun i => rawTraceVec (S i) (δ i) 8) l (𝓝 (v 8)) := tendsto_pi_nhds.mp hv 8
    have heq : momentOfRawTraces (a.q.c : ℝ) v 11 -
        (a.q.c : ℝ) * momentOfRawTraces (a.q.c : ℝ) v 9 = v 8 := by simp [momentOfRawTraces]
    rw [heq]; exact h8

/-- Assemble `hBT`, `TighterGramLimits`, `hBG`, and `hT3` for
`exteriorTraceLimitsOfRawTraceVec`. -/
theorem tighterTraces_of_rawTraceVec_tendsto (a : Replay) {ι : Type} {l : Filter ι} [l.NeBot]
    {K : ι → Type} [instF : ∀ i, Field (K i)] [instFT : ∀ i, Fintype (K i)]
    [instDE : ∀ i, DecidableEq (K i)]
    (S : ∀ i, Finset (Option (K i))) (δ : ι → ℝ)
    (hq : ∀ i, Fintype.card (K i) % 4 = 1)
    (hn : ∀ i, 2 ≤ (S i).card)
    (hcl : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, x ≠ y → projConfR (K i) x y = 1)
    (hx : Tendsto (fun i => ((S i).card : ℝ)⁻¹) l (𝓝 0))
    (hr : Tendsto (fun i => ((S i).card : ℝ) / Real.sqrt (Fintype.card (K i))) l (𝓝 (a.q.c : ℝ)))
    (hd : Tendsto δ l (𝓝 0)) (hdp : ∀ i, 0 < δ i)
    (hcut : Tendsto (fun i => (((S i).card : ℝ) * δ i ^ 2)⁻¹) l (𝓝 0))
    {v : Fin 27 → ℝ}
    (hv : Tendsto (fun i => rawTraceVec (S i) (δ i)) l (𝓝 v)) :
    let m := momentOfRawTraces (a.q.c : ℝ) v
    let e := exteriorTraceLimitsOfRawTraceVec a S δ hq hn hcl hx hr hd hdp hcut hv
    Tendsto (fun i => cubeTrace (e.S i)) e.l (𝓝 (m 2)) ∧
      TighterGramLimits a m e ∧
      Tendsto (fun i => traceBG (e.S i)) e.l (𝓝 (m 3)) ∧
      Tendsto (fun i => t₃ (e.S i)) e.l (𝓝 (m 22)) := by
  dsimp only
  have hc (k : Fin 27) : Tendsto (fun i => rawTraceVec (S i) (δ i) k) l (𝓝 (v k)) :=
    tendsto_pi_nhds.mp hv k
  let m := momentOfRawTraces (a.q.c : ℝ) v
  let e := exteriorTraceLimitsOfRawTraceVec a S δ hq hn hcl hx hr hd hdp hcut hv
  have hg : TighterGramLimits a m e :=
    { one := rfl
      hZ₀ := hc 12
      hC := fun j k hjk => by
        rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have heq : gramC (a.q.c : ℝ) (m 0) (m 1) (m 4) (m 7) (m 9) (m 10) (m 11) (m 12) (m 13)
              0 2 = v 14 := by simp [gramC, m, momentOfRawTraces]; ring
          rw [heq]; exact hc 14
        · have heq : gramC (a.q.c : ℝ) (m 0) (m 1) (m 4) (m 7) (m 9) (m 10) (m 11) (m 12) (m 13)
              1 2 = v 15 := by simp [gramC, m, momentOfRawTraces]; ring
          rw [heq]; exact hc 15
        · have heq : gramC (a.q.c : ℝ) (m 0) (m 1) (m 4) (m 7) (m 9) (m 10) (m 11) (m 12) (m 13)
              2 2 = v 16 := by simp [gramC, m, momentOfRawTraces]; ring
          rw [heq]; exact hc 16
      hD := fun j k hjk => by
        rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hc 17
        · exact hc 18
        · exact hc 19
        · exact hc 20
      hY := hc 13
      hL := by
        refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k => ?_
        fin_cases j <;> fin_cases k
        · exact hc 21
        · exact hc 22
        · exact (hc 22).congr fun i => (@sampleLMat_symm (K i) (instF i) (instFT i) (instDE i)
            (S i)).symm
        · exact hc 23
      hM := by
        refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k => ?_
        fin_cases j <;> fin_cases k
        · exact hc 24
        · exact hc 25
        · exact (hc 25).congr fun i => (@sampleMMat_symm (K i) (instF i) (instFT i) (instDE i)
            (S i)).symm
        · exact hc 26 }
  exact ⟨hc 9, hg, hc 10, hc 11⟩

/-- **Unconditional ultrafilter compactness for any bounded finite-field clique family:**
passing to `U = Ultrafilter.of l` with `δ = canonCutoff` yields a canonical limit vector `m`
satisfying `ExteriorTraceLimits`, `hBT`, `TighterGramLimits`, `hBG`, and `hT3`. -/
theorem exists_ultrafilter_tighterTraces (a : Replay) {ι : Type} {l : Filter ι} [l.NeBot]
    {K : ι → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    (S : ∀ i, Finset (Option (K i))) {M : ℝ} (hc : 0 < (a.q.c : ℝ))
    (hq : ∀ i, Fintype.card (K i) % 4 = 1)
    (hn : ∀ i, 2 ≤ (S i).card)
    (hcl : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, x ≠ y → projConfR (K i) x y = 1)
    (hx : Tendsto (fun i => ((S i).card : ℝ)⁻¹) l (𝓝 0))
    (hr : Tendsto (fun i => ((S i).card : ℝ) / Real.sqrt (Fintype.card (K i))) l (𝓝 (a.q.c : ℝ)))
    (hqm : ∀ᶠ i in l, quartetMeanSq (S i) ≤ M) :
    ∃ (v : Fin 27 → ℝ),
      let m := momentOfRawTraces (a.q.c : ℝ) v
      Nonempty (Σ' e : ExteriorTraceLimits a m,
        Tendsto (fun i => cubeTrace (e.S i)) e.l (𝓝 (m 2)) ∧
        TighterGramLimits a m e ∧
        Tendsto (fun i => traceBG (e.S i)) e.l (𝓝 (m 3)) ∧
        Tendsto (fun i => t₃ (e.S i)) e.l (𝓝 (m 22))) := by
  let δ : ι → ℝ := fun i => canonCutoff (S i)
  obtain ⟨hdp, hd, hcut⟩ := canonCutoff_props S hn hx
  obtain ⟨B, _, hB⟩ := rawTraceVec_eventually_bounded S δ hc hq hn hcl hx hr hqm
  let U : Ultrafilter ι := Ultrafilter.of l
  have hle : (U : Filter ι) ≤ l := Ultrafilter.of_le l
  have hex : ∀ k : Fin 27, ∃ x : ℝ,
      Tendsto (fun i => rawTraceVec (S i) (δ i) k) (U : Filter ι) (𝓝 x) := fun k =>
    ultrafilter_exists_limit U _ (Filter.Eventually.mono (hle hB) fun i hi => hi k)
  choose v hv using hex
  have hv_all : Tendsto (fun i => rawTraceVec (S i) (δ i)) (U : Filter ι) (𝓝 v) :=
    tendsto_pi_nhds.mpr hv
  let e := exteriorTraceLimitsOfRawTraceVec a S δ hq hn hcl (hx.mono_left hle)
    (hr.mono_left hle) (hd.mono_left hle) hdp (hcut.mono_left hle) hv_all
  have ht := tighterTraces_of_rawTraceVec_tendsto a S δ hq hn hcl (hx.mono_left hle)
    (hr.mono_left hle) (hd.mono_left hle) hdp (hcut.mono_left hle) hv_all
  exact ⟨v, ⟨⟨e, ht⟩⟩⟩

/-! ### Exact one-face second moment & sequential compactness from `LimitingCliqueLaw` -/

/-- For any finite set `S` with `5 ≤ |S|` and any test `g : ℝ → ℝ`, integrating `g` against the
empirical one-face measure equals the uniform average of `g ∘ quartetV` over ordered distinct
quadruples of `S`. -/
theorem integral_oneFaceMeasure_eq_expect_quadruples
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {S : Finset (Option K)} (hn : 5 ≤ S.card) (g : ℝ → ℝ) :
    ∫ x, g x ∂oneFaceMeasure K S =
      𝔼 q ∈ Quartet.orderedQuadruples S, g (Quartet.quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  let tail : (Option K × Option K × Option K × Option K) → Finset (Option K) :=
    fun q => S \ {q.1, q.2.1, q.2.2.1, q.2.2.2}
  let pack5 : (Option K × Option K × Option K × Option K) × Option K → Fin 5 → Option K :=
    fun z => ![z.2, z.1.1, z.1.2.1, z.1.2.2.1, z.1.2.2.2]
  have hpack_mem (q : Option K × Option K × Option K × Option K) (x : Option K) :
      pack5 (q, x) ∈ orderedFiveTuples S ↔ q ∈ Quartet.orderedQuadruples S ∧ x ∈ tail q := by
    have hl : List.ofFn (pack5 (q, x)) = [x, q.1, q.2.1, q.2.2.1, q.2.2.2] := by
      simp only [List.ofFn_succ, List.ofFn_zero]; rfl
    rw [mem_orderedFiveTuples, ← List.nodup_ofFn, hl]
    simp [Quartet.orderedQuadruples, tail, Fin.forall_fin_succ, pack5]
    tauto
  have hunpack (u : Fin 5 → Option K) : pack5 ((u 1, u 2, u 3, u 4), u 0) = u := by
    funext i; fin_cases i <;> rfl
  have htail_card (q : Option K × Option K × Option K × Option K)
      (hq : q ∈ Quartet.orderedQuadruples S) : (tail q).card = S.card - 4 := by
    simp only [Quartet.orderedQuadruples, Finset.mem_filter, Finset.mem_product] at hq
    have hsub : ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset (Option K)) ⊆ S := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact hq.1.1
      · exact hq.1.2.1
      · exact hq.1.2.2.1
      · exact hq.1.2.2.2
    dsimp only [tail]
    rw [Finset.card_sdiff_of_subset hsub,
      Finset.card_insert_of_notMem (by simp [hq.2.1, hq.2.2.1, hq.2.2.2.1]),
      Finset.card_insert_of_notMem (by simp [hq.2.2.2.2.1, hq.2.2.2.2.2.1]),
      Finset.card_insert_of_notMem (by simp [hq.2.2.2.2.2.2]), Finset.card_singleton]
  have hsum (F : (Fin 5 → Option K) → ℝ) :
      ∑ u ∈ orderedFiveTuples S, F u =
        ∑ q ∈ Quartet.orderedQuadruples S, ∑ x ∈ tail q, F (pack5 (q, x)) := by
    rw [Finset.sum_sigma']
    symm
    refine Finset.sum_bij' (fun z _ => pack5 (z.1, z.2))
      (fun u _ => ⟨(u 1, u 2, u 3, u 4), u 0⟩) ?_ ?_ (fun _ _ => rfl)
      (fun u _ => hunpack u) (fun _ _ => rfl)
    · exact fun z hz => (hpack_mem z.1 z.2).mpr (Finset.mem_sigma.mp hz)
    · intro u hu; rw [Finset.mem_sigma, ← hpack_mem, hunpack]; exact hu
  have hcard : ((orderedFiveTuples S).card : ℝ) =
      ((Quartet.orderedQuadruples S).card : ℝ) * ((S.card - 4 : ℕ) : ℝ) := by
    have h := hsum (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    rw [h, Finset.sum_congr rfl fun q hq => by rw [htail_card q hq], Finset.sum_const, nsmul_eq_mul]
  have hnum : ∑ u ∈ orderedFiveTuples S, g (fiveFaces K u 0) =
      ((S.card - 4 : ℕ) : ℝ) *
        ∑ q ∈ Quartet.orderedQuadruples S, g (Quartet.quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2) := by
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hval (x : Option K) : fiveFaces K (pack5 (q, x)) 0 =
        Quartet.quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2 := by
      rw [fiveFaces_eq_quartetV]; rfl
    simp_rw [hval, Finset.sum_const, nsmul_eq_mul, htail_card q hq]
  have hsub4 : ((S.card - 4 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [integral_oneFaceMeasure, fiveFaceAvg, hnum, hcard, Finset.expect_eq_sum_div_card]
  field_simp

/-- The empirical one-face second moment equals `quartetMeanSq S` whenever `5 ≤ |S|`. -/
theorem integral_oneFaceMeasure_sq_eq_quartetMeanSq
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {S : Finset (Option K)} (hn : 5 ≤ S.card) :
    ∫ x, x ^ 2 ∂oneFaceMeasure K S = quartetMeanSq S :=
  integral_oneFaceMeasure_eq_expect_quadruples hn (fun x => x ^ 2)

/-- Along any weakly convergent prime clique sequence at density `c > 0`, the exterior fourth
bias moment `moment (seq.S k) 2` converges unconditionally to `c * ((∫ v, v 0 ∂ν) - c)`. -/
theorem tendsto_moment_two_of_weak_limit (seq : PrimeCliqueSeq)
    {ν : ProbabilityMeasure (Fin 5 → ℝ)} {c : ℝ} (hc : 0 < c)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c))
    (hν : Tendsto seq.fiveFaceProb atTop (𝓝 ν)) :
    Tendsto (fun k =>
      have : Fact (seq.p k).Prime := seq.prime k
      moment (seq.S k) 2) atTop (𝓝 (c * ((∫ v, v 0 ∂(ν : Measure (Fin 5 → ℝ))) - c))) := by
  have hνw := (seq.weaklyConvergesTo_iff_tendsto ν).mpr hν
  have hx : Tendsto (fun k => ((seq.S k).card : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp seq.card_real_tendsto
  have hcp : Tendsto (fun k =>
      have : Fact (seq.p k).Prime := seq.prime k
      cliqueCp (seq.S k)) atTop (𝓝 c) := by
    have h := hratio.sub (hx.mul hratio)
    rw [zero_mul, sub_zero] at h
    refine h.congr fun k => ?_
    have : Fact (seq.p k).Prime := seq.prime k
    have hn : (0 : ℝ) < (seq.S k).card := by exact_mod_cast (by have := seq.card_ge_five k; omega)
    simp only [cliqueCp, ZMod.card]
    field_simp
  have hm1 : Tendsto (fun k =>
      have : Fact (seq.p k).Prime := seq.prime k
      moment (seq.S k) 1) atTop (𝓝 (1 - c ^ 2)) :=
    ((hcp.pow 2).const_sub 1).congr fun k => by
      have : Fact (seq.p k).Prime := seq.prime k
      have hq : Fintype.card (ZMod (seq.p k)) % 4 = 1 := by simpa [ZMod.card] using seq.mod_four k
      exact (moment_one hq (card_pos.mp (by have := seq.card_ge_five k; omega))
        (seq.clique k)).symm
  have hcf : Tendsto (fun k => FiniteFieldAnova.collisionFactor ((seq.S k).card : ℝ))
      atTop (𝓝 1) :=
    FiniteFieldAnova.tendsto_collisionFactor
      (fun k => Nat.cast_ne_zero.mpr (by have := seq.card_ge_five k; omega)) hx
  have hρ : Tendsto (fun k =>
      have : Fact (seq.p k).Prime := seq.prime k
      rowShift ((seq.S k).card : ℝ)⁻¹
        (((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ))
        (moment (seq.S k) 1) c) atTop (𝓝 0) := by
    have h := tendsto_rowShift (κ := c) hc.ne' hx hratio hm1
    rwa [rowShift_zero, sub_self] at h
  have hqm : Tendsto (fun k =>
      have : Fact (seq.p k).Prime := seq.prime k
      quartetMean (seq.S k) (Quartet.quartetV (ZMod (seq.p k)))) atTop
      (𝓝 (∫ v, v 0 ∂(ν : Measure (Fin 5 → ℝ)))) := by
    have h1 := limit_tendsto_continuousOn_cube2 seq hνw (continuous_apply 0).continuousOn
    refine h1.congr fun k => ?_
    have : Fact (seq.p k).Prime := seq.prime k
    have hq : Fintype.card (ZMod (seq.p k)) % 4 = 1 := by simpa [ZMod.card] using seq.mod_four k
    rw [seq.integral_fiveFace_coord k (fun x => x) 0]
    exact integral_oneFaceMeasure_id_eq_quartetMean hq (seq.clique k) (seq.card_ge_five k)
  have hlim := hratio.mul ((hcf.mul (hqm.sub_const c)).sub hρ)
  rw [one_mul, sub_zero] at hlim
  refine hlim.congr fun k => ?_
  have : Fact (seq.p k).Prime := seq.prime k
  have hq : Fintype.card (ZMod (seq.p k)) % 4 = 1 := by simpa [ZMod.card] using seq.mod_four k
  have h4 : 4 ≤ (seq.S k).card := by have := seq.card_ge_five k; omega
  have hn : (0 : ℝ) < (seq.S k).card := by exact_mod_cast (by omega : 0 < (seq.S k).card)
  have hp : (0 : ℝ) < (seq.p k : ℝ) := by exact_mod_cast (seq.prime k).out.pos
  have hcm := collision_mul_quartetMean hq (seq.clique k) h4 c
  simp only [ZMod.card] at hcm
  have hmul : (((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) *
      (moment (seq.S k) 2 * (Real.sqrt (seq.p k : ℝ) / ((seq.S k).card : ℝ))) =
      moment (seq.S k) 2 := by
    have hsp : 0 < Real.sqrt (seq.p k : ℝ) := Real.sqrt_pos.mpr hp
    field_simp
  rw [hcm, add_sub_cancel_right, hmul]

/-- Along any weakly convergent prime clique sequence at density `c > 0`, `quartetMeanSq`
converges unconditionally to `(∫ v, (v 0 - c)² ∂ν) + 2 H + c²`. -/
theorem tendsto_quartetMeanSq_of_weak_limit (seq : PrimeCliqueSeq)
    {ν : ProbabilityMeasure (Fin 5 → ℝ)} {c : ℝ}
    (hν : Tendsto seq.fiveFaceProb atTop (𝓝 ν)) :
    let H := c * ((∫ v, v 0 ∂(ν : Measure (Fin 5 → ℝ))) - c)
    Tendsto (fun k =>
      have : Fact (seq.p k).Prime := seq.prime k
      quartetMeanSq (seq.S k)) atTop
      (𝓝 ((∫ v, (v 0 - c) ^ 2 ∂(ν : Measure (Fin 5 → ℝ))) + 2 * H + c ^ 2)) := by
  dsimp only
  have hνw := (seq.weaklyConvergesTo_iff_tendsto ν).mpr hν
  have hsupp := limit_fiveFace_support seq hνw
  have hbd : ∀ᵐ v ∂(ν : Measure (Fin 5 → ℝ)), ‖v 0‖ ≤ 2 :=
    hsupp.mono fun v hv => Real.norm_eq_abs _ ▸ abs_le.mpr (hv 0)
  have hint1 : Integrable (fun v : Fin 5 → ℝ => v 0) (ν : Measure (Fin 5 → ℝ)) :=
    Integrable.of_bound (continuous_apply 0).aestronglyMeasurable 2 hbd
  have hint2 : Integrable (fun v : Fin 5 → ℝ => (v 0 - c) ^ 2) (ν : Measure (Fin 5 → ℝ)) := by
    refine Integrable.of_bound
      (((continuous_apply 0).sub continuous_const).pow 2).aestronglyMeasurable
      ((2 + |c|) ^ 2) (hsupp.mono fun v hv => ?_)
    have h1 : |v 0| ≤ 2 := abs_le.mpr (hv 0)
    have h2 : |v 0 - c| ≤ 2 + |c| := (abs_sub _ _).trans (by linarith only [h1])
    rw [Real.norm_eq_abs, abs_sq, ← sq_abs (v 0 - c)]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have hexp : ∫ v, (v 0) ^ 2 ∂(ν : Measure (Fin 5 → ℝ)) =
      (∫ v, (v 0 - c) ^ 2 ∂(ν : Measure (Fin 5 → ℝ))) +
        2 * (c * ((∫ v, v 0 ∂(ν : Measure (Fin 5 → ℝ))) - c)) + c ^ 2 := by
    have hint3 : Integrable (fun v : Fin 5 → ℝ => 2 * c * v 0 - c ^ 2)
        (ν : Measure (Fin 5 → ℝ)) :=
      (hint1.const_mul (2 * c)).sub (integrable_const _)
    have hpw (v : Fin 5 → ℝ) : (v 0) ^ 2 = (v 0 - c) ^ 2 + (2 * c * v 0 - c ^ 2) := by ring
    simp_rw [hpw]
    rw [integral_add hint2 hint3,
      integral_sub (hint1.const_mul (2 * c)) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
    ring
  rw [← hexp]
  have hsq := limit_tendsto_continuousOn_cube2 seq hνw
    (Continuous.continuousOn (show Continuous fun v : Fin 5 → ℝ => (v 0) ^ 2 by fun_prop))
  refine hsq.congr fun k => ?_
  have : Fact (seq.p k).Prime := seq.prime k
  rw [seq.integral_fiveFace_coord k (fun x => x ^ 2) 0]
  exact integral_oneFaceMeasure_sq_eq_quartetMeanSq (seq.card_ge_five k)

/-- An unconditionally extracted prime clique subsequence along which the five-face laws converge
weakly to `ν` and ALL twenty-seven finite-field exterior and Gram traces converge simultaneously
along `atTop` (no ultrafilter needed) to the canonical moment vector `m`. -/
structure ConvergentPrimeCliqueTraces (a : Replay) (H : ℝ) where
  seq : PrimeCliqueSeq
  ν : ProbabilityMeasure (Fin 5 → ℝ)
  m : Fin 64 → ℝ
  ext : ExteriorTraceLimits a m
  hp_top : Tendsto seq.p atTop atTop
  hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 (a.q.c : ℝ))
  hν : Tendsto seq.fiveFaceProb atTop (𝓝 ν)
  one : m 0 = 1
  atH : m 1 = H
  atDelta : m 56 = ∫ v, (v 0 - (a.q.c : ℝ)) ^ 2 ∂(ν : Measure (Fin 5 → ℝ))
  hBT : Tendsto (fun i => cubeTrace (ext.S i)) ext.l (𝓝 (m 2))
  grams : TighterGramLimits a m ext
  hBG : Tendsto (fun i => traceBG (ext.S i)) ext.l (𝓝 (m 3))
  hT3 : Tendsto (fun i => t₃ (ext.S i)) ext.l (𝓝 (m 22))

/-- **Unconditional sequential compactness from `LimitingCliqueLaw`:**
every `LimitingCliqueLaw (a.q.c : ℝ) H` yields a strictly increasing prime clique subsequence
carrying a complete `ConvergentPrimeCliqueTraces a H` bundle, with zero trace-existence
assumptions. -/
theorem exists_convergentPrimeCliqueTraces (a : Replay) {H : ℝ}
    (hlim : LimitingCliqueLaw (a.q.c : ℝ) H) :
    Nonempty (ConvergentPrimeCliqueTraces a H) := by
  obtain ⟨seq0, ν, hp0, hratio0, hν0, hH0⟩ := hlim.exists_seq
  let K0 : ℕ → Type := fun k => ZMod (seq0.p k)
  let _ : ∀ k, Field (K0 k) := fun k => by have := seq0.prime k; infer_instance
  let _ : ∀ k, Fintype (K0 k) := fun k => by have := seq0.prime k; infer_instance
  let _ : ∀ k, DecidableEq (K0 k) := fun k => by have := seq0.prime k; infer_instance
  let δ0 : ℕ → ℝ := fun k => canonCutoff (seq0.S k)
  have hq0 : ∀ k, Fintype.card (K0 k) % 4 = 1 := fun k => by
    have := seq0.prime k; simpa [K0, ZMod.card] using seq0.mod_four k
  have hn0 : ∀ k, 2 ≤ (seq0.S k).card := fun k => by have := seq0.card_ge_five k; omega
  have hcl0 : ∀ k, ∀ x ∈ seq0.S k, ∀ y ∈ seq0.S k, x ≠ y → projConfR (K0 k) x y = 1 :=
    fun k => by have := seq0.prime k; exact seq0.clique k
  have hx0 : Tendsto (fun k => ((seq0.S k).card : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp seq0.card_real_tendsto
  have hr0 : Tendsto (fun k => ((seq0.S k).card : ℝ) / Real.sqrt (Fintype.card (K0 k)))
      atTop (𝓝 (a.q.c : ℝ)) := by
    refine hratio0.congr fun k => ?_
    have := seq0.prime k; simp [K0, ZMod.card]
  have hqm0 : ∀ᶠ k in atTop, quartetMeanSq (seq0.S k) ≤ 4 :=
    Eventually.of_forall fun k => by
      have := seq0.prime k
      exact quartetMeanSq_le_four_prime (seq0.mod_four k) (seq0.S k)
  obtain ⟨B, _, hB_ev⟩ :=
    rawTraceVec_eventually_bounded seq0.S δ0 hlim.pos hq0 hn0 hcl0 hx0 hr0 hqm0
  obtain ⟨N, hN⟩ := eventually_atTop.mp hB_ev
  let box : Set (Fin 27 → ℝ) := Set.univ.pi fun _ => Set.Icc (-B) B
  have hcomp : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hmem : ∀ k : ℕ, rawTraceVec (seq0.S (k + N)) (δ0 (k + N)) ∈ box := fun k j _ =>
    abs_le.mp (hN (k + N) (Nat.le_add_left N k) j)
  obtain ⟨v, _, τ, hτ, hv_sub⟩ := hcomp.isSeqCompact hmem
  let σ : ℕ → ℕ := fun k => τ k + N
  have hσ : StrictMono σ := fun i j hij => Nat.add_lt_add_right (hτ hij) N
  let seq := subseqPrimeCliqueSeq seq0 σ hσ
  let K : ℕ → Type := fun k => ZMod (seq.p k)
  let _ : ∀ k, Field (K k) := fun k => by have := seq.prime k; infer_instance
  let _ : ∀ k, Fintype (K k) := fun k => by have := seq.prime k; infer_instance
  let _ : ∀ k, DecidableEq (K k) := fun k => by have := seq.prime k; infer_instance
  let δ : ℕ → ℝ := fun k => canonCutoff (seq.S k)
  have hq : ∀ k, Fintype.card (K k) % 4 = 1 := fun k => hq0 (σ k)
  have hn : ∀ k, 2 ≤ (seq.S k).card := fun k => hn0 (σ k)
  have hcl : ∀ k, ∀ x ∈ seq.S k, ∀ y ∈ seq.S k, x ≠ y → projConfR (K k) x y = 1 :=
    fun k => hcl0 (σ k)
  have hx : Tendsto (fun k => ((seq.S k).card : ℝ)⁻¹) atTop (𝓝 0) := hx0.comp hσ.tendsto_atTop
  have hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ))
      atTop (𝓝 (a.q.c : ℝ)) := hratio0.comp hσ.tendsto_atTop
  have hr : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (Fintype.card (K k)))
      atTop (𝓝 (a.q.c : ℝ)) := hr0.comp hσ.tendsto_atTop
  have hν : Tendsto seq.fiveFaceProb atTop (𝓝 ν) := hν0.comp hσ.tendsto_atTop
  obtain ⟨hdp, hd, hcut⟩ := canonCutoff_props seq.S hn hx
  have hv : Tendsto (fun k => rawTraceVec (seq.S k) (δ k)) atTop (𝓝 v) := hv_sub
  let e := exteriorTraceLimitsOfRawTraceVec a seq.S δ hq hn hcl hx hr hd hdp hcut hv
  obtain ⟨hBT, hg, hBG, hT3⟩ :=
    tighterTraces_of_rawTraceVec_tendsto a seq.S δ hq hn hcl hx hr hd hdp hcut hv
  have hv1 : v 1 = H := by
    have h1 := tendsto_moment_two_of_weak_limit seq hlim.pos hratio hν
    have h2 : Tendsto (fun k => rawTraceVec (seq.S k) (δ k) 1) atTop (𝓝 (v 1)) :=
      tendsto_pi_nhds.mp hv 1
    exact (tendsto_nhds_unique h2 h1).trans hH0.symm
  have hv0 : v 0 = (∫ x, (x 0 - (a.q.c : ℝ)) ^ 2 ∂(ν : Measure (Fin 5 → ℝ))) +
      2 * H + (a.q.c : ℝ) ^ 2 := by
    have h1 := tendsto_quartetMeanSq_of_weak_limit (c := (a.q.c : ℝ)) seq hν
    rw [← hH0] at h1
    have h2 : Tendsto (fun k => rawTraceVec (seq.S k) (δ k) 0) atTop (𝓝 (v 0)) :=
      tendsto_pi_nhds.mp hv 0
    exact tendsto_nhds_unique h2 h1
  refine ⟨⟨seq, ν, momentOfRawTraces (a.q.c : ℝ) v, e, hp0.comp hσ.tendsto_atTop, hratio, hν,
    rfl, ?_, ?_, hBT, hg, hBG, hT3⟩⟩
  · simpa [momentOfRawTraces] using hv1
  · change v 0 - 2 * v 1 - (a.q.c : ℝ) ^ 2 = _
    rw [hv0, hv1]; ring

/-- Passing a `ConvergentPrimeCliqueTraces` bundle to any filter refining `ext.l` preserves every
trace limit (in particular, passing to any further subsequence or ultrafilter). -/
def ConvergentPrimeCliqueTraces.monoFilter {a : Replay} {H : ℝ}
    (tr : ConvergentPrimeCliqueTraces a H) {l' : Filter tr.ext.ι} [l'.NeBot]
    (hle : l' ≤ tr.ext.l) : ConvergentPrimeCliqueTraces a H where
  seq := tr.seq
  ν := tr.ν
  m := tr.m
  ext :=
    { tr.ext with
      l := l'
      neBot := inferInstance
      hx := tr.ext.hx.mono_left hle
      hr := tr.ext.hr.mono_left hle
      hm := tr.ext.hm.mono_left hle
      hd := tr.ext.hd.mono_left hle
      hcut := tr.ext.hcut.mono_left hle
      hH := tr.ext.hH.mono_left hle
      h₆ := tr.ext.h₆.mono_left hle
      h₈ := tr.ext.h₈.mono_left hle
      h₂ := tr.ext.h₂.mono_left hle
      h₁ := tr.ext.h₁.mono_left hle
      hP := tr.ext.hP.mono_left hle
      hac := tr.ext.hac.mono_left hle
      hae := tr.ext.hae.mono_left hle }
  hp_top := tr.hp_top
  hratio := tr.hratio
  hν := tr.hν
  one := tr.one
  atH := tr.atH
  atDelta := tr.atDelta
  hBT := tr.hBT.mono_left hle
  grams :=
    { one := tr.grams.one
      hZ₀ := tr.grams.hZ₀.mono_left hle
      hC := fun j k hjk => (tr.grams.hC j k hjk).mono_left hle
      hD := fun j k hjk => (tr.grams.hD j k hjk).mono_left hle
      hY := tr.grams.hY.mono_left hle
      hL := tr.grams.hL.mono_left hle
      hM := tr.grams.hM.mono_left hle }
  hBG := tr.hBG.mono_left hle
  hT3 := tr.hT3.mono_left hle

end CompactExtraction

/-! ## Section 4: Cleaner reduction `main_of_compactChartCore` -/

section CompactReduction

/-- Transport `ExteriorTraceLimits` across any moment vector `m'` that agrees with `m` on all
twenty-eight `coreSlots`. -/
def exteriorTraceLimitsCongrCore {a : Replay} {m m' : Fin 64 → ℝ}
    (e : ExteriorTraceLimits a m) (hcore : ∀ i : Fin 64, i.val ∈ coreSlots → m' i = m i) :
    ExteriorTraceLimits a m' := by
  have heq (i : Fin 64) (hi : i.val ∈ coreSlots) : m' i = m i := hcore i hi
  exact
    { e with
      hm := by rw [heq 56 (by decide), heq 1 (by decide)]; exact e.hm
      hH := by rw [heq 1 (by decide)]; exact e.hH
      h₆ := by rw [heq 9 (by decide)]; exact e.h₆
      h₈ := by rw [heq 55 (by decide)]; exact e.h₈
      h₂ := by rw [heq 8 (by decide)]; exact e.h₂
      h₁ := by rw [heq 7 (by decide)]; exact e.h₁
      hP := by rw [heq 21 (by decide)]; exact e.hP
      hac := by
        rw [heq 57 (by decide), heq 1 (by decide), heq 3 (by decide), heq 9 (by decide)]
        exact e.hac
      hae := by rw [heq 11 (by decide), heq 9 (by decide)]; exact e.hae }

/-- Transport `TighterGramLimits` across any moment vector `m'` that agrees with `m` on all
twenty-eight `coreSlots`. -/
theorem tighterGramLimitsCongrCore {a : Replay} {m m' : Fin 64 → ℝ}
    {e : ExteriorTraceLimits a m} (g : TighterGramLimits a m e)
    (hcore : ∀ i : Fin 64, i.val ∈ coreSlots → m' i = m i) :
    TighterGramLimits a m' (exteriorTraceLimitsCongrCore e hcore) := by
  have heq (i : Fin 64) (hi : i.val ∈ coreSlots) : m' i = m i := hcore i hi
  exact
    { one := by rw [heq 0 (by decide)]; exact g.one
      hZ₀ := by rw [heq 10 (by decide)]; exact g.hZ₀
      hC := fun j k hjk => by
        rw [heq 0 (by decide), heq 1 (by decide), heq 4 (by decide), heq 7 (by decide),
          heq 9 (by decide), heq 10 (by decide), heq 11 (by decide), heq 12 (by decide),
          heq 13 (by decide)]
        exact g.hC j k hjk
      hD := fun j k hjk => by
        rw [heq 1 (by decide), heq 9 (by decide), heq 55 (by decide), heq 10 (by decide),
          heq 11 (by decide), heq 25 (by decide), heq 26 (by decide), heq 27 (by decide),
          heq 36 (by decide), heq 37 (by decide)]
        exact g.hD j k hjk
      hY := by rw [heq 25 (by decide)]; exact g.hY
      hL := by
        rw [heq 34 (by decide), heq 46 (by decide), heq 48 (by decide)]
        exact g.hL
      hM := by
        rw [heq 28 (by decide), heq 30 (by decide), heq 38 (by decide)]
        exact g.hM }

/-- A chart core matched to an unconditionally extracted `ConvergentPrimeCliqueTraces` bundle.
All twenty-seven finite-field exterior/Gram trace limits (`ExteriorTraceLimits`,
`TighterGramLimits`, `hBT`, `hBG`, `hT3`) and `m 0 = 1` are already carried by `tr`; only
`ChartCore`, coordinate matching on `coreSlots`, and `residualRounding` remain. -/
structure CompactChartState (a : Replay) (p : Mega9OuterParams) (H : ℝ)
    (tr : ConvergentPrimeCliqueTraces a H) extends ChartCore a p H where
  matchCore : ∀ i : Fin 64, i.val ∈ coreSlots → m i = tr.m i
  rounding : residualRounding a m l

/-- Every `CompactChartState` immediately yields a `TighterChartState`. -/
def CompactChartState.toTighterChartState {a : Replay} {p : Mega9OuterParams} {H : ℝ}
    {tr : ConvergentPrimeCliqueTraces a H} (u : CompactChartState a p H tr) :
    TighterChartState a p H :=
  { u.toChartCore with
    ext := exteriorTraceLimitsCongrCore tr.ext u.matchCore
    hBT := by rw [u.matchCore 2 (by decide)]; exact tr.hBT
    grams := tighterGramLimitsCongrCore tr.grams u.matchCore
    hBG := by rw [u.matchCore 3 (by decide)]; exact tr.hBG
    hT3 := by rw [u.matchCore 22 (by decide)]; exact tr.hT3
    rounding := u.rounding }

/-- Direct ultrafilter bridge from an unconverged bounded finite-field family: given a `ChartCore`,
`residualRounding`, and a bounded family of cliques whose `Ultrafilter.of l` raw-trace limit matches
`u.m` on `coreSlots`, construct `TighterChartState` without assuming pre-existing trace limits. -/
theorem nonempty_tighterChartState_of_boundedFamily {a : Replay} {p : Mega9OuterParams} {H : ℝ}
    (u : ChartCore a p H) (hround : residualRounding a u.m u.l)
    {ι : Type} {l : Filter ι} [l.NeBot]
    {K : ι → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    (S : ∀ i, Finset (Option (K i))) {M : ℝ} (hc : 0 < (a.q.c : ℝ))
    (hq : ∀ i, Fintype.card (K i) % 4 = 1)
    (hn : ∀ i, 2 ≤ (S i).card)
    (hcl : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, x ≠ y → projConfR (K i) x y = 1)
    (hx : Tendsto (fun i => ((S i).card : ℝ)⁻¹) l (𝓝 0))
    (hr : Tendsto (fun i => ((S i).card : ℝ) / Real.sqrt (Fintype.card (K i))) l (𝓝 (a.q.c : ℝ)))
    (hqm : ∀ᶠ i in l, quartetMeanSq (S i) ≤ M)
    (hmatch : ∀ v : Fin 27 → ℝ,
      Tendsto (fun i => rawTraceVec (S i) (canonCutoff (S i)))
        (Ultrafilter.of l : Filter ι) (𝓝 v) →
      ∀ i : Fin 64, i.val ∈ coreSlots → u.m i = momentOfRawTraces (a.q.c : ℝ) v i) :
    Nonempty (TighterChartState a p H) := by
  let δ : ι → ℝ := fun i => canonCutoff (S i)
  obtain ⟨hdp, hd, hcut⟩ := canonCutoff_props S hn hx
  obtain ⟨B, _, hB⟩ := rawTraceVec_eventually_bounded S δ hc hq hn hcl hx hr hqm
  let U : Ultrafilter ι := Ultrafilter.of l
  have hle : (U : Filter ι) ≤ l := Ultrafilter.of_le l
  have hex : ∀ k : Fin 27, ∃ x : ℝ,
      Tendsto (fun i => rawTraceVec (S i) (δ i) k) (U : Filter ι) (𝓝 x) := fun k =>
    ultrafilter_exists_limit U _ (Filter.Eventually.mono (hle hB) fun i hi => hi k)
  choose v hv using hex
  have hv_all : Tendsto (fun i => rawTraceVec (S i) (δ i)) (U : Filter ι) (𝓝 v) :=
    tendsto_pi_nhds.mpr hv
  let e := exteriorTraceLimitsOfRawTraceVec a S δ hq hn hcl (hx.mono_left hle)
    (hr.mono_left hle) (hd.mono_left hle) hdp (hcut.mono_left hle) hv_all
  obtain ⟨hBT, hg, hBG, hT3⟩ :=
    tighterTraces_of_rawTraceVec_tendsto a S δ hq hn hcl (hx.mono_left hle)
      (hr.mono_left hle) (hd.mono_left hle) hdp (hcut.mono_left hle) hv_all
  have hcore := hmatch v hv_all
  exact ⟨{ u with
    ext := exteriorTraceLimitsCongrCore e hcore
    hBT := by rw [hcore 2 (by decide)]; exact hBT
    grams := tighterGramLimitsCongrCore hg hcore
    hBG := by rw [hcore 3 (by decide)]; exact hBG
    hT3 := by rw [hcore 22 (by decide)]; exact hT3
    rounding := hround }⟩

/-- Strictly leaner compact-chart-core input for the `0.59395` bound: on each of the three
intervals, given a `LimitingCliqueLaw`, supply a `ConvergentPrimeCliqueTraces` bundle (which
already exists unconditionally by `exists_convergentPrimeCliqueTraces`) together with a matching
`CompactChartState` (`ChartCore`, coordinate matching on `coreSlots`, and `residualRounding`).
No separate trace-limit existence hypotheses remain. -/
structure FinalCompactChartCoreInput : Prop where
  low : ∀ {H : ℝ}, LimitingCliqueLaw (11879 / 20000) H →
    H ∈ Set.Icc 0 (161 / 100000) →
    ∃ tr : ConvergentPrimeCliqueTraces FinalAssembly.low H,
      Nonempty (CompactChartState FinalAssembly.low finalLow H tr)
  mid : ∀ {H : ℝ}, LimitingCliqueLaw (11879 / 20000) H →
    H ∈ Set.Icc (161 / 100000) (6 / 1000) →
    ∃ tr : ConvergentPrimeCliqueTraces FinalAssembly.mid H,
      Nonempty (CompactChartState FinalAssembly.mid finalMid H tr)
  high : ∀ {Hr : ℝ}, LimitingCliqueLaw (2969 / 5000) Hr →
    6 / 1000 ≤ Hr →
    ∃ tr : ConvergentPrimeCliqueTraces FinalAssembly.high Hr,
      Nonempty (CompactChartState FinalAssembly.high finalHigh Hr tr)

/-- If every unconditionally extracted `ConvergentPrimeCliqueTraces` bundle admits a matching
`CompactChartState` on each interval, then `FinalCompactChartCoreInput` follows directly from
sequential compactness (`exists_convergentPrimeCliqueTraces`). -/
theorem FinalCompactChartCoreInput.of_forall_traces
    (hlow : ∀ {H : ℝ} (tr : ConvergentPrimeCliqueTraces FinalAssembly.low H),
      H ∈ Set.Icc 0 (161 / 100000) →
      Nonempty (CompactChartState FinalAssembly.low finalLow H tr))
    (hmid : ∀ {H : ℝ} (tr : ConvergentPrimeCliqueTraces FinalAssembly.mid H),
      H ∈ Set.Icc (161 / 100000) (6 / 1000) →
      Nonempty (CompactChartState FinalAssembly.mid finalMid H tr))
    (hhigh : ∀ {Hr : ℝ} (tr : ConvergentPrimeCliqueTraces FinalAssembly.high Hr),
      6 / 1000 ≤ Hr →
      Nonempty (CompactChartState FinalAssembly.high finalHigh Hr tr)) :
    FinalCompactChartCoreInput where
  low {H} hlim hH := by
    have hlim' : LimitingCliqueLaw (FinalAssembly.low.q.c : ℝ) H := by
      rwa [low_c, show (59395 / 100000 : ℝ) = 11879 / 20000 by norm_num]
    obtain ⟨tr⟩ := exists_convergentPrimeCliqueTraces FinalAssembly.low hlim'
    exact ⟨tr, hlow tr hH⟩
  mid {H} hlim hH := by
    have hlim' : LimitingCliqueLaw (FinalAssembly.mid.q.c : ℝ) H := by
      rwa [mid_c, show (59395 / 100000 : ℝ) = 11879 / 20000 by norm_num]
    obtain ⟨tr⟩ := exists_convergentPrimeCliqueTraces FinalAssembly.mid hlim'
    exact ⟨tr, hmid tr hH⟩
  high {Hr} hlim hH := by
    have hlim' : LimitingCliqueLaw (FinalAssembly.high.q.c : ℝ) Hr := by
      rwa [high_c, show (59380 / 100000 : ℝ) = 2969 / 5000 by norm_num]
    obtain ⟨tr⟩ := exists_convergentPrimeCliqueTraces FinalAssembly.high hlim'
    exact ⟨tr, hhigh tr hH⟩

/-- `FinalCompactChartCoreInput` implies `FinalTighterConcreteInput`. -/
theorem FinalCompactChartCoreInput.toTighterInput (h : FinalCompactChartCoreInput) :
    FinalTighterConcreteInput where
  low hlim hH := by
    obtain ⟨_, ⟨u⟩⟩ := h.low hlim hH
    exact ⟨u.toTighterChartState⟩
  mid hlim hH := by
    obtain ⟨_, ⟨u⟩⟩ := h.mid hlim hH
    exact ⟨u.toTighterChartState⟩
  high hlim hH := by
    obtain ⟨_, ⟨u⟩⟩ := h.high hlim hH
    exact ⟨u.toTighterChartState⟩

/-- `paleyCliqueConst < 0.59395` from `FinalCompactChartCoreInput`. -/
theorem cliqueBound_c59395_of_compactChartCore (h : FinalCompactChartCoreInput) :
    paleyCliqueConst < ((59395 / 100000 : ℝ) : EReal) :=
  cliqueBound_c59395_of_tighterInput h.toTighterInput

/-- **The exact frozen statement of Theorem 1.1 (`Paley.main`)** from
`FinalCompactChartCoreInput`. -/
theorem main_of_compactChartCore (h : FinalCompactChartCoreInput) :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), P₀ ≤ p →
      let G := paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4)
      G.indepNum = G.cliqueNum ∧
        (G.cliqueNum : ℝ) ≤ (11879 : ℝ) / 20000 * Real.sqrt (p : ℝ) :=
  main_of_tighterInput h.toTighterInput

/-- The seventeen coarser bounds of Table 1, Rows 6–22, from `FinalCompactChartCoreInput`. -/
theorem table1_cascade_of_compactChartCore (h : FinalCompactChartCoreInput) :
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
  table1_cascade_of_tighterInput h.toTighterInput

/-- Row 12 (`5 / 8`) from `FinalCompactChartCoreInput`. -/
theorem row12_of_compactChartCore (h : FinalCompactChartCoreInput) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) :=
  row12_of_tighterInput h.toTighterInput

end CompactReduction

end Paley.Higher.FinalChartCoreAndRoundingBridge

end
