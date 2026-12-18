/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ConcreteVectorsAndBoxes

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
# Exterior Gram discharge, concrete seventh vector, and tighter `0.59395` input

`FinalConcreteBoxes.FinalSharpConcreteInput` reduces `Paley.main` at `0.59395` to chart cores,
exterior trace limits, `SharpGramLimits` (with concrete columns `a'`, `v'`),
`ExteriorGramLimits` (with an abstract seventh vector `N`, sixteen off-diagonal limits and four
diagonal bounds outside `SevenDerived`), twenty-eight short box bounds outside
`boxSlots ∪ moreSlots`, twenty-five long box bounds, and `LowT3Trace` on the first interval.

This file discharges the entire `ExteriorGramLimits` structure (leaving only two scalar trace
limits `BG → m 3` and `t₃ → m 22`), discharges additional entries of `SharpGramLimits` via
exact finite-field clique identities, discharges the dead short box slots `{18, 19, 32, 35}`
(and `{43, 44}` on `high`), and collapses all remaining short and long box bounds to a single
scalar rounding-budget inequality.

Throughout, `S` is a clique of `ℙ¹(K)` with `p = |K| ≡ 1 (mod 4)`, `n = |S|`, `E = Sᶜ`,
`f = cliqueBias K S`, `d = f²`, `h = cliqueCorrH K S`, `c_p = (n - 1) / √p`, `U = projU K`,
and `H_{2j} = moment S j`.

* **Exact `SharpGramLimits` identities:**
 - `condA_eq`: `a' = (U F)_E` where `F = d W` vanishes on `S`, hence
 `C_*(a', a') = H₆ - (n² / p) BD` (`gramCStar_condA_condA`), discharging the `(1, 1)` limit
 of `C_*` from `e.h₆`, `e.h₁`, `e.hr`.
 - `gramCStar_a_F_eq_gramDStar` and `gramCStar_condA_F_eq_sevenGram_D_G`:
 `C_*(a', F) = D_*(W, a') = DG` (all four entries of `C_*`, `D_*` and the `(3, 5)` entry of
 `sevenGram` are identical at every finite field, so one trace limit `DG → m 10` suffices).
 - `condV_eq` and `gramCStar_condV_F_eq_sevenGram_B_C'`:
 `v'_z = ∑_{u ∉ S} U_{zu} h_{zu}² W_u`, so `C_*(v', F) = D_*(W, v') = BC'`, discharging all
 four entries from `e.hae` (`T₀ - c H₆`).
 - The remaining seven upper-triangular free entries of `C_*` and `D_*` (`C_*` at
 `(0, 2), (1, 2), (2, 2)` and `D_*` at `(1, 2), (1, 3), (2, 2), (2, 3)`) identify slots
 `4, 12, 13, 26, 27, 36, 37`. They do enter `ChartCore.upper` linearly via `sourceCost` (for
 example `low.source.val 12 ≠ 0`), but do not appear in `ExteriorTraceLimits`, `formK`, or
 `exterior`, so they are not finite-field identities in terms of earlier traces.
 (Counting convention: `SharpGramLimits` had 21 ordered `C_*`/`D_*` entries, or 12 after
 symmetry; `TighterGramLimits` retains the 7 upper-triangular free pairs plus one shared
 `traceDG` limit alongside `one`, `hY`, `hL`, `hM`.)
* **Concrete seventh vector `N` (`pairN`) and full discharge of `ExteriorGramLimits`:**
 - Setting `B_f = U diag(d · 1_E) U` and `N_{zu} = n f_z (B_f)_{zu} f_u` (Appendix E,
 `app:projections`), we prove at every finite field:
 - `DN = Y₁₁` (`sevenGram_D_pairN`), discharged from `hY`;
 - `BN = t₃` (`sevenGram_B_pairN`), unified with `LowT3Trace` as one limit `t₃ → m 22`;
 - `AN → P₀` (`sevenGram_A_pairN_tendsto`), from `e.hP` and the row bound for `B_f`;
 - `NN ≤ H₄² - (n / p) H₈ - (n² / p) (sampleMean Lᵀ L)_{1,1}` (`sevenGram_pairN_pairN_le`),
 by the commutator identity of Lemma `lem:comm`, discharging `NN ≤ c² (b - m 48)`;
 - `AA ≤ rankRemainder S (lowRows S δ)` (`sevenGram_A_A_le`), discharging `AA ≤ Δ`;
 - `C'C' = ((1 - 1/p) H₄ + (n²/p) BB - (c_p² - 1/p) H₆) / 2 - (n/p) H₄` (`sevenGram_C'_C'`),
 from the exact exterior row energy `∑_{u ∉ S} h_{zu}² = (p - 1)/n - ((n - 1)² - 1)/n · d_z`;
 - `C'E' = ((1 - c_p²) H₆ + (n²/p) BD) / 2 - (n/p) H₆` (`sevenGram_C'_E'`);
 - `E'E' = (H₂ H₆ + H₄²) / 2 - (n/p) H₈` (`sevenGram_E'_E'`), discharging
 `E'E' ≤ ((1 - c²) H₆ + c² b) / 2`;
 - `BC' → T₀ - c H₆` (`sevenGram_B_C'_tendsto`), `AD → M₂` (`sevenGram_A_D_tendsto`),
 `AB → M₃` (`sevenGram_A_B_tendsto`), and `BE' = C'D` (`sevenGram_B_E'_eq_C'_D`).
 - The six temporary slots `58..63` (`BE'/C'D, DE', AG, C'N, E'N, GN`) enter only `a.exterior`
 and never `a.source` (`a.source.val i = 0` for `i ≥ 56` on all three intervals).
 Passing to an ultrafilter `U ≤ e.l`, every bounded entry of `sevenGram` converges, so those
 six off-diagonal limits are eliminated without hypotheses.
* **Short and long box bounds:**
 - Among the twenty-eight remaining short slots `residualSlots = [7, 56) \ (boxSlots ∪ moreSlots)`
 (`14–20, 23, 24, 29, 31–33, 35, 39–45, 47, 49–54`), none enters `formC`, `formD`, `formK`,
 `exterior`, `ExteriorTraceLimits`, `SharpGramLimits` or `ExteriorGramLimits`.
 - Slots `18, 19, 32, 35` have `a.source.val i = 0` on all three intervals (and `43, 44` also
 vanish on `high`), so they are dead slots and their box bounds are unconditionally discharged.
 - The remaining twenty-four short slots (twenty-two on `high`) and all twenty-five long slots
 enter only linearly on the right-hand side of `ChartCore.upper` via
 `value a.source m + dot a.long l`, so no individual two-sided box bound `|m i| ≤ 4` is
 provable from `ChartCore` alone (shifting `m i` in the sign direction of `a.source.val i`
 preserves every hypothesis).
 Instead, all fifty-three box bounds collapse to a single scalar rounding-budget inequality
 `residualRounding`.
* **Reduction (`FinalTighterConcreteInput`, `main_of_tighterInput`):**
 Packages the strictly smaller hypothesis set and implies `FinalSharpConcreteInput`, hence
 `Paley.main` at `0.59395`, the Table 1 cascade (Rows 6–22), and Row 12 (`5 / 8`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Higher.FinalBoxBoundsAndExteriorReduction

open Filter Finset Matrix Topology
open Paley.Spectral Paley.Tree Paley.Higher.Exterior
open Paley.Higher.FinalConcreteBoxes Paley.Higher.FinalExteriorDischarge
open Paley.Higher.FinalResidualBridge Paley.Higher.FinalSlotIdentification
open Paley.Higher.FinalCliqueChartBridge Paley.Higher.FinalAssembly
open scoped BigOperators

/-! ## Generic symmetry and cross-entry identities for `gramCStar` and `gramDStar` -/

section GenericGram

/-- Symmetry of `gramCStar`. -/
theorem gramCStar_symm {α : Type*} [Fintype α] (w W a v : α → ℝ) (j k : Fin 4) :
    gramCStar univ w W a v j k = gramCStar univ w W a v k j := by
  rw [gramCStar_apply, gramCStar_apply]
  exact Finset.sum_congr rfl fun z _ => mul_comm _ _

/-- Symmetry of `gramDStar`. -/
theorem gramDStar_symm {α : Type*} [Fintype α] (w W a v : α → ℝ) (j k : Fin 4) :
    gramDStar univ w W a v j k = gramDStar univ w W a v k j := by
  rw [gramDStar_apply, gramDStar_apply]
  exact Finset.sum_congr rfl fun z _ => by ring

/-- `C_*(a, F) = D_*(W, a)` for any columns `a`, `v`. -/
theorem gramCStar_a_F_eq_gramDStar {α : Type*} [Fintype α] (w W a v : α → ℝ) :
    gramCStar univ w W a v 1 3 = gramDStar univ w W a v 0 1 := by
  rw [gramCStar_apply, gramDStar_apply]
  exact Finset.sum_congr rfl fun z _ => by simp [exteriorGramRow]; ring

/-- `C_*(v, F) = D_*(W, v)` for any columns `a`, `v`. -/
theorem gramCStar_v_F_eq_gramDStar {α : Type*} [Fintype α] (w W a v : α → ℝ) :
    gramCStar univ w W a v 2 3 = gramDStar univ w W a v 0 2 := by
  rw [gramCStar_apply, gramDStar_apply]
  exact Finset.sum_congr rfl fun z _ => by simp [exteriorGramRow]; ring

/-- Reordering a triple sum `(z, u, w) ↦ (w, z, u)`. -/
private theorem sum_comm_three {α : Type*} (A : Finset α) (F : α → α → α → ℝ) :
    ∑ z ∈ A, ∑ u ∈ A, ∑ w ∈ A, F z u w = ∑ w ∈ A, ∑ z ∈ A, ∑ u ∈ A, F z u w :=
  calc ∑ z ∈ A, ∑ u ∈ A, ∑ w ∈ A, F z u w
      = ∑ z ∈ A, ∑ w ∈ A, ∑ u ∈ A, F z u w :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ w ∈ A, ∑ z ∈ A, ∑ u ∈ A, F z u w := Finset.sum_comm

end GenericGram

/-! ## Exact finite-field identities for `condA`, `condV`, `C_*`, and `D_*` -/

section ConcreteColumns

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] (S : Finset (Option K))

local notation "p" => (Fintype.card K : ℝ)
local notation "n" => (S.card : ℝ)
local notation "bf" => cliqueBias K S
local notation "h" => cliqueCorrH K S
local notation "C" => projConfR K
local notation "d" => biasSq S

/-- The weighted exterior residual `F = f² W` on `Option K` (which vanishes on `S`). -/
def extF (z : Option K) : ℝ := d z * extW S z

variable {S}

/-- `a' = (U F)_E` at every finite field: averaging the signs in `R_{ij} = U (s_i s_j W)`
produces `f² W`. -/
theorem condA_eq (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hS : S.Nonempty) (z : ↥(Sᶜ)) :
    condA S z = (projU K *ᵥ extF S) z.val := by
  let _ : Nonempty S := hS.to_subtype
  have hcard : (Fintype.card S : ℝ) = n := by rw [Fintype.card_coe]
  have hf (u : Option K) : (𝔼 i : S, C u i.val) = bf u := by
    rw [Fintype.expect_eq_sum_div_card, hcard, cliqueBias, div_eq_inv_mul,
      Finset.sum_coe_sort S (fun a => C u a)]
  have hW (u : Option K) (hu : u ∈ S) : extW S u = 0 := extW_eq_zero_on_clique hq hc hu
  have hexp (G : S → S → Option K → ℝ) :
      (𝔼 j : S, 𝔼 i : S, ∑ u : Option K, G j i u) = ∑ u : Option K, 𝔼 j : S, 𝔼 i : S, G j i u :=
    calc (𝔼 j : S, 𝔼 i : S, ∑ u : Option K, G j i u)
        = 𝔼 j : S, ∑ u : Option K, 𝔼 i : S, G j i u :=
          Finset.expect_congr rfl fun _ _ => Finset.expect_sum_comm _ _ _
      _ = ∑ u : Option K, 𝔼 j : S, 𝔼 i : S, G j i u := Finset.expect_sum_comm _ _ _
  simp only [condA, LastCross.R, Matrix.mulVec, dotProduct, Pi.mul_apply]
  rw [hexp]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : u ∈ S
  · simp [extF, hW u hu]
  · have h1 (j i : S) : projU K z.val u *
        (LastCross.sign S i.val u * LastCross.sign S j.val u * extW S u) =
        projU K z.val u * extW S u * (C u i.val * C u j.val) := by
      simp only [LastCross.sign, hu, ite_false]
      ring
    simp_rw [h1, ← Finset.mul_expect, ← Finset.expect_mul, hf, ← Finset.mul_expect, hf]
    simp only [extF, biasSq]
    ring

/-- The same formula for `a'` written as a sum over the exterior `Sᶜ`. -/
theorem condA_eq_sum_ext (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hS : S.Nonempty) (z : ↥(Sᶜ)) :
    condA S z = ∑ u : ↥(Sᶜ), projU K z.val u.val * (extBias S u ^ 2 * extProjW S u) := by
  rw [condA_eq hq hc hS z, Matrix.mulVec, dotProduct,
    ← Finset.sum_subset (subset_univ (Sᶜ)) fun u _ hu => by
      rw [extF, extW_eq_zero_on_clique hq hc (by simpa using hu), mul_zero, mul_zero],
    ← Finset.sum_coe_sort (Sᶜ)]
  rfl

/-- `v'_z = ∑_{u ∉ S} U_{zu} h_{zu}² W_u` at every finite field. -/
theorem condV_eq (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hS : S.Nonempty) (z : ↥(Sᶜ)) :
    FinalConcreteBoxes.condV S z =
      ∑ u : ↥(Sᶜ), projU K z.val u.val * h z.val u.val ^ 2 * extProjW S u := by
  let _ : Nonempty S := hS.to_subtype
  have hcard : (Fintype.card S : ℝ) = n := by rw [Fintype.card_coe]
  have hh (u : Option K) : (𝔼 i : S, C z.val i.val * C u i.val) = h z.val u := by
    rw [Fintype.expect_eq_sum_div_card, hcard, cliqueCorrH, div_eq_inv_mul,
      Finset.sum_coe_sort S (fun a => C z.val a * C u a)]
  have hz : z.val ∉ S := mem_compl.mp z.property
  have hW (u : Option K) (hu : u ∈ S) : extW S u = 0 := extW_eq_zero_on_clique hq hc hu
  have hexp (G : S → S → Option K → ℝ) :
      (𝔼 j : S, 𝔼 i : S, ∑ u : Option K, G j i u) = ∑ u : Option K, 𝔼 j : S, 𝔼 i : S, G j i u :=
    calc (𝔼 j : S, 𝔼 i : S, ∑ u : Option K, G j i u)
        = 𝔼 j : S, ∑ u : Option K, 𝔼 i : S, G j i u :=
          Finset.expect_congr rfl fun _ _ => Finset.expect_sum_comm _ _ _
      _ = ∑ u : Option K, 𝔼 j : S, 𝔼 i : S, G j i u := Finset.expect_sum_comm _ _ _
  simp only [FinalConcreteBoxes.condV, LastCross.R, Matrix.mulVec, dotProduct, Pi.mul_apply,
    Finset.mul_sum]
  rw [hexp, ← Finset.sum_subset (subset_univ (Sᶜ)) fun u _ hu => by
      have hu' : u ∈ S := by simpa using hu
      simp [hW u hu'],
    ← Finset.sum_coe_sort (Sᶜ)]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hu : u.val ∉ S := mem_compl.mp u.property
  have h1 (j i : S) : LastCross.sign S i.val z.val * LastCross.sign S j.val z.val *
      (projU K z.val u.val *
        (LastCross.sign S i.val u.val * LastCross.sign S j.val u.val * extW S u.val)) =
      projU K z.val u.val * extProjW S u * ((C z.val i.val * C u.val i.val) *
        (C z.val j.val * C u.val j.val)) := by
    simp only [LastCross.sign, hz, hu, ite_false, extProjW]
    ring
  simp_rw [h1, ← Finset.mul_expect, ← Finset.expect_mul, hh, ← Finset.mul_expect, hh]
  ring

/-- On a clique point `a ∈ S`, `(U F)_a = (√n / √p) A_a` with `A_a = cubicRow S a`. -/
theorem projU_extF_of_mem (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hS : S.Nonempty) (a : Option K) :
    (projU K *ᵥ extF S) a = Real.sqrt n / Real.sqrt p * cubicRow S a := by
  have hp : (0 : ℝ) < p := by positivity
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset (subset_univ (Sᶜ)) fun u _ hu => by
      rw [extF, extW_eq_zero_on_clique hq hc (by simpa using hu), mul_zero, mul_zero],
    cubicRow, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [extF, extW_of_not_mem hS (mem_compl.mp hu), projU, Matrix.smul_apply, smul_eq_mul, biasSq]
  field_simp

/-- **`C_*(a', a') = H₆ - (n² / p) BD`** at every finite field: `U` is orthogonal, so
`‖(U F)_E‖² = ‖F‖² - ‖(U F)_S‖² = H₆ - (n² / p) BD`. -/
theorem gramCStar_condA_condA (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hS : S.Nonempty) (v : ↥(Sᶜ) → ℝ) :
    gramCStar univ (extBias S) (extProjW S) (condA S) v 1 1 =
      moment S 3 - n ^ 2 / p * BD S := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hS.card_pos
  have hp : (0 : ℝ) < p := by positivity
  have htot : ∑ z, (projU K *ᵥ extF S) z ^ 2 = moment S 3 := by
    have hd := dotProduct_projU_mulVec hq (extF S) (extF S)
    simp only [dotProduct, ← sq] at hd
    rw [hd, ← Finset.sum_subset (subset_univ (Sᶜ)) fun z _ hz => by
        rw [extF, extW_eq_zero_on_clique hq hc (by simpa using hz), mul_zero, zero_pow two_ne_zero],
      ← Finset.sum_coe_sort (Sᶜ)]
    exact sum_extBias_extProjW hS 2 fun z => by simp [extF, extProjW]; ring
  have hS_sum : ∑ a ∈ S, (projU K *ᵥ extF S) a ^ 2 = n ^ 2 / p * BD S := by
    rw [BD_eq_cubicRow hq, Finset.sum_congr rfl fun a _ => by
        rw [projU_extF_of_mem hq hc hS, mul_pow, div_pow, Real.sq_sqrt hn.le, Real.sq_sqrt hp.le],
      ← Finset.mul_sum]
    field_simp
  have hE_sum : ∑ z ∈ Sᶜ, (projU K *ᵥ extF S) z ^ 2 =
      gramCStar univ (extBias S) (extProjW S) (condA S) v 1 1 := by
    rw [gramCStar_apply, ← Finset.sum_coe_sort (Sᶜ)]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp [exteriorGramRow, condA_eq hq hc hS z, sq]
  have hsplit := Finset.sum_add_sum_compl S (fun z => (projU K *ᵥ extF S) z ^ 2)
  linarith only [hsplit, htot, hS_sum, hE_sum]

/-- **`C_*(a', F) = D_*(W, a') = DG`** (`sevenGram 3 5`) at every finite field. -/
theorem gramCStar_condA_F_eq_sevenGram_D_G (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hS : S.Nonempty) (v : ↥(Sᶜ) → ℝ)
    (δ : ℝ) (N : Option K × Option K → ℝ) :
    gramCStar univ (extBias S) (extProjW S) (condA S) v 1 3 = sevenGram S δ N 3 5 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hS.card_pos
  have hp : (0 : ℝ) < p := by positivity
  have hsn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn.le
  have hsp : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp.le
  rw [gramCStar_apply]
  simp only [exteriorGramRow, cons_val_one, cons_val_three, head_cons, tail_cons,
    sevenGram, of_apply, sevenVec, Fin.isValue, cons_val', cons_val_fin_one, cons_val_zero,
    Matrix.cons_val, sum_product, ← Finset.sum_coe_sort (Sᶜ)]
  simp_rw [condA_eq_sum_ext hq hc hS, Finset.sum_mul]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hz : z.val ∉ S := mem_compl.mp z.property
  have hu : u.val ∉ S := mem_compl.mp u.property
  simp only [extBias, extProjW, extW_of_not_mem hS hz, extW_of_not_mem hS hu, projU,
    Matrix.smul_apply, smul_eq_mul, pairD, pairG, biasSq]
  calc 1 / Real.sqrt p * C z.val u.val * (bf u.val ^ 2 * (Real.sqrt n / Real.sqrt p * bf u.val)) *
        (bf z.val ^ 2 * (Real.sqrt n / Real.sqrt p * bf z.val))
      = (Real.sqrt n * Real.sqrt n) / (Real.sqrt p * (Real.sqrt p * Real.sqrt p)) *
          (C z.val u.val * bf z.val ^ 3 * bf u.val ^ 3) := by ring
    _ = n / (Real.sqrt p * p) * (C z.val u.val * bf z.val ^ 3 * bf u.val ^ 3) := by rw [hsn, hsp]
    _ = bf z.val ^ 2 * bf u.val ^ 2 * (n / Real.sqrt p * C z.val u.val * (bf z.val * bf u.val)) /
          p := by ring

/-- **`C_*(v', F) = D_*(W, v') = BC'`** (`sevenGram 1 2`) at every finite field. -/
theorem gramCStar_condV_F_eq_sevenGram_B_C' (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hS : S.Nonempty) (a : ↥(Sᶜ) → ℝ)
    (δ : ℝ) (N : Option K × Option K → ℝ) :
    gramCStar univ (extBias S) (extProjW S) a (FinalConcreteBoxes.condV S) 2 3 =
      sevenGram S δ N 1 2 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hS.card_pos
  have hp : (0 : ℝ) < p := by positivity
  have hsn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn.le
  have hsp : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp.le
  rw [gramCStar_apply]
  simp only [exteriorGramRow, cons_val_two, cons_val_three, head_cons, tail_cons,
    sevenGram, of_apply, sevenVec, Fin.isValue, cons_val', cons_val_fin_one, cons_val_zero,
    cons_val_one, sum_product, ← Finset.sum_coe_sort (Sᶜ)]
  simp_rw [condV_eq hq hc hS, Finset.sum_mul]
  have hsym : ∑ z : ↥(Sᶜ), ∑ u : ↥(Sᶜ),
      projU K z.val u.val * h z.val u.val ^ 2 * extProjW S u *
        (extBias S z ^ 2 * extProjW S z) =
      ∑ z : ↥(Sᶜ), ∑ u : ↥(Sᶜ),
      projU K z.val u.val * h z.val u.val ^ 2 * extProjW S z * extProjW S u *
        ((d z.val + d u.val) / 2) := by
    have hswap : ∑ z : ↥(Sᶜ), ∑ u : ↥(Sᶜ),
        projU K z.val u.val * h z.val u.val ^ 2 * extProjW S z * extProjW S u * d u.val =
        ∑ z : ↥(Sᶜ), ∑ u : ↥(Sᶜ),
        projU K z.val u.val * h z.val u.val ^ 2 * extProjW S z * extProjW S u * d z.val := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => ?_
      rw [(projU_isSymm hq).apply u.val z.val, corr_symm u.val z.val]
      ring
    have hsplit : ∑ z : ↥(Sᶜ), ∑ u : ↥(Sᶜ),
        projU K z.val u.val * h z.val u.val ^ 2 * extProjW S z * extProjW S u *
          ((d z.val + d u.val) / 2) =
        ((∑ z : ↥(Sᶜ), ∑ u : ↥(Sᶜ),
            projU K z.val u.val * h z.val u.val ^ 2 * extProjW S z * extProjW S u * d z.val) +
          ∑ z : ↥(Sᶜ), ∑ u : ↥(Sᶜ),
            projU K z.val u.val * h z.val u.val ^ 2 * extProjW S z * extProjW S u * d u.val) /
          2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [hsplit, hswap]
    have hl : ∑ z : ↥(Sᶜ), ∑ u : ↥(Sᶜ),
        projU K z.val u.val * h z.val u.val ^ 2 * extProjW S u *
          (extBias S z ^ 2 * extProjW S z) =
        ∑ z : ↥(Sᶜ), ∑ u : ↥(Sᶜ),
        projU K z.val u.val * h z.val u.val ^ 2 * extProjW S z * extProjW S u * d z.val :=
      Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => by
        simp only [extBias, biasSq]; ring
    rw [hl]
    ring
  rw [hsym, Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hz : z.val ∉ S := mem_compl.mp z.property
  have hu : u.val ∉ S := mem_compl.mp u.property
  simp only [extProjW, extW_of_not_mem hS hz, extW_of_not_mem hS hu, projU,
    Matrix.smul_apply, smul_eq_mul, pairB, pairC']
  calc 1 / Real.sqrt p * C z.val u.val * h z.val u.val ^ 2 *
        (Real.sqrt n / Real.sqrt p * bf z.val) * (Real.sqrt n / Real.sqrt p * bf u.val) *
        ((d z.val + d u.val) / 2)
      = (Real.sqrt n * Real.sqrt n) / (Real.sqrt p * (Real.sqrt p * Real.sqrt p)) *
          (C z.val u.val * h z.val u.val ^ 2 * bf z.val * bf u.val * ((d z.val + d u.val) / 2)) :=
        by ring
    _ = n / (Real.sqrt p * p) *
          (C z.val u.val * h z.val u.val ^ 2 * bf z.val * bf u.val * ((d z.val + d u.val) / 2)) :=
        by rw [hsn, hsp]
    _ = bf z.val * bf u.val * h z.val u.val *
          (n / Real.sqrt p * C z.val u.val * h z.val u.val * ((d z.val + d u.val) / 2)) / p :=
        by ring

end ConcreteColumns

/-! ## Concrete seventh vector `N` and finite-field identities for `sevenGram` -/

section ConcreteSevenVectors

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] (S : Finset (Option K))

local notation "p" => (Fintype.card K : ℝ)
local notation "n" => (S.card : ℝ)
local notation "bf" => cliqueBias K S
local notation "h" => cliqueCorrH K S
local notation "C" => projConfR K
local notation "d" => biasSq S

/-- The conjugated exterior bias operator `B_f = U diag(f² · 1_E) U` of Lemma `lem:comm`. -/
def pairBf (z u : Option K) : ℝ := ∑ w ∈ Sᶜ, projU K z w * d w * projU K w u

/-- The concrete seventh vector `N = n diag(f) B_f diag(f)` of Appendix E (`app:projections`). -/
def pairN (t : Option K × Option K) : ℝ := n * bf t.1 * pairBf S t.1 t.2 * bf t.2

/-- The exterior pairing `BG = (1 / p) ∑_{E²} B · G` (trace behind slot `3`, `Z`). -/
def traceBG : ℝ := (∑ t ∈ Sᶜ ×ˢ Sᶜ, pairB S t * pairG S t) / p

/-- The exterior pairing `DG = (1 / p) ∑_{E²} D · G` (trace behind slot `10`, `Z₀`). -/
def traceDG : ℝ := (∑ t ∈ Sᶜ ×ˢ Sᶜ, pairD S t * pairG S t) / p

variable {S}

theorem sevenGram_B_G (δ : ℝ) (N : Option K × Option K → ℝ) :
    sevenGram S δ N 1 5 = traceBG S := by
  simp [sevenGram, sevenVec, traceBG]

theorem sevenGram_D_G (δ : ℝ) (N : Option K × Option K → ℝ) :
    sevenGram S δ N 3 5 = traceDG S := by
  simp [sevenGram, sevenVec, traceDG]

/-- `BE' = C'D` identically at every finite field (pointwise by `sixGram_BE_eq_CD`). -/
theorem sevenGram_B_E'_eq_C'_D (δ : ℝ) (N : Option K × Option K → ℝ) :
    sevenGram S δ N 1 4 = sevenGram S δ N 2 3 := by
  simp only [sevenGram, of_apply, sevenVec, Fin.isValue, cons_val', cons_val_fin_one,
    cons_val_zero, Matrix.cons_val, cons_val_one]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [pairB, pairE', pairC', pairD, biasSq]
  ring

/-- Exact exterior row energy of `h²`:
`∑_{u ∉ S} h_{zu}² = (p - 1) / n - ((n - 1)² - 1) / n · d_z`. -/
theorem sum_ext_corr_sq_eq (hq : Fintype.card K % 4 = 1) (hs : S.Nonempty)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → C a b = 1) {z : Option K} (hz : z ∉ S) :
    ∑ u ∈ Sᶜ, h z u ^ 2 = (p - 1) / n - ((n - 1) ^ 2 - 1) / n * d z := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hs.card_pos
  have hp : (0 : ℝ) < p := by positivity
  have hc1 := sum_ext_centered_h_sq hq hs hc hz
  have hf1 := sum_ext_h_mul_f hq hs hc z
  have hm1 := moment_one hq hs hc
  rw [← compl_eq_univ_sdiff] at hc1 hf1
  have hsumd : ∑ u ∈ Sᶜ, d u = (p - (n - 1) ^ 2) / n := by
    simp only [moment, pow_one, cliqueCp, div_pow, Real.sq_sqrt hp.le] at hm1
    have := congrArg (fun x => p / n * x) hm1
    field_simp at this ⊢
    linarith only [this]
  have hexp : ∑ u ∈ Sᶜ, centeredH K S z u ^ 2 =
      (∑ u ∈ Sᶜ, h z u ^ 2) - 2 * bf z * (∑ u ∈ Sᶜ, h z u * bf u) + d z * ∑ u ∈ Sᶜ, d u := by
    simp only [centeredH, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.mul_sum, biasSq]
    refine congrArg₂ (· + ·) (congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun u _ => by ring))
      (Finset.sum_congr rfl fun u _ => by ring)
  rw [hc1, hf1, hsumd] at hexp
  have hfd : 2 * bf z * ((p - (n - 1) ^ 2) / n * bf z) =
      2 * ((p - (n - 1) ^ 2) / n) * d z := by
    simp only [biasSq]; ring
  rw [hfd] at hexp
  have hsub : (p - 1) / n * (1 - bf z ^ 2) + (p - (n - 1) ^ 2) / n * d z =
      (p - 1) / n - ((n - 1) ^ 2 - 1) / n * d z := by
    simp only [biasSq]
    field_simp
    ring
  linarith only [hexp, hsub]

/-- **`C'C'` at every finite field:**
`sevenGram 2 2 = ((1 - 1 / p) H₄ + (n² / p) BB - (c_p² - 1 / p) H₆) / 2 - (n / p) H₄`. -/
theorem sevenGram_C'_C' (hq : Fintype.card K % 4 = 1) (hs : S.Nonempty)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → C a b = 1) (δ : ℝ) (N : Option K × Option K → ℝ) :
    sevenGram S δ N 2 2 =
      ((1 - 1 / p) * moment S 2 + n ^ 2 / p * BB S - (cliqueCp S ^ 2 - 1 / p) * moment S 3) / 2 -
        n / p * moment S 2 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hs.card_pos
  have hp : (0 : ℝ) < p := by positivity
  have hr : (n / Real.sqrt p) ^ 2 = n ^ 2 / p := by rw [div_pow, Real.sq_sqrt hp.le]
  simp only [sevenGram, of_apply, sevenVec, Fin.isValue, cons_val', cons_val_fin_one,
    cons_val_zero, Matrix.cons_val, cons_val_one, sum_product]
  have hterm (z u : Option K) : pairC' S (z, u) * pairC' S (z, u) =
      n ^ 2 / p * (C z u ^ 2 * (h z u ^ 2 * ((d z + d u) / 2) ^ 2)) := by
    simp only [pairC', ← hr]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_conf_sq_mul hq (fun z u => h z u ^ 2 * ((d z + d u) / 2) ^ 2)]
  have hdiag : ∑ z ∈ Sᶜ, h z z ^ 2 * ((d z + d z) / 2) ^ 2 = ∑ z ∈ Sᶜ, d z ^ 2 :=
    Finset.sum_congr rfl fun z hz => by
      rw [corr_self_of_not_mem hq hs (mem_compl.mp hz)]; ring
  have hrow : ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, h z u ^ 2 * d z ^ 2 =
      (p - 1) / n * (∑ z ∈ Sᶜ, d z ^ 2) - ((n - 1) ^ 2 - 1) / n * ∑ z ∈ Sᶜ, d z ^ 3 := by
    have h1 : ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, h z u ^ 2 * d z ^ 2 =
        ∑ z ∈ Sᶜ, d z ^ 2 * ∑ u ∈ Sᶜ, h z u ^ 2 :=
      Finset.sum_congr rfl fun z _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have h2 : ∑ z ∈ Sᶜ, d z ^ 2 * ∑ u ∈ Sᶜ, h z u ^ 2 =
        ∑ z ∈ Sᶜ, (d z ^ 2 * ((p - 1) / n) - d z ^ 2 * (((n - 1) ^ 2 - 1) / n * d z)) :=
      Finset.sum_congr rfl fun z hz => by
        rw [sum_ext_corr_sq_eq hq hs hc (mem_compl.mp hz), mul_sub]
    rw [h1, h2, Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun _ _ => by ring)
      (Finset.sum_congr rfl fun _ _ => by ring)
  have hcol : ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, h z u ^ 2 * d u ^ 2 =
      ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, h z u ^ 2 * d z ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => by rw [corr_symm]
  have hmix : ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, h z u ^ 2 * (d z * d u) = p * BB S := by
    rw [BB, mul_div_cancel₀ _ hp.ne']
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => by
      simp only [biasSq]; ring
  have hfull : ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, h z u ^ 2 * ((d z + d u) / 2) ^ 2 =
      ((∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, h z u ^ 2 * d z ^ 2) + (∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, h z u ^ 2 * d u ^ 2) +
        2 * ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, h z u ^ 2 * (d z * d u)) / 4 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [hfull, hcol, hrow, hmix, hdiag]
  simp only [moment, cliqueCp, div_pow, Real.sq_sqrt hp.le]
  field_simp
  ring

/-- **`C'E'` at every finite field:**
`sevenGram 2 4 = ((1 - c_p²) H₆ + (n² / p) BD) / 2 - (n / p) H₆`. -/
theorem sevenGram_C'_E' (hq : Fintype.card K % 4 = 1) (hs : S.Nonempty)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → C a b = 1) (δ : ℝ) (N : Option K × Option K → ℝ) :
    sevenGram S δ N 2 4 =
      ((1 - cliqueCp S ^ 2) * moment S 3 + n ^ 2 / p * BD S) / 2 - n / p * moment S 3 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hs.card_pos
  have hp : (0 : ℝ) < p := by positivity
  have hr : (n / Real.sqrt p) ^ 2 = n ^ 2 / p := by rw [div_pow, Real.sq_sqrt hp.le]
  simp only [sevenGram, of_apply, sevenVec, Fin.isValue, cons_val', cons_val_fin_one,
    cons_val_zero, Matrix.cons_val, cons_val_one, sum_product]
  have hterm (z u : Option K) : pairC' S (z, u) * pairE' S (z, u) =
      n ^ 2 / p * (C z u ^ 2 * (h z u * bf z * bf u * ((d z + d u) / 2) ^ 2)) := by
    simp only [pairC', pairE', ← hr]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_conf_sq_mul hq (fun z u => h z u * bf z * bf u * ((d z + d u) / 2) ^ 2)]
  have hdiag : ∑ z ∈ Sᶜ, h z z * bf z * bf z * ((d z + d z) / 2) ^ 2 = ∑ z ∈ Sᶜ, d z ^ 3 :=
    Finset.sum_congr rfl fun z hz => by
      rw [corr_self_of_not_mem hq hs (mem_compl.mp hz), biasSq]; ring
  have hrow : ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, h z u * bf z * bf u * d z ^ 2 =
      (p - (n - 1) ^ 2) / n * ∑ z ∈ Sᶜ, d z ^ 3 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hf1 := sum_ext_h_mul_f hq hs hc z
    rw [← compl_eq_univ_sdiff] at hf1
    have he : ∑ u ∈ Sᶜ, h z u * bf z * bf u * d z ^ 2 =
        bf z * d z ^ 2 * ∑ u ∈ Sᶜ, h z u * bf u := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
    rw [he, hf1, biasSq]
    ring
  have hcol : ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, h z u * bf z * bf u * d u ^ 2 =
      ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, h z u * bf z * bf u * d z ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => by rw [corr_symm]; ring
  have hmix : ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, h z u * bf z * bf u * (d z * d u) = p * BD S := by
    rw [BD, mul_div_cancel₀ _ hp.ne']
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => by ring
  have hfull : ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, h z u * bf z * bf u * ((d z + d u) / 2) ^ 2 =
      ((∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, h z u * bf z * bf u * d z ^ 2) +
        (∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, h z u * bf z * bf u * d u ^ 2) +
        2 * ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, h z u * bf z * bf u * (d z * d u)) / 4 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [hfull, hcol, hrow, hmix, hdiag]
  simp only [moment, cliqueCp, div_pow, Real.sq_sqrt hp.le]
  field_simp
  ring

/-- **`E'E'` at every finite field:**
`sevenGram 4 4 = (H₂ H₆ + H₄²) / 2 - (n / p) H₈`. -/
theorem sevenGram_E'_E' (hq : Fintype.card K % 4 = 1) (hs : S.Nonempty) (δ : ℝ)
    (N : Option K × Option K → ℝ) :
    sevenGram S δ N 4 4 =
      (moment S 1 * moment S 3 + moment S 2 ^ 2) / 2 - n / p * moment S 4 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hs.card_pos
  have hp : (0 : ℝ) < p := by positivity
  have hr : (n / Real.sqrt p) ^ 2 = n ^ 2 / p := by rw [div_pow, Real.sq_sqrt hp.le]
  simp only [sevenGram, of_apply, sevenVec, Fin.isValue, cons_val', cons_val_fin_one,
    cons_val_zero, Matrix.cons_val, cons_val_one, sum_product]
  have hterm (z u : Option K) : pairE' S (z, u) * pairE' S (z, u) =
      n ^ 2 / p * (C z u ^ 2 * (d z * d u * ((d z + d u) / 2) ^ 2)) := by
    simp only [pairE', biasSq, ← hr]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_conf_sq_mul hq (fun z u => d z * d u * ((d z + d u) / 2) ^ 2)]
  have hdiag : ∑ z ∈ Sᶜ, d z * d z * ((d z + d z) / 2) ^ 2 = ∑ z ∈ Sᶜ, d z ^ 4 :=
    Finset.sum_congr rfl fun z _ => by ring
  have hfull : ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, d z * d u * ((d z + d u) / 2) ^ 2 =
      ((∑ z ∈ Sᶜ, d z ^ 3) * (∑ u ∈ Sᶜ, d u) + (∑ z ∈ Sᶜ, d z ^ 2) ^ 2) / 2 := by
    have h1 (z u : Option K) : d z * d u * ((d z + d u) / 2) ^ 2 =
        (d z ^ 3 * d u + d z * d u ^ 3 + 2 * (d z ^ 2 * d u ^ 2)) / 4 := by ring
    simp_rw [h1]
    simp only [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [hfull, hdiag]
  simp only [moment, pow_one]
  field_simp

/-- **`AA ≤ rankRemainder S (lowRows S δ)`** at every finite field. -/
theorem sevenGram_A_A_le (hq : Fintype.card K % 4 = 1) (hn : 2 ≤ S.card)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → C a b = 1) (δ : ℝ) (N : Option K × Option K → ℝ) :
    sevenGram S δ N 0 0 ≤ rankRemainder S (lowRows S δ) := by
  have hp : (0 : ℝ) < p := by positivity
  simp only [sevenGram, of_apply, sevenVec, cons_val_zero]
  rw [sum_cutA_mul]
  have h1 := ext_h_subtraction hq hn hc (E := lowRows S δ)
    (disjoint_left.mpr fun z hz => mem_compl.mp (mem_filter.mp hz).1)
  have hsub : omega S δ = (Sᶜ ×ˢ Sᶜ) \ (lowRows S δ ×ˢ lowRows S δ) := rfl
  have hsq : ∑ t ∈ omega S δ, overlap S t.1 t.2 * cutA S δ t =
      ∑ t ∈ (Sᶜ ×ˢ Sᶜ) \ (lowRows S δ ×ˢ lowRows S δ), (h t.1 t.2 ^ 2 - n⁻¹) ^ 2 := by
    rw [hsub]
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [cutA, hsub, ht, ite_true, overlap, sq]
  rw [hsq, rankRemainder, ← mul_div_assoc, ← sub_div]
  exact div_le_div_of_nonneg_right h1 hp.le

/-- **`DN = Y₁₁`** identically at every finite field for the concrete seventh vector `pairN`. -/
theorem sevenGram_D_pairN (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hS : S.Nonempty) (δ : ℝ) :
    sevenGram S δ (pairN S) 3 6 = Y₁₁ S := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hS.card_pos
  have hp : (0 : ℝ) < p := by positivity
  simp only [sevenGram, of_apply, sevenVec, Fin.isValue, cons_val', cons_val_fin_one,
    cons_val_zero, Matrix.cons_val, cons_val_one, sum_product, pairD, pairN, pairBf]
  have ha (w : Option K) (hw : w ∈ Sᶜ) :
      (𝔼 j : S, 𝔼 i : S, LastCross.R S i j w) =
        Real.sqrt n / Real.sqrt p * ∑ z ∈ Sᶜ, projU K w z * bf z ^ 3 := by
    have h1 := condA_eq_sum_ext hq hc hS ⟨w, hw⟩
    rw [Finset.mul_sum, ← Finset.sum_coe_sort (Sᶜ)]
    refine h1.trans (Finset.sum_congr rfl fun z _ => ?_)
    rw [extProjW, extBias, extW_of_not_mem hS (mem_compl.mp z.property)]
    ring
  rw [Y₁₁]
  have hrhs : ∑ w ∈ Sᶜ, d w * (𝔼 j : S, 𝔼 i : S, LastCross.R S i j w) ^ 2 =
      (∑ w ∈ Sᶜ, ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ,
        d w * (n * (projU K z w * projU K w u * (bf z ^ 3 * bf u ^ 3)))) / p := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [ha w hw, mul_pow, div_pow, Real.sq_sqrt hn.le, Real.sq_sqrt hp.le, sq (Finset.sum _ _),
      Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [(projU_isSymm hq).apply z w]
    ring
  rw [hrhs]
  congr 1
  have hlhs : ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ,
      d z * d u * (n * bf z * (∑ w ∈ Sᶜ, projU K z w * d w * projU K w u) * bf u) =
      ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, ∑ w ∈ Sᶜ,
        d w * (n * (projU K z w * projU K w u * (bf z ^ 3 * bf u ^ 3))) := by
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [biasSq]
    ring
  rw [hlhs]
  exact sum_comm_three (Sᶜ) _

/-- **`BN = t₃`** identically at every finite field for the concrete seventh vector `pairN`. -/
theorem sevenGram_B_pairN (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hS : S.Nonempty) (δ : ℝ) :
    sevenGram S δ (pairN S) 1 6 = t₃ S := by
  let _ : Nonempty S := hS.to_subtype
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hS.card_pos
  have hp : (0 : ℝ) < p := by positivity
  have hcard : (Fintype.card S : ℝ) = n := by rw [Fintype.card_coe]
  have hf (z : Option K) : (𝔼 i : S, C z i.val) = bf z := by
    rw [Fintype.expect_eq_sum_div_card, hcard, cliqueBias, div_eq_inv_mul,
      Finset.sum_coe_sort S (fun a => C z a)]
  have hh (z u : Option K) : h z u = 𝔼 j : S, C z j.val * C u j.val := by
    rw [Fintype.expect_eq_sum_div_card, hcard, cliqueCorrH, div_eq_inv_mul,
      Finset.sum_coe_sort S (fun a => C z a * C u a)]
  have hmean (w : Option K) (j : S) :
      (𝔼 i : S, LastCross.R S i j w) =
        Real.sqrt n / Real.sqrt p * ∑ z ∈ Sᶜ, projU K w z * C z j.val * d z := by
    simp only [LastCross.R, Matrix.mulVec, dotProduct, Pi.mul_apply]
    rw [Finset.expect_sum_comm, ← Finset.sum_subset (subset_univ (Sᶜ)) fun z _ hz => by
        simp [extW_eq_zero_on_clique hq hc (by simpa using hz)], Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hz' : z ∉ S := mem_compl.mp hz
    have h1 (i : S) : projU K w z *
        (LastCross.sign S i.val z * LastCross.sign S j.val z * extW S z) =
        projU K w z * C z j.val * extW S z * C z i.val := by
      simp only [LastCross.sign, hz', ite_false]; ring
    simp_rw [h1, ← Finset.mul_expect, hf, extW_of_not_mem hS hz', biasSq]
    ring
  rw [t₃]
  have hrhs : ∑ w ∈ Sᶜ, d w * (𝔼 j : S, (𝔼 i : S, LastCross.R S i j w) ^ 2) =
      (∑ w ∈ Sᶜ, ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ,
        d w * (n * (projU K z w * projU K w u * (d z * d u * h z u)))) / p := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hsq (j : S) : d w * (𝔼 i : S, LastCross.R S i j w) ^ 2 =
        ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ,
          d w * (n * (projU K z w * projU K w u * (d z * d u))) / p *
            (C z j.val * C u j.val) := by
      rw [hmean, mul_pow, div_pow, Real.sq_sqrt hn.le, Real.sq_sqrt hp.le, sq (Finset.sum _ _),
        Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [(projU_isSymm hq).apply z w]
      ring
    rw [Finset.mul_expect]
    simp_rw [hsq]
    rw [Finset.expect_sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.expect_sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.mul_expect, ← hh]
    ring
  rw [hrhs]
  simp only [sevenGram, of_apply, sevenVec, Fin.isValue, cons_val', cons_val_fin_one,
    cons_val_zero, Matrix.cons_val, cons_val_one, sum_product, pairB, pairN, pairBf]
  congr 1
  have hlhs : ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ,
      bf z * bf u * h z u * (n * bf z * (∑ w ∈ Sᶜ, projU K z w * d w * projU K w u) * bf u) =
      ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, ∑ w ∈ Sᶜ,
        d w * (n * (projU K z w * projU K w u * (d z * d u * h z u))) := by
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [biasSq]
    ring
  rw [hlhs]
  exact sum_comm_three (Sᶜ) _

/-- The uncentered full exterior sum `(1 / p) ∑_{E²} h² N` is identically `P₀`. -/
theorem sum_h_sq_mul_pairN (hq : Fintype.card K % 4 = 1) (hs : S.Nonempty) :
    (∑ t ∈ Sᶜ ×ˢ Sᶜ, h t.1 t.2 ^ 2 * pairN S t) / p = P₀ S := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hs.card_pos
  have hp : (0 : ℝ) < p := by positivity
  have hsn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn.le
  have hsp : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp.le
  rw [P₀, sum_product]
  have hlhs : (∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, h z u ^ 2 * pairN S (z, u)) / p =
      (∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, ∑ w ∈ Sᶜ,
        h z u ^ 2 * (n * bf z * (projU K z w * d w * projU K w u) * bf u)) / p := by
    congr 1
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => ?_
    simp only [pairN, pairBf, Finset.mul_sum, Finset.sum_mul]
  rw [hlhs, sum_comm_three (Sᶜ), Finset.sum_div]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [powerRow_eq, holderRow, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [extW_of_not_mem hs (mem_compl.mp hz), extW_of_not_mem hs (mem_compl.mp hu)]
  have hsym : projU K w u = projU K u w := (projU_isSymm hq).apply u w
  rw [hsym]
  calc h z u ^ 2 * (n * bf z * (projU K z w * d w * projU K u w) * bf u) / p
      = n / p * (d w * bf z * bf u * h z u ^ 2 * projU K z w * projU K u w) := by ring
    _ = (Real.sqrt n * Real.sqrt n) / (Real.sqrt p * Real.sqrt p) *
          (d w * bf z * bf u * h z u ^ 2 * projU K z w * projU K u w) := by rw [hsn, hsp]
    _ = d w * (Real.sqrt n / Real.sqrt p * bf z * (Real.sqrt n / Real.sqrt p * bf u) *
          h z u ^ 2 * projU K z w * projU K u w) := by ring

/-- The full exterior total of `pairN`: `(n⁻¹ / p) ∑_{E²} N = c_p² H₄ / n`. -/
theorem sum_pairN_eq (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hs : S.Nonempty) :
    n⁻¹ * (∑ t ∈ Sᶜ ×ˢ Sᶜ, pairN S t) / p = cliqueCp S ^ 2 * moment S 2 / n := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hs.card_pos
  have hp : (0 : ℝ) < p := by positivity
  have hrow (w : Option K) (hw : w ∈ Sᶜ) :
      ∑ z ∈ Sᶜ, projU K w z * bf z = -cliqueCp S * bf w := by
    have h1 := projU_extW_of_not_mem hq (S := S) (mem_compl.mp hw)
    rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset (subset_univ (Sᶜ)) fun z _ hz => by
        rw [extW_eq_zero_on_clique hq hc (by simpa using hz), mul_zero],
      extW_of_not_mem hs (mem_compl.mp hw)] at h1
    have h2 : ∑ z ∈ Sᶜ, projU K w z * extW S z =
        Real.sqrt n / Real.sqrt p * ∑ z ∈ Sᶜ, projU K w z * bf z := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z hz => by rw [extW_of_not_mem hs (mem_compl.mp hz)]; ring
    rw [h2] at h1
    have hpos : Real.sqrt n / Real.sqrt p ≠ 0 := by positivity
    apply mul_left_cancel₀ hpos
    linarith only [h1]
  rw [sum_product]
  have h1 : ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, pairN S (z, u) =
      n * ∑ w ∈ Sᶜ, d w * (∑ z ∈ Sᶜ, projU K w z * bf z) ^ 2 := by
    have hl : ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, pairN S (z, u) =
        ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, ∑ w ∈ Sᶜ,
          n * (d w * (projU K w z * bf z * (projU K w u * bf u))) := by
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => ?_
      simp only [pairN, pairBf, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [(projU_isSymm hq).apply z w]
      ring
    rw [hl, sum_comm_three (Sᶜ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [sq (Finset.sum _ _), Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [h1, Finset.sum_congr rfl fun w hw => by rw [hrow w hw], moment]
  simp only [mul_pow, neg_sq]
  have hd : ∑ w ∈ Sᶜ, d w * (cliqueCp S ^ 2 * bf w ^ 2) = cliqueCp S ^ 2 * ∑ w ∈ Sᶜ, d w ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by simp only [biasSq]; ring
  rw [hd]
  field_simp

/-- Row bound for `B_f = U diag(d · 1_E) U`: `∑_{u ∉ S} (B_f)_{zu}² ≤ H₄ / n`. -/
theorem sum_pairBf_sq_le (hq : Fintype.card K % 4 = 1) (hs : S.Nonempty) (z : Option K) :
    ∑ u ∈ Sᶜ, pairBf S z u ^ 2 ≤ moment S 2 / n := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hs.card_pos
  have hp : (0 : ℝ) < p := by positivity
  let x : Option K → ℝ := fun w => if w ∈ Sᶜ then projU K z w * d w else 0
  have hbf (u : Option K) : pairBf S z u = (projU K *ᵥ x) u := by
    rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset (subset_univ (Sᶜ)) fun w _ hw => by
        simp only [x, ite_eq_right hw, mul_zero]]
    refine Finset.sum_congr rfl fun w hw => ?_
    simp only [x, ite_eq_left hw, (projU_isSymm hq).apply u w]
    ring
  have hparseval : ∑ u, pairBf S z u ^ 2 = ∑ w ∈ Sᶜ, projU K z w ^ 2 * d w ^ 2 := by
    have hd := dotProduct_projU_mulVec hq x x
    simp only [dotProduct, ← sq] at hd
    rw [Finset.sum_congr rfl fun u _ => by rw [hbf u], hd,
      ← Finset.sum_subset (subset_univ (Sᶜ)) fun w _ hw => by
        simp only [x, ite_eq_right hw, zero_pow two_ne_zero]]
    exact Finset.sum_congr rfl fun w hw => by simp only [x, ite_eq_left hw, mul_pow]
  calc ∑ u ∈ Sᶜ, pairBf S z u ^ 2
      ≤ ∑ u, pairBf S z u ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    _ = ∑ w ∈ Sᶜ, projU K z w ^ 2 * d w ^ 2 := hparseval
    _ ≤ ∑ w ∈ Sᶜ, (1 / p) * d w ^ 2 := Finset.sum_le_sum fun w _ => by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [projU_sq hq]
        split_ifs
        · exact div_le_div_of_nonneg_right zero_le_one hp.le
        · exact le_rfl
    _ = moment S 2 / n := by
        rw [← Finset.mul_sum, moment]
        field_simp

/-- Squared norm of `pairN` on the small-bias square `L × L`:
`(1 / p) ∑_{L × L} N² ≤ δ² H₄ H₂`. -/
theorem sum_lowRows_pairN_sq_le (hq : Fintype.card K % 4 = 1) (hs : S.Nonempty) (δ : ℝ) :
    (∑ t ∈ lowRows S δ ×ˢ lowRows S δ, pairN S t ^ 2) / p ≤
      δ ^ 2 * moment S 2 * moment S 1 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hs.card_pos
  have hp : (0 : ℝ) < p := by positivity
  have hl : lowRows S δ ⊆ Sᶜ := filter_subset _ _
  have hd_le (u : Option K) (hu : u ∈ lowRows S δ) : d u ≤ δ ^ 2 := by
    rw [biasSq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (mem_filter.mp hu).2 2
  rw [sum_product]
  have h1 : ∑ z ∈ lowRows S δ, ∑ u ∈ lowRows S δ, pairN S (z, u) ^ 2 ≤
      n ^ 2 * δ ^ 2 * (moment S 2 / n) * ∑ z ∈ Sᶜ, d z := by
    calc ∑ z ∈ lowRows S δ, ∑ u ∈ lowRows S δ, pairN S (z, u) ^ 2
        = ∑ z ∈ lowRows S δ, n ^ 2 * d z * ∑ u ∈ lowRows S δ, d u * pairBf S z u ^ 2 := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ => by simp only [pairN, biasSq]; ring
      _ ≤ ∑ z ∈ lowRows S δ, n ^ 2 * d z * (δ ^ 2 * (moment S 2 / n)) := by
          refine Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          calc ∑ u ∈ lowRows S δ, d u * pairBf S z u ^ 2
              ≤ ∑ u ∈ lowRows S δ, δ ^ 2 * pairBf S z u ^ 2 :=
                Finset.sum_le_sum fun u hu =>
                  mul_le_mul_of_nonneg_right (hd_le u hu) (sq_nonneg _)
            _ = δ ^ 2 * ∑ u ∈ lowRows S δ, pairBf S z u ^ 2 := (Finset.mul_sum _ _ _).symm
            _ ≤ δ ^ 2 * ∑ u ∈ Sᶜ, pairBf S z u ^ 2 :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum_of_subset_of_nonneg hl fun _ _ _ => sq_nonneg _) (sq_nonneg _)
            _ ≤ δ ^ 2 * (moment S 2 / n) :=
                mul_le_mul_of_nonneg_left (sum_pairBf_sq_le hq hs z) (sq_nonneg _)
      _ = n ^ 2 * δ ^ 2 * (moment S 2 / n) * ∑ z ∈ lowRows S δ, d z := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ n ^ 2 * δ ^ 2 * (moment S 2 / n) * ∑ z ∈ Sᶜ, d z :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hl fun _ _ _ => sq_nonneg _)
            (mul_nonneg (by positivity) (div_nonneg (moment_nonneg hq 2) hn.le))
  refine (div_le_div_of_nonneg_right h1 hp.le).trans_eq ?_
  simp only [moment, pow_one]
  field_simp

/-- Squared norm of `pairB` on the small-bias square `L × L`:
`(1 / p) ∑_{L × L} B² ≤ δ² (p / n²) H₂`. -/
theorem sum_lowRows_pairB_sq_le (hq : Fintype.card K % 4 = 1) (hs : S.Nonempty) (δ : ℝ) :
    (∑ t ∈ lowRows S δ ×ˢ lowRows S δ, pairB S t ^ 2) / p ≤
      δ ^ 2 * (p / n ^ 2) * moment S 1 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hs.card_pos
  have hp : (0 : ℝ) < p := by positivity
  have hl : lowRows S δ ⊆ Sᶜ := filter_subset _ _
  have hd_le (u : Option K) (hu : u ∈ lowRows S δ) : d u ≤ δ ^ 2 := by
    rw [biasSq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (mem_filter.mp hu).2 2
  rw [sum_product]
  have h1 : ∑ z ∈ lowRows S δ, ∑ u ∈ lowRows S δ, pairB S (z, u) ^ 2 ≤
      δ ^ 2 * (p / n) * ∑ z ∈ Sᶜ, d z := by
    calc ∑ z ∈ lowRows S δ, ∑ u ∈ lowRows S δ, pairB S (z, u) ^ 2
        = ∑ z ∈ lowRows S δ, d z * ∑ u ∈ lowRows S δ, d u * h z u ^ 2 := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ => by simp only [pairB, biasSq]; ring
      _ ≤ ∑ z ∈ lowRows S δ, d z * (δ ^ 2 * (p / n)) := by
          refine Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          calc ∑ u ∈ lowRows S δ, d u * h z u ^ 2
              ≤ ∑ u ∈ lowRows S δ, δ ^ 2 * h z u ^ 2 :=
                Finset.sum_le_sum fun u hu =>
                  mul_le_mul_of_nonneg_right (hd_le u hu) (sq_nonneg _)
            _ = δ ^ 2 * ∑ u ∈ lowRows S δ, h z u ^ 2 := (Finset.mul_sum _ _ _).symm
            _ ≤ δ ^ 2 * ∑ u ∈ Sᶜ, h z u ^ 2 :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum_of_subset_of_nonneg hl fun _ _ _ => sq_nonneg _) (sq_nonneg _)
            _ ≤ δ ^ 2 * (p / n) :=
                mul_le_mul_of_nonneg_left (sum_ext_corr_sq_le hq hs (mem_compl.mp (hl hz)))
                  (sq_nonneg _)
      _ = δ ^ 2 * (p / n) * ∑ z ∈ lowRows S δ, d z := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ δ ^ 2 * (p / n) * ∑ z ∈ Sᶜ, d z :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hl fun _ _ _ => sq_nonneg _) (by positivity)
  refine (div_le_div_of_nonneg_right h1 hp.le).trans_eq ?_
  simp only [moment, pow_one]
  field_simp

/-- The commutator inequality of Lemma `lem:comm` at every finite field:
for symmetric `D₀`, `Bf`, `P` with `P² = P` and `Bf P = 0`,
`tr(D₀ Bf D₀ Bf) + tr((Bf D₀ P)ᵀ (Bf D₀ P)) ≤ tr(D₀² Bf²)`. -/
theorem commutator_trace_bound {α : Type*} [Fintype α]
    (D₀ Bf P : Matrix α α ℝ) (hD : D₀ᵀ = D₀) (hB : Bfᵀ = Bf) (hP : Pᵀ = P)
    (hPP : P * P = P) (hBP : Bf * P = 0) :
    Matrix.trace (D₀ * Bf * D₀ * Bf) +
      Matrix.trace ((Bf * D₀ * P)ᵀ * (Bf * D₀ * P)) ≤
      Matrix.trace (D₀ * D₀ * (Bf * Bf)) := by
  classical
  have hPB : P * Bf = 0 := by
    have := congrArg Matrix.transpose hBP
    simpa [Matrix.transpose_mul, hB, hP] using this
  let X := Bf * D₀ - D₀ * Bf
  let Q := (1 : Matrix α α ℝ) - P
  have hQP : Q * P = 0 := by simp [Q, Matrix.sub_mul, hPP]
  have hPQ : P * Q = 0 := by simp [Q, Matrix.mul_sub, hPP]
  have hXT : Xᵀ = -X := by simp [X, Matrix.transpose_mul, hD, hB]
  have hXP : X * P = Bf * D₀ * P := by
    simp [X, Matrix.sub_mul, Matrix.mul_assoc, hBP]
  have hPX : P * X = -(P * D₀ * Bf) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hPB, Matrix.zero_mul, zero_sub, Matrix.mul_assoc]
  have hPXP : P * X * P = 0 := by
    rw [Matrix.mul_assoc, hXP, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPB]
    simp
  let A₁ := Bf * D₀ * P
  let A₂ := -(P * D₀ * Bf)
  let A₃ := Q * X * Q
  have hXeq : X = A₁ + A₂ + A₃ := by
    have h1 : X = (P + Q) * X * (P + Q) := by simp [Q]
    have hA1 : Q * X * P = A₁ := by simp [Q, Matrix.sub_mul, hXP, hPXP, A₁]
    have hA2 : P * X * Q = A₂ := by
      rw [Matrix.mul_sub, Matrix.mul_one, hPXP, sub_zero, hPX]
    rw [h1, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, hPXP, hA1, hA2]
    simp only [A₃, zero_add, add_assoc]
  have hA2T : A₂ = -A₁ᵀ := by
    simp [A₁, A₂, Matrix.transpose_mul, hD, hB, hP, Matrix.mul_assoc]
  have hA1Q : A₁ * Q = 0 := by simp [A₁, Matrix.mul_assoc, hPQ]
  have hA1TA2 : A₁ᵀ * A₂ = 0 := by
    have h1 : A₁ᵀ = P * D₀ * Bf := by
      simp [A₁, Matrix.transpose_mul, hD, hB, hP, Matrix.mul_assoc]
    calc A₁ᵀ * A₂ = -(P * D₀ * (Bf * P) * D₀ * Bf) := by
          rw [h1, Matrix.mul_neg]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hBP]; simp
  have hA1TA3 : Matrix.trace (A₁ᵀ * A₃) = 0 := by
    rw [Matrix.trace_mul_comm]
    have : A₃ * A₁ᵀ = 0 := by
      have h1 : A₁ᵀ = P * D₀ * Bf := by
        simp [A₁, Matrix.transpose_mul, hD, hB, hP, Matrix.mul_assoc]
      calc A₃ * A₁ᵀ = Q * X * (Q * P) * D₀ * Bf := by
            rw [h1]; simp only [A₃, Matrix.mul_assoc]
        _ = 0 := by rw [hQP]; simp
    rw [this, Matrix.trace_zero]
  have hA2TA3 : Matrix.trace (A₂ᵀ * A₃) = 0 := by
    have : A₂ᵀ * A₃ = 0 := by
      rw [hA2T, Matrix.transpose_neg, Matrix.transpose_transpose]
      simp [A₃, ← Matrix.mul_assoc, hA1Q]
    rw [this, Matrix.trace_zero]
  have hA3_nonneg : 0 ≤ Matrix.trace (A₃ᵀ * A₃) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have hXsq : Matrix.trace (Xᵀ * X) =
      2 * Matrix.trace (A₁ᵀ * A₁) + Matrix.trace (A₃ᵀ * A₃) := by
    have hsym (M N : Matrix α α ℝ) : Matrix.trace (Mᵀ * N) = Matrix.trace (Nᵀ * M) := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hA2sq : Matrix.trace (A₂ᵀ * A₂) = Matrix.trace (A₁ᵀ * A₁) := by
      rw [hA2T, Matrix.transpose_neg, Matrix.transpose_transpose, Matrix.neg_mul,
        Matrix.mul_neg, neg_neg, Matrix.trace_mul_comm]
    have h12 : Matrix.trace (A₁ᵀ * A₂) = 0 := by rw [hA1TA2, Matrix.trace_zero]
    have h21 : Matrix.trace (A₂ᵀ * A₁) = 0 := by rw [hsym, h12]
    have h31 : Matrix.trace (A₃ᵀ * A₁) = 0 := by rw [hsym, hA1TA3]
    have h32 : Matrix.trace (A₃ᵀ * A₂) = 0 := by rw [hsym, hA2TA3]
    conv_lhs => rw [hXeq]
    simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add,
      h12, h21, hA1TA3, h31, hA2TA3, h32, hA2sq]
    ring
  have hXexp : Matrix.trace (Xᵀ * X) =
      2 * Matrix.trace (D₀ * D₀ * (Bf * Bf)) - 2 * Matrix.trace (D₀ * Bf * D₀ * Bf) := by
    rw [hXT]
    simp only [X, neg_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
    have t1 : Matrix.trace (D₀ * (Bf * (Bf * D₀))) = Matrix.trace (D₀ * D₀ * (Bf * Bf)) := by
      rw [Matrix.trace_mul_comm D₀, Matrix.mul_assoc, Matrix.mul_assoc,
        Matrix.trace_mul_comm Bf, Matrix.mul_assoc, Matrix.trace_mul_comm Bf, Matrix.mul_assoc]
    have t2 : Matrix.trace (Bf * (D₀ * (D₀ * Bf))) = Matrix.trace (D₀ * D₀ * (Bf * Bf)) := by
      rw [Matrix.trace_mul_comm Bf, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc D₀ D₀]
    have t3 : Matrix.trace (Bf * (D₀ * (Bf * D₀))) = Matrix.trace (D₀ * (Bf * (D₀ * Bf))) := by
      rw [Matrix.trace_mul_comm Bf, Matrix.mul_assoc, Matrix.mul_assoc]
    rw [t1, t2, t3, ← Matrix.mul_assoc D₀ D₀ (Bf * Bf)]
    ring
  linarith only [hXsq, hXexp, hA3_nonneg]

/-- **`NN ≤ H₄² - (n / p) H₈ - (n² / p) (sampleMean Lᵀ L)_{1,1}`** at every finite field
(Lemma `lem:comm` with the second trace retained). -/
theorem sevenGram_pairN_pairN_le (hq : Fintype.card K % 4 = 1) (hs : S.Nonempty) (δ : ℝ) :
    sevenGram S δ (pairN S) 6 6 ≤
      moment S 2 ^ 2 - n / p * moment S 4 -
        n ^ 2 / p * (sampleMean (fun j =>
          let L := twoImages (cliqueBMat S) (cliqueDMat S) (extSample S j)
          Lᵀ * L)) 1 1 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hs.card_pos
  have hp : (0 : ℝ) < p := by positivity
  let U := projU K
  let D₀ : Matrix (Option K) (Option K) ℝ := Matrix.diagonal fun z => if z ∈ Sᶜ then d z else 0
  let P_S : Matrix (Option K) (Option K) ℝ := Matrix.diagonal fun z => if z ∈ S then 1 else 0
  let Bf : Matrix (Option K) (Option K) ℝ := U * D₀ * U
  let Pproj : Matrix (Option K) (Option K) ℝ := U * P_S * U
  have hU : Uᵀ = U := (projU_isSymm hq).eq
  have hUU : U * U = 1 := projU_mul_self hq
  have hD : D₀ᵀ = D₀ := Matrix.diagonal_transpose _
  have hPS : P_Sᵀ = P_S := Matrix.diagonal_transpose _
  have hB : Bfᵀ = Bf := by simp [Bf, Matrix.transpose_mul, hU, hD, Matrix.mul_assoc]
  have hP : Pprojᵀ = Pproj := by simp [Pproj, Matrix.transpose_mul, hU, hPS, Matrix.mul_assoc]
  have hPP : Pproj * Pproj = Pproj := by
    have hPS2 : P_S * P_S = P_S := by
      simp only [P_S, Matrix.diagonal_mul_diagonal]
      congr 1; funext z; split_ifs <;> simp
    calc Pproj * Pproj = U * P_S * (U * U) * P_S * U := by simp [Pproj, Matrix.mul_assoc]
      _ = U * (P_S * P_S) * U := by rw [hUU]; simp [Matrix.mul_assoc]
      _ = Pproj := by rw [hPS2]
  have hDP : D₀ * P_S = 0 := by
    ext i j
    simp only [D₀, P_S, Matrix.diagonal_mul_diagonal, Matrix.zero_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; by_cases hi : i ∈ S <;> simp [hi]
    · simp [hij]
  have hBP : Bf * Pproj = 0 := by
    calc Bf * Pproj = U * D₀ * (U * U) * P_S * U := by simp [Bf, Pproj, Matrix.mul_assoc]
      _ = U * (D₀ * P_S) * U := by rw [hUU]; simp [Matrix.mul_assoc]
      _ = 0 := by rw [hDP]; simp
  have hBf_apply (z u : Option K) : Bf z u = pairBf S z u := by
    rw [show Bf = (U * D₀) * U from rfl, Matrix.mul_apply]
    simp_rw [D₀, Matrix.mul_diagonal]
    rw [pairBf, ← Finset.sum_subset (subset_univ (Sᶜ)) fun w _ hw => by simp [hw]]
    exact Finset.sum_congr rfl fun w hw => by simp [hw, U]
  have htr1 : Matrix.trace (D₀ * Bf * D₀ * Bf) =
      p / n ^ 2 * sevenGram S δ (pairN S) 6 6 := by
    have hDB (z u : Option K) : (D₀ * Bf) z u = if z ∈ Sᶜ then d z * pairBf S z u else 0 := by
      simp only [D₀, Matrix.diagonal_mul, hBf_apply]; split_ifs <;> simp
    have h1 : Matrix.trace (D₀ * Bf * D₀ * Bf) =
        ∑ z, ∑ u, (D₀ * Bf) z u * (D₀ * Bf) u z := by
      rw [Matrix.mul_assoc (D₀ * Bf) D₀ Bf]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [h1]
    simp_rw [hDB]
    rw [← Finset.sum_subset (subset_univ (Sᶜ)) fun z _ hz => by
        simp only [ite_eq_right hz, zero_mul, Finset.sum_const_zero]]
    have hinner (z : Option K) (hz : z ∈ Sᶜ) :
        ∑ u, (if z ∈ Sᶜ then d z * pairBf S z u else 0) *
          (if u ∈ Sᶜ then d u * pairBf S u z else 0) =
        ∑ u ∈ Sᶜ, d z * d u * pairBf S z u ^ 2 := by
      rw [← Finset.sum_subset (subset_univ (Sᶜ)) fun u _ hu => by
        simp only [ite_eq_right hu, mul_zero]]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hsym : pairBf S u z = pairBf S z u := by
        simpa only [Matrix.transpose_apply, hBf_apply] using (congrFun (congrFun hB z) u)
      simp only [ite_eq_left hz, ite_eq_left hu, hsym]; ring
    rw [Finset.sum_congr rfl hinner]
    simp only [sevenGram, of_apply, sevenVec, Fin.isValue, cons_val', cons_val_fin_one,
      Matrix.cons_val, cons_val_one, sum_product, pairN]
    have hfac (A : ℝ) : p / n ^ 2 * A / p = (n ^ 2)⁻¹ * A := by field_simp
    rw [← mul_div_assoc, hfac, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [biasSq]
    field_simp
  have htr2 : Matrix.trace (D₀ * D₀ * (Bf * Bf)) =
      p / n ^ 2 * (moment S 2 ^ 2 - n / p * moment S 4) := by
    let D2 : Matrix (Option K) (Option K) ℝ :=
      Matrix.diagonal fun z => if z ∈ Sᶜ then d z ^ 2 else 0
    have hBB : Bf * Bf = U * (D₀ * D₀) * U := by
      calc Bf * Bf = U * D₀ * (U * U) * D₀ * U := by simp [Bf, Matrix.mul_assoc]
        _ = U * (D₀ * D₀) * U := by rw [hUU]; simp [Matrix.mul_assoc]
    have hD2 : D₀ * D₀ = D2 := by
      simp only [D₀, D2, Matrix.diagonal_mul_diagonal]
      congr 1; funext z; split_ifs <;> simp [sq]
    rw [hBB, hD2]
    have hdiag_apply (z u : Option K) :
        (D2 * U) z u = if z ∈ Sᶜ then d z ^ 2 * U z u else 0 := by
      simp only [D2, Matrix.diagonal_mul]; split_ifs <;> simp
    have h1 : Matrix.trace (D2 * (U * D2 * U)) =
        ∑ z, ∑ u, (D2 * U) z u * (D2 * U) u z := by
      have hassoc : D2 * (U * D2 * U) = (D2 * U) * (D2 * U) := by simp [Matrix.mul_assoc]
      rw [hassoc]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [h1]
    simp_rw [hdiag_apply]
    rw [← Finset.sum_subset (subset_univ (Sᶜ)) fun z _ hz => by
        simp only [ite_eq_right hz, zero_mul, Finset.sum_const_zero]]
    have hsum : ∑ z ∈ Sᶜ, ∑ u, (if z ∈ Sᶜ then d z ^ 2 * U z u else 0) *
          (if u ∈ Sᶜ then d u ^ 2 * U u z else 0) =
        ∑ z : ↥(Sᶜ), ∑ u : ↥(Sᶜ), cliqueDMat S z u ^ 2 := by
      rw [← Finset.sum_coe_sort (Sᶜ)]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.sum_subset (subset_univ (Sᶜ)) fun u _ hu => by
          simp only [ite_eq_right hu, mul_zero],
        ← Finset.sum_coe_sort (Sᶜ)]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [ite_eq_left z.property, ite_eq_left u.property, cliqueDMat, of_apply, U,
        (projU_isSymm hq).apply u.val z.val]
      ring
    rw [hsum, sum_cliqueDMat_sq hq hs, div_div_eq_mul_div, div_pow, mul_pow, Real.sq_sqrt hp.le]
    field_simp
  have htr3 : Matrix.trace ((Bf * D₀ * Pproj)ᵀ * (Bf * D₀ * Pproj)) =
      (sampleMean (fun j =>
        let L := twoImages (cliqueBMat S) (cliqueDMat S) (extSample S j)
        Lᵀ * L)) 1 1 := by
    have hconj : Bf * D₀ * Pproj = U * (D₀ * Bf * P_S) * U := by
      simp [Bf, Pproj, Matrix.mul_assoc]
    rw [hconj, Matrix.transpose_mul, Matrix.transpose_mul, hU, ← Matrix.mul_assoc U]
    have h1 : Matrix.trace (U * (D₀ * Bf * P_S)ᵀ * U * (U * (D₀ * Bf * P_S) * U)) =
        Matrix.trace ((D₀ * Bf * P_S)ᵀ * (D₀ * Bf * P_S)) := by
      calc Matrix.trace (U * (D₀ * Bf * P_S)ᵀ * U * (U * (D₀ * Bf * P_S) * U))
          = Matrix.trace (U * (D₀ * Bf * P_S)ᵀ * (U * U) * (D₀ * Bf * P_S) * U) := by
            simp [Matrix.mul_assoc]
        _ = Matrix.trace ((U * ((D₀ * Bf * P_S)ᵀ * (D₀ * Bf * P_S))) * U) := by
            rw [hUU]; simp [Matrix.mul_assoc]
        _ = Matrix.trace ((U * U) * ((D₀ * Bf * P_S)ᵀ * (D₀ * Bf * P_S))) := by
            rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
        _ = Matrix.trace ((D₀ * Bf * P_S)ᵀ * (D₀ * Bf * P_S)) := by rw [hUU, Matrix.one_mul]
    rw [h1]
    have hM (z j : Option K) :
        (D₀ * Bf * P_S) z j = if j ∈ S then if z ∈ Sᶜ then d z * pairBf S z j else 0 else 0 := by
      simp only [D₀, P_S, Matrix.mul_diagonal, Matrix.diagonal_mul, hBf_apply]
      split_ifs <;> simp
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, hM,
      sampleMean, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Fintype.card_coe]
    rw [← Finset.sum_subset (subset_univ S) fun j _ hj => by
        simp only [ite_eq_right hj, zero_mul, Finset.sum_const_zero],
      ← Finset.sum_coe_sort S]
    have hlhs : ∑ j : S, ∑ z,
        (if j.val ∈ S then if z ∈ Sᶜ then d z * pairBf S z j.val else 0 else 0) *
        (if j.val ∈ S then if z ∈ Sᶜ then d z * pairBf S z j.val else 0 else 0) =
        ∑ j : S, ∑ z : ↥(Sᶜ), (d z.val * pairBf S z.val j.val) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_subset (subset_univ (Sᶜ)) fun z _ hz => by
          simp only [ite_eq_left j.property, ite_eq_right hz, mul_zero],
        ← Finset.sum_coe_sort (Sᶜ)]
      exact Finset.sum_congr rfl fun z _ => by
        simp only [ite_eq_left j.property, ite_eq_left z.property, sq]
    rw [hlhs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [twoImages, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.mulVec,
      dotProduct, cliqueDMat, extSample, of_apply]
    have himg : ∑ u : ↥(Sᶜ), projU K z.val u.val * (d z.val * d u.val) *
        (Real.sqrt n * projU K u.val j.val) =
        Real.sqrt n * (d z.val * pairBf S z.val j.val) := by
      rw [pairBf, ← Finset.sum_coe_sort (Sᶜ), Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by ring
    rw [himg, ← sq, mul_pow (Real.sqrt n), Real.sq_sqrt hn.le]
    field_simp
  have hbound := commutator_trace_bound D₀ Bf Pproj hD hB hP hPP hBP
  rw [htr1, htr2, htr3] at hbound
  have hscale := mul_le_mul_of_nonneg_left hbound (show 0 ≤ n ^ 2 / p by positivity)
  have hc1 : n ^ 2 / p * (p / n ^ 2 * sevenGram S δ (pairN S) 6 6) =
      sevenGram S δ (pairN S) 6 6 := by field_simp
  have hc2 : n ^ 2 / p * (p / n ^ 2 * (moment S 2 ^ 2 - n / p * moment S 4)) =
      moment S 2 ^ 2 - n / p * moment S 4 := by field_simp
  rw [mul_add, hc1, hc2] at hscale
  linarith only [hscale]

end ConcreteSevenVectors

/-! ## Passing the exterior Gram entries and ultrafilter limits to the limit -/

section SevenGramLimits

/-- Along any ultrafilter `U`, an eventually bounded real sequence has a limit. -/
theorem ultrafilter_exists_limit {ι : Type*} (U : Ultrafilter ι) (g : ι → ℝ) {M : ℝ}
    (hb : ∀ᶠ i in (U : Filter ι), |g i| ≤ M) :
    ∃ x : ℝ, Tendsto g (U : Filter ι) (𝓝 x) := by
  have hmem : Set.Icc (-M) M ∈ (U.map g : Filter ℝ) :=
    Filter.mem_map.mpr (hb.mono fun _ hi => abs_le.mp hi)
  obtain ⟨x, _, hx⟩ :=
    isCompact_Icc.ultrafilter_le_nhds (U.map g) (Filter.le_principal_iff.mpr hmem)
  exact ⟨x, hx⟩

variable {a : Replay} {m : Fin 64 → ℝ} (e : ExteriorTraceLimits a m)
include e

theorem sq_ratio_tendsto :
    Tendsto (fun i => ((e.S i).card : ℝ) ^ 2 / Fintype.card (e.K i)) e.l
      (𝓝 ((a.q.c : ℝ) ^ 2)) := by
  have h := e.hr.pow 2
  refine h.congr fun i => ?_
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

theorem inv_card_div_tendsto (hc : 0 < (a.q.c : ℝ)) :
    Tendsto (fun i => (Fintype.card (e.K i) : ℝ) / ((e.S i).card : ℝ) ^ 2) e.l
      (𝓝 ((a.q.c : ℝ) ^ 2)⁻¹) := by
  have h := (sq_ratio_tendsto e).inv₀ (pow_ne_zero 2 hc.ne')
  exact h.congr fun i => inv_div _ _

theorem inv_field_tendsto :
    Tendsto (fun i => (1 : ℝ) / Fintype.card (e.K i)) e.l (𝓝 0) := by
  have h := (card_div_tendsto e).mul e.hx
  rw [mul_zero] at h
  refine h.congr fun i => ?_
  have hn : 0 < ((e.S i).card : ℝ) := Nat.cast_pos.mpr (e.nonempty i).card_pos
  field_simp

theorem fourthCap_empty_tendsto (hc : 0 < (a.q.c : ℝ)) :
    Tendsto (fun i => fourthCap (e.S i) ∅) e.l
      (𝓝 (m 56 + 2 / (a.q.c : ℝ) ^ 2 + 2 / (a.q.c : ℝ) ^ 2)) := by
  have hr2 := (ExteriorLimit.rank_remainders hc e.hq e.hn e.hcl e.hx e.hr e.hm e.hdp e.hcut
    e.hH).2
  have hcard : Tendsto (fun i => (((e.S i)ᶜ).card : ℝ) / Fintype.card (e.K i)) e.l (𝓝 1) := by
    have h := ((inv_field_tendsto e).const_add 1).sub (card_div_tendsto e)
    rw [add_zero, sub_zero] at h
    refine h.congr fun i => ?_
    have hp : (0 : ℝ) < Fintype.card (e.K i) := by positivity
    rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ _), Fintype.card_option,
      Nat.cast_add, Nat.cast_one]
    field_simp
  have h2 := ((hcard.const_mul 2).div (sq_ratio_tendsto e) (pow_ne_zero 2 hc.ne'))
  rw [mul_one] at h2
  have h := hr2.add h2
  refine h.congr fun i => ?_
  simp only [fourthCap, Finset.card_empty, Nat.cast_zero, zero_div, sub_zero, Pi.div_apply]

theorem lowRows_pairB_sq_tendsto (hc : 0 < (a.q.c : ℝ)) :
    Tendsto (fun i => (∑ t ∈ lowRows (e.S i) (e.δ i) ×ˢ lowRows (e.S i) (e.δ i),
      pairB (e.S i) t ^ 2) / Fintype.card (e.K i)) e.l (𝓝 0) := by
  have hu := ((e.hd.pow 2).mul (inv_card_div_tendsto e hc)).mul (moment_one_tendsto' e)
  simp only [zero_pow two_ne_zero, zero_mul] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun i => div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
    (fun i => sum_lowRows_pairB_sq_le (e.hq i) (e.nonempty i) (e.δ i))

theorem lowRows_pairN_sq_tendsto :
    Tendsto (fun i => (∑ t ∈ lowRows (e.S i) (e.δ i) ×ˢ lowRows (e.S i) (e.δ i),
      pairN (e.S i) t ^ 2) / Fintype.card (e.K i)) e.l (𝓝 0) := by
  have hu := ((e.hd.pow 2).mul e.hH).mul (moment_one_tendsto' e)
  simp only [zero_pow two_ne_zero, zero_mul] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun i => div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
    (fun i => sum_lowRows_pairN_sq_le (e.hq i) (e.nonempty i) (e.δ i))

private theorem tendsto_zero_of_sq_le {f g : e.ι → ℝ} (hg : Tendsto g e.l (𝓝 0))
    (hle : ∀ i, f i ^ 2 ≤ g i) : Tendsto f e.l (𝓝 0) := by
  have hsq : Tendsto (fun i => f i ^ 2) e.l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg (fun i => sq_nonneg _) hle
  have habs : Tendsto (fun i => |f i|) e.l (𝓝 0) := by
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hsq.sqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs)

theorem lowRows_card_sq_div_tendsto (hc : 0 < (a.q.c : ℝ)) :
    Tendsto (fun i => ((Fintype.card (e.K i) : ℝ) + 1) ^ 2 /
      (((e.S i).card : ℝ) ^ 2 * Fintype.card (e.K i))) e.l (𝓝 ((a.q.c : ℝ) ^ 2)⁻¹) := by
  have h := (inv_card_div_tendsto e hc).mul (((inv_field_tendsto e).const_add 1).pow 2)
  norm_num at h
  refine h.congr fun i => ?_
  have hp : (0 : ℝ) < Fintype.card (e.K i) := by positivity
  have hn : (0 : ℝ) < (e.S i).card := Nat.cast_pos.mpr (e.nonempty i).card_pos
  field_simp

/-- **`BC' → T₀ - c H₆`** from `ExteriorTraceLimits` alone. -/
theorem sevenGram_B_C'_tendsto (hc : 0 < (a.q.c : ℝ))
    (N : ∀ i, Option (e.K i) × Option (e.K i) → ℝ) :
    Tendsto (fun i => sevenGram (e.S i) (e.δ i) (N i) 1 2) e.l
      (𝓝 (m 11 - (a.q.c : ℝ) * m 9)) := by
  have hcent : Tendsto (fun i => ((e.S i).card : ℝ)⁻¹ *
      (∑ t ∈ omega (e.S i) (e.δ i), pairE' (e.S i) t) / Fintype.card (e.K i)) e.l (𝓝 0) :=
    tendsto_zero_of_sq_le e (centering_tendsto e hc) fun i =>
      sq_centering_le (e.hq i) (e.nonempty i) (e.hcl i) (e.δ i)
  have hlow : Tendsto (fun i => (∑ t ∈ lowRows (e.S i) (e.δ i) ×ˢ lowRows (e.S i) (e.δ i),
      pairB (e.S i) t * pairC' (e.S i) t) / Fintype.card (e.K i)) e.l (𝓝 0) := by
    have hu := (lowRows_pairB_sq_tendsto e hc).mul e.hH
    rw [zero_mul] at hu
    refine tendsto_zero_of_sq_le e hu fun i => ?_
    have hp : (0 : ℝ) < Fintype.card (e.K i) := by positivity
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (lowRows (e.S i) (e.δ i) ×ˢ lowRows (e.S i) (e.δ i)) (pairB (e.S i)) (pairC' (e.S i))
    have hc' : ∑ t ∈ lowRows (e.S i) (e.δ i) ×ˢ lowRows (e.S i) (e.δ i), pairC' (e.S i) t ^ 2 ≤
        (Fintype.card (e.K i) : ℝ) * moment (e.S i) 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg
        (product_subset_product (filter_subset _ _) (filter_subset _ _))
        fun _ _ _ => sq_nonneg _).trans (sum_pairC'_sq_le (e.hq i) (e.nonempty i))
    calc ((∑ t ∈ lowRows (e.S i) (e.δ i) ×ˢ lowRows (e.S i) (e.δ i),
            pairB (e.S i) t * pairC' (e.S i) t) / Fintype.card (e.K i)) ^ 2
        = (∑ t ∈ lowRows (e.S i) (e.δ i) ×ˢ lowRows (e.S i) (e.δ i),
            pairB (e.S i) t * pairC' (e.S i) t) ^ 2 / (Fintype.card (e.K i) : ℝ) ^ 2 := by
          rw [div_pow]
      _ ≤ ((∑ t ∈ lowRows (e.S i) (e.δ i) ×ˢ lowRows (e.S i) (e.δ i), pairB (e.S i) t ^ 2) *
            ((Fintype.card (e.K i) : ℝ) * moment (e.S i) 2)) / (Fintype.card (e.K i) : ℝ) ^ 2 := by
          gcongr
          exact hcs.trans (mul_le_mul_of_nonneg_left hc'
            (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      _ = _ := by field_simp
  have h := (e.hae.add hcent).add hlow
  simp only [add_zero] at h
  refine h.congr fun i => ?_
  simp only [sevenGram, of_apply, sevenVec, Fin.isValue, cons_val', cons_val_fin_one,
    cons_val_zero, Matrix.cons_val, cons_val_one]
  rw [cross_bias_split]
  have hsub : lowRows (e.S i) (e.δ i) ×ˢ lowRows (e.S i) (e.δ i) ⊆ (e.S i)ᶜ ×ˢ (e.S i)ᶜ :=
    product_subset_product (filter_subset _ _) (filter_subset _ _)
  have hsplit := Finset.sum_sdiff hsub (f := fun t => pairB (e.S i) t * pairC' (e.S i) t)
  have hom : omega (e.S i) (e.δ i) =
      (e.S i)ᶜ ×ˢ (e.S i)ᶜ \ (lowRows (e.S i) (e.δ i) ×ˢ lowRows (e.S i) (e.δ i)) := rfl
  change _ = (∑ t ∈ (e.S i)ᶜ ×ˢ (e.S i)ᶜ, pairB (e.S i) t * pairC' (e.S i) t) / _
  rw [← hsplit, hom]
  ring

/-- **`C'C' → (H + c² (M₂ - H₆)) / 2`** from `ExteriorTraceLimits` alone. -/
theorem sevenGram_C'_C'_tendsto (N : ∀ i, Option (e.K i) × Option (e.K i) → ℝ) :
    Tendsto (fun i => sevenGram (e.S i) (e.δ i) (N i) 2 2) e.l
      (𝓝 (readGram a.exterior m 2 2)) := by
  have h := (((((inv_field_tendsto e).const_sub 1).mul e.hH).add
      ((sq_ratio_tendsto e).mul e.h₂)).sub
      (((e.cliqueCp_tendsto.pow 2).sub (inv_field_tendsto e)).mul e.h₆)).div_const 2 |>.sub
      ((card_div_tendsto e).mul e.hH)
  have hlim : (((1 - 0) * m 1 + (a.q.c : ℝ) ^ 2 * m 8 - ((a.q.c : ℝ) ^ 2 - 0) * m 9) / 2 -
      0 * m 1) = readGram a.exterior m 2 2 := by
    simp only [readGram, Replay.exterior, map_apply, of_apply, cons_val', cons_val_two,
      head_cons, tail_cons, empty_val', cons_val_fin_one, dot_unit, val_mul, val_add, val_sub,
      Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow]
    ring
  rw [hlim] at h
  exact h.congr fun i => (sevenGram_C'_C' (e.hq i) (e.nonempty i) (e.hcl i) _ _).symm

/-- **`C'E' → ((1 - c²) H₆ + c² M₁) / 2`** from `ExteriorTraceLimits` alone. -/
theorem sevenGram_C'_E'_tendsto (N : ∀ i, Option (e.K i) × Option (e.K i) → ℝ) :
    Tendsto (fun i => sevenGram (e.S i) (e.δ i) (N i) 2 4) e.l
      (𝓝 (readGram a.exterior m 2 4)) := by
  have h := ((((e.cliqueCp_tendsto.pow 2).const_sub 1).mul e.h₆).add
      ((sq_ratio_tendsto e).mul e.h₁)).div_const 2 |>.sub ((card_div_tendsto e).mul e.h₆)
  have hlim : (((1 - (a.q.c : ℝ) ^ 2) * m 9 + (a.q.c : ℝ) ^ 2 * m 7) / 2 - 0 * m 9) =
      readGram a.exterior m 2 4 := by
    simp only [readGram, Replay.exterior, map_apply, of_apply, cons_val', cons_val_two,
      head_cons, tail_cons, empty_val', cons_val_fin_one, Matrix.cons_val, dot_unit, val_mul,
      val_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow, Rat.cast_sub]
    ring
  rw [hlim] at h
  exact h.congr fun i => (sevenGram_C'_E' (e.hq i) (e.nonempty i) (e.hcl i) _ _).symm

/-- **`E'E' ≤ ((1 - c²) H₆ + c² b) / 2 + ε`** eventually, from `ExteriorTraceLimits` and
`(H / c)² ≤ b`. -/
theorem sevenGram_E'_E'_le (hc : 0 < (a.q.c : ℝ)) (hb : (m 1 / (a.q.c : ℝ)) ^ 2 ≤ a.b m)
    (N : ∀ i, Option (e.K i) × Option (e.K i) → ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in e.l, sevenGram (e.S i) (e.δ i) (N i) 4 4 ≤ readGram a.exterior m 4 4 + ε := by
  have ht : Tendsto (fun i => sevenGram (e.S i) (e.δ i) (N i) 4 4) e.l
      (𝓝 (((1 - (a.q.c : ℝ) ^ 2) * m 9 + m 1 ^ 2) / 2)) := by
    have h := (((moment_one_tendsto' e).mul e.h₆).add (e.hH.pow 2)).div_const 2 |>.sub
      ((card_div_tendsto e).mul e.h₈)
    rw [zero_mul, sub_zero] at h
    exact h.congr fun i => (sevenGram_E'_E' (e.hq i) (e.nonempty i) _ _).symm
  have hle : ((1 - (a.q.c : ℝ) ^ 2) * m 9 + m 1 ^ 2) / 2 ≤ readGram a.exterior m 4 4 := by
    have hcb : m 1 ^ 2 ≤ (a.q.c : ℝ) ^ 2 * a.b m := by
      have h1 := mul_le_mul_of_nonneg_left hb (sq_nonneg (a.q.c : ℝ))
      rwa [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hc.ne')] at h1
    have h44 : readGram a.exterior m 4 4 =
        ((1 - (a.q.c : ℝ) ^ 2) * m 9 + (a.q.c : ℝ) ^ 2 * a.b m) / 2 := by
      simp only [readGram, Replay.exterior, map_apply, of_apply, cons_val', cons_val_one,
        cons_val_zero, empty_val', cons_val_fin_one, Matrix.cons_val, dot_unit, val_mul, val_add,
        Replay.bound_eq, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow, Rat.cast_sub]
      ring
    linarith only [hcb, h44]
  exact ((tendsto_order.1 ht).2 _ (lt_add_of_pos_right _ hε)).mono fun i hi =>
    hi.le.trans (by linarith only [hle])

/-- **`AA ≤ Δ + ε`** eventually, from `ExteriorTraceLimits` alone. -/
theorem sevenGram_A_A_le_eventually (hc : 0 < (a.q.c : ℝ))
    (N : ∀ i, Option (e.K i) × Option (e.K i) → ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in e.l, sevenGram (e.S i) (e.δ i) (N i) 0 0 ≤ readGram a.exterior m 0 0 + ε := by
  have hr1 := (ExteriorLimit.rank_remainders hc e.hq e.hn e.hcl e.hx e.hr e.hm e.hdp e.hcut
    e.hH).1
  have h00 : readGram a.exterior m 0 0 = m 56 := by
    simp [readGram, Replay.exterior, dot_unit]
  rw [h00]
  exact ((tendsto_order.1 hr1).2 _ (lt_add_of_pos_right _ hε)).mono fun i hi =>
    (sevenGram_A_A_le (e.hq i) (e.hn i) (e.hcl i) _ _).trans hi.le

/-- **`AD → M₂`** from `ExteriorTraceLimits` alone. -/
theorem sevenGram_A_D_tendsto (hc : 0 < (a.q.c : ℝ))
    (N : ∀ i, Option (e.K i) × Option (e.K i) → ℝ) :
    Tendsto (fun i => sevenGram (e.S i) (e.δ i) (N i) 0 3) e.l (𝓝 (m 8)) := by
  have hcent : Tendsto (fun i => ((e.S i).card : ℝ)⁻¹ *
      (∑ t ∈ omega (e.S i) (e.δ i), pairD (e.S i) t) / Fintype.card (e.K i)) e.l (𝓝 0) := by
    have hu := (e.hx.mul (inv_card_div_tendsto e hc)).mul ((moment_one_tendsto' e).pow 2)
    simp only [zero_mul] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun i => div_nonneg (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun t _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
        (Nat.cast_nonneg _))
      (fun i => ?_)
    have hn : (0 : ℝ) < (e.S i).card := Nat.cast_pos.mpr (e.nonempty i).card_pos
    have hp : (0 : ℝ) < Fintype.card (e.K i) := by positivity
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (omega_subset (S := e.S i) (e.δ i))
      fun t _ _ => mul_nonneg (sq_nonneg (cliqueBias (e.K i) (e.S i) t.1))
        (sq_nonneg (cliqueBias (e.K i) (e.S i) t.2))
    have htot : ∑ t ∈ (e.S i)ᶜ ×ˢ (e.S i)ᶜ, pairD (e.S i) t =
        (∑ z ∈ (e.S i)ᶜ, biasSq (e.S i) z) ^ 2 := by
      rw [sum_product, sq, Finset.sum_mul_sum]; rfl
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hsub.trans_eq htot)
      (by positivity)) hp.le).trans_eq ?_
    simp only [moment, pow_one]
    field_simp
  have h := (e.h₂.sub (lowRows_pairB_sq_tendsto e hc)).sub hcent
  simp only [sub_zero] at h
  refine h.congr fun i => ?_
  simp only [sevenGram, of_apply, sevenVec, Fin.isValue, cons_val', cons_val_fin_one,
    cons_val_zero, Matrix.cons_val, cons_val_one, sum_cutA_mul, overlap, sub_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div]
  have hsub : lowRows (e.S i) (e.δ i) ×ˢ lowRows (e.S i) (e.δ i) ⊆ (e.S i)ᶜ ×ˢ (e.S i)ᶜ :=
    product_subset_product (filter_subset _ _) (filter_subset _ _)
  have hsplit := Finset.sum_sdiff hsub (f := fun t => pairB (e.S i) t ^ 2)
  have hbb : (∑ t ∈ (e.S i)ᶜ ×ˢ (e.S i)ᶜ, pairB (e.S i) t ^ 2) / Fintype.card (e.K i) =
      BB (e.S i) := by
    rw [sum_pairB_sq (by positivity), mul_div_cancel_left₀ _ (by positivity)]
  have heq : ∑ t ∈ omega (e.S i) (e.δ i),
      cliqueCorrH (e.K i) (e.S i) t.1 t.2 ^ 2 * pairD (e.S i) t =
      ∑ t ∈ omega (e.S i) (e.δ i), pairB (e.S i) t ^ 2 :=
    Finset.sum_congr rfl fun t _ => by simp only [pairB, pairD, biasSq]; ring
  have hom : omega (e.S i) (e.δ i) =
      (e.S i)ᶜ ×ˢ (e.S i)ᶜ \ (lowRows (e.S i) (e.δ i) ×ˢ lowRows (e.S i) (e.δ i)) := rfl
  rw [heq, ← hbb, ← hsplit, hom]
  ring

/-- **`AB → M₃`** from `ExteriorTraceLimits` and `cubeTrace → m 2`. -/
theorem sevenGram_A_B_tendsto (hc : 0 < (a.q.c : ℝ))
    (hBT : Tendsto (fun i => cubeTrace (e.S i)) e.l (𝓝 (m 2)))
    (N : ∀ i, Option (e.K i) × Option (e.K i) → ℝ) :
    Tendsto (fun i => sevenGram (e.S i) (e.δ i) (N i) 0 1) e.l (𝓝 (m 2)) := by
  have hlow1 : Tendsto (fun i => (∑ t ∈ lowRows (e.S i) (e.δ i) ×ˢ lowRows (e.S i) (e.δ i),
      cliqueCorrH (e.K i) (e.S i) t.1 t.2 ^ 2 * pairB (e.S i) t) / Fintype.card (e.K i))
      e.l (𝓝 0) := by
    have hu := (lowRows_pairB_sq_tendsto e hc).mul (fourthCap_empty_tendsto e hc)
    rw [zero_mul] at hu
    refine tendsto_zero_of_sq_le e hu fun i => ?_
    have hp : (0 : ℝ) < Fintype.card (e.K i) := by positivity
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (lowRows (e.S i) (e.δ i) ×ˢ lowRows (e.S i) (e.δ i))
      (pairB (e.S i)) (fun t => cliqueCorrH (e.K i) (e.S i) t.1 t.2 ^ 2)
    have h4 : (∑ t ∈ lowRows (e.S i) (e.δ i) ×ˢ lowRows (e.S i) (e.δ i),
        (cliqueCorrH (e.K i) (e.S i) t.1 t.2 ^ 2) ^ 2) / Fintype.card (e.K i) ≤
        fourthCap (e.S i) ∅ := by
      have hsubL : lowRows (e.S i) (e.δ i) ⊆ (e.S i)ᶜ \ ∅ := by
        rw [Finset.sdiff_empty]; exact Finset.filter_subset _ _
      have hcap := fourth_cap (e.hq i) (e.hn i) (e.hcl i) (empty_subset (e.S i)ᶜ) hsubL
      refine le_trans (le_of_eq ?_) hcap
      rw [sum_product]
      congr 1
      exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => by ring
    calc ((∑ t ∈ lowRows (e.S i) (e.δ i) ×ˢ lowRows (e.S i) (e.δ i),
            cliqueCorrH (e.K i) (e.S i) t.1 t.2 ^ 2 * pairB (e.S i) t) /
            Fintype.card (e.K i)) ^ 2
        = (∑ t ∈ lowRows (e.S i) (e.δ i) ×ˢ lowRows (e.S i) (e.δ i),
            pairB (e.S i) t * cliqueCorrH (e.K i) (e.S i) t.1 t.2 ^ 2) ^ 2 /
            (Fintype.card (e.K i) : ℝ) ^ 2 := by
          rw [div_pow]; congr 2; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ ≤ ((∑ t ∈ lowRows (e.S i) (e.δ i) ×ˢ lowRows (e.S i) (e.δ i), pairB (e.S i) t ^ 2) /
            Fintype.card (e.K i)) *
          ((∑ t ∈ lowRows (e.S i) (e.δ i) ×ˢ lowRows (e.S i) (e.δ i),
            (cliqueCorrH (e.K i) (e.S i) t.1 t.2 ^ 2) ^ 2) / Fintype.card (e.K i)) := by
          rw [div_mul_div_comm, ← sq]
          exact div_le_div_of_nonneg_right hcs (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left h4
          (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hp.le)
  have hfullB : Tendsto (fun i => ((e.S i).card : ℝ)⁻¹ *
      (∑ t ∈ (e.S i)ᶜ ×ˢ (e.S i)ᶜ, pairB (e.S i) t) / Fintype.card (e.K i)) e.l (𝓝 0) := by
    have h := ((e.hx.mul (inv_card_div_tendsto e hc)).mul
      ((e.cliqueCp_tendsto.pow 2).const_sub 1)).mul (moment_one_tendsto' e)
    simp only [zero_mul] at h
    refine h.congr fun i => ?_
    have hn : (0 : ℝ) < (e.S i).card := Nat.cast_pos.mpr (e.nonempty i).card_pos
    have hp : (0 : ℝ) < Fintype.card (e.K i) := by positivity
    rw [sum_product]
    have hsum : ∑ z ∈ (e.S i)ᶜ, ∑ u ∈ (e.S i)ᶜ, pairB (e.S i) (z, u) =
        ((Fintype.card (e.K i) : ℝ) - ((e.S i).card - 1 : ℝ) ^ 2) / (e.S i).card *
          ∑ z ∈ (e.S i)ᶜ, biasSq (e.S i) z := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hf1 := sum_ext_h_mul_f (e.hq i) (e.nonempty i) (e.hcl i) z
      rw [← compl_eq_univ_sdiff] at hf1
      have he : ∑ u ∈ (e.S i)ᶜ, pairB (e.S i) (z, u) =
          cliqueBias (e.K i) (e.S i) z * ∑ u ∈ (e.S i)ᶜ,
            cliqueCorrH (e.K i) (e.S i) z u * cliqueBias (e.K i) (e.S i) u := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by simp only [pairB]; ring
      rw [he, hf1, biasSq]
      ring
    rw [hsum]
    simp only [moment, pow_one, cliqueCp, div_pow, Real.sq_sqrt hp.le]
    field_simp
  have hlow2 : Tendsto (fun i => ((e.S i).card : ℝ)⁻¹ *
      (∑ t ∈ lowRows (e.S i) (e.δ i) ×ˢ lowRows (e.S i) (e.δ i), pairB (e.S i) t) /
      Fintype.card (e.K i)) e.l (𝓝 0) := by
    have hu := (lowRows_card_sq_div_tendsto e hc).mul (lowRows_pairB_sq_tendsto e hc)
    rw [mul_zero] at hu
    refine tendsto_zero_of_sq_le e hu fun i => ?_
    have hn : (0 : ℝ) < (e.S i).card := Nat.cast_pos.mpr (e.nonempty i).card_pos
    have hp : (0 : ℝ) < Fintype.card (e.K i) := by positivity
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (lowRows (e.S i) (e.δ i) ×ˢ lowRows (e.S i) (e.δ i)) (fun _ => (1 : ℝ)) (pairB (e.S i))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, card_product, ← sq,
      Nat.cast_pow] at hcs
    have hL : ((lowRows (e.S i) (e.δ i)).card : ℝ) ≤ Fintype.card (e.K i) + 1 := by
      have := Finset.card_le_univ (lowRows (e.S i) (e.δ i))
      rw [Fintype.card_option] at this
      exact_mod_cast this
    calc (((e.S i).card : ℝ)⁻¹ *
            (∑ t ∈ lowRows (e.S i) (e.δ i) ×ˢ lowRows (e.S i) (e.δ i), pairB (e.S i) t) /
            Fintype.card (e.K i)) ^ 2
        = (∑ t ∈ lowRows (e.S i) (e.δ i) ×ˢ lowRows (e.S i) (e.δ i), pairB (e.S i) t) ^ 2 /
            (((e.S i).card : ℝ) ^ 2 * (Fintype.card (e.K i) : ℝ) ^ 2) := by field_simp
      _ ≤ (((Fintype.card (e.K i) : ℝ) + 1) ^ 2 *
            ∑ t ∈ lowRows (e.S i) (e.δ i) ×ˢ lowRows (e.S i) (e.δ i), pairB (e.S i) t ^ 2) /
            (((e.S i).card : ℝ) ^ 2 * (Fintype.card (e.K i) : ℝ) ^ 2) := by
          gcongr
          exact hcs.trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hL 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      _ = _ := by field_simp
  have h := ((hBT.sub hlow1).sub hfullB).add hlow2
  simp only [sub_zero, add_zero] at h
  refine h.congr fun i => ?_
  simp only [sevenGram, of_apply, sevenVec, Fin.isValue, cons_val', cons_val_fin_one,
    cons_val_zero, cons_val_one, sum_cutA_mul, overlap, sub_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div]
  have hsub : lowRows (e.S i) (e.δ i) ×ˢ lowRows (e.S i) (e.δ i) ⊆ (e.S i)ᶜ ×ˢ (e.S i)ᶜ :=
    product_subset_product (filter_subset _ _) (filter_subset _ _)
  have hs1 := Finset.sum_sdiff hsub (f := fun t =>
    cliqueCorrH (e.K i) (e.S i) t.1 t.2 ^ 2 * pairB (e.S i) t)
  have hs2 := Finset.sum_sdiff hsub (f := pairB (e.S i))
  have hbt : (∑ t ∈ (e.S i)ᶜ ×ˢ (e.S i)ᶜ,
      cliqueCorrH (e.K i) (e.S i) t.1 t.2 ^ 2 * pairB (e.S i) t) / Fintype.card (e.K i) =
      cubeTrace (e.S i) := by
    rw [cubeTrace, sum_product]
    congr 1
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => by
      simp only [pairB]; ring
  have hom : omega (e.S i) (e.δ i) =
      (e.S i)ᶜ ×ˢ (e.S i)ᶜ \ (lowRows (e.S i) (e.δ i) ×ˢ lowRows (e.S i) (e.δ i)) := rfl
  rw [← hbt, ← hs1, ← hs2, hom]
  ring

/-- **`AN → P₀`** from `ExteriorTraceLimits` alone, for the concrete seventh vector `pairN`. -/
theorem sevenGram_A_pairN_tendsto (hc : 0 < (a.q.c : ℝ)) :
    Tendsto (fun i => sevenGram (e.S i) (e.δ i) (pairN (e.S i)) 0 6) e.l (𝓝 (m 21)) := by
  have hlow1 : Tendsto (fun i => (∑ t ∈ lowRows (e.S i) (e.δ i) ×ˢ lowRows (e.S i) (e.δ i),
      cliqueCorrH (e.K i) (e.S i) t.1 t.2 ^ 2 * pairN (e.S i) t) / Fintype.card (e.K i))
      e.l (𝓝 0) := by
    have hu := (lowRows_pairN_sq_tendsto e).mul (fourthCap_empty_tendsto e hc)
    rw [zero_mul] at hu
    refine tendsto_zero_of_sq_le e hu fun i => ?_
    have hp : (0 : ℝ) < Fintype.card (e.K i) := by positivity
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (lowRows (e.S i) (e.δ i) ×ˢ lowRows (e.S i) (e.δ i))
      (pairN (e.S i)) (fun t => cliqueCorrH (e.K i) (e.S i) t.1 t.2 ^ 2)
    have h4 : (∑ t ∈ lowRows (e.S i) (e.δ i) ×ˢ lowRows (e.S i) (e.δ i),
        (cliqueCorrH (e.K i) (e.S i) t.1 t.2 ^ 2) ^ 2) / Fintype.card (e.K i) ≤
        fourthCap (e.S i) ∅ := by
      have hsubL : lowRows (e.S i) (e.δ i) ⊆ (e.S i)ᶜ \ ∅ := by
        rw [Finset.sdiff_empty]; exact Finset.filter_subset _ _
      have hcap := fourth_cap (e.hq i) (e.hn i) (e.hcl i) (empty_subset (e.S i)ᶜ) hsubL
      refine le_trans (le_of_eq ?_) hcap
      rw [sum_product]
      congr 1
      exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => by ring
    calc ((∑ t ∈ lowRows (e.S i) (e.δ i) ×ˢ lowRows (e.S i) (e.δ i),
            cliqueCorrH (e.K i) (e.S i) t.1 t.2 ^ 2 * pairN (e.S i) t) /
            Fintype.card (e.K i)) ^ 2
        = (∑ t ∈ lowRows (e.S i) (e.δ i) ×ˢ lowRows (e.S i) (e.δ i),
            pairN (e.S i) t * cliqueCorrH (e.K i) (e.S i) t.1 t.2 ^ 2) ^ 2 /
            (Fintype.card (e.K i) : ℝ) ^ 2 := by
          rw [div_pow]; congr 2; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ ≤ ((∑ t ∈ lowRows (e.S i) (e.δ i) ×ˢ lowRows (e.S i) (e.δ i), pairN (e.S i) t ^ 2) /
            Fintype.card (e.K i)) *
          ((∑ t ∈ lowRows (e.S i) (e.δ i) ×ˢ lowRows (e.S i) (e.δ i),
            (cliqueCorrH (e.K i) (e.S i) t.1 t.2 ^ 2) ^ 2) / Fintype.card (e.K i)) := by
          rw [div_mul_div_comm, ← sq]
          exact div_le_div_of_nonneg_right hcs (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left h4
          (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hp.le)
  have hfullN : Tendsto (fun i => ((e.S i).card : ℝ)⁻¹ *
      (∑ t ∈ (e.S i)ᶜ ×ˢ (e.S i)ᶜ, pairN (e.S i) t) / Fintype.card (e.K i)) e.l (𝓝 0) := by
    have h := ((e.cliqueCp_tendsto.pow 2).mul e.hH).mul e.hx
    rw [mul_zero] at h
    refine h.congr fun i => ?_
    rw [sum_pairN_eq (e.hq i) (e.hcl i) (e.nonempty i), div_eq_mul_inv]
  have hlow2 : Tendsto (fun i => ((e.S i).card : ℝ)⁻¹ *
      (∑ t ∈ lowRows (e.S i) (e.δ i) ×ˢ lowRows (e.S i) (e.δ i), pairN (e.S i) t) /
      Fintype.card (e.K i)) e.l (𝓝 0) := by
    have hu := (lowRows_card_sq_div_tendsto e hc).mul (lowRows_pairN_sq_tendsto e)
    rw [mul_zero] at hu
    refine tendsto_zero_of_sq_le e hu fun i => ?_
    have hn : (0 : ℝ) < (e.S i).card := Nat.cast_pos.mpr (e.nonempty i).card_pos
    have hp : (0 : ℝ) < Fintype.card (e.K i) := by positivity
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (lowRows (e.S i) (e.δ i) ×ˢ lowRows (e.S i) (e.δ i)) (fun _ => (1 : ℝ)) (pairN (e.S i))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, card_product, ← sq,
      Nat.cast_pow] at hcs
    have hL : ((lowRows (e.S i) (e.δ i)).card : ℝ) ≤ Fintype.card (e.K i) + 1 := by
      have := Finset.card_le_univ (lowRows (e.S i) (e.δ i))
      rw [Fintype.card_option] at this
      exact_mod_cast this
    calc (((e.S i).card : ℝ)⁻¹ *
            (∑ t ∈ lowRows (e.S i) (e.δ i) ×ˢ lowRows (e.S i) (e.δ i), pairN (e.S i) t) /
            Fintype.card (e.K i)) ^ 2
        = (∑ t ∈ lowRows (e.S i) (e.δ i) ×ˢ lowRows (e.S i) (e.δ i), pairN (e.S i) t) ^ 2 /
            (((e.S i).card : ℝ) ^ 2 * (Fintype.card (e.K i) : ℝ) ^ 2) := by field_simp
      _ ≤ (((Fintype.card (e.K i) : ℝ) + 1) ^ 2 *
            ∑ t ∈ lowRows (e.S i) (e.δ i) ×ˢ lowRows (e.S i) (e.δ i), pairN (e.S i) t ^ 2) /
            (((e.S i).card : ℝ) ^ 2 * (Fintype.card (e.K i) : ℝ) ^ 2) := by
          gcongr
          exact hcs.trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hL 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      _ = _ := by field_simp
  have h := ((e.hP.sub hlow1).sub hfullN).add hlow2
  simp only [sub_zero, add_zero] at h
  refine h.congr fun i => ?_
  simp only [sevenGram, of_apply, sevenVec, Fin.isValue, cons_val', cons_val_fin_one,
    cons_val_zero, Matrix.cons_val, cons_val_one, sum_cutA_mul, overlap, sub_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div]
  have hsub : lowRows (e.S i) (e.δ i) ×ˢ lowRows (e.S i) (e.δ i) ⊆ (e.S i)ᶜ ×ˢ (e.S i)ᶜ :=
    product_subset_product (filter_subset _ _) (filter_subset _ _)
  have hs1 := Finset.sum_sdiff hsub (f := fun t =>
    cliqueCorrH (e.K i) (e.S i) t.1 t.2 ^ 2 * pairN (e.S i) t)
  have hs2 := Finset.sum_sdiff hsub (f := pairN (e.S i))
  have hom : omega (e.S i) (e.δ i) =
      (e.S i)ᶜ ×ˢ (e.S i)ᶜ \ (lowRows (e.S i) (e.δ i) ×ˢ lowRows (e.S i) (e.δ i)) := rfl
  rw [← sum_h_sq_mul_pairN (e.hq i) (e.nonempty i), ← hs1, ← hs2, hom]
  ring

/-- **`NN ≤ c² (b - m 48) + ε`** eventually, from `ExteriorTraceLimits`, `hL` and
`(H / c)² ≤ b`. -/
theorem sevenGram_pairN_pairN_le_eventually (hc : 0 < (a.q.c : ℝ))
    (hb : (m 1 / (a.q.c : ℝ)) ^ 2 ≤ a.b m)
    (hL : Tendsto (fun i => sampleMean (fun j =>
      let L := twoImages (cliqueBMat (e.S i)) (cliqueDMat (e.S i)) (extSample (e.S i) j)
      Lᵀ * L)) e.l (𝓝 !![m 34, m 46; m 46, m 48])) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in e.l, sevenGram (e.S i) (e.δ i) (pairN (e.S i)) 6 6 ≤
      readGram a.exterior m 6 6 + ε := by
  have hL11 : Tendsto (fun i => (sampleMean (fun j =>
      let L := twoImages (cliqueBMat (e.S i)) (cliqueDMat (e.S i)) (extSample (e.S i) j)
      Lᵀ * L)) 1 1) e.l (𝓝 (m 48)) := by
    simpa using tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hL 1) 1
  have ht := ((e.hH.pow 2).sub ((card_div_tendsto e).mul e.h₈)).sub
    ((sq_ratio_tendsto e).mul hL11)
  rw [zero_mul, sub_zero] at ht
  have hle : m 1 ^ 2 - (a.q.c : ℝ) ^ 2 * m 48 ≤ readGram a.exterior m 6 6 := by
    have hcb : m 1 ^ 2 ≤ (a.q.c : ℝ) ^ 2 * a.b m := by
      have h1 := mul_le_mul_of_nonneg_left hb (sq_nonneg (a.q.c : ℝ))
      rwa [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hc.ne')] at h1
    have h66 : readGram a.exterior m 6 6 = (a.q.c : ℝ) ^ 2 * (a.b m - m 48) := by
      simp [readGram, Replay.exterior, dot_unit, val_mul, val_sub, Replay.bound_eq]
    linarith only [hcb, h66]
  exact ((tendsto_order.1 ht).2 _ (lt_add_of_pos_right _ hε)).mono fun i hi =>
    (sevenGram_pairN_pairN_le (e.hq i) (e.nonempty i) _).trans
      (hi.le.trans (by linarith only [hle]))

end SevenGramLimits

/-! ## Tighter Gram limits, dead slots, and single scalar rounding budget -/

section TighterReduction

/-- The four dead short slots whose coefficients in `a.source` vanish on all three intervals. -/
def deadSlots : Finset ℕ := {18, 19, 32, 35}

/-- The twenty-eight short slots of `[7, 56)` outside `boxSlots ∪ moreSlots`. -/
def residualSlots : Finset ℕ :=
  (Finset.Ico 7 56).filter fun k => k ∉ boxSlots ∧ k ∉ moreSlots

/-- The `Fin 64` indices whose values lie in `residualSlots`. -/
def residualFinset : Finset (Fin 64) :=
  Finset.univ.filter fun i => i.val ∈ residualSlots

/-- The three remaining free upper-triangular pairs of `C_*`: `(0, 2)`, `(1, 2)`, `(2, 2)`. -/
def FreeCIdx (j k : Fin 4) : Prop :=
  (j = 0 ∧ k = 2) ∨ (j = 1 ∧ k = 2) ∨ (j = 2 ∧ k = 2)

/-- The four remaining free upper-triangular pairs of `D_*`: `(1, 2)`, `(1, 3)`, `(2, 2)`,
`(2, 3)`. -/
def FreeDIdx (j k : Fin 4) : Prop :=
  (j = 1 ∧ k = 2) ∨ (j = 1 ∧ k = 3) ∨ (j = 2 ∧ k = 2) ∨ (j = 2 ∧ k = 3)

/-- `SharpGramLimits` stripped of all newly discharged finite-field identities and symmetries:
only `m 0 = 1`, the shared `Z₀` trace `traceDG → m 10`, three entries of `C_*`, four entries
of `D_*`, `Y₁₁ → m 25`, and the two-matrix limits `hL`, `hM` remain. -/
structure TighterGramLimits (a : Replay) (m : Fin 64 → ℝ) (e : ExteriorTraceLimits a m) :
    Prop where
  one : m 0 = 1
  hZ₀ : Tendsto (fun i => traceDG (e.S i)) e.l (𝓝 (m 10))
  hC : ∀ j k : Fin 4, FreeCIdx j k →
    Tendsto (fun i => gramCStar univ (extBias (e.S i)) (extProjW (e.S i)) (condA (e.S i))
      (FinalConcreteBoxes.condV (e.S i)) j k) e.l
      (𝓝 (gramC a.q.c (m 0) (m 1) (m 4) (m 7) (m 9) (m 10) (m 11) (m 12) (m 13) j k))
  hD : ∀ j k : Fin 4, FreeDIdx j k →
    Tendsto (fun i => gramDStar univ (extBias (e.S i)) (extProjW (e.S i)) (condA (e.S i))
      (FinalConcreteBoxes.condV (e.S i)) j k) e.l
      (𝓝 (gramD a.q.c (m 1) (m 9) (m 55) (m 10) (m 11) (m 25) (m 26) (m 27) (m 36) (m 37) j k))
  hY : Tendsto (fun i => Y₁₁ (e.S i)) e.l (𝓝 (m 25))
  hL : Tendsto (fun i => sampleMean (fun j =>
    let L := twoImages (cliqueBMat (e.S i)) (cliqueDMat (e.S i)) (extSample (e.S i) j)
    Lᵀ * L)) e.l (𝓝 !![m 34, m 46; m 46, m 48])
  hM : Tendsto (fun i =>
    let M := sampleMean (fun j =>
      twoImages (cliqueBMat (e.S i)) (cliqueDMat (e.S i)) (extSample (e.S i) j))
    Mᵀ * M) e.l (𝓝 !![m 28, m 30; m 30, m 38])

namespace TighterGramLimits

variable {a : Replay} {m : Fin 64 → ℝ} {e : ExteriorTraceLimits a m}
  (g : TighterGramLimits a m e)
include g

/-- `TighterGramLimits` implies `SharpGramLimits` once `0 < c`. -/
theorem toSharpGramLimits (hc : 0 < (a.q.c : ℝ)) : SharpGramLimits a m e where
  one := g.one
  hC j k hjk h01 h10 := by
    have h11 : Tendsto (fun i => gramCStar univ (extBias (e.S i)) (extProjW (e.S i))
        (condA (e.S i)) (FinalConcreteBoxes.condV (e.S i)) 1 1) e.l
        (𝓝 (m 9 - (a.q.c : ℝ) ^ 2 * m 7)) :=
      (e.h₆.sub ((sq_ratio_tendsto e).mul e.h₁)).congr fun i =>
        (gramCStar_condA_condA (e.hq i) (e.hcl i) (e.nonempty i) _).symm
    have h13 : Tendsto (fun i => gramCStar univ (extBias (e.S i)) (extProjW (e.S i))
        (condA (e.S i)) (FinalConcreteBoxes.condV (e.S i)) 1 3) e.l (𝓝 (m 10)) :=
      g.hZ₀.congr fun i => by
        rw [gramCStar_condA_F_eq_sevenGram_D_G (e.hq i) (e.hcl i) (e.nonempty i) _ (e.δ i)
          (pairN (e.S i)), sevenGram_D_G]
    have h23 : Tendsto (fun i => gramCStar univ (extBias (e.S i)) (extProjW (e.S i))
        (condA (e.S i)) (FinalConcreteBoxes.condV (e.S i)) 2 3) e.l
        (𝓝 (m 11 - (a.q.c : ℝ) * m 9)) :=
      (sevenGram_B_C'_tendsto e hc fun i => pairN (e.S i)).congr fun i =>
        (gramCStar_condV_F_eq_sevenGram_B_C' (e.hq i) (e.hcl i) (e.nonempty i) _ (e.δ i)
          (pairN (e.S i))).symm
    have hsym (j' k' : Fin 4)
        (h : Tendsto (fun i => gramCStar univ (extBias (e.S i)) (extProjW (e.S i))
          (condA (e.S i)) (FinalConcreteBoxes.condV (e.S i)) k' j') e.l
          (𝓝 (gramC a.q.c (m 0) (m 1) (m 4) (m 7) (m 9) (m 10) (m 11) (m 12) (m 13) k' j')))
        (heq : gramC a.q.c (m 0) (m 1) (m 4) (m 7) (m 9) (m 10) (m 11) (m 12) (m 13) k' j' =
          gramC a.q.c (m 0) (m 1) (m 4) (m 7) (m 9) (m 10) (m 11) (m 12) (m 13) j' k') :
        Tendsto (fun i => gramCStar univ (extBias (e.S i)) (extProjW (e.S i))
          (condA (e.S i)) (FinalConcreteBoxes.condV (e.S i)) j' k') e.l
          (𝓝 (gramC a.q.c (m 0) (m 1) (m 4) (m 7) (m 9) (m 10) (m 11) (m 12) (m 13) j' k')) := by
      rw [← heq]
      exact h.congr fun i => gramCStar_symm _ _ _ _ _ _
    fin_cases j <;> fin_cases k
    · exact absurd hjk (by simp [FreeIdx])
    · exact absurd ⟨rfl, rfl⟩ h01
    · exact g.hC 0 2 (Or.inl ⟨rfl, rfl⟩)
    · exact absurd hjk (by simp [FreeIdx])
    · exact absurd ⟨rfl, rfl⟩ h10
    · simpa [gramC] using h11
    · exact g.hC 1 2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · simpa [gramC] using h13
    · exact hsym 2 0 (g.hC 0 2 (Or.inl ⟨rfl, rfl⟩)) rfl
    · exact hsym 2 1 (g.hC 1 2 (Or.inr (Or.inl ⟨rfl, rfl⟩))) rfl
    · exact g.hC 2 2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · simpa [gramC] using h23
    · exact absurd hjk (by simp [FreeIdx])
    · exact hsym 3 1 (by simpa [gramC] using h13) rfl
    · exact hsym 3 2 (by simpa [gramC] using h23) rfl
    · exact absurd hjk (by simp [FreeIdx])
  hD j k hjk h11 := by
    have h01 : Tendsto (fun i => gramDStar univ (extBias (e.S i)) (extProjW (e.S i))
        (condA (e.S i)) (FinalConcreteBoxes.condV (e.S i)) 0 1) e.l (𝓝 (m 10)) :=
      g.hZ₀.congr fun i => by
        rw [← gramCStar_a_F_eq_gramDStar,
          gramCStar_condA_F_eq_sevenGram_D_G (e.hq i) (e.hcl i) (e.nonempty i) _ (e.δ i)
            (pairN (e.S i)), sevenGram_D_G]
    have h02 : Tendsto (fun i => gramDStar univ (extBias (e.S i)) (extProjW (e.S i))
        (condA (e.S i)) (FinalConcreteBoxes.condV (e.S i)) 0 2) e.l
        (𝓝 (m 11 - (a.q.c : ℝ) * m 9)) :=
      (sevenGram_B_C'_tendsto e hc fun i => pairN (e.S i)).congr fun i => by
        rw [← gramCStar_v_F_eq_gramDStar,
          gramCStar_condV_F_eq_sevenGram_B_C' (e.hq i) (e.hcl i) (e.nonempty i) _ (e.δ i)
            (pairN (e.S i))]
    have hsym (j' k' : Fin 4)
        (h : Tendsto (fun i => gramDStar univ (extBias (e.S i)) (extProjW (e.S i))
          (condA (e.S i)) (FinalConcreteBoxes.condV (e.S i)) k' j') e.l
          (𝓝 (gramD a.q.c (m 1) (m 9) (m 55) (m 10) (m 11) (m 25) (m 26) (m 27) (m 36) (m 37)
            k' j')))
        (heq : gramD a.q.c (m 1) (m 9) (m 55) (m 10) (m 11) (m 25) (m 26) (m 27) (m 36) (m 37)
            k' j' =
          gramD a.q.c (m 1) (m 9) (m 55) (m 10) (m 11) (m 25) (m 26) (m 27) (m 36) (m 37)
            j' k') :
        Tendsto (fun i => gramDStar univ (extBias (e.S i)) (extProjW (e.S i))
          (condA (e.S i)) (FinalConcreteBoxes.condV (e.S i)) j' k') e.l
          (𝓝 (gramD a.q.c (m 1) (m 9) (m 55) (m 10) (m 11) (m 25) (m 26) (m 27) (m 36) (m 37)
            j' k')) := by
      rw [← heq]
      exact h.congr fun i => gramDStar_symm _ _ _ _ _ _
    fin_cases j <;> fin_cases k
    · exact absurd hjk (by simp [FreeIdx])
    · simpa [gramD] using h01
    · simpa [gramD] using h02
    · exact absurd hjk (by simp [FreeIdx])
    · exact hsym 1 0 (by simpa [gramD] using h01) rfl
    · exact absurd ⟨rfl, rfl⟩ h11
    · exact g.hD 1 2 (Or.inl ⟨rfl, rfl⟩)
    · exact g.hD 1 3 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact hsym 2 0 (by simpa [gramD] using h02) rfl
    · exact hsym 2 1 (g.hD 1 2 (Or.inl ⟨rfl, rfl⟩)) rfl
    · exact g.hD 2 2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact g.hD 2 3 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    · exact absurd hjk (by simp [FreeIdx])
    · exact hsym 3 1 (g.hD 1 3 (Or.inr (Or.inl ⟨rfl, rfl⟩))) rfl
    · exact hsym 3 2 (g.hD 2 3 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) rfl
    · exact absurd hjk (by simp [FreeIdx])
  hY := g.hY
  hL := g.hL
  hM := g.hM

end TighterGramLimits

/-- Single scalar rounding-budget inequality replacing all twenty-eight remaining short box bounds
and all twenty-five long box bounds. Dead slots (`a.source.val i = 0`) contribute `0 ≤ 0`. -/
def residualRounding (a : Replay) (m : Fin 64 → ℝ) (l : Fin 25 → ℝ) : Prop :=
  (∑ i ∈ residualFinset, (a.source.val i : ℝ) * m i) + dot a.long l ≤
    (∑ i ∈ residualFinset, |(a.source.val i : ℝ)| * 4) + ∑ j : Fin 25, |(a.long j : ℝ)| * 4

/-- Individual box bounds on live short slots (where `a.source.val i ≠ 0`) and on long slots
imply `residualRounding`; dead slots (`a.source.val i = 0`, in particular `{18, 19, 32, 35}` on
all three intervals and `{43, 44}` on `high`) need no bound at all. -/
theorem residualRounding_of_live_boxes {a : Replay} {m : Fin 64 → ℝ} {l : Fin 25 → ℝ}
    (hshort : ∀ i ∈ residualFinset, a.source.val i ≠ 0 → |m i| ≤ 4)
    (hlong : ∀ j : Fin 25, a.long j ≠ 0 → |l j| ≤ 4) :
    residualRounding a m l := by
  refine add_le_add (Finset.sum_le_sum fun i hi => ?_) (Finset.sum_le_sum fun j _ => ?_)
  · by_cases hs : a.source.val i = 0
    · simp [hs]
    · exact (le_abs_self _).trans ((abs_mul _ _).le.trans
        (mul_le_mul_of_nonneg_left (hshort i hi hs) (abs_nonneg _)))
  · by_cases hl : a.long j = 0
    · simp [hl]
    · exact (le_abs_self _).trans ((abs_mul _ _).le.trans
        (mul_le_mul_of_nonneg_left (hlong j hl) (abs_nonneg _)))

/-- All four dead slots `{18, 19, 32, 35}` have zero coefficient in `a.source` on `low`, `mid`,
and `high`; slots `43` and `44` also vanish on `high`. -/
theorem source_deadSlots_zero :
    (∀ i : Fin 64, i.val ∈ deadSlots → low.source.val i = 0) ∧
    (∀ i : Fin 64, i.val ∈ deadSlots → mid.source.val i = 0) ∧
    (∀ i : Fin 64, i.val ∈ deadSlots ∪ {43, 44} → high.source.val i = 0) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- The temporary slots `58..63` have zero coefficient in `a.source` on all three intervals. -/
theorem source_temp_zero :
    (∀ i : Fin 64, 58 ≤ i.val → low.source.val i = 0) ∧
    (∀ i : Fin 64, 58 ≤ i.val → mid.source.val i = 0) ∧
    (∀ i : Fin 64, 58 ≤ i.val → high.source.val i = 0) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- A strictly leaner chart state: `ChartCore`, `ExteriorTraceLimits`, `hBT`,
`TighterGramLimits`, ONLY the two remaining exterior Gram traces (`traceBG → m 3`, `t₃ → m 22`),
and the single scalar inequality `residualRounding`.
No `ExteriorGramLimits`, no interval-specific residual `B`, and no per-slot box bounds on
`residualSlots` or `l` are asked for. -/
structure TighterChartState (a : Replay) (p : Mega9OuterParams) (H : ℝ) extends
    ChartCore a p H where
  ext : ExteriorTraceLimits a m
  hBT : Tendsto (fun i => cubeTrace (ext.S i)) ext.l (𝓝 (m 2))
  grams : TighterGramLimits a m ext
  hBG : Tendsto (fun i => traceBG (ext.S i)) ext.l (𝓝 (m 3))
  hT3 : Tendsto (fun i => t₃ (ext.S i)) ext.l (𝓝 (m 22))
  rounding : residualRounding a m l

namespace TighterChartState

variable {a : Replay} {p : Mega9OuterParams} {H : ℝ}

/-- Replace `m` on `residualSlots` (with `±4`/`0`) and on the temporary slots `58..63` (with
the six ultrafilter limits), and replace `l` with `±4`. -/
def patchM (a : Replay) (m : Fin 64 → ℝ) (x : Fin 6 → ℝ) (i : Fin 64) : ℝ :=
  if i.val ∈ residualSlots then
    if a.source.val i = 0 then 0 else if 0 ≤ a.source.val i then 4 else -4
  else if h : 58 ≤ i.val then x ⟨i.val - 58, by omega⟩
  else m i

def patchL (a : Replay) (j : Fin 25) : ℝ :=
  if 0 ≤ a.long j then 4 else -4

theorem patchM_eq {m : Fin 64 → ℝ} {x : Fin 6 → ℝ} {i : Fin 64}
    (h1 : i.val ∉ residualSlots) (h2 : ¬ 58 ≤ i.val) :
    patchM a m x i = m i := by
  simp [patchM, h1, h2]

theorem patchM_temp {m : Fin 64 → ℝ} {x : Fin 6 → ℝ} (k : Fin 6) :
    patchM a m x ⟨58 + k.val, by omega⟩ = x k := by
  have h1 : 58 + k.val ∉ residualSlots := by
    simp only [residualSlots, Finset.mem_filter, Finset.mem_Ico]
    omega
  have h2 : 58 ≤ 58 + k.val := by omega
  simp only [patchM, h1, ite_false, h2, dite_true]
  congr 1
  ext
  simp

theorem patchM_small {m : Fin 64 → ℝ} {x : Fin 6 → ℝ} (i : Fin 64)
    (hi : i.val ∈ residualSlots) : |patchM a m x i| ≤ 4 := by
  simp only [patchM, hi, ite_true]
  split_ifs <;> norm_num

theorem patchL_abs (j : Fin 25) : |patchL a j| ≤ 4 := by
  simp only [patchL]
  split_ifs <;> norm_num

theorem source_mul_patchM_of_mem {m : Fin 64 → ℝ} {x : Fin 6 → ℝ} (i : Fin 64)
    (hi : i.val ∈ residualSlots) :
    (a.source.val i : ℝ) * patchM a m x i = |(a.source.val i : ℝ)| * 4 := by
  simp only [patchM, hi, ite_true]
  split_ifs with h0 hpos
  · simp [h0]
  · rw [abs_of_nonneg (Rat.cast_nonneg.mpr hpos)]
  · rw [abs_of_neg (Rat.cast_lt_zero.mpr (lt_of_not_ge hpos))]; ring

theorem long_mul_patchL (j : Fin 25) :
    (a.long j : ℝ) * patchL a j = |(a.long j : ℝ)| * 4 := by
  simp only [patchL]
  split_ifs with hpos
  · rw [abs_of_nonneg (Rat.cast_nonneg.mpr hpos)]
  · rw [abs_of_neg (Rat.cast_lt_zero.mpr (lt_of_not_ge hpos))]; ring

theorem sourceCost_le_patch (u : TighterChartState a p H)
    (htemp : ∀ i : Fin 64, 58 ≤ i.val → a.source.val i = 0) (x : Fin 6 → ℝ) (I P E W : ℝ) :
    sourceCost a p u.m u.l I P E W ≤ sourceCost a p (patchM a u.m x) (patchL a) I P E W := by
  have heq (i : Fin 64) (hi : i.val < 7) : patchM a u.m x i = u.m i :=
    patchM_eq (by simp [residualSlots]; omega) (by omega)
  have h1 : patchM a u.m x 1 = u.m 1 := heq 1 (by decide)
  have h3 : patchM a u.m x 3 = u.m 3 := heq 3 (by decide)
  have hp : a.paths (patchM a u.m x) = a.paths u.m := by
    simp only [Replay.paths, heq 4 (by decide), heq 5 (by decide), heq 6 (by decide)]
  have hdiff : value a.source u.m + dot a.long u.l ≤
      value a.source (patchM a u.m x) + dot a.long (patchL a) := by
    have hsrc : value a.source (patchM a u.m x) - value a.source u.m =
        (∑ i ∈ residualFinset, |(a.source.val i : ℝ)| * 4) -
          ∑ i ∈ residualFinset, (a.source.val i : ℝ) * u.m i := by
      simp only [value, dot, ← Finset.sum_sub_distrib]
      rw [← Finset.sum_subset (subset_univ residualFinset) fun i _ hi => ?_]
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [source_mul_patchM_of_mem i (Finset.mem_filter.mp hi).2]
      · have hnr : i.val ∉ residualSlots := by simpa [residualFinset] using hi
        by_cases h58 : 58 ≤ i.val
        · simp [htemp i h58]
        · rw [patchM_eq hnr h58, sub_self]
    have hlong : dot a.long (patchL a) = ∑ j : Fin 25, |(a.long j : ℝ)| * 4 :=
      Finset.sum_congr rfl fun j _ => long_mul_patchL j
    have hrr := u.rounding
    unfold residualRounding at hrr
    linarith only [hsrc, hlong, hrr]
  simp only [sourceCost, h1, h3, hp]
  linarith only [hdiff]

/-- Every diagonal of `sevenGram` with `N = pairN` is eventually bounded above by its target
diagonal plus `ε`. -/
theorem sevenGram_diag_le_all (u : TighterChartState a p H) (hc : 0 < (a.q.c : ℝ))
    (hb : (u.m 1 / (a.q.c : ℝ)) ^ 2 ≤ a.b u.m) (j : Fin 7) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in u.ext.l, sevenGram (u.ext.S i) (u.ext.δ i) (pairN (u.ext.S i)) j j ≤
      readGram a.exterior u.m j j + ε := by
  fin_cases j
  · exact sevenGram_A_A_le_eventually u.ext hc _ ε hε
  · dsimp only
    have ht : Tendsto (fun i => sevenGram (u.ext.S i) (u.ext.δ i) (pairN (u.ext.S i)) 1 1)
        u.ext.l (𝓝 (u.m 8)) :=
      u.ext.h₂.congr fun i => (sevenGram_B_B _ _ (by positivity)).symm
    change ∀ᶠ i in u.ext.l, _ ≤ readGram a.exterior u.m 1 1 + ε
    rw [exterior_B_B]
    exact ((tendsto_order.1 ht).2 _ (lt_add_of_pos_right _ hε)).mono fun i hi => hi.le
  · dsimp only
    have ht := sevenGram_C'_C'_tendsto u.ext fun i => pairN (u.ext.S i)
    exact ((tendsto_order.1 ht).2 _ (lt_add_of_pos_right _ hε)).mono fun i hi => hi.le
  · dsimp only
    have ht : Tendsto (fun i => sevenGram (u.ext.S i) (u.ext.δ i) (pairN (u.ext.S i)) 3 3)
        u.ext.l (𝓝 ((u.m 1 / (a.q.c : ℝ)) ^ 2)) :=
      ((u.ext.hH.div u.ext.hr hc.ne').pow 2).congr fun i =>
        (sevenGram_D_D _ _ (u.ext.nonempty i)).symm
    change ∀ᶠ i in u.ext.l, _ ≤ readGram a.exterior u.m 3 3 + ε
    rw [exterior_D_D]
    exact ((tendsto_order.1 ht).2 _ (lt_add_of_pos_right _ hε)).mono fun i hi =>
      hi.le.trans (by linarith only [hb])
  · exact sevenGram_E'_E'_le u.ext hc hb _ ε hε
  · dsimp only
    have ht := (moment_one_tendsto' u.ext).pow 2
    change ∀ᶠ i in u.ext.l, sevenGram (u.ext.S i) (u.ext.δ i) (pairN (u.ext.S i)) 5 5 ≤
      readGram a.exterior u.m 5 5 + ε
    rw [exterior_G_G, u.grams.one, mul_one]
    exact ((tendsto_order.1 ht).2 _ (lt_add_of_pos_right _ hε)).mono fun i hi =>
      (sevenGram_G_G_le _ _ (u.ext.hq i) (u.ext.nonempty i)).trans hi.le
  · exact sevenGram_pairN_pairN_le_eventually u.ext hc hb u.grams.hL ε hε

/-- Every entry of `sevenGram` with `N = pairN` is eventually bounded in absolute value, so it
has a limit along any ultrafilter refining `u.ext.l`. -/
theorem sevenGram_entry_ultrafilter_limit (u : TighterChartState a p H)
    (hc : 0 < (a.q.c : ℝ)) (hb : (u.m 1 / (a.q.c : ℝ)) ^ 2 ≤ a.b u.m) (j k : Fin 7) :
    ∃ x : ℝ, Tendsto (fun i => sevenGram (u.ext.S i) (u.ext.δ i) (pairN (u.ext.S i)) j k)
      (Ultrafilter.of u.ext.l : Filter u.ext.ι) (𝓝 x) := by
  let U : Ultrafilter u.ext.ι := Ultrafilter.of u.ext.l
  have hle : (U : Filter u.ext.ι) ≤ u.ext.l := Ultrafilter.of_le u.ext.l
  set Mj := max (readGram a.exterior u.m j j + 1) 0
  set Mk := max (readGram a.exterior u.m k k + 1) 0
  refine ultrafilter_exists_limit U _ (M := Real.sqrt (Mj * Mk)) ?_
  have hj := hle (sevenGram_diag_le_all u hc hb j 1 zero_lt_one)
  have hk := hle (sevenGram_diag_le_all u hc hb k 1 zero_lt_one)
  filter_upwards [hj, hk] with i hij hik
  have hpsd := sevenGram_posSemidef (u.ext.S i) (u.ext.δ i) (pairN (u.ext.S i))
  have hsq := sq_le_of_posSemidef hpsd j k
  have hdj : 0 ≤ sevenGram (u.ext.S i) (u.ext.δ i) (pairN (u.ext.S i)) j j := hpsd.diag_nonneg
  have hdk : 0 ≤ sevenGram (u.ext.S i) (u.ext.δ i) (pairN (u.ext.S i)) k k := hpsd.diag_nonneg
  have hMj : 0 ≤ Mj := le_max_right _ _
  have hMk : 0 ≤ Mk := le_max_right _ _
  refine abs_le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (mul_nonneg hMj hMk)]
  exact hsq.trans (mul_le_mul (hij.trans (le_max_left _ _)) (hik.trans (le_max_left _ _)) hdk hMj)

/-- **The `SharpChartState` of `FinalConcreteBoxes`** constructed from `TighterChartState`,
given `0 < c`, `(H / c)² ≤ b`, and `a.source.val i = 0` for `58 ≤ i`. -/
def toSharpChartState {B' : (m : Fin 64 → ℝ) → ExteriorTraceLimits a m → Prop}
    (u : TighterChartState a p H) (hc : 0 < (a.q.c : ℝ))
    (hb : (u.m 1 / (a.q.c : ℝ)) ^ 2 ≤ a.b u.m)
    (htemp : ∀ i : Fin 64, 58 ≤ i.val → a.source.val i = 0)
    (hB : ∀ (m' : Fin 64 → ℝ) (e' : ExteriorTraceLimits a m'),
      e'.ι = u.ext.ι → (∀ i : Fin 64, i.val < 58 → i.val ∉ residualSlots → m' i = u.m i) →
      (Tendsto (fun i => t₃ (e'.S i)) e'.l (𝓝 (m' 22))) → B' m' e') :
    SharpChartState a p H B' := by
  let U : Ultrafilter u.ext.ι := Ultrafilter.of u.ext.l
  have hle : (U : Filter u.ext.ι) ≤ u.ext.l := Ultrafilter.of_le u.ext.l
  let p0 := sevenGram_entry_ultrafilter_limit u hc hb 1 4
  let p1 := sevenGram_entry_ultrafilter_limit u hc hb 3 4
  let p2 := sevenGram_entry_ultrafilter_limit u hc hb 0 5
  let p3 := sevenGram_entry_ultrafilter_limit u hc hb 2 6
  let p4 := sevenGram_entry_ultrafilter_limit u hc hb 4 6
  let p5 := sevenGram_entry_ultrafilter_limit u hc hb 5 6
  let x : Fin 6 → ℝ := ![p0.choose, p1.choose, p2.choose, p3.choose, p4.choose, p5.choose]
  let m' : Fin 64 → ℝ := patchM a u.m x
  have hm_eq (i : Fin 64) (h1 : i.val < 58) (h2 : i.val ∉ residualSlots) : m' i = u.m i :=
    patchM_eq h2 (by omega)
  have hm0 : m' 0 = u.m 0 := hm_eq 0 (by decide) (by decide)
  have hm1 : m' 1 = u.m 1 := hm_eq 1 (by decide) (by decide)
  have hm2 : m' 2 = u.m 2 := hm_eq 2 (by decide) (by decide)
  have hm3 : m' 3 = u.m 3 := hm_eq 3 (by decide) (by decide)
  have hm4 : m' 4 = u.m 4 := hm_eq 4 (by decide) (by decide)
  have hm7 : m' 7 = u.m 7 := hm_eq 7 (by decide) (by decide)
  have hm8 : m' 8 = u.m 8 := hm_eq 8 (by decide) (by decide)
  have hm9 : m' 9 = u.m 9 := hm_eq 9 (by decide) (by decide)
  have hm10 : m' 10 = u.m 10 := hm_eq 10 (by decide) (by decide)
  have hm11 : m' 11 = u.m 11 := hm_eq 11 (by decide) (by decide)
  have hm12 : m' 12 = u.m 12 := hm_eq 12 (by decide) (by decide)
  have hm13 : m' 13 = u.m 13 := hm_eq 13 (by decide) (by decide)
  have hm21 : m' 21 = u.m 21 := hm_eq 21 (by decide) (by decide)
  have hm22 : m' 22 = u.m 22 := hm_eq 22 (by decide) (by decide)
  have hm25 : m' 25 = u.m 25 := hm_eq 25 (by decide) (by decide)
  have hm26 : m' 26 = u.m 26 := hm_eq 26 (by decide) (by decide)
  have hm27 : m' 27 = u.m 27 := hm_eq 27 (by decide) (by decide)
  have hm28 : m' 28 = u.m 28 := hm_eq 28 (by decide) (by decide)
  have hm30 : m' 30 = u.m 30 := hm_eq 30 (by decide) (by decide)
  have hm34 : m' 34 = u.m 34 := hm_eq 34 (by decide) (by decide)
  have hm36 : m' 36 = u.m 36 := hm_eq 36 (by decide) (by decide)
  have hm37 : m' 37 = u.m 37 := hm_eq 37 (by decide) (by decide)
  have hm38 : m' 38 = u.m 38 := hm_eq 38 (by decide) (by decide)
  have hm46 : m' 46 = u.m 46 := hm_eq 46 (by decide) (by decide)
  have hm48 : m' 48 = u.m 48 := hm_eq 48 (by decide) (by decide)
  have hm55 : m' 55 = u.m 55 := hm_eq 55 (by decide) (by decide)
  have hm56 : m' 56 = u.m 56 := hm_eq 56 (by decide) (by decide)
  have hm57 : m' 57 = u.m 57 := hm_eq 57 (by decide) (by decide)
  have hmb : a.b m' = a.b u.m := by simp [Replay.b, intervalBound, hm0, hm1, hm7]
  let e' : ExteriorTraceLimits a m' :=
    { ι := u.ext.ι
      l := (U : Filter u.ext.ι)
      neBot := inferInstance
      K := u.ext.K
      field := u.ext.field
      fintype := u.ext.fintype
      decEq := u.ext.decEq
      S := u.ext.S
      δ := u.ext.δ
      hq := u.ext.hq
      hn := u.ext.hn
      hcl := u.ext.hcl
      hx := u.ext.hx.mono_left hle
      hr := u.ext.hr.mono_left hle
      hm := by rw [hm56, hm1]; exact u.ext.hm.mono_left hle
      hd := u.ext.hd.mono_left hle
      hdp := u.ext.hdp
      hcut := u.ext.hcut.mono_left hle
      hH := by rw [hm1]; exact u.ext.hH.mono_left hle
      h₆ := by rw [hm9]; exact u.ext.h₆.mono_left hle
      h₈ := by rw [hm55]; exact u.ext.h₈.mono_left hle
      h₂ := by rw [hm8]; exact u.ext.h₂.mono_left hle
      h₁ := by rw [hm7]; exact u.ext.h₁.mono_left hle
      hP := by rw [hm21]; exact u.ext.hP.mono_left hle
      hac := by rw [hm57, hm1, hm3, hm9]; exact u.ext.hac.mono_left hle
      hae := by rw [hm11, hm9]; exact u.ext.hae.mono_left hle }
  have hT3' : Tendsto (fun i => t₃ (e'.S i)) e'.l (𝓝 (m' 22)) := by
    rw [hm22]; exact u.hT3.mono_left hle
  have hg' : TighterGramLimits a m' e' :=
    { one := by rw [hm0]; exact u.grams.one
      hZ₀ := by rw [hm10]; exact u.grams.hZ₀.mono_left hle
      hC := fun j k hjk => by
        rw [hm0, hm1, hm4, hm7, hm9, hm10, hm11, hm12, hm13]
        exact (u.grams.hC j k hjk).mono_left hle
      hD := fun j k hjk => by
        rw [hm1, hm9, hm55, hm10, hm11, hm25, hm26, hm27, hm36, hm37]
        exact (u.grams.hD j k hjk).mono_left hle
      hY := by rw [hm25]; exact u.grams.hY.mono_left hle
      hL := by rw [hm34, hm46, hm48]; exact u.grams.hL.mono_left hle
      hM := by rw [hm28, hm30, hm38]; exact u.grams.hM.mono_left hle }
  have hsev : ExteriorGramLimits a m' e' :=
    { N := fun i => pairN (e'.S i)
      hoff := fun j k hjk hnd => by
        have hm58 : m' 58 = p0.choose := by
          simpa [x] using patchM_temp (a := a) (m := u.m) (x := x) 0
        have hm59 : m' 59 = p1.choose := by
          simpa [x] using patchM_temp (a := a) (m := u.m) (x := x) 1
        have hm60 : m' 60 = p2.choose := by
          simpa [x] using patchM_temp (a := a) (m := u.m) (x := x) 2
        have hm61 : m' 61 = p3.choose := by
          simpa [x] using patchM_temp (a := a) (m := u.m) (x := x) 3
        have hm62 : m' 62 = p4.choose := by
          simpa [x] using patchM_temp (a := a) (m := u.m) (x := x) 4
        have hm63 : m' 63 = p5.choose := by
          simpa [x] using patchM_temp (a := a) (m := u.m) (x := x) 5
        fin_cases j <;> fin_cases k <;> dsimp only
        all_goals try (exfalso; revert hjk; decide)
        all_goals try (exfalso; apply hnd; simp [SevenDerived]; done)
        · simpa [readGram, Replay.exterior, dot_unit] using
            sevenGram_A_B_tendsto e' hc (by rw [hm2]; exact u.hBT.mono_left hle) _
        · simpa [readGram, Replay.exterior, dot_unit] using sevenGram_A_D_tendsto e' hc _
        · simpa [readGram, Replay.exterior, dot_unit, hm60] using p2.choose_spec
        · simpa [readGram, Replay.exterior, dot_unit] using sevenGram_A_pairN_tendsto e' hc
        · simpa [readGram, Replay.exterior, dot_unit, val_sub, val_mul] using
            sevenGram_B_C'_tendsto e' hc _
        · simpa [readGram, Replay.exterior, dot_unit, hm58] using p0.choose_spec
        · simpa [readGram, Replay.exterior, dot_unit, hm3] using
            (u.hBG.mono_left hle).congr fun i => (sevenGram_B_G _ _).symm
        · simpa [readGram, Replay.exterior, dot_unit] using
            hT3'.congr fun i =>
              (sevenGram_B_pairN (e'.hq i) (e'.hcl i) (e'.nonempty i) _).symm
        · simpa [readGram, Replay.exterior, dot_unit, hm58] using
            p0.choose_spec.congr fun i => sevenGram_B_E'_eq_C'_D _ _
        · exact sevenGram_C'_E'_tendsto e' _
        · simpa [readGram, Replay.exterior, dot_unit, hm61] using p3.choose_spec
        · simpa [readGram, Replay.exterior, dot_unit, hm59] using p1.choose_spec
        · simpa [readGram, Replay.exterior, dot_unit, hm10] using
            (u.grams.hZ₀.mono_left hle).congr fun i => (sevenGram_D_G _ _).symm
        · simpa [readGram, Replay.exterior, dot_unit] using
            hg'.hY.congr fun i =>
              (sevenGram_D_pairN (e'.hq i) (e'.hcl i) (e'.nonempty i) _).symm
        · simpa [readGram, Replay.exterior, dot_unit, hm62] using p4.choose_spec
        · simpa [readGram, Replay.exterior, dot_unit, hm63] using p5.choose_spec
      hdiag := fun j hnd ε hε => by
        have hb' : (m' 1 / (a.q.c : ℝ)) ^ 2 ≤ a.b m' := by rw [hm1, hmb]; exact hb
        fin_cases j <;> dsimp only
        all_goals try (exfalso; apply hnd; simp [SevenDerived]; done)
        · exact sevenGram_A_A_le_eventually e' hc _ ε hε
        · have ht := sevenGram_C'_C'_tendsto e' fun i => pairN (e'.S i)
          exact ((tendsto_order.1 ht).2 _ (lt_add_of_pos_right _ hε)).mono fun i hi => hi.le
        · exact sevenGram_E'_E'_le e' hc hb' _ ε hε
        · exact sevenGram_pairN_pairN_le_eventually e' hc hb' hg'.hL ε hε }
  exact
    { u.toChartCore with
      m := m'
      l := patchL a
      atH := by rw [hm1]; exact u.atH
      mean := by rw [hm1]; exact u.mean
      second := by rw [hm56]; exact u.second
      chart := by rw [hm2]; exact u.chart
      hW := by rw [hm57]; exact u.hW
      upper := u.upper.trans (add_le_add (sourceCost_le_patch u htemp x _ _ _ _) le_rfl)
      ext := e'
      hBT := by rw [hm2]; exact u.hBT.mono_left hle
      grams := hg'.toSharpGramLimits hc
      sevens := hsev
      smallRest := fun i h7 h56 hb' hm' =>
        patchM_small i (by simp [residualSlots, h7, h56, hb', hm'])
      long := patchL_abs
      extra := hB m' e' rfl hm_eq hT3' }

end TighterChartState

variable {H : ℝ}

/-- The first-interval sharp state from a `TighterChartState`. -/
def TighterChartState.toLow (u : TighterChartState low finalLow H)
    (hH : H ∈ Set.Icc 0 (161 / 100000)) :
    SharpChartState low finalLow H (LowT3Trace low) :=
  u.toSharpChartState low_c_pos
    (sq_div_le_b_of_interval low u.m (by rw [low_hi]; norm_num) u.grams.one low_c_pos
      (by rw [low_lo, u.atH]; exact hH.1) (by rw [low_hi, u.atH]; exact hH.2))
    source_temp_zero.1 (fun _ _ _ _ hT => hT)

/-- The middle-interval sharp state from a `TighterChartState`. -/
def TighterChartState.toMid (u : TighterChartState mid finalMid H)
    (hH : H ∈ Set.Icc (161 / 100000) (6 / 1000)) :
    SharpChartState mid finalMid H (NoResidual mid) :=
  u.toSharpChartState mid_c_pos
    (sq_div_le_b_of_interval mid u.m (by rw [mid_hi]; norm_num) u.grams.one mid_c_pos
      (by rw [mid_lo, u.atH]; exact hH.1) (by rw [mid_hi, u.atH]; exact hH.2))
    source_temp_zero.2.1 (fun _ _ _ _ _ => trivial)

/-- The last-interval sharp state from a `TighterChartState`. -/
def TighterChartState.toHigh (u : TighterChartState high finalHigh H) :
    SharpChartState high finalHigh H (NoResidual high) :=
  u.toSharpChartState high_c_pos
    (sq_div_le_b_of_hi_zero high u.m (by rw [high_hi]; norm_num)
      (anovaLevels_of_cubeTrace u.ext high_c_pos u.hBT).jensen)
    source_temp_zero.2.2 (fun _ _ _ _ _ => trivial)

/-- The strictly tighter input for the `0.59395` bound: on each interval a `TighterChartState`.
Compared with `FinalConcreteBoxes.FinalSharpConcreteInput`:
* `ExteriorGramLimits` is completely discharged (replaced only by the two scalar traces
 `traceBG → m 3` and `t₃ → m 22`, with the seventh vector fixed to `pairN`, the six
 temporary slots `58..63` eliminated by ultrafilter compactness, and all other eighteen entries
 proved from `ExteriorTraceLimits`, `hBT`, `hZ₀`, `hY`, `hL`);
* `SharpGramLimits` is reduced to `TighterGramLimits` (discharging `C_*(1, 1)`, `C_*(2, 3)`,
 `C_*(3, 2)`, `D_*(0, 2)`, `D_*(2, 0)`, unifying `C_*(1, 3) = D_*(0, 1) = traceDG`, and using
 symmetry);
* `LowT3Trace` is unified into `hT3` (so no interval-specific residual `B` remains);
* all twenty-eight remaining short box bounds and twenty-five long box bounds (including the
 unconditionally discharged dead slots `{18, 19, 32, 35}` and `{43, 44}` on `high`) collapse
 to the single scalar inequality `residualRounding`. -/
structure FinalTighterConcreteInput : Prop where
  low : ∀ {H : ℝ}, SignedChainBridge.LimitingCliqueLaw (11879 / 20000) H →
    H ∈ Set.Icc 0 (161 / 100000) →
    Nonempty (TighterChartState FinalAssembly.low finalLow H)
  mid : ∀ {H : ℝ}, SignedChainBridge.LimitingCliqueLaw (11879 / 20000) H →
    H ∈ Set.Icc (161 / 100000) (6 / 1000) →
    Nonempty (TighterChartState FinalAssembly.mid finalMid H)
  high : ∀ {Hr : ℝ}, SignedChainBridge.LimitingCliqueLaw (2969 / 5000) Hr →
    6 / 1000 ≤ Hr →
    Nonempty (TighterChartState FinalAssembly.high finalHigh Hr)

/-- The tighter input implies `FinalConcreteBoxes.FinalSharpConcreteInput`. -/
theorem FinalTighterConcreteInput.toSharpInput (h : FinalTighterConcreteInput) :
    FinalSharpConcreteInput where
  low hlim hH := (h.low hlim hH).map fun u => u.toLow hH
  mid hlim hH := (h.mid hlim hH).map fun u => u.toMid hH
  high hlim hH := (h.high hlim hH).map fun u => u.toHigh

/-- `paleyCliqueConst < 0.59395` from the tighter input. -/
theorem cliqueBound_c59395_of_tighterInput (h : FinalTighterConcreteInput) :
    paleyCliqueConst < ((59395 / 100000 : ℝ) : EReal) :=
  cliqueBound_c59395_of_sharpInput h.toSharpInput

/-- **The exact frozen statement of Theorem 1.1 (`Paley.main`)** from the tighter input. -/
theorem main_of_tighterInput (h : FinalTighterConcreteInput) :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), P₀ ≤ p →
      let G := paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4)
      G.indepNum = G.cliqueNum ∧
        (G.cliqueNum : ℝ) ≤ (11879 : ℝ) / 20000 * Real.sqrt (p : ℝ) :=
  main_of_sharpInput h.toSharpInput

/-- The seventeen coarser bounds of Table 1, Rows 6–22, from the tighter input. -/
theorem table1_cascade_of_tighterInput (h : FinalTighterConcreteInput) :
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
  table1_cascade_of_sharpInput h.toSharpInput

/-- Row 12 (`5 / 8`) from the tighter input. -/
theorem row12_of_tighterInput (h : FinalTighterConcreteInput) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) :=
  row12_of_sharpInput h.toSharpInput

end TighterReduction

end Paley.Higher.FinalBoxBoundsAndExteriorReduction

end
