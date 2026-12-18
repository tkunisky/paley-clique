/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.CliqueFiniteFieldChartConstruction

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete higher exterior coordinates and single-scalar-inequality reduction of `Paley.main`

This module constructs the concrete four higher exterior coordinates
`cliqueExtWHi S κ : extIndex S → Fin 4 → ℝ` on `extIndex S = S × S × S × Sᶜ`, completing the
canonical five-coordinate exterior vector `cliqueExtVec S κ = (w₀, w₁, w₂, w₃, w₄)` directly from
the finite-field clique `S ⊆ ℙ¹(K)` and reducing the `0.59395` final bound to a single asymptotic
scalar inequality with zero free chart vectors.

## 1. Exact correspondence with `mega9WE`, `mega9KE`, and the five exterior columns

In the positive triple chart with distinct clique marks `(i, j, k)` and remaining clique indicator
`v_{ijk} = LastCross.tripleV S i j k = cliqueVec (((S.erase i).erase j).erase k)`, the nine
positive-root columns are `g_r(V) v` (`0 ≤ r ≤ 3`), `X g_r(V) v` (`0 ≤ r ≤ 3`), and `X² v`, with
`g₀(t) = 1`, `g₁(t) = t - κ`, `g₂(t) = t² - 1`, `g₃(t) = t³ - 2 t`.
The matrix `mega9WE` embeds `Fin 5` into the last five coordinates (`4..8`), so the five exterior
columns restricted off the clique `Sᶜ` in the common unswitched gauge (factoring out the common
row sign `C_{zi} C_{zj} C_{zk} ∈ {±1}`, which leaves every quadratic form invariant) are:

* `w₀ = extW0 S = TwoCopies.weight S`: `mask i j k z * extW S z = (X g₀(V) v_S)_z`;
* `w_{r+1} = cliqueExtWHi S κ · r.castSucc` (`r : Fin 3`): on pairwise distinct marks `(i, j, k)`,
 `mask i j k z * (projU K *ᵥ (fun a => vertexPolyVec κ (quartetV K i j k a) r *`
 `tripleV S i j k a)) z = (X g_{r+1}(V) v_{ijk})_z`, and `0` on mark coincidences;
* `w₄ = cliqueExtWHi S κ · 3`: on pairwise distinct marks `(i, j, k)`,
 `LastCross.secondImage i j k (LastCross.tripleV S i j k) z = (X² v_{ijk})_z`, and `0` on mark
 coincidences.

Every coordinate matches the exact signs and normalization of `mega9KE`:
* `-p.a * w₀²` cancels the `p.a` charge in `mega9KStar`;
* `-p.beta * s * w₀²` produces `-p.beta * W` (`W → tr.m 57`);
* `+2 * p.delta * F(s) * w₀²` is the exterior kernel face identity `L(K) = E[⟨w, F(V) w⟩]`;
* `-2 * p.x r * w₀ * w_{r+1}` cancels the `p.x` terms in `mega9KStar`;
* `+2 * (s * exchange 0 r + F(s) * exchange 1 r) * w₀ * w_{r+1}` is the weighted exterior exchange;
* `+2 * (s * exchangeLast 0 + F(s) * exchangeLast 1) * w₀ * w₄` is the last cross entry.

## 2. Unconditional finite-field `L²` bounds and algebraic cancellations

* **Uniform weighted `L²` bound**: by orthogonality of `projU K` and Hasse's bound on distinct
 quadruples over every prime field `ZMod p` (`p ≡ 1 (mod 4)`), every clique `S` with `4 ≤ |S|`
 obeys `∑ j, extWeight S j * sqNorm (cliqueExtWHi S κ j) ≤ 3 * cliqueM κ ^ 2 + 1`
 (`sum_extWeight_cliqueExtWHi_sqNorm_le`), hence
 `∑ j, extWeight S j * sqNorm (cliqueExtVec S κ j) ≤ 3 * cliqueM κ ^ 2 + 2`
 (`sum_extWeight_cliqueExtVec_sqNorm_le`).
* **Exact finite-field cross-moment identity**: for every `r : Fin 3`,
 `∑ j, extWeight S j * (extW0 S j * cliqueExtWHi S κ j r.castSucc)` equals an explicit weighted
 sum over `Quartet.orderedQuadruples S` involving `1 - c_p²` and `TwoCopies.mean`
 (`sum_extWeight_w0_mul_wHi_eq`), and `TwoCopies.mean` matches `tripleAvg` up to an explicit
 uniform `O(1 / n + 1 / √q + |κ - c_p|)` shift (`twoCopies_mean_eq_tripleAvg`).
 Consequently, along every `StrictConvergentPrimeCliqueTraces a H`, all `p.a` terms and all
 three `p.x` terms cancel asymptotically between `I_k` and `E_k`
 (`ext_w0_sq_sub_interior_a_tendsto_zero`, `ext_w0_mul_wHi_sub_interior_tendsto_zero`), while the
 Lagrange-multiplier block `p.L` in `I_k` vanishes identically at every finite field
 (`sum_quartet_uncharged_starForm_eq`).
* **Quantitative finite-field last-cross link**: for any `F : ℝ → ℝ` bounded by `B` on `[-2, 2]`,
 `∑ j, extWeight S j * (F (extVal j) * extW0 S j * cliqueExtWHi S κ j 3)` matches
 `(3 / 4) * ((n - 1)(n - 2) / n²) * ratio n * LastCross.pairMean S F c` up to an explicit
 `O(B / √n)` error (`abs_sum_extWeight_w0_w4_sub_pairMean_le`), connecting `w₄` directly to
 `LastCross.finite_last_cross`.
* **Exact uncharged balance reduction**: `I_k + E_k` reduces up to `o(1)` to `reducedSourceBalance`
 (only the fee, `lam4`, `delta`, `exchange`, and `exchangeLast` terms), and `W_k → tr.m 57`
 (`uncharged_star_plus_ext_sub_reduced_tendsto_zero`, `sourceCost_sub_reduced_tendsto_zero`).

## 3. Single-scalar-inequality reduction and what remains open

`SingleScalarSourceBound a p H tr` fixes all chart vectors `(y, z₁, z₂, d, w)` canonically to
`cliqueTripleVec` and `cliqueExtVec` and asks only for the single asymptotic scalar inequality
`upper_asymp` (with convenience constructors `ofCoreMargin` at zero residuals and empty second
root, `ofReducedBalance` using `reducedSourceBalance` and `tr.m 57`, and
`ofReducedBalanceWithRoot` allowing optional second-root vectors and boxed residuals).
`FinalSingleScalarSourceInput` quantifies this over `finalLow`, `finalMid`, and `finalHigh` and
implies `FinalCliqueChartDataInput`, hence the frozen `Paley.main` statement at `0.59395`,
`paleyCliqueConst < 0.59395`, Table 1 Rows 6–22, and Row 12.

What remains open is discharging `FinalSingleScalarSourceInput` itself, where the open-path
comparison, marginal law, and chart-transfer theorems enter to bound `totalChartEnergy` by the
signed and tree `sourceCost`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Higher.FinalHigherExteriorCoordsConstruction

open Filter Finset Matrix MeasureTheory Topology
open Paley.Spectral Paley.Tree Paley.Higher.Exterior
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
open scoped BigOperators

/-! ## Section 1: Concrete higher exterior coordinates and unconditional `L²` bounds -/

section ConcreteHigherCoords

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Predicate that the three clique marks of an exterior index are pairwise distinct. -/
def extDistinct {S : Finset (Option K)} (j : extIndex S) : Prop :=
  j.1.val ≠ j.2.1.val ∧ j.1.val ≠ j.2.2.1.val ∧ j.2.1.val ≠ j.2.2.1.val

instance extDistinct_decidable {S : Finset (Option K)} (j : extIndex S) :
    Decidable (extDistinct j) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Weighted clique input vector `g_{r+1}(V_{ijk·}) · v_{ijk}` supported on `S \ {i, j, k}`,
for `r : Fin 3` indexing `![t - κ, t² - 1, t³ - 2 t]`. -/
def cliqueWeightedInput (S : Finset (Option K)) (κ : ℝ) (i j k : Option K) (r : Fin 3) :
    Option K → ℝ :=
  fun a => vertexPolyVec κ (Quartet.quartetV K i j k a) r * LastCross.tripleV S i j k a

/-- The four concrete higher exterior coordinates `(w₁, w₂, w₃, w₄)` on `extIndex S`:
`X g₁(V) v`, `X g₂(V) v`, `X g₃(V) v`, and `X² v` in the common unswitched gauge on distinct
marks, and `0` on mark coincidences. -/
def cliqueExtWHi (S : Finset (Option K)) (κ : ℝ) (j : extIndex S) : Fin 4 → ℝ :=
  if extDistinct j then
    ![TwoCopies.mask j.1.val j.2.1.val j.2.2.1.val j.2.2.2.val *
        (projU K *ᵥ cliqueWeightedInput S κ j.1.val j.2.1.val j.2.2.1.val 0) j.2.2.2.val,
      TwoCopies.mask j.1.val j.2.1.val j.2.2.1.val j.2.2.2.val *
        (projU K *ᵥ cliqueWeightedInput S κ j.1.val j.2.1.val j.2.2.1.val 1) j.2.2.2.val,
      TwoCopies.mask j.1.val j.2.1.val j.2.2.1.val j.2.2.2.val *
        (projU K *ᵥ cliqueWeightedInput S κ j.1.val j.2.1.val j.2.2.1.val 2) j.2.2.2.val,
      LastCross.secondImage j.1.val j.2.1.val j.2.2.1.val
        (LastCross.tripleV S j.1.val j.2.1.val j.2.2.1.val) j.2.2.2.val]
  else 0

/-- The full five-coordinate concrete exterior vector `(w₀, w₁, w₂, w₃, w₄)` on `extIndex S`. -/
def cliqueExtVec (S : Finset (Option K)) (κ : ℝ) (j : extIndex S) : Fin 5 → ℝ :=
  extVec S (cliqueExtWHi S κ) j

/-- Explicit unconditional uniform weighted `L²` bound `3 * cliqueM κ ^ 2 + 1` for
`cliqueExtWHi S κ`. -/
def cliqueExtBEHi (κ : ℝ) : ℝ := 3 * cliqueM κ ^ 2 + 1

theorem cliqueExtBEHi_nonneg (κ : ℝ) : 0 ≤ cliqueExtBEHi κ := by
  unfold cliqueExtBEHi
  positivity

theorem cliqueExtVec_zero (S : Finset (Option K)) (κ : ℝ) (j : extIndex S) :
    cliqueExtVec S κ j 0 = extW0 S j := rfl

theorem cliqueExtVec_succ (S : Finset (Option K)) (κ : ℝ) (j : extIndex S) (a : Fin 4) :
    cliqueExtVec S κ j a.succ = cliqueExtWHi S κ j a := rfl

private lemma cliqueExtWHi_r_apply {S : Finset (Option K)} (κ : ℝ) {j : extIndex S}
    (hd : extDistinct j) (r : Fin 3) :
    cliqueExtWHi S κ j r.castSucc =
      TwoCopies.mask j.1.val j.2.1.val j.2.2.1.val j.2.2.2.val *
        (projU K *ᵥ cliqueWeightedInput S κ j.1.val j.2.1.val j.2.2.1.val r) j.2.2.2.val := by
  fin_cases r <;> simp [cliqueExtWHi, hd]

private lemma cliqueExtWHi_last_apply {S : Finset (Option K)} (κ : ℝ) {j : extIndex S}
    (hd : extDistinct j) :
    cliqueExtWHi S κ j 3 =
      LastCross.secondImage j.1.val j.2.1.val j.2.2.1.val
        (LastCross.tripleV S j.1.val j.2.1.val j.2.2.1.val) j.2.2.2.val := by
  simp [cliqueExtWHi, hd]

private lemma abs_vertexPolyVec_le_cliqueM_local {κ t : ℝ} (ht : t ∈ Set.Icc (-2 : ℝ) 2)
    (r : Fin 3) : |vertexPolyVec κ t r| ≤ cliqueM κ := by
  have habs : |t| ≤ 2 := abs_le.mpr ht
  have hsq : t ^ 2 ≤ 4 := by nlinarith [ht.1, ht.2]
  fin_cases r
  · change |t - κ| ≤ max 4 (2 + |κ|)
    exact (abs_sub t κ).trans (le_trans (by linarith) (le_max_right 4 (2 + |κ|)))
  · change |t ^ 2 - 1| ≤ max 4 (2 + |κ|)
    have h1 : |t ^ 2 - 1| ≤ 3 := abs_le.mpr ⟨by nlinarith [sq_nonneg t], by linarith⟩
    exact le_trans h1 (le_trans (by norm_num) (le_max_left 4 (2 + |κ|)))
  · change |t ^ 3 - 2 * t| ≤ max 4 (2 + |κ|)
    have hfact : t ^ 3 - 2 * t = t * (t ^ 2 - 2) := by ring
    have h2 : |t ^ 2 - 2| ≤ 2 := abs_le.mpr ⟨by nlinarith [sq_nonneg t], by linarith⟩
    have h3 : |t ^ 3 - 2 * t| ≤ 4 := by
      rw [hfact, abs_mul]
      calc |t| * |t ^ 2 - 2| ≤ 2 * 2 := mul_le_mul habs h2 (abs_nonneg _) (by norm_num)
        _ = 4 := by norm_num
    exact le_trans h3 (le_max_left 4 (2 + |κ|))

private lemma mask_sq_le_one (hq : Fintype.card K % 4 = 1) {S : Finset (Option K)}
    {i j k z : Option K} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hz : z ∈ Sᶜ) :
    TwoCopies.mask i j k z ^ 2 ≤ 1 := by
  have hsq := TwoCopies.mask_sq hq hi hj hk hz
  have h01 : TwoCopies.mask i j k z = 0 ∨ TwoCopies.mask i j k z = 1 := by
    by_cases h0 : TwoCopies.mask i j k z = 0
    · exact Or.inl h0
    · refine Or.inr ?_
      apply mul_left_cancel₀ h0
      rw [mul_one, ← sq, hsq]
  rcases h01 with h | h <;> rw [h] <;> norm_num

/-- On `z ∈ Sᶜ` with `i, j, k ∈ S`, `LastCross.keep i j k z` coincides identically with
`TwoCopies.mask i j k z`. -/
theorem keep_eq_mask_on_compl (hq : Fintype.card K % 4 = 1) {S : Finset (Option K)}
    {i j k z : Option K} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hz : z ∈ Sᶜ) :
    LastCross.keep i j k z = TwoCopies.mask i j k z := by
  have hzi : z ≠ i := (ne_of_mem_of_not_mem hi (Finset.mem_compl.mp hz)).symm
  have hzj : z ≠ j := (ne_of_mem_of_not_mem hj (Finset.mem_compl.mp hz)).symm
  have hzk : z ≠ k := (ne_of_mem_of_not_mem hk (Finset.mem_compl.mp hz)).symm
  have hi2 := projConfR_sq_eq_one_of_ne hq hzi
  have hj2 := projConfR_sq_eq_one_of_ne hq hzj
  have hk2 := projConfR_sq_eq_one_of_ne hq hzk
  unfold LastCross.keep LastCross.survives TwoCopies.mask
  rcases sq_eq_one_iff.mp hi2 with a | a <;>
    rcases sq_eq_one_iff.mp hj2 with b | b <;>
    rcases sq_eq_one_iff.mp hk2 with c | c <;>
    simp [hzi, hzj, hzk, a, b, c] <;> norm_num

/-- Whenever `LastCross.survives i j k z` holds on `z ∈ Sᶜ`, `TwoCopies.outside i j k z` agrees
identically with `LastCross.vertex i j k z`. -/
theorem outside_eq_lastCross_vertex (hq : Fintype.card K % 4 = 1) {i j k z : Option K}
    (hs : LastCross.survives i j k z) :
    TwoCopies.outside i j k z = LastCross.vertex i j k z := by
  have hzj : z ≠ j := hs.2.1
  have hsq : projConfR K z j ^ 2 = 1 := projConfR_sq_eq_one_of_ne hq hzj
  have hsigns : projConfR K z i * projConfR K z j * projConfR K z k = projConfR K z j := by
    rw [hs.2.2.2.1, ← hs.2.2.2.2]
    linear_combination projConfR K z j * hsq
  unfold TwoCopies.outside LastCross.vertex LastCross.face
  rw [hsigns]
  congr 2
  refine Finset.sum_congr rfl fun u _ => by ring

private lemma keep_sq_le_one (i j k z : Option K) : LastCross.keep i j k z ^ 2 ≤ 1 := by
  unfold LastCross.keep
  split_ifs <;> norm_num

omit [Field K] [Fintype K] in
private lemma tripleV_card_eq {S : Finset (Option K)} {i j k : Option K}
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (((LastCross.remaining S i j).erase k).card : ℕ) = S.card - 3 := by
  have hj' : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  have hk' : k ∈ LastCross.remaining S i j :=
    Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_erase.mpr ⟨hik.symm, hk⟩⟩
  rw [Finset.card_erase_of_mem hk', LastCross.remaining, Finset.card_erase_of_mem hj',
    Finset.card_erase_of_mem hi]
  omega

/-- Pointwise `L²` norm bound on `cliqueWeightedInput S κ i j k r` over a prime field `ZMod p`
(`p ≡ 1 (mod 4)`). -/
theorem dotProduct_cliqueWeightedInput_self_le {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {S : Finset (Option (ZMod p))} (hS : 4 ≤ S.card) (κ : ℝ) {i j k : Option (ZMod p)}
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (r : Fin 3) :
    cliqueWeightedInput S κ i j k r ⬝ᵥ cliqueWeightedInput S κ i j k r ≤ cliqueM κ ^ 2 := by
  set T := (LastCross.remaining S i j).erase k
  have hTcard : T.card = S.card - 3 := tripleV_card_eq hi hj hk hij hik hjk
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hdotT : LastCross.tripleV S i j k ⬝ᵥ LastCross.tripleV S i j k = 1 :=
    dotProduct_cliqueVec_self hTne
  have hrew : cliqueWeightedInput S κ i j k r ⬝ᵥ cliqueWeightedInput S κ i j k r =
      ∑ a ∈ T, (vertexPolyVec κ (Quartet.quartetV (ZMod p) i j k a) r) ^ 2 *
        (LastCross.tripleV S i j k a * LastCross.tripleV S i j k a) := by
    rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ T)]
    · refine Finset.sum_congr rfl fun a _ => ?_
      simp only [cliqueWeightedInput]
      ring
    · intro a _ ha
      have h0 : LastCross.tripleV S i j k a = 0 := ite_eq_right ha
      simp [cliqueWeightedInput, h0]
  rw [hrew]
  calc ∑ a ∈ T, (vertexPolyVec κ (Quartet.quartetV (ZMod p) i j k a) r) ^ 2 *
          (LastCross.tripleV S i j k a * LastCross.tripleV S i j k a)
      ≤ ∑ a ∈ T, cliqueM κ ^ 2 *
          (LastCross.tripleV S i j k a * LastCross.tripleV S i j k a) := by
        refine Finset.sum_le_sum fun a ha => ?_
        have hnn : 0 ≤ LastCross.tripleV S i j k a * LastCross.tripleV S i j k a :=
          mul_self_nonneg _
        refine mul_le_mul_of_nonneg_right ?_ hnn
        obtain ⟨hak, ha'⟩ := Finset.mem_erase.mp ha
        obtain ⟨haj, ha''⟩ := Finset.mem_erase.mp ha'
        obtain ⟨hai, _⟩ := Finset.mem_erase.mp ha''
        have hV : Quartet.quartetV (ZMod p) i j k a ∈ Set.Icc (-2 : ℝ) 2 :=
          abs_le.mp (TwoCopiesRowLimitBridge.abs_quartetV_le_two_of_distinct hp4
            hij hik hjk hai.symm haj.symm hak.symm)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_vertexPolyVec_le_cliqueM_local hV r) 2
    _ = cliqueM κ ^ 2 *
          ∑ a ∈ T, LastCross.tripleV S i j k a * LastCross.tripleV S i j k a := by
        rw [← Finset.mul_sum]
    _ = cliqueM κ ^ 2 := by
        have hsum : ∑ a ∈ T, LastCross.tripleV S i j k a * LastCross.tripleV S i j k a =
            LastCross.tripleV S i j k ⬝ᵥ LastCross.tripleV S i j k := by
          rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ T)]
          intro a _ ha
          have h0 : LastCross.tripleV S i j k a = 0 := ite_eq_right ha
          simp [h0]
        rw [hsum, hdotT, mul_one]

private lemma sum_compl_wHi_r_sq_le {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {S : Finset (Option (ZMod p))} (hS : 4 ≤ S.card) (κ : ℝ) {i j k : Option (ZMod p)}
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (r : Fin 3) :
    ∑ z ∈ Sᶜ, (TwoCopies.mask i j k z *
        (projU (ZMod p) *ᵥ cliqueWeightedInput S κ i j k r) z) ^ 2 ≤ cliqueM κ ^ 2 := by
  have hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp4
  let u := cliqueWeightedInput S κ i j k r
  calc ∑ z ∈ Sᶜ, (TwoCopies.mask i j k z * (projU (ZMod p) *ᵥ u) z) ^ 2
      ≤ ∑ z ∈ Sᶜ, ((projU (ZMod p) *ᵥ u) z) ^ 2 := by
        refine Finset.sum_le_sum fun z hz => ?_
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (mask_sq_le_one hq hi hj hk hz)
    _ ≤ ∑ z : Option (ZMod p), ((projU (ZMod p) *ᵥ u) z) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    _ = u ⬝ᵥ u := by
        simpa only [dotProduct, sq] using dotProduct_projU_mulVec hq u u
    _ ≤ cliqueM κ ^ 2 := dotProduct_cliqueWeightedInput_self_le hp4 hS κ hi hj hk hij hik hjk r

private lemma sum_compl_wHi_last_sq_le (hq : Fintype.card K % 4 = 1)
    {S : Finset (Option K)} (hS : 4 ≤ S.card) {i j k : Option K}
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ z ∈ Sᶜ, (LastCross.secondImage i j k (LastCross.tripleV S i j k) z) ^ 2 ≤ 1 := by
  set T := (LastCross.remaining S i j).erase k
  have hTcard : T.card = S.card - 3 := tripleV_card_eq hi hj hk hij hik hjk
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  let v := LastCross.tripleV S i j k
  let y := LastCross.keep i j k * (projU K *ᵥ v)
  calc ∑ z ∈ Sᶜ, (LastCross.secondImage i j k v z) ^ 2
      = ∑ z ∈ Sᶜ, (LastCross.keep i j k z * (projU K *ᵥ y) z) ^ 2 := by
        refine Finset.sum_congr rfl fun z _ => rfl
    _ ≤ ∑ z ∈ Sᶜ, ((projU K *ᵥ y) z) ^ 2 := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (keep_sq_le_one i j k z)
    _ ≤ ∑ z : Option K, ((projU K *ᵥ y) z) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    _ = y ⬝ᵥ y := by
        simpa only [dotProduct, sq] using dotProduct_projU_mulVec hq y y
    _ ≤ ∑ u : Option K, ((projU K *ᵥ v) u) ^ 2 := by
        simp only [dotProduct, y, Pi.mul_apply]
        refine Finset.sum_le_sum fun u _ => ?_
        rw [show LastCross.keep i j k u * (projU K *ᵥ v) u *
            (LastCross.keep i j k u * (projU K *ᵥ v) u) =
            LastCross.keep i j k u ^ 2 * ((projU K *ᵥ v) u) ^ 2 by ring]
        exact mul_le_of_le_one_left (sq_nonneg _) (keep_sq_le_one i j k u)
    _ = v ⬝ᵥ v := by
        simpa only [dotProduct, sq] using dotProduct_projU_mulVec hq v v
    _ = 1 := dotProduct_cliqueVec_self hTne

/-- **Unconditional uniform weighted `L²` bound on `cliqueExtWHi`**: for every prime field `ZMod p`
(`p ≡ 1 (mod 4)`), every `S` with `4 ≤ |S|`, and every `κ : ℝ`,
`∑ j : extIndex S, extWeight S j * sqNorm (cliqueExtWHi S κ j) ≤ 3 * cliqueM κ ^ 2 + 1`. -/
theorem sum_extWeight_cliqueExtWHi_sqNorm_le {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {S : Finset (Option (ZMod p))} (hS : 4 ≤ S.card) (κ : ℝ) :
    ∑ j : extIndex S, extWeight S j * sqNorm (cliqueExtWHi S κ j) ≤ cliqueExtBEHi κ := by
  have hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp4
  have hn : (0 : ℝ) < S.card := Nat.cast_pos.mpr (by omega)
  have hinner : ∀ (i j k : ↥S),
      ∑ z : ↥(Sᶜ), sqNorm (cliqueExtWHi S κ (i, j, k, z)) ≤ cliqueExtBEHi κ := by
    intro i j k
    by_cases hd : i.val ≠ j.val ∧ i.val ≠ k.val ∧ j.val ≠ k.val
    · have hterm : ∀ z : ↥(Sᶜ),
          sqNorm (cliqueExtWHi S κ (i, j, k, z)) =
            (TwoCopies.mask i.val j.val k.val z.val *
              (projU (ZMod p) *ᵥ cliqueWeightedInput S κ i.val j.val k.val 0) z.val) ^ 2 +
            (TwoCopies.mask i.val j.val k.val z.val *
              (projU (ZMod p) *ᵥ cliqueWeightedInput S κ i.val j.val k.val 1) z.val) ^ 2 +
            (TwoCopies.mask i.val j.val k.val z.val *
              (projU (ZMod p) *ᵥ cliqueWeightedInput S κ i.val j.val k.val 2) z.val) ^ 2 +
            (LastCross.secondImage i.val j.val k.val
              (LastCross.tripleV S i.val j.val k.val) z.val) ^ 2 := fun z => by
        have hdz : extDistinct (i, j, k, z) := hd
        simp only [sqNorm, Fin.sum_univ_four, cliqueExtWHi, ite_eq_left hdz,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
      simp_rw [hterm, Finset.sum_add_distrib]
      have h0 := (Finset.sum_coe_sort (Sᶜ) (fun z => (TwoCopies.mask i.val j.val k.val z *
          (projU (ZMod p) *ᵥ cliqueWeightedInput S κ i.val j.val k.val 0) z) ^ 2)).trans_le
        (sum_compl_wHi_r_sq_le hp4 hS κ i.property j.property k.property hd.1 hd.2.1 hd.2.2 0)
      have h1 := (Finset.sum_coe_sort (Sᶜ) (fun z => (TwoCopies.mask i.val j.val k.val z *
          (projU (ZMod p) *ᵥ cliqueWeightedInput S κ i.val j.val k.val 1) z) ^ 2)).trans_le
        (sum_compl_wHi_r_sq_le hp4 hS κ i.property j.property k.property hd.1 hd.2.1 hd.2.2 1)
      have h2 := (Finset.sum_coe_sort (Sᶜ) (fun z => (TwoCopies.mask i.val j.val k.val z *
          (projU (ZMod p) *ᵥ cliqueWeightedInput S κ i.val j.val k.val 2) z) ^ 2)).trans_le
        (sum_compl_wHi_r_sq_le hp4 hS κ i.property j.property k.property hd.1 hd.2.1 hd.2.2 2)
      have h3 := (Finset.sum_coe_sort (Sᶜ) (fun z => (LastCross.secondImage i.val j.val k.val
          (LastCross.tripleV S i.val j.val k.val) z) ^ 2)).trans_le
        (sum_compl_wHi_last_sq_le hq hS i.property j.property k.property hd.1 hd.2.1 hd.2.2)
      unfold cliqueExtBEHi
      linarith
    · have hz : ∀ z : ↥(Sᶜ), sqNorm (cliqueExtWHi S κ (i, j, k, z)) = 0 := fun z => by
        have hnd : ¬ extDistinct (i, j, k, z) := hd
        simp [sqNorm, cliqueExtWHi, hnd]
      simp_rw [hz, Finset.sum_const_zero]
      exact cliqueExtBEHi_nonneg κ
  simp only [extWeight, ← Finset.mul_sum, Fintype.sum_prod_type]
  have htot :
      ∑ i : ↥S, ∑ j : ↥S, ∑ k : ↥S, ∑ z : ↥(Sᶜ), sqNorm (cliqueExtWHi S κ (i, j, k, z)) ≤
        (S.card : ℝ) ^ 3 * cliqueExtBEHi κ := by
    calc ∑ i : ↥S, ∑ j : ↥S, ∑ k : ↥S, ∑ z : ↥(Sᶜ), sqNorm (cliqueExtWHi S κ (i, j, k, z))
        ≤ ∑ _i : ↥S, ∑ _j : ↥S, ∑ _k : ↥S, cliqueExtBEHi κ :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum fun k _ => hinner i j k
      _ = (S.card : ℝ) ^ 3 * cliqueExtBEHi κ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
          ring
  calc ((S.card : ℝ)⁻¹) ^ 3 *
        ∑ i : ↥S, ∑ j : ↥S, ∑ k : ↥S, ∑ z : ↥(Sᶜ), sqNorm (cliqueExtWHi S κ (i, j, k, z))
      ≤ ((S.card : ℝ)⁻¹) ^ 3 * ((S.card : ℝ) ^ 3 * cliqueExtBEHi κ) :=
        mul_le_mul_of_nonneg_left htot (by positivity)
    _ = cliqueExtBEHi κ := by
        rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- **Unconditional uniform weighted `L²` bound on the full 5-vector `cliqueExtVec`**:
`∑ j : extIndex S, extWeight S j * sqNorm (cliqueExtVec S κ j) ≤ 1 + cliqueExtBEHi κ`. -/
theorem sum_extWeight_cliqueExtVec_sqNorm_le {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {S : Finset (Option (ZMod p))} (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR (ZMod p) a b = 1)
    (hS : 4 ≤ S.card) (κ : ℝ) :
    ∑ j : extIndex S, extWeight S j * sqNorm (cliqueExtVec S κ j) ≤ 1 + cliqueExtBEHi κ := by
  have hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp4
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  unfold cliqueExtVec
  linarith [sum_extWeight_extVec_sqNorm_le hq hcl hne (cliqueExtWHi S κ),
    sum_extWeight_cliqueExtWHi_sqNorm_le hp4 hS κ]

end ConcreteHigherCoords

/-! ## Section 2: Exact cross-moment identities and unconditional `p.a` / `p.x` cancellations -/

section CrossMomentsAndCancellations

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

private def extRowWeight (S : Finset (Option K)) (a z : Option K) : ℝ :=
  Real.sqrt S.card * extW S z * projU K z a

private lemma sum_compl_extRowWeight (hq : Fintype.card K % 4 = 1) {S : Finset (Option K)}
    (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1) {a : Option K} (ha : a ∈ S) :
    ∑ z ∈ Sᶜ, extRowWeight S a z = 1 - cliqueCp S ^ 2 := by
  have hn : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨a, ha⟩)
  calc ∑ z ∈ Sᶜ, extRowWeight S a z
      = Real.sqrt S.card * (projU K *ᵥ extW S) a := by
        rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ Sᶜ) (by
          intro z _ hz
          rw [extW_eq_zero_on_clique hq hcl (by simpa using hz), mul_zero]), Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [extRowWeight, projU, Matrix.smul_apply, Matrix.smul_apply, projConfR_symm hq z a]
        simp only [smul_eq_mul]
        ring
    _ = 1 - cliqueCp S ^ 2 := by
        rw [projU_mulVec_extW hq, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
          extW_eq_zero_on_clique hq hcl ha, smul_zero, sub_zero, smul_eq_mul, cliqueVec,
          ite_eq_left ha]
        field_simp

private lemma sum_compl_pair_extRowWeight {S : Finset (Option K)} (hS : S.Nonempty)
    (i j a : Option K) :
    ∑ z ∈ Sᶜ, projConfR K z i * projConfR K z j * extRowWeight S a z =
      TwoCopies.scale S * TwoCopies.mean S i j a := by
  have hn : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hp : (0 : ℝ) < Fintype.card K := by positivity
  have hmean : TwoCopies.mean S i j a =
      (∑ z ∈ Sᶜ, projConfR K z i * projConfR K z j * projConfR K z a *
        cliqueSignSum K S z) / Real.sqrt (Fintype.card K : ℝ) / S.card := by
    rw [TwoCopies.mean, Finset.expect_eq_sum_div_card]
    simp only [TwoCopies.face, ← Finset.sum_div, cliqueSignSum, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hmean, TwoCopies.scale, Finset.sum_div, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [extRowWeight, TwoCopies.residual hz, projU, Matrix.smul_apply, smul_eq_mul]
  field_simp

private lemma sum_compl_mask_extRowWeight (hq : Fintype.card K % 4 = 1) {S : Finset (Option K)}
    (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1) (hS : S.Nonempty)
    (i j k : Option K) {a : Option K} (ha : a ∈ S) :
    ∑ z ∈ Sᶜ, TwoCopies.mask i j k z * extRowWeight S a z =
      (1 - cliqueCp S ^ 2 + TwoCopies.scale S * TwoCopies.mean S i j a +
        TwoCopies.scale S * TwoCopies.mean S i k a +
        TwoCopies.scale S * TwoCopies.mean S j k a) / 4 := by
  simp only [TwoCopies.mask, div_mul_eq_mul_div, add_mul, one_mul, ← Finset.sum_div,
    Finset.sum_add_distrib, sum_compl_extRowWeight hq hcl ha, sum_compl_pair_extRowWeight hS]

private lemma sum_triple_coe {α : Type*} (S : Finset α) (F : α → α → α → ℝ) :
    ∑ i : ↥S, ∑ j : ↥S, ∑ k : ↥S, F i.val j.val k.val =
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, F i j k := by
  calc ∑ i : ↥S, ∑ j : ↥S, ∑ k : ↥S, F i.val j.val k.val
      = ∑ i : ↥S, ∑ j : ↥S, ∑ k ∈ S, F i.val j.val k :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_coe_sort S (fun k => F i.val j.val k)
    _ = ∑ i : ↥S, ∑ j ∈ S, ∑ k ∈ S, F i.val j k :=
        Finset.sum_congr rfl fun i _ =>
          Finset.sum_coe_sort S (fun j => ∑ k ∈ S, F i.val j k)
    _ = ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, F i j k :=
        Finset.sum_coe_sort S (fun i => ∑ j ∈ S, ∑ k ∈ S, F i j k)

private lemma sum_compl_w0_mul_wHi_triple (hq : Fintype.card K % 4 = 1) {S : Finset (Option K)}
    (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1) (hS : 4 ≤ S.card) (κ : ℝ)
    {i j k : Option K} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (r : Fin 3) :
    ∑ z ∈ Sᶜ, TwoCopies.weight S i j k z *
        (TwoCopies.mask i j k z * (projU K *ᵥ cliqueWeightedInput S κ i j k r) z) =
      (Real.sqrt (S.card : ℝ) * Real.sqrt ((S.card : ℝ) - 3))⁻¹ *
        ∑ a ∈ ((S.erase i).erase j).erase k,
          vertexPolyVec κ (Quartet.quartetV K i j k a) r *
            ((1 - cliqueCp S ^ 2 +
              TwoCopies.scale S * TwoCopies.mean S i j a +
              TwoCopies.scale S * TwoCopies.mean S i k a +
              TwoCopies.scale S * TwoCopies.mean S j k a) / 4) := by
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hn : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_ne.card_pos
  have hn3 : (0 : ℝ) < (S.card : ℝ) - 3 := by
    have : (4 : ℝ) ≤ S.card := by exact_mod_cast hS
    linarith
  set T := ((S.erase i).erase j).erase k
  have hTcard : (T.card : ℝ) = (S.card : ℝ) - 3 := by
    have hnat : T.card = S.card - 3 := tripleV_card_eq hi hj hk hij hik hjk
    rw [hnat, Nat.cast_sub (by omega : 3 ≤ S.card), Nat.cast_ofNat]
  have hTsub : T ⊆ S :=
    (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  have hact : ∀ z ∈ Sᶜ,
      (projU K *ᵥ cliqueWeightedInput S κ i j k r) z =
        (Real.sqrt ((S.card : ℝ) - 3))⁻¹ *
          ∑ a ∈ T, projU K z a * vertexPolyVec κ (Quartet.quartetV K i j k a) r := by
    intro z _
    rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ T) (by
      intro a _ ha
      have h0 : LastCross.tripleV S i j k a = 0 := ite_eq_right ha
      simp [cliqueWeightedInput, h0]), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have htv : LastCross.tripleV S i j k a = (Real.sqrt ((S.card : ℝ) - 3))⁻¹ := by
      simp only [LastCross.tripleV, LastCross.remaining, cliqueVec, one_div]
      change (if a ∈ T then (Real.sqrt (T.card : ℝ))⁻¹ else 0) = _
      rw [ite_eq_left ha, hTcard]
    simp only [cliqueWeightedInput, htv]
    ring
  have hstep : ∑ z ∈ Sᶜ, TwoCopies.weight S i j k z *
        (TwoCopies.mask i j k z * (projU K *ᵥ cliqueWeightedInput S κ i j k r) z) =
      (Real.sqrt (S.card : ℝ) * Real.sqrt ((S.card : ℝ) - 3))⁻¹ *
        ∑ z ∈ Sᶜ, ∑ a ∈ T,
          vertexPolyVec κ (Quartet.quartetV K i j k a) r *
            (TwoCopies.mask i j k z * extRowWeight S a z) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [hact z hz, TwoCopies.weight]
    have hmsq : TwoCopies.mask i j k z * TwoCopies.mask i j k z = TwoCopies.mask i j k z := by
      simpa only [sq] using TwoCopies.mask_sq hq hi hj hk hz
    have hrew1 : TwoCopies.mask i j k z * extW S z *
          (TwoCopies.mask i j k z * ((Real.sqrt ((S.card : ℝ) - 3))⁻¹ *
            ∑ a ∈ T, projU K z a * vertexPolyVec κ (Quartet.quartetV K i j k a) r)) =
        (TwoCopies.mask i j k z * TwoCopies.mask i j k z) * extW S z *
          (Real.sqrt ((S.card : ℝ) - 3))⁻¹ *
          ∑ a ∈ T, projU K z a * vertexPolyVec κ (Quartet.quartetV K i j k a) r := by ring
    rw [hrew1, hmsq, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [extRowWeight]
    field_simp
  rw [hstep, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← Finset.mul_sum, sum_compl_mask_extRowWeight hq hcl hS_ne i j k (hTsub ha)]

/-- **Exact finite-field cross-moment identity** for `w₀ · w_{r+1}` (`r : Fin 3`): at every
admissible field `q ≡ 1 (mod 4)` and clique `S` with `4 ≤ |S|`,
`∑ j : extIndex S, extWeight S j * (extW0 S j * cliqueExtWHi S κ j r.castSucc)` equals an explicit
weighted average over `Quartet.orderedQuadruples S`. -/
theorem sum_extWeight_w0_mul_wHi_eq (hq : Fintype.card K % 4 = 1) {S : Finset (Option K)}
    (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1) (hS : 4 ≤ S.card) (κ : ℝ)
    (r : Fin 3) :
    ∑ j : extIndex S, extWeight S j * (extW0 S j * cliqueExtWHi S κ j r.castSucc) =
      (((S.card : ℝ) ^ 3 * Real.sqrt (S.card : ℝ) * Real.sqrt ((S.card : ℝ) - 3))⁻¹) *
        ∑ q ∈ Quartet.orderedQuadruples S,
          vertexPolyVec κ (Quartet.quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2) r *
            ((1 - cliqueCp S ^ 2 +
              TwoCopies.scale S * TwoCopies.mean S q.1 q.2.1 q.2.2.2 +
              TwoCopies.scale S * TwoCopies.mean S q.1 q.2.2.1 q.2.2.2 +
              TwoCopies.scale S * TwoCopies.mean S q.2.1 q.2.2.1 q.2.2.2) / 4) := by
  have htriple_sum :
      ∑ i : ↥S, ∑ j : ↥S, ∑ k : ↥S, ∑ z : ↥(Sᶜ),
          extW0 S (i, j, k, z) * cliqueExtWHi S κ (i, j, k, z) r.castSucc =
        (Real.sqrt (S.card : ℝ) * Real.sqrt ((S.card : ℝ) - 3))⁻¹ *
          ∑ t ∈ Spectral.orderedTriples S, ∑ a ∈ ((S.erase t.1).erase t.2.1).erase t.2.2,
            vertexPolyVec κ (Quartet.quartetV K t.1 t.2.1 t.2.2 a) r *
              ((1 - cliqueCp S ^ 2 +
                TwoCopies.scale S * TwoCopies.mean S t.1 t.2.1 a +
                TwoCopies.scale S * TwoCopies.mean S t.1 t.2.2 a +
                TwoCopies.scale S * TwoCopies.mean S t.2.1 t.2.2 a) / 4) := by
    let c0 : ℝ := (Real.sqrt (S.card : ℝ) * Real.sqrt ((S.card : ℝ) - 3))⁻¹
    let G : Option K → Option K → Option K → ℝ := fun i j k =>
      ∑ a ∈ ((S.erase i).erase j).erase k,
        vertexPolyVec κ (Quartet.quartetV K i j k a) r *
          ((1 - cliqueCp S ^ 2 +
            TwoCopies.scale S * TwoCopies.mean S i j a +
            TwoCopies.scale S * TwoCopies.mean S i k a +
            TwoCopies.scale S * TwoCopies.mean S j k a) / 4)
    have hbody : ∀ (i j k : ↥S),
        ∑ z : ↥(Sᶜ), extW0 S (i, j, k, z) * cliqueExtWHi S κ (i, j, k, z) r.castSucc =
          if i.val ≠ j.val ∧ i.val ≠ k.val ∧ j.val ≠ k.val then c0 * G i.val j.val k.val
          else 0 := by
      intro i j k
      by_cases hd : i.val ≠ j.val ∧ i.val ≠ k.val ∧ j.val ≠ k.val
      · rw [ite_eq_left hd]
        have hrew : ∀ z : ↥(Sᶜ),
            extW0 S (i, j, k, z) * cliqueExtWHi S κ (i, j, k, z) r.castSucc =
              TwoCopies.weight S i.val j.val k.val z.val *
                (TwoCopies.mask i.val j.val k.val z.val *
                  (projU K *ᵥ cliqueWeightedInput S κ i.val j.val k.val r) z.val) := fun z => by
          have hdz : extDistinct (i, j, k, z) := hd
          rw [cliqueExtWHi_r_apply κ hdz r]; rfl
        refine (Finset.sum_congr rfl fun z _ => hrew z).trans
          ((Finset.sum_coe_sort (Sᶜ) (fun z => TwoCopies.weight S i.val j.val k.val z *
            (TwoCopies.mask i.val j.val k.val z *
              (projU K *ᵥ cliqueWeightedInput S κ i.val j.val k.val r) z))).trans ?_)
        exact sum_compl_w0_mul_wHi_triple hq hcl hS κ i.property j.property k.property
          hd.1 hd.2.1 hd.2.2 r
      · rw [ite_eq_right hd]
        refine Finset.sum_eq_zero fun z _ => ?_
        have hnd : ¬ extDistinct (i, j, k, z) := hd
        simp [cliqueExtWHi, hnd]
    have hcoe :
        ∑ i : ↥S, ∑ j : ↥S, ∑ k : ↥S, ∑ z : ↥(Sᶜ),
            extW0 S (i, j, k, z) * cliqueExtWHi S κ (i, j, k, z) r.castSucc =
          ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if i ≠ j ∧ i ≠ k ∧ j ≠ k then c0 * G i j k else 0 := by
      simp_rw [hbody]
      exact sum_triple_coe S (fun i j k => if i ≠ j ∧ i ≠ k ∧ j ≠ k then c0 * G i j k else 0)
    rw [hcoe]
    change ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, (if i ≠ j ∧ i ≠ k ∧ j ≠ k then c0 * G i j k else 0) =
      c0 * ∑ t ∈ Spectral.orderedTriples S, G t.1 t.2.1 t.2.2
    rw [Spectral.orderedTriples, Finset.sum_filter, Finset.sum_product]
    simp_rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  have hquad_bij :
      ∑ t ∈ Spectral.orderedTriples S, ∑ a ∈ ((S.erase t.1).erase t.2.1).erase t.2.2,
          vertexPolyVec κ (Quartet.quartetV K t.1 t.2.1 t.2.2 a) r *
            ((1 - cliqueCp S ^ 2 +
              TwoCopies.scale S * TwoCopies.mean S t.1 t.2.1 a +
              TwoCopies.scale S * TwoCopies.mean S t.1 t.2.2 a +
              TwoCopies.scale S * TwoCopies.mean S t.2.1 t.2.2 a) / 4) =
        ∑ q ∈ Quartet.orderedQuadruples S,
          vertexPolyVec κ (Quartet.quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2) r *
            ((1 - cliqueCp S ^ 2 +
              TwoCopies.scale S * TwoCopies.mean S q.1 q.2.1 q.2.2.2 +
              TwoCopies.scale S * TwoCopies.mean S q.1 q.2.2.1 q.2.2.2 +
              TwoCopies.scale S * TwoCopies.mean S q.2.1 q.2.2.1 q.2.2.2) / 4) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => (x.1.1, x.1.2.1, x.1.2.2, x.2)) ?_ ?_ ?_ ?_
    · intro ⟨t, a⟩ hx
      simp only [Finset.mem_sigma, Spectral.orderedTriples, Finset.mem_filter, Finset.mem_product,
        Finset.mem_erase] at hx
      simp only [Quartet.orderedQuadruples, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hx.1.1.1, hx.1.1.2.1, hx.1.1.2.2, hx.2.2.2.2⟩,
        hx.1.2.1, hx.1.2.2.1, hx.2.2.2.1.symm, hx.1.2.2.2, hx.2.2.1.symm, hx.2.1.symm⟩
    · intro ⟨t₁, a₁⟩ _ ⟨t₂, a₂⟩ _ h
      have h1 : t₁.1 = t₂.1 := congrArg (fun u => u.1) h
      have h2 : t₁.2.1 = t₂.2.1 := congrArg (fun u => u.2.1) h
      have h3 : t₁.2.2 = t₂.2.2 := congrArg (fun u => u.2.2.1) h
      have h4 : a₁ = a₂ := congrArg (fun u => u.2.2.2) h
      exact Sigma.ext (Prod.ext h1 (Prod.ext h2 h3)) (heq_of_eq h4)
    · intro q hq'
      simp only [Quartet.orderedQuadruples, Finset.mem_filter, Finset.mem_product] at hq'
      refine ⟨⟨(q.1, q.2.1, q.2.2.1), q.2.2.2⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Spectral.orderedTriples, Finset.mem_filter, Finset.mem_product,
        Finset.mem_erase]
      exact ⟨⟨⟨hq'.1.1, hq'.1.2.1, hq'.1.2.2.1⟩, hq'.2.1, hq'.2.2.1, hq'.2.2.2.2.1⟩,
        hq'.2.2.2.2.2.2.symm, hq'.2.2.2.2.2.1.symm, hq'.2.2.2.1.symm, hq'.1.2.2.2⟩
    · intro _ _; rfl
  simp only [extWeight, ← Finset.mul_sum, Fintype.sum_prod_type]
  rw [htriple_sum, hquad_bij, ← mul_assoc, inv_pow, ← mul_inv, mul_assoc ((S.card : ℝ) ^ 3)]

private lemma face_diag_eq (hq : Fintype.card K % 4 = 1) {S : Finset (Option K)}
    (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1) {a b d : Option K}
    (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S) (hbd : b ≠ d) :
    TwoCopies.face S a b d a = -(((S.card : ℝ) - 2) / Real.sqrt (Fintype.card K : ℝ)) := by
  have hcompl : ∑ z ∈ Sᶜ, projConfR K z a * projConfR K z b * projConfR K z d * projConfR K z a =
      ∑ z ∈ Sᶜ, projConfR K z b * projConfR K z d := by
    refine Finset.sum_congr rfl fun z hz => ?_
    have hza : z ≠ a := (ne_of_mem_of_not_mem ha (Finset.mem_compl.mp hz)).symm
    have hsq := projConfR_sq_eq_one_of_ne hq hza
    linear_combination projConfR K z b * projConfR K z d * hsq
  have hsum_all : ∑ z : Option K, projConfR K z b * projConfR K z d = 0 := by
    have h := Tree.sum_projConfR_mul hq b d
    rw [ite_eq_right hbd] at h
    refine (Finset.sum_congr rfl fun z _ => ?_).trans h
    rw [projConfR_symm hq z b, projConfR_symm hq z d]
  have hsum_S : ∑ z ∈ S, projConfR K z b * projConfR K z d = (S.card : ℝ) - 2 := by
    have hd' : d ∈ S.erase b := Finset.mem_erase.mpr ⟨hbd.symm, hd⟩
    rw [← Finset.add_sum_erase S _ hb, projConfR_diag hq, zero_mul, zero_add,
      ← Finset.add_sum_erase _ _ hd', projConfR_diag hq, mul_zero, zero_add]
    have hone : ∀ z ∈ (S.erase b).erase d, projConfR K z b * projConfR K z d = 1 := by
      intro z hz
      obtain ⟨hzd, hz'⟩ := Finset.mem_erase.mp hz
      obtain ⟨hzb, hzS⟩ := Finset.mem_erase.mp hz'
      rw [hcl z hzS b hb hzb, hcl z hzS d hd hzd, one_mul]
    have h2 : 2 ≤ S.card := by
      have := Finset.card_le_card (show ({b, d} : Finset (Option K)) ⊆ S from by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption)
      rwa [Finset.card_pair hbd] at this
    rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_erase_of_mem hd', Finset.card_erase_of_mem hb, Nat.sub_sub,
      Nat.cast_sub h2, Nat.cast_ofNat]
  have hsplit := Finset.sum_add_sum_compl S (fun z => projConfR K z b * projConfR K z d)
  rw [hsum_all, hsum_S] at hsplit
  have hsc : ∑ z ∈ Sᶜ, projConfR K z b * projConfR K z d = -((S.card : ℝ) - 2) := by linarith
  rw [TwoCopies.face, hcompl, hsc, neg_div]

/-- **Exact finite-field comparison between `TwoCopies.mean` and `tripleAvg`**: for any distinct
clique vertices `a, b, d ∈ S` (`4 ≤ |S|`), the two conditional means differ by a uniform shift
independent of `(a, b, d)` that tends to `0` as `n → ∞`, `c_p → κ`. -/
theorem twoCopies_mean_eq_tripleAvg (hq : Fintype.card K % 4 = 1) {S : Finset (Option K)}
    (hcl : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1) (hS : 4 ≤ S.card) (κ : ℝ)
    {a b d : Option K} (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    TwoCopies.mean S a b d =
      (((S.card : ℝ) - 3) / (S.card : ℝ)) *
        (tripleAvg S (fun t => t - κ) a b d +
          (κ - cliqueCp S + 3 / Real.sqrt (Fintype.card K : ℝ))) -
      3 * ((S.card : ℝ) - 2) / ((S.card : ℝ) * Real.sqrt (Fintype.card K : ℝ)) := by
  have hn : (0 : ℝ) < S.card := Nat.cast_pos.mpr (by omega)
  have hn3 : (0 : ℝ) < (S.card : ℝ) - 3 := by
    have : (4 : ℝ) ≤ S.card := by exact_mod_cast hS
    linarith
  have hb' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have hd' : d ∈ (S.erase a).erase b :=
    Finset.mem_erase.mpr ⟨hbd.symm, Finset.mem_erase.mpr ⟨had.symm, hd⟩⟩
  have hcardT : ((((S.erase a).erase b).erase d).card : ℝ) = (S.card : ℝ) - 3 := by
    rw [Finset.card_erase_of_mem hd', Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha,
      Nat.sub_sub, Nat.sub_sub, Nat.cast_sub (by omega : 3 ≤ S.card)]
    norm_num
  rw [TwoCopies.mean, Finset.expect_eq_sum_div_card]
  rw [← Finset.add_sum_erase S _ ha, ← Finset.add_sum_erase _ _ hb',
    ← Finset.add_sum_erase _ _ hd']
  have hfa : TwoCopies.face S a b d a = -(((S.card : ℝ) - 2) / Real.sqrt (Fintype.card K : ℝ)) :=
    face_diag_eq hq hcl ha hb hd hbd
  have hfb : TwoCopies.face S a b d b = -(((S.card : ℝ) - 2) / Real.sqrt (Fintype.card K : ℝ)) := by
    have hsw : TwoCopies.face S a b d b = TwoCopies.face S b a d b := by
      unfold TwoCopies.face; congr 1; exact Finset.sum_congr rfl fun z _ => by ring
    rw [hsw]
    exact face_diag_eq hq hcl hb ha hd had
  have hfd : TwoCopies.face S a b d d = -(((S.card : ℝ) - 2) / Real.sqrt (Fintype.card K : ℝ)) := by
    have hsw : TwoCopies.face S a b d d = TwoCopies.face S d a b d := by
      unfold TwoCopies.face; congr 1; exact Finset.sum_congr rfl fun z _ => by ring
    rw [hsw]
    exact face_diag_eq hq hcl hd ha hb hab
  have hmain : ∑ w ∈ ((S.erase a).erase b).erase d, TwoCopies.face S a b d w =
      ((S.card : ℝ) - 3) * (tripleAvg S (fun t => t - κ) a b d +
        (κ - cliqueCp S + 3 / Real.sqrt (Fintype.card K : ℝ))) := by
    have hterm : ∀ w ∈ ((S.erase a).erase b).erase d,
        TwoCopies.face S a b d w =
          (Quartet.quartetV K a b d w - κ) +
            (κ - cliqueCp S + 3 / Real.sqrt (Fintype.card K : ℝ)) := by
      intro w hw
      have hv := TwoCopies.vertex_eq hq hcl ha hb' hd' hw
      rw [TwoCopies.vertex] at hv
      linarith
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      hcardT, tripleAvg]
    field_simp
  rw [hfa, hfb, hfd, hmain]
  field_simp
  ring

/-- **Exact finite-field orthogonality identity**: for `z₁ = quadZ₁ (cliqueTripleVec S κ)`,
`∑ α · g_{r+1}(t) · z₁₀ = ∑ α · (t - κ) · z₁_r` identically at every finite field (`4 ≤ |S|`). -/
theorem sum_quartet_vertexPoly_mul_z1_zero_eq {S : Finset (Option K)} (hS : 4 ≤ S.card) (κ : ℝ)
    (r : Fin 3) :
    ∑ q : quartetIndex S, quartetWeight S q *
        (vertexPolyVec κ (quartetVal q) r * quadZ₁ (cliqueTripleVec S κ) q 0) =
      ∑ q : quartetIndex S, quartetWeight S q *
        ((quartetVal q - κ) * quadZ₁ (cliqueTripleVec S κ) q r) := by
  have h1 := sum_quartet_lagrange_eq_zero hS κ r 1
  have h2 := sum_quartet_lagrange_eq_zero hS κ 0 r.succ
  have hl2 : ∀ q : quartetIndex S,
      mega9Lift (quadZ₁ (cliqueTripleVec S κ) q) r.succ = quadZ₁ (cliqueTripleVec S κ) q r :=
    fun _ => rfl
  have hsub1 : (∑ q : quartetIndex S, quartetWeight S q *
        (vertexPolyVec κ (quartetVal q) r * quadZ₁ (cliqueTripleVec S κ) q 0)) -
      (∑ q : quartetIndex S, quartetWeight S q *
        (quadZ₁ (cliqueTripleVec S κ) q r * quadZ₁ (cliqueTripleVec S κ) q 0)) = 0 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_congr rfl fun q _ => ?_).trans h1
    change _ = quartetWeight S q *
      (vertexPolyVec κ (quartetVal q) r - quadZ₁ (cliqueTripleVec S κ) q r) *
      quadZ₁ (cliqueTripleVec S κ) q 0
    ring
  have hsub2 : (∑ q : quartetIndex S, quartetWeight S q *
        ((quartetVal q - κ) * quadZ₁ (cliqueTripleVec S κ) q r)) -
      (∑ q : quartetIndex S, quartetWeight S q *
        (quadZ₁ (cliqueTripleVec S κ) q 0 * quadZ₁ (cliqueTripleVec S κ) q r)) = 0 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_congr rfl fun q _ => ?_).trans h2
    rw [hl2]
    change _ = quartetWeight S q *
      ((quartetVal q - κ) - quadZ₁ (cliqueTripleVec S κ) q 0) *
      quadZ₁ (cliqueTripleVec S κ) q r
    ring
  have hcomm : ∑ q : quartetIndex S, quartetWeight S q *
        (quadZ₁ (cliqueTripleVec S κ) q r * quadZ₁ (cliqueTripleVec S κ) q 0) =
      ∑ q : quartetIndex S, quartetWeight S q *
        (quadZ₁ (cliqueTripleVec S κ) q 0 * quadZ₁ (cliqueTripleVec S κ) q r) :=
    Finset.sum_congr rfl fun q _ => by ring
  linarith

private lemma sum_quartet_mean_perm (S : Finset (Option K)) (κ : ℝ) (r : Fin 3) :
    (∑ q ∈ Quartet.orderedQuadruples S,
        vertexPolyVec κ (Quartet.quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2) r *
          (TwoCopies.mean S q.1 q.2.1 q.2.2.2 + TwoCopies.mean S q.1 q.2.2.1 q.2.2.2 +
            TwoCopies.mean S q.2.1 q.2.2.1 q.2.2.2)) =
      3 * ∑ q ∈ Quartet.orderedQuadruples S,
        vertexPolyVec κ (Quartet.quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2) r *
          TwoCopies.mean S q.2.1 q.2.2.1 q.2.2.2 := by
  have hperm : ∀ σ : Equiv.Perm (Fin 4),
      ∀ F : (Fin 4 → Option K) → ℝ,
        ∑ q ∈ Quartet.orderedQuadruples S,
            F (fun i => ![q.1, q.2.1, q.2.2.1, q.2.2.2] (σ i)) =
          ∑ q ∈ Quartet.orderedQuadruples S, F ![q.1, q.2.1, q.2.2.1, q.2.2.2] := by
    intro σ F
    have h1 := sum_injective_eq_orderedQuadruples S
      (fun a b c d => F (fun i => ![a, b, c, d] (σ i)))
    have h2 := sum_injective_eq_orderedQuadruples S (fun a b c d => F ![a, b, c, d])
    rw [← h1, ← h2]
    have heq : ∀ x : Fin 4 → ↥S,
        (if Function.Injective x then
          F (fun i => ![(x 0 : Option K), x 1, x 2, x 3] (σ i)) else 0) =
        (if Function.Injective (x ∘ σ) then
          F ![(x (σ 0) : Option K), x (σ 1), x (σ 2), x (σ 3)] else 0) := by
      intro x
      have hvec : (fun i => ![(x 0 : Option K), x 1, x 2, x 3] (σ i)) =
          ![(x (σ 0) : Option K), x (σ 1), x (σ 2), x (σ 3)] := by
        funext i
        have hsi : ![(x 0 : Option K), x 1, x 2, x 3] (σ i) = (x (σ i) : Option K) := by
          generalize σ i = j; fin_cases j <;> rfl
        rw [hsi]; fin_cases i <;> rfl
      simp only [Equiv.injective_comp, hvec]
    simp_rw [heq]
    exact sum_comp_perm (α := ↥S) σ (fun x : Fin 4 → ↥S =>
      if Function.Injective x then F ![(x 0 : Option K), x 1, x 2, x 3] else 0)
  let F : (Fin 4 → Option K) → ℝ := fun v =>
    vertexPolyVec κ (Quartet.quartetV K (v 0) (v 1) (v 2) (v 3)) r *
      TwoCopies.mean S (v 1) (v 2) (v 3)
  have hswap1 := hperm (Equiv.swap (0 : Fin 4) 1) F
  have hswap2 := hperm (Equiv.swap (0 : Fin 4) 2) F
  have hm_symm : ∀ a b d : Option K, TwoCopies.mean S b a d = TwoCopies.mean S a b d := by
    intro a b d
    unfold TwoCopies.mean TwoCopies.face
    refine Finset.expect_congr rfl fun w _ => ?_
    congr 1
    exact Finset.sum_congr rfl fun z _ => by ring
  have h1 : ∑ q ∈ Quartet.orderedQuadruples S,
        vertexPolyVec κ (Quartet.quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2) r *
          TwoCopies.mean S q.1 q.2.2.1 q.2.2.2 =
      ∑ q ∈ Quartet.orderedQuadruples S,
        vertexPolyVec κ (Quartet.quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2) r *
          TwoCopies.mean S q.2.1 q.2.2.1 q.2.2.2 := by
    refine (Finset.sum_congr rfl fun q _ => ?_).symm.trans hswap1
    dsimp only [F]
    have hV := FinalSlotIdentification.quartetV_perm
      ![q.1, q.2.1, q.2.2.1, q.2.2.2] (Equiv.swap (0 : Fin 4) 1)
    have h0 : (Equiv.swap (0 : Fin 4) 1) 0 = 1 := by decide
    have h1' : (Equiv.swap (0 : Fin 4) 1) 1 = 0 := by decide
    have h2' : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := by decide
    have h3' : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := by decide
    simp only [h0, h1', h2', h3', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hV ⊢
    rw [hV]
  have h2 : ∑ q ∈ Quartet.orderedQuadruples S,
        vertexPolyVec κ (Quartet.quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2) r *
          TwoCopies.mean S q.1 q.2.1 q.2.2.2 =
      ∑ q ∈ Quartet.orderedQuadruples S,
        vertexPolyVec κ (Quartet.quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2) r *
          TwoCopies.mean S q.2.1 q.2.2.1 q.2.2.2 := by
    refine (Finset.sum_congr rfl fun q _ => ?_).symm.trans hswap2
    dsimp only [F]
    have hV := FinalSlotIdentification.quartetV_perm
      ![q.1, q.2.1, q.2.2.1, q.2.2.2] (Equiv.swap (0 : Fin 4) 2)
    have h0 : (Equiv.swap (0 : Fin 4) 2) 0 = 2 := by decide
    have h1' : (Equiv.swap (0 : Fin 4) 2) 1 = 1 := by decide
    have h2' : (Equiv.swap (0 : Fin 4) 2) 2 = 0 := by decide
    have h3' : (Equiv.swap (0 : Fin 4) 2) 3 = 3 := by decide
    simp only [h0, h1', h2', h3', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hV ⊢
    rw [hV, hm_symm q.2.1 q.1 q.2.2.2]
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [h1, h2]
  ring

private lemma sum_extWeight_w0_mul_wHi_quartet_form (hq : Fintype.card K % 4 = 1)
    {S : Finset (Option K)} (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1)
    (hS : 4 ≤ S.card) (κ : ℝ) (r : Fin 3) :
    let n : ℝ := S.card
    let pref : ℝ := (n - 1) * (n - 2) * Real.sqrt (n - 3) / (n ^ 2 * Real.sqrt n)
    let shift : ℝ := ((n - 3) / n) * (κ - cliqueCp S + 3 / Real.sqrt (Fintype.card K : ℝ)) -
      3 * (n - 2) / (n * Real.sqrt (Fintype.card K : ℝ))
    ∑ j : extIndex S, extWeight S j * (extW0 S j * cliqueExtWHi S κ j r.castSucc) =
      pref * (((1 - cliqueCp S ^ 2 + 3 * TwoCopies.scale S * shift) / 4) *
          (∑ q : quartetIndex S, quartetWeight S q * vertexPolyVec κ (quartetVal q) r) +
        (3 * TwoCopies.scale S * ((n - 3) / n) / 4) *
          (∑ q : quartetIndex S, quartetWeight S q *
            ((quartetVal q - κ) * quadZ₁ (cliqueTripleVec S κ) q r))) := by
  intro n pref shift
  have h4 : (4 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS
  have hn : 0 < n := by dsimp only [n]; linarith
  have hn3 : 0 < n - 3 := by dsimp only [n]; linarith
  have hqpos : (0 : ℝ) < (Quartet.orderedQuadruples S).card := by
    rw [card_orderedQuadruples_eq]
    exact fall4_pos hS
  rw [sum_extWeight_w0_mul_wHi_eq hq hcl hS κ r]
  have hsplit :
      ∑ q ∈ Quartet.orderedQuadruples S,
          vertexPolyVec κ (Quartet.quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2) r *
            ((1 - cliqueCp S ^ 2 +
              TwoCopies.scale S * TwoCopies.mean S q.1 q.2.1 q.2.2.2 +
              TwoCopies.scale S * TwoCopies.mean S q.1 q.2.2.1 q.2.2.2 +
              TwoCopies.scale S * TwoCopies.mean S q.2.1 q.2.2.1 q.2.2.2) / 4) =
        ((1 - cliqueCp S ^ 2) / 4) *
          (∑ q ∈ Quartet.orderedQuadruples S,
            vertexPolyVec κ (Quartet.quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2) r) +
        (3 * TwoCopies.scale S / 4) *
          (∑ q ∈ Quartet.orderedQuadruples S,
            vertexPolyVec κ (Quartet.quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2) r *
              TwoCopies.mean S q.2.1 q.2.2.1 q.2.2.2) := by
    have hrew : ∀ q ∈ Quartet.orderedQuadruples S,
        vertexPolyVec κ (Quartet.quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2) r *
            ((1 - cliqueCp S ^ 2 +
              TwoCopies.scale S * TwoCopies.mean S q.1 q.2.1 q.2.2.2 +
              TwoCopies.scale S * TwoCopies.mean S q.1 q.2.2.1 q.2.2.2 +
              TwoCopies.scale S * TwoCopies.mean S q.2.1 q.2.2.1 q.2.2.2) / 4) =
          ((1 - cliqueCp S ^ 2) / 4) *
            vertexPolyVec κ (Quartet.quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2) r +
          (TwoCopies.scale S / 4) *
            (vertexPolyVec κ (Quartet.quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2) r *
              (TwoCopies.mean S q.1 q.2.1 q.2.2.2 + TwoCopies.mean S q.1 q.2.2.1 q.2.2.2 +
                TwoCopies.mean S q.2.1 q.2.2.1 q.2.2.2)) := fun q _ => by ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_quartet_mean_perm S κ r]
    ring
  have hmean_sub :
      ∑ q ∈ Quartet.orderedQuadruples S,
          vertexPolyVec κ (Quartet.quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2) r *
            TwoCopies.mean S q.2.1 q.2.2.1 q.2.2.2 =
        ((n - 3) / n) *
          (∑ q ∈ Quartet.orderedQuadruples S,
            vertexPolyVec κ (Quartet.quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2) r *
              tripleAvg S (fun t => t - κ) q.2.1 q.2.2.1 q.2.2.2) +
        shift *
          (∑ q ∈ Quartet.orderedQuadruples S,
            vertexPolyVec κ (Quartet.quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2) r) := by
    have hpt : ∀ q ∈ Quartet.orderedQuadruples S,
        vertexPolyVec κ (Quartet.quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2) r *
            TwoCopies.mean S q.2.1 q.2.2.1 q.2.2.2 =
          ((n - 3) / n) *
            (vertexPolyVec κ (Quartet.quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2) r *
              tripleAvg S (fun t => t - κ) q.2.1 q.2.2.1 q.2.2.2) +
          shift * vertexPolyVec κ (Quartet.quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2) r := by
      intro q hq'
      obtain ⟨⟨_, h2, h3, h4'⟩, _, _, _, h23, h24, h34⟩ := by
        simpa only [Quartet.orderedQuadruples, Finset.mem_filter, Finset.mem_product] using hq'
      rw [twoCopies_mean_eq_tripleAvg hq hcl hS κ h2 h3 h4' h23 h24 h34]
      dsimp only [n, shift]
      ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hcoe1 : ∑ q ∈ Quartet.orderedQuadruples S,
        vertexPolyVec κ (Quartet.quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2) r =
      ((Quartet.orderedQuadruples S).card : ℝ) *
        ∑ q : quartetIndex S, quartetWeight S q * vertexPolyVec κ (quartetVal q) r := by
    rw [← Finset.sum_coe_sort (Quartet.orderedQuadruples S)]
    simp only [quartetWeight, ← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hqpos.ne', one_mul]
    rfl
  have hcoe2 : ∑ q ∈ Quartet.orderedQuadruples S,
        vertexPolyVec κ (Quartet.quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2) r *
          tripleAvg S (fun t => t - κ) q.2.1 q.2.2.1 q.2.2.2 =
      ((Quartet.orderedQuadruples S).card : ℝ) *
        ∑ q : quartetIndex S, quartetWeight S q *
          ((quartetVal q - κ) * quadZ₁ (cliqueTripleVec S κ) q r) := by
    rw [← sum_quartet_vertexPoly_mul_z1_zero_eq hS κ r,
      ← Finset.sum_coe_sort (Quartet.orderedQuadruples S)]
    simp only [quartetWeight, ← Finset.mul_sum]
    rw [← mul_assoc, mul_inv_cancel₀ hqpos.ne', one_mul]
    rfl
  have hpref :
      ((n ^ 3 * Real.sqrt n * Real.sqrt (n - 3))⁻¹) * ((Quartet.orderedQuadruples S).card : ℝ) =
        pref := by
    rw [card_orderedQuadruples_eq, fall4]
    dsimp only [n, pref]
    have hs1 : Real.sqrt (S.card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
    have hs2 : Real.sqrt ((S.card : ℝ) - 3) ≠ 0 := (Real.sqrt_pos.mpr hn3).ne'
    have hdiv3 : ((S.card : ℝ) - 3) / Real.sqrt ((S.card : ℝ) - 3) =
        Real.sqrt ((S.card : ℝ) - 3) := by
      rw [div_eq_iff hs2]
      exact (Real.mul_self_sqrt hn3.le).symm
    have hrewrite :
        (((S.card : ℝ) ^ 3 * Real.sqrt (S.card : ℝ) * Real.sqrt ((S.card : ℝ) - 3))⁻¹) *
          ((S.card : ℝ) * ((S.card : ℝ) - 1) * ((S.card : ℝ) - 2) * ((S.card : ℝ) - 3)) =
        (((S.card : ℝ) - 1) * ((S.card : ℝ) - 2) / ((S.card : ℝ) ^ 2 * Real.sqrt (S.card : ℝ))) *
          (((S.card : ℝ) - 3) / Real.sqrt ((S.card : ℝ) - 3)) := by
      field_simp
    rw [hrewrite, hdiv3]
    ring
  rw [hsplit, hmean_sub, hcoe1, hcoe2]
  calc ((n ^ 3 * Real.sqrt n * Real.sqrt (n - 3))⁻¹) *
        (((1 - cliqueCp S ^ 2) / 4) * (((Quartet.orderedQuadruples S).card : ℝ) *
            ∑ q : quartetIndex S, quartetWeight S q * vertexPolyVec κ (quartetVal q) r) +
          (3 * TwoCopies.scale S / 4) * (((n - 3) / n) *
            (((Quartet.orderedQuadruples S).card : ℝ) *
              ∑ q : quartetIndex S, quartetWeight S q *
                ((quartetVal q - κ) * quadZ₁ (cliqueTripleVec S κ) q r)) +
            shift * (((Quartet.orderedQuadruples S).card : ℝ) *
              ∑ q : quartetIndex S, quartetWeight S q * vertexPolyVec κ (quartetVal q) r)))
      = (((n ^ 3 * Real.sqrt n * Real.sqrt (n - 3))⁻¹) * ((Quartet.orderedQuadruples S).card : ℝ)) *
          (((1 - cliqueCp S ^ 2 + 3 * TwoCopies.scale S * shift) / 4) *
              (∑ q : quartetIndex S, quartetWeight S q * vertexPolyVec κ (quartetVal q) r) +
            (3 * TwoCopies.scale S * ((n - 3) / n) / 4) *
              (∑ q : quartetIndex S, quartetWeight S q *
                ((quartetVal q - κ) * quadZ₁ (cliqueTripleVec S κ) q r))) := by ring
    _ = _ := by rw [hpref]

private lemma abs_sum_quartet_vertexPoly_le {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {S : Finset (Option (ZMod p))} (hS : 4 ≤ S.card) (κ : ℝ) (r : Fin 3) :
    |∑ q : quartetIndex S, quartetWeight S q * vertexPolyVec κ (quartetVal q) r| ≤ cliqueM κ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ q : quartetIndex S, |quartetWeight S q * vertexPolyVec κ (quartetVal q) r|
      ≤ ∑ q : quartetIndex S, quartetWeight S q * cliqueM κ := by
        refine Finset.sum_le_sum fun q _ => ?_
        rw [abs_mul, abs_of_nonneg (quartetWeight_nonneg S q)]
        exact mul_le_mul_of_nonneg_left
          (abs_vertexPolyVec_le_cliqueM_local (quartetVal_mem_Icc hp4 q) r)
          (quartetWeight_nonneg S q)
    _ = (∑ q : quartetIndex S, quartetWeight S q) * cliqueM κ := (Finset.sum_mul ..).symm
    _ = cliqueM κ := by rw [quartetWeight_sum hS, one_mul]

private lemma abs_sum_quartet_D_mul_z1_le {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {S : Finset (Option (ZMod p))} (hS : 4 ≤ S.card) (κ : ℝ) (r : Fin 3) :
    |∑ q : quartetIndex S, quartetWeight S q *
        ((quartetVal q - κ) * quadZ₁ (cliqueTripleVec S κ) q r)| ≤ cliqueM κ ^ 2 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ q : quartetIndex S,
          |quartetWeight S q * ((quartetVal q - κ) * quadZ₁ (cliqueTripleVec S κ) q r)|
      ≤ ∑ q : quartetIndex S, quartetWeight S q * cliqueM κ ^ 2 := by
        refine Finset.sum_le_sum fun q _ => ?_
        rw [abs_mul, abs_of_nonneg (quartetWeight_nonneg S q), abs_mul, sq]
        refine mul_le_mul_of_nonneg_left ?_ (quartetWeight_nonneg S q)
        exact mul_le_mul
          (abs_vertexPolyVec_le_cliqueM_local (quartetVal_mem_Icc hp4 q) 0)
          (quadZ₁_bound hp4 hS κ q r) (abs_nonneg _) (cliqueM_nonneg κ)
    _ = (∑ q : quartetIndex S, quartetWeight S q) * cliqueM κ ^ 2 := (Finset.sum_mul ..).symm
    _ = cliqueM κ ^ 2 := by rw [quartetWeight_sum hS, one_mul]

/-- **Unconditional asymptotic cancellation of all three `p.x` cross terms** along any strict trace
bundle `tr`: `∑ β · w₀ · w_{r+1} - ((1 - c²) / 4 · E[g_{r+1}] + (3 c / 4) · E[(t - c) z₁_r]) → 0`.
-/
theorem ext_w0_mul_wHi_sub_interior_tendsto_zero {a : Replay} {H : ℝ}
    (tr : StrictConvergentPrimeCliqueTraces a H) (r : Fin 3) :
    Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      let S := tr.seq.S k
      let c := (a.q.c : ℝ)
      (∑ j : extIndex S, extWeight S j * (extW0 S j * cliqueExtWHi S c j r.castSucc)) -
      ((1 - c ^ 2) / 4 *
          (∑ q : quartetIndex S, quartetWeight S q * vertexPolyVec c (quartetVal q) r) +
        3 * c / 4 *
          (∑ q : quartetIndex S, quartetWeight S q *
            ((quartetVal q - c) * quadZ₁ (cliqueTripleVec S c) q r))))
      atTop (𝓝 0) := by
  set c : ℝ := (a.q.c : ℝ)
  have hx : Tendsto (fun k => ((tr.seq.S k).card : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tr.seq.card_real_tendsto
  have hinv_s : Tendsto (fun k => (Real.sqrt (tr.seq.p k : ℝ))⁻¹) atTop (𝓝 0) :=
    tr.seq.inv_sqrt_p_tendsto tr.hratio
  have hcp : Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      cliqueCp (tr.seq.S k)) atTop (𝓝 c) := by
    have h := tr.hratio.mul (hx.const_sub 1)
    rw [sub_zero, mul_one] at h
    refine h.congr fun k => ?_
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    have hn : (0 : ℝ) < (tr.seq.S k).card := by
      exact_mod_cast (by have := tr.seq.card_ge_five k; omega : 0 < (tr.seq.S k).card)
    simp only [cliqueCp, ZMod.card]
    field_simp
  have hscale : Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      TwoCopies.scale (tr.seq.S k)) atTop (𝓝 c) :=
    tr.hratio.congr fun k => by
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      simp [TwoCopies.scale, ZMod.card]
  have hpref : Tendsto (fun k =>
      let n : ℝ := (tr.seq.S k).card
      (n - 1) * (n - 2) * Real.sqrt (n - 3) / (n ^ 2 * Real.sqrt n)) atTop (𝓝 1) := by
    have h := ((hx.const_sub 1).mul ((hx.const_mul 2).const_sub 1)).mul
      (((hx.const_mul 3).const_sub 1).sqrt)
    simp only [mul_zero, sub_zero, Real.sqrt_one, mul_one] at h
    refine h.congr fun k => ?_
    have h5 : (5 : ℝ) ≤ (tr.seq.S k).card := by exact_mod_cast tr.seq.card_ge_five k
    have hn : (0 : ℝ) < (tr.seq.S k).card := by linarith
    have hn3 : (0 : ℝ) ≤ ((tr.seq.S k).card : ℝ) - 3 := by linarith
    have hdiv : 1 - 3 * ((tr.seq.S k).card : ℝ)⁻¹ =
        (((tr.seq.S k).card : ℝ) - 3) / ((tr.seq.S k).card : ℝ) := by field_simp
    rw [hdiv, Real.sqrt_div hn3]
    field_simp
  have hshift : Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      let n : ℝ := (tr.seq.S k).card
      ((n - 3) / n) * (c - cliqueCp (tr.seq.S k) + 3 / Real.sqrt (tr.seq.p k : ℝ)) -
        3 * (n - 2) / (n * Real.sqrt (tr.seq.p k : ℝ))) atTop (𝓝 0) := by
    have h1 := ((hx.const_mul 3).const_sub 1).mul
      ((hcp.const_sub c).add (hinv_s.const_mul 3))
    have h2 := (((hx.const_mul 2).const_sub 1).const_mul 3).mul hinv_s
    have h := h1.sub h2
    simp only [mul_zero, sub_zero, sub_self, add_zero, mul_one] at h
    refine h.congr fun k => ?_
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    have h5 : (5 : ℝ) ≤ (tr.seq.S k).card := by exact_mod_cast tr.seq.card_ge_five k
    have hn : (0 : ℝ) < (tr.seq.S k).card := by linarith
    field_simp
  have hcoefA : Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      let n : ℝ := (tr.seq.S k).card
      let pref := (n - 1) * (n - 2) * Real.sqrt (n - 3) / (n ^ 2 * Real.sqrt n)
      let shift := ((n - 3) / n) * (c - cliqueCp (tr.seq.S k) + 3 / Real.sqrt (tr.seq.p k : ℝ)) -
        3 * (n - 2) / (n * Real.sqrt (tr.seq.p k : ℝ))
      pref * ((1 - cliqueCp (tr.seq.S k) ^ 2 + 3 * TwoCopies.scale (tr.seq.S k) * shift) / 4) -
        (1 - c ^ 2) / 4) atTop (𝓝 0) := by
    have h := (hpref.mul ((((hcp.pow 2).const_sub 1).add
      ((hscale.const_mul 3).mul hshift)).div_const 4)).sub_const ((1 - c ^ 2) / 4)
    simp only [mul_zero, add_zero, one_mul, sub_self] at h
    exact h
  have hcoefB : Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      let n : ℝ := (tr.seq.S k).card
      let pref := (n - 1) * (n - 2) * Real.sqrt (n - 3) / (n ^ 2 * Real.sqrt n)
      pref * (3 * TwoCopies.scale (tr.seq.S k) * ((n - 3) / n) / 4) - 3 * c / 4) atTop (𝓝 0) := by
    have hn3n : Tendsto (fun k => (((tr.seq.S k).card : ℝ) - 3) / ((tr.seq.S k).card : ℝ))
        atTop (𝓝 1) := by
      have h := (hx.const_mul 3).const_sub 1
      simp only [mul_zero, sub_zero] at h
      refine h.congr fun k => ?_
      have h5 : (5 : ℝ) ≤ (tr.seq.S k).card := by exact_mod_cast tr.seq.card_ge_five k
      have hn : (0 : ℝ) < (tr.seq.S k).card := by linarith
      field_simp
    have h := (hpref.mul (((hscale.const_mul 3).mul hn3n).div_const 4)).sub_const (3 * c / 4)
    simp only [mul_one, one_mul, sub_self] at h
    exact h
  have hbound : Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      let n : ℝ := (tr.seq.S k).card
      let pref := (n - 1) * (n - 2) * Real.sqrt (n - 3) / (n ^ 2 * Real.sqrt n)
      let shift := ((n - 3) / n) * (c - cliqueCp (tr.seq.S k) + 3 / Real.sqrt (tr.seq.p k : ℝ)) -
        3 * (n - 2) / (n * Real.sqrt (tr.seq.p k : ℝ))
      |pref * ((1 - cliqueCp (tr.seq.S k) ^ 2 + 3 * TwoCopies.scale (tr.seq.S k) * shift) / 4) -
        (1 - c ^ 2) / 4| * cliqueM c +
      |pref * (3 * TwoCopies.scale (tr.seq.S k) * ((n - 3) / n) / 4) - 3 * c / 4| *
        cliqueM c ^ 2) atTop (𝓝 0) := by
    have h := (hcoefA.abs.mul_const (cliqueM c)).add (hcoefB.abs.mul_const (cliqueM c ^ 2))
    simpa using h
  refine squeeze_zero_norm (fun k => ?_) hbound
  have : Fact (tr.seq.p k).Prime := tr.seq.prime k
  have hq : Fintype.card (ZMod (tr.seq.p k)) % 4 = 1 := by
    simpa [ZMod.card] using tr.seq.mod_four k
  have h4 : 4 ≤ (tr.seq.S k).card := by have := tr.seq.card_ge_five k; omega
  rw [Real.norm_eq_abs]
  change |(∑ j : extIndex (tr.seq.S k), extWeight (tr.seq.S k) j *
        (extW0 (tr.seq.S k) j * cliqueExtWHi (tr.seq.S k) c j r.castSucc)) -
      ((1 - c ^ 2) / 4 *
          (∑ q : quartetIndex (tr.seq.S k),
            quartetWeight (tr.seq.S k) q * vertexPolyVec c (quartetVal q) r) +
        3 * c / 4 *
          (∑ q : quartetIndex (tr.seq.S k), quartetWeight (tr.seq.S k) q *
            ((quartetVal q - c) * quadZ₁ (cliqueTripleVec (tr.seq.S k) c) q r)))| ≤ _
  rw [sum_extWeight_w0_mul_wHi_quartet_form hq (tr.seq.clique k) h4 c r]
  simp only [ZMod.card]
  set A := ∑ q : quartetIndex (tr.seq.S k),
    quartetWeight (tr.seq.S k) q * vertexPolyVec c (quartetVal q) r
  set B := ∑ q : quartetIndex (tr.seq.S k),
    quartetWeight (tr.seq.S k) q *
      ((quartetVal q - c) * quadZ₁ (cliqueTripleVec (tr.seq.S k) c) q r)
  set n : ℝ := ((tr.seq.S k).card : ℝ)
  set pref := (n - 1) * (n - 2) * Real.sqrt (n - 3) / (n ^ 2 * Real.sqrt n)
  set shift := ((n - 3) / n) * (c - cliqueCp (tr.seq.S k) + 3 / Real.sqrt (tr.seq.p k : ℝ)) -
    3 * (n - 2) / (n * Real.sqrt (tr.seq.p k : ℝ))
  have hrew :
      pref * (((1 - cliqueCp (tr.seq.S k) ^ 2 + 3 * TwoCopies.scale (tr.seq.S k) * shift) / 4) * A +
          (3 * TwoCopies.scale (tr.seq.S k) * ((n - 3) / n) / 4) * B) -
        ((1 - c ^ 2) / 4 * A + 3 * c / 4 * B) =
      (pref * ((1 - cliqueCp (tr.seq.S k) ^ 2 + 3 * TwoCopies.scale (tr.seq.S k) * shift) / 4) -
        (1 - c ^ 2) / 4) * A +
      (pref * (3 * TwoCopies.scale (tr.seq.S k) * ((n - 3) / n) / 4) - 3 * c / 4) * B := by ring
  rw [hrew]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (abs_sum_quartet_vertexPoly_le (tr.seq.mod_four k) h4 c r)
      (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (abs_sum_quartet_D_mul_z1_le (tr.seq.mod_four k) h4 c r)
      (abs_nonneg _))

/-- **Unconditional asymptotic cancellation of the `p.a` term** between `I_k` and `E_k` along any
strict trace bundle `tr`. -/
theorem ext_w0_sq_sub_interior_a_tendsto_zero {a : Replay} {H : ℝ}
    (tr : StrictConvergentPrimeCliqueTraces a H) :
    Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      let S := tr.seq.S k
      let c := (a.q.c : ℝ)
      (∑ q : quartetIndex S, quartetWeight S q * ((1 - c ^ 2 + 3 * c * (quartetVal q - c)) / 4)) -
      (∑ j : extIndex S, extWeight S j * (extW0 S j) ^ 2))
      atTop (𝓝 0) := by
  set c : ℝ := (a.q.c : ℝ)
  have hx : Tendsto (fun k => ((tr.seq.S k).card : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tr.seq.card_real_tendsto
  have hcp : Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      cliqueCp (tr.seq.S k)) atTop (𝓝 c) := by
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
      moment (tr.seq.S k) 2) atTop (𝓝 H) := by
    have hraw : Tendsto (fun k =>
        have : Fact (tr.seq.p k).Prime := tr.seq.prime k
        moment (tr.seq.S k) 2) atTop (𝓝 (tr.v 1)) := tendsto_pi_nhds.mp tr.raw_tendsto 1
    simpa only [tr.v_one] using hraw
  have hI : Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      ∑ q : quartetIndex (tr.seq.S k), quartetWeight (tr.seq.S k) q *
        ((1 - c ^ 2 + 3 * c * (quartetVal q - c)) / 4))
      atTop (𝓝 ((1 - c ^ 2 + 3 * H) / 4)) := by
    have hmean := quartetVal_weak_tendsto tr (fun t => t) continuous_id
    have h := ((((hmean.sub_const c).const_mul (3 * c)).const_add (1 - c ^ 2)).div_const 4)
    have hlim : (1 - c ^ 2 + 3 * c * ((∫ u, u 0 ∂(tr.ν : Measure (Fin 5 → ℝ))) - c)) / 4 =
        (1 - c ^ 2 + 3 * H) / 4 := by
      have hanc := tr.mean_anchor
      dsimp only [c]
      linarith
    rw [hlim] at h
    refine h.congr fun k => ?_
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    have h4 : 4 ≤ (tr.seq.S k).card := by have := tr.seq.card_ge_five k; omega
    have hsum1 := quartetWeight_sum h4
    have hexp :
        ∑ q : quartetIndex (tr.seq.S k), quartetWeight (tr.seq.S k) q *
            ((1 - c ^ 2 + 3 * c * (quartetVal q - c)) / 4) =
          ((1 - c ^ 2 - 3 * c ^ 2) / 4) *
            (∑ q : quartetIndex (tr.seq.S k), quartetWeight (tr.seq.S k) q) +
          (3 * c / 4) *
            (∑ q : quartetIndex (tr.seq.S k), quartetWeight (tr.seq.S k) q * quartetVal q) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [hexp, hsum1, mul_one]
    ring
  have hE : Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      ∑ j : extIndex (tr.seq.S k), extWeight (tr.seq.S k) j * (extW0 (tr.seq.S k) j) ^ 2)
      atTop (𝓝 ((1 - c ^ 2 + 3 * H) / 4)) := by
    have h := (((hcp.pow 2).const_sub 1).add (hH2.const_mul 3)).div_const 4
    refine h.congr fun k => ?_
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    have hq : Fintype.card (ZMod (tr.seq.p k)) % 4 = 1 := by
      simpa [ZMod.card] using tr.seq.mod_four k
    have hne : (tr.seq.S k).Nonempty := Finset.card_pos.mp (by have := tr.seq.card_ge_five k; omega)
    exact (sum_extWeight_w0_sq_eq hq (tr.seq.clique k) hne).symm
  simpa only [sub_self] using hI.sub hE

end CrossMomentsAndCancellations

/-! ## Section 3: Quantitative finite-field `LastCross` connection for `w₄` -/

section LastCrossBridge

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

private lemma abs_sum_compl_w0_w4_sub_tripleEntry_le {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {S : Finset (Option (ZMod p))} (hS : 4 ≤ S.card) {F : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ t ∈ Set.Icc (-2 : ℝ) 2, |F t| ≤ B)
    {i j k : Option (ZMod p)} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    |(∑ z ∈ Sᶜ, F (TwoCopies.outside i j k z) * TwoCopies.weight S i j k z *
          LastCross.secondImage i j k (LastCross.tripleV S i j k) z) -
        LastCross.tripleEntry S i j k F| ≤
      B * Real.sqrt (6 / (S.card : ℝ)) := by
  have hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp4
  set T := (LastCross.remaining S i j).erase k
  have hTcard : T.card = S.card - 3 := tripleV_card_eq hi hj hk hij hik hjk
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hTsub : T ⊆ S :=
    (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  set diff : Option (ZMod p) → ℝ := projU (ZMod p) *ᵥ (cliqueVec S - LastCross.tripleV S i j k)
  set sec : Option (ZMod p) → ℝ := LastCross.secondImage i j k (LastCross.tripleV S i j k)
  have hrew : (∑ z ∈ Sᶜ, F (TwoCopies.outside i j k z) * TwoCopies.weight S i j k z * sec z) -
        LastCross.tripleEntry S i j k F =
      ∑ z ∈ Sᶜ, F (TwoCopies.outside i j k z) * diff z * sec z := by
    rw [LastCross.tripleEntry, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hkeep : LastCross.keep i j k z = TwoCopies.mask i j k z :=
      keep_eq_mask_on_compl hq hi hj hk hz
    have hdiff_z : diff z = (projU (ZMod p) *ᵥ cliqueVec S) z -
        (projU (ZMod p) *ᵥ LastCross.tripleV S i j k) z := by
      simp only [diff, Matrix.mulVec_sub, Pi.sub_apply]
    have hex : extW S z = (projU (ZMod p) *ᵥ cliqueVec S) z :=
      (TwoCopies.exterior_action hz i j k).2.2.1
    by_cases hs : LastCross.survives i j k z
    · have hkv : LastCross.keep i j k z = 1 := ite_eq_left hs
      have hmv : TwoCopies.mask i j k z = 1 := hkeep.symm.trans hkv
      have hov : TwoCopies.outside i j k z = LastCross.vertex i j k z :=
        outside_eq_lastCross_vertex hq hs
      simp only [TwoCopies.weight, hmv, one_mul, hex, hov, hdiff_z]
      ring
    · have hkv : LastCross.keep i j k z = 0 := ite_eq_right hs
      have hsec0 : LastCross.secondImage i j k (LastCross.tripleV S i j k) z = 0 := by
        simp [LastCross.secondImage, hkv]
      simp [sec, hsec0]
  rw [hrew]
  have hdiff_norm : ∑ z ∈ Sᶜ, (diff z) ^ 2 ≤ 6 / (S.card : ℝ) := by
    calc ∑ z ∈ Sᶜ, (diff z) ^ 2
        ≤ ∑ z : Option (ZMod p), (diff z) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ = (cliqueVec S - LastCross.tripleV S i j k) ⬝ᵥ
            (cliqueVec S - LastCross.tripleV S i j k) := by
          simpa only [dotProduct, sq, diff] using
            dotProduct_projU_mulVec hq (cliqueVec S - LastCross.tripleV S i j k)
              (cliqueVec S - LastCross.tripleV S i j k)
      _ = (LastCross.tripleV S i j k - cliqueVec S) ⬝ᵥ
            (LastCross.tripleV S i j k - cliqueVec S) := by
          rw [← neg_sub (LastCross.tripleV S i j k), neg_dotProduct, dotProduct_neg, neg_neg]
      _ ≤ 2 * ((S.card : ℝ) - (T.card : ℝ)) / (S.card : ℝ) := LastCross.indicator_error hTne hTsub
      _ = 6 / (S.card : ℝ) := by
          rw [hTcard, Nat.cast_sub (by omega : 3 ≤ S.card), Nat.cast_ofNat]
          ring
  have hsec_norm : ∑ z ∈ Sᶜ, (sec z) ^ 2 ≤ 1 :=
    sum_compl_wHi_last_sq_le hq hS hi hj hk hij hik hjk
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Sᶜ) (fun z => |diff z|) (fun z => |sec z|)
  have hprod : ∑ z ∈ Sᶜ, |diff z| * |sec z| ≤ Real.sqrt (6 / (S.card : ℝ)) := by
    have hsq : (∑ z ∈ Sᶜ, |diff z| * |sec z|) ^ 2 ≤ 6 / (S.card : ℝ) := by
      have h1 : ∑ z ∈ Sᶜ, |diff z| ^ 2 ≤ 6 / (S.card : ℝ) := by simpa only [sq_abs] using hdiff_norm
      have h2 : ∑ z ∈ Sᶜ, |sec z| ^ 2 ≤ 1 := by simpa only [sq_abs] using hsec_norm
      calc (∑ z ∈ Sᶜ, |diff z| * |sec z|) ^ 2
          ≤ (∑ z ∈ Sᶜ, |diff z| ^ 2) * (∑ z ∈ Sᶜ, |sec z| ^ 2) := hcs
        _ ≤ (6 / (S.card : ℝ)) * 1 :=
            mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = 6 / (S.card : ℝ) := mul_one _
    exact (le_abs_self _).trans (by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq)
  calc |∑ z ∈ Sᶜ, F (TwoCopies.outside i j k z) * diff z * sec z|
      ≤ ∑ z ∈ Sᶜ, |F (TwoCopies.outside i j k z) * diff z * sec z| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z ∈ Sᶜ, B * (|diff z| * |sec z|) := by
        refine Finset.sum_le_sum fun z hz => ?_
        rw [abs_mul, abs_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        exact hF _ (abs_le.mp (TwoCopiesRowLimitBridge.abs_outside_le_two hp4 hi hj hk hz))
    _ = B * ∑ z ∈ Sᶜ, |diff z| * |sec z| := (Finset.mul_sum ..).symm
    _ ≤ B * Real.sqrt (6 / (S.card : ℝ)) := mul_le_mul_of_nonneg_left hprod hB

/-- **Quantitative finite-field `LastCross` bridge for `w₄`**: for any `F : ℝ → ℝ` bounded by `B`
on `[-2, 2]` (in particular `F = id` with `B = 2` and `F = mega9F p` with `B = 3 + 4 |p.mix|`),
the `w₀ · w₄` pairing on `extIndex S` matches `(3 / 4) * ((n-1)(n-2) / n²) * ratio n *
LastCross.pairMean S F c` up to an explicit `O(B / √n)` error. -/
theorem abs_sum_extWeight_w0_w4_sub_pairMean_le {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {S : Finset (Option (ZMod p))} (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR (ZMod p) a b = 1)
    (hS : 4 ≤ S.card) (κ c : ℝ) {F : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ t ∈ Set.Icc (-2 : ℝ) 2, |F t| ≤ B) :
    let n : ℝ := S.card
    let fac : ℝ := (n - 1) * (n - 2) / n ^ 2
    |(∑ j : extIndex S, extWeight S j * (F (extVal j) * extW0 S j * cliqueExtWHi S κ j 3)) -
        fac * ((3 / 4 : ℝ) * (Real.sqrt n / Real.sqrt (n - 2)) * LastCross.pairMean S F c)| ≤
      B * Real.sqrt (6 / n) + (3 / 4 : ℝ) * LastCross.error B c (cliqueCp S) n := by
  intro n fac
  have hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp4
  have h4 : (4 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS
  have hn : 0 < n := by dsimp only [n]; linarith
  have hfac_nn : 0 ≤ fac := by
    dsimp only [fac, n]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  have hfac_le : fac ≤ 1 := by
    dsimp only [fac, n]
    rw [div_le_one (by positivity)]
    nlinarith
  have hsum_eq :
      ∑ j : extIndex S, extWeight S j * (F (extVal j) * extW0 S j * cliqueExtWHi S κ j 3) =
        ((S.card : ℝ) ^ 3)⁻¹ *
          ∑ t ∈ S.offDiag, ∑ k ∈ LastCross.remaining S t.1 t.2,
            ∑ z ∈ Sᶜ, F (TwoCopies.outside t.1 t.2 k z) * TwoCopies.weight S t.1 t.2 k z *
              LastCross.secondImage t.1 t.2 k (LastCross.tripleV S t.1 t.2 k) z := by
    simp only [extWeight, ← Finset.mul_sum, Fintype.sum_prod_type, inv_pow]
    congr 1
    have hbody : ∀ (i j k : ↥S),
        ∑ z : ↥(Sᶜ), F (extVal (i, j, k, z)) * extW0 S (i, j, k, z) *
            cliqueExtWHi S κ (i, j, k, z) 3 =
          if i.val ≠ j.val ∧ i.val ≠ k.val ∧ j.val ≠ k.val then
            ∑ z ∈ Sᶜ, F (TwoCopies.outside i.val j.val k.val z) *
              TwoCopies.weight S i.val j.val k.val z *
              LastCross.secondImage i.val j.val k.val
                (LastCross.tripleV S i.val j.val k.val) z
          else 0 := by
      intro i j k
      by_cases hd : i.val ≠ j.val ∧ i.val ≠ k.val ∧ j.val ≠ k.val
      · rw [ite_eq_left hd]
        have hrew : ∀ z : ↥(Sᶜ),
            F (extVal (i, j, k, z)) * extW0 S (i, j, k, z) * cliqueExtWHi S κ (i, j, k, z) 3 =
              F (TwoCopies.outside i.val j.val k.val z.val) *
                TwoCopies.weight S i.val j.val k.val z.val *
                LastCross.secondImage i.val j.val k.val
                  (LastCross.tripleV S i.val j.val k.val) z.val := fun z => by
          have hdz : extDistinct (i, j, k, z) := hd
          rw [cliqueExtWHi_last_apply κ hdz]; rfl
        exact (Finset.sum_congr rfl fun z _ => hrew z).trans
          (Finset.sum_coe_sort (Sᶜ) (fun z => F (TwoCopies.outside i.val j.val k.val z) *
            TwoCopies.weight S i.val j.val k.val z *
            LastCross.secondImage i.val j.val k.val
              (LastCross.tripleV S i.val j.val k.val) z))
      · rw [ite_eq_right hd]
        refine Finset.sum_eq_zero fun z _ => ?_
        have hnd : ¬ extDistinct (i, j, k, z) := hd
        simp [cliqueExtWHi, hnd]
    simp_rw [hbody]
    have hcoe := sum_triple_coe S (fun i j k =>
      if i ≠ j ∧ i ≠ k ∧ j ≠ k then
        ∑ z ∈ Sᶜ, F (TwoCopies.outside i j k z) * TwoCopies.weight S i j k z *
          LastCross.secondImage i j k (LastCross.tripleV S i j k) z
      else 0)
    rw [hcoe]
    let G : Option (ZMod p) → Option (ZMod p) → Option (ZMod p) → ℝ := fun i j k =>
      ∑ z ∈ Sᶜ, F (TwoCopies.outside i j k z) * TwoCopies.weight S i j k z *
        LastCross.secondImage i j k (LastCross.tripleV S i j k) z
    change ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, (if i ≠ j ∧ i ≠ k ∧ j ≠ k then G i j k else 0) =
      ∑ t ∈ S.offDiag, ∑ k ∈ LastCross.remaining S t.1 t.2, G t.1 t.2 k
    have hoff_eq : S.offDiag = (S ×ˢ S).filter (fun t => t.1 ≠ t.2) := by
      ext t
      simp [Finset.mem_offDiag]
      tauto
    rw [hoff_eq, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i ≠ j
    · rw [ite_eq_left hij, LastCross.remaining]
      have hfil : ((S.erase i).erase j) = S.filter (fun k => i ≠ k ∧ j ≠ k) := by
        ext k
        simp only [Finset.mem_erase, Finset.mem_filter, ne_comm]
        tauto
      rw [hfil, Finset.sum_filter]
      exact Finset.sum_congr rfl fun k _ => by simp [hij]
    · rw [ite_eq_right hij]
      exact Finset.sum_eq_zero fun k _ => by simp [hij]
  have htriple_eq : fac * LastCross.tripleMean S F =
      ((S.card : ℝ) ^ 3)⁻¹ *
        ∑ t ∈ S.offDiag, ∑ k ∈ LastCross.remaining S t.1 t.2,
          LastCross.tripleEntry S t.1 t.2 k F := by
    have hoff : (S.offDiag.card : ℝ) = n * (n - 1) := by
      rw [Finset.offDiag_card, Nat.cast_sub (by
        have := Nat.le_mul_self S.card; omega), Nat.cast_mul]
      dsimp only [n]; ring
    rw [LastCross.tripleMean, LastCross.sampleSum, hoff]
    dsimp only [fac, n]
    have hn1 : (S.card : ℝ) - 1 ≠ 0 := by linarith
    have hn2 : (S.card : ℝ) - 2 ≠ 0 := by linarith
    field_simp
  have hstep1 :
      |(∑ j : extIndex S, extWeight S j * (F (extVal j) * extW0 S j * cliqueExtWHi S κ j 3)) -
          fac * LastCross.tripleMean S F| ≤ B * Real.sqrt (6 / n) := by
    rw [hsum_eq, htriple_eq, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    have hcard_off : (S.offDiag.card : ℝ) = n * (n - 1) := by
      rw [Finset.offDiag_card, Nat.cast_sub (by
        have := Nat.le_mul_self S.card; omega), Nat.cast_mul]
      dsimp only [n]; ring
    have hinner :
        |(∑ t ∈ S.offDiag, ∑ k ∈ LastCross.remaining S t.1 t.2,
            ∑ z ∈ Sᶜ, F (TwoCopies.outside t.1 t.2 k z) * TwoCopies.weight S t.1 t.2 k z *
              LastCross.secondImage t.1 t.2 k (LastCross.tripleV S t.1 t.2 k) z) -
          ∑ t ∈ S.offDiag, ∑ k ∈ LastCross.remaining S t.1 t.2,
            LastCross.tripleEntry S t.1 t.2 k F| ≤
          n * (n - 1) * (n - 2) * (B * Real.sqrt (6 / n)) := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ t ∈ S.offDiag,
            |(∑ k ∈ LastCross.remaining S t.1 t.2,
                ∑ z ∈ Sᶜ, F (TwoCopies.outside t.1 t.2 k z) * TwoCopies.weight S t.1 t.2 k z *
                  LastCross.secondImage t.1 t.2 k (LastCross.tripleV S t.1 t.2 k) z) -
              ∑ k ∈ LastCross.remaining S t.1 t.2, LastCross.tripleEntry S t.1 t.2 k F|
          ≤ ∑ _t ∈ S.offDiag, (n - 2) * (B * Real.sqrt (6 / n)) := by
            refine Finset.sum_le_sum fun t ht => ?_
            obtain ⟨hi, hj, hij⟩ := Finset.mem_offDiag.mp ht
            have hrem_card : ((LastCross.remaining S t.1 t.2).card : ℝ) = n - 2 := by
              have hj' : t.2 ∈ S.erase t.1 := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
              rw [LastCross.remaining, Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hi,
                Nat.sub_sub, Nat.cast_sub (by omega : 2 ≤ S.card), Nat.cast_ofNat]
            rw [← Finset.sum_sub_distrib]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc ∑ k ∈ LastCross.remaining S t.1 t.2,
                  |(∑ z ∈ Sᶜ, F (TwoCopies.outside t.1 t.2 k z) * TwoCopies.weight S t.1 t.2 k z *
                      LastCross.secondImage t.1 t.2 k (LastCross.tripleV S t.1 t.2 k) z) -
                    LastCross.tripleEntry S t.1 t.2 k F|
                ≤ ∑ _k ∈ LastCross.remaining S t.1 t.2, B * Real.sqrt (6 / n) := by
                  refine Finset.sum_le_sum fun k hk => ?_
                  obtain ⟨hk2, hk'⟩ := Finset.mem_erase.mp hk
                  obtain ⟨hk1, hkS⟩ := Finset.mem_erase.mp hk'
                  exact abs_sum_compl_w0_w4_sub_tripleEntry_le hp4 hS hB hF hi hj hkS
                    hij hk1.symm hk2.symm
              _ = (n - 2) * (B * Real.sqrt (6 / n)) := by
                  rw [Finset.sum_const, nsmul_eq_mul, hrem_card]
        _ = n * (n - 1) * (n - 2) * (B * Real.sqrt (6 / n)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_off]
            ring
    calc ((S.card : ℝ) ^ 3)⁻¹ *
          |(∑ t ∈ S.offDiag, ∑ k ∈ LastCross.remaining S t.1 t.2,
              ∑ z ∈ Sᶜ, F (TwoCopies.outside t.1 t.2 k z) * TwoCopies.weight S t.1 t.2 k z *
                LastCross.secondImage t.1 t.2 k (LastCross.tripleV S t.1 t.2 k) z) -
            ∑ t ∈ S.offDiag, ∑ k ∈ LastCross.remaining S t.1 t.2,
              LastCross.tripleEntry S t.1 t.2 k F|
        ≤ ((S.card : ℝ) ^ 3)⁻¹ * (n * (n - 1) * (n - 2) * (B * Real.sqrt (6 / n))) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = fac * (B * Real.sqrt (6 / n)) := by
          dsimp only [fac, n]; field_simp
      _ ≤ 1 * (B * Real.sqrt (6 / n)) :=
          mul_le_mul_of_nonneg_right hfac_le (by positivity)
      _ = B * Real.sqrt (6 / n) := one_mul _
  have hstep2 :
      |fac * LastCross.tripleMean S F -
          fac * ((3 / 4 : ℝ) * (Real.sqrt n / Real.sqrt (n - 2)) * LastCross.pairMean S F c)| ≤
        (3 / 4 : ℝ) * LastCross.error B c (cliqueCp S) n := by
    have hflc := LastCross.finite_last_cross hq hS hcl hB (fun t ht x hx z hz hs => by
      obtain ⟨hi, hj, _⟩ := Finset.mem_offDiag.mp ht
      have hxS : x ∈ S :=
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
      rw [← outside_eq_lastCross_vertex hq hs]
      exact hF _ (abs_le.mp (TwoCopiesRowLimitBridge.abs_outside_le_two hp4 hi hj hxS hz))) c
    have hdiv4 :
        |LastCross.tripleMean S F -
            (3 / 4 : ℝ) * (Real.sqrt n / Real.sqrt (n - 2)) * LastCross.pairMean S F c| ≤
          (3 / 4 : ℝ) * LastCross.error B c (cliqueCp S) n := by
      have hrew : 4 * (LastCross.tripleMean S F -
            (3 / 4 : ℝ) * (Real.sqrt n / Real.sqrt (n - 2)) * LastCross.pairMean S F c) =
          4 * LastCross.tripleMean S F -
            3 * (Real.sqrt n / Real.sqrt (n - 2)) * LastCross.pairMean S F c := by ring
      have h4eq : 4 * |LastCross.tripleMean S F -
            (3 / 4 : ℝ) * (Real.sqrt n / Real.sqrt (n - 2)) * LastCross.pairMean S F c| =
          |4 * LastCross.tripleMean S F -
            3 * (Real.sqrt n / Real.sqrt (n - 2)) * LastCross.pairMean S F c| := by
        rw [← hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [h4eq, hflc]
    rw [← mul_sub, abs_mul, abs_of_nonneg hfac_nn]
    have herr_nn : 0 ≤ (3 / 4 : ℝ) * LastCross.error B c (cliqueCp S) n :=
      (abs_nonneg _).trans hdiv4
    calc fac * |LastCross.tripleMean S F -
            (3 / 4 : ℝ) * (Real.sqrt n / Real.sqrt (n - 2)) * LastCross.pairMean S F c|
        ≤ 1 * ((3 / 4 : ℝ) * LastCross.error B c (cliqueCp S) n) :=
          mul_le_mul hfac_le hdiv4 (abs_nonneg _) zero_le_one
      _ = (3 / 4 : ℝ) * LastCross.error B c (cliqueCp S) n := one_mul _
  exact (abs_sub_le _ (fac * LastCross.tripleMean S F) _).trans (add_le_add hstep1 hstep2)

end LastCrossBridge

/-! ## Section 4: Exact decomposition of `I_k`, `E_k`, and `sourceCost` -/

section UnchargedBalanceDecomposition

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Surviving interior fee term in `I_k`. -/
def interiorFeeTerm (p : Mega9OuterParams) (S : Finset (Option K)) : ℝ :=
  ∑ q : quartetIndex S, quartetWeight S q *
    (mega9Lift (quadZ₁ (cliqueTripleVec S p.c) q) ⬝ᵥ
      mega9Fee (uncharged p) (quartetVal q) *ᵥ mega9Lift (quadZ₁ (cliqueTripleVec S p.c) q))

/-- Surviving interior `lam4` face-pairing term in `I_k`. -/
def interiorLamTerm (p : Mega9OuterParams) (S : Finset (Option K)) : ℝ :=
  ∑ q : quartetIndex S, quartetWeight S q *
    (p.c * mega9F p (quartetVal q) *
      (mega9Lift (quadZ₁ (cliqueTripleVec S p.c) q) ⬝ᵥ
        mega9Border p.lam4 *ᵥ mega9Lift (quadZ₁ (cliqueTripleVec S p.c) q)))

/-- Surviving exterior `delta` kernel-face term in `E_k`. -/
def exteriorDeltaTerm (p : Mega9OuterParams) (S : Finset (Option K)) : ℝ :=
  2 * p.delta * ∑ j : extIndex S, extWeight S j * (mega9F p (extVal j) * (extW0 S j) ^ 2)

/-- Surviving exterior weighted-exchange and last-cross terms in `E_k`. -/
def exteriorExchangeTerm (p : Mega9OuterParams) (S : Finset (Option K)) : ℝ :=
  2 * ∑ j : extIndex S, extWeight S j *
    (extW0 S j *
      ((∑ r : Fin 3, (extVal j * p.exchange 0 r + mega9F p (extVal j) * p.exchange 1 r) *
          cliqueExtWHi S p.c j r.castSucc) +
        (extVal j * p.exchangeLast 0 + mega9F p (extVal j) * p.exchangeLast 1) *
          cliqueExtWHi S p.c j 3))

/-- The reduced uncharged `I_k + E_k` balance after exact vanishing of `p.L` and asymptotic
cancellation of `p.a` and all three `p.x` terms. -/
def reducedSourceBalance (p : Mega9OuterParams) (S : Finset (Option K)) : ℝ :=
  -interiorFeeTerm p S + interiorLamTerm p S + exteriorDeltaTerm p S + exteriorExchangeTerm p S

private lemma mega9StarForm_uncharged_expand (p : Mega9OuterParams) (t : ℝ) (z : Fin 3 → ℝ) :
    mega9StarForm (uncharged p) t (mega9Lift z) =
      p.a * ((1 - p.c ^ 2 + 3 * p.c * (t - p.c)) / 4) +
      2 * ∑ r : Fin 3, p.x r *
        ((1 - p.c ^ 2) / 4 * vertexPolyVec p.c t r + 3 * p.c / 4 * ((t - p.c) * z r)) +
      2 * ∑ i : Fin 3, ∑ j : Fin 4,
        (vertexPolyVec p.c t i - z i) * p.L i j * mega9Lift z j -
      mega9Lift z ⬝ᵥ mega9Fee (uncharged p) t *ᵥ mega9Lift z +
      p.c * mega9F p t * (mega9Lift z ⬝ᵥ mega9Border p.lam4 *ᵥ mega9Lift z) := by
  have hK : mega9K (uncharged p) t =
      p.a * (1 - p.c ^ 2 + 3 * p.c * (t - p.c)) / 4 +
        (1 - p.c ^ 2) * (vertexPolyVec p.c t ⬝ᵥ p.x) / 2 := by
    simp [mega9K, uncharged, Mega9OuterParams.eff, vertexPolyVec]
  have hJ : mega9Lift z ⬝ᵥ mega9J *ᵥ mega9Lift z = 1 := by
    simp [mega9J, mega9Border, mega9Lift, dotProduct, mulVec, Fin.sum_univ_four]
  have hZ : mega9Lift z ⬝ᵥ mega9Z p *ᵥ mega9Lift z = 2 * (z ⬝ᵥ p.x) := by
    have hc2 : (Fin.cons (0 : ℝ) p.x : Fin 4 → ℝ) 2 = p.x 1 := rfl
    have hc3 : (Fin.cons (0 : ℝ) p.x : Fin 4 → ℝ) 3 = p.x 2 := rfl
    simp only [mega9Z, mega9Border, mega9Lift, dotProduct, mulVec, Fin.sum_univ_four,
      Fin.sum_univ_three, Matrix.of_apply, Fin.cons_zero, hc2, hc3]
    norm_num
    ring
  set A : Matrix (Fin 4) (Fin 3) ℝ :=
    !![t - p.c, t ^ 2 - 1, t ^ 3 - 2 * t; -1, 0, 0; 0, -1, 0; 0, 0, -1]
  have hG : mega9Lift z ⬝ᵥ (A * p.L + (A * p.L)ᵀ) *ᵥ mega9Lift z =
      2 * ∑ i : Fin 3, ∑ j : Fin 4, (vertexPolyVec p.c t i - z i) * p.L i j * mega9Lift z j := by
    have hsym : mega9Lift z ⬝ᵥ (A * p.L)ᵀ *ᵥ mega9Lift z =
        mega9Lift z ⬝ᵥ (A * p.L) *ᵥ mega9Lift z := by
      rw [Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
    rw [Matrix.add_mulVec, dotProduct_add, hsym, ← two_mul]
    congr 1
    have hrow : ∀ i : Fin 3, (mega9Lift z ᵥ* A) i = vertexPolyVec p.c t i - z i := by
      intro i
      fin_cases i <;>
        simp [A, Matrix.vecMul, dotProduct, Fin.sum_univ_four, mega9Lift, vertexPolyVec] <;> ring
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    simp only [Matrix.mulVec, dotProduct, hrow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hF : mega9F (uncharged p) t = mega9F p t := rfl
  have hZ' : mega9Z (uncharged p) = mega9Z p := rfl
  have hL' : (uncharged p).L = p.L := rfl
  have hlam' : (uncharged p).lam4 = p.lam4 := rfl
  have hc' : (uncharged p).c = p.c := rfl
  unfold mega9StarForm mega9KStar
  rw [hF, hZ', hL', hlam', hc']
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, hK, hJ, hZ]
  have hG' : mega9Lift z ⬝ᵥ (A * p.L) *ᵥ mega9Lift z +
      mega9Lift z ⬝ᵥ (A * p.L)ᵀ *ᵥ mega9Lift z =
      2 * ∑ i : Fin 3, ∑ j : Fin 4, (vertexPolyVec p.c t i - z i) * p.L i j * mega9Lift z j := by
    rw [← dotProduct_add, ← Matrix.add_mulVec]
    exact hG
  have hG'' : mega9Lift z ⬝ᵥ (!![t - p.c, t ^ 2 - 1, t ^ 3 - 2 * t;
        -1, 0, 0; 0, -1, 0; 0, 0, -1] * p.L) *ᵥ mega9Lift z +
      mega9Lift z ⬝ᵥ (!![t - p.c, t ^ 2 - 1, t ^ 3 - 2 * t;
        -1, 0, 0; 0, -1, 0; 0, 0, -1] * p.L)ᵀ *ᵥ mega9Lift z =
      2 * ∑ i : Fin 3, ∑ j : Fin 4, (vertexPolyVec p.c t i - z i) * p.L i j * mega9Lift z j := hG'
  have hLpart : (p.a * (1 - p.c ^ 2 + 3 * p.c * (t - p.c)) / 4 +
        (1 - p.c ^ 2) * (vertexPolyVec p.c t ⬝ᵥ p.x) / 2) * 1 +
      3 / 4 * p.c * (t - p.c) * (2 * (z ⬝ᵥ p.x)) =
      p.a * ((1 - p.c ^ 2 + 3 * p.c * (t - p.c)) / 4) +
      2 * ∑ r : Fin 3, p.x r *
        ((1 - p.c ^ 2) / 4 * vertexPolyVec p.c t r + 3 * p.c / 4 * ((t - p.c) * z r)) := by
    simp only [dotProduct, Fin.sum_univ_three]
    ring
  linarith [hG'', hLpart]

/-- **Exact finite-field identity for `I_k`**: for `z₁ = quadZ₁ (cliqueTripleVec S p.c)`, the
Lagrange-multiplier block `p.L` vanishes identically at every finite field (`4 ≤ |S|`). -/
theorem sum_quartet_uncharged_starForm_eq (p : Mega9OuterParams) {S : Finset (Option K)}
    (hS : 4 ≤ S.card) :
    ∑ q : quartetIndex S, quartetWeight S q *
        mega9StarForm (uncharged p) (quartetVal q)
          (mega9Lift (quadZ₁ (cliqueTripleVec S p.c) q)) =
      p.a * (∑ q : quartetIndex S, quartetWeight S q *
        ((1 - p.c ^ 2 + 3 * p.c * (quartetVal q - p.c)) / 4)) +
      2 * ∑ r : Fin 3, p.x r *
        ((1 - p.c ^ 2) / 4 *
          (∑ q : quartetIndex S, quartetWeight S q * vertexPolyVec p.c (quartetVal q) r) +
         3 * p.c / 4 *
          (∑ q : quartetIndex S, quartetWeight S q *
            ((quartetVal q - p.c) * quadZ₁ (cliqueTripleVec S p.c) q r))) -
      interiorFeeTerm p S + interiorLamTerm p S := by
  have hlag : ∑ q : quartetIndex S, quartetWeight S q *
      (2 * ∑ i : Fin 3, ∑ j : Fin 4,
        (vertexPolyVec p.c (quartetVal q) i - quadZ₁ (cliqueTripleVec S p.c) q i) *
          p.L i j * mega9Lift (quadZ₁ (cliqueTripleVec S p.c) q) j) = 0 := by
    have hcomm :
        ∑ q : quartetIndex S, quartetWeight S q *
            (2 * ∑ i : Fin 3, ∑ j : Fin 4,
              (vertexPolyVec p.c (quartetVal q) i - quadZ₁ (cliqueTripleVec S p.c) q i) *
                p.L i j * mega9Lift (quadZ₁ (cliqueTripleVec S p.c) q) j) =
          2 * ∑ i : Fin 3, ∑ j : Fin 4, p.L i j *
            ∑ q : quartetIndex S, quartetWeight S q *
              (vertexPolyVec p.c (quartetVal q) i - quadZ₁ (cliqueTripleVec S p.c) q i) *
              mega9Lift (quadZ₁ (cliqueTripleVec S p.c) q) j := by
      simp_rw [mul_left_comm (quartetWeight S _) 2, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun q _ => ?_
      ring
    rw [hcomm]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_)
    rw [sum_quartet_lagrange_eq_zero hS p.c i j, mul_zero]
  have hpt : ∀ q : quartetIndex S,
      quartetWeight S q *
          mega9StarForm (uncharged p) (quartetVal q)
            (mega9Lift (quadZ₁ (cliqueTripleVec S p.c) q)) =
        quartetWeight S q * (p.a * ((1 - p.c ^ 2 + 3 * p.c * (quartetVal q - p.c)) / 4)) +
        quartetWeight S q * (2 * ∑ r : Fin 3, p.x r *
          ((1 - p.c ^ 2) / 4 * vertexPolyVec p.c (quartetVal q) r +
            3 * p.c / 4 * ((quartetVal q - p.c) * quadZ₁ (cliqueTripleVec S p.c) q r))) +
        quartetWeight S q * (2 * ∑ i : Fin 3, ∑ j : Fin 4,
          (vertexPolyVec p.c (quartetVal q) i - quadZ₁ (cliqueTripleVec S p.c) q i) *
            p.L i j * mega9Lift (quadZ₁ (cliqueTripleVec S p.c) q) j) -
        quartetWeight S q * (mega9Lift (quadZ₁ (cliqueTripleVec S p.c) q) ⬝ᵥ
          mega9Fee (uncharged p) (quartetVal q) *ᵥ mega9Lift (quadZ₁ (cliqueTripleVec S p.c) q)) +
        quartetWeight S q * (p.c * mega9F p (quartetVal q) *
          (mega9Lift (quadZ₁ (cliqueTripleVec S p.c) q) ⬝ᵥ
            mega9Border p.lam4 *ᵥ mega9Lift (quadZ₁ (cliqueTripleVec S p.c) q))) := fun q => by
    rw [mega9StarForm_uncharged_expand]
    ring
  rw [Finset.sum_congr rfl fun q _ => hpt q]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hlag, add_zero]
  have ha : ∑ q : quartetIndex S, quartetWeight S q *
        (p.a * ((1 - p.c ^ 2 + 3 * p.c * (quartetVal q - p.c)) / 4)) =
      p.a * ∑ q : quartetIndex S, quartetWeight S q *
        ((1 - p.c ^ 2 + 3 * p.c * (quartetVal q - p.c)) / 4) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  have hx : ∑ q : quartetIndex S, quartetWeight S q *
        (2 * ∑ r : Fin 3, p.x r *
          ((1 - p.c ^ 2) / 4 * vertexPolyVec p.c (quartetVal q) r +
            3 * p.c / 4 * ((quartetVal q - p.c) * quadZ₁ (cliqueTripleVec S p.c) q r))) =
      2 * ∑ r : Fin 3, p.x r *
        ((1 - p.c ^ 2) / 4 *
          (∑ q : quartetIndex S, quartetWeight S q * vertexPolyVec p.c (quartetVal q) r) +
         3 * p.c / 4 *
          (∑ q : quartetIndex S, quartetWeight S q *
            ((quartetVal q - p.c) * quadZ₁ (cliqueTripleVec S p.c) q r))) := by
    simp_rw [mul_left_comm (quartetWeight S _) 2, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp_rw [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [ha, hx]
  rfl

private lemma mega9KE_uncharged_expand (p : Mega9OuterParams) (s : ℝ) (w : Fin 5 → ℝ) :
    w ⬝ᵥ mega9KE (uncharged p) s *ᵥ w =
      -p.a * (w 0) ^ 2 -
      2 * ∑ r : Fin 3, p.x r * (w 0 * w r.castSucc.succ) +
      2 * p.delta * (mega9F p s * (w 0) ^ 2) +
      2 * (w 0 * ((∑ r : Fin 3,
          (s * p.exchange 0 r + mega9F p s * p.exchange 1 r) * w r.castSucc.succ) +
        (s * p.exchangeLast 0 + mega9F p s * p.exchangeLast 1) * w 4)) := by
  have hF : mega9F (uncharged p) s = mega9F p s := rfl
  have hc0 : (0 : Fin 3).castSucc.succ = (1 : Fin 5) := rfl
  have hc1 : (1 : Fin 3).castSucc.succ = (2 : Fin 5) := rfl
  have hc2 : (2 : Fin 3).castSucc.succ = (3 : Fin 5) := rfl
  unfold mega9KE
  rw [hF]
  simp only [mega9Border, uncharged, dotProduct, mulVec, Fin.sum_univ_five,
    Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons, hc0, hc1, hc2]
  norm_num
  ring

/-- **Exact finite-field identity for `E_k`** on `cliqueExtVec S p.c`. -/
theorem sum_extWeight_uncharged_KE_eq (p : Mega9OuterParams) (S : Finset (Option K)) :
    ∑ j : extIndex S, extWeight S j *
        (cliqueExtVec S p.c j ⬝ᵥ mega9KE (uncharged p) (extVal j) *ᵥ cliqueExtVec S p.c j) =
      -p.a * (∑ j : extIndex S, extWeight S j * (extW0 S j) ^ 2) -
      2 * ∑ r : Fin 3, p.x r *
        (∑ j : extIndex S, extWeight S j * (extW0 S j * cliqueExtWHi S p.c j r.castSucc)) +
      exteriorDeltaTerm p S + exteriorExchangeTerm p S := by
  have hpt : ∀ j : extIndex S,
      extWeight S j *
          (cliqueExtVec S p.c j ⬝ᵥ mega9KE (uncharged p) (extVal j) *ᵥ cliqueExtVec S p.c j) =
        extWeight S j * (-p.a * (cliqueExtVec S p.c j 0) ^ 2) -
        extWeight S j * (2 * ∑ r : Fin 3, p.x r *
          (cliqueExtVec S p.c j 0 * cliqueExtVec S p.c j r.castSucc.succ)) +
        extWeight S j * (2 * p.delta * (mega9F p (extVal j) * (cliqueExtVec S p.c j 0) ^ 2)) +
        extWeight S j * (2 * (cliqueExtVec S p.c j 0 *
          ((∑ r : Fin 3, (extVal j * p.exchange 0 r + mega9F p (extVal j) * p.exchange 1 r) *
              cliqueExtVec S p.c j r.castSucc.succ) +
            (extVal j * p.exchangeLast 0 + mega9F p (extVal j) * p.exchangeLast 1) *
              cliqueExtVec S p.c j 4))) := fun j => by
    rw [mega9KE_uncharged_expand]
    ring
  rw [Finset.sum_congr rfl fun j _ => hpt j]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ j : extIndex S, extWeight S j * (-p.a * (cliqueExtVec S p.c j 0) ^ 2) =
      -p.a * ∑ j : extIndex S, extWeight S j * (extW0 S j) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [cliqueExtVec_zero]; ring
  have h2 : ∑ j : extIndex S, extWeight S j *
        (2 * ∑ r : Fin 3, p.x r *
          (cliqueExtVec S p.c j 0 * cliqueExtVec S p.c j r.castSucc.succ)) =
      2 * ∑ r : Fin 3, p.x r *
        ∑ j : extIndex S, extWeight S j * (extW0 S j * cliqueExtWHi S p.c j r.castSucc) := by
    simp_rw [mul_left_comm (extWeight S _) 2, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cliqueExtVec_zero, cliqueExtVec_succ]
    ring
  have h3 : ∑ j : extIndex S, extWeight S j *
        (2 * p.delta * (mega9F p (extVal j) * (cliqueExtVec S p.c j 0) ^ 2)) =
      exteriorDeltaTerm p S := by
    unfold exteriorDeltaTerm
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [cliqueExtVec_zero]; ring
  have h4 : ∑ j : extIndex S, extWeight S j *
        (2 * (cliqueExtVec S p.c j 0 *
          ((∑ r : Fin 3, (extVal j * p.exchange 0 r + mega9F p (extVal j) * p.exchange 1 r) *
              cliqueExtVec S p.c j r.castSucc.succ) +
            (extVal j * p.exchangeLast 0 + mega9F p (extVal j) * p.exchangeLast 1) *
              cliqueExtVec S p.c j 4))) =
      exteriorExchangeTerm p S := by
    unfold exteriorExchangeTerm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h4eq : cliqueExtVec S p.c j 4 = cliqueExtWHi S p.c j 3 := rfl
    have hreq : ∀ r : Fin 3, cliqueExtVec S p.c j r.castSucc.succ =
        cliqueExtWHi S p.c j r.castSucc := fun _ => rfl
    simp_rw [cliqueExtVec_zero, h4eq, hreq]
    ring
  rw [h1, h2, h3, h4]

/-- **Unconditional asymptotic simplification of `I_k + E_k`**: along any strict trace bundle `tr`
with `p.c = a.q.c`, the Lagrange `p.L` term vanishes identically and all `p.a` and `p.x` terms
cancel to `0`, leaving only `reducedSourceBalance p (tr.seq.S k)`. -/
theorem uncharged_star_plus_ext_sub_reduced_tendsto_zero {a : Replay} {p : Mega9OuterParams}
    {H : ℝ} (tr : StrictConvergentPrimeCliqueTraces a H) (hpc : p.c = a.q.c) :
    Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      let S := tr.seq.S k
      let z₁ := quadZ₁ (cliqueTripleVec S p.c)
      let w := cliqueExtVec S p.c
      (∑ q : quartetIndex S, quartetWeight S q *
        mega9StarForm (uncharged p) (quartetVal q) (mega9Lift (z₁ q))) +
      (∑ j : extIndex S, extWeight S j *
        (w j ⬝ᵥ mega9KE (uncharged p) (extVal j) *ᵥ w j)) -
      reducedSourceBalance p S) atTop (𝓝 0) := by
  have ha := (ext_w0_sq_sub_interior_a_tendsto_zero tr).const_mul p.a
  have hx0 := (ext_w0_mul_wHi_sub_interior_tendsto_zero tr 0).const_mul (p.x 0)
  have hx1 := (ext_w0_mul_wHi_sub_interior_tendsto_zero tr 1).const_mul (p.x 1)
  have hx2 := (ext_w0_mul_wHi_sub_interior_tendsto_zero tr 2).const_mul (p.x 2)
  have hsum := ha.sub (((hx0.add hx1).add hx2).const_mul 2)
  simp only [mul_zero, add_zero, sub_self] at hsum
  refine hsum.congr fun k => ?_
  have : Fact (tr.seq.p k).Prime := tr.seq.prime k
  have h4 : 4 ≤ (tr.seq.S k).card := by have := tr.seq.card_ge_five k; omega
  dsimp only
  rw [sum_quartet_uncharged_starForm_eq p h4, sum_extWeight_uncharged_KE_eq p (tr.seq.S k),
    reducedSourceBalance]
  simp only [hpc, Fin.sum_univ_three]
  ring

/-- The reduced `sourceCost` right-hand side at step `k`, with `I_k + E_k` replaced by
`reducedSourceBalance p (tr.seq.S k)` and `W_k` replaced by `tr.m 57`. -/
def reducedSourceRHS {a : Replay} {H : ℝ} (p : Mega9OuterParams)
    (tr : StrictConvergentPrimeCliqueTraces a H) (res : Fin 64 → ℝ) (l : Fin 25 → ℝ) (k : ℕ) :
    ℝ :=
  have : Fact (tr.seq.p k).Prime := tr.seq.prime k
  let S := tr.seq.S k
  let z₁ := quadZ₁ (cliqueTripleVec S (a.q.c : ℝ))
  let z₂ := quadZ₂ (cliqueTripleVec S (a.q.c : ℝ))
  let m := chartMoments tr.toConvergent res
  value a.source m + dot a.long l - a.paths m -
    6 * p.theta * (p.c ^ 3 + 2 * p.c * m 1 + m 3) -
    2 * p.gamma * (2 * tr.m 57 - p.c * m 1 - m 3) -
    3 * p.zeta * (tr.m 57 - p.c * m 1 - m 3) -
    reducedSourceBalance p S -
    3 * (∑ q : quartetIndex S, quartetWeight S q * mega9Pair p (quartetVal q) (z₁ q) (z₂ q))

/-- **Unconditional asymptotic equivalence of `sourceCost` and `reducedSourceRHS`**: along any
strict trace bundle `tr` with `p.c = a.q.c` and any residual sequences `(res, l)`, the difference
between the raw `sourceCost` (with `I_k, P_k, E_k, W_k`) and `reducedSourceRHS` tends to `0`. -/
theorem sourceCost_sub_reduced_tendsto_zero {a : Replay} {p : Mega9OuterParams} {H : ℝ}
    (tr : StrictConvergentPrimeCliqueTraces a H) (hpc : p.c = a.q.c)
    (res : ℕ → Fin 64 → ℝ) (l : ℕ → Fin 25 → ℝ) :
    Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      let S := tr.seq.S k
      let c := (a.q.c : ℝ)
      let z₁ := quadZ₁ (cliqueTripleVec S c)
      let z₂ := quadZ₂ (cliqueTripleVec S c)
      let w := cliqueExtVec S c
      sourceCost a p (chartMoments tr.toConvergent (res k)) (l k)
        (∑ q : quartetIndex S, quartetWeight S q *
          mega9StarForm (uncharged p) (quartetVal q) (mega9Lift (z₁ q)))
        (∑ q : quartetIndex S, quartetWeight S q * mega9Pair p (quartetVal q) (z₁ q) (z₂ q))
        (∑ j : extIndex S, extWeight S j * (w j ⬝ᵥ mega9KE (uncharged p) (extVal j) *ᵥ w j))
        (∑ j : extIndex S, extWeight S j * (extVal j * (w j 0) ^ 2)) -
      reducedSourceRHS p tr (res k) (l k) k) atTop (𝓝 0) := by
  have hIE := uncharged_star_plus_ext_sub_reduced_tendsto_zero tr hpc
  have hW : Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      (∑ j : extIndex (tr.seq.S k), extWeight (tr.seq.S k) j *
        (extVal j * (extW0 (tr.seq.S k) j) ^ 2)) - tr.m 57) atTop (𝓝 0) := by
    simpa only [sub_self] using (extW_tendsto tr).sub_const (tr.m 57)
  have htot := (hW.const_mul (-(4 * p.gamma + 3 * p.zeta))).sub hIE
  simp only [mul_zero, sub_self] at htot
  refine htot.congr fun k => ?_
  have : Fact (tr.seq.p k).Prime := tr.seq.prime k
  dsimp only [sourceCost, reducedSourceRHS]
  simp only [cliqueExtVec_zero, hpc]
  ring

end UnchargedBalanceDecomposition

/-! ## Section 5: Single-scalar-inequality reduction of `Paley.main` (`0.59395`) -/

section SingleScalarReduction

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The total finite-field chart energy (interior mean + interior deviation + concrete 5-vector
exterior) on a clique `S`, with zero free chart vectors. -/
def totalChartEnergy (p : Mega9OuterParams) (S : Finset (Option K)) (c : ℝ) : ℝ :=
  let y := quadY (cliqueTripleVec S c)
  let d := quadD (cliqueTripleVec S c)
  let w := cliqueExtVec S c
  (∑ q : quartetIndex S, quartetWeight S q *
    mega9Energy p (quartetVal q) (mega9W p.c (quartetVal q) *ᵥ mega9Lift (y q))) +
  (∑ q : quartetIndex S, quartetWeight S q *
    mega9Energy p (quartetVal q) (mega9Wd p.c (quartetVal q) *ᵥ d q)) +
  (∑ j : extIndex S, extWeight S j *
    mega9Energy p (extVal j) (mega9WE *ᵥ w j))

/-- **Single-scalar-inequality source bound over a strict trace bundle `tr`.**
All chart vectors `(y, z₁, z₂, d, w)` are fixed canonically to `cliqueTripleVec` and
`cliqueExtVec`, and all `L²`, weak-limit, chart, `W₀`, `star`, and `pair` conditions are
discharged unconditionally.
Only optional second-root vectors `(ι, x, v)`, boxed residuals `(res, l)`, and the single
asymptotic scalar inequality `upper_asymp` remain. -/
structure SingleScalarSourceBound (a : Replay) (p : Mega9OuterParams) (H : ℝ)
    (tr : StrictConvergentPrimeCliqueTraces a H) where
  ι : ℕ → Type
  [finRoot : ∀ k, Fintype (ι k)]
  x : ∀ k, ι k → Fin 5 → ℝ
  v : ∀ k, ι k → Fin 5 → ℝ
  res : ℕ → Fin 64 → ℝ
  l : ℕ → Fin 25 → ℝ
  upper_asymp : ∀ ε > 0, ∀ᶠ k in atTop,
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    let S := tr.seq.S k
    let c := (a.q.c : ℝ)
    let z₁ := quadZ₁ (cliqueTripleVec S c)
    let z₂ := quadZ₂ (cliqueTripleVec S c)
    let w := cliqueExtVec S c
    totalChartEnergy p S c ≤
      sourceCost a p (chartMoments tr.toConvergent (res k)) (l k)
        (∑ q : quartetIndex S, quartetWeight S q *
          mega9StarForm (uncharged p) (quartetVal q) (mega9Lift (z₁ q)))
        (∑ q : quartetIndex S, quartetWeight S q *
          mega9Pair p (quartetVal q) (z₁ q) (z₂ q))
        (∑ j : extIndex S, extWeight S j *
          (w j ⬝ᵥ mega9KE (uncharged p) (extVal j) *ᵥ w j))
        (∑ j : extIndex S, extWeight S j * (extVal j * (w j 0) ^ 2)) +
      (∑ i : ι k, (2 * (x k i ⬝ᵥ mega9ZV p *ᵥ v k i) -
        (x k i ⬝ᵥ p.xi *ᵥ x k i + 3 * (v k i ⬝ᵥ p.rho *ᵥ v k i)))) + ε
  short : ∀ k, ∀ i ∈ residualFinset, a.source.val i ≠ 0 → |res k i| ≤ 4
  long : ∀ k, ∀ j : Fin 25, a.long j ≠ 0 → |l k j| ≤ 4

namespace SingleScalarSourceBound

attribute [instance] SingleScalarSourceBound.finRoot

variable {a : Replay} {p : Mega9OuterParams} {H : ℝ}
  {tr : StrictConvergentPrimeCliqueTraces a H}

/-- Minimal zero-residual, empty-root constructor: takes only the single raw asymptotic scalar
inequality `totalChartEnergy ≤ sourceCost + ε`. -/
def ofCoreMargin
    (upper_asymp : ∀ ε > 0, ∀ᶠ k in atTop,
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      let S := tr.seq.S k
      let c := (a.q.c : ℝ)
      let z₁ := quadZ₁ (cliqueTripleVec S c)
      let z₂ := quadZ₂ (cliqueTripleVec S c)
      let w := cliqueExtVec S c
      totalChartEnergy p S c ≤
        sourceCost a p (chartMoments tr.toConvergent 0) 0
          (∑ q : quartetIndex S, quartetWeight S q *
            mega9StarForm (uncharged p) (quartetVal q) (mega9Lift (z₁ q)))
          (∑ q : quartetIndex S, quartetWeight S q *
            mega9Pair p (quartetVal q) (z₁ q) (z₂ q))
          (∑ j : extIndex S, extWeight S j *
            (w j ⬝ᵥ mega9KE (uncharged p) (extVal j) *ᵥ w j))
          (∑ j : extIndex S, extWeight S j * (extVal j * (w j 0) ^ 2)) + ε) :
    SingleScalarSourceBound a p H tr where
  ι := fun _ => PEmpty
  x := fun _ => PEmpty.elim
  v := fun _ => PEmpty.elim
  res := fun _ => 0
  l := fun _ => 0
  upper_asymp := fun ε hε => by
    filter_upwards [upper_asymp ε hε] with k hk
    simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] using hk
  short := fun _ => zero_short_boxes
  long := fun _ => zero_long_boxes

/-- Reduced-balance constructor with optional second-root vectors and boxed residuals: uses
`reducedSourceRHS` (with `p.L`, `p.a`, `p.x`, and `W_k → tr.m 57` already discharged
unconditionally). -/
def ofReducedBalanceWithRoot (hpc : p.c = a.q.c)
    (ι : ℕ → Type) [∀ k, Fintype (ι k)]
    (x v : ∀ k, ι k → Fin 5 → ℝ)
    (res : ℕ → Fin 64 → ℝ) (l : ℕ → Fin 25 → ℝ)
    (short : ∀ k, ∀ i ∈ residualFinset, a.source.val i ≠ 0 → |res k i| ≤ 4)
    (long : ∀ k, ∀ j : Fin 25, a.long j ≠ 0 → |l k j| ≤ 4)
    (upper_reduced : ∀ ε > 0, ∀ᶠ k in atTop,
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      totalChartEnergy p (tr.seq.S k) (a.q.c : ℝ) ≤
        reducedSourceRHS p tr (res k) (l k) k +
        (∑ i : ι k, (2 * (x k i ⬝ᵥ mega9ZV p *ᵥ v k i) -
          (x k i ⬝ᵥ p.xi *ᵥ x k i + 3 * (v k i ⬝ᵥ p.rho *ᵥ v k i)))) + ε) :
    SingleScalarSourceBound a p H tr where
  ι := ι
  x := x
  v := v
  res := res
  l := l
  upper_asymp := fun ε hε => by
    have hdiff := sourceCost_sub_reduced_tendsto_zero tr hpc res l
    have hclose := (Metric.tendsto_atTop.mp hdiff) (ε / 2) (by linarith)
    filter_upwards [upper_reduced (ε / 2) (by linarith),
      Filter.eventually_atTop.mpr hclose] with k hk hd
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    rw [Real.dist_eq, sub_zero] at hd
    have hlo := (abs_lt.mp hd).1
    dsimp only at hk hlo ⊢
    linarith
  short := short
  long := long

/-- Minimal zero-residual, empty-root constructor using `reducedSourceRHS` (`p.L`, `p.a`, `p.x`, and
`W_k → tr.m 57` already discharged unconditionally). -/
def ofReducedBalance (hpc : p.c = a.q.c)
    (upper_reduced : ∀ ε > 0, ∀ᶠ k in atTop,
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      totalChartEnergy p (tr.seq.S k) (a.q.c : ℝ) ≤
        reducedSourceRHS p tr 0 0 k + ε) :
    SingleScalarSourceBound a p H tr :=
  ofReducedBalanceWithRoot hpc (fun _ => PEmpty) (fun _ => PEmpty.elim) (fun _ => PEmpty.elim)
    (fun _ => 0) (fun _ => 0) (fun _ => zero_short_boxes) (fun _ => zero_long_boxes)
    fun ε hε => by
      filter_upwards [upper_reduced ε hε] with k hk
      simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] using hk

/-- Upgrade `SingleScalarSourceBound` to `CliqueFiniteFieldChartData` using the concrete higher
exterior coordinates `cliqueExtWHi` and their unconditional `L²` bound `cliqueExtBEHi`. -/
def toCliqueFiniteFieldChartData (B : SingleScalarSourceBound a p H tr) :
    CliqueFiniteFieldChartData a p H tr where
  wHi := fun k =>
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    cliqueExtWHi (tr.seq.S k) (a.q.c : ℝ)
  BEHi := cliqueExtBEHi (a.q.c : ℝ)
  BEHi_nonneg := cliqueExtBEHi_nonneg (a.q.c : ℝ)
  wHi_l2_bound := fun k => by
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    exact sum_extWeight_cliqueExtWHi_sqNorm_le (tr.seq.mod_four k)
      (by have := tr.seq.card_ge_five k; omega) (a.q.c : ℝ)
  ι := B.ι
  finRoot := B.finRoot
  x := B.x
  v := B.v
  res := B.res
  l := B.l
  upper_asymp := B.upper_asymp
  short := B.short
  long := B.long

end SingleScalarSourceBound

/-- **Single-scalar-inequality input for `0.59395`.**
On each of the three intervals `low`, `mid`, `high`, every strict trace bundle carries a
`SingleScalarSourceBound` on the fixed canonical finite-field chart vectors `cliqueTripleVec` and
`cliqueExtVec`. -/
structure FinalSingleScalarSourceInput : Prop where
  low : ∀ {H : ℝ} (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.low H),
    H ∈ Set.Icc 0 (161 / 100000) →
    Nonempty (SingleScalarSourceBound FinalAssembly.low finalLow H tr)
  mid : ∀ {H : ℝ} (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.mid H),
    H ∈ Set.Icc (161 / 100000) (6 / 1000) →
    Nonempty (SingleScalarSourceBound FinalAssembly.mid finalMid H tr)
  high : ∀ {Hr : ℝ} (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.high Hr),
    6 / 1000 ≤ Hr →
    Nonempty (SingleScalarSourceBound FinalAssembly.high finalHigh Hr tr)

/-- `FinalSingleScalarSourceInput` implies `FinalCliqueChartDataInput`. -/
theorem FinalSingleScalarSourceInput.toCliqueChartDataInput
    (h : FinalSingleScalarSourceInput) : FinalCliqueChartDataInput where
  low tr hH := (h.low tr hH).map SingleScalarSourceBound.toCliqueFiniteFieldChartData
  mid tr hH := (h.mid tr hH).map SingleScalarSourceBound.toCliqueFiniteFieldChartData
  high tr hH := (h.high tr hH).map SingleScalarSourceBound.toCliqueFiniteFieldChartData

/-- `paleyCliqueConst < 0.59395` from `FinalSingleScalarSourceInput`. -/
theorem cliqueBound_c59395_of_singleScalarSourceInput (h : FinalSingleScalarSourceInput) :
    paleyCliqueConst < ((59395 / 100000 : ℝ) : EReal) :=
  cliqueBound_c59395_of_cliqueChartData h.toCliqueChartDataInput

/-- **The exact frozen statement of Theorem 1.1 (`Paley.main`)** from
`FinalSingleScalarSourceInput`. -/
theorem main_of_singleScalarSourceInput (h : FinalSingleScalarSourceInput) :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), P₀ ≤ p →
      let G := paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4)
      G.indepNum = G.cliqueNum ∧
        (G.cliqueNum : ℝ) ≤ (11879 : ℝ) / 20000 * Real.sqrt (p : ℝ) :=
  main_of_cliqueChartData h.toCliqueChartDataInput

/-- The seventeen coarser bounds of Table 1, Rows 6–22, from `FinalSingleScalarSourceInput`. -/
theorem table1_cascade_of_singleScalarSourceInput (h : FinalSingleScalarSourceInput) :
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
  table1_cascade_of_cliqueChartData h.toCliqueChartDataInput

/-- Row 12 (`5 / 8`) from `FinalSingleScalarSourceInput`. -/
theorem row12_of_singleScalarSourceInput (h : FinalSingleScalarSourceInput) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) :=
  row12_of_cliqueChartData h.toCliqueChartDataInput

end SingleScalarReduction

end Paley.Higher.FinalHigherExteriorCoordsConstruction

end
