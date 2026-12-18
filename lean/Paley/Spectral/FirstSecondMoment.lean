/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Paley.Basic.ConferenceMatrix
public import Paley.Frozen.Defs.PaleyCliqueConst
public import Paley.Frozen.Theorems.RichProjectivities
public import Paley.Spectral.OutlierBound
public import Paley.Spectral.ProjectiveChart

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Exterior Localization Mass and First & Second Moment Clique Bounds

Implements Part I moment bounds from the manuscript :
- `exterior_sum_sq` (`eq:outside`): `∑_{z ∉ S} (∑_{x ∈ S} C_{zx})² = n (q - (n - 1)²)`.
- `descFactorial_convex_sum_ge`: discrete convexity `(a)_j + (b)_j ≥ 2^(1-j) (a + b - 2j)^j`.
- `rayleigh_cliqueChartVec` and `tau_cliqueFrame_mul_X`: `τ(F X) = (n - 4) / √q`.
- `tau_cliqueFrame_mul_X_sq_ge` (`lem:mass` for `j = 3`).
- `paleyCliqueConst_le_sqrt3_div_2_of_rich_and_neck` (`thm:firstmoment`, `c_* ≤ √3/2`).
- `paleyCliqueConst_le_sqrt_2_div_3_of_rich_and_neck` (`thm:second`, `c_* ≤ √(2/3)`).
-/

open scoped Matrix MatrixGroups LinearAlgebra.Projectivization Pointwise
open Paley.Basic

public section

namespace Paley.Spectral

section MassLocalization

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Equation `(eq:outside)` : for a projective clique `S ⊆ Option K` of size `n`,
`∑_{z ∉ S} (∑_{x ∈ S} C_{zx})² = n (q - (n - 1)²)`. -/
theorem exterior_sum_sq (hq : Fintype.card K % 4 = 1) (S : Finset (Option K))
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1) :
    ∑ z ∈ Finset.univ \ S, (∑ x ∈ S, projConfR K z x) ^ 2 =
      (S.card : ℝ) * ((Fintype.card K : ℝ) - ((S.card : ℝ) - 1) ^ 2) := by
  have htot := projConfR_indicator_energy hq S
  have hpart : (∑ z : Option K, (∑ x ∈ S, projConfR K z x) ^ 2) =
      (∑ z ∈ S, (∑ x ∈ S, projConfR K z x) ^ 2) +
      (∑ z ∈ Finset.univ \ S, (∑ x ∈ S, projConfR K z x) ^ 2) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  have hint : ∀ z ∈ S, ∑ x ∈ S, projConfR K z x = (S.card : ℝ) - 1 := by
    intro z hz
    rw [← Finset.add_sum_erase S _ hz, projConfR_diag hq, zero_add]
    have h1 : ∀ x ∈ S.erase z, projConfR K z x = 1 := fun x hx =>
      hS z hz x (Finset.mem_of_mem_erase hx) (Ne.symm (Finset.ne_of_mem_erase hx))
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_erase_of_mem hz, Nat.cast_sub (Finset.one_le_card.mpr ⟨z, hz⟩), Nat.cast_one]
  have hSsum : ∑ z ∈ S, (∑ x ∈ S, projConfR K z x) ^ 2 =
      (S.card : ℝ) * ((S.card : ℝ) - 1) ^ 2 := by
    rw [Finset.sum_congr rfl fun z hz => by rw [hint z hz]]; simp
  linarith

/-- Discrete convexity lower bound for falling factorials (`lem:mass`):
for `a, b, j : ℕ` with `1 ≤ j` and `2 * j ≤ a + b`,
`2^(j - 1) * ((a)_j + (b)_j) ≥ (a + b - 2 j)^j`. -/
theorem descFactorial_convex_sum_ge (a b j : ℕ) (hj : 1 ≤ j) (hsum : 2 * j ≤ a + b) :
    (2 : ℝ) ^ (j - 1) * ((Nat.descFactorial a j + Nat.descFactorial b j : ℕ) : ℝ) ≥
      (((a + b : ℕ) : ℝ) - 2 * (j : ℝ)) ^ j := by
  have hsingle : ∀ m : ℕ, (max (0 : ℝ) ((m : ℝ) - (j : ℝ))) ^ j ≤ (Nat.descFactorial m j : ℝ) := by
    intro m
    by_cases hm : j ≤ m
    · have hjm : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      rw [max_eq_right (by linarith : (0 : ℝ) ≤ (m : ℝ) - (j : ℝ)),
        Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      suffices ∀ k : ℕ, k ≤ j →
          ((m : ℝ) - (j : ℝ)) ^ k ≤ ∏ i ∈ Finset.range k, ((m - i : ℕ) : ℝ) from this j le_rfl
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Finset.prod_range_succ]
        have hstep : (m : ℝ) - (j : ℝ) ≤ ((m - k : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega)]
          have : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : k ≤ j)
          linarith
        exact mul_le_mul (ih (by omega)) hstep (by linarith)
          (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
    · rw [max_eq_left (by
        have : (m : ℝ) ≤ (j : ℝ) := by exact_mod_cast le_of_not_ge hm
        linarith), zero_pow (by omega)]
      exact Nat.cast_nonneg _
  set u : ℝ := max 0 ((a : ℝ) - (j : ℝ))
  set v : ℝ := max 0 ((b : ℝ) - (j : ℝ))
  have hu : 0 ≤ u := le_max_left _ _
  have hv : 0 ≤ v := le_max_left _ _
  have huv_ge : ((a + b : ℕ) : ℝ) - 2 * (j : ℝ) ≤ u + v := by
    push_cast
    linarith [le_max_right (0 : ℝ) ((a : ℝ) - (j : ℝ)), le_max_right (0 : ℝ) ((b : ℝ) - (j : ℝ))]
  have hnn : 0 ≤ ((a + b : ℕ) : ℝ) - 2 * (j : ℝ) := by
    have : (2 * j : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast hsum
    linarith
  have hpow : ∀ m : ℕ, ((u + v) / 2) ^ m ≤ (u ^ m + v ^ m) / 2 := fun m => by
    induction m with
    | zero => norm_num
    | succ k ih =>
      have hrearr : 0 ≤ (u - v) * (u ^ k - v ^ k) := by
        rcases le_total u v with h | h
        · have hp : u ^ k ≤ v ^ k := pow_le_pow_left₀ hu h k
          nlinarith
        · have hp : v ^ k ≤ u ^ k := pow_le_pow_left₀ hv h k
          nlinarith
      have hstep : ((u + v) / 2) * ((u ^ k + v ^ k) / 2) ≤ (u ^ (k + 1) + v ^ (k + 1)) / 2 := by
        rw [pow_succ, pow_succ]; linarith
      calc ((u + v) / 2) ^ (k + 1)
          = ((u + v) / 2) * ((u + v) / 2) ^ k := pow_succ' _ k
        _ ≤ ((u + v) / 2) * ((u ^ k + v ^ k) / 2) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ (u ^ (k + 1) + v ^ (k + 1)) / 2 := hstep
  have hconv : ((u + v) / 2) ^ j ≤ (u ^ j + v ^ j) / 2 := hpow j
  have hjensen : (u + v) ^ j ≤ (2 : ℝ) ^ (j - 1) * (u ^ j + v ^ j) := by
    rw [div_pow] at hconv
    have h2 : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
    have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hmul := mul_le_mul_of_nonneg_left hconv hpos.le
    rw [mul_div_cancel₀ _ hpos.ne'] at hmul
    refine hmul.trans_eq ?_; rw [h2]; ring
  calc (((a + b : ℕ) : ℝ) - 2 * (j : ℝ)) ^ j
      ≤ (u + v) ^ j := pow_le_pow_left₀ hnn huv_ge j
    _ ≤ (2 : ℝ) ^ (j - 1) * (u ^ j + v ^ j) := hjensen
    _ ≤ (2 : ℝ) ^ (j - 1) * ((Nat.descFactorial a j : ℝ) + (Nat.descFactorial b j : ℝ)) := by
        gcongr
        · exact hsingle a
        · exact hsingle b
    _ = (2 : ℝ) ^ (j - 1) * ((Nat.descFactorial a j + Nat.descFactorial b j : ℕ) : ℝ) := by
        push_cast; rfl

/-- Existence of a point in `localSet K` whenever `S` is a projective clique of size `≥ 4`. -/
private lemma card_localSet_pos_of_clique (hq : Fintype.card K % 4 = 1) (S : Finset (Option K))
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1) (hn : 4 ≤ S.card) :
    0 < ((localSet K).card : ℝ) := by
  have hnon : (orderedTriples S).Nonempty := Finset.card_pos.mp (by
    rw [card_orderedTriples]; exact Nat.descFactorial_pos.mpr (by omega))
  rcases hnon with ⟨t, ht⟩
  have hmem := Finset.mem_filter.mp ht
  rcases Finset.mem_product.mp hmem.1 with ⟨ht0, h12⟩
  rcases Finset.mem_product.mp h12 with ⟨ht1, ht2⟩
  rcases hmem.2 with ⟨h01, h02, h12'⟩
  have hsub : ({t.1, t.2.1, t.2.2} : Finset (Option K)) ⊆ S := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : (S \ {t.1, t.2.1, t.2.2}).card = S.card - 3 := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12']), Finset.card_singleton]
  rcases Finset.card_pos.mp (by omega : 0 < (S \ {t.1, t.2.1, t.2.2}).card) with ⟨u, hu⟩
  rw [Finset.mem_sdiff] at hu
  have hne : u ≠ t.1 ∧ u ≠ t.2.1 ∧ u ≠ t.2.2 := by
    simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using hu.2
  have hsp := tripleChart_spec h01 h02 h12'
  rcases projConfR_maps_to_localSet hq hsp.1 hsp.2.1 hsp.2.2
      (hS t.1 ht0 t.2.1 ht1 h01) (hS t.1 ht0 t.2.2 ht2 h02) (hS t.2.1 ht1 t.2.2 ht2 h12')
      (hS t.1 ht0 u hu.1 hne.1.symm) (hS t.2.1 ht1 u hu.1 hne.2.1.symm)
      (hS t.2.2 ht2 u hu.1 hne.2.2.symm) with ⟨x, hxD, _⟩
  exact_mod_cast Finset.card_pos.mpr ⟨x, hxD⟩

/-- Rayleigh quotient of `X` on each normalized chart indicator `v_t` is `(n - 4) / √q`
. -/
theorem rayleigh_cliqueChartVec (hq : Fintype.card K % 4 = 1) (S : Finset (Option K))
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1)
    (hn : 4 ≤ S.card) (t : Option K × Option K × Option K) (ht : t ∈ orderedTriples S) :
    dotProduct (cliqueChartVec S t) (localX K *ᵥ cliqueChartVec S t) =
      ((S.card : ℝ) - 4) / Real.sqrt (Fintype.card K : ℝ) := by
  classical
  have hmem := Finset.mem_filter.mp ht
  rcases Finset.mem_product.mp hmem.1 with ⟨ht0, h12⟩
  rcases Finset.mem_product.mp h12 with ⟨ht1, ht2⟩
  rcases hmem.2 with ⟨h01, h02, h12'⟩
  set g := tripleChart h01 h02 h12'
  have hsp := tripleChart_spec h01 h02 h12'
  let S' : Finset (Option K) := S \ {t.1, t.2.1, t.2.2}
  have hS'_card : S'.card = S.card - 3 := by
    have hsub : ({t.1, t.2.1, t.2.2} : Finset (Option K)) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    rw [Finset.card_sdiff_of_subset hsub,
      Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12']), Finset.card_singleton]
  have hS'_maps : ∀ u ∈ S', ∃ x : localSet K, pgl2Act g u = some x.val := fun u hu => by
    have huS := (Finset.mem_sdiff.mp hu).1
    have hne : u ≠ t.1 ∧ u ≠ t.2.1 ∧ u ≠ t.2.2 := by
      simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using (Finset.mem_sdiff.mp hu).2
    rcases projConfR_maps_to_localSet hq hsp.1 hsp.2.1 hsp.2.2
        (hS t.1 ht0 t.2.1 ht1 h01) (hS t.1 ht0 t.2.2 ht2 h02) (hS t.2.1 ht1 t.2.2 ht2 h12')
        (hS t.1 ht0 u huS hne.1.symm) (hS t.2.1 ht1 u huS hne.2.1.symm)
        (hS t.2.2 ht2 u huS hne.2.2.symm) with ⟨x, hxD, hgx⟩
    exact ⟨⟨x, hxD⟩, hgx⟩
  have hC_clique : ∀ u ∈ S', ∀ v ∈ S', u ≠ v →
      projConfR K (pgl2Act g u) (pgl2Act g v) = 1 := fun u hu v hv huv => by
    have huS := (Finset.mem_sdiff.mp hu).1; have hvS := (Finset.mem_sdiff.mp hv).1
    have hun : u ≠ t.1 ∧ u ≠ t.2.1 ∧ u ≠ t.2.2 := by
      simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using (Finset.mem_sdiff.mp hu).2
    have hvn : v ≠ t.1 ∧ v ≠ t.2.1 ∧ v ≠ t.2.2 := by
      simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using (Finset.mem_sdiff.mp hv).2
    have hsw := projConfR_chart_switching hq hsp.1 hsp.2.1 hsp.2.2
      (hS t.1 ht0 t.2.1 ht1 h01) (hS t.1 ht0 t.2.2 ht2 h02) (hS t.2.1 ht1 t.2.2 ht2 h12')
      hun.1 hvn.1
    rw [hsw, hS t.1 ht0 u huS hun.1.symm, hS t.1 ht0 v hvS hvn.1.symm, hS u huS v hvS huv]; ring
  have hvec_supp : ∀ x : localSet K,
      cliqueChartVec S t x =
        if pgl2Act g⁻¹ (some x.val) ∈ S' then 1 / Real.sqrt ((S.card - 3 : ℕ) : ℝ) else 0 := by
    intro x
    unfold cliqueChartVec
    rw [dite_eq_left ht, one_div]
  simp only [dotProduct, Matrix.mulVec, localX, Matrix.of_apply, projU, Matrix.smul_apply,
    smul_eq_mul, hvec_supp]
  set c := 1 / Real.sqrt ((S.card - 3 : ℕ) : ℝ)
  have hc_sq : c * c = 1 / ((S.card - 3 : ℕ) : ℝ) := by
    simp only [c, one_div_mul_one_div, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hsum_eq :
      ∑ x : localSet K, (if pgl2Act g⁻¹ (some x.val) ∈ S' then c else 0) *
        ∑ y : localSet K,
          1 / Real.sqrt (Fintype.card K : ℝ) * projConfR K (some x.val) (some y.val) *
            (if pgl2Act g⁻¹ (some y.val) ∈ S' then c else 0) =
      (1 / Real.sqrt (Fintype.card K : ℝ)) * (c * c) *
        ∑ u ∈ S', ∑ v ∈ S', projConfR K (pgl2Act g u) (pgl2Act g v) := by
    let img : Finset (localSet K) := Finset.univ.filter fun x => pgl2Act g⁻¹ (some x.val) ∈ S'
    have hinner : ∀ x : localSet K,
        ∑ y : localSet K,
          1 / Real.sqrt (Fintype.card K : ℝ) * projConfR K (some x.val) (some y.val) *
            (if pgl2Act g⁻¹ (some y.val) ∈ S' then c else 0) =
        (1 / Real.sqrt (Fintype.card K : ℝ)) * c *
          ∑ v ∈ S', projConfR K (some x.val) (pgl2Act g v) := fun x => by
      have hif : ∀ y : localSet K,
          1 / Real.sqrt (Fintype.card K : ℝ) * projConfR K (some x.val) (some y.val) *
            (if pgl2Act g⁻¹ (some y.val) ∈ S' then c else 0) =
          if pgl2Act g⁻¹ (some y.val) ∈ S' then
            1 / Real.sqrt (Fintype.card K : ℝ) * projConfR K (some x.val) (some y.val) * c
          else 0 := fun y => by split_ifs <;> ring
      simp_rw [hif]
      rw [← Finset.sum_filter (p := fun y : localSet K => pgl2Act g⁻¹ (some y.val) ∈ S'),
        Finset.mul_sum]
      refine Finset.sum_bij (fun y _ => pgl2Act g⁻¹ (some y.val))
        (fun y hy => (Finset.mem_filter.mp hy).2)
        (fun y₁ _ y₂ _ h => Subtype.ext (Option.some_injective _ ((pgl2Act_bijective g⁻¹).1 h)))
        (fun v hv => by
          rcases hS'_maps v hv with ⟨y, hy⟩
          exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, by
              simp [← hy, ← pgl2Act_mul, pgl2Act_one, hv]⟩,
            by simp [← hy, ← pgl2Act_mul, pgl2Act_one]⟩)
        (fun y _ => by
          rw [show pgl2Act g (pgl2Act g⁻¹ (some y.val)) = some y.val by
            simp [← pgl2Act_mul, pgl2Act_one]]; ring)
    simp only [hinner]
    have houter :
        ∑ x : localSet K, (if pgl2Act g⁻¹ (some x.val) ∈ S' then c else 0) *
          (1 / Real.sqrt (Fintype.card K : ℝ) * c *
            ∑ v ∈ S', projConfR K (some x.val) (pgl2Act g v)) =
        ∑ x ∈ img, c * (1 / Real.sqrt (Fintype.card K : ℝ) * c *
          ∑ v ∈ S', projConfR K (some x.val) (pgl2Act g v)) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    rw [houter, Finset.mul_sum]
    refine Finset.sum_bij (fun x _ => pgl2Act g⁻¹ (some x.val))
      (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun x₁ _ x₂ _ h => Subtype.ext (Option.some_injective _ ((pgl2Act_bijective g⁻¹).1 h)))
      (fun u hu => by
        rcases hS'_maps u hu with ⟨x, hx⟩
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, by
            simp [← hx, ← pgl2Act_mul, pgl2Act_one, hu]⟩,
          by simp [← hx, ← pgl2Act_mul, pgl2Act_one]⟩)
      (fun x _ => by
        rw [show pgl2Act g (pgl2Act g⁻¹ (some x.val)) = some x.val by
          simp [← pgl2Act_mul, pgl2Act_one]]; ring)
  rw [hsum_eq, hc_sq]
  have hpairs : ∑ u ∈ S', ∑ v ∈ S', projConfR K (pgl2Act g u) (pgl2Act g v) =
      ((S.card - 3 : ℕ) : ℝ) * ((S.card : ℝ) - 4) := by
    have hrow : ∀ u ∈ S', ∑ v ∈ S', projConfR K (pgl2Act g u) (pgl2Act g v) =
        ((S.card : ℝ) - 4) := fun u hu => by
      rw [← Finset.add_sum_erase S' _ hu, projConfR_diag hq, zero_add]
      rw [Finset.sum_congr rfl fun v hv =>
        hC_clique u hu v (Finset.mem_of_mem_erase hv) (Ne.symm (Finset.ne_of_mem_erase hv))]
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hu, hS'_card,
        Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, hS'_card]
  rw [hpairs]
  have hne : ((S.card - 3 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : S.card - 3 ≠ 0)
  field_simp [hne]

/-- First moment of the clique frame: `τ(F X) = (n - 4) / √q`. -/
theorem tau_cliqueFrame_mul_X (hq : Fintype.card K % 4 = 1) (S : Finset (Option K))
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1) (hn : 4 ≤ S.card) :
    Matrix.trace (cliqueFrame S * localX K) / ((localSet K).card : ℝ) =
      ((S.card : ℝ) - 4) / Real.sqrt (Fintype.card K : ℝ) := by
  have hD_pos : 0 < ((localSet K).card : ℝ) := card_localSet_pos_of_clique hq S hS hn
  have hT_pos : (0 : ℝ) < ((orderedTriples S).card : ℝ) := by
    rw [card_orderedTriples]
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
  have htr : Matrix.trace (cliqueFrame S * localX K) =
      (((localSet K).card : ℝ) / ((orderedTriples S).card : ℝ)) *
        ∑ t ∈ orderedTriples S,
          dotProduct (cliqueChartVec S t) (localX K *ᵥ cliqueChartVec S t) := by
    have hF : cliqueFrame S = (((localSet K).card : ℝ) / ((orderedTriples S).card : ℝ)) •
        ∑ t ∈ orderedTriples S, Matrix.vecMulVec (cliqueChartVec S t) (cliqueChartVec S t) := by
      ext x y
      simp [cliqueFrame, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
    rw [hF]
    simp only [Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [(localX_isSymm hq).apply i k]; ring
  rw [htr, Finset.sum_congr rfl fun t ht => rayleigh_cliqueChartVec hq S hS hn t ht,
    Finset.sum_const, nsmul_eq_mul]
  field_simp [hD_pos.ne', hT_pos.ne']

/-- Exact survival criterion for an exterior vertex `z ∉ S` in the chart of a clique triple `t`. -/
private lemma exterior_maps_to_localSet_iff (hq : Fintype.card K % 4 = 1) (S : Finset (Option K))
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1)
    {t : Option K × Option K × Option K} (ht : t ∈ orderedTriples S) {z : Option K}
    (hz : z ∉ S) :
    have hm := Finset.mem_filter.mp ht
    let g := tripleChart hm.2.1 hm.2.2.1 hm.2.2.2
    (∃ x : localSet K, pgl2Act g z = some x.val) ↔
      projConfR K z t.1 = projConfR K z t.2.1 ∧
      projConfR K z t.1 = projConfR K z t.2.2 := by
  have hmem := Finset.mem_filter.mp ht
  rcases Finset.mem_product.mp hmem.1 with ⟨ht0, h12⟩
  rcases Finset.mem_product.mp h12 with ⟨ht1, ht2⟩
  rcases hmem.2 with ⟨h01, h02, h12'⟩
  dsimp only
  set g := tripleChart h01 h02 h12'
  have hsp := tripleChart_spec h01 h02 h12'
  have hz0 : z ≠ t.1 := fun h => hz (h ▸ ht0)
  have hz1 : z ≠ t.2.1 := fun h => hz (h ▸ ht1)
  have hz2 : z ≠ t.2.2 := fun h => hz (h ▸ ht2)
  have hgz_fin : ∃ x : K, pgl2Act g z = some x ∧ x ≠ 0 ∧ x ≠ 1 := by
    cases hgz : pgl2Act g z with
    | none => exact absurd ((pgl2Act_bijective g).1 (hgz.trans hsp.1.symm)) hz0
    | some x =>
      refine ⟨x, rfl, ?_, ?_⟩
      · intro hx0; subst hx0
        exact hz1 ((pgl2Act_bijective g).1 (hgz.trans hsp.2.1.symm))
      · intro hx1; subst hx1
        exact hz2 ((pgl2Act_bijective g).1 (hgz.trans hsp.2.2.symm))
  rcases hgz_fin with ⟨x, hgx, hx0, hx1⟩
  have hχx : (quadraticChar K x : ℝ) = projConfR K z t.1 * projConfR K z t.2.1 := by
    have hsw := projConfR_chart_switching hq hsp.1 hsp.2.1 hsp.2.2
      (hS t.1 ht0 t.2.1 ht1 h01) (hS t.1 ht0 t.2.2 ht2 h02) (hS t.2.1 ht1 t.2.2 ht2 h12')
      h01.symm hz0
    rw [hsp.2.1, hgx, hS t.1 ht0 t.2.1 ht1 h01, one_mul, projConfR_some_some hq 0 x,
      quadraticChar_sub_comm hq 0 x, sub_zero, projConfR_symm hq t.1 z,
      projConfR_symm hq t.2.1 z] at hsw
    exact hsw
  have hχx1 : (quadraticChar K (x - 1) : ℝ) = projConfR K z t.1 * projConfR K z t.2.2 := by
    have hsw := projConfR_chart_switching hq hsp.1 hsp.2.1 hsp.2.2
      (hS t.1 ht0 t.2.1 ht1 h01) (hS t.1 ht0 t.2.2 ht2 h02) (hS t.2.1 ht1 t.2.2 ht2 h12')
      h02.symm hz0
    rw [hsp.2.2, hgx, hS t.1 ht0 t.2.2 ht2 h02, one_mul, projConfR_some_some hq 1 x,
      quadraticChar_sub_comm hq 1 x, projConfR_symm hq t.1 z,
      projConfR_symm hq t.2.2 z] at hsw
    exact hsw
  have hCz0_sq : projConfR K z t.1 ^ 2 = 1 := projConfR_sq_eq_one_of_ne hq hz0
  constructor
  · rintro ⟨⟨x', hx'D⟩, hgx'⟩
    have hxx' : x = x' := Option.some_injective _ (hgx.symm.trans hgx')
    subst hxx'
    have hxD : quadraticChar K x = 1 ∧ quadraticChar K (x - 1) = 1 :=
      (Finset.mem_filter.mp hx'D).2
    have ha : projConfR K z t.1 * projConfR K z t.2.1 = 1 := by rw [← hχx, hxD.1]; simp
    have hb : projConfR K z t.1 * projConfR K z t.2.2 = 1 := by rw [← hχx1, hxD.2]; simp
    rcases sq_eq_one_iff.mp hCz0_sq with h1 | h1 <;> exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨he1, he2⟩
    have hxD : x ∈ localSet K := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_, ?_⟩
      · exact_mod_cast (by rw [hχx, ← he1, ← sq, hCz0_sq] : (quadraticChar K x : ℝ) = 1)
      · exact_mod_cast (by rw [hχx1, ← he2, ← sq, hCz0_sq] : (quadraticChar K (x - 1) : ℝ) = 1)
    exact ⟨⟨x, hxD⟩, hgx⟩

/-- Exact squared norm `‖X v_t‖²` for a single clique triple `t ∈ orderedTriples S`. -/
private lemma norm_sq_localX_cliqueChartVec (hq : Fintype.card K % 4 = 1) (S : Finset (Option K))
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1) (hn : 4 ≤ S.card)
    {t : Option K × Option K × Option K} (ht : t ∈ orderedTriples S) :
    let gVal : Option K → ℝ := fun z => ∑ x ∈ S, projConfR K z x
    dotProduct (localX K *ᵥ cliqueChartVec S t) (localX K *ᵥ cliqueChartVec S t) =
      ((S.card : ℝ) - 4) ^ 2 / (Fintype.card K : ℝ) +
        (1 / ((Fintype.card K : ℝ) * ((S.card : ℝ) - 3))) *
          ∑ z ∈ Finset.univ \ S,
            if projConfR K z t.1 = projConfR K z t.2.1 ∧
                projConfR K z t.1 = projConfR K z t.2.2 then
              (projConfR K z t.1 * gVal z - 3) ^ 2
            else 0 := by
  classical
  intro gVal
  set n : ℕ := S.card; set q : ℕ := Fintype.card K
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  have hmem := Finset.mem_filter.mp ht
  rcases Finset.mem_product.mp hmem.1 with ⟨ht0, h12⟩
  rcases Finset.mem_product.mp h12 with ⟨ht1, ht2⟩
  rcases hmem.2 with ⟨h01, h02, h12'⟩
  set g := tripleChart h01 h02 h12'
  have hsp := tripleChart_spec h01 h02 h12'
  let S' : Finset (Option K) := S \ {t.1, t.2.1, t.2.2}
  have hS'_card : S'.card = n - 3 := by
    have hsub : ({t.1, t.2.1, t.2.2} : Finset (Option K)) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12']), Finset.card_singleton]
  have hS'_maps : ∀ u ∈ S', ∃ x : localSet K, pgl2Act g u = some x.val := fun u hu => by
    have huS := (Finset.mem_sdiff.mp hu).1
    have hne : u ≠ t.1 ∧ u ≠ t.2.1 ∧ u ≠ t.2.2 := by
      simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using (Finset.mem_sdiff.mp hu).2
    rcases projConfR_maps_to_localSet hq hsp.1 hsp.2.1 hsp.2.2
        (hS t.1 ht0 t.2.1 ht1 h01) (hS t.1 ht0 t.2.2 ht2 h02) (hS t.2.1 ht1 t.2.2 ht2 h12')
        (hS t.1 ht0 u huS hne.1.symm) (hS t.2.1 ht1 u huS hne.2.1.symm)
        (hS t.2.2 ht2 u huS hne.2.2.symm) with ⟨x, hxD, hgx⟩
    exact ⟨⟨x, hxD⟩, hgx⟩
  have hnot_marks : ∀ x : localSet K,
      pgl2Act g⁻¹ (some x.val) ≠ t.1 ∧ pgl2Act g⁻¹ (some x.val) ≠ t.2.1 ∧
        pgl2Act g⁻¹ (some x.val) ≠ t.2.2 := fun x => by
    have hgz : pgl2Act g (pgl2Act g⁻¹ (some x.val)) = some x.val := by
      simp [← pgl2Act_mul, pgl2Act_one]
    refine ⟨?_, ?_, ?_⟩
    · intro h; rw [h, hsp.1] at hgz
      exact Option.some_ne_none _ hgz.symm
    · intro h; rw [h, hsp.2.1] at hgz
      have hx0 : (0 : K) ∉ localSet K := by simp [localSet]
      exact hx0 (Option.some_injective _ hgz ▸ x.property)
    · intro h; rw [h, hsp.2.2] at hgz
      have hx1 : (1 : K) ∉ localSet K := by simp [localSet]
      exact hx1 (Option.some_injective _ hgz ▸ x.property)
  have hXv : ∀ x : localSet K,
      (localX K *ᵥ cliqueChartVec S t) x =
        (1 / Real.sqrt ((q : ℝ) * ((n - 3 : ℕ) : ℝ))) *
          (projConfR K (pgl2Act g⁻¹ (some x.val)) t.1 *
            ∑ v ∈ S', projConfR K (pgl2Act g⁻¹ (some x.val)) v) := by
    intro x
    set z := pgl2Act g⁻¹ (some x.val)
    have hgz : pgl2Act g z = some x.val := by simp [z, ← pgl2Act_mul, pgl2Act_one]
    have hz_ne := hnot_marks x
    have hvec_supp : ∀ y : localSet K,
        cliqueChartVec S t y =
          if pgl2Act g⁻¹ (some y.val) ∈ S' then 1 / Real.sqrt ((n - 3 : ℕ) : ℝ) else 0 := by
      intro y; unfold cliqueChartVec; rw [dite_eq_left ht, one_div]
    simp only [Matrix.mulVec, dotProduct, localX, Matrix.of_apply, projU, Matrix.smul_apply,
      smul_eq_mul, hvec_supp]
    have hfilter : ∑ y : localSet K,
        1 / Real.sqrt (q : ℝ) * projConfR K (some x.val) (some y.val) *
          (if pgl2Act g⁻¹ (some y.val) ∈ S' then 1 / Real.sqrt ((n - 3 : ℕ) : ℝ) else 0) =
        (1 / Real.sqrt ((q : ℝ) * ((n - 3 : ℕ) : ℝ))) *
          ∑ v ∈ S', projConfR K (pgl2Act g z) (pgl2Act g v) := by
      have hif : ∀ y : localSet K,
          1 / Real.sqrt (q : ℝ) * projConfR K (some x.val) (some y.val) *
            (if pgl2Act g⁻¹ (some y.val) ∈ S' then 1 / Real.sqrt ((n - 3 : ℕ) : ℝ) else 0) =
          if pgl2Act g⁻¹ (some y.val) ∈ S' then
            1 / Real.sqrt (q : ℝ) * projConfR K (some x.val) (some y.val) *
              (1 / Real.sqrt ((n - 3 : ℕ) : ℝ))
          else 0 := fun y => by split_ifs <;> ring
      simp_rw [hif]
      rw [Real.sqrt_mul hq_pos.le, ← one_div_mul_one_div, Finset.mul_sum,
        ← Finset.sum_filter (p := fun y : localSet K => pgl2Act g⁻¹ (some y.val) ∈ S')]
      refine Finset.sum_bij (fun y _ => pgl2Act g⁻¹ (some y.val))
        (fun y hy => (Finset.mem_filter.mp hy).2)
        (fun y₁ _ y₂ _ h => Subtype.ext (Option.some_injective _ ((pgl2Act_bijective g⁻¹).1 h)))
        (fun v hv => by
          rcases hS'_maps v hv with ⟨y, hy⟩
          exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, by
              simp [← hy, ← pgl2Act_mul, pgl2Act_one, hv]⟩,
            by simp [← hy, ← pgl2Act_mul, pgl2Act_one]⟩)
        (fun y _ => by
          rw [hgz, show pgl2Act g (pgl2Act g⁻¹ (some y.val)) = some y.val by
            simp [← pgl2Act_mul, pgl2Act_one]]
          ring)
    rw [hfilter]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvS := (Finset.mem_sdiff.mp hv).1
    have hvn : v ≠ t.1 ∧ v ≠ t.2.1 ∧ v ≠ t.2.2 := by
      simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using (Finset.mem_sdiff.mp hv).2
    have hsw := projConfR_chart_switching hq hsp.1 hsp.2.1 hsp.2.2
      (hS t.1 ht0 t.2.1 ht1 h01) (hS t.1 ht0 t.2.2 ht2 h02) (hS t.2.1 ht1 t.2.2 ht2 h12')
      hz_ne.1 hvn.1
    rw [hsw, hS t.1 ht0 v hvS hvn.1.symm, projConfR_symm hq z t.1]; ring
  let imgS : Finset (localSet K) := Finset.univ.filter fun x => pgl2Act g⁻¹ (some x.val) ∈ S
  have hsplit : dotProduct (localX K *ᵥ cliqueChartVec S t) (localX K *ᵥ cliqueChartVec S t) =
      (∑ x ∈ imgS, ((localX K *ᵥ cliqueChartVec S t) x) ^ 2) +
      (∑ x ∈ Finset.univ \ imgS, ((localX K *ᵥ cliqueChartVec S t) x) ^ 2) := by
    simp only [dotProduct, ← sq]
    rw [← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  rw [hsplit]
  congr 1
  · have hterm_int : ∀ x ∈ imgS, ((localX K *ᵥ cliqueChartVec S t) x) ^ 2 =
        ((n : ℝ) - 4) ^ 2 / ((q : ℝ) * ((n - 3 : ℕ) : ℝ)) := fun x hx => by
      rw [hXv x, mul_pow, one_div_pow, Real.sq_sqrt (by positivity)]
      set z := pgl2Act g⁻¹ (some x.val)
      have hzS : z ∈ S := (Finset.mem_filter.mp hx).2
      have hz_ne : z ≠ t.1 ∧ z ≠ t.2.1 ∧ z ≠ t.2.2 := hnot_marks x
      have hzS' : z ∈ S' := Finset.mem_sdiff.mpr ⟨hzS, by simp [hz_ne]⟩
      have hCt : projConfR K z t.1 = 1 := hS z hzS t.1 ht0 hz_ne.1
      have hsumS' : ∑ v ∈ S', projConfR K z v = (n : ℝ) - 4 := by
        rw [← Finset.add_sum_erase S' _ hzS', projConfR_diag hq, zero_add]
        rw [Finset.sum_congr rfl fun v hv =>
          hS z hzS v (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hv)).1
            (Ne.symm (Finset.ne_of_mem_erase hv))]
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hzS', hS'_card,
          Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast; ring
      rw [hCt, one_mul, hsumS']; ring
    rw [Finset.sum_congr rfl hterm_int, Finset.sum_const, nsmul_eq_mul]
    have himg_card : imgS.card = n - 3 := by
      rw [← hS'_card]
      refine Finset.card_bij (fun x _ => pgl2Act g⁻¹ (some x.val))
        (fun x hx => Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hx).2, by simp [hnot_marks x]⟩)
        (fun x₁ _ x₂ _ h => Subtype.ext (Option.some_injective _ ((pgl2Act_bijective g⁻¹).1 h)))
        (fun u hu => by
          rcases hS'_maps u hu with ⟨x, hx⟩
          exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, by
            simpa [← hx, ← pgl2Act_mul, pgl2Act_one] using (Finset.mem_sdiff.mp hu).1⟩,
            by simp [← hx, ← pgl2Act_mul, pgl2Act_one]⟩)
    rw [himg_card]
    have hne : ((n - 3 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - 3 ≠ 0)
    field_simp [hne]
  · rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_bij (fun x _ => pgl2Act g⁻¹ (some x.val)) ?_
      (fun x₁ _ x₂ _ h => Subtype.ext (Option.some_injective _ ((pgl2Act_bijective g⁻¹).1 h)))
      ?_ ?_
    · intro x hx
      have hnot : pgl2Act g⁻¹ (some x.val) ∉ S := by simpa [imgS, Finset.mem_sdiff] using hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩,
        (exterior_maps_to_localSet_iff hq S hS ht hnot).mp ⟨x, by
          simp [g, ← pgl2Act_mul, pgl2Act_one]⟩⟩
    · intro z hz
      have hzS := (Finset.mem_filter.mp hz).1
      rcases (exterior_maps_to_localSet_iff hq S hS ht (Finset.mem_sdiff.mp hzS).2).mpr
        (Finset.mem_filter.mp hz).2 with ⟨x, hgx⟩
      refine ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩, by
        simp [← hgx, g, ← pgl2Act_mul, pgl2Act_one]⟩
      simp only [imgS, Finset.mem_filter, Finset.mem_univ, true_and, ← hgx, g, ← pgl2Act_mul,
        inv_mul_cancel, pgl2Act_one]
      exact (Finset.mem_sdiff.mp hzS).2
    · intro x hx
      set z := pgl2Act g⁻¹ (some x.val)
      have hnot : z ∉ S := by simpa [imgS, Finset.mem_sdiff] using hx
      have heq := (exterior_maps_to_localSet_iff hq S hS ht hnot).mp ⟨x, by
        simp [z, g, ← pgl2Act_mul, pgl2Act_one]⟩
      have hS_split : ∑ v ∈ S, projConfR K z v =
          (∑ v ∈ S', projConfR K z v) +
            (projConfR K z t.1 + projConfR K z t.2.1 + projConfR K z t.2.2) := by
        have hsub : ({t.1, t.2.1, t.2.2} : Finset (Option K)) ⊆ S := by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl <;> assumption
        rw [← Finset.sum_sdiff hsub]
        congr 1
        rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12']),
          Finset.sum_singleton, ← add_assoc]
      have hsq1 : projConfR K z t.1 ^ 2 = 1 :=
        projConfR_sq_eq_one_of_ne hq (fun h => hnot (h ▸ ht0))
      have hval : projConfR K z t.1 * ∑ v ∈ S', projConfR K z v =
          projConfR K z t.1 * gVal z - 3 := by
        have : ∑ v ∈ S', projConfR K z v = gVal z - 3 * projConfR K z t.1 := by
          dsimp only [gVal]; linarith [hS_split, heq.1, heq.2]
        rw [this]; nlinarith [hsq1]
      rw [hXv x, hval, mul_pow, one_div_pow, Real.sq_sqrt (by positivity),
        Nat.cast_sub (by omega), Nat.cast_ofNat]

/-- Per-exterior-vertex lower bound after summing over all ordered clique triples `t`. -/
private lemma exterior_triple_sum_ge (hq : Fintype.card K % 4 = 1) (S : Finset (Option K))
    (hn : 7 ≤ S.card) {z : Option K} (hzS : z ∉ S) :
    let gVal : ℝ := ∑ x ∈ S, projConfR K z x
    ((1 / 4 : ℝ) * (((S.card : ℝ) - 6) / (S.card : ℝ)) ^ 3 * gVal ^ 2 - 6 * |gVal|) *
        ((orderedTriples S).card : ℝ) ≤
      ∑ t ∈ orderedTriples S,
        if projConfR K z t.1 = projConfR K z t.2.1 ∧
            projConfR K z t.1 = projConfR K z t.2.2 then
          (projConfR K z t.1 * gVal - 3) ^ 2
        else 0 := by
  intro gVal
  set n : ℕ := S.card
  let Sp : Finset (Option K) := S.filter fun x => projConfR K z x = 1
  let Sm : Finset (Option K) := S.filter fun x => projConfR K z x = -1
  have hdisj : Disjoint Sp Sm := Finset.disjoint_filter.mpr fun x _ h1 h2 => by linarith
  have hunion : Sp ∪ Sm = S := by
    ext x; simp only [Sp, Sm, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hx
      rcases sq_eq_one_iff.mp (projConfR_sq_eq_one_of_ne hq (show z ≠ x from fun h => hzS (h ▸ hx)))
        with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  have hcard_sum : Sp.card + Sm.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hT_split :
      ∑ t ∈ orderedTriples S,
        (if projConfR K z t.1 = projConfR K z t.2.1 ∧
            projConfR K z t.1 = projConfR K z t.2.2 then
          (projConfR K z t.1 * gVal - 3) ^ 2
        else 0) =
      ((orderedTriples Sp).card : ℝ) * (gVal - 3) ^ 2 +
        ((orderedTriples Sm).card : ℝ) * (-gVal - 3) ^ 2 := by
    have hdisjT : Disjoint (orderedTriples Sp) (orderedTriples Sm) := by
      rw [Finset.disjoint_left]; intro t ht1 ht2
      exact Finset.disjoint_left.mp hdisj
        (Finset.mem_product.mp (Finset.mem_filter.mp ht1).1).1
        (Finset.mem_product.mp (Finset.mem_filter.mp ht2).1).1
    have hsubT : orderedTriples Sp ∪ orderedTriples Sm =
        (orderedTriples S).filter fun t =>
          projConfR K z t.1 = projConfR K z t.2.1 ∧
          projConfR K z t.1 = projConfR K z t.2.2 := by
      ext t
      simp only [Finset.mem_union, Finset.mem_filter, orderedTriples, Finset.mem_product, Sp, Sm]
      constructor
      · rintro (⟨⟨⟨⟨h0, e0⟩, ⟨h1, e1⟩, ⟨h2, e2⟩⟩, hd⟩⟩ |
          ⟨⟨⟨⟨h0, e0⟩, ⟨h1, e1⟩, ⟨h2, e2⟩⟩, hd⟩⟩) <;>
          exact ⟨⟨⟨h0, h1, h2⟩, hd⟩, by linarith, by linarith⟩
      · rintro ⟨⟨⟨h0, h1, h2⟩, hd⟩, e1, e2⟩
        rcases sq_eq_one_iff.mp
            (projConfR_sq_eq_one_of_ne hq (show z ≠ t.1 from fun h => hzS (h ▸ h0)))
          with h | h
        · exact Or.inl ⟨⟨⟨h0, h⟩, ⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩, hd⟩
        · exact Or.inr ⟨⟨⟨h0, h⟩, ⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩, hd⟩
    rw [← Finset.sum_filter, ← hsubT, Finset.sum_union hdisjT]
    congr 1
    · calc ∑ t ∈ orderedTriples Sp, (projConfR K z t.1 * gVal - 3) ^ 2
          = ∑ _t ∈ orderedTriples Sp, (gVal - 3) ^ 2 := Finset.sum_congr rfl fun t ht => by
              have h1 :=
                (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1).2
              rw [h1, one_mul]
        _ = _ := by simp
    · calc ∑ t ∈ orderedTriples Sm, (projConfR K z t.1 * gVal - 3) ^ 2
          = ∑ _t ∈ orderedTriples Sm, (-gVal - 3) ^ 2 := Finset.sum_congr rfl fun t ht => by
              have h1 :=
                (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1).2
              rw [h1, neg_one_mul]
        _ = _ := by simp
  rw [hT_split]
  have hdesc : ∀ A : Finset (Option K), (orderedTriples A).card = Nat.descFactorial A.card 3 :=
    card_orderedTriples
  have hconv := descFactorial_convex_sum_ge Sp.card Sm.card 3 (by norm_num) (by omega)
  rw [hcard_sum] at hconv
  have hsum_ge : (1 / 4 : ℝ) * (((n : ℝ) - 6) / (n : ℝ)) ^ 3 * ((orderedTriples S).card : ℝ) ≤
      ((orderedTriples Sp).card : ℝ) + ((orderedTriples Sm).card : ℝ) := by
    have hT_le_n3 : ((orderedTriples S).card : ℝ) ≤ (n : ℝ) ^ 3 := by
      rw [card_orderedTriples]
      exact_mod_cast Nat.descFactorial_le_pow n 3
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsub_nn : 0 ≤ (n : ℝ) - 6 := by
      have : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 6 ≤ n)
      linarith
    calc (1 / 4 : ℝ) * (((n : ℝ) - 6) / (n : ℝ)) ^ 3 * ((orderedTriples S).card : ℝ)
        ≤ (1 / 4 : ℝ) * (((n : ℝ) - 6) / (n : ℝ)) ^ 3 * (n : ℝ) ^ 3 := by gcongr
      _ = (1 / 4 : ℝ) * ((n : ℝ) - 6) ^ 3 := by rw [div_pow]; field_simp [hn_pos.ne']
      _ ≤ ((Nat.descFactorial Sp.card 3 + Nat.descFactorial Sm.card 3 : ℕ) : ℝ) := by
          rw [show (2 : ℝ) ^ (3 - 1) = 4 by norm_num,
            show 2 * ((3 : ℕ) : ℝ) = 6 by norm_num] at hconv
          linarith
      _ = ((orderedTriples Sp).card : ℝ) + ((orderedTriples Sm).card : ℝ) := by
          rw [hdesc Sp, hdesc Sm]; push_cast; rfl
  have hdiff_le : |((orderedTriples Sp).card : ℝ) - ((orderedTriples Sm).card : ℝ)| ≤
      ((orderedTriples S).card : ℝ) := by
    have hsubT : ∀ A : Finset (Option K), A ⊆ S → orderedTriples A ⊆ orderedTriples S :=
      fun A hA => Finset.filter_subset_filter _
        (Finset.product_subset_product hA (Finset.product_subset_product hA hA))
    have h1 : ((orderedTriples Sp).card : ℝ) ≤ ((orderedTriples S).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (hsubT Sp (Finset.filter_subset _ _))
    have h2 : ((orderedTriples Sm).card : ℝ) ≤ ((orderedTriples S).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (hsubT Sm (Finset.filter_subset _ _))
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (orderedTriples Sp).card,
      Nat.cast_nonneg (α := ℝ) (orderedTriples Sm).card]
  have hlin : -6 * |gVal| * ((orderedTriples S).card : ℝ) ≤
      -6 * gVal * (((orderedTriples Sp).card : ℝ) - ((orderedTriples Sm).card : ℝ)) := by
    have h1 : gVal * (((orderedTriples Sp).card : ℝ) - ((orderedTriples Sm).card : ℝ)) ≤
        |gVal| * ((orderedTriples S).card : ℝ) := by
      calc gVal * (((orderedTriples Sp).card : ℝ) - ((orderedTriples Sm).card : ℝ))
          ≤ |gVal * (((orderedTriples Sp).card : ℝ) - ((orderedTriples Sm).card : ℝ))| :=
            le_abs_self _
        _ = |gVal| * |((orderedTriples Sp).card : ℝ) - ((orderedTriples Sm).card : ℝ)| :=
            abs_mul _ _
        _ ≤ |gVal| * ((orderedTriples S).card : ℝ) :=
            mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg _)
    linarith
  have halg : ((orderedTriples Sp).card : ℝ) * (gVal - 3) ^ 2 +
        ((orderedTriples Sm).card : ℝ) * (-gVal - 3) ^ 2 =
      (((orderedTriples Sp).card : ℝ) + ((orderedTriples Sm).card : ℝ)) * (gVal ^ 2 + 9) -
        6 * gVal * (((orderedTriples Sp).card : ℝ) - ((orderedTriples Sm).card : ℝ)) := by ring
  rw [halg]
  have hnn9 : 0 ≤ (((orderedTriples Sp).card : ℝ) + ((orderedTriples Sm).card : ℝ)) * 9 := by
    positivity
  have hsq_term : (1 / 4 : ℝ) * (((n : ℝ) - 6) / (n : ℝ)) ^ 3 * gVal ^ 2 *
        ((orderedTriples S).card : ℝ) ≤
      (((orderedTriples Sp).card : ℝ) + ((orderedTriples Sm).card : ℝ)) * gVal ^ 2 := by
    calc (1 / 4 : ℝ) * (((n : ℝ) - 6) / (n : ℝ)) ^ 3 * gVal ^ 2 *
            ((orderedTriples S).card : ℝ)
        = ((1 / 4 : ℝ) * (((n : ℝ) - 6) / (n : ℝ)) ^ 3 * ((orderedTriples S).card : ℝ)) *
            gVal ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum_ge (sq_nonneg _)
  linarith

/-- Second moment lower bound (`lem:mass` for `j = 3`):
for any projective clique `S` of size `n ≥ 7` with `q ≡ 1 (mod 4)`,
`τ(F X²) ≥ (n - 4)² / q + (1/4) ((n - 6)/n)³ (1 - (n - 1)²/q) - 6 √n / (n - 3)`. -/
theorem tau_cliqueFrame_mul_X_sq_ge (hq : Fintype.card K % 4 = 1) (S : Finset (Option K))
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1) (hn : 7 ≤ S.card) :
    ((S.card : ℝ) - 4) ^ 2 / (Fintype.card K : ℝ) +
        (1 / 4 : ℝ) * (((S.card : ℝ) - 6) / (S.card : ℝ)) ^ 3 *
          (1 - ((S.card : ℝ) - 1) ^ 2 / (Fintype.card K : ℝ)) -
        6 * Real.sqrt (S.card : ℝ) / ((S.card : ℝ) - 3) ≤
      Matrix.trace (cliqueFrame S * (localX K * localX K)) / ((localSet K).card : ℝ) := by
  classical
  set n : ℕ := S.card; set q : ℕ := Fintype.card K
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  have hT_pos : (0 : ℝ) < ((orderedTriples S).card : ℝ) := by
    rw [card_orderedTriples]
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
  have hD_pos : 0 < ((localSet K).card : ℝ) := card_localSet_pos_of_clique hq S hS (by omega)
  have htau_eq : Matrix.trace (cliqueFrame S * (localX K * localX K)) / ((localSet K).card : ℝ) =
      (1 / ((orderedTriples S).card : ℝ)) *
        ∑ t ∈ orderedTriples S,
          dotProduct (localX K *ᵥ cliqueChartVec S t) (localX K *ᵥ cliqueChartVec S t) := by
    have hF : cliqueFrame S = (((localSet K).card : ℝ) / ((orderedTriples S).card : ℝ)) •
        ∑ t ∈ orderedTriples S, Matrix.vecMulVec (cliqueChartVec S t) (cliqueChartVec S t) := by
      ext x y
      simp [cliqueFrame, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
    have htr : Matrix.trace (cliqueFrame S * (localX K * localX K)) =
        (((localSet K).card : ℝ) / ((orderedTriples S).card : ℝ)) *
          ∑ t ∈ orderedTriples S,
            dotProduct (localX K *ᵥ cliqueChartVec S t) (localX K *ᵥ cliqueChartVec S t) := by
      rw [hF]
      simp only [Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      have h1 : Matrix.trace (Matrix.vecMulVec (cliqueChartVec S t) (cliqueChartVec S t) *
          (localX K * localX K)) =
          dotProduct (cliqueChartVec S t) ((localX K * localX K) *ᵥ cliqueChartVec S t) := by
        have hsym2 : (localX K * localX K).IsSymm := by
          rw [Matrix.IsSymm, Matrix.transpose_mul, (localX_isSymm hq).eq]
        have hdiag : ∀ i : localSet K,
            (Matrix.vecMulVec (cliqueChartVec S t) (cliqueChartVec S t) *
              (localX K * localX K)) i i =
            cliqueChartVec S t i * ((localX K * localX K) *ᵥ cliqueChartVec S t) i := fun i => by
          simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hk : ∑ j : localSet K, localX K k j * localX K j i =
              ∑ j : localSet K, localX K i j * localX K j k := by
            simpa [Matrix.mul_apply] using hsym2.apply i k
          rw [hk]; ring
        simp only [Matrix.trace, Matrix.diag, dotProduct]
        exact Finset.sum_congr rfl fun i _ => hdiag i
      rw [h1, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        (localX_isSymm hq).eq]
    rw [htr]; field_simp [hD_pos.ne']
  rw [htau_eq]
  let gVal : Option K → ℝ := fun z => ∑ x ∈ S, projConfR K z x
  rw [Finset.sum_congr rfl fun t ht => norm_sq_localX_cliqueChartVec hq S hS (by omega) ht,
    Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_comm,
    mul_add]
  rw [show (1 / ((orderedTriples S).card : ℝ)) *
      (((orderedTriples S).card : ℝ) * (((n : ℝ) - 4) ^ 2 / (q : ℝ))) =
      ((n : ℝ) - 4) ^ 2 / (q : ℝ) by field_simp [hT_pos.ne']]
  have hsum_ext := Finset.sum_le_sum (s := Finset.univ \ S) fun z hz =>
    exterior_triple_sum_ge hq S hn (Finset.mem_sdiff.mp hz).2
  have hn3_pos : (0 : ℝ) < (n : ℝ) - 3 := by
    have : (3 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 3 < n)
    linarith
  have hscaled := mul_le_mul_of_nonneg_left hsum_ext
    (by positivity : 0 ≤ (1 / ((orderedTriples S).card : ℝ)) * (1 / ((q : ℝ) * ((n : ℝ) - 3))))
  have hlhs_simp : (1 / ((orderedTriples S).card : ℝ)) * (1 / ((q : ℝ) * ((n : ℝ) - 3))) *
      ∑ z ∈ Finset.univ \ S,
        ((1 / 4 : ℝ) * (((n : ℝ) - 6) / (n : ℝ)) ^ 3 * (gVal z) ^ 2 - 6 * |gVal z|) *
          ((orderedTriples S).card : ℝ) =
      (1 / ((q : ℝ) * ((n : ℝ) - 3))) *
        ((1 / 4 : ℝ) * (((n : ℝ) - 6) / (n : ℝ)) ^ 3 * (∑ z ∈ Finset.univ \ S, (gVal z) ^ 2) -
          6 * ∑ z ∈ Finset.univ \ S, |gVal z|) := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    field_simp [hT_pos.ne']
  rw [hlhs_simp] at hscaled
  have hext_sq := exterior_sum_sq hq S hS
  have hext_l1 : ∑ z ∈ Finset.univ \ S, |gVal z| ≤ (q : ℝ) * Real.sqrt (n : ℝ) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ \ S) (fun _ => (1 : ℝ))
      (fun z => |gVal z|)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
    have hcard_le : ((Finset.univ \ S).card : ℝ) ≤ (q : ℝ) := by
      have : (Finset.univ \ S).card = q + 1 - n := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
          Fintype.card_option]
      exact_mod_cast (by omega : (Finset.univ \ S).card ≤ q)
    have hsum_le_nq : ∑ z ∈ Finset.univ \ S, (gVal z) ^ 2 ≤ (n : ℝ) * (q : ℝ) := by
      rw [hext_sq]; nlinarith [sq_nonneg ((n : ℝ) - 1)]
    have hsq_le : (∑ z ∈ Finset.univ \ S, |gVal z|) ^ 2 ≤ ((q : ℝ) * Real.sqrt (n : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      calc (∑ z ∈ Finset.univ \ S, |gVal z|) ^ 2
          ≤ ((Finset.univ \ S).card : ℝ) * ∑ z ∈ Finset.univ \ S, (gVal z) ^ 2 := hcs
        _ ≤ (q : ℝ) * ((n : ℝ) * (q : ℝ)) :=
            mul_le_mul hcard_le hsum_le_nq (Finset.sum_nonneg fun _ _ => sq_nonneg _) hq_pos.le
        _ = (q : ℝ) ^ 2 * (n : ℝ) := by ring
    exact (abs_le_of_sq_le_sq' hsq_le (by positivity)).2
  have hterm_sq : (1 / 4 : ℝ) * (((n : ℝ) - 6) / (n : ℝ)) ^ 3 *
        (1 - ((n : ℝ) - 1) ^ 2 / (q : ℝ)) ≤
      (1 / ((q : ℝ) * ((n : ℝ) - 3))) *
        ((1 / 4 : ℝ) * (((n : ℝ) - 6) / (n : ℝ)) ^ 3 * ∑ z ∈ Finset.univ \ S, (gVal z) ^ 2) := by
    rw [hext_sq]
    have h1 : 0 ≤ (q : ℝ) - ((n : ℝ) - 1) ^ 2 := by
      have hnn : 0 ≤ ∑ z ∈ Finset.univ \ S, (gVal z) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [hext_sq] at hnn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      nlinarith
    have h2 : 0 ≤ (1 / 4 : ℝ) * (((n : ℝ) - 6) / (n : ℝ)) ^ 3 := by
      have : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 6 ≤ n)
      positivity
    have hratio_ge : 1 ≤ (n : ℝ) / ((n : ℝ) - 3) := (one_le_div hn3_pos).mpr (by linarith)
    calc (1 / 4 : ℝ) * (((n : ℝ) - 6) / (n : ℝ)) ^ 3 * (1 - ((n : ℝ) - 1) ^ 2 / (q : ℝ))
        = (1 / 4 : ℝ) * (((n : ℝ) - 6) / (n : ℝ)) ^ 3 *
            (((q : ℝ) - ((n : ℝ) - 1) ^ 2) / (q : ℝ)) := by field_simp [hq_pos.ne']
      _ ≤ (1 / 4 : ℝ) * (((n : ℝ) - 6) / (n : ℝ)) ^ 3 *
            (((q : ℝ) - ((n : ℝ) - 1) ^ 2) / (q : ℝ)) * ((n : ℝ) / ((n : ℝ) - 3)) :=
          le_mul_of_one_le_right (mul_nonneg h2 (div_nonneg h1 hq_pos.le)) hratio_ge
      _ = _ := by field_simp [hq_pos.ne', hn3_pos.ne']; dsimp only [n, q]; ring
  have hterm_l1 : (1 / ((q : ℝ) * ((n : ℝ) - 3))) * (6 * ∑ z ∈ Finset.univ \ S, |gVal z|) ≤
      6 * Real.sqrt (n : ℝ) / ((n : ℝ) - 3) := by
    calc (1 / ((q : ℝ) * ((n : ℝ) - 3))) * (6 * ∑ z ∈ Finset.univ \ S, |gVal z|)
        ≤ (1 / ((q : ℝ) * ((n : ℝ) - 3))) * (6 * ((q : ℝ) * Real.sqrt (n : ℝ))) := by gcongr
      _ = 6 * Real.sqrt (n : ℝ) / ((n : ℝ) - 3) := by field_simp [hq_pos.ne', hn3_pos.ne']
  have hassoc : (1 / ((orderedTriples S).card : ℝ)) *
      (1 / ((q : ℝ) * ((n : ℝ) - 3)) *
        ∑ z ∈ Finset.univ \ S, ∑ t ∈ orderedTriples S,
          if projConfR K z t.1 = projConfR K z t.2.1 ∧ projConfR K z t.1 = projConfR K z t.2.2 then
            (projConfR K z t.1 * gVal z - 3) ^ 2 else 0) =
      (1 / ((orderedTriples S).card : ℝ)) * (1 / ((q : ℝ) * ((n : ℝ) - 3))) *
        ∑ z ∈ Finset.univ \ S, ∑ t ∈ orderedTriples S,
          if projConfR K z t.1 = projConfR K z t.2.1 ∧ projConfR K z t.1 = projConfR K z t.2.2 then
            (projConfR K z t.1 * gVal z - 3) ^ 2 else 0 := by ring
  dsimp only [gVal] at hscaled hassoc
  change ((n : ℝ) - 4) ^ 2 / (q : ℝ) +
      (1 / 4 : ℝ) * (((n : ℝ) - 6) / (n : ℝ)) ^ 3 * (1 - ((n : ℝ) - 1) ^ 2 / (q : ℝ)) -
      6 * Real.sqrt (n : ℝ) / ((n : ℝ) - 3) ≤
    ((n : ℝ) - 4) ^ 2 / (q : ℝ) +
      (1 / ((orderedTriples S).card : ℝ)) *
        (1 / ((q : ℝ) * ((n : ℝ) - 3)) *
          ∑ z ∈ Finset.univ \ S, ∑ t ∈ orderedTriples S,
            if projConfR K z t.1 = projConfR K z t.2.1 ∧
                projConfR K z t.1 = projConfR K z t.2.2 then
              (projConfR K z t.1 * (∑ x ∈ S, projConfR K z x) - 3) ^ 2 else 0)
  linarith [hscaled, hassoc, hterm_sq, hterm_l1]

end MassLocalization

section FirstAndSecondMoment

/-- Statement type of Theorem 1.3 (`thm:rich`). -/
@[expose] def RichProjectivitiesStmt : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ∀ (S : Set (ℙ (ZMod p) (Fin 2 → ZMod p))),
      (S.ncard : ℝ) ≤ 2 * Real.sqrt (p : ℝ) →
    ∀ (k : ℕ), 3 ≤ k → k ≤ S.ncard →
      ({g : PGL(Fin 2, ZMod p) | k ≤ (S ∩ g • S).ncard}.ncard : ℝ) ≤
        C * (S.ncard : ℝ) ^ 6 / (k : ℝ) ^ 5

/-- Spectral truncation for `F = cliqueFrame S`:
`τ(F X) ≤ h + √(τ(F²) * τ(E_h))` and `τ(F X²) ≤ h² + √(τ(F²) * τ(E_h))`. -/
lemma spectral_truncation_cliqueFrame {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (S : Finset (Option K)) {h : ℝ} (hh : 0 ≤ h)
    (hF1 : Matrix.trace (cliqueFrame S) / ((localSet K).card : ℝ) = 1) :
    let hX := localX_isHermitian hq
    let N : ℝ := ((localSet K).card : ℝ)
    let bad : Finset (localSet K) := Finset.univ.filter fun j => h ≤ |hX.eigenvalues j|
    0 < N →
    Matrix.trace (cliqueFrame S * localX K) / N ≤
        h + Real.sqrt ((Matrix.trace (cliqueFrame S * cliqueFrame S) / N) *
          ((bad.card : ℝ) / N)) ∧
    Matrix.trace (cliqueFrame S * (localX K * localX K)) / N ≤
        h ^ 2 + Real.sqrt ((Matrix.trace (cliqueFrame S * cliqueFrame S) / N) *
          ((bad.card : ℝ) / N)) := by
  intro hX N bad hN_pos
  let V : Matrix (localSet K) (localSet K) ℝ := hX.eigenvectorUnitary
  have hVVt : V * Vᵀ = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hX.eigenvectorUnitary
  have hVtV : Vᵀ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hX.eigenvectorUnitary
  have hX_diag : localX K = V * Matrix.diagonal hX.eigenvalues * Vᵀ := by
    simpa [V, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hX.spectral_theorem
  have hX2_diag : localX K * localX K =
      V * Matrix.diagonal (fun j => (hX.eigenvalues j) ^ 2) * Vᵀ := by
    calc localX K * localX K
        = V * Matrix.diagonal hX.eigenvalues * (Vᵀ * V) * Matrix.diagonal hX.eigenvalues * Vᵀ := by
            conv_lhs => rw [hX_diag]
            simp [Matrix.mul_assoc]
      _ = V * (Matrix.diagonal hX.eigenvalues * Matrix.diagonal hX.eigenvalues) * Vᵀ := by
            rw [hVtV, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun j => (hX.eigenvalues j) ^ 2) * Vᵀ := by
            rw [Matrix.diagonal_mul_diagonal]; congr 2; congr 1; ext j; ring
  let ind : localSet K → ℝ := fun j => if j ∈ bad then 1 else 0
  let E : Matrix (localSet K) (localSet K) ℝ := V * Matrix.diagonal ind * Vᵀ
  have hE_symm : E.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, ← Matrix.mul_assoc]
  have hE_idem : E * E = E := by
    calc E * E = V * Matrix.diagonal ind * (Vᵀ * V) * Matrix.diagonal ind * Vᵀ := by
            simp [E, Matrix.mul_assoc]
      _ = V * (Matrix.diagonal ind * Matrix.diagonal ind) * Vᵀ := by
            rw [hVtV, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = E := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; congr 1; ext j; by_cases hj : j ∈ bad <;> simp [ind, hj]
  have hE_tr : Matrix.trace E = (bad.card : ℝ) := by
    rw [Matrix.trace_mul_cycle, hVtV, Matrix.one_mul, Matrix.trace_diagonal]
    simp only [ind, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  let w : localSet K → ℝ := fun j => (Vᵀ * cliqueFrame S * V) j j
  have hw_nonneg : ∀ j, 0 ≤ w j := fun j => by
    have hF : cliqueFrame S =
        (N / ((orderedTriples S).card : ℝ)) •
          ∑ t ∈ orderedTriples S, Matrix.vecMulVec (cliqueChartVec S t) (cliqueChartVec S t) := by
      ext x y; simp [cliqueFrame, N, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
    have hT_nn : 0 ≤ N / ((orderedTriples S).card : ℝ) := div_nonneg hN_pos.le (Nat.cast_nonneg _)
    simp only [w, hF, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    refine mul_nonneg hT_nn (Finset.sum_nonneg fun t _ => ?_)
    have hsq : (Vᵀ * Matrix.vecMulVec (cliqueChartVec S t) (cliqueChartVec S t) * V) j j =
        (dotProduct (Vᵀ j) (cliqueChartVec S t)) ^ 2 := by
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct, sq, Finset.sum_mul,
        Finset.mul_sum, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hsq]; exact sq_nonneg _
  have htr_diag : ∀ d : localSet K → ℝ,
      Matrix.trace (cliqueFrame S * (V * Matrix.diagonal d * Vᵀ)) = ∑ j, w j * d j := fun d => by
    calc Matrix.trace (cliqueFrame S * (V * Matrix.diagonal d * Vᵀ))
        = Matrix.trace ((cliqueFrame S * (V * Matrix.diagonal d)) * Vᵀ) := by
            rw [← Matrix.mul_assoc]
      _ = Matrix.trace (Vᵀ * (cliqueFrame S * (V * Matrix.diagonal d))) :=
            Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((Vᵀ * cliqueFrame S * V) * Matrix.diagonal d) := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
      _ = ∑ j, w j * d j := by simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, w]
  have hsum_w : ∑ j, w j = N := by
    have h1 := htr_diag (fun _ => 1)
    rw [Matrix.diagonal_one, Matrix.mul_one, hVVt, Matrix.mul_one] at h1
    have htrF : Matrix.trace (cliqueFrame S) = N := (div_eq_one_iff_eq hN_pos.ne').mp hF1
    simpa [htrF] using h1.symm
  have hFE_le : Matrix.trace (cliqueFrame S * E) / N ≤
      Real.sqrt ((Matrix.trace (cliqueFrame S * cliqueFrame S) / N) * ((bad.card : ℝ) / N)) := by
    have hNcard : 0 < Fintype.card (localSet K) := by
      rw [Fintype.card_coe]; exact_mod_cast (show (0 : ℝ) < ((localSet K).card : ℝ) from hN_pos)
    have hcs := frame_proj_cauchy_schwarz (cliqueFrame_isSymm S) hE_symm hE_idem hNcard
    simpa [hE_tr, Fintype.card_coe, N] using hcs
  constructor
  · have hle : Matrix.trace (cliqueFrame S * localX K) ≤
        h * N + Matrix.trace (cliqueFrame S * E) := by
      rw [hX_diag, htr_diag, htr_diag, ← hsum_w, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have habs := abs_eigenvalue_localX_le_one hq j
      by_cases hj : j ∈ bad
      · simp only [ind, hj, ↓reduceIte, mul_one]
        have : hX.eigenvalues j ≤ h + 1 := by linarith [(abs_le.mp habs).2]
        nlinarith [hw_nonneg j]
      · simp only [ind, hj, ↓reduceIte, mul_zero, add_zero]
        have hlt : |hX.eigenvalues j| < h := not_le.mp (by simpa [bad] using hj)
        nlinarith [hw_nonneg j, (abs_lt.mp hlt).2]
    calc Matrix.trace (cliqueFrame S * localX K) / N
        ≤ (h * N + Matrix.trace (cliqueFrame S * E)) / N := div_le_div_of_nonneg_right hle hN_pos.le
      _ = h + Matrix.trace (cliqueFrame S * E) / N := by
            rw [add_div, mul_div_cancel_right₀ h hN_pos.ne']
      _ ≤ _ := by linarith [hFE_le]
  · have hle : Matrix.trace (cliqueFrame S * (localX K * localX K)) ≤
        h ^ 2 * N + Matrix.trace (cliqueFrame S * E) := by
      rw [hX2_diag, htr_diag, htr_diag, ← hsum_w, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have habs := abs_eigenvalue_localX_le_one hq j
      by_cases hj : j ∈ bad
      · simp only [ind, hj, ↓reduceIte, mul_one]
        have hsq : hX.eigenvalues j ^ 2 ≤ 1 := by
          nlinarith [sq_abs (hX.eigenvalues j), abs_nonneg (hX.eigenvalues j)]
        nlinarith [hw_nonneg j, sq_nonneg h]
      · simp only [ind, hj, ↓reduceIte, mul_zero, add_zero]
        have hlt : |hX.eigenvalues j| < h := not_le.mp (by simpa [bad] using hj)
        have hsq : hX.eigenvalues j ^ 2 ≤ h ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hlt.le 2
        nlinarith [hw_nonneg j]
    calc Matrix.trace (cliqueFrame S * (localX K * localX K)) / N
        ≤ (h ^ 2 * N + Matrix.trace (cliqueFrame S * E)) / N :=
            div_le_div_of_nonneg_right hle hN_pos.le
      _ = h ^ 2 + Matrix.trace (cliqueFrame S * E) / N := by
            rw [add_div, mul_div_cancel_right₀ _ hN_pos.ne']
      _ ≤ _ := by linarith [hFE_le]

/-- Lift a maximum clique `A` of `paleyGraph (ZMod p)` of size `m` to
`S = insert none (A.image some)`. -/
private lemma exists_projClique_of_paleyClique {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) {m : ℕ}
    (hm : m = SimpleGraph.cliqueNum (paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4))) :
    ∃ A : Finset (ZMod p),
      (paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4)).IsClique (A : Set (ZMod p)) ∧
      (insert none (A.image some)).card = m + 1 ∧
      ∀ x ∈ insert none (A.image some), ∀ y ∈ insert none (A.image some), x ≠ y →
        projConfR (ZMod p) x y = 1 := by
  classical
  have hq4 : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp4
  obtain ⟨A, hA⟩ := SimpleGraph.exists_isNClique_cliqueNum (G := paleyGraph (ZMod p) hq4)
  rw [← hm] at hA
  refine ⟨A, hA.isClique, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (Option.some_injective (ZMod p)), hA.card_eq]
  · intro x hx y hy hxy
    rw [projConfR_eq hq4, projConferenceMatrix_on_clique hq4 hA.isClique hx hy, ite_eq_right hxy]
    norm_num

/-- Transfer `RichProjectivitiesStmt` from `ℙ (ZMod p)` to `Option (ZMod p)` in Finset form. -/
private lemma rich_on_option {Cr : ℝ}
    (hCr : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      ∀ (S : Set (ℙ (ZMod p) (Fin 2 → ZMod p))), (S.ncard : ℝ) ≤ 2 * Real.sqrt (p : ℝ) →
      ∀ (k : ℕ), 3 ≤ k → k ≤ S.ncard →
        ({g : PGL(Fin 2, ZMod p) | k ≤ (S ∩ g • S).ncard}.ncard : ℝ) ≤
          Cr * (S.ncard : ℝ) ^ 6 / (k : ℝ) ^ 5)
    {p : ℕ} [Fact p.Prime] [Fintype (PGL(Fin 2, ZMod p))]
    (hp2 : p ≠ 2) (S : Finset (Option (ZMod p)))
    (hS_le : (S.card : ℝ) ≤ 2 * Real.sqrt (p : ℝ)) :
    ∀ k : ℕ, 3 ≤ k → k ≤ S.card →
      (((Finset.univ.filter fun g : PGL(Fin 2, ZMod p) =>
          k ≤ (S ∩ S.image (pgl2Act g)).card).card : ℝ)) ≤
        Cr * (S.card : ℝ) ^ 6 / (k : ℝ) ^ 5 := by
  intro k hk3 hkn
  let Sp : Set (ℙ (ZMod p) (Fin 2 → ZMod p)) := optionEquivProj '' (S : Set (Option (ZMod p)))
  have hSp_card : Sp.ncard = S.card := by
    rw [Set.ncard_image_of_injective _ optionEquivProj.injective, Set.ncard_coe_finset]
  have hrich_p := hCr p hp2 Sp (by rw [hSp_card]; exact hS_le) k hk3 (by rw [hSp_card]; exact hkn)
  rw [hSp_card] at hrich_p
  have hcard_fin : ((Finset.univ.filter fun g : PGL(Fin 2, ZMod p) =>
        k ≤ (S ∩ S.image (pgl2Act g)).card).card : ℝ) =
      ({g : PGL(Fin 2, ZMod p) | k ≤ (S ∩ S.image (pgl2Act g)).card}.ncard : ℝ) := by
    rw [← Set.ncard_coe_finset]
    congr 1; congr 1; ext g; simp
  rw [hcard_fin]
  refine le_trans (Nat.cast_le.mpr (Set.ncard_le_ncard ?_ (Set.toFinite _))) hrich_p
  intro g hg
  simp only [Set.mem_ofPred_eq] at hg ⊢
  have hcard_eq : (Sp ∩ g • Sp).ncard = (S ∩ S.image (pgl2Act g)).card := by
    have h1 : Sp ∩ g • Sp =
        optionEquivProj '' ((S ∩ S.image (pgl2Act g) : Finset (Option (ZMod p))) :
          Set (Option (ZMod p))) := by
      ext v
      simp only [Set.mem_inter_iff, Set.mem_image, Finset.mem_coe, Set.mem_smul_set, Sp,
        Finset.mem_inter, Finset.mem_image]
      constructor
      · rintro ⟨⟨y, hyS, rfl⟩, ⟨w, ⟨x, hxS, rfl⟩, hgw⟩⟩
        have hgx : pgl2Act g x = y :=
          optionEquivProj.injective ((optionEquivProj_pgl2Act g x).trans hgw)
        exact ⟨y, ⟨hyS, x, hxS, hgx⟩, rfl⟩
      · rintro ⟨y, ⟨hyS, x, hxS, rfl⟩, rfl⟩
        exact ⟨⟨pgl2Act g x, hyS, rfl⟩,
          ⟨optionEquivProj x, ⟨x, hxS, rfl⟩, (optionEquivProj_pgl2Act g x).symm⟩⟩
    rw [h1, Set.ncard_image_of_injective _ optionEquivProj.injective, Set.ncard_coe_finset]
  rw [hcard_eq]; exact hg

/-- Elementary decay: for any `δ > 0, ε > 0`, eventually `(1 + log (2 √p)) * p^(-δ) ≤ ε`. -/
private lemma exists_nat_log_mul_rpow_neg_le {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p → (1 + Real.log (2 * Real.sqrt (p : ℝ))) * (p : ℝ) ^ (-δ) ≤ ε := by
  have hlog_le : ∀ x : ℝ, 0 < x → Real.log x ≤ (2 / δ) * x ^ (δ / 2) := fun x hx => by
    have hy : Real.log (x ^ (δ / 2)) ≤ x ^ (δ / 2) :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)).trans (by linarith)
    rw [Real.log_rpow hx] at hy
    have hmul := mul_le_mul_of_nonneg_left hy (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hδ.le)
    refine le_trans ?_ hmul; field_simp [hδ.ne']; rfl
  let A : ℝ := 1 + (2 / δ) * (2 : ℝ) ^ (δ / 2)
  refine ⟨Nat.ceil ((A / ε) ^ (2 / δ)) + 1, fun p hp => ?_⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have h2sqrt : 1 + Real.log (2 * Real.sqrt (p : ℝ)) ≤ A * (p : ℝ) ^ (δ / 2) := by
    have h1 := hlog_le (2 * Real.sqrt (p : ℝ)) (by positivity)
    conv at h1 => rhs; rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hp_pos.le]
    have hpow_le : (p : ℝ) ^ ((1 / 2 : ℝ) * (δ / 2)) ≤ (p : ℝ) ^ (δ / 2) :=
      Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)
    have h1_le : (1 : ℝ) ≤ (p : ℝ) ^ (δ / 2) := Real.one_le_rpow hp_ge1 (by linarith)
    calc 1 + Real.log (2 * Real.sqrt (p : ℝ))
        ≤ 1 + (2 / δ) * ((2 : ℝ) ^ (δ / 2) * (p : ℝ) ^ ((1 / 2 : ℝ) * (δ / 2))) := by linarith
      _ ≤ (p : ℝ) ^ (δ / 2) + (2 / δ) * ((2 : ℝ) ^ (δ / 2) * (p : ℝ) ^ (δ / 2)) := by gcongr
      _ = A * (p : ℝ) ^ (δ / 2) := by simp [A]; ring
  have hp_ge : (A / ε) ^ (2 / δ) ≤ (p : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil ((A / ε) ^ (2 / δ)) ≤ p))
  have hrpow_le : A / ε ≤ (p : ℝ) ^ (δ / 2) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hp_ge
      (by positivity : 0 ≤ δ / 2)
    rw [← Real.rpow_mul (by positivity), show (2 / δ) * (δ / 2) = 1 by field_simp [hδ.ne'],
      Real.rpow_one] at h
    exact h
  calc (1 + Real.log (2 * Real.sqrt (p : ℝ))) * (p : ℝ) ^ (-δ)
      ≤ (A * (p : ℝ) ^ (δ / 2)) * (p : ℝ) ^ (-δ) :=
          mul_le_mul_of_nonneg_right h2sqrt (Real.rpow_nonneg hp_pos.le _)
    _ = A * (p : ℝ) ^ (-(δ / 2)) := by
          rw [mul_assoc, ← Real.rpow_add hp_pos]; congr 2; ring
    _ = A / (p : ℝ) ^ (δ / 2) := by rw [Real.rpow_neg hp_pos.le, ← div_eq_mul_inv]
    _ ≤ ε := by
          rw [div_le_iff₀ (Real.rpow_pos_of_pos hp_pos _)]
          linarith [(div_le_iff₀ hε).mp hrpow_le]

/-- Helper passing `ε ↓ 0` in `EReal` from an eventual `c + ε` upper bound. -/
private lemma paleyCliqueConst_le_of_eventually_eps (c : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], P₀ ≤ p → ∀ (hp4 : p % 4 = 1),
      ((paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4)).cliqueNum : ℝ) / Real.sqrt (p : ℝ) ≤
        c + ε) :
    paleyCliqueConst ≤ ((c : ℝ) : EReal) := by
  by_contra hlt
  push Not at hlt
  rcases EReal.exists_between_coe_real hlt with ⟨r, hr1, hr2⟩
  have hr_gt : c < r := EReal.coe_lt_coe_iff.mp hr1
  rcases h (r - c) (sub_pos.mpr hr_gt) with ⟨P₀, hP₀⟩
  have hle := paleyCliqueConst_le_of_eventually (c + (r - c)) ⟨P₀, fun p _ hp4 hge => hP₀ p hge hp4⟩
  rw [add_sub_cancel] at hle
  exact not_lt_of_ge hle hr2

/-- Theorem 4.2 (`thm:firstmoment`):
Assuming `RichProjectivitiesStmt` and `NecklaceAtTwo`, `paleyCliqueConst ≤ √3 / 2`. -/
theorem paleyCliqueConst_le_sqrt3_div_2_of_rich_and_neck
    (hrich : RichProjectivitiesStmt) (hneck : NecklaceAtTwo) :
    paleyCliqueConst ≤ ((Real.sqrt 3 / 2 : ℝ) : EReal) := by
  refine paleyCliqueConst_le_of_eventually_eps (Real.sqrt 3 / 2) fun ε hε => ?_
  by_cases hbig : 1 ≤ Real.sqrt 3 / 2 + ε
  · refine ⟨5, fun p hp _ hp4 => ?_⟩
    exact (by
      have hle := paleyGraph_cliqueNum_le_sqrt (K := ZMod p) (by simpa [ZMod.card] using hp4)
      have hp_pos : (0 : ℝ) < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hp.out.pos)
      rw [div_le_iff₀ hp_pos, one_mul]; simpa [ZMod.card] using hle : _ ≤ (1 : ℝ)).trans hbig
  · push Not at hbig
    set h : ℝ := Real.sqrt 3 / 2 + ε / 2
    have hh1 : Real.sqrt 3 / 2 < h := by simp only [h]; linarith
    have hh2 : h ≤ 1 := by simp only [h]; linarith
    rcases hrich with ⟨Cr, hCr_pos, hCr⟩
    rcases outlier_count_bound hneck hh1 hh2 with ⟨Ch, hCh_pos, hCh⟩
    set δ : ℝ := Real.arcosh (2 * h / Real.sqrt 3) / (3 * Real.log 3)
    have hδ_pos : 0 < δ := by
      have hrat : 1 < 2 * h / Real.sqrt 3 := by
        rw [one_lt_div (Real.sqrt_pos.mpr (by norm_num))]; linarith
      exact div_pos (Real.arcosh_pos hrat) (by positivity)
    let B : ℝ := 384 * Cr * Ch
    obtain ⟨N1, hN1⟩ := exists_nat_log_mul_rpow_neg_le hδ_pos
      (show 0 < (ε / 4) ^ 2 / B by positivity)
    let N0 : ℕ := max (max N1 100) (Nat.ceil ((16 / ε) ^ 2) + 1)
    refine ⟨N0, fun p hp hN hp4 => ?_⟩
    have hp100 : 100 ≤ p := (le_max_right N1 100).trans ((le_max_left _ _).trans hN)
    have hpN1 : N1 ≤ p := (le_max_left N1 100).trans ((le_max_left _ _).trans hN)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hsqrt_pos : (0 : ℝ) < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
    set m : ℕ := SimpleGraph.cliqueNum (paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4))
    by_contra hgt; push Not at hgt
    obtain ⟨A, hA, hS_card, hS_clique⟩ := exists_projClique_of_paleyClique hp4 (m := m) rfl
    set S : Finset (Option (ZMod p)) := insert none (A.image some)
    have hm_le_sqrt : (m : ℝ) ≤ Real.sqrt (p : ℝ) := by
      simpa [ZMod.card] using
        paleyGraph_cliqueNum_le_sqrt (K := ZMod p) (by simpa [ZMod.card] using hp4)
    have hsqrt_ge10 : (10 : ℝ) ≤ Real.sqrt (p : ℝ) := by
      rw [show (10 : ℝ) = Real.sqrt 100 by
        rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hp100)
    have hS_ge : (Real.sqrt 3 / 2) * Real.sqrt (p : ℝ) ≤ (S.card : ℝ) := by
      have hm_gt : (Real.sqrt 3 / 2 + ε) * Real.sqrt (p : ℝ) < (m : ℝ) :=
        (lt_div_iff₀ hsqrt_pos).mp hgt
      rw [hS_card]; push_cast; nlinarith
    have hS_le : (S.card : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by rw [hS_card]; push_cast; linarith
    have hn6 : 6 ≤ S.card := by
      have : (1.6 : ℝ) ≤ Real.sqrt 3 := by
        rw [show (1.6 : ℝ) = Real.sqrt 2.56 by
          rw [show (2.56 : ℝ) = 1.6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num)
      exact_mod_cast (by nlinarith : (6 : ℝ) ≤ (S.card : ℝ))
    have hq4 : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp4
    have hN_ge : (p : ℝ) / 8 ≤ ((localSet (ZMod p)).card : ℝ) := by
      have h4' : 4 * (localSet (ZMod p)).card = p - 5 := by
        simpa [ZMod.card] using four_mul_card_localSet hq4
      have hreal : (p : ℝ) ≤ 8 * ((localSet (ZMod p)).card : ℝ) := by
        exact_mod_cast (by omega : p ≤ _)
      linarith
    have hN_pos : (0 : ℝ) < ((localSet (ZMod p)).card : ℝ) := by linarith
    have hD_pos : 0 < (localSet (ZMod p)).card := by exact_mod_cast hN_pos
    have _ : Finite (PGL(Fin 2, ZMod p)) :=
      Finite.of_surjective _ Matrix.ProjGenLinGroup.mk_surjective
    let _ : Fintype (PGL(Fin 2, ZMod p)) := Fintype.ofFinite _
    have hF2_bound : Matrix.trace (cliqueFrame S * cliqueFrame S) /
        ((localSet (ZMod p)).card : ℝ) ≤ 48 * Cr * (1 + Real.log (2 * Real.sqrt (p : ℝ))) := by
      have hF2 := tau_cliqueFrame_sq_le hq4 hA hn6 hD_pos hCr_pos.le
        (rich_on_option hCr (by omega) S hS_le)
      simp only [ZMod.card] at hF2
      have hp_div : (p : ℝ) / ((S.card : ℝ) ^ 2) ≤ 4 / 3 := by
        rw [div_le_iff₀ (by positivity)]
        have hsq : (3 / 4 : ℝ) * (p : ℝ) ≤ (S.card : ℝ) ^ 2 := by
          calc (3 / 4 : ℝ) * (p : ℝ) = ((Real.sqrt 3 / 2) * Real.sqrt (p : ℝ)) ^ 2 := by
                rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hp_pos.le]; ring
            _ ≤ (S.card : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hS_ge 2
        linarith
      have hlog_le : Real.log (S.card : ℝ) ≤ Real.log (2 * Real.sqrt (p : ℝ)) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < S.card)) hS_le
      have h1nn : 0 ≤ 1 + Real.log (S.card : ℝ) := by
        linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ S.card) : (1 : ℝ) ≤ S.card)]
      calc _ ≤ 36 * Cr * (4 / 3) * (1 + Real.log (2 * Real.sqrt (p : ℝ))) :=
            hF2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hp_div (by positivity))
              (by linarith) h1nn (by positivity))
        _ = 48 * Cr * (1 + Real.log (2 * Real.sqrt (p : ℝ))) := by ring
    have hE_bound : ((Finset.univ.filter fun j : localSet (ZMod p) =>
        h ≤ |(localX_isHermitian hq4).eigenvalues j|).card : ℝ) / ((localSet (ZMod p)).card : ℝ) ≤
        8 * Ch * (p : ℝ) ^ (-δ) := by
      have hout := hCh (ZMod p) hq4
      simp only [ZMod.card] at hout
      rw [show (p : ℝ) ^ (1 - δ) = (p : ℝ) * (p : ℝ) ^ (-δ) by
        rw [sub_eq_add_neg, Real.rpow_add hp_pos, Real.rpow_one]] at hout
      rw [div_le_iff₀ hN_pos]
      have hmul := mul_le_mul_of_nonneg_right
        (by linarith : (p : ℝ) ≤ 8 * ((localSet (ZMod p)).card : ℝ))
        (by positivity : 0 ≤ Ch * (p : ℝ) ^ (-δ))
      linarith
    have hF1 := tau_cliqueFrame hq4 hA (show 4 ≤ (insert none (A.image some)).card by
      change 4 ≤ S.card; omega) hD_pos
    have htrunc := (spectral_truncation_cliqueFrame hq4 S (h := h) (by positivity) hF1 hN_pos).1
    have hray := tau_cliqueFrame_mul_X hq4 S hS_clique (by omega)
    simp only [ZMod.card] at hray; rw [hray] at htrunc
    have hlog_nn : 0 ≤ 1 + Real.log (2 * Real.sqrt (p : ℝ)) := by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * Real.sqrt (p : ℝ) by linarith)]
    have hprod_le : (Matrix.trace (cliqueFrame S * cliqueFrame S) /
        ((localSet (ZMod p)).card : ℝ)) *
        (((Finset.univ.filter fun j : localSet (ZMod p) =>
          h ≤ |(localX_isHermitian hq4).eigenvalues j|).card : ℝ) /
            ((localSet (ZMod p)).card : ℝ)) ≤ (ε / 4) ^ 2 := by
      calc _ ≤ (48 * Cr * (1 + Real.log (2 * Real.sqrt (p : ℝ)))) * (8 * Ch * (p : ℝ) ^ (-δ)) :=
            mul_le_mul hF2_bound hE_bound (by positivity) (mul_nonneg (by positivity) hlog_nn)
        _ = B * ((1 + Real.log (2 * Real.sqrt (p : ℝ))) * (p : ℝ) ^ (-δ)) := by simp [B]; ring
        _ ≤ B * ((ε / 4) ^ 2 / B) := mul_le_mul_of_nonneg_left (hN1 p hpN1) (by positivity)
        _ = (ε / 4) ^ 2 := mul_div_cancel₀ _ (by positivity)
    have hsqrt_err : Real.sqrt _ ≤ ε / 4 :=
      (Real.sqrt_le_sqrt hprod_le).trans_eq (Real.sqrt_sq (by linarith))
    have h4_le : 4 / Real.sqrt (p : ℝ) ≤ ε / 4 := by
      have hp_big : (16 / ε) ^ 2 ≤ (p : ℝ) :=
        (Nat.le_ceil _).trans (by
          have h1 : Nat.ceil ((16 / ε) ^ 2) + 1 ≤ p := (le_max_right _ _).trans hN
          exact_mod_cast (by omega : Nat.ceil ((16 / ε) ^ 2) ≤ p))
      have hsq : 16 / ε ≤ Real.sqrt (p : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 16 / ε)]; exact Real.sqrt_le_sqrt hp_big
      rw [div_le_iff₀ hsqrt_pos]; linarith [(div_le_iff₀ hε).mp hsq]
    have hS_eq : ((S.card : ℝ) - 4) / Real.sqrt (p : ℝ) =
        (m : ℝ) / Real.sqrt (p : ℝ) - 3 / Real.sqrt (p : ℝ) := by rw [hS_card]; push_cast; ring
    have h3_le : 3 / Real.sqrt (p : ℝ) ≤ 4 / Real.sqrt (p : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) hsqrt_pos.le
    have hh_def : h = Real.sqrt 3 / 2 + ε / 2 := rfl
    linarith [htrunc, hsqrt_err, h4_le, h3_le, hh_def, hS_eq, hgt]

/-- Finite-`p` error assembly for `thm:second`: if `m / √p > c0` with `η = (3/4)(c0² - 2/3) > 0`,
`n = m + 1 ≥ 50`, `n ≤ 2 √p`, and `√n ≥ 30 / η`, then the lower bound exceeds `3/4 + η/2`. -/
private lemma secondMoment_lower_gt {m p : ℕ} {c0 η : ℝ} (hp : 0 < (p : ℝ))
    (hη : 0 < η) (hη_def : η = (3 / 4 : ℝ) * (c0 ^ 2 - 2 / 3)) (hc0_nn : 0 ≤ c0)
    (hgt : c0 < (m : ℝ) / Real.sqrt (p : ℝ)) (hm_le : (m : ℝ) ≤ Real.sqrt (p : ℝ))
    (hn_ge : (50 : ℝ) ≤ (m : ℝ) + 1) (_hn_le : (m : ℝ) + 1 ≤ 2 * Real.sqrt (p : ℝ))
    (hsqrt_n : 30 / η ≤ Real.sqrt ((m : ℝ) + 1)) :
    3 / 4 + η / 2 <
      (((m : ℝ) + 1) - 4) ^ 2 / (p : ℝ) +
        (1 / 4 : ℝ) * ((((m : ℝ) + 1) - 6) / ((m : ℝ) + 1)) ^ 3 *
          (1 - (((m : ℝ) + 1) - 1) ^ 2 / (p : ℝ)) -
        6 * Real.sqrt ((m : ℝ) + 1) / (((m : ℝ) + 1) - 3) := by
  set nR : ℝ := (m : ℝ) + 1
  have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp
  have hmain : 3 / 4 + η < (m : ℝ) ^ 2 / (p : ℝ) + (1 / 4 : ℝ) * (1 - (m : ℝ) ^ 2 / (p : ℝ)) := by
    have hsq : c0 ^ 2 < (m : ℝ) ^ 2 / (p : ℝ) := by
      rw [lt_div_iff₀ hp, ← Real.sq_sqrt hp.le, ← mul_pow]
      have h1 : c0 * Real.sqrt (p : ℝ) < (m : ℝ) := (lt_div_iff₀ hsqrt_pos).mp hgt
      nlinarith [mul_nonneg hc0_nn hsqrt_pos.le]
    linarith
  have herr1 : (m : ℝ) ^ 2 / (p : ℝ) - 6 / Real.sqrt (p : ℝ) ≤ (nR - 4) ^ 2 / (p : ℝ) := by
    have hle : (6 * (m : ℝ) - 9) / (p : ℝ) ≤ 6 / Real.sqrt (p : ℝ) := by
      rw [div_le_div_iff₀ hp hsqrt_pos]
      have hmp : (m : ℝ) * Real.sqrt (p : ℝ) ≤ (p : ℝ) :=
        (mul_le_mul_of_nonneg_right hm_le hsqrt_pos.le).trans_eq (Real.mul_self_sqrt hp.le)
      nlinarith
    have hsub : (m : ℝ) ^ 2 / (p : ℝ) - (nR - 4) ^ 2 / (p : ℝ) = (6 * (m : ℝ) - 9) / (p : ℝ) := by
      rw [← sub_div]; simp [nR]; ring
    linarith
  have herr2 : 1 - 18 / nR ≤ ((nR - 6) / nR) ^ 3 := by
    rw [show (nR - 6) / nR = 1 - 6 / nR by field_simp [show nR ≠ 0 by linarith]]
    set t := 6 / nR
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have : 1 - 3 * t ≤ (1 - t) ^ 3 := by nlinarith [sq_nonneg t]
    have : 3 * t = 18 / nR := by simp [t]; ring
    linarith
  have herr3 : 6 * Real.sqrt nR / (nR - 3) ≤ 7 / Real.sqrt nR := by
    rw [div_le_div_iff₀ (by linarith) (Real.sqrt_pos.mpr (by linarith))]
    nlinarith [Real.mul_self_sqrt (by linarith : 0 ≤ nR)]
  have herr4 : 6 / Real.sqrt (p : ℝ) ≤ 12 / nR := by
    rw [div_le_div_iff₀ hsqrt_pos (by linarith)]; linarith
  have herr5 : (12 + 5 : ℝ) / nR ≤ 3 / Real.sqrt nR := by
    have hsq7 : (7 : ℝ) ≤ Real.sqrt nR := by
      rw [show (7 : ℝ) = Real.sqrt 49 by
        rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    rw [div_le_div_iff₀ (by linarith) (Real.sqrt_pos.mpr (by linarith))]
    nlinarith [Real.mul_self_sqrt (by linarith : 0 ≤ nR)]
  have h1m2 : 0 ≤ 1 - (m : ℝ) ^ 2 / (p : ℝ) := by
    have hsq : (m : ℝ) ^ 2 ≤ (p : ℝ) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le 2).trans_eq (Real.sq_sqrt hp.le)
    linarith [(div_le_one hp).mpr hsq]
  have h1m2_le1 : 1 - (m : ℝ) ^ 2 / (p : ℝ) ≤ 1 := by
    linarith [show 0 ≤ (m : ℝ) ^ 2 / (p : ℝ) by positivity]
  have h10_le : 10 / Real.sqrt nR ≤ η / 3 := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by linarith)) (by norm_num)]
    linarith [(div_le_iff₀ hη).mp hsqrt_n]
  have hterm2 : (1 / 4 : ℝ) * (1 - (m : ℝ) ^ 2 / (p : ℝ)) - 5 / nR ≤
      (1 / 4 : ℝ) * ((nR - 6) / nR) ^ 3 * (1 - (m : ℝ) ^ 2 / (p : ℝ)) := by
    have h1 : (1 / 4 : ℝ) * (1 - 18 / nR) * (1 - (m : ℝ) ^ 2 / (p : ℝ)) ≤
        (1 / 4 : ℝ) * ((nR - 6) / nR) ^ 3 * (1 - (m : ℝ) ^ 2 / (p : ℝ)) := by gcongr
    have h2 : (1 / 4 : ℝ) * (18 / nR) * (1 - (m : ℝ) ^ 2 / (p : ℝ)) ≤ 5 / nR := by
      have : (1 / 4 : ℝ) * (18 / nR) * 1 ≤ 5 / nR := by
        rw [mul_one, show (1 / 4 : ℝ) * (18 / nR) = 4.5 / nR by ring]
        exact div_le_div_of_nonneg_right (by norm_num) (by linarith)
      nlinarith [show 0 ≤ (1 / 4 : ℝ) * (18 / nR) by positivity]
    linarith
  have hnR1 : (nR - 1) ^ 2 = (m : ℝ) ^ 2 := by simp [nR]
  have hadd1 : 12 / nR + 5 / nR = (12 + 5 : ℝ) / nR := by ring
  have hadd2 : 3 / Real.sqrt nR + 7 / Real.sqrt nR = 10 / Real.sqrt nR := by ring
  rw [hnR1]
  linarith

/-- Theorem 5.2 (`thm:second`):
Assuming `RichProjectivitiesStmt` and `NecklaceAtTwo`, `paleyCliqueConst ≤ √(2 / 3)`. -/
theorem paleyCliqueConst_le_sqrt_2_div_3_of_rich_and_neck
    (hrich : RichProjectivitiesStmt) (hneck : NecklaceAtTwo) :
    paleyCliqueConst ≤ ((Real.sqrt (2 / 3) : ℝ) : EReal) := by
  refine paleyCliqueConst_le_of_eventually_eps (Real.sqrt (2 / 3)) fun ε hε => ?_
  by_cases hbig : 1 ≤ Real.sqrt (2 / 3) + ε
  · refine ⟨5, fun p hp _ hp4 => ?_⟩
    exact (by
      have hle := paleyGraph_cliqueNum_le_sqrt (K := ZMod p) (by simpa [ZMod.card] using hp4)
      have hp_pos : (0 : ℝ) < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hp.out.pos)
      rw [div_le_iff₀ hp_pos, one_mul]; simpa [ZMod.card] using hle : _ ≤ (1 : ℝ)).trans hbig
  · push Not at hbig
    set c0 : ℝ := Real.sqrt (2 / 3) + ε
    have hc0_sq : 2 / 3 < c0 ^ 2 := by
      have h2 : (Real.sqrt (2 / 3)) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg (2 / 3)]
    set η : ℝ := (3 / 4 : ℝ) * (c0 ^ 2 - 2 / 3)
    have hη_pos : 0 < η := by positivity
    set hsq_t : ℝ := min (3 / 4 + η / 4) 1
    have hsq_gt : 3 / 4 < hsq_t := lt_min (by linarith) (by norm_num)
    set h : ℝ := Real.sqrt hsq_t
    have hh_sq : h ^ 2 = hsq_t := Real.sq_sqrt (by linarith)
    have hh1 : Real.sqrt 3 / 2 < h := by
      have h1 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 3, Real.sqrt_nonneg hsq_t]
    have hh2 : h ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (min_le_right _ _)
    rcases hrich with ⟨Cr, hCr_pos, hCr⟩
    rcases outlier_count_bound hneck hh1 hh2 with ⟨Ch, hCh_pos, hCh⟩
    set δ : ℝ := Real.arcosh (2 * h / Real.sqrt 3) / (3 * Real.log 3)
    have hδ_pos : 0 < δ := by
      have hrat : 1 < 2 * h / Real.sqrt 3 := by
        rw [one_lt_div (Real.sqrt_pos.mpr (by norm_num))]; linarith
      exact div_pos (Real.arcosh_pos hrat) (by positivity)
    let B : ℝ := 432 * Cr * Ch
    obtain ⟨N1, hN1⟩ := exists_nat_log_mul_rpow_neg_le hδ_pos
      (show 0 < (η / 4) ^ 2 / B by positivity)
    let K_err : ℝ := 60 / η
    let N0 : ℕ := max (max N1 10000) (Nat.ceil (K_err ^ 4) + 1)
    refine ⟨N0, fun p hp hN hp4 => ?_⟩
    have hp10000 : 10000 ≤ p := (le_max_right N1 10000).trans ((le_max_left _ _).trans hN)
    have hpN1 : N1 ≤ p := (le_max_left N1 10000).trans ((le_max_left _ _).trans hN)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hsqrt_pos : (0 : ℝ) < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
    set m : ℕ := SimpleGraph.cliqueNum (paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4))
    by_contra hgt; push Not at hgt
    obtain ⟨A, hA, hS_card, hS_clique⟩ := exists_projClique_of_paleyClique hp4 (m := m) rfl
    set S : Finset (Option (ZMod p)) := insert none (A.image some)
    have hm_le_sqrt : (m : ℝ) ≤ Real.sqrt (p : ℝ) := by
      simpa [ZMod.card] using
        paleyGraph_cliqueNum_le_sqrt (K := ZMod p) (by simpa [ZMod.card] using hp4)
    have hsqrt_ge100 : (100 : ℝ) ≤ Real.sqrt (p : ℝ) := by
      rw [show (100 : ℝ) = Real.sqrt 10000 by
        rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hp10000)
    have hS_ge : Real.sqrt (2 / 3) * Real.sqrt (p : ℝ) ≤ (S.card : ℝ) := by
      have hm_gt : c0 * Real.sqrt (p : ℝ) < (m : ℝ) := (lt_div_iff₀ hsqrt_pos).mp hgt
      rw [hS_card]; push_cast; nlinarith
    have hS_le : (S.card : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by rw [hS_card]; push_cast; linarith
    have hhalf_sqrt : (1 / 2 : ℝ) ≤ Real.sqrt (2 / 3) := by
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hn_ge50 : 50 ≤ S.card := by exact_mod_cast (by nlinarith : (50 : ℝ) ≤ (S.card : ℝ))
    have hq4 : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp4
    have hN_ge : (p : ℝ) / 8 ≤ ((localSet (ZMod p)).card : ℝ) := by
      have h4' : 4 * (localSet (ZMod p)).card = p - 5 := by
        simpa [ZMod.card] using four_mul_card_localSet hq4
      have hreal : (p : ℝ) ≤ 8 * ((localSet (ZMod p)).card : ℝ) := by
        exact_mod_cast (by omega : p ≤ _)
      linarith
    have hN_pos : (0 : ℝ) < ((localSet (ZMod p)).card : ℝ) := by linarith
    have hD_pos : 0 < (localSet (ZMod p)).card := by exact_mod_cast hN_pos
    have _ : Finite (PGL(Fin 2, ZMod p)) :=
      Finite.of_surjective _ Matrix.ProjGenLinGroup.mk_surjective
    let _ : Fintype (PGL(Fin 2, ZMod p)) := Fintype.ofFinite _
    have hF2_bound : Matrix.trace (cliqueFrame S * cliqueFrame S) /
        ((localSet (ZMod p)).card : ℝ) ≤ 54 * Cr * (1 + Real.log (2 * Real.sqrt (p : ℝ))) := by
      have hF2 := tau_cliqueFrame_sq_le hq4 hA (show 6 ≤ (insert none (A.image some)).card by
        change 6 ≤ S.card; omega) hD_pos hCr_pos.le
        (rich_on_option hCr (by omega) S hS_le)
      simp only [ZMod.card] at hF2
      have hp_div : (p : ℝ) / ((S.card : ℝ) ^ 2) ≤ 3 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have hsq : (2 / 3 : ℝ) * (p : ℝ) ≤ (S.card : ℝ) ^ 2 := by
          calc (2 / 3 : ℝ) * (p : ℝ) = (Real.sqrt (2 / 3) * Real.sqrt (p : ℝ)) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hp_pos.le]
            _ ≤ (S.card : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hS_ge 2
        linarith
      have hlog_le : Real.log (S.card : ℝ) ≤ Real.log (2 * Real.sqrt (p : ℝ)) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < S.card)) hS_le
      have h1nn : 0 ≤ 1 + Real.log (S.card : ℝ) := by
        linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ S.card) : (1 : ℝ) ≤ S.card)]
      calc _ ≤ 36 * Cr * (3 / 2) * (1 + Real.log (2 * Real.sqrt (p : ℝ))) :=
            hF2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hp_div (by positivity))
              (by linarith) h1nn (by positivity))
        _ = 54 * Cr * (1 + Real.log (2 * Real.sqrt (p : ℝ))) := by ring
    have hE_bound : ((Finset.univ.filter fun j : localSet (ZMod p) =>
        h ≤ |(localX_isHermitian hq4).eigenvalues j|).card : ℝ) / ((localSet (ZMod p)).card : ℝ) ≤
        8 * Ch * (p : ℝ) ^ (-δ) := by
      have hout := hCh (ZMod p) hq4
      simp only [ZMod.card] at hout
      rw [show (p : ℝ) ^ (1 - δ) = (p : ℝ) * (p : ℝ) ^ (-δ) by
        rw [sub_eq_add_neg, Real.rpow_add hp_pos, Real.rpow_one]] at hout
      rw [div_le_iff₀ hN_pos]
      have hmul := mul_le_mul_of_nonneg_right
        (by linarith : (p : ℝ) ≤ 8 * ((localSet (ZMod p)).card : ℝ))
        (by positivity : 0 ≤ Ch * (p : ℝ) ^ (-δ))
      linarith
    have hupper : Matrix.trace (cliqueFrame S * (localX (ZMod p) * localX (ZMod p))) /
        ((localSet (ZMod p)).card : ℝ) ≤ 3 / 4 + η / 2 := by
      have hF1 := tau_cliqueFrame hq4 hA (show 4 ≤ (insert none (A.image some)).card by
        change 4 ≤ S.card; omega) hD_pos
      have htrunc := (spectral_truncation_cliqueFrame hq4 S (h := h) (by positivity) hF1 hN_pos).2
      have hlog_nn : 0 ≤ 1 + Real.log (2 * Real.sqrt (p : ℝ)) := by
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * Real.sqrt (p : ℝ) by linarith)]
      have hprod_le : (Matrix.trace (cliqueFrame S * cliqueFrame S) /
          ((localSet (ZMod p)).card : ℝ)) *
          (((Finset.univ.filter fun j : localSet (ZMod p) =>
            h ≤ |(localX_isHermitian hq4).eigenvalues j|).card : ℝ) /
              ((localSet (ZMod p)).card : ℝ)) ≤ (η / 4) ^ 2 := by
        calc _ ≤ (54 * Cr * (1 + Real.log (2 * Real.sqrt (p : ℝ)))) * (8 * Ch * (p : ℝ) ^ (-δ)) :=
              mul_le_mul hF2_bound hE_bound (by positivity) (mul_nonneg (by positivity) hlog_nn)
          _ = B * ((1 + Real.log (2 * Real.sqrt (p : ℝ))) * (p : ℝ) ^ (-δ)) := by simp [B]; ring
          _ ≤ B * ((η / 4) ^ 2 / B) := mul_le_mul_of_nonneg_left (hN1 p hpN1) (by positivity)
          _ = (η / 4) ^ 2 := mul_div_cancel₀ _ (by positivity)
      have hsqrt_err : Real.sqrt _ ≤ η / 4 :=
        (Real.sqrt_le_sqrt hprod_le).trans_eq (Real.sqrt_sq (by linarith))
      have hh2_le : h ^ 2 ≤ 3 / 4 + η / 4 := by rw [hh_sq]; exact min_le_left _ _
      linarith
    have hlower := tau_cliqueFrame_mul_X_sq_ge hq4 S hS_clique (by omega)
    simp only [ZMod.card, hS_card, Nat.cast_add, Nat.cast_one] at hlower
    have hsqrt_n_ge : 30 / η ≤ Real.sqrt ((m : ℝ) + 1) := by
      have hp_big : (K_err ^ 2) ^ 2 ≤ (p : ℝ) := by
        have h1 : Nat.ceil (K_err ^ 4) + 1 ≤ p := (le_max_right _ _).trans hN
        have h2 : K_err ^ 4 ≤ (p : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (by omega : _ ≤ p))
        linarith [show (K_err ^ 2) ^ 2 = K_err ^ 4 by ring]
      have hsq1 : K_err ^ 2 ≤ Real.sqrt (p : ℝ) := by
        rw [← Real.sqrt_sq (sq_nonneg K_err)]; exact Real.sqrt_le_sqrt hp_big
      have hsq2 : (K_err / 2) ^ 2 ≤ (m : ℝ) + 1 := by
        have hS' : (m : ℝ) + 1 = (S.card : ℝ) := by rw [hS_card]; push_cast; rfl
        nlinarith [hS_ge, hS', hhalf_sqrt, Real.sqrt_nonneg (p : ℝ)]
      have hsq3 : K_err / 2 ≤ Real.sqrt ((m : ℝ) + 1) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ K_err / 2)]; exact Real.sqrt_le_sqrt hsq2
      linarith [show K_err / 2 = 30 / η by simp [K_err]; ring]
    have hstrict := secondMoment_lower_gt hp_pos hη_pos rfl (by positivity) hgt hm_le_sqrt
      (by rw [← Nat.cast_one, ← Nat.cast_add, ← hS_card]; exact_mod_cast hn_ge50)
      (by rw [← Nat.cast_one, ← Nat.cast_add, ← hS_card]; exact hS_le) hsqrt_n_ge
    linarith

/-- Theorem 4.2 (`thm:firstmoment`) using the unconditionally proved `Paley.rich_projectivities`,
depending only on `NecklaceAtTwo`. -/
theorem paleyCliqueConst_le_sqrt3_div_2_of_neck (hneck : NecklaceAtTwo) :
    paleyCliqueConst ≤ ((Real.sqrt 3 / 2 : ℝ) : EReal) :=
  paleyCliqueConst_le_sqrt3_div_2_of_rich_and_neck Paley.rich_projectivities hneck

/-- Theorem 5.2 (`thm:second`) using the unconditionally proved `Paley.rich_projectivities`,
depending only on `NecklaceAtTwo`. -/
theorem paleyCliqueConst_le_sqrt_2_div_3_of_neck (hneck : NecklaceAtTwo) :
    paleyCliqueConst ≤ ((Real.sqrt (2 / 3) : ℝ) : EReal) :=
  paleyCliqueConst_le_sqrt_2_div_3_of_rich_and_neck Paley.rich_projectivities hneck

end FirstAndSecondMoment

end Paley.Spectral

end
