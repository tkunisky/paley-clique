/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.CliqueFrameArithmeticBridge
public import Paley.Spectral.FirstSecondMoment
public import Paley.Frozen.Theorems.RichProjectivities
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# The clique-frame second moment from `thm:rich`

This module proves the frame estimate `τ(F²) = O(log p)` of `lem:frame` 
unconditionally, from the sealed rich-projectivity bound `Paley.rich_projectivities`
(`thm:rich`), for every projective clique of the Paley graph, and removes the frame field
from the chart moment bounds of `Paley.FreeProb.CliqueFrameArithmeticBridge`.

* `inner_cliqueChartVec_of_projClique`, `tau_cliqueFrame_sq_eq_of_projClique` and
 `tau_cliqueFrame_sq_le_of_projClique` extend the exact formula
 `τ(F²) = N (E₅ + E₄) / ((n)₃² (n - 3)²)` and its rich-projectivity bound from cliques
 `A ∪ {∞}` (`Spectral.tau_cliqueFrame_sq_le`) to every projective clique `S`, which is the form
 carried by `PrimeCliqueSeq`.
* `card_projClique_le_two_sqrt`: `|S| ≤ 2 √q`, from `(n - 1)² ≤ q` (`eq:outside`), so that
 `thm:rich` applies.
* `tau_cliqueFrame_sq_le_rich` and `tau_cliqueFrame_sq_le_unconditional`: for every `c > 0` there
 is `C` with `τ_p(F_S²) ≤ C log p` for every projective clique with `6 ≤ |S|` and
 `|S| ≥ c √p`, with no hypothesis beyond `p` prime and `p ≡ 1 (mod 4)`.
* `chartMomentBounds_frame_of_ratio` discharges the frame field of `ChartMomentBounds` along
 every prime clique sequence of positive limiting ratio, and `ChartWordMomentBounds` is what
 remains. `paleyCliqueConst_lt_63299_of_word_moments` (Row 11) and
 `paleyCliqueConst_lt_65785_of_word_moments` (Row 9, undilated) assume only the word moment
 bounds.

## Row 9 and the cubic comparison space

`CliqueFrameMatching` ties the vertex letter `a(Z)` of the comparison space to the undilated
clique-frame trace `vertexTrace k a = τ(F a(V))`. On the cubic comparison space `Z` has law
`cubicLaw`, which lives on `{1 ≤ |t| ≤ 2}`. Section 5 shows that this forces, for any matrix
frames whatever (dilated by `Φ_p` or not) with moment bounds and this matching, that the first
marginal of the limiting face law integrates every vertex function vanishing on
`{1 ≤ |t| ≤ 2}` to zero (`integral_faceMarginal_eq_zero_of_cubic_matching`). So the Row 9
hypotheses can be met only along clique sequences whose limiting face values avoid `(-1, 1)`.
The dilation of `lem:lift` matches `a(Z)` with `τ(F (J a)(V))` for the fiber average `J`, not
with `τ(F a(V))`, so it cannot satisfy `CliqueFrameMatching` as stated. A dilated Row 9 needs a
lifted matching interface, with the lifted face law `Z_i ∼ J_{V_i}` of `thm:faces`.
-/
@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Paley.FreeProb.CliqueFrameSecondMoment

open MeasureTheory Filter Topology Set
open Paley.Spectral Paley.Basic Paley.Incidence
open scoped LinearAlgebra.Projectivization Matrix MatrixGroups Pointwise

/-! ## Section 1: `lem:frame` for arbitrary projective cliques -/

section ProjectiveClique

/-- Inner product of two clique chart vectors: `⟨v_T, v_{T'}⟩ = (r_g - 3) / (n - 3)` where
`g = g_{T'}⁻¹ * g_T` and `r_g = |S ∩ g • S|`. -/
theorem inner_cliqueChartVec_of_projClique {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) {S : Finset (Option K)}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1)
    {T T' : Option K × Option K × Option K}
    (hT : T ∈ orderedTriples S)
    (hT' : T' ∈ orderedTriples S) :
    let hTf := (Finset.mem_filter.mp hT).2
    let hT'f := (Finset.mem_filter.mp hT').2
    let g := (tripleChart hT'f.1 hT'f.2.1 hT'f.2.2)⁻¹ * tripleChart hTf.1 hTf.2.1 hTf.2.2
    ∑ x : localSet K, cliqueChartVec S T x * cliqueChartVec S T' x =
      (((S ∩ S.image (pgl2Act g)).card - 3 : ℕ) : ℝ) / ((S.card - 3 : ℕ) : ℝ) := by
  dsimp only
  have hTf := Finset.mem_filter.mp hT
  have hT'f := Finset.mem_filter.mp hT'
  have hTmem := Finset.mem_product.mp hTf.1
  have hTmem2 := Finset.mem_product.mp hTmem.2
  have hT'mem := Finset.mem_product.mp hT'f.1
  have hT'mem2 := Finset.mem_product.mp hT'mem.2
  let gT := tripleChart hTf.2.1 hTf.2.2.1 hTf.2.2.2
  let gT' := tripleChart hT'f.2.1 hT'f.2.2.1 hT'f.2.2.2
  have hgT := tripleChart_spec hTf.2.1 hTf.2.2.1 hTf.2.2.2
  have hgT' := tripleChart_spec hT'f.2.1 hT'f.2.2.1 hT'f.2.2.2
  let g := gT'⁻¹ * gT
  have hg_T0 : pgl2Act g T.1 = T'.1 := by
    apply (pgl2Act_bijective gT').1
    rw [← pgl2Act_mul, show gT' * g = gT by simp [g], hgT.1, hgT'.1]
  have hg_T1 : pgl2Act g T.2.1 = T'.2.1 := by
    apply (pgl2Act_bijective gT').1
    rw [← pgl2Act_mul, show gT' * g = gT by simp [g], hgT.2.1, hgT'.2.1]
  have hg_T2 : pgl2Act g T.2.2 = T'.2.2 := by
    apply (pgl2Act_bijective gT').1
    rw [← pgl2Act_mul, show gT' * g = gT by simp [g], hgT.2.2, hgT'.2.2]
  let rem := S \ {T.1, T.2.1, T.2.2}
  let rem' := S \ {T'.1, T'.2.1, T'.2.2}
  have hcommon : (Finset.univ.filter (fun x : localSet K =>
      pgl2Act gT⁻¹ (some x.val) ∈ rem ∧ pgl2Act gT'⁻¹ (some x.val) ∈ rem')).card =
      (S ∩ S.image (pgl2Act g)).card - 3 := by
    have hsub3 : ({T'.1, T'.2.1, T'.2.2} : Finset (Option K)) ⊆ S ∩ S.image (pgl2Act g) := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hT'mem.1, Finset.mem_image.mpr ⟨T.1, hTmem.1, hg_T0⟩⟩
      · exact Finset.mem_inter.mpr ⟨hT'mem2.1, Finset.mem_image.mpr ⟨T.2.1, hTmem2.1, hg_T1⟩⟩
      · exact Finset.mem_inter.mpr ⟨hT'mem2.2, Finset.mem_image.mpr ⟨T.2.2, hTmem2.2, hg_T2⟩⟩
    have hcard3 : ({T'.1, T'.2.1, T'.2.2} : Finset (Option K)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hT'f.2.1, hT'f.2.2.1]),
        Finset.card_insert_of_notMem (by simp [hT'f.2.2.2]), Finset.card_singleton]
    rw [← hcard3, ← Finset.inter_eq_left.mpr hsub3, ← Finset.card_sdiff]
    refine Finset.card_bij (fun x _ => pgl2Act gT'⁻¹ (some x.val)) ?_ ?_ ?_
    · intro x hx
      rcases (Finset.mem_filter.mp hx).2 with ⟨hx1, hx2⟩
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hx2).1, ?_⟩,
        (Finset.mem_sdiff.mp hx2).2⟩
      refine Finset.mem_image.mpr ⟨pgl2Act gT⁻¹ (some x.val), (Finset.mem_sdiff.mp hx1).1, ?_⟩
      rw [← pgl2Act_mul, show g * gT⁻¹ = gT'⁻¹ by simp [g]]
    · intro x₁ _ x₂ _ heq
      exact Subtype.ext (Option.some.inj ((pgl2Act_bijective gT'⁻¹).1 heq))
    · intro v hv
      have hv_inter := (Finset.mem_sdiff.mp hv).1
      have hv_not := (Finset.mem_sdiff.mp hv).2
      have hvS : v ∈ S := (Finset.mem_inter.mp hv_inter).1
      obtain ⟨u, huS, hguv⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv_inter).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv_not
      obtain ⟨x, hxD, hgv⟩ := projConfR_maps_to_localSet hq hgT'.1 hgT'.2.1 hgT'.2.2
        (hS _ hT'mem.1 _ hT'mem2.1 hT'f.2.1) (hS _ hT'mem.1 _ hT'mem2.2 hT'f.2.2.1)
        (hS _ hT'mem2.1 _ hT'mem2.2 hT'f.2.2.2) (hS _ hT'mem.1 _ hvS (Ne.symm hv_not.1))
        (hS _ hT'mem2.1 _ hvS (Ne.symm hv_not.2.1)) (hS _ hT'mem2.2 _ hvS (Ne.symm hv_not.2.2))
      have hv_back : pgl2Act gT'⁻¹ (some x) = v := by
        rw [← hgv, ← pgl2Act_mul, inv_mul_cancel, pgl2Act_one]
      have hu_back : pgl2Act gT⁻¹ (some x) = u := by
        have hgu : pgl2Act gT u = some x := by
          rw [← hgv, ← hguv, ← pgl2Act_mul, show gT' * g = gT by simp [g]]
        rw [← hgu, ← pgl2Act_mul, inv_mul_cancel, pgl2Act_one]
      have hu_not : u ∉ ({T.1, T.2.1, T.2.2} : Finset (Option K)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, ?_, ?_⟩
        · rintro rfl; exact hv_not.1 (hguv.symm.trans hg_T0)
        · rintro rfl; exact hv_not.2.1 (hguv.symm.trans hg_T1)
        · rintro rfl; exact hv_not.2.2 (hguv.symm.trans hg_T2)
      refine ⟨⟨x, hxD⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hv_back⟩
      · rw [hu_back]; exact Finset.mem_sdiff.mpr ⟨huS, hu_not⟩
      · rw [hv_back]; exact Finset.mem_sdiff.mpr ⟨hvS, (Finset.mem_sdiff.mp hv).2⟩
  have hterm : ∀ x : localSet K, cliqueChartVec S T x * cliqueChartVec S T' x =
      if pgl2Act gT⁻¹ (some x.val) ∈ rem ∧ pgl2Act gT'⁻¹ (some x.val) ∈ rem' then
        ((S.card - 3 : ℕ) : ℝ)⁻¹
      else 0 := by
    intro x
    unfold cliqueChartVec
    rw [dite_eq_left hT, dite_eq_left hT']
    change (if pgl2Act gT⁻¹ (some x.val) ∈ rem then (Real.sqrt ((S.card - 3 : ℕ) : ℝ))⁻¹ else 0) *
        (if pgl2Act gT'⁻¹ (some x.val) ∈ rem' then (Real.sqrt ((S.card - 3 : ℕ) : ℝ))⁻¹ else 0) = _
    by_cases h1 : pgl2Act gT⁻¹ (some x.val) ∈ rem
    · by_cases h2 : pgl2Act gT'⁻¹ (some x.val) ∈ rem'
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩, ← sq, inv_pow,
          Real.sq_sqrt (Nat.cast_nonneg _)]
      · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h => h2 h.2), mul_zero]
    · simp [h1]
  rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, hcommon, nsmul_eq_mul, div_eq_mul_inv]


/-- Exact trace-of-square formula in `lem:frame` :
`τ(F²) = N (E_5 + E_4) / ((n)_3^2 (n - 3)^2)`. -/
theorem tau_cliqueFrame_sq_eq_of_projClique {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype (PGL(Fin 2, K))]
    (hq : Fintype.card K % 4 = 1) {S : Finset (Option K)}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1)
    (hcard : 4 ≤ S.card) (hD : 0 < (localSet K).card) :
    let r : PGL(Fin 2, K) → ℕ := fun g => (S ∩ S.image (pgl2Act g)).card
    ((cliqueFrame S * cliqueFrame S).trace / ((localSet K).card : ℝ)) =
      ((localSet K).card : ℝ) *
          (∑ g : PGL(Fin 2, K),
            ((Nat.descFactorial (r g) 5 : ℝ) + (Nat.descFactorial (r g) 4 : ℝ))) /
        (((Nat.descFactorial S.card 3 : ℝ) ^ 2) * (((S.card - 3 : ℕ) : ℝ) ^ 2)) := by
  classical
  dsimp only
  let r : PGL(Fin 2, K) → ℕ := fun g => (S ∩ S.image (pgl2Act g)).card
  have hDpos : ((localSet K).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD)
  have hTcard : (orderedTriples S).card = Nat.descFactorial S.card 3 := card_orderedTriples S
  have hScard4 : 4 ≤ S.card := hcard
  have hTpos : ((orderedTriples S).card : ℝ) ≠ 0 := by
    rw [hTcard]; exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.descFactorial_pos.mpr (by omega)))
  -- Step 1: Expand `Tr(F²) = (N / |Triples|)^2 * ∑_{T, T'} ⟨v_T, v_{T'}⟩^2`.
  have htr_sq : (cliqueFrame S * cliqueFrame S).trace =
      (((localSet K).card : ℝ) / ((orderedTriples S).card : ℝ)) ^ 2 *
        ∑ T ∈ orderedTriples S, ∑ T' ∈ orderedTriples S,
          (∑ x : localSet K, cliqueChartVec S T x * cliqueChartVec S T' x) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, cliqueFrame]
    have hterm : ∀ x y : localSet K,
        (((localSet K).card : ℝ) / ((orderedTriples S).card : ℝ) *
            ∑ T ∈ orderedTriples S, cliqueChartVec S T x * cliqueChartVec S T y) *
          (((localSet K).card : ℝ) / ((orderedTriples S).card : ℝ) *
            ∑ T' ∈ orderedTriples S, cliqueChartVec S T' y * cliqueChartVec S T' x) =
        (((localSet K).card : ℝ) / ((orderedTriples S).card : ℝ)) ^ 2 *
          ∑ T ∈ orderedTriples S, ∑ T' ∈ orderedTriples S,
            (cliqueChartVec S T x * cliqueChartVec S T' x) *
              (cliqueChartVec S T y * cliqueChartVec S T' y) := by
      intro x y
      rw [show ∀ a b d : ℝ, (a * b) * (a * d) = a ^ 2 * (b * d) by intros; ring,
        Finset.sum_mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun T _ => Finset.sum_congr rfl (fun T' _ => by ring))
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    calc ∑ x : localSet K, ∑ y : localSet K, ∑ T ∈ orderedTriples S, ∑ T' ∈ orderedTriples S,
            (cliqueChartVec S T x * cliqueChartVec S T' x) *
              (cliqueChartVec S T y * cliqueChartVec S T' y)
        = ∑ x : localSet K, ∑ T ∈ orderedTriples S, ∑ T' ∈ orderedTriples S,
            ∑ y : localSet K,
              (cliqueChartVec S T x * cliqueChartVec S T' x) *
                (cliqueChartVec S T y * cliqueChartVec S T' y) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun T _ => Finset.sum_comm)
      _ = ∑ T ∈ orderedTriples S, ∑ T' ∈ orderedTriples S,
            ∑ x : localSet K, ∑ y : localSet K,
              (cliqueChartVec S T x * cliqueChartVec S T' x) *
                (cliqueChartVec S T y * cliqueChartVec S T' y) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun T _ => Finset.sum_comm)
      _ = ∑ T ∈ orderedTriples S, ∑ T' ∈ orderedTriples S,
            (∑ x : localSet K, cliqueChartVec S T x * cliqueChartVec S T' x) ^ 2 := by
          refine Finset.sum_congr rfl (fun T _ => Finset.sum_congr rfl (fun T' _ => ?_))
          rw [sq, Finset.sum_mul_sum]
  -- Step 2: Group `(T, T')` by relative map `g = g_{T'}⁻¹ * g_T`: fiber size is `(r g)_3`.
  let relMap : (Option K × Option K × Option K) × (Option K × Option K × Option K) →
      PGL(Fin 2, K) := fun p =>
    if h : p.1 ∈ orderedTriples S ∧ p.2 ∈ orderedTriples S then
      let h1 := (Finset.mem_filter.mp h.1).2
      let h2 := (Finset.mem_filter.mp h.2).2
      (tripleChart h2.1 h2.2.1 h2.2.2)⁻¹ * tripleChart h1.1 h1.2.1 h1.2.2
    else 1
  have hfiber : ∀ g : PGL(Fin 2, K),
      ((orderedTriples S ×ˢ orderedTriples S).filter (fun p => relMap p = g)).card =
        Nat.descFactorial (r g) 3 := by
    intro g
    rw [← card_orderedTriples (S ∩ S.image (pgl2Act g))]
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro ⟨T, T'⟩ hp
      have hp' := Finset.mem_filter.mp hp; have hmem := Finset.mem_product.mp hp'.1
      have hT := hmem.1; have hT' := hmem.2
      have hTf := Finset.mem_filter.mp hT; have hT'f := Finset.mem_filter.mp hT'
      have hTmem := Finset.mem_product.mp hTf.1; have hTmem2 := Finset.mem_product.mp hTmem.2
      have hT'mem := Finset.mem_product.mp hT'f.1; have hT'mem2 := Finset.mem_product.mp hT'mem.2
      have hrel : (tripleChart hT'f.2.1 hT'f.2.2.1 hT'f.2.2.2)⁻¹ *
          tripleChart hTf.2.1 hTf.2.2.1 hTf.2.2.2 = g := by
        simpa [relMap, hT, hT'] using hp'.2
      have hgT := tripleChart_spec hTf.2.1 hTf.2.2.1 hTf.2.2.2
      have hgT' := tripleChart_spec hT'f.2.1 hT'f.2.2.1 hT'f.2.2.2
      have h0 : pgl2Act g T.1 = T'.1 := by
        apply (pgl2Act_bijective (tripleChart hT'f.2.1 hT'f.2.2.1 hT'f.2.2.2)).1
        rw [← pgl2Act_mul, ← hrel, mul_inv_cancel_left, hgT.1, hgT'.1]
      have h1 : pgl2Act g T.2.1 = T'.2.1 := by
        apply (pgl2Act_bijective (tripleChart hT'f.2.1 hT'f.2.2.1 hT'f.2.2.2)).1
        rw [← pgl2Act_mul, ← hrel, mul_inv_cancel_left, hgT.2.1, hgT'.2.1]
      have h2 : pgl2Act g T.2.2 = T'.2.2 := by
        apply (pgl2Act_bijective (tripleChart hT'f.2.1 hT'f.2.2.1 hT'f.2.2.2)).1
        rw [← pgl2Act_mul, ← hrel, mul_inv_cancel_left, hgT.2.2, hgT'.2.2]
      simp only [orderedTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_inter]
      refine ⟨⟨⟨hT'mem.1, Finset.mem_image.mpr ⟨T.1, hTmem.1, h0⟩⟩,
        ⟨hT'mem2.1, Finset.mem_image.mpr ⟨T.2.1, hTmem2.1, h1⟩⟩,
        ⟨hT'mem2.2, Finset.mem_image.mpr ⟨T.2.2, hTmem2.2, h2⟩⟩⟩, hT'f.2⟩
    · intro ⟨T₁, T'₁⟩ h1 ⟨T₂, T'₂⟩ h2 heq
      dsimp only at heq
      subst heq
      have hf1 := Finset.mem_filter.mp h1
      have hf2 := Finset.mem_filter.mp h2
      have hm1 := Finset.mem_product.mp hf1.1
      have hm2 := Finset.mem_product.mp hf2.1
      have hT1f := Finset.mem_filter.mp hm1.1
      have hT2f := Finset.mem_filter.mp hm2.1
      have hT'f := Finset.mem_filter.mp hm1.2
      have hrel1 : (tripleChart hT'f.2.1 hT'f.2.2.1 hT'f.2.2.2)⁻¹ *
          tripleChart hT1f.2.1 hT1f.2.2.1 hT1f.2.2.2 = g := by
        simpa [relMap, hm1.1, hm1.2] using hf1.2
      have hrel2 : (tripleChart hT'f.2.1 hT'f.2.2.1 hT'f.2.2.2)⁻¹ *
          tripleChart hT2f.2.1 hT2f.2.2.1 hT2f.2.2.2 = g := by
        simpa [relMap, hm2.1, hm1.2] using hf2.2
      have hchart_eq : tripleChart hT1f.2.1 hT1f.2.2.1 hT1f.2.2.2 =
          tripleChart hT2f.2.1 hT2f.2.2.1 hT2f.2.2.2 :=
        mul_left_cancel (hrel1.trans hrel2.symm)
      have hsp1 := tripleChart_spec hT1f.2.1 hT1f.2.2.1 hT1f.2.2.2
      have hsp2 := tripleChart_spec hT2f.2.1 hT2f.2.2.1 hT2f.2.2.2
      rw [hchart_eq] at hsp1
      have e0 := (pgl2Act_bijective _).1 (hsp1.1.trans hsp2.1.symm)
      have e1 := (pgl2Act_bijective _).1 (hsp1.2.1.trans hsp2.2.1.symm)
      have e2 := (pgl2Act_bijective _).1 (hsp1.2.2.trans hsp2.2.2.symm)
      exact Prod.ext (Prod.ext e0 (Prod.ext e1 e2)) rfl
    · intro T' hT'
      have hT'f := Finset.mem_filter.mp hT'
      have hT'm := Finset.mem_product.mp hT'f.1
      have hT'm2 := Finset.mem_product.mp hT'm.2
      have hT'_S : T' ∈ orderedTriples S := by
        simp only [orderedTriples, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨(Finset.mem_inter.mp hT'm.1).1, (Finset.mem_inter.mp hT'm2.1).1,
          (Finset.mem_inter.mp hT'm2.2).1⟩, hT'f.2⟩
      let T : Option K × Option K × Option K :=
        (pgl2Act g⁻¹ T'.1, pgl2Act g⁻¹ T'.2.1, pgl2Act g⁻¹ T'.2.2)
      have hT_S : T ∈ orderedTriples S := by
        have hmem_inv : ∀ u ∈ S ∩ S.image (pgl2Act g), pgl2Act g⁻¹ u ∈ S := by
          intro u hu
          obtain ⟨v, hvS, hgv⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hu).2
          rwa [← hgv, ← pgl2Act_mul, inv_mul_cancel, pgl2Act_one]
        simp only [orderedTriples, Finset.mem_filter, Finset.mem_product, T]
        exact ⟨⟨hmem_inv _ hT'm.1, hmem_inv _ hT'm2.1, hmem_inv _ hT'm2.2⟩,
          fun h => hT'f.2.1 ((pgl2Act_bijective g⁻¹).1 h),
          fun h => hT'f.2.2.1 ((pgl2Act_bijective g⁻¹).1 h),
          fun h => hT'f.2.2.2 ((pgl2Act_bijective g⁻¹).1 h)⟩
      refine ⟨(T, T'), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hT_S, hT'_S⟩, ?_⟩, rfl⟩
      simp only [relMap, dite_eq_left (And.intro hT_S hT'_S)]
      have hTf := (Finset.mem_filter.mp hT_S).2
      have hT'f' := (Finset.mem_filter.mp hT'_S).2
      have hspT := tripleChart_spec hTf.1 hTf.2.1 hTf.2.2
      have hspT' := tripleChart_spec hT'f'.1 hT'f'.2.1 hT'f'.2.2
      have hmul_eq : tripleChart hT'f'.1 hT'f'.2.1 hT'f'.2.2 * g =
          tripleChart hTf.1 hTf.2.1 hTf.2.2 := by
        apply pgl2Act_eq_of_eq_three hTf.1 hTf.2.1 hTf.2.2
        · rw [pgl2Act_mul, hspT.1]; simp only [T, ← pgl2Act_mul, mul_inv_cancel, pgl2Act_one,
            hspT'.1]
        · rw [pgl2Act_mul, hspT.2.1]; simp only [T, ← pgl2Act_mul, mul_inv_cancel, pgl2Act_one,
            hspT'.2.1]
        · rw [pgl2Act_mul, hspT.2.2]; simp only [T, ← pgl2Act_mul, mul_inv_cancel, pgl2Act_one,
            hspT'.2.2]
      rw [← hmul_eq, inv_mul_cancel_left]
  -- Step 3: Substitute `inner_cliqueChartVec`, partition by `relMap`.
  have hsum_pairs : ∑ T ∈ orderedTriples S, ∑ T' ∈ orderedTriples S,
        (∑ x : localSet K, cliqueChartVec S T x * cliqueChartVec S T' x) ^ 2 =
      (∑ g : PGL(Fin 2, K),
          ((Nat.descFactorial (r g) 5 : ℝ) + (Nat.descFactorial (r g) 4 : ℝ))) /
        (((S.card - 3 : ℕ) : ℝ) ^ 2) := by
    rw [← Finset.sum_product']
    have hrew : ∀ p ∈ orderedTriples S ×ˢ orderedTriples S,
        (∑ x : localSet K, cliqueChartVec S p.1 x * cliqueChartVec S p.2 x) ^ 2 =
          (((r (relMap p) - 3 : ℕ) : ℝ) / ((S.card - 3 : ℕ) : ℝ)) ^ 2 := by
      intro p hp
      have hm := Finset.mem_product.mp hp
      have hinner := inner_cliqueChartVec_of_projClique hq hS hm.1 hm.2
      simp only [relMap, dite_eq_left hm]; rw [hinner]
    rw [Finset.sum_congr rfl hrew,
      ← Finset.sum_fiberwise_of_maps_to (g := relMap) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
    have hfib_sum : ∀ g ∈ (Finset.univ : Finset (PGL(Fin 2, K))),
        ∑ p ∈ (orderedTriples S ×ˢ orderedTriples S).filter (fun p => relMap p = g),
          (((r (relMap p) - 3 : ℕ) : ℝ) / ((S.card - 3 : ℕ) : ℝ)) ^ 2 =
        ((Nat.descFactorial (r g) 5 : ℝ) + (Nat.descFactorial (r g) 4 : ℝ)) /
          (((S.card - 3 : ℕ) : ℝ) ^ 2) := by
      intro g _
      have hconst : ∀ p ∈ (orderedTriples S ×ˢ orderedTriples S).filter (fun p => relMap p = g),
          (((r (relMap p) - 3 : ℕ) : ℝ) / ((S.card - 3 : ℕ) : ℝ)) ^ 2 =
            (((r g - 3 : ℕ) : ℝ) / ((S.card - 3 : ℕ) : ℝ)) ^ 2 := by
        intro p hp; rw [(Finset.mem_filter.mp hp).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfiber g, nsmul_eq_mul, div_pow]
      have hid : (Nat.descFactorial (r g) 3 : ℝ) * ((r g - 3 : ℕ) : ℝ) ^ 2 =
          (Nat.descFactorial (r g) 5 : ℝ) + (Nat.descFactorial (r g) 4 : ℝ) := by
        exact_mod_cast descFactorial_three_mul_sq (r g)
      rw [mul_div_assoc', hid]
    rw [Finset.sum_congr rfl hfib_sum, ← Finset.sum_div]
  rw [htr_sq, hsum_pairs, hTcard]
  field_simp [hDpos, show (Nat.descFactorial S.card 3 : ℝ) ≠ 0 by rwa [← hTcard]]
  rfl

/-- Quantitative frame bound (`lem:frame`): given the `k`-rich
projectivities bound with constant `C ≥ 0` for a projective clique `S` with `n = |S| ≥ 6`,
`τ(F²) ≤ 36 * C * (q / n^2) * (1 + log n)`. -/
theorem tau_cliqueFrame_sq_le_of_projClique {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype (PGL(Fin 2, K))]
    (hq : Fintype.card K % 4 = 1) {S : Finset (Option K)}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1)
    (hcard : 6 ≤ S.card) (hD : 0 < (localSet K).card)
    {C : ℝ} (hC : 0 ≤ C)
    (hrich : ∀ k : ℕ, 3 ≤ k → k ≤ S.card →
      (((Finset.univ.filter (fun g : PGL(Fin 2, K) =>
          k ≤ (S ∩
            S.image (pgl2Act g)).card)).card : ℝ)) ≤
        C * (S.card : ℝ) ^ 6 / (k : ℝ) ^ 5) :
    ((cliqueFrame S * cliqueFrame S).trace / ((localSet K).card : ℝ)) ≤
      36 * C * ((Fintype.card K : ℝ) / ((S.card : ℝ) ^ 2)) *
        (1 + Real.log (S.card : ℝ)) := by
  classical
  let n := S.card
  let r : PGL(Fin 2, K) → ℕ := fun g => (S ∩ S.image (pgl2Act g)).card
  have hn6 : 6 ≤ n := hcard
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hrmom := sum_descFactorial_four_five_le (r := r) (n := n) hC (by omega)
    (fun g => Finset.card_le_card Finset.inter_subset_left) hrich
  have hE_sum : (∑ g : PGL(Fin 2, K),
        ((Nat.descFactorial (r g) 5 : ℝ) + (Nat.descFactorial (r g) 4 : ℝ))) ≤
      9 * C * (n : ℝ) ^ 6 * (1 + Real.log (n : ℝ)) := by
    rw [Finset.sum_add_distrib]
    have hlog_nonneg : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hCn6 : 0 ≤ C * (n : ℝ) ^ 6 := by positivity
    nlinarith [hrmom.1, hrmom.2]
  have hN_le : ((localSet K).card : ℝ) ≤ (Fintype.card K : ℝ) / 4 := by
    have h4 := four_mul_card_localSet hq
    have h4R : 4 * ((localSet K).card : ℝ) ≤ (Fintype.card K : ℝ) := by
      exact_mod_cast (by omega : 4 * (localSet K).card ≤ Fintype.card K)
    linarith
  have hden_ge : (n : ℝ) ^ 8 / 16 ≤
      ((Nat.descFactorial n 3 : ℝ) ^ 2) * (((n - 3 : ℕ) : ℝ) ^ 2) := by
    have h4 : (n : ℝ) ^ 4 ≤ 4 * ((Nat.descFactorial n 3 : ℝ) * ((n - 3 : ℕ) : ℝ)) := by
      have hdesc : (Nat.descFactorial n 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
        have hnat : Nat.descFactorial n 3 = n * (n - 1) * (n - 2) := by
          simp [Nat.descFactorial_succ, mul_assoc]; ring
        rw [hnat]
        have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
        have h2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
        push_cast [h1, h2]; ring
      have h3 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
        rw [Nat.cast_sub (by omega : 3 ≤ n)]; norm_num
      rw [hdesc, h3]
      have hnR : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
      have hpoly : 0 ≤ 3 * (n : ℝ) ^ 3 - 24 * (n : ℝ) ^ 2 + 44 * (n : ℝ) - 24 := by
        have hq1 : 8 ≤ 3 * (n : ℝ) ^ 2 - 24 * (n : ℝ) + 44 := by nlinarith
        nlinarith
      nlinarith
    have hsq := pow_le_pow_left₀ (by positivity) h4 2
    nlinarith
  have hden_pos : 0 < ((Nat.descFactorial n 3 : ℝ) ^ 2) * (((n - 3 : ℕ) : ℝ) ^ 2) := by
    have : 0 < (n : ℝ) ^ 8 / 16 := by positivity
    linarith
  rw [tau_cliqueFrame_sq_eq_of_projClique hq hS (by omega) hD]
  have hnum_le : ((localSet K).card : ℝ) *
        (∑ g : PGL(Fin 2, K),
          ((Nat.descFactorial (r g) 5 : ℝ) + (Nat.descFactorial (r g) 4 : ℝ))) ≤
      ((Fintype.card K : ℝ) / 4) * (9 * C * (n : ℝ) ^ 6 * (1 + Real.log (n : ℝ))) := by
    refine mul_le_mul hN_le hE_sum ?_ (by positivity)
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  have hdiv_le : ((localSet K).card : ℝ) *
        (∑ g : PGL(Fin 2, K),
          ((Nat.descFactorial (r g) 5 : ℝ) + (Nat.descFactorial (r g) 4 : ℝ))) /
        (((Nat.descFactorial n 3 : ℝ) ^ 2) * (((n - 3 : ℕ) : ℝ) ^ 2)) ≤
      (((Fintype.card K : ℝ) / 4) * (9 * C * (n : ℝ) ^ 6 * (1 + Real.log (n : ℝ)))) /
        ((n : ℝ) ^ 8 / 16) := by
    calc _ ≤ (((Fintype.card K : ℝ) / 4) * (9 * C * (n : ℝ) ^ 6 * (1 + Real.log (n : ℝ)))) /
            (((Nat.descFactorial n 3 : ℝ) ^ 2) * (((n - 3 : ℕ) : ℝ) ^ 2)) :=
          div_le_div_of_nonneg_right hnum_le (le_of_lt hden_pos)
      _ ≤ _ := by
          refine div_le_div_of_nonneg_left ?_ (by positivity) hden_ge
          have hlog_nonneg : 0 ≤ Real.log (n : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
          positivity
  have hsimp : (((Fintype.card K : ℝ) / 4) * (9 * C * (n : ℝ) ^ 6 * (1 + Real.log (n : ℝ)))) /
        ((n : ℝ) ^ 8 / 16) =
      36 * C * ((Fintype.card K : ℝ) / (n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) := by
    field_simp [ne_of_gt hn_pos]
    ring
  rwa [hsimp] at hdiv_le

/-- The elementary bound for projective Paley cliques: `(n - 1)² ≤ q`, from `eq:outside`. -/
theorem card_projClique_sub_one_sq_le {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) {S : Finset (Option K)}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1) :
    ((S.card : ℝ) - 1) ^ 2 ≤ (Fintype.card K : ℝ) := by
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · rw [h0]
    have : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast (by omega : 1 ≤ Fintype.card K)
    norm_num [this]
  · have hsum := exterior_sum_sq hq S hS
    have hnn : 0 ≤ (S.card : ℝ) * ((Fintype.card K : ℝ) - ((S.card : ℝ) - 1) ^ 2) :=
      hsum ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
    have := (mul_nonneg_iff_of_pos_left (by exact_mod_cast hpos : (0 : ℝ) < S.card)).mp hnn
    linarith

/-- Projective Paley cliques have at most `2 √q` points. -/
theorem card_projClique_le_two_sqrt {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) {S : Finset (Option K)}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1) :
    (S.card : ℝ) ≤ 2 * Real.sqrt (Fintype.card K : ℝ) := by
  have h := Real.abs_le_sqrt (card_projClique_sub_one_sq_le hq hS)
  have h1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card K : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ Fintype.card K)
  linarith [le_abs_self ((S.card : ℝ) - 1)]

end ProjectiveClique

/-! ## Section 2: the unconditional frame estimate from `thm:rich` -/

section Unconditional

/-- Transfer of `Paley.rich_projectivities` from `ℙ¹(𝔽_p)` to `Option (ZMod p)`. -/
theorem rich_on_option {Cr : ℝ}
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

/-- The normalized trace of `F²` on the chart is `Tr(F F) / |D|`. -/
theorem normTrace_cliqueFrame_sq {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) :
    normTrace (cliqueFrame S ^ 2) =
      (cliqueFrame S * cliqueFrame S).trace / ((localSet K).card : ℝ) := by
  rw [normTrace, sq, Fintype.card_coe]

/-- `lem:frame` with the rich-projectivity constant made unconditional by
`Paley.rich_projectivities` (`thm:rich`): there is an absolute `C > 0` such that every
projective clique `S` of the Paley graph on `ZMod p` (`p ≡ 1 mod 4`) with `|S| ≥ 6` has
`τ(F²) ≤ C (p / |S|²) (1 + log |S|)`. -/
theorem tau_cliqueFrame_sq_le_rich :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 →
      ∀ S : Finset (Option (ZMod p)),
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR (ZMod p) x y = 1) → 6 ≤ S.card →
        normTrace (cliqueFrame S ^ 2) ≤
          C * ((p : ℝ) / (S.card : ℝ) ^ 2) * (1 + Real.log (S.card : ℝ)) := by
  obtain ⟨Cr, hCr_pos, hCr⟩ := Paley.rich_projectivities
  refine ⟨36 * Cr, by positivity, fun p _ hp4 S hS hn6 => ?_⟩
  have hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp4
  have hS_le : (S.card : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
    simpa [ZMod.card] using card_projClique_le_two_sqrt hq hS
  have hsq : ((S.card : ℝ) - 1) ^ 2 ≤ (p : ℝ) := by
    simpa [ZMod.card] using card_projClique_sub_one_sq_le hq hS
  have hn6R : (6 : ℝ) ≤ S.card := by exact_mod_cast hn6
  have hp25 : 25 ≤ p := by
    have : (25 : ℝ) ≤ p := by nlinarith
    exact_mod_cast this
  have hD : 0 < (localSet (ZMod p)).card := by
    have h4 := four_mul_card_localSet hq
    simp only [ZMod.card] at h4
    omega
  have _ : Finite (PGL(Fin 2, ZMod p)) :=
    Finite.of_surjective _ Matrix.ProjGenLinGroup.mk_surjective
  let _ : Fintype (PGL(Fin 2, ZMod p)) := Fintype.ofFinite _
  have h := tau_cliqueFrame_sq_le_of_projClique hq hS hn6 hD hCr_pos.le
    (rich_on_option hCr (by omega) S hS_le)
  simp only [ZMod.card] at h
  rw [normTrace_cliqueFrame_sq]
  exact h

/-- `lem:frame` , unconditionally: for every `c > 0` there is `C > 0` such
that every projective clique `S` of the Paley graph on `ZMod p` (`p` prime, `p ≡ 1 mod 4`)
with `|S| ≥ 6` and `|S| ≥ c √p` has `τ_p(F_S²) ≤ C log p`. -/
theorem tau_cliqueFrame_sq_le_unconditional :
    ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 →
      ∀ S : Finset (Option (ZMod p)),
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR (ZMod p) x y = 1) → 6 ≤ S.card →
        c * Real.sqrt (p : ℝ) ≤ S.card →
        normTrace (cliqueFrame S ^ 2) ≤ C * Real.log (p : ℝ) := by
  intro c hc
  obtain ⟨C₀, hC₀, hC⟩ := tau_cliqueFrame_sq_le_rich
  refine ⟨C₀ * (1 / c ^ 2) * 2, by positivity, fun p _ hp4 S hS hn6 hcS => ?_⟩
  have hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp4
  have hsq : ((S.card : ℝ) - 1) ^ 2 ≤ (p : ℝ) := by
    simpa [ZMod.card] using card_projClique_sub_one_sq_le hq hS
  have hn6R : (6 : ℝ) ≤ S.card := by exact_mod_cast hn6
  have hnpos : (0 : ℝ) < S.card := by linarith
  have hp25 : (25 : ℝ) ≤ p := by nlinarith
  have hp_pos : (0 : ℝ) < p := by linarith
  have hratio : (p : ℝ) / (S.card : ℝ) ^ 2 ≤ 1 / c ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h2 := pow_le_pow_left₀ (by positivity) hcS 2
    rw [mul_pow, Real.sq_sqrt hp_pos.le] at h2
    linarith
  have hn_le_p : (S.card : ℝ) ≤ p := by nlinarith
  have hlog_n : Real.log (S.card : ℝ) ≤ Real.log (p : ℝ) := Real.log_le_log hnpos hn_le_p
  have hlog1 : 1 ≤ Real.log (p : ℝ) := by
    rw [Real.le_log_iff_exp_le hp_pos]
    have := Real.exp_one_lt_three
    linarith
  have hlog_n_nn : 0 ≤ Real.log (S.card : ℝ) := Real.log_nonneg (by linarith)
  calc normTrace (cliqueFrame S ^ 2)
      ≤ C₀ * ((p : ℝ) / (S.card : ℝ) ^ 2) * (1 + Real.log (S.card : ℝ)) := hC p hp4 S hS hn6
    _ ≤ C₀ * (1 / c ^ 2) * (2 * Real.log (p : ℝ)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hratio hC₀.le) (by linarith)
          (by positivity) (by positivity)
    _ = C₀ * (1 / c ^ 2) * 2 * Real.log (p : ℝ) := by ring

end Unconditional

/-! ## Section 3: the frame field of the chart moment bounds -/

section ChartFrame

open Paley.FreeProb Paley.Tree FiveFaceCliqueBridge CliqueFrameArithmeticBridge

/-- The frame field of `CliqueFrameArithmeticBridge.ChartMomentBounds` holds along every prime
clique sequence whose ratio `|S_k| / √p_k` converges to a positive limit: `lem:frame` made
unconditional by `thm:rich`. -/
theorem chartMomentBounds_frame_of_ratio (seq : PrimeCliqueSeq) {c : ℝ} (hc : 0 < c)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c)) :
    ∃ C_F : ℝ, ∀ᶠ k in atTop,
      (have : Fact (seq.p k).Prime := seq.prime k
       normTrace (Spectral.cliqueFrame (seq.S k) ^ 2)) ≤ C_F * Real.log (seq.p k) := by
  obtain ⟨C, -, hC⟩ := tau_cliqueFrame_sq_le_unconditional (c / 2) (by positivity)
  refine ⟨C, ?_⟩
  filter_upwards [hratio.eventually (lt_mem_nhds (half_lt_self hc)),
    seq.card_tendsto.eventually_ge_atTop 6] with k hk h6
  have : Fact (seq.p k).Prime := seq.prime k
  have hsqrt : 0 < Real.sqrt (seq.p k : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (seq.prime k).out.pos)
  exact hC (seq.p k) (seq.mod_four k) (seq.S k) (seq.clique k) h6
    ((lt_div_iff₀ hsqrt).mp hk).le

/-- The concrete chart frames satisfy the frame clause of `MatrixFrames.MomentBounds`
unconditionally: positivity, `τ(F) = 1` and `τ(F²) = O(log p)`. -/
theorem chartFrames_frame_of_ratio (seq : PrimeCliqueSeq) (hmono : StrictMono seq.p)
    {c : ℝ} (hc : 0 < c)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c))
    (β₀ β₁ : ℝ) :
    ∃ C_F : ℝ, ∀ᶠ p in Filter.map seq.p atTop,
      ((chartFrames seq β₀ β₁).W p).PosSemidef ∧ Frame.τ ((chartFrames seq β₀ β₁).W p) = 1 ∧
        Frame.τ ((chartFrames seq β₀ β₁).W p ^ 2) ≤ C_F * Real.log p := by
  obtain ⟨C, hC⟩ := chartMomentBounds_frame_of_ratio seq hc hratio
  refine ⟨C, Filter.eventually_map.mpr ?_⟩
  filter_upwards [hC] with k hk
  obtain ⟨h1, h2, h3⟩ := chartFrames_W_props seq β₀ β₁ (chartIndex_p seq hmono k)
  exact ⟨h1, h2, h3.trans_le hk⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The word part of `ChartMomentBounds`: the logarithmic-order trace moment bounds of the
chart words (`lem:chart`, `thm:open`, `lem:marginal`). The frame part is now a theorem. -/
structure ChartWordMomentBounds (seq : PrimeCliqueSeq) (L : ChartWord →ₐ[ℝ] (H →L[ℝ] H))
    (β₀ β₁ : ℝ) : Prop where
  trace : ∀ x : ChartWord, ∃ C_B : ℝ, ∀ K : ℝ, 0 < K → ∀ᶠ k in atTop,
    (have : Fact (seq.p k).Prime := seq.prime k
     normTrace (((chartWordMat (ZMod (seq.p k)) β₀ β₁ x)ᵀ *
       chartWordMat (ZMod (seq.p k)) β₀ β₁ x) ^ (2 * Frame.momentOrder K (seq.p k)))) ≤
      ‖L x‖ ^ (4 * Frame.momentOrder K (seq.p k)) +
        C_B ^ (2 * Frame.momentOrder K (seq.p k)) / Real.sqrt (seq.p k)

/-- The word moment bounds give the full `ChartMomentBounds` along any sequence of positive
limiting ratio: the frame field is discharged by `chartMomentBounds_frame_of_ratio`. -/
theorem chartMomentBounds_of_word (seq : PrimeCliqueSeq) {c : ℝ} (hc : 0 < c)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c))
    {L : ChartWord →ₐ[ℝ] (H →L[ℝ] H)} {β₀ β₁ : ℝ} (h : ChartWordMomentBounds seq L β₀ β₁) :
    ChartMomentBounds seq L β₀ β₁ :=
  ⟨chartMomentBounds_frame_of_ratio seq hc hratio, h.trace⟩

/-- `ChartMomentBounds` is equivalent to its word part along any sequence of positive
limiting ratio. -/
theorem chartMomentBounds_iff_word (seq : PrimeCliqueSeq) {c : ℝ} (hc : 0 < c)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c))
    {L : ChartWord →ₐ[ℝ] (H →L[ℝ] H)} {β₀ β₁ : ℝ} :
    ChartMomentBounds seq L β₀ β₁ ↔ ChartWordMomentBounds seq L β₀ β₁ :=
  ⟨fun h => ⟨h.trace⟩, chartMomentBounds_of_word seq hc hratio⟩

end ChartFrame

/-! ## Section 4: Rows 11 and 9 from the word moment bounds alone -/

section Rows

open Paley.FreeProb Paley.Tree FiveFaceCliqueBridge CliqueFrameArithmeticBridge Realization

/-- Row 11 input without the frame field: the chart word moment bounds against the semicircle
comparison space. -/
def Row11WordMomentHypothesis : Prop :=
  ∀ (seq : PrimeCliqueSeq) (ν : ProbabilityMeasure (Fin 5 → ℝ)), StrictMono seq.p →
    Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop
      (𝓝 (63299 / 100000)) →
    Tendsto seq.fiveFaceProb atTop (𝓝 ν) →
    ∃ β₀ β₁ : ℝ, ChartWordMomentBounds seq
      (compWord (Z semicircle) (Xlift semicircle) (B₀lift semicircle) semiweightB) β₀ β₁

/-- Row 9 input without the frame field, for the undilated chart frames against the cubic
comparison space; see the caveat in the module documentation. -/
def Row9WordMomentHypothesis : Prop :=
  ∀ (seq : PrimeCliqueSeq) (ν : ProbabilityMeasure (Fin 5 → ℝ)), StrictMono seq.p →
    Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop
      (𝓝 (65785 / 100000)) →
    Tendsto seq.fiveFaceProb atTop (𝓝 ν) →
    ∃ β₀ β₁ : ℝ, ChartWordMomentBounds seq
      (compWord (Z cubicLaw) (Xlift cubicLaw) (B₀lift cubicLaw) weightedB) β₀ β₁

theorem row11ChartMomentHypothesis_of_word (h : Row11WordMomentHypothesis) :
    Row11ChartMomentHypothesis := fun seq ν hmono hratio hν => by
  obtain ⟨β₀, β₁, hb⟩ := h seq ν hmono hratio hν
  exact ⟨β₀, β₁, chartMomentBounds_of_word seq (by norm_num) hratio hb⟩

theorem row9ChartMomentHypothesis_of_word (h : Row9WordMomentHypothesis) :
    Row9ChartMomentHypothesis := fun seq ν hmono hratio hν => by
  obtain ⟨β₀, β₁, hb⟩ := h seq ν hmono hratio hν
  exact ⟨β₀, β₁, chartMomentBounds_of_word seq (by norm_num) hratio hb⟩

/-- Row 11 (`0.63299`) from the chart word moment bounds alone: the frame bound
`τ(F²) = O(log p)` of `lem:frame` is now unconditional. -/
theorem paleyCliqueConst_lt_63299_of_word_moments (h : Row11WordMomentHypothesis) :
    paleyCliqueConst < ((63299 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_63299_of_chart_moment_bounds (row11ChartMomentHypothesis_of_word h)

/-- Row 9 (`0.65785`) from the undilated chart word moment bounds against the cubic
comparison space. -/
theorem paleyCliqueConst_lt_65785_of_word_moments (h : Row9WordMomentHypothesis) :
    paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_65785_of_chart_moment_bounds (row9ChartMomentHypothesis_of_word h)

end Rows

/-! ## Section 5: what the cubic comparison space forces on the face law (Row 9) -/

section Row9Obstruction

open Paley.FreeProb Paley.Tree FiveFaceCliqueBridge CliqueFrameArithmeticBridge Realization

/-- A vertex function vanishing on the support `{1 ≤ |t| ≤ 2}` of `cubicLaw` acts as zero on
the cubic comparison space. -/
theorem Z_cubicLaw_vertexFn_eq_zero {a : ℝ → ℝ} (ha : ContinuousOn a (Set.Icc (-2 : ℝ) 2))
    (h0 : ∀ t ∈ Set.Icc (-2 : ℝ) 2, 1 ≤ |t| → a t = 0) : Z cubicLaw (vertexFn a ha) = 0 := by
  have hM : multiplication cubicLaw (vertexFn a ha) = 0 := by
    refine ContinuousLinearMap.ext fun v => Lp.ext ?_
    filter_upwards [multiplication_ae (vertexFn a ha) v, cubic_support,
      Lp.coeFn_zero ℝ 2 cubicLaw] with t h hs hz
    rw [h, clip_eq hs.1]
    have ha0 : (vertexFn a ha) ⟨t, hs.1⟩ = 0 := h0 t hs.1 hs.2
    rw [ha0, zero_mul]
    simp
  simp only [Z, AlgHom.comp_apply, hM, map_zero]

variable {P : Type*} [AddCommGroup P] [Module ℝ P]

/-- For any matrix frames whatever, dilated or not, with moment bounds and clique-frame matching
against the cubic comparison space, the clique-frame vertex trace of every vertex function
vanishing on `{1 ≤ |t| ≤ 2}` tends to zero. The vertex clause of `CliqueFrameMatching` ties
`a(Z)` in the cubic space to the undilated trace `τ(F a(V))`, while `Z` has law `cubicLaw`. -/
theorem tendsto_vertexTrace_zero_of_cubic_matching (seq : PrimeCliqueSeq) {F : MatrixFrames P}
    {l : Filter ℕ} {u : P} {L : P →ₗ[ℝ] (Realization.H cubicLaw →L[ℝ] Realization.H cubicLaw)}
    (hM : F.MomentBounds l u L) (hl : l ≤ atTop) (hp : Tendsto seq.p atTop l) {β₀ β₁ : ℝ}
    (hmatch : CliqueFrameMatching seq F L (Z cubicLaw) (Xlift cubicLaw) (B₀lift cubicLaw)
      weightedB β₀ β₁)
    {a : ℝ → ℝ} (ha : ContinuousOn a (Set.Icc (-2 : ℝ) 2))
    (h0 : ∀ t ∈ Set.Icc (-2 : ℝ) 2, 1 ≤ |t| → a t = 0) :
    Tendsto (fun k => seq.vertexTrace k a) atTop (𝓝 0) := by
  have : l.NeBot := hp.neBot
  obtain ⟨x, hx, hdiff⟩ := hmatch.vertex a ha
  rw [Z_cubicLaw_vertexFn_eq_zero ha h0] at hx
  have hs : Tendsto (fun p => F.sample p x) l (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hM.eventually_le hl x (ε / 2) (by rw [hx, norm_zero]; positivity)]
      with p hp
    rw [Real.dist_eq, sub_zero]
    linarith
  simpa using (hs.comp hp).sub hdiff

/-- Consequently the first marginal of the limiting five-face law integrates every vertex
function vanishing on `{1 ≤ |t| ≤ 2}` to zero: the Row 9 frame interface can only be met
along clique sequences whose limiting face values avoid `(-1, 1)` almost surely. -/
theorem integral_faceMarginal_eq_zero_of_cubic_matching (seq : PrimeCliqueSeq)
    {ν : ProbabilityMeasure (Fin 5 → ℝ)} (hν : Tendsto seq.fiveFaceProb atTop (𝓝 ν))
    {F : MatrixFrames P} {l : Filter ℕ} {u : P}
    {L : P →ₗ[ℝ] (Realization.H cubicLaw →L[ℝ] Realization.H cubicLaw)}
    (hM : F.MomentBounds l u L) (hl : l ≤ atTop) (hp : Tendsto seq.p atTop l) {β₀ β₁ : ℝ}
    (hmatch : CliqueFrameMatching seq F L (Z cubicLaw) (Xlift cubicLaw) (B₀lift cubicLaw)
      weightedB β₀ β₁)
    {a : ℝ → ℝ} (ha : ContinuousOn a (Set.Icc (-2 : ℝ) 2))
    (h0 : ∀ t ∈ Set.Icc (-2 : ℝ) 2, 1 ≤ |t| → a t = 0) :
    ∫ x, a x ∂((ν : Measure (Fin 5 → ℝ)).map fun v => v 0) = 0 := by
  have hmeas : Measurable fun v : Fin 5 → ℝ => v 0 := measurable_pi_apply 0
  have hμ : ∀ b : BoundedContinuousFunction ℝ ℝ,
      ∫ x, b x ∂((ν : Measure (Fin 5 → ℝ)).map fun v => v 0) =
        ∫ v, b (v 0) ∂(ν : Measure (Fin 5 → ℝ)) := fun b =>
    integral_map hmeas.aemeasurable b.continuous.aestronglyMeasurable
  exact tendsto_nhds_unique
    (seq.tendsto_vertexTrace ((seq.weaklyConvergesTo_iff_tendsto ν).mpr hν) hμ ha)
    (tendsto_vertexTrace_zero_of_cubic_matching seq hM hl hp hmatch ha h0)

/-- The same consequence for the undilated chart frames of `Row9ChartMomentHypothesis`:
along every sequence to which that hypothesis applies, the limiting face marginal integrates
every vertex function vanishing on `{1 ≤ |t| ≤ 2}` to zero. -/
theorem integral_faceMarginal_eq_zero_of_row9ChartMomentHypothesis
    (h : Row9ChartMomentHypothesis) (seq : PrimeCliqueSeq) (ν : ProbabilityMeasure (Fin 5 → ℝ))
    (hmono : StrictMono seq.p)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop
      (𝓝 (65785 / 100000)))
    (hν : Tendsto seq.fiveFaceProb atTop (𝓝 ν))
    {a : ℝ → ℝ} (ha : ContinuousOn a (Set.Icc (-2 : ℝ) 2))
    (h0 : ∀ t ∈ Set.Icc (-2 : ℝ) 2, 1 ≤ |t| → a t = 0) :
    ∫ x, a x ∂((ν : Measure (Fin 5 → ℝ)).map fun v => v 0) = 0 := by
  obtain ⟨β₀, β₁, hb⟩ := h seq ν hmono hratio hν
  exact integral_faceMarginal_eq_zero_of_cubic_matching seq hν
    (chartFrames_momentBounds seq hmono hb) hmono.tendsto_atTop tendsto_map
    (chartFrames_cliqueFrameMatching seq hmono _ _ _ _ β₀ β₁) ha h0

end Row9Obstruction

end Paley.FreeProb.CliqueFrameSecondMoment

end
