/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Paley.Quartet.MixedForms

/-!
# Spectral forcing on the sign space

Finite estimates for `prop:force` in the manuscript, lines 998–1012.
Counting positive eigenvalues of the shifted compression avoids counting the kernel
of the sign projection, even for a negative threshold.

The count theorem takes the norm, richness and mixed-form estimates as inputs.
It proves the unprojected mean bound and accounts for the sign projection, the
frame second moment and the spectral count.
-/

open scoped Matrix MatrixGroups

public section

namespace Paley.Quartet

section Forcing

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- On any projective clique `S`, the clique expectation of `V` equals `μ_S`. -/
lemma tau_cliqueFrame_mul_opV_eq (hq : Fintype.card K % 4 = 1) (S : Finset (Option K))
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Spectral.projConfR K x y = 1) (hn : 4 ≤ S.card) :
    ((Spectral.orderedTriples S).card : ℝ)⁻¹ *
        ∑ t ∈ Spectral.orderedTriples S,
          dotProduct (Spectral.cliqueChartVec S t) (opV K *ᵥ Spectral.cliqueChartVec S t) =
      ((orderedQuadruples S).card : ℝ)⁻¹ *
        ∑ q ∈ orderedQuadruples S, quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  classical
  have hT_pos : (0 : ℝ) < ((Spectral.orderedTriples S).card : ℝ) := by
    have : 0 < (Spectral.orderedTriples S).card := by
      rw [Spectral.card_orderedTriples, Nat.descFactorial_succ, Nat.descFactorial_succ,
        Nat.descFactorial_one]
      exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
    exact_mod_cast this
  have hS3_pos : (0 : ℝ) < ((S.card - 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < S.card - 3)
  have hper_t : ∀ t ∈ Spectral.orderedTriples S,
      dotProduct (Spectral.cliqueChartVec S t) (opV K *ᵥ Spectral.cliqueChartVec S t) =
        (((S.card - 3 : ℕ) : ℝ))⁻¹ *
          ∑ u ∈ S \ {t.1, t.2.1, t.2.2}, quartetV K t.1 t.2.1 t.2.2 u := by
    intro t ht
    have hm := Finset.mem_filter.mp ht
    rcases Finset.mem_product.mp hm.1 with ⟨ht0, h12⟩
    rcases Finset.mem_product.mp h12 with ⟨ht1, ht2⟩
    rcases hm.2 with ⟨h01, h02, h12'⟩
    set g := Spectral.tripleChart h01 h02 h12'
    let S' : Finset (Option K) := S \ {t.1, t.2.1, t.2.2}
    have hS'_maps : ∀ u ∈ S', ∃ x : Spectral.localSet K, Spectral.pgl2Act g u = some x.val := by
      intro u hu
      rcases Finset.mem_sdiff.mp hu with ⟨huS, hun⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hun
      rcases Spectral.projConfR_maps_to_localSet hq
          (Spectral.tripleChart_spec h01 h02 h12').1
          (Spectral.tripleChart_spec h01 h02 h12').2.1
          (Spectral.tripleChart_spec h01 h02 h12').2.2
          (hS t.1 ht0 t.2.1 ht1 h01) (hS t.1 ht0 t.2.2 ht2 h02) (hS t.2.1 ht1 t.2.2 ht2 h12')
          (hS t.1 ht0 u huS (Ne.symm hun.1)) (hS t.2.1 ht1 u huS (Ne.symm hun.2.1))
          (hS t.2.2 ht2 u huS (Ne.symm hun.2.2)) with ⟨x, hxD, hgx⟩
      exact ⟨⟨x, hxD⟩, hgx⟩
    have hvec : ∀ x : Spectral.localSet K,
        Spectral.cliqueChartVec S t x =
          if Spectral.pgl2Act g⁻¹ (some x.val) ∈ S' then
            (Real.sqrt ((S.card - 3 : ℕ) : ℝ))⁻¹ else 0 := fun x => by
      simp only [Spectral.cliqueChartVec, ht, ↓reduceDIte, g, S']
    simp only [dotProduct, opV, Matrix.mulVec_diagonal, hvec]
    let img : Finset (Spectral.localSet K) :=
      Finset.univ.filter fun x => Spectral.pgl2Act g⁻¹ (some x.val) ∈ S'
    have hsum1 : ∑ x : Spectral.localSet K,
          (if Spectral.pgl2Act g⁻¹ (some x.val) ∈ S' then
            (Real.sqrt ((S.card - 3 : ℕ) : ℝ))⁻¹ else 0) *
          (vertexV K x * if Spectral.pgl2Act g⁻¹ (some x.val) ∈ S' then
            (Real.sqrt ((S.card - 3 : ℕ) : ℝ))⁻¹ else 0) =
        (((S.card - 3 : ℕ) : ℝ))⁻¹ * ∑ x ∈ img, vertexV K x := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs
      · have hsq : (Real.sqrt ((S.card - 3 : ℕ) : ℝ))⁻¹ *
            (Real.sqrt ((S.card - 3 : ℕ) : ℝ))⁻¹ = (((S.card - 3 : ℕ) : ℝ))⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
        calc _ = ((Real.sqrt ((S.card - 3 : ℕ) : ℝ))⁻¹ *
                (Real.sqrt ((S.card - 3 : ℕ) : ℝ))⁻¹) * vertexV K x := by ring
          _ = _ := by rw [hsq]
      · ring
    rw [hsum1]; congr 1
    refine Finset.sum_bij (fun x _ => Spectral.pgl2Act g⁻¹ (some x.val))
      (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun x₁ _ x₂ _ h =>
        Subtype.ext (Option.some_injective _ ((Spectral.pgl2Act_bijective g⁻¹).1 h)))
      (fun u hu => by
        rcases hS'_maps u hu with ⟨x, hx⟩
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa only [← hx, ← Spectral.pgl2Act_mul, inv_mul_cancel, Spectral.pgl2Act_one]
            using hu⟩,
          by simp [← hx, ← Spectral.pgl2Act_mul, Spectral.pgl2Act_one]⟩)
      (fun x hx => ?_)
    have huS : Spectral.pgl2Act g⁻¹ (some x.val) ∈ S :=
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).2).1
    have hinv := quartetV_clique_chart_eq hq S hS ht0 ht1 ht2 h01 h02 h12' ht0 ht1 ht2 huS
    have hgu : Spectral.pgl2Act g (Spectral.pgl2Act g⁻¹ (some x.val)) = some x.val := by
      simp [← Spectral.pgl2Act_mul, Spectral.pgl2Act_one]
    dsimp only at hinv
    rw [(Spectral.tripleChart_spec h01 h02 h12').1, (Spectral.tripleChart_spec h01 h02 h12').2.1,
      (Spectral.tripleChart_spec h01 h02 h12').2.2, hgu] at hinv
    exact hinv
  rw [Finset.sum_congr rfl hper_t, ← Finset.mul_sum]
  have hsum_eq : ∑ t ∈ Spectral.orderedTriples S,
        ∑ u ∈ S \ {t.1, t.2.1, t.2.2}, quartetV K t.1 t.2.1 t.2.2 u =
      ∑ q ∈ orderedQuadruples S, quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2 := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun s _ => (s.1.1, s.1.2.1, s.1.2.2, s.2)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro s hs
      simp only [Finset.mem_sigma, Spectral.orderedTriples, orderedQuadruples, Finset.mem_filter,
        Finset.mem_product, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
        not_or] at hs ⊢
      tauto
    · intro s₁ _ s₂ _ h
      rcases Prod.mk.inj h with ⟨e1, h'⟩
      rcases Prod.mk.inj h' with ⟨e2, h''⟩
      rcases Prod.mk.inj h'' with ⟨e3, e4⟩
      exact Sigma.ext (Prod.ext e1 (Prod.ext e2 e3)) (heq_of_eq e4)
    · intro q hq
      refine ⟨⟨(q.1, q.2.1, q.2.2.1), q.2.2.2⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Spectral.orderedTriples, orderedQuadruples, Finset.mem_filter,
        Finset.mem_product, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
        not_or] at hq ⊢
      tauto
  have hcard_rel : ((Spectral.orderedTriples S).card : ℝ) * ((S.card - 3 : ℕ) : ℝ) =
      ((orderedQuadruples S).card : ℝ) := by
    have hnat : (orderedQuadruples S).card = (Spectral.orderedTriples S).card * (S.card - 3) := by
      have hbij : (orderedQuadruples S).card =
          ∑ t ∈ Spectral.orderedTriples S, (S \ {t.1, t.2.1, t.2.2}).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun q _ => ⟨(q.1, q.2.1, q.2.2.1), q.2.2.2⟩) ?_ ?_ ?_
        · intro q hq
          simp only [orderedQuadruples, Spectral.orderedTriples, Finset.mem_sigma,
            Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_insert,
            Finset.mem_singleton, not_or] at hq ⊢
          tauto
        · intro q₁ _ q₂ _ h
          have h1 := congrArg Sigma.fst h
          have h2 : q₁.2.2.2 = q₂.2.2.2 := by simpa using (Sigma.mk.inj_iff.mp h).2
          rcases Prod.mk.inj h1 with ⟨e1, h1'⟩
          rcases Prod.mk.inj h1' with ⟨e2, e3⟩
          exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 h2))
        · intro ⟨t, u⟩ htu
          simp only [Spectral.orderedTriples, orderedQuadruples, Finset.mem_sigma,
            Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_insert,
            Finset.mem_singleton, not_or] at htu ⊢
          exact ⟨(t.1, t.2.1, t.2.2, u), by tauto, rfl⟩
      rw [hbij]
      have hconst : ∀ t ∈ Spectral.orderedTriples S,
          (S \ {t.1, t.2.1, t.2.2}).card = S.card - 3 := by
        intro t ht
        have hm := Finset.mem_filter.mp ht
        rcases Finset.mem_product.mp hm.1 with ⟨ht0, h12⟩
        rcases Finset.mem_product.mp h12 with ⟨ht1, ht2⟩
        have hsub : ({t.1, t.2.1, t.2.2} : Finset (Option K)) ⊆ S := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        rw [Finset.card_sdiff_of_subset hsub,
          Finset.card_insert_of_notMem (by simp [hm.2.1, hm.2.2.1]),
          Finset.card_insert_of_notMem (by simp [hm.2.2.2]), Finset.card_singleton]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    exact_mod_cast hnat.symm
  rw [hsum_eq, ← hcard_rel, ← mul_assoc, mul_inv]

/-- On the clique support of `v_T`, `(X v_T)(x) = ((n - 4) / √q) v_T(x)` pointwise. -/
lemma localX_mulVec_cliqueChartVec_on_supp (hq : Fintype.card K % 4 = 1) (S : Finset (Option K))
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Spectral.projConfR K x y = 1) (hn : 4 ≤ S.card)
    {t : Option K × Option K × Option K} (ht : t ∈ Spectral.orderedTriples S)
    {x : Spectral.localSet K} (hx : Spectral.cliqueChartVec S t x ≠ 0) :
    (Spectral.localX K *ᵥ Spectral.cliqueChartVec S t) x =
      (((S.card : ℝ) - 4) / Real.sqrt (Fintype.card K : ℝ)) * Spectral.cliqueChartVec S t x := by
  classical
  have hm := Finset.mem_filter.mp ht
  rcases Finset.mem_product.mp hm.1 with ⟨ht0, h12⟩
  rcases Finset.mem_product.mp h12 with ⟨ht1, ht2⟩
  rcases hm.2 with ⟨h01, h02, h12'⟩
  set g := Spectral.tripleChart h01 h02 h12'
  let S' : Finset (Option K) := S \ {t.1, t.2.1, t.2.2}
  have hvec : ∀ y : Spectral.localSet K,
      Spectral.cliqueChartVec S t y =
        if Spectral.pgl2Act g⁻¹ (some y.val) ∈ S' then
          (Real.sqrt ((S.card - 3 : ℕ) : ℝ))⁻¹ else 0 := fun y => by
    simp only [Spectral.cliqueChartVec, ht, ↓reduceDIte, g, S']
  have hxS' : Spectral.pgl2Act g⁻¹ (some x.val) ∈ S' := by
    by_contra hnot; exact hx (by simp [hvec x, hnot])
  let img : Finset (Spectral.localSet K) :=
    Finset.univ.filter fun y => Spectral.pgl2Act g⁻¹ (some y.val) ∈ S'
  have hx_img : x ∈ img := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS'⟩
  have hS'_maps : ∀ u ∈ S', ∃ y : Spectral.localSet K, Spectral.pgl2Act g u = some y.val := by
    intro u hu
    rcases Finset.mem_sdiff.mp hu with ⟨huS, hun⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hun
    rcases Spectral.projConfR_maps_to_localSet hq
        (Spectral.tripleChart_spec h01 h02 h12').1
        (Spectral.tripleChart_spec h01 h02 h12').2.1
        (Spectral.tripleChart_spec h01 h02 h12').2.2
        (hS t.1 ht0 t.2.1 ht1 h01) (hS t.1 ht0 t.2.2 ht2 h02) (hS t.2.1 ht1 t.2.2 ht2 h12')
        (hS t.1 ht0 u huS (Ne.symm hun.1)) (hS t.2.1 ht1 u huS (Ne.symm hun.2.1))
        (hS t.2.2 ht2 u huS (Ne.symm hun.2.2)) with ⟨y, hyD, hgy⟩
    exact ⟨⟨y, hyD⟩, hgy⟩
  have himg_card : img.card = S.card - 3 := by
    have hsub : ({t.1, t.2.1, t.2.2} : Finset (Option K)) ⊆ S := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> assumption
    have hS'_card : S'.card = S.card - 3 := by
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_insert_of_notMem (by simp [h01, h02]),
        Finset.card_insert_of_notMem (by simp [h12']), Finset.card_singleton]
    rw [← hS'_card]
    refine Finset.card_bij (fun y _ => Spectral.pgl2Act g⁻¹ (some y.val))
      (fun y hy => (Finset.mem_filter.mp hy).2)
      (fun y₁ _ y₂ _ h =>
        Subtype.ext (Option.some_injective _ ((Spectral.pgl2Act_bijective g⁻¹).1 h)))
      (fun u hu => by
        rcases hS'_maps u hu with ⟨y, hy⟩
        exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa only [← hy, ← Spectral.pgl2Act_mul, inv_mul_cancel, Spectral.pgl2Act_one]
            using hu⟩,
          by simp [← hy, ← Spectral.pgl2Act_mul, Spectral.pgl2Act_one]⟩)
  simp only [Matrix.mulVec, dotProduct, Spectral.localX, Spectral.projU, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul, hvec]
  rw [ite_eq_left hxS']
  have hsum : ∑ y : Spectral.localSet K,
        1 / Real.sqrt (Fintype.card K : ℝ) * Spectral.projConfR K (some x.val) (some y.val) *
          (if Spectral.pgl2Act g⁻¹ (some y.val) ∈ S' then
            (Real.sqrt ((S.card - 3 : ℕ) : ℝ))⁻¹ else 0) =
      (1 / Real.sqrt (Fintype.card K : ℝ)) * (Real.sqrt ((S.card - 3 : ℕ) : ℝ))⁻¹ *
        ∑ y ∈ img, Spectral.projConfR K (some x.val) (some y.val) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
  rw [hsum, ← Finset.add_sum_erase img _ hx_img, Spectral.projConfR_diag hq, zero_add]
  have h1 : ∀ y ∈ img.erase x, Spectral.projConfR K (some x.val) (some y.val) = 1 := by
    intro y hy
    have hyx : y ≠ x := Finset.ne_of_mem_erase hy
    have hyS' : Spectral.pgl2Act g⁻¹ (some y.val) ∈ S' :=
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy)).2
    rcases Finset.mem_sdiff.mp hxS' with ⟨huS, hun⟩
    rcases Finset.mem_sdiff.mp hyS' with ⟨hvS, hvn⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hun hvn
    have hgu : Spectral.pgl2Act g (Spectral.pgl2Act g⁻¹ (some x.val)) = some x.val := by
      simp [← Spectral.pgl2Act_mul, Spectral.pgl2Act_one]
    have hgv : Spectral.pgl2Act g (Spectral.pgl2Act g⁻¹ (some y.val)) = some y.val := by
      simp [← Spectral.pgl2Act_mul, Spectral.pgl2Act_one]
    have huv : Spectral.pgl2Act g⁻¹ (some x.val) ≠ Spectral.pgl2Act g⁻¹ (some y.val) := fun h =>
      hyx (Subtype.ext (Option.some_injective _ ((Spectral.pgl2Act_bijective g⁻¹).1 h)).symm)
    rw [← hgu, ← hgv]
    have hsw := Spectral.projConfR_chart_switching hq
      (Spectral.tripleChart_spec h01 h02 h12').1
      (Spectral.tripleChart_spec h01 h02 h12').2.1
      (Spectral.tripleChart_spec h01 h02 h12').2.2
      (hS t.1 ht0 t.2.1 ht1 h01) (hS t.1 ht0 t.2.2 ht2 h02) (hS t.2.1 ht1 t.2.2 ht2 h12')
      hun.1 hvn.1
    rw [hsw, hS t.1 ht0 _ huS (Ne.symm hun.1), hS t.1 ht0 _ hvS (Ne.symm hvn.1),
      hS _ huS _ hvS huv]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_erase_of_mem hx_img, himg_card, Nat.sub_sub,
    Nat.cast_sub (by omega : 4 ≤ S.card), Nat.cast_ofNat]
  ring

/-- Lower bound on the clique mean `μ_S` from `quartetV_clique_fourth_moment` (`lem:mu` Part 1):
for any projective clique `S` of size `n ≥ 5`,
`μ_S ≥ (n - 4) / √q - (6 n - 8) √q / ((n - 1)(n - 2)(n - 3))`. -/
theorem clique_mean_quartetV_ge (hq : Fintype.card K % 4 = 1) (S : Finset (Option K))
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Spectral.projConfR K x y = 1) (hn : 5 ≤ S.card) :
    ((orderedQuadruples S).card : ℝ)⁻¹ *
        ∑ q ∈ orderedQuadruples S, quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2 ≥
      ((S.card : ℝ) - 4) / Real.sqrt (Fintype.card K : ℝ) -
        (6 * (S.card : ℝ) - 8) * Real.sqrt (Fintype.card K : ℝ) /
          (((S.card : ℝ) - 1) * ((S.card : ℝ) - 2) * ((S.card : ℝ) - 3)) := by
  classical
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card K : ℝ) := Real.sqrt_pos.mpr hq_pos
  have hfm := quartetV_clique_fourth_moment hq S hS
  let gVal : Option K → ℝ := fun z => ∑ x ∈ S, Spectral.projConfR K z x
  -- The conference matrix identity bounds the exterior second moment by n q.
  have hsum_g2 : ∑ z ∈ Finset.univ \ S, gVal z ^ 2 ≤ (S.card : ℝ) * (Fintype.card K : ℝ) := by
    have htot : ∑ z : Option K, gVal z ^ 2 = (S.card : ℝ) * (Fintype.card K : ℝ) := by
      have hexp : ∀ z : Option K, gVal z ^ 2 =
          ∑ x ∈ S, ∑ y ∈ S, Spectral.projConfR K x z * Spectral.projConfR K z y := fun z => by
        simp only [gVal, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [Spectral.projConfR_symm hq x z, mul_comm]
      rw [Finset.sum_congr rfl fun z _ => hexp z, Finset.sum_comm]
      have hinner : ∀ x ∈ S, ∑ z : Option K, ∑ y ∈ S,
          Spectral.projConfR K x z * Spectral.projConfR K z y = (Fintype.card K : ℝ) := by
        intro x hx
        rw [Finset.sum_comm, Finset.sum_eq_single x]
        · have hmul := congrArg (fun M : Matrix (Option K) (Option K) ℝ => M x x)
            (Spectral.projConfR_mul_self hq)
          simpa [Matrix.mul_apply, Matrix.smul_apply] using hmul
        · intro y _ hyx
          have hmul := congrArg (fun M : Matrix (Option K) (Option K) ℝ => M x y)
            (Spectral.projConfR_mul_self hq)
          simpa [Matrix.mul_apply, Matrix.smul_apply, hyx.symm] using hmul
        · intro h; exact absurd hx h
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    rw [← htot]
    exact Finset.sum_le_univ_sum_of_nonneg fun z => sq_nonneg _
  have h6n : (0 : ℝ) ≤ 6 * (S.card : ℝ) - 8 := by
    have : (5 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hn
    linarith
  have h3n : (0 : ℝ) ≤ 3 * (S.card : ℝ) * ((S.card : ℝ) - 2) := by
    have : (5 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hn
    nlinarith
  have hext_ge : ∑ z ∈ Finset.univ \ S,
        (gVal z ^ 4 - (6 * (S.card : ℝ) - 8) * gVal z ^ 2 +
          3 * (S.card : ℝ) * ((S.card : ℝ) - 2)) ≥
      -(6 * (S.card : ℝ) - 8) * ((S.card : ℝ) * (Fintype.card K : ℝ)) := by
    have h1 : ∀ z ∈ Finset.univ \ S,
        gVal z ^ 4 - (6 * (S.card : ℝ) - 8) * gVal z ^ 2 +
          3 * (S.card : ℝ) * ((S.card : ℝ) - 2) ≥
        -(6 * (S.card : ℝ) - 8) * gVal z ^ 2 := fun z _ => by
      have : 0 ≤ gVal z ^ 4 := by positivity
      linarith
    calc ∑ z ∈ Finset.univ \ S, _
        ≥ ∑ z ∈ Finset.univ \ S, (-(6 * (S.card : ℝ) - 8) * gVal z ^ 2) :=
          Finset.sum_le_sum h1
      _ = -(6 * (S.card : ℝ) - 8) * ∑ z ∈ Finset.univ \ S, gVal z ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≥ -(6 * (S.card : ℝ) - 8) * ((S.card : ℝ) * (Fintype.card K : ℝ)) := by nlinarith
  have hcard4 : ((orderedQuadruples S).card : ℝ) =
      (S.card : ℝ) * ((S.card : ℝ) - 1) * ((S.card : ℝ) - 2) * ((S.card : ℝ) - 3) := by
    have hnat : (orderedQuadruples S).card = Nat.descFactorial S.card 4 := by
      have hbij : (orderedQuadruples S).card =
          ∑ x ∈ S, (Spectral.orderedTriples (S.erase x)).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun q _ => ⟨q.1, q.2⟩) ?_ ?_ ?_
        · intro q hq
          simp only [orderedQuadruples, Spectral.orderedTriples, Finset.mem_sigma,
            Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at hq ⊢
          tauto
        · intro q₁ _ q₂ _ h
          exact Prod.ext (congrArg Sigma.fst h) (by simpa using (Sigma.mk.inj_iff.mp h).2)
        · intro ⟨x, t⟩ hxt
          simp only [Spectral.orderedTriples, orderedQuadruples, Finset.mem_sigma,
            Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at hxt ⊢
          exact ⟨(x, t), by tauto, rfl⟩
      rw [hbij]
      have ht : ∀ x ∈ S, (Spectral.orderedTriples (S.erase x)).card =
          Nat.descFactorial (S.card - 1) 3 := fun x hx => by
        rw [Spectral.card_orderedTriples, Finset.card_erase_of_mem hx]
      rw [Finset.sum_congr rfl ht, Finset.sum_const, smul_eq_mul]
      cases hS_card : S.card with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel, Nat.descFactorial_succ, Nat.descFactorial_zero,
          Nat.sub_zero, mul_one]
        have h1 : m + 1 - 1 = m := by omega
        have h2 : m + 1 - 2 = m - 1 := by omega
        have h3 : m + 1 - 3 = m - 2 := by omega
        rw [h2, h3]; ring
    rw [hnat]
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one]
    have h1 : ((S.card - 1 : ℕ) : ℝ) = (S.card : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ S.card)]; norm_num
    have h2 : ((S.card - 2 : ℕ) : ℝ) = (S.card : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ S.card)]; norm_num
    have h3 : ((S.card - 3 : ℕ) : ℝ) = (S.card : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega : 3 ≤ S.card)]; norm_num
    push_cast [h1, h2, h3]; ring
  have hdesc_sub : ((Nat.descFactorial (S.card - 1) 4 : ℕ) : ℝ) =
      ((S.card : ℝ) - 1) * ((S.card : ℝ) - 2) * ((S.card : ℝ) - 3) * ((S.card : ℝ) - 4) := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one]
    have h1 : ((S.card - 1 : ℕ) : ℝ) = (S.card : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ S.card)]; norm_num
    have h2 : ((S.card - 1 - 1 : ℕ) : ℝ) = (S.card : ℝ) - 2 := by
      rw [Nat.sub_sub, Nat.cast_sub (by omega : 2 ≤ S.card)]; norm_num
    have h3 : ((S.card - 1 - 2 : ℕ) : ℝ) = (S.card : ℝ) - 3 := by
      rw [Nat.sub_sub, Nat.cast_sub (by omega : 3 ≤ S.card)]; norm_num
    have h4 : ((S.card - 1 - 3 : ℕ) : ℝ) = (S.card : ℝ) - 4 := by
      rw [Nat.sub_sub, Nat.cast_sub (by omega : 4 ≤ S.card)]; norm_num
    push_cast [h1, h2, h3, h4]; ring
  have hS0 : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (by omega : 0 < S.card)
  have hnR : (5 : ℝ) ≤ S.card := by exact_mod_cast hn
  have hS1 : (0 : ℝ) < (S.card : ℝ) - 1 := by linarith only [hnR]
  have hS2 : (0 : ℝ) < (S.card : ℝ) - 2 := by linarith only [hnR]
  have hS3 : (0 : ℝ) < (S.card : ℝ) - 3 := by linarith only [hnR]
  have hden_pos : 0 < ((orderedQuadruples S).card : ℝ) * Real.sqrt (Fintype.card K : ℝ) := by
    rw [hcard4]; positivity
  have hsum_ge : Real.sqrt (Fintype.card K : ℝ) *
      ∑ q ∈ orderedQuadruples S, quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2 ≥
      (S.card : ℝ) * ((Nat.descFactorial (S.card - 1) 4 : ℕ) : ℝ) -
        (6 * (S.card : ℝ) - 8) * ((S.card : ℝ) * (Fintype.card K : ℝ)) := by
    linarith [hfm, hext_ge]
  have hdiv := div_le_div_of_nonneg_right hsum_ge hden_pos.le
  have hlhs : Real.sqrt (Fintype.card K : ℝ) *
        (∑ q ∈ orderedQuadruples S, quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2) /
        (((orderedQuadruples S).card : ℝ) * Real.sqrt (Fintype.card K : ℝ)) =
      ((orderedQuadruples S).card : ℝ)⁻¹ *
        ∑ q ∈ orderedQuadruples S, quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2 := by
    have hQne : ((orderedQuadruples S).card : ℝ) ≠ 0 := by rw [hcard4]; positivity
    field_simp [hQne, hsqrt_pos.ne']
  have hrhs : ((S.card : ℝ) * ((Nat.descFactorial (S.card - 1) 4 : ℕ) : ℝ) -
        (6 * (S.card : ℝ) - 8) * ((S.card : ℝ) * (Fintype.card K : ℝ))) /
        (((orderedQuadruples S).card : ℝ) * Real.sqrt (Fintype.card K : ℝ)) =
      ((S.card : ℝ) - 4) / Real.sqrt (Fintype.card K : ℝ) -
        (6 * (S.card : ℝ) - 8) * Real.sqrt (Fintype.card K : ℝ) /
          (((S.card : ℝ) - 1) * ((S.card : ℝ) - 2) * ((S.card : ℝ) - 3)) := by
    rw [hcard4, hdesc_sub]
    have hsq : Real.sqrt (Fintype.card K : ℝ) * Real.sqrt (Fintype.card K : ℝ) =
        (Fintype.card K : ℝ) := Real.mul_self_sqrt hq_pos.le
    field_simp [hS0.ne', hS1.ne', hS2.ne', hS3.ne', hsqrt_pos.ne']
    nlinarith [hsq]
  rw [hlhs, hrhs] at hdiv
  exact hdiv

end Forcing

section Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma trace_in_basis {X : Matrix ι ι ℝ} (hX : X.IsHermitian) (A : Matrix ι ι ℝ) :
    A.trace = ∑ i, dotProduct (hX.eigenvectorBasis i) (A *ᵥ hX.eigenvectorBasis i) := by
  let V : Matrix ι ι ℝ := hX.eigenvectorUnitary
  have hv : V * Vᵀ = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_mul_star_self hX.eigenvectorUnitary
  calc A.trace = (Vᵀ * A * V).trace := by
          rw [Matrix.trace_mul_cycle, hv, Matrix.one_mul]
    _ = _ := by
          rw [Matrix.mul_assoc, Matrix.trace]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, V,
            Matrix.IsHermitian.eigenvectorUnitary_apply, dotProduct, Matrix.mulVec]

/-- The shifted compression is Hermitian for real symmetric inputs. -/
lemma compression_hermitian {Y P : Matrix ι ι ℝ} (hY : Y.IsSymm) (hP : P.IsSymm)
    (h : ℝ) : (P * (Y - h • (1 : Matrix ι ι ℝ)) * P).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.transpose_mul, hP.eq, Matrix.transpose_sub, hY.eq, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.mul_assoc]

/-- Count the positive eigenvalues, with multiplicity, of the shifted compression. -/
@[expose] noncomputable def forcingCount {Y P : Matrix ι ι ℝ} (hY : Y.IsSymm) (hP : P.IsSymm)
    (h : ℝ) : ℕ :=
  (Finset.univ.filter fun i => 0 < (compression_hermitian hY hP h).eigenvalues i).card

end Spectral

/-- The normalized frame pairing with the shifted compression bounds the number of
eigenvalues above `h` on the image of a commuting orthogonal projection. -/
theorem spectral_forcing_eigenvalue_bound {α : Type*} [Fintype α] [DecidableEq α]
    (hN : 0 < Fintype.card α)
    {Y F P : Matrix α α ℝ}
    (hYsymm : Y.IsSymm) (hFsymm : F.IsSymm) (hFpsd : ∀ v : α → ℝ, 0 ≤ dotProduct v (F *ᵥ v))
    (hPsymm : P.IsSymm) (hPidem : P * P = P) (_hPY : P * Y = Y * P)
    {M : ℝ} (hYM : matOpNormLe Y M) (h : ℝ) :
    (Matrix.trace (F * (P * (Y - h • (1 : Matrix α α ℝ)) * P)) / (Fintype.card α : ℝ)) ≤
      (M + |h|) * Real.sqrt (Matrix.trace (F * F) / (Fintype.card α : ℝ)) *
        Real.sqrt ((forcingCount hYsymm hPsymm h : ℝ) / (Fintype.card α : ℝ)) := by
  classical
  let A := P * (Y - h • (1 : Matrix α α ℝ)) * P
  have hA_herm : A.IsHermitian := compression_hermitian hYsymm hPsymm h
  let ev := hA_herm.eigenvalues
  have hNpos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast hN
  let u : α → (α → ℝ) := fun i => (hA_herm.eigenvectorBasis i).ofLp
  have hnorm (i : α) : dotProduct (u i) (u i) = 1 := by
    have h1 := orthonormal_iff_ite.mp hA_herm.eigenvectorBasis.orthonormal i i
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ↓reduceIte] using h1
  have heig (i : α) : A *ᵥ (u i) = ev i • (u i) := hA_herm.mulVec_eigenvectorBasis i
  have hev_le : ∀ i : α, ev i ≤ M + |h| := by
    intro i
    have hPnorm : matOpNormLe P 1 := by
      refine ⟨by norm_num, fun v => ?_⟩
      have h1 : dotProduct (P *ᵥ v) (P *ᵥ v) = dotProduct v (P *ᵥ v) := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPsymm.eq,
          Matrix.mulVec_mulVec, hPidem, dotProduct_comm]
      have h2 : dotProduct ((1 - P) *ᵥ v) ((1 - P) *ᵥ v) =
          dotProduct v v - dotProduct (P *ᵥ v) (P *ᵥ v) := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, sub_dotProduct, sub_dotProduct,
          dotProduct_comm (P *ᵥ v) v, h1]
        ring
      have hnn := dotProduct_self_nonneg ((1 - P) *ᵥ v)
      linarith
    have hA_norm : matOpNormLe A (M + |h|) := by
      have hYh : matOpNormLe (Y - h • (1 : Matrix α α ℝ)) (M + |h|) := by
        simpa [mul_one] using matOpNormLe_sub hYM (matOpNormLe_smul matOpNormLe_one h)
      simpa [A, one_mul, mul_one] using matOpNormLe_mul (matOpNormLe_mul hPnorm hYh) hPnorm
    have hdot := hA_norm.abs_dotProduct_mulVec_le (u i) (u i)
    rw [heig, dotProduct_smul, smul_eq_mul, hnorm, mul_one, Real.sqrt_one, mul_one, mul_one] at hdot
    exact (le_abs_self _).trans hdot
  have htr_FA : Matrix.trace (F * A) = ∑ i : α, ev i * dotProduct (u i) (F *ᵥ u i) := by
    rw [trace_in_basis hA_herm (F * A)]
    refine Finset.sum_congr rfl fun i _ => ?_
    change dotProduct (u i) ((F * A) *ᵥ u i) = _
    rw [← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  have htr_F2 : ∑ i : α, (dotProduct (u i) (F *ᵥ u i)) ^ 2 ≤ Matrix.trace (F * F) := by
    rw [trace_in_basis hA_herm (F * F)]
    refine Finset.sum_le_sum fun i _ => ?_
    change _ ≤ dotProduct (u i) ((F * F) *ᵥ u i)
    conv_rhs => rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hFsymm.eq]
    have hc := abs_dotProduct_le_sqrt (u i) (F *ᵥ u i)
    rw [hnorm, Real.sqrt_one, one_mul] at hc
    exact (sq_le_sq.mpr (hc.trans (le_abs_self _))).trans_eq
      (Real.sq_sqrt (dotProduct_self_nonneg _))
  let posIdx : Finset α := Finset.univ.filter fun i => 0 < ev i
  have hdrop : Matrix.trace (F * A) ≤ (M + |h|) * ∑ i ∈ posIdx, dotProduct (u i) (F *ᵥ u i) := by
    rw [htr_FA, Finset.mul_sum]
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : α => 0 < ev i)
      (fun i => ev i * dotProduct (u i) (F *ᵥ u i))).symm
    rw [hsplit]
    have hneg : ∑ i ∈ Finset.univ.filter (fun i : α => ¬ 0 < ev i),
        ev i * dotProduct (u i) (F *ᵥ u i) ≤ 0 := by
      refine Finset.sum_nonpos fun i hi => ?_
      have hle0 : ev i ≤ 0 := not_lt.mp (Finset.mem_filter.mp hi).2
      exact mul_nonpos_of_nonpos_of_nonneg hle0 (hFpsd (u i))
    have hpos : ∑ i ∈ posIdx, ev i * dotProduct (u i) (F *ᵥ u i) ≤
        ∑ i ∈ posIdx, (M + |h|) * dotProduct (u i) (F *ᵥ u i) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hev_le i) (hFpsd (u i))
    linarith
  have hcs_pos : (∑ i ∈ posIdx, dotProduct (u i) (F *ᵥ u i)) ^ 2 ≤
      (posIdx.card : ℝ) * Matrix.trace (F * F) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq posIdx (fun _ => (1 : ℝ))
      (fun i => dotProduct (u i) (F *ᵥ u i))
    have h2 : ∑ i ∈ posIdx, (dotProduct (u i) (F *ᵥ u i)) ^ 2 ≤ Matrix.trace (F * F) :=
      (Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg _).trans htr_F2
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  have hF2_nn : 0 ≤ Matrix.trace (F * F) :=
    (Finset.sum_nonneg fun i _ => sq_nonneg _).trans htr_F2
  have hsum_sqrt : ∑ i ∈ posIdx, dotProduct (u i) (F *ᵥ u i) ≤
      Real.sqrt (Matrix.trace (F * F)) * Real.sqrt (posIdx.card : ℝ) := by
    have hnn : 0 ≤ ∑ i ∈ posIdx, dotProduct (u i) (F *ᵥ u i) :=
      Finset.sum_nonneg fun i _ => hFpsd (u i)
    rw [← Real.sqrt_sq hnn, ← Real.sqrt_mul hF2_nn, mul_comm (Matrix.trace (F * F))]
    exact Real.sqrt_le_sqrt hcs_pos
  have hMh_nn : 0 ≤ M + |h| := add_nonneg hYM.1 (abs_nonneg h)
  have htr_le : Matrix.trace (F * A) ≤
      (M + |h|) * Real.sqrt (Matrix.trace (F * F)) * Real.sqrt (posIdx.card : ℝ) := by
    calc Matrix.trace (F * A)
        ≤ (M + |h|) * ∑ i ∈ posIdx, dotProduct (u i) (F *ᵥ u i) := hdrop
      _ ≤ (M + |h|) * (Real.sqrt (Matrix.trace (F * F)) * Real.sqrt (posIdx.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_sqrt hMh_nn
      _ = _ := by ring
  calc Matrix.trace (F * A) / (Fintype.card α : ℝ)
      ≤ ((M + |h|) * Real.sqrt (Matrix.trace (F * F)) * Real.sqrt (posIdx.card : ℝ)) /
          (Fintype.card α : ℝ) := div_le_div_of_nonneg_right htr_le hNpos.le
    _ = (M + |h|) * Real.sqrt (Matrix.trace (F * F) / (Fintype.card α : ℝ)) *
          Real.sqrt ((posIdx.card : ℝ) / (Fintype.card α : ℝ)) := by
        rw [Real.sqrt_div hF2_nn, Real.sqrt_div (Nat.cast_nonneg _)]
        rw [← mul_div_assoc (M + |h|), div_mul_div_comm,
          Real.mul_self_sqrt hNpos.le]

section SignSpace

open Matrix Spectral

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

lemma forcingY_isSymm (hq : Fintype.card K % 4 = 1) (b lam gam eta : ℝ) :
    (forcingY K b lam gam eta).IsSymm := by
  have hv : (opV K)ᵀ = opV K := Matrix.diagonal_transpose _
  simp only [IsSymm, forcingY, opBb, transpose_add, transpose_smul, transpose_mul,
    (localX_isSymm hq).eq, hv, (opB0_isSymm hq).eq, (opB1_isSymm hq).eq,
    add_comm (opV K * localX K)]

private lemma frame_sum (S : Finset (Option K)) :
    cliqueFrame S = (((localSet K).card : ℝ) / (orderedTriples S).card) •
      ∑ t ∈ orderedTriples S, vecMulVec (cliqueChartVec S t) (cliqueChartVec S t) := by
  ext i j
  simp only [cliqueFrame, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, vecMulVec_apply]

private lemma frame_psd (S : Finset (Option K)) (v : localSet K → ℝ) :
    0 ≤ dotProduct v (cliqueFrame S *ᵥ v) := by
  rw [frame_sum, smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => ?_)
  let w := cliqueChartVec S t
  have hh : vecMulVec w w *ᵥ v = dotProduct w v • w := by
    ext i
    rw [vecMulVec_mulVec]
    change w i * dotProduct w v = dotProduct w v * w i
    exact mul_comm _ _
  rw [hh, dotProduct_smul, smul_eq_mul, dotProduct_comm v w]
  exact mul_self_nonneg _

private lemma frame_pairing {S : Finset (Option K)} (hD : 0 < (localSet K).card)
    (M : Matrix (localSet K) (localSet K) ℝ) :
    (cliqueFrame S * M).trace / ((localSet K).card : ℝ) =
      ((orderedTriples S).card : ℝ)⁻¹ * ∑ t ∈ orderedTriples S,
        dotProduct (cliqueChartVec S t) (M *ᵥ cliqueChartVec S t) := by
  rw [trace_mul_comm, frame_sum, Matrix.mul_smul, Matrix.mul_sum, trace_smul, trace_sum]
  simp only [mul_vecMulVec, trace_vecMulVec, smul_eq_mul]
  have hD' : (0 : ℝ) < (localSet K).card := by exact_mod_cast hD
  rw [div_mul_eq_mul_div, div_right_comm, mul_div_cancel_left₀ _ hD'.ne', div_eq_inv_mul]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun _ _ => dotProduct_comm _ _)

private lemma shift_pairing (hq : Fintype.card K % 4 = 1) (S : Finset (Option K))
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1) (hn : 4 ≤ S.card)
    {t : Option K × Option K × Option K} (ht : t ∈ orderedTriples S)
    (lam gam eta h : ℝ) :
    let v := cliqueChartVec S t
    let X := localX K
    let V := opV K
    let c := ((S.card : ℝ) - 4) / Real.sqrt (Fintype.card K)
    dotProduct v ((lam • X + gam • V + eta • (X * V + V * X) - h • (1 : Matrix _ _ ℝ)) *ᵥ v) =
      (lam * c - h) * dotProduct v v + (gam + 2 * eta * c) * dotProduct v (V *ᵥ v) := by
  intro v X V c
  have hd (i) (hi : v i ≠ 0) : (X *ᵥ v) i = c * v i :=
    localX_mulVec_cliqueChartVec_on_supp hq S hS hn ht hi
  have hx : dotProduct v (X *ᵥ v) = c * dotProduct v v := by
    rw [dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : v i = 0
    · simp [hi]
    · rw [hd i hi]; ring
  have hvx : dotProduct v ((V * X) *ᵥ v) = c * dotProduct v (V *ᵥ v) := by
    simp only [← mulVec_mulVec, V, opV, mulVec_diagonal, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : v i = 0
    · simp [hi]
    · rw [hd i hi]; ring
  have hxv : dotProduct v ((X * V) *ᵥ v) = c * dotProduct v (V *ᵥ v) := by
    rw [← hvx, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, transpose_mul,
      show Xᵀ = X from (localX_isSymm hq).eq, show Vᵀ = V from Matrix.diagonal_transpose _,
      dotProduct_comm]
  simp only [sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_add,
    dotProduct_smul, smul_eq_mul, hx, hvx, hxv]
  ring

/-- Exact unprojected mean. The effective clique size is `c = (n - 4) / √q`. -/
theorem forcing_mean_eq (hq : Fintype.card K % 4 = 1) (S : Finset (Option K))
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1) (hn : 5 ≤ S.card)
    (hD : 0 < (localSet K).card)
    (hF : (cliqueFrame S).trace / ((localSet K).card : ℝ) = 1)
    (b lam gam eta h : ℝ) :
    let c := ((S.card : ℝ) - 4) / Real.sqrt (Fintype.card K)
    let μ := ((orderedQuadruples S).card : ℝ)⁻¹ *
      ∑ q ∈ orderedQuadruples S, quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2
    (cliqueFrame S * (forcingY K b lam gam eta - h • 1)).trace / ((localSet K).card : ℝ) =
      (3 * c / 4 + gam + 2 * eta * c) * μ + lam * c - h := by
  intro c μ
  let X := localX K
  let V := opV K
  let D := lam • X + gam • V + eta • (X * V + V * X) - h • (1 : Matrix _ _ ℝ)
  have he : forcingY K b lam gam eta - h • 1 = opBb K b + D := by
    unfold forcingY D X V
    abel
  have hid := frame_pairing (S := S) hD (1 : Matrix (localSet K) (localSet K) ℝ)
  simp only [Matrix.mul_one, one_mulVec, hF] at hid
  have hd : (cliqueFrame S * D).trace / ((localSet K).card : ℝ) =
      (lam * c - h) * 1 + (gam + 2 * eta * c) * μ := by
    rw [frame_pairing hD, hid, show μ = _ from
      (tau_cliqueFrame_mul_opV_eq hq S hS (by omega)).symm]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hs := shift_pairing hq S hS (by omega) ht lam gam eta h
    change dotProduct _ (D *ᵥ _) = (lam * c - h) * _ + (gam + 2 * eta * c) * _ at hs
    rw [hs]
    ring
  rw [he, Matrix.mul_add, trace_add, add_div, tau_cliqueFrame_mul_opBb_eq hq S hS hn, hd]
  unfold c μ
  ring

/-- Cost of inserting the sign projection when each nonidentity mixed mean
is bounded by `ε`. The five errors enter before division by six. -/
theorem sign_projection_mean_ge (hq : Fintype.card K % 4 = 1) (S : Finset (Option K))
    (hD : 0 < (localSet K).card) {D : Matrix (localSet K) (localSet K) ℝ}
    (hDs : D.IsSymm) (hP : signProj K * D = D * signProj K) {ε : ℝ}
    (hmix : ∀ π : Equiv.Perm (Fin 3), π ≠ 1 →
      ((orderedTriples S).card : ℝ)⁻¹ * ∑ t ∈ orderedTriples S,
        |dotProduct (D *ᵥ cliqueChartVec S t) (permMat K π *ᵥ cliqueChartVec S t)| ≤ ε) :
    ((cliqueFrame S * D).trace / ((localSet K).card : ℝ) - 5 * ε) / 6 ≤
      (cliqueFrame S * (signProj K * D * signProj K)).trace / ((localSet K).card : ℝ) := by
  let term (π : Equiv.Perm (Fin 3)) := ((Equiv.Perm.sign π : ℤ) : ℝ) *
    ((cliqueFrame S * (D * permMat K π)).trace / ((localSet K).card : ℝ))
  have he : (cliqueFrame S * (signProj K * D * signProj K)).trace / ((localSet K).card : ℝ) =
      (1 / 6 : ℝ) * ∑ π, term π := by
    rw [hP, Matrix.mul_assoc D, signProj_mul_self hq]
    simp only [signProj, Matrix.mul_smul, Matrix.mul_sum, trace_smul, trace_sum,
      smul_eq_mul, term, mul_div_assoc, Finset.sum_div]
  have hid : permMat K 1 = 1 := by
    ext i j
    simp only [permMat, Matrix.of_apply, permPGL_one, pgl2Act_one, Matrix.one_apply,
      Option.some.injEq, Subtype.ext_iff, eq_comm]
  have h1 : term 1 = (cliqueFrame S * D).trace / ((localSet K).card : ℝ) := by
    simp [term, hid]
  let T := Finset.univ.erase (1 : Equiv.Perm (Fin 3))
  have ht : T.card = 5 := by
    unfold T
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin]
    decide
  have hlow : ∑ _π ∈ T, -ε ≤ ∑ π ∈ T, term π := by
    refine Finset.sum_le_sum fun π hπ => ?_
    suffices h : |term π| ≤ ε from (abs_le.mp h).1
    have hsg : |((Equiv.Perm.sign π : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> norm_num [h]
    unfold term
    rw [abs_mul, hsg, one_mul, frame_pairing hD, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ((orderedTriples S).card : ℝ)⁻¹)]
    refine le_trans ?_ (hmix π (Finset.ne_of_mem_erase hπ))
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
    refine Finset.sum_le_sum fun t _ => ?_
    rw [← mulVec_mulVec, Matrix.dotProduct_mulVec, ← mulVec_transpose, hDs.eq]
  rw [Finset.sum_const, ht, nsmul_eq_mul, Nat.cast_ofNat] at hlow
  rw [he, ← Finset.add_sum_erase _ _ (Finset.mem_univ 1), h1]
  linarith only [hlow]

private lemma count_from_sqrt {a b t n k : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hn : 0 < n) (hk : 0 ≤ k) (h : a ≤ b * Real.sqrt t * Real.sqrt (k / n)) :
    n * max 0 a ^ 2 / (b ^ 2 * t) ≤ k := by
  have h0 : max 0 a ≤ b * Real.sqrt t * Real.sqrt (k / n) :=
    max_le (by positivity) h
  have hs := pow_le_pow_left₀ (le_max_left _ _) h0 2
  rw [mul_pow, mul_pow, Real.sq_sqrt ht, Real.sq_sqrt (by positivity)] at hs
  rcases eq_or_lt_of_le (mul_nonneg (sq_nonneg b) ht) with he | he
  · rw [← he, div_zero]; exact hk
  rw [div_le_iff₀ he]
  refine (mul_le_mul_of_nonneg_left hs hn.le).trans_eq ?_
  field_simp

/-- Finite sign-space forcing. Insert the rich-projectivity constant `C`, an operator
norm bound `M` and a common error `ε` for the five nonidentity mixed forms of `Y - h I`.
With bounded `M` and `C`, a fixed positive gap gives a count of order at least
`q / log q` when the clique size is comparable to `√q`. -/
theorem forcing_eigenvalue_count_ge [Fintype (PGL(Fin 2, K))]
    (hq : Fintype.card K % 4 = 1) {A : Finset K} (hA : (paleyGraph K hq).IsClique (A : Set K))
    (hn : 6 ≤ (insert none (A.image some)).card) (hD : 0 < (localSet K).card)
    {C : ℝ} (hC : 0 ≤ C)
    (hrich : ∀ k : ℕ, 3 ≤ k → k ≤ (insert none (A.image some)).card →
      let S := insert none (A.image some)
      ((Finset.univ.filter fun g : PGL(Fin 2, K) =>
        k ≤ (S ∩ S.image (pgl2Act g)).card).card : ℝ) ≤ C * (S.card : ℝ) ^ 6 / (k : ℝ) ^ 5)
    (b lam gam eta h : ℝ) (hg : 0 ≤ gam) (he : 0 ≤ eta) {M ε : ℝ}
    (hM : matOpNormLe (forcingY K b lam gam eta) M)
    (hmix : ∀ π : Equiv.Perm (Fin 3), π ≠ 1 →
      let S := insert none (A.image some)
      let D := forcingY K b lam gam eta - h • 1
      ((orderedTriples S).card : ℝ)⁻¹ * ∑ t ∈ orderedTriples S,
        |dotProduct (D *ᵥ cliqueChartVec S t) (permMat K π *ᵥ cliqueChartVec S t)| ≤ ε) :
    let n := ((insert none (A.image some)).card : ℝ)
    let q := (Fintype.card K : ℝ)
    let c := (n - 4) / Real.sqrt q
    let μ₀ := c - (6 * n - 8) * Real.sqrt q / ((n - 1) * (n - 2) * (n - 3))
    let gap := ((3 * c / 4 + gam + 2 * eta * c) * μ₀ + lam * c - h - 5 * ε) / 6
    ((localSet K).card : ℝ) * max 0 gap ^ 2 /
        ((M + |h|) ^ 2 * (36 * C * (q / n ^ 2) * (1 + Real.log n))) ≤
      (forcingCount (forcingY_isSymm hq b lam gam eta) signProj_isSymm h : ℝ) := by
  intro n q c μ₀ gap
  let S := insert none (A.image some)
  let Y := forcingY K b lam gam eta
  let D := Y - h • 1
  let F := cliqueFrame S
  let P := signProj K
  let N : ℝ := (localSet K).card
  let T := 36 * C * (q / n ^ 2) * (1 + Real.log n)
  have hY : Y.IsSymm := forcingY_isSymm hq b lam gam eta
  have hDs : D.IsSymm := by
    rw [IsSymm, show D = Y - h • 1 from rfl, transpose_sub, hY.eq, transpose_smul, transpose_one]
  have hPY : P * Y = Y * P := commute_signProj_forcingY hq b lam gam eta
  have hPD : P * D = D * P := by
    simp only [D, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_one, hPY]
  have hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1 := by
    intro x hx y hy hxy
    rw [projConfR_eq hq, Basic.projConferenceMatrix_on_clique hq hA hx hy, ite_eq_right hxy]
    norm_num
  have hn5 : 5 ≤ S.card := le_trans (by decide : 5 ≤ 6) hn
  have hn6 : (6 : ℝ) ≤ n := by unfold n; exact_mod_cast hn
  have hc : 0 ≤ c := div_nonneg (by linarith only [hn6]) (Real.sqrt_nonneg _)
  have hT : 0 ≤ T := by
    have hl := Real.log_nonneg (by linarith only [hn6] : 1 ≤ n)
    unfold T q
    positivity
  have hN : 0 < N := by unfold N; exact_mod_cast hD
  have hm := forcing_mean_eq hq S hS hn5 hD (tau_cliqueFrame hq hA (by omega) hD)
    b lam gam eta h
  have hlow : gap ≤ ((F * D).trace / N - 5 * ε) / 6 := by
    have hμ := clique_mean_quartetV_ge hq S hS hn5
    have hw : 0 ≤ 3 * c / 4 + gam + 2 * eta * c := by positivity
    unfold gap
    rw [show (F * D).trace / N = _ from hm]
    gcongr
  have hproj := sign_projection_mean_ge hq S hD hDs hPD hmix
  have hspec := spectral_forcing_eigenvalue_bound
    (by simpa using hD : 0 < Fintype.card (localSet K)) hY (cliqueFrame_isSymm S)
    (frame_psd S) signProj_isSymm (signProj_mul_self hq) hPY hM h
  simp only [Fintype.card_coe] at hspec
  have hframe : (F * F).trace / N ≤ T := tau_cliqueFrame_sq_le hq hA hn hD hC hrich
  have hMh := add_nonneg hM.1 (abs_nonneg h)
  apply count_from_sqrt hMh hT hN (Nat.cast_nonneg _)
  exact ((hlow.trans hproj).trans hspec).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hframe) hMh) (Real.sqrt_nonneg _))

end SignSpace

end Paley.Quartet

end
