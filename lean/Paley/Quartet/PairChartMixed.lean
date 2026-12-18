/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Quartet.AsymptoticForcing

/-!
# Mixed forms in pair charts

Fix two marks and use one chart for all choices of the third. The change of chart
preserves the conference matrix and both pair kernels. Extending the local vectors
by zero gives the inputs of `mixed_form_decay`. A cutoff proportional to the clique
size gives uniform decay, first taking the size large and then the proportion small.
-/

open scoped LinearAlgebra.Projectivization Matrix MatrixGroups Pointwise Topology

public section

namespace Paley.Quartet

open Spectral Matrix

/-- Uniform bound on the normalized signed Mellin sums. -/
@[expose] def MellinUniformBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1),
    let hq4 : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp4
    ∀ η : MulChar (ZMod p) ℂ, ‖Paley.mellinSignedSum (ZMod p) hq4 η‖ ≤ 2

/-- Hasse bound on the normalized Legendre traces. -/
@[expose] def LegendreHasseBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_hp4 : p % 4 = 1) (x : localSet (ZMod p)),
    |vertexV (ZMod p) x| ≤ 2

noncomputable section

private abbrev Perm := Equiv.Perm (Fin 3)
private abbrev Pins (K : Type*) := Option K × Option K
private abbrev Triple (K : Type*) := Option K × Option K × Option K
private abbrev Mat (α : Type*) := Matrix α α ℝ

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

private def incl (x : localSet K) : squareSet K :=
  ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp x.property).2.1⟩⟩

private lemma incl_inj : Function.Injective (incl (K := K)) :=
  fun _ _ h => Subtype.ext (congrArg (fun z : squareSet K => z.val) h)

private def rotate (hq : Fintype.card K % 4 = 1) (σ : Perm) (D : Mat (localSet K)) :=
  D.submatrix (permLocal hq σ) (permLocal hq σ)

private lemma perm_inj (hq : Fintype.card K % 4 = 1) (σ : Perm) :
    Function.Injective (permLocal hq σ) := by
  intro x y h
  apply Subtype.ext
  apply Option.some_injective
  apply (pgl2Act_bijective (permPGL σ)).1
  rw [permLocal_spec hq, permLocal_spec hq, h]

private lemma perm_conf (hq : Fintype.card K % 4 = 1) (σ : Perm)
    (x y : localSet K) :
    projConfR K (some (permLocal hq σ x).val) (some (permLocal hq σ y).val) =
      projConfR K (some x.val) (some y.val) := by
  obtain ⟨G, hG⟩ := Matrix.ProjGenLinGroup.mk_surjective (permPGL (K := K) σ)
  obtain ⟨hd, hs⟩ := permPGL_switch_const hq σ G hG
  rw [← permLocal_spec hq, ← permLocal_spec hq, ← hG, projConfR_switching hq, hd, one_mul,
    hs _ (.inr (.inr (.inr ⟨x, rfl⟩))), hs _ (.inr (.inr (.inr ⟨y, rfl⟩))), ← sq]
  have he : (quadraticChar K (switchScale G (refMark (σ⁻¹ 0)) : K) : ℝ) ^ 2 = 1 := by
    exact_mod_cast quadraticChar_sq_one (switchScale G (refMark (σ⁻¹ 0))).ne_zero
  rw [he, one_mul]

private abbrev secondPair : Perm := Equiv.swap 1 2
private abbrev thirdPair : Perm := Equiv.swap 0 1 * Equiv.swap 0 2

private def threePairs (hq : Fintype.card K % 4 = 1) (M : Mat (squareSet K)) :=
  let D := M.submatrix incl incl
  D + rotate hq secondPair D + rotate hq thirdPair D

private lemma rotated_entry (hq : Fintype.card K % 4 = 1) (σ : Perm)
    (x y : localSet K) :
    rotate hq σ ((unsignedPairKernel K).submatrix incl incl) x y =
      if x = y then 0 else (1 / (4 * Real.sqrt (Fintype.card K : ℝ))) *
        quartetV K (refMark (σ⁻¹ 0)) (refMark (σ⁻¹ 1)) (some x.val) (some y.val) := by
  have hm (i : Fin 3) : refMark (K := K) i = none ∨ refMark i = some (0 : K) ∨
      refMark i = some (1 : K) ∨ ∃ z : localSet K, refMark i = some z.val := by
    fin_cases i <;> simp [refMark]
  have he := quartetV_perm_invariance hq σ (hm (σ⁻¹ 0)) (hm (σ⁻¹ 1))
    (c := some x.val) (d := some y.val) (.inr (.inr (.inr ⟨x, rfl⟩)))
    (.inr (.inr (.inr ⟨y, rfl⟩)))
  simp only [pgl2Act_permPGL, show ∀ i, σ (σ⁻¹ i) = i from σ.apply_symm_apply,
    permLocal_spec hq] at he
  simp only [rotate, submatrix_apply, unsignedPairKernel, of_apply, incl_inj.eq_iff,
    (perm_inj hq σ).eq_iff]
  rw [← he]
  rfl

private lemma split_unsigned (hq : Fintype.card K % 4 = 1) :
    opB0 K = threePairs hq (unsignedPairKernel K) := by
  ext x y
  simp only [threePairs, Matrix.add_apply, rotated_entry]
  simp only [opB0, unsignedPairKernel, submatrix_apply, of_apply, incl_inj.eq_iff]
  rw [show secondPair⁻¹ 0 = 0 by decide, show secondPair⁻¹ 1 = 2 by decide,
    show thirdPair⁻¹ 0 = 1 by decide, show thirdPair⁻¹ 1 = 2 by decide]
  by_cases h : x = y <;> simp [h, refMark, incl, mul_add]

private lemma split_signed (hq : Fintype.card K % 4 = 1) :
    opB1 K = threePairs hq (signedPairKernel K) := by
  ext x y
  simp only [opB1, of_apply, split_unsigned hq, threePairs, rotate, Matrix.add_apply,
    submatrix_apply, signedPairKernel, incl, perm_conf hq, mul_add]

/-- Each anchor pair contributes a permuted compression of norm at most one half. -/
theorem matOpNormLe_opB1 (hq : Fintype.card K % 4 = 1)
    (hm : ∀ η : MulChar K ℂ, ‖Paley.mellinSignedSum K hq η‖ ≤ 2) :
    matOpNormLe (opB1 K) (3 / 2) := by
  have h := matOpNormLe_submatrix (matOpNormLe_signedPairKernel hq hm) incl incl_inj
  have hr (σ : Perm) := matOpNormLe_submatrix h _ (perm_inj hq σ)
  rw [split_signed hq, show (3 : ℝ) / 2 = 1 / 2 + 1 / 2 + 1 / 2 by norm_num]
  exact matOpNormLe_add (matOpNormLe_add h (hr secondPair)) (hr thirdPair)

theorem matOpNormLe_opV (hv : ∀ x, |vertexV K x| ≤ 2) : matOpNormLe (opV K) 2 :=
  matOpNormLe_diagonal (by norm_num) hv

private lemma linear_norm (hq : Fintype.card K % 4 = 1)
    (hm : ∀ η : MulChar K ℂ, ‖Paley.mellinSignedSum K hq η‖ ≤ 2) (b lam : ℝ) :
    matOpNormLe (opBb K b + lam • localX K) (|1 - b| * 3 + |b| * (3 / 2) + |lam| * 1) :=
  matOpNormLe_add (matOpNormLe_add (matOpNormLe_smul (matOpNormLe_opB0 hq) _)
    (matOpNormLe_smul (matOpNormLe_opB1 hq hm) _)) (matOpNormLe_smul (matOpNormLe_localX hq) _)

theorem matOpNormLe_forcingY (hq : Fintype.card K % 4 = 1)
    (hm : ∀ η : MulChar K ℂ, ‖Paley.mellinSignedSum K hq η‖ ≤ 2)
    (hv : ∀ x, |vertexV K x| ≤ 2) (b lam gam eta : ℝ) :
    matOpNormLe (forcingY K b lam gam eta)
      (|1 - b| * 3 + |b| * (3 / 2) + |lam| + |gam| * 2 + |eta| * 4) := by
  have hx := matOpNormLe_localX hq
  have hw := matOpNormLe_opV hv
  simpa only [forcingY, mul_one, one_mul, show (2 : ℝ) + 2 = 4 by norm_num] using
    matOpNormLe_add (matOpNormLe_add (linear_norm hq hm b lam) (matOpNormLe_smul hw gam))
      (matOpNormLe_smul (matOpNormLe_add (matOpNormLe_mul hx hw) (matOpNormLe_mul hw hx)) eta)

variable {b lam gam eta z c₀ : ℝ}

private lemma norm_pos (b : ℝ) : 0 < |1 - b| * 3 + |b| * (3 / 2) := by
  by_cases h : b = 0
  · subst b
    norm_num
  · positivity

theorem forcingNormBound_of_bounds (hm : MellinUniformBound) (hv : LegendreHasseBound) :
    ForcingNormBound b lam gam eta := by
  have := norm_pos b
  refine ⟨|1 - b| * 3 + |b| * (3 / 2) + |lam| + |gam| * 2 + |eta| * 4,
    by positivity, fun p _ hp => ?_⟩
  exact matOpNormLe_forcingY (by simpa [ZMod.card] using hp) (hm p hp) (hv p hp) _ _ _ _

theorem forcingNormBound_of_mellin (hm : MellinUniformBound) :
    ForcingNormBound b lam 0 0 := by
  have := norm_pos b
  refine ⟨|1 - b| * 3 + |b| * (3 / 2) + |lam| * 1, by positivity, fun p _ hp => ?_⟩
  simpa only [forcingY, zero_smul, add_zero] using
    linear_norm (K := ZMod p) (by simpa [ZMod.card] using hp) (hm p hp) b lam


private def chart (t : Triple K) : PGL(Fin 2, K) :=
  if h : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 then
    tripleChart h.1 h.2.1 h.2.2 else 1

private def back (g : PGL(Fin 2, K)) (x : K) := pgl2Act g⁻¹ (some x)

omit [Fintype K] [DecidableEq K] in
private lemma act_back (g : PGL(Fin 2, K)) (x : K) :
    pgl2Act g (back g x) = some x := by
  rw [back, ← pgl2Act_mul, mul_inv_cancel, pgl2Act_one]

private lemma vector_entry {S : Finset (Option K)} {t : Triple K}
    (ht : t ∈ orderedTriples S) (x : localSet K) :
    cliqueChartVec S t x =
      if back (chart t) x.val ∈ S then (Real.sqrt ((S.card - 3 : ℕ) : ℝ))⁻¹ else 0 := by
  have hd := (Finset.mem_filter.mp ht).2
  obtain ⟨h0, h1, h2⟩ := tripleChart_spec hd.1 hd.2.1 hd.2.2
  have hb := act_back (chart t) x.val
  rw [chart, dite_eq_left hd] at hb
  have hx := (Finset.mem_filter.mp x.property).2
  have hx0 : x.val ≠ 0 := by
    intro h
    simp [h] at hx
  have hx1 : x.val ≠ 1 := by
    intro h
    simp [h] at hx
  have hn : back (chart t) x.val ∉ ({t.1, t.2.1, t.2.2} : Finset _) := by
    rw [chart, dite_eq_left hd]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h)
    · rw [h, h0] at hb
      contradiction
    · rw [h, h1] at hb
      exact hx0 (Option.some.inj hb.symm)
    · rw [h, h2] at hb
      exact hx1 (Option.some.inj hb.symm)
  rw [cliqueChartVec, dite_eq_left ht]
  rw [chart, dite_eq_left hd] at hn ⊢
  unfold back at hn ⊢
  simp only [Finset.mem_sdiff, hn, not_false_eq_true, and_true]

private lemma perm_vec (hq : Fintype.card K % 4 = 1) (σ : Perm)
    (v : localSet K → ℝ) (x : localSet K) :
    (permMat K σ *ᵥ v) (permLocal hq σ x) = v x := by
  simp only [mulVec, dotProduct, permMat, of_apply, permLocal_spec hq, Option.some.injEq,
    ← Subtype.ext_iff, (perm_inj hq σ).eq_iff, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma perm_surj (hq : Fintype.card K % 4 = 1) (σ : Perm) :
    Function.Surjective (permLocal hq σ) :=
  Finite.surjective_of_injective (perm_inj hq σ)

private def Pinned (p : Pins K) (g : PGL(Fin 2, K)) : Prop :=
  pgl2Act g p.1 = none ∧ pgl2Act g p.2 = some 0 ∧
    ∀ a b, a ≠ p.1 → b ≠ p.1 → projConfR K (pgl2Act g a) (pgl2Act g b) =
      projConfR K p.1 a * projConfR K p.1 b * projConfR K a b

private lemma chart_pinned (hq : Fintype.card K % 4 = 1)
    {A : Finset K} (hA : (paleyGraph K hq).IsClique (A : Set K))
    {p : Pins K} {u : Option K}
    (ht : (p.1, p.2, u) ∈ orderedTriples (insert none (A.image some))) :
    Pinned p (chart (p.1, p.2, u)) := by
  obtain ⟨hm, hd⟩ := Finset.mem_filter.mp ht
  obtain ⟨ha, hb, hc⟩ := (show p.1 ∈ insert none (A.image some) ∧
      p.2 ∈ insert none (A.image some) ∧ u ∈ insert none (A.image some) by
    simpa only [Finset.mem_product] using hm)
  have hs : ∀ x ∈ insert none (A.image some), ∀ y ∈ insert none (A.image some),
      x ≠ y → projConfR K x y = 1 := by
    intro x hx y hy hxy
    rw [projConfR_eq hq, Basic.projConferenceMatrix_on_clique hq hA hx hy, ite_eq_right hxy]
    norm_num
  rw [chart, dite_eq_left hd]
  obtain ⟨h0, h1, h2⟩ := tripleChart_spec hd.1 hd.2.1 hd.2.2
  exact ⟨h0, h1, fun _ _ => projConfR_chart_switching hq h0 h1 h2
    (hs _ ha _ hb hd.1) (hs _ ha _ hc hd.2.1) (hs _ hb _ hc hd.2.2)⟩

private lemma return_conf (hq : Fintype.card K % 4 = 1) {p : Pins K}
    {g f : PGL(Fin 2, K)} (hg : Pinned p g) (hf : Pinned p f) (a b : Option K) :
    projConfR K (pgl2Act f a) (pgl2Act f b) = projConfR K (pgl2Act g a) (pgl2Act g b) := by
  have he (r : PGL(Fin 2, K)) (hr : Pinned p r) (x : Option K) (hx : x ≠ p.1) :
      projConfR K (pgl2Act r p.1) (pgl2Act r x) = 1 := by
    rw [hr.1]
    cases h : pgl2Act r x with
    | none => exact (hx ((pgl2Act_bijective r).1 (h.trans hr.1.symm))).elim
    | some y => exact projConfR_none_some hq y
  by_cases ha : a = p.1
  · subst a
    by_cases hb : b = p.1
    · rw [hb, hf.1, hg.1]
    rw [he f hf b hb, he g hg b hb]
  by_cases hb : b = p.1
  · subst b
    rw [projConfR_symm hq, he f hf a ha, projConfR_symm hq, he g hg a ha]
  rw [hf.2.2 _ _ ha hb, hg.2.2 _ _ ha hb]

private def readSquare (f : PGL(Fin 2, K)) : squareSet K ↪ Option K :=
  ⟨fun x => back f x.val, fun _ _ h =>
    Subtype.ext (Option.some.inj ((pgl2Act_bijective f⁻¹).1 h))⟩

private def Compatible (i : localSet K ↪ squareSet K) : Prop :=
  ∀ x y, projConfR K (some (i x).val) (some (i y).val) = projConfR K (some x.val) (some y.val) ∧
    quartetV K none (some 0) (some (i x).val) (some (i y).val) =
      quartetV K none (some 0) (some x.val) (some y.val)

private lemma return_embedding (hq : Fintype.card K % 4 = 1) {p : Pins K}
    {g f : PGL(Fin 2, K)} (hg : Pinned p g) (hf : Pinned p f) :
    ∃ i : localSet K ↪ squareSet K, Compatible i ∧
      ∀ x, readSquare f (i x) = back g x.val := by
  have hex (x : localSet K) :
      ∃ y : squareSet K, pgl2Act f (back g x.val) = some y.val := by
    cases h : pgl2Act f (back g x.val) with
    | none =>
      have he := (pgl2Act_bijective f).1 (h.trans hf.1.symm)
      have hx := act_back g x.val
      rw [he, hg.1] at hx
      contradiction
    | some y =>
      have he := return_conf hq hg hf (back g x.val) p.2
      rw [h, hf.2.1, hg.2.1, act_back, projConfR_some_some hq, projConfR_some_some hq,
        sub_zero, sub_zero, (Finset.mem_filter.mp x.property).2.1] at he
      exact ⟨⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by exact_mod_cast he⟩⟩, rfl⟩
  choose j hj using hex
  have hinj : Function.Injective j := by
    intro x y h
    have he := (pgl2Act_bijective f).1 ((hj x).trans (by rw [h, hj]))
    exact Subtype.ext (Option.some.inj ((pgl2Act_bijective g⁻¹).1 he))
  refine ⟨⟨j, hinj⟩, ?_, ?_⟩
  · intro x y
    change projConfR K (some (j x).val) (some (j y).val) = _ ∧
      quartetV K none (some 0) (some (j x).val) (some (j y).val) = _
    rw [← hj, ← hj, return_conf hq hg hf, act_back, act_back]
    refine ⟨rfl, ?_⟩
    have he (r : PGL(Fin 2, K)) (hr : Pinned p r) :
        quartetV K none (some 0) (pgl2Act r (back g x.val)) (pgl2Act r (back g y.val)) =
          (1 / Real.sqrt (Fintype.card K : ℝ)) *
            ∑ z, projConfR K (pgl2Act g p.1) (pgl2Act g z) *
              projConfR K (pgl2Act g p.2) (pgl2Act g z) *
              projConfR K (pgl2Act g (back g x.val)) (pgl2Act g z) *
              projConfR K (pgl2Act g (back g y.val)) (pgl2Act g z) := by
      unfold quartetV
      congr 1
      symm
      refine Fintype.sum_bijective _ (pgl2Act_bijective r) _ _ fun z => ?_
      rw [← hr.1, ← hr.2.1]
      simp only [return_conf hq hg hr]
    have h := (he f hf).trans (he g hg).symm
    rw [act_back, act_back] at h
    exact h
  · intro x
    change pgl2Act f⁻¹ (some (j x).val) = _
    rw [← hj, ← pgl2Act_mul, inv_mul_cancel, pgl2Act_one]


section Extension

variable {α β : Type*} [Fintype α] [Fintype β]

private def pad (i : α ↪ β) (v : α → ℝ) : β → ℝ := Function.extend i v 0

private lemma pad_dot (i : α ↪ β) (v : α → ℝ) (w : β → ℝ) :
    dotProduct (pad i v) w = ∑ x, v x * w (i x) := by
  symm
  refine Fintype.sum_of_injective i i.injective _ _ (fun y hy => ?_) (fun x => ?_)
  · simp only [pad, Function.extend_apply' (f := i) v (0 : β → ℝ) y hy, Pi.zero_apply, zero_mul]
  · rw [pad, i.injective.extend_apply]

private lemma pad_norm (i : α ↪ β) (v : α → ℝ) :
    dotProduct (pad i v) (pad i v) = dotProduct v v := by
  rw [pad_dot]
  simp only [pad, i.injective.extend_apply, dotProduct]

private lemma pad_form (i : α ↪ β) (M : Mat β) (v w : α → ℝ) :
    dotProduct (M *ᵥ pad i v) (pad i w) =
      dotProduct (M.submatrix i i *ᵥ v) w := by
  rw [dotProduct_comm, pad_dot, dotProduct_comm _ w]
  refine Finset.sum_congr rfl fun x _ => congrArg (w x * ·) ?_
  change dotProduct (M (i x)) (pad i v) = dotProduct _ _
  rw [dotProduct_comm, pad_dot, dotProduct_comm _ v]
  rfl

end Extension

-- This scaling of the common indicator makes the cross term exactly (n - 3) / n.
private def common (S : Finset (Option K)) (e : squareSet K ↪ Option K)
    (y : squareSet K) : ℝ :=
  if e y ∈ S then Real.sqrt ((S.card - 3 : ℕ) : ℝ) / S.card else 0

private lemma common_norm (S : Finset (Option K)) (e : squareSet K ↪ Option K) :
    dotProduct (common S e) (common S e) ≤ 1 := by
  let T := Finset.univ.filter fun y => e y ∈ S
  have hc : (T.card : ℝ) ≤ S.card := by
    exact_mod_cast Finset.card_le_card_of_injOn (s := T) (t := S) e
      (fun _ h => (Finset.mem_filter.mp h).2) e.injective.injOn
  have hm : ((S.card - 3 : ℕ) : ℝ) ≤ S.card := by exact_mod_cast Nat.sub_le _ _
  simp only [dotProduct, common, ← sq, ite_pow, zero_pow (by decide : 2 ≠ 0),
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [← mul_div_assoc]
  exact (div_le_div_of_nonneg_right (mul_le_mul hc hm (by positivity) (by positivity))
    (sq_nonneg _)).trans (by rw [← sq]; exact div_self_le_one _)

private lemma pad_close {S : Finset (Option K)} (hn : 6 ≤ S.card)
    {t : Triple K} (ht : t ∈ orderedTriples S)
    (hv : ∑ x, (cliqueChartVec S t x) ^ 2 = 1)
    {i : localSet K ↪ squareSet K} {e : squareSet K ↪ Option K}
    (hi : ∀ x, e (i x) = back (chart t) x.val) :
    let d := pad i (cliqueChartVec S t) - common S e
    Real.sqrt (dotProduct d d) ≤ Real.sqrt (6 / S.card) := by
  have hn' : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
  have hm : (0 : ℝ) < (S.card - 3 : ℕ) := by exact_mod_cast (by omega : 0 < S.card - 3)
  let r : ℝ := ((S.card - 3 : ℕ) : ℝ) / S.card
  have hcross : dotProduct (pad i (cliqueChartVec S t)) (common S e) = r := by
    rw [pad_dot, ← mul_one r, ← hv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [vector_entry ht, common, hi]
    split
    · unfold r
      have hs := Real.sqrt_pos.mpr hm
      field_simp
      rw [Real.sq_sqrt hm.le]
    · ring
  have hself : dotProduct (cliqueChartVec S t) (cliqueChartVec S t) = 1 := by
    simpa only [dotProduct, sq] using hv
  dsimp only
  apply Real.sqrt_le_sqrt
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, pad_norm, hself, hcross,
    dotProduct_comm (common S e), hcross]
  have hr : r = 1 - 3 / S.card := by
    unfold r
    rw [Nat.cast_sub (by omega : 3 ≤ S.card)]
    push_cast
    field_simp
  rw [hr, div_eq_mul_inv, div_eq_mul_inv]
  linarith only [common_norm S e]

private lemma weighted_support (hq : Fintype.card K % 4 = 1)
    {S : Finset (Option K)} (hn : 6 ≤ S.card) {p : Pins K} {u : Option K}
    (ht : (p.1, p.2, u) ∈ orderedTriples S) (π : Perm)
    (d : localSet K → ℝ) (hd : ∀ x, |d x| ≤ 2)
    {i : localSet K ↪ squareSet K} {e : squareSet K ↪ Option K}
    (hi : ∀ x, e (i x) = back (chart (p.1, p.2, u)) x.val) :
    let w := pad i (diagonal d *ᵥ permMat K π *ᵥ cliqueChartVec S (p.1, p.2, u))
    ∀ y, w y ≠ 0 → e y ∈ S.image (pgl2Act (markPerm π p u)) ∧
      |w y| ≤ 4 / Real.sqrt S.card := by
  intro w y hy
  obtain ⟨x, rfl⟩ : ∃ x, i x = y := by
    by_contra h
    exact hy (Function.extend_apply' _ _ _ h)
  obtain ⟨a, rfl⟩ := perm_surj hq π x
  unfold w pad at hy ⊢
  rw [i.injective.extend_apply, mulVec_diagonal, perm_vec hq, vector_entry ht] at hy ⊢
  split at hy
  next ha =>
    rw [ite_eq_left ha]
    constructor
    · refine Finset.mem_image.mpr ⟨_, ha, ?_⟩
      rw [hi, back, back, ← permLocal_spec hq, markPerm, dite_eq_left
        (Finset.mem_filter.mp ht).2, triplePermMap, chart, dite_eq_left (Finset.mem_filter.mp ht).2,
        pgl2Act_mul, ← pgl2Act_mul _ _ (some a.val), mul_inv_cancel, pgl2Act_one,
        pgl2Act_mul]
    · have hm : (0 : ℝ) < (S.card - 3 : ℕ) := by exact_mod_cast (by omega : 0 < S.card - 3)
      have hs : Real.sqrt S.card ≤ 2 * Real.sqrt ((S.card - 3 : ℕ) : ℝ) := by
        rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt hm.le]
        constructor
        · positivity
        · norm_num
          exact_mod_cast (by omega : S.card ≤ 4 * (S.card - 3))
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt ((S.card - 3 : ℕ) : ℝ))⁻¹),
        ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      exact (mul_le_mul (hd _) hs (by positivity) (by norm_num)).trans_eq (by ring)
  next => simp at hy

private lemma weighted_norm (hq : Fintype.card K % 4 = 1)
    (π : Perm) (d : localSet K → ℝ) (hd : ∀ x, |d x| ≤ 2)
    (i : localSet K ↪ squareSet K) (v : localSet K → ℝ) (hv : ∑ x, (v x) ^ 2 = 1) :
    let w := pad i (diagonal d *ᵥ permMat K π *ᵥ v)
    Real.sqrt (dotProduct w w) ≤ 2 := by
  have he : dotProduct (permMat K π *ᵥ v) (permMat K π *ᵥ v) = 1 := by
    rw [← hv]
    symm
    refine Fintype.sum_bijective _ ⟨perm_inj hq π, perm_surj hq π⟩ _ _ fun x => ?_
    rw [perm_vec hq, sq]
  dsimp only
  rw [pad_norm, Real.sqrt_le_iff]
  refine ⟨by norm_num, ((matOpNormLe_diagonal (by norm_num) hd).2 _).trans ?_⟩
  rw [he, mul_one]


/-- Mean absolute mixed form for one matrix and one permutation. -/
@[expose] def mixedMean (S : Finset (Option K)) (D : Matrix (localSet K) (localSet K) ℝ)
    (π : Equiv.Perm (Fin 3)) : ℝ :=
  ((orderedTriples S).card : ℝ)⁻¹ * ∑ t ∈ orderedTriples S,
    |dotProduct (D *ᵥ cliqueChartVec S t) (permMat K π *ᵥ cliqueChartVec S t)|

private def Stable (M : Mat (squareSet K)) : Prop :=
  ∀ i : localSet K ↪ squareSet K, Compatible i → M.submatrix i i = M.submatrix incl incl

private def decayError (C : ℝ) (n k : ℕ) : ℝ :=
  1 * 2 * Real.sqrt (6 / n) + Real.sqrt (Real.sqrt ((1 * 4) ^ 4 *
    (((k : ℝ) / n) ^ 2 + 2 / ((n - 2 : ℕ) : ℝ) +
      2 * C * (n : ℝ) ^ 8 /
        (n * ((n - 1 : ℕ) : ℝ) * (((n - 2 : ℕ) : ℝ) ^ 2) * (k : ℝ) ^ 5))))

private def Rich [Fintype (PGL(Fin 2, K))] (S : Finset (Option K)) (C : ℝ) : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ S.card →
    ((Finset.univ.filter fun g : PGL(Fin 2, K) =>
      k ≤ (S ∩ S.image (pgl2Act g)).card).card : ℝ) ≤ C * (S.card : ℝ) ^ 6 / (k : ℝ) ^ 5

omit [Fintype K] [Field K] in
private lemma sum_pins (S : Finset (Option K)) (F : Triple K → ℝ) :
    ∑ t ∈ orderedTriples S, F t =
      ∑ p ∈ S.offDiag, ∑ u ∈ (S.erase p.1).erase p.2, F (p.1, p.2, u) := by
  rw [Finset.sum_sigma' S.offDiag (fun p => (S.erase p.1).erase p.2)
    (fun p u => F (p.1, p.2, u))]
  refine Finset.sum_bij (fun t _ => ⟨(t.1, t.2.1), t.2.2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t ht
    simp only [Finset.mem_sigma, Finset.mem_offDiag, Finset.mem_erase]
    simp only [orderedTriples, Finset.mem_filter, Finset.mem_product] at ht
    grind
  · rintro ⟨a,b,c⟩ _ ⟨d,e,f⟩ _ h
    simpa [and_assoc] using h
  · rintro ⟨⟨a,b⟩,c⟩ h
    refine ⟨(a,b,c), ?_, rfl⟩
    simp only [orderedTriples, Finset.mem_filter, Finset.mem_product]
    simp only [Finset.mem_sigma, Finset.mem_offDiag, Finset.mem_erase] at h
    grind

omit [Fintype K] [Field K] in
private lemma pin_mem {S : Finset (Option K)} {p : Pins K} (hp : p ∈ S.offDiag)
    {u : Option K} (hu : u ∈ (S.erase p.1).erase p.2) :
    (p.1, p.2, u) ∈ orderedTriples S := by
  simp only [orderedTriples, Finset.mem_filter, Finset.mem_product]
  simp only [Finset.mem_offDiag, Finset.mem_erase] at hp hu
  grind

private lemma pair_decay [Fintype (PGL(Fin 2, K))] (hq : Fintype.card K % 4 = 1)
    {A : Finset K} (hA : (paleyGraph K hq).IsClique (A : Set K))
    (hn : 6 ≤ (insert none (A.image some)).card) {C : ℝ} (hC : 0 ≤ C)
    (hr : Rich (insert none (A.image some)) C)
    {k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ (insert none (A.image some)).card)
    {π : Perm} (hπ : π ≠ 1) {M : Mat (squareSet K)} (hM : matOpNormLe M 1)
    (hs : Stable M) {d : localSet K → ℝ} (hd : ∀ x, |d x| ≤ 2) :
    let S := insert none (A.image some)
    mixedMean S (diagonal d * M.submatrix incl incl) π ≤ decayError C S.card k := by
  intro S
  change 6 ≤ S.card at hn
  let U (p : Pins K) := (S.erase p.1).erase p.2
  let t (p : Pins K) u : Triple K := (p.1, p.2, u)
  have hex (p : Pins K) (hp : p ∈ S.offDiag) : ∃ f, Pinned p f := by
    have hu : 0 < (U p).card := by
      obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.mp hp
      unfold U
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
        Finset.card_erase_of_mem ha]
      omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hu
    exact ⟨_, chart_pinned hq hA (pin_mem hp hu)⟩
  choose! f hf using hex
  let e p := readSquare (f p)
  have he (p : Pins K) (hp : p ∈ S.offDiag) (u) (hu : u ∈ U p) :=
    return_embedding hq (chart_pinned hq hA (pin_mem hp hu)) (hf p hp)
  let _ : Nonempty (localSet K ↪ squareSet K) := ⟨⟨incl, incl_inj⟩⟩
  choose! i hi hb using he
  let v p u := cliqueChartVec S (t p u)
  let v' p u := pad (i p u) (v p u)
  let w p u := pad (i p u) (diagonal d *ᵥ permMat K π *ᵥ v p u)
  have hv (p) (hp : p ∈ S.offDiag) (u) (hu : u ∈ U p) :=
    sum_sq_cliqueChartVec hq hA (by omega : 4 ≤ S.card) (pin_mem hp hu)
  have hdec := mixed_form_decay S hn hπ hC hr hk hkn (fun _ => M)
    (fun p => common S (e p)) v' w e (B := 1) (L := 4) (W := 2) (δ := Real.sqrt (6 / S.card))
    (fun _ _ => hM) (fun _ _ => common_norm _ _)
    (fun p hp u hu => pad_close hn (pin_mem hp hu) (hv p hp u hu) (hb p hp u hu))
    (fun p hp u hu => weighted_norm hq π d hd _ _ (hv p hp u hu))
    (fun p hp u hu => weighted_support hq hn (pin_mem hp hu) π d hd (hb p hp u hu))
  refine le_trans (le_of_eq ?_) hdec
  rw [mixedMean, sum_pins, card_orderedTriples, Finset.offDiag_card, ← Nat.mul_sub_one,
    show S.card.descFactorial 3 = S.card * (S.card - 1) * (S.card - 2) by
      simp [Nat.descFactorial_succ, mul_comm], Nat.cast_mul,
    inv_mul_eq_div]
  congr 1
  refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun u hu => ?_
  unfold w v'
  rw [pad_form, hs _ (hi p hp u hu), ← mulVec_mulVec, dotProduct_comm,
    Matrix.dotProduct_mulVec, ← mulVec_transpose, diagonal_transpose, dotProduct_comm]


private def marks (t : Triple K) : Fin 3 → Option K := ![t.1, t.2.1, t.2.2]

private def reorder (σ : Perm) (t : Triple K) : Triple K :=
  (marks t (σ⁻¹ 0), marks t (σ⁻¹ 1), marks t (σ⁻¹ 2))

omit [Field K] [Fintype K] [DecidableEq K] in
private lemma marks_reorder (σ : Perm) (t : Triple K) (j : Fin 3) :
    marks (reorder σ t) j = marks t (σ⁻¹ j) := by
  fin_cases j <;> rfl

omit [Field K] [Fintype K] [DecidableEq K] in
private lemma undo_reorder (σ : Perm) (t : Triple K) : reorder σ⁻¹ (reorder σ t) = t := by
  rw [reorder]
  simp only [marks_reorder, inv_inv, show ∀ j, σ⁻¹ (σ j) = j from σ.symm_apply_apply]
  rfl

omit [Field K] [Fintype K] in
private lemma reorder_mem (σ : Perm) {S : Finset (Option K)} {t : Triple K}
    (ht : t ∈ orderedTriples S) : reorder σ t ∈ orderedTriples S := by
  simp only [orderedTriples, Finset.mem_filter, Finset.mem_product] at ht ⊢
  have hm (j) : marks t j ∈ S := by
    fin_cases j
    · exact ht.1.1
    · exact ht.1.2.1
    · exact ht.1.2.2
  have hi : Function.Injective (marks t) := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [marks, ht.2.1, ht.2.2.1, ht.2.2.2, Ne.symm ht.2.1, Ne.symm ht.2.2.1,
        Ne.symm ht.2.2.2]
  have hj := hi.comp σ⁻¹.injective
  exact ⟨⟨hm _, hm _, hm _⟩, hj.ne (by decide : (0 : Fin 3) ≠ 1),
    hj.ne (by decide : (0 : Fin 3) ≠ 2), hj.ne (by decide : (1 : Fin 3) ≠ 2)⟩

private lemma reorder_vec (hq : Fintype.card K % 4 = 1) (σ : Perm)
    {S : Finset (Option K)} {t : Triple K} (ht : t ∈ orderedTriples S) :
    cliqueChartVec S (reorder σ t) = permMat K σ *ᵥ cliqueChartVec S t := by
  have hd := (Finset.mem_filter.mp ht).2
  have hs (j) : pgl2Act (chart t) (marks t j) = refMark j := by
    rw [chart, dite_eq_left hd]
    obtain ⟨h0, h1, h2⟩ := tripleChart_spec hd.1 hd.2.1 hd.2.2
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
  have he (j) : pgl2Act (permPGL σ * chart t) (marks t (σ⁻¹ j)) = refMark j := by
    rw [pgl2Act_mul, hs, pgl2Act_permPGL, show σ (σ⁻¹ j) = j from σ.apply_symm_apply j]
  have hr := reorder_mem σ ht
  have h := (Finset.mem_filter.mp hr).2
  have hc : chart (reorder σ t) = permPGL σ * chart t := by
    rw [chart, dite_eq_left h]
    obtain ⟨h0, h1, h2⟩ := tripleChart_spec h.1 h.2.1 h.2.2
    exact pgl2Act_eq_of_eq_three h.1 h.2.1 h.2.2 (h0.trans (he 0).symm)
      (h1.trans (he 1).symm) (h2.trans (he 2).symm)
  funext y
  obtain ⟨x, rfl⟩ := perm_surj hq σ y
  rw [perm_vec hq, vector_entry ht, vector_entry hr, hc, back, back, ← permLocal_spec hq,
    _root_.mul_inv_rev, pgl2Act_mul, ← pgl2Act_mul (permPGL σ)⁻¹, inv_mul_cancel, pgl2Act_one]

private lemma rotate_mean (hq : Fintype.card K % 4 = 1) (S : Finset (Option K))
    (D : Mat (localSet K)) (σ π : Perm) :
    mixedMean S (rotate hq σ D) π = mixedMean S D (σ * π * σ⁻¹) := by
  unfold mixedMean
  congr 1
  refine Finset.sum_bij (fun t _ => reorder σ t) (fun _ ht => reorder_mem σ ht)
    (fun t _ u _ h => ?_) (fun u hu => ?_) (fun t ht => ?_)
  · simpa only [undo_reorder] using congrArg (reorder σ⁻¹) h
  · exact ⟨_, reorder_mem σ⁻¹ hu, by simpa only [inv_inv] using undo_reorder σ⁻¹ u⟩
  rw [reorder_vec hq σ ht, mulVec_mulVec _ (permMat K (σ * π * σ⁻¹)), ← permMat_mul hq,
    inv_mul_cancel_right, permMat_mul hq, ← mulVec_mulVec]
  congr 1
  have hb : Function.Bijective (permLocal hq σ) := ⟨perm_inj hq σ, perm_surj hq σ⟩
  refine Fintype.sum_bijective _ hb _ _ fun x => ?_
  rw [perm_vec hq]
  congr 1
  refine Fintype.sum_bijective _ hb _ _ fun y => ?_
  rw [perm_vec hq]
  rfl

private lemma mean_add (S : Finset (Option K)) (D E : Mat (localSet K)) (π : Perm) :
    mixedMean S (D + E) π ≤ mixedMean S D π + mixedMean S E π := by
  unfold mixedMean
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) (by positivity)
  rw [add_mulVec, add_dotProduct]
  exact abs_add_le _ _

private lemma mean_smul (S : Finset (Option K)) (D : Mat (localSet K)) (π : Perm) (a : ℝ) :
    mixedMean S (a • D) π = |a| * mixedMean S D π := by
  unfold mixedMean
  rw [mul_left_comm |a|, Finset.mul_sum _ _ |a|]
  simp only [smul_mulVec, smul_dotProduct, smul_eq_mul, abs_mul]


private def majorant (C τ x : ℝ) :=
  2 * Real.sqrt (6 * x) + Real.sqrt (Real.sqrt (4 ^ 4 *
    ((2 * τ) ^ 2 + 4 * x + (16 * C / τ ^ 5) * x)))

private lemma cutoff_le {C τ : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ)
    {n k : ℕ} (hn : 6 ≤ n) (hk : τ * n ≤ (k : ℝ)) (hk' : (k : ℝ) ≤ 2 * τ * n) :
    decayError C n k ≤ majorant C τ (1 / n) := by
  have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 : (n : ℝ) / 2 ≤ (↑(n - 1) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    linarith
  have h2 : (n : ℝ) / 2 ≤ (↑(n - 2) : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
    linarith
  unfold decayError majorant
  rw [one_mul, one_mul, ← mul_div_assoc, mul_one]
  refine add_le_add le_rfl (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) (by norm_num))))
  · exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hn0).mpr hk') _
  · exact (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
      (by positivity) h2).trans_eq (by field_simp; norm_num)
  · calc
      _ ≤ 2 * C * (n : ℝ) ^ 8 /
          (n * ((n : ℝ) / 2) * (((n : ℝ) / 2) ^ 2) * (τ * n) ^ 5) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        gcongr
      _ = _ := by field_simp; ring

open Filter in
private lemma small_cutoff {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      6 ≤ n ∧ ∃ k : ℕ, 3 ≤ k ∧ k ≤ n ∧ decayError C n k ≤ ε := by
  have hc : Continuous (fun τ : ℝ => Real.sqrt (Real.sqrt (4 ^ 4 * (2 * τ) ^ 2))) := by
    fun_prop
  have ht := (hc.tendsto 0).eventually_lt_const (u := ε) (by simpa using hε)
  obtain ⟨τ, hτ, ht', ht''⟩ := ((show ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x from
    self_mem_nhdsWithin).and
    ((ht.and (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).filter_mono
      nhdsWithin_le_nhds)).exists
  change 0 < τ at hτ
  change τ < 1 / 2 at ht''
  have hm : Continuous (majorant C τ) := by unfold majorant; fun_prop
  have hl := ((hm.tendsto 0).comp tendsto_one_div_atTop_nhds_zero_nat).eventually_lt_const
    (u := ε) (by simpa [majorant] using ht')
  have hb := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (3 / τ))
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 6, hb, hl] with n hn hlarge hsmall
  have hh : 3 ≤ τ * (n : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hτ).mp hlarge
  let k := ⌈τ * n⌉₊
  have hk : τ * n ≤ (k : ℝ) := Nat.le_ceil _
  have hk' : (k : ℝ) ≤ 2 * τ * n := by
    have hlt : (k : ℝ) < τ * n + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  refine ⟨hn, k, ?_, ?_, (cutoff_le hC hτ hn hk hk').trans (le_of_lt hsmall)⟩
  · exact_mod_cast hh.trans hk
  · have hle := mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) n)
      (show 2 * τ ≤ 1 by linarith)
    exact_mod_cast hk'.trans hle


-- Transfer the sealed estimate through the equivariant identification with Option.
private lemma rich_cliques :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime] [Fintype (PGL(Fin 2, ZMod p))]
      (hp4 : p % 4 = 1) (A : Finset (ZMod p)),
      (paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4)).IsClique (A : Set (ZMod p)) →
      Rich (insert none (A.image some)) C := by
  classical
  obtain ⟨C, hpos, hC⟩ := Paley.rich_projectivities
  refine ⟨C, hpos, ?_⟩
  intro p hp _ hp4 A hA k hk3 hkn
  let S := insert none (A.image some)
  have hp2 : p ≠ 2 := by omega
  have hSle : (S.card : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
    have hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp4
    have hb : (A.card : ℝ) ≤ Real.sqrt (p : ℝ) := by
      have h := Basic.paleyGraph_cliqueNum_le_sqrt (K := ZMod p) hq
      rw [ZMod.card] at h
      exact le_trans (Nat.cast_le.mpr hA.card_le_cliqueNum) h
    have h1 : (1 : ℝ) ≤ Real.sqrt p := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ p))
    unfold S
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _
      (Option.some_injective _), Nat.cast_add, Nat.cast_one]
    linarith
  change k ≤ S.card at hkn
  let Sp : Set (ℙ (ZMod p) (Fin 2 → ZMod p)) := optionEquivProj '' (S : Set _)
  have hSp_card : Sp.ncard = S.card := by
    rw [Set.ncard_image_of_injective _ optionEquivProj.injective, Set.ncard_coe_finset]
  have hbound := hC p hp2 Sp (by rw [hSp_card]; exact hSle) k hk3 (by rw [hSp_card]; exact hkn)
  rw [hSp_card] at hbound
  have hset : ((Finset.univ.filter fun g : PGL(Fin 2, ZMod p) =>
        k ≤ (S ∩ S.image (pgl2Act g)).card).card : ℝ) =
      ({g : PGL(Fin 2, ZMod p) | k ≤ (Sp ∩ g • Sp).ncard}.ncard : ℝ) := by
    rw [← Set.ncard_coe_finset]
    congr 2; ext g
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    have hcard_eq : (Sp ∩ g • Sp).ncard = (S ∩ S.image (pgl2Act g)).card := by
      have h1 : Sp ∩ g • Sp =
          optionEquivProj '' ((S ∩ S.image (pgl2Act g) :
            Finset (Option (ZMod p))) : Set (Option (ZMod p))) := by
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
            ⟨optionEquivProj x, ⟨x, hxS, rfl⟩,
              (optionEquivProj_pgl2Act g x).symm⟩⟩
      rw [h1, Set.ncard_image_of_injective _ optionEquivProj.injective,
        Set.ncard_coe_finset]
    rw [hcard_eq]
  exact hset.trans_le hbound

/-- Uniform vanishing of a single mixed mean over large prime-field cliques. -/
@[expose] def MixedMeanVanishes (c₀ : ℝ)
    (D : ∀ (p : ℕ) [Fact p.Prime], Matrix (localSet (ZMod p)) (localSet (ZMod p)) ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
    ∀ (hp4 : p % 4 = 1) (A : Finset (ZMod p)),
      (paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4)).IsClique (A : Set (ZMod p)) →
      c₀ * Real.sqrt (p : ℝ) ≤ (A.card : ℝ) →
      ∀ π : Equiv.Perm (Fin 3), π ≠ 1 → mixedMean (insert none (A.image some)) (D p) π ≤ ε

private abbrev Family := ∀ (p : ℕ) [Fact p.Prime], Mat (localSet (ZMod p))

private lemma pair_vanishes (hc : 0 < c₀)
    (M : ∀ (p : ℕ) [Fact p.Prime], Mat (squareSet (ZMod p)))
    (d : ∀ (p : ℕ) [Fact p.Prime], localSet (ZMod p) → ℝ)
    (hM : ∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 → matOpNormLe (M p) 1)
    (hs : ∀ (p : ℕ) [Fact p.Prime], Stable (M p))
    (hd : ∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 → ∀ x, |d p x| ≤ 2) :
    MixedMeanVanishes c₀ (fun p _ => diagonal (d p) * (M p).submatrix incl incl) := by
  intro ε hε
  obtain ⟨C, hC, hr⟩ := rich_cliques
  obtain ⟨N, hN⟩ := small_cutoff hC.le hε
  refine ⟨⌈((N : ℝ) / c₀) ^ 2⌉₊, ?_⟩
  intro p hp hlarge hp4 A hA hcard π hπ
  classical
  have hfin : Finite (PGL(Fin 2, ZMod p)) :=
    Finite.of_surjective _ Matrix.ProjGenLinGroup.mk_surjective
  let _ : Fintype (PGL(Fin 2, ZMod p)) := Fintype.ofFinite _
  let S := insert none (A.image some)
  have hn : N ≤ S.card := by
    have hle : ((N : ℝ) / c₀) ^ 2 ≤ p := (Nat.le_ceil _).trans (Nat.cast_le.mpr hlarge)
    have hsq := Real.sqrt_le_sqrt hle
    rw [Real.sqrt_sq (by positivity)] at hsq
    have hna : N ≤ A.card := by
      rw [mul_comm] at hcard
      exact_mod_cast ((div_le_iff₀ hc).mp hsq).trans hcard
    unfold S
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _
      (Option.some_injective _)]
    omega
  obtain ⟨hn6, k, hk, hkn, herr⟩ := hN S.card hn
  exact (pair_decay (by simpa [ZMod.card] using hp4) hA hn6 hC.le (hr p hp4 A hA)
    hk hkn hπ (hM p hp4) (hs p) (hd p hp4)).trans herr

private lemma unweighted (hc : 0 < c₀)
    (M : ∀ (p : ℕ) [Fact p.Prime], Mat (squareSet (ZMod p)))
    (hM : ∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 → matOpNormLe (M p) 1)
    (hs : ∀ (p : ℕ) [Fact p.Prime], Stable (M p)) :
    MixedMeanVanishes c₀ (fun p _ => (M p).submatrix incl incl) := by
  simpa only [diagonal_one, Matrix.one_mul] using
    pair_vanishes hc M (fun _ _ _ => 1) hM hs (by intros; norm_num)

private lemma small_add {D E : Family}
    (hD : MixedMeanVanishes c₀ D) (hE : MixedMeanVanishes c₀ E) :
    MixedMeanVanishes c₀ (fun p _ => D p + E p) := by
  intro ε hε
  obtain ⟨N, hN⟩ := hD (ε / 2) (by positivity)
  obtain ⟨L, hL⟩ := hE (ε / 2) (by positivity)
  refine ⟨max N L, fun p _ hp hp4 A hA hc π hπ => ?_⟩
  obtain ⟨hn, hl⟩ := max_le_iff.mp hp
  exact (mean_add _ _ _ _).trans ((add_le_add (hN p hn hp4 A hA hc π hπ)
    (hL p hl hp4 A hA hc π hπ)).trans_eq (add_halves ε))

private lemma small_smul {D : Family} (a : ℝ) (hD : MixedMeanVanishes c₀ D) :
    MixedMeanVanishes c₀ (fun p _ => a • D p) := by
  intro ε hε
  obtain ⟨N, hN⟩ := hD (ε / (|a| + 1)) (by positivity)
  refine ⟨N, fun p _ hp hp4 A hA hc π hπ => ?_⟩
  rw [mean_smul]
  exact (mul_le_mul (by linarith : |a| ≤ |a| + 1)
    (hN p hp hp4 A hA hc π hπ) (by unfold mixedMean; positivity) (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity))

private lemma three_vanish {D : Family}
    (M : ∀ (p : ℕ) [Fact p.Prime], Mat (squareSet (ZMod p)))
    (he : ∀ (p : ℕ) [Fact p.Prime] (hq : Fintype.card (ZMod p) % 4 = 1),
      D p = threePairs hq (M p))
    (hs : MixedMeanVanishes c₀ (fun p _ => (M p).submatrix incl incl)) :
    MixedMeanVanishes c₀ D := by
  intro ε hε
  obtain ⟨N, hN⟩ := hs (ε / 3) (by positivity)
  refine ⟨N, fun p _ hn hp4 A hA hc π hπ => ?_⟩
  have hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp4
  have h := hN p hn hp4 A hA hc
  have hr (σ : Perm) :
      mixedMean (insert none (A.image some)) (rotate hq σ ((M p).submatrix incl incl)) π ≤
        ε / 3 := by
    rw [rotate_mean]
    apply h
    intro heq
    apply hπ
    have := congrArg (fun x => σ⁻¹ * x * σ) heq
    simpa [mul_assoc] using this
  rw [he p hq]
  exact (mean_add _ _ _ _).trans ((add_le_add ((mean_add _ _ _ _).trans
    (add_le_add (h π hπ) (hr secondPair))) (hr thirdPair)).trans_eq (by ring))


private lemma stable_one : Stable (1 : Mat (squareSet K)) := by
  intro i _
  rw [submatrix_one i i.injective, submatrix_one incl incl_inj]

private def squareX (K : Type*) [Field K] [Fintype K] [DecidableEq K] : Mat (squareSet K) :=
  (projU K).submatrix (fun x => some x.val) (fun x => some x.val)

private lemma squareX_norm (hq : Fintype.card K % 4 = 1) : matOpNormLe (squareX K) 1 :=
  matOpNormLe_submatrix (matOpNormLe_projU hq) (fun x : squareSet K => some x.val)
    (fun _ _ h => Subtype.ext (Option.some.inj h))

private lemma stable_squareX : Stable (squareX K) := by
  intro i hi
  ext x y
  simp only [squareX, submatrix_apply, projU, Matrix.smul_apply, (hi x y).1, incl]

private lemma unsigned_entry {i : localSet K ↪ squareSet K} (hi : Compatible i)
    (x y : localSet K) :
    unsignedPairKernel K (i x) (i y) = unsignedPairKernel K (incl x) (incl y) := by
  simp only [unsignedPairKernel, of_apply, i.injective.eq_iff, incl_inj.eq_iff, (hi x y).2]
  rfl

private lemma stable_unsigned : Stable (unsignedPairKernel K) := by
  intro i hi
  ext x y
  exact unsigned_entry hi x y

private lemma stable_signed : Stable (signedPairKernel K) := by
  intro i hi
  ext x y
  simp only [submatrix_apply, signedPairKernel, of_apply, (hi x y).1, unsigned_entry hi]
  rfl

private lemma norm_one_of_half {α : Type*} [Fintype α] {M : Mat α}
    (h : matOpNormLe M (1 / 2)) : matOpNormLe M 1 :=
  ⟨by norm_num, fun v => (h.2 v).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (dotProduct_self_nonneg _))⟩

theorem mixedFormVanishes_one (hc : 0 < c₀) :
    MixedMeanVanishes c₀ (fun _ _ => 1) := by
  simpa only [submatrix_one incl incl_inj] using
    unweighted hc (fun _ _ => 1) (fun _ _ _ => matOpNormLe_one) (fun _ _ => stable_one)

theorem mixedFormVanishes_localX (hc : 0 < c₀) :
    MixedMeanVanishes c₀ (fun p _ => localX (ZMod p)) :=
  unweighted hc (fun p _ => squareX (ZMod p))
    (fun _ _ hp => squareX_norm (by simpa [ZMod.card] using hp)) (fun _ _ => stable_squareX)

theorem mixedFormVanishes_opV (hc : 0 < c₀) (hv : LegendreHasseBound) :
    MixedMeanVanishes c₀ (fun p _ => opV (ZMod p)) := by
  simpa only [submatrix_one incl incl_inj, Matrix.mul_one, opV] using
    pair_vanishes hc (fun _ _ => 1) (fun p _ => vertexV (ZMod p))
      (fun _ _ _ => matOpNormLe_one) (fun _ _ => stable_one) hv

theorem mixedFormVanishes_opV_mul_localX (hc : 0 < c₀) (hv : LegendreHasseBound) :
    MixedMeanVanishes c₀ (fun p _ => opV (ZMod p) * localX (ZMod p)) :=
  pair_vanishes hc (fun p _ => squareX (ZMod p)) (fun p _ => vertexV (ZMod p))
    (fun _ _ hp => squareX_norm (by simpa [ZMod.card] using hp)) (fun _ _ => stable_squareX) hv

private lemma reverse_mean (hq : Fintype.card K % 4 = 1) (S : Finset (Option K)) (π : Perm) :
    mixedMean S (localX K * opV K) π = mixedMean S (opV K * localX K) π⁻¹ := by
  have he : localX K * opV K = (opV K * localX K)ᵀ := by
    rw [transpose_mul, (localX_isSymm hq).eq, opV, diagonal_transpose]
  have hcom : opV K * localX K * permMat K π = permMat K π * (opV K * localX K) := by
    rw [Matrix.mul_assoc, ← commute_permMat_localX hq, ← Matrix.mul_assoc,
      ← commute_permMat_opV hq, Matrix.mul_assoc]
  unfold mixedMean
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [he, mulVec_transpose, ← Matrix.dotProduct_mulVec, mulVec_mulVec, hcom,
    ← mulVec_mulVec, Matrix.dotProduct_mulVec, ← mulVec_transpose, permMat_transpose,
    dotProduct_comm]

theorem mixedFormVanishes_localX_mul_opV (hc : 0 < c₀) (hv : LegendreHasseBound) :
    MixedMeanVanishes c₀ (fun p _ => localX (ZMod p) * opV (ZMod p)) := by
  intro ε hε
  obtain ⟨N, hN⟩ := mixedFormVanishes_opV_mul_localX hc hv ε hε
  refine ⟨N, fun p _ hn hp4 A hA hcard π hπ => ?_⟩
  rw [reverse_mean (by simpa [ZMod.card] using hp4)]
  exact hN p hn hp4 A hA hcard π⁻¹ (inv_ne_one.mpr hπ)

theorem mixedFormVanishes_opB0 (hc : 0 < c₀) :
    MixedMeanVanishes c₀ (fun p _ => opB0 (ZMod p)) := by
  refine three_vanish (fun p _ => unsignedPairKernel (ZMod p)) (fun _ _ => split_unsigned)
    (unweighted hc _ ?_ (fun _ _ => stable_unsigned))
  intro p _ hp
  exact norm_one_of_half (matOpNormLe_unsignedPairKernel (by simpa [ZMod.card] using hp))

theorem mixedFormVanishes_opB1 (hc : 0 < c₀) (hm : MellinUniformBound) :
    MixedMeanVanishes c₀ (fun p _ => opB1 (ZMod p)) := by
  refine three_vanish (fun p _ => signedPairKernel (ZMod p)) (fun _ _ => split_signed)
    (unweighted hc _ ?_ (fun _ _ => stable_signed))
  intro p _ hp
  exact norm_one_of_half
    (matOpNormLe_signedPairKernel (by simpa [ZMod.card] using hp) (hm p hp))

private lemma linear_vanish (hc : 0 < c₀) (hm : MellinUniformBound) :
    MixedMeanVanishes c₀ (fun p _ => opBb (ZMod p) b + lam • localX (ZMod p)) :=
  small_add (small_add (small_smul (1 - b) (mixedFormVanishes_opB0 hc))
    (small_smul b (mixedFormVanishes_opB1 hc hm))) (small_smul lam (mixedFormVanishes_localX hc))

private lemma shifted_vanish (hc : 0 < c₀)
    (hy : MixedMeanVanishes c₀ (fun p _ => forcingY (ZMod p) b lam gam eta)) :
    MixedFormVanishes b lam gam eta z c₀ := by
  intro ε hε
  obtain ⟨N, hN⟩ := hy (ε / 2) (by positivity)
  obtain ⟨L, hL⟩ := mixedFormVanishes_one hc (ε / 2 / (|z| + 1)) (by positivity)
  refine ⟨max N L, fun p _ hn hp4 A hA hcard h hh π hπ => ?_⟩
  obtain ⟨hn, hl⟩ := max_le_iff.mp hn
  let S := insert none (A.image some)
  let Y := forcingY (ZMod p) b lam gam eta
  change mixedMean S (Y - h • 1) π ≤ ε
  rw [sub_eq_add_neg, ← neg_smul]
  refine (mean_add _ _ _ _).trans ((add_le_add (hN p hn hp4 A hA hcard π hπ) ?_).trans_eq
    (add_halves ε))
  rw [mean_smul, abs_neg]
  exact (mul_le_mul hh (hL p hl hp4 A hA hcard π hπ) (by unfold mixedMean; positivity)
    (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))

/-- Mixed forms for the full forcing operator, uniformly over the allowed shifts. -/
theorem mixedFormVanishes_of_bounds (hc : 0 < c₀) (hm : MellinUniformBound)
    (hv : LegendreHasseBound) : MixedFormVanishes b lam gam eta z c₀ :=
  shifted_vanish hc (small_add
    (small_add (linear_vanish hc hm) (small_smul gam (mixedFormVanishes_opV hc hv)))
    (small_smul eta (small_add (mixedFormVanishes_localX_mul_opV hc hv)
      (mixedFormVanishes_opV_mul_localX hc hv))))

/-- With no vertex terms the signed Mellin estimate suffices. -/
theorem mixedFormVanishes_of_mellin (hc : 0 < c₀) (hm : MellinUniformBound) :
    MixedFormVanishes b lam 0 0 z c₀ := by
  apply shifted_vanish hc
  simpa only [forcingY, zero_smul, add_zero] using linear_vanish (b := b) (lam := lam) hc hm

theorem cliqueBound_c68634297_quartet_of_edge_mellin
    (hm : MellinUniformBound)
    (hedge : SignSpaceEdgeAt (qParamB : ℝ) 0 0 0 (35330 / 100000 : ℝ)) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) :=
  cliqueBound_c68634297_quartet_of_edge (forcingNormBound_of_mellin hm)
    (mixedFormVanishes_of_mellin (by positivity) hm) hedge

theorem cliqueBound_c68030_linear_of_edge_mellin
    (hm : MellinUniformBound)
    (hedge : SignSpaceEdgeAt (572792982099 / 1000000000000 : ℝ)
      (7389505918 / 1000000000000 : ℝ) 0 0 (35211 / 100000 : ℝ)) :
    paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal) :=
  cliqueBound_c68030_linear_of_edge (forcingNormBound_of_mellin hm)
    (mixedFormVanishes_of_mellin (by positivity) hm) hedge

theorem cliqueBound_c66605_dilation_of_edge_bounds
    (hm : MellinUniformBound) (hv : LegendreHasseBound)
    (hedge : SignSpaceEdgeAt (608788268242 / 1000000000000 : ℝ)
      (18185 / 1000000000000 : ℝ)
      ((13878429826 / 1000000000000 : ℝ) / (1497 / 1000 : ℝ))
      ((92075206593 / 1000000000000 : ℝ) / (1497 / 1000 : ℝ))
      (393460531394 / 1000000000000 : ℝ)) :
    paleyCliqueConst < ((66605 / 100000 : ℝ) : EReal) :=
  cliqueBound_c66605_dilation_of_edge (forcingNormBound_of_bounds hm hv)
    (mixedFormVanishes_of_bounds (by positivity) hm hv) hedge

theorem cliqueBound_c64180_semicircle_of_edge_bounds
    (hm : MellinUniformBound) (hv : LegendreHasseBound)
    (hedge : SignSpaceEdgeAt (608788268242 / 1000000000000 : ℝ)
      (18185 / 1000000000000 : ℝ) (13878429826 / 1000000000000 : ℝ)
      (92075206593 / 1000000000000 : ℝ) (393460531394 / 1000000000000 : ℝ)) :
    paleyCliqueConst < ((64180 / 100000 : ℝ) : EReal) :=
  cliqueBound_c64180_semicircle_of_edge (forcingNormBound_of_bounds hm hv)
    (mixedFormVanishes_of_bounds (by positivity) hm hv) hedge

end

end Paley.Quartet

end
