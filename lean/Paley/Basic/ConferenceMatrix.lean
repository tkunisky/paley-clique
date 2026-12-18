/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Paley.Frozen.Defs.PaleyCliqueConst
public import Paley.Frozen.Defs.PaleyGraph
public import Paley.Frozen.Defs.ProjConferenceMatrix

import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Basic Properties of the Paley Graph and Projective Conference Matrix

Establishes:
1. Self-complementarity of the Paley graph (`indepNum = cliqueNum`).
2. Entry formulas and orthogonality `C * C = q • 1` for `projConferenceMatrix`.
3. The conference-matrix clique bound `ω(G_q) ≤ √q`, equality when `q` is a square,
 and `paleyCliqueConst ≤ 1`.
-/

public section

namespace Paley.Basic

open Finset

section FiniteFieldBasics

lemma ringChar_ne_two_of_card_mod_four {K : Type*} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 1) : ringChar K ≠ 2 := by
  intro h2
  have : CharP K 2 := h2 ▸ ringChar.charP K
  obtain ⟨n, -, hcard⟩ := FiniteField.card K 2
  have hdiv : 2 ∣ Fintype.card K := by
    rw [hcard]
    exact dvd_pow_self 2 n.ne_zero
  omega

lemma card_ge_five_of_card_mod_four {K : Type*} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 1) : 5 ≤ Fintype.card K := by
  have h1 : 1 < Fintype.card K := Fintype.one_lt_card
  omega

lemma isSquare_neg_one_of_card_mod_four {K : Type*} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 1) : IsSquare (-1 : K) :=
  FiniteField.isSquare_neg_one_iff.mpr (by omega)

lemma quadraticChar_neg_one_of_card_mod_four {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) : quadraticChar K (-1) = 1 :=
  (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
    (isSquare_neg_one_of_card_mod_four hq)

lemma quadraticChar_sub_comm {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (x y : K) :
    quadraticChar K (x - y) = quadraticChar K (y - x) := by
  have h : x - y = (-1 : K) * (y - x) := by ring
  rw [h, map_mul, quadraticChar_neg_one_of_card_mod_four hq, one_mul]

private lemma cliqueNum_le_of_iso {A B : Type*} [Finite A] [Finite B]
    {G₁ : SimpleGraph A} {G₂ : SimpleGraph B} (φ : G₁ ≃g G₂) :
    G₁.cliqueNum ≤ G₂.cliqueNum := by
  classical
  obtain ⟨s, hs⟩ := G₁.exists_isNClique_cliqueNum
  have hcl : G₂.IsClique (s.image φ : Set B) := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h => hxy (congrArg φ h)
    exact φ.map_rel_iff.mpr (hs.isClique ha hb hab)
  calc G₁.cliqueNum = s.card := hs.card_eq.symm
    _ = (s.image φ).card := (Finset.card_image_of_injective s φ.injective).symm
    _ ≤ G₂.cliqueNum := hcl.card_le_cliqueNum

private lemma cliqueNum_eq_of_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.cliqueNum = H.cliqueNum :=
  le_antisymm (cliqueNum_le_of_iso e) (cliqueNum_le_of_iso e.symm)

/-- Multiplication by a fixed nonsquare yields a graph isomorphism between `G_qᶜ` and `G_q`. -/
theorem paleyGraph_indepNum_eq_cliqueNum {K : Type*} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 1) :
    (paleyGraph K hq).indepNum = (paleyGraph K hq).cliqueNum := by
  classical
  have h2 : ringChar K ≠ 2 := ringChar_ne_two_of_card_mod_four hq
  obtain ⟨r, hr_nsq⟩ := FiniteField.exists_nonsquare h2
  have hr_ne : r ≠ 0 := by
    rintro rfl
    exact hr_nsq ⟨0, by simp⟩
  have hqr : quadraticChar K r = -1 := by
    rcases quadraticChar_dichotomy (F := K) hr_ne with h1 | hm1
    · exact absurd ((quadraticChar_one_iff_isSquare hr_ne).mp h1) hr_nsq
    · exact hm1
  have hmul_sq : ∀ {a : K}, a ≠ 0 → (IsSquare (r * a) ↔ ¬ IsSquare a) := by
    intro a ha
    have hra : r * a ≠ 0 := mul_ne_zero hr_ne ha
    rw [← quadraticChar_one_iff_isSquare hra, ← quadraticChar_one_iff_isSquare ha, map_mul, hqr]
    rcases quadraticChar_dichotomy (F := K) ha with h1 | hm1
    · rw [h1]; decide
    · rw [hm1]; decide
  let e : (paleyGraph K hq)ᶜ ≃g paleyGraph K hq :=
    { toEquiv := Equiv.mulLeft₀ r hr_ne
      map_rel_iff' := by
        intro x y
        change (r * x ≠ r * y ∧ IsSquare (r * x - r * y)) ↔
          (x ≠ y ∧ ¬ (x ≠ y ∧ IsSquare (x - y)))
        constructor
        · rintro ⟨hne, hsq⟩
          have hxy : x ≠ y := fun h => hne (by simp [h])
          refine ⟨hxy, fun h => ?_⟩
          have hsub : r * x - r * y = r * (x - y) := by ring
          rw [hsub, hmul_sq (sub_ne_zero.mpr hxy)] at hsq
          exact hsq h.2
        · rintro ⟨hxy, hnot⟩
          refine ⟨fun h => hxy (mul_left_cancel₀ hr_ne h), ?_⟩
          have hsub : r * x - r * y = r * (x - y) := by ring
          rw [hsub, hmul_sq (sub_ne_zero.mpr hxy)]
          exact fun hsq => hnot ⟨hxy, hsq⟩ }
  rw [← SimpleGraph.cliqueNum_compl]
  exact cliqueNum_eq_of_iso e

end FiniteFieldBasics

section ConferenceMatrix

lemma projConferenceMatrix_some_some {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (x y : K) :
    projConferenceMatrix K hq (some x) (some y) = quadraticChar K (x - y) := by
  have hdet : Matrix.det (Matrix.of ![![x, (1 : K)], ![y, 1]]) = x - y := by
    simp [Matrix.det_fin_two]
  exact congrArg (quadraticChar K) hdet

lemma projConferenceMatrix_none_some {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (x : K) :
    projConferenceMatrix K hq none (some x) = 1 := by
  have hdet : Matrix.det (Matrix.of ![![(1 : K), 0], ![x, 1]]) = 1 := by
    simp [Matrix.det_fin_two]
  exact (congrArg (quadraticChar K) hdet).trans (map_one _)

lemma projConferenceMatrix_some_none {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (x : K) :
    projConferenceMatrix K hq (some x) none = 1 := by
  have hdet : Matrix.det (Matrix.of ![![x, (1 : K)], ![1, 0]]) = -1 := by
    simp [Matrix.det_fin_two]
  exact (congrArg (quadraticChar K) hdet).trans (quadraticChar_neg_one_of_card_mod_four hq)

lemma projConferenceMatrix_none_none {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) :
    projConferenceMatrix K hq none none = 0 := by
  have hdet : Matrix.det (Matrix.of ![![(1 : K), 0], ![1, 0]]) = 0 := by
    simp [Matrix.det_fin_two]
  exact (congrArg (quadraticChar K) hdet).trans quadraticChar_zero

lemma projConferenceMatrix_symm {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (u v : Option K) :
    projConferenceMatrix K hq u v = projConferenceMatrix K hq v u := by
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some y => rw [projConferenceMatrix_none_some, projConferenceMatrix_some_none]
  | some x =>
    cases v with
    | none => rw [projConferenceMatrix_some_none, projConferenceMatrix_none_some]
    | some y =>
      rw [projConferenceMatrix_some_some, projConferenceMatrix_some_some]
      exact quadraticChar_sub_comm hq x y

lemma projConferenceMatrix_isSymm {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) :
    (projConferenceMatrix K hq).IsSymm := by
  ext u v
  exact projConferenceMatrix_symm hq v u

lemma projConferenceMatrix_diag {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (u : Option K) :
    projConferenceMatrix K hq u u = 0 := by
  cases u with
  | none => exact projConferenceMatrix_none_none hq
  | some x => simp [projConferenceMatrix_some_some]

lemma projConferenceMatrix_sq_eq_one_of_ne {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) {u v : Option K} (huv : u ≠ v) :
    projConferenceMatrix K hq u v ^ 2 = 1 := by
  cases u with
  | none =>
    cases v with
    | none => exact absurd rfl huv
    | some y => rw [projConferenceMatrix_none_some]; norm_num
  | some x =>
    cases v with
    | none => rw [projConferenceMatrix_some_none]; norm_num
    | some y =>
      have hxy : x ≠ y := fun h => huv (by simp [h])
      rw [projConferenceMatrix_some_some]
      exact quadraticChar_sq_one (sub_ne_zero.mpr hxy)

/-- Key character sum identity: for distinct `x, y ∈ K`,
`∑ z : K, χ(x - z) * χ(z - y) = -1`. -/
lemma sum_quadraticChar_mul_sub {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) {x y : K} (hxy : x ≠ y) :
    ∑ z : K, quadraticChar K (x - z) * quadraticChar K (z - y) = -1 := by
  have h2 : ringChar K ≠ 2 := ringChar_ne_two_of_card_mod_four hq
  have hsplit : ∑ z : K, quadraticChar K (x - z) * quadraticChar K (z - y) =
      ∑ z ∈ univ.erase y, quadraticChar K (x - z) * quadraticChar K (z - y) := by
    rw [← Finset.add_sum_erase _ _ (mem_univ y)]
    simp
  rw [hsplit]
  have hterm : ∀ z ∈ univ.erase y,
      quadraticChar K (x - z) * quadraticChar K (z - y) =
        quadraticChar K ((z - x) / (z - y)) := by
    intro z hz
    have hzy : z - y ≠ 0 := sub_ne_zero.mpr (mem_erase.mp hz).1
    rw [quadraticChar_sub_comm hq x z, div_eq_mul_inv, map_mul]
    congr 1
    have hinv : quadraticChar K (z - y) * quadraticChar K (z - y)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hzy, map_one]
    have hsq : quadraticChar K (z - y) * quadraticChar K (z - y) = 1 := by
      simpa [pow_two] using quadraticChar_sq_one hzy
    exact (mul_left_cancel₀ (a := quadraticChar K (z - y))
      (by intro h0; rw [h0, zero_mul] at hsq; omega) (hsq.trans hinv.symm))
  rw [Finset.sum_congr rfl hterm]
  have hbij : ∑ z ∈ univ.erase y, quadraticChar K ((z - x) / (z - y)) =
      ∑ t ∈ univ.erase (1 : K), quadraticChar K t := by
    refine Finset.sum_bij (fun z _ => (z - x) / (z - y)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro z hz
      have hzy : z - y ≠ 0 := sub_ne_zero.mpr (mem_erase.mp hz).1
      refine mem_erase.mpr ⟨?_, mem_univ _⟩
      intro h1
      have : z - x = z - y := (div_eq_one_iff_eq hzy).mp h1
      exact hxy (by linear_combination -this)
    · intro z₁ hz₁ z₂ hz₂ heq
      have h1 : z₁ - y ≠ 0 := sub_ne_zero.mpr (mem_erase.mp hz₁).1
      have h2' : z₂ - y ≠ 0 := sub_ne_zero.mpr (mem_erase.mp hz₂).1
      have hcross : (z₁ - x) * (z₂ - y) = (z₂ - x) * (z₁ - y) := by
        rwa [div_eq_div_iff h1 h2'] at heq
      have hdiff : (z₁ - z₂) * (x - y) = 0 := by linear_combination hcross
      rcases mul_eq_zero.mp hdiff with hz | hxy'
      · exact sub_eq_zero.mp hz
      · exact absurd (sub_eq_zero.mp hxy') hxy
    · intro t ht
      have ht1 : t - 1 ≠ 0 := sub_ne_zero.mpr (mem_erase.mp ht).1
      refine ⟨(t * y - x) / (t - 1), mem_erase.mpr ⟨?_, mem_univ _⟩, ?_⟩
      · intro heq
        have hnum : t * y - x = y * (t - 1) := (div_eq_iff ht1).mp heq
        exact hxy (by linear_combination -hnum)
      · have hden : (t * y - x) / (t - 1) - y = (y - x) / (t - 1) := by
          field_simp [ht1]; ring
        have hnum : (t * y - x) / (t - 1) - x = t * (y - x) / (t - 1) := by
          field_simp [ht1]; ring
        rw [hnum, hden]
        have hyx : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
        field_simp [ht1, hyx]
  rw [hbij]
  have htot := quadraticChar_sum_zero h2
  rw [← Finset.add_sum_erase _ _ (mem_univ (1 : K))] at htot
  simp only [map_one] at htot
  linarith

/-- Orthogonality of the projective conference matrix: `C * C = q • I`. -/
theorem projConferenceMatrix_mul_self {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) :
    projConferenceMatrix K hq * projConferenceMatrix K hq =
      (Fintype.card K : ℤ) • (1 : Matrix (Option K) (Option K) ℤ) := by
  have h2 : ringChar K ≠ 2 := ringChar_ne_two_of_card_mod_four hq
  ext u v
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Fintype.sum_option]
  cases u with
  | none =>
    cases v with
    | none =>
      simp only [↓reduceIte, projConferenceMatrix_none_none, mul_zero, zero_add,
        projConferenceMatrix_none_some, projConferenceMatrix_some_none, mul_one,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    | some y =>
      simp only [reduceCtorEq, ↓reduceIte, projConferenceMatrix_none_none, zero_mul, zero_add,
        projConferenceMatrix_none_some, one_mul, projConferenceMatrix_some_some]
      have hshift : ∑ z : K, quadraticChar K (z - y) = ∑ a : K, quadraticChar K a :=
        Fintype.sum_equiv (Equiv.subRight y) _ _ (fun _ => rfl)
      rw [hshift, quadraticChar_sum_zero h2]
  | some x =>
    cases v with
    | none =>
      simp only [reduceCtorEq, ↓reduceIte, projConferenceMatrix_none_none, mul_zero, zero_add,
        projConferenceMatrix_some_none, mul_one, projConferenceMatrix_some_some]
      have hshift : ∑ z : K, quadraticChar K (x - z) = ∑ a : K, quadraticChar K a := by
        calc ∑ z : K, quadraticChar K (x - z)
            = ∑ z : K, quadraticChar K (z - x) :=
              Finset.sum_congr rfl (fun z _ => quadraticChar_sub_comm hq x z)
          _ = ∑ a : K, quadraticChar K a :=
              Fintype.sum_equiv (Equiv.subRight x) _ _ (fun _ => rfl)
      rw [hshift, quadraticChar_sum_zero h2]
    | some y =>
      simp only [Option.some.injEq, projConferenceMatrix_some_none, projConferenceMatrix_none_some,
        mul_one, projConferenceMatrix_some_some]
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte]
        have hsum : ∑ z : K, quadraticChar K (x - z) * quadraticChar K (z - x) =
            (Fintype.card K : ℤ) - 1 := by
          rw [← Finset.add_sum_erase _ _ (mem_univ x)]
          simp only [sub_self, quadraticChar_zero, mul_zero, zero_add]
          have h1 : ∀ z ∈ univ.erase x,
              quadraticChar K (x - z) * quadraticChar K (z - x) = 1 := by
            intro z hz
            have hzx : z - x ≠ 0 := sub_ne_zero.mpr (mem_erase.mp hz).1
            rw [quadraticChar_sub_comm hq x z, ← pow_two]
            exact quadraticChar_sq_one hzx
          rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (mem_univ x),
            Finset.card_univ, nsmul_eq_mul, mul_one]
          have hpos : 1 ≤ Fintype.card K := Fintype.card_pos
          omega
        omega
      · simp only [hxy, ↓reduceIte]
        rw [sum_quadraticChar_mul_sub hq hxy]
        ring

/-- Restriction of `projConferenceMatrix` to `A ∪ {∞}` for a clique `A` of `G_q`. -/
lemma projConferenceMatrix_on_clique {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) {A : Finset K} (hA : (paleyGraph K hq).IsClique (A : Set K))
    {u v : Option K} (hu : u ∈ insert none (A.image some)) (hv : v ∈ insert none (A.image some)) :
    projConferenceMatrix K hq u v = if u = v then 0 else 1 := by
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, projConferenceMatrix_diag]
  · simp only [huv, ↓reduceIte]
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact absurd rfl huv
      · rcases Finset.mem_image.mp hv' with ⟨y, _, rfl⟩
        exact projConferenceMatrix_none_some hq y
    · rcases Finset.mem_image.mp hu' with ⟨x, hx, rfl⟩
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact projConferenceMatrix_some_none hq x
      · rcases Finset.mem_image.mp hv' with ⟨y, hy, rfl⟩
        have hxy : x ≠ y := fun h => huv (by simp [h])
        have hadj : (paleyGraph K hq).Adj x y := hA hx hy hxy
        rw [projConferenceMatrix_some_some]
        exact (quadraticChar_one_iff_isSquare (sub_ne_zero.mpr hxy)).mpr hadj.2

/-- Energy identity `‖C 1_S‖₂² = q |S|` for any subset `S ⊆ ℙ¹(K)`. -/
lemma projConferenceMatrix_indicator_energy {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (S : Finset (Option K)) :
    ∑ u : Option K, (∑ v ∈ S, projConferenceMatrix K hq u v) ^ 2 =
      (Fintype.card K : ℤ) * (S.card : ℤ) := by
  let C := projConferenceMatrix K hq
  calc ∑ u : Option K, (∑ v ∈ S, C u v) ^ 2
      = ∑ u : Option K, ∑ v ∈ S, ∑ w ∈ S, C u v * C u w := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [pow_two, Finset.sum_mul_sum]
    _ = ∑ v ∈ S, ∑ w ∈ S, ∑ u : Option K, C v u * C u w := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        refine Finset.sum_congr rfl (fun u _ => ?_)
        dsimp only [C]
        rw [projConferenceMatrix_symm hq u v]
    _ = ∑ v ∈ S, ∑ w ∈ S, (C * C) v w := by
        refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w _ => rfl))
    _ = ∑ v ∈ S, ∑ w ∈ S,
          ((Fintype.card K : ℤ) • (1 : Matrix (Option K) (Option K) ℤ)) v w := by
        dsimp only [C]
        rw [projConferenceMatrix_mul_self hq]
    _ = ∑ v ∈ S, (Fintype.card K : ℤ) := by
        refine Finset.sum_congr rfl (fun v hv => ?_)
        simp [Matrix.one_apply, hv]
    _ = (Fintype.card K : ℤ) * (S.card : ℤ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-- Elementary quadratic-form proof of `|A|^2 ≤ q` for any clique `A` of `G_q`:
testing `C` on the indicator of `A ∪ {∞}` gives `|A|^2 (|A| + 1) ≤ ‖C v‖₂² = q (|A| + 1)`. -/
theorem paleyGraph_isNClique_sq_le {K : Type*} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 1) {k : ℕ} {A : Finset K}
    (hA : (paleyGraph K hq).IsNClique k A) :
    k ^ 2 ≤ Fintype.card K := by
  classical
  let C := projConferenceMatrix K hq
  let S : Finset (Option K) := insert none (A.image some)
  have hScard : S.card = k + 1 := by
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (Option.some_injective K), hA.card_eq]
  have hrow : ∀ u ∈ S, ∑ v ∈ S, C u v = (k : ℤ) := by
    intro u hu
    rw [Finset.sum_congr rfl (fun v hv => projConferenceMatrix_on_clique hq hA.isClique hu hv)]
    rw [← Finset.add_sum_erase _ _ hu]
    simp only [↓reduceIte, zero_add]
    have h1 : ∀ v ∈ S.erase u, (if u = v then (0 : ℤ) else 1) = 1 := by
      intro v hv
      have hne : u ≠ v := (mem_erase.mp hv).1.symm
      simp [hne]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem hu, hScard]
    simp
  have hnorm : ∑ u : Option K, (∑ v ∈ S, C u v) ^ 2 =
      (Fintype.card K : ℤ) * (k + 1 : ℤ) := by
    simpa [hScard] using projConferenceMatrix_indicator_energy hq S
  have hle : ∑ u ∈ S, (∑ v ∈ S, C u v) ^ 2 ≤ ∑ u : Option K, (∑ v ∈ S, C u v) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
  rw [Finset.sum_congr rfl (fun u hu => by rw [hrow u hu]), Finset.sum_const, hScard,
    nsmul_eq_mul, hnorm] at hle
  have hle' : ((k : ℤ) + 1) * (k : ℤ) ^ 2 ≤ (Fintype.card K : ℤ) * ((k : ℤ) + 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using hle
  have hpos : (0 : ℤ) < (k : ℤ) + 1 := by positivity
  have hsq_int : (k : ℤ) ^ 2 ≤ (Fintype.card K : ℤ) := by
    nlinarith
  exact_mod_cast hsq_int

theorem paleyGraph_cliqueNum_le_sqrt {K : Type*} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 1) :
    ((paleyGraph K hq).cliqueNum : ℝ) ≤ Real.sqrt (Fintype.card K : ℝ) := by
  obtain ⟨A, hA⟩ := (paleyGraph K hq).exists_isNClique_cliqueNum
  have hsq : (paleyGraph K hq).cliqueNum ^ 2 ≤ Fintype.card K :=
    paleyGraph_isNClique_sq_le hq hA
  have hsqR : ((paleyGraph K hq).cliqueNum : ℝ) ^ 2 ≤ (Fintype.card K : ℝ) := by
    exact_mod_cast hsq
  calc ((paleyGraph K hq).cliqueNum : ℝ)
      = Real.sqrt (((paleyGraph K hq).cliqueNum : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
    _ ≤ Real.sqrt (Fintype.card K : ℝ) := Real.sqrt_le_sqrt hsqR

/-- When `q = ℓ^2` is a square (`q ≡ 1 (mod 4)`), the fixed subfield of Frobenius `x ↦ x^ℓ`
is a clique of size `ℓ = √q` in `G_q`. -/
theorem paleyGraph_cliqueNum_eq_sqrt_of_isSquare {K : Type*} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 1) (hsq : IsSquare (Fintype.card K)) :
    ((paleyGraph K hq).cliqueNum : ℝ) = Real.sqrt (Fintype.card K : ℝ) := by
  classical
  apply le_antisymm (paleyGraph_cliqueNum_le_sqrt hq)
  rcases hsq with ⟨ℓ, hqℓ⟩
  have h2 : ringChar K ≠ 2 := ringChar_ne_two_of_card_mod_four hq
  obtain ⟨p, _, n, hp_prime, hcard_pow⟩ := FiniteField.card' K
  have hℓ_dvd : ℓ ∣ p ^ (n : ℕ) := by
    rw [← hcard_pow, hqℓ]
    exact dvd_mul_right ℓ ℓ
  obtain ⟨m, -, hℓ_eq⟩ := (Nat.dvd_prime_pow hp_prime).mp hℓ_dvd
  have : Fact p.Prime := ⟨hp_prime⟩
  have : ExpChar K p := expChar_prime K p
  have hfrob : ∀ x : K, iterateFrobenius K p m x = x ^ ℓ := by
    intro x
    rw [iterateFrobenius_def, hℓ_eq]
  have hℓ_ge_two : 2 ≤ ℓ := by
    have h5 : 5 ≤ Fintype.card K := card_ge_five_of_card_mod_four hq
    nlinarith
  have hℓ_odd : ℓ % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one ℓ with h0 | h1
    · exfalso
      have hdiv2 : 2 ∣ ℓ := Nat.dvd_of_mod_eq_zero h0
      rcases hdiv2 with ⟨r, hr⟩
      have : Fintype.card K = 4 * (r * r) := by rw [hqℓ, hr]; ring
      omega
    · exact h1
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf g = ℓ * ℓ - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      Fintype.card_units, hqℓ]
  have hprod_ord : (ℓ + 1) * (ℓ - 1) = ℓ * ℓ - 1 := by
    have h1 : 1 ≤ ℓ := by omega
    have h1sq : 1 ≤ ℓ * ℓ := by nlinarith
    zify [h1, h1sq]
    ring
  let f : Fin (ℓ - 1) → K := fun i => ((g ^ ((ℓ + 1) * i.val) : Kˣ) : K)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hunit : g ^ ((ℓ + 1) * i.val) = g ^ ((ℓ + 1) * j.val) := Units.ext hij
    have hi_lt : (ℓ + 1) * i.val < orderOf g := by
      rw [hord, ← hprod_ord]
      exact Nat.mul_lt_mul_of_pos_left i.isLt (by omega)
    have hj_lt : (ℓ + 1) * j.val < orderOf g := by
      rw [hord, ← hprod_ord]
      exact Nat.mul_lt_mul_of_pos_left j.isLt (by omega)
    have hmul_eq : (ℓ + 1) * i.val = (ℓ + 1) * j.val := by
      have hmod := pow_eq_pow_iff_modEq.mp hunit
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] at hmod
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega) hmul_eq)
  have hf_ne_zero : ∀ i : Fin (ℓ - 1), f i ≠ 0 := fun i => Units.ne_zero _
  have hf_pow : ∀ i : Fin (ℓ - 1), (f i) ^ ℓ = f i := by
    intro i
    have h1 : (g ^ ((ℓ + 1) * i.val)) ^ (ℓ - 1) = 1 := by
      rw [← pow_mul]
      have hexp : (ℓ + 1) * i.val * (ℓ - 1) = orderOf g * i.val := by
        rw [hord, ← hprod_ord]; ring
      rw [hexp, pow_mul, pow_orderOf_eq_one, one_pow]
    have h1K : (f i) ^ (ℓ - 1) = 1 := by
      simpa [f] using congrArg (Units.val (α := K)) h1
    calc (f i) ^ ℓ = (f i) ^ (ℓ - 1 + 1) := by congr 1; omega
      _ = (f i) ^ (ℓ - 1) * f i := pow_succ _ _
      _ = f i := by rw [h1K, one_mul]
  let S : Finset K := insert 0 (Finset.univ.image f)
  have hS_pow : ∀ x ∈ S, x ^ ℓ = x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact zero_pow (by omega)
    · rcases Finset.mem_image.mp hx' with ⟨i, _, rfl⟩
      exact hf_pow i
  have hS_card : S.card = ℓ := by
    have h0 : (0 : K) ∉ Finset.univ.image f := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun i hi => hf_ne_zero i hi
    rw [Finset.card_insert_of_notMem h0, Finset.card_image_of_injective _ hf_inj,
      Finset.card_univ, Fintype.card_fin]
    omega
  have hS_clique : (paleyGraph K hq).IsClique (S : Set K) := by
    intro x hx y hy hxy
    refine ⟨hxy, ?_⟩
    have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hsub_pow : (x - y) ^ ℓ = x - y := by
      rw [← hfrob, map_sub, hfrob, hfrob, hS_pow x hx, hS_pow y hy]
    have hsub_pow_pred : (x - y) ^ (ℓ - 1) = 1 := by
      have hmul : (x - y) ^ (ℓ - 1) * (x - y) = 1 * (x - y) := by
        rw [← pow_succ, (show ℓ - 1 + 1 = ℓ by omega), hsub_pow, one_mul]
      exact mul_right_cancel₀ hsub_ne hmul
    have hhalf : Fintype.card K / 2 = (ℓ - 1) * ((ℓ + 1) / 2) := by
      rw [hqℓ]
      set t := (ℓ + 1) / 2
      have ht : ℓ + 1 = 2 * t := by omega
      have h1 : 1 ≤ ℓ := by omega
      have hsq_eq : ℓ * ℓ = 2 * ((ℓ - 1) * t) + 1 := by
        zify [h1]
        have htZ : (ℓ : ℤ) + 1 = 2 * (t : ℤ) := by exact_mod_cast ht
        nlinarith
      rw [hsq_eq]
      omega
    rw [FiniteField.isSquare_iff h2 hsub_ne, hhalf, pow_mul, hsub_pow_pred, one_pow]
  have hle : ℓ ≤ (paleyGraph K hq).cliqueNum := by
    rw [← hS_card]
    exact hS_clique.card_le_cliqueNum
  have hsqrt : Real.sqrt (Fintype.card K : ℝ) = (ℓ : ℝ) := by
    rw [hqℓ, Nat.cast_mul, ← pow_two, Real.sqrt_sq (Nat.cast_nonneg ℓ)]
  rw [hsqrt]
  exact_mod_cast hle

/-- Helper for bounding `paleyCliqueConst` from an eventual bound on primes `p ≡ 1 (mod 4)`. -/
theorem paleyCliqueConst_le_of_eventually (c : ℝ)
    (h : ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), P₀ ≤ p →
      ((SimpleGraph.cliqueNum (paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4)) : ℝ) /
        Real.sqrt (p : ℝ)) ≤ c) :
    paleyCliqueConst ≤ (c : EReal) := by
  obtain ⟨P₀, hP₀⟩ := h
  unfold paleyCliqueConst
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  rw [Filter.eventually_comap]
  refine Filter.eventually_atTop.mpr ⟨P₀, ?_⟩
  intro n hn p hp_eq
  subst hp_eq
  have : Fact p.val.Prime := ⟨p.property.1⟩
  exact EReal.coe_le_coe_iff.mpr (hP₀ p.val p.property.2 hn)

theorem paleyCliqueConst_le_one : paleyCliqueConst ≤ (1 : EReal) := by
  have h1 : (1 : EReal) = ((1 : ℝ) : EReal) := rfl
  rw [h1]
  refine paleyCliqueConst_le_of_eventually 1 ⟨5, ?_⟩
  intro p _ hp4 _
  have hpos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by positivity)
  rw [div_le_one hpos]
  simpa [ZMod.card] using
    paleyGraph_cliqueNum_le_sqrt (K := ZMod p) (by simpa [ZMod.card] using hp4)

end ConferenceMatrix

end Paley.Basic

end
