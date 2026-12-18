/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Paley.Spectral.OutlierBound
public import Paley.Tree.FourInvolutions

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cubic contrast

Finite identities and inequalities for Lemmas 15.1 and 15.3 and the constant block in
`thm:path` (paper.tex, lines 1999–2072).
The exterior calculation uses the full projective involution before restricting to the
complement of the clique.
-/

public section

namespace Paley.Higher

open scoped BigOperators Matrix
open Paley.Spectral Paley.Tree

/-- Probability that two exterior rows both survive the same `j` independent marks. -/
@[expose] noncomputable def cubicRetainProb (j : ℕ) (fz fu hzu : ℝ) : ℝ :=
  ((1 + fz + fu + hzu) / 4) ^ j + ((1 + fz - fu - hzu) / 4) ^ j +
  ((1 - fz + fu - hzu) / 4) ^ j + ((1 - fz - fu + hzu) / 4) ^ j

/-- The cubic contrast cancels all but the mixed term in the retention probabilities. -/
theorem cubic_retain_combo (fz fu hzu : ℝ) :
    16 * cubicRetainProb 3 fz fu hzu - 12 * cubicRetainProb 2 fz fu hzu +
      2 * cubicRetainProb 1 fz fu hzu = 6 * fz * fu * hzu := by
  unfold cubicRetainProb
  ring

section Exterior

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The normalized clique indicator `b`. -/
@[expose] noncomputable def cliqueVec (S : Finset (Option K)) (x : Option K) : ℝ :=
  if x ∈ S then 1 / Real.sqrt S.card else 0

/-- The clique row sum `c_p` of the normalized conference matrix. -/
@[expose] noncomputable def cliqueCp (S : Finset (Option K)) : ℝ :=
  ((S.card : ℝ) - 1) / Real.sqrt (Fintype.card K)

/-- The exterior part of `Ub`. -/
@[expose] noncomputable def extW (S : Finset (Option K)) : Option K → ℝ :=
  projU K *ᵥ cliqueVec S - cliqueCp S • cliqueVec S

variable {S : Finset (Option K)}

omit [Field K] in
/-- A nonempty clique gives a unit vector. -/
theorem dotProduct_cliqueVec_self (hS : S.Nonempty) :
    dotProduct (cliqueVec S) (cliqueVec S) = 1 := by
  have hn : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  unfold dotProduct
  rw [← Finset.sum_subset (Finset.subset_univ S) (by
    intro x _ hx
    simp [cliqueVec, hx])]
  rw [Finset.sum_congr rfl fun x hx => show cliqueVec S x * cliqueVec S x =
    (1 / Real.sqrt S.card) ^ 2 by simp [cliqueVec, hx, sq]]
  rw [Finset.sum_const, nsmul_eq_mul, div_pow, Real.sq_sqrt hn.le, one_pow]
  exact mul_one_div_cancel hn.ne'

variable (hq : Fintype.card K % 4 = 1)
  (hclique : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1)

include hq hclique in
/-- Every row in the clique has one zero and `n - 1` positive entries on the clique. -/
theorem projU_cliqueVec_on_clique {x : Option K} (hx : x ∈ S) :
    (projU K *ᵥ cliqueVec S) x = cliqueCp S * cliqueVec S x := by
  have hn : 1 ≤ S.card := Finset.card_pos.mpr ⟨x, hx⟩
  unfold Matrix.mulVec dotProduct
  rw [← Finset.sum_subset (Finset.subset_univ S) (by
    intro y _ hy
    simp [cliqueVec, hy])]
  rw [← Finset.add_sum_erase _ _ hx]
  have hterm : ∀ y ∈ S.erase x, projU K x y * cliqueVec S y =
      (1 / Real.sqrt (Fintype.card K)) * (1 / Real.sqrt S.card) := by
    intro y hy
    obtain ⟨hne, hyS⟩ := Finset.mem_erase.mp hy
    simp [projU, cliqueVec, hyS, hclique x hx y hyS hne.symm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hx,
    Nat.cast_sub hn, Nat.cast_one]
  simp only [projU, Matrix.smul_apply, smul_eq_mul, projConfR_diag hq, cliqueVec, hx,
    ↓reduceIte, cliqueCp]
  ring

include hq hclique in
/-- The residual vanishes on the clique. -/
theorem extW_eq_zero_on_clique {x : Option K} (hx : x ∈ S) : extW S x = 0 := by
  simp only [extW, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    projU_cliqueVec_on_clique hq hclique hx, sub_self]

include hq hclique in
/-- The clique vector and its exterior residual have disjoint supports. -/
theorem dotProduct_cliqueVec_extW_eq_zero : dotProduct (cliqueVec S) (extW S) = 0 := by
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : x ∈ S
  · rw [extW_eq_zero_on_clique hq hclique hx, mul_zero]
  · simp [cliqueVec, hx]

include hq hclique in
/-- Pythagoras for the clique and exterior parts of `Ub`. -/
theorem dotProduct_extW_self (hS : S.Nonempty) :
    dotProduct (extW S) (extW S) = 1 - cliqueCp S ^ 2 := by
  have h := dotProduct_projU_mulVec hq (cliqueVec S) (cliqueVec S)
  have hsplit : projU K *ᵥ cliqueVec S = extW S + cliqueCp S • cliqueVec S :=
    (sub_add_cancel _ _).symm
  rw [hsplit, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_smul,
    smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_comm (extW S) (cliqueVec S),
    dotProduct_cliqueVec_extW_eq_zero hq hclique, dotProduct_cliqueVec_self hS] at h
  simp only [smul_eq_mul] at h
  linarith only [h]

include hq in
/-- The involution determines the image of the exterior residual. -/
theorem projU_mulVec_extW (S : Finset (Option K)) :
    projU K *ᵥ extW S = (1 - cliqueCp S ^ 2) • cliqueVec S - cliqueCp S • extW S := by
  rw [extW, Matrix.mulVec_sub, Matrix.mulVec_mulVec, projU_mul_self hq, Matrix.one_mulVec,
    Matrix.mulVec_smul]
  module

include hq hclique in
/-- The principal submatrix on the exterior acts on the restriction of `w` by `-c_p`. -/
theorem extW_eigenvector_of_ext_compression :
    (projU K).submatrix (fun x : ↥(Sᶜ) => x.val) (fun x : ↥(Sᶜ) => x.val) *ᵥ
      (fun x => extW S x.val) = -cliqueCp S • (fun x : ↥(Sᶜ) => extW S x.val) := by
  funext x
  have hx := Finset.mem_compl.mp x.property
  have h := congrFun (projU_mulVec_extW hq S) x.val
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, show cliqueVec S x.val = 0 by
    simp [cliqueVec, hx], mul_zero, zero_sub, ← neg_mul] at h
  refine Eq.trans ?_ h
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  rw [Finset.sum_coe_sort Sᶜ (fun y => projU K x.val y * extW S y)]
  refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
  rw [extW_eq_zero_on_clique hq hclique (by simpa using hy), mul_zero]

include hq hclique in
/-- If `c_p² < 1`, the restricted vector is nonzero and hence a genuine eigenvector. -/
theorem ext_compression_hasEigenvector (hS : S.Nonempty) (hc : cliqueCp S ^ 2 < 1) :
    Module.End.HasEigenvector
      ((projU K).submatrix (fun x : ↥(Sᶜ) => x.val) (fun x : ↥(Sᶜ) => x.val)).mulVecLin
      (-cliqueCp S) (fun x : ↥(Sᶜ) => extW S x.val) := by
  refine ⟨Module.End.mem_eigenspace_iff.mpr (extW_eigenvector_of_ext_compression hq hclique),
    ?_⟩
  intro hz
  have hw : extW S = 0 := by
    funext x
    by_cases hx : x ∈ S
    · exact extW_eq_zero_on_clique hq hclique hx
    · exact congrFun hz ⟨x, Finset.mem_compl.mpr hx⟩
  have hn := dotProduct_extW_self hq hclique hS
  rw [hw, zero_dotProduct] at hn
  exact (sub_pos.mpr hc).ne hn

end Exterior

section Contraction

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [Nonempty ι]
  {U : Matrix α α ℝ} {b w : α → ℝ} {c H : ℝ}

private lemma involution_bounds (hs : U.IsSymm) (hu : U * U = 1) (u : α → ℝ) :
    -dotProduct u u ≤ dotProduct u (U *ᵥ u) ∧ dotProduct u (U *ᵥ u) ≤ dotProduct u u := by
  have hnorm : dotProduct (U *ᵥ u) (U *ᵥ u) = dotProduct u u := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs.eq,
      Matrix.mulVec_mulVec, hu, Matrix.one_mulVec]
  have hpos (v : α → ℝ) : 0 ≤ dotProduct v v :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hp := hpos (u + U *ᵥ u)
  have hm := hpos (u - U *ᵥ u)
  rw [add_dotProduct, dotProduct_add, dotProduct_add, hnorm, dotProduct_comm (U *ᵥ u)] at hp
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hnorm, dotProduct_comm (U *ᵥ u)] at hm
  constructor <;> linarith only [hp, hm]

/-- Bounds for the uniform mean `L` in Lemma 15.1.
Exterior vectors are orthogonal to `b`.
Subtracting the same multiple of `w` from every sample completes the square after averaging. -/
theorem cubic_L_bounds (hs : U.IsSymm) (hu : U * U = 1)
    (hc : 0 < c) (hc' : c < 1) (hw : dotProduct w w = 1 - c ^ 2)
    (hbw : dotProduct b w = 0) (hUw : U *ᵥ w = (1 - c ^ 2) • b - c • w)
    (v : ι → α → ℝ) (hext : ∀ i, dotProduct (v i) b = 0)
    (hn : (𝔼 i, dotProduct (v i) (v i)) = H) (hm : (𝔼 i, dotProduct (v i) w) = H) :
    -H + H ^ 2 / (1 + c) ≤ (𝔼 i, dotProduct (v i) (U *ᵥ v i)) ∧
      (𝔼 i, dotProduct (v i) (U *ᵥ v i)) ≤ H - H ^ 2 / (1 - c) := by
  let t := H / (1 - c ^ 2)
  let u (i : ι) := v i - t • w
  let D (i : ι) := 2 * t * dotProduct (v i) w - t ^ 2 * (1 - c ^ 2)
  have hn' (i : ι) : dotProduct (u i) (u i) = dotProduct (v i) (v i) - D i := by
    simp only [u, D, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, dotProduct_comm w (v i), hw]
    ring
  have hq' (i : ι) : dotProduct (u i) (U *ᵥ u i) =
      dotProduct (v i) (U *ᵥ v i) + c * D i := by
    have hsym : dotProduct w (U *ᵥ v i) = dotProduct (v i) (U *ᵥ w) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs.eq, dotProduct_comm]
    simp only [u, D, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym, hUw, hext i, hw,
      dotProduct_comm w b, hbw]
    ring
  have hd : (𝔼 i, D i) = t * H := by
    dsimp only [D]
    rw [Finset.expect_sub_distrib, ← Finset.mul_expect, hm, Fintype.expect_const]
    have ht : t * (1 - c ^ 2) = H := div_mul_cancel₀ _ (by nlinarith)
    linear_combination -t * ht
  have hl := Finset.expect_le_expect (s := Finset.univ)
    (fun i _ => (involution_bounds hs hu (u i)).1)
  have hr := Finset.expect_le_expect (s := Finset.univ)
    (fun i _ => (involution_bounds hs hu (u i)).2)
  simp only [hn', hq', Finset.expect_neg_distrib, Finset.expect_sub_distrib,
    Finset.expect_add_distrib, ← Finset.mul_expect, hd, hn] at hl hr
  have hminus : 0 < 1 - c := sub_pos.mpr hc'
  have hplus : 0 < 1 + c := by positivity
  have hlo : H ^ 2 / (1 + c) = (1 - c) * (t * H) := by
    dsimp only [t]
    rw [show 1 - c ^ 2 = (1 - c) * (1 + c) by ring]
    field_simp
  have hhi : H ^ 2 / (1 - c) = (1 + c) * (t * H) := by
    dsimp only [t]
    rw [show 1 - c ^ 2 = (1 - c) * (1 + c) by ring]
    field_simp
  rw [hlo, hhi]
  constructor <;> linarith only [hl, hr]

end Contraction

section Path

/-- Weighted AM–GM linearization of the sharper exterior mean in Lemma 15.3. -/
theorem sharper_am_gm {c d E2 α : ℝ} (hc : 0 < c) (_hc' : c < 1)
    (hd : 0 ≤ d) (hE : c ^ 2 ≤ E2) (hα : 0 < α) :
    -3 / 4 * c * (1 - c) * d - 1 / 4 * Real.sqrt (c * d * (E2 - c ^ 2)) ≥
      -3 / 4 * c * (1 - c) * d - 1 / 8 * (α * c * d + (E2 - c ^ 2) / α) := by
  have hdiff := sub_nonneg.mpr hE
  have h : Real.sqrt (c * d * (E2 - c ^ 2)) ≤ (α * c * d + (E2 - c ^ 2) / α) / 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have heq : c * d * (E2 - c ^ 2) = α * c * d * ((E2 - c ^ 2) / α) := by
      field_simp
    rw [heq]
    linarith only [sq_nonneg (α * c * d - (E2 - c ^ 2) / α)]
  linarith only [h]

/-- Lower bound for the cubic term subtracted on the first input of the path test. -/
theorem cubic_path_lower_bound {c H L : ℝ} (hc : 0 < c) (_hc' : c < 1) (_hH : 0 ≤ H)
    (hL : -H + H ^ 2 / (1 + c) ≤ L) :
    6 * c ^ 3 + 12 * c * H + 6 * L ≥ 6 * (c ^ 3 + (2 * c - 1) * H) := by
  have h : 0 ≤ H ^ 2 / (1 + c) := by positivity
  linarith only [hL, h]

/-- Evaluate the constant block on `(I, X)` after substituting `PhP = 4 B₀ / 3`.
The coefficient matrices act on a separate factor, so they commute with `X`. -/
theorem path_constant_block {α : Type*} [Fintype α] [DecidableEq α]
    (A B C U X B₀ PhP : Matrix α α ℝ) (hX : X ^ 2 = (1 / 4 : ℝ) • 1 + B₀)
    (hp : PhP = (4 / 3 : ℝ) • B₀) (hB : Commute X B) (hC : Commute X C)
    (hU : Commute X U) :
    A + B * X + C * X ^ 2 - U * PhP =
      Matrix.fromCols 1 X *
        Matrix.fromBlocks (A + (1 / 3 : ℝ) • U) ((1 / 2 : ℝ) • B)
          ((1 / 2 : ℝ) • B) (C - (4 / 3 : ℝ) • U) * Matrix.fromRows 1 X := by
  rw [Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows, hp,
    eq_sub_of_add_eq' hX.symm]
  simp only [one_mul, mul_one, mul_sub, Matrix.mul_smul, Matrix.smul_mul,
    hB.eq, hC.eq, hU.eq, add_mul, sub_mul, mul_assoc, ← sq]
  module

end Path

section Tree

/-- Normalized adjacency acting by left multiplication. -/
@[expose] noncomputable def treeX (v : FreeFourInv → ℝ) (w : FreeFourInv) : ℝ :=
  (1 / 4 : ℝ) * ∑ a : Fin 4, v (leftMul a w)

/-- The six-pair Chebyshev average, in the right action of `FourInvolutions`. -/
@[expose] noncomputable def treeT3 : (FreeFourInv → ℝ) → FreeFourInv → ℝ :=
  treeChebAvg 3

/-- Ordered triples of pairwise distinct colors. -/
@[expose] def distinctColorTriples : Finset (Fin 4 × Fin 4 × Fin 4) :=
  Finset.univ.filter fun (a, b, c) => a ≠ b ∧ b ≠ c ∧ a ≠ c

theorem card_distinctColorTriples : distinctColorTriples.card = 24 := by decide

private lemma reduced_three {a b c : Fin 4} (hab : a ≠ b) (hbc : b ≠ c) :
    isReduced [a, b, c] = true := by
  simp [isReduced, hab, hbc]

/-- The reduced word `[a, b, c]` associated to a triple of distinct colors. -/
@[expose] def threeColorWord (t : ↥distinctColorTriples) : FreeFourInv :=
  ⟨[t.val.1, t.val.2.1, t.val.2.2], by
    have h := (Finset.mem_filter.mp t.property).2
    exact reduced_three h.1 h.2.1⟩

private lemma left_three {a b c : Fin 4} (hab : a ≠ b) (hbc : b ≠ c) :
    leftMul a (leftMul b (leftMul c rootWord)) = ⟨[a, b, c], reduced_three hab hbc⟩ := by
  apply Subtype.ext
  simp [leftMul, rootWord, hab.symm, hbc.symm]

private lemma single_involution {f : FreeFourInv → FreeFourInv} (hf : Function.Involutive f)
    (x w : FreeFourInv) :
    Finsupp.single x (1 : ℝ) (f w) = Finsupp.single (f x) (1 : ℝ) w := by
  simp only [Finsupp.single_apply, hf.eq_iff]

private lemma alt_three_vacuum (w : FreeFourInv) {a b : Fin 4} (hab : a ≠ b) :
    altOp a b 3 (Finsupp.single rootWord 1) w =
      Finsupp.single (leftMul a (leftMul b (leftMul a rootWord))) (1 : ℝ) w := by
  let f (x : FreeFourInv) := rightMulList x [a, b, a]
  have hf : Function.Involutive f := by
    intro x
    simp only [f, rightMulList_cons, rightMulList_nil, rightMul_invol]
  change Finsupp.single rootWord (1 : ℝ) (f w) = _
  rw [single_involution hf, left_three hab hab.symm]
  dsimp only [f]
  rw [rightMulList_root_eq (reduced_three hab hab.symm)]

-- An adjacent repeat leaves one letter. Each letter occurs eight times this way,
-- with the constant triple counted twice. A repeat at distance two gives an alternating word.
private lemma sum_three_colors (f : Fin 4 → Fin 4 → Fin 4 → ℝ) (g : Fin 4 → ℝ)
    (h₁ : ∀ a c, f a a c = g c) (h₂ : ∀ a b, f a b b = g a) :
    (∑ a, ∑ b, ∑ c, f a b c) = 7 * (∑ a, g a) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 ≠ p.2), f p.1 p.2 p.1) +
      ∑ t ∈ distinctColorTriples, f t.1 t.2.1 t.2.2 := by
  have hpair (a b : Fin 4) :
      (∑ c, f a b c) = (if a = b then ∑ c, g c else 0) +
        (g a - if a = b then g a else 0) + (if a ≠ b then f a b a else 0) +
        ∑ c, if a ≠ b ∧ b ≠ c ∧ a ≠ c then f a b c else 0 := by
    by_cases hab : a = b
    · subst b
      simp [h₁]
    have hs (c : Fin 4) : f a b c = (if b = c then g a else 0) +
        (if a = c then f a b a else 0) +
        (if a ≠ b ∧ b ≠ c ∧ a ≠ c then f a b c else 0) := by
      by_cases hbc : b = c
      · subst c
        simp [hab, h₂]
      by_cases hac : a = c
      · subst c
        simp [hbc]
      simp [hab, hbc, hac]
    calc
      _ = ∑ c, ((if b = c then g a else 0) + (if a = c then f a b a else 0) +
          (if a ≠ b ∧ b ≠ c ∧ a ≠ c then f a b c else 0)) :=
        Finset.sum_congr rfl fun c _ => hs c
      _ = _ := by simp [Finset.sum_add_distrib, hab]
  simp only [hpair, distinctColorTriples, Finset.sum_filter, Fintype.sum_prod_type,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]
  ring

/-- The cubic contrast on the vacuum is one quarter of the sum of the 24 distinct-color words.
The left action (`treeX`) and right action (`treeT3`) agree on the vacuum `rootWord`; this
theorem is vacuum-only (extending Lemma 15.1 to general vectors requires a common action). -/
theorem treeC3_eq_distinct_three_colors :
    let v : FreeFourInv → ℝ := Finsupp.single rootWord 1
    (16 : ℝ) • treeX (treeX (treeX v)) - (7 : ℝ) • treeX v - (3 : ℝ) • treeT3 v =
      (1 / 4 : ℝ) • (⇑(∑ t : ↥distinctColorTriples,
        Finsupp.single (threeColorWord t) (1 : ℝ))) := by
  intro v
  funext w
  let g (a : Fin 4) := Finsupp.single (leftMul a rootWord) (1 : ℝ) w
  let f (a b c : Fin 4) :=
    Finsupp.single (leftMul a (leftMul b (leftMul c rootWord))) (1 : ℝ) w
  have hs := sum_three_colors f g
    (fun a c => by simp only [f, g, leftMul_invol])
    (fun a b => by simp only [f, g, leftMul_invol])
  have hX : treeX v w = 1 / 4 * ∑ a, g a := by
    unfold treeX
    exact congrArg ((1 / 4 : ℝ) * ·) (Finset.sum_congr rfl fun a _ =>
      single_involution (leftMul_invol a) rootWord w)
  have hX3 : treeX (treeX (treeX v)) w = 1 / 64 * ∑ a, ∑ b, ∑ c, f a b c := by
    simp only [treeX, ← Finset.mul_sum, v, single_involution (leftMul_invol _), f]
    ring
  have hT : treeT3 v w = 1 / 12 *
      ∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 ≠ p.2), f p.1 p.2 p.1 := by
    rw [treeT3, treeChebAvg_ge_two (by decide : 2 ≤ 3)]
    congr 1
    exact Finset.sum_congr rfl fun p hp => alt_three_vacuum w (Finset.mem_filter.mp hp).2
  have hw : (∑ t : ↥distinctColorTriples, Finsupp.single (threeColorWord t) (1 : ℝ)) w =
      ∑ t ∈ distinctColorTriples, f t.1 t.2.1 t.2.2 := by
    rw [Finset.sum_apply', ← Finset.sum_coe_sort distinctColorTriples]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h := (Finset.mem_filter.mp t.property).2
    unfold f
    rw [left_three h.1 h.2.1]
    rfl
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hw, hX3, hX, hT, hs]
  ring

end Tree

end Paley.Higher

end
