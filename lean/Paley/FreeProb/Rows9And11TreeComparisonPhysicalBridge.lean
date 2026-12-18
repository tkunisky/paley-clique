/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Rows9And11PhysicalVariance
public import Paley.Tree.Rows9And11Unconditional
import Mathlib.Tactic

/-!
# The centering obstruction for the two deterministic tree letters

Subtracting the unmarked square leaves a strictly positive operator on every tree block.
The vacuum value is the constant coefficient, and changing the vector cannot center it.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Rows9And11TreeComparisonPhysicalBridge

open Paley.Tree Paley.Tree.Realization Paley.Quartet MeasureTheory
open Rows9And11PhysicalVarianceFix WeightedInverse
open scoped RealInnerProductSpace

private def path (a b : Fin 4) (k : ℕ) := stringOp (altWordList a b k)

private def avg (k : ℕ) : TreeH →L[ℝ] TreeH :=
  (1 / 6 : ℝ) • ∑ p ∈ unorderedPairs,
    (1 / 2 : ℝ) • (path p.1 p.2 k + path p.2 p.1 k)

private theorem avg_apply (k : ℕ) (x : TreeH) (w : FreeFourInv) :
    avg k x w = treeChebAvg k x w := by
  simp only [avg, smul_apply, sum_apply, add_apply, lp.coeFn_smul, lp.coeFn_sum,
    lp.coeFn_add, Pi.smul_apply, Finset.sum_apply, Pi.add_apply, smul_eq_mul, treeChebAvg]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  cases k with
  | zero => simp [path, altWordList, stringOp, chebPairOp]; ring
  | succ k =>
    rw [chebPairOp_eq_half_alt _ _ _ (by omega)]
    simp only [path, stringOp_apply, altOp]
    ring

private theorem path_bound (a b : Fin 4) (k : ℕ) (x : TreeH) :
    |⟪x, path a b k x⟫| ≤ ⟪x, x⟫ := by
  have h (l : List (Fin 4)) : ⟪stringOp l x, stringOp l x⟫ = ⟪x, x⟫ := by
    induction l with
    | nil => rfl
    | cons c l ih => exact (S_orthogonal c _ _).trans ih
  have e : ‖path a b k x‖ = ‖x‖ := by
    have he := h (altWordList a b k)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at he
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [e, real_inner_self_eq_norm_sq, sq])

private theorem avg_bound (k : ℕ) (x : TreeH) : |⟪x, avg k x⟫| ≤ ⟪x, x⟫ := by
  simp only [avg, smul_apply, sum_apply, add_apply, real_inner_smul_right, inner_sum,
    inner_add_right, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..)
    (by norm_num : (0 : ℝ) ≤ 1 / 6)) ?_
  calc
    _ ≤ 1 / 6 * ∑ _p ∈ unorderedPairs, ⟪x, x⟫ := by
      gcongr with p
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le ..) (by norm_num))
      linarith [path_bound p.1 p.2 k x, path_bound p.2 p.1 k x]
    _ = _ := by rw [Finset.sum_const, card_unorderedPairs, nsmul_eq_mul]; norm_num; ring

private theorem path_root {a b : Fin 4} (h : a ≠ b) (k : ℕ) :
    ⟪Realization.Ω, path a b (k + 1) Realization.Ω⟫ = 0 := by
  rw [Realization.Ω, treeBasis_inner, path, stringOp_apply,
    rightMulList_root_eq (isReduced_altWordList h _)]
  exact (treeBasis_inner (altWord h (k + 1)) (treeBasis rootWord)).symm.trans
    (treeBasis.orthonormal.2 (by intro e; cases congrArg Subtype.val e))

private theorem avg_root (k : ℕ) : ⟪Realization.Ω, avg (k + 1) Realization.Ω⟫ = 0 := by
  simp only [avg, smul_apply, sum_apply, add_apply, real_inner_smul_right, inner_sum,
    inner_add_right]
  rw [Finset.sum_eq_zero, mul_zero]
  intro p hp
  have h := (Finset.mem_filter.mp hp).2.ne
  rw [path_root h, path_root h.symm, add_zero, mul_zero]

private def square : TreeH →L[ℝ] TreeH := X * X - (1 / 4 : ℝ) • 1

private theorem square_eq : square = (3 / 4 : ℝ) • avg 2 := by
  refine ContinuousLinearMap.ext fun x => lp.ext <| funext fun w => ?_
  change X (X x) w - 1 / 4 * x w = 3 / 4 * avg 2 x w
  rw [X_second, avg_apply]
  ring

private def Form (A : TreeH →L[ℝ] TreeH) (b : ℚ) (d : ℕ → ℚ) : Prop :=
  ∀ v : FreeFourInv →₀ ℝ, ⟪embed v, A (embed v)⟫ =
    ∑ w ∈ v.support, v w * (3 * (1 - (b : ℝ)) / 4 * treeChebAvg 2 v w +
      ∑ k ∈ Finset.range 9, (d k : ℝ) * treeChebAvg k v w)

private theorem expand {A b d} (h : Form A b d) (x : TreeH) :
    ⟪x, (A - (1 - (b : ℝ)) • square) x⟫ =
      (d 0 : ℝ) * ⟪x, x⟫ +
      ∑ k ∈ Finset.range 8, (d (k + 1) : ℝ) * ⟪x, avg (k + 1) x⟫ := by
  refine embed_dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro v
  have hv : ⇑(embed v) = ⇑v := funext (embed_apply v)
  rw [sub_apply, inner_sub_right, h, square_eq, smul_apply, smul_apply,
    real_inner_smul_right, real_inner_smul_right]
  simp only [embed_inner, avg_apply, hv, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.range 8), ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_range_succ', treeChebAvg_zero, add_comm, mul_add, mul_add,
    Finset.mul_sum]
  simp only [← mul_assoc, mul_comm (v w) (_ : ℝ)]
  ring

private theorem lower {A b d} (h : Form A b d) (I : Type) (x : Blocks I TreeH) :
    ((d 0 - ∑ k ∈ Finset.range 8, |d (k + 1)| : ℚ) : ℝ) * ⟪x, x⟫ ≤
      ⟪x, (amplify I A - (1 - (b : ℝ)) • amplify I square) x⟫ := by
  let c : ℝ := ((d 0 - ∑ k ∈ Finset.range 8, |d (k + 1)| : ℚ) : ℝ)
  suffices hp : PosOp (A - (1 - (b : ℝ)) • square - c • (1 : TreeH →L[ℝ] TreeH)) by
    have e := amplify_pos hp I x
    rw [map_sub, map_sub, map_smul, map_smul, map_one, sub_apply, inner_sub_right,
      smul_apply, one_apply_eq_self, real_inner_smul_right, sub_nonneg] at e
    exact e
  unfold c
  intro y
  rw [sub_apply, inner_sub_right, smul_apply, one_apply_eq_self, real_inner_smul_right,
    expand h]
  push_cast
  rw [sub_mul, Finset.sum_mul, sub_nonneg, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  apply add_le_add le_rfl
  refine Finset.sum_le_sum fun k _ => ?_
  exact (neg_le_neg (mul_le_mul_of_nonneg_left (avg_bound (k + 1) y) (abs_nonneg _))).trans
    (by rw [← abs_mul]; exact neg_abs_le _)

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

theorem vacuum_square : ⟪productVacuum μ, B₀lift μ (productVacuum μ)⟫ = 0 := by
  classical
  have he : B₀lift μ = amplify _ square := by
    rw [square, map_sub, map_mul, map_smul, map_one]
    rfl
  rw [he, productVacuum, lp.inner_single_left, amplify_apply, lp.single_apply_self,
    square_eq, smul_apply, real_inner_smul_right, avg_root 1, mul_zero]

private theorem block_root {A b d} (h : Form A b d) :
    ⟪productVacuum μ, amplify _ A (productVacuum μ)⟫ = d 0 := by
  classical
  have e := expand h Realization.Ω
  simp only [sub_apply, inner_sub_right, smul_apply, real_inner_smul_right, square_eq,
    avg_root, Realization.omega_unit, mul_zero, mul_one, Finset.sum_const_zero,
    sub_zero, add_zero] at e
  rw [productVacuum, lp.inner_single_left, amplify_apply, lp.single_apply_self]
  exact e

private theorem strict {A b d} (h : Form A b d)
    (hs : 0 < d 0 - ∑ k ∈ Finset.range 8, |d (k + 1)|) (hb : 0 < b)
    (x : H μ) (hx : x ≠ 0) :
    0 < ⟪x, ((b : ℝ)⁻¹ • (amplify _ A - (1 - (b : ℝ)) • B₀lift μ) : H μ →L[ℝ] H μ) x⟫ := by
  have he : B₀lift μ = amplify _ square := by
    rw [square, map_sub, map_mul, map_smul, map_one]
    rfl
  rw [he, smul_apply, real_inner_smul_right]
  exact mul_pos (inv_pos.mpr (by exact_mod_cast hb))
    ((mul_pos (Rat.cast_pos.mpr hs) (real_inner_self_pos.mpr hx)).trans_le (lower h _ x))

def treeB₁9 : H cubicLaw →L[ℝ] H cubicLaw :=
  (WeightedTree.b' : ℝ)⁻¹ • (weightedB - (1 - (WeightedTree.b' : ℝ)) • B₀lift cubicLaw)

theorem vacuum_B9 :
    ⟪productVacuum cubicLaw, weightedB (productVacuum cubicLaw)⟫ =
      72873247790000000000000000000000000 /
        1016183833979606137537058711169612817 := by
  rw [weightedB_block, block_root _ weightedB_tree_form]
  norm_num [WeightedTree.d]

theorem vacuum_B₁9 :
    ⟪productVacuum cubicLaw, treeB₁9 (productVacuum cubicLaw)⟫ =
      72873247790000000000000000000000000 /
        589606585345000000000000000000000000 := by
  rw [treeB₁9, smul_apply, real_inner_smul_right, sub_apply, inner_sub_right, smul_apply,
    real_inner_smul_right, vacuum_square, vacuum_B9]
  norm_num [WeightedTree.b']

theorem treeB₁9_pos (x : H cubicLaw) (hx : x ≠ 0) : 0 < ⟪x, treeB₁9 x⟫ := by
  rw [treeB₁9, weightedB_block]
  exact strict _ weightedB_tree_form (lt_trans (by norm_num) row9_detSurplus_bounds.1)
    (by norm_num [WeightedTree.b']) x hx

theorem no_center9 : ¬ ∃ x : H cubicLaw, ‖x‖ = 1 ∧ ⟪x, treeB₁9 x⟫ = 0 := by
  rintro ⟨x, hx, he⟩
  exact (treeB₁9_pos x (norm_ne_zero_iff.mp (by rw [hx]; norm_num))).ne' he

theorem precision9 : PosOp (facePrecision WeightedInverse.weighted (Xlift cubicLaw) weightedB) := by
  rw [weightedB, comparison_precision]
  intro x
  rw [smul_apply, real_inner_smul_right]
  exact mul_nonneg (inv_pos.mpr WeightedTree.degree8_r_pos).le
    (amplify_pos WeightedTree.precision_pos _ x)

def treeB₁11 : H semicircle →L[ℝ] H semicircle :=
  (Degree8.b' : ℝ)⁻¹ • (semiweightB - (1 - (Degree8.b' : ℝ)) • B₀lift semicircle)

theorem vacuum_B11 :
    ⟪productVacuum semicircle, semiweightB (productVacuum semicircle)⟫ =
      14514085047400000000000000000000000 /
        206848752824056293112405161912781241 := by
  rw [semiweightB_block, block_root _ semiweightB_tree_form]
  norm_num [Degree8.d]

theorem vacuum_B₁11 :
    ⟪productVacuum semicircle, treeB₁11 (productVacuum semicircle)⟫ =
      14514085047400000000000000000000000 /
        121757653648400000000000000000000000 := by
  rw [treeB₁11, smul_apply, real_inner_smul_right, sub_apply, inner_sub_right, smul_apply,
    real_inner_smul_right, vacuum_square, vacuum_B11]
  norm_num [Degree8.b']

theorem treeB₁11_pos (x : H semicircle) (hx : x ≠ 0) : 0 < ⟪x, treeB₁11 x⟫ := by
  rw [treeB₁11, semiweightB_block]
  exact strict _ semiweightB_tree_form (lt_trans (by norm_num) row11_detSurplus_bounds.1)
    (by norm_num [Degree8.b']) x hx

theorem no_center11 : ¬ ∃ x : H semicircle, ‖x‖ = 1 ∧ ⟪x, treeB₁11 x⟫ = 0 := by
  rintro ⟨x, hx, he⟩
  exact (treeB₁11_pos x (norm_ne_zero_iff.mp (by rw [hx]; norm_num))).ne' he

theorem precision11 : PosOp (facePrecision semiweight (Xlift semicircle) semiweightB) := by
  rw [semiweightB, comparison_precision]
  intro x
  rw [smul_apply, real_inner_smul_right]
  exact mul_nonneg (inv_pos.mpr degree8_r_pos).le
    (amplify_pos precision_pos _ x)

private def walk : ℕ → ℕ → ℝ
  | 0, j => if j = 0 then 1 else 0
  | n + 1, 0 => walk n 1
  | n + 1, j + 1 => (walk n j + 3 * walk n (j + 2)) / 4

private theorem radial (n : ℕ) (w : FreeFourInv) :
    (X ^ n) Realization.Ω w = walk n w.val.length := by
  induction n generalizing w with
  | zero =>
    change treeBasis rootWord w = _
    have he : w = rootWord ↔ w.val.length = 0 := by
      rw [List.length_eq_zero_iff]
      exact Subtype.ext_iff
    exact (treeBasis_inner w _).symm.trans (by
      simp only [orthonormal_iff_ite.mp treeBasis.orthonormal, walk, he])
  | succ n ih =>
    rw [pow_succ']
    change X ((X ^ n) Realization.Ω) w = _
    rw [X_coord]
    simp only [ih]
    cases hl : w.val.length with
    | zero =>
      have he : w = rootWord := Subtype.ext (List.length_eq_zero_iff.mp hl)
      subst w
      simp [rootWord, rightMul, walk]
    | succ j =>
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp
        (show w.val.getLast? ≠ none by
          simp only [ne_eq, List.getLast?_eq_none_iff]
          intro h
          simp [h] at hl)
      have hs (c : Fin 4) : walk n (rightMul w c).val.length =
          (if a = c then walk n j - walk n (j + 2) else 0) + walk n (j + 2) := by
        by_cases h : a = c <;> simp [rightMul, ha, h, hl, List.length_dropLast]
      simp only [hs, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, walk]
      norm_num
      ring

private theorem moment (n : ℕ) :
    ⟪productVacuum μ, (Xlift μ ^ n) (productVacuum μ)⟫ = walk n 0 := by
  classical
  rw [Xlift, ← map_pow, productVacuum, lp.inner_single_left, amplify_apply,
    lp.single_apply_self]
  exact (treeBasis_inner _ _).trans (radial n rootWord)

/-- The test vector takes value three at the root and one at distance two. -/
theorem norm_square_lower : 2 / 7 ≤ ‖B₀lift μ‖ := by
  let u := productVacuum μ
  let T := Xlift μ
  let v := (16 : ℝ) • T (T u) - u
  have h2 : ⟪u, T (T u)⟫ = 1 / 4 := by
    simpa [walk, pow_succ, T, u, mul_apply_eq_comp] using moment μ 2
  have h4 : ⟪u, T (T (T (T u)))⟫ = 7 / 64 := by
    have e := moment μ 4
    norm_num [walk, pow_succ, mul_apply_eq_comp] at e
    exact e
  have h6 : ⟪u, T (T (T (T (T (T u)))))⟫ = 29 / 512 := by
    have e := moment μ 6
    norm_num [walk, pow_succ, mul_apply_eq_comp] at e
    exact e
  have hs : SymOp T := Xlift_symm μ
  have h0 : ⟪u, u⟫ = 1 := productVacuum_unit μ
  have hv : ⟪v, v⟫ = 21 := by
    simp only [v, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hs _ _, h0, h2, h4]
    norm_num
  have hb : ⟪v, B₀lift μ v⟫ = 6 := by
    change ⟪v, T (T v) - (1 / 4 : ℝ) • v⟫ = _
    rw [inner_sub_right, real_inner_smul_right, hv]
    simp only [v, map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hs _ _, h2, h4, h6]
    norm_num
  have he := (real_inner_le_norm v (B₀lift μ v)).trans
    (mul_le_mul_of_nonneg_left ((B₀lift μ).le_opNorm v) (norm_nonneg _))
  rw [hb, mul_left_comm, ← sq, ← real_inner_self_eq_norm_sq, hv] at he
  linarith

theorem norm_square_gt : 27 / 100 < ‖B₀lift μ‖ :=
  lt_of_lt_of_le (by norm_num) (norm_square_lower μ)

open Set
open Degree8 (branchMeasure)

private theorem density_eq {a b : ℝ} (hab : a < b) {d : ℝ → ℝ} (hd : Measurable d)
    (hp : ∀ x ∈ Ioo a b, 0 < d x) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ᵐ x ∂(volume.restrict (Ioc a b)).withDensity
      (fun x => ENNReal.ofReal (d x)), f x = g x) : EqOn f g (Icc a b) := by
  rw [ae_withDensity_iff hd.ennreal_ofReal, ← restrict_Ioo_eq_restrict_Ioc] at he
  refine Measure.eqOn_Icc_of_ae_eq volume hab.ne ?_ hf.continuousOn hg.continuousOn
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [he, ae_restrict_mem measurableSet_Ioo] with t ht hm
  exact ht (ENNReal.ofReal_pos.mpr (hp t hm)).ne'

private theorem branch_eq {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ᵐ x ∂branchMeasure, f x = g x) : EqOn f g (Icc 0 1) := by
  refine density_eq zero_lt_one ?_ ?_ hf hg he
  · unfold rootWeight rootProb rootRight rootLeft
    fun_prop
  · intro x hx
    rw [rootWeight_eq ⟨hx.1.le, hx.2.le⟩]
    have : 0 < 3 - x ^ 2 + 6 * x := by nlinarith [hx.1, hx.2]
    have := hx.1
    positivity

private def Detects (D : Set ℝ) : Prop :=
  ∀ f g : ℝ → ℝ, Continuous f → Continuous g →
    (∀ᵐ x ∂μ, f x = g x) → EqOn f g D

private theorem detects11 : Detects semicircle (Icc (-2) 2) := by
  intro f g hf hg he
  refine density_eq (by norm_num) continuous_semicircleDensity.measurable ?_ hf hg he
  intro t ht
  unfold semicircleDensity
  have : 0 < 4 - t ^ 2 := by nlinarith [ht.1, ht.2]
  positivity

private theorem detects9 : Detects cubicLaw twoCompSet := by
  intro f g hf hg he
  have hc := rootRight_continuous
  rw [cubicLaw, ae_add_measure_iff, ae_map_iff hc.neg.measurable.aemeasurable (by measurability),
    ae_map_iff hc.measurable.aemeasurable (by measurability)] at he
  have surj : Icc (1 : ℝ) 2 ⊆ rootRight '' Icc 0 1 := by
    have h := intermediate_value_Icc' zero_le_one hc.continuousOn
    norm_num [show rootRight 1 = 1 by norm_num [rootRight],
      show rootRight 0 = 2 by norm_num [rootRight]] at h
    exact h
  intro t ht
  rcases ht with ht | ht
  · obtain ⟨x, hx, ex⟩ := surj (show -t ∈ Icc (1 : ℝ) 2 from
      ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    simpa [Function.comp_def, ex] using
      branch_eq (hf.comp hc.neg) (hg.comp hc.neg) he.1 hx
  · obtain ⟨x, hx, rfl⟩ := surj ht
    exact branch_eq (hf.comp hc) (hg.comp hc) he.2 hx

private theorem detect_vacuum {D : Set ℝ} (hd : Detects μ D) (f g : VertexAlgebra)
    (he : Z μ f (productVacuum μ) = Z μ g (productVacuum μ))
    (x : Icc (-2 : ℝ) 2) (hx : x.val ∈ D) : f x = g x := by
  classical
  let U := rotate (vertexBasis μ) (emptyLetter μ)
  have e := congrArg (fun v => U v TreeTail.nil) he
  simp only [U, Z, AlgHom.comp_apply, transport_apply, amplify_apply, rotate_vacuum,
    lp.single_apply_self] at e
  have h : ∀ᵐ t ∂μ, f (clip t) = g (clip t) := by
    have ef := multiplication_ae f (unitVector μ)
    rw [e] at ef
    filter_upwards [ef, multiplication_ae g (unitVector μ), Lp.coeFn_const 2 μ (1 : ℝ)]
      with t h1 h2 h3
    simpa [unitVector, h3] using h1.symm.trans h2
  simpa [Function.comp_def, clip_eq x.property] using
    hd _ _ (f.continuous.comp clip_cont) (g.continuous.comp clip_cont) h hx

private theorem kernel {D : Set ℝ} (hd : Detects μ D) (ha : ∀ᵐ t ∂μ, (clip t).val ∈ D)
    (f g : VertexAlgebra) : Z μ f = Z μ g ↔ ∀ x : Icc (-2 : ℝ) 2, x.val ∈ D → f x = g x := by
  refine ⟨fun e => detect_vacuum μ hd f g (by rw [e]), fun he => ?_⟩
  simp only [Z, AlgHom.comp_apply, multiplication_eq f g (ha.mono fun t h => he (clip t) h)]

theorem kernel9 (f g : VertexAlgebra) :
    Z cubicLaw f = Z cubicLaw g ↔ ∀ x : Icc (-2 : ℝ) 2, x.val ∈ twoCompSet → f x = g x := by
  refine kernel _ detects9 ?_ f g
  filter_upwards [cubic_support] with t ht
  rw [clip_eq ht.1]
  change t ∈ twoCompSet
  rcases le_abs.mp ht.2 with h | h
  · exact .inr ⟨h, ht.1.2⟩
  · exact .inl ⟨ht.1.1, by linarith⟩

theorem kernel11 : Function.Injective (Z semicircle) := by
  intro f g he
  ext x
  exact detect_vacuum _ detects11 f g (by rw [he]) x x.property

open CliqueFrameArithmeticBridge

private theorem kernel_bound (x : Icc (-2 : ℝ) 2)
    (hk : ∀ g : VertexAlgebra, Z μ g = 0 → g x = 0) (f : VertexAlgebra) :
    |f x| ≤ ‖Z μ f‖ := by
  by_contra! h
  obtain ⟨r, hr, hx⟩ := exists_between h
  have hp := (norm_nonneg _).trans_lt hr
  let g : VertexAlgebra := ⟨fun t => max (|f t| - r) 0, by fun_prop⟩
  have hg : Z μ g ≠ 0 := fun he => (lt_max_of_lt_left (sub_pos.mpr hx)).ne' (hk g he)
  have hd (t) : 0 < max |f t| r := lt_max_of_lt_right hp
  let u : VertexAlgebra := ⟨fun t => f t / (max |f t| r) ^ 2,
    f.continuous.div ((f.continuous.abs.max continuous_const).pow 2)
      (fun t => (pow_pos (hd t) 2).ne')⟩
  have hu : ‖u‖ ≤ 1 / r := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
    rw [Real.norm_eq_abs]
    change |f t / max |f t| r ^ 2| ≤ _
    rw [abs_div, abs_of_pos (pow_pos (hd t) _), div_le_div_iff₀ (pow_pos (hd t) _) hp, one_mul, sq]
    exact mul_le_mul (le_max_left _ _) (le_max_right _ _) hp.le (hd t).le
  have he : f * u * g = g := by
    ext t
    change f t * (f t / max |f t| r ^ 2) * max (|f t| - r) 0 = _
    rcases le_or_gt |f t| r with ht | ht
    · simp [g, max_eq_right (sub_nonpos.mpr ht)]
    · rw [max_eq_left ht.le, sq_abs, ← mul_div_assoc, ← sq,
        div_self (by rw [← sq_abs]; exact (pow_pos (hp.trans ht) 2).ne'), one_mul]
      rfl
  have hl : ‖Z μ (f * u)‖ < 1 := by
    rw [map_mul]
    refine (norm_mul_le _ _).trans_lt ((mul_le_mul_of_nonneg_left
      ((norm_apply_le_of_symOp (Z μ) (Z_symm μ) u).trans hu) (norm_nonneg _)).trans_lt ?_)
    rwa [← mul_div_assoc, mul_one, div_lt_one hp]
  exact (norm_mul_le (Z μ (f * u)) ((Z μ) g)).not_gt (by
    rw [← map_mul, he]
    exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hg) hl)

theorem support9 (f : VertexAlgebra) (x : Icc (-2 : ℝ) 2) (hx : x.val ∈ twoCompSet) :
    |f x| ≤ ‖Z cubicLaw f‖ :=
  kernel_bound _ x (fun g h => (kernel9 g 0).mp (by rw [h, map_zero]) x hx) f

theorem support11 (f : VertexAlgebra) (x : Icc (-2 : ℝ) 2) : |f x| ≤ ‖Z semicircle f‖ :=
  kernel_bound _ x (fun g h => by rw [kernel11 (h.trans (map_zero _).symm)]; rfl) f

private theorem root_support (f : VertexAlgebra) :
    Realization.P₁ μ (Z μ f (productVacuum μ)) = Z μ f (productVacuum μ) := by
  classical
  refine lp.ext <| funext fun t => lp.ext <| funext fun w => ?_
  rw [Realization.P₁, treeProj_coord]
  split
  · subst w
    rfl
  · rename_i hw
    rw [← rotate_coord (vertexBasis μ) (emptyLetter μ) _ (t, w)]
    simp [readVertex, hw, Z, transport_apply, amplify_apply, rotate_vacuum]

private theorem tree_step {x : H μ} (hx : Realization.P₁ μ x = x) :
    Realization.P₁ μ (Xlift μ x) = 0 ∧ Realization.P₂ μ (Xlift μ x) = Xlift μ x ∧
      (Xlift μ x = 0 → x = 0) := by
  have hr (t : VertexTail (emptyLetter μ)) : x t = (x t rootWord) • Realization.Ω := by
    conv => lhs; rw [← hx]
    rw [Realization.P₁, treeProj, amplify_apply, vacuum_apply, Realization.Ω, treeBasis_inner]
  have hz (t : VertexTail (emptyLetter μ)) : Xlift μ x t rootWord = 0 := by
    rw [Xlift, amplify_apply, hr, map_smul]
    have h : X Realization.Ω rootWord = 0 := by
      simpa [walk, rootWord] using radial 1 rootWord
    simp [h]
  have h1 : Realization.P₁ μ (Xlift μ x) = 0 := by
    refine lp.ext <| funext fun t => lp.ext <| funext fun w => ?_
    rw [Realization.P₁, treeProj_coord, hz, ite_self]
    rfl
  refine ⟨h1, ?_, ?_⟩
  · let y := Xlift μ x
    have h := projection_cover μ y
    rw [show Realization.P₁ μ y = 0 from h1, inner_zero_right, sub_apply, one_apply_eq_self] at h
    apply Eq.symm
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    apply le_antisymm _ real_inner_self_nonneg
    rw [inner_sub_left, (second_proj μ).symm, map_sub, (second_proj μ).idem,
      sub_self, inner_zero_right, sub_zero]
    exact h
  · intro he
    refine lp.ext <| funext fun t => ?_
    have ht : X (x t) = 0 := congrArg (fun v : H μ => v t) he
    have h := congrArg (fun v : TreeH => X v rootWord) ht
    have h2 : X (X Realization.Ω) rootWord = 1 / 4 := by
      have e := radial 2 rootWord
      norm_num [walk, rootWord, pow_two, mul_apply_eq_comp] at e
      exact e
    rw [hr, map_smul, map_smul, map_zero, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, h2] at h
    change _ = (0 : ℝ) at h
    rw [hr, show x t rootWord = 0 by linarith, zero_smul]
    rfl

private theorem scalar {x : H μ} (f : VertexAlgebra) (hx : Realization.P₂ μ x = x)
    (hy : Realization.P₂ μ (Z μ f x) = Z μ f x) :
    Z μ f x = (∫ t, f (clip t) ∂μ) • x := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  have e := Z_compression μ f (Z μ f x - (∫ t, f (clip t) ∂μ) • x) x
  rw [map_sub, map_smul, hy, hx] at e
  rw [inner_sub_right, real_inner_smul_right, e, sub_self]

private theorem nonscalar {D : Set ℝ} (hd : Detects μ D) (hl : -2 ∈ D) (hr : 2 ∈ D)
    (c : ℝ) : Z μ vertexCoord (productVacuum μ) ≠ c • productVacuum μ := by
  intro h
  have e : Z μ vertexCoord (productVacuum μ) =
      Z μ (c • 1) (productVacuum μ) := by rw [map_smul, map_one, smul_apply, one_apply_eq_self, h]
  have a : (-2 : ℝ) = c * 1 :=
    detect_vacuum μ hd _ _ e ⟨-2, by norm_num⟩ hl
  have b : (2 : ℝ) = c * 1 :=
    detect_vacuum μ hd _ _ e ⟨2, by norm_num⟩ hr
  linarith

private theorem noncomm {D : Set ℝ} (hd : Detects μ D) (hl : -2 ∈ D) (hr : 2 ∈ D) :
    Z μ vertexCoord * Xlift μ ≠ Xlift μ * Z μ vertexCoord := by
  intro h
  let u := productVacuum μ
  let A := Z μ vertexCoord
  let c := ∫ t, vertexCoord (clip t) ∂μ
  have he : A (Xlift μ u) = Xlift μ (A u) :=
    congrArg (fun L : H μ →L[ℝ] H μ => L u) h
  have hu : Realization.P₁ μ u = u := (productVacuum_fixed μ).1
  have hv : Realization.P₁ μ (A u) = A u := root_support μ _
  have hfix : Realization.P₂ μ (A (Xlift μ u)) = A (Xlift μ u) := by
    rw [he]
    exact (tree_step μ hv).2.1
  have hs : A (Xlift μ u) = c • Xlift μ u :=
    scalar μ vertexCoord (tree_step μ hu).2.1 hfix
  apply nonscalar μ hd hl hr c
  apply sub_eq_zero.mp
  apply (tree_step μ (x := A u - c • u) (by rw [map_sub, map_smul, hv, hu])).2.2
  rw [map_sub, map_smul, ← he, hs, sub_self]

private theorem projections {D : Set ℝ} (hd : Detects μ D) (hl : -2 ∈ D) (hr : 2 ∈ D) :
    Realization.P₁ μ ≠ 0 ∧ Realization.P₂ μ ≠ 0 ∧
      Realization.P₁ μ ≠ 1 ∧ Realization.P₂ μ ≠ 1 := by
  obtain ⟨hu, hv⟩ := productVacuum_fixed μ
  have hn : productVacuum μ ≠ 0 := by
    intro e
    have h := productVacuum_unit μ
    rw [e, inner_zero_left] at h
    norm_num at h
  refine ⟨fun h => hn (by rw [← hu, h]; rfl), fun h => hn (by rw [← hv, h]; rfl), ?_, ?_⟩
  · intro h
    have e := (tree_step μ hu).1
    rw [h, one_apply_eq_self] at e
    exact hn ((tree_step μ hu).2.2 e)
  · intro h
    exact nonscalar μ hd hl hr _ (scalar μ vertexCoord hv (by rw [h]; rfl))

theorem projections9 :
    Realization.P₁ cubicLaw ≠ 0 ∧ Realization.P₂ cubicLaw ≠ 0 ∧
      Realization.P₁ cubicLaw ≠ 1 ∧ Realization.P₂ cubicLaw ≠ 1 :=
  projections _ detects9 (by norm_num [twoCompSet, mem_Icc]) (by norm_num [twoCompSet, mem_Icc])

theorem noncomm9 : ∃ f, Z cubicLaw f * Xlift cubicLaw ≠ Xlift cubicLaw * Z cubicLaw f :=
  ⟨vertexCoord, noncomm _ detects9 (by norm_num [twoCompSet, mem_Icc])
    (by norm_num [twoCompSet, mem_Icc])⟩

theorem projections11 :
    Realization.P₁ semicircle ≠ 0 ∧ Realization.P₂ semicircle ≠ 0 ∧
      Realization.P₁ semicircle ≠ 1 ∧ Realization.P₂ semicircle ≠ 1 :=
  projections _ detects11 (by norm_num [mem_Icc]) (by norm_num [mem_Icc])

theorem noncomm11 : ∃ f, Z semicircle f * Xlift semicircle ≠ Xlift semicircle * Z semicircle f :=
  ⟨vertexCoord, noncomm _ detects11 (by norm_num [mem_Icc])
    (by norm_num [mem_Icc])⟩

theorem interpolate9 :
    (1 - (WeightedTree.b' : ℝ)) • B₀lift cubicLaw +
      (WeightedTree.b' : ℝ) • treeB₁9 = weightedB := by
  rw [treeB₁9, smul_inv_smul₀ (by norm_num [WeightedTree.b']), add_sub_cancel]

theorem no_physical_interpolation9 (A : H cubicLaw →L[ℝ] H cubicLaw)
    (h : (1 - (WeightedTree.b' : ℝ)) • B₀lift cubicLaw + (WeightedTree.b' : ℝ) • A = weightedB)
    (x : H cubicLaw) (hx : ‖x‖ = 1) : ⟪x, A x⟫ ≠ 0 := by
  have e : A = treeB₁9 := by
    rw [treeB₁9, ← h, add_sub_cancel_left, inv_smul_smul₀ (by norm_num [WeightedTree.b'])]
  rw [e]
  exact fun hz => no_center9 ⟨x, hx, hz⟩

theorem interpolate11 :
    (1 - (Degree8.b' : ℝ)) • B₀lift semicircle +
      (Degree8.b' : ℝ) • treeB₁11 = semiweightB := by
  rw [treeB₁11, smul_inv_smul₀ (by norm_num [Degree8.b']), add_sub_cancel]

theorem no_physical_interpolation11 (A : H semicircle →L[ℝ] H semicircle)
    (h : (1 - (Degree8.b' : ℝ)) • B₀lift semicircle + (Degree8.b' : ℝ) • A = semiweightB)
    (x : H semicircle) (hx : ‖x‖ = 1) : ⟪x, A x⟫ ≠ 0 := by
  have e : A = treeB₁11 := by
    rw [treeB₁11, ← h, add_sub_cancel_left, inv_smul_smul₀ (by norm_num [Degree8.b'])]
  rw [e]
  exact fun hz => no_center11 ⟨x, hx, hz⟩

theorem infinite_tree : ¬ FiniteDimensional ℝ (H μ) := by
  intro h
  let b := blockBasis (VertexTail (emptyLetter μ)) treeBasis
  let i : ℕ → VertexTail (emptyLetter μ) × FreeFourInv :=
    fun n => (.nil, altWord (show (0 : Fin 4) ≠ 1 by decide) n)
  have hi : Function.Injective i := by
    intro m n he
    have e := congrArg (fun p : VertexTail (emptyLetter μ) × FreeFourInv =>
      p.2.val.length) he
    simpa [i, altWord, altWordList_length] using e
  exact Module.Finite.not_linearIndependent_of_infinite (R := ℝ) (M := H μ) (b ∘ i)
    (b.orthonormal.linearIndependent.comp i hi)

/-- The operator conditions in the two certificates, before choosing a centering vector. -/
def TreeConditions (p : WeightedInverse.Test) (B R : H μ →L[ℝ] H μ)
    (s : Set (Icc (-2 : ℝ) 2))
    (τ : (ℝ → Matrix (Fin 2) (Fin 2) ℝ) → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  VertexCompression (Z μ) (Realization.P₂ μ) s τ ∧
  OrthoProj (Realization.P₁ μ) ∧ OrthoProj (Realization.P₂ μ) ∧
  (∀ x, ⟪x, (1 - Realization.P₂ μ) x⟫ ≤ ⟪x, Realization.P₁ μ x⟫) ∧
  SymOp (Xlift μ) ∧ SymOp B ∧ PosOp (facePrecision p (Xlift μ) B) ∧
  (∀ x, facePrecision p (Xlift μ) B (R x) = x) ∧
  ∀ v : Column 2 (H μ), let w := diagAct (Realization.P₁ μ) v
    ⟪sourceRow (Xlift μ) w, R (sourceRow (Xlift μ) w)⟫ ≤ ⟪w, matrixLift p.M w⟫

private theorem symm_comparison (p : WeightedInverse.Test) (T : TreeH →L[ℝ] TreeH)
    (hs : SymOp T) (r : ℝ) :
    SymOp (comparisonB p (Xlift μ) (amplify _ T) r) := by
  intro x y
  simp only [comparisonB, sub_apply, smul_apply, one_apply_eq_self, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, Xlift_symm μ _ _,
    amplify_symm hs _ _ _]

theorem tree_conditions9 :
    TreeConditions cubicLaw WeightedInverse.weighted weightedB weightedInv
      {z | 1 ≤ |(z : ℝ)|} outerRootTrace := by
  refine ⟨weighted_compression, first_proj _, second_proj _, projection_cover _,
    Xlift_symm _, symm_comparison _ _ _ WeightedTree.precision_symm _, precision9,
    ?_, weighted_hinner_unconditional⟩
  intro x
  rw [weightedB, comparison_precision, weightedInv, smul_apply, smul_apply, map_smul,
    inv_smul_smul₀ WeightedTree.degree8_r_pos.ne']
  exact lp.ext <| funext fun t => WeightedTree.precision_resolvent (x t)

theorem tree_conditions11 :
    TreeConditions semicircle semiweight semiweightB semiweightInv univ semicircleTrace := by
  refine ⟨semiweight_compression, first_proj _, second_proj _, projection_cover _,
    Xlift_symm _, symm_comparison _ _ _ precision_symm _, precision11,
    ?_, semiweight_hinner_unconditional⟩
  intro x
  rw [semiweightB, comparison_precision, semiweightInv, smul_apply, smul_apply, map_smul,
    inv_smul_smul₀ degree8_r_pos.ne']
  exact lp.ext <| funext fun t => precision_resolvent (x t)

/-! These conditional reductions concern the deterministic letters.
They do not establish the moment hypotheses or give centered physical models. -/

open Filter Topology FiveFaceCliqueBridge Row9DilatedFaceBridge Row9DilatedComplete
open Row9BocaFreeProductRepair Row11SemicircleFrameBridge

def TreeBocaComparison : Prop :=
  ∀ (seq : PrimeCliqueSeq) (ν : ProbabilityMeasure (Fin 5 → ℝ)), StrictMono seq.p →
    Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop
      (𝓝 (65785 / 100000)) →
    Tendsto seq.fiveFaceProb atTop (𝓝 ν) →
    ∃ M : PointedModel, M.Centered ∧ M.LimitRelation ∧ ∃ S : StageComparison,
      ∀ n, BocaFrameMomentBounds seq (stageAlphabet n) M 0 WeightedTree.b' (S.L n)

theorem cliqueBound_c65785_of_tree_boca (h : TreeBocaComparison) :
    paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) := by
  apply paleyCliqueConst_lt_65785_of_boca_fixed_alphabet_moments
  intro seq ν hs hr hv
  obtain ⟨M, hc, -, S, hb⟩ := h seq ν hs hr hv
  exact ⟨M, hc, WeightedTree.b', S, hb⟩

def TreeChartComparison : Prop :=
  ∀ (seq : PrimeCliqueSeq) (ν : ProbabilityMeasure (Fin 5 → ℝ)), StrictMono seq.p →
    Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop
      (𝓝 (63299 / 100000)) →
    Tendsto seq.fiveFaceProb atTop (𝓝 ν) →
    ∃ β₀ : ℝ, CliqueFrameSecondMoment.ChartWordMomentBounds seq
      (compWord (Z semicircle) (Xlift semicircle) (B₀lift semicircle) semiweightB) β₀ Degree8.b'

theorem cliqueBound_c63299_of_tree_chart (h : TreeChartComparison) :
    paleyCliqueConst < ((63299 / 100000 : ℝ) : EReal) := by
  apply paleyCliqueConst_lt_63299_of_chart_word_moments
  apply row11ResidualWordMomentHypothesis_iff.mpr
  intro seq ν hs hr hv
  obtain ⟨β₀, hb⟩ := h seq ν hs hr hv
  exact ⟨β₀, Degree8.b', hb⟩

end Paley.FreeProb.Rows9And11TreeComparisonPhysicalBridge
