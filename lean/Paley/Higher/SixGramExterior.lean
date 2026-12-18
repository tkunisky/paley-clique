/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Tree.ExteriorMean
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exterior conference blocks and the six-vector Gram matrix

Finite identities and conditional inequalities from Appendix E.2–E.4 (`app:exterior`) of
the manuscript.
The Gram inequalities assume positivity of the displayed matrix.
The kernel reduction assumes the pointwise determinant test on the pairs being summed.
-/

open Paley.Spectral Paley.Tree
open scoped Matrix RealInnerProductSpace

public section

namespace Paley.Higher

section ConferenceBlock

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {S : Finset (Option K)}

/-- The mean sign of a row on the clique, extended to the whole projective line. -/
@[expose] noncomputable def cliqueBias (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) (z : Option K) : ℝ :=
  (S.card : ℝ)⁻¹ * ∑ a ∈ S, projConfR K z a

/-- Center a row of the correlation matrix by subtracting the product of the biases. -/
@[expose] noncomputable def centeredH (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) (z u : Option K) : ℝ :=
  cliqueCorrH K S z u - cliqueBias K S z * cliqueBias K S u

private lemma full_column_gram (hq : Fintype.card K % 4 = 1) (a b : Option K) :
    ∑ u : Option K, projConfR K u a * projConfR K u b =
      if a = b then (Fintype.card K : ℝ) else 0 := by
  simp_rw [projConfR_symm hq _ a, projConfR_symm hq _ b]
  exact sum_projConfR_mul hq a b

private lemma clique_column_sum (hq : Fintype.card K % 4 = 1)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1)
    {a : Option K} (ha : a ∈ S) (w : Option K → ℝ) :
    ∑ u ∈ S, projConfR K u a * w u = (∑ u ∈ S, w u) - w a := by
  conv_rhs => rhs; rw [← Finset.sum_ite_eq_of_mem S a w ha]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  by_cases h : a = u
  · subst u
    simp [projConfR_diag hq]
  · rw [ite_eq_right h, hc u hu a ha (Ne.symm h), one_mul, sub_zero]

/-- Entries of the exterior block Gram matrix after subtracting the clique rows. -/
theorem ext_conf_block_gram (hq : Fintype.card K % 4 = 1)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1)
    {a b : Option K} (ha : a ∈ S) (hb : b ∈ S) :
    ∑ u ∈ Finset.univ \ S, projConfR K u a * projConfR K u b =
      if a = b then (Fintype.card K : ℝ) - (S.card - 1 : ℝ) else -(S.card - 2 : ℝ) := by
  have hcol := clique_column_sum hq hc hb (fun _ => 1)
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at hcol
  rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ S), full_column_gram hq,
    clique_column_sum hq hc ha (fun u => projConfR K u b), hcol]
  split_ifs with hab
  · subst b
    rw [projConfR_diag hq, sub_zero]
  · rw [hc a ha b hb hab]
    ring

-- Apply a block with Gram matrix α I + β 𝟙𝟙ᵀ to two weighted sums of columns.
private lemma block_pairing (T : Finset (Option K)) (α β : ℝ)
    (hgram : ∀ a ∈ S, ∀ b ∈ S, (∑ u ∈ T, projConfR K u a * projConfR K u b) =
      (if a = b then α else 0) + β) (w v : Option K → ℝ) :
    (∑ u ∈ T, ((S.card : ℝ)⁻¹ * ∑ a ∈ S, w a * projConfR K u a) *
      ((S.card : ℝ)⁻¹ * ∑ b ∈ S, v b * projConfR K u b)) =
      (S.card : ℝ)⁻¹ ^ 2 * ∑ a ∈ S, w a * (α * v a + β * ∑ b ∈ S, v b) := by
  have hcol (a : Option K) (ha : a ∈ S) :
      (∑ u ∈ T, projConfR K u a * ∑ b ∈ S, v b * projConfR K u b) =
        α * v a + β * ∑ b ∈ S, v b := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have term (b : Option K) (hb : b ∈ S) :
        (∑ u ∈ T, projConfR K u a * (v b * projConfR K u b)) =
          (if a = b then α * v b else 0) + β * v b := by
      simp_rw [mul_left_comm (projConfR K _ a) (v b)]
      rw [← Finset.mul_sum, hgram a ha b hb]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl term, Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left ha]
  simp_rw [mul_mul_mul_comm (S.card : ℝ)⁻¹ _ (S.card : ℝ)⁻¹, ← sq, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← Finset.mul_sum, hcol a ha]

private lemma ext_gram_split (hq : Fintype.card K % 4 = 1)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1) :
    ∀ a ∈ S, ∀ b ∈ S, (∑ u ∈ Finset.univ \ S, projConfR K u a * projConfR K u b) =
      (if a = b then (Fintype.card K : ℝ) - 1 else 0) + (2 - S.card : ℝ) := by
  intro a ha b hb
  rw [ext_conf_block_gram hq hc ha hb]
  split_ifs <;> ring

/-- The exterior bias is an eigenvector of the correlation block.
The row identity also holds when the first index lies in the clique. -/
theorem sum_ext_h_mul_f (hq : Fintype.card K % 4 = 1) (hS : S.Nonempty)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1) (z : Option K) :
    ∑ u ∈ Finset.univ \ S, cliqueCorrH K S z u * cliqueBias K S u =
      ((Fintype.card K : ℝ) - (S.card - 1 : ℝ) ^ 2) / S.card * cliqueBias K S z := by
  have hn : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have h := block_pairing _ _ _ (ext_gram_split hq hc) (projConfR K z) (fun _ => 1)
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_mul] at h
  unfold cliqueCorrH cliqueBias
  rw [h]
  field_simp
  ring

-- On a centered row, the constant part of the column Gram matrix vanishes.
private lemma centered_energy (hq : Fintype.card K % 4 = 1) (hS : S.Nonempty)
    {z : Option K} (hz : z ∉ S) (T : Finset (Option K)) (α β : ℝ)
    (hgram : ∀ a ∈ S, ∀ b ∈ S, (∑ u ∈ T, projConfR K u a * projConfR K u b) =
      (if a = b then α else 0) + β) :
    ∑ u ∈ T, centeredH K S z u ^ 2 = α / S.card * (1 - cliqueBias K S z ^ 2) := by
  have hn : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  let w := fun a => projConfR K z a - cliqueBias K S z
  have hmean : ∑ a ∈ S, projConfR K z a = S.card * cliqueBias K S z := by
    unfold cliqueBias
    field_simp
  have hw : ∑ a ∈ S, w a = 0 := by
    simp only [w, Finset.sum_sub_distrib, hmean, Finset.sum_const, nsmul_eq_mul, sub_self]
  have hw₂ : ∑ a ∈ S, w a ^ 2 = S.card * (1 - cliqueBias K S z ^ 2) := by
    have hsign (a : Option K) (ha : a ∈ S) : projConfR K z a ^ 2 = 1 :=
      projConfR_sq_eq_one_of_ne hq (fun e => hz (e ▸ ha))
    simp only [w, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_congr rfl hsign, hmean, Finset.sum_const, nsmul_eq_mul]
    ring
  have hrow (u : Option K) : centeredH K S z u =
      (S.card : ℝ)⁻¹ * ∑ a ∈ S, w a * projConfR K u a := by
    unfold centeredH cliqueCorrH
    simp only [w, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    unfold cliqueBias
    ring
  simp_rw [hrow, sq ((S.card : ℝ)⁻¹ * _)]
  rw [block_pairing T α β hgram w w, hw]
  simp_rw [mul_zero, add_zero, mul_left_comm _ α, ← sq, ← Finset.mul_sum, hw₂]
  field_simp

/-- Total squared centered correlation on the projective line. -/
theorem sum_centered_h_sq (hq : Fintype.card K % 4 = 1) (hS : S.Nonempty)
    {z : Option K} (hz : z ∉ S) :
    ∑ u : Option K, centeredH K S z u ^ 2 =
      (Fintype.card K : ℝ) / S.card * (1 - cliqueBias K S z ^ 2) := by
  refine centered_energy hq hS hz _ _ 0 fun a _ b _ => ?_
  rw [full_column_gram hq, add_zero]

/-- Exact exterior row energy for the kernel calculation in Appendix C.3. -/
theorem sum_ext_centered_h_sq (hq : Fintype.card K % 4 = 1) (hS : S.Nonempty)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1)
    {z : Option K} (hz : z ∉ S) :
    ∑ u ∈ Finset.univ \ S, centeredH K S z u ^ 2 =
      ((Fintype.card K : ℝ) - 1) / S.card * (1 - cliqueBias K S z ^ 2) :=
  centered_energy hq hS hz _ _ _ (ext_gram_split hq hc)

/-- The contribution of the omitted clique rows. -/
theorem sum_clique_centered_h_sq (hq : Fintype.card K % 4 = 1) (hS : S.Nonempty)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1)
    {z : Option K} (hz : z ∉ S) :
    ∑ u ∈ S, centeredH K S z u ^ 2 = (1 - cliqueBias K S z ^ 2) / S.card := by
  have h := sum_ext_centered_h_sq hq hS hc hz
  rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ S), sum_centered_h_sq hq hS hz] at h
  rw [← sub_sub_cancel ((Fintype.card K : ℝ) / S.card * (1 - cliqueBias K S z ^ 2))
    (∑ u ∈ S, centeredH K S z u ^ 2), h]
  ring

end ConferenceBlock

section SixGram

/-- The matrix in equation (appB1), in the order A, B, C', D, E', G. -/
@[expose] noncomputable def sixGramMat
    (Δ M₃ M₂ M₁ Y J₀' N L a H Z Z₀ u v w : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![Δ,   M₃,  Y,     M₂, J₀',   w;
     M₃,  M₂,  J₀',   M₁, u,     Z;
     Y,   J₀', N,     u,  L,     a * H;
     M₂,  M₁,  u,     M₁, v,     Z₀;
     J₀', u,   L,     v,  L,     a * H;
     w,   Z,   a * H, Z₀, a * H, a ^ 2]

theorem sixGramMat_isSymm (Δ M₃ M₂ M₁ Y J₀' N L a H Z Z₀ u v w : ℝ) :
    (sixGramMat Δ M₃ M₂ M₁ Y J₀' N L a H Z Z₀ u v w).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Increasing the diagonal entries preserves positive semidefiniteness. -/
theorem psd_add_diag_nonneg {ι : Type*} [DecidableEq ι] {G : Matrix ι ι ℝ}
    (hG : G.PosSemidef) {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (G + Matrix.diagonal d).PosSemidef :=
  hG.add (.diagonal hd)

private lemma minor_sq_le {ι : Type*} {G : Matrix ι ι ℝ} (hG : G.PosSemidef) (i j : ι) :
    G i j ^ 2 ≤ G i i * G j j := by
  have h := (hG.submatrix ![i, j]).det_nonneg
  rw [Matrix.det_fin_two] at h
  change 0 ≤ G i i * G j j - G i j * G j i at h
  have hsym : G j i = G i j := by
    simpa only [star_trivial] using hG.isHermitian.apply i j
  rw [hsym, ← sq] at h
  exact sub_nonneg.mp h

variable {Δ M₃ M₂ M₁ Y J₀' N L a H Z Z₀ u v w : ℝ}

theorem sixGramMat_Y_sq_le
    (h : (sixGramMat Δ M₃ M₂ M₁ Y J₀' N L a H Z Z₀ u v w).PosSemidef) :
    Y ^ 2 ≤ Δ * N :=
  minor_sq_le h 0 2

theorem sixGramMat_J₀'_sq_le
    (h : (sixGramMat Δ M₃ M₂ M₁ Y J₀' N L a H Z Z₀ u v w).PosSemidef) :
    J₀' ^ 2 ≤ M₂ * N :=
  minor_sq_le h 1 2

theorem sixGramMat_M₃_sq_le
    (h : (sixGramMat Δ M₃ M₂ M₁ Y J₀' N L a H Z Z₀ u v w).PosSemidef) :
    M₃ ^ 2 ≤ Δ * M₂ :=
  minor_sq_le h 0 1

/-- The absolute bound for the shifted third moment used in the first certificate. -/
theorem sixGramMat_abs_J₀'_le
    (h : (sixGramMat Δ M₃ M₂ M₁ Y J₀' N L a H Z Z₀ u v w).PosSemidef)
    {c : ℝ} (hc : 0 < c) (hM : c ^ 2 * M₂ ≤ H) (hN : N ≤ H) :
    |J₀'| ≤ H / c := by
  have hN₀ : 0 ≤ N := h.diag_nonneg (i := 2)
  have hH := hN₀.trans hN
  apply abs_le_of_sq_le_sq _ (div_nonneg hH hc.le)
  rw [div_pow, le_div_iff₀ (pow_pos hc 2)]
  calc
    _ ≤ M₂ * N * c ^ 2 := mul_le_mul_of_nonneg_right (sixGramMat_J₀'_sq_le h) (sq_nonneg c)
    _ = c ^ 2 * M₂ * N := by ring
    _ ≤ H * H := mul_le_mul hM hN hN₀ hH
    _ = H ^ 2 := (sq H).symm

/-- The uncentered part of A times E' equals B times C' pointwise. -/
theorem sixGram_AE_eq_BC (h fz fu C : ℝ) :
    h ^ 2 * (C * fz * fu * (fz ^ 2 + fu ^ 2) / 2) =
      fz * fu * h * (C * h * (fz ^ 2 + fu ^ 2) / 2) := by ring

/-- B times E' equals C' times D pointwise. -/
theorem sixGram_BE_eq_CD (h fz fu C : ℝ) :
    fz * fu * h * (C * fz * fu * (fz ^ 2 + fu ^ 2) / 2) =
      C * h * (fz ^ 2 + fu ^ 2) / 2 * (fz ^ 2 * fu ^ 2) := by ring

end SixGram

section Kernel

/-- Abscissae of the three-coordinate certificate in Appendix C.3. -/
@[expose] def kernelKnotX : Fin 11 → ℚ :=
  ![0, 1 / 100, 4 / 100, 12 / 100, 36 / 100, 1, 3, 9, 27, 81, 200]

/-- The table gives 1000 times each coordinate. -/
@[expose] def kernelKnotR (i : Fin 11) (j : Fin 3) : ℚ :=
  (![![833, 427, 345], ![797, 140, 1], ![604, -270, -316],
     ![276, -594, -285], ![-83, -692, -20], ![-431, -453, 296],
     ![-643, -38, 249], ![-599, 316, -145], ![-390, 393, -296],
     ![-65, 241, -169], ![-15, 149, 179]] : Fin 11 → Fin 3 → ℚ) i j / 1000

theorem kernelKnotR_norm_sq_le_one (i : Fin 11) :
    kernelKnotR i 0 ^ 2 + kernelKnotR i 1 ^ 2 + kernelKnotR i 2 ^ 2 ≤ 1 := by
  fin_cases i <;> norm_num [kernelKnotR]

private lemma norm_le_one_of_sq {V : Type*} [NormedAddCommGroup V] {u : V}
    (h : ‖u‖ ^ 2 ≤ 1) : ‖u‖ ≤ 1 :=
  le_of_sq_le_sq (by simpa only [one_pow] using h) zero_le_one

/-- Linear interpolation preserves the squared norm bound on each closed segment. -/
theorem linear_interp_norm_le_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u v : V} (hu : ‖u‖ ^ 2 ≤ 1) (hv : ‖v‖ ^ 2 ≤ 1) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) :
    ‖(1 - θ) • u + θ • v‖ ^ 2 ≤ 1 := by
  have h₀ := hθ.left
  have h₁ := sub_nonneg.mpr hθ.right
  have h : ‖(1 - θ) • u + θ • v‖ ≤ 1 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg h₁, Real.norm_of_nonneg h₀]
    calc
      _ ≤ (1 - θ) * 1 + θ * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (norm_le_one_of_sq hu) h₁)
          (mul_le_mul_of_nonneg_left (norm_le_one_of_sq hv) h₀)
      _ = 1 := by ring
  simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) h 2

/-- Real Euclidean coordinates of the rational witness. -/
@[expose] noncomputable def kernelKnotVec (i : Fin 11) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun j => (kernelKnotR i j : ℝ)

theorem kernelKnotVec_norm_sq_le_one (i : Fin 11) : ‖kernelKnotVec i‖ ^ 2 ≤ 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [kernelKnotVec, WithLp.ofLp_toLp]
  exact_mod_cast kernelKnotR_norm_sq_le_one i

/-- The first kernel diagonal is nonnegative for any two interpolated values. -/
theorem kernel_interp_one_sub_inner_nonneg (i j k l : Fin 11) {θ φ : ℝ}
    (hθ : θ ∈ Set.Icc 0 1) (hφ : φ ∈ Set.Icc 0 1) :
    0 ≤ 1 - ⟪(1 - θ) • kernelKnotVec i + θ • kernelKnotVec j,
      (1 - φ) • kernelKnotVec k + φ • kernelKnotVec l⟫ := by
  have hn := kernelKnotVec_norm_sq_le_one
  have h₁ := norm_le_one_of_sq (linear_interp_norm_le_one (hn i) (hn j) hθ)
  have h₂ := norm_le_one_of_sq (linear_interp_norm_le_one (hn k) (hn l) hφ)
  refine sub_nonneg.mpr ((real_inner_le_norm _ _).trans ?_)
  simpa only [one_mul] using mul_le_mul h₁ h₂ (norm_nonneg _) zero_le_one

/-- The second diagonal in the pointwise kernel test. -/
@[expose] noncomputable def kernelQ0 (x y : ℝ) : ℝ :=
  (172 * (x + y) + 3300 * (x ^ 2 + y ^ 2) + 25 * (x ^ 3 + y ^ 3) + 31554 * x * y) /
    20000

theorem kernelQ0_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ kernelQ0 x y := by
  unfold kernelQ0
  positivity

/-- Diagonal congruence followed by Cauchy-Schwarz over any set of ordered pairs.
The second multiplier g can absorb the sign and the normalization from Appendix C.3. -/
theorem kernel_determinant_reduction {ι : Type*} (Ω : Finset (ι × ι))
    (x : ι → ℝ) (K L g : ι → ι → ℝ) (hx : ∀ z, 0 ≤ x z)
    (hK : ∀ p ∈ Ω, 0 ≤ 1 - K p.fst p.snd)
    (hdet : ∀ p ∈ Ω, ((x p.fst + x p.snd) / 2) ^ 2 ≤
      (1 - K p.fst p.snd) * kernelQ0 (x p.fst) (x p.snd)) :
    (∑ p ∈ Ω, L p.fst p.snd * ((x p.fst + x p.snd) / 2) * g p.fst p.snd) ^ 2 ≤
      (∑ p ∈ Ω, L p.fst p.snd ^ 2 * (1 - K p.fst p.snd)) *
        ∑ p ∈ Ω, kernelQ0 (x p.fst) (x p.snd) * g p.fst p.snd ^ 2 := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Ω
    (fun p hp => mul_nonneg (sq_nonneg _) (hK p hp))
    (fun p _ => mul_nonneg (kernelQ0_nonneg (hx _) (hx _)) (sq_nonneg _)) ?_
  intro p hp
  rw [mul_pow, mul_pow]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hdet p hp) (sq_nonneg _)) (sq_nonneg _)).trans_eq ?_
  ring

/-- Pure powers per row, counting the identical contributions of both variables. -/
@[expose] noncomputable def kernelPure (d : ℝ) : ℝ :=
  0.0172 * d / 200 + 0.330 * d ^ 2 + 0.5 * d ^ 3

/-- The scaled polynomial splits into two half row terms and one mixed term. -/
theorem kernel_Q0_scaled_eq (d e : ℝ) :
    kernelQ0 (200 * d) (200 * e) / 200 ^ 2 =
      (kernelPure d + kernelPure e) / 2 + 1.5777 * d * e := by
  unfold kernelQ0 kernelPure
  ring

/-- Multiplying by the row variance gives the three successive moment differences in N₀. -/
theorem kernel_pure_mul_variance (d : ℝ) :
    kernelPure d * (1 - d) =
      0.0172 * (d - d ^ 2) / 200 + 0.330 * (d ^ 2 - d ^ 3) + 0.5 * (d ^ 3 - d ^ 4) := by
  unfold kernelPure
  ring

private lemma sum_scaled_kernel {ι : Type*} (E : Finset ι) (d : ι → ℝ) (g : ι → ι → ℝ)
    (r : ℝ) (hs : ∀ z u, g z u = g u z)
    (hr : ∀ z ∈ E, ∑ u ∈ E, g z u ^ 2 = r * (1 - d z)) :
    (∑ z ∈ E, ∑ u ∈ E, kernelQ0 (200 * d z) (200 * d u) / 200 ^ 2 * g z u ^ 2) =
      r * (∑ z ∈ E, kernelPure (d z) * (1 - d z)) +
        1.5777 * ∑ z ∈ E, ∑ u ∈ E, d z * d u * g z u ^ 2 := by
  have hrow : (∑ z ∈ E, ∑ u ∈ E, kernelPure (d z) * g z u ^ 2) =
      r * ∑ z ∈ E, kernelPure (d z) * (1 - d z) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [← Finset.mul_sum, hr z hz, mul_left_comm]
  have hcol : (∑ z ∈ E, ∑ u ∈ E, kernelPure (d u) * g z u ^ 2) =
      r * ∑ z ∈ E, kernelPure (d z) * (1 - d z) := by
    rw [Finset.sum_comm, ← hrow]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => ?_
    rw [hs u z]
  have term (z u : ι) :
      kernelQ0 (200 * d z) (200 * d u) / 200 ^ 2 * g z u ^ 2 =
        (kernelPure (d z) * g z u ^ 2 + kernelPure (d u) * g z u ^ 2) / 2 +
          1.5777 * (d z * d u * g z u ^ 2) := by
    rw [kernel_Q0_scaled_eq]
    ring
  simp_rw [term, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
    hrow, hcol, ← Finset.mul_sum]
  ring

/-- Exact finite version of the last kernel diagonal after extending to the exterior square.
Symmetry combines the two pure terms. The mixed term retains its original coefficient. -/
theorem sum_ext_kernel_Q0_scaled {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) {S : Finset (Option K)} (hS : S.Nonempty)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1) :
    let E := Finset.univ \ S
    let d := fun z => cliqueBias K S z ^ 2
    let g := centeredH K S
    (∑ z ∈ E, ∑ u ∈ E, kernelQ0 (200 * d z) (200 * d u) / 200 ^ 2 * g z u ^ 2) =
      ((Fintype.card K : ℝ) - 1) / S.card *
        (∑ z ∈ E, (0.0172 * (d z - d z ^ 2) / 200 + 0.330 * (d z ^ 2 - d z ^ 3) +
          0.5 * (d z ^ 3 - d z ^ 4))) +
        1.5777 * ∑ z ∈ E, ∑ u ∈ E, d z * d u * g z u ^ 2 := by
  intro E d g
  have hs (z u : Option K) : g z u = g u z := by
    unfold g centeredH cliqueCorrH
    simp only [mul_comm]
  have hr (z : Option K) (hz : z ∈ E) :
      ∑ u ∈ E, g z u ^ 2 = ((Fintype.card K : ℝ) - 1) / S.card * (1 - d z) :=
    sum_ext_centered_h_sq hq hS hc (Finset.mem_sdiff.mp hz).right
  rw [sum_scaled_kernel E d g _ hs hr]
  simp_rw [kernel_pure_mul_variance]

end Kernel

/-- Four times the common-sign indicator is one plus the three pair products. -/
theorem four_mul_indicator_all_eq {s₀ s₁ s₂ : ℝ}
    (h₀ : s₀ ^ 2 = 1) (h₁ : s₁ ^ 2 = 1) (h₂ : s₂ ^ 2 = 1) :
    4 * (if s₀ = s₁ ∧ s₁ = s₂ then (1 : ℝ) else 0) =
      1 + s₀ * s₁ + s₀ * s₂ + s₁ * s₂ := by
  rcases sq_eq_one_iff.mp h₀ with rfl | rfl <;>
    rcases sq_eq_one_iff.mp h₁ with rfl | rfl <;>
    rcases sq_eq_one_iff.mp h₂ with rfl | rfl <;> norm_num

end Paley.Higher

end
