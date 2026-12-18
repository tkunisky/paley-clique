/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row13SignedChainCert
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Upper Gauss–Lobatto quadrature for symmetric pencils

The scalar comparison interpolates a resolvent at both endpoints and at the interior
nodes. A simultaneous change of basis reduces the matrix inequality to these scalar
comparisons. For Row 13 the signed chain supplies strictness after the quadrature step.
The final lemma sums the translated cell inequalities on the distinguished line.
-/

public section

noncomputable section

namespace Paley.Higher

open Matrix MeasureTheory Finset Polynomial Quartet
open scoped Kronecker Matrix.Norms.Elementwise

section Polynomials

variable {m : ℕ} (x : Fin m → ℝ) {t y : ℝ}

/-- The endpoint factors are simple and each listed node contributes a square. -/
@[expose] def lobattoPoly : ℝ[X] := (X ^ 2 - C 4) * ∏ i, (X - C (x i)) ^ 2

theorem lobattoPoly_natDegree : (lobattoPoly x).natDegree = 2 + m * 2 := by
  have h (i : Fin m) : (X - C (x i)) ^ 2 ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero _)
  rw [lobattoPoly, natDegree_mul (X_pow_sub_C_ne_zero (by decide) _)
    (prod_ne_zero_iff.mpr fun i _ => h i), natDegree_X_pow_sub_C,
    natDegree_prod _ _ (fun i _ => h i)]
  simp

theorem lobattoPoly_eval (y : ℝ) :
    (lobattoPoly x).eval y = (y ^ 2 - 4) * ∏ i, (y - x i) ^ 2 := by
  simp [lobattoPoly, eval_prod]

theorem lobattoPoly_nonpos_of_mem_Icc (hy : y ∈ Set.Icc (-2 : ℝ) 2) :
    (lobattoPoly x).eval y ≤ 0 := by
  rw [lobattoPoly_eval]
  exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [hy.1, hy.2])
    (prod_nonneg fun _ _ => sq_nonneg _)

theorem lobattoPoly_pos_of_two_lt_abs_of_ne (hr : 2 < |y|) (hne : ∀ i, y ≠ x i) :
    0 < (lobattoPoly x).eval y := by
  rw [lobattoPoly_eval]
  refine mul_pos (by nlinarith [sq_abs y]) (prod_pos fun i _ => sq_pos_of_ne_zero ?_)
  exact sub_ne_zero.mpr (hne i)

theorem lobattoPoly_pos_of_two_lt_abs (hx : ∀ i, x i ∈ Set.Icc (-2 : ℝ) 2)
    (hr : 2 < |y|) : 0 < (lobattoPoly x).eval y :=
  lobattoPoly_pos_of_two_lt_abs_of_ne x hr fun i h => hr.not_ge (h.symm ▸ abs_le.mpr (hx i))

theorem lobattoPoly_eval_eq_zero (hy : y = -2 ∨ y = 2 ∨ ∃ i, y = x i) :
    (lobattoPoly x).eval y = 0 := by
  rw [lobattoPoly_eval]
  rcases hy with rfl | rfl | ⟨i, rfl⟩
  · norm_num
  · norm_num
  · exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) (by simp))

theorem lobattoPoly_pos_at_pole (hx : ∀ i, x i ∈ Set.Icc (-2 : ℝ) 2)
    (ht : |t| < 1 / 2) (ht' : t ≠ 0) : 0 < (lobattoPoly x).eval (1 / t) := by
  apply lobattoPoly_pos_of_two_lt_abs x hx
  rw [abs_div, abs_one, lt_div_iff₀ (abs_pos.mpr ht')]
  linarith

private theorem denom_pos (ht : |t| < 1 / 2) (hy : y ∈ Set.Icc (-2 : ℝ) 2) :
    0 < 1 - t * y := by
  have h := mul_le_mul_of_nonneg_left (abs_le.mpr hy) (abs_nonneg t)
  rw [← abs_mul] at h
  linarith [le_abs_self (t * y)]

/-- Divide by the monic factor at the pole, then restore the leading coefficient. -/
@[expose] def lobattoMajorant (t : ℝ) : ℝ[X] :=
  if t = 0 then 1 else
    C (-t⁻¹) * ((1 - C ((lobattoPoly x).eval (1 / t))⁻¹ * lobattoPoly x) /ₘ
      (X - C (1 / t)))

@[simp] theorem lobattoMajorant_zero : lobattoMajorant x 0 = 1 := by
  simp [lobattoMajorant]

theorem lobattoMajorant_mul (hx : ∀ i, x i ∈ Set.Icc (-2 : ℝ) 2)
    (ht : |t| < 1 / 2) (ht' : t ≠ 0) :
    (1 - C t * X) * lobattoMajorant x t =
      1 - C ((lobattoPoly x).eval (1 / t))⁻¹ * lobattoPoly x := by
  have hp := lobattoPoly_pos_at_pole x hx ht ht'
  have hc : (1 - C t * X) * C (-t⁻¹) = X - C (1 / t) := by
    rw [sub_mul, one_mul, mul_right_comm, ← map_mul, mul_neg, mul_inv_cancel₀ ht',
      map_neg, map_neg, map_one, one_div]
    ring
  have hd : X - C (1 / t) ∣ 1 - C ((lobattoPoly x).eval (1 / t))⁻¹ * lobattoPoly x := by
    rw [Polynomial.dvd_iff_isRoot]
    simp only [IsRoot, eval_sub, eval_one, eval_mul, eval_C, inv_mul_cancel₀ hp.ne', sub_self]
  obtain ⟨q, hq⟩ := hd
  rw [lobattoMajorant, ite_eq_right ht', ← mul_assoc, hc, hq,
    mul_divByMonic_cancel_left q (monic_X_sub_C _)]

theorem lobattoMajorant_natDegree {n : ℕ} (hn : 2 ≤ n) (u : Fin (n - 2) → ℝ) (t : ℝ) :
    (lobattoMajorant u t).natDegree ≤ 2 * n - 3 := by
  rw [lobattoMajorant]
  split
  · simp
  apply le_trans natDegree_mul_le
  rw [natDegree_C, zero_add, natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C]
  have hp := lobattoPoly_natDegree u
  have h := natDegree_sub_le (1 : ℝ[X]) (C ((lobattoPoly u).eval (1 / t))⁻¹ * lobattoPoly u)
  have h' := natDegree_mul_le (p := C ((lobattoPoly u).eval (1 / t))⁻¹) (q := lobattoPoly u)
  rw [natDegree_one] at h
  rw [natDegree_C] at h'
  omega

theorem lobattoMajorant_ge (hx : ∀ i, x i ∈ Set.Icc (-2 : ℝ) 2) (ht : |t| < 1 / 2)
    (hy : y ∈ Set.Icc (-2 : ℝ) 2) :
    (1 - t * y)⁻¹ ≤ (lobattoMajorant x t).eval y := by
  by_cases h : t = 0
  · simp [h]
  have he := congrArg (eval y) (lobattoMajorant_mul x hx ht h)
  simp only [eval_mul, eval_sub, eval_one, eval_C, eval_X] at he
  rw [← one_div, div_le_iff₀ (denom_pos ht hy), mul_comm, he]
  exact le_sub_iff_add_le.mpr (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (inv_nonneg.mpr (lobattoPoly_pos_at_pole x hx ht h).le)
    (lobattoPoly_nonpos_of_mem_Icc x hy)))

theorem lobattoMajorant_eval (hx : ∀ i, x i ∈ Set.Icc (-2 : ℝ) 2) (ht : |t| < 1 / 2)
    (hy : y = -2 ∨ y = 2 ∨ ∃ i, y = x i) :
    (lobattoMajorant x t).eval y = (1 - t * y)⁻¹ := by
  by_cases h : t = 0
  · simp [h]
  have he := congrArg (eval y) (lobattoMajorant_mul x hx ht h)
  simp only [eval_mul, eval_sub, eval_one, eval_C, eval_X, lobattoPoly_eval_eq_zero x hy,
    mul_zero, sub_zero] at he
  exact (inv_eq_of_mul_eq_one_right he).symm

end Polynomials

section Spectral

variable {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}

private theorem spectral_basis (hJ : J.IsHermitian) :
    let U : Matrix (Fin n) (Fin n) ℝ := hJ.eigenvectorUnitary
    IsUnit U ∧ Uᴴ * U = 1 ∧ Uᴴ * J * U = diagonal hJ.eigenvalues := by
  refine ⟨Unitary.isUnit_coe, Unitary.coe_star_mul_self hJ.eigenvectorUnitary, ?_⟩
  simpa only [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose,
    RCLike.ofReal_real_eq_id, Function.id_comp] using
    hJ.conjStarAlgAut_star_eigenvectorUnitary

private theorem diagonal_resolvent (hJ : J.IsHermitian) (t : ℝ) :
    let U : Matrix (Fin n) (Fin n) ℝ := hJ.eigenvectorUnitary
    Uᴴ * (1 - t • J) * U = diagonal fun i => 1 - t * hJ.eigenvalues i := by
  obtain ⟨_, h₁, h₂⟩ := spectral_basis hJ
  dsimp only
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h₁, Matrix.mul_smul,
    Matrix.smul_mul, h₂, ← diagonal_smul, ← diagonal_one, diagonal_sub]
  rfl

theorem lobatto_resolvent_posDef (hJ : J.IsHermitian)
    (hs : ∀ i, hJ.eigenvalues i ∈ Set.Icc (-2 : ℝ) 2) {t : ℝ} (ht : |t| < 1 / 2) :
    (1 - t • J).PosDef := by
  apply (spectral_basis hJ).1.posDef_star_left_conjugate_iff.mp
  rw [star_eq_conjTranspose, diagonal_resolvent hJ]
  exact PosDef.diagonal fun i => denom_pos ht (hs i)

private theorem aeval_diag (a : Fin n → ℝ) (p : ℝ[X]) :
    aeval (diagonal a) p = diagonal fun i => p.eval (a i) := by
  change aeval (diagonalAlgHom ℝ a) p = _
  rw [aeval_algHom_apply]
  exact congrArg diagonal (funext fun i => by rw [aeval_pi_apply₂, coe_aeval_eq_eval])

/-- Interpolation on the spectrum suffices, even when the nodes are repeated. -/
theorem aeval_lobattoMajorant (hJ : J.IsHermitian) {m : ℕ} (x : Fin m → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (-2 : ℝ) 2)
    (hc : ∀ i, hJ.eigenvalues i = -2 ∨ hJ.eigenvalues i = 2 ∨ ∃ j, hJ.eigenvalues i = x j)
    {t : ℝ} (ht : |t| < 1 / 2) :
    aeval J (lobattoMajorant x t) = (1 - t • J)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  let e := (Unitary.conjStarAlgAut ℝ _ (star hJ.eigenvectorUnitary)).toAlgEquiv
  have he : e J = diagonal hJ.eigenvalues := (spectral_basis hJ).2.2
  apply e.injective
  rw [map_mul, ← aeval_algHom_apply e, he, aeval_diag, map_one]
  have hd : e (1 - t • J) = diagonal fun i => 1 - t * hJ.eigenvalues i :=
    diagonal_resolvent hJ t
  rw [hd, diagonal_mul_diagonal, ← diagonal_one]
  refine congrArg diagonal (funext fun i => ?_)
  have hi : hJ.eigenvalues i ∈ Set.Icc (-2 : ℝ) 2 := by
    rcases hc i with h | h | ⟨j, h⟩
    · rw [h]; norm_num
    · rw [h]; norm_num
    · rw [h]; exact hx j
  simp only [lobattoMajorant_eval x hx ht (hc i),
    mul_inv_cancel₀ (denom_pos ht hi).ne']

/-- Remove one copy of each endpoint from the eigenvalue list. -/
theorem exists_lobatto_nodes (hJ : J.IsHermitian)
    (hs : ∀ i, hJ.eigenvalues i ∈ Set.Icc (-2 : ℝ) 2)
    (hl : ∃ i, hJ.eigenvalues i = -2) (hr : ∃ i, hJ.eigenvalues i = 2) :
    ∃ x : Fin (n - 2) → ℝ, (∀ j, x j ∈ Set.Icc (-2 : ℝ) 2) ∧
      ∀ i, hJ.eigenvalues i = -2 ∨ hJ.eigenvalues i = 2 ∨ ∃ j, hJ.eigenvalues i = x j := by
  obtain ⟨a, ha⟩ := hl
  obtain ⟨b, hb⟩ := hr
  have hba : b ≠ a := by rintro rfl; linarith
  let S := (univ.erase a).erase b
  have hS : S.card = n - 2 := by
    unfold S
    rw [card_erase_of_mem (mem_erase.mpr ⟨hba, mem_univ _⟩),
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.sub_sub]
  let e := equivFinOfCardEq hS
  refine ⟨fun j => hJ.eigenvalues (e.symm j), fun _ => hs _, fun i => ?_⟩
  by_cases h : i = a
  · exact .inl (h ▸ ha)
  by_cases k : i = b
  · exact .inr (.inl (k ▸ hb))
  let j : S := ⟨i, mem_erase.mpr ⟨k, mem_erase.mpr ⟨h, mem_univ _⟩⟩⟩
  exact .inr (.inr ⟨e j, by simp only [e.symm_apply_apply]; rfl⟩)

end Spectral

section Scalar

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {n : ℕ} [NeZero n]
  {J : Matrix (Fin n) (Fin n) ℝ}

private theorem integrable_on_support {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hs : ∀ᵐ y ∂μ, y ∈ Set.Icc (-2 : ℝ) 2)
    (hf : ContinuousOn f (Set.Icc (-2 : ℝ) 2)) : Integrable f μ := by
  rw [← Measure.restrict_eq_self_of_ae_mem hs]
  exact hf.integrableOn_Icc

private theorem polynomial_moments (hs : ∀ᵐ y ∂μ, y ∈ Set.Icc (-2 : ℝ) 2)
    (hm : ∀ k : ℕ, k ≤ 2 * n - 3 → (∫ y, y ^ k ∂μ) = (J ^ k) 0 0)
    (p : ℝ[X]) (hp : p.natDegree ≤ 2 * n - 3) :
    (∫ y, p.eval y ∂μ) = (aeval J p) 0 0 := by
  simp_rw [eval_eq_sum_range, aeval_eq_sum_range, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun k hk => ?_
    rw [integral_const_mul, hm k ((Nat.le_of_lt_succ (mem_range.mp hk)).trans hp)]
  · exact fun _ _ => integrable_on_support hs (by fun_prop)

private theorem continuousOn_resolvent {t : ℝ} (ht : |t| < 1 / 2) :
    ContinuousOn (fun y => (1 - t * y)⁻¹) (Set.Icc (-2 : ℝ) 2) :=
  ContinuousOn.inv₀ (by fun_prop) fun _ hy => (denom_pos ht hy).ne'

/-- The first coordinate of the discrete resolvent bounds its integral for any law
with the prescribed support and moments through degree `2 * n - 3`. -/
theorem scalar_lobatto_upper_quadrature (hn : 2 ≤ n) (hJ : J.IsHermitian)
    (hs : ∀ i, hJ.eigenvalues i ∈ Set.Icc (-2 : ℝ) 2)
    (hl : ∃ i, hJ.eigenvalues i = -2) (hr : ∃ i, hJ.eigenvalues i = 2)
    (hμ : ∀ᵐ y ∂μ, y ∈ Set.Icc (-2 : ℝ) 2)
    (hm : ∀ k : ℕ, k ≤ 2 * n - 3 → (∫ y, y ^ k ∂μ) = (J ^ k) 0 0)
    {t : ℝ} (ht : |t| < 1 / 2) :
    (∫ y, (1 - t * y)⁻¹ ∂μ) ≤ ((1 - t • J)⁻¹) 0 0 := by
  obtain ⟨x, hx, hc⟩ := exists_lobatto_nodes hJ hs hl hr
  rw [← aeval_lobattoMajorant hJ x hx hc ht,
    ← polynomial_moments hμ hm _ (lobattoMajorant_natDegree hn x t)]
  exact integral_mono_ae (integrable_on_support hμ (continuousOn_resolvent ht))
    (integrable_on_support hμ (lobattoMajorant x t).continuous.continuousOn)
    (hμ.mono fun _ hy => lobattoMajorant_ge x hx ht hy)

end Scalar

section Pencils

variable {d n : ℕ} {A B P : Matrix (Fin d) (Fin d) ℝ} {t : Fin d → ℝ}

private theorem congruence_mul (P W A : Matrix (Fin d) (Fin d) ℝ) :
    (W * P)ᴴ * A * (W * P) = Pᴴ * (Wᴴ * A * W) * P := by
  simp only [conjTranspose_mul, Matrix.mul_assoc]

private theorem normalize_posDef (hA : A.PosDef) :
    ∃ W : Matrix (Fin d) (Fin d) ℝ, IsUnit W ∧ Wᴴ * A * W = 1 := by
  let U : Matrix (Fin d) (Fin d) ℝ := hA.isHermitian.eigenvectorUnitary
  let r := fun i => Real.sqrt (hA.isHermitian.eigenvalues i)
  have hr (i) : r i ≠ 0 := (Real.sqrt_pos.mpr (hA.eigenvalues_pos i)).ne'
  have hu : IsUnit (diagonal fun i => (r i)⁻¹) :=
    isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i => isUnit_iff_ne_zero.mpr (inv_ne_zero (hr i)))
  refine ⟨U * diagonal (fun i => (r i)⁻¹), (spectral_basis hA.isHermitian).1.mul hu, ?_⟩
  have ha : Uᴴ * A * U = diagonal hA.isHermitian.eigenvalues :=
    (spectral_basis hA.isHermitian).2.2
  rw [congruence_mul, conjTranspose_eq_transpose_of_trivial (diagonal _),
    diagonal_transpose, ha, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
  refine congrArg diagonal (funext fun i => ?_)
  have hi : r i ^ 2 = hA.isHermitian.eigenvalues i := Real.sq_sqrt (hA.eigenvalues_pos i).le
  rw [← hi]
  field_simp [hr i]

private theorem transform_pencil (ha : Pᴴ * A * P = 1) (hb : Pᴴ * B * P = diagonal t)
    (y : ℝ) :
    Pᴴ * (A - y • B) * P = diagonal fun j => 1 - t j * y := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, ha, hb,
    ← diagonal_smul, ← diagonal_one, diagonal_sub]
  exact congrArg diagonal (funext fun j => by simp [mul_comm])

/-- The endpoint tests give an invertible basis in which the two forms are the
identity and a diagonal matrix with entries strictly between `-1/2` and `1/2`. -/
theorem lobatto_pencil_basis (hm : (A - (2 : ℝ) • B).PosDef)
    (hp : (A + (2 : ℝ) • B).PosDef) :
    ∃ (P : Matrix (Fin d) (Fin d) ℝ) (t : Fin d → ℝ), IsUnit P ∧
      Pᴴ * A * P = 1 ∧ Pᴴ * B * P = diagonal t ∧ ∀ j, |t j| < 1 / 2 := by
  have hA : A.PosDef := by
    have h := (hm.add hp).smul (show (0 : ℝ) < 1 / 2 by norm_num)
    convert h using 1
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hB : B.IsHermitian := by
    have h := (hp.isHermitian.sub hA.isHermitian).smul
      (show IsSelfAdjoint (1 / 2 : ℝ) from star_trivial _)
    rwa [add_sub_cancel_left, smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
      one_smul] at h
  obtain ⟨W, hW, hWA⟩ := normalize_posDef hA
  have hc := isHermitian_conjTranspose_mul_mul W hB
  let U : Matrix (Fin d) (Fin d) ℝ := hc.eigenvectorUnitary
  obtain ⟨hu, h₁, h₂⟩ := spectral_basis hc
  let P := W * U
  have hP : IsUnit P := hW.mul hu
  have ha : Pᴴ * A * P = 1 := by
    unfold P
    rw [congruence_mul, hWA, Matrix.mul_one]
    exact h₁
  have hb : Pᴴ * B * P = diagonal hc.eigenvalues := by
    unfold P
    rw [congruence_mul]
    exact h₂
  refine ⟨P, hc.eigenvalues, hP, ha, hb, fun j => ?_⟩
  have h (y : ℝ) (hy : (A - y • B).PosDef) : 0 < 1 - hc.eigenvalues j * y := by
    have hd := hP.posDef_star_left_conjugate_iff.mpr hy
    rw [star_eq_conjTranspose, transform_pencil ha hb, posDef_diagonal_iff] at hd
    exact hd j
  have hl := h (-2) (by rw [neg_smul, sub_neg_eq_add]; exact hp)
  have hr := h 2 hm
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private theorem pencil_posDef (hu : IsUnit P) (ha : Pᴴ * A * P = 1)
    (hb : Pᴴ * B * P = diagonal t) (ht : ∀ j, |t j| < 1 / 2)
    {y : ℝ} (hy : y ∈ Set.Icc (-2 : ℝ) 2) : (A - y • B).PosDef := by
  apply hu.posDef_star_left_conjugate_iff.mp
  rw [star_eq_conjTranspose, transform_pencil ha hb]
  exact PosDef.diagonal fun j => denom_pos (ht j) hy

private theorem inverse_congruence {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M Q : Matrix ι ι ℝ} (hQ : IsUnit Q) :
    M⁻¹ = Q * (Qᴴ * M * Q)⁻¹ * Qᴴ := by
  let _ := hQ.invertible
  have hQ' : IsUnit Qᴴ := hQ.star
  let _ := hQ'.invertible
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_cancel_left_of_invertible, Matrix.mul_inv_rev,
    Matrix.inv_mul_cancel_right_of_invertible]

private theorem inverse_of_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M Q : Matrix ι ι ℝ} {f : ι → ℝ} (hQ : IsUnit Q) (hc : Qᴴ * M * Q = diagonal f)
    (hf : ∀ i, 0 < f i) : M⁻¹ = Q * diagonal (fun i => (f i)⁻¹) * Qᴴ := by
  rw [inverse_congruence hQ, hc]
  congr 2
  apply Matrix.inv_eq_right_inv
  rw [diagonal_mul_diagonal, ← diagonal_one]
  exact congrArg diagonal (funext fun i => mul_inv_cancel₀ (hf i).ne')

private theorem inverse_pencil (hu : IsUnit P) (ha : Pᴴ * A * P = 1)
    (hb : Pᴴ * B * P = diagonal t) (ht : ∀ j, |t j| < 1 / 2)
    {y : ℝ} (hy : y ∈ Set.Icc (-2 : ℝ) 2) :
    (A - y • B)⁻¹ = P * diagonal (fun j => (1 - t j * y)⁻¹) * Pᴴ :=
  inverse_of_diagonal hu (transform_pencil ha hb y) fun j => denom_pos (ht j) hy

variable {J U : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ}

private theorem kronecker_basis (hU : Uᴴ * U = 1) (hJ : Uᴴ * J * U = diagonal a)
    (ha : Pᴴ * A * P = 1) (hb : Pᴴ * B * P = diagonal t) :
    (U ⊗ₖ P)ᴴ * (1 ⊗ₖ A - J ⊗ₖ B) * (U ⊗ₖ P) =
      diagonal fun i => 1 - t i.2 * a i.1 := by
  rw [conjTranspose_kronecker, Matrix.mul_sub, Matrix.sub_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
    hU, hJ, ha, hb, one_kronecker_one, diagonal_kronecker_diagonal, ← diagonal_one,
    diagonal_sub]
  exact congrArg diagonal (funext fun i => by rw [mul_comm])

private theorem tensor_corner [NeZero n] (U : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin d) (Fin d) ℝ) (f : Fin n × Fin d → ℝ) :
    ((U ⊗ₖ P) * diagonal f * (U ⊗ₖ P)ᴴ).submatrix (fun i => (0, i)) (fun i => (0, i)) =
      P * diagonal (fun j => (U * diagonal (fun i => f (i, j)) * Uᴴ) 0 0) * Pᴴ := by
  ext i j
  simp only [submatrix_apply, Matrix.mul_apply, diagonal_apply, mul_ite,
    mul_zero, sum_ite_eq', mem_univ, ↓reduceIte, conjTranspose_apply,
    star_trivial, Fintype.sum_prod_type, kronecker_apply, Finset.mul_sum, Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring

private theorem discrete_pencil [NeZero n] (hJ : J.IsHermitian)
    (hs : ∀ i, hJ.eigenvalues i ∈ Set.Icc (-2 : ℝ) 2)
    (hu : IsUnit P) (ha : Pᴴ * A * P = 1) (hb : Pᴴ * B * P = diagonal t)
    (ht : ∀ j, |t j| < 1 / 2) :
    let K := (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ A - J ⊗ₖ B
    K.PosDef ∧ (K⁻¹).submatrix (fun i => (0, i)) (fun i => (0, i)) =
      P * diagonal (fun j => ((1 - t j • J)⁻¹) 0 0) * Pᴴ := by
  obtain ⟨hU, h₁, h₂⟩ := spectral_basis hJ
  have hc := kronecker_basis h₁ h₂ ha hb
  have hf (i : Fin n × Fin d) := denom_pos (ht i.2) (hs i.1)
  dsimp only
  constructor
  · apply (hU.kronecker hu).posDef_star_left_conjugate_iff.mp
    rw [star_eq_conjTranspose, hc]
    exact PosDef.diagonal hf
  · rw [inverse_of_diagonal (hU.kronecker hu) hc hf, tensor_corner]
    have he (j : Fin d) := inverse_of_diagonal hU (diagonal_resolvent hJ (t j))
      (fun i => denom_pos (ht j) (hs i))
    simp_rw [he]

private def diagonalForm (P : Matrix (Fin d) (Fin d) ℝ) :
    (Fin d → ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f => P * diagonal f * Pᴴ
      map_add' := fun f g => by rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]; rfl
      map_smul' := fun c f => by
        rw [diagonal_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }

private theorem continuousOn_inverse_pencil (hm : (A - (2 : ℝ) • B).PosDef)
    (hp : (A + (2 : ℝ) • B).PosDef) :
    ContinuousOn (fun y : ℝ => (A - y • B)⁻¹) (Set.Icc (-2 : ℝ) 2) := by
  obtain ⟨P, t, hu, ha, hb, ht⟩ := lobatto_pencil_basis hm hp
  have hc : ContinuousOn (fun y j => (1 - t j * y)⁻¹) (Set.Icc (-2 : ℝ) 2) :=
    continuousOn_pi.mpr fun j => continuousOn_resolvent (ht j)
  exact ((diagonalForm P).continuous.comp_continuousOn hc).congr
    fun _ hy => inverse_pencil hu ha hb ht hy

private theorem integral_pencil {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ y ∂μ, y ∈ Set.Icc (-2 : ℝ) 2) (hu : IsUnit P)
    (ha : Pᴴ * A * P = 1) (hb : Pᴴ * B * P = diagonal t) (ht : ∀ j, |t j| < 1 / 2) :
    (∫ y, (A - y • B)⁻¹ ∂μ) =
      P * diagonal (fun j => ∫ y, (1 - t j * y)⁻¹ ∂μ) * Pᴴ := by
  let f := fun (y : ℝ) j => (1 - t j * y)⁻¹
  have hf : Integrable f μ := integrable_on_support hμ
    (continuousOn_pi.mpr fun j => continuousOn_resolvent (ht j))
  have he : (∫ y, f y ∂μ) = fun j => ∫ y, (1 - t j * y)⁻¹ ∂μ :=
    funext fun j => ((ContinuousLinearMap.proj j : (Fin d → ℝ) →L[ℝ] ℝ).integral_comp_comm hf).symm
  calc
    _ = ∫ y, diagonalForm P (f y) ∂μ :=
      integral_congr_ae (hμ.mono fun _ hy => inverse_pencil hu ha hb ht hy)
    _ = _ := ((diagonalForm P).integral_comp_comm hf).trans (congrArg (diagonalForm P) he)

/-- Upper quadrature in the Loewner order, for a pencil positive at both endpoints. -/
theorem matrix_lobatto_upper_quadrature [NeZero n] {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hn : 2 ≤ n) (hJ : J.IsHermitian) (hs : ∀ i, hJ.eigenvalues i ∈ Set.Icc (-2 : ℝ) 2)
    (hl : ∃ i, hJ.eigenvalues i = -2) (hr : ∃ i, hJ.eigenvalues i = 2)
    (hμ : ∀ᵐ y ∂μ, y ∈ Set.Icc (-2 : ℝ) 2)
    (hm : ∀ k : ℕ, k ≤ 2 * n - 3 → (∫ y, y ^ k ∂μ) = (J ^ k) 0 0)
    (hminus : (A - (2 : ℝ) • B).PosDef) (hplus : (A + (2 : ℝ) • B).PosDef) :
    let K := (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ A - J ⊗ₖ B
    K.PosDef ∧ ((K⁻¹).submatrix (fun i => (0, i)) (fun i => (0, i)) -
      ∫ y, (A - y • B)⁻¹ ∂μ).PosSemidef := by
  obtain ⟨P, t, hu, ha, hb, ht⟩ := lobatto_pencil_basis hminus hplus
  obtain ⟨hk, he⟩ := discrete_pencil hJ hs hu ha hb ht
  refine ⟨hk, ?_⟩
  rw [he, integral_pencil hμ hu ha hb ht, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
  exact (PosSemidef.diagonal fun j => sub_nonneg.mpr
    (scalar_lobatto_upper_quadrature hn hJ hs hl hr hμ hm (ht j))).mul_mul_conjTranspose_same P

end Pencils

section AverageLaw

/-- Distribution of the mean of two independent semicircle variables. -/
@[expose] def semicircleAvgLaw : Measure ℝ :=
  (Measure.withDensity
    ((volume.restrict (Set.Icc (-2 : ℝ) 2)).prod (volume.restrict (Set.Icc (-2 : ℝ) 2)))
    (fun p => ENNReal.ofReal (semicircleDensity p.1 * semicircleDensity p.2))).map
    (fun p => (p.1 + p.2) / 2)

private theorem avg_mem {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2) :
    (p.1 + p.2) / 2 ∈ Set.Icc (-2 : ℝ) 2 := by
  obtain ⟨⟨ha, hb⟩, hc, hd⟩ := hp
  exact ⟨by linarith, by linarith⟩

theorem semicircleAvgLaw_support : ∀ᵐ y ∂semicircleAvgLaw, y ∈ Set.Icc (-2 : ℝ) 2 := by
  unfold semicircleAvgLaw
  refine (ae_map_iff (by fun_prop) measurableSet_Icc).mpr ?_
  rw [Measure.prod_restrict]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  exact (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono fun _ hp => avg_mem hp

theorem integral_semicircleAvgLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (hf : ContinuousOn f (Set.Icc (-2 : ℝ) 2)) :
    (∫ y, f y ∂semicircleAvgLaw) =
      ∫ x in (-2 : ℝ)..2, ∫ y in (-2 : ℝ)..2,
        (semicircleDensity x * semicircleDensity y) • f ((x + y) / 2) := by
  have hfm : AEStronglyMeasurable f semicircleAvgLaw := by
    rw [← Measure.restrict_eq_self_of_ae_mem semicircleAvgLaw_support]
    exact hf.aestronglyMeasurable measurableSet_Icc
  have hc : Continuous (fun p : ℝ × ℝ => semicircleDensity p.1 * semicircleDensity p.2) :=
    (continuous_semicircleDensity.comp continuous_fst).mul
      (continuous_semicircleDensity.comp continuous_snd)
  have hn (p : ℝ × ℝ) := mul_nonneg (semicircleDensity_nonneg p.1) (semicircleDensity_nonneg p.2)
  have hle : (-2 : ℝ) ≤ 2 := by norm_num
  unfold semicircleAvgLaw at hfm ⊢
  rw [integral_map (by fun_prop) hfm,
    integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hn _), intervalIntegral.integral_of_le hle,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]
  apply integral_prod
  rw [Measure.prod_restrict]
  exact (hc.continuousOn.smul (hf.comp (by fun_prop) (fun _ hp => avg_mem hp))).integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)

theorem semicircleAvgLaw_moments (k : ℕ) (hk : k ≤ 17) :
    (∫ y, y ^ k ∂semicircleAvgLaw) = (lobattoOperator 10 ^ k) 0 0 := by
  rw [integral_semicircleAvgLaw _ (by fun_prop), lobatto_moments k hk]
  exact integral_semicircleAvgMoment k

instance : IsProbabilityMeasure semicircleAvgLaw := by
  have h := semicircleAvgLaw_moments 0 (by decide)
  simp only [pow_zero, integral_const, smul_eq_mul, mul_one, one_apply_eq, Measure.real] at h
  have he : semicircleAvgLaw Set.univ ≠ ⊤ := by
    intro he
    rw [he, ENNReal.toReal_top] at h
    exact zero_ne_one h
  exact ⟨by rw [← ENNReal.ofReal_toReal he, h, ENNReal.ofReal_one]⟩

end AverageLaw

section Endpoints

theorem lobattoOperator_isHermitian (n : ℕ) : (lobattoOperator n).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, lobattoOperator, of_apply]
  split_ifs <;> first | rfl | omega

theorem lobatto_eigenvalues_mem (i : Fin 10) :
    (lobattoOperator_isHermitian 10).eigenvalues i ∈ Set.Icc (-2 : ℝ) 2 := by
  obtain ⟨hu, h₁, h₂⟩ := spectral_basis (lobattoOperator_isHermitian 10)
  have hl := hu.posSemidef_star_left_conjugate_iff.mpr lobatto_support.2
  have hr := hu.posSemidef_star_left_conjugate_iff.mpr lobatto_support.1
  rw [star_eq_conjTranspose, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, h₁, h₂, ← diagonal_one, ← diagonal_smul, diagonal_add,
    posSemidef_diagonal_iff] at hl
  rw [star_eq_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, h₁, h₂, ← diagonal_one, ← diagonal_smul, diagonal_sub,
    posSemidef_diagonal_iff] at hr
  specialize hl i
  specialize hr i
  simp only [Pi.smul_apply, smul_eq_mul, mul_one] at hl hr
  exact ⟨by linarith, by linarith⟩

private def weightsRoot : Matrix (Fin 10) (Fin 10) ℝ :=
  diagonal fun i => Real.sqrt (lobattoWeight 10 i : ℝ)

private theorem weight_pos (i : Fin 10) : 0 < (lobattoWeight 10 i : ℝ) := by
  have hw : ∀ i : Fin 10, 0 < lobattoWeight 10 i := by decide +kernel
  exact Rat.cast_pos.mpr (hw i)

private theorem weightsRoot_unit : IsUnit weightsRoot := by
  exact isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i => isUnit_iff_ne_zero.mpr
    (Real.sqrt_pos.mpr (weight_pos i)).ne')

private theorem weightsRoot_sq :
    weightsRoot * weightsRoot = diagonal (fun i => (lobattoWeight 10 i : ℝ)) := by
  unfold weightsRoot
  rw [diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun i => Real.mul_self_sqrt (weight_pos i).le)

private def endpointVec (b : Bool) (i : Fin 10) : ℚ :=
  (if b then (-1 : ℚ) else 1) ^ i.val *
    (∏ j ∈ univ.filter (· < i), lobattoPivot 10 j) / lobattoWeight 10 i

private def scaledEdge (i j : Fin 10) : ℚ :=
  if i.val + 1 = j.val ∨ j.val + 1 = i.val then
    (lobattoBlocks 10).2[max i.val j.val]! else 0

private theorem scaled_edges : weightsRoot * lobattoOperator 10 * weightsRoot =
    of (fun i j => (scaledEdge i j : ℝ)) := by
  refine lobatto_scaled.trans ?_
  ext i j
  simp only [of_apply, scaledEdge, apply_ite Rat.cast, Rat.cast_zero]

set_option maxHeartbeats 2000000 in
-- The two tridiagonal recurrences evaluate ten rational sums for each choice of sign.
private theorem endpoint_recurrence : ∀ b : Bool, ∀ i : Fin 10,
    (if b then (-2 : ℚ) else 2) * (lobattoWeight 10 i * endpointVec b i) -
      ∑ j, scaledEdge i j * endpointVec b j =
    if i = 9 then (if b then -1 else 1) * lobattoWeight 10 i * endpointVec b i *
      lobattoPivot 10 9 else 0 := by
  decide +kernel

private theorem endpoint_eigenvalue (b : Bool) :
    ∃ i, (lobattoOperator_isHermitian 10).eigenvalues i = if b then -2 else 2 := by
  let r : ℝ := if b then -2 else 2
  let v : Fin 10 → ℝ := fun i => (endpointVec b i : ℝ)
  have hv : v ≠ 0 := by
    have h : ∀ b, endpointVec b 0 = 1 := by decide +kernel
    intro he
    have he' := congrFun he 0
    simp [v, h] at he'
  change r ∈ Set.range (lobattoOperator_isHermitian 10).eigenvalues
  rw [← (lobattoOperator_isHermitian 10).spectrum_real_eq_range_eigenvalues,
    spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  intro hu
  apply hv
  apply mulVec_injective_of_isUnit ((weightsRoot_unit.mul hu).mul weightsRoot_unit)
  rw [mulVec_zero, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, weightsRoot_sq, scaled_edges, sub_mulVec, smul_mulVec]
  funext i
  have h := endpoint_recurrence b i
  rw [lobatto_pivots.2, mul_zero, ite_self] at h
  have hh := congrArg (Rat.cast : ℚ → ℝ) h
  simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_sum, Rat.cast_zero, apply_ite Rat.cast,
    Rat.cast_neg, Rat.cast_ofNat] at hh
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_diagonal, Pi.zero_apply]
  exact hh

/-- The last pivot vanishes at both endpoints, with alternating signs for `-2`. -/
theorem lobatto_endpoints :
    (∃ i, (lobattoOperator_isHermitian 10).eigenvalues i = -2) ∧
    (∃ i, (lobattoOperator_isHermitian 10).eigenvalues i = 2) :=
  ⟨endpoint_eigenvalue true, endpoint_eigenvalue false⟩

end Endpoints

section Signed

/-- Eliminate either block of the same strictly positive matrix. -/
theorem signed_inverse_corner {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {T : Matrix ι ι ℝ} {K : Matrix κ κ ℝ}
    (E : Matrix ι κ ℝ) (hT : T.PosDef) (hs : (K - Eᴴ * T * E).PosDef) :
    K.PosDef ∧ (T⁻¹ - E * K⁻¹ * Eᴴ).PosDef := by
  have hK : K.PosDef := by
    have h := hs.add_posSemidef (hT.posSemidef.conjTranspose_mul_mul_same E)
    rwa [sub_add_cancel] at h
  let _ := hK.isUnit.invertible
  let _ := hT.isUnit.invertible
  let _ := hT.inv.isUnit.invertible
  have hb : (fromBlocks T⁻¹ E Eᴴ K).PosSemidef := by
    rw [PosDef.fromBlocks₁₁ E K hT.inv, inv_inv_of_invertible]
    exact hs.posSemidef
  have hu : IsUnit (fromBlocks T⁻¹ E Eᴴ K) := by
    rw [isUnit_fromBlocks_iff_of_invertible₁₁, invOf_eq_nonsing_inv, inv_inv_of_invertible]
    exact hs.isUnit
  rw [isUnit_fromBlocks_iff_of_invertible₂₂, invOf_eq_nonsing_inv] at hu
  exact ⟨hK, ((PosDef.fromBlocks₂₂ _ E hK).mp hb).posDef_iff_isUnit.mpr hu⟩

/-- A positive Kronecker pencil is positive at every node of the discrete rule. -/
theorem posDef_at_lobatto_node {n d : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    {A B : Matrix (Fin d) (Fin d) ℝ} (hJ : J.IsHermitian)
    (hK : ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ A - J ⊗ₖ B).PosDef) (i : Fin n) :
    (A - hJ.eigenvalues i • B).PosDef := by
  obtain ⟨hu, h₁, h₂⟩ := spectral_basis hJ
  have hQ := hu.kronecker (isUnit_one : IsUnit (1 : Matrix (Fin d) (Fin d) ℝ))
  have h := hQ.posDef_star_left_conjugate_iff.mpr hK
  rw [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_sub,
    Matrix.sub_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_one, h₁, h₂] at h
  have he : (1 ⊗ₖ A - diagonal hJ.eigenvalues ⊗ₖ B).submatrix
      (fun j => (i, j)) (fun j => (i, j)) = A - hJ.eigenvalues i • B := by
    ext j k
    simp only [submatrix_apply, Matrix.sub_apply, kronecker_apply, one_apply_eq,
      diagonal_apply_eq, one_mul, Matrix.smul_apply, smul_eq_mul]
  rw [← he]
  exact h.submatrix fun _ _ h => (Prod.mk.inj h).2

/-- The real matrix of the signed coupling, whose stored entries are rational. -/
@[expose] def row13Coupling : Matrix (Fin 2) (Fin 2) ℝ :=
  SignedChain.row13U.map (Rat.cast : ℚ → ℝ)

private abbrev RowIndex := Fin 10 × Fin 2

private def row13UnsignedChain (s : ℝ) : Matrix RowIndex RowIndex ℝ :=
  (1 : Matrix (Fin 10) (Fin 10) ℝ) ⊗ₖ (row13DEval s + row13T s) -
    lobattoOperator 10 ⊗ₖ row13Coupling

private def firstBlock : Matrix (Fin 2) RowIndex ℝ :=
  (1 : Matrix RowIndex RowIndex ℝ).submatrix (fun i => (0, i)) (Equiv.refl _)

private theorem firstBlock_corner (M : Matrix RowIndex RowIndex ℝ) :
    firstBlock * M * firstBlockᴴ = M.submatrix (fun i => (0, i)) (fun i => (0, i)) := by
  rw [firstBlock, conjTranspose_submatrix, conjTranspose_one, one_submatrix_mul,
    mul_submatrix_one]
  rfl

private theorem firstBlock_embed (T : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 10) (i j : Fin 2) :
    (firstBlockᴴ * T * firstBlock) (a, i) (b, j) =
      if a = 0 ∧ b = 0 then T i j else 0 := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp [Matrix.mul_apply, firstBlock, Matrix.one_apply, ha, hb, Ne.symm]

private theorem firstBlock_scale :
    firstBlock * (weightsRoot ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) = firstBlock := by
  have hw : lobattoWeight 10 0 = 1 := by decide +kernel
  rw [firstBlock, one_submatrix_mul]
  ext i ⟨a, j⟩
  by_cases ha : a = 0
  · subst a
    simp [weightsRoot, hw, Matrix.one_apply]
  · simp [weightsRoot, Matrix.one_apply, Ne.symm ha]

private def chainIndex : RowIndex ≃ Fin 20 := finProdFinEquiv

private theorem scale_chain (s : ℝ) :
    let Q := weightsRoot ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)
    Qᴴ * (row13UnsignedChain s - firstBlockᴴ * row13T s * firstBlock) * Q =
      (row13SignedChain s).submatrix chainIndex chainIndex := by
  let Q := weightsRoot ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hc : Qᴴ * (firstBlockᴴ * row13T s * firstBlock) * Q = firstBlockᴴ * row13T s *
      firstBlock := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← conjTranspose_mul]
    unfold Q
    rw [firstBlock_scale, Matrix.mul_assoc, firstBlock_scale]
  have hw : weightsRootᴴ = weightsRoot := by
    rw [weightsRoot, conjTranspose_eq_transpose_of_trivial, diagonal_transpose]
  dsimp only
  rw [Matrix.mul_sub, Matrix.sub_mul, hc, row13UnsignedChain, conjTranspose_kronecker, hw,
    conjTranspose_one, Matrix.mul_sub, Matrix.sub_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, weightsRoot_sq, scaled_edges]
  ext ⟨a, i⟩ ⟨b, j⟩
  have hd (a : Fin 10) (i : Fin 2) : (chainIndex (a, i)).val / 2 = a.val := by
    change (i.val + 2 * a.val) / 2 = a.val
    omega
  have hm (a : Fin 10) (i : Fin 2) : (chainIndex (a, i)).val % 2 = i.val := by
    change (i.val + 2 * a.val) % 2 = i.val
    omega
  simp only [Matrix.sub_apply, kronecker_apply, Matrix.add_apply, of_apply,
    firstBlock_embed, submatrix_apply, row13SignedChain, hd, hm, Fin.eta, row13Coupling,
    Matrix.map_apply, scaledEdge, lobattoWeight, diagonal_apply]
  by_cases hab : a = b
  · subst b
    simp
  · have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have hz : ¬(a = 0 ∧ b = 0) := fun h => hab (h.1.trans h.2.symm)
    simp only [hab, hne, hz, ↓reduceIte, zero_mul, sub_zero, zero_sub]
    split <;> simp

private theorem row13_discrete_signed_bound (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (row13UnsignedChain s).PosDef ∧
      ((row13T s)⁻¹ - ((row13UnsignedChain s)⁻¹).submatrix
        (fun i => (0, i)) (fun i => (0, i))).PosDef := by
  have hu := weightsRoot_unit.kronecker (isUnit_one : IsUnit (1 : Matrix (Fin 2) (Fin 2) ℝ))
  rw [← firstBlock_corner]
  apply signed_inverse_corner firstBlock (row13_T_posDef s hs)
  apply hu.posDef_star_left_conjugate_iff.mp
  rw [star_eq_conjTranspose, scale_chain]
  exact (row13_signedChain_posDef s hs).submatrix chainIndex.injective

/-- The continuous signed test in Row 13 at `c = 0.6148`. The pencil is strictly positive
throughout the interval, and the two-semicircle integral is strictly below `T(s)⁻¹`. -/
theorem row13_continuous_signed_bound (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (∀ y ∈ Set.Icc (-2 : ℝ) 2, (row13DEval s + row13T s - y • row13Coupling).PosDef) ∧
    ((row13T s)⁻¹ - ∫ x in (-2 : ℝ)..2, ∫ y in (-2 : ℝ)..2,
      (semicircleDensity x * semicircleDensity y) •
        (row13DEval s + row13T s - ((x + y) / 2) • row13Coupling)⁻¹).PosDef := by
  obtain ⟨hk, hstrict⟩ := row13_discrete_signed_bound s hs
  have hnode := posDef_at_lobatto_node (lobattoOperator_isHermitian 10) hk
  obtain ⟨i, hi⟩ := lobatto_endpoints.1
  obtain ⟨j, hj⟩ := lobatto_endpoints.2
  have hp := hnode i
  have hm := hnode j
  rw [hi, neg_smul, sub_neg_eq_add] at hp
  rw [hj] at hm
  obtain ⟨P, t, hu, ha, hb, ht⟩ := lobatto_pencil_basis hm hp
  refine ⟨fun _ hy => pencil_posDef hu ha hb ht hy, ?_⟩
  have hq := (matrix_lobatto_upper_quadrature (by decide : 2 ≤ 10)
    (lobattoOperator_isHermitian 10) lobatto_eigenvalues_mem lobatto_endpoints.1
    lobatto_endpoints.2 semicircleAvgLaw_support semicircleAvgLaw_moments hm hp).2
  rw [← integral_semicircleAvgLaw _ (continuousOn_inverse_pencil hm hp)]
  unfold row13UnsignedChain at hstrict
  have h := hstrict.add_posSemidef hq
  rwa [sub_add_sub_cancel] at h

end Signed

/-- Sum the translated cell inequalities on the integer line. Only finite support matters
for cancellation of the two state energies. The state matrix may be indefinite. -/
theorem line_cell_telescoping {r m h : ℕ} (v : ℤ →₀ (Fin r → ℝ)) (z : ℤ →₀ (Fin h → ℝ))
    (B : Matrix (Fin r) (Fin r) ℝ) (D : Fin m → Matrix (Fin r) (Fin r) ℝ)
    (Z : Matrix (Fin h) (Fin h) ℝ)
    (hcell : ∀ i : ℤ, 0 ≤ v i ⬝ᵥ B *ᵥ v i +
      2 * ∑ j : Fin m, v (i - (j.val + 1 : ℤ)) ⬝ᵥ D j *ᵥ v i +
      z i ⬝ᵥ Z *ᵥ z i - z (i + 1) ⬝ᵥ Z *ᵥ z (i + 1)) :
    0 ≤ ∑' i : ℤ, (v i ⬝ᵥ B *ᵥ v i +
      2 * ∑ j : Fin m, v (i - (j.val + 1 : ℤ)) ⬝ᵥ D j *ᵥ v i) := by
  let e := fun i : ℤ => v i ⬝ᵥ B *ᵥ v i +
    2 * ∑ j : Fin m, v (i - (j.val + 1 : ℤ)) ⬝ᵥ D j *ᵥ v i
  let q := fun i : ℤ => z i ⬝ᵥ Z *ᵥ z i
  have he : Summable e := by
    refine summable_of_ne_finset_zero (s := v.support) fun i hi => ?_
    simp [e, not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr hi)]
  have hq : Summable q := by
    refine summable_of_ne_finset_zero (s := z.support) fun i hi => ?_
    simp [q, not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr hi)]
  let σ := Equiv.addRight (1 : ℤ)
  have hle : ∀ i, q (σ i) ≤ e i + q i := fun i => sub_nonneg.mp (hcell i)
  have hsum := Summable.tsum_le_tsum hle (σ.summable_iff.mpr hq) (he.add hq)
  rw [σ.tsum_eq, he.tsum_add hq] at hsum
  simpa only [sub_self] using sub_le_iff_le_add.mpr hsum

end Paley.Higher
