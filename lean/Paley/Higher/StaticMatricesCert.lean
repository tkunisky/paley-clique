/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.BernsteinMatrixCert
public import Paley.Higher.IntervalCover

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Nine-column outer tests for the three final intervals

The variable of the matrix polynomial is s = t / 2. The row maps and all charges use t.
We separate the static tests from positivity of the three matrix polynomials on the interval.
The forcing theorem takes this latter positivity and the averaged moment bounds as inputs.
-/

public section

namespace Paley.Higher

open Matrix MeasureTheory Finset Paley.Tree Paley.Tree.Cholesky
open scoped Matrix.Norms.Elementwise

noncomputable section

/-- Inputs of the outer replay. The entries a0 and b1 are the slots before the cubic
subtraction. The fee has a constant block and two coefficients for its first diagonal.
The last column of the exchange array acts on the ninth source. -/
structure Mega9OuterParams where
  c : ℝ
  theta : ℝ
  alpha : ℝ
  pen : ℝ
  a : ℝ
  beta : ℝ
  gamma : ℝ
  zeta : ℝ
  delta : ℝ
  mix : ℝ
  second : ℝ
  wExt : ℝ
  pKernelSum : ℝ
  Wh : ℝ
  a0 : ℝ
  b1 : ℝ
  cap : ℝ
  extraZ : Fin 3 → ℝ
  x : Fin 3 → ℝ
  lam4 : Fin 4 → ℝ
  R : Square 9
  H : Square 9
  xi : Square 5
  rho : Square 5
  L : Matrix (Fin 3) (Fin 4) ℝ
  P0 : Square 3
  P1 : Square 3
  fee : Square 4
  feeTerms : Fin 2 → ℝ
  exchange : Matrix (Fin 2) (Fin 3) ℝ
  exchangeLast : Fin 2 → ℝ
  V : ℝ → Square 9
  polynomial : ∃ (d : ℕ) (B : Fin (d + 1) → Square 9), V = chebEval d B

variable (p : Mega9OuterParams)

@[expose] def Mega9OuterParams.eff : ℝ := p.beta + 4 * p.gamma + 3 * p.zeta

/-- Map of the constant and three quartet means. -/
@[expose] def mega9W (c t : ℝ) : Matrix (Fin 9) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     t - c, 0, 0, 0;
     t ^ 2 - 1, 0, 0, 0;
     t ^ 3 - 2 * t, 0, 0, 0;
     c, 0, 0, 0;
     0, c, 0, 0;
     0, 0, c, 0;
     0, 0, 0, c;
     (1 + 3 * c ^ 2) / 4, 3 * c / 4, 0, 0]

/-- Deleting column zero leaves one entry to change, from 3c/4 to −c/4. -/
@[expose] def mega9Wd (c t : ℝ) : Matrix (Fin 9) (Fin 3) ℝ :=
  of fun i j => if i = 8 ∧ j = 0 then -c / 4 else mega9W c t i j.succ

@[expose] def mega9WE : Matrix (Fin 9) (Fin 5) ℝ :=
  of fun i j => if i.val = 4 + j.val then 1 else 0

/-- Symmetric matrix supported on the first row and column. -/
@[expose] def mega9Border {n : ℕ} (r : Fin (n + 1) → ℝ) : Square (n + 1) :=
  of fun i j => if i = 0 then r j else if j = 0 then r i else 0

@[expose] def mega9ZV : Square 5 :=
  mega9Border ![p.zeta, p.extraZ 0, p.extraZ 1, p.extraZ 2, p.second]

theorem mega9ZV_symm : (mega9ZV p)ᵀ = mega9ZV p := by
  ext i j
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [mega9ZV, mega9Border, hi, hj]

@[expose] def mega9DissentingBlock :=
  fromBlocks p.xi (-mega9ZV p) (-mega9ZV p) ((3 : ℝ) • p.rho)

@[expose] def mega9P (t : ℝ) : Square 3 := p.P0 + t • p.P1

@[expose] def mega9F (t : ℝ) : ℝ := t ^ 2 - 1 + p.mix * (t ^ 3 - 2 * t)

@[expose] def mega9Z : Square 4 := mega9Border (Fin.cons 0 p.x)

@[expose] def mega9J : Square 4 := mega9Border ![1, 0, 0, 0]

@[expose] def mega9Fee (t : ℝ) : Square 4 :=
  of fun i j =>
    if i = 0 ∧ j = 0 then 2 * ((t ^ 2 - 1) * p.feeTerms 0 + (t ^ 3 - 2 * t) * p.feeTerms 1)
    else if i = 0 ∨ j = 0 then 0
    else if i = 1 ∧ j = 1 then p.cap else p.fee i j

/-- The scalar charge after subtracting the two cubic contributions from slots 0 and 1. -/
@[expose] def mega9K (t : ℝ) : ℝ :=
  let c := p.c
  let D := t - c
  let u := ![D, t ^ 2 - 1, t ^ 3 - 2 * t]
  let a₀ := p.a0 - 6 * p.theta * c ^ 3
  let b₁ := p.b1 - 12 * p.theta * c
  p.a * (1 - c ^ 2 + 3 * c * D) / 4 + (1 - c ^ 2) * (u ⬝ᵥ p.x) / 2 - p.alpha * D -
    (c * p.pen + p.pKernelSum + p.Wh / 3) * D ^ 2 - 3 * p.zeta * c ^ 2 * D -
    a₀ - b₁ * c * D - (2 * p.gamma - 3 / 4 * p.eff) * c ^ 2 * D

@[expose] def mega9KStar (t : ℝ) : Square 4 :=
  let G := !![t - p.c, t ^ 2 - 1, t ^ 3 - 2 * t;
              -1, 0, 0; 0, -1, 0; 0, 0, -1] * p.L
  mega9K p t • mega9J + G + Gᵀ + (3 / 4 * p.c * (t - p.c)) • mega9Z p -
    mega9Fee p t + (p.c * mega9F p t) • mega9Border p.lam4

/-- Embed the three means in coordinates 1 through 3. -/
@[expose] def mega9Iota : Matrix (Fin 4) (Fin 3) ℝ :=
  !![0, 0, 0; 1, 0, 0; 0, 1, 0; 0, 0, 1]

@[expose] def mega9KI (t : ℝ) : Square 4 :=
  mega9KStar p t + (3 : ℝ) • (mega9Iota * mega9P p t * mega9Iotaᵀ)

@[expose] def mega9KD (t : ℝ) : Square 3 :=
  mega9Iotaᵀ * mega9KStar p t * mega9Iota - mega9P p t

/-- The exchange has four entries per row, including the separate last coordinate. -/
@[expose] def mega9KE (t : ℝ) : Square 5 :=
  let F := mega9F p t
  let b := fun i => t * p.exchange 0 i + F * p.exchange 1 i - p.x i
  mega9Border ![-(p.a + p.beta * t - 2 * p.delta * F), b 0, b 1, b 2,
    t * p.exchangeLast 0 + F * p.exchangeLast 1]

variable {n : ℕ}

/-- Common block form of the three tests in Appendix C.6. -/
@[expose] def mega9Outer (s : ℝ) (J : Matrix (Fin 9) (Fin n) ℝ) (K : Square n) :=
  fromBlocks (p.V s) (p.R * J) (p.R * J)ᵀ (Jᵀ * (p.R - p.H) * J + K)

@[expose] def mega9Interior (s : ℝ) :=
  mega9Outer p s (mega9W p.c (2 * s)) (mega9KI p (2 * s))

@[expose] def mega9Exterior (s : ℝ) :=
  mega9Outer p s mega9WE (mega9KE p (2 * s))

@[expose] def mega9Dissenting (s : ℝ) :=
  mega9Outer p s (mega9Wd p.c (2 * s)) (mega9KD p (2 * s))

@[expose] def mega9Energy (t : ℝ) (v : Fin 9 → ℝ) : ℝ :=
  v ⬝ᵥ (p.R - p.H - p.R * (p.V (t / 2))⁻¹ * p.R) *ᵥ v

section Elimination

variable {p} {t : ℝ} {J : Matrix (Fin 9) (Fin n) ℝ} {K : Square n}

private theorem outer_strict (hr : p.R.PosDef) (h : (mega9Outer p (t / 2) J K).PosDef)
    {x : Fin n → ℝ} (hx : x ≠ 0) :
    0 < mega9Energy p t (J *ᵥ x) + x ⬝ᵥ K *ᵥ x := by
  let Q := p.V (t / 2)
  let y := -(Q⁻¹ *ᵥ (p.R * J) *ᵥ x)
  have hn : Sum.elim y x ≠ 0 := fun he => hx (funext fun i => congrFun he (.inr i))
  have hv : Q.PosDef := h.submatrix Sum.inl_injective
  have he : Q *ᵥ y = -((p.R * J) *ᵥ x) := by
    unfold y
    rw [mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ (Q.isUnit_iff_isUnit_det.mp hv.isUnit),
      one_mulVec]
  have hp := h.dotProduct_mulVec_pos hn
  rw [star_trivial, mega9Outer, fromBlocks_mulVec, sumElim_dotProduct_sumElim,
    Sum.elim_comp_inl, Sum.elim_comp_inr, he, neg_add_cancel, dotProduct_zero, zero_add,
    transpose_mul, (isHermitian_iff_isSymm.mp hr.isHermitian).eq] at hp
  simp only [y, Q, add_mulVec, ← mulVec_mulVec, mulVec_neg, dotProduct_add, dotProduct_neg,
    dotProduct_transpose_mulVec, dotProduct_comm _ (J *ᵥ x)] at hp
  rw [mega9Energy, sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec]
  linarith only [hp]

private theorem outer_nonneg (hr : p.R.PosDef) (h : (mega9Outer p (t / 2) J K).PosDef)
    (x : Fin n → ℝ) : 0 ≤ mega9Energy p t (J *ᵥ x) + x ⬝ᵥ K *ᵥ x := by
  by_cases hx : x = 0
  · simp [hx, mega9Energy]
  exact (outer_strict hr h hx).le

/-- A pointwise test at t/2 suffices, even without a uniform lower bound. -/
theorem mega9_schur_interior (hr : p.R.PosDef) (h : (mega9Interior p (t / 2)).PosDef)
    {x : Fin 4 → ℝ} (hx : x ≠ 0) :
    0 < mega9Energy p t (mega9W p.c t *ᵥ x) + x ⬝ᵥ mega9KI p t *ᵥ x := by
  rw [mega9Interior, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at h
  exact outer_strict hr h hx

theorem mega9_schur_exterior (hr : p.R.PosDef) (h : (mega9Exterior p (t / 2)).PosDef)
    (x : Fin 5 → ℝ) :
    0 ≤ mega9Energy p t (mega9WE *ᵥ x) + x ⬝ᵥ mega9KE p t *ᵥ x := by
  rw [mega9Exterior, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at h
  exact outer_nonneg hr h x

theorem mega9_schur_dissenting (hr : p.R.PosDef) (h : (mega9Dissenting p (t / 2)).PosDef)
    (x : Fin 3 → ℝ) :
    0 ≤ mega9Energy p t (mega9Wd p.c t *ᵥ x) + x ⬝ᵥ mega9KD p t *ᵥ x := by
  rw [mega9Dissenting, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at h
  exact outer_nonneg hr h x

/-- The scalar inequality used at each coordinate of the second root. -/
theorem mega9_dissenting_block_bound (h : (mega9DissentingBlock p).PosDef)
    (x y : Fin 5 → ℝ) :
    2 * (x ⬝ᵥ mega9ZV p *ᵥ y) ≤ x ⬝ᵥ p.xi *ᵥ x + 3 * (y ⬝ᵥ p.rho *ᵥ y) := by
  have hp := h.posSemidef.dotProduct_mulVec_nonneg (Sum.elim x y)
  have he : y ⬝ᵥ mega9ZV p *ᵥ x = x ⬝ᵥ mega9ZV p *ᵥ y := by
    simpa only [mega9ZV_symm] using dotProduct_transpose_mulVec (mega9ZV p) y x
  rw [star_trivial, mega9DissentingBlock, fromBlocks_mulVec, sumElim_dotProduct_sumElim,
    Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_add, dotProduct_add, neg_mulVec,
    neg_mulVec, dotProduct_neg, dotProduct_neg, smul_mulVec, dotProduct_smul, smul_eq_mul, he] at hp
  linarith only [hp]

/-- The (A,C') minor of the exterior Gram matrix has entries Δ,Y,N.
The residual weight is wExt and the full weight multiplies any increase from W₀ to W. -/
theorem mega9_pay_exterior {Δ N Y W₀ W : ℝ} (hc : 0 < p.c) (he : 0 ≤ p.eff)
    (hw : 0 ≤ p.wExt) (hp : 0 < p.pen) (hd : p.wExt ^ 2 / 128 < p.alpha * p.pen)
    (hΔ : 0 ≤ Δ) (hN : 0 ≤ N) (hY : Y ^ 2 ≤ Δ * N) (hW : W₀ ≤ W) :
    0 ≤ p.c * p.pen * Δ + 2 * p.alpha / p.c * N + p.wExt / 4 * Y + p.eff * (W - W₀) := by
  refine add_nonneg ?_ (mul_nonneg he (sub_nonneg.mpr hW))
  have hy : -(Real.sqrt Δ * Real.sqrt N) ≤ Y := by
    rw [← Real.sqrt_mul hΔ]
    exact (abs_le.mp (Real.le_sqrt_of_sq_le (by rwa [sq_abs]))).1
  have hs := add_nonneg (sq_nonneg (p.c * p.pen * Real.sqrt Δ - p.wExt / 8 * Real.sqrt N))
    (mul_nonneg (sub_nonneg.mpr hd.le) hN)
  rw [sub_sq, mul_pow, mul_pow (p.wExt / 8), Real.sq_sqrt hΔ, Real.sq_sqrt hN] at hs
  have hcp := mul_pos hc hp
  rw [← mul_nonneg_iff_of_pos_left hcp, mul_add, mul_add,
    show p.c * p.pen * (2 * p.alpha / p.c * N) = 2 * p.alpha * p.pen * N by
      rw [← mul_assoc, mul_comm p.c, mul_assoc p.pen, mul_div_cancel₀ _ hc.ne']
      ring]
  linarith only [hs, mul_nonneg (sub_nonneg.mpr hd.le) hN,
    mul_le_mul_of_nonneg_left hy (mul_nonneg hcp.le hw)]

/-- The dual minor on coordinates 0 and 2 of the exterior Gram matrix. -/
@[expose] def mega9Pivot (p : Mega9OuterParams) : Square 2 :=
  !![p.c * p.pen, p.wExt / 8; p.wExt / 8, 2 * p.alpha / p.c]

theorem mega9_pivot_psd (hc : 0 < p.c) (he : 0 ≤ p.eff) (hw : 0 ≤ p.wExt)
    (hp : 0 < p.pen) (hd : p.wExt ^ 2 / 128 < p.alpha * p.pen) :
    (mega9Pivot p).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · apply isHermitian_iff_isSymm.mpr
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h := mega9_pay_exterior hc he hw hp hd (sq_nonneg (x 0)) (sq_nonneg (x 1))
    (Y := x 0 * x 1) (by rw [mul_pow]) (le_refl 0)
  simp [mega9Pivot, dotProduct, mulVec, Fin.sum_univ_two]
  linarith only [h]

/-- Remove the contribution of rows 0 and 2, leaving the other five coordinates
in their original positions. -/
@[expose] def mega9GramResidual (p : Mega9OuterParams) (L : Square 7) : Square 7 :=
  let C := L.submatrix (![0, 2] : Fin 2 → Fin 7) id
  L - Cᵀ * (mega9Pivot p)⁻¹ * C

/-- The replay checks the entire exterior multiplier. Duplicate the two pivot
coordinates before taking the Schur complement to retain the original indexing. -/
theorem mega9_gram_residual {L : Square 7} (hl : L.PosDef)
    (ha : L.submatrix ![0, 2] ![0, 2] = mega9Pivot p) :
    (mega9GramResidual p L).PosSemidef := by
  let e : Fin 2 → Fin 7 := ![0, 2]
  let C := L.submatrix e id
  have he : Function.Injective e := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have hp : (mega9Pivot p).PosDef := ha ▸ hl.submatrix he
  have hmat : fromBlocks (mega9Pivot p) C Cᴴ L =
      L.submatrix (Sum.elim e id) (Sum.elim e id) := by
    rw [← ha, show Cᴴ = L.submatrix id e by
      rw [show C = L.submatrix e id from rfl, conjTranspose_submatrix, hl.isHermitian.eq]]
    ext i j
    cases i <;> cases j <;> rfl
  have htest := hmat.symm ▸ hl.posSemidef.submatrix (Sum.elim e id)
  let _ := hp.isUnit.invertible
  have h := (PosDef.fromBlocks₁₁ C L hp).mp htest
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact h

/-- Keep all seven rows in the pairing, including the cross terms with the pivot.
The residual test concerns the dual matrix L, and G is the primal Gram matrix. -/
theorem mega9_gram_payment {L G : Square 7} {W₀ W : ℝ}
    (hc : 0 < p.c) (he : 0 ≤ p.eff) (hw : 0 ≤ p.wExt) (hp : 0 < p.pen)
    (hd : p.wExt ^ 2 / 128 < p.alpha * p.pen)
    (hL : (mega9GramResidual p L).PosSemidef)
    (hG : G.PosSemidef) (hW : W₀ ≤ W) :
    0 ≤ (∑ i, ∑ j, L i j * G i j) + p.eff * (W - W₀) := by
  have h := (mega9_pivot_psd hc he hw hp hd).inv.conjTranspose_mul_mul_same
    (L.submatrix (![0, 2] : Fin 2 → Fin 7) id)
  rw [conjTranspose_eq_transpose_of_trivial] at h
  have hfull := hL.add h
  rw [mega9GramResidual, sub_add_cancel] at hfull
  exact add_nonneg (trace_inner_nonneg_of_psd hfull hG) (mul_nonneg he (sub_nonneg.mpr hW))

end Elimination

section Laws

/-- Normalization by the constant coordinate in the interior. -/
@[expose] def mega9Lift (y : Fin 3 → ℝ) : Fin 4 → ℝ := ![1, y 0, y 1, y 2]

@[expose] def mega9StarForm (t : ℝ) (v : Fin 4 → ℝ) := v ⬝ᵥ mega9KStar p t *ᵥ v

@[expose] def mega9Pair (t : ℝ) (y z : Fin 3 → ℝ) := y ⬝ᵥ mega9P p t *ᵥ z

private lemma lift_proj (y : Fin 3 → ℝ) : mega9Iotaᵀ *ᵥ mega9Lift y = y := by
  ext i
  fin_cases i <;> simp [mega9Iota, mega9Lift, mulVec, dotProduct, Fin.sum_univ_succ]

theorem mega9_mean_charge (t : ℝ) (y : Fin 3 → ℝ) :
    mega9Lift y ⬝ᵥ mega9KI p t *ᵥ mega9Lift y =
      mega9StarForm p t (mega9Lift y) + 3 * mega9Pair p t y y := by
  rw [mega9KI, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← mulVec_mulVec, ← mulVec_mulVec, lift_proj]
  have he := dotProduct_transpose_mulVec mega9Iotaᵀ (mega9Lift y) (mega9P p t *ᵥ y)
  rw [transpose_transpose, lift_proj, dotProduct_comm _ y] at he
  rw [he]
  rfl

theorem mega9_deviation_charge (t : ℝ) (d : Fin 3 → ℝ) :
    d ⬝ᵥ mega9KD p t *ᵥ d =
      mega9StarForm p t (mega9Iota *ᵥ d) - mega9Pair p t d d := by
  rw [mega9KD, sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_transpose_mulVec, dotProduct_comm _ (mega9Iota *ᵥ d)]
  rfl

variable {p}
variable {Ω Γ Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace Λ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Γ} {κ : Measure Λ}
  {t : Ω → ℝ} {s : Γ → ℝ} {r : Λ → ℝ}
  {y z₁ z₂ : Ω → Fin 3 → ℝ} {w : Γ → Fin 5 → ℝ} {d : Λ → Fin 3 → ℝ}

private lemma half_mem {t : ℝ} (h : t ∈ Set.Icc (-2 : ℝ) 2) : t / 2 ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨by linarith only [h.1], by linarith only [h.2]⟩

private lemma mean_pos {f : Ω → ℝ} (hi : Integrable f μ) (h : ∀ᵐ i ∂μ, 0 < f i) :
    0 < ∫ i, f i ∂μ := by
  have hn : 0 ≤ᵐ[μ] f := h.mono fun _ hi => hi.le
  refine (integral_nonneg_of_ae hn).lt_of_ne fun he => ?_
  obtain ⟨i, hpos, heq⟩ := (h.and ((integral_eq_zero_iff_of_nonneg_ae hn hi).mp he.symm)).exists
  exact hpos.ne' heq

/-- The balance identity of the certificate implication. The two moment equations are
the cancellation of the centered cross terms and the omitted-point identity for P.
Only the interior measure needs normalization. -/
theorem mega9_balance_contradiction {C : ℝ}
    (hr : p.R.PosDef)
    (hI : ∀ a ∈ Set.Icc (-1 : ℝ) 1, (mega9Interior p a).PosDef)
    (hE : ∀ a ∈ Set.Icc (-1 : ℝ) 1, (mega9Exterior p a).PosDef)
    (hD : ∀ a ∈ Set.Icc (-1 : ℝ) 1, (mega9Dissenting p a).PosDef)
    (ht : ∀ᵐ i ∂μ, t i ∈ Set.Icc (-2 : ℝ) 2)
    (hs : ∀ᵐ j ∂ν, s j ∈ Set.Icc (-2 : ℝ) 2)
    (hu : ∀ᵐ k ∂κ, r k ∈ Set.Icc (-2 : ℝ) 2)
    (ii : Integrable (fun i => mega9Energy p (t i) (mega9W p.c (t i) *ᵥ mega9Lift (y i))) μ)
    (ie : Integrable (fun j => mega9Energy p (s j) (mega9WE *ᵥ w j)) ν)
    (idv : Integrable (fun k => mega9Energy p (r k) (mega9Wd p.c (r k) *ᵥ d k)) κ)
    (ik : Integrable (fun i => mega9StarForm p (t i) (mega9Lift (y i))) μ)
    (ip : Integrable (fun i => mega9Pair p (t i) (y i) (y i)) μ)
    (ikd : Integrable (fun k => mega9StarForm p (r k) (mega9Iota *ᵥ d k)) κ)
    (ipd : Integrable (fun k => mega9Pair p (r k) (d k) (d k)) κ)
    (ike : Integrable (fun j => w j ⬝ᵥ mega9KE p (s j) *ᵥ w j) ν)
    (hstar : (∫ i, mega9StarForm p (t i) (mega9Lift (y i)) ∂μ) +
        (∫ k, mega9StarForm p (r k) (mega9Iota *ᵥ d k) ∂κ) =
        ∫ i, mega9StarForm p (t i) (mega9Lift (z₁ i)) ∂μ)
    (hpair : 3 * (∫ i, mega9Pair p (t i) (y i) (y i) ∂μ) -
        (∫ k, mega9Pair p (r k) (d k) (d k) ∂κ) = 3 * ∫ i, mega9Pair p (t i) (z₁ i) (z₂ i) ∂μ)
    (hupper : (∫ i, mega9Energy p (t i) (mega9W p.c (t i) *ᵥ mega9Lift (y i)) ∂μ) +
        (∫ k, mega9Energy p (r k) (mega9Wd p.c (r k) *ᵥ d k) ∂κ) +
        (∫ j, mega9Energy p (s j) (mega9WE *ᵥ w j) ∂ν) ≤ C)
    (hbalance : C + (∫ i, mega9StarForm p (t i) (mega9Lift (z₁ i)) ∂μ) +
        3 * (∫ i, mega9Pair p (t i) (z₁ i) (z₂ i) ∂μ) +
        (∫ j, w j ⬝ᵥ mega9KE p (s j) *ᵥ w j ∂ν) ≤ 0) : False := by
  have ikp := ik.fun_add (ip.const_mul 3)
  have hi := mean_pos (ii.fun_add ikp) (ht.mono fun i h => by
    have hn : mega9Lift (y i) ≠ 0 := fun he => one_ne_zero (congrFun he 0)
    simpa only [mega9_mean_charge] using mega9_schur_interior hr (hI _ (half_mem h)) hn)
  rw [integral_add ii ikp, integral_add ik (ip.const_mul _), integral_const_mul] at hi
  have hd := integral_nonneg_of_ae (hu.mono fun k h =>
    mega9_schur_dissenting hr (hD _ (half_mem h)) (d k))
  simp_rw [mega9_deviation_charge] at hd
  rw [integral_add idv (ikd.sub' ipd), integral_sub ikd ipd] at hd
  have he := integral_nonneg_of_ae (hs.mono fun j h =>
    mega9_schur_exterior hr (hE _ (half_mem h)) (w j))
  rw [integral_add ie ike] at he
  linarith only [hi, he, hd, hupper, hbalance, hstar, hpair]

/-- Outer forcing before paying for the second root and the exterior Gram minor.
The index i in the source sum runs over second-root coordinates. The exterior first
moment may exceed its lower bound W₀. The last two inequalities are the combined source
estimate and the charge bound before the exterior Gram term has been dropped. -/
theorem mega9_outer_contradiction {ι : Type*} [Fintype ι] {x v : ι → Fin 5 → ℝ}
    {L G : Square 7}
    {C W₀ : ℝ} (hc : 0 < p.c) (he : 0 ≤ p.eff) (hw : 0 ≤ p.wExt)
    (hp : 0 < p.pen) (hdisc : p.wExt ^ 2 / 128 < p.alpha * p.pen)
    (hb : (mega9DissentingBlock p).PosDef)
    (hr : p.R.PosDef)
    (hI : ∀ a ∈ Set.Icc (-1 : ℝ) 1, (mega9Interior p a).PosDef)
    (hE : ∀ a ∈ Set.Icc (-1 : ℝ) 1, (mega9Exterior p a).PosDef)
    (hD : ∀ a ∈ Set.Icc (-1 : ℝ) 1, (mega9Dissenting p a).PosDef)
    (ht : ∀ᵐ i ∂μ, t i ∈ Set.Icc (-2 : ℝ) 2)
    (hs : ∀ᵐ j ∂ν, s j ∈ Set.Icc (-2 : ℝ) 2)
    (hu : ∀ᵐ k ∂κ, r k ∈ Set.Icc (-2 : ℝ) 2)
    (ii : Integrable (fun i => mega9Energy p (t i) (mega9W p.c (t i) *ᵥ mega9Lift (y i))) μ)
    (ie : Integrable (fun j => mega9Energy p (s j) (mega9WE *ᵥ w j)) ν)
    (idv : Integrable (fun k => mega9Energy p (r k) (mega9Wd p.c (r k) *ᵥ d k)) κ)
    (ik : Integrable (fun i => mega9StarForm p (t i) (mega9Lift (y i))) μ)
    (ip : Integrable (fun i => mega9Pair p (t i) (y i) (y i)) μ)
    (ikd : Integrable (fun k => mega9StarForm p (r k) (mega9Iota *ᵥ d k)) κ)
    (ipd : Integrable (fun k => mega9Pair p (r k) (d k) (d k)) κ)
    (ike : Integrable (fun j => w j ⬝ᵥ mega9KE p (s j) *ᵥ w j) ν)
    (hstar : (∫ i, mega9StarForm p (t i) (mega9Lift (y i)) ∂μ) +
        (∫ k, mega9StarForm p (r k) (mega9Iota *ᵥ d k) ∂κ) =
        ∫ i, mega9StarForm p (t i) (mega9Lift (z₁ i)) ∂μ)
    (hpair : 3 * (∫ i, mega9Pair p (t i) (y i) (y i) ∂μ) -
        (∫ k, mega9Pair p (r k) (d k) (d k) ∂κ) = 3 * ∫ i, mega9Pair p (t i) (z₁ i) (z₂ i) ∂μ)
    (hL : (mega9GramResidual p L).PosSemidef)
    (hG : G.PosSemidef)
    (hW : W₀ ≤ ∫ j, s j * (w j 0) ^ 2 ∂ν)
    (hupper : (∫ i, mega9Energy p (t i) (mega9W p.c (t i) *ᵥ mega9Lift (y i)) ∂μ) +
        (∫ k, mega9Energy p (r k) (mega9Wd p.c (r k) *ᵥ d k) ∂κ) +
        (∫ j, mega9Energy p (s j) (mega9WE *ᵥ w j) ∂ν) ≤ C +
        ∑ i, (2 * (x i ⬝ᵥ mega9ZV p *ᵥ v i) -
          (x i ⬝ᵥ p.xi *ᵥ x i + 3 * (v i ⬝ᵥ p.rho *ᵥ v i))))
    (hcharges : C + (∫ i, mega9StarForm p (t i) (mega9Lift (z₁ i)) ∂μ) +
        3 * (∫ i, mega9Pair p (t i) (z₁ i) (z₂ i) ∂μ) +
        (∫ j, w j ⬝ᵥ mega9KE p (s j) *ᵥ w j ∂ν) +
        ((∑ i, ∑ j, L i j * G i j) +
          p.eff * ((∫ j, s j * (w j 0) ^ 2 ∂ν) - W₀)) ≤ 0) : False := by
  have hpay := mega9_gram_payment hc he hw hp hdisc hL hG hW
  refine mega9_balance_contradiction (C := C) hr hI hE hD ht hs hu ii ie idv ik ip ikd ipd
    ike hstar hpair (hupper.trans (add_le_of_nonpos_right ?_)) ?_
  · exact sum_nonpos fun i _ => sub_nonpos.mpr (mega9_dissenting_block_bound hb (x i) (v i))
  exact (le_add_of_nonneg_right hpay).trans hcharges

end Laws

section Mean

open Quartet Polynomial

private lemma cheb_cont (k : ℕ) : Continuous (chebHalf k) := by
  rw [show chebHalf k = fun t => (Chebyshev.T ℝ k).eval (t / 2) from
    funext (chebHalf_eq_eval k)]
  exact (Chebyshev.T ℝ (k : ℤ)).continuous.comp (continuous_id.div_const 2)

theorem Mega9OuterParams.continuous : Continuous p.V := by
  obtain ⟨d, B, he⟩ := p.polynomial
  rw [he]
  exact continuous_finsetSum _ fun k _ =>
    ((cheb_cont k).comp (continuous_const.mul continuous_id)).smul continuous_const

/-- The constant and second coefficients suffice for the vertex budget at every degree ≥ 2. -/
theorem mega9_semicircle_mean {d : ℕ} (hd : 2 ≤ d) (B : ℕ → Square 9) :
    (∫ t in (-2 : ℝ)..2, semicircleDensity t • chebEval d (fun k => B k) (t / 2)) =
      B 0 - (1 / 2 : ℝ) • B 2 := by
  have he (t : ℝ) : semicircleDensity t • chebEval d (fun k => B k) (t / 2) =
      ∑ k ∈ range (d + 1), (semicircleDensity t * chebHalf k t) • B k := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [chebEval, Finset.smul_sum, smul_smul,
      mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_smul_const, semicircle_chebHalf]
    have h2 : 2 ∈ range (d + 1) := mem_range.mpr (Nat.lt_succ_of_le hd)
    have h0 : 0 ∈ range (d + 1) := mem_range.mpr (Nat.succ_pos _)
    rw [← add_sum_erase _ _ h0, ← add_sum_erase _ _ (mem_erase.mpr ⟨by decide, h2⟩)]
    have hz (k : ℕ) (hk : k ∈ ((range (d + 1)).erase 0).erase 2) :
        (if k = 0 then (1 : ℝ) else if k = 2 then -(1 / 2 : ℝ) else 0) • B k = 0 := by
      simp only [(mem_erase.mp hk).1, (mem_erase.mp (mem_erase.mp hk).2).1, ite_false, zero_smul]
    rw [sum_eq_zero hz]
    simp [sub_eq_add_neg]
  · intro k _
    exact ((continuous_semicircleDensity.mul (cheb_cont k)).smul
      continuous_const).intervalIntegrable _ _

end Mean

section IntegerChecks

/-- Common denominator of R, all Chebyshev coefficients, Ξ, ρ and the cross entries. -/
@[expose] def mega9Den : ℤ := 1000000000000000000000000

private def meanNumerator (R A B : Table) : Table :=
  fun i j => 2 * (R i j - A i j) + B i j

private theorem check_mean {R A B W : Table}
    (h : checkCongruencePD 9 (meanNumerator R A B) W = true) :
    (scaled 9 R mega9Den -
      (scaled 9 A mega9Den - (1 / 2 : ℝ) • scaled 9 B mega9Den)).PosDef := by
  have he : scaled 9 R mega9Den -
      (scaled 9 A mega9Den - (1 / 2 : ℝ) • scaled 9 B mega9Den) =
      scaled 9 (meanNumerator R A B) (2 * mega9Den) := by
    ext i j
    simp only [scaled, of_apply, meanNumerator, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_ofNat]
    ring
  rw [he]
  exact checkCongruencePD_sound (by decide +kernel) h

private def crossNumerator (z : ℕ → ℤ) : Table :=
  fun i j => if i = 0 then z j else if j = 0 then z i else 0

private def blockNumerator (X T : Table) (z : ℕ → ℤ) : Table := fun i j =>
  if i < 5 then
    if j < 5 then X i j else -crossNumerator z i (j - 5)
  else if j < 5 then -crossNumerator z (i - 5) j else 3 * T (i - 5) (j - 5)

@[expose] def mega9Entry (z : ℕ → ℤ) (i : ℕ) : ℝ := (z i : ℝ) / mega9Den

private theorem cross_eq (z : ℕ → ℤ) :
    scaled 5 (crossNumerator z) mega9Den =
      mega9Border ![mega9Entry z 0, mega9Entry z 1, mega9Entry z 2,
        mega9Entry z 3, mega9Entry z 4] := by
  have hz : ![mega9Entry z 0, mega9Entry z 1, mega9Entry z 2, mega9Entry z 3, mega9Entry z 4] =
      fun i : Fin 5 => mega9Entry z i := by
    funext i
    fin_cases i <;> rfl
  rw [hz]
  ext i j
  simp only [scaled, of_apply, mega9Border, crossNumerator, mega9Entry, Fin.val_eq_zero_iff]
  split_ifs <;> simp

private theorem check_block {X T W : Table} {z : ℕ → ℤ}
    (h : checkCongruencePD 10 (blockNumerator X T z) W = true) :
    let Z := mega9Border ![mega9Entry z 0, mega9Entry z 1, mega9Entry z 2,
      mega9Entry z 3, mega9Entry z 4]
    (fromBlocks (scaled 5 X mega9Den) (-Z) (-Z) ((3 : ℝ) • scaled 5 T mega9Den)).PosDef := by
  dsimp only
  rw [← cross_eq]
  let e : Fin 5 ⊕ Fin 5 ≃ Fin 10 := finSumFinEquiv
  have he : (scaled 10 (blockNumerator X T z) mega9Den).submatrix e e =
      fromBlocks (scaled 5 X mega9Den) (-scaled 5 (crossNumerator z) mega9Den)
        (-scaled 5 (crossNumerator z) mega9Den) ((3 : ℝ) • scaled 5 T mega9Den) := by
    have hl (i : Fin 5) : (e (.inl i)).val = i.val := rfl
    have hr (i : Fin 5) : (e (.inr i)).val = 5 + i.val := rfl
    have hn (i : Fin 5) : ¬5 + i.val < 5 := by omega
    ext i j
    cases i <;> cases j <;>
      simp only [submatrix_apply, hl, hr, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, scaled, of_apply, blockNumerator,
        ite_eq_left (Fin.isLt (n := 5) _), ite_eq_right (hn _), Nat.add_sub_cancel_left,
        Int.cast_neg, neg_div, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul,
        Int.cast_ofNat, mul_div_assoc]
  rw [← he]
  exact (checkCongruencePD_sound (by decide +kernel) h).submatrix e.injective

end IntegerChecks

section Scalars

/-- Fields used in the scalar checks. The file values of theta and the exterior weight
are rounded solver outputs. The replay recomputes both from the assembled charges. -/
structure Mega9Scalars where
  c : ℚ
  alpha : ℚ
  pen : ℚ
  a : ℚ
  beta : ℚ
  gamma : ℚ
  delta : ℚ
  mix : ℚ
  cross : ℕ → ℤ
  fileTheta : ℚ
  fileWeight : ℚ
  slot3 : ℚ
  kernelWeights : List ℚ

namespace Mega9Scalars

variable (q : Mega9Scalars)

@[expose] def zeta : ℚ := (q.cross 0 : ℚ) / mega9Den

@[expose] def eff : ℚ := q.beta + 4 * q.gamma + 3 * q.zeta

@[expose] def theta : ℚ := (q.slot3 + 2 * q.gamma) / 6 + q.zeta / 2 - q.eff / 8

@[expose] def wExt : ℚ := q.eff - q.kernelWeights.sum

/-- Check both copies of the scalar data. Theta multiplies the cubic identity, so it
has no positivity requirement in the replay. It is strictly negative in all three files. -/
@[expose] def Checks (ratio : ℚ) : Prop :=
  q.c = ratio ∧ 1 / 2 < q.c ∧ q.c < 1 ∧ q.mix = -1 / 5 ∧
  q.fileTheta < 0 ∧ q.theta < 0 ∧ 0 ≤ q.eff ∧ 0 ≤ q.fileWeight ∧ 0 ≤ q.wExt ∧
  0 < q.pen ∧ q.fileWeight ^ 2 / 128 < q.alpha * q.pen ∧ q.wExt ^ 2 / 128 < q.alpha * q.pen

instance (ratio : ℚ) : Decidable (q.Checks ratio) := by unfold Checks; infer_instance

private theorem cast_checks (ratio : ℚ) (h : q.Checks ratio) :
    (q.c : ℝ) = ratio ∧ 1 / 2 < (q.c : ℝ) ∧ (q.c : ℝ) < 1 ∧ (q.mix : ℝ) = -1 / 5 ∧
    (q.fileTheta : ℝ) < 0 ∧ (q.theta : ℝ) < 0 ∧
    0 ≤ (q.beta : ℝ) + 4 * q.gamma + 3 * mega9Entry q.cross 0 ∧
    (0 : ℝ) ≤ q.fileWeight ∧ (0 : ℝ) ≤ q.wExt ∧ (0 : ℝ) < q.pen ∧
    (q.fileWeight : ℝ) ^ 2 / 128 < (q.alpha : ℝ) * q.pen ∧
    (q.wExt : ℝ) ^ 2 / 128 < (q.alpha : ℝ) * q.pen := by
  unfold Checks at h
  simp only [← Rat.cast_lt (K := ℝ), ← Rat.cast_le (K := ℝ), ← Rat.cast_inj (α := ℝ)] at h
  unfold eff zeta at h
  push_cast at h
  exact h

end Mega9Scalars

/-- Scalar conclusions for the replay and the stored fields, in the same order as Checks. -/
@[expose] def Mega9OuterParams.Valid (ratio : ℝ) (q : Mega9Scalars) : Prop :=
  p.c = ratio ∧ 1 / 2 < p.c ∧ p.c < 1 ∧ p.mix = -1 / 5 ∧
  (q.fileTheta : ℝ) < 0 ∧ p.theta < 0 ∧ 0 ≤ p.eff ∧
  (0 : ℝ) ≤ q.fileWeight ∧ 0 ≤ p.wExt ∧ 0 < p.pen ∧
  (q.fileWeight : ℝ) ^ 2 / 128 < p.alpha * p.pen ∧ p.wExt ^ 2 / 128 < p.alpha * p.pen

end Scalars

/-! ## Low interval, force95.json -/

@[expose] def finalLowScalars : Mega9Scalars where
  c := 11879 / 20000
  alpha := 630514769784573 / 4000000000000000
  pen := 19227196895627119 / 10000000000000000000
  a := -99773973804489 / 10000000000000
  beta := 7227374251137003 / 100000000000000000
  gamma := 12207455462819591 / 100000000000000000
  delta := 9423728562657949 / 500000000000000000
  mix := -1 / 5
  cross := Degree8.readTable [
    [-17357239355722870000000, -7327522355742738000000, 869790203069029300000,
     476097293002304100000, 1171417284862106500000]] 0
  fileTheta := -366765180629307 / 100000000000000
  fileWeight := 1988852203636127 / 12500000000000000
  slot3 := -681769157710411184679243521 / 31250000000000000000000000
  kernelWeights :=
    [10174552566931299 / 1000000000000000000,
     8287625204597751 / 100000000000000000000,
     16956731891866697 / 50000000000000000]

@[expose] def finalLowRInt : Table :=
  Degree8.readTable [
    [326004554693303900000000, 112888580477399430000000, 9159708663908183000000,
     -2508450431451432000000, -9539240985289498000000, -9671431258830486000000,
     27123964912080190000000, -8048024361307554000000, -450455512292350600000000],
    [112888580477399430000000, 150708682119626620000000, -90924523022015110000,
     9223672048750143000000, -34541133483667164000000, -34370098207687966000000,
     4199925205110568000000, -763950860184430000000, -50716665998537070000000],
    [9159708663908183000000, -90924523022015110000, 142322463465738620000000,
     -4460576184103396500000, -6159662070903401000000, -358033511074958240000,
     -1356977721265965500000, 755126292535936100000, 2191673781563883400000],
    [-2508450431451432000000, 9223672048750143000000, -4460576184103396500000,
     124750971330019470000000, 2904310443036558600000, 370898160077595200000,
     573410266836275000000, -1330056358519739000000, 1295487025982657100000],
    [-9539240985289498000000, -34541133483667164000000, -6159662070903401000000,
     2904310443036558600000, 714638372391610300000000, 325633914381240200000000,
     36148817660522910000000, -7641470961425228000000, -150367593494900360000000],
    [-9671431258830486000000, -34370098207687966000000, -358033511074958240000,
     370898160077595200000, 325633914381240200000000, 601307786636931100000000,
     -18615856245098244000000, 36773643673552084000000, -119361664182148430000000],
    [27123964912080190000000, 4199925205110568000000, -1356977721265965500000,
     573410266836275000000, 36148817660522910000000, -18615856245098244000000,
     500966578073870600000000, -7820174324842834000000, -114467428517185210000000],
    [-8048024361307554000000, -763950860184430000000, 755126292535936100000,
     -1330056358519739000000, -7641470961425228000000, 36773643673552084000000,
     -7820174324842834000000, 467349450140379700000000, 39420263999248650000000],
    [-450455512292350600000000, -50716665998537070000000, 2191673781563883400000,
     1295487025982657100000, -150367593494900360000000, -119361664182148430000000,
     -114467428517185210000000, 39420263999248650000000, 1653465181494520000000000]]

@[expose] def finalLowXiInt : Table :=
  Degree8.readTable [
    [370142012879499500000, 164076264379353320000, -19478090389122110000, -10659651760325921000,
     -26232238070062032000],
    [164076264379353320000, 98402059488139710000, -11676412230045555000, -6382618915025658000,
     -15714391699329500000],
    [-19478090389122110000, -11676412230045555000, 1493853860553125100, 752899202476971800,
     1866608222142791400],
    [-10659651760325921000, -6382618915025658000, 752899202476971800, 517961709009767100,
     1020429936465159300],
    [-26232238070062032000, -15714391699329500000, 1866608222142791400, 1020429936465159300,
     2614846250759311500]]

@[expose] def finalLowRhoInt : Table :=
  Degree8.readTable [
    [276528147797003850000000, 133628036376391650000000, -1697104770897489600000,
     -6434487186345273000000, -10082456516462385000000],
    [133628036376391650000000, 190806276728454430000000, -11916499434584676000000,
     -1089704335074176500000, -16789492517253375000000],
    [-1697104770897489600000, -11916499434584676000000, 95891153253052220000000,
     -5327259828053833000000, 705082421755087400000],
    [-6434487186345273000000, -1089704335074176500000, -5327259828053833000000,
     77503764765497220000000, 910281144775578700000],
    [-10082456516462385000000, -16789492517253375000000, 705082421755087400000,
     910281144775578700000, 108423627041645760000000]]

@[expose] def finalLowHInt : Table :=
  Degree8.readTable [
    [-71803657405552891000000, -49889725009186013950000, 36895163613375161855000,
     3796142864621110735000, -26770314691226260500000, -29004013187022567000000,
     34149756919608885000000, -496024494232502850000, -43488161755219266000000],
    [-49889725009186013950000, 2367658785503446800000, -12086679429079559500,
     136679990280796613502, -29004013187022567000000, -280878889944144487500,
     -35738861393897932500, 10391251721909137500, 4304308877630644500000],
    [36895163613375161855000, -12086679429079559500, 2136831119132571742000, -66932416228329796000,
     34149756919608885000000, -35738861393897932500, 632741169362581425, 6016884434636043000,
     -60628886121392850000],
    [3796142864621110735000, 136679990280796613502, -66932416228329796000, 1871548674584467589000,
     -496024494232502850000, 10391251721909137500, 6016884434636043000, -11584823221610875500,
     -40053726201927397500],
    [-26770314691226260500000, -29004013187022567000000, 34149756919608885000000,
     -496024494232502850000, 149463635711321764000000, -7853783734022211200000,
     192951663625821272500, 129752732254621280000, -58507718959082784000],
    [-29004013187022567000000, -280878889944144487500, -35738861393897932500, 10391251721909137500,
     -7853783734022211200000, -9809721498152100000, 241517859360610000, 431727944766026862,
     9894743370460122000],
    [34149756919608885000000, -35738861393897932500, 632741169362581425, 6016884434636043000,
     192951663625821272500, 241517859360610000, -205487583160543000, 75499333570496500,
     914343383100216300],
    [-496024494232502850000, 10391251721909137500, 6016884434636043000, -11584823221610875500,
     129752732254621280000, 431727944766026862, 75499333570496500, -128248098208738100,
     -934791373057963050],
    [-43488161755219266000000, 4304308877630644500000, -60628886121392850000,
     -40053726201927397500, -58507718959082784000, 9894743370460122000, 914343383100216300,
     -934791373057963050, -19607485432769346000]]

@[expose] def finalLowSeries0 : ℕ → Table
  | 0 => Degree8.readTable [
      [390255000896255400000000, 207657185388535110000000, 156347265289799970000000,
       144412316486063870000000, -6301170133704594000000, -8983529315793663000000,
       26981802891597816000000, -7707425691397606000000, -449968914379768400000000],
      [207657185388535110000000, 307663120122127650000000, 17582507122623197000000,
       263795893695368400000000, -33015111069948000000000, -33534728774459630000000,
       3935922582910088000000, -281142289137086600000, -49974342935260020000000],
      [156347265289799970000000, 17582507122623197000000, 417073208236152800000000,
       8376951567130886000000, -4012779937808447000000, -1311804920919827000000,
       -1600143970148595000000, 817923457481837800000, 2591536254861643300000],
      [144412316486063870000000, 263795893695368400000000, 8376951567130886000000,
       491624497690245300000000, 3262737745739758500000, 204222813075728950000,
       659937909313865600000, -1599178859815503900000, 1519231094731187500000],
      [-6301170133704594000000, -33015111069948000000000, -4012779937808447000000,
       3262737745739758500000, 693332134853875500000000, 314438240023032940000000,
       37909606245164600000000, -7590355884360240000000, -151044925997381980000000],
      [-8983529315793663000000, -33534728774459630000000, -1311804920919827000000,
       204222813075728950000, 314438240023032940000000, 601996884536996100000000,
       -18669369685339342000000, 36767125744158270000000, -119800289036261820000000],
      [26981802891597816000000, 3935922582910088000000, -1600143970148595000000,
       659937909313865600000, 37909606245164600000000, -18669369685339342000000,
       501004789095461800000000, -7839098641716833000000, -114569399418631010000000],
      [-7707425691397606000000, -281142289137086600000, 817923457481837800000,
       -1599178859815503900000, -7590355884360240000000, 36767125744158270000000,
       -7839098641716833000000, 467374692008907130000000, 39495551642736250000000],
      [-449968914379768400000000, -49974342935260020000000, 2591536254861643300000,
       1519231094731187500000, -151044925997381980000000, -119800289036261820000000,
       -114569399418631010000000, 39495551642736250000000, 1654892183332865800000000]]
  | 1 => Degree8.readTable [
      [379965247730136400000000, 329769864766204070000000, 330250850810525960000000,
       264169205450004200000000, -15531108308225716000000, 1896247545110913200000,
       -58919931314902170000, 608870510601986000000, -210222971101903030000],
      [329769864766204070000000, 48848772466361795000000, 559749078829465100000000,
       21903358812494556000000, 792293986776267000000, -91166503691927730000,
       396431712811551200000, 60449411925530460000, -16297733138378406000],
      [330250850810525960000000, 559749078829465100000000, -5664932329782144000000,
       665110174264307700000000, -1101462724051201700000, 2044052888716121700000,
       -628456452848183600000, 1644737669561248500000, 1880150912632947600000],
      [264169205450004200000000, 21903358812494556000000, 665110174264307700000000,
       -7805658372414813000000, 9557557732855765000000, -2054615493506903400000,
       521213330067699800000, 32167975569367060000, 2373293634211334000000],
      [-15531108308225716000000, 792293986776267000000, -1101462724051201700000,
       9557557732855765000000, 128091641561510800000000, -28058163925555410000000,
       -1853412307475021000000, 2268802078257426500000, 48975630183767270000000],
      [1896247545110913200000, -91166503691927730000, 2044052888716121700000,
       -2054615493506903400000, -28058163925555410000000, 1971727538171122000000,
       -81665012582593400000, -88985315214544270000, -1706511283981462400000],
      [-58919931314902170000, 396431712811551200000, -628456452848183600000, 521213330067699800000,
       -1853412307475021000000, -81665012582593400000, -38132745706960306000, 16544181401403938000,
       420958388462619740000],
      [608870510601986000000, 60449411925530460000, 1644737669561248500000, 32167975569367060000,
       2268802078257426500000, -88985315214544270000, 16544181401403938000, 1803998446252851000,
       -33975815905167400000],
      [-210222971101903030000, -16297733138378406000, 1880150912632947600000,
       2373293634211334000000, 48975630183767270000000, -1706511283981462400000,
       420958388462619740000, -33975815905167400000, -1430061382515880000000]]
  | 2 => Degree8.readTable [
      [128503165497541480000000, 189539760238733950000000, 294386415885032600000000,
       293855188538121800000000, 6475615083878607000000, 1375584757362951900000,
       -284406948470816060000, 681083530245428700000, 972835786902434200000],
      [189539760238733950000000, 313916279507284230000000, 35361239825852890000000,
       509190549893915300000000, 3051703806835107600000, 1670139860618256700000,
       -527892625150371000000, 965064270638812800000, 1483904117090789000000],
      [294386415885032600000000, 35361239825852890000000, 549590547565867300000000,
       25743303605122093000000, 4289321910328268000000, -1908709864838318100000,
       -487290550708216260000, 125254962238886030000, 797965677450696400000],
      [293855188538121800000000, 509190549893915300000000, 25743303605122093000000,
       734097808220119400000000, 716996898975729400000, -337540911031173500000,
       174589750036871900000, -542734766807038300000, 442916477991337930000],
      [6475615083878607000000, 3051703806835107600000, 4289321910328268000000,
       716996898975729400000, -42611489527128336000000, -22391331583331377000000,
       3521651985492647000000, 102197058158139060000, -1354673245925215000000],
      [1375584757362951900000, 1670139860618256700000, -1908709864838318100000,
       -337540911031173500000, -22391331583331377000000, 1378970196456699000000,
       -107081158201560780000, -12966621016435342000, -877167832746698200000],
      [-284406948470816060000, -527892625150371000000, -487290550708216260000,
       174589750036871900000, 3521651985492647000000, -107081158201560780000, 77156756683980980000,
       -37902549969956560000, -203952564866340440000],
      [681083530245428700000, 965064270638812800000, 125254962238886030000, -542734766807038300000,
       102197058158139060000, -12966621016435342000, -37902549969956560000, 51229891876360250000,
       150629164516482470000],
      [972835786902434200000, 1483904117090789000000, 797965677450696400000, 442916477991337930000,
       -1354673245925215000000, -877167832746698200000, -203952564866340440000,
       150629164516482470000, 2854915511172906000000]]
  | 3 => Degree8.readTable [
      [9105344720236172000000, 28345153414000148000000, 152165770471220300000000,
       256500851125477700000000, 3270689702117140700000, 16415526148716268000,
       -154938456969697320000, 630634559555645800000, 1844784056645612800000],
      [28345153414000148000000, 32770934281698830000000, 262724842885627900000000,
       31894171023124810000000, 4963838590660026000000, -1238725374335429800000,
       204744139504424240000, 96964124095012330000, 1393226618354127700000],
      [152165770471220300000000, 262724842885627900000000, 12144087881715853000000,
       427113251208463330000000, 479397091856723300000, 1139397497123140300000,
       -446231334986040270000, 1079389042675513800000, 1837029269423424300000],
      [256500851125477700000000, 31894171023124810000000, 427113251208463330000000,
       7122608070525447000000, 6094712354658416000000, -1356440640246617000000,
       368836612226524100000, 31612137912398395000, 1379446822393260400000],
      [3270689702117140700000, 4963838590660026000000, 479397091856723300000,
       6094712354658416000000, 1600900956895586600000, 1802245312882467400000,
       -153996731104292500000, -41900704061126800000, -898932933767237400000],
      [16415526148716268000, -1238725374335429800000, 1139397497123140300000,
       -1356440640246617000000, 1802245312882467400000, 965753616771143100000,
       -25838266325366006000, -48534621869706600000, -957768978754603400000],
      [-154938456969697320000, 204744139504424240000, -446231334986040270000,
       368836612226524100000, -153996731104292500000, -25838266325366006000, -18876440261680174000,
       6717279213014953000, 195537520799465600000],
      [630634559555645800000, 96964124095012330000, 1079389042675513800000, 31612137912398395000,
       -41900704061126800000, -48534621869706600000, 6717279213014953000, 2432581747976099400,
       -3644619662197285000],
      [1844784056645612800000, 1393226618354127700000, 1837029269423424300000,
       1379446822393260400000, -898932933767237400000, -957768978754603400000,
       195537520799465600000, -3644619662197285000, -477386318674238900000]]
  | _ => fun _ _ => 0

@[expose] def finalLowSeries4 : ℕ → Table
  | 0 => Degree8.readTable [
      [1276767461306857100000, 7644226548584276000000, 10437476166347763000000,
       145398264708627000000000, 1784869552593555000000, -556874283158191300000,
       -132703677147015900000, 299326144358125100000, 927168063668706200000],
      [7644226548584276000000, 9741210372619461000000, 27243240595215046000000,
       246660446529705290000000, 253962215555678550000, 280100596570670100000,
       -207366512358967620000, 380803889601057460000, 847107841702899900000],
      [10437476166347763000000, 27243240595215046000000, 270102518314598750000000,
       36116849908311030000000, 1386913440402047800000, -1434619206760590700000,
       -486163785936589700000, 133961271231491270000, 122998091498677160000],
      [145398264708627000000000, 246660446529705290000000, 36116849908311030000000,
       493524225901325500000000, 994480951419971000000, -424246138534386100000,
       206886158791319240000, -633554903756972900000, 191774056935376060000],
      [1784869552593555000000, 253962215555678550000, 1386913440402047800000,
       994480951419971000000, 4081882313477651000000, 1107052525733250000000,
       -181486114528494600000, -8129177639073435000, 599578037362451400000],
      [-556874283158191300000, 280100596570670100000, -1434619206760590700000,
       -424246138534386100000, 1107052525733250000000, 342443214537351600000,
       -89589842461320570000, 34565756463992060000, 242318110310884440000],
      [-132703677147015900000, -207366512358967620000, -486163785936589700000,
       206886158791319240000, -181486114528494600000, -89589842461320570000, 48915556715828340000,
       -25933089746086030000, -44034600495241350000],
      [299326144358125100000, 380803889601057460000, 133961271231491270000, -633554903756972900000,
       -8129177639073435000, 34565756463992060000, -25933089746086030000, 36491116347469510000,
       24673261081030322000],
      [927168063668706200000, 847107841702899900000, 122998091498677160000, 191774056935376060000,
       599578037362451400000, 242318110310884440000, -44034600495241350000, 24673261081030322000,
       169795970690288220000]]
  | 1 => Degree8.readTable [
      [1855429842069306200000, 6018304476381527000000, -4178836784926790000000,
       8258081309025153000000, 1183102883918176800000, -263842115729335970000,
       -5613575224724066000, 12656543156413100000, 424765264233961440000],
      [6018304476381527000000, 16520247437715543000000, -10319127840529829000000,
       26105496056488070000000, 1777825075889555300000, -528429118931603100000,
       40331078590493290000, 41263116081902390000, 337824301705428700000],
      [-4178836784926790000000, -10319127840529829000000, 13157262306014161000000,
       193603628500494200000000, 595470486088495700000, 477287903254151600000,
       -221356344492419620000, 489710792389013300000, 1046988091747677200000],
      [8258081309025153000000, 26105496056488070000000, 193603628500494200000000,
       21705618844132350000000, 3692212950546144200000, -868321074881938700000,
       198235792393879400000, 36136264128950600000, 819425011276588900000],
      [1183102883918176800000, 1777825075889555300000, 595470486088495700000,
       3692212950546144200000, -15558270599534827000, -202697446737178640000, 17490887525271687000,
       11485974071325782000, 109669163332391350000],
      [-263842115729335970000, -528429118931603100000, 477287903254151600000,
       -868321074881938700000, -202697446737178640000, -135815029476010240000,
       19332071171937647000, 756116591323514000, -2840782083321026000],
      [-5613575224724066000, 40331078590493290000, -221356344492419620000, 198235792393879400000,
       17490887525271687000, 19332071171937647000, -910204460514193900, -1956774686288974500,
       -7149575891320463000],
      [12656543156413100000, 41263116081902390000, 489710792389013300000, 36136264128950600000,
       11485974071325782000, 756116591323514000, -1956774686288974500, 2089982703265769000,
       7397476369569813500],
      [424765264233961440000, 337824301705428700000, 1046988091747677200000, 819425011276588900000,
       109669163332391350000, -2840782083321026000, -7149575891320463000, 7397476369569813500,
       36765117685176230000]]
  | 2 => Degree8.readTable [
      [617553480394207000000, -325299607206281050000, 9883518358591931000000,
       -400266643329332500000, -325857643279641300000, -7079627802442244000, -58319040173238964000,
       -15208100867820504000, -122423720654985610000],
      [-325299607206281050000, 357955223213400700000, 18541565813870044000000,
       2992394071816284000000, 401367712122348250000, -205977610178711470000, -3022472811092623500,
       -149163030544147200000, 114509986474176190000],
      [9883518358591931000000, 18541565813870044000000, 14072582402389610000000,
       32144933077724530000000, -663032745363974100000, -791750423886733600000,
       -517403073390158600000, 96897778211310500000, -352404360060919460000],
      [-400266643329332500000, 2992394071816284000000, 32144933077724530000000,
       261645673119928400000000, 813695119531985400000, -646150103646133700000,
       267845264412177550000, -770373774597477400000, -195865908147942520000],
      [-325857643279641300000, 401367712122348250000, -663032745363974100000,
       813695119531985400000, -376541233589657000, -63905035314828110000, 51504959142372190000,
       -18395540635400288000, -570317785584403900],
      [-7079627802442244000, -205977610178711470000, -791750423886733600000,
       -646150103646133700000, -63905035314828110000, 22980090671666630000, -12423785389003620000,
       20809381251494662000, 12135862289304516000],
      [-58319040173238964000, -3022472811092623500, -517403073390158600000, 267845264412177550000,
       51504959142372190000, -12423785389003620000, 26055463759296838000, -19312536447275152000,
       -841072939840886000],
      [-15208100867820504000, -149163030544147200000, 96897778211310500000, -770373774597477400000,
       -18395540635400288000, 20809381251494662000, -19312536447275152000, 27656776451711046000,
       16814348202081384000],
      [-122423720654985610000, 114509986474176190000, -352404360060919460000,
       -195865908147942520000, -570317785584403900, 12135862289304516000, -841072939840886000,
       16814348202081384000, 69927074933861240000]]
  | 3 => Degree8.readTable [
      [188337689154012970000, 191861898671928360000, -928186727285196200000,
       4411329254764190000000, -41374029772342120000, 19745846318981040000, 1123815293212310100,
       11276935439894616000, -37048976587308764000],
      [191861898671928360000, -1118764730313064300000, -1415810609134088000000,
       12322520355506711000000, -354959107775645500000, 111700610335786080000,
       -2338449003505669300, 29956057143884070000, -134566182500685050000],
      [-928186727285196200000, -1415810609134088000000, 12865551986136916000000,
       -22220310327385168000000, 366037138215514300000, -37316712141080080000,
       -11203412786250332000, -27928588366931508000, 247196725719239240000],
      [4411329254764190000000, 12322520355506711000000, -22220310327385168000000,
       22287536030749906000000, 1389861623028572400000, -410709839858378600000,
       47254768205393540000, 12865856211846057000, 242182264872068770000],
      [-41374029772342120000, -354959107775645500000, 366037138215514300000,
       1389861623028572400000, 27609028560179950000, 13403124093416644000, -1259092282215697500,
       610345154242913500, 1367139558889399300],
      [19745846318981040000, 111700610335786080000, -37316712141080080000, -410709839858378600000,
       13403124093416644000, 6732096162469723000, -2274397210790050500, 401910367750246870,
       2341552129578342000],
      [1123815293212310100, -2338449003505669300, -11203412786250332000, 47254768205393540000,
       -1259092282215697500, -2274397210790050500, 1660959668370273500, -1459023984927865400,
       -3756295752871761400],
      [11276935439894616000, 29956057143884070000, -27928588366931508000, 12865856211846057000,
       610345154242913500, 401910367750246870, -1459023984927865400, 1422343727145951200,
       3760703374782402600],
      [-37048976587308764000, -134566182500685050000, 247196725719239240000, 242182264872068770000,
       1367139558889399300, 2341552129578342000, -3756295752871761400, 3760703374782402600,
       5782039887027345000]]
  | _ => fun _ _ => 0

@[expose] def finalLowSeries8 : ℕ → Table
  | 0 => Degree8.readTable [
      [481870665127852600000, 978106482643156000000, 3368460800133761000000,
       1552807602524205200000, -65055880665254280000, -71949878794898140000, -40652667463534110000,
       -9828542971894693000, -52581197575507880000],
      [978106482643156000000, 2876241935309471200000, 1488463367831582400000,
       7589412586254955000000, 86934217737748330000, -174402818821819100000, 12715379044919614000,
       -99633863038654550000, -115411093395129350000],
      [3368460800133761000000, 1488463367831582400000, 28509014724860254000000,
       21000127391350286000000, -1997626033865544000000, -103319051557344730000,
       -420420656816994300000, 89531382971898410000, -599110376574487300000],
      [1552807602524205200000, 7589412586254955000000, 21000127391350286000000,
       47460607386836294000000, 559228617830648900000, -817609374545863100000,
       325704219081750360000, -903365826283656800000, -586403083682024800000],
      [-65055880665254280000, 86934217737748330000, -1997626033865544000000, 559228617830648900000,
       128270620970495400000, 4403436428463037000, 28301295530339145000, -13862545898082994000,
       14386901680240388000],
      [-71949878794898140000, -174402818821819100000, -103319051557344730000,
       -817609374545863100000, 4403436428463037000, 23781172029457843000, -11091627467820531000,
       14924477210027682000, 18913142818674303000],
      [-40652667463534110000, 12715379044919614000, -420420656816994300000, 325704219081750360000,
       28301295530339145000, -11091627467820531000, 19972480218070430000, -14141307616453378000,
       -1783172039248184500],
      [-9828542971894693000, -99633863038654550000, 89531382971898410000, -903365826283656800000,
       -13862545898082994000, 14924477210027682000, -14141307616453378000, 19648452663943125000,
       10995094276999433000],
      [-52581197575507880000, -115411093395129350000, -599110376574487300000,
       -586403083682024800000, 14386901680240388000, 18913142818674303000, -1783172039248184500,
       10995094276999433000, 49518487541239920000]]
  | 1 => Degree8.readTable [
      [-73111173698084090000, -273969563738577600000, 405504528395040500000,
       -182751377704297670000, -13384478619566618000, 11218968551588746000, -70414188214060600,
       329677028035612700, -942839401055318100],
      [-273969563738577600000, -357989747009328100000, 1339453561001651600000,
       -1534805059088203500000, 94871973280795930000, -3488976342997635700, 1810587091762264400,
       -5892747587986012000, 30826402884068620000],
      [405504528395040500000, 1339453561001651600000, -2291602988563247000000,
       -664249225402360800000, 144251126206485930000, -38301451870142350000, -2145982734276157400,
       11182611143870191000, 42779169788933640000],
      [-182751377704297670000, -1534805059088203500000, -664249225402360800000,
       9713736342925838000000, -288945017250883400000, 109121200046944060000, 13708130686238075000,
       7138671406930896000, -131919191278305460000],
      [-13384478619566618000, 94871973280795930000, 144251126206485930000, -288945017250883400000,
       2530870824133056400, -4380425197990404500, 1639641964910485000, -2397553788922428000,
       -2112893814523095300],
      [11218968551588746000, -3488976342997635700, -38301451870142350000, 109121200046944060000,
       -4380425197990404500, 809393363558478700, -1108835923733779800, 1255082631977158900,
       1857075932467185200],
      [-70414188214060600, 1810587091762264400, -2145982734276157400, 13708130686238075000,
       1639641964910485000, -1108835923733779800, 1044942647928949200, -1046273292774760400,
       -2522773326790123600],
      [329677028035612700, -5892747587986012000, 11182611143870191000, 7138671406930896000,
       -2397553788922428000, 1255082631977158900, -1046273292774760400, 1008281036595896800,
       1956448971913135700],
      [-942839401055318100, 30826402884068620000, 42779169788933640000, -131919191278305460000,
       -2112893814523095300, 1857075932467185200, -2522773326790123600, 1956448971913135700,
       2523527718445160700]]
  | 2 => Degree8.readTable [
      [370923116451961000000, 441838012130070560000, 2185281002474716500000,
       1903646155917940800000, -145771856008149970000, -25442851395727107000,
       -29267983348160254000, -3768498165437278700, -70001212312512230000],
      [441838012130070560000, 625956826255442300000, 2081164074832076200000,
       6966632545957346600000, -188643391538795000000, -51843515274998870000, 3852209935247463000,
       -61670109563904210000, -135797784342624790000],
      [2185281002474716500000, 2081164074832076200000, 21381269666200780000000,
       4951425117534349000000, -994819834912467400000, -175542559327615200000,
       -292061383336009240000, 39580527929491130000, -273915740694154100000],
      [1903646155917940800000, 6966632545957346600000, 4951425117534349000000,
       45486347021938450000000, 246904810054396500000, -556686326830770200000,
       229196906217083300000, -594529662008005100000, -531296406282006800000],
      [-145771856008149970000, -188643391538795000000, -994819834912467400000,
       246904810054396500000, 70868543727148820000, 4454133336296611000, 20353673647854670000,
       -9928561078637323000, 6186436196800910000],
      [-25442851395727107000, -51843515274998870000, -175542559327615200000,
       -556686326830770200000, 4454133336296611000, 14886143651662601000, -7467723390309298000,
       10188995771028520000, 13039412222402362000],
      [-29267983348160254000, 3852209935247463000, -292061383336009240000, 229196906217083300000,
       20353673647854670000, -7467723390309298000, 13873899373832338000, -9783988137435410000,
       -848963377484373900],
      [-3768498165437278700, -61670109563904210000, 39580527929491130000, -594529662008005100000,
       -9928561078637323000, 10188995771028520000, -9783988137435410000, 13624994367388500000,
       7202176329251991000],
      [-70001212312512230000, -135797784342624790000, -273915740694154100000,
       -531296406282006800000, 6186436196800910000, 13039412222402362000, -848963377484373900,
       7202176329251991000, 32954452967629760000]]
  | 3 => Degree8.readTable [
      [-6973129415432063000, 40702388350868815000, 15684944521025590000, -241964124164962330000,
       19389280615688032000, -1372059251833824400, 843189844355488200, -762466123115869000,
       4213082199537373000],
      [40702388350868815000, 357724915606913330000, -479795751725158560000, -76310128905460000000,
       77401337512464670000, -14407884462776213000, 3304836506663056300, -2623062362427588000,
       7616384693763631400],
      [15684944521025590000, -479795751725158560000, -541187388783210900, 561327629400539300000,
       -135332231272211400000, 43301651302135740000, -4947080535477815000, 11397551854812081000,
       -25900626130770454000],
      [-241964124164962330000, -76310128905460000000, 561327629400539300000,
       -1307904706652250300000, 147075210202765850000, -17445771365188600000, 12053801504116250000,
       -16094374687711744000, 31661942365660120000],
      [19389280615688032000, 77401337512464670000, -135332231272211400000, 147075210202765850000,
       292531287215192100, -1436768828706992300, 676219074776488000, -744963003757174500,
       -2293513138861356400],
      [-1372059251833824400, -14407884462776213000, 43301651302135740000, -17445771365188600000,
       -1436768828706992300, 682820806004709000, -669808692277084000, 566367938323567000,
       1534735399191260100],
      [843189844355488200, 3304836506663056300, -4947080535477815000, 12053801504116250000,
       676219074776488000, -669808692277084000, 603817720065766000, -595285259155441800,
       -1640767021808392000],
      [-762466123115869000, -2623062362427588000, 11397551854812081000, -16094374687711744000,
       -744963003757174500, 566367938323567000, -595285259155441800, 541792918674688600,
       1423043403574780600],
      [4213082199537373000, 7616384693763631400, -25900626130770454000, 31661942365660120000,
       -2293513138861356400, 1534735399191260100, -1640767021808392000, 1423043403574780600,
       1405510266266290700]]
  | _ => fun _ _ => 0

@[expose] def finalLowSeries12 : ℕ → Table
  | 0 => Degree8.readTable [
      [205265928375232900000, 208717973275012500000, 1594364778033259800000, 963460601344375000000,
       -92439723203119810000, -14413402214654182000, -18948420812439540000, -2723565451911600000,
       -40651150351931950000],
      [208717973275012500000, 387399083894216250000, 1808772739640467000000,
       3218081389495485000000, -74437487167821460000, -38048301938333080000, 2387555426702518200,
       -41625033503938580000, -69834106184933550000],
      [1594364778033259800000, 1808772739640467000000, 12151685398727026000000,
       4373035633678404000000, -634986293896389800000, -116253271469488900000,
       -183251379358610390000, 28646510856089168000, -189164305717382800000],
      [963460601344375000000, 3218081389495485000000, 4373035633678404000000,
       29053153586594476000000, -26849420072678312000, -294305360056160400000,
       140339536205394700000, -368233707828225650000, -369947600536214370000],
      [-92439723203119810000, -74437487167821460000, -634986293896389800000, -26849420072678312000,
       50282995903788170000, 1130148004664282700, 12997638071931333000, -6751108532399387500,
       5340753869099320600],
      [-14413402214654182000, -38048301938333080000, -116253271469488900000,
       -294305360056160400000, 1130148004664282700, 9712893380181323000, -4654976795555262000,
       6443509491854898000, 7650615670631968000],
      [-18948420812439540000, 2387555426702518200, -183251379358610390000, 140339536205394700000,
       12997638071931333000, -4654976795555262000, 8679572424478780000, -6100118833736140000,
       -393383390600680800],
      [-2723565451911600000, -41625033503938580000, 28646510856089168000, -368233707828225650000,
       -6751108532399387500, 6443509491854898000, -6100118833736140000, 8494691072061476000,
       4310849264175693500],
      [-40651150351931950000, -69834106184933550000, -189164305717382800000,
       -369947600536214370000, 5340753869099320600, 7650615670631968000, -393383390600680800,
       4310849264175693500, 20700376420921653000]]
  | 1 => Degree8.readTable [
      [21261068728564335000, 17736726523396720000, -50594352607054615000, 38941653517091807000,
       -6198328980892465000, 4593566815616794000, 448976412205598130, -152806356259697360,
       -5147725873422779000],
      [17736726523396720000, 56966811437835980000, -214146755510314130000, 355332432158707000000,
       4431140260246081000, -316586310907471600, 1180966173195048800, -284292317884526300,
       -2080669574839965500],
      [-50594352607054615000, -214146755510314130000, 396654289075438960000,
       -731029587338482700000, -21273720443227158000, 13908566981624183000, -2126637838367723600,
       2773332037923156000, 3941993390681158000],
      [38941653517091807000, 355332432158707000000, -731029587338482700000, 339873194246368600000,
       75742433540822440000, -14331099645443930000, 7634991940437533000, -6613454567530477000,
       2048531530013325000],
      [-6198328980892465000, 4431140260246081000, -21273720443227158000, 75742433540822440000,
       -2567148137715208000, 93380120567156720, 268687975760342600, -328000144060751700,
       -1646718008250154800],
      [4593566815616794000, -316586310907471600, 13908566981624183000, -14331099645443930000,
       93380120567156720, 52099143492715364, -291795050674304340, 243913742657215200,
       861941354410127800],
      [448976412205598130, 1180966173195048800, -2126637838367723600, 7634991940437533000,
       268687975760342600, -291795050674304340, 274144542027505000, -274416183037264400,
       -820550306975037100],
      [-152806356259697360, -284292317884526300, 2773332037923156000, -6613454567530477000,
       -328000144060751700, 243913742657215200, -274416183037264400, 259696403904047700,
       672847573147609700],
      [-5147725873422779000, -2080669574839965500, 3941993390681158000, 2048531530013325000,
       -1646718008250154800, 861941354410127800, -820550306975037100, 672847573147609700,
       681008429709777900]]
  | 2 => Degree8.readTable [
      [116689043538786770000, 139399922926500830000, 820218890237376300000, 460971753044506270000,
       -47361944188152760000, -8527076421854508000, -9818464793171438000, -1790523549697097000,
       -20166271114932865000],
      [139399922926500830000, 308524596263358500000, 783777007619199800000, 1738047068071041800000,
       -29012995988163145000, -22373705610675406000, 1733550131567461000, -22167855722594993000,
       -37486849704745720000],
      [820218890237376300000, 783777007619199800000, 6490735342312517000000,
       2610369008532293000000, -370242049161883230000, -53249279191488750000,
       -97006473566130200000, 16336440300522600000, -104649722002654760000],
      [460971753044506270000, 1738047068071041800000, 2610369008532293000000,
       14353663094601410000000, 29648159387590820000, -162287452069380360000, 73875763532823260000,
       -195502668826385400000, -179236172166182260000],
      [-47361944188152760000, -29012995988163145000, -370242049161883230000, 29648159387590820000,
       25816551587882050000, 618873263754913400, 6811765289103321000, -3436804000279550500,
       2497388786891454500],
      [-8527076421854508000, -22373705610675406000, -53249279191488750000, -162287452069380360000,
       618873263754913400, 5010393898599997000, -2385529994021124600, 3305189571440916300,
       4075076980573279000],
      [-9818464793171438000, 1733550131567461000, -97006473566130200000, 73875763532823260000,
       6811765289103321000, -2385529994021124600, 4497791516366105000, -3147440556879249300,
       -159356321289463040],
      [-1790523549697097000, -22167855722594993000, 16336440300522600000, -195502668826385400000,
       -3436804000279550500, 3305189571440916300, -3147440556879249300, 4395735361440477000,
       2241070200819141800],
      [-20166271114932865000, -37486849704745720000, -104649722002654760000,
       -179236172166182260000, 2497388786891454500, 4075076980573279000, -159356321289463040,
       2241070200819141800, 10526520847239940000]]
  | 3 => Degree8.readTable [
      [-2758174873128971000, -3043629185350089600, 9025494023533825000, 10388891163638363000,
       -93376383176487870, -598786270818579000, 157142670505315970, -265018486724850550,
       2138166975858476000],
      [-3043629185350089600, -4080447935519043000, -1083122858895393600, 44860900474501720000,
       -148074938455723470, -178679769693289340, 315168039218603070, -338134935221227500,
       1153197537618936600],
      [9025494023533825000, -1083122858895393600, 18248302932217372000, -233072598031381650000,
       -3570563833745128700, 5270717603371362000, -311880520926646500, 749867193174244900,
       -2355594808596399500],
      [10388891163638363000, 44860900474501720000, -233072598031381650000, 398843931098037900000,
       6024202595970157000, -610135116701221000, 2378342918826530300, -1794156603776133900,
       -4121368048632508500],
      [-93376383176487870, -148074938455723470, -3570563833745128700, 6024202595970157000,
       -159923130843434420, -145215726072263800, 87234887466255140, -159422261757510170,
       -310412891141437130],
      [-598786270818579000, -178679769693289340, 5270717603371362000, -610135116701221000,
       -145215726072263800, 65255755546498450, -89041527579491210, 87298542123203220,
       185310768072652260],
      [157142670505315970, 315168039218603070, -311880520926646500, 2378342918826530300,
       87234887466255140, -89041527579491210, 81725724409085310, -85965542264037380,
       -263405686075039250],
      [-265018486724850550, -338134935221227500, 749867193174244900, -1794156603776133900,
       -159422261757510170, 87298542123203220, -85965542264037380, 87137400039149710,
       202380744323943320],
      [2138166975858476000, 1153197537618936600, -2355594808596399500, -4121368048632508500,
       -310412891141437130, 185310768072652260, -263405686075039250, 202380744323943320,
       291876889697433200]]
  | _ => fun _ _ => 0

@[expose] def finalLowSeries16 : ℕ → Table
  | 0 => Degree8.readTable [
      [36914577204430004000, 45383614990771825000, 278156755088065860000, 187015178765126980000,
       -15219218607715222000, -4149517994911656000, -3504771894875437600, -487963304206055300,
       -5624377893438644500],
      [45383614990771825000, 109001581729627570000, 256464458939547900000, 673937278919325100000,
       -8270655448258770000, -9626775731518237000, 634181146781151800, -7753735406139236000,
       -10997997518283937000],
      [278156755088065860000, 256464458939547900000, 2347497555052802400000, 822003677581989600000,
       -129735363768160660000, -19147339067132652000, -33920619607655284000, 5288149395747917000,
       -34602553482778460000],
      [187015178765126980000, 673937278919325100000, 822003677581989600000, 5070858796879541000000,
       12168080328897632000, -56655902868648747000, 26101718772164100000, -68631413453339970000,
       -66403982332728140000],
      [-15219218607715222000, -8270655448258770000, -129735363768160660000, 12168080328897632000,
       8500578010274556000, 347028003821336000, 2363533400051835400, -1179600567578303000,
       779962031907745200],
      [-4149517994911656000, -9626775731518237000, -19147339067132652000, -56655902868648747000,
       347028003821336000, 1696107399684661800, -806142032382794900, 1133841502462220000,
       1434735418255917800],
      [-3504771894875437600, 634181146781151800, -33920619607655284000, 26101718772164100000,
       2363533400051835400, -806142032382794900, 1545713291219820000, -1076056210804776700,
       -37499271175511760],
      [-487963304206055300, -7753735406139236000, 5288149395747917000, -68631413453339970000,
       -1179600567578303000, 1133841502462220000, -1076056210804776700, 1514831483959771800,
       760363925912214600],
      [-5624377893438644500, -10997997518283937000, -34602553482778460000, -66403982332728140000,
       779962031907745200, 1434735418255917800, -37499271175511760, 760363925912214600,
       3603060989270670000]]
  | _ => fun _ _ => 0

@[expose] def finalLowCoeffInt (k : ℕ) : Table :=
  if k < 4 then finalLowSeries0 k else
  if k < 8 then finalLowSeries4 (k - 4) else
  if k < 12 then finalLowSeries8 (k - 8) else
  if k < 16 then finalLowSeries12 (k - 12) else
  finalLowSeries16 (k - 16)

@[expose] def finalLowCoeff (k : ℕ) : Square 9 := scaled 9 (finalLowCoeffInt k) mega9Den

@[expose] def finalLow : Mega9OuterParams where
  c := finalLowScalars.c
  theta := finalLowScalars.theta
  alpha := finalLowScalars.alpha
  pen := finalLowScalars.pen
  a := finalLowScalars.a
  beta := finalLowScalars.beta
  gamma := finalLowScalars.gamma
  zeta := mega9Entry finalLowScalars.cross 0
  delta := finalLowScalars.delta
  mix := finalLowScalars.mix
  second := mega9Entry finalLowScalars.cross 4
  wExt := finalLowScalars.wExt
  pKernelSum := 16335140372436299137 / 10000000000000000000000
  Wh := 3322924766756959 / 50000000000000000000000
  a0 :=
    176448177043059617716829736055029458457218316176514525799 /
      835018134778722720000000000000000000000000000000000000000
  b1 := lowTarget
  cap := 95351752811102025033600461265753 / 400000000000000000000000000000000
  extraZ := ![mega9Entry finalLowScalars.cross 1, mega9Entry finalLowScalars.cross 2,
    mega9Entry finalLowScalars.cross 3]
  x :=
    ![5251988113201381 / 10000000000000000,
      -315755387029077 / 25000000000000000,
      -137837816715961 / 15625000000000000]
  lam4 :=
    ![1563995937812633 / 25000000000000000,
      454066961607947 / 31250000000000000,
      -16397047520488363 / 100000000000000000000,
      -6173366963629809 / 10000000000000000000]
  R := scaled 9 finalLowRInt mega9Den
  H := scaled 9 finalLowHInt 15000000000000000000000
  xi := scaled 5 finalLowXiInt mega9Den
  rho := scaled 5 finalLowRhoInt mega9Den
  L :=
    !![525335961918411 / 200000000000000, -2989976464795803 / 25000000000000000, 932295305886727 /
       200000000000000000, 3907353763699313 / 1000000000000000000;
       -2713812738298603 / 2000000000000000, -143059953013259 / 20000000000000000,
       -1298294091058081 / 2000000000000000000, 6589319363064767 / 10000000000000000000;
       16738573013374843 / 1000000000000000000, -9565287766623397 / 20000000000000000000,
       112649730959437 / 250000000000000000, -886475455574869 / 1250000000000000000]
  P0 := scaled 3 (Degree8.readTable [
      [131197280266475400000, 88170392090405410000, -117289915812527090000],
      [88170392090405410000, 90010253665041830000, -100918186790123400000],
      [-117289915812527090000, -100918186790123400000, 122826187605111700000]]) mega9Den
  P1 := scaled 3 (Degree8.readTable [
      [13636454491465200000, 30387254606242728000, -33497902773200550000],
      [30387254606242728000, 9826543361090516000, -13191222770337768000],
      [-33497902773200550000, -13191222770337768000, 16311032944483967000]]) mega9Den
  fee :=
    !![0, 0, 0, 0;
       0, 6620430354337277 / 200000000000000000, 12941591059248763 / 5000000000000000000,
       -7792550423195131 / 2500000000000000000;
       0, 12941591059248763 / 5000000000000000000, 531414479098489 / 500000000000000000,
       -5256958006058471 / 5000000000000000000;
       0, -7792550423195131 / 2500000000000000000, -5256958006058471 / 5000000000000000000,
       380607252654671 / 312500000000000000]
  feeTerms :=
    ![-4128865911344717400787826359 / 800000000000000000000000000,
      -432315041466755328760511241 / 2000000000000000000000000000]
  exchange :=
    !![3553396082550381 / 250000000000000000, 1228161316619777 / 1000000000000000000,
       -6192201433592307 / 5000000000000000000;
       10327125079351903 / 1000000000000000000, -2144580982946217 / 1000000000000000000,
       12573284860819303 / 100000000000000000000]
  exchangeLast :=
    ![-1359242874578403 / 50000000000000000,
      5145534071608147 / 1000000000000000000]
  V := chebEval 16 (fun k => finalLowCoeff k)
  polynomial := ⟨16, _, rfl⟩

private def lowRWitness : Table :=
  Degree8.readTable [
    [1000000],
    [-346279, 1000000],
    [-38219, 29231, 1000000],
    [37902, -89575, 28845, 1000000],
    [-71155, 285219, 46658, -44131, 1000000],
    [-35841, 152322, -14666, -5030, -448885, 1000000],
    [-99518, 45450, 12236, -7770, -85158, 78085, 1000000],
    [33496, -29881, -5090, 12434, 49845, -89109, 7111, 1000000],
    [1000000, -521626, -67868, 47321, 77251, 66997, 82037, -36115, 593865]]

private def lowMeanWitness : Table :=
  Degree8.readTable [
    [1000000],
    [-1000000, 891263],
    [-1000000, -81951, 219604],
    [3521, -1000000, 50034, 144778],
    [22088, 39495, 53651, -16896, 1000000],
    [17138, 21851, 1388, 8135, 4417, 1000000],
    [107, 811, 16788, -7061, 108, 57838, 1000000],
    [-621, 335, -6560, 13631, -395, -23024, 34581, 1000000],
    [98567, 71318, 246, -625, 86917, -27109, 5522, -1206, 1000000]]

private def lowBlockWitness : Table :=
  Degree8.readTable [
    [1000000],
    [-443279, 1000000],
    [91, 118509, 1000000],
    [182, 69450, 41222, 1000000],
    [306, 156244, -18322, -11823, 1000000],
    [-1000000, 253929, -27718, -18991, -61946, 18788],
    [-188604, 1000000, -44064, -107524, -166447, -9727, 9306],
    [791208, 1000000, -27053, -116078, -146194, -31603, 12300, 4735],
    [144995, -1000000, 43307, 107905, 165546, 10700, -9369, -452, 1521],
    [1000000, 78805, 14146, -17334, 7861, -23426, 3993, 3108, 347, 2186]]

theorem finalLow_params_valid : finalLow.Valid (59395 / 100000) finalLowScalars := by
  have h := finalLowScalars.cast_checks (59395 / 100000) (by decide +kernel)
  rw [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat] at h
  exact h

theorem finalLow_R_posDef : finalLow.R.PosDef :=
  checkCongruencePD_sound (M := finalLowRInt) (W := lowRWitness) (q := mega9Den)
    (by decide +kernel) (by decide +kernel)

theorem finalLow_R_sub_mean_posDef :
    (finalLow.R - (finalLowCoeff 0 - (1 / 2 : ℝ) • finalLowCoeff 2)).PosDef :=
  check_mean (R := finalLowRInt) (A := finalLowCoeffInt 0) (B := finalLowCoeffInt 2)
    (W := lowMeanWitness) (by decide +kernel)

theorem finalLow_R_sub_semicircle_posDef :
    (finalLow.R - ∫ t in (-2 : ℝ)..2,
      Quartet.semicircleDensity t • finalLow.V (t / 2)).PosDef := by
  rw [show finalLow.V = chebEval 16 (fun k => finalLowCoeff k) from rfl,
    mega9_semicircle_mean (by decide : 2 ≤ 16) finalLowCoeff]
  exact finalLow_R_sub_mean_posDef

theorem finalLow_dissentingBlock_posDef : (mega9DissentingBlock finalLow).PosDef :=
  check_block (X := finalLowXiInt) (T := finalLowRhoInt) (z := finalLowScalars.cross)
    (W := lowBlockWitness) (by decide +kernel)

/-! ## Mid interval, midforce395.json -/

@[expose] def finalMidScalars : Mega9Scalars where
  c := 11879 / 20000
  alpha := 8918652675501923 / 500000000000000000000
  pen := 156298176292539 / 312500000000000000
  a := -9717876636179819 / 1000000000000000
  beta := 1901458051721881 / 25000000000000000
  gamma := 9000317404371 / 78125000000000
  delta := 9924539297118987 / 500000000000000000
  mix := -1 / 5
  cross := Degree8.readTable [
    [-20238296204772473000000, -7754284842397778000000, 944324916205980300000,
     503269013713921400000, 1107969617505460000000]] 0
  fileTheta := -57393847488823 / 20000000000000
  fileWeight := 345093162200641 / 15625000000000000000
  slot3 := -85153638600854587601571420517 / 5000000000000000000000000000
  kernelWeights :=
    [10817716920086053 / 500000000000000000000,
     23805798157405217 / 50000000000000000]

@[expose] def finalMidRInt : Table :=
  Degree8.readTable [
    [312338334093473170000000, 113322995924728660000000, 10094891796681900000000,
     -2526122511530115000000, -13941668735850773000000, -12317948416203190000000,
     31092906401702952000000, -9610456170498107000000, -388503412608653200000000],
    [113322995924728660000000, 151882036758412860000000, 772571175299046000000,
     9835327021359629000000, -35317220479218400000000, -35278614561336700000000,
     4707093935287488000000, -1109622679626267800000, -45304811510065010000000],
    [10094891796681900000000, 772571175299046000000, 146315930816132920000000,
     -4007063068931303000000, -6977620064530389000000, -366565411790420000000,
     -1679479245911600300000, 952242152475112400000, 2547007202493606500000],
    [-2526122511530115000000, 9835327021359629000000, -4007063068931303000000,
     127606139521986540000000, 3156031960855271800000, 229489300399393120000,
     758265123585165900000, -1496513888971669600000, 1014192928888691400000],
    [-13941668735850773000000, -35317220479218400000000, -6977620064530389000000,
     3156031960855271800000, 719387927576576500000000, 329736414625969700000000,
     43347389496610840000000, -8957291441106569000000, -140514982267599300000000],
    [-12317948416203190000000, -35278614561336700000000, -366565411790420000000,
     229489300399393120000, 329736414625969700000000, 609122474998113000000000,
     -12617400396299220000000, 39461775545474270000000, -112273263264449600000000],
    [31092906401702952000000, 4707093935287488000000, -1679479245911600300000,
     758265123585165900000, 43347389496610840000000, -12617400396299220000000,
     531084545914005600000000, -9783349776487949000000, -132208465182048800000000],
    [-9610456170498107000000, -1109622679626267800000, 952242152475112400000,
     -1496513888971669600000, -8957291441106569000000, 39461775545474270000000,
     -9783349776487949000000, 490220759688716150000000, 46149374839637760000000],
    [-388503412608653200000000, -45304811510065010000000, 2547007202493606500000,
     1014192928888691400000, -140514982267599300000000, -112273263264449600000000,
     -132208465182048800000000, 46149374839637760000000, 1420605125314477400000000]]

@[expose] def finalMidXiInt : Table :=
  Degree8.readTable [
    [502383899771746100000, 208026929013281850000, -25333834698445140000, -13501139124725017000,
     -29727048786252316000],
    [208026929013281850000, 109471078486051450000, -13326386766912568000, -7094356848994685600,
     -15627002720832743000],
    [-25333834698445140000, -13326386766912568000, 1730507658144134100, 859211013265873500,
     1903264396449917300],
    [-13501139124725017000, -7094356848994685600, 859211013265873500, 564066976126976500,
     1014020854937373700],
    [-29727048786252316000, -15627002720832743000, 1903264396449917300, 1014020854937373700,
     2336057528555244600]]

@[expose] def finalMidRhoInt : Table :=
  Degree8.readTable [
    [280654293239332050000000, 136277754548352140000000, -2019845331922750000000,
     -6414619269925818000000, -10708778258286077000000],
    [136277754548352140000000, 192412756753395450000000, -11894293620321177000000,
     -808771129368576700000, -17139625230768642000000],
    [-2019845331922750000000, -11894293620321177000000, 95045633987251690000000,
     -3423340458365537800000, -854875902000024100000],
    [-6414619269925818000000, -808771129368576700000, -3423340458365537800000,
     78414967073907150000000, 670543729397595400000],
    [-10708778258286077000000, -17139625230768642000000, -854875902000024100000,
     670543729397595400000, 96602232615037660000000]]

@[expose] def finalMidHInt : Table :=
  Degree8.readTable [
    [-109301472850319212600000, -102496752732531637800000, 90490175315777173620000,
     9410102028209488070000, -50652547472683084500000, -60575030873694757500000,
     71754668677918830000000, 3203749610581719000000, -88827436968896508000000],
    [-102496752732531637800000, 4788433955034900120000, 565402397894645000, 291513226653347647313,
     -60575030873694757500000, -572055640281407550000, -76110648730120020000, 19520211947990802000,
     2920025635373818200000],
    [90490175315777173620000, 565402397894645000, 4393673068028883732000, -120282409222226635600,
     71754668677918830000000, -76110648730120020000, -2154335443685024400, 15085657365292729500,
     11590543552787973000],
    [9410102028209488070000, 291513226653347647313, -120282409222226635600, 3828768848886713682600,
     3203749610581719000000, 19520211947990802000, 15085657365292729500, -25319018274740620500,
     -59085127012465200000],
    [-50652547472683084500000, -60575030873694757500000, 71754668677918830000000,
     3203749610581719000000, 291118712179467744400000, -10151397601649329800000,
     262833414178070322000, 236401448859332830000, -78343915812251778000],
    [-60575030873694757500000, -572055640281407550000, -76110648730120020000, 19520211947990802000,
     -10151397601649329800000, -20208875756072940000, 447016659902740000, 906996968283677848,
     13233312894221643000],
    [71754668677918830000000, -76110648730120020000, -2154335443685024400, 15085657365292729500,
     262833414178070322000, 447016659902740000, -429957621353748000, 157739386712778400,
     1311165507187444200],
    [3203749610581719000000, 19520211947990802000, 15085657365292729500, -25319018274740620500,
     236401448859332830000, 906996968283677848, 157739386712778400, -258829762937820600,
     -1304845107288497700],
    [-88827436968896508000000, 2920025635373818200000, 11590543552787973000, -59085127012465200000,
     -78343915812251778000, 13233312894221643000, 1311165507187444200, -1304845107288497700,
     -16850419126527261600]]

@[expose] def finalMidSeries0 : ℕ → Table
  | 0 => Degree8.readTable [
      [378658711775882230000000, 210317067779868640000000, 161386141245967290000000,
       148604945488244540000000, -10842278636243232000000, -11652894365566744000000,
       30922516743924485000000, -9275340725535770000000, -387797560273777800000000],
      [210317067779868640000000, 311513860792356700000000, 20935132533763090000000,
       270317428002562900000000, -33641191448481900000000, -34434596771067480000000,
       4444180680365731500000, -654328445727281500000, -44592503024932360000000],
      [161386141245967290000000, 20935132533763090000000, 416405476028540600000000,
       12555094315945562000000, -4017407174528802000000, -1347696110250289600000,
       -1707351062353887200000, 919461486717590300000, 3278855239692905500000],
      [148604945488244540000000, 270317428002562900000000, 12555094315945562000000,
       499263912062202000000000, 3459442377729158400000, 57449758987973470000,
       795054817998353400000, -1707059339027723000000, 1170294105813976200000],
      [-10842278636243232000000, -33641191448481900000000, -4017407174528802000000,
       3459442377729158400000, 697005256686874000000000, 318006661098941160000000,
       45101997267612780000000, -8855982303507563000000, -140234730060692400000000],
      [-11652894365566744000000, -34434596771067480000000, -1347696110250289600000,
       57449758987973470000, 318006661098941160000000, 609845975607452900000000,
       -12675202214275738000000, 39454389961846990000000, -112566759930072620000000],
      [30922516743924485000000, 4444180680365731500000, -1707351062353887200000,
       795054817998353400000, 45101997267612780000000, -12675202214275738000000,
       531120754911551800000000, -9800561309554992000000, -132280057289196200000000],
      [-9275340725535770000000, -654328445727281500000, 919461486717590300000,
       -1707059339027723000000, -8855982303507563000000, 39454389961846990000000,
       -9800561309554992000000, 490244141272558830000000, 46205248287829280000000],
      [-387797560273777800000000, -44592503024932360000000, 3278855239692905500000,
       1170294105813976200000, -140234730060692400000000, -112566759930072620000000,
       -132280057289196200000000, 46205248287829280000000, 1421221240670956000000000]]
  | 1 => Degree8.readTable [
      [387955480300217300000000, 337961870982905200000000, 342667705527233000000000,
       273860442409072370000000, -11714147362709603000000, 1751492199964782000000,
       -107005401732556640000, 617148715353056200000, 351078897679925350000],
      [337961870982905200000000, 56345722786822094000000, 577053846348306400000000,
       26496844080275982000000, 607933445275611300000, -244152830284640200000,
       249215473628021140000, 145127064350519860000, 701392825224552000000],
      [342667705527233000000000, 577053846348306400000000, 1125672675485621300000,
       693839940866997900000000, -1108077286493872700000, 2113078709769699000000,
       -641171767424296500000, 1572799468881137600000, 1946908192785766500000],
      [273860442409072370000000, 26496844080275982000000, 693839940866997900000000,
       -9061241137901422000000, 9106515261699243000000, -2285590382399919000000,
       332267261537811300000, 147521342797199200000, 2637478692783632000000],
      [-11714147362709603000000, 607933445275611300000, -1108077286493872700000,
       9106515261699243000000, 134159810460682230000000, -28048121531090937000000,
       -2151586636803039600000, 2345528800648922500000, 31971083547987020000000],
      [1751492199964782000000, -244152830284640200000, 2113078709769699000000,
       -2285590382399919000000, -28048121531090937000000, 2043844438057193000000,
       -61888024189584870000, -101311666994632360000, -1242612038335583300000],
      [-107005401732556640000, 249215473628021140000, -641171767424296500000,
       332267261537811300000, -2151586636803039600000, -61888024189584870000,
       -45473234763595280000, 18089461169041898000, 273055183973399630000],
      [617148715353056200000, 145127064350519860000, 1572799468881137600000, 147521342797199200000,
       2345528800648922500000, -101311666994632360000, 18089461169041898000, 1365162889721223800,
       -10530302711351712000],
      [351078897679925350000, 701392825224552000000, 1946908192785766500000,
       2637478692783632000000, 31971083547987020000000, -1242612038335583300000,
       273055183973399630000, -10530302711351712000, -414213431535324050000]]
  | 2 => Degree8.readTable [
      [132642446274096500000000, 193990254918431220000000, 302588747457151200000000,
       302274753609625400000000, 6198541395295964000000, 1329916640323317200000,
       -340783495620225000000, 670095360726337600000, 1411404034736127000000],
      [193990254918431220000000, 319270361786990900000000, 40336321703163196000000,
       521005492622519900000000, 3351878083129323300000, 1687469404912585500000,
       -525673900611546300000, 910069366919928800000, 1423933631131986600000],
      [302588747457151200000000, 40336321703163196000000, 540223937404531700000000,
       33190931454673980000000, 5918564254630650000000, -1963212278172763700000,
       -55988616161067725000, -66179304600080650000, 1462498277801773100000],
      [302274753609625400000000, 521005492622519900000000, 33190931454673980000000,
       743622374963775000000000, 606833958440098200000, -348036520279930170000,
       75004281043510000000, -425070004844675600000, 307956418667411000000],
      [6198541395295964000000, 3351878083129323300000, 5918564254630650000000,
       606833958440098200000, -44764499551118914000000, -23459504033183520000000,
       3509249867659036000000, 202603248401396820000, 560458537884524900000],
      [1329916640323317200000, 1687469404912585500000, -1963212278172763700000,
       -348036520279930170000, -23459504033183520000000, 1447784531704876000000,
       -115667960605109900000, -14700090912239496000, -586911067542589200000],
      [-340783495620225000000, -525673900611546300000, -55988616161067725000, 75004281043510000000,
       3509249867659036000000, -115667960605109900000, 73148590499871600000, -34474562401641510000,
       -143205278022123370000],
      [670095360726337600000, 910069366919928800000, -66179304600080650000, -425070004844675600000,
       202603248401396820000, -14700090912239496000, -34474562401641510000, 47505322857611285000,
       111801775922925790000],
      [1411404034736127000000, 1423933631131986600000, 1462498277801773100000,
       307956418667411000000, 560458537884524900000, -586911067542589200000,
       -143205278022123370000, 111801775922925790000, 1233155772117951500000]]
  | 3 => Degree8.readTable [
      [10573969754887976000000, 31433167877140310000000, 157616565838717400000000,
       264294409974869640000000, 3191147399639218000000, -130130390164446350000,
       -181744953168649080000, 625263799227447600000, 1823305830268181100000],
      [31433167877140310000000, 36119823266795250000000, 270945438039767100000000,
       35314265613015865000000, 4757960451047741000000, -1361531307783155000000,
       137953408196160450000, 140347862150380440000, 1593004758083523000000],
      [157616565838717400000000, 270945438039767100000000, 16871606649187024000000,
       445538082479988830000000, 715721752592086600000, 1150767346194777500000,
       -461775278228239100000, 1032668169329169900000, 1750730011772021500000],
      [264294409974869640000000, 35314265613015865000000, 445538082479988830000000,
       6570216927656020000000, 5695143544113592000000, -1493266502296401800000,
       248987539196664800000, 105144800381977350000, 1614410434399988000000],
      [3191147399639218000000, 4757960451047741000000, 715721752592086600000,
       5695143544113592000000, 1423116336334709300000, 1777009683033623100000,
       -127264429466193540000, -51293775328016584000, -713051569460695700000],
      [-130130390164446350000, -1361531307783155000000, 1150767346194777500000,
       -1493266502296401800000, 1777009683033623100000, 995495867970382500000,
       -14140948111009755000, -55153937822934640000, -685902923469227800000],
      [-181744953168649080000, 137953408196160450000, -461775278228239100000,
       248987539196664800000, -127264429466193540000, -14140948111009755000, -22851845592671730000,
       7838778324640781000, 125023938117150430000],
      [625263799227447600000, 140347862150380440000, 1032668169329169900000, 105144800381977350000,
       -51293775328016584000, -55153937822934640000, 7838778324640781000, 1770761237761189500,
       3723832802288896700],
      [1823305830268181100000, 1593004758083523000000, 1750730011772021500000,
       1614410434399988000000, -713051569460695700000, -685902923469227800000,
       125023938117150430000, 3723832802288896700, -102383464096689460000]]
  | _ => fun _ _ => 0

@[expose] def finalMidSeries4 : ℕ → Table
  | 0 => Degree8.readTable [
      [917153487276952600000, 8156775248993062000000, 8933495139124963000000,
       148814221746386400000000, 2128460750165520000000, -587015632020687400000,
       -80539788342627470000, 262688263273521700000, 1106816532785892300000],
      [8156775248993062000000, 11130779007725064000000, 28477351169103390000000,
       251728450985679300000000, 457729229888342100000, 266013819589788130000,
       -197116037066250500000, 357904615881596700000, 828956209379469700000],
      [8933495139124963000000, 28477351169103390000000, 253159766647364700000000,
       42038693780492900000000, 2805401585045912700000, -1457487118651688200000,
       -63482942461968670000, -55579910181929380000, 640919233470112200000],
      [148814221746386400000000, 251728450985679300000000, 42038693780492900000000,
       496095866785081550000000, 925995360755360000000, -411987192781393000000,
       116729203819482250000, -509925892332127000000, 105314989975056210000],
      [2128460750165520000000, 457729229888342100000, 2805401585045912700000,
       925995360755360000000, 4254425156112738000000, 1212036853935566200000,
       -224778901523936990000, 2870024501727048500, 312843249824162270000],
      [-587015632020687400000, 266013819589788130000, -1457487118651688200000,
       -411987192781393000000, 1212036853935566200000, 384654858626568240000,
       -98897259209914060000, 34279248515072604000, 147795389637351800000],
      [-80539788342627470000, -197116037066250500000, -63482942461968670000, 116729203819482250000,
       -224778901523936990000, -98897259209914060000, 42960912131274630000, -21935957364916997000,
       -30793786187877870000],
      [262688263273521700000, 357904615881596700000, -55579910181929380000, -509925892332127000000,
       2870024501727048500, 34279248515072604000, -21935957364916997000, 32592710141448050000,
       25013755675535650000],
      [1106816532785892300000, 828956209379469700000, 640919233470112200000, 105314989975056210000,
       312843249824162270000, 147795389637351800000, -30793786187877870000, 25013755675535650000,
       100073483839176920000]]
  | 1 => Degree8.readTable [
      [1843694899820758800000, 6173773586174207000000, -4287796418324385000000,
       9084777849920329000000, 1236462588657195700000, -283694023248160200000,
       -4661290416096219000, 14205583402807474000, 463588054447299100000],
      [6173773586174207000000, 17008385446843435000000, -9931680859144148000000,
       27403428864942837000000, 1775907504662236700000, -555061938051998700000,
       50099776145285760000, 40999365740864194000, 459600997877612200000],
      [-4287796418324385000000, -9931680859144148000000, 14509344151809784000000,
       202045803656130040000000, 801645829513104400000, 472344101763154400000,
       -222602100024683350000, 462051249843834700000, 996675654166896700000],
      [9084777849920329000000, 27403428864942837000000, 202045803656130040000000,
       21622340308066777000000, 3467783150700093400000, -929194108203632200000,
       141761808843835940000, 73318882210551310000, 963021072220413800000],
      [1236462588657195700000, 1775907504662236700000, 801645829513104400000,
       3467783150700093400000, -4207643620262880000, -215651364727481200000, 15662769910012860000,
       12772614805389960000, 90180035802208250000],
      [-283694023248160200000, -555061938051998700000, 472344101763154400000,
       -929194108203632200000, -215651364727481200000, -147141555591030800000,
       21156262926261226000, 298257974585324000, 5666950155530970000],
      [-4661290416096219000, 50099776145285760000, -222602100024683350000, 141761808843835940000,
       15662769910012860000, 21156262926261226000, -1862770205580441000, -1099730486278419600,
       -5691339722529126000],
      [14205583402807474000, 40999365740864194000, 462051249843834700000, 73318882210551310000,
       12772614805389960000, 298257974585324000, -1099730486278419600, 1154473019837222200,
       4795247077703370000],
      [463588054447299100000, 459600997877612200000, 996675654166896700000, 963021072220413800000,
       90180035802208250000, 5666950155530970000, -5691339722529126000, 4795247077703370000,
       20171852834970156000]]
  | 2 => Degree8.readTable [
      [378177280358560200000, -496430464359943700000, 7598041013580423000000,
       -405896037922992860000, -185864145068617000000, 7564570834273941000, -18510528935679940000,
       -32285673187062925000, -119310510196287340000],
      [-496430464359943700000, 355182075179760040000, 17742136808796407000000,
       2354110139459389800000, 551744463539479600000, -211615324857407430000, 9660821338603487000,
       -140784580589851370000, 116370010876791410000],
      [7598041013580423000000, 17742136808796407000000, -8985601794021122000000,
       35283782164948500000000, 647551605520616300000, -740470746397470600000,
       -115236677749821020000, -87467670540021490000, -949659955053968100],
      [-405896037922992860000, 2354110139459389800000, 35283782164948500000000,
       256874231789112200000000, 765672068940750100000, -622395320903864000000,
       192058892250410950000, -635191722021799200000, -223015497167306640000],
      [-185864145068617000000, 551744463539479600000, 647551605520616300000, 765672068940750100000,
       -103166552678951640000, -75830602457101860000, 29359964247281218000, -6294097331401163500,
       -2309468518943267800],
      [7564570834273941000, -211615324857407430000, -740470746397470600000, -622395320903864000000,
       -75830602457101860000, 21679786273676220000, -14007551719857154000, 20738445696924980000,
       14640767446745985000],
      [-18510528935679940000, 9660821338603487000, -115236677749821020000, 192058892250410950000,
       29359964247281218000, -14007551719857154000, 19899237706660806000, -15743440521309255000,
       -6204848623563075500],
      [-32285673187062925000, -140784580589851370000, -87467670540021490000,
       -635191722021799200000, -6294097331401163500, 20738445696924980000, -15743440521309255000,
       23873779008949880000, 17777267265898136000],
      [-119310510196287340000, 116370010876791410000, -949659955053968100, -223015497167306640000,
       -2309468518943267800, 14640767446745985000, -6204848623563075500, 17777267265898136000,
       63126759161100760000]]
  | 3 => Degree8.readTable [
      [213742536121424550000, 224261625007871620000, -952311561611026600000,
       4577979230707937000000, -45279840952747676000, 30989800279052036000, 549635037517563600,
       11352388775031495000, -48829855197370590000],
      [224261625007871620000, -1335740378453318600000, -1099957408693825500000,
       12557595430457553000000, -425609891629988240000, 137503732842458000000,
       -4860239751256981000, 28411819058698560000, -166638844029424800000],
      [-952311561611026600000, -1099957408693825500000, 13012630379850528000000,
       -22368571426930328000000, 495142115053277600000, -49637716266642493000,
       -7185762165380334000, -34462934517824780000, 211821402413819880000],
      [4577979230707937000000, 12557595430457553000000, -22368571426930328000000,
       21716348457474978000000, 1335133544973380500000, -407481458243223870000,
       51109933605350320000, 15112219573659533000, 306754675773909930000],
      [-45279840952747676000, -425609891629988240000, 495142115053277600000,
       1335133544973380500000, 29800602617883013000, 14708899305493198000, -2229789396800736000,
       1212143434670915500, 2432693295515349600],
      [30989800279052036000, 137503732842458000000, -49637716266642493000, -407481458243223870000,
       14708899305493198000, 7570973764767086000, -1440832101146722000, -385414712253159250,
       -442815616135772100],
      [549635037517563600, -4860239751256981000, -7185762165380334000, 51109933605350320000,
       -2229789396800736000, -1440832101146722000, 818907707652365400, -609068907741975400,
       -1694029881434305800],
      [11352388775031495000, 28411819058698560000, -34462934517824780000, 15112219573659533000,
       1212143434670915500, -385414712253159250, -609068907741975400, 623504172547386700,
       1909357451246955000],
      [-48829855197370590000, -166638844029424800000, 211821402413819880000, 306754675773909930000,
       2432693295515349600, -442815616135772100, -1694029881434305800, 1909357451246955000,
       4602273347967109000]]
  | _ => fun _ _ => 0

@[expose] def finalMidSeries8 : ℕ → Table
  | 0 => Degree8.readTable [
      [253224869082825300000, 851869095461951300000, 1436191332623525200000,
       1489801431728952300000, 63778612211441970000, -59235797150627745000, -7407097864906962000,
       -22307330062435318000, -28998519427082546000],
      [851869095461951300000, 2918648026605287700000, 79917948879394040000, 6729804749761604000000,
       203009623021384140000, -170647707418168200000, 28109059442485064000, -90849731623408070000,
       -81940519024245980000],
      [1436191332623525200000, 79917948879394040000, 11722826725398117000000,
       22472301089050530000000, -1069954678247303000000, -11450154019616950000,
       -120903377667075160000, -47962059018024170000, -430673719809306700000],
      [1489801431728952300000, 6729804749761604000000, 22472301089050530000000,
       36244951924371160000000, 504757197647878300000, -753871987319585100000,
       260415120141747400000, -752091766197428000000, -586093487713541200000],
      [63778612211441970000, 203009623021384140000, -1069954678247303000000, 504757197647878300000,
       67176241004803540000, 1899914127196624000, 10354043102046656000, -4790182434610932000,
       3361686087769059700],
      [-59235797150627745000, -170647707418168200000, -11450154019616950000,
       -753871987319585100000, 1899914127196624000, 23386755738360956000, -12111249485273398000,
       14267533057450129000, 16219301055943943000],
      [-7407097864906962000, 28109059442485064000, -120903377667075160000, 260415120141747400000,
       10354043102046656000, -12111249485273398000, 14480204495735106000, -10816896709649298000,
       -4863418721445693000],
      [-22307330062435318000, -90849731623408070000, -47962059018024170000, -752091766197428000000,
       -4790182434610932000, 14267533057450129000, -10816896709649298000, 15998308374338870000,
       11178357950926173000],
      [-28998519427082546000, -81940519024245980000, -430673719809306700000,
       -586093487713541200000, 3361686087769059700, 16219301055943943000, -4863418721445693000,
       11178357950926173000, 40929602546797770000]]
  | 1 => Degree8.readTable [
      [-73074240043810440000, -275168278176661240000, 446021790089492600000,
       -175548950350208960000, -8957458848758347000, 16967085472461644000, -1322028825578864000,
       985130999051318000, -10380108015047600000],
      [-275168278176661240000, -477660443875765550000, 1691437681120684700000,
       -1955732392806998300000, 62059570288524440000, 7390844059962752000, 266916326832344940,
       -6797266848225290000, 20470944883179775000],
      [446021790089492600000, 1691437681120684700000, -3069479530662054600000,
       364983972555140740000, 236424857790379100000, -25159082368268192000, 6676964532895389000,
       5485460084287531000, 12946532586392835000],
      [-175548950350208960000, -1955732392806998300000, 364983972555140740000,
       9100265434698628000000, -397529543780517940000, 146526059694108120000, 4340082947236394400,
       11917992586512928000, -167643087051633240000],
      [-8957458848758347000, 62059570288524440000, 236424857790379100000, -397529543780517940000,
       3120658784378148600, -4531924100381003000, 1033600106420773300, -1767842702839796000,
       -630607034209526700],
      [16967085472461644000, 7390844059962752000, -25159082368268192000, 146526059694108120000,
       -4531924100381003000, 872567708453465000, -492457296851618700, 720559322468641900,
       137987875622428800],
      [-1322028825578864000, 266916326832344940, 6676964532895389000, 4340082947236394400,
       1033600106420773300, -492457296851618700, 454245149569727900, -455603519297973150,
       -904340731125037600],
      [985130999051318000, -6797266848225290000, 5485460084287531000, 11917992586512928000,
       -1767842702839796000, 720559322468641900, -455603519297973150, 418245714479461100,
       395556857671637530],
      [-10380108015047600000, 20470944883179775000, 12946532586392835000, -167643087051633240000,
       -630607034209526700, 137987875622428800, -904340731125037600, 395556857671637530,
       914353200169127600]]
  | 2 => Degree8.readTable [
      [206440036712777500000, 320868996241557700000, 696053659890132000000, 1774217937242640700000,
       -55046038175928490000, -6633407865680995000, -5445685991796705500, -11462731991060979000,
       -62026802672581920000],
      [320868996241557700000, 432404505452648000000, 1113891020925890200000,
       6050292690431997000000, -124712996370082500000, -19409829864779373000, 9806298453653376000,
       -47573675619626370000, -146477275366034960000],
      [696053659890132000000, 1113891020925890200000, 8866443796340355000000,
       4614954559370978000000, -249614172378278050000, -123554862411617630000,
       -70547554996136650000, -56214924742764020000, -105937773611519200000],
      [1774217937242640700000, 6050292690431997000000, 4614954559370978000000,
       35432617961357290000000, 204230659099421130000, -468495662088154460000,
       171991358946006380000, -447527989373480960000, -471160638510879700000],
      [-55046038175928490000, -124712996370082500000, -249614172378278050000,
       204230659099421130000, 22412076117605127000, 2728985887098503000, 6879504614945755400,
       -3117812503700882200, -2104765759270475600],
      [-6633407865680995000, -19409829864779373000, -123554862411617630000, -468495662088154460000,
       2728985887098503000, 13011444601236362000, -7341278579483069000, 8865201459101248000,
       10702597276983238000],
      [-5445685991796705500, 9806298453653376000, -70547554996136650000, 171991358946006380000,
       6879504614945755400, -7341278579483069000, 9047482283186435000, -6761896224079910000,
       -2916016415854163000],
      [-11462731991060979000, -47573675619626370000, -56214924742764020000, -447527989373480960000,
       -3117812503700882200, 8865201459101248000, -6761896224079910000, 10090066292443884000,
       6850309414091984000],
      [-62026802672581920000, -146477275366034960000, -105937773611519200000,
       -471160638510879700000, -2104765759270475600, 10702597276983238000, -2916016415854163000,
       6850309414091984000, 24323139405302457000]]
  | 3 => Degree8.readTable [
      [1440319136549840600, 35242553011071220000, 10507819438052238000, -255520786746336770000,
       27262690264958667000, 12561934186939350000, 75678376548769710, -157808814580452140,
       -14568287149694759000],
      [35242553011071220000, 385008325156978300000, -444545722655746200000, -279255879164591500000,
       81197132109701900000, -20950145929541083000, 5442185614581925000, -6274775979687486500,
       25800389432922674000],
      [10507819438052238000, -444545722655746200000, -229305738258198650000,
       1402179341466770400000, -102238754286791700000, 59686992293371380000, -3299592337764856500,
       10012589378070054000, -66466297691468820000],
      [-255520786746336770000, -279255879164591500000, 1402179341466770400000,
       -2542406981569676300000, 103417060631813000000, -3659031166140338300, 5198083513787602000,
       -11564638772325742000, 26020628287648628000],
      [27262690264958667000, 81197132109701900000, -102238754286791700000, 103417060631813000000,
       1200053151748847200, -1372924630940319400, 355848480075777730, -318357616380259540,
       -915629203438797500],
      [12561934186939350000, -20950145929541083000, 59686992293371380000, -3659031166140338300,
       -1372924630940319400, 803693969064977800, -311557518386763500, 221837189123049610,
       284262505607262000],
      [75678376548769710, 5442185614581925000, -3299592337764856500, 5198083513787602000,
       355848480075777730, -311557518386763500, 234849647237437660, -215162676357109830,
       -508522460794995100],
      [-157808814580452140, -6274775979687486500, 10012589378070054000, -11564638772325742000,
       -318357616380259540, 221837189123049610, -215162676357109830, 158895411123731060,
       398768047149658900],
      [-14568287149694759000, 25800389432922674000, -66466297691468820000, 26020628287648628000,
       -915629203438797500, 284262505607262000, -508522460794995100, 398768047149658900,
       348914479647665970]]
  | _ => fun _ _ => 0

@[expose] def finalMidSeries12 : ℕ → Table
  | 0 => Degree8.readTable [
      [52654526413480440000, 93557205959680380000, 570703524985090700000, 732155111859054600000,
       -17532521793276260000, -9816753428912135000, -3325019004389115300, -6632978104750006000,
       -20413307007086236000],
      [93557205959680380000, 124597169367843910000, 1172324656901153000000, 2049501469780360500000,
       -43908935758446150000, -11572188658557920000, 2019362468185914000, -24145465588727694000,
       -70633172107200800000],
      [570703524985090700000, 1172324656901153000000, 3257923831340846700000,
       3703814181706171000000, -111674636829081710000, -83033857660708760000,
       -32887772036305990000, -30077100300252350000, -52760672233129520000],
      [732155111859054600000, 2049501469780360500000, 3703814181706171000000,
       19528657222941833000000, -76303811479252230000, -184399281094497880000,
       85783679622072410000, -231609225153993020000, -310041264982730140000],
      [-17532521793276260000, -43908935758446150000, -111674636829081710000, -76303811479252230000,
       17492663728451775000, -186914997447164430, 3770539698574090500, -2074293880258233000,
       422018397195872740],
      [-9816753428912135000, -11572188658557920000, -83033857660708760000, -184399281094497880000,
       -186914997447164430, 7315185492046836000, -3846092754903888000, 4764752164248451000,
       5067430531096959000],
      [-3325019004389115300, 2019362468185914000, -32887772036305990000, 85783679622072410000,
       3770539698574090500, -3846092754903888000, 4702742322261151000, -3520843677036844400,
       -1438942042451183300],
      [-6632978104750006000, -24145465588727694000, -30077100300252350000, -231609225153993020000,
       -2074293880258233000, 4764752164248451000, -3520843677036844400, 5287268733643848000,
       3442294838299561400],
      [-20413307007086236000, -70633172107200800000, -52760672233129520000, -310041264982730140000,
       422018397195872740, 5067430531096959000, -1438942042451183300, 3442294838299561400,
       13040373585336571000]]
  | 1 => Degree8.readTable [
      [-6029267629667729000, 2923856375634820000, -53943523245012610000, 45231148568198320000,
       485532455373370800, -7453480263862154000, -764698990761854900, 1093441453063728500,
       9250998955012461000],
      [2923856375634820000, 84095615156420260000, -224270185507382500000, 294493335837985200000,
       18224263587122337000, -9075021993425209000, 2715735970174255000, -2782346809449559700,
       12252003643939467000],
      [-53943523245012610000, -224270185507382500000, 362301291338669970000,
       -308312156414826600000, -7940524329311492000, 28137791061947445000, -1856042911036396400,
       2151113205220838400, -27639982116484510000],
      [45231148568198320000, 294493335837985200000, -308312156414826600000, -375689103121257150000,
       52837800068208570000, -10370167397678629000, 3731482449311115600, -3965862834392196000,
       6722217038692609500],
      [485532455373370800, 18224263587122337000, -7940524329311492000, 52837800068208570000,
       -2378166247887202200, 289227699129093500, 41220435073061720, -17286687679577353,
       -998427735455134500],
      [-7453480263862154000, -9075021993425209000, 28137791061947445000, -10370167397678629000,
       289227699129093500, 65674172157552350, -80106821946965340, 53845161241851780,
       280924581991133600],
      [-764698990761854900, 2715735970174255000, -1856042911036396400, 3731482449311115600,
       41220435073061720, -80106821946965340, 67761318957935900, -60194359291722420,
       -181314225708640730],
      [1093441453063728500, -2782346809449559700, 2151113205220838400, -3965862834392196000,
       -17286687679577353, 53845161241851780, -60194359291722420, 48155562873447760,
       130299330092877200],
      [9250998955012461000, 12252003643939467000, -27639982116484510000, 6722217038692609500,
       -998427735455134500, 280924581991133600, -181314225708640730, 130299330092877200,
       -75197675771135720]]
  | 2 => Degree8.readTable [
      [25533106748587025000, 45840299627556376000, 182217289151356840000, 214584633048161750000,
       -10851332003027787000, -8904592346171880000, -1671777630592672700, -1660474775870700800,
       -2506998068401072000],
      [45840299627556376000, 105105635404025950000, 327171726381221730000, 682530540208373900000,
       -13863466980745147000, -14765652969942046000, 339002367396601800, -7928685461576154000,
       -13221288241962075000],
      [182217289151356840000, 327171726381221730000, 1141044011251934200000,
       1677821654726083000000, -52978864497048424000, -29218758378129160000, -11079904358661544000,
       -10963425241355810000, -16504600676304727000],
      [214584633048161750000, 682530540208373900000, 1677821654726083000000,
       6198942754101340000000, -1099569826440421400, -59509387173302180000, 29735697251484633000,
       -83104736416464660000, -113183772532799410000],
      [-10851332003027787000, -13863466980745147000, -52978864497048424000, -1099569826440421400,
       6171523587651700000, -158344158845521600, 1337245970397163800, -669888709669737800,
       1865564720372769],
      [-8904592346171880000, -14765652969942046000, -29218758378129160000, -59509387173302180000,
       -158344158845521600, 2628031218773044700, -1334251873789527100, 1669572851885834200,
       1776532088245456200],
      [-1671777630592672700, 339002367396601800, -11079904358661544000, 29735697251484633000,
       1337245970397163800, -1334251873789527100, 1613533607751646200, -1209592186028806000,
       -484327130890281200],
      [-1660474775870700800, -7928685461576154000, -10963425241355810000, -83104736416464660000,
       -669888709669737800, 1669572851885834200, -1209592186028806000, 1836284755966721600,
       1208231050398727300],
      [-2506998068401072000, -13221288241962075000, -16504600676304727000, -113183772532799410000,
       1865564720372769, 1776532088245456200, -484327130890281200, 1208231050398727300,
       4377716188605490000]]
  | _ => fun _ _ => 0

@[expose] def finalMidCoeffInt (k : ℕ) : Table :=
  if k < 4 then finalMidSeries0 k else
  if k < 8 then finalMidSeries4 (k - 4) else
  if k < 12 then finalMidSeries8 (k - 8) else
  finalMidSeries12 (k - 12)

@[expose] def finalMidCoeff (k : ℕ) : Square 9 := scaled 9 (finalMidCoeffInt k) mega9Den

@[expose] def finalMid : Mega9OuterParams where
  c := finalMidScalars.c
  theta := finalMidScalars.theta
  alpha := finalMidScalars.alpha
  pen := finalMidScalars.pen
  a := finalMidScalars.a
  beta := finalMidScalars.beta
  gamma := finalMidScalars.gamma
  zeta := mega9Entry finalMidScalars.cross 0
  delta := finalMidScalars.delta
  mix := finalMidScalars.mix
  second := mega9Entry finalMidScalars.cross 4
  wExt := finalMidScalars.wExt
  pKernelSum := 270965728715167132223 / 100000000000000000000000
  Wh := 5247454526144023 / 100000000000000000000000
  a0 :=
    6081304614170748206492517471181930836953120961969120069 /
      39762768322796320000000000000000000000000000000000000000
  b1 := midTarget
  cap := 95367116993558137100272182941603 / 400000000000000000000000000000000
  extraZ := ![mega9Entry finalMidScalars.cross 1, mega9Entry finalMidScalars.cross 2,
    mega9Entry finalMidScalars.cross 3]
  x :=
    ![1700039109384357 / 5000000000000000,
      -530439539734523 / 62500000000000000,
      -4031872051369131 / 500000000000000000]
  lam4 :=
    ![6262203402336593 / 100000000000000000,
      7157212284527213 / 500000000000000000,
      -1472337595361561 / 10000000000000000000,
      -8603352383276073 / 10000000000000000000]
  R := scaled 9 finalMidRInt mega9Den
  H := scaled 9 finalMidHInt 30000000000000000000000
  xi := scaled 5 finalMidXiInt mega9Den
  rho := scaled 5 finalMidRhoInt mega9Den
  L :=
    !![2638356971379807 / 1000000000000000, -5972701047622541 / 50000000000000000, 435744498804229
       / 156250000000000000, 35331693939329323 / 10000000000000000000;
       -7119477032780803 / 5000000000000000, -2845529314998817 / 500000000000000000,
       -7179407633922447 / 10000000000000000000, 8403858868921069 / 10000000000000000000;
       -6605445022683319 / 100000000000000000, -8247250763064899 / 50000000000000000000,
       1025740021902231 / 2000000000000000000, -7669863390700599 / 10000000000000000000]
  P0 := scaled 3 (Degree8.readTable [
      [96861347035923460000, 70523467629487950000, -87464844921782200000],
      [70523467629487950000, 67013607458547470000, -71675511936489140000],
      [-87464844921782200000, -71675511936489140000, 84042325602137640000]]) mega9Den
  P1 := scaled 3 (Degree8.readTable [
      [40367327398979730000, 26239018581354317000, -32450712951537750000],
      [26239018581354317000, 5293975366078234000, -9343091949125440000],
      [-32450712951537750000, -9343091949125440000, 13531675218433880000]]) mega9Den
  fee :=
    !![0, 0, 0, 0;
       0, 3172725760528739 / 100000000000000000, 28794962079212827 / 10000000000000000000,
       -3155272467100731 / 1000000000000000000;
       0, 28794962079212827 / 10000000000000000000, 12839994962704963 / 10000000000000000000,
       -6428721186194429 / 5000000000000000000;
       0, -3155272467100731 / 1000000000000000000, -6428721186194429 / 5000000000000000000,
       277449424167991 / 200000000000000000]
  feeTerms :=
    ![-5854090305474103981031602149 / 1000000000000000000000000000,
      -1771257759863380022899492959 / 4000000000000000000000000000]
  exchange :=
    !![7040597027307631 / 500000000000000000, 1424550911135427 / 1000000000000000000,
       -12830227150305371 / 10000000000000000000;
       10922510828705047 / 1000000000000000000, -1102957734913609 / 500000000000000000,
       4660701931836979 / 50000000000000000000]
  exchangeLast :=
    ![-8879701587876149 / 500000000000000000,
      26481817095409367 / 10000000000000000000]
  V := chebEval 14 (fun k => finalMidCoeff k)
  polynomial := ⟨14, _, rfl⟩

private def midRWitness : Table :=
  Degree8.readTable [
    [1000000],
    [-362821, 1000000],
    [-41787, 26092, 1000000],
    [42262, -96416, 24980, 1000000],
    [-58512, 278907, 48997, -45849, 1000000],
    [-36313, 154691, -17448, -3818, -451619, 1000000],
    [-121504, 55345, 15064, -9981, -92498, 71547, 1000000],
    [41142, -33988, -6319, 13729, 54545, -95259, 9559, 1000000],
    [1000000, -522024, -70753, 49345, 80935, 71650, 102782, -45065, 653688]]

private def midMeanWitness : Table :=
  Degree8.readTable [
    [1000000],
    [-1000000, 800920],
    [-1000000, -313773, 376623],
    [27968, -1000000, 10749, 158251],
    [22952, 41381, 55667, -18641, 1000000],
    [18890, 24361, -621, 8977, 5463, 1000000],
    [-121, 140, 18437, -7822, -120, 65056, 1000000],
    [-490, 1030, -7515, 13975, -374, -25487, 38265, 1000000],
    [109112, 78685, -3475, -926, 94372, -30060, 6466, -1603, 1000000]]

private def midBlockWitness : Table :=
  Degree8.readTable [
    [1000000],
    [-414080, 1000000],
    [92, 121560, 1000000],
    [189, 69416, 40816, 1000000],
    [288, 140276, -9014, -12799, 1000000],
    [-1000000, 500978, -26765, -50356, -102279, 19457],
    [-177903, 1000000, -52046, -104468, -148496, -9829, 9431],
    [1000000, 674141, -34237, -72861, -65821, -36603, 12825, 5402],
    [130111, -1000000, 52010, 104572, 147033, 11108, -9639, -484, 1523],
    [1000000, 118336, -5385, -14582, 13686, -28493, 7163, 3623, 22, 2159]]

theorem finalMid_params_valid : finalMid.Valid (59395 / 100000) finalMidScalars := by
  have h := finalMidScalars.cast_checks (59395 / 100000) (by decide +kernel)
  rw [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat] at h
  exact h

theorem finalMid_R_posDef : finalMid.R.PosDef :=
  checkCongruencePD_sound (M := finalMidRInt) (W := midRWitness) (q := mega9Den)
    (by decide +kernel) (by decide +kernel)

theorem finalMid_R_sub_mean_posDef :
    (finalMid.R - (finalMidCoeff 0 - (1 / 2 : ℝ) • finalMidCoeff 2)).PosDef :=
  check_mean (R := finalMidRInt) (A := finalMidCoeffInt 0) (B := finalMidCoeffInt 2)
    (W := midMeanWitness) (by decide +kernel)

theorem finalMid_R_sub_semicircle_posDef :
    (finalMid.R - ∫ t in (-2 : ℝ)..2,
      Quartet.semicircleDensity t • finalMid.V (t / 2)).PosDef := by
  rw [show finalMid.V = chebEval 14 (fun k => finalMidCoeff k) from rfl,
    mega9_semicircle_mean (by decide : 2 ≤ 14) finalMidCoeff]
  exact finalMid_R_sub_mean_posDef

theorem finalMid_dissentingBlock_posDef : (mega9DissentingBlock finalMid).PosDef :=
  check_block (X := finalMidXiInt) (T := finalMidRhoInt) (z := finalMidScalars.cross)
    (W := midBlockWitness) (by decide +kernel)

/-! ## High interval, high38.json -/

@[expose] def finalHighScalars : Mega9Scalars where
  c := 2969 / 5000
  alpha := 5330204898415309 / 1000000000000000000
  pen := 10524363686447791 / 50000000000000000000
  a := -35356388598049073 / 10000000000000000
  beta := 516693616741659 / 6250000000000000
  gamma := 13045407817121 / 160000000000000
  delta := 4283236318975001 / 250000000000000000
  mix := -1 / 5
  cross := Degree8.readTable [
    [-23591867589600753000000, -8073250217239179000000, 634347791884997500000,
     662992029997548700000, -1099683815780074500000]] 0
  fileTheta := -811459978391121 / 2500000000000000
  fileWeight := 8289816298495473 / 1000000000000000000
  slot3 := -223284126822560797603153139 / 125000000000000000000000000
  kernelWeights :=
    [323903918621807 / 50000000000000000000,
     3297342769610159 / 10000000000000000]

@[expose] def finalHighRInt : Table :=
  Degree8.readTable [
    [244070375676473660000000, 109045676964974400000000, 4961231409760315000000,
     -5667641164951326000000, -50521347762491600000000, -42121283084474800000000,
     -858805759312506500000, 3075680761566963000000, -102412516890627340000000],
    [109045676964974400000000, 150268089261913350000000, -848926571636432200000,
     3057351504940217500000, -34521483750708120000000, -28247651145582198000000,
     1654423217819692000000, 1714374868591917900000, -15393752279305433000000],
    [4961231409760315000000, -848926571636432200000, 105829202937402800000000,
     -2290061696120110700000, -3188148953962414000000, -947368038742961500000,
     -185150661579507600000, 102901949814236210000, 1154186565072143300000],
    [-5667641164951326000000, 3057351504940217500000, -2290061696120110700000,
     97479221475926530000000, 3007188587190807000000, 1830101238918104000000, 65277468211347680000,
     -337160086580049040000, 1970675051612939000000],
    [-50521347762491600000000, -34521483750708120000000, -3188148953962414000000,
     3007188587190807000000, 648326362057832300000000, 215273380057080000000000,
     632589115284344800000, -14025804827595812000000, -11168706262220761000000],
    [-42121283084474800000000, -28247651145582198000000, -947368038742961500000,
     1830101238918104000000, 215273380057080000000000, 433396994891591700000000,
     -23777562465261286000000, 2661483706396593000000, 36376619786928230000000],
    [-858805759312506500000, 1654423217819692000000, -185150661579507600000, 65277468211347680000,
     632589115284344800000, -23777562465261286000000, 309041804485320760000000,
     -1864692816699869500000, 897782923014818600000],
    [3075680761566963000000, 1714374868591917900000, 102901949814236210000, -337160086580049040000,
     -14025804827595812000000, 2661483706396593000000, -1864692816699869500000,
     299989432375419200000000, 761786684301399800000],
    [-102412516890627340000000, -15393752279305433000000, 1154186565072143300000,
     1970675051612939000000, -11168706262220761000000, 36376619786928230000000,
     897782923014818600000, 761786684301399800000, 347595182442296300000000]]

@[expose] def finalHighXiInt : Table :=
  Degree8.readTable [
    [668613131436258100000, 252443809893323100000, -19836179945443540000, -20730868502926982000,
     34383326800526100000],
    [252443809893323100000, 116735924221600460000, -9171374833150923000, -9574001433608557000,
     15885421850602577000],
    [-19836179945443540000, -9171374833150923000, 829750801845803300, 747493366518019800,
     -1247942085970420500],
    [-20730868502926982000, -9574001433608557000, 747493366518019800, 892039716787325000,
     -1304714652802154400],
    [34383326800526100000, 15885421850602577000, -1247942085970420500, -1304714652802154400,
     2268607562141165000]]

@[expose] def finalHighRhoInt : Table :=
  Degree8.readTable [
    [289742677077786840000000, 135620452068343080000000, -4343032339319125000000,
     -10642130161552148000000, 11127289693750228000000],
    [135620452068343080000000, 178783671340123000000000, -10369438158142842000000,
     -10021910718924270000000, 20391943204657356000000],
    [-4343032339319125000000, -10369438158142842000000, 60206260495150876000000,
     -1094043026605448600000, -816490697972596700000],
    [-10642130161552148000000, -10021910718924270000000, -1094043026605448600000,
     55983226549384320000000, -717565315760919500000],
    [11127289693750228000000, 20391943204657356000000, -816490697972596700000,
     -717565315760919500000, 90524727205836110000000]]

@[expose] def finalHighHInt : Table :=
  Degree8.readTable [
    [885757451717368800000, 43061778340272337500, -2050484705767650500, -8063982200581917400,
     -814731680487945525000, 144493375004410275000, 6065672739605885250, -1283116403133974625,
     -3247501609460123250000],
    [43061778340272337500, 241536740114262578000, -3044268063182324350, 4215701601104648465,
     144493375004410275000, -27224411268542595000, -2422688273939292225, 1784841971673397875,
     -105224352212247345000],
    [-2050484705767650500, -3044268063182324350, 159222743958468467500, -3501549853205713950,
     6065672739605885250, -2422688273939292225, 886100381439425175, 151893102338476290,
     37161616283873679000],
    [-8063982200581917400, 4215701601104648465, -3501549853205713950, 146354008700973636615,
     -1283116403133974625, 1784841971673397875, 151893102338476290, -473383244484665475,
     -11610955315303276500],
    [-814731680487945525000, 144493375004410275000, 6065672739605885250, -1283116403133974625,
     5281257739920333600000, -276446741827998375000, -17147932936923901000, 27558585520848893500,
     556306843385485650],
    [144493375004410275000, -27224411268542595000, -2422688273939292225, 1784841971673397875,
     -276446741827998375000, -628757494231386500, -31634358022163000, 42447296503113940,
     -146395485241829430],
    [6065672739605885250, -2422688273939292225, 886100381439425175, 151893102338476290,
     -17147932936923901000, -31634358022163000, -63225684360247000, 27565430610935700,
     -44877484478123559],
    [-1283116403133974625, 1784841971673397875, 151893102338476290, -473383244484665475,
     27558585520848893500, 42447296503113940, 27565430610935700, -27790277632824720,
     11323153896441561],
    [-3247501609460123250000, -105224352212247345000, 37161616283873679000, -11610955315303276500,
     556306843385485650, -146395485241829430, -44877484478123559, 11323153896441561,
     -118327499326588890]]

@[expose] def finalHighSeries0 : ℕ → Table
  | 0 => Degree8.readTable [
      [297332829964599640000000, 193912278026750620000000, 114332725513403470000000,
       103821962916556540000000, -45068073499918410000000, -40970433039060190000000,
       -491267910711217000000, 3558414438478563000000, -99971202204554830000000],
      [193912278026750620000000, 284961838129004100000000, 15360497371707550000000,
       185045608385399400000000, -33213487087096800000000, -26828727920620382000000,
       1066515958236820000000, 2780319897549708000000, -13706538311715910000000],
      [114332725513403470000000, 15360497371707550000000, 295609918236467000000000,
       -98002350512235190000, 272101582720312340000, -916320537881145900000,
       -383421542455938200000, 227309138232730700000, 1740005511653030300000],
      [103821962916556540000000, 185045608385399400000000, -98002350512235190000,
       316626088410019100000000, 3467598482348069000000, 2579209067431967400000,
       -72420945063184980000, 137102337231030970000, 3668279814920649600000],
      [-45068073499918410000000, -33213487087096800000000, 272101582720312340000,
       3467598482348069000000, 631977849627143100000000, 207937196323790120000000,
       1861033983786435000000, -14044678751485826000000, -12193625654354240000000],
      [-40970433039060190000000, -26828727920620382000000, -916320537881145900000,
       2579209067431967400000, 207937196323790120000000, 433804235673211600000000,
       -23784973052140904000000, 2652810979988591000000, 36479574452430430000000],
      [-491267910711217000000, 1066515958236820000000, -383421542455938200000,
       -72420945063184980000, 1861033983786435000000, -23784973052140904000000,
       309121123095708000000000, -1902652041407986800000, 957423524284460400000],
      [3558414438478563000000, 2780319897549708000000, 227309138232730700000,
       137102337231030970000, -14044678751485826000000, 2652810979988591000000,
       -1902652041407986800000, 300019572012657300000000, 750355041281331300000],
      [-99971202204554830000000, -13706538311715910000000, 1740005511653030300000,
       3668279814920649600000, -12193625654354240000000, 36479574452430430000000,
       957423524284460400000, 750355041281331300000, 347784856591141100000000]]
  | 1 => Degree8.readTable [
      [365861475589961070000000, 303673570913737900000000, 237534205299364420000000,
       182473950855320100000000, 2014779758797578600000, 2899679834150014300000,
       2028231893462085300000, 411676616445709130000, 6357915977762037000000],
      [303673570913737900000000, 42793733753957720000000, 382484341056237900000000,
       15997127437105494000000, 10720843944486434000000, 716972539919966100000,
       3983563039377663000000, -1116741472990856200000, 6509561189882800000000],
      [237534205299364420000000, 382484341056237900000000, 1318060515890494400000,
       352708630959613740000000, -494613835675447000000, 3466104800955561700000,
       -1748421006891626200000, 2980942183601792000000, 5464394649961713000000],
      [182473950855320100000000, 15997127437105494000000, 352708630959613740000000,
       9912070852351029000000, 18170262530896025000000, -1203352772407643000000,
       4418517225312403600000, -1525795831527920500000, 5516626305624390000000],
      [2014779758797578600000, 10720843944486434000000, -494613835675447000000,
       18170262530896025000000, 147299510091754460000000, -25150723578895258000000,
       -3523938246516334000000, 3025419209908835200000, -5854047769669989400000],
      [2899679834150014300000, 716972539919966100000, 3466104800955561700000,
       -1203352772407643000000, -25150723578895258000000, 1101797504386968500000,
       -22997443270509833000, -50602483105866940000, 254797451966852800000],
      [2028231893462085300000, 3983563039377663000000, -1748421006891626200000,
       4418517225312403600000, -3523938246516334000000, -22997443270509833000,
       -32355954093487060000, 18036945367700060000, -36634682359507225000],
      [411676616445709130000, -1116741472990856200000, 2980942183601792000000,
       -1525795831527920500000, 3025419209908835200000, -50602483105866940000,
       18036945367700060000, 1230027189733890200, 35987598383882570000],
      [6357915977762037000000, 6509561189882800000000, 5464394649961713000000,
       5516626305624390000000, -5854047769669989400000, 254797451966852800000,
       -36634682359507225000, 35987598383882570000, 80768568319710150000]]
  | 2 => Degree8.readTable [
      [106539745801171450000000, 169745936538306750000000, 218833470361975700000000,
       219005352790573320000000, 10902009844874962000000, 2301511812284465000000,
       733194621446792500000, 965817201226426900000, 4879751047393870000000],
      [169745936538306750000000, 269415537262192140000000, 32495849191431560000000,
       364095633698537600000000, 2612692187219227000000, 2836523566815717000000,
       -1176586652103337800000, 2131000116885914200000, 3370490364466545000000],
      [218833470361975700000000, 32495849191431560000000, 380248288726873830000000,
       4460926659503538000000, 6885578045023024000000, 62239875763547430000,
       -411818701047421170000, 252944383836678160000, 1152396312734490000000],
      [219005352790573320000000, 364095633698537600000000, 4460926659503538000000,
       439039758369915660000000, 921376359469864100000, 1489474727566207100000,
       -270796827587909800000, 939964007004673000000, 3381849033247837000000],
      [10902009844874962000000, 2612692187219227000000, 6885578045023024000000,
       921376359469864100000, -32692721491311146000000, -14672431528901170000000,
       2457708422618211000000, -38013604460612575000, -2048985576766249500000],
      [2301511812284465000000, 2836523566815717000000, 62239875763547430000,
       1489474727566207100000, -14672431528901170000000, 817095446212092700000,
       -14952869480088785000, -17213602213241865000, 206065528952389740000],
      [733194621446792500000, -1176586652103337800000, -411818701047421170000,
       -270796827587909800000, 2457708422618211000000, -14952869480088785000,
       161521808336839470000, -76118860287871300000, 119607925083133910000],
      [965817201226426900000, 2131000116885914200000, 252944383836678160000, 939964007004673000000,
       -38013604460612575000, -17213602213241865000, -76118860287871300000, 62874967676536390000,
       -22840017038222207000],
      [4879751047393870000000, 3370490364466545000000, 1152396312734490000000,
       3381849033247837000000, -2048985576766249500000, 206065528952389740000,
       119607925083133910000, -22840017038222207000, 382688199449970300000]]
  | 3 => Degree8.readTable [
      [-9478873800466376000000, 6268691075867923000000, 110027775847243000000000,
       190104870284396040000000, 6328742746398309500000, 1012607115842754900000,
       400113476019309750000, 912357781821259800000, 3981116064152678000000],
      [6268691075867923000000, 26811234186379537000000, 173235875083516760000000,
       25385164844622245000000, 10490551590095270000000, -228698915368187580000,
       1772387233945970000000, -391447597983623940000, 3751770545337396500000],
      [110027775847243000000000, 173235875083516760000000, 14699949596933404000000,
       223436165461697140000000, 389262201417612000000, 2335743529767313300000,
       -1201006168386018400000, 2027653870958462400000, 3924502527641330000000],
      [190104870284396040000000, 25385164844622245000000, 223436165461697140000000,
       18382581032177336000000, 12228719684270799000000, -865577191548290700000,
       3074169891250826500000, -1057699326614637500000, 3576131472956599400000],
      [6328742746398309500000, 10490551590095270000000, 389262201417612000000,
       12228719684270799000000, 561697043694529000000, 1098598906770631000000,
       -47977843455110915000, -12913522049293892000, 218627168937966340000],
      [1012607115842754900000, -228698915368187580000, 2335743529767313300000,
       -865577191548290700000, 1098598906770631000000, 572849888969900400000, -7244790709491651500,
       -24759973741078450000, 138453549367547000000],
      [400113476019309750000, 1772387233945970000000, -1201006168386018400000,
       3074169891250826500000, -47977843455110915000, -7244790709491651500, -7076741364411901000,
       1761335607023140400, -30767574121663695000],
      [912357781821259800000, -391447597983623940000, 2027653870958462400000,
       -1057699326614637500000, -12913522049293892000, -24759973741078450000, 1761335607023140400,
       6613503728332397000, 28019770824040834000],
      [3981116064152678000000, 3751770545337396500000, 3924502527641330000000,
       3576131472956599400000, 218627168937966340000, 138453549367547000000, -30767574121663695000,
       28019770824040834000, 28620119312026988000]]
  | _ => fun _ _ => 0

@[expose] def finalHighSeries4 : ℕ → Table
  | 0 => Degree8.readTable [
      [-2202530817178678300000, -1714181230183092000000, 9437809017581652000000,
       106878801129758530000000, 2480158185541487200000, 538929945486692000000,
       -637479636740565400000, 719772842169876300000, 1076480282719288200000],
      [-1714181230183092000000, -13175909362505865000000, 25423686527811525000000,
       172255589752006700000000, 166250380317396420000, 1032905413637381300000,
       -582545718637569300000, 966218285606650100000, 1304086619244271400000],
      [9437809017581652000000, 25423686527811525000000, 193642266300583480000000,
       14569415033857487000000, 3053089154191927600000, 94436097497157540000,
       -811810850173406400000, 416128328381404570000, 73050633516454470000],
      [106878801129758530000000, 172255589752006700000000, 14569415033857487000000,
       280360887532441300000000, 1170915719165144000000, 1136937194980525200000,
       -172942593023735540000, 624598178755174900000, 2813451234547699600000],
      [2480158185541487200000, 166250380317396420000, 3053089154191927600000,
       1170915719165144000000, 3851925797325222700000, 602059790537976400000, 3698542924423827000,
       -34473267033048000000, 308342095287472600000],
      [538929945486692000000, 1032905413637381300000, 94436097497157540000, 1136937194980525200000,
       602059790537976400000, 133472967136296840000, -63488140398294540000, 34685047850078020000,
       41808506586651120000],
      [-637479636740565400000, -582545718637569300000, -811810850173406400000,
       -172942593023735540000, 3698542924423827000, -63488140398294540000, 94157872075568460000,
       -43025035531433070000, 62412234672728920000],
      [719772842169876300000, 966218285606650100000, 416128328381404570000, 624598178755174900000,
       -34473267033048000000, 34685047850078020000, -43025035531433070000, 36538009405378830000,
       -5811429542322758000],
      [1076480282719288200000, 1304086619244271400000, 73050633516454470000,
       2813451234547699600000, 308342095287472600000, 41808506586651120000, 62412234672728920000,
       -5811429542322758000, 242135771722456200000]]
  | 1 => Degree8.readTable [
      [2157924306698266500000, 6447872233756677500000, -6021406583527678000000,
       743369421370631100000, 1594123825205631300000, 38847298470858125000, -69183645260531870000,
       54366652637241630000, 319537491951986800000],
      [6447872233756677500000, 17855752605075930000000, -19545065358554093000000,
       20731024232088533000000, 2571376863275265700000, -47656604238798620000,
       -51704174835950740000, 105230702564703430000, 539650151931881800000],
      [-6021406583527678000000, -19545065358554093000000, 16277212010831918000000,
       98415885316522250000000, 534154863320463100000, 1265601101694697200000,
       -706310457676861100000, 1062111924102371100000, 2389925583450600000000],
      [743369421370631100000, 20731024232088533000000, 98415885316522250000000,
       24894713764815023000000, 7164424633774169000000, -572698610198202900000,
       1661075407565772000000, -556952009085606200000, 1706746305356737600000],
      [1594123825205631300000, 2571376863275265700000, 534154863320463100000,
       7164424633774169000000, 122475168046143520000, -113459225263580940000, 3186647377949352800,
       18818479461531636000, -41009008795285985000],
      [38847298470858125000, -47656604238798620000, 1265601101694697200000, -572698610198202900000,
       -113459225263580940000, -43535303458885940000, -3081712548100891200, 10686688233189654000,
       4497946015914554000],
      [-69183645260531870000, -51704174835950740000, -706310457676861100000,
       1661075407565772000000, 3186647377949352800, -3081712548100891200, 13114410330613217000,
       -10807805864094385000, -24642976065093366000],
      [54366652637241630000, 105230702564703430000, 1062111924102371100000, -556952009085606200000,
       18818479461531636000, 10686688233189654000, -10807805864094385000, 9307597038892843000,
       21367248524871154000],
      [319537491951986800000, 539650151931881800000, 2389925583450600000000,
       1706746305356737600000, -41009008795285985000, 4497946015914554000, -24642976065093366000,
       21367248524871154000, -20220186474443730000]]
  | 2 => Degree8.readTable [
      [674931676671989900000, -793204657474369000000, 11143451558948114000000,
       -4743228750047866000000, -429486887050914800000, -14139018880226360000,
       -105069222310000430000, 31073831499375100000, -352838462636206050000],
      [-793204657474369000000, -561733391540175700000, 17834663469307916000000,
       -10701570006780927000000, 396477564073107500000, -69868332113456260000, 2516276306230740000,
       -105117631029878460000, -62756253031943090000],
      [11143451558948114000000, 17834663469307916000000, 32593934719263654000000,
       15126983734145411000000, -684088763282965900000, 167377705674824960000,
       -1406530952953408300000, 565550263801687800000, -1284129919886432600000],
      [-4743228750047866000000, -10701570006780927000000, 15126983734145411000000,
       140638125627312600000000, 820575812025996300000, 528926876035335000000,
       -19239797202935880000, 163045364230348120000, 1716213664997292500000],
      [-429486887050914800000, 396477564073107500000, -684088763282965900000,
       820575812025996300000, 143862173201236750000, -51994062895908970000, 89616842183716550000,
       -33191501318335070000, 100185016878699410000],
      [-14139018880226360000, -69868332113456260000, 167377705674824960000, 528926876035335000000,
       -51994062895908970000, 25202894502264804000, -21047657316494028000, 16685067254031876000,
       17868606433766030000],
      [-105069222310000430000, 2516276306230740000, -1406530952953408300000, -19239797202935880000,
       89616842183716550000, -21047657316494028000, 50606329906211920000, -25974544081163046000,
       34591548466652570000],
      [31073831499375100000, -105117631029878460000, 565550263801687800000, 163045364230348120000,
       -33191501318335070000, 16685067254031876000, -25974544081163046000, 22633461115119814000,
       -6468940485200426000],
      [-352838462636206050000, -62756253031943090000, -1284129919886432600000,
       1716213664997292500000, 100185016878699410000, 17868606433766030000, 34591548466652570000,
       -6468940485200426000, 146768381533921600000]]
  | 3 => Degree8.readTable [
      [-74372205024293140000, -462805214878440670000, -1909987449580491000000,
       3705762708556566300000, 34904398451850354000, 61050672868539990000, -19891426514078050000,
       54959056037791070000, 160016656389028500000],
      [-462805214878440670000, -2348008654519351400000, -4482947335841141500000,
       12758282965780821000000, -141148258254009600000, 53514764363464330000, 86500450702528290000,
       55787644177054106000, -54098285526718560000],
      [-1909987449580491000000, -4482947335841141500000, 12372676292901404000000,
       -22237086561346100000000, 376309641361344970000, 316940025518698600000,
       -191304386833409860000, 201510719499074780000, 966576998844205600000],
      [3705762708556566300000, 12758282965780821000000, -22237086561346100000000,
       22173897267507577000000, 2228629285372810000000, -337251816538317540000,
       312330050768456430000, -128953717992542360000, -95686622145630060000],
      [34904398451850354000, -141148258254009600000, 376309641361344970000, 2228629285372810000000,
       5759774365468598000, -5551574416639076000, 6899951433381136000, -9793296590936663000,
       -41125888096042020000],
      [61050672868539990000, 53514764363464330000, 316940025518698600000, -337251816538317540000,
       -5551574416639076000, 10897549424996505000, -14114246150420575000, 9467471229337233000,
       2120572169752447000],
      [-19891426514078050000, 86500450702528290000, -191304386833409860000, 312330050768456430000,
       6899951433381136000, -14114246150420575000, 15470441944163393000, -13630343485264784000,
       -22203834580783657000],
      [54959056037791070000, 55787644177054106000, 201510719499074780000, -128953717992542360000,
       -9793296590936663000, 9467471229337233000, -13630343485264784000, 9599637249910927000,
       9353225538948364000],
      [160016656389028500000, -54098285526718560000, 966576998844205600000, -95686622145630060000,
       -41125888096042020000, 2120572169752447000, -22203834580783657000, 9353225538948364000,
       -37490488862646966000]]
  | _ => fun _ _ => 0

@[expose] def finalHighSeries8 : ℕ → Table
  | 0 => Degree8.readTable [
      [600027364266620500000, 1093843565507488000000, 3675631102960445000000,
       -1313879318675486800000, 21102626065004505000, 11805462627658875000, -110226949615769850000,
       36439941590572830000, -151902080833639160000],
      [1093843565507488000000, 2385639863897311500000, 1736355441946117500000,
       292974156176640840000, -65733439489987600000, -25500551677864450000, -111871211610810350000,
       7206756205363230000, 26561155439059863000],
      [3675631102960445000000, 1736355441946117500000, 27315242937424537000000,
       9643625303386659000000, -1555531825205006000000, 168809490269957620000,
       -796022311913629800000, 353485542464663700000, -1043071356122203000000],
      [-1313879318675486800000, 292974156176640840000, 9643625303386659000000,
       10073659803960120000000, 558400582406163800000, -103611582390704630000,
       234155352714074040000, -350100277272997370000, 574508380806489500000],
      [21102626065004505000, -65733439489987600000, -1555531825205006000000, 558400582406163800000,
       116957686841071730000, -7106850086494373000, 40527510413771100000, -18059478671208134000,
       44077953440281980000],
      [11805462627658875000, -25500551677864450000, 168809490269957620000, -103611582390704630000,
       -7106850086494373000, 15724640370628168000, -13310806392925077000, 8219814592302017000,
       8195517805276493000],
      [-110226949615769850000, -111871211610810350000, -796022311913629800000,
       234155352714074040000, 40527510413771100000, -13310806392925077000, 34012716562349310000,
       -16116952895905380000, 23795038641384400000],
      [36439941590572830000, 7206756205363230000, 353485542464663700000, -350100277272997370000,
       -18059478671208134000, 8219814592302017000, -16116952895905380000, 12367083581101413000,
       -8927690401392150000],
      [-151902080833639160000, 26561155439059863000, -1043071356122203000000,
       574508380806489500000, 44077953440281980000, 8195517805276493000, 23795038641384400000,
       -8927690401392150000, 87402775365343500000]]
  | 1 => Degree8.readTable [
      [-273587025760729000000, -665951701914335600000, -92946233627219430000,
       -661076823489713900000, 36281062685645446000, 33546768750349180000, 5231613263989994000,
       15471468945265990000, 65615294861717030000],
      [-665951701914335600000, -131275189870982250000, -1061371324450510700000,
       -689744744581236500000, 462559538841220400000, -6667058476879132000, 86068245260894940000,
       -29613715563931692000, 24223690746313780000],
      [-92946233627219430000, -1061371324450510700000, 1268093122065171200000,
       -7065005097143555000000, 40393411721913810000, 227901679542673920000,
       -202092926876576970000, 190348345406788630000, 639336948750728300000],
      [-661076823489713900000, -689744744581236500000, -7065005097143555000000,
       12731642784001329000000, 290243138758746100000, -170208691554094920000,
       288275841898716100000, -101111487105449690000, -289953895511830830000],
      [36281062685645446000, 462559538841220400000, 40393411721913810000, 290243138758746100000,
       -7752380021090310000, -15797154173775995000, 6784385467392866000, -12491737024115047000,
       -37004700457658690000],
      [33546768750349180000, -6667058476879132000, 227901679542673920000, -170208691554094920000,
       -15797154173775995000, 5359974233462378000, -8177314807442160000, 6133418570046368000,
       159668801865725050],
      [5231613263989994000, 86068245260894940000, -202092926876576970000, 288275841898716100000,
       6784385467392866000, -8177314807442160000, 8492496346738750000, -7838193543029216000,
       -12861181456960500000],
      [15471468945265990000, -29613715563931692000, 190348345406788630000, -101111487105449690000,
       -12491737024115047000, 6133418570046368000, -7838193543029216000, 5750819457409304000,
       4682524090676428000],
      [65615294861717030000, 24223690746313780000, 639336948750728300000, -289953895511830830000,
       -37004700457658690000, 159668801865725050, -12861181456960500000, 4682524090676428000,
       -26370230683994913000]]
  | 2 => Degree8.readTable [
      [405807758062738940000, 320050736890660900000, 1929245734692360600000, 85599759533334430000,
       -165816970385969030000, 6557737345969011000, -68837955965133840000, 29766660026270982000,
       -102670779778839240000],
      [320050736890660900000, -581569502067276600000, 2099868268229840600000,
       1514092483986873900000, -412132630287333800000, 13993088623110284000, -55002964829381794000,
       23484865424960997000, -104034814471095130000],
      [1929245734692360600000, 2099868268229840600000, 16816418492481125000000,
       -57758488994033730000, -485910374987035300000, 69151978999413850000, -448540269108322800000,
       163862234349365460000, -587193708389476800000],
      [85599759533334430000, 1514092483986873900000, -57758488994033730000,
       11217636869882225000000, 172769283000843600000, -26966850442325983000, 66417753163230190000,
       -150738464554445130000, 435777466424174500000],
      [-165816970385969030000, -412132630287333800000, -485910374987035300000,
       172769283000843600000, 58312788115645905000, -5372067222947200000, 28626153070394260000,
       -13190307082739778000, 27421733942820738000],
      [6557737345969011000, 13993088623110284000, 69151978999413850000, -26966850442325983000,
       -5372067222947200000, 9661472272292826000, -8449197863511728000, 5166091374201993400,
       5047879246718360000],
      [-68837955965133840000, -55002964829381794000, -448540269108322800000, 66417753163230190000,
       28626153070394260000, -8449197863511728000, 21015404977209180000, -10466067393366228000,
       15534346735217870000],
      [29766660026270982000, 23484865424960997000, 163862234349365460000, -150738464554445130000,
       -13190307082739778000, 5166091374201993400, -10466067393366228000, 8109907627993403000,
       -6131472044937479400],
      [-102670779778839240000, -104034814471095130000, -587193708389476800000,
       435777466424174500000, 27421733942820738000, 5047879246718360000, 15534346735217870000,
       -6131472044937479400, 55518780751500060000]]
  | 3 => Degree8.readTable [
      [-88786171096759690000, -61040503282512760000, -277680093331844840000,
       -550850473922317300000, 65639463540448580000, 14549559582067255000, 193719646199579070,
       6752062869486628000, 47564400740404166000],
      [-61040503282512760000, 793053803548822900000, -1854162851341246300000,
       411880377956229130000, 271558955345836100000, -16722385066852455000, 27591430933764530000,
       -14293045018048637000, 88108196235557470000],
      [-277680093331844840000, -1854162851341246300000, 1311956715722867900000,
       -2740628337188183000000, -212972971798153500000, 130408422153006710000,
       -91389219325294190000, 108739918882039340000, 256472032732345360000],
      [-550850473922317300000, 411880377956229130000, -2740628337188183000000,
       1567902657400923300000, 484620327228868700000, -109774204330257640000,
       168159539948128450000, -87926193467373330000, -137680174773146470000],
      [65639463540448580000, 271558955345836100000, -212972971798153500000, 484620327228868700000,
       -15402465228580055000, -5898302387666490000, -99878781189946930, -3675689761802917000,
       -19760173352701540000],
      [14549559582067255000, -16722385066852455000, 130408422153006710000, -109774204330257640000,
       -5898302387666490000, 2762820513409513600, -3905181950407280000, 2877707393368716400,
       479886995486160000],
      [193719646199579070, 27591430933764530000, -91389219325294190000, 168159539948128450000,
       -99878781189946930, -3905181950407280000, 4209008663917306000, -3749723320442973400,
       -7524894072901647000],
      [6752062869486628000, -14293045018048637000, 108739918882039340000, -87926193467373330000,
       -3675689761802917000, 2877707393368716400, -3749723320442973400, 2565808385009143000,
       2856997572096994000],
      [47564400740404166000, 88108196235557470000, 256472032732345360000, -137680174773146470000,
       -19760173352701540000, 479886995486160000, -7524894072901647000, 2856997572096994000,
       -13906806405943286000]]
  | _ => fun _ _ => 0

@[expose] def finalHighSeries12 : ℕ → Table
  | 0 => Degree8.readTable [
      [113292666830556470000, 34688746488785740000, 1188206295091266100000, -175147008868617170000,
       -56181677303986086000, -199690390154372730, -33237344385677616000, 13715466603637379000,
       -52469963573101465000],
      [34688746488785740000, -353867745691822600000, 1607098991885674200000,
       -373250840995795130000, -134192271592335500000, 1079606838455455000, -21883026248875810000,
       9705829021191742000, -70949491392175650000],
      [1188206295091266100000, 1607098991885674200000, 7564045671686996000000,
       544718119475777000000, -240276057810655770000, 23672093402430656000, -240228751011771640000,
       85542959742490820000, -265782386347973700000],
      [-175147008868617170000, -373250840995795130000, 544718119475777000000,
       6553162861249207000000, -105402809094795670000, 1433359954998849500, 49426446697410270000,
       -73916487781946470000, 169823245356122780000],
      [-56181677303986086000, -134192271592335500000, -240276057810655770000,
       -105402809094795670000, 39490075441529890000, -4240406714848003000, 15201323861336212000,
       -8361355623487391000, 15899920326545053000],
      [-199690390154372730, 1079606838455455000, 23672093402430656000, 1433359954998849500,
       -4240406714848003000, 5154654283266422000, -4477916584038580000, 2842230915026981000,
       1950813049658360000],
      [-33237344385677616000, -21883026248875810000, -240228751011771640000, 49426446697410270000,
       15201323861336212000, -4477916584038580000, 10735326961249977000, -5467500977578994000,
       9150694661316981000],
      [13715466603637379000, 9705829021191742000, 85542959742490820000, -73916487781946470000,
       -8361355623487391000, 2842230915026981000, -5467500977578994000, 4374012990975155000,
       -4052667437605730000],
      [-52469963573101465000, -70949491392175650000, -265782386347973700000, 169823245356122780000,
       15899920326545053000, 1950813049658360000, 9150694661316981000, -4052667437605730000,
       28875707482822974000]]
  | 1 => Degree8.readTable [
      [-40978376172513980000, -33967442894852130000, -173471193302778640000, -42151837455335313000,
       18219965786670614000, -4169362067039633500, -2691869793052601000, 4531959839768069000,
       30183838090374517000],
      [-33967442894852130000, 157186265172487000000, -701234248674142900000, 568700560189068200000,
       67742298671964890000, -5954619981999833500, 8707578174361506000, -4903191655055899000,
       35472041867681930000],
      [-173471193302778640000, -701234248674142900000, 674223335370367600000,
       -1475590019828849200000, -32536367932714096000, 45355433342942660000, -22000301603499628000,
       32333145568529646000, 69799816119146950000],
      [-42151837455335313000, 568700560189068200000, -1475590019828849200000,
       805948072147870000000, 180495522387886260000, -44588919395304105000, 49819254746557720000,
       -29391715073639038000, -28134567314697754000],
      [18219965786670614000, 67742298671964890000, -32536367932714096000, 180495522387886260000,
       -10326245960717553000, -1535699986306888200, 53976708802557140, -1028406193687114300,
       -8025406882829431000],
      [-4169362067039633500, -5954619981999833500, 45355433342942660000, -44588919395304105000,
       -1535699986306888200, 848436100819499700, -1199831649773637000, 882994052511390000,
       465389660565334900],
      [-2691869793052601000, 8707578174361506000, -22000301603499628000, 49819254746557720000,
       53976708802557140, -1199831649773637000, 1343370631152016000, -1231784364314708600,
       -2854458321815328000],
      [4531959839768069000, -4903191655055899000, 32333145568529646000, -29391715073639038000,
       -1028406193687114300, 882994052511390000, -1231784364314708600, 823073763486495400,
       1259217436624745500],
      [30183838090374517000, 35472041867681930000, 69799816119146950000, -28134567314697754000,
       -8025406882829431000, 465389660565334900, -2854458321815328000, 1259217436624745500,
       -4713688791872109000]]
  | 2 => Degree8.readTable [
      [42509925246463390000, 32074386301244950000, 414208940076803300000, -120727858242362440000,
       -16903166908033975000, -6568152932235080000, -11436592567950463000, 4571288214559869000,
       -16059280211139255000],
      [32074386301244950000, 4539911852528469500, 447448118235542000000, -148635423783625830000,
       -28560234462450890000, -7666042549194388000, -9775217652245653000, 4337697067859494000,
       -12665117923856480000],
      [414208940076803300000, 447448118235542000000, 2699722814208108000000, 433895267127097900000,
       -113519505654425990000, 8814745743134844000, -86610340995226980000, 31395056262894630000,
       -99167912714456840000],
      [-120727858242362440000, -148635423783625830000, 433895267127097900000,
       1870831635042241100000, 3337597468787598000, 1011674339817733400, 25347296034041207000,
       -32057849428162820000, 43911248074238540000],
      [-16903166908033975000, -28560234462450890000, -113519505654425990000, 3337597468787598000,
       13380132896632620000, -1496445056672945000, 5099562289743010000, -2773268026585367000,
       6701236871957052000],
      [-6568152932235080000, -7666042549194388000, 8814745743134844000, 1011674339817733400,
       -1496445056672945000, 1848712983853693500, -1543935882069055300, 1028906839149682000,
       510175591394140900],
      [-11436592567950463000, -9775217652245653000, -86610340995226980000, 25347296034041207000,
       5099562289743010000, -1543935882069055300, 3787136606844072000, -1933651553413956000,
       3467351300273834000],
      [4571288214559869000, 4337697067859494000, 31395056262894630000, -32057849428162820000,
       -2773268026585367000, 1028906839149682000, -1933651553413956000, 1555767277193115700,
       -1605071795888326000],
      [-16059280211139255000, -12665117923856480000, -99167912714456840000, 43911248074238540000,
       6701236871957052000, 510175591394140900, 3467351300273834000, -1605071795888326000,
       10129801646341808000]]
  | _ => fun _ _ => 0

@[expose] def finalHighCoeffInt (k : ℕ) : Table :=
  if k < 4 then finalHighSeries0 k else
  if k < 8 then finalHighSeries4 (k - 4) else
  if k < 12 then finalHighSeries8 (k - 8) else
  finalHighSeries12 (k - 12)

@[expose] def finalHighCoeff (k : ℕ) : Square 9 := scaled 9 (finalHighCoeffInt k) mega9Den

@[expose] def finalHigh : Mega9OuterParams where
  c := finalHighScalars.c
  theta := finalHighScalars.theta
  alpha := finalHighScalars.alpha
  pen := finalHighScalars.pen
  a := finalHighScalars.a
  beta := finalHighScalars.beta
  gamma := finalHighScalars.gamma
  zeta := mega9Entry finalHighScalars.cross 0
  delta := finalHighScalars.delta
  mix := finalHighScalars.mix
  second := mega9Entry finalHighScalars.cross 4
  wExt := finalHighScalars.wExt
  pKernelSum := 475281129862273069927 / 200000000000000000000000
  Wh := 5334100292013631 / 10000000000000000000000
  a0 :=
    3718275228913811650156726923221912023625402747 /
      31284753119140625000000000000000000000000000000
  b1 := highTarget
  cap := 213423274941682451426268371911 / 1000000000000000000000000000000
  extraZ := ![mega9Entry finalHighScalars.cross 1, mega9Entry finalHighScalars.cross 2,
    mega9Entry finalHighScalars.cross 3]
  x :=
    ![4651358750744737 / 25000000000000000,
      5864768166660389 / 500000000000000000,
      -3720365895504557 / 200000000000000000]
  lam4 :=
    ![12321622571554397 / 200000000000000000,
      3521316932358439 / 200000000000000000,
      14918431284464337 / 10000000000000000000,
      -2201741903108551 / 2500000000000000000]
  R := scaled 9 finalHighRInt mega9Den
  H := scaled 9 finalHighHInt 1500000000000000000000
  xi := scaled 5 finalHighXiInt mega9Den
  rho := scaled 5 finalHighRhoInt mega9Den
  L :=
    !![9701828974709683 / 10000000000000000, -12034032529807873 / 100000000000000000,
       -11001980598992019 / 2000000000000000000, 8426091706082443 / 1000000000000000000;
       183522585440629 / 125000000000000000, 9651359837716661 / 10000000000000000000,
       -856990194841633 / 500000000000000000, 8629068028794637 / 10000000000000000000;
       -5806269963853587 / 1000000000000000000, -21987252618255303 / 10000000000000000000,
       584656516257091 / 1000000000000000000, -6557745083125623 / 10000000000000000000]
  P0 := scaled 3 (Degree8.readTable [
      [-5453665830414726500000, 26919643914980780000, 188897728169452840000],
      [26919643914980780000, 199214520749154050000, -128802044478101070000],
      [188897728169452840000, -128802044478101070000, 105069069425120310000]]) mega9Den
  P1 := scaled 3 (Degree8.readTable [
      [-1124376705348316000000, 174532437351027520000, 46885504698952530000],
      [174532437351027520000, 18314339092397432000, -14686958598483190000],
      [46885504698952530000, -14686958598483190000, -2661247312373621000]]) mega9Den
  fee :=
    !![0, 0, 0, 0;
       0, 11869438021414937 / 100000000000000000, 1878626641786457 / 250000000000000000,
       -4946746366812811 / 1000000000000000000;
       0, 1878626641786457 / 250000000000000000, 26054756739925713 / 10000000000000000000,
       -1904369758884743 / 1250000000000000000;
       0, -4946746366812811 / 1000000000000000000, -1904369758884743 / 1250000000000000000,
       10985316268899347 / 10000000000000000000]
  feeTerms :=
    ![-576557374504206580031177 / 125000000000000000000000000,
      -42114186140147943275067 / 125000000000000000000000000]
  exchange :=
    !![3220313578970947 / 250000000000000000, 20786734892175793 / 10000000000000000000,
       -649764943191473 / 400000000000000000;
       5998990227511169 / 1000000000000000000, -3938923351363487 / 2500000000000000000,
       6104334044012171 / 25000000000000000000]
  exchangeLast :=
    ![7698829185925247 / 2500000000000000000,
      517075715691733 / 625000000000000000]
  V := chebEval 14 (fun k => finalHighCoeff k)
  polynomial := ⟨14, _, rfl⟩

private def highRWitness : Table :=
  Degree8.readTable [
    [1000000],
    [-446780, 1000000],
    [-33814, 30188, 1000000],
    [47171, -54470, 18991, 1000000],
    [152425, 119766, 23395, -25194, 1000000],
    [81111, 55064, -4261, -5928, -322786, 1000000],
    [17733, -16534, 709, 342, -22637, 66754, 1000000],
    [-9380, -2241, 159, 2520, 27641, -20699, 4370, 1000000],
    [555291, -300521, -37504, 19983, 72807, -86230, -6578, -2352, 1000000]]

private def highMeanWitness : Table :=
  Degree8.readTable [
    [1000000],
    [-858275, 1000000],
    [-1000000, 6265, 163098],
    [-88013, -1000000, 103832, 177679],
    [12315, 18388, 48176, -9074, 1000000],
    [5992, 9055, -3086, 10377, 1766, 1000000],
    [2210, 1725, 22643, -8599, -1406, 21372, 1000000],
    [-779, 288, -6984, 11991, 433, -9233, 12393, 1000000],
    [36722, 33326, 19700, 9116, 24141, -10127, 2038, -623, 1000000]]

private def highBlockWitness : Table :=
  Degree8.readTable [
    [1000000],
    [-377563, 1000000],
    [24, 78514, 1000000],
    [220, 84912, 42949, 1000000],
    [-247, -134117, -153, 17573, 1000000],
    [-1000000, 758918, -17228, -87913, 84998, 20004],
    [-253002, 1000000, -16528, -118883, 141061, -6986, 9151],
    [1000000, -117138, 7562, 11152, 9964, -29573, 7698, 5464],
    [257681, -1000000, 16555, 118870, -140933, 6839, -8973, -114, 1794],
    [-1000000, -305410, -1198, 39388, -72487, 35873, -12604, -3049, 590, 2633]]

theorem finalHigh_params_valid : finalHigh.Valid (59380 / 100000) finalHighScalars := by
  have h := finalHighScalars.cast_checks (59380 / 100000) (by decide +kernel)
  rw [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat] at h
  exact h

theorem finalHigh_R_posDef : finalHigh.R.PosDef :=
  checkCongruencePD_sound (M := finalHighRInt) (W := highRWitness) (q := mega9Den)
    (by decide +kernel) (by decide +kernel)

theorem finalHigh_R_sub_mean_posDef :
    (finalHigh.R - (finalHighCoeff 0 - (1 / 2 : ℝ) • finalHighCoeff 2)).PosDef :=
  check_mean (R := finalHighRInt) (A := finalHighCoeffInt 0) (B := finalHighCoeffInt 2)
    (W := highMeanWitness) (by decide +kernel)

theorem finalHigh_R_sub_semicircle_posDef :
    (finalHigh.R - ∫ t in (-2 : ℝ)..2,
      Quartet.semicircleDensity t • finalHigh.V (t / 2)).PosDef := by
  rw [show finalHigh.V = chebEval 14 (fun k => finalHighCoeff k) from rfl,
    mega9_semicircle_mean (by decide : 2 ≤ 14) finalHighCoeff]
  exact finalHigh_R_sub_mean_posDef

theorem finalHigh_dissentingBlock_posDef : (mega9DissentingBlock finalHigh).PosDef :=
  check_block (X := finalHighXiInt) (T := finalHighRhoInt) (z := finalHighScalars.cross)
    (W := highBlockWitness) (by decide +kernel)

/-- All three scalar checks, nine static outer matrices, nine addon matrices and the
cover after thinning. The pointwise polynomial tests are separate hypotheses of
`mega9_outer_contradiction`. -/
theorem final_all_three_static_certified :
    finalLow.Valid (59395 / 100000) finalLowScalars ∧
    finalLow.R.PosDef ∧
    (finalLow.R - (finalLowCoeff 0 - (1 / 2 : ℝ) • finalLowCoeff 2)).PosDef ∧
    (mega9DissentingBlock finalLow).PosDef ∧
    finalMid.Valid (59395 / 100000) finalMidScalars ∧
    finalMid.R.PosDef ∧
    (finalMid.R - (finalMidCoeff 0 - (1 / 2 : ℝ) • finalMidCoeff 2)).PosDef ∧
    (mega9DissentingBlock finalMid).PosDef ∧
    finalHigh.Valid (59380 / 100000) finalHighScalars ∧
    finalHigh.R.PosDef ∧
    (finalHigh.R - (finalHighCoeff 0 - (1 / 2 : ℝ) • finalHighCoeff 2)).PosDef ∧
    (mega9DissentingBlock finalHigh).PosDef ∧
    lowAddonD.PosDef ∧ lowAddonCSubD.PosDef ∧ lowAddonK.PosDef ∧
    midAddonD.PosDef ∧ midAddonCSubD.PosDef ∧ midAddonK.PosDef ∧
    highAddonD.PosDef ∧ highAddonCSubD.PosDef ∧ highAddonK.PosDef ∧
    ∀ H ∈ Set.Icc 0 (1 - (59395 / 100000 : ℝ) ^ 2),
      H ∈ Set.Icc 0 (161 / 100000) ∨ H ∈ Set.Icc (161 / 100000) (6 / 1000) ∨
      pullbackH (59395 / 100000) (59380 / 100000) (6 / 1000) ≤ H :=
  ⟨finalLow_params_valid, finalLow_R_posDef, finalLow_R_sub_mean_posDef,
    finalLow_dissentingBlock_posDef, finalMid_params_valid, finalMid_R_posDef,
    finalMid_R_sub_mean_posDef, finalMid_dissentingBlock_posDef, finalHigh_params_valid,
    finalHigh_R_posDef, finalHigh_R_sub_mean_posDef, finalHigh_dissentingBlock_posDef,
    lowAddonD_posDef, lowAddonCSubD_posDef, lowAddonK_posDef,
    midAddonD_posDef, midAddonCSubD_posDef, midAddonK_posDef,
    highAddonD_posDef, highAddonCSubD_posDef, highAddonK_posDef,
    fun _ h => pullback_covers_final h⟩

end

end Paley.Higher
