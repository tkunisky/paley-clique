/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Paley.Higher.HigherExteriorCoordsConstruction

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-field reduced source balance decomposition and polynomial upper-envelope bridge

This module opens up the single asymptotic scalar inequality `SingleScalarSourceBound` of
`Paley.Higher.FinalHigherExteriorCoordsConstruction` from both sides, turning it into explicit
finite-field algebraic identities, uniform `L²` / Cauchy–Schwarz / `LastCross` bounds, and a
lossless uniform polynomial upper-envelope reduction for `Paley.main` (`0.59395`).

## 1. Second-root dissenting block, exact completion of squares, and finite-space transport

* From `(mega9DissentingBlock p).PosDef`, both diagonal blocks `p.xi` and `p.rho` are strictly
 positive definite (`mega9_xi_posDef`, `mega9_rho_posDef`), unconditionally certified on all three
 intervals `finalLow`, `finalMid`, `finalHigh`.
* For every `p` with `p.xi.PosDef`, the second-root quadratic form
 `secondRootQuad p x v = 2 xᵀ (mega9ZV p) v - (xᵀ p.xi x + 3 vᵀ p.rho v)` satisfies the exact
 pointwise completion-of-squares identity (`secondRootQuad_eq_complete_square`) with optimizer
 `secondRootOptX p v = p.xi⁻¹ *ᵥ mega9ZV p *ᵥ v` and Schur complement
 `secondRootSchurMat p = 3 • p.rho - (mega9ZV p)ᵀ * p.xi⁻¹ * mega9ZV p`, which is strictly
 positive definite whenever `(mega9DissentingBlock p).PosDef` (`secondRootSchurMat_posDef`).
* On any finite index space `α` with a 5-tuple of column vectors `u : Fin 5 → α → ℝ` and shift
 operator `ℓ : Matrix α α ℝ` (modeling the degree-raising isometry with `V_* = ℓ + ℓᵀ`),
 setting `x z a = u a z` and `v z a = (ℓᵀ *ᵥ u a) z` yields the exact bilinear operator identity
 `sum_secondRootQuad_shift_eq` (and weighted realization `sum_cliqueSecondRoot_eq` on
 `extIndex S`).

## 2. Exact finite-field decomposition and uniform bounds for `reducedSourceBalance` and `pair`

All surviving finite-field terms on the right-hand side of `reducedSourceRHS` are decomposed
identically at every finite field (`4 ≤ |S|`) and bounded uniformly over prime fields `ZMod p`
(`p ≡ 1 (mod 4)`):

* **Triple-chart reduction**: `quartetIndex S` averages of functions depending only on the omitted
 triple collapse identically to `Spectral.orderedTriples S` averages
 (`sum_quartet_of_triple`, `sum_quartet_val_mul_triple`).
* **Interior fee (`interiorFeeTerm`)**: exact split into the `quartetVal` Chebyshev `U₂ / U₃`
 average plus the `orderedTriples` quadratic form in `cliqueTripleVec S p.c`
 (`interiorFeeTerm_eq`), with uniform prime-field bound (`abs_interiorFeeTerm_le`).
* **Interior face pairing (`interiorLamTerm`)**: exact split into `E[mega9F p (quartetVal q)]`
 plus `orderedTriples` pairings of `tripleAvg S (mega9F p)` with `cliqueTripleVec S p.c`
 (`interiorLamTerm_eq`), with uniform prime-field bound (`abs_interiorLamTerm_le`).
* **Exterior kernel face (`exteriorDeltaTerm`)**: exact split into `U₂` and `U₃` exterior `w₀²`
 moments (`exteriorDeltaTerm_eq_split`) and uniform bound `2 |p.delta| (3 + 4 |p.mix|)`
 (`abs_exteriorDeltaTerm_le`).
* **Exterior exchange and last cross (`exteriorExchangeTerm`)**: exact split into
 `exteriorExchangeHiTerm` (`w₀ · w₁..₃`) and `exteriorExchangeLastTerm` (`w₀ · w₄`), separate
 coordinate `L²` bounds `∑ β w_{r+1}² ≤ cliqueM κ ^ 2` and `∑ β w₄² ≤ 1`
 (`sum_extWeight_wHi_r_sq_le`, `sum_extWeight_w4_sq_le`), quantitative `LastCross.pairMean`
 comparison for `exteriorExchangeLastTerm` (`abs_exteriorExchangeLastTerm_sub_pairMean_le`), and
 uniform Cauchy–Schwarz bounds (`abs_exteriorExchangeHiTerm_le`,
 `abs_exteriorExchangeLastTerm_le`).
* **Interior `pair` and `quadY` `L²` bounds**: exact `P0` / `P1` expansion of the `mega9Pair` sum
 (`sum_quartet_pair_expand`), uniform `L²` bounds on `quadY` and `mega9Lift (quadY)`
 (`sum_quartet_quadY_sqNorm_le`, `sum_quartet_lift_quadY_sqNorm_le`), and a uniform bound on the
 `pair` average (`abs_sum_quartet_pair_le`).

## 3. Matrix quadratic forms and unconditional uniform polynomial upper-envelope reduction

* Expressing `mega9Energy p t v = v ⬝ᵥ mega9Kernel p t *ᵥ v` gives three compressed matrix
 functions `mega9InteriorMat p` (`4 × 4`), `mega9DeviationMat p` (`3 × 3`), and
 `mega9ExteriorMat p` (`5 × 5`), all `ContinuousOn` `[-2, 2]` whenever `p.V` is positive definite
 on `[-1, 1]` (certified for `finalLow`, `finalMid`, `finalHigh`: `finalLow_V_posDef`,
 `finalMid_V_posDef`, `finalHigh_V_posDef`).
* By Stone–Weierstrass on `[-2, 2]` and elementary symmetrization + diagonal lift, every
 continuous `n × n` matrix function `M` on `[-2, 2]` admits for every `ε > 0` a symmetric matrix
 polynomial `P : MatrixPoly n` satisfying
 `uᵀ M(t) u ≤ uᵀ P(t) u ≤ uᵀ M(t) u + ε ‖u‖₂²` uniformly on `[-2, 2]`
 (`exists_matrixPoly_upper_envelope`, specialized to all three energy blocks in
 `exists_mega9Energy_poly_upper_envelope` and to the `9 × 9` kernel in
 `exists_mega9Kernel_poly_upper_envelope`).
* Consequently, on every prime-field clique `S` (`4 ≤ |S|`),
 `totalChartEnergy p S c ≤ polyChartEnergy P_I P_D P_E S c` and
 `polyChartEnergy P_I P_D P_E S c ≤ totalChartEnergy p S c + ε * (3 + 18 * cliqueM c ^ 2)`
 hold unconditionally (`totalChartEnergy_le_polyChartEnergy`,
 `polyChartEnergy_le_totalChartEnergy_add`), and `polyChartEnergy` expands identically into a
 finite linear combination of pure polynomial finite-field moments
 (`polyChartEnergy_eq_monomial_sums`).

## 4. `FinalPolynomialSourceInput` and lossless equivalence to `FinalSingleScalarSourceInput`

* `PolynomialSourceBound a p H tr` replaces `totalChartEnergy` in `SingleScalarSourceBound` by
 matrix-polynomial upper envelopes `(P_I, P_D, P_E)` on `[-2, 2]` (no matrix inverses, no
 rational resolvents, no measure theory, no free chart vectors).
* Both directions `PolynomialSourceBound.toSingleScalarSourceBound` and
 `SingleScalarSourceBound.toPolynomialSourceBound` are proved unconditionally when `p.c = a.q.c`
 and `p.V` is positive definite on `[-1, 1]`, showing that `FinalPolynomialSourceInput` is
 logically equivalent (`FinalPolynomialSourceInput ↔ FinalSingleScalarSourceInput`) with zero
 loss and non-vacuous envelopes.
* `FinalPolynomialSourceInput` implies the exact frozen `Paley.main` statement at `0.59395`
 (`main_of_polynomialSourceInput`), `paleyCliqueConst < 0.59395`, Table 1 Rows 6–22, and
 Row 12 (`5 / 8`).

## What remains open

All finite-field identities, `L²` / Cauchy–Schwarz / `LastCross` bounds, second-root Schur
decompositions, and uniform polynomial upper-envelope approximations in this module are proved
unconditionally. `FinalPolynomialSourceInput` itself remains the open arithmetic and
operator-comparison hypothesis, where the open-path, marginal-law, and chart-transfer theorems
enter to compare the polynomial finite-field chart traces against the signed/tree source cost.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Higher.FinalReducedSourceOpenWordBridge

open Filter Finset Matrix MeasureTheory Polynomial Topology
open Paley.Spectral Paley.Tree Paley.Higher.Exterior
open Paley.Higher.FinalHigherExteriorCoordsConstruction
open Paley.Higher.FinalCliqueFiniteFieldChartConstruction
open Paley.Higher.FinalFiniteFieldSpectralLimitBridge
open Paley.Higher.FinalStrictCompactnessRepair
open Paley.Higher.FinalOpenPathChartBridge
open Paley.Higher.FinalChartCoreAndRoundingBridge
open Paley.Higher.FinalBoxBoundsAndExteriorReduction
open Paley.Higher.FinalConcreteBoxes Paley.Higher.FinalExteriorDischarge
open Paley.Higher.FinalResidualBridge Paley.Higher.FinalSlotIdentification
open Paley.Higher.FinalCliqueChartBridge Paley.Higher.FinalAssembly
open Paley.Higher.FiniteFieldAnova Paley.Higher.SignedChainBridge
open Paley.FreeProb Paley.FreeProb.FiveFaceCliqueBridge
open scoped BigOperators Polynomial

/-! ## Section 1: Second-root dissenting block, completion of squares, and finite-space transport -/

section SecondRootAlgebra

/-- Positivity of the dissenting block implies strict positive definiteness of `p.xi`. -/
theorem mega9_xi_posDef {p : Mega9OuterParams} (h : (mega9DissentingBlock p).PosDef) :
    p.xi.PosDef := by
  have hsub := h.submatrix (Sum.inl_injective (α := Fin 5) (β := Fin 5))
  have heq : (mega9DissentingBlock p).submatrix Sum.inl Sum.inl = p.xi := by
    ext i j; rfl
  rwa [heq] at hsub

/-- Positivity of the dissenting block implies strict positive definiteness of `p.rho`. -/
theorem mega9_rho_posDef {p : Mega9OuterParams} (h : (mega9DissentingBlock p).PosDef) :
    p.rho.PosDef := by
  have hsub := h.submatrix (Sum.inr_injective (α := Fin 5) (β := Fin 5))
  have heq : (mega9DissentingBlock p).submatrix Sum.inr Sum.inr = (3 : ℝ) • p.rho := by
    ext i j; rfl
  rw [heq] at hsub
  have hsmul := hsub.smul (by norm_num : (0 : ℝ) < 1 / 3)
  simpa only [smul_smul, show (1 / 3 : ℝ) * 3 = 1 by norm_num, one_smul] using hsmul

theorem finalLow_xi_posDef : finalLow.xi.PosDef :=
  mega9_xi_posDef finalLow_dissentingBlock_posDef

theorem finalMid_xi_posDef : finalMid.xi.PosDef :=
  mega9_xi_posDef finalMid_dissentingBlock_posDef

theorem finalHigh_xi_posDef : finalHigh.xi.PosDef :=
  mega9_xi_posDef finalHigh_dissentingBlock_posDef

theorem finalLow_rho_posDef : finalLow.rho.PosDef :=
  mega9_rho_posDef finalLow_dissentingBlock_posDef

theorem finalMid_rho_posDef : finalMid.rho.PosDef :=
  mega9_rho_posDef finalMid_dissentingBlock_posDef

theorem finalHigh_rho_posDef : finalHigh.rho.PosDef :=
  mega9_rho_posDef finalHigh_dissentingBlock_posDef

/-- Explicit coordinate expansion of the bordered cross form `x ⬝ᵥ mega9ZV p *ᵥ v`. -/
theorem mega9ZV_dotProduct_mulVec_eq (p : Mega9OuterParams) (x v : Fin 5 → ℝ) :
    x ⬝ᵥ mega9ZV p *ᵥ v =
      p.zeta * (x 0 * v 0) +
      (∑ r : Fin 3, p.extraZ r * (x 0 * v r.castSucc.succ + x r.castSucc.succ * v 0)) +
      p.second * (x 0 * v 4 + x 4 * v 0) := by
  have hc0 : (0 : Fin 3).castSucc.succ = (1 : Fin 5) := rfl
  have hc1 : (1 : Fin 3).castSucc.succ = (2 : Fin 5) := rfl
  have hc2 : (2 : Fin 3).castSucc.succ = (3 : Fin 5) := rfl
  simp only [mega9ZV, mega9Border, dotProduct, mulVec, Fin.sum_univ_five, Fin.sum_univ_three,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
    hc0, hc1, hc2]
  norm_num
  ring

/-- The pointwise second-root quadratic form entering `mega9_outer_contradiction`. -/
def secondRootQuad (p : Mega9OuterParams) (x v : Fin 5 → ℝ) : ℝ :=
  2 * (x ⬝ᵥ mega9ZV p *ᵥ v) - (x ⬝ᵥ p.xi *ᵥ x + 3 * (v ⬝ᵥ p.rho *ᵥ v))

/-- The optimal second-root response `x*(v) = p.xi⁻¹ *ᵥ mega9ZV p *ᵥ v`. -/
def secondRootOptX (p : Mega9OuterParams) (v : Fin 5 → ℝ) : Fin 5 → ℝ :=
  p.xi⁻¹ *ᵥ (mega9ZV p *ᵥ v)

/-- The `5 × 5` Schur complement `3 • p.rho - (mega9ZV p)ᵀ * p.xi⁻¹ * mega9ZV p` of
`mega9DissentingBlock p` with respect to `p.xi`. -/
def secondRootSchurMat (p : Mega9OuterParams) : Square 5 :=
  (3 : ℝ) • p.rho - (mega9ZV p)ᵀ * p.xi⁻¹ * mega9ZV p

/-- **Exact pointwise completion-of-squares identity** for `secondRootQuad`: whenever `p.xi` is
positive definite, completing the square in `x` splits `secondRootQuad p x v` into the negative
`p.xi`-norm of `x - secondRootOptX p v` minus the Schur quadratic form on `v`. -/
theorem secondRootQuad_eq_complete_square {p : Mega9OuterParams} (hξ : p.xi.PosDef)
    (x v : Fin 5 → ℝ) :
    secondRootQuad p x v =
      -((x - secondRootOptX p v) ⬝ᵥ p.xi *ᵥ (x - secondRootOptX p v)) -
        v ⬝ᵥ secondRootSchurMat p *ᵥ v := by
  let _ := hξ.isUnit.invertible
  have hξ_symm : p.xiᵀ = p.xi := (Matrix.isHermitian_iff_isSymm.mp hξ.isHermitian).eq
  have hZV_symm : (mega9ZV p)ᵀ = mega9ZV p := mega9ZV_symm p
  have hmul : p.xi *ᵥ secondRootOptX p v = mega9ZV p *ᵥ v := by
    unfold secondRootOptX
    rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
  have hcross : secondRootOptX p v ⬝ᵥ p.xi *ᵥ x = x ⬝ᵥ mega9ZV p *ᵥ v := by
    calc secondRootOptX p v ⬝ᵥ p.xi *ᵥ x
        = (p.xiᵀ *ᵥ secondRootOptX p v) ⬝ᵥ x := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = x ⬝ᵥ mega9ZV p *ᵥ v := by rw [hξ_symm, hmul, dotProduct_comm]
  have hopt_sq : secondRootOptX p v ⬝ᵥ p.xi *ᵥ secondRootOptX p v =
      v ⬝ᵥ ((mega9ZV p)ᵀ * p.xi⁻¹ * mega9ZV p) *ᵥ v := by
    rw [hmul, secondRootOptX, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      dotProduct_comm]
  have hexp : (x - secondRootOptX p v) ⬝ᵥ p.xi *ᵥ (x - secondRootOptX p v) =
      x ⬝ᵥ p.xi *ᵥ x - 2 * (x ⬝ᵥ mega9ZV p *ᵥ v) +
        v ⬝ᵥ ((mega9ZV p)ᵀ * p.xi⁻¹ * mega9ZV p) *ᵥ v := by
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hopt_sq, hmul, hcross]
    ring
  have hschur : v ⬝ᵥ secondRootSchurMat p *ᵥ v =
      3 * (v ⬝ᵥ p.rho *ᵥ v) - v ⬝ᵥ ((mega9ZV p)ᵀ * p.xi⁻¹ * mega9ZV p) *ᵥ v := by
    rw [secondRootSchurMat, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul]
  unfold secondRootQuad
  linarith [hexp, hschur]

/-- At the optimal response `x = secondRootOptX p v`, `secondRootQuad` equals the negated Schur
quadratic form identically. -/
theorem secondRootQuad_optX_eq {p : Mega9OuterParams} (hξ : p.xi.PosDef) (v : Fin 5 → ℝ) :
    secondRootQuad p (secondRootOptX p v) v = -(v ⬝ᵥ secondRootSchurMat p *ᵥ v) := by
  rw [secondRootQuad_eq_complete_square hξ, sub_self, Matrix.mulVec_zero, dotProduct_zero,
    neg_zero, zero_sub]

/-- **Pointwise Schur upper bound** on `secondRootQuad`: for every `x, v : Fin 5 → ℝ`,
`secondRootQuad p x v ≤ -(v ⬝ᵥ secondRootSchurMat p *ᵥ v)`. -/
theorem secondRootQuad_le_neg_schur {p : Mega9OuterParams} (hξ : p.xi.PosDef)
    (x v : Fin 5 → ℝ) :
    secondRootQuad p x v ≤ -(v ⬝ᵥ secondRootSchurMat p *ᵥ v) := by
  rw [secondRootQuad_eq_complete_square hξ]
  have hnn : 0 ≤ (x - secondRootOptX p v) ⬝ᵥ p.xi *ᵥ (x - secondRootOptX p v) := by
    simpa only [star_trivial] using hξ.posSemidef.dotProduct_mulVec_nonneg (x - secondRootOptX p v)
  linarith

/-- Whenever `mega9DissentingBlock p` is positive definite, its Schur complement
`secondRootSchurMat p = 3 • p.rho - (mega9ZV p)ᵀ * p.xi⁻¹ * mega9ZV p` is strictly positive
definite. -/
theorem secondRootSchurMat_posDef {p : Mega9OuterParams} (h : (mega9DissentingBlock p).PosDef) :
    (secondRootSchurMat p).PosDef := by
  have hξ : p.xi.PosDef := mega9_xi_posDef h
  have hρ : p.rho.PosDef := mega9_rho_posDef h
  have hξ_inv_symm : (p.xi⁻¹)ᵀ = p.xi⁻¹ :=
    (Matrix.isHermitian_iff_isSymm.mp hξ.inv.isHermitian).eq
  have hρ_symm : p.rhoᵀ = p.rho := (Matrix.isHermitian_iff_isSymm.mp hρ.isHermitian).eq
  have hZV_symm : (mega9ZV p)ᵀ = mega9ZV p := mega9ZV_symm p
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    change (secondRootSchurMat p)ᵀ = secondRootSchurMat p
    rw [secondRootSchurMat, Matrix.transpose_sub, Matrix.transpose_smul, hρ_symm,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hξ_inv_symm,
      Matrix.mul_assoc]
  · let u : Fin 5 ⊕ Fin 5 → ℝ := Sum.elim (secondRootOptX p v) v
    have hu : u ≠ 0 := fun h0 => hv (funext fun i => congrFun h0 (.inr i))
    have hpos := h.dotProduct_mulVec_pos hu
    have he : v ⬝ᵥ mega9ZV p *ᵥ secondRootOptX p v = secondRootOptX p v ⬝ᵥ mega9ZV p *ᵥ v := by
      simpa only [hZV_symm] using
        Matrix.dotProduct_transpose_mulVec (mega9ZV p) v (secondRootOptX p v)
    rw [star_trivial, mega9DissentingBlock, Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim,
      Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_add, dotProduct_add, Matrix.neg_mulVec,
      Matrix.neg_mulVec, dotProduct_neg, dotProduct_neg, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, he] at hpos
    have hopt := secondRootQuad_optX_eq hξ v
    unfold secondRootQuad at hopt
    rw [star_trivial]
    linarith

theorem finalLow_secondRootSchurMat_posDef : (secondRootSchurMat finalLow).PosDef :=
  secondRootSchurMat_posDef finalLow_dissentingBlock_posDef

theorem finalMid_secondRootSchurMat_posDef : (secondRootSchurMat finalMid).PosDef :=
  secondRootSchurMat_posDef finalMid_dissentingBlock_posDef

theorem finalHigh_secondRootSchurMat_posDef : (secondRootSchurMat finalHigh).PosDef :=
  secondRootSchurMat_posDef finalHigh_dissentingBlock_posDef

/-- Nonpositivity of `secondRootQuad p x v` whenever `(mega9DissentingBlock p).PosDef`. -/
theorem secondRootQuad_nonpos {p : Mega9OuterParams} (h : (mega9DissentingBlock p).PosDef)
    (x v : Fin 5 → ℝ) : secondRootQuad p x v ≤ 0 :=
  sub_nonpos.mpr (mega9_dissenting_block_bound h x v)

/-- **Exact finite-Hilbert-space second-root transport identity**: given a 5-tuple of column
vectors `u : Fin 5 → α → ℝ` and a shift operator `ℓ : Matrix α α ℝ` (modeling the degree-raising
isometry with `V_* = ℓ + ℓᵀ`), pairing `x z a = u a z` with `v z a = (ℓᵀ *ᵥ u a) z` recovers
exactly the bilinear operator defect `Z ⊗ (ℓ + ℓᵀ) - Ξ ⊗ I - 3 ρ ⊗ ℓ ℓᵀ`. -/
theorem sum_secondRootQuad_shift_eq {α : Type*} [Fintype α] (p : Mega9OuterParams)
    (u : Fin 5 → α → ℝ) (ℓ : Matrix α α ℝ) :
    ∑ z : α, secondRootQuad p (fun a => u a z) (fun a => (ℓᵀ *ᵥ u a) z) =
      ∑ a : Fin 5, ∑ b : Fin 5,
        (mega9ZV p a b * (u a ⬝ᵥ (ℓ + ℓᵀ) *ᵥ u b) -
          p.xi a b * (u a ⬝ᵥ u b) -
          3 * p.rho a b * ((ℓᵀ *ᵥ u a) ⬝ᵥ (ℓᵀ *ᵥ u b))) := by
  let v : Fin 5 → α → ℝ := fun a => ℓᵀ *ᵥ u a
  have hbil : ∀ (M : Square 5) (f g : Fin 5 → α → ℝ),
      ∑ z : α, (fun a => f a z) ⬝ᵥ M *ᵥ (fun a => g a z) =
        ∑ a : Fin 5, ∑ b : Fin 5, M a b * (f a ⬝ᵥ g b) := fun M f g => by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun z _ => by ring
  have hZV_symm : (mega9ZV p)ᵀ = mega9ZV p := mega9ZV_symm p
  have hshift : 2 * ∑ a : Fin 5, ∑ b : Fin 5, mega9ZV p a b * (u a ⬝ᵥ v b) =
      ∑ a : Fin 5, ∑ b : Fin 5, mega9ZV p a b * (u a ⬝ᵥ (ℓ + ℓᵀ) *ᵥ u b) := by
    have hflip : ∑ a : Fin 5, ∑ b : Fin 5, mega9ZV p a b * (u a ⬝ᵥ ℓ *ᵥ u b) =
        ∑ a : Fin 5, ∑ b : Fin 5, mega9ZV p a b * (u a ⬝ᵥ ℓᵀ *ᵥ u b) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      have hZab : mega9ZV p b a = mega9ZV p a b := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hZV_symm a) b
      rw [hZab, Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose]
    have hadd : ∀ a b : Fin 5,
        u a ⬝ᵥ (ℓ + ℓᵀ) *ᵥ u b = u a ⬝ᵥ ℓ *ᵥ u b + u a ⬝ᵥ ℓᵀ *ᵥ u b := fun a b => by
      rw [Matrix.add_mulVec, dotProduct_add]
    simp_rw [hadd, mul_add, Finset.sum_add_distrib]
    linarith [hflip]
  simp only [secondRootQuad, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hbil (mega9ZV p) u v, hbil p.xi u u, hbil p.rho v v, hshift]
  have h3 : ∑ a : Fin 5, ∑ b : Fin 5, 3 * p.rho a b * (v a ⬝ᵥ v b) =
      3 * ∑ a : Fin 5, ∑ b : Fin 5, p.rho a b * (v a ⬝ᵥ v b) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  change _ - (_ + 3 * ∑ a : Fin 5, ∑ b : Fin 5, p.rho a b * (v a ⬝ᵥ v b)) =
    _ - _ - ∑ a : Fin 5, ∑ b : Fin 5, 3 * p.rho a b * (v a ⬝ᵥ v b)
  rw [h3]
  ring

/-- Weighted finite-field exterior second-root vector `√(extWeight S j) • cliqueExtVec S κ j`
on `extIndex S`. -/
def cliqueSecondRootX {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) (κ : ℝ) (j : extIndex S) : Fin 5 → ℝ :=
  Real.sqrt (extWeight S j) • cliqueExtVec S κ j

/-- Shifted exterior second-root vector `v_j(a) = (ℓᵀ *ᵥ (√β · w_a))_j` on `extIndex S`. -/
def cliqueSecondRootV {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) (κ : ℝ) (ℓ : Matrix (extIndex S) (extIndex S) ℝ)
    (j : extIndex S) (a : Fin 5) : ℝ :=
  (ℓᵀ *ᵥ fun z : extIndex S => Real.sqrt (extWeight S z) * cliqueExtVec S κ z a) j

/-- Exact bilinear operator identity for the canonical exterior second-root vectors on `extIndex S`
under any shift matrix `ℓ : Matrix (extIndex S) (extIndex S) ℝ`. -/
theorem sum_cliqueSecondRoot_eq {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (p : Mega9OuterParams) (S : Finset (Option K)) (κ : ℝ)
    (ℓ : Matrix (extIndex S) (extIndex S) ℝ) :
    let u : Fin 5 → extIndex S → ℝ :=
      fun a z => Real.sqrt (extWeight S z) * cliqueExtVec S κ z a
    ∑ j : extIndex S,
        secondRootQuad p (cliqueSecondRootX S κ j) (cliqueSecondRootV S κ ℓ j) =
      ∑ a : Fin 5, ∑ b : Fin 5,
        (mega9ZV p a b * (u a ⬝ᵥ (ℓ + ℓᵀ) *ᵥ u b) -
          p.xi a b * (u a ⬝ᵥ u b) -
          3 * p.rho a b * ((ℓᵀ *ᵥ u a) ⬝ᵥ (ℓᵀ *ᵥ u b))) := by
  intro u
  exact sum_secondRootQuad_shift_eq p u ℓ

end SecondRootAlgebra

/-! ## Section 2: Exact finite-field decomposition and uniform bounds for `reducedSourceBalance` -/

section ReducedBalanceDecomposition

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

omit [Field K] [Fintype K] in
private lemma sum_orderedQuadruples_by_tail_local (S : Finset (Option K))
    (G : Option K → Option K × Option K × Option K → ℝ) :
    ∑ q ∈ Quartet.orderedQuadruples S, G q.1 q.2 =
      ∑ t ∈ Spectral.orderedTriples S,
        ∑ w ∈ ((S.erase t.1).erase t.2.1).erase t.2.2, G w t := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun q _ => ⟨q.2, q.1⟩) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Quartet.orderedQuadruples, Finset.mem_filter, Finset.mem_product] at hq
    simp only [Finset.mem_sigma, Spectral.orderedTriples, Finset.mem_filter, Finset.mem_product,
      Finset.mem_erase]
    exact ⟨⟨⟨hq.1.2.1, hq.1.2.2.1, hq.1.2.2.2⟩, hq.2.2.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2⟩,
      hq.2.2.2.1, hq.2.2.1, hq.2.1, hq.1.1⟩
  · intro q₁ _ q₂ _ h
    exact Prod.ext (by simpa using (Sigma.mk.inj_iff.mp h).2) (congrArg Sigma.fst h)
  · intro ⟨t, w⟩ htw
    simp only [Finset.mem_sigma, Spectral.orderedTriples, Finset.mem_filter, Finset.mem_product,
      Finset.mem_erase] at htw
    refine ⟨(w, t), ?_, rfl⟩
    simp only [Quartet.orderedQuadruples, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨htw.2.2.2.2, htw.1.1.1, htw.1.1.2.1, htw.1.1.2.2⟩,
      htw.2.2.2.1, htw.2.2.1, htw.2.1, htw.1.2.1, htw.1.2.2.1, htw.1.2.2.2⟩
  · intro _ _; rfl

omit [Field K] [Fintype K] in
private lemma card_triple_erase {S : Finset (Option K)} (hS : 4 ≤ S.card)
    {t : Option K × Option K × Option K} (ht : t ∈ Spectral.orderedTriples S) :
    ((((S.erase t.1).erase t.2.1).erase t.2.2).card : ℝ) = (S.card : ℝ) - 3 := by
  obtain ⟨⟨h1, h2, h3⟩, h12, h13, h23⟩ := by
    simpa only [Spectral.orderedTriples, Finset.mem_filter, Finset.mem_product] using ht
  have hm2 : t.2.1 ∈ S.erase t.1 := Finset.mem_erase.mpr ⟨h12.symm, h2⟩
  have hm3 : t.2.2 ∈ (S.erase t.1).erase t.2.1 :=
    Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm, h3⟩⟩
  rw [Finset.card_erase_of_mem hm3, Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem h1,
    Nat.sub_sub, Nat.sub_sub, Nat.cast_sub (by omega : 3 ≤ S.card)]
  norm_num

omit [Field K] [Fintype K] in
/-- Exact cardinality factorization `|orderedQuadruples S| = (|S| - 3) * |orderedTriples S|`. -/
theorem card_orderedQuadruples_eq_mul_orderedTriples {S : Finset (Option K)} (hS : 4 ≤ S.card) :
    ((Quartet.orderedQuadruples S).card : ℝ) =
      ((S.card : ℝ) - 3) * ((Spectral.orderedTriples S).card : ℝ) := by
  have h1 : ((Quartet.orderedQuadruples S).card : ℝ) =
      ∑ q ∈ Quartet.orderedQuadruples S, (1 : ℝ) := by simp
  rw [h1, sum_orderedQuadruples_by_tail_local S (fun _ _ => (1 : ℝ))]
  have hinner : ∀ t ∈ Spectral.orderedTriples S,
      ∑ _w ∈ ((S.erase t.1).erase t.2.1).erase t.2.2, (1 : ℝ) = (S.card : ℝ) - 3 := by
    intro t ht
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_triple_erase hS ht]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]

omit [Field K] [Fintype K] in
/-- **Exact triple-chart reduction**: averaging any function of the omitted triple `(q₁, q₂, q₃)`
over `quartetIndex S` coincides identically with its uniform average over
`Spectral.orderedTriples S`. -/
theorem sum_quartet_of_triple {S : Finset (Option K)} (hS : 4 ≤ S.card)
    (Φ : Option K → Option K → Option K → ℝ) :
    ∑ q : quartetIndex S, quartetWeight S q * Φ q.val.2.1 q.val.2.2.1 q.val.2.2.2 =
      ((Spectral.orderedTriples S).card : ℝ)⁻¹ *
        ∑ t ∈ Spectral.orderedTriples S, Φ t.1 t.2.1 t.2.2 := by
  have hn3 : (S.card : ℝ) - 3 ≠ 0 := by
    have : (4 : ℝ) ≤ S.card := by exact_mod_cast hS
    linarith
  simp only [quartetWeight, ← Finset.mul_sum]
  rw [Finset.sum_coe_sort (Quartet.orderedQuadruples S) (fun q => Φ q.2.1 q.2.2.1 q.2.2.2),
    sum_orderedQuadruples_by_tail_local S (fun _ t => Φ t.1 t.2.1 t.2.2)]
  have hinner : ∀ t ∈ Spectral.orderedTriples S,
      ∑ _w ∈ ((S.erase t.1).erase t.2.1).erase t.2.2, Φ t.1 t.2.1 t.2.2 =
        ((S.card : ℝ) - 3) * Φ t.1 t.2.1 t.2.2 := fun t ht => by
    rw [Finset.sum_const, nsmul_eq_mul, card_triple_erase hS ht]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum,
    card_orderedQuadruples_eq_mul_orderedTriples hS]
  field_simp

/-- **Exact quartet-to-triple pairing identity**: averaging `φ (quartetVal q) * Φ (q₁, q₂, q₃)`
over `quartetIndex S` coincides identically with the `Spectral.orderedTriples S` average of
`tripleAvg S φ t * Φ t`. -/
theorem sum_quartet_val_mul_triple {S : Finset (Option K)} (hS : 4 ≤ S.card)
    (φ : ℝ → ℝ) (Φ : Option K → Option K → Option K → ℝ) :
    ∑ q : quartetIndex S,
        quartetWeight S q * (φ (quartetVal q) * Φ q.val.2.1 q.val.2.2.1 q.val.2.2.2) =
      ((Spectral.orderedTriples S).card : ℝ)⁻¹ *
        ∑ t ∈ Spectral.orderedTriples S, tripleAvg S φ t.1 t.2.1 t.2.2 * Φ t.1 t.2.1 t.2.2 := by
  have hn3 : (S.card : ℝ) - 3 ≠ 0 := by
    have : (4 : ℝ) ≤ S.card := by exact_mod_cast hS
    linarith
  simp only [quartetWeight, quartetVal, ← Finset.mul_sum]
  rw [Finset.sum_coe_sort (Quartet.orderedQuadruples S)
      (fun q => φ (Quartet.quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2) * Φ q.2.1 q.2.2.1 q.2.2.2),
    sum_orderedQuadruples_by_tail_local S
      (fun w t => φ (Quartet.quartetV K w t.1 t.2.1 t.2.2) * Φ t.1 t.2.1 t.2.2)]
  have hinner : ∀ t ∈ Spectral.orderedTriples S,
      ∑ w ∈ ((S.erase t.1).erase t.2.1).erase t.2.2,
          φ (Quartet.quartetV K w t.1 t.2.1 t.2.2) * Φ t.1 t.2.1 t.2.2 =
        ((S.card : ℝ) - 3) * (tripleAvg S φ t.1 t.2.1 t.2.2 * Φ t.1 t.2.1 t.2.2) := by
    intro t _
    have hrot : ∀ w : Option K,
        Quartet.quartetV K w t.1 t.2.1 t.2.2 = Quartet.quartetV K t.1 t.2.1 t.2.2 w := fun w => by
      unfold Quartet.quartetV
      congr 1
      exact Finset.sum_congr rfl fun z _ => by ring
    simp_rw [hrot, ← Finset.sum_mul, tripleAvg]
    field_simp
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum,
    card_orderedQuadruples_eq_mul_orderedTriples hS]
  field_simp

/-- Pointwise expansion of `mega9Fee (uncharged p) t` on `mega9Lift z`. -/
theorem mega9Fee_uncharged_quad_eq (p : Mega9OuterParams) (t : ℝ) (z : Fin 3 → ℝ) :
    mega9Lift z ⬝ᵥ mega9Fee (uncharged p) t *ᵥ mega9Lift z =
      2 * ((t ^ 2 - 1) * p.feeTerms 0 + (t ^ 3 - 2 * t) * p.feeTerms 1) +
      ∑ r : Fin 3, ∑ s : Fin 3,
        (if r = 0 ∧ s = 0 then 0 else p.fee r.succ s.succ) * (z r * z s) := by
  simp only [mega9Fee, uncharged, mega9Lift, dotProduct, mulVec, Matrix.of_apply,
    Fin.sum_univ_four, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  norm_num
  ring

/-- **Exact finite-field decomposition of `interiorFeeTerm p S`** into the `quartetVal` Chebyshev
`U₂ / U₃` average plus the `Spectral.orderedTriples S` quadratic form in `cliqueTripleVec S p.c`. -/
theorem interiorFeeTerm_eq (p : Mega9OuterParams) {S : Finset (Option K)} (hS : 4 ≤ S.card) :
    interiorFeeTerm p S =
      2 * p.feeTerms 0 * (∑ q : quartetIndex S, quartetWeight S q * (quartetVal q ^ 2 - 1)) +
      2 * p.feeTerms 1 *
        (∑ q : quartetIndex S, quartetWeight S q * (quartetVal q ^ 3 - 2 * quartetVal q)) +
      ∑ r : Fin 3, ∑ s : Fin 3,
        (if r = 0 ∧ s = 0 then 0 else p.fee r.succ s.succ) *
          (((Spectral.orderedTriples S).card : ℝ)⁻¹ *
            ∑ t ∈ Spectral.orderedTriples S,
              cliqueTripleVec S p.c t.1 t.2.1 t.2.2 r *
                cliqueTripleVec S p.c t.1 t.2.1 t.2.2 s) := by
  have hpt : ∀ q : quartetIndex S,
      quartetWeight S q * (mega9Lift (quadZ₁ (cliqueTripleVec S p.c) q) ⬝ᵥ
          mega9Fee (uncharged p) (quartetVal q) *ᵥ mega9Lift (quadZ₁ (cliqueTripleVec S p.c) q)) =
        2 * p.feeTerms 0 * (quartetWeight S q * (quartetVal q ^ 2 - 1)) +
        2 * p.feeTerms 1 * (quartetWeight S q * (quartetVal q ^ 3 - 2 * quartetVal q)) +
        ∑ r : Fin 3, ∑ s : Fin 3,
          (if r = 0 ∧ s = 0 then 0 else p.fee r.succ s.succ) *
            (quartetWeight S q * (quadZ₁ (cliqueTripleVec S p.c) q r *
              quadZ₁ (cliqueTripleVec S p.c) q s)) := fun q => by
    rw [mega9Fee_uncharged_quad_eq, mul_add, Finset.mul_sum]
    have hsum : ∑ r : Fin 3, quartetWeight S q * ∑ s : Fin 3,
          (if r = 0 ∧ s = 0 then 0 else p.fee r.succ s.succ) *
            (quadZ₁ (cliqueTripleVec S p.c) q r * quadZ₁ (cliqueTripleVec S p.c) q s) =
        ∑ r : Fin 3, ∑ s : Fin 3, (if r = 0 ∧ s = 0 then 0 else p.fee r.succ s.succ) *
          (quartetWeight S q * (quadZ₁ (cliqueTripleVec S p.c) q r *
            quadZ₁ (cliqueTripleVec S p.c) q s)) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [hsum]
    ring
  unfold interiorFeeTerm
  rw [Finset.sum_congr rfl fun q _ => hpt q, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  exact sum_quartet_of_triple hS
    (fun a b c => cliqueTripleVec S p.c a b c r * cliqueTripleVec S p.c a b c s)

/-- Unconditional uniform prime-field bound on `interiorFeeTerm p S`. -/
theorem abs_interiorFeeTerm_le {p₀ : ℕ} [Fact p₀.Prime] (hp4 : p₀ % 4 = 1)
    (p : Mega9OuterParams) {S : Finset (Option (ZMod p₀))} (hS : 4 ≤ S.card) :
    |interiorFeeTerm p S| ≤
      (6 * |p.feeTerms 0| + 8 * |p.feeTerms 1|) +
      (∑ r : Fin 3, ∑ s : Fin 3, |if r = 0 ∧ s = 0 then 0 else p.fee r.succ s.succ|) *
        cliqueM p.c ^ 2 := by
  have hpt : ∀ q : quartetIndex S,
      |mega9Lift (quadZ₁ (cliqueTripleVec S p.c) q) ⬝ᵥ
          mega9Fee (uncharged p) (quartetVal q) *ᵥ mega9Lift (quadZ₁ (cliqueTripleVec S p.c) q)| ≤
        (6 * |p.feeTerms 0| + 8 * |p.feeTerms 1|) +
        (∑ r : Fin 3, ∑ s : Fin 3, |if r = 0 ∧ s = 0 then 0 else p.fee r.succ s.succ|) *
          cliqueM p.c ^ 2 := by
    intro q
    rw [mega9Fee_uncharged_quad_eq]
    have hV : quartetVal q ∈ Set.Icc (-2 : ℝ) 2 := quartetVal_mem_Icc hp4 q
    have habs : |quartetVal q| ≤ 2 := abs_le.mpr hV
    have hsq : quartetVal q ^ 2 ≤ 4 := by nlinarith [hV.1, hV.2]
    have hu2 : |quartetVal q ^ 2 - 1| ≤ 3 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg (quartetVal q)], by linarith⟩
    have hu3 : |quartetVal q ^ 3 - 2 * quartetVal q| ≤ 4 := by
      have hfac : quartetVal q ^ 3 - 2 * quartetVal q = quartetVal q * (quartetVal q ^ 2 - 2) := by
        ring
      have h2 : |quartetVal q ^ 2 - 2| ≤ 2 :=
        abs_le.mpr ⟨by nlinarith [sq_nonneg (quartetVal q)], by linarith⟩
      rw [hfac, abs_mul]
      calc |quartetVal q| * |quartetVal q ^ 2 - 2| ≤ 2 * 2 :=
            mul_le_mul habs h2 (abs_nonneg _) (by norm_num)
        _ = 4 := by norm_num
    have h1 : |2 * ((quartetVal q ^ 2 - 1) * p.feeTerms 0 +
          (quartetVal q ^ 3 - 2 * quartetVal q) * p.feeTerms 1)| ≤
        6 * |p.feeTerms 0| + 8 * |p.feeTerms 1| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)) ?_
      rw [abs_mul, abs_mul]
      have h1a := mul_le_mul_of_nonneg_right hu2 (abs_nonneg (p.feeTerms 0))
      have h1b := mul_le_mul_of_nonneg_right hu3 (abs_nonneg (p.feeTerms 1))
      linarith
    have h2 : |∑ r : Fin 3, ∑ s : Fin 3,
          (if r = 0 ∧ s = 0 then 0 else p.fee r.succ s.succ) *
            (quadZ₁ (cliqueTripleVec S p.c) q r * quadZ₁ (cliqueTripleVec S p.c) q s)| ≤
        (∑ r : Fin 3, ∑ s : Fin 3, |if r = 0 ∧ s = 0 then 0 else p.fee r.succ s.succ|) *
          cliqueM p.c ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun r _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [abs_mul, abs_mul, sq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (quadZ₁_bound hp4 hS p.c q r) (quadZ₁_bound hp4 hS p.c q s)
          (abs_nonneg _) (cliqueM_nonneg p.c))
        (abs_nonneg _)
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  unfold interiorFeeTerm
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ q : quartetIndex S, |quartetWeight S q * _|
      ≤ ∑ q : quartetIndex S, quartetWeight S q *
          ((6 * |p.feeTerms 0| + 8 * |p.feeTerms 1|) +
          (∑ r : Fin 3, ∑ s : Fin 3, |if r = 0 ∧ s = 0 then 0 else p.fee r.succ s.succ|) *
            cliqueM p.c ^ 2) := by
        refine Finset.sum_le_sum fun q _ => ?_
        rw [abs_mul, abs_of_nonneg (quartetWeight_nonneg S q)]
        exact mul_le_mul_of_nonneg_left (hpt q) (quartetWeight_nonneg S q)
    _ = (∑ q : quartetIndex S, quartetWeight S q) * _ := (Finset.sum_mul ..).symm
    _ = _ := by rw [quartetWeight_sum hS, one_mul]

/-- Pointwise expansion of `mega9Lift z ⬝ᵥ mega9Border p.lam4 *ᵥ mega9Lift z`. -/
theorem mega9Border_lam4_quad_eq (p : Mega9OuterParams) (z : Fin 3 → ℝ) :
    mega9Lift z ⬝ᵥ mega9Border p.lam4 *ᵥ mega9Lift z =
      p.lam4 0 + 2 * ∑ r : Fin 3, p.lam4 r.succ * z r := by
  simp only [mega9Border, mega9Lift, dotProduct, mulVec, Matrix.of_apply,
    Fin.sum_univ_four, Fin.sum_univ_three]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  rw [Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- **Exact finite-field decomposition of `interiorLamTerm p S`** into `E[mega9F p (quartetVal q)]`
plus `Spectral.orderedTriples S` pairings of `tripleAvg S (mega9F p)` with `cliqueTripleVec S p.c`.
-/
theorem interiorLamTerm_eq (p : Mega9OuterParams) {S : Finset (Option K)} (hS : 4 ≤ S.card) :
    interiorLamTerm p S =
      p.c * p.lam4 0 * (∑ q : quartetIndex S, quartetWeight S q * mega9F p (quartetVal q)) +
      2 * p.c * ∑ r : Fin 3, p.lam4 r.succ *
        (((Spectral.orderedTriples S).card : ℝ)⁻¹ *
          ∑ t ∈ Spectral.orderedTriples S,
            tripleAvg S (mega9F p) t.1 t.2.1 t.2.2 * cliqueTripleVec S p.c t.1 t.2.1 t.2.2 r) := by
  have hpt : ∀ q : quartetIndex S,
      quartetWeight S q * (p.c * mega9F p (quartetVal q) *
          (mega9Lift (quadZ₁ (cliqueTripleVec S p.c) q) ⬝ᵥ
            mega9Border p.lam4 *ᵥ mega9Lift (quadZ₁ (cliqueTripleVec S p.c) q))) =
        p.c * p.lam4 0 * (quartetWeight S q * mega9F p (quartetVal q)) +
        2 * p.c * ∑ r : Fin 3, p.lam4 r.succ *
          (quartetWeight S q *
            (mega9F p (quartetVal q) * quadZ₁ (cliqueTripleVec S p.c) q r)) := fun q => by
    rw [mega9Border_lam4_quad_eq, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · ring
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
  unfold interiorLamTerm
  rw [Finset.sum_congr rfl fun q _ => hpt q, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  congr 2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  exact sum_quartet_val_mul_triple hS (mega9F p) (fun a b c => cliqueTripleVec S p.c a b c r)

/-- Pointwise bound `|mega9F p t| ≤ 3 + 4 |p.mix|` on `[-2, 2]`. -/
theorem abs_mega9F_le (p : Mega9OuterParams) {t : ℝ} (ht : t ∈ Set.Icc (-2 : ℝ) 2) :
    |mega9F p t| ≤ 3 + 4 * |p.mix| := by
  have habs : |t| ≤ 2 := abs_le.mpr ht
  have hsq : t ^ 2 ≤ 4 := by nlinarith [ht.1, ht.2]
  have hu2 : |t ^ 2 - 1| ≤ 3 := abs_le.mpr ⟨by nlinarith [sq_nonneg t], by linarith⟩
  have hu3 : |t ^ 3 - 2 * t| ≤ 4 := by
    have hfac : t ^ 3 - 2 * t = t * (t ^ 2 - 2) := by ring
    have h2 : |t ^ 2 - 2| ≤ 2 := abs_le.mpr ⟨by nlinarith [sq_nonneg t], by linarith⟩
    rw [hfac, abs_mul]
    calc |t| * |t ^ 2 - 2| ≤ 2 * 2 := mul_le_mul habs h2 (abs_nonneg _) (by norm_num)
      _ = 4 := by norm_num
  unfold mega9F
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have h3 := mul_le_mul_of_nonneg_left hu3 (abs_nonneg p.mix)
  linarith

/-- Unconditional uniform prime-field bound on `interiorLamTerm p S`. -/
theorem abs_interiorLamTerm_le {p₀ : ℕ} [Fact p₀.Prime] (hp4 : p₀ % 4 = 1)
    (p : Mega9OuterParams) {S : Finset (Option (ZMod p₀))} (hS : 4 ≤ S.card) :
    |interiorLamTerm p S| ≤
      |p.c| * (3 + 4 * |p.mix|) *
        (|p.lam4 0| + 2 * cliqueM p.c * ∑ r : Fin 3, |p.lam4 r.succ|) := by
  have hpt : ∀ q : quartetIndex S,
      |p.c * mega9F p (quartetVal q) *
          (mega9Lift (quadZ₁ (cliqueTripleVec S p.c) q) ⬝ᵥ
            mega9Border p.lam4 *ᵥ mega9Lift (quadZ₁ (cliqueTripleVec S p.c) q))| ≤
        |p.c| * (3 + 4 * |p.mix|) *
          (|p.lam4 0| + 2 * cliqueM p.c * ∑ r : Fin 3, |p.lam4 r.succ|) := by
    intro q
    rw [abs_mul, abs_mul, mega9Border_lam4_quad_eq]
    have hF := abs_mega9F_le p (quartetVal_mem_Icc hp4 q)
    have hL : |p.lam4 0 + 2 * ∑ r : Fin 3, p.lam4 r.succ * quadZ₁ (cliqueTripleVec S p.c) q r| ≤
        |p.lam4 0| + 2 * cliqueM p.c * ∑ r : Fin 3, |p.lam4 r.succ| := by
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hsum : |∑ r : Fin 3, p.lam4 r.succ * quadZ₁ (cliqueTripleVec S p.c) q r| ≤
          cliqueM p.c * ∑ r : Fin 3, |p.lam4 r.succ| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun r _ => ?_
        rw [abs_mul, mul_comm (cliqueM p.c)]
        exact mul_le_mul_of_nonneg_left (quadZ₁_bound hp4 hS p.c q r) (abs_nonneg _)
      linarith
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hF (abs_nonneg p.c)) hL (abs_nonneg _) (by positivity)
  unfold interiorLamTerm
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ q : quartetIndex S, |quartetWeight S q * _|
      ≤ ∑ q : quartetIndex S, quartetWeight S q *
          (|p.c| * (3 + 4 * |p.mix|) *
            (|p.lam4 0| + 2 * cliqueM p.c * ∑ r : Fin 3, |p.lam4 r.succ|)) := by
        refine Finset.sum_le_sum fun q _ => ?_
        rw [abs_mul, abs_of_nonneg (quartetWeight_nonneg S q)]
        exact mul_le_mul_of_nonneg_left (hpt q) (quartetWeight_nonneg S q)
    _ = (∑ q : quartetIndex S, quartetWeight S q) * _ := (Finset.sum_mul ..).symm
    _ = _ := by rw [quartetWeight_sum hS, one_mul]

/-- Exact split of `exteriorDeltaTerm p S` into the `U₂(s/2) = s² - 1` and
`U₃(s/2) = s³ - 2 s` weighted exterior `w₀²` moments. -/
theorem exteriorDeltaTerm_eq_split (p : Mega9OuterParams) (S : Finset (Option K)) :
    exteriorDeltaTerm p S =
      2 * p.delta * (∑ j : extIndex S, extWeight S j * ((extVal j ^ 2 - 1) * (extW0 S j) ^ 2)) +
      2 * p.delta * p.mix *
        (∑ j : extIndex S, extWeight S j * ((extVal j ^ 3 - 2 * extVal j) * (extW0 S j) ^ 2)) := by
  unfold exteriorDeltaTerm
  have hpt : ∀ j : extIndex S,
      extWeight S j * (mega9F p (extVal j) * (extW0 S j) ^ 2) =
        extWeight S j * ((extVal j ^ 2 - 1) * (extW0 S j) ^ 2) +
        p.mix * (extWeight S j * ((extVal j ^ 3 - 2 * extVal j) * (extW0 S j) ^ 2)) := fun j => by
    unfold mega9F; ring
  rw [Finset.sum_congr rfl fun j _ => hpt j, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Unconditional uniform prime-field bound `|exteriorDeltaTerm p S| ≤ 2 |p.delta| (3 + 4 |p.mix|)`.
-/
theorem abs_exteriorDeltaTerm_le {p₀ : ℕ} [Fact p₀.Prime] (hp4 : p₀ % 4 = 1)
    (p : Mega9OuterParams) {S : Finset (Option (ZMod p₀))}
    (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR (ZMod p₀) a b = 1) (hS : S.Nonempty) :
    |exteriorDeltaTerm p S| ≤ 2 * |p.delta| * (3 + 4 * |p.mix|) := by
  have hq : Fintype.card (ZMod p₀) % 4 = 1 := by simpa [ZMod.card] using hp4
  unfold exteriorDeltaTerm
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j : extIndex S, |extWeight S j * (mega9F p (extVal j) * (extW0 S j) ^ 2)|
      ≤ ∑ j : extIndex S, (3 + 4 * |p.mix|) * (extWeight S j * (extW0 S j) ^ 2) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (extWeight_nonneg S j),
          abs_of_nonneg (sq_nonneg (extW0 S j))]
        have hF := abs_mega9F_le p (extVal_mem_Icc hp4 j)
        have hnn : 0 ≤ extWeight S j * (extW0 S j) ^ 2 :=
          mul_nonneg (extWeight_nonneg S j) (sq_nonneg _)
        calc extWeight S j * (|mega9F p (extVal j)| * (extW0 S j) ^ 2)
            = |mega9F p (extVal j)| * (extWeight S j * (extW0 S j) ^ 2) := by ring
          _ ≤ (3 + 4 * |p.mix|) * (extWeight S j * (extW0 S j) ^ 2) :=
            mul_le_mul_of_nonneg_right hF hnn
    _ = (3 + 4 * |p.mix|) * ∑ j : extIndex S, extWeight S j * (extW0 S j) ^ 2 :=
        (Finset.mul_sum ..).symm
    _ ≤ (3 + 4 * |p.mix|) * 1 :=
        mul_le_mul_of_nonneg_left (sum_extWeight_w0_sq_le_one hq hcl hS) (by positivity)
    _ = 3 + 4 * |p.mix| := mul_one _

/-- The `w₀ · w₁..₃` exterior weighted-exchange subterm of `exteriorExchangeTerm p S`. -/
def exteriorExchangeHiTerm (p : Mega9OuterParams) (S : Finset (Option K)) : ℝ :=
  2 * ∑ j : extIndex S, extWeight S j *
    (extW0 S j * ∑ r : Fin 3,
      (extVal j * p.exchange 0 r + mega9F p (extVal j) * p.exchange 1 r) *
        cliqueExtWHi S p.c j r.castSucc)

/-- The `w₀ · w₄` last-cross subterm of `exteriorExchangeTerm p S`. -/
def exteriorExchangeLastTerm (p : Mega9OuterParams) (S : Finset (Option K)) : ℝ :=
  2 * ∑ j : extIndex S, extWeight S j *
    (extW0 S j * (extVal j * p.exchangeLast 0 + mega9F p (extVal j) * p.exchangeLast 1) *
      cliqueExtWHi S p.c j 3)

/-- Exact split `exteriorExchangeTerm = exteriorExchangeHiTerm + exteriorExchangeLastTerm`. -/
theorem exteriorExchangeTerm_eq_add (p : Mega9OuterParams) (S : Finset (Option K)) :
    exteriorExchangeTerm p S = exteriorExchangeHiTerm p S + exteriorExchangeLastTerm p S := by
  unfold exteriorExchangeTerm exteriorExchangeHiTerm exteriorExchangeLastTerm
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma keep_sq_le_one_local (i j k z : Option K) : LastCross.keep i j k z ^ 2 ≤ 1 := by
  unfold LastCross.keep
  split_ifs <;> norm_num

private lemma mask_sq_le_one_local (hq : Fintype.card K % 4 = 1) {S : Finset (Option K)}
    {i j k z : Option K} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hz : z ∈ Sᶜ) :
    TwoCopies.mask i j k z ^ 2 ≤ 1 := by
  rw [← keep_eq_mask_on_compl hq hi hj hk hz]
  exact keep_sq_le_one_local i j k z

/-- **Unconditional individual coordinate `L²` bound on `w_{r+1}` (`r : Fin 3`)**:
`∑ j : extIndex S, extWeight S j * (cliqueExtWHi S κ j r.castSucc) ^ 2 ≤ cliqueM κ ^ 2`. -/
theorem sum_extWeight_wHi_r_sq_le {p₀ : ℕ} [Fact p₀.Prime] (hp4 : p₀ % 4 = 1)
    {S : Finset (Option (ZMod p₀))} (hS : 4 ≤ S.card) (κ : ℝ) (r : Fin 3) :
    ∑ j : extIndex S, extWeight S j * (cliqueExtWHi S κ j r.castSucc) ^ 2 ≤ cliqueM κ ^ 2 := by
  have hq : Fintype.card (ZMod p₀) % 4 = 1 := by simpa [ZMod.card] using hp4
  have hn : (0 : ℝ) < S.card := Nat.cast_pos.mpr (by omega)
  have hinner : ∀ (i j k : ↥S),
      ∑ z : ↥(Sᶜ), (cliqueExtWHi S κ (i, j, k, z) r.castSucc) ^ 2 ≤ cliqueM κ ^ 2 := by
    intro i j k
    by_cases hd : i.val ≠ j.val ∧ i.val ≠ k.val ∧ j.val ≠ k.val
    · have hterm : ∀ z : ↥(Sᶜ),
          cliqueExtWHi S κ (i, j, k, z) r.castSucc =
            TwoCopies.mask i.val j.val k.val z.val *
              (projU (ZMod p₀) *ᵥ cliqueWeightedInput S κ i.val j.val k.val r) z.val := fun z => by
        have hdz : extDistinct (i, j, k, z) := hd
        fin_cases r <;> simp [cliqueExtWHi, hdz]
      simp_rw [hterm]
      rw [Finset.sum_coe_sort (Sᶜ) (fun z => (TwoCopies.mask i.val j.val k.val z *
        (projU (ZMod p₀) *ᵥ cliqueWeightedInput S κ i.val j.val k.val r) z) ^ 2)]
      let u := cliqueWeightedInput S κ i.val j.val k.val r
      calc ∑ z ∈ Sᶜ, (TwoCopies.mask i.val j.val k.val z * (projU (ZMod p₀) *ᵥ u) z) ^ 2
          ≤ ∑ z ∈ Sᶜ, ((projU (ZMod p₀) *ᵥ u) z) ^ 2 := by
            refine Finset.sum_le_sum fun z hz => ?_
            rw [mul_pow]
            exact mul_le_of_le_one_left (sq_nonneg _)
              (mask_sq_le_one_local hq i.property j.property k.property hz)
        _ ≤ ∑ z : Option (ZMod p₀), ((projU (ZMod p₀) *ᵥ u) z) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        _ = u ⬝ᵥ u := by simpa only [dotProduct, sq] using dotProduct_projU_mulVec hq u u
        _ ≤ cliqueM κ ^ 2 := dotProduct_cliqueWeightedInput_self_le hp4 hS κ
            i.property j.property k.property hd.1 hd.2.1 hd.2.2 r
    · have hz : ∀ z : ↥(Sᶜ), (cliqueExtWHi S κ (i, j, k, z) r.castSucc) ^ 2 = 0 := fun z => by
        have hnd : ¬ extDistinct (i, j, k, z) := hd
        simp [cliqueExtWHi, hnd]
      simp_rw [hz, Finset.sum_const_zero]
      positivity
  simp only [extWeight, ← Finset.mul_sum, Fintype.sum_prod_type]
  have htot :
      ∑ i : ↥S, ∑ j : ↥S, ∑ k : ↥S, ∑ z : ↥(Sᶜ),
          (cliqueExtWHi S κ (i, j, k, z) r.castSucc) ^ 2 ≤
        (S.card : ℝ) ^ 3 * cliqueM κ ^ 2 := by
    calc _ ≤ ∑ _i : ↥S, ∑ _j : ↥S, ∑ _k : ↥S, cliqueM κ ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum fun k _ => hinner i j k
      _ = (S.card : ℝ) ^ 3 * cliqueM κ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
  calc ((S.card : ℝ)⁻¹) ^ 3 * _
      ≤ ((S.card : ℝ)⁻¹) ^ 3 * ((S.card : ℝ) ^ 3 * cliqueM κ ^ 2) :=
        mul_le_mul_of_nonneg_left htot (by positivity)
    _ = cliqueM κ ^ 2 := by
        rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- **Unconditional individual `L²` bound on `w₄ = X² v_{ijk}`**:
`∑ j : extIndex S, extWeight S j * (cliqueExtWHi S κ j 3) ^ 2 ≤ 1` over every admissible field
with `4 ≤ |S|`. -/
theorem sum_extWeight_w4_sq_le (hq : Fintype.card K % 4 = 1) {S : Finset (Option K)}
    (hS : 4 ≤ S.card) (κ : ℝ) :
    ∑ j : extIndex S, extWeight S j * (cliqueExtWHi S κ j 3) ^ 2 ≤ 1 := by
  have hn : (0 : ℝ) < S.card := Nat.cast_pos.mpr (by omega)
  have hinner : ∀ (i j k : ↥S),
      ∑ z : ↥(Sᶜ), (cliqueExtWHi S κ (i, j, k, z) 3) ^ 2 ≤ 1 := by
    intro i j k
    by_cases hd : i.val ≠ j.val ∧ i.val ≠ k.val ∧ j.val ≠ k.val
    · have hterm : ∀ z : ↥(Sᶜ),
          cliqueExtWHi S κ (i, j, k, z) 3 =
            LastCross.secondImage i.val j.val k.val
              (LastCross.tripleV S i.val j.val k.val) z.val := fun z => by
        have hdz : extDistinct (i, j, k, z) := hd
        simp [cliqueExtWHi, hdz]
      simp_rw [hterm]
      rw [Finset.sum_coe_sort (Sᶜ) (fun z =>
        (LastCross.secondImage i.val j.val k.val
          (LastCross.tripleV S i.val j.val k.val) z) ^ 2)]
      set T := (LastCross.remaining S i.val j.val).erase k.val
      have hj' : j.val ∈ S.erase i.val := Finset.mem_erase.mpr ⟨hd.1.symm, j.property⟩
      have hk' : k.val ∈ LastCross.remaining S i.val j.val :=
        Finset.mem_erase.mpr ⟨hd.2.2.symm, Finset.mem_erase.mpr ⟨hd.2.1.symm, k.property⟩⟩
      have hTcard : T.card = S.card - 3 := by
        rw [Finset.card_erase_of_mem hk', LastCross.remaining, Finset.card_erase_of_mem hj',
          Finset.card_erase_of_mem i.property]
        omega
      have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
      let v := LastCross.tripleV S i.val j.val k.val
      let y := LastCross.keep i.val j.val k.val * (projU K *ᵥ v)
      calc ∑ z ∈ Sᶜ, (LastCross.secondImage i.val j.val k.val v z) ^ 2
          ≤ ∑ z ∈ Sᶜ, ((projU K *ᵥ y) z) ^ 2 := by
            refine Finset.sum_le_sum fun z _ => ?_
            change (LastCross.keep i.val j.val k.val z * (projU K *ᵥ y) z) ^ 2 ≤ _
            rw [mul_pow]
            exact mul_le_of_le_one_left (sq_nonneg _) (keep_sq_le_one_local i.val j.val k.val z)
        _ ≤ ∑ z : Option K, ((projU K *ᵥ y) z) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        _ = y ⬝ᵥ y := by simpa only [dotProduct, sq] using dotProduct_projU_mulVec hq y y
        _ ≤ ∑ u : Option K, ((projU K *ᵥ v) u) ^ 2 := by
            simp only [dotProduct, y, Pi.mul_apply]
            refine Finset.sum_le_sum fun u _ => ?_
            rw [show LastCross.keep i.val j.val k.val u * (projU K *ᵥ v) u *
                (LastCross.keep i.val j.val k.val u * (projU K *ᵥ v) u) =
                LastCross.keep i.val j.val k.val u ^ 2 * ((projU K *ᵥ v) u) ^ 2 by ring]
            exact mul_le_of_le_one_left (sq_nonneg _) (keep_sq_le_one_local i.val j.val k.val u)
        _ = v ⬝ᵥ v := by simpa only [dotProduct, sq] using dotProduct_projU_mulVec hq v v
        _ = 1 := dotProduct_cliqueVec_self hTne
    · have hz : ∀ z : ↥(Sᶜ), (cliqueExtWHi S κ (i, j, k, z) 3) ^ 2 = 0 := fun z => by
        have hnd : ¬ extDistinct (i, j, k, z) := hd
        simp [cliqueExtWHi, hnd]
      simp_rw [hz, Finset.sum_const_zero]
      exact zero_le_one
  simp only [extWeight, ← Finset.mul_sum, Fintype.sum_prod_type]
  have htot :
      ∑ i : ↥S, ∑ j : ↥S, ∑ k : ↥S, ∑ z : ↥(Sᶜ), (cliqueExtWHi S κ (i, j, k, z) 3) ^ 2 ≤
        (S.card : ℝ) ^ 3 := by
    calc _ ≤ ∑ _i : ↥S, ∑ _j : ↥S, ∑ _k : ↥S, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum fun k _ => hinner i j k
      _ = (S.card : ℝ) ^ 3 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
          ring
  calc ((S.card : ℝ)⁻¹) ^ 3 * _
      ≤ ((S.card : ℝ)⁻¹) ^ 3 * (S.card : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left htot (by positivity)
    _ = 1 := by rw [inv_pow, inv_mul_cancel₀ (by positivity)]

/-- **Quantitative finite-field `LastCross` comparison for `exteriorExchangeLastTerm`**:
connects `exteriorExchangeLastTerm p S` directly to `LastCross.pairMean S id c` and
`LastCross.pairMean S (mega9F p) c` with an explicit `O(1 / √n + LastCross.error)` bound. -/
theorem abs_exteriorExchangeLastTerm_sub_pairMean_le {p₀ : ℕ} [Fact p₀.Prime] (hp4 : p₀ % 4 = 1)
    (p : Mega9OuterParams) {S : Finset (Option (ZMod p₀))}
    (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR (ZMod p₀) a b = 1) (hS : 4 ≤ S.card) (c : ℝ) :
    let n : ℝ := S.card
    let fac : ℝ := (n - 1) * (n - 2) / n ^ 2
    let B₁ : ℝ := 3 + 4 * |p.mix|
    |exteriorExchangeLastTerm p S -
        2 * fac * ((3 / 4 : ℝ) * (Real.sqrt n / Real.sqrt (n - 2)) *
          (p.exchangeLast 0 * LastCross.pairMean S id c +
            p.exchangeLast 1 * LastCross.pairMean S (mega9F p) c))| ≤
      2 * |p.exchangeLast 0| *
          (2 * Real.sqrt (6 / n) + (3 / 4 : ℝ) * LastCross.error 2 c (cliqueCp S) n) +
      2 * |p.exchangeLast 1| *
          (B₁ * Real.sqrt (6 / n) + (3 / 4 : ℝ) * LastCross.error B₁ c (cliqueCp S) n) := by
  intro n fac B₁
  have hid := abs_sum_extWeight_w0_w4_sub_pairMean_le hp4 hcl hS p.c c (F := id) (B := 2)
    (by norm_num) (fun t ht => abs_le.mpr ht)
  have hF := abs_sum_extWeight_w0_w4_sub_pairMean_le hp4 hcl hS p.c c (F := mega9F p) (B := B₁)
    (by positivity) (fun t ht => abs_mega9F_le p ht)
  have hrew : exteriorExchangeLastTerm p S -
        2 * fac * ((3 / 4 : ℝ) * (Real.sqrt n / Real.sqrt (n - 2)) *
          (p.exchangeLast 0 * LastCross.pairMean S id c +
            p.exchangeLast 1 * LastCross.pairMean S (mega9F p) c)) =
      2 * p.exchangeLast 0 *
        ((∑ j : extIndex S, extWeight S j * (id (extVal j) * extW0 S j * cliqueExtWHi S p.c j 3)) -
          fac * ((3 / 4 : ℝ) * (Real.sqrt n / Real.sqrt (n - 2)) * LastCross.pairMean S id c)) +
      2 * p.exchangeLast 1 *
        ((∑ j : extIndex S, extWeight S j *
            (mega9F p (extVal j) * extW0 S j * cliqueExtWHi S p.c j 3)) -
          fac * ((3 / 4 : ℝ) * (Real.sqrt n / Real.sqrt (n - 2)) *
            LastCross.pairMean S (mega9F p) c)) := by
    unfold exteriorExchangeLastTerm
    have hsplit : ∑ j : extIndex S, extWeight S j *
          (extW0 S j * (extVal j * p.exchangeLast 0 + mega9F p (extVal j) * p.exchangeLast 1) *
            cliqueExtWHi S p.c j 3) =
        p.exchangeLast 0 *
          (∑ j : extIndex S, extWeight S j *
            (id (extVal j) * extW0 S j * cliqueExtWHi S p.c j 3)) +
        p.exchangeLast 1 *
          (∑ j : extIndex S, extWeight S j *
            (mega9F p (extVal j) * extW0 S j * cliqueExtWHi S p.c j 3)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by simp only [id]; ring
    rw [hsplit]
    ring
  rw [hrew]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hid (by positivity)
  · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hF (by positivity)

private lemma weighted_cauchy_schwarz {α : Type*} [Fintype α] {w f g : α → ℝ}
    (hw : ∀ i, 0 ≤ w i) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∑ i : α, w i * (f i) ^ 2 ≤ A ^ 2) (hg : ∑ i : α, w i * (g i) ^ 2 ≤ B ^ 2) :
    |∑ i : α, w i * (f i * g i)| ≤ A * B := by
  have h1 : |∑ i : α, w i * (f i * g i)| ≤
      ∑ i : α, (Real.sqrt (w i) * |f i|) * (Real.sqrt (w i) * |g i|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [abs_mul, abs_mul, abs_of_nonneg (hw i),
      show Real.sqrt (w i) * |f i| * (Real.sqrt (w i) * |g i|) =
        (Real.sqrt (w i) * Real.sqrt (w i)) * (|f i| * |g i|) by ring,
      Real.mul_self_sqrt (hw i)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : α => Real.sqrt (w i) * |f i|) (fun i : α => Real.sqrt (w i) * |g i|)
  have hsf : ∑ i : α, (Real.sqrt (w i) * |f i|) ^ 2 ≤ A ^ 2 := by
    refine (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)).trans hf
    rw [mul_pow, Real.sq_sqrt (hw i), sq_abs]
  have hsg : ∑ i : α, (Real.sqrt (w i) * |g i|) ^ 2 ≤ B ^ 2 := by
    refine (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)).trans hg
    rw [mul_pow, Real.sq_sqrt (hw i), sq_abs]
  have hsq : (∑ i : α, (Real.sqrt (w i) * |f i|) * (Real.sqrt (w i) * |g i|)) ^ 2 ≤
      (A * B) ^ 2 := by
    calc _ ≤ (∑ i : α, (Real.sqrt (w i) * |f i|) ^ 2) *
              (∑ i : α, (Real.sqrt (w i) * |g i|) ^ 2) := hcs
      _ ≤ A ^ 2 * B ^ 2 :=
          mul_le_mul hsf hsg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg A)
      _ = (A * B) ^ 2 := by ring
  refine h1.trans ?_
  have hnn : 0 ≤ ∑ i : α, (Real.sqrt (w i) * |f i|) * (Real.sqrt (w i) * |g i|) :=
    Finset.sum_nonneg fun _ _ => by positivity
  set S_fg := ∑ i : α, (Real.sqrt (w i) * |f i|) * (Real.sqrt (w i) * |g i|)
  nlinarith [sq_nonneg (S_fg - A * B), mul_nonneg hA hB]

/-- Unconditional uniform Cauchy–Schwarz bound on `exteriorExchangeHiTerm p S`. -/
theorem abs_exteriorExchangeHiTerm_le {p₀ : ℕ} [Fact p₀.Prime] (hp4 : p₀ % 4 = 1)
    (p : Mega9OuterParams) {S : Finset (Option (ZMod p₀))}
    (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR (ZMod p₀) a b = 1) (hS : 4 ≤ S.card) :
    |exteriorExchangeHiTerm p S| ≤
      2 * cliqueM p.c * ∑ r : Fin 3,
        (2 * |p.exchange 0 r| + (3 + 4 * |p.mix|) * |p.exchange 1 r|) := by
  have hq : Fintype.card (ZMod p₀) % 4 = 1 := by simpa [ZMod.card] using hp4
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hw0 : ∑ j : extIndex S, extWeight S j * (extW0 S j) ^ 2 ≤ 1 ^ 2 := by
    simpa only [one_pow] using sum_extWeight_w0_sq_le_one hq hcl hne
  have hrew : exteriorExchangeHiTerm p S =
      2 * ∑ r : Fin 3, ∑ j : extIndex S, extWeight S j *
        (((extVal j * p.exchange 0 r + mega9F p (extVal j) * p.exchange 1 r) * extW0 S j) *
          cliqueExtWHi S p.c j r.castSucc) := by
    unfold exteriorExchangeHiTerm
    congr 1
    have h1 : ∀ j : extIndex S, extWeight S j * (extW0 S j * ∑ r : Fin 3,
          (extVal j * p.exchange 0 r + mega9F p (extVal j) * p.exchange 1 r) *
            cliqueExtWHi S p.c j r.castSucc) =
        ∑ r : Fin 3, extWeight S j *
          (((extVal j * p.exchange 0 r + mega9F p (extVal j) * p.exchange 1 r) * extW0 S j) *
            cliqueExtWHi S p.c j r.castSucc) := fun j => by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_comm]
  rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  set Cr : ℝ := 2 * |p.exchange 0 r| + (3 + 4 * |p.mix|) * |p.exchange 1 r|
  have hCr : 0 ≤ Cr := by positivity
  have hleft : ∑ j : extIndex S, extWeight S j *
        ((extVal j * p.exchange 0 r + mega9F p (extVal j) * p.exchange 1 r) * extW0 S j) ^ 2 ≤
      Cr ^ 2 := by
    calc ∑ j : extIndex S, extWeight S j *
            ((extVal j * p.exchange 0 r + mega9F p (extVal j) * p.exchange 1 r) * extW0 S j) ^ 2
        ≤ ∑ j : extIndex S, Cr ^ 2 * (extWeight S j * (extW0 S j) ^ 2) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hcoef : |extVal j * p.exchange 0 r + mega9F p (extVal j) * p.exchange 1 r| ≤ Cr := by
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (abs_le.mpr (extVal_mem_Icc hp4 j)) (abs_nonneg _)
            · rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (abs_mega9F_le p (extVal_mem_Icc hp4 j))
                (abs_nonneg _)
          have hsq : (extVal j * p.exchange 0 r + mega9F p (extVal j) * p.exchange 1 r) ^ 2 ≤
              Cr ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hcoef 2
          rw [mul_pow]
          have hnn : 0 ≤ extWeight S j * (extW0 S j) ^ 2 :=
            mul_nonneg (extWeight_nonneg S j) (sq_nonneg _)
          calc extWeight S j * (_ ^ 2 * (extW0 S j) ^ 2)
              = _ ^ 2 * (extWeight S j * (extW0 S j) ^ 2) := by ring
            _ ≤ Cr ^ 2 * (extWeight S j * (extW0 S j) ^ 2) := mul_le_mul_of_nonneg_right hsq hnn
      _ = Cr ^ 2 * ∑ j : extIndex S, extWeight S j * (extW0 S j) ^ 2 := (Finset.mul_sum ..).symm
      _ ≤ Cr ^ 2 * 1 ^ 2 := mul_le_mul_of_nonneg_left hw0 (sq_nonneg Cr)
      _ = Cr ^ 2 := by ring
  have hcs := weighted_cauchy_schwarz (extWeight_nonneg S) hCr (cliqueM_nonneg p.c) hleft
    (sum_extWeight_wHi_r_sq_le hp4 hS p.c r)
  linarith

/-- Unconditional uniform Cauchy–Schwarz bound on `exteriorExchangeLastTerm p S`. -/
theorem abs_exteriorExchangeLastTerm_le {p₀ : ℕ} [Fact p₀.Prime] (hp4 : p₀ % 4 = 1)
    (p : Mega9OuterParams) {S : Finset (Option (ZMod p₀))}
    (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR (ZMod p₀) a b = 1) (hS : 4 ≤ S.card) :
    |exteriorExchangeLastTerm p S| ≤
      2 * (2 * |p.exchangeLast 0| + (3 + 4 * |p.mix|) * |p.exchangeLast 1|) := by
  have hq : Fintype.card (ZMod p₀) % 4 = 1 := by simpa [ZMod.card] using hp4
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hw0 : ∑ j : extIndex S, extWeight S j * (extW0 S j) ^ 2 ≤ 1 ^ 2 := by
    simpa only [one_pow] using sum_extWeight_w0_sq_le_one hq hcl hne
  have hw4 : ∑ j : extIndex S, extWeight S j * (cliqueExtWHi S p.c j 3) ^ 2 ≤ 1 ^ 2 := by
    simpa only [one_pow] using sum_extWeight_w4_sq_le hq hS p.c
  set C : ℝ := 2 * |p.exchangeLast 0| + (3 + 4 * |p.mix|) * |p.exchangeLast 1|
  have hC : 0 ≤ C := by positivity
  have hleft : ∑ j : extIndex S, extWeight S j *
        ((extVal j * p.exchangeLast 0 + mega9F p (extVal j) * p.exchangeLast 1) * extW0 S j) ^ 2 ≤
      C ^ 2 := by
    calc _ ≤ ∑ j : extIndex S, C ^ 2 * (extWeight S j * (extW0 S j) ^ 2) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hcoef :
              |extVal j * p.exchangeLast 0 + mega9F p (extVal j) * p.exchangeLast 1| ≤ C := by
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (abs_le.mpr (extVal_mem_Icc hp4 j)) (abs_nonneg _)
            · rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (abs_mega9F_le p (extVal_mem_Icc hp4 j))
                (abs_nonneg _)
          have hsq : (extVal j * p.exchangeLast 0 + mega9F p (extVal j) * p.exchangeLast 1) ^ 2 ≤
              C ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hcoef 2
          rw [mul_pow]
          have hnn : 0 ≤ extWeight S j * (extW0 S j) ^ 2 :=
            mul_nonneg (extWeight_nonneg S j) (sq_nonneg _)
          calc extWeight S j * (_ ^ 2 * (extW0 S j) ^ 2)
              = _ ^ 2 * (extWeight S j * (extW0 S j) ^ 2) := by ring
            _ ≤ C ^ 2 * (extWeight S j * (extW0 S j) ^ 2) := mul_le_mul_of_nonneg_right hsq hnn
      _ = C ^ 2 * ∑ j : extIndex S, extWeight S j * (extW0 S j) ^ 2 := (Finset.mul_sum ..).symm
      _ ≤ C ^ 2 * 1 ^ 2 := mul_le_mul_of_nonneg_left hw0 (sq_nonneg C)
      _ = C ^ 2 := by ring
  unfold exteriorExchangeLastTerm
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hrew : ∑ j : extIndex S, extWeight S j *
        (extW0 S j * (extVal j * p.exchangeLast 0 + mega9F p (extVal j) * p.exchangeLast 1) *
          cliqueExtWHi S p.c j 3) =
      ∑ j : extIndex S, extWeight S j *
        (((extVal j * p.exchangeLast 0 + mega9F p (extVal j) * p.exchangeLast 1) * extW0 S j) *
          cliqueExtWHi S p.c j 3) := Finset.sum_congr rfl fun j _ => by ring
  rw [hrew]
  have hcs := weighted_cauchy_schwarz (extWeight_nonneg S) hC zero_le_one hleft hw4
  linarith

/-- Unconditional uniform `L²` bound on `quadY (cliqueTripleVec S c)` over prime fields. -/
theorem sum_quartet_quadY_sqNorm_le {p₀ : ℕ} [Fact p₀.Prime] (hp4 : p₀ % 4 = 1)
    {S : Finset (Option (ZMod p₀))} (hS : 4 ≤ S.card) (c : ℝ) :
    ∑ q : quartetIndex S, quartetWeight S q * sqNorm (quadY (cliqueTripleVec S c) q) ≤
      3 * cliqueM c ^ 2 := by
  have hpt : ∀ q : quartetIndex S, sqNorm (quadY (cliqueTripleVec S c) q) ≤ 3 * cliqueM c ^ 2 := by
    intro q
    unfold sqNorm
    calc ∑ i : Fin 3, (quadY (cliqueTripleVec S c) q i) ^ 2
        ≤ ∑ _i : Fin 3, cliqueM c ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (quadY_bound hp4 hS c q i) 2
      _ = 3 * cliqueM c ^ 2 := by simp
  calc ∑ q : quartetIndex S, quartetWeight S q * sqNorm (quadY (cliqueTripleVec S c) q)
      ≤ ∑ q : quartetIndex S, quartetWeight S q * (3 * cliqueM c ^ 2) :=
        Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hpt q) (quartetWeight_nonneg S q)
    _ = (∑ q : quartetIndex S, quartetWeight S q) * (3 * cliqueM c ^ 2) := (Finset.sum_mul ..).symm
    _ = 3 * cliqueM c ^ 2 := by rw [quartetWeight_sum hS, one_mul]

/-- Unconditional uniform `L²` bound on `mega9Lift (quadY (cliqueTripleVec S c) q)`. -/
theorem sum_quartet_lift_quadY_sqNorm_le {p₀ : ℕ} [Fact p₀.Prime] (hp4 : p₀ % 4 = 1)
    {S : Finset (Option (ZMod p₀))} (hS : 4 ≤ S.card) (c : ℝ) :
    ∑ q : quartetIndex S, quartetWeight S q * sqNorm (mega9Lift (quadY (cliqueTripleVec S c) q)) ≤
      1 + 3 * cliqueM c ^ 2 := by
  have hsq : ∀ q : quartetIndex S,
      sqNorm (mega9Lift (quadY (cliqueTripleVec S c) q)) =
        1 + sqNorm (quadY (cliqueTripleVec S c) q) := fun q => by
    simp only [sqNorm, mega9Lift, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  simp_rw [hsq, mul_add, mul_one, Finset.sum_add_distrib, quartetWeight_sum hS]
  linarith [sum_quartet_quadY_sqNorm_le hp4 hS c]

/-- **Exact finite-field bilinear expansion of the `mega9Pair` sum** into `p.P0` and `p.P1`
moments of `z₁, z₂` on `quartetIndex S`. -/
theorem sum_quartet_pair_expand (p : Mega9OuterParams) (S : Finset (Option K)) (c : ℝ) :
    let z₁ := quadZ₁ (cliqueTripleVec S c)
    let z₂ := quadZ₂ (cliqueTripleVec S c)
    ∑ q : quartetIndex S, quartetWeight S q * mega9Pair p (quartetVal q) (z₁ q) (z₂ q) =
      (∑ a : Fin 3, ∑ b : Fin 3, p.P0 a b *
        ∑ q : quartetIndex S, quartetWeight S q * (z₁ q a * z₂ q b)) +
      (∑ a : Fin 3, ∑ b : Fin 3, p.P1 a b *
        ∑ q : quartetIndex S, quartetWeight S q * (quartetVal q * z₁ q a * z₂ q b)) := by
  intro z₁ z₂
  have hpt : ∀ q : quartetIndex S,
      quartetWeight S q * mega9Pair p (quartetVal q) (z₁ q) (z₂ q) =
        (∑ a : Fin 3, ∑ b : Fin 3, p.P0 a b * (quartetWeight S q * (z₁ q a * z₂ q b))) +
        (∑ a : Fin 3, ∑ b : Fin 3,
          p.P1 a b * (quartetWeight S q * (quartetVal q * z₁ q a * z₂ q b))) := fun q => by
    unfold mega9Pair mega9P
    simp only [dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [Finset.sum_congr rfl fun q _ => hpt q, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum ..).symm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum ..).symm

/-- Unconditional uniform prime-field bound on the `mega9Pair` average. -/
theorem abs_sum_quartet_pair_le {p₀ : ℕ} [Fact p₀.Prime] (hp4 : p₀ % 4 = 1)
    (p : Mega9OuterParams) {S : Finset (Option (ZMod p₀))} (hS : 4 ≤ S.card) (c : ℝ) :
    let z₁ := quadZ₁ (cliqueTripleVec S c)
    let z₂ := quadZ₂ (cliqueTripleVec S c)
    |∑ q : quartetIndex S, quartetWeight S q * mega9Pair p (quartetVal q) (z₁ q) (z₂ q)| ≤
      ((∑ a : Fin 3, ∑ b : Fin 3, |p.P0 a b|) + 2 * ∑ a : Fin 3, ∑ b : Fin 3, |p.P1 a b|) *
        cliqueM c ^ 2 := by
  intro z₁ z₂
  rw [sum_quartet_pair_expand p S c, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ q : quartetIndex S, |quartetWeight S q * (z₁ q a * z₂ q b)|
        ≤ ∑ q : quartetIndex S, quartetWeight S q * cliqueM c ^ 2 := by
          refine Finset.sum_le_sum fun q _ => ?_
          rw [abs_mul, abs_of_nonneg (quartetWeight_nonneg S q), abs_mul, sq]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (quadZ₁_bound hp4 hS c q a) (quadZ₂_bound hp4 hS c q b)
              (abs_nonneg _) (cliqueM_nonneg c))
            (quartetWeight_nonneg S q)
      _ = cliqueM c ^ 2 := by rw [← Finset.sum_mul, quartetWeight_sum hS, one_mul]
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [abs_mul, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ q : quartetIndex S, |quartetWeight S q * (quartetVal q * z₁ q a * z₂ q b)|
        ≤ ∑ q : quartetIndex S, quartetWeight S q * (2 * cliqueM c ^ 2) := by
          refine Finset.sum_le_sum fun q _ => ?_
          rw [abs_mul, abs_of_nonneg (quartetWeight_nonneg S q), abs_mul, abs_mul, sq]
          refine mul_le_mul_of_nonneg_left ?_ (quartetWeight_nonneg S q)
          have h12 := mul_le_mul (abs_le.mpr (quartetVal_mem_Icc hp4 q))
            (quadZ₁_bound hp4 hS c q a) (abs_nonneg _) (by norm_num)
          have h123 := mul_le_mul h12 (quadZ₂_bound hp4 hS c q b) (abs_nonneg _)
            (mul_nonneg (by norm_num) (cliqueM_nonneg c))
          linarith
      _ = 2 * cliqueM c ^ 2 := by rw [← Finset.sum_mul, quartetWeight_sum hS, one_mul]

end ReducedBalanceDecomposition

/-! ## Section 3: Matrix quadratic forms and uniform polynomial upper-envelope reduction -/

section PolynomialUpperEnvelope

/-- The `9 × 9` tree-resolvent kernel matrix `R - H - R V(t / 2)⁻¹ R` defining `mega9Energy`. -/
def mega9Kernel (p : Mega9OuterParams) (t : ℝ) : Square 9 :=
  p.R - p.H - p.R * (p.V (t / 2))⁻¹ * p.R

/-- Compressed `4 × 4` interior-mean chart energy matrix `W(t)ᵀ mega9Kernel(t) W(t)`. -/
def mega9InteriorMat (p : Mega9OuterParams) (t : ℝ) : Square 4 :=
  (mega9W p.c t)ᵀ * mega9Kernel p t * mega9W p.c t

/-- Compressed `3 × 3` interior-deviation chart energy matrix `W_d(t)ᵀ mega9Kernel(t) W_d(t)`. -/
def mega9DeviationMat (p : Mega9OuterParams) (t : ℝ) : Square 3 :=
  (mega9Wd p.c t)ᵀ * mega9Kernel p t * mega9Wd p.c t

/-- Compressed `5 × 5` exterior chart energy matrix `W_Eᵀ mega9Kernel(t) W_E`. -/
def mega9ExteriorMat (p : Mega9OuterParams) (t : ℝ) : Square 5 :=
  mega9WEᵀ * mega9Kernel p t * mega9WE

theorem mega9Energy_eq_kernel (p : Mega9OuterParams) (t : ℝ) (v : Fin 9 → ℝ) :
    mega9Energy p t v = v ⬝ᵥ mega9Kernel p t *ᵥ v := rfl

private lemma mulVec_quad_eq {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (M : Square m)
    (u : Fin n → ℝ) : (J *ᵥ u) ⬝ᵥ M *ᵥ (J *ᵥ u) = u ⬝ᵥ (Jᵀ * M * J) *ᵥ u := by
  conv_rhs =>
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]

theorem mega9Energy_interior_eq (p : Mega9OuterParams) (t : ℝ) (u : Fin 4 → ℝ) :
    mega9Energy p t (mega9W p.c t *ᵥ u) = u ⬝ᵥ mega9InteriorMat p t *ᵥ u :=
  mulVec_quad_eq (mega9W p.c t) (mega9Kernel p t) u

theorem mega9Energy_deviation_eq (p : Mega9OuterParams) (t : ℝ) (u : Fin 3 → ℝ) :
    mega9Energy p t (mega9Wd p.c t *ᵥ u) = u ⬝ᵥ mega9DeviationMat p t *ᵥ u :=
  mulVec_quad_eq (mega9Wd p.c t) (mega9Kernel p t) u

theorem mega9Energy_exterior_eq (p : Mega9OuterParams) (t : ℝ) (u : Fin 5 → ℝ) :
    mega9Energy p t (mega9WE *ᵥ u) = u ⬝ᵥ mega9ExteriorMat p t *ᵥ u :=
  mulVec_quad_eq mega9WE (mega9Kernel p t) u

/-- Exact compressed-quadratic-form representation of `totalChartEnergy`. -/
theorem totalChartEnergy_eq_quadForms {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (p : Mega9OuterParams) (S : Finset (Option K)) (c : ℝ) :
    let y := quadY (cliqueTripleVec S c)
    let d := quadD (cliqueTripleVec S c)
    let w := cliqueExtVec S c
    totalChartEnergy p S c =
      (∑ q : quartetIndex S, quartetWeight S q *
        (mega9Lift (y q) ⬝ᵥ mega9InteriorMat p (quartetVal q) *ᵥ mega9Lift (y q))) +
      (∑ q : quartetIndex S, quartetWeight S q *
        (d q ⬝ᵥ mega9DeviationMat p (quartetVal q) *ᵥ d q)) +
      (∑ j : extIndex S, extWeight S j *
        (w j ⬝ᵥ mega9ExteriorMat p (extVal j) *ᵥ w j)) := by
  unfold totalChartEnergy
  simp_rw [mega9Energy_interior_eq, mega9Energy_deviation_eq, mega9Energy_exterior_eq]

/-- Certified pointwise positive definiteness of `p.V` on `[-1, 1]` on all three intervals. -/
theorem finalLow_V_posDef : ∀ s ∈ Set.Icc (-1 : ℝ) 1, (finalLow.V s).PosDef :=
  finalLow_vertex_bounds.1

theorem finalMid_V_posDef : ∀ s ∈ Set.Icc (-1 : ℝ) 1, (finalMid.V s).PosDef :=
  finalMid_vertex_bounds.1

theorem finalHigh_V_posDef : ∀ s ∈ Set.Icc (-1 : ℝ) 1, (finalHigh.V s).PosDef :=
  fun s hs => (finalHigh_exterior_posDef s hs).submatrix Sum.inl_injective

private lemma continuous_mega9W (c : ℝ) : Continuous (mega9W c) := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> dsimp [mega9W] <;> fun_prop

private lemma continuous_mega9Wd (c : ℝ) : Continuous (mega9Wd c) := by
  refine continuous_matrix fun i j => ?_
  by_cases h : i = 8 ∧ j = 0
  · simp only [mega9Wd, Matrix.of_apply, h, and_self, ↓reduceIte]
    exact continuous_const
  · simp only [mega9Wd, Matrix.of_apply, h, ↓reduceIte]
    exact (continuous_mega9W c).matrix_elem i j.succ

private lemma continuousOn_matrix_elem {a b : ℕ} {s : Set ℝ}
    {f : ℝ → Matrix (Fin a) (Fin b) ℝ} (hf : ContinuousOn f s) (i : Fin a) (j : Fin b) :
    ContinuousOn (fun t => f t i j) s :=
  (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hf)

private lemma continuousOn_matrix_mul {a b c : ℕ} {s : Set ℝ}
    {f : ℝ → Matrix (Fin a) (Fin b) ℝ} {g : ℝ → Matrix (Fin b) (Fin c) ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun t => f t * g t) s :=
  continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
    (continuousOn_finsetSum (Finset.univ : Finset (Fin b)) fun k _ =>
      (continuousOn_matrix_elem hf i k).mul (continuousOn_matrix_elem hg k j)).congr
      fun t _ => by simp only [Matrix.mul_apply, Pi.mul_apply]

/-- Whenever `p.V` is positive definite on `[-1, 1]`, `mega9Kernel p` is continuous on `[-2, 2]`. -/
theorem continuousOn_mega9Kernel {p : Mega9OuterParams}
    (hV : ∀ s ∈ Set.Icc (-1 : ℝ) 1, (p.V s).PosDef) :
    ContinuousOn (mega9Kernel p) (Set.Icc (-2 : ℝ) 2) := by
  have hinv : ContinuousOn (fun t : ℝ => (p.V (t / 2))⁻¹) (Set.Icc (-2 : ℝ) 2) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    have hhalf : t / 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hmat_inv : ContinuousAt (fun M : Square 9 => M⁻¹) (p.V (t / 2)) := by
      apply continuousAt_matrix_inv
      simp_rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
      exact continuousAt_inv₀
        ((Matrix.isUnit_iff_isUnit_det _).mp (hV (t / 2) hhalf).isUnit).ne_zero
    have hVcont : Continuous (fun x : ℝ => p.V (x / 2)) :=
      p.continuous.comp (continuous_id.div_const 2)
    exact ContinuousAt.comp (g := fun M : Square 9 => M⁻¹) (f := fun x : ℝ => p.V (x / 2))
      hmat_inv hVcont.continuousAt
  unfold mega9Kernel
  exact continuousOn_const.sub
    (continuousOn_matrix_mul (continuousOn_matrix_mul continuousOn_const hinv) continuousOn_const)

theorem continuousOn_mega9InteriorMat {p : Mega9OuterParams}
    (hV : ∀ s ∈ Set.Icc (-1 : ℝ) 1, (p.V s).PosDef) :
    ContinuousOn (mega9InteriorMat p) (Set.Icc (-2 : ℝ) 2) :=
  continuousOn_matrix_mul
    (continuousOn_matrix_mul ((continuous_mega9W p.c).matrix_transpose.continuousOn)
      (continuousOn_mega9Kernel hV))
    (continuous_mega9W p.c).continuousOn

theorem continuousOn_mega9DeviationMat {p : Mega9OuterParams}
    (hV : ∀ s ∈ Set.Icc (-1 : ℝ) 1, (p.V s).PosDef) :
    ContinuousOn (mega9DeviationMat p) (Set.Icc (-2 : ℝ) 2) :=
  continuousOn_matrix_mul
    (continuousOn_matrix_mul ((continuous_mega9Wd p.c).matrix_transpose.continuousOn)
      (continuousOn_mega9Kernel hV))
    (continuous_mega9Wd p.c).continuousOn

theorem continuousOn_mega9ExteriorMat {p : Mega9OuterParams}
    (hV : ∀ s ∈ Set.Icc (-1 : ℝ) 1, (p.V s).PosDef) :
    ContinuousOn (mega9ExteriorMat p) (Set.Icc (-2 : ℝ) 2) :=
  continuousOn_matrix_mul
    (continuousOn_matrix_mul continuousOn_const (continuousOn_mega9Kernel hV))
    continuousOn_const

/-- Real `n × n` matrix polynomial in one variable `t`. -/
abbrev MatrixPoly (n : ℕ) := Matrix (Fin n) (Fin n) ℝ[X]

/-- Pointwise evaluation of a matrix polynomial at `t : ℝ`. -/
def evalMatrixPoly {n : ℕ} (P : MatrixPoly n) (t : ℝ) : Square n :=
  Matrix.of fun i j => (P i j).eval t

theorem evalMatrixPoly_transpose {n : ℕ} (P : MatrixPoly n) (t : ℝ) :
    evalMatrixPoly Pᵀ t = (evalMatrixPoly P t)ᵀ := by
  ext i j; rfl

theorem evalMatrixPoly_add {n : ℕ} (P Q : MatrixPoly n) (t : ℝ) :
    evalMatrixPoly (P + Q) t = evalMatrixPoly P t + evalMatrixPoly Q t := by
  ext i j; simp [evalMatrixPoly]

theorem evalMatrixPoly_mul {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ[X])
    (B : Matrix (Fin n) (Fin k) ℝ[X]) (t : ℝ) :
    Matrix.of (fun i j => ((A * B) i j).eval t) =
      Matrix.of (fun i j => (A i j).eval t) * Matrix.of (fun i j => (B i j).eval t) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, ← Polynomial.coe_evalRingHom, map_sum, map_mul]

/-- Predicate that a matrix polynomial `P` is a pointwise Loewner upper envelope of `M` on
`[-2, 2]`. -/
def IsPolyUpperEnvelope {n : ℕ} (M : ℝ → Square n) (P : MatrixPoly n) : Prop :=
  ∀ t ∈ Set.Icc (-2 : ℝ) 2, ∀ u : Fin n → ℝ, u ⬝ᵥ M t *ᵥ u ≤ u ⬝ᵥ evalMatrixPoly P t *ᵥ u

/-- Predicate that a matrix polynomial `P` is a pointwise `ε`-tight upper envelope of `M` on
`[-2, 2]`: `uᵀ M(t) u ≤ uᵀ P(t) u ≤ uᵀ M(t) u + ε ‖u‖₂²`. -/
def IsEpsPolyUpperEnvelope {n : ℕ} (M : ℝ → Square n) (P : MatrixPoly n) (ε : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (-2 : ℝ) 2, ∀ u : Fin n → ℝ,
    u ⬝ᵥ M t *ᵥ u ≤ u ⬝ᵥ evalMatrixPoly P t *ᵥ u ∧
    u ⬝ᵥ evalMatrixPoly P t *ᵥ u ≤ u ⬝ᵥ M t *ᵥ u + ε * sqNorm u

theorem IsEpsPolyUpperEnvelope.toUpper {n : ℕ} {M : ℝ → Square n} {P : MatrixPoly n} {ε : ℝ}
    (h : IsEpsPolyUpperEnvelope M P ε) : IsPolyUpperEnvelope M P :=
  fun t ht u => (h t ht u).1

/-- **Unconditional Stone–Weierstrass uniform polynomial upper-envelope theorem**: every
`ContinuousOn` matrix function `M : ℝ → Square n` on `[-2, 2]` admits for every `ε > 0` a
symmetric matrix polynomial `P : MatrixPoly n` (`Pᵀ = P`) satisfying
`uᵀ M(t) u ≤ uᵀ P(t) u ≤ uᵀ M(t) u + ε ‖u‖₂²` for all `t ∈ [-2, 2]` and all `u : Fin n → ℝ`. -/
theorem exists_matrixPoly_upper_envelope {n : ℕ} {M : ℝ → Square n}
    (hM : ContinuousOn M (Set.Icc (-2 : ℝ) 2)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : MatrixPoly n, Pᵀ = P ∧ IsEpsPolyUpperEnvelope M P ε := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨0, by ext i; exact Fin.elim0 i, fun t _ u => ?_⟩
    simp [sqNorm, evalMatrixPoly, dotProduct]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  set δ : ℝ := ε / (2 * (n : ℝ))
  have hδ : 0 < δ := by positivity
  have hpoly : ∀ i j : Fin n, ∃ q : ℝ[X],
      ∀ t ∈ Set.Icc (-2 : ℝ) 2, |q.eval t - M t i j| < δ := fun i j =>
    exists_polynomial_near_of_continuousOn (-2) 2 (fun t => M t i j)
      (continuousOn_matrix_elem hM i j) δ hδ
  choose Q hQ using hpoly
  let P : MatrixPoly n := Matrix.of fun i j =>
    Polynomial.C (1 / 2 : ℝ) * (Q i j + Q j i) + if i = j then Polynomial.C ((n : ℝ) * δ) else 0
  refine ⟨P, ?_, fun t ht u => ?_⟩
  · ext i j
    simp only [P, Matrix.transpose_apply, Matrix.of_apply, add_comm (Q j i), eq_comm (a := j)]
  · let Qt : Square n := Matrix.of fun i j => (Q i j).eval t
    have hP_eval : evalMatrixPoly P t =
        (1 / 2 : ℝ) • Qt + (1 / 2 : ℝ) • Qtᵀ + ((n : ℝ) * δ) • (1 : Square n) := by
      ext i j
      simp only [evalMatrixPoly, P, Qt, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
        Matrix.one_apply, Matrix.of_apply, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C]
      split_ifs <;> simp <;> ring
    have hP_quad : u ⬝ᵥ evalMatrixPoly P t *ᵥ u = u ⬝ᵥ Qt *ᵥ u + (n : ℝ) * δ * sqNorm u := by
      have hsym : u ⬝ᵥ Qtᵀ *ᵥ u = u ⬝ᵥ Qt *ᵥ u := by
        simpa using Matrix.dotProduct_transpose_mulVec Qt u u
      have hu2 : u ⬝ᵥ u = sqNorm u := by
        simp only [dotProduct, sqNorm, sq]
      rw [hP_eval, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_add, dotProduct_smul,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hsym, hu2]
      ring
    have hdiff : |u ⬝ᵥ Qt *ᵥ u - u ⬝ᵥ M t *ᵥ u| ≤ (n : ℝ) * δ * sqNorm u := by
      have hsub : u ⬝ᵥ Qt *ᵥ u - u ⬝ᵥ M t *ᵥ u =
          ∑ i : Fin n, ∑ j : Fin n, ((Q i j).eval t - M t i j) * (u i * u j) := by
        simp only [Qt, dotProduct, Matrix.mulVec, Matrix.of_apply, ← Finset.sum_sub_distrib,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hsub]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i : Fin n, |∑ j : Fin n, ((Q i j).eval t - M t i j) * (u i * u j)|
          ≤ ∑ i : Fin n, ∑ j : Fin n, δ * ((u i ^ 2 + u j ^ 2) / 2) := by
            refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            have ham : |u i * u j| ≤ (u i ^ 2 + u j ^ 2) / 2 := by
              rw [abs_mul]
              nlinarith [sq_nonneg (|u i| - |u j|), sq_abs (u i), sq_abs (u j)]
            exact mul_le_mul (hQ i j t ht).le ham (abs_nonneg _) hδ.le
        _ = (n : ℝ) * δ * sqNorm u := by
            simp only [mul_div_assoc', mul_add, Finset.sum_add_distrib, ← Finset.sum_div,
              ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, sqNorm]
            ring
    have h2n : 2 * ((n : ℝ) * δ) = ε := by
      dsimp only [δ]
      field_simp
    obtain ⟨hlo, hhi⟩ := abs_le.mp hdiff
    constructor <;> nlinarith [hP_quad, h2n, hlo, hhi]

/-- **Unconditional existence of `ε`-tight symmetric polynomial upper envelopes** for all three
`mega9Energy` quadratic forms (`mega9InteriorMat`, `mega9DeviationMat`, `mega9ExteriorMat`) on
`[-2, 2]`. -/
theorem exists_mega9Energy_poly_upper_envelope {p : Mega9OuterParams}
    (hV : ∀ s ∈ Set.Icc (-1 : ℝ) 1, (p.V s).PosDef) {ε : ℝ} (hε : 0 < ε) :
    ∃ (P_I : MatrixPoly 4) (P_D : MatrixPoly 3) (P_E : MatrixPoly 5),
      P_Iᵀ = P_I ∧ P_Dᵀ = P_D ∧ P_Eᵀ = P_E ∧
      IsEpsPolyUpperEnvelope (mega9InteriorMat p) P_I ε ∧
      IsEpsPolyUpperEnvelope (mega9DeviationMat p) P_D ε ∧
      IsEpsPolyUpperEnvelope (mega9ExteriorMat p) P_E ε := by
  obtain ⟨P_I, hIs, hI⟩ := exists_matrixPoly_upper_envelope (continuousOn_mega9InteriorMat hV) hε
  obtain ⟨P_D, hDs, hD⟩ := exists_matrixPoly_upper_envelope (continuousOn_mega9DeviationMat hV) hε
  obtain ⟨P_E, hEs, hE⟩ := exists_matrixPoly_upper_envelope (continuousOn_mega9ExteriorMat hV) hε
  exact ⟨P_I, P_D, P_E, hIs, hDs, hEs, hI, hD, hE⟩

/-- Unconditional existence of `ε`-tight symmetric `9 × 9` polynomial upper envelopes for
`mega9Kernel p` on `[-2, 2]`. -/
theorem exists_mega9Kernel_poly_upper_envelope {p : Mega9OuterParams}
    (hV : ∀ s ∈ Set.Icc (-1 : ℝ) 1, (p.V s).PosDef) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : MatrixPoly 9, Pᵀ = P ∧ IsEpsPolyUpperEnvelope (mega9Kernel p) P ε :=
  exists_matrixPoly_upper_envelope (continuousOn_mega9Kernel hV) hε

/-- Polynomial matrix representation of the interior column map `mega9W c t`. -/
def mega9WPoly (c : ℝ) : Matrix (Fin 9) (Fin 4) ℝ[X] :=
  !![1, 0, 0, 0;
     Polynomial.X - Polynomial.C c, 0, 0, 0;
     Polynomial.X ^ 2 - 1, 0, 0, 0;
     Polynomial.X ^ 3 - Polynomial.C 2 * Polynomial.X, 0, 0, 0;
     Polynomial.C c, 0, 0, 0;
     0, Polynomial.C c, 0, 0;
     0, 0, Polynomial.C c, 0;
     0, 0, 0, Polynomial.C c;
     Polynomial.C ((1 + 3 * c ^ 2) / 4), Polynomial.C (3 * c / 4), 0, 0]

/-- Polynomial matrix representation of the deviation column map `mega9Wd c t`. -/
def mega9WdPoly (c : ℝ) : Matrix (Fin 9) (Fin 3) ℝ[X] :=
  Matrix.of fun i j => if i = 8 ∧ j = 0 then Polynomial.C (-c / 4) else mega9WPoly c i j.succ

/-- Polynomial matrix representation of the exterior embedding `mega9WE`. -/
def mega9WEPoly : Matrix (Fin 9) (Fin 5) ℝ[X] :=
  Matrix.of fun i j => if i.val = 4 + j.val then 1 else 0

theorem eval_mega9WPoly (c t : ℝ) :
    Matrix.of (fun i j => (mega9WPoly c i j).eval t) = mega9W c t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mega9WPoly, mega9W, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul]

theorem eval_mega9WdPoly (c t : ℝ) :
    Matrix.of (fun i j => (mega9WdPoly c i j).eval t) = mega9Wd c t := by
  ext i j
  by_cases h : i = 8 ∧ j = 0
  · simp [mega9WdPoly, mega9Wd, h]
  · simp only [mega9WdPoly, mega9Wd, Matrix.of_apply, h, ↓reduceIte]
    exact congrFun (congrFun (eval_mega9WPoly c t) i) j.succ

theorem eval_mega9WEPoly (t : ℝ) :
    Matrix.of (fun i j => (mega9WEPoly i j).eval t) = mega9WE := by
  ext i j
  by_cases h : i.val = 4 + j.val <;> simp [mega9WEPoly, mega9WE, h]

/-- Compress a `9 × 9` kernel matrix polynomial `P` to the `4 × 4` interior polynomial. -/
def compressInteriorPoly (c : ℝ) (P : MatrixPoly 9) : MatrixPoly 4 :=
  (mega9WPoly c)ᵀ * P * mega9WPoly c

/-- Compress a `9 × 9` kernel matrix polynomial `P` to the `3 × 3` deviation polynomial. -/
def compressDeviationPoly (c : ℝ) (P : MatrixPoly 9) : MatrixPoly 3 :=
  (mega9WdPoly c)ᵀ * P * mega9WdPoly c

/-- Compress a `9 × 9` kernel matrix polynomial `P` to the `5 × 5` exterior polynomial. -/
def compressExteriorPoly (P : MatrixPoly 9) : MatrixPoly 5 :=
  mega9WEPolyᵀ * P * mega9WEPoly

theorem evalMatrixPoly_compressInterior (c : ℝ) (P : MatrixPoly 9) (t : ℝ) :
    evalMatrixPoly (compressInteriorPoly c P) t =
      (mega9W c t)ᵀ * evalMatrixPoly P t * mega9W c t := by
  unfold evalMatrixPoly compressInteriorPoly
  rw [evalMatrixPoly_mul, evalMatrixPoly_mul, eval_mega9WPoly]
  congr 2
  ext i j
  simpa [Matrix.transpose_apply] using congrFun (congrFun (eval_mega9WPoly c t) j) i

theorem evalMatrixPoly_compressDeviation (c : ℝ) (P : MatrixPoly 9) (t : ℝ) :
    evalMatrixPoly (compressDeviationPoly c P) t =
      (mega9Wd c t)ᵀ * evalMatrixPoly P t * mega9Wd c t := by
  unfold evalMatrixPoly compressDeviationPoly
  rw [evalMatrixPoly_mul, evalMatrixPoly_mul, eval_mega9WdPoly]
  congr 2
  ext i j
  simpa [Matrix.transpose_apply] using congrFun (congrFun (eval_mega9WdPoly c t) j) i

theorem evalMatrixPoly_compressExterior (P : MatrixPoly 9) (t : ℝ) :
    evalMatrixPoly (compressExteriorPoly P) t = mega9WEᵀ * evalMatrixPoly P t * mega9WE := by
  unfold evalMatrixPoly compressExteriorPoly
  rw [evalMatrixPoly_mul, evalMatrixPoly_mul, eval_mega9WEPoly]
  congr 2
  ext i j
  simpa [Matrix.transpose_apply] using congrFun (congrFun (eval_mega9WEPoly t) j) i

theorem isPolyUpperEnvelope_compressInterior {p : Mega9OuterParams} {P : MatrixPoly 9}
    (hP : IsPolyUpperEnvelope (mega9Kernel p) P) :
    IsPolyUpperEnvelope (mega9InteriorMat p) (compressInteriorPoly p.c P) := by
  intro t ht u
  rw [evalMatrixPoly_compressInterior, ← mulVec_quad_eq (mega9W p.c t) (evalMatrixPoly P t),
    ← mega9Energy_interior_eq, mega9Energy_eq_kernel]
  exact hP t ht (mega9W p.c t *ᵥ u)

theorem isPolyUpperEnvelope_compressDeviation {p : Mega9OuterParams} {P : MatrixPoly 9}
    (hP : IsPolyUpperEnvelope (mega9Kernel p) P) :
    IsPolyUpperEnvelope (mega9DeviationMat p) (compressDeviationPoly p.c P) := by
  intro t ht u
  rw [evalMatrixPoly_compressDeviation, ← mulVec_quad_eq (mega9Wd p.c t) (evalMatrixPoly P t),
    ← mega9Energy_deviation_eq, mega9Energy_eq_kernel]
  exact hP t ht (mega9Wd p.c t *ᵥ u)

theorem isPolyUpperEnvelope_compressExterior {p : Mega9OuterParams} {P : MatrixPoly 9}
    (hP : IsPolyUpperEnvelope (mega9Kernel p) P) :
    IsPolyUpperEnvelope (mega9ExteriorMat p) (compressExteriorPoly P) := by
  intro t ht u
  rw [evalMatrixPoly_compressExterior, ← mulVec_quad_eq mega9WE (evalMatrixPoly P t),
    ← mega9Energy_exterior_eq, mega9Energy_eq_kernel]
  exact hP t ht (mega9WE *ᵥ u)

/-- Purely polynomial finite-field chart energy with zero matrix inverses or rational resolvents. -/
def polyChartEnergy {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (P_I : MatrixPoly 4) (P_D : MatrixPoly 3) (P_E : MatrixPoly 5)
    (S : Finset (Option K)) (c : ℝ) : ℝ :=
  let y := quadY (cliqueTripleVec S c)
  let d := quadD (cliqueTripleVec S c)
  let w := cliqueExtVec S c
  (∑ q : quartetIndex S, quartetWeight S q *
    (mega9Lift (y q) ⬝ᵥ evalMatrixPoly P_I (quartetVal q) *ᵥ mega9Lift (y q))) +
  (∑ q : quartetIndex S, quartetWeight S q *
    (d q ⬝ᵥ evalMatrixPoly P_D (quartetVal q) *ᵥ d q)) +
  (∑ j : extIndex S, extWeight S j *
    (w j ⬝ᵥ evalMatrixPoly P_E (extVal j) *ᵥ w j))

/-- Unconditional combined `L²` constant `3 + 18 * cliqueM c ^ 2` bounding the sum of the
weighted squared norms of `mega9Lift (quadY)`, `quadD`, and `cliqueExtVec`. -/
def chartTotalL2Bound (c : ℝ) : ℝ := 3 + 18 * cliqueM c ^ 2

theorem chartTotalL2Bound_pos (c : ℝ) : 0 < chartTotalL2Bound c := by
  unfold chartTotalL2Bound
  positivity

/-- **Unconditional finite-field upper-envelope comparison (`LHS_k ≤ polyChartEnergy`)**: holds
identically at every prime field `ZMod p` (`p ≡ 1 (mod 4)`), with zero asymptotic error. -/
theorem totalChartEnergy_le_polyChartEnergy {p₀ : ℕ} [Fact p₀.Prime] (hp4 : p₀ % 4 = 1)
    {p : Mega9OuterParams} {P_I : MatrixPoly 4} {P_D : MatrixPoly 3} {P_E : MatrixPoly 5}
    (hI : IsPolyUpperEnvelope (mega9InteriorMat p) P_I)
    (hD : IsPolyUpperEnvelope (mega9DeviationMat p) P_D)
    (hE : IsPolyUpperEnvelope (mega9ExteriorMat p) P_E)
    (S : Finset (Option (ZMod p₀))) (c : ℝ) :
    totalChartEnergy p S c ≤ polyChartEnergy P_I P_D P_E S c := by
  rw [totalChartEnergy_eq_quadForms, polyChartEnergy]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
      (hI (quartetVal q) (quartetVal_mem_Icc hp4 q) _) (quartetWeight_nonneg S q)
  · refine Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
      (hD (quartetVal q) (quartetVal_mem_Icc hp4 q) _) (quartetWeight_nonneg S q)
  · refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (hE (extVal j) (extVal_mem_Icc hp4 j) _) (extWeight_nonneg S j)

/-- **Unconditional quantitative tightness of `polyChartEnergy`**: whenever `(P_I, P_D, P_E)` are
`ε`-tight upper envelopes on `[-2, 2]`, `polyChartEnergy` exceeds `totalChartEnergy` by at most
`ε * (3 + 18 * cliqueM c ^ 2)` on every prime-field clique `S` (`4 ≤ |S|`). -/
theorem polyChartEnergy_le_totalChartEnergy_add {p₀ : ℕ} [Fact p₀.Prime] (hp4 : p₀ % 4 = 1)
    {p : Mega9OuterParams} {P_I : MatrixPoly 4} {P_D : MatrixPoly 3} {P_E : MatrixPoly 5} {ε : ℝ}
    (hε : 0 ≤ ε)
    (hI : IsEpsPolyUpperEnvelope (mega9InteriorMat p) P_I ε)
    (hD : IsEpsPolyUpperEnvelope (mega9DeviationMat p) P_D ε)
    (hE : IsEpsPolyUpperEnvelope (mega9ExteriorMat p) P_E ε)
    {S : Finset (Option (ZMod p₀))}
    (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR (ZMod p₀) a b = 1) (hS : 4 ≤ S.card) (c : ℝ) :
    polyChartEnergy P_I P_D P_E S c ≤ totalChartEnergy p S c + ε * chartTotalL2Bound c := by
  rw [totalChartEnergy_eq_quadForms, polyChartEnergy]
  set y := quadY (cliqueTripleVec S c)
  set d := quadD (cliqueTripleVec S c)
  set w := cliqueExtVec S c
  have h1 : (∑ q : quartetIndex S, quartetWeight S q *
        (mega9Lift (y q) ⬝ᵥ evalMatrixPoly P_I (quartetVal q) *ᵥ mega9Lift (y q))) ≤
      (∑ q : quartetIndex S, quartetWeight S q *
        (mega9Lift (y q) ⬝ᵥ mega9InteriorMat p (quartetVal q) *ᵥ mega9Lift (y q))) +
      ε * (1 + 3 * cliqueM c ^ 2) := by
    calc _ ≤ ∑ q : quartetIndex S, quartetWeight S q *
              ((mega9Lift (y q) ⬝ᵥ mega9InteriorMat p (quartetVal q) *ᵥ mega9Lift (y q)) +
                ε * sqNorm (mega9Lift (y q))) :=
          Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
            (hI (quartetVal q) (quartetVal_mem_Icc hp4 q) _).2 (quartetWeight_nonneg S q)
      _ = (∑ q : quartetIndex S, quartetWeight S q *
            (mega9Lift (y q) ⬝ᵥ mega9InteriorMat p (quartetVal q) *ᵥ mega9Lift (y q))) +
          ε * ∑ q : quartetIndex S, quartetWeight S q * sqNorm (mega9Lift (y q)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm (quartetWeight S _) ε,
            ← Finset.mul_sum]
      _ ≤ _ := add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (sum_quartet_lift_quadY_sqNorm_le hp4 hS c) hε)
  have h2 : (∑ q : quartetIndex S, quartetWeight S q *
        (d q ⬝ᵥ evalMatrixPoly P_D (quartetVal q) *ᵥ d q)) ≤
      (∑ q : quartetIndex S, quartetWeight S q *
        (d q ⬝ᵥ mega9DeviationMat p (quartetVal q) *ᵥ d q)) +
      ε * (12 * cliqueM c ^ 2) := by
    calc _ ≤ ∑ q : quartetIndex S, quartetWeight S q *
              ((d q ⬝ᵥ mega9DeviationMat p (quartetVal q) *ᵥ d q) + ε * sqNorm (d q)) :=
          Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
            (hD (quartetVal q) (quartetVal_mem_Icc hp4 q) _).2 (quartetWeight_nonneg S q)
      _ = (∑ q : quartetIndex S, quartetWeight S q *
            (d q ⬝ᵥ mega9DeviationMat p (quartetVal q) *ᵥ d q)) +
          ε * ∑ q : quartetIndex S, quartetWeight S q * sqNorm (d q) := by
          simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm (quartetWeight S _) ε,
            ← Finset.mul_sum]
      _ ≤ _ := add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (sum_quartet_quadD_sqNorm_le hp4 hS c) hε)
  have h3 : (∑ j : extIndex S, extWeight S j *
        (w j ⬝ᵥ evalMatrixPoly P_E (extVal j) *ᵥ w j)) ≤
      (∑ j : extIndex S, extWeight S j * (w j ⬝ᵥ mega9ExteriorMat p (extVal j) *ᵥ w j)) +
      ε * (1 + cliqueExtBEHi c) := by
    calc _ ≤ ∑ j : extIndex S, extWeight S j *
              ((w j ⬝ᵥ mega9ExteriorMat p (extVal j) *ᵥ w j) + ε * sqNorm (w j)) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (hE (extVal j) (extVal_mem_Icc hp4 j) _).2 (extWeight_nonneg S j)
      _ = (∑ j : extIndex S, extWeight S j * (w j ⬝ᵥ mega9ExteriorMat p (extVal j) *ᵥ w j)) +
          ε * ∑ j : extIndex S, extWeight S j * sqNorm (w j) := by
          simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm (extWeight S _) ε,
            ← Finset.mul_sum]
      _ ≤ _ := add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (sum_extWeight_cliqueExtVec_sqNorm_le hp4 hcl hS c) hε)
  have hεconst : ε * (1 + 3 * cliqueM c ^ 2) + ε * (12 * cliqueM c ^ 2) +
      ε * (1 + cliqueExtBEHi c) = ε * chartTotalL2Bound c := by
    unfold cliqueExtBEHi chartTotalL2Bound
    ring
  dsimp only
  linarith [h1, h2, h3, hεconst]

/-- Exact monomial expansion of `u ⬝ᵥ evalMatrixPoly P t *ᵥ u`. -/
theorem evalMatrixPoly_quad_eq_monomial_sum {n : ℕ} (P : MatrixPoly n) (t : ℝ) (u : Fin n → ℝ) :
    u ⬝ᵥ evalMatrixPoly P t *ᵥ u =
      ∑ i : Fin n, ∑ j : Fin n, ∑ m ∈ Finset.range ((P i j).natDegree + 1),
        (P i j).coeff m * (t ^ m * u i * u j) := by
  simp only [dotProduct, Matrix.mulVec, evalMatrixPoly, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

private lemma weighted_evalMatrixPoly_sum_eq {α : Type*} [Fintype α] {n : ℕ}
    (P : MatrixPoly n) (wt : α → ℝ) (val : α → ℝ) (u : α → Fin n → ℝ) :
    ∑ x : α, wt x * (u x ⬝ᵥ evalMatrixPoly P (val x) *ᵥ u x) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ m ∈ Finset.range ((P i j).natDegree + 1),
        (P i j).coeff m * (∑ x : α, wt x * (val x ^ m * u x i * u x j)) := by
  simp_rw [evalMatrixPoly_quad_eq_monomial_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  exact Finset.sum_congr rfl fun x _ => by ring

/-- **Exact finite-field monomial moment expansion of `polyChartEnergy`**: expresses the entire
polynomial upper envelope of `totalChartEnergy` as an explicit finite linear combination of pure
polynomial finite-field moments on `quartetIndex S` and `extIndex S`. -/
theorem polyChartEnergy_eq_monomial_sums {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (P_I : MatrixPoly 4) (P_D : MatrixPoly 3) (P_E : MatrixPoly 5)
    (S : Finset (Option K)) (c : ℝ) :
    let y := quadY (cliqueTripleVec S c)
    let d := quadD (cliqueTripleVec S c)
    let w := cliqueExtVec S c
    polyChartEnergy P_I P_D P_E S c =
      (∑ i : Fin 4, ∑ j : Fin 4, ∑ m ∈ Finset.range ((P_I i j).natDegree + 1),
        (P_I i j).coeff m *
          (∑ q : quartetIndex S,
            quartetWeight S q * (quartetVal q ^ m * mega9Lift (y q) i * mega9Lift (y q) j))) +
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ m ∈ Finset.range ((P_D i j).natDegree + 1),
        (P_D i j).coeff m *
          (∑ q : quartetIndex S,
            quartetWeight S q * (quartetVal q ^ m * d q i * d q j))) +
      (∑ i : Fin 5, ∑ j : Fin 5, ∑ m ∈ Finset.range ((P_E i j).natDegree + 1),
        (P_E i j).coeff m *
          (∑ jx : extIndex S,
            extWeight S jx * (extVal jx ^ m * w jx i * w jx j))) := by
  intro y d w
  unfold polyChartEnergy
  dsimp only
  rw [weighted_evalMatrixPoly_sum_eq P_I, weighted_evalMatrixPoly_sum_eq P_D,
    weighted_evalMatrixPoly_sum_eq P_E]

end PolynomialUpperEnvelope

/-! ## Section 4: `FinalPolynomialSourceInput`, lossless equivalence, and `Paley.main` -/

section PolynomialSourceReduction

/-- **Purely polynomial finite-field source bound over a strict trace bundle `tr`.**
Replaces the rational matrix-inverse `mega9Energy` forms in `SingleScalarSourceBound` by
matrix-polynomial upper envelopes `(P_I, P_D, P_E)` on `[-2, 2]` and compares `polyChartEnergy`
against `reducedSourceRHS` (with `p.L`, `p.a`, `p.x`, and `W_k → tr.m 57` already discharged
unconditionally). -/
structure PolynomialSourceBound (a : Replay) (p : Mega9OuterParams) (H : ℝ)
    (tr : StrictConvergentPrimeCliqueTraces a H) where
  ι : ℕ → Type
  [finRoot : ∀ k, Fintype (ι k)]
  x : ∀ k, ι k → Fin 5 → ℝ
  v : ∀ k, ι k → Fin 5 → ℝ
  res : ℕ → Fin 64 → ℝ
  l : ℕ → Fin 25 → ℝ
  upper_poly : ∀ ε > 0,
    ∃ (P_I : MatrixPoly 4) (P_D : MatrixPoly 3) (P_E : MatrixPoly 5),
      IsPolyUpperEnvelope (mega9InteriorMat p) P_I ∧
      IsPolyUpperEnvelope (mega9DeviationMat p) P_D ∧
      IsPolyUpperEnvelope (mega9ExteriorMat p) P_E ∧
      ∀ᶠ k in atTop,
        have : Fact (tr.seq.p k).Prime := tr.seq.prime k
        polyChartEnergy P_I P_D P_E (tr.seq.S k) (a.q.c : ℝ) ≤
          reducedSourceRHS p tr (res k) (l k) k +
          (∑ i : ι k, secondRootQuad p (x k i) (v k i)) + ε
  short : ∀ k, ∀ i ∈ residualFinset, a.source.val i ≠ 0 → |res k i| ≤ 4
  long : ∀ k, ∀ j : Fin 25, a.long j ≠ 0 → |l k j| ≤ 4

namespace PolynomialSourceBound

attribute [instance] PolynomialSourceBound.finRoot

variable {a : Replay} {p : Mega9OuterParams} {H : ℝ}
  {tr : StrictConvergentPrimeCliqueTraces a H}

/-- Zero-residual, empty-second-root constructor for `PolynomialSourceBound`. -/
def ofZeroResidual
    (upper_poly : ∀ ε > 0,
      ∃ (P_I : MatrixPoly 4) (P_D : MatrixPoly 3) (P_E : MatrixPoly 5),
        IsPolyUpperEnvelope (mega9InteriorMat p) P_I ∧
        IsPolyUpperEnvelope (mega9DeviationMat p) P_D ∧
        IsPolyUpperEnvelope (mega9ExteriorMat p) P_E ∧
        ∀ᶠ k in atTop,
          have : Fact (tr.seq.p k).Prime := tr.seq.prime k
          polyChartEnergy P_I P_D P_E (tr.seq.S k) (a.q.c : ℝ) ≤
            reducedSourceRHS p tr 0 0 k + ε) :
    PolynomialSourceBound a p H tr where
  ι := fun _ => PEmpty
  x := fun _ => PEmpty.elim
  v := fun _ => PEmpty.elim
  res := fun _ => 0
  l := fun _ => 0
  upper_poly := fun ε hε => by
    obtain ⟨P_I, P_D, P_E, hI, hD, hE, hev⟩ := upper_poly ε hε
    refine ⟨P_I, P_D, P_E, hI, hD, hE, ?_⟩
    filter_upwards [hev] with k hk
    simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] using hk
  short := fun _ => zero_short_boxes
  long := fun _ => zero_long_boxes

/-- Constructor from a single `9 × 9` kernel matrix-polynomial upper envelope `P : MatrixPoly 9`
of `mega9Kernel p`, automatically compressed to `(P_I, P_D, P_E)`. -/
def ofNinePoly
    (ι : ℕ → Type) [∀ k, Fintype (ι k)]
    (x v : ∀ k, ι k → Fin 5 → ℝ)
    (res : ℕ → Fin 64 → ℝ) (l : ℕ → Fin 25 → ℝ)
    (short : ∀ k, ∀ i ∈ residualFinset, a.source.val i ≠ 0 → |res k i| ≤ 4)
    (long : ∀ k, ∀ j : Fin 25, a.long j ≠ 0 → |l k j| ≤ 4)
    (upper_nine : ∀ ε > 0,
      ∃ P : MatrixPoly 9,
        IsPolyUpperEnvelope (mega9Kernel p) P ∧
        ∀ᶠ k in atTop,
          have : Fact (tr.seq.p k).Prime := tr.seq.prime k
          polyChartEnergy (compressInteriorPoly p.c P) (compressDeviationPoly p.c P)
              (compressExteriorPoly P) (tr.seq.S k) (a.q.c : ℝ) ≤
            reducedSourceRHS p tr (res k) (l k) k +
            (∑ i : ι k, secondRootQuad p (x k i) (v k i)) + ε) :
    PolynomialSourceBound a p H tr where
  ι := ι
  x := x
  v := v
  res := res
  l := l
  upper_poly := fun ε hε => by
    obtain ⟨P, hP, hev⟩ := upper_nine ε hε
    exact ⟨compressInteriorPoly p.c P, compressDeviationPoly p.c P, compressExteriorPoly P,
      isPolyUpperEnvelope_compressInterior hP, isPolyUpperEnvelope_compressDeviation hP,
      isPolyUpperEnvelope_compressExterior hP, hev⟩
  short := short
  long := long

/-- **Soundness (`PolynomialSourceBound → SingleScalarSourceBound`)**: every polynomial source
bound immediately yields a `SingleScalarSourceBound`. -/
def toSingleScalarSourceBound (hpc : p.c = a.q.c) (B : PolynomialSourceBound a p H tr) :
    SingleScalarSourceBound a p H tr :=
  SingleScalarSourceBound.ofReducedBalanceWithRoot hpc B.ι B.x B.v B.res B.l B.short B.long
    fun ε hε => by
      obtain ⟨P_I, P_D, P_E, hI, hD, hE, hev⟩ := B.upper_poly ε hε
      filter_upwards [hev] with k hk
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      have hle := totalChartEnergy_le_polyChartEnergy (tr.seq.mod_four k) hI hD hE
        (tr.seq.S k) (a.q.c : ℝ)
      exact hle.trans hk

end PolynomialSourceBound

/-- **Lossless reverse equivalence (`SingleScalarSourceBound → PolynomialSourceBound`)**:
whenever `p.c = a.q.c` and `p.V` is positive definite on `[-1, 1]`, any `SingleScalarSourceBound`
automatically yields a `PolynomialSourceBound` via `exists_mega9Energy_poly_upper_envelope`. -/
def SingleScalarSourceBound.toPolynomialSourceBound {a : Replay} {p : Mega9OuterParams} {H : ℝ}
    {tr : StrictConvergentPrimeCliqueTraces a H} (hpc : p.c = a.q.c)
    (hV : ∀ s ∈ Set.Icc (-1 : ℝ) 1, (p.V s).PosDef)
    (B : SingleScalarSourceBound a p H tr) :
    PolynomialSourceBound a p H tr where
  ι := B.ι
  finRoot := B.finRoot
  x := B.x
  v := B.v
  res := B.res
  l := B.l
  upper_poly := fun ε hε => by
    have hL2 : 0 < chartTotalL2Bound (a.q.c : ℝ) := chartTotalL2Bound_pos (a.q.c : ℝ)
    set η : ℝ := ε / (3 * chartTotalL2Bound (a.q.c : ℝ))
    have hη : 0 < η := by positivity
    obtain ⟨P_I, P_D, P_E, _, _, _, hI, hD, hE⟩ := exists_mega9Energy_poly_upper_envelope hV hη
    refine ⟨P_I, P_D, P_E, hI.toUpper, hD.toUpper, hE.toUpper, ?_⟩
    have hdiff := sourceCost_sub_reduced_tendsto_zero tr hpc B.res B.l
    have hclose := (Metric.tendsto_atTop.mp hdiff) (ε / 3) (by linarith)
    filter_upwards [B.upper_asymp (ε / 3) (by linarith),
      Filter.eventually_atTop.mpr hclose] with k hk hd
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    have h4 : 4 ≤ (tr.seq.S k).card := by have := tr.seq.card_ge_five k; omega
    have hpoly := polyChartEnergy_le_totalChartEnergy_add (tr.seq.mod_four k) hη.le hI hD hE
      (tr.seq.clique k) h4 (a.q.c : ℝ)
    have hηmul : η * chartTotalL2Bound (a.q.c : ℝ) = ε / 3 := by
      dsimp only [η]
      field_simp
    rw [Real.dist_eq, sub_zero] at hd
    have hhi := (abs_lt.mp hd).2
    dsimp only at hk hhi ⊢
    change polyChartEnergy P_I P_D P_E (tr.seq.S k) (a.q.c : ℝ) ≤ _
    unfold secondRootQuad
    linarith
  short := B.short
  long := B.long

/-- **Purely polynomial finite-field source input for `0.59395`.**
On each of the three intervals `low`, `mid`, `high`, every strict trace bundle carries a
`PolynomialSourceBound` comparing pure polynomial chart moments against `reducedSourceRHS`. -/
structure FinalPolynomialSourceInput : Prop where
  low : ∀ {H : ℝ} (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.low H),
    H ∈ Set.Icc 0 (161 / 100000) →
    Nonempty (PolynomialSourceBound FinalAssembly.low finalLow H tr)
  mid : ∀ {H : ℝ} (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.mid H),
    H ∈ Set.Icc (161 / 100000) (6 / 1000) →
    Nonempty (PolynomialSourceBound FinalAssembly.mid finalMid H tr)
  high : ∀ {Hr : ℝ} (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.high Hr),
    6 / 1000 ≤ Hr →
    Nonempty (PolynomialSourceBound FinalAssembly.high finalHigh Hr tr)

/-- `FinalPolynomialSourceInput` implies `FinalSingleScalarSourceInput`. -/
theorem FinalPolynomialSourceInput.toSingleScalarSourceInput
    (h : FinalPolynomialSourceInput) : FinalSingleScalarSourceInput where
  low tr hH := (h.low tr hH).map (PolynomialSourceBound.toSingleScalarSourceBound finalLow_c_eq)
  mid tr hH := (h.mid tr hH).map (PolynomialSourceBound.toSingleScalarSourceBound finalMid_c_eq)
  high tr hH := (h.high tr hH).map (PolynomialSourceBound.toSingleScalarSourceBound finalHigh_c_eq)

/-- Reverse equivalence: `FinalSingleScalarSourceInput` implies `FinalPolynomialSourceInput`. -/
theorem FinalSingleScalarSourceInput.toPolynomialSourceInput
    (h : FinalSingleScalarSourceInput) : FinalPolynomialSourceInput where
  low tr hH := (h.low tr hH).map
    (SingleScalarSourceBound.toPolynomialSourceBound finalLow_c_eq finalLow_V_posDef)
  mid tr hH := (h.mid tr hH).map
    (SingleScalarSourceBound.toPolynomialSourceBound finalMid_c_eq finalMid_V_posDef)
  high tr hH := (h.high tr hH).map
    (SingleScalarSourceBound.toPolynomialSourceBound finalHigh_c_eq finalHigh_V_posDef)

/-- Exact logical equivalence `FinalPolynomialSourceInput ↔ FinalSingleScalarSourceInput`. -/
theorem finalPolynomialSourceInput_iff_singleScalarSourceInput :
    FinalPolynomialSourceInput ↔ FinalSingleScalarSourceInput :=
  ⟨FinalPolynomialSourceInput.toSingleScalarSourceInput,
    FinalSingleScalarSourceInput.toPolynomialSourceInput⟩

/-- `paleyCliqueConst < 0.59395` from `FinalPolynomialSourceInput`. -/
theorem cliqueBound_c59395_of_polynomialSourceInput (h : FinalPolynomialSourceInput) :
    paleyCliqueConst < ((59395 / 100000 : ℝ) : EReal) :=
  cliqueBound_c59395_of_singleScalarSourceInput h.toSingleScalarSourceInput

/-- **The exact frozen statement of Theorem 1.1 (`Paley.main`)** from
`FinalPolynomialSourceInput`. -/
theorem main_of_polynomialSourceInput (h : FinalPolynomialSourceInput) :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), P₀ ≤ p →
      let G := paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4)
      G.indepNum = G.cliqueNum ∧
        (G.cliqueNum : ℝ) ≤ (11879 : ℝ) / 20000 * Real.sqrt (p : ℝ) :=
  main_of_singleScalarSourceInput h.toSingleScalarSourceInput

/-- The seventeen coarser bounds of Table 1, Rows 6–22, from `FinalPolynomialSourceInput`. -/
theorem table1_cascade_of_polynomialSourceInput (h : FinalPolynomialSourceInput) :
    paleyCliqueConst < ((59455 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((59525 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((59650 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((59760 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((59795 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((5989 / 10000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((5996 / 10000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((6055 / 10000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((6100 / 10000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((6148 / 10000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) ∧
    paleyCliqueConst < ((63299 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((64180 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((66195 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((66605 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal) :=
  table1_cascade_of_singleScalarSourceInput h.toSingleScalarSourceInput

/-- Row 12 (`5 / 8`) from `FinalPolynomialSourceInput`. -/
theorem row12_of_polynomialSourceInput (h : FinalPolynomialSourceInput) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) :=
  row12_of_singleScalarSourceInput h.toSingleScalarSourceInput

end PolynomialSourceReduction

end Paley.Higher.FinalReducedSourceOpenWordBridge

end
