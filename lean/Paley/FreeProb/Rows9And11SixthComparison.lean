/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Rows9And11VertexRegressionAndSourceSubspace
public import Paley.FreeProb.Rows9And11UnmarkedRegressionAndSubspace
public import Paley.FreeProb.Rows9And11PhysicalVariance
public import Paley.FreeProb.Rows9And11PhysicalComparison
public import Paley.Tree.CliqueStateFaces
import Mathlib.Tactic

/-!
# Rows 9 and 11: the marked face mean regression

code review 36 found a sixth necessary regression for the physical comparison
route of Rows 9 and 11. Apply the marked face identity `FaceIdentities.marked` with `Y = B_0`
and both test functions equal to `1`. Exchangeability moves the mark to the vertex marginal,
and the clique face mean gives
`‖B_0‖ ≥ ρ(B_0) = (3/4) c ∫ x dμ(x) ≥ (3/4) c²`.
The witness `vertexVariancePhysical c b` of `Rows9And11VertexRegressionAndSourceSubspace` has
`‖B_0‖ = √3/8`, so it needs `c² ≤ √3/6`, that is `c ≤ 0.5373`, and both target ratios
`0.65785` and `0.63299` are excluded. This module proves the regression, the rejections, and
builds a witness on `ℝ⁹` that passes all six regressions.

* Section 1, the regression. `three_fourths_sq_le_norm_B0_of_faceIdentities`: every positive
 linear functional `ρ` satisfying the face identities of a clique face law of ratio `c` with
 exchangeable faces has `(3/4) c² ≤ ρ(B_0) ≤ ‖B_0‖`. Along every strictly increasing prime
 clique sequence with `|S_k|/√p_k → c > 0` and weakly convergent five-face laws,
 `max (√3/8) ((3/4) c²) ≤ ‖S.B_0‖` for every physical space satisfying the Row 9 Boca moment
 bounds (any centered pointed model and stage comparison;
 `max_variance_markedMean_le_norm_B0_of_row9_boca_comparison`) or the Row 11 chart moment
 bounds (any `β₀`; `max_variance_markedMean_le_norm_B0_of_row11_chart_comparison`).
* Section 2, the rejections. `sqrt_three_div_eight_lt_three_fourths_sq`: `√3/8 < (3/4) c²`
 for every `c ≥ 3/5`, from `√3/8 < 27/100` (`30000 < 46656`).
 `not_row9_boca_comparison_vertexVariancePhysical` and
 `not_row11_chart_comparison_vertexVariancePhysical` reject `vertexVariancePhysical c₀ b` at
 every ratio `c ≥ 3/5`, for every vertex parameter `c₀`, every `b` and every `β₀`.
* Section 3, the witness. `markedMeanPhysical c b` extends `vertexVariancePhysical c b` by one
 coordinate `e₈` orthogonal to `ξ`; all operators are diagonal (`dOp`). On `e₈`, `X` acts by
 `√(1/4 + 3c²/4)`, `B_0 = X² - 1/4` by `3c²/4`, `B_1` by `0`, and `Z(f)` by `f(3c/2)`. The
 first eight coordinates agree with the old witness (`markedMeanDiag_castSucc`), and `ξ` has
 no `e₈` component, so every vacuum value is unchanged.
* Section 4, the values. `norm_markedMeanB₀`: `‖B_0‖ = max (√3/8) (3c²/4)` exactly;
 `⟪ξ, B_0 ξ⟫ = 0`, `‖B_0 ξ‖² = ‖B_1 ξ‖² = 3/64`, `⟪ξ, B_1 ξ⟫ = 0`, `⟪ξ, X ξ⟫ = 0`,
 `⟪ξ, X² ξ⟫ = 1/4`, `‖X‖ ≤ 1`, `⟪ξ, Z(id) ξ⟫ = c`, `‖Z(id)‖ ≥ 3c/2`, `Z(id)` is not a scalar,
 and the vector state of `e₈` has `B_0 ↦ 3c²/4` and `Z(id) ↦ 3c/2 ≥ c`
 (`markedMean_cliqueState`).
* Section 5, the six regressions. `hasMarkedFaceMean c S` is `(3/4) c² ≤ ‖S.B_0‖`.
 `physicalSix_regressions`: null word, marked variance `‖1 - b B_1‖ ≥ √(1 + 3b²/64)`,
 unmarked variance `‖L(W)‖ ≥ √3/8`, marked face mean `‖B_0‖ ≥ (3/4) c²`, `β`-linearity, and
 `c ≤ ‖Z(id)‖`, `Z(id) ≠ 0`. `markedMeanPhysical_regressions` checks all six on the witness,
 with the exact values. `Row9SixRegressionHypothesis` and `Row11SixRegressionHypothesis` add the
 marked face mean test; they are equivalent to the five-regression hypotheses and to the
 variance hypotheses, and give the `0.65785` and `0.63299` bounds.

## What is not proved

`markedMeanPhysical` is a finite-dimensional regression witness and nothing more. It does not
carry the genuine edge distribution or the vertex law `μ` (its `Z` has two atoms and commutes
with `X`, unlike a free-product model), its higher mixed moments are not compared with the chart,
and no `Row9Certificate` or `Row11Certificate` is constructed on it. Like the unmarked and vertex
tests, the marked face mean test follows from the row hypotheses and adds nothing to them. The
source inclusion `ran P₁ + X ran P₁ ⊆ S_det` inherited from , and the
represented-algebra conditions of `Rows9And11VertexRegressionAndSourceSubspace`, remain open for
every actual physical space.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.FreeProb.Rows9And11SixthRegressionFix

open MeasureTheory Filter Topology TopologicalSpace Set
open Paley.FreeProb Paley.Tree Paley.FreeProb.Rows9And11PhysicalComparisonFix
open Paley.FreeProb.Rows9And11PhysicalVarianceFix
open Paley.FreeProb.Rows9And11UnmarkedRegressionAndSubspace
open Paley.FreeProb.Rows9And11VertexRegressionAndSourceSubspace
open Paley.FreeProb.FiveFaceCliqueBridge
open Paley.FreeProb.CliqueFrameArithmeticBridge Paley.FreeProb.Row9DilatedFaceBridge
open Paley.FreeProb.Row9DilatedComplete Paley.FreeProb.Row9BocaFreeProductRepair
open scoped Matrix RealInnerProductSpace

/-! ## Section 1: the marked face mean regression -/

section MarkedMean

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {ν : Measure (Fin 5 → ℝ)} {c : ℝ}

omit [IsProbabilityMeasure μ] in
/-- The marked face identity at `Y = B_0` with both test functions `1`:
`ρ(B_0) = (3/4) c ∫ x dμ`, after exchangeability moves the mark to the vertex marginal. -/
theorem state_B0_of_faceIdentities {ρ : (H →L[ℝ] H) →ₗ[ℝ] ℝ}
    {Z : VertexAlgebra →ₐ[ℝ] (H →L[ℝ] H)} {X B₀ B : H →L[ℝ] H}
    (faces : ExchangeableFaces μ ν) (hid : FaceIdentities μ ν c ρ Z X B₀ B) :
    ρ B₀ = 3 / 4 * c * ∫ x, x ∂μ := by
  have h := hid.marked B₀ (Or.inl rfl) (fun _ => 1) (fun _ => 1) continuousOn_const
    continuousOn_const
  rw [vertexFn_one, map_one, one_mul, mul_one] at h
  have hm := faces.marginal id continuousOn_id 2
  simp only [one_mul, id] at h hm
  rw [h, hm]

/-- , the abstract regression: every positive linear functional satisfying the
face identities of a clique face law of ratio `c` with exchangeable faces has
`(3/4) c² ≤ (3/4) c ∫ x dμ = ρ(B_0) ≤ ‖B_0‖`. -/
theorem three_fourths_sq_le_norm_B0_of_faceIdentities {ρ : (H →L[ℝ] H) →ₗ[ℝ] ℝ}
    (hρ : ∀ T : H →L[ℝ] H, PosOp T → 0 ≤ ρ T)
    {Z : VertexAlgebra →ₐ[ℝ] (H →L[ℝ] H)} {X B₀ B : H →L[ℝ] H}
    (law : CliqueFaceLaw μ c) (faces : ExchangeableFaces μ ν)
    (hid : FaceIdentities μ ν c ρ Z X B₀ B) :
    3 / 4 * c ^ 2 ≤ ‖B₀‖ := by
  have hB := state_B0_of_faceIdentities faces hid
  have hle := le_norm_of_pos_state hρ (state_one_of_faceIdentities hid) B₀
  have hmean := law.mean
  have hc := law.positive
  nlinarith [mul_le_mul_of_nonneg_left hmean hc.le]

end MarkedMean

section MarkedMeanRows

variable (seq : PrimeCliqueSeq)

/-- , Row 9: along every strictly increasing prime clique sequence with
`|S_k|/√p_k → c > 0` and weakly convergent five-face laws, every physical space with stage
comparisons satisfying the Boca moment bounds (for any centered pointed model) has
`(3/4) c² ≤ ‖B_0‖`. -/
theorem three_fourths_sq_le_norm_B0_of_row9_boca_comparison (ν : ProbabilityMeasure (Fin 5 → ℝ))
    (hmono : StrictMono seq.p) {c : ℝ} (hc : 0 < c)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c))
    (hν : Tendsto seq.fiveFaceProb atTop (𝓝 ν)) (M : PointedModel) (hcen : M.Centered)
    (S : PhysicalSpace) (T : PhysicalStageComparison S)
    (hb : ∀ n, BocaFrameMomentBounds seq (stageAlphabet n) M 0 S.b (T.L n)) :
    3 / 4 * c ^ 2 ≤ ‖S.B₀‖ := by
  have hνw := (seq.weaklyConvergesTo_iff_tendsto ν).mpr hν
  have := S.separable
  have : ∀ n, SeparableSpace (LinearMap.range (T.L n)) := T.separable
  have hMB (n : ℕ) := bocaFrames_momentBounds seq (stageAlphabet n) M 0 S.b hmono hc hratio
    (T.unit n) (hb n)
  obtain ⟨σ, τ, a, ρ, hσ, hτ, -, -, hpos, hin, hout⟩ :=
    MatrixFrames.exists_iterated_limit_state T.L (L := S.L.toLinearMap) S.L.map_one
      T.norm_tendsto (fun n => bocaFrames seq (stageAlphabet n) M 0 S.b) hMB
      hmono.tendsto_atTop tendsto_map
  have hid := faceIdentities_of_stage_limits seq hνw hratio S.Z S.X S.B₀ S.B hmono M hcen S.b ρ
    fun x I I' hs hI =>
      iterated_limit_value hσ hτ (s := fun n k =>
        (bocaFrames seq (stageAlphabet n) M 0 S.b).sample (seq.p k) x)
        (fun n => hin n x) hs hI (hout x)
  have : IsProbabilityMeasure ((ν : Measure (Fin 5 → ℝ)).map fun v => v 0) :=
    isProbabilityMeasure_marginal0 ν
  have hfaces := limit_exchangeableFaces seq hνw (integral_marginal0_bcf ν)
  have hlaw := limit_cliqueFaceLaw_fourthMoment seq hνw (integral_marginal0_bcf ν) hc hratio
  exact three_fourths_sq_le_norm_B0_of_faceIdentities (ρ := ρ.toLinearMap) hpos
    (cliqueFaceLaw_lifted hlaw hfaces) (exchangeableFaces_lifted hfaces) hid

/-- , Row 11: the same bound from the chart word moment bounds, for every
`β₀`. -/
theorem three_fourths_sq_le_norm_B0_of_row11_chart_comparison
    (ν : ProbabilityMeasure (Fin 5 → ℝ)) (hmono : StrictMono seq.p) {c : ℝ} (hc : 0 < c)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c))
    (hν : Tendsto seq.fiveFaceProb atTop (𝓝 ν)) (β₀ : ℝ) (S : PhysicalSpace)
    (hb : CliqueFrameSecondMoment.ChartWordMomentBounds seq S.L β₀ S.b) :
    3 / 4 * c ^ 2 ≤ ‖S.B₀‖ := by
  have hνw := (seq.weaklyConvergesTo_iff_tendsto ν).mpr hν
  have := S.separable
  have hM := chartFrames_momentBounds seq hmono
    (CliqueFrameSecondMoment.chartMomentBounds_of_word seq hc hratio hb)
  have hmatch := chartFrames_cliqueFrameMatching seq hmono S.Z S.X S.B₀ S.B β₀ S.b
  have : IsProbabilityMeasure ((ν : Measure (Fin 5 → ℝ)).map fun v => v 0) :=
    isProbabilityMeasure_marginal0 ν
  obtain ⟨ρ, -, -, hpos, hid⟩ :=
    exists_state_with_face_identities_of_cliqueFrameMatching seq hνw (integral_marginal0_bcf ν)
      hratio hM hmono.tendsto_atTop tendsto_map hmatch
  exact three_fourths_sq_le_norm_B0_of_faceIdentities (ρ := ρ.toLinearMap) hpos
    (limit_cliqueFaceLaw_fourthMoment seq hνw (integral_marginal0_bcf ν) hc hratio)
    (limit_exchangeableFaces seq hνw (integral_marginal0_bcf ν)) hid

/-- , Row 9, combined with the unmarked variance test of :
`max (√3/8) ((3/4) c²) ≤ ‖B_0‖`. -/
theorem max_variance_markedMean_le_norm_B0_of_row9_boca_comparison
    (ν : ProbabilityMeasure (Fin 5 → ℝ)) (hmono : StrictMono seq.p) {c : ℝ} (hc : 0 < c)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c))
    (hν : Tendsto seq.fiveFaceProb atTop (𝓝 ν)) (M : PointedModel) (hcen : M.Centered)
    (S : PhysicalSpace) (T : PhysicalStageComparison S)
    (hb : ∀ n, BocaFrameMomentBounds seq (stageAlphabet n) M 0 S.b (T.L n)) :
    max (Real.sqrt 3 / 8) (3 / 4 * c ^ 2) ≤ ‖S.B₀‖ :=
  max_le (sqrt_three_div_eight_le_norm_B0_of_row9_boca_comparison seq hmono M S T hb)
    (three_fourths_sq_le_norm_B0_of_row9_boca_comparison seq ν hmono hc hratio hν M hcen S T hb)

/-- , Row 11, combined with the unmarked variance test:
`max (√3/8) ((3/4) c²) ≤ ‖B_0‖`, for every `β₀`. -/
theorem max_variance_markedMean_le_norm_B0_of_row11_chart_comparison
    (ν : ProbabilityMeasure (Fin 5 → ℝ)) (hmono : StrictMono seq.p) {c : ℝ} (hc : 0 < c)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c))
    (hν : Tendsto seq.fiveFaceProb atTop (𝓝 ν)) (β₀ : ℝ) (S : PhysicalSpace)
    (hb : CliqueFrameSecondMoment.ChartWordMomentBounds seq S.L β₀ S.b) :
    max (Real.sqrt 3 / 8) (3 / 4 * c ^ 2) ≤ ‖S.B₀‖ :=
  max_le (sqrt_three_div_eight_le_norm_B0_of_row11_chart_comparison seq hmono β₀ S hb)
    (three_fourths_sq_le_norm_B0_of_row11_chart_comparison seq ν hmono hc hratio hν β₀ S hb)

end MarkedMeanRows

/-! ## Section 2: the rejections of `vertexVariancePhysical` -/

section Rejections

/-- `√3/8 < 27/100 = (3/4) (3/5)²`, since `3 · 100² = 30000 < 46656 = 27² · 64`. -/
theorem sqrt_three_div_eight_lt_27_div_100 : Real.sqrt 3 / 8 < 27 / 100 := by
  have h : Real.sqrt 3 < 216 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- `√3/8 < (3/4) c²` for every `c ≥ 3/5`. -/
theorem sqrt_three_div_eight_lt_three_fourths_sq {c : ℝ} (hc : 3 / 5 ≤ c) :
    Real.sqrt 3 / 8 < 3 / 4 * c ^ 2 := by
  have h := sqrt_three_div_eight_lt_27_div_100
  nlinarith

theorem sqrt_three_div_eight_lt_three_fourths_sq_65785 :
    Real.sqrt 3 / 8 < 3 / 4 * (65785 / 100000 : ℝ) ^ 2 :=
  sqrt_three_div_eight_lt_three_fourths_sq (by norm_num)

theorem sqrt_three_div_eight_lt_three_fourths_sq_63299 :
    Real.sqrt 3 / 8 < 3 / 4 * (63299 / 100000 : ℝ) ^ 2 :=
  sqrt_three_div_eight_lt_three_fourths_sq (by norm_num)

/-- A physical space with `‖B_0‖ = √3/8` passes the marked face mean test at ratio `c > 0` only
if `c² ≤ √3/6`, that is `c ≤ √(√3/6) ≈ 0.5373`. -/
theorem sq_le_of_three_fourths_sq_le_sqrt_three_div_eight {c : ℝ}
    (h : 3 / 4 * c ^ 2 ≤ Real.sqrt 3 / 8) : c ^ 2 ≤ Real.sqrt 3 / 6 := by
  linarith

theorem norm_B0_vertexVariancePhysical (c₀ b : ℝ) :
    ‖(vertexVariancePhysical c₀ b).B₀‖ = Real.sqrt 3 / 8 :=
  norm_fullB₀

variable (seq : PrimeCliqueSeq)

/-- : `vertexVariancePhysical c₀ b` fails the Row 9 Boca moment interface along
every strictly increasing prime clique sequence of ratio `c ≥ 3/5` with convergent five-face
laws, for every vertex parameter `c₀`, every `b`, centered pointed model and stage
comparison. -/
theorem not_row9_boca_comparison_vertexVariancePhysical (c₀ b : ℝ)
    (ν : ProbabilityMeasure (Fin 5 → ℝ)) (hmono : StrictMono seq.p) {c : ℝ} (hc : 3 / 5 ≤ c)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c))
    (hν : Tendsto seq.fiveFaceProb atTop (𝓝 ν)) (M : PointedModel) (hcen : M.Centered)
    (T : PhysicalStageComparison (vertexVariancePhysical c₀ b)) :
    ¬ ∀ n, BocaFrameMomentBounds seq (stageAlphabet n) M 0 (vertexVariancePhysical c₀ b).b
      (T.L n) := fun hb => by
  have h := three_fourths_sq_le_norm_B0_of_row9_boca_comparison seq ν hmono
    (by linarith) hratio hν M hcen _ T hb
  rw [norm_B0_vertexVariancePhysical] at h
  exact absurd h (not_le.mpr (sqrt_three_div_eight_lt_three_fourths_sq hc))

/-- : `vertexVariancePhysical c₀ b` fails the Row 11 chart moment interface at
every ratio `c ≥ 3/5`, for every `c₀`, `b` and `β₀`. -/
theorem not_row11_chart_comparison_vertexVariancePhysical (c₀ b β₀ : ℝ)
    (ν : ProbabilityMeasure (Fin 5 → ℝ)) (hmono : StrictMono seq.p) {c : ℝ} (hc : 3 / 5 ≤ c)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c))
    (hν : Tendsto seq.fiveFaceProb atTop (𝓝 ν)) :
    ¬ CliqueFrameSecondMoment.ChartWordMomentBounds seq (vertexVariancePhysical c₀ b).L β₀
      (vertexVariancePhysical c₀ b).b := fun hb => by
  have h := three_fourths_sq_le_norm_B0_of_row11_chart_comparison seq ν hmono
    (by linarith) hratio hν β₀ _ hb
  rw [norm_B0_vertexVariancePhysical] at h
  exact absurd h (not_le.mpr (sqrt_three_div_eight_lt_three_fourths_sq hc))

end Rejections

/-! ## Section 3: diagonal operators and the witness on `ℝ⁹` -/

section Diagonal

variable {n : ℕ}

/-- The diagonal operator with diagonal `d` on `ℝⁿ`. -/
def dOp (d : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d)

theorem dOp_mul (d e : Fin n → ℝ) : dOp d * dOp e = dOp (d * e) := by
  rw [dOp, dOp, ← map_mul, Matrix.diagonal_mul_diagonal]
  rfl

theorem dOp_one : dOp (1 : Fin n → ℝ) = 1 := by
  rw [dOp, show Matrix.diagonal (1 : Fin n → ℝ) = 1 from Matrix.diagonal_one, map_one]

theorem dOp_symm (d : Fin n → ℝ) : SymOp (dOp d) := by
  intro x y
  rw [real_inner_comm, dOp, Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.diagonal_transpose,
    dotProduct_comm]

theorem inner_dOp (d : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, dOp d x⟫ = ∑ i, x.ofLp i * (d i * x.ofLp i) := by
  rw [dOp, Matrix.inner_toEuclideanCLM]
  simp [Matrix.mulVec_diagonal, dotProduct]

/-- A diagonal operator with entries bounded by `M` in absolute value has norm at most `M`. -/
theorem norm_dOp_le {d : Fin n → ℝ} {M : ℝ} (hM : 0 ≤ M) (hd : ∀ i, |d i| ≤ M) :
    ‖dOp d‖ ≤ M := by
  refine (dOp d).opNorm_le_bound hM fun x => ?_
  have h2 : ‖dOp d x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
    have hx := inner_dOp 1 x
    rw [dOp_one, one_apply_eq_self] at hx
    rw [← real_inner_self_eq_norm_sq, dOp_symm, ← mul_apply_eq_comp, dOp_mul, inner_dOp,
      mul_pow, ← real_inner_self_eq_norm_sq, hx, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : d i ^ 2 ≤ M ^ 2 := sq_le_sq' (abs_le.mp (hd i)).1 (abs_le.mp (hd i)).2
    simp only [Pi.mul_apply, Pi.one_apply, one_mul]
    nlinarith [sq_nonneg (x.ofLp i)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2

/-- The basis vector `e_i` of `ℝⁿ`. -/
def eB (i : Fin n) : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1

theorem norm_eB (i : Fin n) : ‖eB i‖ = 1 := by
  simp [eB]

theorem inner_eB_dOp (d : Fin n → ℝ) (i : Fin n) : ⟪eB i, dOp d (eB i)⟫ = d i := by
  rw [dOp, Matrix.inner_toEuclideanCLM]
  simp [eB, Matrix.mulVec_diagonal, dotProduct, Pi.single_apply]

theorem inner_eB_le_opNorm {T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (i : Fin n) : ⟪eB i, T (eB i)⟫ ≤ ‖T‖ := by
  have h1 := real_inner_le_norm (eB i) (T (eB i))
  have h2 := T.le_opNorm (eB i)
  rw [norm_eB] at h1 h2
  linarith

theorem le_norm_dOp (d : Fin n → ℝ) (i : Fin n) : d i ≤ ‖dOp d‖ := by
  rw [← inner_eB_dOp d i]
  exact inner_eB_le_opNorm i

end Diagonal

section Witness

/-- The coordinate space `ℝ⁹ = ℝ⁸ ⊕ ℝ e₈`. -/
abbrev Q9 : Type := EuclideanSpace ℝ (Fin 9)

/-- The new eigenvalue `r = √(1/4 + 3c²/4)` of `X` on `e₈`. -/
def rVal (c : ℝ) : ℝ := Real.sqrt (1 / 4 + 3 * c ^ 2 / 4)

theorem rVal_sq (c : ℝ) : rVal c ^ 2 = 1 / 4 + 3 * c ^ 2 / 4 :=
  Real.sq_sqrt (by positivity)

/-- The diagonal of `X`: `xVals` followed by `r`. -/
def x9 (c : ℝ) : Fin 9 → ℝ :=
  ![uVal, uVal, -uVal, -uVal, wVal, wVal, -wVal, -wVal, rVal c]

/-- The diagonal of `B_0 = X² - 1/4`: `(√3/8) tVals` followed by `3c²/4`. -/
def b0d (c : ℝ) : Fin 9 → ℝ :=
  ![varC, varC, varC, varC, -varC, -varC, -varC, -varC, 3 * c ^ 2 / 4]

/-- The diagonal of `B_1`: `(√3/8) sVals` followed by `0`. -/
def b1d : Fin 9 → ℝ := ![varC, -varC, varC, -varC, varC, -varC, varC, -varC, 0]

/-- The vertex points: `vertexPts c` followed by `3c/2`. -/
def pts9 (c : ℝ) : Fin 9 → ℝ :=
  ![3 * c / 2, c / 2, 3 * c / 2, c / 2, 3 * c / 2, c / 2, 3 * c / 2, c / 2, 3 * c / 2]

/-- The uniform unit vector of `ℝ⁸`, with no `e₈` component. -/
def ξ₉ : Q9 := WithLp.toLp 2 ![1 / Real.sqrt 8, 1 / Real.sqrt 8, 1 / Real.sqrt 8,
  1 / Real.sqrt 8, 1 / Real.sqrt 8, 1 / Real.sqrt 8, 1 / Real.sqrt 8, 1 / Real.sqrt 8, 0]

/-- The first eight coordinates of the new witness are those of `vertexVariancePhysical`. -/
theorem markedMeanDiag_castSucc (c : ℝ) (i : Fin 8) :
    x9 c i.castSucc = xVals i ∧ b0d c i.castSucc = (varC • tVals) i ∧
      b1d i.castSucc = (varC • sVals) i ∧ pts9 c i.castSucc = vertexPts c i ∧
      ξ₉.ofLp i.castSucc = ξ₈.ofLp i := by
  fin_cases i <;> simp [x9, b0d, b1d, pts9, xVals, tVals, sVals, vertexPts, ξ₉, ξ₈] <;> ring

theorem inner_ξ₉_dOp (d : Fin 9 → ℝ) :
    ⟪ξ₉, dOp d ξ₉⟫ = (d 0 + d 1 + d 2 + d 3 + d 4 + d 5 + d 6 + d 7) / 8 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 8 by norm_num)
  have h8 : Real.sqrt 8 ≠ 0 := by positivity
  rw [inner_dOp]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, ξ₉]
  simp
  field_simp
  rw [h]
  ring

theorem norm_ξ₉ : ‖ξ₉‖ = 1 := by
  have h := inner_ξ₉_dOp 1
  rw [dOp_one, one_apply_eq_self, real_inner_self_eq_norm_sq] at h
  simp only [Pi.one_apply] at h
  norm_num at h
  rcases h with h | h
  · exact h
  · linarith [norm_nonneg ξ₉]

theorem x9_mul_self (c : ℝ) : x9 c * x9 c = (1 : Fin 9 → ℝ) / 4 + b0d c := by
  funext i
  fin_cases i <;> simp [x9, b0d, ← sq, uVal_sq, wVal_sq, rVal_sq] <;> ring

/-- `X = diag(±u, ±w, r)`. -/
def markedMeanX (c : ℝ) : Q9 →L[ℝ] Q9 := dOp (x9 c)

/-- `B_0 = X² - 1/4 = diag((√3/8) tVals, 3c²/4)`. -/
def markedMeanB₀ (c : ℝ) : Q9 →L[ℝ] Q9 := dOp (b0d c)

/-- `B_1 = diag((√3/8) sVals, 0)`. -/
def markedMeanB₁ : Q9 →L[ℝ] Q9 := dOp b1d

theorem markedMeanX_mul_self (c : ℝ) :
    markedMeanX c * markedMeanX c = (1 / 4 : ℝ) • 1 + markedMeanB₀ c := by
  rw [markedMeanX, dOp_mul, x9_mul_self, markedMeanB₀, ← dOp_one, dOp, dOp, dOp, ← map_smul,
    ← map_add]
  congr 1
  ext i j
  by_cases h : i = j
  · subst h
    simp [div_eq_inv_mul]
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

theorem inner_ξ₉_markedMeanB₁ : ⟪ξ₉, markedMeanB₁ ξ₉⟫ = 0 := by
  rw [markedMeanB₁, inner_ξ₉_dOp]
  simp [b1d]

theorem pts9_mem {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (i : Fin 9) :
    pts9 c i ∈ Set.Icc (-2 : ℝ) 2 := by
  fin_cases i <;> simp [pts9] <;> constructor <;> linarith

/-- The vertex points, clamped to `[-2, 2]` (no clamping happens for `0 < c ≤ 1`). -/
def pt9 (c : ℝ) (i : Fin 9) : Set.Icc (-2 : ℝ) 2 :=
  Set.projIcc (-2) 2 (by norm_num) (pts9 c i)

theorem pt9_val {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (i : Fin 9) :
    (pt9 c i : ℝ) = pts9 c i := by
  rw [pt9, Set.projIcc_of_mem _ (pts9_mem hc0 hc1 i)]

/-- The diagonal vertex representation `Z(f) = diag(f(x_i))` on `ℝ⁹`. -/
def vertexDiag9 (c : ℝ) : VertexAlgebra →ₐ[ℝ] (Q9 →L[ℝ] Q9) :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 9)).toAlgEquiv.toAlgHom.comp
    ((Matrix.diagonalAlgHom ℝ).comp
      (AlgHom.pi fun i => ContinuousMap.evalAlgHom ℝ ℝ (pt9 c i)))

theorem vertexDiag9_apply (c : ℝ) (f : VertexAlgebra) :
    vertexDiag9 c f = dOp fun i => f (pt9 c i) := rfl

theorem vertexDiag9_vertexId {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    vertexDiag9 c vertexId = dOp (pts9 c) := by
  rw [vertexDiag9_apply]
  congr 1
  funext i
  exact pt9_val hc0 hc1 i

/-- The witness with all six regressions: `vertexVariancePhysical c b` extended by one
coordinate `e₈ ⊥ ξ`, on which `X = √(1/4 + 3c²/4)`, `B_0 = 3c²/4`, `B_1 = 0` and
`Z(f) = f(3c/2)`. It is a finite-dimensional regression witness only: it does not carry the
genuine edge distribution or vertex law, nor a `Row9Certificate` or `Row11Certificate`. -/
def markedMeanPhysical (c b : ℝ) : PhysicalSpace where
  G := Q9
  Z := vertexDiag9 c
  Z_symm _ := dOp_symm _
  X := markedMeanX c
  B₀ := markedMeanB₀ c
  B₁ := markedMeanB₁
  b := b
  limit := markedMeanX_mul_self c
  ξ := ξ₉
  norm_ξ := norm_ξ₉
  centered := inner_ξ₉_markedMeanB₁

end Witness

/-! ## Section 4: the values of the witness -/

section WitnessValues

variable {c : ℝ}

theorem norm_markedMeanB₀ (c : ℝ) :
    ‖markedMeanB₀ c‖ = max (Real.sqrt 3 / 8) (3 * c ^ 2 / 4) := by
  have hv := varC_pos
  refine le_antisymm (norm_dOp_le (le_max_of_le_left (by positivity)) fun i => ?_) ?_
  · have h1 : |varC| ≤ max (Real.sqrt 3 / 8) (3 * c ^ 2 / 4) := by
      rw [abs_of_pos hv]
      exact le_max_left _ _
    have h2 : |3 * c ^ 2 / 4| ≤ max (Real.sqrt 3 / 8) (3 * c ^ 2 / 4) := by
      rw [abs_of_nonneg (by positivity)]
      exact le_max_right _ _
    have h1' : |-varC| ≤ max (Real.sqrt 3 / 8) (3 * c ^ 2 / 4) := by rwa [abs_neg]
    fin_cases i <;> first | exact h1 | exact h1' | exact h2
  · refine max_le ?_ ?_
    · exact le_norm_dOp (b0d c) 0
    · exact le_norm_dOp (b0d c) 8

theorem inner_ξ₉_markedMeanB₀ : ⟪ξ₉, markedMeanB₀ c ξ₉⟫ = 0 := by
  rw [markedMeanB₀, inner_ξ₉_dOp]
  simp [b0d]

theorem norm_sq_dOp_ξ₉ (d : Fin 9 → ℝ) :
    ‖dOp d ξ₉‖ ^ 2 = (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + d 5 ^ 2 + d 6 ^ 2 +
      d 7 ^ 2) / 8 := by
  rw [← real_inner_self_eq_norm_sq, dOp_symm, ← mul_apply_eq_comp, dOp_mul, inner_ξ₉_dOp]
  simp only [Pi.mul_apply, sq]

theorem norm_sq_markedMeanB₀_ξ₉ : ‖markedMeanB₀ c ξ₉‖ ^ 2 = 3 / 64 := by
  rw [markedMeanB₀, norm_sq_dOp_ξ₉]
  simp [b0d, varC_sq]
  norm_num

theorem norm_sq_markedMeanB₁_ξ₉ : ‖markedMeanB₁ ξ₉‖ ^ 2 = 3 / 64 := by
  rw [markedMeanB₁, norm_sq_dOp_ξ₉]
  simp [b1d, varC_sq]
  norm_num

theorem inner_ξ₉_markedMeanX : ⟪ξ₉, markedMeanX c ξ₉⟫ = 0 := by
  rw [markedMeanX, inner_ξ₉_dOp]
  simp [x9]

theorem inner_ξ₉_markedMeanX_sq : ⟪ξ₉, (markedMeanX c * markedMeanX c) ξ₉⟫ = 1 / 4 := by
  rw [markedMeanX_mul_self, add_apply, inner_add_right, inner_ξ₉_markedMeanB₀, smul_apply,
    one_apply_eq_self, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_ξ₉]
  norm_num

theorem norm_markedMeanX_le_one (hc0 : 0 < c) (hc1 : c ≤ 1) : ‖markedMeanX c‖ ≤ 1 := by
  refine norm_dOp_le zero_le_one fun i => ?_
  rw [← sq_le_one_iff_abs_le_one]
  have hv := varC_pos
  have hv' := varC_lt
  have hc : c ^ 2 ≤ 1 := by nlinarith
  fin_cases i <;> simp [x9, uVal_sq, wVal_sq, rVal_sq] <;> nlinarith

theorem inner_ξ₉_vertexId (hc0 : 0 < c) (hc1 : c ≤ 1) (b : ℝ) :
    ⟪ξ₉, (markedMeanPhysical c b).Z vertexId ξ₉⟫ = c := by
  change ⟪ξ₉, vertexDiag9 c vertexId ξ₉⟫ = c
  rw [vertexDiag9_vertexId hc0 hc1, inner_ξ₉_dOp]
  simp [pts9]
  ring

theorem three_halves_le_norm_vertexId9 (hc0 : 0 < c) (hc1 : c ≤ 1) (b : ℝ) :
    3 * c / 2 ≤ ‖(markedMeanPhysical c b).Z vertexId‖ := by
  change 3 * c / 2 ≤ ‖vertexDiag9 c vertexId‖
  rw [vertexDiag9_vertexId hc0 hc1]
  exact le_norm_dOp (pts9 c) 8

/-- `Z(id)` is not a scalar: its diagonal takes the two values `3c/2` and `c/2`. -/
theorem vertexId9_not_scalar (hc0 : 0 < c) (hc1 : c ≤ 1) (b : ℝ) :
    ¬ ∃ r : ℝ, (markedMeanPhysical c b).Z vertexId = r • 1 := by
  rintro ⟨r, hr⟩
  change vertexDiag9 c vertexId = r • 1 at hr
  rw [vertexDiag9_vertexId hc0 hc1] at hr
  have key (i : Fin 9) : pts9 c i = r := by
    have h := inner_eB_dOp (pts9 c) i
    rw [hr, smul_apply, one_apply_eq_self, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_eB] at h
    linarith
  have h0 := key 0
  have h1 := key 1
  simp [pts9] at h0 h1
  linarith

/-- The vector state of `e₈` on the witness: `B_0 ↦ 3c²/4` and `Z(id) ↦ 3c/2 ≥ c`, a positive
state carrying the marked face mean. -/
theorem markedMean_cliqueState (hc0 : 0 < c) (hc1 : c ≤ 1) (b : ℝ) :
    ⟪eB 8, (markedMeanPhysical c b).B₀ (eB 8)⟫ = 3 * c ^ 2 / 4 ∧
      ⟪eB 8, (markedMeanPhysical c b).Z vertexId (eB 8)⟫ = 3 * c / 2 ∧
      c ≤ ⟪eB 8, (markedMeanPhysical c b).Z vertexId (eB 8)⟫ ∧
      ⟪eB (8 : Fin 9), ξ₉⟫ = 0 := by
  have hz : ⟪eB 8, (markedMeanPhysical c b).Z vertexId (eB 8)⟫ = 3 * c / 2 := by
    change ⟪eB 8, vertexDiag9 c vertexId (eB 8)⟫ = 3 * c / 2
    rw [vertexDiag9_vertexId hc0 hc1, inner_eB_dOp]
    rfl
  refine ⟨inner_eB_dOp (b0d c) 8, hz, by rw [hz]; linarith, ?_⟩
  simp [eB, ξ₉, EuclideanSpace.inner_single_left]

end WitnessValues

/-! ## Section 5: the six regressions and the rows -/

section SixRegressions

/-- The marked face mean test of at ratio `c`: `(3/4) c² ≤ ‖B_0‖`. It is
necessary for both row interfaces (`three_fourths_sq_le_norm_B0_of_row9_boca_comparison`,
`three_fourths_sq_le_norm_B0_of_row11_chart_comparison`). -/
def hasMarkedFaceMean (c : ℝ) (S : PhysicalSpace) : Prop := 3 / 4 * c ^ 2 ≤ ‖S.B₀‖

/-- The six regressions on every physical space that passes the marked, unmarked, marked face
mean and vertex tests: the null word vanishes, the marked word has norm at least
`√(1 + 3 b²/64)`, `‖L(W)‖ ≥ √3/8`, `‖B_0‖ ≥ max (√3/8) ((3/4) c²)`, the marked letters are
linear in `β`, and `c ≤ ‖Z(id)‖`, so `Z(id) ≠ 0`. -/
theorem physicalSix_regressions (S : PhysicalSpace) {c : ℝ} (hc : 0 < c)
    (hv : hasMarkedVariance S) (hu : hasUnmarkedVariance S) (hm : hasMarkedFaceMean c S)
    (hz : hasVertexMoment c S) :
    S.L nullTestWord = 0 ∧
      Real.sqrt (1 + 3 * S.b ^ 2 / 64) ≤ ‖S.L (markedObstructionWord S.b)‖ ∧
      Real.sqrt 3 / 8 ≤ ‖S.L unmarkedWord‖ ∧
      max (Real.sqrt 3 / 8) (3 / 4 * c ^ 2) ≤ ‖S.B₀‖ ∧
      S.L markedLetter₁ = (1 - S.b) • S.L markedLetter₀ + S.b • S.B₁ ∧
      c ≤ ‖S.Z vertexId‖ ∧ S.Z vertexId ≠ 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := physicalFive_regressions S hc hv hu hz
  exact ⟨h1, h2, h3, max_le hu hm, h4, h5, h6⟩

theorem hasMarkedVariance_markedMeanPhysical (c b : ℝ) :
    hasMarkedVariance (markedMeanPhysical c b) :=
  norm_sq_markedMeanB₁_ξ₉.ge

theorem hasUnmarkedVariance_markedMeanPhysical (c b : ℝ) :
    hasUnmarkedVariance (markedMeanPhysical c b) := by
  change Real.sqrt 3 / 8 ≤ ‖markedMeanB₀ c‖
  rw [norm_markedMeanB₀]
  exact le_max_left _ _

theorem hasMarkedFaceMean_markedMeanPhysical (c b : ℝ) :
    hasMarkedFaceMean c (markedMeanPhysical c b) := by
  change 3 / 4 * c ^ 2 ≤ ‖markedMeanB₀ c‖
  rw [norm_markedMeanB₀]
  exact le_max_of_le_right (by ring_nf; rfl)

theorem hasVertexMoment_markedMeanPhysical {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (b : ℝ) :
    hasVertexMoment c (markedMeanPhysical c b) := by
  have := three_halves_le_norm_vertexId9 hc0 hc1 b
  exact le_trans (by linarith) this

theorem not_hasMarkedFaceMean_vertexVariancePhysical {c : ℝ} (hc : 3 / 5 ≤ c) (c₀ b : ℝ) :
    ¬ hasMarkedFaceMean c (vertexVariancePhysical c₀ b) := by
  intro h
  rw [hasMarkedFaceMean, norm_B0_vertexVariancePhysical] at h
  exact absurd h (not_le.mpr (sqrt_three_div_eight_lt_three_fourths_sq hc))

/-- `markedMeanPhysical c b` (`0 < c ≤ 1`) passes all six regressions at once, with the exact
values `‖B_0‖ = max (√3/8) (3c²/4)`, `⟪ξ, B_0 ξ⟫ = ⟪ξ, B_1 ξ⟫ = ⟪ξ, X ξ⟫ = 0`,
`‖B_0 ξ‖² = ‖B_1 ξ‖² = 3/64`, `⟪ξ, X² ξ⟫ = 1/4`, `‖X‖ ≤ 1`, `⟪ξ, Z(id) ξ⟫ = c` and
`‖Z(id)‖ ≥ 3c/2`, and `Z(id)` is not a scalar. -/
theorem markedMeanPhysical_regressions {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (b : ℝ) :
    let S := markedMeanPhysical c b
    S.L nullTestWord = 0 ∧
      Real.sqrt (1 + 3 * b ^ 2 / 64) ≤ ‖S.L (markedObstructionWord b)‖ ∧
      Real.sqrt 3 / 8 ≤ ‖S.L unmarkedWord‖ ∧
      max (Real.sqrt 3 / 8) (3 / 4 * c ^ 2) ≤ ‖S.B₀‖ ∧
      S.L markedLetter₁ = (1 - b) • S.L markedLetter₀ + b • S.B₁ ∧
      c ≤ ‖S.Z vertexId‖ ∧ S.Z vertexId ≠ 0 ∧ (¬ ∃ r : ℝ, S.Z vertexId = r • 1) ∧
      ‖S.B₀‖ = max (Real.sqrt 3 / 8) (3 * c ^ 2 / 4) ∧
      ⟪S.ξ, S.Z vertexId S.ξ⟫ = c ∧ 3 * c / 2 ≤ ‖S.Z vertexId‖ ∧
      ⟪S.ξ, S.B₀ S.ξ⟫ = 0 ∧ ‖S.B₀ S.ξ‖ ^ 2 = 3 / 64 ∧
      ⟪S.ξ, S.B₁ S.ξ⟫ = 0 ∧ ‖S.B₁ S.ξ‖ ^ 2 = 3 / 64 ∧ ⟪S.ξ, S.X S.ξ⟫ = 0 ∧
      ⟪S.ξ, (S.X * S.X) S.ξ⟫ = 1 / 4 ∧ ‖S.X‖ ≤ 1 := by
  intro S
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := physicalSix_regressions S hc0
    (hasMarkedVariance_markedMeanPhysical c b) (hasUnmarkedVariance_markedMeanPhysical c b)
    (hasMarkedFaceMean_markedMeanPhysical c b) (hasVertexMoment_markedMeanPhysical hc0 hc1 b)
  exact ⟨h1, h2, h3, h4, h5, h6, h7, vertexId9_not_scalar hc0 hc1 b, norm_markedMeanB₀ c,
    inner_ξ₉_vertexId hc0 hc1 b, three_halves_le_norm_vertexId9 hc0 hc1 b,
    inner_ξ₉_markedMeanB₀, norm_sq_markedMeanB₀_ξ₉, inner_ξ₉_markedMeanB₁,
    norm_sq_markedMeanB₁_ξ₉, inner_ξ₉_markedMeanX, inner_ξ₉_markedMeanX_sq,
    norm_markedMeanX_le_one hc0 hc1⟩

/-- Row 9 input with all six regressions: `Row9FiveRegressionHypothesis` with the marked face
mean test at the target ratio. -/
def Row9SixRegressionHypothesis : Prop :=
  ∀ (seq : PrimeCliqueSeq) (ν : ProbabilityMeasure (Fin 5 → ℝ)), StrictMono seq.p →
    Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop
      (𝓝 (65785 / 100000)) →
    Tendsto seq.fiveFaceProb atTop (𝓝 ν) →
    ∃ M : PointedModel, M.Centered ∧ M.LimitRelation ∧
      ∃ (S : PhysicalSpace) (_ : Row9Certificate S) (T : PhysicalStageComparison S),
        hasMarkedVariance S ∧ hasUnmarkedVariance S ∧
          hasMarkedFaceMean (65785 / 100000) S ∧ hasVertexMoment (65785 / 100000) S ∧
          ∀ n, BocaFrameMomentBounds seq (stageAlphabet n) M 0 S.b (T.L n)

/-- The marked face mean test costs nothing: it follows from the Boca moment bounds. -/
theorem row9SixRegressionHypothesis_iff_five :
    Row9SixRegressionHypothesis ↔ Row9FiveRegressionHypothesis := by
  constructor
  · intro h seq ν hmono hratio hν
    obtain ⟨M, hc, hl, S, C, T, hv, hu, -, hz, hb⟩ := h seq ν hmono hratio hν
    exact ⟨M, hc, hl, S, C, T, hv, hu, hz, hb⟩
  · intro h seq ν hmono hratio hν
    obtain ⟨M, hc, hl, S, C, T, hv, hu, hz, hb⟩ := h seq ν hmono hratio hν
    exact ⟨M, hc, hl, S, C, T, hv, hu,
      three_fourths_sq_le_norm_B0_of_row9_boca_comparison seq ν hmono (by norm_num) hratio hν M
        hc S T hb, hz, hb⟩

theorem row9SixRegressionHypothesis_iff :
    Row9SixRegressionHypothesis ↔ Row9PhysicalVarianceHypothesis :=
  row9SixRegressionHypothesis_iff_five.trans row9FiveRegressionHypothesis_iff

/-- Row 9 (`0.65785`) with all six regressions. -/
theorem paleyCliqueConst_lt_65785_of_six_regressions (h : Row9SixRegressionHypothesis) :
    paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_65785_of_physical_variance (row9SixRegressionHypothesis_iff.mp h)

/-- Row 11 input with all six regressions. -/
def Row11SixRegressionHypothesis : Prop :=
  ∀ (seq : PrimeCliqueSeq) (ν : ProbabilityMeasure (Fin 5 → ℝ)), StrictMono seq.p →
    Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop
      (𝓝 (63299 / 100000)) →
    Tendsto seq.fiveFaceProb atTop (𝓝 ν) →
    ∃ (β₀ : ℝ) (S : PhysicalSpace) (_ : Row11Certificate S),
      hasMarkedVariance S ∧ hasUnmarkedVariance S ∧ hasMarkedFaceMean (63299 / 100000) S ∧
        hasVertexMoment (63299 / 100000) S ∧
        CliqueFrameSecondMoment.ChartWordMomentBounds seq S.L β₀ S.b

theorem row11SixRegressionHypothesis_iff_five :
    Row11SixRegressionHypothesis ↔ Row11FiveRegressionHypothesis := by
  constructor
  · intro h seq ν hmono hratio hν
    obtain ⟨β₀, S, C, hv, hu, -, hz, hb⟩ := h seq ν hmono hratio hν
    exact ⟨β₀, S, C, hv, hu, hz, hb⟩
  · intro h seq ν hmono hratio hν
    obtain ⟨β₀, S, C, hv, hu, hz, hb⟩ := h seq ν hmono hratio hν
    exact ⟨β₀, S, C, hv, hu,
      three_fourths_sq_le_norm_B0_of_row11_chart_comparison seq ν hmono (by norm_num) hratio hν
        β₀ S hb, hz, hb⟩

theorem row11SixRegressionHypothesis_iff :
    Row11SixRegressionHypothesis ↔ Row11PhysicalVarianceHypothesis :=
  row11SixRegressionHypothesis_iff_five.trans row11FiveRegressionHypothesis_iff

/-- Row 11 (`0.63299`) with all six regressions. -/
theorem paleyCliqueConst_lt_63299_of_six_regressions (h : Row11SixRegressionHypothesis) :
    paleyCliqueConst < ((63299 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_63299_of_physical_variance (row11SixRegressionHypothesis_iff.mp h)

end SixRegressions

end Paley.FreeProb.Rows9And11SixthRegressionFix
