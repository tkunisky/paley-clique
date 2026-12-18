/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Rows9And11UnmarkedRegressionAndSubspace
public import Paley.FreeProb.Rows9And11PhysicalVariance
public import Paley.FreeProb.Rows9And11PhysicalComparison
public import Paley.Tree.CliqueStateFaces
public import Paley.Tree.FreeProductProjection
import Mathlib.Tactic

/-!
# Rows 9 and 11: the vertex moment regression and the source subspace inclusion

code review 35 and code review 34 found two obstacles for the physical
comparison route of Rows 9 and 11.
: the `ℝ⁸` witness `fullVariancePhysical b` represents the vertex algebra by
evaluation at `0`, so `Z(id) = 0`, while both moment interfaces produce a positive state `ρ` with
the vertex face identity, and the clique face law gives `0 = ρ(Z(id)) = ∫ x dμ ≥ c > 0`.
(carried forward): the transfer of `Rows9And11UnmarkedRegressionAndSubspace` works
on `S_det = closure(A_det ξ)`, and the certificate's source rows lie in `ran P₁ + X ran P₁`, so
the inner test needs `ran P₁ + X ran P₁ ⊆ S_det` and the physical inverse inside the
represented algebra. This module proves the first finding as a regression, builds a witness
that passes all five regressions, and proves the transfer of the inner test from the source
inclusion, with an algebraic sufficient condition and a concrete toy.

* Section 1, the vertex obstruction. `le_norm_vertexId_of_faceIdentities`: every positive
 linear functional `ρ` satisfying the face identities of a clique face law of ratio `c` has
 `c ≤ ∫ x dμ = ρ(Z(id)) ≤ ‖Z(id)‖`; `ρ(1) = 1` comes from the vertex identity at `f = 1`
 (`state_one_of_faceIdentities`) and the bound `ρ(T) ≤ ‖T‖` from positivity of `‖T‖ - T`
 (`le_norm_of_pos_state`). Along every strictly increasing prime clique sequence with
 `|S_k|/√p_k → c > 0` and weakly convergent five-face laws, the state extraction of the row
 theorems gives `c ≤ ‖S.Z(id)‖` for every physical space satisfying the Row 9 Boca moment
 bounds (any centered pointed model and stage comparison; the limiting relation is not used),
 `le_norm_vertexId_of_row9_boca_comparison`, or the Row 11 chart moment bounds (any `β₀`),
 `le_norm_vertexId_of_row11_chart_comparison`. Hence `Z(id) ≠ 0`
 (`vertexId_ne_zero_of_le_norm`).
* Section 2, the rejections. `not_row9_boca_comparison_fullVariancePhysical` and
 `not_row11_chart_comparison_fullVariancePhysical`, for every `b` (and every `β₀`), from
 `fullVariancePhysical_Z_vertexId`; the same for the `ℝ⁴` witness `variancePhysical b` at the
 vertex level (`not_row11_chart_comparison_variancePhysical_vertex`).
* Section 3, the witness. `vertexVariancePhysical c b` keeps `X`, `B_0`, `B_1` and `ξ` of
 `fullVariancePhysical b` and represents the vertex algebra diagonally,
 `Z(f) = diag(f(x_i))` with `x_i = c + (c/2) s_i` and `s = diag(1 ⊗ σ_z)`, so the points are
 `3c/2` and `c/2`, inside `[-2, 2]` for `0 < c ≤ 1` (`vertexDiag`, built as an algebra
 homomorphism through `Matrix.toEuclideanCLM`). Exact values: `⟪ξ, Z(id) ξ⟫ = c`,
 `‖Z(id)‖ ≥ 3c/2`, and `Z(id)` is not a scalar multiple of `1` (`vertexId_not_scalar`).
* Section 4, the regressions. `hasVertexMoment c S` is `c ≤ ‖Z(id)‖`.
 `physicalFive_regressions`: null word, marked variance `‖1 - b B_1‖ ≥ √(1 + 3b²/64)`,
 unmarked variance `‖L(W)‖ ≥ √3/8`, `β`-linearity, and `c ≤ ‖Z(id)‖`, `Z(id) ≠ 0`.
 `vertexVariancePhysical_regressions` checks all five on the witness with the exact values.
 `Row9FiveRegressionHypothesis` and `Row11FiveRegressionHypothesis` add the unmarked and
 vertex tests; they are equivalent to the variance hypotheses
 (`row9FiveRegressionHypothesis_iff`, `row11FiveRegressionHypothesis_iff`), because both added
 tests follow from the moment bounds, and they give the `0.65785` and `0.63299` bounds.
* Section 5, the source inclusion . `sourceRow_diagAct_mem`: the source row
 `sourceRow X (diagAct P₁ v) = P₁ v₀ + X P₁ v₁` lies in every subspace containing
 `ran P₁ + X ran P₁`. `IsFixedStar C a` says `a ∈ A_det` (fixed by `E`, with a fixed adjoint
 in `𝒜`); it holds for `1` and is closed under products (`IsFixedStar.mul`), so every element
 of `A_det` leaves `S_det` invariant (`apply_mem_fixedCyclicSubspace`). The algebraic
 sufficient condition: if `X ∈ A_det` and `ran P₁ ⊆ S_det`, then
 `ran P₁ + X ran P₁ ⊆ S_det` (`source_inclusion_of_fixed`); and `ran P₁ ⊆ S_det` holds
 whenever `P₁` ranges in `closure(alg(W) ξ)` for a set `W ⊆ A_det` of generators, such as `X`
 and the `Z(f)` (`wordCyclicSubspace_le`, `sourceRow_mem_of_generators`). The transfer:
 `innerTest_of_subalg_conditional_resolvent_and_source_inclusion` derives the certificate's
 inner test for `Ainv` from `Ainv = R ∈ 𝒜`, the source inclusion, `E(R) ≤ T`, and the inner
 test for `T`; `innerTest_of_subalg_resolvent_premises_and_source_inclusion` takes the
 premises of `subalg_conditional_resolvent_le` instead of `E(R) ≤ T`, and
 `row9_inner_of_source_inclusion`, `row11_inner_of_source_inclusion` state the result in the
 exact form of the `inner` fields of `Row9Certificate` and `Row11Certificate`.
* Section 6, a concrete toy. `physAlg` is commutative, so it does not contain the projection
 `1 ⊗ (1 + σ_x)/2` onto its `S_det` (a remark, not formalized here). `flipExpectation` is the
 same twirl by `1 ⊗ σ_x` on the enlarged algebra `flipAlg = alg⟨σ_x ⊗ 1, 1 ⊗ σ_z, 1 ⊗ σ_x⟩`.
 There `X = σ_x ⊗ 1` and `P₁ = 1 ⊗ (1 + σ_x)/2` are both in `A_det`, `P₁` is an orthogonal
 projection, `ran P₁ + X ran P₁ ⊆ S_det`, `E(R_t) = I` for `R_t = I + t (1 ⊗ σ_z)`, and the
 inner test with `N = 2 I` passes for `R_t` itself, although `R_t ≰ I`
 (`toy_sourceSubspace_transfer`). The inclusion cannot be dropped: with `P₁ = I`, `X = 0` and
 `N = I`, `T = I` passes the inner test and `E(R_t) ≤ T`, but `R_t` fails it at `(e₀, 0)`
 (`toy_innerTest_fails_without_source_inclusion`).

## What is not proved

The certificates, as before: no physical space is shown to carry a `Row9Certificate` or a
`Row11Certificate`, or to satisfy the moment bounds of either row. The vertex test checks only
the first vertex moment, through a norm bound; `vertexVariancePhysical` does not carry the
genuine vertex law `μ` (its `Z` has two atoms and commutes with `X`, unlike a free-product
model), and its higher mixed moments are not compared with the chart. Like the unmarked test,
the vertex test adds nothing to the row hypotheses, which already imply it. For the
transfer is reduced to three conditions on an actual physical space that remain open: a
represented algebra `𝒜` with a `SubalgDetExpectation` that contains the physical inverse
(`Ainv = R ∈ 𝒜`) and satisfies the resolvent premises, the edge operator `X` in `A_det`, and
`ran P₁ ⊆ S_det` for the certificate's projection `P₁`. The toy shows these conditions are
consistent and that the last cannot be dropped; it is not a model of the reduced algebra.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.FreeProb.Rows9And11VertexRegressionAndSourceSubspace

open MeasureTheory Filter Topology TopologicalSpace Set
open Paley.FreeProb Paley.Tree Paley.FreeProb.Rows9And11PhysicalComparisonFix
open Paley.FreeProb.Rows9And11PhysicalVarianceFix
open Paley.FreeProb.Rows9And11UnmarkedRegressionAndSubspace
open Paley.FreeProb.FiveFaceCliqueBridge
open Paley.FreeProb.CliqueFrameArithmeticBridge Paley.FreeProb.Row9DilatedFaceBridge
open Paley.FreeProb.Row9DilatedComplete Paley.FreeProb.Row9BocaFreeProductRepair
open scoped Matrix RealInnerProductSpace

section VertexState

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The identity function on the vertex support, as an element of the vertex algebra. -/
abbrev vertexId : VertexAlgebra := vertexFn id continuousOn_id

theorem vertexFn_one : vertexFn (fun _ => (1 : ℝ)) continuousOn_const = 1 := by
  ext x
  rfl

/-- `‖T‖ - T` is a positive quadratic form, by Cauchy–Schwarz. -/
theorem posOp_norm_smul_one_sub (T : H →L[ℝ] H) : PosOp (‖T‖ • (1 : H →L[ℝ] H) - T) := by
  intro x
  rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  have h1 := real_inner_le_norm x (T x)
  have h2 := T.le_opNorm x
  have := norm_nonneg x
  nlinarith

/-- A positive linear functional with `ρ(1) = 1` is bounded by the operator norm. -/
theorem le_norm_of_pos_state {ρ : (H →L[ℝ] H) →ₗ[ℝ] ℝ}
    (hρ : ∀ T : H →L[ℝ] H, PosOp T → 0 ≤ ρ T) (h1 : ρ 1 = 1) (T : H →L[ℝ] H) :
    ρ T ≤ ‖T‖ := by
  have h := hρ _ (posOp_norm_smul_one_sub T)
  rw [map_sub, map_smul, h1, smul_eq_mul, mul_one] at h
  linarith

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {ν : Measure (Fin 5 → ℝ)} {c : ℝ}

/-- The vertex face identity forces `ρ(1) = 1`. -/
theorem state_one_of_faceIdentities {ρ : (H →L[ℝ] H) →ₗ[ℝ] ℝ}
    {Z : VertexAlgebra →ₐ[ℝ] (H →L[ℝ] H)} {X B₀ B : H →L[ℝ] H}
    (hid : FaceIdentities μ ν c ρ Z X B₀ B) : ρ 1 = 1 := by
  have h := hid.vertex (fun _ => 1) continuousOn_const
  rw [vertexFn_one, map_one] at h
  rw [h]
  simp

/-- , the abstract obstruction: every positive linear functional satisfying
the vertex face identity of a clique face law of ratio `c` has
`c ≤ ∫ x dμ = ρ(Z(id)) ≤ ‖Z(id)‖`. -/
theorem le_norm_vertexId_of_faceIdentities {ρ : (H →L[ℝ] H) →ₗ[ℝ] ℝ}
    (hρ : ∀ T : H →L[ℝ] H, PosOp T → 0 ≤ ρ T)
    {Z : VertexAlgebra →ₐ[ℝ] (H →L[ℝ] H)} {X B₀ B : H →L[ℝ] H}
    (law : CliqueFaceLaw μ c) (hid : FaceIdentities μ ν c ρ Z X B₀ B) :
    c ≤ ‖Z vertexId‖ := by
  have hv : ρ (Z vertexId) = ∫ x, x ∂μ := hid.vertex id continuousOn_id
  have := le_norm_of_pos_state hρ (state_one_of_faceIdentities hid) (Z vertexId)
  linarith [law.mean]

theorem vertexId_ne_zero_of_le_norm {Z : VertexAlgebra →ₐ[ℝ] (H →L[ℝ] H)} (hc : 0 < c)
    (h : c ≤ ‖Z vertexId‖) : Z vertexId ≠ 0 := by
  intro h0
  rw [h0, norm_zero] at h
  linarith

end VertexState

section VertexRows

variable (seq : PrimeCliqueSeq)

/-- , Row 9: along every strictly increasing prime clique sequence with
`|S_k|/√p_k → c > 0` and weakly convergent five-face laws, every physical space with stage
comparisons satisfying the Boca moment bounds (for any centered pointed model) has
`c ≤ ‖Z(id)‖`. -/
theorem le_norm_vertexId_of_row9_boca_comparison (ν : ProbabilityMeasure (Fin 5 → ℝ))
    (hmono : StrictMono seq.p) {c : ℝ} (hc : 0 < c)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c))
    (hν : Tendsto seq.fiveFaceProb atTop (𝓝 ν)) (M : PointedModel) (hcen : M.Centered)
    (S : PhysicalSpace) (T : PhysicalStageComparison S)
    (hb : ∀ n, BocaFrameMomentBounds seq (stageAlphabet n) M 0 S.b (T.L n)) :
    c ≤ ‖S.Z vertexId‖ := by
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
  exact le_norm_vertexId_of_faceIdentities (ρ := ρ.toLinearMap) hpos
    (cliqueFaceLaw_lifted hlaw hfaces) hid

/-- , Row 11: the same bound from the chart word moment bounds, for every
`β₀`. -/
theorem le_norm_vertexId_of_row11_chart_comparison (ν : ProbabilityMeasure (Fin 5 → ℝ))
    (hmono : StrictMono seq.p) {c : ℝ} (hc : 0 < c)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c))
    (hν : Tendsto seq.fiveFaceProb atTop (𝓝 ν)) (β₀ : ℝ) (S : PhysicalSpace)
    (hb : CliqueFrameSecondMoment.ChartWordMomentBounds seq S.L β₀ S.b) :
    c ≤ ‖S.Z vertexId‖ := by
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
  exact le_norm_vertexId_of_faceIdentities (ρ := ρ.toLinearMap) hpos
    (limit_cliqueFaceLaw_fourthMoment seq hνw (integral_marginal0_bcf ν) hc hratio) hid

end VertexRows

section Rejections

variable (seq : PrimeCliqueSeq)

theorem vertexEval_vertexId (G : Type) [NormedAddCommGroup G] [InnerProductSpace ℝ G] :
    vertexEval G vertexId = 0 := by
  simp only [vertexEval, AlgHom.comp_apply, ContinuousMap.evalAlgHom_apply, Algebra.ofId_apply]
  change algebraMap ℝ (G →L[ℝ] G) 0 = 0
  exact map_zero _

theorem fullVariancePhysical_Z_vertexId (b : ℝ) :
    (fullVariancePhysical b).Z vertexId = 0 :=
  vertexEval_vertexId Q8

theorem variancePhysical_Z_vertexId (b : ℝ) : (variancePhysical b).Z vertexId = 0 :=
  vertexEval_vertexId Q4

/-- : `fullVariancePhysical b` fails the Row 9 Boca moment interface along every
strictly increasing prime clique sequence of positive ratio with convergent five-face laws, for
every `b`, centered pointed model and stage comparison. -/
theorem not_row9_boca_comparison_fullVariancePhysical (b : ℝ)
    (ν : ProbabilityMeasure (Fin 5 → ℝ)) (hmono : StrictMono seq.p) {c : ℝ} (hc : 0 < c)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c))
    (hν : Tendsto seq.fiveFaceProb atTop (𝓝 ν)) (M : PointedModel) (hcen : M.Centered)
    (T : PhysicalStageComparison (fullVariancePhysical b)) :
    ¬ ∀ n, BocaFrameMomentBounds seq (stageAlphabet n) M 0 (fullVariancePhysical b).b (T.L n) :=
  fun hb => by
    have h := le_norm_vertexId_of_row9_boca_comparison seq ν hmono hc hratio hν M hcen _ T hb
    rw [fullVariancePhysical_Z_vertexId, norm_zero] at h
    linarith

/-- : `fullVariancePhysical b` fails the Row 11 chart moment interface, for
every `b` and `β₀`. -/
theorem not_row11_chart_comparison_fullVariancePhysical (b β₀ : ℝ)
    (ν : ProbabilityMeasure (Fin 5 → ℝ)) (hmono : StrictMono seq.p) {c : ℝ} (hc : 0 < c)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c))
    (hν : Tendsto seq.fiveFaceProb atTop (𝓝 ν)) :
    ¬ CliqueFrameSecondMoment.ChartWordMomentBounds seq (fullVariancePhysical b).L β₀
      (fullVariancePhysical b).b := fun hb => by
  have h := le_norm_vertexId_of_row11_chart_comparison seq ν hmono hc hratio hν β₀ _ hb
  rw [fullVariancePhysical_Z_vertexId, norm_zero] at h
  linarith

/-- The same rejection for the earlier `ℝ⁴` witness `variancePhysical b` at the vertex level,
independent of its `B_0 = 0` failure. -/
theorem not_row11_chart_comparison_variancePhysical_vertex (b β₀ : ℝ)
    (ν : ProbabilityMeasure (Fin 5 → ℝ)) (hmono : StrictMono seq.p) {c : ℝ} (hc : 0 < c)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c))
    (hν : Tendsto seq.fiveFaceProb atTop (𝓝 ν)) :
    ¬ CliqueFrameSecondMoment.ChartWordMomentBounds seq (variancePhysical b).L β₀
      (variancePhysical b).b := fun hb => by
  have h := le_norm_vertexId_of_row11_chart_comparison seq ν hmono hc hratio hν β₀ _ hb
  rw [variancePhysical_Z_vertexId, norm_zero] at h
  linarith

end Rejections

section VertexWitness

/-- The two vertex points `c ± c/2`, placed by the sign pattern `1 ⊗ σ_z`. -/
def vertexPts (c : ℝ) : Fin 8 → ℝ := fun i => c + c / 2 * sVals i

theorem sVals_cases (i : Fin 8) : sVals i = 1 ∨ sVals i = -1 := by
  fin_cases i <;> simp [sVals]

theorem vertexPts_mem {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (i : Fin 8) :
    vertexPts c i ∈ Set.Icc (-2 : ℝ) 2 := by
  unfold vertexPts
  rcases sVals_cases i with h | h <;> rw [h] <;> constructor <;> linarith

/-- The vertex points, clamped to `[-2, 2]` (no clamping happens for `0 < c ≤ 1`). -/
def vertexPt (c : ℝ) (i : Fin 8) : Set.Icc (-2 : ℝ) 2 :=
  Set.projIcc (-2) 2 (by norm_num) (vertexPts c i)

theorem vertexPt_val {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (i : Fin 8) :
    (vertexPt c i : ℝ) = vertexPts c i := by
  rw [vertexPt, Set.projIcc_of_mem _ (vertexPts_mem hc0 hc1 i)]

/-- The diagonal two-point vertex representation `Z(f) = diag(f(x_i))` on `ℝ⁸`. -/
def vertexDiag (c : ℝ) : VertexAlgebra →ₐ[ℝ] (Q8 →L[ℝ] Q8) :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 8)).toAlgEquiv.toAlgHom.comp
    ((Matrix.diagonalAlgHom ℝ).comp
      (AlgHom.pi fun i => ContinuousMap.evalAlgHom ℝ ℝ (vertexPt c i)))

theorem vertexDiag_apply (c : ℝ) (f : VertexAlgebra) :
    vertexDiag c f = diagOp fun i => f (vertexPt c i) := rfl

theorem vertexDiag_symm (c : ℝ) (f : VertexAlgebra) : SymOp (vertexDiag c f) :=
  diagOp_symm _

theorem vertexDiag_vertexId {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    vertexDiag c vertexId = diagOp (vertexPts c) := by
  rw [vertexDiag_apply]
  congr 1
  funext i
  exact vertexPt_val hc0 hc1 i

/-- The upgraded witness: `fullVariancePhysical b` with the two-point vertex representation. -/
def vertexVariancePhysical (c b : ℝ) : PhysicalSpace where
  G := Q8
  Z := vertexDiag c
  Z_symm := vertexDiag_symm c
  X := fullX
  B₀ := fullB₀
  B₁ := fullB₁
  b := b
  limit := fullX_mul_self
  ξ := ξ₈
  norm_ξ := norm_ξ₈
  centered := inner_ξ₈_fullB₁

/-- The basis vector `e_i` of `ℝ⁸`. -/
def e₈ (i : Fin 8) : Q8 := EuclideanSpace.single i 1

theorem norm_e₈ (i : Fin 8) : ‖e₈ i‖ = 1 := by
  simp [e₈]

theorem inner_e₈_diagOp (d : Fin 8 → ℝ) (i : Fin 8) : ⟪e₈ i, diagOp d (e₈ i)⟫ = d i := by
  rw [diagOp, Matrix.inner_toEuclideanCLM]
  simp [e₈, Matrix.mulVec_diagonal, dotProduct, Pi.single_apply]

theorem le_opNorm_of_inner {T : Q8 →L[ℝ] Q8} (i : Fin 8) : ⟪e₈ i, T (e₈ i)⟫ ≤ ‖T‖ := by
  have h1 := real_inner_le_norm (e₈ i) (T (e₈ i))
  have h2 := T.le_opNorm (e₈ i)
  rw [norm_e₈] at h1 h2
  linarith

theorem sum_sVals : ∑ i, sVals i = 0 := by
  simp [sVals, Fin.sum_univ_eight]

end VertexWitness

section VertexWitnessValues

variable {c : ℝ}

theorem inner_ξ₈_vertexId (hc0 : 0 < c) (hc1 : c ≤ 1) (b : ℝ) :
    ⟪ξ₈, (vertexVariancePhysical c b).Z vertexId ξ₈⟫ = c := by
  change ⟪ξ₈, vertexDiag c vertexId ξ₈⟫ = c
  rw [vertexDiag_vertexId hc0 hc1, inner_ξ₈_diagOp]
  simp only [vertexPts, Finset.sum_add_distrib, ← Finset.mul_sum, sum_sVals]
  simp

theorem three_halves_le_norm_vertexId (hc0 : 0 < c) (hc1 : c ≤ 1) (b : ℝ) :
    3 * c / 2 ≤ ‖(vertexVariancePhysical c b).Z vertexId‖ := by
  have h0 : ⟪e₈ 0, vertexDiag c vertexId (e₈ 0)⟫ = 3 * c / 2 := by
    rw [vertexDiag_vertexId hc0 hc1, inner_e₈_diagOp]
    simp only [vertexPts, sVals]
    norm_num
    ring
  calc 3 * c / 2 = ⟪e₈ 0, vertexDiag c vertexId (e₈ 0)⟫ := h0.symm
    _ ≤ _ := le_opNorm_of_inner (T := (vertexVariancePhysical c b).Z vertexId) 0

theorem le_norm_vertexId_vertexVariancePhysical (hc0 : 0 < c) (hc1 : c ≤ 1) (b : ℝ) :
    c ≤ ‖(vertexVariancePhysical c b).Z vertexId‖ := by
  linarith [three_halves_le_norm_vertexId hc0 hc1 b]

/-- `Z(id)` is not a scalar: its diagonal takes the two values `3c/2` and `c/2`. -/
theorem vertexId_not_scalar (hc0 : 0 < c) (hc1 : c ≤ 1) (b : ℝ) :
    ¬ ∃ r : ℝ, (vertexVariancePhysical c b).Z vertexId = r • 1 := by
  rintro ⟨r, hr⟩
  change vertexDiag c vertexId = r • 1 at hr
  rw [vertexDiag_vertexId hc0 hc1] at hr
  have key (i : Fin 8) : vertexPts c i = r := by
    have h := inner_e₈_diagOp (vertexPts c) i
    rw [hr, smul_apply, one_apply_eq_self, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_e₈] at h
    linarith
  have h0 := key 0
  have h1 := key 1
  simp only [vertexPts, sVals] at h0 h1
  norm_num at h0 h1
  linarith

end VertexWitnessValues

section FiveRegressions

/-- The vertex moment test of at ratio `c`: `c ≤ ‖Z(id)‖`. It is necessary for
both row interfaces (`le_norm_vertexId_of_row9_boca_comparison`,
`le_norm_vertexId_of_row11_chart_comparison`). -/
def hasVertexMoment (c : ℝ) (S : PhysicalSpace) : Prop := c ≤ ‖S.Z vertexId‖

/-- The five regressions on every physical space that passes the marked, unmarked and vertex
tests: the null word vanishes, the marked word has norm at least `√(1 + 3 b²/64)`,
`‖L(W)‖ ≥ √3/8`, the marked letters are linear in `β`, and `c ≤ ‖Z(id)‖`, so `Z(id) ≠ 0`. -/
theorem physicalFive_regressions (S : PhysicalSpace) {c : ℝ} (hc : 0 < c)
    (hv : hasMarkedVariance S) (hu : hasUnmarkedVariance S) (hz : hasVertexMoment c S) :
    S.L nullTestWord = 0 ∧
      Real.sqrt (1 + 3 * S.b ^ 2 / 64) ≤ ‖S.L (markedObstructionWord S.b)‖ ∧
      Real.sqrt 3 / 8 ≤ ‖S.L unmarkedWord‖ ∧
      S.L markedLetter₁ = (1 - S.b) • S.L markedLetter₀ + S.b • S.B₁ ∧
      c ≤ ‖S.Z vertexId‖ ∧ S.Z vertexId ≠ 0 :=
  ⟨S.L_nullTestWord, sqrt_variance_le_norm_markedObstruction S hv,
    (physical_L_unmarkedWord S).symm ▸ hu, physical_L_markedLetter₁ S, hz,
    vertexId_ne_zero_of_le_norm hc hz⟩

theorem hasMarkedVariance_vertexVariancePhysical (c b : ℝ) :
    hasMarkedVariance (vertexVariancePhysical c b) :=
  norm_sq_fullB₁_ξ₈.ge

theorem hasUnmarkedVariance_vertexVariancePhysical (c b : ℝ) :
    hasUnmarkedVariance (vertexVariancePhysical c b) :=
  norm_fullB₀.ge

theorem hasVertexMoment_vertexVariancePhysical {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (b : ℝ) :
    hasVertexMoment c (vertexVariancePhysical c b) :=
  le_norm_vertexId_vertexVariancePhysical hc0 hc1 b

theorem not_hasVertexMoment_fullVariancePhysical {c : ℝ} (hc : 0 < c) (b : ℝ) :
    ¬ hasVertexMoment c (fullVariancePhysical b) := by
  intro h
  rw [hasVertexMoment, fullVariancePhysical_Z_vertexId, norm_zero] at h
  linarith

/-- `vertexVariancePhysical c b` (`0 < c ≤ 1`) passes all five regressions at once. Besides the
values of `fullVariancePhysical`, its vertex representation has `⟪ξ, Z(id) ξ⟫ = c`,
`‖Z(id)‖ ≥ 3c/2 ≥ c`, and `Z(id)` is not a scalar. -/
theorem vertexVariancePhysical_regressions {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (b : ℝ) :
    let S := vertexVariancePhysical c b
    S.L nullTestWord = 0 ∧
      Real.sqrt (1 + 3 * b ^ 2 / 64) ≤ ‖S.L (markedObstructionWord b)‖ ∧
      ‖S.L unmarkedWord‖ = Real.sqrt 3 / 8 ∧
      S.L markedLetter₁ = (1 - b) • S.L markedLetter₀ + b • S.B₁ ∧
      c ≤ ‖S.Z vertexId‖ ∧ S.Z vertexId ≠ 0 ∧ (¬ ∃ r : ℝ, S.Z vertexId = r • 1) ∧
      ⟪S.ξ, S.Z vertexId S.ξ⟫ = c ∧ 3 * c / 2 ≤ ‖S.Z vertexId‖ ∧
      ‖S.B₀‖ = Real.sqrt 3 / 8 ∧ ⟪S.ξ, S.B₀ S.ξ⟫ = 0 ∧ ‖S.B₀ S.ξ‖ ^ 2 = 3 / 64 ∧
      ⟪S.ξ, S.B₁ S.ξ⟫ = 0 ∧ ‖S.B₁ S.ξ‖ ^ 2 = 3 / 64 ∧ ⟪S.ξ, S.X S.ξ⟫ = 0 ∧
      ⟪S.ξ, (S.X * S.X) S.ξ⟫ = 1 / 4 ∧ ‖S.X‖ ≤ 1 := by
  intro S
  obtain ⟨h1, h2, -, h4, h5, h6⟩ := physicalFive_regressions S hc0
    (hasMarkedVariance_vertexVariancePhysical c b) (hasUnmarkedVariance_vertexVariancePhysical c b)
    (hasVertexMoment_vertexVariancePhysical hc0 hc1 b)
  refine ⟨h1, h2, ?_, h4, h5, h6, vertexId_not_scalar hc0 hc1 b, inner_ξ₈_vertexId hc0 hc1 b,
    three_halves_le_norm_vertexId hc0 hc1 b, norm_fullB₀, inner_ξ₈_fullB₀, norm_sq_fullB₀_ξ₈,
    inner_ξ₈_fullB₁, norm_sq_fullB₁_ξ₈, inner_ξ₈_fullX, inner_ξ₈_fullX_sq, norm_fullX_le_one⟩
  rw [physical_L_unmarkedWord]
  exact norm_fullB₀

/-- Row 9 input with all five regressions. -/
def Row9FiveRegressionHypothesis : Prop :=
  ∀ (seq : PrimeCliqueSeq) (ν : ProbabilityMeasure (Fin 5 → ℝ)), StrictMono seq.p →
    Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop
      (𝓝 (65785 / 100000)) →
    Tendsto seq.fiveFaceProb atTop (𝓝 ν) →
    ∃ M : PointedModel, M.Centered ∧ M.LimitRelation ∧
      ∃ (S : PhysicalSpace) (_ : Row9Certificate S) (T : PhysicalStageComparison S),
        hasMarkedVariance S ∧ hasUnmarkedVariance S ∧ hasVertexMoment (65785 / 100000) S ∧
          ∀ n, BocaFrameMomentBounds seq (stageAlphabet n) M 0 S.b (T.L n)

/-- The unmarked and vertex tests cost nothing: both follow from the Boca moment bounds. -/
theorem row9FiveRegressionHypothesis_iff :
    Row9FiveRegressionHypothesis ↔ Row9PhysicalVarianceHypothesis := by
  constructor
  · intro h seq ν hmono hratio hν
    obtain ⟨M, hc, hl, S, C, T, hv, -, -, hb⟩ := h seq ν hmono hratio hν
    exact ⟨M, hc, hl, S, C, T, hv, hb⟩
  · intro h seq ν hmono hratio hν
    obtain ⟨M, hc, hl, S, C, T, hv, hb⟩ := h seq ν hmono hratio hν
    exact ⟨M, hc, hl, S, C, T, hv,
      sqrt_three_div_eight_le_norm_B0_of_row9_boca_comparison seq hmono M S T hb,
      le_norm_vertexId_of_row9_boca_comparison seq ν hmono (by norm_num) hratio hν M hc S T hb,
      hb⟩

/-- Row 9 (`0.65785`) with all five regressions. -/
theorem paleyCliqueConst_lt_65785_of_five_regressions (h : Row9FiveRegressionHypothesis) :
    paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_65785_of_physical_variance (row9FiveRegressionHypothesis_iff.mp h)

/-- Row 11 input with all five regressions. -/
def Row11FiveRegressionHypothesis : Prop :=
  ∀ (seq : PrimeCliqueSeq) (ν : ProbabilityMeasure (Fin 5 → ℝ)), StrictMono seq.p →
    Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop
      (𝓝 (63299 / 100000)) →
    Tendsto seq.fiveFaceProb atTop (𝓝 ν) →
    ∃ (β₀ : ℝ) (S : PhysicalSpace) (_ : Row11Certificate S),
      hasMarkedVariance S ∧ hasUnmarkedVariance S ∧ hasVertexMoment (63299 / 100000) S ∧
        CliqueFrameSecondMoment.ChartWordMomentBounds seq S.L β₀ S.b

theorem row11FiveRegressionHypothesis_iff :
    Row11FiveRegressionHypothesis ↔ Row11PhysicalVarianceHypothesis := by
  constructor
  · intro h seq ν hmono hratio hν
    obtain ⟨β₀, S, C, hv, -, -, hb⟩ := h seq ν hmono hratio hν
    exact ⟨β₀, S, C, hv, hb⟩
  · intro h seq ν hmono hratio hν
    obtain ⟨β₀, S, C, hv, hb⟩ := h seq ν hmono hratio hν
    exact ⟨β₀, S, C, hv,
      sqrt_three_div_eight_le_norm_B0_of_row11_chart_comparison seq hmono β₀ S hb,
      le_norm_vertexId_of_row11_chart_comparison seq ν hmono (by norm_num) hratio hν β₀ S hb, hb⟩

/-- Row 11 (`0.63299`) with all five regressions. -/
theorem paleyCliqueConst_lt_63299_of_five_regressions (h : Row11FiveRegressionHypothesis) :
    paleyCliqueConst < ((63299 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_63299_of_physical_variance (row11FiveRegressionHypothesis_iff.mp h)

end FiveRegressions

section SourceInclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The source rows of a certificate are the vectors `sourceRow X (diagAct P₁ v) =
P₁ v₀ + X P₁ v₁`, so they lie in every subspace containing `ran P₁ + X ran P₁`. -/
theorem sourceRow_diagAct_mem {V : Submodule ℝ H} {X P₁ : H →L[ℝ] H}
    (h₁ : ∀ x, P₁ x ∈ V) (h₂ : ∀ x, X (P₁ x) ∈ V) (v : Column 2 H) :
    sourceRow X (diagAct P₁ v) ∈ V := by
  simp only [sourceRow, diagAct, PiLp.toLp_apply]
  exact add_mem (h₁ _) (h₂ _)

variable {𝒜 : Subalgebra ℝ (H →L[ℝ] H)} {ξ : H}

/-- `a` is fixed by `E` and has an adjoint in `𝒜` that is fixed too: `a ∈ A_det` as a
`*`-algebra element. -/
def IsFixedStar (C : SubalgDetExpectation (Rows9And11PhysicalVarianceFix.vectorState ξ) 𝒜) (a : 𝒜) :
    Prop :=
  C.E a = a ∧ ∃ a' : 𝒜, C.E a' = a' ∧
    ∀ x z : H, ⟪(a : H →L[ℝ] H) x, z⟫ = ⟪x, (a' : H →L[ℝ] H) z⟫

variable (C : SubalgDetExpectation (Rows9And11PhysicalVarianceFix.vectorState ξ) 𝒜)

theorem isFixedStar_of_symm {a : 𝒜} (ha : C.E a = a) (hs : SymOp (a : H →L[ℝ] H)) :
    IsFixedStar C a :=
  ⟨ha, a, ha, hs⟩

theorem isFixedStar_one : IsFixedStar C 1 :=
  isFixedStar_of_symm C C.unital fun x z => by simp

/-- `A_det` is closed under products: `E(ab) = a E(b) = ab`, with adjoint `b' a'`. -/
theorem IsFixedStar.mul {a b : 𝒜} (ha : IsFixedStar C a) (hb : IsFixedStar C b) :
    IsFixedStar C (a * b) := by
  obtain ⟨ha, a', ha', hadj⟩ := ha
  obtain ⟨hb, b', hb', hbdj⟩ := hb
  refine ⟨by rw [C.left a ha, hb], b' * a', by rw [C.left b' hb', ha'], fun x z => ?_⟩
  simp only [Subalgebra.coe_mul, mul_apply_eq_comp]
  rw [hadj, hbdj]

theorem mem_fixedOrbit_iff {y : H} :
    y ∈ fixedOrbit C ↔ ∃ a : 𝒜, IsFixedStar C a ∧ y = (a : H →L[ℝ] H) ξ := by
  constructor
  · rintro ⟨a, ha, ha', rfl⟩
    exact ⟨a, ⟨ha, ha'⟩, rfl⟩
  · rintro ⟨a, ⟨ha, ha'⟩, rfl⟩
    exact ⟨a, ha, ha', rfl⟩

theorem self_mem_fixedOrbit : ξ ∈ fixedOrbit C :=
  (mem_fixedOrbit_iff C).mpr ⟨1, isFixedStar_one C, by simp⟩

theorem self_mem_fixedCyclicSubspace : ξ ∈ fixedCyclicSubspace C :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (self_mem_fixedOrbit C))

theorem apply_mem_fixedOrbit {a : 𝒜} (ha : IsFixedStar C a) {y : H} (hy : y ∈ fixedOrbit C) :
    (a : H →L[ℝ] H) y ∈ fixedOrbit C := by
  obtain ⟨b, hb, rfl⟩ := (mem_fixedOrbit_iff C).mp hy
  exact (mem_fixedOrbit_iff C).mpr ⟨a * b, ha.mul C hb, by simp⟩

/-- Every element of `A_det` leaves `S_det = closure(A_det ξ)` invariant. -/
theorem apply_mem_fixedCyclicSubspace {a : 𝒜} (ha : IsFixedStar C a) {y : H}
    (hy : y ∈ fixedCyclicSubspace C) : (a : H →L[ℝ] H) y ∈ fixedCyclicSubspace C := by
  let V := fixedCyclicSubspace C
  have hclosed : IsClosed ((V.comap (a : H →L[ℝ] H).toLinearMap : Submodule ℝ H) : Set H) :=
    (Submodule.isClosed_topologicalClosure _).preimage (a : H →L[ℝ] H).continuous
  have hle : Submodule.span ℝ (fixedOrbit C) ≤ V.comap (a : H →L[ℝ] H).toLinearMap :=
    Submodule.span_le.mpr fun z hz => Submodule.le_topologicalClosure _
      (Submodule.subset_span (apply_mem_fixedOrbit C ha hz))
  exact Submodule.topologicalClosure_minimal _ hle hclosed hy

/-- , the algebraic sufficient condition: if the edge operator `X` lies in
`A_det` and `ran P₁ ⊆ S_det`, then `ran P₁ + X ran P₁ ⊆ S_det`. -/
theorem source_inclusion_of_fixed {X : 𝒜} (hX : IsFixedStar C X) {P₁ : H →L[ℝ] H}
    (hP : ∀ x, P₁ x ∈ fixedCyclicSubspace C) :
    ∀ x, P₁ x ∈ fixedCyclicSubspace C ∧ (X : H →L[ℝ] H) (P₁ x) ∈ fixedCyclicSubspace C :=
  fun x => ⟨hP x, apply_mem_fixedCyclicSubspace C hX (hP x)⟩

/-- Words in elements of `A_det` applied to `ξ` lie in `S_det`. -/
theorem list_prod_apply_mem_fixedCyclicSubspace (l : List 𝒜)
    (hl : ∀ a ∈ l, IsFixedStar C a) : (l.prod : H →L[ℝ] H) ξ ∈ fixedCyclicSubspace C := by
  induction l with
  | nil => simpa using self_mem_fixedCyclicSubspace C
  | cons a l ih =>
    rw [List.prod_cons, Subalgebra.coe_mul, mul_apply_eq_comp]
    exact apply_mem_fixedCyclicSubspace C (hl a (by simp))
      (ih fun b hb => hl b (List.mem_cons_of_mem a hb))

/-- The closed cyclic subspace `closure(alg(W) ξ)` spanned by words in a set `W ⊆ 𝒜`. -/
def wordCyclicSubspace (W : Set 𝒜) : Submodule ℝ H :=
  (Submodule.span ℝ {y | ∃ l : List 𝒜, (∀ a ∈ l, a ∈ W) ∧
    y = (l.prod : H →L[ℝ] H) ξ}).topologicalClosure

/-- If every generator lies in `A_det` (for instance `X` and every `Z(f)`), then
`closure(alg(W) ξ) ⊆ S_det`. -/
theorem wordCyclicSubspace_le {W : Set 𝒜} (hW : ∀ a ∈ W, IsFixedStar C a) :
    wordCyclicSubspace (ξ := ξ) W ≤ fixedCyclicSubspace C :=
  Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr fun _ ⟨l, hl, hy⟩ =>
    hy ▸ list_prod_apply_mem_fixedCyclicSubspace C l fun a ha => hW a (hl a ha))
    (Submodule.isClosed_topologicalClosure _)

/-- , the sufficient condition for the projection of the certificate: if
`P₁` ranges inside `closure(alg(W) ξ)` for a set `W` of `A_det` generators containing `X`,
then `ran P₁ + X ran P₁ ⊆ S_det`, so every source row lies in `S_det`. -/
theorem sourceRow_mem_of_generators {W : Set 𝒜} (hW : ∀ a ∈ W, IsFixedStar C a) {X : 𝒜}
    (hX : X ∈ W) {P₁ : H →L[ℝ] H} (hP : ∀ x, P₁ x ∈ wordCyclicSubspace (ξ := ξ) W)
    (v : Column 2 H) :
    sourceRow (X : H →L[ℝ] H) (diagAct P₁ v) ∈ fixedCyclicSubspace C := by
  have h := source_inclusion_of_fixed C (hW X hX) fun x => wordCyclicSubspace_le C hW (hP x)
  exact sourceRow_diagAct_mem (fun x => (h x).1) (fun x => (h x).2) v

/-- : the quadratic forms of `R` and `T` compare on every source row, once
`ran P₁ + X ran P₁ ⊆ S_det` and `E(R) ≤ T`. -/
theorem sourceRow_quadForm_le {X P₁ T : H →L[ℝ] H} (R : 𝒜)
    (h₁ : ∀ x, P₁ x ∈ fixedCyclicSubspace C) (h₂ : ∀ x, X (P₁ x) ∈ fixedCyclicSubspace C)
    (hle : OpLe (C.E R : H →L[ℝ] H) T) (v : Column 2 H) :
    ⟪sourceRow X (diagAct P₁ v), (R : H →L[ℝ] H) (sourceRow X (diagAct P₁ v))⟫ ≤
      ⟪sourceRow X (diagAct P₁ v), T (sourceRow X (diagAct P₁ v))⟫ :=
  quadForm_le_of_opLe_on_fixedCyclicSubspace C hle (sourceRow_diagAct_mem h₁ h₂ v)

/-- , the inner test: if the physical inverse `Ainv` is (the action of) an
element `R` of the represented algebra, `ran P₁ + X ran P₁ ⊆ S_det`, `E(R) ≤ T`, and `T` passes
the inner test, then `Ainv` passes the inner test of the certificate. -/
theorem innerTest_of_subalg_conditional_resolvent_and_source_inclusion
    {X P₁ T : H →L[ℝ] H} {Ainv : H → H} (R : 𝒜) (hR : ∀ x, Ainv x = (R : H →L[ℝ] H) x)
    (h₁ : ∀ x, P₁ x ∈ fixedCyclicSubspace C) (h₂ : ∀ x, X (P₁ x) ∈ fixedCyclicSubspace C)
    (hle : OpLe (C.E R : H →L[ℝ] H) T) {N : Matrix (Fin 2) (Fin 2) ℝ}
    (hT : ∀ v, let w := diagAct P₁ v
      ⟪sourceRow X w, T (sourceRow X w)⟫ ≤ ⟪w, matrixLift N w⟫) :
    ∀ v, let w := diagAct P₁ v
      ⟪sourceRow X w, Ainv (sourceRow X w)⟫ ≤ ⟪w, matrixLift N w⟫ := fun v => by
  dsimp only
  rw [hR]
  exact (sourceRow_quadForm_le C R h₁ h₂ hle v).trans (hT v)

/-- The same, with `E(R) ≤ T` supplied by the premises of `subalg_conditional_resolvent_le`. -/
theorem innerTest_of_subalg_resolvent_premises_and_source_inclusion
    {dₘ A T X P₁ : H →L[ℝ] H} {Ainv : H → H} {R : 𝒜}
    {energy : (H →L[ℝ] H) → (H →L[ℝ] H)} (hR : ∀ x, Ainv x = (R : H →L[ℝ] H) x)
    (ha : SymOp A) (hp : PosOp A) (ht : ∀ x, A (T x) = x)
    (hsub : ∀ x, (A + dₘ - energy (C.E R)) ((C.E R : H →L[ℝ] H) x) = x)
    (hmajor : OpLe (energy (C.E R)) dₘ)
    (h₁ : ∀ x, P₁ x ∈ fixedCyclicSubspace C) (h₂ : ∀ x, X (P₁ x) ∈ fixedCyclicSubspace C)
    {N : Matrix (Fin 2) (Fin 2) ℝ}
    (hT : ∀ v, let w := diagAct P₁ v
      ⟪sourceRow X w, T (sourceRow X w)⟫ ≤ ⟪w, matrixLift N w⟫) :
    ∀ v, let w := diagAct P₁ v
      ⟪sourceRow X w, Ainv (sourceRow X w)⟫ ≤ ⟪w, matrixLift N w⟫ :=
  innerTest_of_subalg_conditional_resolvent_and_source_inclusion C R hR h₁ h₂
    (subalg_conditional_resolvent_le ha hp ht hsub hmajor) hT

end SourceInclusion

section CertificateInner

/-- The `inner` field of a `Row9Certificate`, from the source inclusion: the physical inverse
represented in `𝒜`, `ran P₁ + X ran P₁ ⊆ S_det`, `E(R) ≤ T`, and the inner test for `T`. -/
theorem row9_inner_of_source_inclusion {S : PhysicalSpace} {𝒜 : Subalgebra ℝ (S.G →L[ℝ] S.G)}
    {ξ : S.G} (C : SubalgDetExpectation (Rows9And11PhysicalVarianceFix.vectorState ξ) 𝒜)
    {P₁ T : S.G →L[ℝ] S.G} {Ainv : S.G → S.G} (R : 𝒜) (hR : ∀ x, Ainv x = (R : S.G →L[ℝ] S.G) x)
    (h₁ : ∀ x, P₁ x ∈ fixedCyclicSubspace C) (h₂ : ∀ x, S.X (P₁ x) ∈ fixedCyclicSubspace C)
    (hle : OpLe (C.E R : S.G →L[ℝ] S.G) T)
    (hT : ∀ v, let w := diagAct P₁ v
      ⟪sourceRow S.X w, T (sourceRow S.X w)⟫ ≤ ⟪w, matrixLift WeightedInverse.weighted.M w⟫) :
    ∀ v, let w := diagAct P₁ v
      ⟪sourceRow S.X w, Ainv (sourceRow S.X w)⟫ ≤
        ⟪w, matrixLift WeightedInverse.weighted.M w⟫ :=
  innerTest_of_subalg_conditional_resolvent_and_source_inclusion C R hR h₁ h₂ hle hT

/-- The `inner` field of a `Row11Certificate`, from the source inclusion. -/
theorem row11_inner_of_source_inclusion {S : PhysicalSpace}
    {𝒜 : Subalgebra ℝ (S.G →L[ℝ] S.G)} {ξ : S.G}
    (C : SubalgDetExpectation (Rows9And11PhysicalVarianceFix.vectorState ξ) 𝒜)
    {P₁ T : S.G →L[ℝ] S.G} {Ainv : S.G → S.G} (R : 𝒜)
    (hR : ∀ x, Ainv x = (R : S.G →L[ℝ] S.G) x)
    (h₁ : ∀ x, P₁ x ∈ fixedCyclicSubspace C) (h₂ : ∀ x, S.X (P₁ x) ∈ fixedCyclicSubspace C)
    (hle : OpLe (C.E R : S.G →L[ℝ] S.G) T)
    (hT : ∀ v, let w := diagAct P₁ v
      ⟪sourceRow S.X w, T (sourceRow S.X w)⟫ ≤
        ⟪w, matrixLift WeightedInverse.semiweight.M w⟫) :
    ∀ v, let w := diagAct P₁ v
      ⟪sourceRow S.X w, Ainv (sourceRow S.X w)⟫ ≤
        ⟪w, matrixLift WeightedInverse.semiweight.M w⟫ :=
  innerTest_of_subalg_conditional_resolvent_and_source_inclusion C R hR h₁ h₂ hle hT

end CertificateInner

section ConcreteSource

/-- The enlarged toy algebra `alg⟨σ_x ⊗ 1, 1 ⊗ σ_z, 1 ⊗ σ_x⟩ = alg⟨σ_x⟩ ⊗ M₂(ℝ)`, which
contains the projection `P₁ = 1 ⊗ (1 + σ_x)/2` onto `S_det`. -/
def flipAlg : Subalgebra ℝ (Q4 →L[ℝ] Q4) := Algebra.adjoin ℝ {swapOp, signOp, flipOp}

theorem swapOp_mem_flipAlg : swapOp ∈ flipAlg := Algebra.subset_adjoin (by simp)

theorem signOp_mem_flipAlg : signOp ∈ flipAlg := Algebra.subset_adjoin (by simp)

theorem flipOp_mem_flipAlg : flipOp ∈ flipAlg := Algebra.subset_adjoin (by simp)

theorem flipConj_flipOp : flipConj flipOp = flipOp := by
  rw [flipConj_apply, flipOp_mul_self, one_mul]

theorem flipConj_mem_flipAlg {T : Q4 →L[ℝ] Q4} (hT : T ∈ flipAlg) : flipConj T ∈ flipAlg := by
  have h : flipAlg.map flipConj ≤ flipAlg := by
    rw [flipAlg, AlgHom.map_adjoin]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨y, hy, rfl⟩
    rcases hy with rfl | rfl | rfl
    · rw [flipConj_swapOp]; exact swapOp_mem_flipAlg
    · rw [flipConj_signOp]; exact neg_mem signOp_mem_flipAlg
    · rw [flipConj_flipOp]; exact flipOp_mem_flipAlg
  exact h ⟨T, hT, rfl⟩

theorem twirl_mem_flipAlg {T : Q4 →L[ℝ] Q4} (hT : T ∈ flipAlg) : twirl T ∈ flipAlg :=
  Subalgebra.smul_mem _ (add_mem hT (flipConj_mem_flipAlg hT)) _

set_option synthInstance.maxHeartbeats 200000 in
-- The search for `Module ℝ flipAlg` through `EuclideanSpace` exceeds the default budget.
/-- The twirl by `1 ⊗ σ_x` on the enlarged algebra: a conditional expectation onto the
commutant of `1 ⊗ σ_x`, preserving the vector state of `ξ`. -/
def flipExpectation :
    SubalgDetExpectation (Rows9And11PhysicalVarianceFix.vectorState ξ₄) flipAlg where
  E :=
    { toFun := fun X => ⟨twirl X, twirl_mem_flipAlg X.property⟩
      map_add' := fun X Y => Subtype.ext (by
        change twirl (X + Y : Q4 →L[ℝ] Q4) = twirl X + twirl Y
        rw [twirl, twirl, twirl, map_add]; module)
      map_smul' := fun c X => Subtype.ext (by
        change twirl (c • (X : Q4 →L[ℝ] Q4)) = c • twirl X
        rw [twirl, twirl, map_smul]; module) }
  positive X h x := by
    change 0 ≤ ⟪x, twirl (X : Q4 →L[ℝ] Q4) x⟫
    rw [twirl, smul_apply, add_apply, flipConj_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      real_inner_smul_right, inner_add_right, ← flipOp_symm]
    have := h x
    have := h (flipOp x)
    positivity
  symm X h x y := by
    change ⟪twirl (X : Q4 →L[ℝ] Q4) x, y⟫ = ⟪x, twirl (X : Q4 →L[ℝ] Q4) y⟫
    have e1 : ⟪flipOp ((X : Q4 →L[ℝ] Q4) (flipOp x)), y⟫ =
        ⟪x, flipOp ((X : Q4 →L[ℝ] Q4) (flipOp y))⟫ := by
      rw [flipOp_symm, h, flipOp_symm]
    simp only [twirl, smul_apply, add_apply, flipConj_apply, mul_apply_eq_comp,
      real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right, e1, h x y]
  unital := Subtype.ext (by
    change twirl 1 = 1
    rw [twirl, map_one]; module)
  idem X := Subtype.ext (by
    change twirl (twirl X) = twirl X
    rw [show twirl (twirl X) = (1 / 2 : ℝ) • (twirl X + flipConj (twirl X)) from rfl,
      flipConj_twirl]
    module)
  left D hD X := Subtype.ext (by
    have hD' : twirl (D : Q4 →L[ℝ] Q4) = D := congrArg Subtype.val hD
    change twirl ((D : Q4 →L[ℝ] Q4) * X) = (D : Q4 →L[ℝ] Q4) * twirl X
    rw [twirl, twirl, map_mul, flipConj_of_twirl hD', ← mul_add]
    exact (ContinuousLinearMap.comp_smul _ _ _).symm)
  right D hD X := Subtype.ext (by
    have hD' : twirl (D : Q4 →L[ℝ] Q4) = D := congrArg Subtype.val hD
    change twirl ((X : Q4 →L[ℝ] Q4) * D) = twirl X * (D : Q4 →L[ℝ] Q4)
    rw [twirl, twirl, map_mul, flipConj_of_twirl hD', ← add_mul]
    exact (ContinuousLinearMap.smul_comp _ _ _).symm)
  trace X := by
    change Rows9And11PhysicalVarianceFix.vectorState ξ₄ (twirl X) =
      Rows9And11PhysicalVarianceFix.vectorState ξ₄ X
    rw [twirl, map_smul, map_add, vectorState_apply, vectorState_apply, flipConj_apply,
      mul_apply_eq_comp, mul_apply_eq_comp, flipOp_ξ₄, ← flipOp_symm, flipOp_ξ₄, smul_eq_mul]
    ring

/-- The edge operator of the toy, `X = σ_x ⊗ 1`. -/
def toyX : flipAlg := ⟨swapOp, swapOp_mem_flipAlg⟩

/-- The projection `P₁ = 1 ⊗ (1 + σ_x)/2` onto the `+1` eigenspace of `1 ⊗ σ_x`. -/
def toyPOp : Q4 →L[ℝ] Q4 := (1 / 2 : ℝ) • (1 + flipOp)

set_option synthInstance.maxHeartbeats 200000 in
-- The search for `Module ℝ flipAlg` through `EuclideanSpace` exceeds the default budget.
theorem toyPOp_mem : toyPOp ∈ flipAlg :=
  Subalgebra.smul_mem _ (add_mem (one_mem _) flipOp_mem_flipAlg) _

def toyP : flipAlg := ⟨toyPOp, toyPOp_mem⟩

theorem flipOp_flipOp (x : Q4) : flipOp (flipOp x) = x := by
  rw [← mul_apply_eq_comp, flipOp_mul_self, one_apply_eq_self]

theorem toyPOp_apply (x : Q4) : toyPOp x = (1 / 2 : ℝ) • (x + flipOp x) := by
  rw [toyPOp, smul_apply, add_apply, one_apply_eq_self]

theorem twirl_toyPOp : twirl toyPOp = toyPOp := by
  rw [twirl, toyPOp, map_smul, map_add, map_one, flipConj_flipOp]
  module

theorem isFixedStar_toyX : IsFixedStar flipExpectation toyX :=
  isFixedStar_of_symm flipExpectation (Subtype.ext twirl_swapOp) swapOp_symm

theorem isFixedStar_toyP : IsFixedStar flipExpectation toyP := by
  refine isFixedStar_of_symm flipExpectation (Subtype.ext twirl_toyPOp) fun x y => ?_
  change ⟪toyPOp x, y⟫ = ⟪x, toyPOp y⟫
  rw [toyPOp_apply, toyPOp_apply, real_inner_smul_left, real_inner_smul_right, inner_add_left,
    inner_add_right, flipOp_symm]

/-- `P₁` is an orthogonal projection. -/
theorem orthoProj_toyPOp : OrthoProj toyPOp where
  symm x y := by
    rw [toyPOp_apply, toyPOp_apply, real_inner_smul_left, real_inner_smul_right, inner_add_left,
      inner_add_right, flipOp_symm]
  idem x := by
    rw [toyPOp_apply, toyPOp_apply, map_smul, map_add, flipOp_flipOp]
    module

theorem flipOp_toyPOp (x : Q4) : flipOp (toyPOp x) = toyPOp x := by
  rw [toyPOp_apply, map_smul, map_add, flipOp_flipOp, add_comm]

theorem ξ₄_mem_fixedOrbit_flip : ξ₄ ∈ fixedOrbit flipExpectation := by
  simpa using self_mem_fixedOrbit flipExpectation

theorem swapOp_ξ₄_mem_fixedOrbit_flip : swapOp ξ₄ ∈ fixedOrbit flipExpectation :=
  apply_mem_fixedOrbit flipExpectation isFixedStar_toyX ξ₄_mem_fixedOrbit_flip

/-- The `+1` eigenspace of `1 ⊗ σ_x` lies in `S_det` for the enlarged toy. -/
theorem mem_fixedCyclicSubspace_flip_of_flipOp {v : Q4} (hv : flipOp v = v) :
    v ∈ fixedCyclicSubspace flipExpectation := by
  have h0 : v.ofLp 1 = v.ofLp 0 := by
    simpa [flipOp, flipMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using
      congrArg (fun w : Q4 => w.ofLp 0) hv
  have h2 : v.ofLp 3 = v.ofLp 2 := by
    simpa [flipOp, flipMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using
      congrArg (fun w : Q4 => w.ofLp 2) hv
  have hdec : v = (Real.sqrt 2 * v.ofLp 0) • ξ₄ + (Real.sqrt 2 * v.ofLp 2) • swapOp ξ₄ := by
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [swapOp, ξ₄, swapMat, h0, h2] <;> field_simp
  rw [hdec]
  refine Submodule.le_topologicalClosure _ (add_mem ?_ ?_)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ξ₄_mem_fixedOrbit_flip)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span swapOp_ξ₄_mem_fixedOrbit_flip)

/-- `ran P₁ ⊆ S_det` and `X ran P₁ ⊆ S_det` on the toy, the second from
`source_inclusion_of_fixed`. -/
theorem toy_source_inclusion (x : Q4) :
    toyPOp x ∈ fixedCyclicSubspace flipExpectation ∧
      swapOp (toyPOp x) ∈ fixedCyclicSubspace flipExpectation :=
  source_inclusion_of_fixed flipExpectation isFixedStar_toyX
    (fun y => mem_fixedCyclicSubspace_flip_of_flipOp (flipOp_toyPOp y)) x

set_option synthInstance.maxHeartbeats 200000 in
-- The search for `Module ℝ flipAlg` through `EuclideanSpace` exceeds the default budget.
theorem tiltOp_mem_flipAlg (t : ℝ) : tiltOp t ∈ flipAlg :=
  add_mem (one_mem _) (Subalgebra.smul_mem _ signOp_mem_flipAlg t)

/-- `R_t = I + t (1 ⊗ σ_z)` in the enlarged algebra. -/
def flipTilt (t : ℝ) : flipAlg := ⟨tiltOp t, tiltOp_mem_flipAlg t⟩

theorem flipExpectation_tilt (t : ℝ) : flipExpectation.E (flipTilt t) = 1 :=
  Subtype.ext (twirl_tiltOp t)

theorem matrixLift_two_smul_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (w : Column 2 H) : matrixLift ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) w = (2 : ℝ) • w := by
  ext i
  fin_cases i <;> simp [matrixLift, Matrix.one_apply]

theorem inner_column_two {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (w w' : Column 2 H) : ⟪w, w'⟫ = ⟪w 0, w' 0⟫ + ⟪w 1, w' 1⟫ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]

theorem norm_swapOp_apply (x : Q4) : ‖swapOp x‖ = ‖x‖ := by
  have h := norm_apply_eq_of_mul_self swapOp_symm zero_le_one
    (by rw [swapOp_mul_self, one_pow, one_smul]) x
  rwa [one_mul] at h

/-- The deterministic comparison `T = I` passes the inner test with `N = 2 I` for the edge
operator `σ_x ⊗ 1` and any first projection: `‖w₀ + X w₁‖² ≤ 2 ‖w₀‖² + 2 ‖w₁‖²`. -/
theorem toy_innerTest_one (P₁ : Q4 →L[ℝ] Q4) :
    ∀ v, let w := diagAct P₁ v
      ⟪sourceRow swapOp w, (1 : Q4 →L[ℝ] Q4) (sourceRow swapOp w)⟫ ≤
        ⟪w, matrixLift ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) w⟫ := fun v => by
  dsimp only
  set w := diagAct P₁ v
  rw [one_apply_eq_self, matrixLift_two_smul_one, real_inner_smul_right, inner_column_two,
    sourceRow, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  have hp := norm_add_sq_real (w 0) (swapOp (w 1))
  have hq := norm_sub_sq_real (w 0) (swapOp (w 1))
  rw [norm_swapOp_apply] at hp hq
  nlinarith [norm_nonneg (w 0 - swapOp (w 1))]

/-- , the concrete transfer: on the enlarged toy, `X = σ_x ⊗ 1` and
`P₁ = 1 ⊗ (1 + σ_x)/2` are both fixed by `E` with fixed adjoints, `P₁` is an orthogonal
projection, `ran P₁ + X ran P₁ ⊆ S_det`, `E(R_t) = I`, and the inner test passes for the
physical `R_t` itself through `innerTest_of_subalg_conditional_resolvent_and_source_inclusion`,
although `R_t ≰ I` on `ℝ⁴` for `t > 0`. -/
theorem toy_sourceSubspace_transfer {t : ℝ} (ht : 0 < t) :
    IsFixedStar flipExpectation toyX ∧ IsFixedStar flipExpectation toyP ∧
      OrthoProj toyPOp ∧
      (∀ x, toyPOp x ∈ fixedCyclicSubspace flipExpectation ∧
        swapOp (toyPOp x) ∈ fixedCyclicSubspace flipExpectation) ∧
      flipExpectation.E (flipTilt t) = 1 ∧
      (∀ v, let w := diagAct toyPOp v
        ⟪sourceRow swapOp w, tiltOp t (sourceRow swapOp w)⟫ ≤
          ⟪w, matrixLift ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) w⟫) ∧
      ¬ OpLe (tiltOp t) 1 := by
  refine ⟨isFixedStar_toyX, isFixedStar_toyP, orthoProj_toyPOp, toy_source_inclusion,
    flipExpectation_tilt t, ?_, not_opLe_tiltOp_one ht⟩
  exact innerTest_of_subalg_conditional_resolvent_and_source_inclusion flipExpectation
    (flipTilt t) (fun _ => rfl) (fun x => (toy_source_inclusion x).1)
    (fun x => (toy_source_inclusion x).2)
    (by rw [flipExpectation_tilt]; exact fun x => le_rfl) (toy_innerTest_one toyPOp)

/-- The source inclusion cannot be dropped: with `P₁ = I` (whose range leaves `S_det`),
`X = 0` and `N = I`, the comparison `T = I` passes the inner test and `E(R_t) = I ≤ T`, but
`R_t` fails it at `v = (e₀, 0)`. -/
theorem toy_innerTest_fails_without_source_inclusion {t : ℝ} (ht : 0 < t) :
    (∀ v, let w := diagAct (1 : Q4 →L[ℝ] Q4) v
      ⟪sourceRow 0 w, (1 : Q4 →L[ℝ] Q4) (sourceRow 0 w)⟫ ≤ ⟪w, matrixLift 1 w⟫) ∧
      OpLe (flipExpectation.E (flipTilt t) : Q4 →L[ℝ] Q4) 1 ∧
      ¬ ∀ v, let w := diagAct (1 : Q4 →L[ℝ] Q4) v
        ⟪sourceRow 0 w, tiltOp t (sourceRow 0 w)⟫ ≤ ⟪w, matrixLift 1 w⟫ := by
  refine ⟨fun v => ?_, by rw [flipExpectation_tilt]; exact fun x => le_rfl, fun h => ?_⟩
  · dsimp only
    rw [matrixLift_one, one_apply_eq_self, inner_column_two, sourceRow, zero_apply, add_zero]
    simp only [diagAct, PiLp.toLp_apply, one_apply_eq_self]
    linarith [real_inner_self_nonneg (x := v 1)]
  · have h0 := h (WithLp.toLp 2 ![e₄₀, 0])
    dsimp only at h0
    rw [matrixLift_one, inner_column_two, sourceRow, zero_apply, add_zero] at h0
    simp only [diagAct, PiLp.toLp_apply, one_apply_eq_self, Matrix.cons_val_zero,
      Matrix.cons_val_one, inner_zero_left, add_zero] at h0
    rw [inner_tiltOp, inner_e₄₀_signOp, inner_e₄₀_self] at h0
    linarith

end ConcreteSource

end Paley.FreeProb.Rows9And11VertexRegressionAndSourceSubspace
