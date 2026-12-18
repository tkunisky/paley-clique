/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Rows9And11ConditionalResolventBridge
import Mathlib.Tactic

/-!
# Joint marked and vertex moments for Rows 9 and 11

A single state must realize both means. Separating their pair by a linear functional
rules out the two previous diagonal models. Moving the extra vertex point to the mean
gives a simultaneous state without changing the cyclic vector or the marked resolvent.
The repaired model passes necessary tests. The arithmetic moment comparisons remain open.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.FreeProb.Rows9And11SeventhJointRegressionFix

open MeasureTheory Filter Topology TopologicalSpace Set
open Paley.FreeProb Paley.Tree Paley.FreeProb.Rows9And11PhysicalComparisonFix
open Paley.FreeProb.Rows9And11PhysicalVarianceFix
open Paley.FreeProb.Rows9And11UnmarkedRegressionAndSubspace
open Paley.FreeProb.Rows9And11VertexRegressionAndSourceSubspace
open Paley.FreeProb.Rows9And11SixthRegressionFix
open Paley.FreeProb.FiveFaceCliqueBridge
open Paley.FreeProb.CliqueFrameArithmeticBridge Paley.FreeProb.Row9DilatedFaceBridge
open Paley.FreeProb.Row9DilatedComplete Paley.FreeProb.Row9BocaFreeProductRepair
open Paley.FreeProb.Rows9And11ConditionalResolventBridge
open scoped Matrix RealInnerProductSpace

/-- The joint constraint on all scalar upper bounds of the pencil. -/
def HasJointMarkedVertex (c : ℝ) (S : PhysicalSpace) : Prop :=
  ∀ l : ℝ, l ≤ 3 * c / 4 → ∀ M : ℝ,
    OpLe (S.B₀ - l • S.Z vertexId) (M • 1) → (3 * c / 4 - l) * c ≤ M

section Necessity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ρ : (H →L[ℝ] H) →ₗ[ℝ] ℝ} {c l : ℝ}

/-- Linearity alone suffices for the lower bound at the common state. -/
theorem joint_face_lower_bound {B₀ Z : H →L[ℝ] H} (hm : c ≤ ρ Z)
    (hB : ρ B₀ = 3 / 4 * c * ρ Z) (hl : l ≤ 3 * c / 4) :
    (3 * c / 4 - l) * c ≤ ρ (B₀ - l • Z) := by
  rw [map_sub, map_smul, smul_eq_mul, hB]
  exact (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hl)).trans_eq (by ring)

private theorem state_le_scalar (hp : ∀ T : H →L[ℝ] H, PosOp T → 0 ≤ ρ T)
    (h1 : ρ 1 = 1) {T : H →L[ℝ] H} {M : ℝ} (h : OpLe T (M • 1)) : ρ T ≤ M := by
  have he := hp (M • 1 - T) fun x => by
    rw [sub_apply, inner_sub_right]
    exact sub_nonneg.mpr (h x)
  rwa [map_sub, map_smul, h1, smul_eq_mul, mul_one, sub_nonneg] at he

theorem joint_upper_bound_of_state {B₀ Z : H →L[ℝ] H}
    (hp : ∀ T : H →L[ℝ] H, PosOp T → 0 ≤ ρ T) (h1 : ρ 1 = 1)
    (hm : c ≤ ρ Z) (hB : ρ B₀ = 3 / 4 * c * ρ Z) (hl : l ≤ 3 * c / 4)
    {M : ℝ} (h : OpLe (B₀ - l • Z) (M • 1)) : (3 * c / 4 - l) * c ≤ M :=
  (joint_face_lower_bound hm hB hl).trans (state_le_scalar hp h1 h)

theorem joint_marked_vertex_of_faceIdentities {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ν : Measure (Fin 5 → ℝ)} (hp : ∀ T : H →L[ℝ] H, PosOp T → 0 ≤ ρ T)
    {Z : VertexAlgebra →ₐ[ℝ] (H →L[ℝ] H)} {X B₀ B : H →L[ℝ] H}
    (law : CliqueFaceLaw μ c) (faces : ExchangeableFaces μ ν)
    (hid : FaceIdentities μ ν c ρ Z X B₀ B) :
    ∀ l : ℝ, l ≤ 3 * c / 4 → ∀ M : ℝ,
      OpLe (B₀ - l • Z vertexId) (M • 1) → (3 * c / 4 - l) * c ≤ M := by
  intro l hl M h
  have hv : ρ (Z vertexId) = ∫ x, x ∂μ := hid.vertex id continuousOn_id
  exact joint_upper_bound_of_state hp (state_one_of_faceIdentities hid)
    (law.mean.trans_eq hv.symm) (by rw [hv, state_B0_of_faceIdentities faces hid]) hl h

end Necessity

section Comparisons

variable (seq : PrimeCliqueSeq)

theorem joint_marked_vertex_of_row9_boca_comparison
    (ν : ProbabilityMeasure (Fin 5 → ℝ))
    (hmono : StrictMono seq.p) {c : ℝ} (hc : 0 < c)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c))
    (hν : Tendsto seq.fiveFaceProb atTop (𝓝 ν)) (M : PointedModel) (hcen : M.Centered)
    (S : PhysicalSpace) (T : PhysicalStageComparison S)
    (hb : ∀ n, BocaFrameMomentBounds seq (stageAlphabet n) M 0 S.b (T.L n)) :
    HasJointMarkedVertex c S := by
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
  exact joint_marked_vertex_of_faceIdentities (ρ := ρ.toLinearMap) hpos
    (cliqueFaceLaw_lifted hlaw hfaces) (exchangeableFaces_lifted hfaces) hid

theorem joint_marked_vertex_of_row11_chart_comparison
    (ν : ProbabilityMeasure (Fin 5 → ℝ)) (hmono : StrictMono seq.p) {c : ℝ} (hc : 0 < c)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c))
    (hν : Tendsto seq.fiveFaceProb atTop (𝓝 ν)) (β₀ : ℝ) (S : PhysicalSpace)
    (hb : CliqueFrameSecondMoment.ChartWordMomentBounds seq S.L β₀ S.b) :
    HasJointMarkedVertex c S := by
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
  exact joint_marked_vertex_of_faceIdentities (ρ := ρ.toLinearMap) hpos
    (limit_cliqueFaceLaw_fourthMoment seq hνw (integral_marginal0_bcf ν) hc hratio)
    (limit_exchangeableFaces seq hνw (integral_marginal0_bcf ν)) hid

private theorem diagonal_upper {n : ℕ} (d z : Fin n → ℝ) {M : ℝ}
    (h : ∀ i, d i - 1 / 100 * z i ≤ M) :
    OpLe (dOp d - (1 / 100 : ℝ) • dOp z) (M • 1) := by
  intro x
  rw [sub_apply, inner_sub_right, smul_apply, real_inner_smul_right, inner_dOp,
    inner_dOp, smul_apply, real_inner_smul_right, one_apply_eq_self]
  have he := inner_dOp (1 : Fin n → ℝ) x
  rw [dOp_one, one_apply_eq_self] at he
  rw [he, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Pi.one_apply]
  linarith only [mul_le_mul_of_nonneg_right (h i) (sq_nonneg (x.ofLp i))]

private theorem old_coordinates {c : ℝ} (hc : 3 / 5 ≤ c) (i : Fin 9) :
    b0d c i - 1 / 100 * pts9 c i ≤ 3 / 4 * c ^ 2 - 3 / 200 * c := by
  have hv : varC ≤ 1 / 4 := by nlinarith [varC_sq]
  have hn := varC_pos
  have h : 1 / 4 ≤ 3 / 4 * c ^ 2 - 3 / 200 * c := by
    nlinarith [sq_nonneg (c - 3 / 5)]
  fin_cases i <;> simp [b0d, pts9] <;> linarith

theorem markedMeanPhysical_joint_upper {c : ℝ} (hc : 3 / 5 ≤ c) (hc1 : c ≤ 1) (b : ℝ) :
    let S := markedMeanPhysical c b
    OpLe (S.B₀ - (1 / 100 : ℝ) • S.Z vertexId) ((3 / 4 * c ^ 2 - 3 / 200 * c) • 1) := by
  change OpLe (dOp (b0d c) - (1 / 100 : ℝ) • vertexDiag9 c vertexId) _
  rw [vertexDiag9_vertexId (by linarith) hc1]
  exact diagonal_upper _ _ (old_coordinates hc)

theorem unifiedPhysical_joint_upper {c : ℝ} (hc : 3 / 5 ≤ c) (hc1 : c ≤ 1) (b : ℝ) :
    let S := unifiedPhysical c b
    OpLe (S.B₀ - (1 / 100 : ℝ) • S.Z vertexId) ((3 / 4 * c ^ 2 - 3 / 200 * c) • 1) := by
  change OpLe (dOp (b0d c ∘ base) - (1 / 100 : ℝ) • vertexDiag18 c vertexId) _
  rw [vertexDiag18_vertexId (by linarith) hc1]
  exact diagonal_upper _ _ fun i => old_coordinates hc (base i)

private theorem reject {c : ℝ} (hc : 3 / 5 ≤ c) (S : PhysicalSpace)
    (hu : OpLe (S.B₀ - (1 / 100 : ℝ) • S.Z vertexId) ((3 / 4 * c ^ 2 - 3 / 200 * c) • 1))
    (hj : HasJointMarkedVertex c S) : False := by
  linarith [hj (1 / 100) (by linarith) _ hu]

theorem not_row9_boca_comparison_markedMeanPhysical (b : ℝ)
    (ν : ProbabilityMeasure (Fin 5 → ℝ)) (hmono : StrictMono seq.p) {c : ℝ}
    (hc : 3 / 5 ≤ c) (hc1 : c ≤ 1)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c))
    (hν : Tendsto seq.fiveFaceProb atTop (𝓝 ν)) (M : PointedModel) (hcen : M.Centered)
    (T : PhysicalStageComparison (markedMeanPhysical c b)) :
    ¬ ∀ n, BocaFrameMomentBounds seq (stageAlphabet n) M 0 (markedMeanPhysical c b).b
      (T.L n) := fun hb => by
  exact reject hc (markedMeanPhysical c b) (markedMeanPhysical_joint_upper hc hc1 b)
    (joint_marked_vertex_of_row9_boca_comparison seq ν hmono (by linarith) hratio hν M hcen
      _ T hb)

theorem not_row11_chart_comparison_markedMeanPhysical (b β₀ : ℝ)
    (ν : ProbabilityMeasure (Fin 5 → ℝ)) (hmono : StrictMono seq.p) {c : ℝ}
    (hc : 3 / 5 ≤ c) (hc1 : c ≤ 1)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c))
    (hν : Tendsto seq.fiveFaceProb atTop (𝓝 ν)) :
    ¬ CliqueFrameSecondMoment.ChartWordMomentBounds seq (markedMeanPhysical c b).L β₀
      (markedMeanPhysical c b).b := fun hb => by
  exact reject hc (markedMeanPhysical c b) (markedMeanPhysical_joint_upper hc hc1 b)
    (joint_marked_vertex_of_row11_chart_comparison seq ν hmono (by linarith) hratio hν β₀ _ hb)

theorem not_row9_boca_comparison_unifiedPhysical (b : ℝ)
    (ν : ProbabilityMeasure (Fin 5 → ℝ)) (hmono : StrictMono seq.p) {c : ℝ}
    (hc : 3 / 5 ≤ c) (hc1 : c ≤ 1)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c))
    (hν : Tendsto seq.fiveFaceProb atTop (𝓝 ν)) (M : PointedModel) (hcen : M.Centered)
    (T : PhysicalStageComparison (unifiedPhysical c b)) :
    ¬ ∀ n, BocaFrameMomentBounds seq (stageAlphabet n) M 0 (unifiedPhysical c b).b
      (T.L n) := fun hb => by
  exact reject hc (unifiedPhysical c b) (unifiedPhysical_joint_upper hc hc1 b)
    (joint_marked_vertex_of_row9_boca_comparison seq ν hmono (by linarith) hratio hν M hcen
      _ T hb)

theorem not_row11_chart_comparison_unifiedPhysical (b β₀ : ℝ)
    (ν : ProbabilityMeasure (Fin 5 → ℝ)) (hmono : StrictMono seq.p) {c : ℝ}
    (hc : 3 / 5 ≤ c) (hc1 : c ≤ 1)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c))
    (hν : Tendsto seq.fiveFaceProb atTop (𝓝 ν)) :
    ¬ CliqueFrameSecondMoment.ChartWordMomentBounds seq (unifiedPhysical c b).L β₀
      (unifiedPhysical c b).b := fun hb => by
  exact reject hc (unifiedPhysical c b) (unifiedPhysical_joint_upper hc hc1 b)
    (joint_marked_vertex_of_row11_chart_comparison seq ν hmono (by linarith) hratio hν β₀ _ hb)

end Comparisons

section Repair

/-- Only the ninth point changes. Both copies use this same list. -/
def jointPoints (c : ℝ) : Fin 9 → ℝ :=
  ![3 * c / 2, c / 2, 3 * c / 2, c / 2, 3 * c / 2, c / 2, 3 * c / 2, c / 2, c]

def jointPoint (c : ℝ) (i : Fin 9) : Set.Icc (-2 : ℝ) 2 :=
  Set.projIcc (-2) 2 (by norm_num) (jointPoints c i)

private theorem jointPoint_val {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (i : Fin 9) :
    (jointPoint c i : ℝ) = jointPoints c i := by
  have h : jointPoints c i ∈ Set.Icc (-2 : ℝ) 2 := by
    fin_cases i <;> simp [jointPoints] <;> constructor <;> linarith
  rw [jointPoint, Set.projIcc_of_mem _ h]

def jointVertex (c : ℝ) : VertexAlgebra →ₐ[ℝ] (Q18 →L[ℝ] Q18) :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 18)).toAlgEquiv.toAlgHom.comp
    ((Matrix.diagonalAlgHom ℝ).comp
      (AlgHom.pi fun i => ContinuousMap.evalAlgHom ℝ ℝ (jointPoint c (base i))))

theorem jointVertex_apply (c : ℝ) (f : VertexAlgebra) :
    jointVertex c f = dOp fun i => f (jointPoint c (base i)) := rfl

theorem jointVertex_vertexId {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    jointVertex c vertexId = dOp (jointPoints c ∘ base) := by
  rw [jointVertex_apply]
  congr 1
  funext i
  exact jointPoint_val hc0 hc1 (base i)

def jointUnifiedPhysical (c b : ℝ) : PhysicalSpace where
  G := Q18
  Z := jointVertex c
  Z_symm _ := dOp_symm _
  X := unifiedX c
  B₀ := unifiedB₀ c
  B₁ := unifiedB₁
  b := b
  limit := unifiedX_mul_self c
  ξ := ξ18
  norm_ξ := norm_ξ18
  centered := inner_ξ18_unifiedB₁


variable {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
include hc0 hc1

/-- The atom at coordinate 8 realizes the prescribed means simultaneously. -/
theorem joint_simplex_feasible (b : ℝ) :
    let S := jointUnifiedPhysical c b
    ∃ ρ : (S.G →L[ℝ] S.G) →ₗ[ℝ] ℝ,
      ρ = Paley.Tree.vectorState (eB (8 : Fin 18)) ∧
      (∀ T : S.G →L[ℝ] S.G, PosOp T → 0 ≤ ρ T) ∧ ρ 1 = 1 ∧
      (∀ f, ρ (S.Z f) = f ⟨c, by constructor <;> linarith⟩) ∧
      ρ (S.Z vertexId) = c ∧ ρ S.B₀ = 3 / 4 * c ^ 2 ∧ ρ S.B₁ = 0 := by
  intro S
  refine ⟨Paley.Tree.vectorState (eB (8 : Fin 18)), rfl, fun _ h => h _, ?_, ?_, ?_, ?_, ?_⟩
  · change ⟪eB (8 : Fin 18), eB 8⟫ = 1
    rw [real_inner_self_eq_norm_sq, norm_eB, one_pow]
  · intro f
    change ⟪eB 8, jointVertex c f (eB 8)⟫ = _
    rw [jointVertex_apply, inner_eB_dOp]
    exact congrArg f (Subtype.ext (jointPoint_val hc0 hc1 8))
  · change ⟪eB 8, jointVertex c vertexId (eB 8)⟫ = _
    rw [jointVertex_vertexId hc0 hc1, inner_eB_dOp]
    rfl
  · change ⟪eB 8, dOp (b0d c ∘ base) (eB 8)⟫ = _
    rw [inner_eB_dOp]
    change 3 * c ^ 2 / 4 = _
    ring
  · change ⟪eB 8, dOp b1u (eB 8)⟫ = _
    rw [inner_eB_dOp]
    change 1 * (0 : ℝ) = 0
    exact mul_zero _

/-- Every linear test admits the value at the same atom. -/
theorem joint_linear_test (b a r s M : ℝ) :
    let S := jointUnifiedPhysical c b
    OpLe (a • S.B₀ + r • S.Z vertexId + s • S.B₁) (M • 1) →
      a * (3 / 4 * c ^ 2) + r * c ≤ M := by
  intro S h
  obtain ⟨ρ, -, hp, h1, -, hz, hB, hB'⟩ := joint_simplex_feasible hc0 hc1 b
  have he := state_le_scalar hp h1 h
  rw [map_add, map_add, map_smul, map_smul, map_smul, hB, hz, hB'] at he
  simpa only [smul_eq_mul, mul_zero, add_zero] using he

theorem joint_pencil (b l : ℝ) :
    let S := jointUnifiedPhysical c b
    ⟪eB 8, (S.B₀ - l • S.Z vertexId) (eB 8)⟫ = (3 * c / 4 - l) * c ∧
      ∀ M : ℝ, OpLe (S.B₀ - l • S.Z vertexId) (M • 1) → (3 * c / 4 - l) * c ≤ M := by
  intro S
  obtain ⟨ρ, he, hp, h1, -, hz, hB, -⟩ := joint_simplex_feasible hc0 hc1 b
  have hv : ρ (S.B₀ - l • S.Z vertexId) = (3 * c / 4 - l) * c := by
    rw [map_sub, map_smul, smul_eq_mul, hB, hz]
    ring
  exact ⟨by rw [he] at hv; exact hv, fun _ h => hv.ge.trans (state_le_scalar hp h1 h)⟩

theorem joint_vertex_values :
    ⟪ξ18, jointVertex c vertexId ξ18⟫ = c ∧ ‖jointVertex c vertexId‖ = 3 * c / 2 ∧
      ¬ ∃ r : ℝ, jointVertex c vertexId = r • 1 := by
  rw [jointVertex_vertexId hc0 hc1]
  refine ⟨?_, le_antisymm ?_ (le_norm_dOp (jointPoints c ∘ base) 0), ?_⟩
  · rw [inner_ξ18_dOp_lift, inner_ξ₉_dOp]
    simp [jointPoints]
    ring
  · refine norm_dOp_le (by positivity) fun i => ?_
    change |jointPoints c (base i)| ≤ _
    generalize base i = j
    rw [abs_le]
    constructor <;> fin_cases j <;> simp [jointPoints] <;> linarith
  · rintro ⟨r, hr⟩
    have key (i : Fin 18) : jointPoints c (base i) = r := by
      have h := inner_eB_dOp (jointPoints c ∘ base) i
      rw [hr, smul_apply, one_apply_eq_self, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_eB, one_pow, mul_one] at h
      exact h.symm
    have h0 : 3 * c / 2 = r := key 0
    have h1 : c / 2 = r := key 1
    linarith

theorem jointUnifiedPhysical_regressions (b : ℝ) :
    let S := jointUnifiedPhysical c b
    S.L nullTestWord = 0 ∧
      Real.sqrt (1 + 3 * b ^ 2 / 64) ≤ ‖S.L (markedObstructionWord b)‖ ∧
      Real.sqrt 3 / 8 ≤ ‖S.L unmarkedWord‖ ∧
      max (Real.sqrt 3 / 8) (3 / 4 * c ^ 2) ≤ ‖S.B₀‖ ∧
      S.L markedLetter₁ = (1 - b) • S.L markedLetter₀ + b • S.B₁ ∧
      c ≤ ‖S.Z vertexId‖ ∧ S.Z vertexId ≠ 0 ∧
      ‖S.B₀‖ = max (Real.sqrt 3 / 8) (3 * c ^ 2 / 4) ∧
      ⟪S.ξ, S.Z vertexId S.ξ⟫ = c ∧ ‖S.Z vertexId‖ = 3 * c / 2 ∧
      ⟪S.ξ, S.B₀ S.ξ⟫ = 0 ∧ ‖S.B₀ S.ξ‖ ^ 2 = 3 / 64 ∧
      ⟪S.ξ, S.B₁ S.ξ⟫ = 0 ∧ ‖S.B₁ S.ξ‖ ^ 2 = 3 / 64 ∧ ⟪S.ξ, S.X S.ξ⟫ = 0 ∧
      HasJointMarkedVertex c S := by
  intro S
  obtain ⟨hz, hn, -⟩ := joint_vertex_values hc0 hc1
  have hv : hasVertexMoment c S := by
    change c ≤ ‖jointVertex c vertexId‖
    linarith
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := physicalSix_regressions S hc0
    norm_sq_unifiedB₁_ξ18.ge
    (show Real.sqrt 3 / 8 ≤ ‖unifiedB₀ c‖ by rw [norm_unifiedB₀]; exact le_max_left _ _)
    (show 3 / 4 * c ^ 2 ≤ ‖unifiedB₀ c‖ by
      rw [norm_unifiedB₀]
      exact le_max_of_le_right (le_of_eq (by ring))) hv
  exact ⟨h1, h2, h3, h4, h5, h6, h7, norm_unifiedB₀ c, hz,
    hn, inner_ξ18_unifiedB₀, norm_sq_unifiedB₀_ξ18,
    inner_ξ18_unifiedB₁, norm_sq_unifiedB₁_ξ18, inner_ξ18_unifiedX,
    fun l _ => (joint_pencil hc0 hc1 b l).2⟩

end Repair

/-- The swap fixes all repaired vertex functions. The projection onto its fixed vectors
supplies the source inclusion, and the expectation kills a nonzero marked operator. -/
theorem jointUnifiedPhysical_expectation (c b : ℝ) :
    let S := jointUnifiedPhysical c b
    IsFixedStar unifiedExpectation (topEl S.X) ∧
      IsFixedStar unifiedExpectation (topEl S.B₀) ∧
      (∀ f, IsFixedStar unifiedExpectation (topEl (S.Z f))) ∧
      unifiedExpectation.E (topEl S.B₁) = 0 ∧ S.B₁ ≠ 0 ∧
      OrthoProj detProj ∧
      let X : Q18 →L[ℝ] Q18 := S.X
      ∀ x y, detProj x + X (detProj y) ∈ fixedCyclicSubspace unifiedExpectation := by
  intro S
  refine ⟨isFixedStar_unifiedX c, isFixedStar_unifiedB₀ c, ?_, unifiedExpectation_B₁,
    unifiedB₁_ne_zero, orthoProj_detProj, fun x y => ?_⟩
  · intro f
    exact isFixedStar_of_swapInvariant (d := fun i => f (jointPoint c (base i))) fun i => by
      simp only [base_swapFun]
  · exact Submodule.add_mem _ (detProj_mem_unifiedSdet x)
      (unified_source_inclusion_detProj c y).2

private theorem diagonal_inverse (d e : Fin 18 → ℝ) (h : dOp d * dOp e = 1) :
    Ring.inverse (dOp d) = dOp e ∧ Ring.inverse (dOp e) = dOp d := by
  have he : dOp e * dOp d = 1 := by rw [dOp_mul, mul_comm, ← dOp_mul, h]
  let u : (Q18 →L[ℝ] Q18)ˣ := ⟨dOp d, dOp e, h, he⟩
  exact ⟨Ring.inverse_unit u, Ring.inverse_unit u⁻¹⟩

/-- The marked resolvent and the swap are unchanged by the new vertex points. -/
theorem jointUnifiedPhysical_subordination (c b : ℝ) {t : ℝ} (ht : t ^ 2 < 64 / 3) :
    let S := jointUnifiedPhysical c b
    let A : Q18 →L[ℝ] Q18 := S.B₁
    unifiedExpectation.E (topEl (Ring.inverse (1 - t • A))) =
      topEl (Ring.inverse (1 - t ^ 2 • A ^ 2)) := by
  obtain ⟨hR, hT, -, -, hE, -⟩ := unified_subordination ht
  have hr : (1 - t • dOp b1u) * markedRes t = 1 := congrArg Subtype.val hR
  have hs : markedSub t * (1 - markedSig t) = 1 := congrArg Subtype.val hT
  have hsig : t ^ 2 • unifiedB₁ ^ 2 = markedSig t := by
    rw [unifiedB₁, pow_two (dOp _), dOp_mul, ← dOp_smul, markedSig]
    congr 1
    funext i
    simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, pow_two]
  change unifiedExpectation.E (topEl (Ring.inverse (1 - t • unifiedB₁))) =
    topEl (Ring.inverse (1 - t ^ 2 • unifiedB₁ ^ 2))
  rw [hsig, unifiedB₁, ← dOp_smul, one_sub_dOp, markedSig, one_sub_dOp]
  rw [← dOp_smul, one_sub_dOp, markedRes] at hr
  rw [markedSub, markedSig, one_sub_dOp] at hs
  rw [(diagonal_inverse _ _ hr).1, (diagonal_inverse _ _ hs).2]
  exact hE

def Row9SevenRegressionHypothesis : Prop :=
  ∀ (seq : PrimeCliqueSeq) (ν : ProbabilityMeasure (Fin 5 → ℝ)), StrictMono seq.p →
    Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop
      (𝓝 (65785 / 100000)) →
    Tendsto seq.fiveFaceProb atTop (𝓝 ν) →
    ∃ M : PointedModel, M.Centered ∧ M.LimitRelation ∧
      ∃ (S : PhysicalSpace) (_ : Row9Certificate S) (T : PhysicalStageComparison S),
        hasMarkedVariance S ∧ hasUnmarkedVariance S ∧
          hasMarkedFaceMean (65785 / 100000) S ∧ hasVertexMoment (65785 / 100000) S ∧
          HasJointMarkedVertex (65785 / 100000) S ∧
          ∀ n, BocaFrameMomentBounds seq (stageAlphabet n) M 0 S.b (T.L n)

theorem row9SevenRegressionHypothesis_iff :
    Row9SevenRegressionHypothesis ↔ Row9SixRegressionHypothesis := by
  constructor
  · intro h seq ν hmono hratio hν
    obtain ⟨M, hc, hl, S, C, T, hv, hu, hm, hz, -, hb⟩ := h seq ν hmono hratio hν
    exact ⟨M, hc, hl, S, C, T, hv, hu, hm, hz, hb⟩
  · intro h seq ν hmono hratio hν
    obtain ⟨M, hc, hl, S, C, T, hv, hu, hm, hz, hb⟩ := h seq ν hmono hratio hν
    exact ⟨M, hc, hl, S, C, T, hv, hu, hm, hz,
      joint_marked_vertex_of_row9_boca_comparison seq ν hmono (by norm_num) hratio hν
        M hc S T hb, hb⟩

theorem paleyCliqueConst_lt_65785_of_sevenRegressions (h : Row9SevenRegressionHypothesis) :
    paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_65785_of_six_regressions (row9SevenRegressionHypothesis_iff.mp h)

def Row11SevenRegressionHypothesis : Prop :=
  ∀ (seq : PrimeCliqueSeq) (ν : ProbabilityMeasure (Fin 5 → ℝ)), StrictMono seq.p →
    Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop
      (𝓝 (63299 / 100000)) →
    Tendsto seq.fiveFaceProb atTop (𝓝 ν) →
    ∃ (β₀ : ℝ) (S : PhysicalSpace) (_ : Row11Certificate S),
      hasMarkedVariance S ∧ hasUnmarkedVariance S ∧ hasMarkedFaceMean (63299 / 100000) S ∧
        hasVertexMoment (63299 / 100000) S ∧
        HasJointMarkedVertex (63299 / 100000) S ∧
        CliqueFrameSecondMoment.ChartWordMomentBounds seq S.L β₀ S.b

theorem row11SevenRegressionHypothesis_iff :
    Row11SevenRegressionHypothesis ↔ Row11SixRegressionHypothesis := by
  constructor
  · intro h seq ν hmono hratio hν
    obtain ⟨β₀, S, C, hv, hu, hm, hz, -, hb⟩ := h seq ν hmono hratio hν
    exact ⟨β₀, S, C, hv, hu, hm, hz, hb⟩
  · intro h seq ν hmono hratio hν
    obtain ⟨β₀, S, C, hv, hu, hm, hz, hb⟩ := h seq ν hmono hratio hν
    exact ⟨β₀, S, C, hv, hu, hm, hz,
      joint_marked_vertex_of_row11_chart_comparison seq ν hmono (by norm_num) hratio hν
        β₀ S hb, hb⟩

theorem paleyCliqueConst_lt_63299_of_sevenRegressions (h : Row11SevenRegressionHypothesis) :
    paleyCliqueConst < ((63299 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_63299_of_six_regressions (row11SevenRegressionHypothesis_iff.mp h)

end Paley.FreeProb.Rows9And11SeventhJointRegressionFix
