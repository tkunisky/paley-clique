/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Rows9And11TreeComparisonPhysicalBridge
import all Paley.FreeProb.Rows9And11TreeComparisonPhysicalBridge
import all Paley.Quartet.Operators
import Mathlib.Tactic

/-!
# Marked moments and one-sided tree tests

The shifted word detects the failure of a norm comparison even before taking a clique state.
For the signed projection test only one sandwiched marked moment needs an upper bound.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Rows9And11TreeMomentComparisonBridge

open Paley.Tree Paley.Tree.Realization Paley.Quartet MeasureTheory Filter Topology
open Rows9And11TreeComparisonPhysicalBridge Rows9And11PhysicalComparisonFix
open Rows9And11PhysicalVarianceFix WeightedInverse CliqueFrameArithmeticBridge
open FiveFaceCliqueBridge Row9DilatedFaceBridge Row9DilatedComplete Row9BocaFreeProductRepair
open scoped RealInnerProductSpace

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem contraction {T : E →L[ℝ] E} (hs : SymOp T)
    (h : ∀ x, |⟪x, T x⟫| ≤ 49 / 50 * ⟪x, x⟫) : ‖T‖ < 1 := by
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound T
    (by norm_num : (0 : ℝ) ≤ 99 / 100) fun x => ?_) (by norm_num)
  have ha := (abs_le.mp (h (x + T x))).2
  have hb := (abs_le.mp (h (x - T x))).1
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, ← hs x (T x), real_inner_self_eq_norm_sq] at ha hb
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  nlinarith [sq_nonneg ‖x‖]

end

private theorem block_bound {A b d} (h : Form A b d)
    (hl : 1 / 50 ≤ d 0 - ∑ k ∈ Finset.range 8, |d (k + 1)|)
    (hu : d 0 ≤ 1 / 2) (I : Type) (x : Blocks I TreeH) :
    |⟪x, (1 - (amplify I A - (1 - (b : ℝ)) • amplify I square)) x⟫| ≤
      49 / 50 * ⟪x, x⟫ := by
  have hp : PosOp ((1 : TreeH →L[ℝ] TreeH) - (A - (1 - (b : ℝ)) • square)) := by
    intro y
    rw [sub_apply, inner_sub_right, one_apply_eq_self, expand h, sub_nonneg]
    have he : (d 0 : ℝ) + ∑ k ∈ Finset.range 8, |(d (k + 1) : ℝ)| ≤ 1 := by
      exact_mod_cast (show d 0 + ∑ k ∈ Finset.range 8, |d (k + 1)| ≤ 1 by linarith)
    apply le_trans _ ((mul_le_mul_of_nonneg_right he
      (show 0 ≤ ⟪y, y⟫ from real_inner_self_nonneg)).trans_eq (one_mul _))
    rw [add_mul, Finset.sum_mul]
    refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => (le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (avg_bound _ _) (abs_nonneg _)
  have he := amplify_pos hp I x
  rw [map_sub, map_one, map_sub, map_smul] at he
  rw [abs_of_nonneg he, sub_apply, inner_sub_right, one_apply_eq_self]
  have hc : (1 / 50 : ℝ) ≤ ((d 0 - ∑ k ∈ Finset.range 8, |d (k + 1)| : ℚ) : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr hl
  linarith only [lower h I x, mul_le_mul_of_nonneg_right hc
    (show 0 ≤ ⟪x, x⟫ from real_inner_self_nonneg)]

private theorem shifted_norm (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {A b d} (h : Form A b d) (hl : 1 / 50 ≤ d 0 - ∑ k ∈ Finset.range 8, |d (k + 1)|)
    (hu : d 0 ≤ 1 / 2) (B : H μ →L[ℝ] H μ) (hs : SymOp B)
    (he : B = amplify _ A) :
    ‖compWord (Z μ) (Xlift μ) (B₀lift μ) B (markedObstructionWord b)‖ < 1 := by
  simp only [markedObstructionWord, map_sub, map_one, map_smul, compWord_markedLetter₀,
    compWord_markedLetter₁]
  apply contraction
  · intro x y
    simp only [B₀lift, sub_apply, smul_apply, one_apply_eq_self, mul_apply_eq_comp,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hs _ _, Xlift_symm μ _ _]
  · have e : B₀lift μ = amplify _ square := by
      rw [square, map_sub, map_mul, map_smul, map_one]
      rfl
    rw [he, e]
    exact block_bound h hl hu _

theorem shifted_norm9 :
    ‖compWord (Z cubicLaw) (Xlift cubicLaw) (B₀lift cubicLaw) weightedB
      (markedObstructionWord WeightedTree.b')‖ < 1 :=
  shifted_norm _ weightedB_tree_form (le_trans (by norm_num) row9_detSurplus_bounds.1.le)
    (by norm_num [WeightedTree.d]) _ tree_conditions9.2.2.2.2.2.1 weightedB_block

theorem shifted_norm11 :
    ‖compWord (Z semicircle) (Xlift semicircle) (B₀lift semicircle) semiweightB
      (markedObstructionWord Degree8.b')‖ < 1 :=
  shifted_norm _ semiweightB_tree_form (le_trans (by norm_num) row11_detSurplus_bounds.1.le)
    (by norm_num [Degree8.d]) _ tree_conditions11.2.2.2.2.2.1 semiweightB_block

private theorem forced_radius (seq : PrimeCliqueSeq) (hs : StrictMono seq.p)
    {R C : ℝ} (hr : 0 ≤ R) (hc : ∀ K : ℝ, 0 < K → ∀ᶠ k in atTop,
      1 ≤ R ^ (4 * Frame.momentOrder K (seq.p k)) +
        C ^ (2 * Frame.momentOrder K (seq.p k)) / Real.sqrt (seq.p k)) : 1 ≤ R := by
  have hl : Filter.map seq.p atTop ≤ atTop := hs.tendsto_atTop
  have he := Frame.root_limsup_le (C_F := 1) (C_B := C) (r := fun _ => 1) hl hr
    (fun K hK => by
      rw [Filter.eventually_map]
      have ht : Tendsto (fun k => Real.log (seq.p k)) atTop atTop :=
        Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hs.tendsto_atTop)
      filter_upwards [hc K hK, ht.eventually_ge_atTop 1] with k hk hlog
      simp only [abs_one, one_pow, one_mul]
      exact one_le_mul_of_one_le_of_one_le hlog hk)
  simpa using he

private theorem dim_pos (seq : PrimeCliqueSeq) (hs : StrictMono seq.p) :
    ∀ᶠ k in atTop, 0 < chartDim seq k := by
  filter_upwards [hs.tendsto_atTop.eventually_ge_atTop 13] with k hk
  have : Fact (seq.p k).Prime := seq.prime k
  have h4 := Spectral.four_mul_card_localSet (card_zmod_mod_four seq k)
  rw [ZMod.card] at h4
  change 0 < Fintype.card (Spectral.localSet (ZMod (seq.p k)))
  rw [Fintype.card_coe]
  omega

theorem no_boca_stages (seq : PrimeCliqueSeq) (hs : StrictMono seq.p)
    (M : PointedModel) (S : StageComparison) (β₀ β₁ : ℝ) :
    ¬ ∀ n, BocaFrameMomentBounds seq (stageAlphabet n) M β₀ β₁ (S.L n) := by
  intro h
  apply shifted_norm9.not_ge
  refine ge_of_tendsto (S.norm_tendsto _) (Eventually.of_forall fun n => ?_)
  obtain ⟨C, hc⟩ := (h n).trace (markedObstructionWord WeightedTree.b')
  refine forced_radius seq hs (C := C) (norm_nonneg _) fun K hK => ?_
  filter_upwards [hc K hK, dim_pos seq hs] with k hk hd
  exact (one_le_tau_bocaY_markedObstruction seq _ M β₀ β₁ k hd _ _).trans hk

theorem no_chart_words (seq : PrimeCliqueSeq) (hs : StrictMono seq.p) (β₀ β₁ : ℝ) :
    ¬ CliqueFrameSecondMoment.ChartWordMomentBounds seq
      (compWord (Z semicircle) (Xlift semicircle) (B₀lift semicircle) semiweightB) β₀ β₁ := by
  intro h
  obtain ⟨C, hc⟩ := h.trace (markedObstructionWord Degree8.b')
  apply shifted_norm11.not_ge
  refine forced_radius seq hs (C := C) (norm_nonneg _) fun K hK => ?_
  filter_upwards [hc K hK, dim_pos seq hs] with k hk hd
  exact (one_le_normTrace_chart_markedObstruction seq β₀ β₁ k hd _ _).trans hk

section Finite

open scoped Matrix

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

theorem finite_trace (b : ℝ) : normTrace (opBb K b) = 0 := by
  simp [normTrace, Matrix.trace, Matrix.diag_apply, opBb_diag]

theorem clique_vector (hq : Fintype.card K % 4 = 1) (S : Finset (Option K))
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Spectral.projConfR K x y = 1) (b : ℝ)
    {t : Option K × Option K × Option K} (ht : t ∈ Spectral.orderedTriples S) :
    dotProduct (Spectral.cliqueChartVec S t) (opBb K b *ᵥ Spectral.cliqueChartVec S t) =
      (1 / (4 * Real.sqrt (Fintype.card K : ℝ) * ((S.card - 3 : ℕ) : ℝ))) *
        ∑ p ∈ ((S \ {t.1, t.2.1, t.2.2}) ×ˢ (S \ {t.1, t.2.1, t.2.2})).filter
            (fun p => p.1 ≠ p.2),
          (quartetV K t.1 t.2.1 p.1 p.2 + quartetV K t.1 t.2.2 p.1 p.2 +
            quartetV K t.2.1 t.2.2 p.1 p.2) :=
  cliqueChartVec_quad_opBb hq S hS b ht

end Finite

section Order

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B C : E →L[ℝ] E} (X : E →L[ℝ] E) (W : VertexAlgebra →ₐ[ℝ] (E →L[ℝ] E))

theorem precision_antitone (p : WeightedInverse.Test) (h : PosOp (C - B)) :
    PosOp (facePrecision p X B - facePrecision p X C) := by
  rwa [show facePrecision p X B - facePrecision p X C = C - B by
    unfold facePrecision
    abel]

theorem sandwich_difference (p : FaceTest) (z lam ξ : ℝ) :
    let F := W (vertexFn p.f p.hf)
    p.sandwich W X C z lam ξ - p.sandwich W X B z lam ξ = F * (C - B) * F := by
  dsimp only [FaceTest.sandwich]
  rw [← sub_mul, ← mul_sub]
  congr 2
  abel

theorem sandwich_monotone (p : FaceTest) (z lam ξ : ℝ)
    (hs : SymOp (W (vertexFn p.f p.hf))) (h : PosOp (C - B)) :
    PosOp (p.sandwich W X C z lam ξ - p.sandwich W X B z lam ξ) := by
  rw [sandwich_difference]
  intro x
  rw [mul_apply_eq_comp, mul_apply_eq_comp, ← hs]
  exact h _

variable {μ : Measure ℝ} {ν : Measure (Fin 5 → ℝ)} {c : ℝ}
  {ρ : (E →L[ℝ] E) →ₗ[ℝ] ℝ} {W X} {B₀ : E →L[ℝ] E}

theorem marked_mean (faces : ExchangeableFaces μ ν)
    (h : FaceIdentities μ ν c ρ W X B₀ B) :
    ρ B = 3 / 4 * c * (∫ v, v 2 ∂ν) ∧ ρ B = 3 / 4 * c * (∫ t, t ∂μ) ∧ ρ B = ρ B₀ := by
  have e (Y) (hy : Y = B₀ ∨ Y = B) : ρ Y = 3 / 4 * c * (∫ v, v 2 ∂ν) := by
    have he := h.marked Y hy (fun _ => 1) (fun _ => 1) continuousOn_const continuousOn_const
    have ho : vertexFn (fun _ => 1) continuousOn_const = 1 := rfl
    simpa only [ho, map_one, one_mul, mul_one] using he
  have hb := e B (.inr rfl)
  exact ⟨hb, hb.trans (congrArg _ (faces.marginal id continuousOn_id 2)),
    hb.trans (e B₀ (.inl rfl)).symm⟩

theorem interpolation_mean (faces : ExchangeableFaces μ ν)
    (h : FaceIdentities μ ν c ρ W X B₀ B) {b : ℝ} (hb : b ≠ 0) :
    ρ (b⁻¹ • (B - (1 - b) • B₀)) = 3 / 4 * c * (∫ t, t ∂μ) := by
  obtain ⟨-, he, he'⟩ := marked_mean faces h
  rw [map_smul, map_sub, map_smul, ← he', he, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

end Order

/-- The quantifiers in the original comparisons can only hold vacuously. -/
def NoLimit (c : ℝ) : Prop :=
  ∀ (seq : PrimeCliqueSeq) (ν : ProbabilityMeasure (Fin 5 → ℝ)), StrictMono seq.p →
    Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c) →
    Tendsto seq.fiveFaceProb atTop (𝓝 ν) → False

theorem boca_iff_no_limit : TreeBocaComparison ↔ NoLimit (65785 / 100000) := by
  constructor
  · intro h seq ν hs hr hv
    obtain ⟨M, -, -, S, hb⟩ := h seq ν hs hr hv
    exact no_boca_stages seq hs M S _ _ hb
  · exact fun h seq ν hs hr hv => (h seq ν hs hr hv).elim

theorem chart_iff_no_limit : TreeChartComparison ↔ NoLimit (63299 / 100000) := by
  constructor
  · intro h seq ν hs hr hv
    obtain ⟨β, hb⟩ := h seq ν hs hr hv
    exact no_chart_words seq hs β _ hb
  · exact fun h seq ν hs hr hv => (h seq ν hs hr hv).elim

section Comparison

variable {σ : Measure ℝ} [IsProbabilityMeasure σ] {μ : Measure ℝ}
  {ν : Measure (Fin 5 → ℝ)} {c : ℝ} {B Y : H σ →L[ℝ] H σ}
  {ρ : (H σ →L[ℝ] H σ) →ₗ[ℝ] ℝ}

/-- The state need only dominate the finite face weight on the one test used in the row. -/
def TestDominance (p : WeightedInverse.Test) (B : H σ →L[ℝ] H σ)
    (μ : Measure ℝ) (ν : Measure (Fin 5 → ℝ)) (c : ℝ)
    (ρ : (H σ →L[ℝ] H σ) →ₗ[ℝ] ℝ) : Prop :=
  faceWeight μ ν c p.g p.face.a p.face.ℓ p.face.f ≤
    ρ (p.face.sandwich (Z σ) (Xlift σ) B p.z p.lam p.g)

/-- With a physical letter Y, the only extra moment is the one tested against f on both sides.
One can take Y equal to the centered square if only its face identities are available. -/
theorem dominance_iff (p : WeightedInverse.Test) (faces : ExchangeableFaces μ ν)
    (h : FaceIdentities μ ν c ρ (Z σ) (Xlift σ) (B₀lift σ) Y) :
    TestDominance p B μ ν c ρ ↔
      let F := Z σ (vertexFn p.face.f p.face.hf)
      3 / 4 * c * (∫ v, p.face.f (v 0) * p.face.f (v 1) * v 2 ∂ν) ≤ ρ (F * B * F) := by
  have he := congrArg ρ (sandwich_difference (B := Y) (C := B) (Xlift σ) (Z σ)
    p.face p.z p.lam p.g)
  rw [map_sub, face_sandwich_eq p.face faces h (Xlift_sq σ), mul_sub, sub_mul, map_sub,
    h.marked Y (.inr rfl)] at he
  unfold TestDominance
  dsimp only
  exact sub_nonneg.symm.trans (he ▸ sub_nonneg)

theorem dominance_of_order (p : WeightedInverse.Test) (faces : ExchangeableFaces μ ν)
    (h : FaceIdentities μ ν c ρ (Z σ) (Xlift σ) (B₀lift σ) Y)
    (hp : ∀ T : H σ →L[ℝ] H σ, PosOp T → 0 ≤ ρ T) (hle : PosOp (B - Y)) :
    TestDominance p B μ ν c ρ := by
  unfold TestDominance
  rw [← face_sandwich_eq p.face faces h (Xlift_sq σ) p.z p.lam, ← sub_nonneg, ← map_sub]
  exact hp _ (sandwich_monotone _ _ _ _ _ _ (Z_symm σ _) hle)

theorem dominance_of_faces (p : WeightedInverse.Test) (faces : ExchangeableFaces μ ν)
    (h : FaceIdentities μ ν c ρ (Z σ) (Xlift σ) (B₀lift σ) B) :
    TestDominance p B μ ν c ρ :=
  (face_sandwich_eq p.face faces h (Xlift_sq σ) p.z p.lam p.g).ge

/-- This asks for a state only along a hypothetical extremal sequence. -/
def LimitDominance (p : WeightedInverse.Test) (B : H σ →L[ℝ] H σ) (c : ℝ) : Prop :=
  ∀ (seq : PrimeCliqueSeq) (ν : ProbabilityMeasure (Fin 5 → ℝ)), StrictMono seq.p →
    Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c) →
    Tendsto seq.fiveFaceProb atTop (𝓝 ν) →
    ∃ ρ : (H σ →L[ℝ] H σ) →ₗ[ℝ] ℝ, (∀ T : H σ →L[ℝ] H σ, PosOp T → 0 ≤ ρ T) ∧
      TestDominance p B ((ν : Measure (Fin 5 → ℝ)).map fun v => v 0) ν c ρ

private theorem bound {p : WeightedInverse.Test} (hc : 0 < c) (h : LimitDominance p B c)
    (ht : PosOp (-p.face.sandwich (Z σ) (Xlift σ) B p.z p.lam p.g))
    (hx : ∀ {m : Measure ℝ} {n : Measure (Fin 5 → ℝ)} [IsProbabilityMeasure m]
      [IsProbabilityMeasure n], CliqueFaceLaw m c → ExchangeableFaces m n →
      faceWeight m n c p.g p.face.a p.face.ℓ p.face.f ≤ 0 → False) :
    paleyCliqueConst < (c : EReal) := by
  by_contra! hle
  obtain ⟨seq, ν, hs, -, hr, hv, -⟩ :=
    Higher.SignedChainBridge.exists_weakLimit_primeCliqueSeq_of_le_paleyCliqueConst hc hle
  obtain ⟨ρ, hp, hd⟩ := h seq ν hs hr hv
  have : IsProbabilityMeasure ((ν : Measure (Fin 5 → ℝ)).map fun v => v 0) :=
    isProbabilityMeasure_marginal0 ν
  have he := hp _ ht
  rw [map_neg, neg_nonneg] at he
  exact hx (limit_cliqueFaceLaw_fourthMoment_of_weak_tendsto seq hv hc hr)
    (limit_exchangeableFaces_of_weak_tendsto seq hv) (le_trans hd he)

set_option maxRecDepth 4096 in
theorem cliqueBound_c65785_of_dominance
    (h : LimitDominance WeightedInverse.weighted weightedB (65785 / 100000)) :
    paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) :=
  bound (σ := cubicLaw) (p := WeightedInverse.weighted) (by norm_num) h
    weighted_sandwich_posOp_unconditional
    (fun law faces => weighted_exchangeable_contradiction law faces)

set_option maxRecDepth 4096 in
theorem cliqueBound_c63299_of_dominance
    (h : LimitDominance semiweight semiweightB (63299 / 100000)) :
    paleyCliqueConst < ((63299 / 100000 : ℝ) : EReal) :=
  bound (σ := semicircle) (p := semiweight) (by norm_num) h
    semiweight_sandwich_posOp_unconditional
    (fun law faces => semiweight_exchangeable_contradiction law faces)

end Comparison

end Paley.FreeProb.Rows9And11TreeMomentComparisonBridge
