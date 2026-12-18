/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Rows9And11PhysicalVariance
public import Paley.FreeProb.Rows9And11PhysicalComparison
public import Paley.FreeProb.Row9BocaFreeProductRepair
public import Paley.Tree.PhysicalResolventComparison
import Paley.FreeProb.QuartetUnconditionalMellin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Rows 9 and 11: the unmarked variance regression and the source subspace transfer

code review 34 found two obstacles for the physical comparison route of Rows 9 and 11.
: the unmarked word `W = X² - 1/4` has `L(W) = B_0` on every physical space and
`τ_D(Wᵀ W) → 3/64` on the chart, so trace Jensen and the moment bounds force `‖B_0‖ ≥ √3/8`;
the `ℝ⁴` witness `variancePhysical b` has `B_0 = 0` and fails both moment interfaces.
: `subalg_conditional_resolvent_le` controls `E(R)`, not `R`; on `physExpectation` the
operator `R = I + t σ_z` has `E(R) = I` but `R ≰ I`. This module proves both findings, adds the
unmarked test to the regressions, builds a witness that passes all four tests, and proves the
source-subspace transfer that proposed.

* Section 1, the chart. `chartWordMat_unmarkedWord`: the chart image of `W` is `X² - 1/4` for
 every `β₀, β₁`. `exists_abs_normTrace_centered_sq_sub_le`:
 `|τ_D((X² - 1/4)²) - 3/64| ≤ C/√q` for `q ≡ 1 (mod 4)`, `q ≥ 13`, from
 `exists_abs_normTrace_opB0_sq_sub_le` and the `O(1/q)` comparison of
 `QuartetUnconditionalMellin`.
* Section 2, roots. `tau_gram_pow_le_tau_gram_pow` (trace Jensen for `YᵀY`) and
 `sqrt_le_of_gram_moments`: if `τ(Y_kᵀ Y_k) → v` and
 `τ((Y_kᵀ Y_k)^{2k}) ≤ R^{4k} + C^{2k}/√p_k` at `k = ⌊K log log p_k⌋` for every `K > 0`, then
 `√v ≤ R`, through `Frame.root_limsup_le`.
* Section 3, the regression . `tendsto_tau_unmarked_gram`: `τ_D(Wᵀ W) → 3/64` along every
 strictly increasing prime clique sequence. `bocaY_unmarkedWord`: the Boca image of `W` is its
 chart image, since `W` lies in the second factor. Hence `‖L(W)‖ ≥ √3/8` for every comparison
 map satisfying the Boca frame moment bounds at a fixed stage
 (`sqrt_three_div_eight_le_norm_unmarked_of_boca_moments`, any `β₀, β₁`) or the chart word
 moment bounds (`sqrt_three_div_eight_le_norm_unmarked_of_chart_moments`, any `β₀, β₁`). With
 `physical_L_unmarkedWord` (`L(W) = B_0`):
 `sqrt_three_div_eight_le_norm_B0_of_row9_boca_comparison` (every stage, then the limit through
 `PhysicalStageComparison.norm_tendsto`) and
 `sqrt_three_div_eight_le_norm_B0_of_row11_chart_comparison` (every `β₀`). The rejections
 `not_row9_boca_comparison_variancePhysical` and
 `not_row11_chart_comparison_variancePhysical` follow from `B_0 = 0`. The same root argument,
 with `τ_D(Y_pᵀ Y_p) = 1 + b² τ_D(B_0²) → 1 + 3b²/64` (`tendsto_tau_marked_gram`), shows that the
 marked test in norm form, `‖1 - b B_1‖ ≥ √(1 + 3b²/64)`, is necessary for Row 9
 (`sqrt_one_add_le_norm_marked_of_row9_boca_comparison`) and for Row 11 at `β₀ = 0`
 (`sqrt_one_add_le_norm_marked_of_row11_chart_comparison`), which closes the step that
 `Rows9And11PhysicalVarianceFix` left unformalized.
* Section 4, a witness. `fullVariancePhysical b` on `ℝ⁴ ⊗ ℝ² = ℝ⁸`: `X = diag(±u, ±w) ⊗ 1` with
 `u² = 1/4 + √3/8`, `w² = 1/4 - √3/8`, each eigenvalue of weight `1/4`, `B_0 = X² - 1/4`,
 `B_1 = (√3/8)(1 ⊗ σ_z)`, the uniform unit vector and the vertex algebra acting by evaluation
 at `0`. Exact values: `⟪ξ, X ξ⟫ = 0`, `⟪ξ, X² ξ⟫ = 1/4`, `‖B_0‖ = √3/8`,
 `⟪ξ, B_i ξ⟫ = 0`, `‖B_i ξ‖² = 3/64` and `‖X‖ ≤ 1`.
* Section 5, the regressions. `hasUnmarkedVariance S` is `√3/8 ≤ ‖B_0‖`.
 `physicalFullVariance_regressions`: on a space passing both variance tests, the null word
 vanishes, `‖x_marked‖ ≥ √(1 + 3b²/64)`, `‖L(W)‖ ≥ √3/8`, and `L(B_{β₁}) = (1 - b) L(B_{β₀}) +
 b B_1` (`β`-linearity, `physical_L_markedLetter₁`, true on every physical space).
 `fullVariancePhysical_regressions` checks all four on the witness. `Row9FullVarianceHypothesis`
 and `Row11FullVarianceHypothesis` add the unmarked test; they are equivalent to the variance hypotheses (`row9FullVarianceHypothesis_iff`, `row11FullVarianceHypothesis_iff`),
 because the unmarked test follows from the moment bounds, and they give the `0.65785` and
 `0.63299` bounds.
* Section 6, the transfer . For `C : SubalgDetExpectation (vectorState ξ) 𝒜`, `A_det ξ`
 (`fixedOrbit`) is the set of `a ξ` with `a` fixed and with a fixed adjoint in `𝒜`, and
 `S_det` (`fixedCyclicSubspace`) is the closure of its span. Bimodularity (`C.left`,
 `C.right`) and vacuum preservation (`C.trace`) give `⟪a ξ, R b ξ⟫ = ⟪a ξ, E(R) b ξ⟫`
 (`inner_fixedOrbit_eq`), which extends by continuity to `⟪u, R v⟫ = ⟪u, E(R) v⟫` for all
 `u, v ∈ S_det` (`inner_eq_of_mem_fixedCyclicSubspace`). So `E(R) ≤ T` gives `⟪v, R v⟫ ≤
 ⟪v, T v⟫` on `S_det` (`sourceSubspace_quadForm_le_of_conditional_resolvent`), and the physical
 `R` passes the inner test when every source-row vector lies in `S_det`
 (`innerTest_physical_of_subalg_conditional_resolvent`).
* Section 7, the counterexample and non-vacuity. `tilt_counterexample`: for `0 < t < 1`,
 `R_t = I + t σ_z` is positive and invertible, `E(R_t) = I`, the premises of
 `subalg_conditional_resolvent_le` hold with `A = T = I` and zero correction and energy, and
 `⟪e₀, R_t e₀⟫ = 1 + t > 1`. `mem_fixedCyclicSubspace_physExpectation_iff`: for
 `physExpectation`, `S_det` is exactly the `+1` eigenspace of `1 ⊗ σ_x`, the vectors
 `(a, a, b, b)`; it contains `ξ` and `(σ_x ⊗ 1) ξ` and misses `e₀`.
 `physExpectation_sourceSubspace_transfer`: on `S_det`, `⟪v, R_t v⟫ = ⟪v, v⟫`, although
 `R_t ≰ I` on `ℝ⁴`.

## What is not proved

The certificates, as before: no physical space is shown to carry a `Row9Certificate` or a
`Row11Certificate`, or to satisfy the moment bounds of either row. `fullVariancePhysical` passes
four necessary tests, which check moments up to order four of `X` at `ξ`; it does not carry the
genuine edge distribution or a genuine vertex representation, and its higher moments are not
compared with the chart. The marked test `hasMarkedVariance` is a sufficient condition at a
chosen vector and still enters the row hypotheses as an assumption; only its operator-norm
consequence is proved necessary, and for Row 11 only at `β₀ = 0`. For the transfer is
proved for vectors in `S_det`, but no theorem places the source rows of a certificate in
`S_det`, and the certificate field `inner` concerns `Ainv`, which is not yet tied to an element
`R` of a represented algebra with a `SubalgDetExpectation`. `physExpectation` remains a toy
model of the reduced algebra.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.FreeProb.Rows9And11UnmarkedRegressionAndSubspace

open MeasureTheory Filter Topology TopologicalSpace Set
open Paley.FreeProb Paley.Tree Paley.FreeProb.Rows9And11PhysicalComparisonFix
open Paley.FreeProb.Rows9And11PhysicalVarianceFix
open Paley.FreeProb.FiveFaceCliqueBridge
open Paley.FreeProb.CliqueFrameArithmeticBridge Paley.FreeProb.Row9DilatedFaceBridge
open Paley.FreeProb.Row9DilatedComplete Paley.FreeProb.Row9BocaFreeProductRepair
open scoped Matrix RealInnerProductSpace

/-! ## Section 1: the unmarked word on the chart -/

section ChartUnmarked

/-- The unmarked regression word `W = X² - 1/4` of . -/
def unmarkedWord : ChartWord := edgeLetter * edgeLetter - (1 / 4 : ℝ) • 1

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The chart image of `W` is `X² - 1/4`, for every `β₀, β₁`. -/
theorem chartWordMat_unmarkedWord (β₀ β₁ : ℝ) :
    chartWordMat K β₀ β₁ unmarkedWord = Spectral.localX K ^ 2 - (1 / 4 : ℝ) • 1 := by
  simp [unmarkedWord, sq]

/-- `|τ_D((X² - 1/4)²) - 3/64| ≤ C / √q` for every field with `q ≡ 1 (mod 4)`, `q ≥ 13`. -/
theorem exists_abs_normTrace_centered_sq_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      Fintype.card K % 4 = 1 → 13 ≤ Fintype.card K →
      |normTrace ((Spectral.localX K ^ 2 - (1 / 4 : ℝ) • 1) ^ 2) - 3 / 64| ≤
        C / Real.sqrt (Fintype.card K) := by
  obtain ⟨C, hC, hCb⟩ := exists_abs_normTrace_opB0_sq_sub_le
  refine ⟨C + 10, by positivity, fun K _ _ _ hq hq13 => ?_⟩
  have h1 := hCb K hq hq13
  have h2 := QuartetUnconditionalMellin.abs_trace_centered_sq_sq_sub_trace_opB0_sq_le hq
  have hq0 : (13 : ℝ) ≤ Fintype.card K := by exact_mod_cast hq13
  set q : ℝ := (Fintype.card K : ℝ)
  have hs : Real.sqrt q ≤ q := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hspos : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by linarith)
  have h3 : 153 / (16 * q) ≤ 10 / Real.sqrt q := by
    rw [div_le_div_iff₀ (by positivity) hspos]
    nlinarith
  have hB : normTrace ((Spectral.localX K ^ 2 - (1 / 4 : ℝ) • 1) ^ 2) - 3 / 64 =
      (((Spectral.localX K ^ 2 - (1 / 4 : ℝ) • 1) ^ 2).trace / (Spectral.localSet K).card -
        (Quartet.opB0 K ^ 2).trace / (Spectral.localSet K).card) +
      (normTrace (Quartet.opB0 K ^ 2) - 3 / 64) := by
    unfold normTrace
    rw [Fintype.card_coe]
    ring
  rw [hB, add_div]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- The gram matrix of the chart image of `W` is `(X² - 1/4)²`. -/
theorem chartWordMat_unmarked_gram (hq : Fintype.card K % 4 = 1) (β₀ β₁ : ℝ) :
    (chartWordMat K β₀ β₁ unmarkedWord)ᵀ * chartWordMat K β₀ β₁ unmarkedWord =
      (Spectral.localX K ^ 2 - (1 / 4 : ℝ) • 1) ^ 2 := by
  rw [chartWordMat_unmarkedWord, sq (Spectral.localX K ^ 2 - (1 / 4 : ℝ) • 1)]
  congr 1
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, sq,
    Matrix.transpose_mul, (Spectral.localX_isSymm hq).eq]

end ChartUnmarked

/-! ## Section 2: taking roots of the gram moments -/

section Roots

theorem posSemidef_gram {n : ℕ} (Y : Frame.Mat n) : (Yᵀ * Y).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self Y

/-- Trace Jensen for a gram matrix: `τ(YᵀY)^m ≤ τ((YᵀY)^m)`. -/
theorem tau_gram_pow_le_tau_gram_pow {n : ℕ} (hn : 0 < n) (Y : Frame.Mat n) (m : ℕ) :
    Frame.τ (Yᵀ * Y) ^ m ≤ Frame.τ ((Yᵀ * Y) ^ m) := by
  have h1 : frameTrace n 1 = 1 := by
    rw [frameTrace_apply]
    unfold Frame.τ
    rw [Matrix.trace_one, Fintype.card_fin]
    exact div_self (by exact_mod_cast hn.ne')
  have hpos : ∀ A : Frame.Mat n, A.PosSemidef → 0 ≤ frameTrace n A := fun A hA => by
    rw [frameTrace_apply]
    exact div_nonneg hA.trace_nonneg (Nat.cast_nonneg _)
  have hj := Frame.state_jensen (frameTrace n) h1 hpos (posSemidef_gram Y) m
  rwa [frameTrace_apply, frameTrace_apply] at hj

theorem tau_gram_nonneg {n : ℕ} (Y : Frame.Mat n) : 0 ≤ Frame.τ (Yᵀ * Y) :=
  div_nonneg (posSemidef_gram Y).trace_nonneg (Nat.cast_nonneg _)

theorem one_le_log_of_three_le {p : ℕ} (hp : 3 ≤ p) : 1 ≤ Real.log p := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_three
  have : (3 : ℝ) ≤ p := by exact_mod_cast hp
  linarith

/-- Taking `4k`-th roots of the gram moments at `k = ⌊K log log p⌋`: if `τ(Y_kᵀ Y_k) → v`
and `τ((Y_kᵀ Y_k)^{2k}) ≤ R^{4k} + C^{2k}/√p_k` for every `K > 0`, then `√v ≤ R`. -/
theorem sqrt_le_of_gram_moments (seq : PrimeCliqueSeq) (hmono : StrictMono seq.p)
    {d : ℕ → ℕ} (Y : ∀ k, Frame.Mat (d k)) (hd : ∀ᶠ k in atTop, 0 < d k) {v R : ℝ}
    (hR : 0 ≤ R) (hv : Tendsto (fun k => Frame.τ ((Y k)ᵀ * Y k)) atTop (𝓝 v))
    (hmom : ∃ C_B : ℝ, ∀ K : ℝ, 0 < K → ∀ᶠ k in atTop,
      Frame.τ (((Y k)ᵀ * Y k) ^ (2 * Frame.momentOrder K (seq.p k))) ≤
        R ^ (4 * Frame.momentOrder K (seq.p k)) +
          C_B ^ (2 * Frame.momentOrder K (seq.p k)) / Real.sqrt (seq.p k)) :
    Real.sqrt v ≤ R := by
  obtain ⟨C_B, hC⟩ := hmom
  let a : ℕ → ℝ := fun k => Frame.τ ((Y k)ᵀ * Y k)
  let r : ℕ → ℝ := fun p => Real.sqrt (a (chartIndex seq p))
  have hl : Filter.map seq.p atTop ≤ atTop := hmono.tendsto_atTop
  have hr : ∀ k, r (seq.p k) = Real.sqrt (a k) := fun k => by
    simp only [r, chartIndex_p seq hmono k]
  have hlim : Tendsto (fun p => |r p|) (Filter.map seq.p atTop) (𝓝 (Real.sqrt v)) := by
    rw [tendsto_map'_iff]
    have : (fun p => |r p|) ∘ seq.p = fun k => Real.sqrt (a k) := by
      funext k
      simp only [Function.comp_apply, hr, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [this]
    exact hv.sqrt
  have hbound := Frame.root_limsup_le (C_F := 1) (C_B := C_B) (r := r) hl hR (fun K hK => by
    rw [Filter.eventually_map]
    filter_upwards [hC K hK, hd, hmono.tendsto_atTop.eventually_ge_atTop 3] with k hk hdk hp3
    dsimp only
    set n := Frame.momentOrder K (seq.p k)
    have he : |r (seq.p k)| ^ (4 * n) = a k ^ (2 * n) := by
      rw [hr, abs_of_nonneg (Real.sqrt_nonneg _), show 4 * n = 2 * (2 * n) by ring, pow_mul,
        Real.sq_sqrt (tau_gram_nonneg (Y k))]
    have hj := tau_gram_pow_le_tau_gram_pow hdk (Y k) (2 * n)
    have hlog := one_le_log_of_three_le hp3
    have hnn : 0 ≤ R ^ (4 * n) + C_B ^ (2 * n) / Real.sqrt (seq.p k) := by
      rw [pow_mul C_B]; positivity
    rw [he]
    nlinarith)
  rwa [hlim.limsup_eq] at hbound

end Roots

/-! ## Section 3: the unmarked variance regression for Rows 9 and 11 -/

section UnmarkedRows

variable (seq : PrimeCliqueSeq)

/-- The step-`k` gram trace of `W`, on the chart. -/
theorem tau_chartWordAt_gram_pow (β₀ β₁ : ℝ) (k : ℕ) (x : ChartWord) (m : ℕ) :
    Frame.τ (((chartWordAt seq β₀ β₁ k x)ᵀ * chartWordAt seq β₀ β₁ k x) ^ m) =
      (have : Fact (seq.p k).Prime := seq.prime k
       normTrace (((chartWordMat (ZMod (seq.p k)) β₀ β₁ x)ᵀ *
         chartWordMat (ZMod (seq.p k)) β₀ β₁ x) ^ m)) := by
  have : Fact (seq.p k).Prime := seq.prime k
  exact tau_toFrameMat_gram _ m

theorem tau_chartWordAt_unmarked_gram (β₀ β₁ : ℝ) (k : ℕ) :
    Frame.τ ((chartWordAt seq β₀ β₁ k unmarkedWord)ᵀ * chartWordAt seq β₀ β₁ k unmarkedWord) =
      (have : Fact (seq.p k).Prime := seq.prime k
       normTrace ((Spectral.localX (ZMod (seq.p k)) ^ 2 - (1 / 4 : ℝ) • 1) ^ 2)) := by
  have : Fact (seq.p k).Prime := seq.prime k
  change Frame.τ ((toFrameMat (ZMod (seq.p k))
      (chartWordMat (ZMod (seq.p k)) β₀ β₁ unmarkedWord))ᵀ *
    toFrameMat (ZMod (seq.p k)) (chartWordMat (ZMod (seq.p k)) β₀ β₁ unmarkedWord)) = _
  rw [← toFrameMat_transpose, ← map_mul, tau_toFrameMat,
    chartWordMat_unmarked_gram (card_zmod_mod_four seq k)]

/-- , arithmetic side: `τ_D(Wᵀ W) → 3/64` along every strictly increasing
prime clique sequence, for every `β₀, β₁`. -/
theorem tendsto_tau_unmarked_gram (hmono : StrictMono seq.p) (β₀ β₁ : ℝ) :
    Tendsto (fun k => Frame.τ ((chartWordAt seq β₀ β₁ k unmarkedWord)ᵀ *
      chartWordAt seq β₀ β₁ k unmarkedWord)) atTop (𝓝 (3 / 64)) := by
  obtain ⟨C, -, hC⟩ := exists_abs_normTrace_centered_sq_sub_le
  have hsqrt : Tendsto (fun k => Real.sqrt (seq.p k : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hmono.tendsto_atTop)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero' (g := fun k => C / Real.sqrt (seq.p k : ℝ))
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_nhds (x := C)).div_atTop hsqrt)
  filter_upwards [hmono.tendsto_atTop.eventually_ge_atTop 13] with k hk
  have : Fact (seq.p k).Prime := seq.prime k
  rw [tau_chartWordAt_unmarked_gram, Real.norm_eq_abs]
  simpa [ZMod.card] using hC (ZMod (seq.p k)) (card_zmod_mod_four seq k)
    (by simpa [ZMod.card] using hk)

theorem eventually_chartDim_pos (hmono : StrictMono seq.p) :
    ∀ᶠ k in atTop, 0 < chartDim seq k := by
  filter_upwards [hmono.tendsto_atTop.eventually_ge_atTop 13] with k hk
  have : Fact (seq.p k).Prime := seq.prime k
  have h4 := Spectral.four_mul_card_localSet (card_zmod_mod_four seq k)
  rw [ZMod.card] at h4
  change 0 < Fintype.card (Spectral.localSet (ZMod (seq.p k)))
  rw [Fintype.card_coe]
  omega

theorem sqrt_three_sixtyfour : Real.sqrt (3 / 64) = Real.sqrt 3 / 8 := by
  rw [Real.sqrt_div (by norm_num), show (64 : ℝ) = 8 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- The Boca image of `W` at a fixed alphabet is its chart image: `W` lies in the second
factor, where the Boca map is the representation `π₂`. -/
theorem bocaY_unmarkedWord (A : AlphabetStage) (M : PointedModel) (β₀ β₁ : ℝ) (k : ℕ) :
    bocaY seq A M β₀ β₁ k unmarkedWord = chartWordAt seq β₀ β₁ k unmarkedWord := by
  have : Fact (seq.p k).Prime := seq.prime k
  rw [bocaY_apply]
  have hW : bocaWord (card_zmod_mod_four seq k) A M β₀ β₁ unmarkedWord =
      (bocaDil (card_zmod_mod_four seq k) A M β₀ β₁).r
        (FreeAlgebra.ι ℝ 0 * FreeAlgebra.ι ℝ 0 - (1 / 4 : ℝ) • 1) := by
    simp [unmarkedWord, edgeLetter]
  rw [hW, bocaMap_factorTwo]
  change _ = toFrameMat (ZMod (seq.p k)) (chartWordMat (ZMod (seq.p k)) β₀ β₁ unmarkedWord)
  rw [chartWordMat_unmarkedWord, ← coords_chartOp]
  congr 1
  simp [chartGens, sq]

/-- , Row 11 form: chart word moment bounds against any comparison
representation `L` force `‖L(W)‖ ≥ √3/8`, for every `β₀, β₁`. -/
theorem sqrt_three_div_eight_le_norm_unmarked_of_chart_moments (hmono : StrictMono seq.p)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L : ChartWord →ₐ[ℝ] (H →L[ℝ] H)} {β₀ β₁ : ℝ}
    (h : CliqueFrameSecondMoment.ChartWordMomentBounds seq L β₀ β₁) :
    Real.sqrt 3 / 8 ≤ ‖L unmarkedWord‖ := by
  rw [← sqrt_three_sixtyfour]
  refine sqrt_le_of_gram_moments seq hmono (fun k => chartWordAt seq β₀ β₁ k unmarkedWord)
    (eventually_chartDim_pos seq hmono) (norm_nonneg _)
    (tendsto_tau_unmarked_gram seq hmono β₀ β₁) ?_
  obtain ⟨C, hC⟩ := h.trace unmarkedWord
  exact ⟨C, fun K hK => (hC K hK).mono fun k hk => by
    rw [tau_chartWordAt_gram_pow]; exact hk⟩

/-- , Row 9 form at a fixed alphabet stage: the Boca frame moment bounds
against any comparison map `L` force `‖L(W)‖ ≥ √3/8`. -/
theorem sqrt_three_div_eight_le_norm_unmarked_of_boca_moments (hmono : StrictMono seq.p)
    (A : AlphabetStage) (M : PointedModel) (β₀ β₁ : ℝ)
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {L : ChartWord →ₗ[ℝ] (G →L[ℝ] G)} (h : BocaFrameMomentBounds seq A M β₀ β₁ L) :
    Real.sqrt 3 / 8 ≤ ‖L unmarkedWord‖ := by
  rw [← sqrt_three_sixtyfour]
  refine sqrt_le_of_gram_moments seq hmono (fun k => bocaY seq A M β₀ β₁ k unmarkedWord)
    (eventually_chartDim_pos seq hmono) (norm_nonneg _) ?_ (h.trace unmarkedWord)
  simp only [bocaY_unmarkedWord]
  exact tendsto_tau_unmarked_gram seq hmono β₀ β₁

/-- On every physical space the defining relation gives `L(W) = B_0`. -/
theorem physical_L_unmarkedWord (S : PhysicalSpace) : S.L unmarkedWord = S.B₀ := by
  change compWord S.Z S.X S.B₀ S.B unmarkedWord = S.B₀
  simp only [unmarkedWord, map_sub, map_mul, map_smul, map_one, compWord_edgeLetter, S.limit]
  abel

/-- , Row 9: on every physical space with stage comparisons satisfying the
Boca moment bounds at every fixed alphabet stage, `‖B_0‖ ≥ √3/8`. The bound holds at each stage
and passes to the limit through `PhysicalStageComparison.norm_tendsto`. -/
theorem sqrt_three_div_eight_le_norm_B0_of_row9_boca_comparison (hmono : StrictMono seq.p)
    (M : PointedModel) (S : PhysicalSpace) (T : PhysicalStageComparison S)
    (hb : ∀ n, BocaFrameMomentBounds seq (stageAlphabet n) M 0 S.b (T.L n)) :
    Real.sqrt 3 / 8 ≤ ‖S.B₀‖ := by
  rw [← physical_L_unmarkedWord S]
  exact ge_of_tendsto (T.norm_tendsto unmarkedWord) (Eventually.of_forall fun n =>
    sqrt_three_div_eight_le_norm_unmarked_of_boca_moments seq hmono _ M 0 S.b (hb n))

/-- , Row 11: on every physical space satisfying the chart word moment bounds,
`‖B_0‖ ≥ √3/8`, for every `β₀`. -/
theorem sqrt_three_div_eight_le_norm_B0_of_row11_chart_comparison (hmono : StrictMono seq.p)
    (β₀ : ℝ) (S : PhysicalSpace)
    (hb : CliqueFrameSecondMoment.ChartWordMomentBounds seq S.L β₀ S.b) :
    Real.sqrt 3 / 8 ≤ ‖S.B₀‖ := by
  rw [← physical_L_unmarkedWord S]
  exact sqrt_three_div_eight_le_norm_unmarked_of_chart_moments seq hmono hb

theorem sqrt_three_div_eight_pos : 0 < Real.sqrt 3 / 8 := by positivity

/-- `variancePhysical b` (with `B_0 = 0`) fails the Row 9 Boca moment interface, for every
clique sequence, pointed model and stage comparison. -/
theorem not_row9_boca_comparison_variancePhysical (b : ℝ) (hmono : StrictMono seq.p)
    (M : PointedModel) (T : PhysicalStageComparison (variancePhysical b)) :
    ¬ ∀ n, BocaFrameMomentBounds seq (stageAlphabet n) M 0 (variancePhysical b).b (T.L n) := by
  intro hb
  have h := sqrt_three_div_eight_le_norm_B0_of_row9_boca_comparison seq hmono M _ T hb
  have h0 : (variancePhysical b).B₀ = 0 := rfl
  rw [h0, norm_zero] at h
  exact absurd h (not_le.mpr sqrt_three_div_eight_pos)

/-- `variancePhysical b` fails the Row 11 chart moment interface, for every `β₀`. -/
theorem not_row11_chart_comparison_variancePhysical (b β₀ : ℝ) (hmono : StrictMono seq.p) :
    ¬ CliqueFrameSecondMoment.ChartWordMomentBounds seq (variancePhysical b).L β₀
      (variancePhysical b).b := by
  intro hb
  have h := sqrt_three_div_eight_le_norm_B0_of_row11_chart_comparison seq hmono β₀ _ hb
  have h0 : (variancePhysical b).B₀ = 0 := rfl
  rw [h0, norm_zero] at h
  exact absurd h (not_le.mpr sqrt_three_div_eight_pos)

/-- The Boca image of the marked-letter word is its chart image. -/
theorem bocaY_markedObstructionWord (A : AlphabetStage) (M : PointedModel) (β₀ β₁ b : ℝ)
    (k : ℕ) :
    bocaY seq A M β₀ β₁ k (markedObstructionWord b) =
      chartWordAt seq β₀ β₁ k (markedObstructionWord b) := by
  have : Fact (seq.p k).Prime := seq.prime k
  change (bocaMap (card_zmod_mod_four seq k) A M β₀ β₁).matrix
      (bocaWord (card_zmod_mod_four seq k) A M β₀ β₁ (markedObstructionWord b)) =
    toFrameMat (ZMod (seq.p k)) (chartWordMat (ZMod (seq.p k)) β₀ β₁ (markedObstructionWord b))
  rw [bocaMatrix_markedObstructionWord, chartWordMat_markedObstructionWord]

/-- `τ_D(Y_pᵀ Y_p) → 1 + 3 b²/64` for the marked word at `β₀ = 0`, `β₁ = b`. -/
theorem tendsto_tau_marked_gram (hmono : StrictMono seq.p) (b : ℝ) :
    Tendsto (fun k => Frame.τ ((chartWordAt seq 0 b k (markedObstructionWord b))ᵀ *
      chartWordAt seq 0 b k (markedObstructionWord b))) atTop (𝓝 (1 + b ^ 2 * (3 / 64))) := by
  have hB := tendsto_normTrace_opB0_sq
    (p := fun k => ⟨seq.p k, (seq.prime k).out, seq.mod_four k⟩) hmono.tendsto_atTop
  refine ((hB.const_mul (b ^ 2)).const_add 1).congr' ?_
  filter_upwards [eventually_chartDim_pos seq hmono] with k hk
  have : Fact (seq.p k).Prime := seq.prime k
  change _ = Frame.τ ((toFrameMat (ZMod (seq.p k))
      (chartWordMat (ZMod (seq.p k)) 0 b (markedObstructionWord b)))ᵀ *
    toFrameMat (ZMod (seq.p k)) (chartWordMat (ZMod (seq.p k)) 0 b (markedObstructionWord b)))
  rw [← toFrameMat_transpose, ← map_mul, tau_toFrameMat,
    tau_markedObstruction_sq_eq (card_zmod_mod_four seq k) hk b]

theorem sqrt_marked_limit (b : ℝ) :
    Real.sqrt (1 + b ^ 2 * (3 / 64)) = Real.sqrt (1 + 3 * b ^ 2 / 64) := by
  congr 1
  ring

/-- The marked test in norm form is necessary for the Row 9 Boca moment bounds at a fixed
stage: `‖L(x_marked)‖ ≥ √(1 + 3 b²/64)` (at `β₀ = 0`, `β₁ = b`). -/
theorem sqrt_one_add_le_norm_marked_of_boca_moments (hmono : StrictMono seq.p)
    (A : AlphabetStage) (M : PointedModel) (b : ℝ)
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {L : ChartWord →ₗ[ℝ] (G →L[ℝ] G)} (h : BocaFrameMomentBounds seq A M 0 b L) :
    Real.sqrt (1 + 3 * b ^ 2 / 64) ≤ ‖L (markedObstructionWord b)‖ := by
  rw [← sqrt_marked_limit]
  refine sqrt_le_of_gram_moments seq hmono
    (fun k => bocaY seq A M 0 b k (markedObstructionWord b))
    (eventually_chartDim_pos seq hmono) (norm_nonneg _) ?_ (h.trace _)
  simp only [bocaY_markedObstructionWord]
  exact tendsto_tau_marked_gram seq hmono b

/-- The same for the chart word moment bounds at `β₀ = 0`. -/
theorem sqrt_one_add_le_norm_marked_of_chart_moments (hmono : StrictMono seq.p)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L : ChartWord →ₐ[ℝ] (H →L[ℝ] H)} {b : ℝ}
    (h : CliqueFrameSecondMoment.ChartWordMomentBounds seq L 0 b) :
    Real.sqrt (1 + 3 * b ^ 2 / 64) ≤ ‖L (markedObstructionWord b)‖ := by
  rw [← sqrt_marked_limit]
  refine sqrt_le_of_gram_moments seq hmono
    (fun k => chartWordAt seq 0 b k (markedObstructionWord b))
    (eventually_chartDim_pos seq hmono) (norm_nonneg _) (tendsto_tau_marked_gram seq hmono b) ?_
  obtain ⟨C, hC⟩ := h.trace (markedObstructionWord b)
  exact ⟨C, fun K hK => (hC K hK).mono fun k hk => by
    rw [tau_chartWordAt_gram_pow]; exact hk⟩

/-- Row 9: on every physical space with stage comparisons satisfying the Boca moment bounds,
`‖1 - b B_1‖ ≥ √(1 + 3 b²/64)`. -/
theorem sqrt_one_add_le_norm_marked_of_row9_boca_comparison (hmono : StrictMono seq.p)
    (M : PointedModel) (S : PhysicalSpace) (T : PhysicalStageComparison S)
    (hb : ∀ n, BocaFrameMomentBounds seq (stageAlphabet n) M 0 S.b (T.L n)) :
    Real.sqrt (1 + 3 * S.b ^ 2 / 64) ≤ ‖S.L (markedObstructionWord S.b)‖ :=
  ge_of_tendsto (T.norm_tendsto _) (Eventually.of_forall fun n =>
    sqrt_one_add_le_norm_marked_of_boca_moments seq hmono _ M S.b (hb n))

/-- Row 11 at `β₀ = 0`: the same bound from the chart word moment bounds. -/
theorem sqrt_one_add_le_norm_marked_of_row11_chart_comparison (hmono : StrictMono seq.p)
    (S : PhysicalSpace) (hb : CliqueFrameSecondMoment.ChartWordMomentBounds seq S.L 0 S.b) :
    Real.sqrt (1 + 3 * S.b ^ 2 / 64) ≤ ‖S.L (markedObstructionWord S.b)‖ :=
  sqrt_one_add_le_norm_marked_of_chart_moments seq hmono hb

end UnmarkedRows

/-! ## Section 4: a physical space passing the marked and unmarked variance tests -/

section FullVariance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A symmetric `T` with `T² = c² I` scales every vector by `c`. -/
theorem norm_apply_eq_of_mul_self {T : H →L[ℝ] H} (hT : SymOp T) {c : ℝ} (hc : 0 ≤ c)
    (hsq : T * T = c ^ 2 • 1) (x : H) : ‖T x‖ = c * ‖x‖ := by
  have h : ‖T x‖ ^ 2 = (c * ‖x‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hT, ← mul_apply_eq_comp, hsq, smul_apply,
      one_apply_eq_self, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp h

/-- A symmetric `T` with `T² = c² I` on a space with a unit vector has `‖T‖ = c`. -/
theorem opNorm_eq_of_mul_self {T : H →L[ℝ] H} (hT : SymOp T) {c : ℝ} (hc : 0 ≤ c)
    (hsq : T * T = c ^ 2 • 1) {ξ : H} (hξ : ‖ξ‖ = 1) : ‖T‖ = c := by
  refine le_antisymm (T.opNorm_le_bound hc fun x => (norm_apply_eq_of_mul_self hT hc hsq x).le)
    ?_
  calc c = ‖T ξ‖ := by rw [norm_apply_eq_of_mul_self hT hc hsq, hξ, mul_one]
    _ ≤ ‖T‖ * ‖ξ‖ := T.le_opNorm ξ
    _ = ‖T‖ := by rw [hξ, mul_one]

/-- The coordinate space `ℝ⁴ ⊗ ℝ² = ℝ⁸`, in the coordinates `2 i + j`. -/
abbrev Q8 : Type := EuclideanSpace ℝ (Fin 8)

/-- The deviation `c = √3/8`. -/
def varC : ℝ := Real.sqrt 3 / 8

theorem varC_sq : varC ^ 2 = 3 / 64 := by
  rw [varC, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem varC_pos : 0 < varC := by
  unfold varC
  positivity

theorem varC_lt : varC < 1 / 4 := by
  have : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  unfold varC
  linarith

/-- The larger eigenvalue magnitude `u = √(1/4 + √3/8) ≈ 0.683`. -/
def uVal : ℝ := Real.sqrt (1 / 4 + varC)

/-- The smaller eigenvalue magnitude `w = √(1/4 - √3/8) ≈ 0.179`. -/
def wVal : ℝ := Real.sqrt (1 / 4 - varC)

theorem uVal_sq : uVal ^ 2 = 1 / 4 + varC := Real.sq_sqrt (by linarith [varC_pos])

theorem wVal_sq : wVal ^ 2 = 1 / 4 - varC := Real.sq_sqrt (by linarith [varC_lt])

/-- The eigenvalues `±u, ±w` of `X ⊗ 1`, each with weight `1/4`. -/
def xVals : Fin 8 → ℝ := ![uVal, uVal, -uVal, -uVal, wVal, wVal, -wVal, -wVal]

/-- The signs of `X² - 1/4`: `+` on the `±u` block, `-` on the `±w` block. -/
def tVals : Fin 8 → ℝ := ![1, 1, 1, 1, -1, -1, -1, -1]

/-- The diagonal of `1 ⊗ σ_z`. -/
def sVals : Fin 8 → ℝ := ![1, -1, 1, -1, 1, -1, 1, -1]

theorem xVals_mul_self : xVals * xVals = fun i => 1 / 4 + varC * tVals i := by
  funext i
  fin_cases i <;> simp [xVals, tVals, ← sq, uVal_sq, wVal_sq] <;> ring

theorem tVals_mul_self : tVals * tVals = 1 := by
  funext i
  fin_cases i <;> simp [tVals]

theorem sVals_mul_self : sVals * sVals = 1 := by
  funext i
  fin_cases i <;> simp [sVals]

/-- The diagonal operator with diagonal `d`. -/
def diagOp (d : Fin 8 → ℝ) : Q8 →L[ℝ] Q8 := Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d)

theorem diagOp_mul (d e : Fin 8 → ℝ) : diagOp d * diagOp e = diagOp (d * e) := by
  rw [diagOp, diagOp, ← map_mul, Matrix.diagonal_mul_diagonal]
  rfl

theorem diagOp_one : diagOp 1 = 1 := by
  rw [diagOp, show Matrix.diagonal (1 : Fin 8 → ℝ) = 1 from Matrix.diagonal_one, map_one]

theorem diagOp_symm (d : Fin 8 → ℝ) : SymOp (diagOp d) := by
  intro x y
  rw [real_inner_comm, diagOp, Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.diagonal_transpose,
    dotProduct_comm]

/-- The uniform unit vector `ξ = 8^{-1/2} (1, …, 1)`, the product of the uniform vectors. -/
def ξ₈ : Q8 := WithLp.toLp 2 fun _ => 1 / Real.sqrt 8

theorem inner_ξ₈_diagOp (d : Fin 8 → ℝ) : ⟪ξ₈, diagOp d ξ₈⟫ = (∑ i, d i) / 8 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 8 by norm_num)
  rw [diagOp, Matrix.inner_toEuclideanCLM]
  simp only [ξ₈, Matrix.mulVec_diagonal, dotProduct, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp
  rw [h]
  ring

theorem norm_ξ₈ : ‖ξ₈‖ = 1 := by
  have h := inner_ξ₈_diagOp 1
  rw [diagOp_one, one_apply_eq_self, real_inner_self_eq_norm_sq] at h
  simp only [Pi.one_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  norm_num at h
  rcases h with h | h
  · exact h
  · linarith [norm_nonneg ξ₈]

/-- `X = diag(±u, ±w) ⊗ 1`. -/
def fullX : Q8 →L[ℝ] Q8 := diagOp xVals

/-- `B_0 = X² - 1/4 = (√3/8) diag(1, 1, -1, -1) ⊗ 1`. -/
def fullB₀ : Q8 →L[ℝ] Q8 := diagOp (varC • tVals)

/-- `B_1 = (√3/8) (1 ⊗ σ_z)`. -/
def fullB₁ : Q8 →L[ℝ] Q8 := diagOp (varC • sVals)

theorem fullX_mul_self : fullX * fullX = (1 / 4 : ℝ) • 1 + fullB₀ := by
  rw [fullX, diagOp_mul, xVals_mul_self, fullB₀, ← diagOp_one, diagOp, diagOp, diagOp,
    ← map_smul, ← map_add]
  congr 1
  ext i j
  by_cases h : i = j
  · subst h
    simp
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

theorem fullB₀_symm : SymOp fullB₀ := diagOp_symm _

theorem fullB₁_symm : SymOp fullB₁ := diagOp_symm _

theorem diagOp_smul_signs_mul_self {e : Fin 8 → ℝ} (he : e * e = 1) :
    diagOp (varC • e) * diagOp (varC • e) = varC ^ 2 • 1 := by
  rw [diagOp_mul, ← diagOp_one, diagOp, diagOp, ← map_smul]
  congr 1
  ext i j
  by_cases h : i = j
  · subst h
    have hi := congrFun he i
    simp only [Pi.mul_apply, Pi.one_apply] at hi
    rw [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.diagonal_apply_eq]
    simp only [Pi.mul_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
    linear_combination varC ^ 2 * hi
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

theorem fullB₀_mul_self : fullB₀ * fullB₀ = varC ^ 2 • 1 :=
  diagOp_smul_signs_mul_self tVals_mul_self

theorem fullB₁_mul_self : fullB₁ * fullB₁ = varC ^ 2 • 1 :=
  diagOp_smul_signs_mul_self sVals_mul_self

theorem inner_ξ₈_fullX : ⟪ξ₈, fullX ξ₈⟫ = 0 := by
  rw [fullX, inner_ξ₈_diagOp]
  simp [xVals, Fin.sum_univ_eight]

theorem inner_ξ₈_fullB₀ : ⟪ξ₈, fullB₀ ξ₈⟫ = 0 := by
  rw [fullB₀, inner_ξ₈_diagOp]
  simp [tVals, Fin.sum_univ_eight]

theorem inner_ξ₈_fullB₁ : ⟪ξ₈, fullB₁ ξ₈⟫ = 0 := by
  rw [fullB₁, inner_ξ₈_diagOp]
  simp [sVals, Fin.sum_univ_eight]

/-- `E[X²] = 1/4`. -/
theorem inner_ξ₈_fullX_sq : ⟪ξ₈, (fullX * fullX) ξ₈⟫ = 1 / 4 := by
  rw [fullX_mul_self, add_apply, inner_add_right, inner_ξ₈_fullB₀, smul_apply,
    one_apply_eq_self, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_ξ₈]
  norm_num

theorem norm_fullB₀_apply (x : Q8) : ‖fullB₀ x‖ = varC * ‖x‖ :=
  norm_apply_eq_of_mul_self fullB₀_symm varC_pos.le fullB₀_mul_self x

/-- `‖B_0‖ = √3/8` exactly. -/
theorem norm_fullB₀ : ‖fullB₀‖ = Real.sqrt 3 / 8 :=
  opNorm_eq_of_mul_self fullB₀_symm varC_pos.le fullB₀_mul_self norm_ξ₈

/-- `E[(X² - 1/4)²] = ‖B_0 ξ‖² = 3/64`. -/
theorem norm_sq_fullB₀_ξ₈ : ‖fullB₀ ξ₈‖ ^ 2 = 3 / 64 := by
  rw [norm_fullB₀_apply, norm_ξ₈, mul_one, varC_sq]

theorem norm_sq_fullB₁_ξ₈ : ‖fullB₁ ξ₈‖ ^ 2 = 3 / 64 := by
  rw [norm_apply_eq_of_mul_self fullB₁_symm varC_pos.le fullB₁_mul_self, norm_ξ₈, mul_one,
    varC_sq]

/-- `‖X x‖² ≤ (1/4 + √3/8) ‖x‖²`, so the spectrum of `X` lies in `[-0.684, 0.684] ⊆ [-2, 2]`. -/
theorem norm_sq_fullX_apply_le (x : Q8) : ‖fullX x‖ ^ 2 ≤ (1 / 4 + varC) * ‖x‖ ^ 2 := by
  have hcs := real_inner_le_norm x (fullB₀ x)
  rw [norm_fullB₀_apply] at hcs
  have hsym : ⟪fullX x, fullX x⟫ = ⟪x, (fullX * fullX) x⟫ := diagOp_symm xVals x (fullX x)
  rw [← real_inner_self_eq_norm_sq, hsym, fullX_mul_self, add_apply, inner_add_right,
    smul_apply, one_apply_eq_self, real_inner_smul_right, real_inner_self_eq_norm_sq]
  nlinarith

theorem norm_fullX_le_one : ‖fullX‖ ≤ 1 := by
  refine fullX.opNorm_le_bound zero_le_one fun x => ?_
  have h := norm_sq_fullX_apply_le x
  have hc := varC_lt
  rw [one_mul]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    (h.trans (by nlinarith [sq_nonneg ‖x‖]))

/-- The upgraded witness on `ℝ⁴ ⊗ ℝ²`: `X = diag(±√(1/4 + √3/8), ±√(1/4 - √3/8)) ⊗ 1`,
`B_0 = X² - 1/4`, `B_1 = (√3/8) (1 ⊗ σ_z)`, the uniform unit vector, and the vertex algebra
acting by evaluation at `0`. -/
def fullVariancePhysical (b : ℝ) : PhysicalSpace where
  G := Q8
  Z := vertexEval Q8
  Z_symm := vertexEval_symm Q8
  X := fullX
  B₀ := fullB₀
  B₁ := fullB₁
  b := b
  limit := fullX_mul_self
  ξ := ξ₈
  norm_ξ := norm_ξ₈
  centered := inner_ξ₈_fullB₁

end FullVariance

/-! ## Section 5: the four regressions and the rows with both variance tests -/

section FullRegressions

/-- The unmarked variance test of , in operator-norm form. Unlike
`hasMarkedVariance`, it is necessary for both row interfaces
(`sqrt_three_div_eight_le_norm_B0_of_row9_boca_comparison`,
`sqrt_three_div_eight_le_norm_B0_of_row11_chart_comparison`). -/
def hasUnmarkedVariance (S : PhysicalSpace) : Prop := Real.sqrt 3 / 8 ≤ ‖S.B₀‖

/-- `β`-linearity: on every physical space the second marked letter evaluates to
`(1 - b) B_0 + b B_1`, matching `B_β = (1 - β) B_0 + β B_1` on the chart. -/
theorem physical_L_markedLetter₁ (S : PhysicalSpace) :
    S.L markedLetter₁ = (1 - S.b) • S.L markedLetter₀ + S.b • S.B₁ := by
  change compWord S.Z S.X S.B₀ S.B markedLetter₁ =
    (1 - S.b) • compWord S.Z S.X S.B₀ S.B markedLetter₀ + S.b • S.B₁
  rw [compWord_markedLetter₁, compWord_markedLetter₀]

/-- The four regressions on every physical space that passes both variance tests: the null
word vanishes, the marked word has norm at least `√(1 + 3 b²/64)`, `‖L(W)‖ = ‖B_0‖ ≥ √3/8`,
and the marked letters are linear in `β`. -/
theorem physicalFullVariance_regressions (S : PhysicalSpace) (hv : hasMarkedVariance S)
    (hu : hasUnmarkedVariance S) :
    S.L nullTestWord = 0 ∧
      Real.sqrt (1 + 3 * S.b ^ 2 / 64) ≤ ‖S.L (markedObstructionWord S.b)‖ ∧
      Real.sqrt 3 / 8 ≤ ‖S.L unmarkedWord‖ ∧
      S.L markedLetter₁ = (1 - S.b) • S.L markedLetter₀ + S.b • S.B₁ :=
  ⟨S.L_nullTestWord, sqrt_variance_le_norm_markedObstruction S hv,
    (physical_L_unmarkedWord S).symm ▸ hu, physical_L_markedLetter₁ S⟩

theorem not_hasUnmarkedVariance_variancePhysical (b : ℝ) :
    ¬ hasUnmarkedVariance (variancePhysical b) := by
  intro h
  have h0 : (variancePhysical b).B₀ = 0 := rfl
  rw [hasUnmarkedVariance, h0, norm_zero] at h
  exact absurd h (not_le.mpr sqrt_three_div_eight_pos)

theorem hasMarkedVariance_fullVariancePhysical (b : ℝ) :
    hasMarkedVariance (fullVariancePhysical b) :=
  norm_sq_fullB₁_ξ₈.ge

theorem hasUnmarkedVariance_fullVariancePhysical (b : ℝ) :
    hasUnmarkedVariance (fullVariancePhysical b) :=
  norm_fullB₀.ge

/-- `fullVariancePhysical b` passes all four regressions at once, with the exact values
`‖B_0‖ = ‖L(W)‖ = √3/8`, `⟪ξ, B_0 ξ⟫ = ⟪ξ, B_1 ξ⟫ = 0`, `‖B_0 ξ‖² = ‖B_1 ξ‖² = 3/64`,
`⟪ξ, X ξ⟫ = 0`, `⟪ξ, X² ξ⟫ = 1/4` and `‖X‖ ≤ 1`. -/
theorem fullVariancePhysical_regressions (b : ℝ) :
    (fullVariancePhysical b).L nullTestWord = 0 ∧
      Real.sqrt (1 + 3 * b ^ 2 / 64) ≤ ‖(fullVariancePhysical b).L (markedObstructionWord b)‖ ∧
      Real.sqrt 3 / 8 ≤ ‖(fullVariancePhysical b).B₀‖ ∧
      ‖(fullVariancePhysical b).L unmarkedWord‖ = Real.sqrt 3 / 8 ∧
      (fullVariancePhysical b).L markedLetter₁ =
        (1 - b) • (fullVariancePhysical b).L markedLetter₀ + b • (fullVariancePhysical b).B₁ ∧
      ⟪(fullVariancePhysical b).ξ, (fullVariancePhysical b).B₀ (fullVariancePhysical b).ξ⟫ = 0 ∧
      ‖(fullVariancePhysical b).B₀ (fullVariancePhysical b).ξ‖ ^ 2 = 3 / 64 ∧
      ⟪(fullVariancePhysical b).ξ, (fullVariancePhysical b).B₁ (fullVariancePhysical b).ξ⟫ = 0 ∧
      ‖(fullVariancePhysical b).B₁ (fullVariancePhysical b).ξ‖ ^ 2 = 3 / 64 ∧
      ⟪(fullVariancePhysical b).ξ, (fullVariancePhysical b).X (fullVariancePhysical b).ξ⟫ = 0 ∧
      ⟪(fullVariancePhysical b).ξ, ((fullVariancePhysical b).X * (fullVariancePhysical b).X)
        (fullVariancePhysical b).ξ⟫ = 1 / 4 ∧
      ‖(fullVariancePhysical b).X‖ ≤ 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := physicalFullVariance_regressions (fullVariancePhysical b)
    (hasMarkedVariance_fullVariancePhysical b) (hasUnmarkedVariance_fullVariancePhysical b)
  refine ⟨h1, h2, norm_fullB₀.ge, ?_, h4, inner_ξ₈_fullB₀, norm_sq_fullB₀_ξ₈, inner_ξ₈_fullB₁,
    norm_sq_fullB₁_ξ₈, inner_ξ₈_fullX, inner_ξ₈_fullX_sq, norm_fullX_le_one⟩
  rw [physical_L_unmarkedWord]
  exact norm_fullB₀

/-- Row 9 input with both variance tests. -/
def Row9FullVarianceHypothesis : Prop :=
  ∀ (seq : PrimeCliqueSeq) (ν : ProbabilityMeasure (Fin 5 → ℝ)), StrictMono seq.p →
    Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop
      (𝓝 (65785 / 100000)) →
    Tendsto seq.fiveFaceProb atTop (𝓝 ν) →
    ∃ M : PointedModel, M.Centered ∧ M.LimitRelation ∧
      ∃ (S : PhysicalSpace) (_ : Row9Certificate S) (T : PhysicalStageComparison S),
        hasMarkedVariance S ∧ hasUnmarkedVariance S ∧
          ∀ n, BocaFrameMomentBounds seq (stageAlphabet n) M 0 S.b (T.L n)

/-- The unmarked test costs nothing: it follows from the Boca moment bounds. -/
theorem row9FullVarianceHypothesis_iff :
    Row9FullVarianceHypothesis ↔ Row9PhysicalVarianceHypothesis := by
  constructor
  · intro h seq ν hmono hratio hν
    obtain ⟨M, hc, hl, S, C, T, hv, -, hb⟩ := h seq ν hmono hratio hν
    exact ⟨M, hc, hl, S, C, T, hv, hb⟩
  · intro h seq ν hmono hratio hν
    obtain ⟨M, hc, hl, S, C, T, hv, hb⟩ := h seq ν hmono hratio hν
    exact ⟨M, hc, hl, S, C, T, hv,
      sqrt_three_div_eight_le_norm_B0_of_row9_boca_comparison seq hmono M S T hb, hb⟩

/-- Row 9 (`0.65785`) with both variance tests. -/
theorem paleyCliqueConst_lt_65785_of_full_variance (h : Row9FullVarianceHypothesis) :
    paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_65785_of_physical_variance (row9FullVarianceHypothesis_iff.mp h)

/-- Row 11 input with both variance tests. -/
def Row11FullVarianceHypothesis : Prop :=
  ∀ (seq : PrimeCliqueSeq) (ν : ProbabilityMeasure (Fin 5 → ℝ)), StrictMono seq.p →
    Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop
      (𝓝 (63299 / 100000)) →
    Tendsto seq.fiveFaceProb atTop (𝓝 ν) →
    ∃ (β₀ : ℝ) (S : PhysicalSpace) (_ : Row11Certificate S),
      hasMarkedVariance S ∧ hasUnmarkedVariance S ∧
        CliqueFrameSecondMoment.ChartWordMomentBounds seq S.L β₀ S.b

theorem row11FullVarianceHypothesis_iff :
    Row11FullVarianceHypothesis ↔ Row11PhysicalVarianceHypothesis := by
  constructor
  · intro h seq ν hmono hratio hν
    obtain ⟨β₀, S, C, hv, -, hb⟩ := h seq ν hmono hratio hν
    exact ⟨β₀, S, C, hv, hb⟩
  · intro h seq ν hmono hratio hν
    obtain ⟨β₀, S, C, hv, hb⟩ := h seq ν hmono hratio hν
    exact ⟨β₀, S, C, hv,
      sqrt_three_div_eight_le_norm_B0_of_row11_chart_comparison seq hmono β₀ S hb, hb⟩

/-- Row 11 (`0.63299`) with both variance tests. -/
theorem paleyCliqueConst_lt_63299_of_full_variance (h : Row11FullVarianceHypothesis) :
    paleyCliqueConst < ((63299 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_63299_of_physical_variance (row11FullVarianceHypothesis_iff.mp h)

end FullRegressions

/-! ## Section 6: the source subspace quadratic-form transfer (, ) -/

section SourceSubspace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A continuous linear map vanishing on `V` vanishes on the closed span of `V`. -/
theorem clm_eq_zero_of_mem_closure_span {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : Set H} (f : H →L[ℝ] F) (hf : ∀ v ∈ V, f v = 0) {x : H}
    (hx : x ∈ (Submodule.span ℝ V).topologicalClosure) : f x = 0 := by
  have hle : (Submodule.span ℝ V).topologicalClosure ≤ f.ker :=
    Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr fun v hv => hf v hv)
      f.isClosed_ker
  exact hle hx

variable {𝒜 : Subalgebra ℝ (H →L[ℝ] H)} {ξ : H}

/-- The vectors `a ξ` for the fixed elements `a` of `𝒜` whose adjoint is also a fixed element
of `𝒜`: the set `A_det ξ`. -/
def fixedOrbit (C : SubalgDetExpectation (vectorState ξ) 𝒜) : Set H :=
  {y | ∃ a : 𝒜, C.E a = a ∧ (∃ a' : 𝒜, C.E a' = a' ∧
    ∀ x z : H, ⟪(a : H →L[ℝ] H) x, z⟫ = ⟪x, (a' : H →L[ℝ] H) z⟫) ∧ y = (a : H →L[ℝ] H) ξ}

/-- The closed cyclic subspace `S_det = closure(span(A_det ξ))`. -/
def fixedCyclicSubspace (C : SubalgDetExpectation (vectorState ξ) 𝒜) : Submodule ℝ H :=
  (Submodule.span ℝ (fixedOrbit C)).topologicalClosure

/-- Bimodularity and vacuum preservation transfer matrix coefficients:
`⟪a ξ, R (b ξ)⟫ = ⟪a ξ, E(R) (b ξ)⟫` for `a ξ, b ξ ∈ A_det ξ`. Proof:
`⟪a ξ, R b ξ⟫ = ⟪ξ, a* R b ξ⟫ = ⟪ξ, E(a* R b) ξ⟫ = ⟪ξ, a* E(R) b ξ⟫`. -/
theorem inner_fixedOrbit_eq (C : SubalgDetExpectation (vectorState ξ) 𝒜) (R : 𝒜) {u v : H}
    (hu : u ∈ fixedOrbit C) (hv : v ∈ fixedOrbit C) :
    ⟪u, (R : H →L[ℝ] H) v⟫ = ⟪u, (C.E R : H →L[ℝ] H) v⟫ := by
  obtain ⟨a, -, ⟨a', ha', hadj⟩, rfl⟩ := hu
  obtain ⟨b, hb, -, rfl⟩ := hv
  have key : C.E (a' * (R * b)) = a' * (C.E R * b) := by rw [C.left a' ha', C.right b hb]
  have h1 := C.trace (a' * (R * b))
  rw [key] at h1
  simp only [vectorState_apply, Subalgebra.coe_mul, mul_apply_eq_comp] at h1
  rw [hadj, hadj]
  exact h1.symm

/-- , the transfer: for every `R ∈ 𝒜` the quadratic forms of `R` and `E(R)`
agree on `S_det = closure(A_det ξ)`, as bilinear forms. -/
theorem inner_eq_of_mem_fixedCyclicSubspace (C : SubalgDetExpectation (vectorState ξ) 𝒜)
    (R : 𝒜) {u v : H} (hu : u ∈ fixedCyclicSubspace C) (hv : v ∈ fixedCyclicSubspace C) :
    ⟪u, (R : H →L[ℝ] H) v⟫ = ⟪u, (C.E R : H →L[ℝ] H) v⟫ := by
  set D : H →L[ℝ] H := (R : H →L[ℝ] H) - (C.E R : H →L[ℝ] H)
  have hD : ∀ x y, ⟪x, D y⟫ = ⟪x, (R : H →L[ℝ] H) y⟫ - ⟪x, (C.E R : H →L[ℝ] H) y⟫ :=
    fun x y => by rw [sub_apply, inner_sub_right]
  have step1 : ∀ x ∈ fixedOrbit C, ∀ y ∈ fixedCyclicSubspace C, ⟪x, D y⟫ = 0 := by
    intro x hx y hy
    have h := clm_eq_zero_of_mem_closure_span ((innerSL ℝ x).comp D) (fun z hz => by
      rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, hD,
        inner_fixedOrbit_eq C R hx hz, sub_self]) hy
    rwa [ContinuousLinearMap.comp_apply, innerSL_apply_apply] at h
  have step2 := clm_eq_zero_of_mem_closure_span (innerSL ℝ (D v)) (fun z hz => by
    rw [innerSL_apply_apply, real_inner_comm]
    exact step1 z hz v hv) hu
  rw [innerSL_apply_apply, real_inner_comm, hD, sub_eq_zero] at step2
  exact step2

/-- Operator bounds on `E(R)` give quadratic-form bounds for `R` on `S_det`. -/
theorem quadForm_le_of_opLe_on_fixedCyclicSubspace (C : SubalgDetExpectation (vectorState ξ) 𝒜)
    {R : 𝒜} {T : H →L[ℝ] H} (hle : OpLe (C.E R : H →L[ℝ] H) T) {v : H}
    (hv : v ∈ fixedCyclicSubspace C) : ⟪v, (R : H →L[ℝ] H) v⟫ ≤ ⟪v, T v⟫ := by
  rw [inner_eq_of_mem_fixedCyclicSubspace C R hv hv]
  exact hle v

/-- , the physical inner bound: under the premises of
`subalg_conditional_resolvent_le`, the physical `R` itself satisfies `⟪v, R v⟫ ≤ ⟪v, T v⟫` for
every `v ∈ S_det`. -/
theorem sourceSubspace_quadForm_le_of_conditional_resolvent
    {C : SubalgDetExpectation (vectorState ξ) 𝒜} {dₘ A T : H →L[ℝ] H} {R : 𝒜}
    {energy : (H →L[ℝ] H) → (H →L[ℝ] H)} (ha : SymOp A) (hp : PosOp A)
    (ht : ∀ x, A (T x) = x)
    (hsub : ∀ x, (A + dₘ - energy (C.E R)) ((C.E R : H →L[ℝ] H) x) = x)
    (hmajor : OpLe (energy (C.E R)) dₘ) {v : H} (hv : v ∈ fixedCyclicSubspace C) :
    ⟪v, (R : H →L[ℝ] H) v⟫ ≤ ⟪v, T v⟫ :=
  quadForm_le_of_opLe_on_fixedCyclicSubspace C
    (subalg_conditional_resolvent_le ha hp ht hsub hmajor) hv

/-- The inner test for the physical `R`, when every source-row vector lies in `S_det`. -/
theorem innerTest_physical_of_subalg_conditional_resolvent
    {C : SubalgDetExpectation (vectorState ξ) 𝒜} {dₘ A T X P₁ : H →L[ℝ] H} {R : 𝒜}
    {energy : (H →L[ℝ] H) → (H →L[ℝ] H)} {N : Matrix (Fin 2) (Fin 2) ℝ} (ha : SymOp A)
    (hp : PosOp A) (ht : ∀ x, A (T x) = x)
    (hsub : ∀ x, (A + dₘ - energy (C.E R)) ((C.E R : H →L[ℝ] H) x) = x)
    (hmajor : OpLe (energy (C.E R)) dₘ)
    (hsrc : ∀ v, sourceRow X (diagAct P₁ v) ∈ fixedCyclicSubspace C)
    (hT : ∀ v, let w := diagAct P₁ v
      ⟪sourceRow X w, T (sourceRow X w)⟫ ≤ ⟪w, matrixLift N w⟫) :
    ∀ v, let w := diagAct P₁ v
      ⟪sourceRow X w, (R : H →L[ℝ] H) (sourceRow X w)⟫ ≤ ⟪w, matrixLift N w⟫ :=
  fun v => (sourceSubspace_quadForm_le_of_conditional_resolvent ha hp ht hsub hmajor
    (hsrc v)).trans (hT v)

end SourceSubspace

/-! ## Section 7: the counterexample `I + t σ_z` and the transfer on `physExpectation` -/

section ConcreteTransfer

/-- `R_t = I + t (1 ⊗ σ_z)`, the counterexample of . -/
def tiltOp (t : ℝ) : Q4 →L[ℝ] Q4 := 1 + t • signOp

theorem signOp_signOp (x : Q4) : signOp (signOp x) = x := by
  rw [← mul_apply_eq_comp, signOp_mul_self, one_apply_eq_self]

theorem norm_signOp_apply (x : Q4) : ‖signOp x‖ = ‖x‖ := by
  have h := norm_apply_eq_of_mul_self signOp_symm zero_le_one
    (by rw [signOp_mul_self, one_pow, one_smul]) x
  rwa [one_mul] at h

set_option synthInstance.maxHeartbeats 200000 in
-- The search for `Module ℝ physAlg` through `EuclideanSpace` exceeds the default budget.
theorem tiltOp_mem (t : ℝ) : tiltOp t ∈ physAlg :=
  add_mem (one_mem _) (Subalgebra.smul_mem _ signOp_mem t)

/-- `R_t` as an element of `physAlg`. -/
def tilt (t : ℝ) : physAlg := ⟨tiltOp t, tiltOp_mem t⟩

theorem twirl_tiltOp (t : ℝ) : twirl (tiltOp t) = 1 := by
  rw [twirl, tiltOp, map_add, map_one, map_smul, flipConj_signOp]
  module

/-- `E(R_t) = I`. -/
theorem physExpectation_tilt (t : ℝ) : physExpectation.E (tilt t) = 1 :=
  Subtype.ext (twirl_tiltOp t)

theorem inner_tiltOp (t : ℝ) (x : Q4) : ⟪x, tiltOp t x⟫ = ⟪x, x⟫ + t * ⟪x, signOp x⟫ := by
  rw [tiltOp, add_apply, one_apply_eq_self, smul_apply, inner_add_right, real_inner_smul_right]

/-- `R_t` is positive for `|t| ≤ 1`. -/
theorem tiltOp_pos {t : ℝ} (ht : |t| ≤ 1) : PosOp (tiltOp t) := by
  intro x
  rw [inner_tiltOp, real_inner_self_eq_norm_sq]
  have hcs := abs_real_inner_le_norm x (signOp x)
  rw [norm_signOp_apply] at hcs
  have h1 : |t * ⟪x, signOp x⟫| ≤ ‖x‖ * ‖x‖ := by
    rw [abs_mul]
    calc |t| * |⟪x, signOp x⟫| ≤ 1 * (‖x‖ * ‖x‖) :=
          mul_le_mul ht hcs (abs_nonneg _) zero_le_one
      _ = ‖x‖ * ‖x‖ := one_mul _
  nlinarith [neg_abs_le (t * ⟪x, signOp x⟫)]

theorem tiltOp_mul_tiltOp_neg (t : ℝ) : tiltOp t * tiltOp (-t) = (1 - t ^ 2) • 1 := by
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [mul_apply_eq_comp, tiltOp, add_apply, one_apply_eq_self, smul_apply, map_add,
    map_smul, signOp_signOp]
  module

theorem tiltOp_neg_mul_tiltOp (t : ℝ) : tiltOp (-t) * tiltOp t = (1 - t ^ 2) • 1 := by
  have h := tiltOp_mul_tiltOp_neg (-t)
  rwa [neg_neg, neg_sq] at h

/-- `R_t` is invertible for `|t| ≠ 1`, with inverse `(1 - t²)⁻¹ R_{-t}`. -/
theorem tiltOp_invertible {t : ℝ} (ht : t ^ 2 ≠ 1) :
    tiltOp t * ((1 - t ^ 2)⁻¹ • tiltOp (-t)) = 1 ∧
      ((1 - t ^ 2)⁻¹ • tiltOp (-t)) * tiltOp t = 1 := by
  have hne : 1 - t ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  constructor
  · refine ContinuousLinearMap.ext fun x => ?_
    rw [mul_apply_eq_comp, smul_apply, map_smul, ← mul_apply_eq_comp, tiltOp_mul_tiltOp_neg,
      smul_apply, one_apply_eq_self, smul_smul, inv_mul_cancel₀ hne, one_smul]
  · refine ContinuousLinearMap.ext fun x => ?_
    rw [mul_apply_eq_comp, smul_apply, ← mul_apply_eq_comp, tiltOp_neg_mul_tiltOp,
      smul_apply, one_apply_eq_self, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- The basis vector `e₀ ⊗ e₀`. -/
def e₄₀ : Q4 := WithLp.toLp 2 ![1, 0, 0, 0]

theorem inner_e₄₀_self : ⟪e₄₀, e₄₀⟫ = 1 := by
  have h := Matrix.inner_toEuclideanCLM (1 : Matrix (Fin 4) (Fin 4) ℝ) e₄₀ e₄₀
  rw [map_one, one_apply_eq_self] at h
  rw [h]
  simp [e₄₀, dotProduct, Fin.sum_univ_four]

theorem inner_e₄₀_signOp : ⟪e₄₀, signOp e₄₀⟫ = 1 := by
  rw [signOp, Matrix.inner_toEuclideanCLM]
  simp [e₄₀, signMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- `R_t ≰ I` for `t > 0`: `⟪e₀, R_t e₀⟫ = 1 + t > 1 = ⟪e₀, e₀⟫`. -/
theorem not_opLe_tiltOp_one {t : ℝ} (ht : 0 < t) : ¬ OpLe (tiltOp t) 1 := by
  intro h
  have h0 := h e₄₀
  rw [inner_tiltOp, inner_e₄₀_signOp, one_apply_eq_self, inner_e₄₀_self] at h0
  linarith

/-- The premises of `subalg_conditional_resolvent_le` hold for `R_t` with `A = T = I` and zero
correction and energy, so `E(R_t) ≤ I`. -/
theorem tilt_conditional_resolvent (t : ℝ) :
    OpLe (physExpectation.E (tilt t) : Q4 →L[ℝ] Q4) 1 :=
  subalg_conditional_resolvent_le (C := physExpectation) (dₘ := 0) (A := 1) (T := 1)
    (R := tilt t) (energy := fun _ => 0)
    (fun x y => by rw [one_apply_eq_self, one_apply_eq_self])
    (fun x => by rw [one_apply_eq_self]; exact real_inner_self_nonneg)
    (fun x => by rw [one_apply_eq_self, one_apply_eq_self])
    (fun x => by rw [physExpectation_tilt]; simp)
    (fun x => le_rfl)

/-- , the counterexample: for `0 < t < 1`, `R_t = I + t σ_z` is positive and
invertible, `E(R_t) = I`, the conditional resolvent inequality `E(R_t) ≤ I` holds with
`A = T = I`, and yet `R_t ≰ I`. -/
theorem tilt_counterexample {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    PosOp (tiltOp t) ∧
      (∃ S : Q4 →L[ℝ] Q4, tiltOp t * S = 1 ∧ S * tiltOp t = 1) ∧
      physExpectation.E (tilt t) = 1 ∧
      OpLe (physExpectation.E (tilt t) : Q4 →L[ℝ] Q4) 1 ∧
      ¬ OpLe (tiltOp t) 1 ∧ ⟪e₄₀, e₄₀⟫ < ⟪e₄₀, tiltOp t e₄₀⟫ := by
  refine ⟨tiltOp_pos (by rw [abs_of_pos ht0]; exact ht1.le),
    ⟨_, tiltOp_invertible (by nlinarith)⟩, physExpectation_tilt t,
    tilt_conditional_resolvent t, not_opLe_tiltOp_one ht0, ?_⟩
  rw [inner_tiltOp, inner_e₄₀_signOp, inner_e₄₀_self]
  linarith

theorem physExpectation_one : physExpectation.E 1 = 1 := physExpectation.unital

theorem ξ₄_mem_fixedOrbit : ξ₄ ∈ fixedOrbit physExpectation :=
  ⟨1, physExpectation_one, ⟨1, physExpectation_one, fun x z => by
    simp only [OneMemClass.coe_one, one_apply_eq_self]⟩, by
    simp only [OneMemClass.coe_one, one_apply_eq_self]⟩

theorem swapOp_ξ₄_mem_fixedOrbit : swapOp ξ₄ ∈ fixedOrbit physExpectation :=
  ⟨⟨swapOp, swapOp_mem⟩, physExpectation_swapOp,
    ⟨⟨swapOp, swapOp_mem⟩, physExpectation_swapOp, fun x z => swapOp_symm x z⟩, rfl⟩

/-- Every fixed element of `physExpectation` commutes with `1 ⊗ σ_x`, so it maps `ξ` into the
`+1` eigenspace of `1 ⊗ σ_x`. -/
theorem flipOp_fixedOrbit {y : Q4} (hy : y ∈ fixedOrbit physExpectation) : flipOp y = y := by
  obtain ⟨a, ha, -, rfl⟩ := hy
  have hf : flipOp * (a : Q4 →L[ℝ] Q4) * flipOp = a :=
    flipConj_of_twirl (congrArg Subtype.val ha)
  have h2 := congrArg (fun T : Q4 →L[ℝ] Q4 => T ξ₄) hf
  simp only [mul_apply_eq_comp, flipOp_ξ₄] at h2
  exact h2

/-- `S_det = closure(physFixed · ξ)` is exactly the `+1` eigenspace of `1 ⊗ σ_x`: the vectors
`(a, a, b, b) = √2 a ξ + √2 b (σ_x ⊗ 1) ξ`. -/
theorem mem_fixedCyclicSubspace_physExpectation_iff (v : Q4) :
    v ∈ fixedCyclicSubspace physExpectation ↔ flipOp v = v := by
  constructor
  · intro hv
    have h := clm_eq_zero_of_mem_closure_span (flipOp - 1) (fun y hy => by
      rw [sub_apply, one_apply_eq_self, flipOp_fixedOrbit hy, sub_self]) hv
    rwa [sub_apply, one_apply_eq_self, sub_eq_zero] at h
  · intro hv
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
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ξ₄_mem_fixedOrbit)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span swapOp_ξ₄_mem_fixedOrbit)

/-- `e₀ ∉ S_det`: the transfer subspace is proper. -/
theorem e₄₀_not_mem_fixedCyclicSubspace : e₄₀ ∉ fixedCyclicSubspace physExpectation := by
  rw [mem_fixedCyclicSubspace_physExpectation_iff]
  intro h
  have h1 := congrArg (fun w : Q4 => w.ofLp 0) h
  simp [flipOp, e₄₀, flipMat] at h1

/-- Non-vacuity of the transfer: `physExpectation` is bimodular over its fixed elements and
preserves the vacuum state, `ξ` and `(σ_x ⊗ 1) ξ` lie in `S_det`, and on every `v ∈ S_det`
the counterexample satisfies `⟪v, R_t v⟫ = ⟪v, E(R_t) v⟫ = ⟪v, v⟫`, although `R_t ≰ I` on all
of `ℝ⁴`. -/
theorem physExpectation_sourceSubspace_transfer {t : ℝ} (ht0 : 0 < t) :
    (∀ D : physAlg, physExpectation.E D = D → ∀ X,
      physExpectation.E (D * X) = D * physExpectation.E X) ∧
      (∀ D : physAlg, physExpectation.E D = D → ∀ X,
        physExpectation.E (X * D) = physExpectation.E X * D) ∧
      (∀ X : physAlg, Rows9And11PhysicalVarianceFix.vectorState ξ₄
        (physExpectation.E X : Q4 →L[ℝ] Q4) =
          Rows9And11PhysicalVarianceFix.vectorState ξ₄ (X : Q4 →L[ℝ] Q4)) ∧
      ξ₄ ∈ fixedCyclicSubspace physExpectation ∧
      swapOp ξ₄ ∈ fixedCyclicSubspace physExpectation ∧
      e₄₀ ∉ fixedCyclicSubspace physExpectation ∧
      (∀ v ∈ fixedCyclicSubspace physExpectation, ⟪v, tiltOp t v⟫ = ⟪v, v⟫) ∧
      (∀ v ∈ fixedCyclicSubspace physExpectation, ⟪v, tiltOp t v⟫ ≤ ⟪v, v⟫) ∧
      ¬ OpLe (tiltOp t) 1 := by
  have hq : ∀ v ∈ fixedCyclicSubspace physExpectation, ⟪v, tiltOp t v⟫ = ⟪v, v⟫ := by
    intro v hv
    have h := inner_eq_of_mem_fixedCyclicSubspace physExpectation (tilt t) hv hv
    rw [physExpectation_tilt, OneMemClass.coe_one, one_apply_eq_self] at h
    exact h
  refine ⟨physExpectation.left, physExpectation.right, physExpectation.trace,
    Submodule.le_topologicalClosure _ (Submodule.subset_span ξ₄_mem_fixedOrbit),
    Submodule.le_topologicalClosure _ (Submodule.subset_span swapOp_ξ₄_mem_fixedOrbit),
    e₄₀_not_mem_fixedCyclicSubspace, hq, fun v hv => (hq v hv).le, not_opLe_tiltOp_one ht0⟩

end ConcreteTransfer

end Paley.FreeProb.Rows9And11UnmarkedRegressionAndSubspace
