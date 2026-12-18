/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.CliqueFrameSecondMoment
public import Paley.FreeProb.Row5PunctureAndRuleCombinatorics
import Mathlib.Tactic

/-!
# The Row 11 chart-frame bridge on the semicircle comparison space

Row 11 (`0.63299`, `thm:semiweight`) uses the true vertex: the face law
of `thm:faces` holds with `Z = V`, `Z_i = V_i` "by the direct state argument". In Lean this is the
undilated chart frame `CliqueFrameArithmeticBridge.chartFrames` with the identity positive map,
against the semicircle comparison space `Realization.H semicircle`.

## What was already in place, and what is new here

Unlike Row 9, the Row 11 route needs no Stinespring dilation. The vertex letter `a ↦ diag(a(V_x))`
is an algebra homomorphism, so `CliqueFrameMatching` holds exactly, with every difference zero,
for any comparison operators (`CliqueFrameArithmeticBridge.chartFrames_cliqueFrameMatching`). The
cubic obstruction of `CliqueFrameSecondMoment` (Section 5 there) comes from the support
`{1 ≤ |t| ≤ 2}` of `cubicLaw`; the semicircle is supported on all of `[-2, 2]`, where Hasse
already puts every face value, so no such constraint arises. The frame bound `τ_p(F²) ≤ C log p`
is unconditional by `CliqueFrameSecondMoment.chartMomentBounds_frame_of_ratio` (`thm:rich`), and
`CliqueFrameSecondMoment.paleyCliqueConst_lt_63299_of_word_moments` concludes Row 11 from the
chart word moment bounds `ChartWordMomentBounds`.

This module repackages that route and weakens its hypothesis.

* Section 1 (`WordNorms`): every chart word has an operator-norm bound on the chart that does
 not depend on `p` (`exists_matOpNormLe_chartWordMat`), by induction in the free algebra from
 Hasse (`‖a(V)‖ ≤ sup_{[-2,2]} |a|`), `‖X‖ ≤ 1` and the unconditional Mellin bound
 (`‖B_β‖ ≤ 3 |1 - β| + (3/2) |β|`).
* Section 2 (`TraceFromNorm`): a norm bound `‖A‖ ≤ c` gives `τ((AᵀA)^n) ≤ c^{2n}`
 (`normTrace_gram_pow_le`). So the trace clause of the moment bounds holds for every word whose
 chart norm is at most its norm in the comparison space (`ChartNormDominated`,
 `chartWordTraceBound_of_dominated`), with no arithmetic input beyond Hasse and Mellin. Scalar
 words are dominated whenever the comparison space is nontrivial
 (`chartNormDominated_algebraMap`).
* Section 3 (`Row11`): `row11ChartFrames_matching` (exact matching),
 `row11ChartFrames_momentBounds` (every field of `MatrixFrames.MomentBounds` except the trace
 clause of the undominated words is proved), and
 `paleyCliqueConst_lt_63299_of_chart_word_moments`: Row 11 from the trace moment bounds of the
 words that are not norm-dominated (`Row11ResidualWordMomentHypothesis`), which is equivalent to
 the existing `Row11WordMomentHypothesis` (`row11ResidualWordMomentHypothesis_iff`).

## What remains

The trace moment bounds `τ_p((YᵀY)^{2k}) ≤ ‖L x‖^{4k} + C^{2k}/√p` at `k = ⌊K log log p⌋` for the
undominated chart words: the content of `lem:chart` and `thm:open` on the whole chart. These are
the bounds where the arithmetic cancellation of `thm:open` is needed, since a uniform norm bound
alone gives `‖Y‖^{4k}` with the chart norm in place of the semicircle norm.

The open-path lift of `lem:chart` for `(X, B_b, V)` is not attempted here. The lifts of
`Row5DetAndAltOpenPaths` live on the square chart `Q_q ⊂ Kˣ` of the Row 5 sine corner, not on the
local chart `localSet`, so connecting them to `chartWordMat` needs a separate chart comparison.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.FreeProb.Row11SemicircleFrameBridge

open MeasureTheory Filter Topology TopologicalSpace Set
open Paley.FreeProb Paley.Tree Paley.FreeProb.FiveFaceCliqueBridge
open Paley.FreeProb.CliqueFrameArithmeticBridge Paley.FreeProb.CliqueFrameSecondMoment
open scoped Matrix

/-! ## Section 1: uniform operator-norm bounds for chart words -/

section WordNorms

/-- An operator-norm bound may be enlarged. -/
theorem matOpNormLe_mono {α : Type*} [Fintype α] {A : Matrix α α ℝ} {c c' : ℝ}
    (h : Quartet.matOpNormLe A c) (hc : c ≤ c') : Quartet.matOpNormLe A c' :=
  ⟨h.1.trans hc, fun v => (h.2 v).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.1 hc 2) (Quartet.dotProduct_self_nonneg v))⟩

/-- Every chart letter has an operator-norm bound on the chart of `ZMod p` independent of `p`:
Hasse for vertex letters, `‖X‖ ≤ 1` and the unconditional Mellin bound for `B_{β₀}`, `B_{β₁}`. -/
theorem exists_matOpNormLe_chartLetterMat (β₀ β₁ : ℝ) (l : ChartLetter) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 →
      Quartet.matOpNormLe (chartLetterMat (ZMod p) β₀ β₁ l) M := by
  rcases l with a | i
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn a.property
    refine ⟨max C 0, le_max_right _ _, fun p _ hp4 => ?_⟩
    exact matOpNormLe_diagF_chart hp4 (le_max_right _ _) fun t ht =>
      (Real.norm_eq_abs _ ▸ hC t ht).trans (le_max_left _ _)
  · exact ⟨_, (zero_le_one.trans (le_max_left _ _)),
      fun p _ hp4 => matOpNormLe_chartLetterMat_inr hp4 β₀ β₁ i⟩

/-- Every chart word has an operator-norm bound on the chart of `ZMod p` independent of `p`. -/
theorem exists_matOpNormLe_chartWordMat (β₀ β₁ : ℝ) (x : ChartWord) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 →
      Quartet.matOpNormLe (chartWordMat (ZMod p) β₀ β₁ x) M := by
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    refine ⟨|r| * 1, by positivity, fun p _ _ => ?_⟩
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact Quartet.matOpNormLe_smul Quartet.matOpNormLe_one r
  | grade1 l =>
    obtain ⟨M, hM0, hM⟩ := exists_matOpNormLe_chartLetterMat β₀ β₁ l
    refine ⟨M, hM0, fun p _ hp4 => ?_⟩
    rw [chartWordMat, FreeAlgebra.lift_ι_apply]
    exact hM p hp4
  | mul a b ha hb =>
    obtain ⟨Ma, hMa0, hMa⟩ := ha
    obtain ⟨Mb, hMb0, hMb⟩ := hb
    refine ⟨Ma * Mb, mul_nonneg hMa0 hMb0, fun p _ hp4 => ?_⟩
    rw [map_mul]
    exact Quartet.matOpNormLe_mul (hMa p hp4) (hMb p hp4)
  | add a b ha hb =>
    obtain ⟨Ma, hMa0, hMa⟩ := ha
    obtain ⟨Mb, hMb0, hMb⟩ := hb
    refine ⟨Ma + Mb, add_nonneg hMa0 hMb0, fun p _ hp4 => ?_⟩
    rw [map_add]
    exact Quartet.matOpNormLe_add (hMa p hp4) (hMb p hp4)

end WordNorms

/-! ## Section 2: trace moments from operator-norm bounds -/

section TraceFromNorm

variable {ι : Type*} [Fintype ι]

/-- A diagonal entry is bounded by the operator norm. -/
theorem diag_le_of_matOpNormLe {A : Matrix ι ι ℝ} {c : ℝ} (hA : Quartet.matOpNormLe A c)
    (i : ι) : A i i ≤ c := by
  classical
  have h := hA.abs_dotProduct_mulVec_le (Pi.single i 1) (Pi.single i 1)
  simp only [Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply,
    Pi.single_eq_same, Real.sqrt_one, mul_one] at h
  exact (le_abs_self _).trans h

/-- The normalized trace is bounded by the operator norm. -/
theorem normTrace_le_of_matOpNormLe {A : Matrix ι ι ℝ} {c : ℝ}
    (hA : Quartet.matOpNormLe A c) : normTrace A ≤ c := by
  unfold normTrace
  rcases (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]
    exact hA.1
  rw [div_le_iff₀ hpos, Matrix.trace]
  calc ∑ i, A.diag i ≤ ∑ _i : ι, c := Finset.sum_le_sum fun i _ => diag_le_of_matOpNormLe hA i
    _ = c * Fintype.card ι := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- Gram powers of a matrix of norm at most `c` have norm at most `c^{2n}`. -/
theorem matOpNormLe_gram_pow [DecidableEq ι] {A : Matrix ι ι ℝ} {c : ℝ}
    (hA : Quartet.matOpNormLe A c) (n : ℕ) : Quartet.matOpNormLe ((Aᵀ * A) ^ n) (c ^ (2 * n)) := by
  induction n with
  | zero => simpa using Quartet.matOpNormLe_one
  | succ n ih =>
    rw [pow_succ, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, pow_succ, pow_succ, mul_assoc]
    exact Quartet.matOpNormLe_mul ih (Quartet.matOpNormLe_mul
      (Row5PunctureAndRuleCombinatorics.matOpNormLe_transpose hA) hA)

/-- `τ((AᵀA)^n) ≤ c^{2n}` for a matrix of norm at most `c`. -/
theorem normTrace_gram_pow_le [DecidableEq ι] {A : Matrix ι ι ℝ} {c : ℝ}
    (hA : Quartet.matOpNormLe A c) (n : ℕ) : normTrace ((Aᵀ * A) ^ n) ≤ c ^ (2 * n) :=
  normTrace_le_of_matOpNormLe (matOpNormLe_gram_pow hA n)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The trace clause of `ChartWordMomentBounds` for one word `x`. -/
def ChartWordTraceBound (seq : PrimeCliqueSeq) (L : ChartWord →ₐ[ℝ] (H →L[ℝ] H)) (β₀ β₁ : ℝ)
    (x : ChartWord) : Prop :=
  ∃ C_B : ℝ, ∀ K : ℝ, 0 < K → ∀ᶠ k in atTop,
    (have : Fact (seq.p k).Prime := seq.prime k
     normTrace (((chartWordMat (ZMod (seq.p k)) β₀ β₁ x)ᵀ *
       chartWordMat (ZMod (seq.p k)) β₀ β₁ x) ^ (2 * Frame.momentOrder K (seq.p k)))) ≤
      ‖L x‖ ^ (4 * Frame.momentOrder K (seq.p k)) +
        C_B ^ (2 * Frame.momentOrder K (seq.p k)) / Real.sqrt (seq.p k)

theorem chartWordMomentBounds_iff_forall (seq : PrimeCliqueSeq)
    {L : ChartWord →ₐ[ℝ] (H →L[ℝ] H)} {β₀ β₁ : ℝ} :
    ChartWordMomentBounds seq L β₀ β₁ ↔ ∀ x, ChartWordTraceBound seq L β₀ β₁ x :=
  ⟨fun h => h.trace, fun h => ⟨h⟩⟩

/-- A chart word is norm-dominated when its chart matrix over every admissible prime field has
operator norm at most the norm of the word in the comparison space. -/
def ChartNormDominated (L : ChartWord →ₐ[ℝ] (H →L[ℝ] H)) (β₀ β₁ : ℝ) (x : ChartWord) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 →
    Quartet.matOpNormLe (chartWordMat (ZMod p) β₀ β₁ x) ‖L x‖

/-- The trace clause holds, with `C_B = 0`, for every norm-dominated word. -/
theorem chartWordTraceBound_of_dominated (seq : PrimeCliqueSeq)
    {L : ChartWord →ₐ[ℝ] (H →L[ℝ] H)} {β₀ β₁ : ℝ} {x : ChartWord}
    (hx : ChartNormDominated L β₀ β₁ x) : ChartWordTraceBound seq L β₀ β₁ x := by
  refine ⟨0, fun K _ => Eventually.of_forall fun k => ?_⟩
  have : Fact (seq.p k).Prime := seq.prime k
  have h := normTrace_gram_pow_le (hx (seq.p k) (seq.mod_four k))
    (2 * Frame.momentOrder K (seq.p k))
  rw [show 2 * (2 * Frame.momentOrder K (seq.p k)) = 4 * Frame.momentOrder K (seq.p k) by
    ring] at h
  refine h.trans (le_add_of_nonneg_right ?_)
  exact div_nonneg (pow_nonneg le_rfl _) (Real.sqrt_nonneg _)

/-- Scalar words are norm-dominated on a nontrivial comparison space. -/
theorem chartNormDominated_algebraMap [Nontrivial H] (L : ChartWord →ₐ[ℝ] (H →L[ℝ] H))
    (β₀ β₁ r : ℝ) : ChartNormDominated L β₀ β₁ (algebraMap ℝ ChartWord r) := by
  intro p _ _
  rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, norm_smul, norm_one, Real.norm_eq_abs]
  exact Quartet.matOpNormLe_smul Quartet.matOpNormLe_one r

/-- The full word moment bounds follow from the trace clause of the words that are not
norm-dominated. -/
theorem chartWordMomentBounds_of_residual (seq : PrimeCliqueSeq)
    {L : ChartWord →ₐ[ℝ] (H →L[ℝ] H)} {β₀ β₁ : ℝ}
    (h : ∀ x, ¬ ChartNormDominated L β₀ β₁ x → ChartWordTraceBound seq L β₀ β₁ x) :
    ChartWordMomentBounds seq L β₀ β₁ :=
  ⟨fun x => by
    by_cases hx : ChartNormDominated L β₀ β₁ x
    · exact chartWordTraceBound_of_dominated seq hx
    · exact h x hx⟩

end TraceFromNorm

/-! ## Section 3: Row 11 (`0.63299`, `thm:semiweight`) -/

section Row11

open Realization

/-- Evaluation of chart words on the semicircle comparison space of Row 11. -/
abbrev row11Comparison : ChartWord →ₐ[ℝ] (H semicircle →L[ℝ] H semicircle) :=
  compWord (Z semicircle) (Xlift semicircle) (B₀lift semicircle) semiweightB

variable (seq : PrimeCliqueSeq)

/-- The undilated chart frames match the Row 11 semicircle comparison exactly, for every pair of
interpolation parameters: the vertex letter `a ↦ diag(a(V_x))` is multiplicative, so there is no
analogue of the cubic-matching obstruction of Row 9. -/
theorem row11ChartFrames_matching (hmono : StrictMono seq.p) (β₀ β₁ : ℝ) :
    CliqueFrameMatching seq (chartFrames seq β₀ β₁) row11Comparison.toLinearMap (Z semicircle)
      (Xlift semicircle) (B₀lift semicircle) semiweightB β₀ β₁ :=
  chartFrames_cliqueFrameMatching seq hmono _ _ _ _ β₀ β₁

/-- `MatrixFrames.MomentBounds` for the Row 11 chart frames along any prime clique sequence of
positive limiting ratio. Normalization, positivity and trace of the frame, the frame bound of
`lem:frame` (`thm:rich`), the positive-map conditions, and the trace clause of every
norm-dominated word are proved; only the trace clause of the remaining words is assumed. -/
theorem row11ChartFrames_momentBounds (hmono : StrictMono seq.p) {c : ℝ} (hc : 0 < c)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c))
    {β₀ β₁ : ℝ}
    (h : ∀ x, ¬ ChartNormDominated row11Comparison β₀ β₁ x →
      ChartWordTraceBound seq row11Comparison β₀ β₁ x) :
    (chartFrames seq β₀ β₁).MomentBounds (Filter.map seq.p atTop) 1
      row11Comparison.toLinearMap :=
  chartFrames_momentBounds seq hmono
    (chartMomentBounds_of_word seq hc hratio (chartWordMomentBounds_of_residual seq h))

/-- Row 11 input: the chart word trace moment bounds against the semicircle comparison space,
for the words that are not norm-dominated. -/
def Row11ResidualWordMomentHypothesis : Prop :=
  ∀ (seq : PrimeCliqueSeq) (ν : ProbabilityMeasure (Fin 5 → ℝ)), StrictMono seq.p →
    Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop
      (𝓝 (63299 / 100000)) →
    Tendsto seq.fiveFaceProb atTop (𝓝 ν) →
    ∃ β₀ β₁ : ℝ, ∀ x, ¬ ChartNormDominated row11Comparison β₀ β₁ x →
      ChartWordTraceBound seq row11Comparison β₀ β₁ x

/-- The residual hypothesis is equivalent to the full word moment hypothesis of
`CliqueFrameSecondMoment`: the dominated words are discharged unconditionally. -/
theorem row11ResidualWordMomentHypothesis_iff :
    Row11ResidualWordMomentHypothesis ↔ Row11WordMomentHypothesis := by
  constructor
  · intro h seq ν hmono hratio hν
    obtain ⟨β₀, β₁, hb⟩ := h seq ν hmono hratio hν
    exact ⟨β₀, β₁, chartWordMomentBounds_of_residual seq hb⟩
  · intro h seq ν hmono hratio hν
    obtain ⟨β₀, β₁, hb⟩ := h seq ν hmono hratio hν
    exact ⟨β₀, β₁, fun x _ => hb.trace x⟩

/-- Row 11 (`0.63299`) from the trace moment bounds of the chart words that are not
norm-dominated. Clique extraction, weak limits, the exact matching, separability, the frame
bound of `lem:frame`, positivity and normalization of the frame, the positive-map conditions,
the Hasse and Mellin letter bounds, the trace clause of every dominated word, and the semicircle
contradiction of `thm:semiweight` are proved. -/
theorem paleyCliqueConst_lt_63299_of_chart_word_moments
    (h : Row11ResidualWordMomentHypothesis) :
    paleyCliqueConst < ((63299 / 100000 : ℝ) : EReal) := by
  by_contra! hle
  obtain ⟨seq, ν, hmono, _, hratio, hν, _⟩ :=
    Higher.SignedChainBridge.exists_weakLimit_primeCliqueSeq_of_le_paleyCliqueConst
      (by norm_num) hle
  obtain ⟨β₀, β₁, hb⟩ := h seq ν hmono hratio hν
  have := separableSpace_range_compWord (Z semicircle) (Z_symm semicircle)
    (Xlift semicircle) (B₀lift semicircle) semiweightB
  exact row11_contradiction_of_weak_limit seq hν hratio
    (row11ChartFrames_momentBounds seq hmono (by norm_num) hratio hb)
    hmono.tendsto_atTop tendsto_map (row11ChartFrames_matching seq hmono β₀ β₁)

end Row11

end Paley.FreeProb.Row11SemicircleFrameBridge
