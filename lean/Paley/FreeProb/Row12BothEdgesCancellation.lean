/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Row12MarkedPairCancellation
import all Paley.FreeProb.Row12SingleMarkPairCancellation
import all Paley.FreeProb.Row12GrowingShiftedMomentsBridge
import Mathlib.Tactic

/-!
# The two boundary edges of a centered cycle

The commutator of the unsigned operator with the local conference matrix
comes entirely from the all-ones correction. The signed operator leaves a
weighted triangle sum.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Row12BothEdgesCancellationPush

open Paley.Spectral Paley.Quartet Matrix Filter Topology
open Row12CenteredCycleExpansionPush Row12GrowingShiftedMomentsBridge
open Row12SingleMarkPairCancellationPush Row12MarkedPairCancellationPush
open Row12SecondMomentPush Row12FromOpenWordBridge ChartToOpenPathComparison
open FiveFaceCliqueBridge TwoCopiesRowLimitBridge Row12TwoCopyOperatorBridge
open Row12SpectralTailAndAnchorBridge Row12IndependentMarkBridge Row12DistinctTripleRepair
open CliqueFrameArithmeticBridge QuartetFreeMoments Row10AndRow7OpenWordBridge

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

local notation "J" => ChartToOpenPathComparison.chartOnes K
local notation "Q" => (Fintype.card K : ℝ)
local notation "L" => localX K
local notation "B" => opB0 K

private lemma unsigned : opBb K 0 = B := by simp [opBb]

theorem commutator (hq : Fintype.card K % 4 = 1) :
    L * B - B * L = (3 / (2 * Q)) • (L * J - J * L) := by
  rw [opB0_eq_localX_sq hq]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc, smul_sub]
  abel

theorem unsigned_sandwich (hq : Fintype.card K % 4 = 1) :
    L * B * L = B * B + (1 / 4 - 3 / (4 * Q)) • B +
      (3 / (2 * Q)) • (L * J * L - J * (L * L) - B * J) := by
  have e := congrArg (fun A : ChartMat K => A * L) (commutator hq)
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc] at e
  have f := congrArg (fun A : ChartMat K => B * A) (opB0_eq_localX_sq hq)
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] at f
  rw [Matrix.mul_assoc, sub_eq_iff_eq_add.mp e, f, Matrix.mul_assoc]
  module

private lemma subRank (A M : ChartMat K) : (A - M).rank ≤ A.rank + M.rank := by
  rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin, ← finrank_range_mulVecLin,
    ← Submodule.finrank_sup_add_finrank_inf_eq]
  refine le_trans (Submodule.finrank_mono ?_) (Nat.le_add_right _ _)
  rintro _ ⟨x, rfl⟩
  rw [mulVecLin_apply, sub_mulVec]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨x, rfl⟩)
    (Submodule.mem_sup_right ⟨x, rfl⟩)

/-- The three rank-one terms can have independent images. -/
theorem unsigned_error_rank (hq : Fintype.card K % 4 = 1) :
    (L * B * L - (B * B + (1 / 4 - 3 / (4 * Q)) • B)).rank ≤ 3 := by
  have hj : (J).rank ≤ 1 := by
    have e : J = vecMulVec (fun _ : localSet K => (1 : ℝ)) (fun _ => 1) := by
      ext
      simp [ChartToOpenPathComparison.chartOnes, vecMulVec]
    rw [e]
    exact rank_vecMulVec_le _ _
  let c := 3 / (2 * Q)
  have h₁ : (c • (L * J * L)).rank ≤ 1 := by
    rw [← Matrix.smul_mul, ← Matrix.smul_mul]
    exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hj)
  have h₂ : (c • (J * (L * L))).rank ≤ 1 := by
    rw [← Matrix.mul_smul]
    exact (rank_mul_le_left _ _).trans hj
  have h₃ : (c • (B * J)).rank ≤ 1 := by
    rw [← Matrix.smul_mul]
    exact (rank_mul_le_right _ _).trans hj
  rw [unsigned_sandwich hq, add_sub_cancel_left, smul_sub, smul_sub]
  exact (subRank _ _).trans (add_le_add ((subRank _ _).trans (add_le_add h₁ h₂)) h₃)

private lemma rotateTrace (A M : ChartMat K) : normTrace (A * M) = normTrace (M * A) := by
  rw [normTrace, trace_mul_comm]
  rfl

theorem bothEdges_trace (b : ℝ) (s : Centered) :
    evaluate K (.bothEdges b s) = normTrace (D K s * (L * opBb K b * L)) := by
  rw [evaluate, sandwich, ← Matrix.mul_assoc, ← Matrix.mul_assoc, rotateTrace,
    ← Matrix.mul_assoc, rotateTrace]
  simp only [Matrix.mul_assoc]

theorem bothEdges_affine (b : ℝ) (s : Centered) :
    evaluate K (.bothEdges b s) = (1 - b) * evaluate K (.bothEdges 0 s) +
      b * evaluate K (.bothEdges 1 s) := by
  simp [evaluate, opBb, Matrix.add_mul, normTrace_add', normTrace_smul']

theorem leftEdge_eq_rightEdge (hq : Fintype.card K % 4 = 1) (b : ℝ) (p s : Centered) :
    evaluate K (.leftEdge b p s) = evaluate K (.rightEdge b p s) := by
  have hs : (sandwich K s).IsSymm := by
    rw [IsSymm, sandwich, transpose_mul, transpose_mul, (localX_isSymm hq).eq,
      show (D K s)ᵀ = D K s from Matrix.diagonal_transpose _, Matrix.mul_assoc]
  rw [evaluate, evaluate, normTrace, ← trace_transpose, transpose_mul, transpose_mul,
    hs.eq, (opBb_isSymm hq b).eq, show (D K p)ᵀ = D K p from Matrix.diagonal_transpose _,
    ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
  rfl

def cubicTrace (K : Type) [Field K] [Fintype K] [DecidableEq K] (p s : Centered) :=
  normTrace (D K p * localX K * D K s * localX K ^ 3)

theorem abs_leftEdge_zero_sub_le (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (p s : Centered) :
    |evaluate K (.leftEdge 0 p s) - cubicTrace K p s| ≤
      fourCost p s 1 / Real.sqrt Q := by
  have h := four_estimate hq h13 p s 1
  rw [value, value, pairing, pairing, D_one, Matrix.mul_one, Matrix.mul_one, twoMean,
    s.property, mul_zero, mul_zero, mul_zero, sub_zero] at h
  rw [leftEdge_eq_rightEdge hq, evaluate, abs_sub_comm]
  simpa only [cubicTrace, sandwich, D_one, Matrix.mul_one, pow_succ, pow_zero,
    Matrix.one_mul, Matrix.mul_assoc] using h

private lemma unsigned_trace (hq : Fintype.card K % 4 = 1) (s : Centered) :
    evaluate K (.bothEdges 0 s) = evaluate K (.singleMarkPair 0 0 s) +
      (3 / (2 * Q) * pairing 1 (sandwich K s) 1 J -
        3 / (2 * Q) * pairing 1 (L * L) s J - 3 / (2 * Q) * pairing s B 1 J) := by
  have hz : normTrace (D K s * B) = 0 := by
    simpa only [unsigned, D_one, Matrix.mul_one] using trace_DBD (K := K) 0 s 1
  have hx : normTrace (D K s * (L * J * L)) = normTrace (sandwich K s * J) := by
    rw [← Matrix.mul_assoc, rotateTrace, sandwich]
    simp only [Matrix.mul_assoc]
  have hj : normTrace (D K s * (J * (L * L))) = normTrace (L * L * D K s * J) := by
    rw [← Matrix.mul_assoc, rotateTrace]
    simp only [Matrix.mul_assoc]
  rw [bothEdges_trace, unsigned, unsigned_sandwich hq, evaluate, unsigned]
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, normTrace_add',
    normTrace_smul', hz, mul_zero, add_zero, pairing, D_one, Matrix.one_mul, Matrix.mul_one]
  have subTrace (A M : ChartMat K) : normTrace (A - M) = normTrace A - normTrace M := by
    rw [normTrace, trace_sub, sub_div]; rfl
  rw [subTrace, subTrace, hx, hj]
  simp only [Matrix.mul_assoc]
  ring

private lemma onesBound (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (p r : Polynomial ℝ) {A : ChartMat K} {R : ℝ} (ha : matOpNormLe A R) :
    |pairing p A r J| ≤ R * pairScale p r := by
  rw [pair_dot _ _ _ _ A 1 (by simp [ChartToOpenPathComparison.chartOnes]), one_mul,
    abs_div, Nat.abs_cast]
  exact dot_bound hq h13 p r ha

/-- Before estimating the single marked pair the trace error is of order one over q. -/
theorem abs_bothEdges_zero_sub_le (hq : Fintype.card K % 4 = 1)
    (h13 : 13 ≤ Fintype.card K) (s : Centered) :
    |evaluate K (.bothEdges 0 s) - evaluate K (.singleMarkPair 0 0 s)| ≤
      3 / (2 * Q) * ((sandwich_bound s).choose * pairScale 1 1 +
        1 * 1 * pairScale 1 s + 3 * pairScale s 1) := by
  have hx := matOpNormLe_localX hq
  rw [unsigned_trace hq, add_sub_cancel_left, ← mul_sub, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 3 / (2 * Q))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
    (onesBound hq h13 1 1 ((sandwich_bound s).choose_spec K hq))
    (onesBound hq h13 1 s (matOpNormLe_mul hx hx))))
    (onesBound hq h13 s 1 (matOpNormLe_opB0 hq)))

def bothEdgesCost (s : Centered) : ℝ :=
  singleMarkPairCost 0 0 s + (2 * (sandwich_bound s).choose * pairScale 1 1 +
    2 * (1 * 1) * pairScale 1 s + 2 * 3 * pairScale s 1)

theorem abs_bothEdges_zero_le (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (s : Centered) : |evaluate K (.bothEdges 0 s)| ≤ bothEdgesCost s / Real.sqrt Q := by
  have hx := matOpNormLe_localX hq
  rw [unsigned_trace hq, bothEdgesCost, add_div, add_div, add_div]
  exact (abs_add_le _ _).trans (add_le_add (abs_singleMarkPair_le hq h13 0 0 s)
    ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
      (rank_bound hq h13 1 1 ((sandwich_bound s).choose_spec K hq))
      (rank_bound hq h13 1 s (matOpNormLe_mul hx hx))))
      (rank_bound hq h13 s 1 (matOpNormLe_opB0 hq)))))

local notation "χ" => quadraticChar K

theorem signed_diag (hq : Fintype.card K % 4 = 1) (z : localSet K) :
    (L * opB1 K * L) z z = (∑ x : localSet K, ∑ y : localSet K,
      (χ (z.val - x.val) : ℝ) * χ (z.val - y.val) * χ (x.val - y.val) * B x y) / Q := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Matrix.transpose_apply L z y, (localX_isSymm hq).eq]
  simp only [localX, projU, opB1, of_apply, Matrix.smul_apply, smul_eq_mul,
    projConfR_some_some hq]
  conv_rhs => rw [← Real.sq_sqrt (by positivity : 0 ≤ Q)]
  ring

theorem bothEdges_one_trace (s : Centered) :
    evaluate K (.bothEdges 1 s) = (∑ z : localSet K,
      s.val.eval (vertexV K z) * (L * opB1 K * L) z z) / Fintype.card (localSet K) := by
  rw [bothEdges_trace, show opBb K 1 = opB1 K by simp [opBb]]
  simp only [normTrace, Matrix.trace, diag_apply, D, diagonal_mul]

/-- The unweighted mean of the signed diagonal has square-root cancellation. -/
theorem abs_signed_mean_le (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K) :
    |normTrace (L * opB1 K * L)| ≤ (2 * markedNorm 1 * pairScale 1 1 + 22) / Real.sqrt Q := by
  have ht := mark_two_estimate hq h13 1 1 1
  rw [markRest_one, value, pairing, sandwich, D_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_one, show opBb K 1 = opB1 K by simp [opBb]] at ht
  have hm : markMain 1 0 1 1 = 0 := by norm_num [markMain, sameWeight]
  have hc : markCost 1 0 1 1 = 0 := by norm_num [markCost, sameWeight]
  rw [hm, hc, zero_add, sub_zero, show crossWeight 1 0 = 1 by norm_num [crossWeight],
    one_mul] at ht
  have hp : |normTrace (B * opB1 K)| ≤ 22 / Real.sqrt Q := by
    rw [normTrace, Matrix.trace]
    exact averageBound hq h13 _ (abs_opB0_mul_opB1_diag_le hq h13)
  rw [Matrix.mul_assoc, rotateTrace, Matrix.mul_assoc, add_div]
  exact (abs_le.mpr ⟨by linarith [(abs_le.mp ht).1, (abs_le.mp hp).1],
    by linarith [(abs_le.mp ht).2, (abs_le.mp hp).2]⟩)

/-- The signed trace left after commuting the two operators. -/
def signedRemainder (K : Type) [Field K] [Fintype K] [DecidableEq K] (s : Centered) :=
  normTrace (D K s * ((localX K * opB1 K - opB1 K * localX K) * localX K))

theorem abs_bothEdges_one_sub_le (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (s : Centered) :
    |evaluate K (.bothEdges 1 s) - signedRemainder K s| ≤
      (singleMarkPairCost 1 0 s + 2 * markedNorm 1 * pairScale s 1) / Real.sqrt Q := by
  have subTrace (A M : ChartMat K) : normTrace (A - M) = normTrace A - normTrace M := by
    rw [normTrace, trace_sub, sub_div]; rfl
  have hz : normTrace (D K s * opBb K 1) = 0 := by
    simpa only [D_one, Matrix.mul_one] using trace_DBD (K := K) 1 s 1
  have he : evaluate K (.singleMarkPair 1 0 s) =
      normTrace (D K s * opBb K 1 * (L * L)) + 3 / (2 * Q) * pairing s (opBb K 1) 1 J := by
    simp only [evaluate, unsigned, opB0_eq_localX_sq hq, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_one, normTrace_add', normTrace_smul', hz, mul_zero, add_zero, pairing, D_one]
  rw [bothEdges_trace, signedRemainder, ← show opBb K 1 = opB1 K by simp [opBb],
    Matrix.sub_mul, Matrix.mul_sub, subTrace, sub_sub_cancel, Matrix.mul_assoc (opBb K 1),
    ← Matrix.mul_assoc, eq_sub_iff_add_eq.mpr he.symm, add_div]
  exact (abs_sub _ _).trans (add_le_add (abs_singleMarkPair_le hq h13 1 0 s)
    (rank_bound hq h13 s 1 (matOpNormLe_opBb hq 1)))

/-- A uniform bound on the diagonal discrepancy suffices for any centered weight. -/
theorem abs_bothEdges_one_of_diag (hq : Fintype.card K % 4 = 1)
    (h13 : 13 ≤ Fintype.card K) (s : Centered) {c : ℝ}
    (hd : ∀ z, |(L * opB1 K * L) z z| ≤ c / Real.sqrt Q) :
    |evaluate K (.bothEdges 1 s)| ≤ markMax s * c / Real.sqrt Q := by
  rw [bothEdges_one_trace, mul_div_assoc]
  apply averageBound hq h13
  intro x
  rw [abs_mul]
  have hp := Row12SingleMarkPairCancellationPush.abs_eval_le_markMax s
    (show |vertexV K x| ≤ 2 from abs_torusVertexV_le_two hq (localToUnit x))
  exact mul_le_mul hp (hd x) (abs_nonneg _) ((abs_nonneg _).trans hp)

section Limits

variable (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]

theorem tendsto_bothEdges_zero (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hgrow : Tendsto (fun n => Fintype.card (F n)) atTop atTop) (s : Centered) :
    Tendsto (fun n => evaluate (F n) (.bothEdges 0 s)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => Real.sqrt (Fintype.card (F n))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hgrow)
  refine squeeze_zero_norm' ?_ (ht.const_div_atTop (bothEdgesCost s))
  filter_upwards [hgrow.eventually (eventually_ge_atTop 13)] with n hn
  rw [Real.norm_eq_abs]
  exact abs_bothEdges_zero_le (hq n) hn s

theorem tendsto_bothEdges_one_iff (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hgrow : Tendsto (fun n => Fintype.card (F n)) atTop atTop) (s : Centered) :
    Tendsto (fun n => evaluate (F n) (.bothEdges 1 s)) atTop (𝓝 0) ↔
      Tendsto (fun n => signedRemainder (F n) s) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => Real.sqrt (Fintype.card (F n))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hgrow)
  have hd : Tendsto (fun n => evaluate (F n) (.bothEdges 1 s) - signedRemainder (F n) s)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (ht.const_div_atTop
      (singleMarkPairCost 1 0 s + 2 * markedNorm 1 * pairScale s 1))
    filter_upwards [hgrow.eventually (eventually_ge_atTop 13)] with n hn
    rw [Real.norm_eq_abs]
    exact abs_bothEdges_one_sub_le (hq n) hn s
  constructor
  · intro h
    simpa only [sub_sub_cancel, sub_zero] using h.sub hd
  · intro h
    simpa only [sub_add_cancel, add_zero] using hd.add h

def Vanishes (w : CenteredWord) : Prop :=
  Tendsto (fun n => evaluate (F n) w) atTop (𝓝 0)

/-- Only the signed endpoint is needed for two boundary edges. -/
structure PostWave60ECancellation : Prop where
  triangle : ∀ p r s, Vanishes F (.triangle p r s)
  four : ∀ p t r s, Vanishes F (.four p t r s)
  markedTwo : ∀ b p r s, Vanishes F (.markedTwo b p r s)
  leftEdge : ∀ b p s, Vanishes F (.leftEdge b p s)
  signed : ∀ s, Vanishes F (.bothEdges 1 s)

theorem cancellation_of_postWave60ECancellation (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hgrow : Tendsto (fun n => Fintype.card (F n)) atTop atTop)
    (h : PostWave60ECancellation F) : Cancellation F := by
  apply cancellation_of_postWave59JCancellation F hq hgrow
  intro w hs hu hm
  cases w with
  | signedPair => exact (hs rfl).elim
  | singleMarkPair b c p => exact (hu b c p rfl).elim
  | marked b c p r => exact (hm b c p r rfl).elim
  | triangle p r s => exact h.triangle p r s
  | four p t r s => exact h.four p t r s
  | markedTwo b p r s => exact h.markedTwo b p r s
  | leftEdge b p s => exact h.leftEdge b p s
  | rightEdge b p s =>
    exact Tendsto.congr' (Eventually.of_forall fun n => leftEdge_eq_rightEdge (hq n) b p s)
      (h.leftEdge b p s)
  | bothEdges b s =>
    have ht := ((tendsto_bothEdges_zero F hq hgrow s).const_mul (1 - b)).add
      (Tendsto.const_mul b (h.signed s))
    rw [mul_zero, mul_zero, add_zero] at ht
    exact ht.congr' (Eventually.of_forall fun _ => (bothEdges_affine b s).symm)

theorem centered_limsup_of_postWave60ECancellation (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hgrow : Tendsto (fun n => Fintype.card (F n)) atTop atTop)
    (h : PostWave60ECancellation F) (b : ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ (G : ChebMat4) (δ : ℝ), 0 ≤ δ → δ ≤ 1 → Approximates G δ →
      (∀ i j, G i j = G j i) →
      limsup (fun n => |normTrace (chartCompressed (K := F n) chartShift b ^ 2) -
        (knownSquare G + centeredCorrection b G)|) atTop ≤ 2 * r * (64 * δ) :=
  centered_limsup F hq hgrow (cancellation_of_postWave60ECancellation F hq hgrow h) b

end Limits

end Paley.FreeProb.Row12BothEdgesCancellationPush

end
