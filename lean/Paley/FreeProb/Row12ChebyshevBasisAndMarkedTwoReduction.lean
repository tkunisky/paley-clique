/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Row12BothEdgesCancellation
import all Paley.FreeProb.Row12CenteredCycleExpansion
import all Paley.FreeProb.Row12GrowingShiftedMomentsBridge
import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Row12ChebyshevBasisAndMarkedTwoReductionPush

open Paley.Spectral Paley.Quartet Matrix Filter Topology
open Row12CenteredCycleExpansionPush Row12GrowingShiftedMomentsBridge
open Row12SingleMarkPairCancellationPush Row12MarkedPairCancellationPush
open Row12SecondMomentPush Row12FromOpenWordBridge ChartToOpenPathComparison
open FiveFaceCliqueBridge TwoCopiesRowLimitBridge Row12TwoCopyOperatorBridge
open Row12SpectralTailAndAnchorBridge Row12IndependentMarkBridge Row12DistinctTripleRepair
open CliqueFrameArithmeticBridge QuartetFreeMoments Row10AndRow7OpenWordBridge
open Row12BothEdgesCancellationPush Polynomial AmalgamatedCentering

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

local notation "Q" => (Fintype.card K : ℝ)
local notation "L" => localX K

theorem twoVertex_eq (hq : Fintype.card K % 4 = 1) (f g : ℝ[X]) :
    normTrace (D K f * L * D K g * L) =
      (localSet K).card / Q * (normTrace (D K f) * normTrace (D K g)) -
        1 / Q * normTrace (D K (f * g)) := by
  simp only [D, normTrace_diag_X_diag_X hq, eval_mul, one_div]

theorem abs_twoVertex_le (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (f : ℝ[X]) (r : Centered) :
    |normTrace (D K f * L * D K r * L)| ≤ pairErr f r / Real.sqrt Q := by
  simpa only [r.property, mul_zero, sub_zero] using abs_trace_DXDX hq h13 f r

theorem leftEdge_affine (b : ℝ) (p s : Centered) :
    evaluate K (.leftEdge b p s) = (1 - b) * evaluate K (.leftEdge 0 p s) +
      b * evaluate K (.leftEdge 1 p s) := by
  simp [evaluate, opBb, Matrix.mul_add, normTrace_add', normTrace_smul']

theorem markedTwo_affine (b : ℝ) (p r s : Centered) :
    evaluate K (.markedTwo b p r s) = (1 - b) * evaluate K (.markedTwo 0 p r s) +
      b * evaluate K (.markedTwo 1 p r s) := by
  simp [evaluate, value, pairing, opBb, Matrix.mul_add, Matrix.add_mul, normTrace_add',
    normTrace_smul']

def quadThree (K : Type) [Field K] [Fintype K] [DecidableEq K] (p r s : Centered) :=
  normTrace (D K p * localX K * D K r * localX K * D K s * localX K ^ 2)

/-- The first two arguments of the marked word are the endpoints of its marked edge.
The third argument lies between them on the two ordinary edges. -/
theorem abs_markedTwo_zero_sub_quadThree_le (hq : Fintype.card K % 4 = 1)
    (h13 : 13 ≤ Fintype.card K) (p r s : Centered) :
    |evaluate K (.markedTwo 0 p s r) - quadThree K p r s| ≤ fourCost p r s / Real.sqrt Q := by
  have h := four_estimate hq h13 p r s
  rw [twoMean, r.property, mul_zero, mul_zero, mul_zero, sub_zero, abs_sub_comm] at h
  simpa only [evaluate, value, pairing, sandwich, D_one, Matrix.mul_one, quadThree, sq,
    Matrix.mul_assoc] using h

private lemma symSand (hq : Fintype.card K % 4 = 1) (s : ℝ[X]) :
    (sandwich K s).IsSymm := by
  rw [IsSymm, sandwich, transpose_mul, transpose_mul, (localX_isSymm hq).eq,
    show (D K s)ᵀ = D K s from Matrix.diagonal_transpose _, Matrix.mul_assoc]

/-- Restoring the missing scalar term leaves only the all-ones correction. -/
theorem abs_markedTwo_rank_le (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (p r s : Centered) :
    |evaluate K (.markedTwo 0 p s r) - quadThree K p r s +
      (1 / 4 - 3 / (4 * Q)) * normTrace (D K (s.val * p.val) * L * D K r * L)| ≤
      3 / (2 * Q) * ((sandwich_bound r).choose * pairScale p s) := by
  let J := ChartToOpenPathComparison.chartOnes K
  have hj : |pairing p (sandwich K r) s J| ≤ (sandwich_bound r).choose * pairScale p s := by
    rw [pair_dot _ _ _ _ (sandwich K r) 1 (by simp [J, ChartToOpenPathComparison.chartOnes]),
      one_mul, abs_div, Nat.abs_cast]
    exact dot_bound hq h13 p s ((sandwich_bound r).choose_spec K hq)
  have ht : normTrace (D K p * sandwich K r * D K s) =
      normTrace (D K (s.val * p.val) * L * D K r * L) := by
    rw [Row12GrowingShiftedMomentsBridge.rotate, ← Matrix.mul_assoc, D_mul]
    simp only [sandwich, Matrix.mul_assoc]
  have hu : pairing p (sandwich K r) s (L * L) = quadThree K p r s := by
    simp only [quadThree, pairing, sandwich, sq, Matrix.mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ 3 / (2 * Q)))
  rw [← abs_of_nonneg (by positivity : 0 ≤ 3 / (2 * Q)), ← abs_mul]
  apply le_of_eq
  congr 1
  rw [evaluate, value, show opBb K 0 = opB0 K by simp [opBb],
    pair_symm p s (opB0_isSymm hq) (symSand hq r), ← hu, ← ht]
  simp only [pairing, opB0_eq_localX_sq hq, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
    normTrace_add', normTrace_smul', J]
  ring

private lemma flipPair (p r : ℝ[X]) {A B : ChartMat K} (ha : A.IsSymm) (hb : B.IsSymm) :
    pairing p A r B = pairing r A p B := by
  rw [pair_symm p r ha hb, pairing, pairing, Matrix.mul_assoc _ (D K r),
    Row12GrowingShiftedMomentsBridge.rotate]
  simp only [Matrix.mul_assoc]

theorem cubicTrace_comm (hq : Fintype.card K % 4 = 1) (p s : Centered) :
    cubicTrace K p s = cubicTrace K s p :=
  flipPair p s (localX_isSymm hq) ((localX_isSymm hq).pow 3)

theorem quadThree_rev (hq : Fintype.card K % 4 = 1) (p r s : Centered) :
    quadThree K p r s = quadThree K s r p := by
  simpa only [quadThree, pairing, sandwich, Matrix.mul_assoc] using
    flipPair p s (symSand hq r) ((localX_isSymm hq).pow 2)

theorem markedTwo_rev (hq : Fintype.card K % 4 = 1) (b : ℝ) (p r s : Centered) :
    evaluate K (.markedTwo b p r s) = evaluate K (.markedTwo b r p s) :=
  flipPair p r (opBb_isSymm hq b) (symSand hq s)

theorem triangle_cycle (p r s : Centered) :
    evaluate K (.triangle p r s) = evaluate K (.triangle r s p) := by
  rw [evaluate, value, pairing, Matrix.mul_assoc _ (D K r),
    Row12GrowingShiftedMomentsBridge.rotate]
  simp only [evaluate, value, pairing, sandwich, Matrix.mul_assoc]

theorem triangle_rev (hq : Fintype.card K % 4 = 1) (p r s : Centered) :
    evaluate K (.triangle p r s) = evaluate K (.triangle s r p) := by
  rw [triangle_cycle s r p]
  exact flipPair p r (localX_isSymm hq) (symSand hq s)

theorem four_cycle (p t r s : Centered) :
    evaluate K (.four p t r s) = evaluate K (.four t r s p) := by
  simp only [evaluate, value, pairing, sandwich, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc,
    Row12GrowingShiftedMomentsBridge.rotate]
  simp only [Matrix.mul_assoc]

theorem four_rev (hq : Fintype.card K % 4 = 1) (p t r s : Centered) :
    evaluate K (.four p t r s) = evaluate K (.four s r t p) := by
  rw [four_cycle s r t p]
  exact flipPair p r (symSand hq t) (symSand hq s)

def chebUPoly (m : ℕ) : ℝ[X] := (exists_monic_chebU_half m).choose

theorem chebUPoly_degree (m : ℕ) : (chebUPoly m).natDegree = m :=
  (exists_monic_chebU_half m).choose_spec.2.1

theorem chebUPoly_monic (m : ℕ) : (chebUPoly m).Monic :=
  (exists_monic_chebU_half m).choose_spec.1

theorem chebUPoly_eval (m : ℕ) (t : ℝ) : (chebUPoly m).eval t = chebUHalf m t :=
  (exists_monic_chebU_half m).choose_spec.2.2 t

theorem chebUPoly_zero : chebUPoly 0 = 1 := by
  apply Polynomial.funext
  simp [chebUPoly_eval, chebUHalf]

theorem chebUPoly_one : chebUPoly 1 = X := by
  apply Polynomial.funext
  intro t
  simp [chebUPoly_eval, chebUHalf, Chebyshev.U_one]
  ring

theorem chebUPoly_add_two (m : ℕ) :
    chebUPoly (m + 2) = X * chebUPoly (m + 1) - chebUPoly m := by
  apply Polynomial.funext
  intro t
  simp only [eval_sub, eval_mul, eval_X, chebUPoly_eval, chebUHalf, Nat.cast_add,
    Nat.cast_ofNat, Nat.cast_one, Chebyshev.U_add_two, eval_ofNat]
  ring

private lemma meanScale (c : ℝ) (p : ℝ[X]) : mean (c • p) = c * mean p := by
  apply tendsto_nhds_unique (trace_limit _)
  simp only [D_smul, normTrace_smul']
  exact (trace_limit p).const_mul c

theorem mean_chebUPoly_succ (m : ℕ) : mean (chebUPoly (m + 1)) = 0 := by
  apply tendsto_nhds_unique (trace_limit _)
  have ht : Tendsto (fun n : ℕ => Real.sqrt (Fintype.card (P n))) atTop atTop := by
    simp only [P, ZMod.card]
    exact Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp primeModFourSeq_tendsto_atTop)
  let l : List (ℝ × ℕ) := [(1, m + 2)]
  refine squeeze_zero_norm' ?_ (ht.const_div_atTop (chebListErr l))
  refine Eventually.of_forall fun n => ?_
  have h := abs_normTrace_evalChebList_sub_le (sizes n).1 (sizes n).2 l
  have hz : chebListMean l = 0 := by simp [l, chebListMean]
  have he (t : ℝ) : evalChebList l t = (chebUPoly (m + 1)).eval t := by
    simp [l, evalChebList_cons, evalChebList_nil, chebUPoly_eval, chebUHalf]
  rw [Real.norm_eq_abs]
  simpa only [he, hz, sub_zero, D] using h

def centeredCheb (m : ℕ) : Centered := ⟨chebUPoly (m + 1), mean_chebUPoly_succ m⟩

private lemma expansion (n : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ n) :
    ∃ a : ℕ → ℝ, p = C (mean p) + ∑ i ∈ Finset.range n, a i • chebUPoly (i + 1) := by
  induction n generalizing p with
  | zero =>
    refine ⟨0, ?_⟩
    rw [eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hp), mean_C]
    simp
  | succ n ih =>
    let c := p.coeff (n + 1)
    let q := p - c • chebUPoly (n + 1)
    have hq : q.natDegree ≤ n := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro j hj
      rw [show q = p - C c * chebUPoly (n + 1) by rw [← Polynomial.smul_eq_C_mul],
        coeff_sub, coeff_C_mul]
      by_cases e : j = n + 1
      · have h : (chebUPoly (n + 1)).coeff (n + 1) = 1 := by
          simpa only [leadingCoeff, chebUPoly_degree] using (chebUPoly_monic (n + 1)).leadingCoeff
        rw [e, h, mul_one, show p.coeff (n + 1) = c from rfl, sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega),
          coeff_eq_zero_of_natDegree_lt (by rw [chebUPoly_degree]; omega), mul_zero, sub_zero]
    obtain ⟨a, ha⟩ := ih q hq
    have he : q + c • chebUPoly (n + 1) = p := sub_add_cancel _ _
    have hm := congrArg mean he
    rw [mean_add, meanScale, mean_chebUPoly_succ, mul_zero, add_zero] at hm
    refine ⟨Function.update a n c, ?_⟩
    rw [Finset.sum_range_succ, Function.update_self, ← add_assoc, ← hm]
    have hu : ∑ i ∈ Finset.range n, Function.update a n c i • chebUPoly (i + 1) =
        ∑ i ∈ Finset.range n, a i • chebUPoly (i + 1) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.mem_range.mp hi).ne]
    rw [hu, ← ha, he]

theorem chebUPoly_expansion (p : ℝ[X]) :
    ∃ a : ℕ → ℝ, p = C (mean p) +
      ∑ i ∈ Finset.range p.natDegree, a i • chebUPoly (i + 1) :=
  expansion _ p le_rfl

theorem centeredCheb_expansion (p : Centered) :
    ∃ a : ℕ → ℝ, p.val = ∑ i ∈ Finset.range p.val.natDegree, a i • (centeredCheb i).val := by
  simpa only [centeredCheb, p.property, map_zero, zero_add] using chebUPoly_expansion p

private def combine (a : ℝ) (p q : Centered) : Centered :=
  ⟨a • p.val + q.val, by rw [mean_add, meanScale, p.property, q.property, mul_zero, add_zero]⟩

private lemma extendLimit {W : Centered → ℕ → ℝ}
    (lin : ∀ a p q n, W (combine a p q) n = a * W p n + W q n)
    (basis : ∀ i, Tendsto (W (centeredCheb i)) atTop (𝓝 0)) (p : Centered) :
    Tendsto (W p) atTop (𝓝 0) := by
  obtain ⟨a, ha⟩ := centeredCheb_expansion p
  suffices ∀ k : ℕ, ∀ q : Centered,
      q.val = ∑ i ∈ Finset.range k, a i • (centeredCheb i).val →
      Tendsto (W q) atTop (𝓝 0) from this _ p ha
  intro k
  induction k with
  | zero =>
    intro q h
    simp only [Finset.range_zero, Finset.sum_empty] at h
    have he : combine 1 q q = q := Subtype.ext (by simp [combine, h])
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    have ht := lin 1 q q n
    rw [he, one_mul] at ht
    linarith
  | succ k ih =>
    intro q h
    rw [Finset.sum_range_succ, add_comm] at h
    let u : Centered := combine (-a k) (centeredCheb k) q
    have hu : u.val = ∑ i ∈ Finset.range k, a i • (centeredCheb i).val := by
      simp only [u, combine, neg_smul, h, neg_add_cancel_left]
    have he : combine (a k) (centeredCheb k) u = q :=
      Subtype.ext (by simp [u, combine])
    have ht := ((basis k).const_mul (a k)).add (ih u hu)
    rw [mul_zero, add_zero] at ht
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    exact (lin (a k) (centeredCheb k) u n).symm.trans (by rw [he])

section Limits

variable (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]

omit [∀ n, Field (F n)] [∀ n, DecidableEq (F n)] in
private lemma decay (hgrow : Tendsto (fun n => Fintype.card (F n)) atTop atTop)
    {u : ℕ → ℝ} (c : ℝ)
    (h : ∀ n, 13 ≤ Fintype.card (F n) → |u n| ≤ c / Real.sqrt (Fintype.card (F n))) :
    Tendsto u atTop (𝓝 0) := by
  have ht : Tendsto (fun n => Real.sqrt (Fintype.card (F n))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hgrow)
  refine squeeze_zero_norm' ?_ (ht.const_div_atTop c)
  filter_upwards [hgrow.eventually (eventually_ge_atTop 13)] with n hn
  rw [Real.norm_eq_abs]
  exact h n hn

theorem tendsto_twoVertex (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hgrow : Tendsto (fun n => Fintype.card (F n)) atTop atTop) (f : ℝ[X]) (r : Centered) :
    Tendsto (fun n => normTrace (D (F n) f * localX (F n) * D (F n) r * localX (F n)))
      atTop (𝓝 0) :=
  decay F hgrow (pairErr f r) fun n hn => abs_twoVertex_le (hq n) hn f r

theorem tendsto_markedTwo_zero_iff_quadThree (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hgrow : Tendsto (fun n => Fintype.card (F n)) atTop atTop) (p r s : Centered) :
    Vanishes F (.markedTwo 0 p s r) ↔
      Tendsto (fun n => quadThree (F n) p r s) atTop (𝓝 0) := by
  have hd : Tendsto (fun n => evaluate (F n) (.markedTwo 0 p s r) - quadThree (F n) p r s)
      atTop (𝓝 0) := decay F hgrow (fourCost p r s) fun n hn =>
    abs_markedTwo_zero_sub_quadThree_le (hq n) hn p r s
  unfold Vanishes
  constructor
  · intro h
    simpa only [sub_sub_cancel, sub_zero] using h.sub hd
  · intro h
    simpa only [sub_add_cancel, add_zero] using hd.add h

structure ChebyshevBasisCancellation : Prop where
  bothEdgesOne : ∀ i, Vanishes F (.bothEdges 1 (centeredCheb i))
  cubic : ∀ i j, Tendsto (fun n => cubicTrace (F n) (centeredCheb i) (centeredCheb j))
    atTop (𝓝 0)
  leftEdgeOne : ∀ i j, Vanishes F (.leftEdge 1 (centeredCheb i) (centeredCheb j))
  quadThree : ∀ i j k, Tendsto (fun n =>
    quadThree (F n) (centeredCheb i) (centeredCheb j) (centeredCheb k)) atTop (𝓝 0)
  markedTwoOne : ∀ i j k,
    Vanishes F (.markedTwo 1 (centeredCheb i) (centeredCheb j) (centeredCheb k))
  triangle : ∀ i j k,
    Vanishes F (.triangle (centeredCheb i) (centeredCheb j) (centeredCheb k))
  four : ∀ i j k l,
    Vanishes F (.four (centeredCheb i) (centeredCheb j) (centeredCheb k) (centeredCheb l))

private lemma affineLimit {w : ℝ → CenteredWord} (b : ℝ)
    (he : ∀ n, evaluate (F n) (w b) =
      (1 - b) * evaluate (F n) (w 0) + b * evaluate (F n) (w 1))
    (h₀ : Vanishes F (w 0)) (h₁ : Vanishes F (w 1)) : Vanishes F (w b) := by
  unfold Vanishes at *
  have h := (h₀.const_mul (1 - b)).add (h₁.const_mul b)
  rw [mul_zero, mul_zero, add_zero] at h
  exact h.congr' (Eventually.of_forall fun n => (he n).symm)

local macro "extend_slot " x:ident : tactic =>
  `(tactic| (
    revert $x
    apply extendLimit
    · intro a p q n
      simp only [evaluate, value, pairing, sandwich, combine, D_add, D_smul, Matrix.mul_add,
        Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, normTrace_add', normTrace_smul']
    intro))

theorem postWave60ECancellation_of_chebyshevBasisCancellation
    (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hgrow : Tendsto (fun n => Fintype.card (F n)) atTop atTop)
    (h : ChebyshevBasisCancellation F) : PostWave60ECancellation F := by
  constructor
  · unfold Vanishes
    intro u v w
    extend_slot u
    extend_slot v
    extend_slot w
    exact h.triangle _ _ _
  · unfold Vanishes
    intro u v w z
    extend_slot u
    extend_slot v
    extend_slot w
    extend_slot z
    exact h.four _ _ _ _
  · intro b
    unfold Vanishes
    intro u v w
    extend_slot u
    extend_slot v
    extend_slot w
    rename_i i j k
    refine affineLimit F (w := fun c =>
      .markedTwo c (centeredCheb i) (centeredCheb j) (centeredCheb k)) b
      (fun _ => markedTwo_affine _ _ _ _) ?_ (h.markedTwoOne i j k)
    exact (tendsto_markedTwo_zero_iff_quadThree F hq hgrow _ _ _).mpr (h.quadThree i k j)
  · intro b
    unfold Vanishes
    intro u v
    extend_slot u
    extend_slot v
    rename_i i j
    let p := centeredCheb i
    let s := centeredCheb j
    refine affineLimit F (w := fun c => .leftEdge c p s) b
      (fun _ => leftEdge_affine _ _ _) ?_ (h.leftEdgeOne i j)
    have hd : Tendsto (fun n => evaluate (F n) (.leftEdge 0 p s) - cubicTrace (F n) p s)
        atTop (𝓝 0) := decay F hgrow (fourCost p s 1) fun n hn =>
      abs_leftEdge_zero_sub_le (hq n) hn p s
    unfold Vanishes
    simpa only [p, s, sub_add_cancel, add_zero] using hd.add (h.cubic i j)
  · unfold Vanishes
    intro u
    extend_slot u
    exact h.bothEdgesOne _

theorem cancellation_of_chebyshevBasisCancellation (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hgrow : Tendsto (fun n => Fintype.card (F n)) atTop atTop)
    (h : ChebyshevBasisCancellation F) : Cancellation F :=
  cancellation_of_postWave60ECancellation F hq hgrow
    (postWave60ECancellation_of_chebyshevBasisCancellation F hq hgrow h)

theorem centered_limsup_of_chebyshevBasisCancellation (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hgrow : Tendsto (fun n => Fintype.card (F n)) atTop atTop)
    (h : ChebyshevBasisCancellation F) (b : ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ (G : ChebMat4) (δ : ℝ), 0 ≤ δ → δ ≤ 1 → Approximates G δ →
      (∀ i j, G i j = G j i) →
      limsup (fun n => |normTrace (chartCompressed (K := F n) chartShift b ^ 2) -
        (knownSquare G + centeredCorrection b G)|) atTop ≤ 2 * r * (64 * δ) :=
  centered_limsup F hq hgrow (cancellation_of_chebyshevBasisCancellation F hq hgrow h) b

end Limits

end Paley.FreeProb.Row12ChebyshevBasisAndMarkedTwoReductionPush

end
