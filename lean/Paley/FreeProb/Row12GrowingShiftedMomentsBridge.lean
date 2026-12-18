/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Row12SecondMoment
public import Paley.FreeProb.Rows9And11PhysicalVariance
import all Paley.FreeProb.Row12SecondMoment
import Mathlib.Tactic

/-!
# Growing shifted moments for Row 12

The lift may depend on the field, since even the constant correction in the
unmarked pair operator depends on the field size. We keep the model evaluation
and the arithmetic discrepancy on the same lift.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Row12GrowingShiftedMomentsBridge

open Row12FromOpenWordBridge Row12SecondMomentPush
open Finset Filter Matrix Topology
open Paley.Tree Paley.FreeProb.FiveFaceCliqueBridge Paley.FreeProb.TwoCopiesRowLimitBridge
open Paley.FreeProb.Row12TwoCopyOperatorBridge Paley.FreeProb.Row12SpectralTailAndAnchorBridge
open Paley.FreeProb.Row12IndependentMarkBridge Paley.FreeProb.Row12DistinctTripleRepair
open Paley.FreeProb.CliqueFrameArithmeticBridge Paley.FreeProb.ChartToOpenPathComparison
open Paley.FreeProb.Row10AndRow7OpenWordBridge Paley.FreeProb.AmalgamatedCentering
open Paley.FreeProb.Row5DetAndAltOpenPaths Paley.FreeProb.Row5PunctureAndRuleCombinatorics
open Paley.Arithmetic.AppendixAAdmissible

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

private theorem normSum {α ι : Type} [Fintype α] [Fintype ι]
    {A : α → Matrix ι ι ℝ} {r : α → ℝ} (h : ∀ i, Quartet.matOpNormLe (A i) (r i)) :
    Quartet.matOpNormLe (∑ i, A i) (∑ i, r i) := by
  classical
  generalize (univ : Finset α) = s
  induction s using Finset.induction_on with
  | empty => simp [Quartet.matOpNormLe]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact Quartet.matOpNormLe_add (h i) ih

/-- A single radius works even for nonsymmetric approximants. -/
theorem exists_uniform_radius (b : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
      Fintype.card F % 4 = 1 → ∀ (G : ChebMat4) (δ : ℝ), δ ≤ 1 → Approximates G δ →
        Quartet.matOpNormLe (row12PolyOp F b G) R := by
  obtain ⟨H, -, hh⟩ := exists_chebMat4_approx (δ := 1) one_pos
  let r := fun i j => (frameColTWord i).opNorm b b * 2 * (frameColWord j).opNorm b b
  have hr (i j) : 0 ≤ r i j :=
    mul_nonneg (mul_nonneg (opNorm_nonneg b b _) (by norm_num))
      (opNorm_nonneg b b _)
  refine ⟨(row12PolyWord H).opNorm b b + ∑ i, ∑ j, r i j,
    add_nonneg (opNorm_nonneg b b _) (sum_nonneg fun i _ =>
      sum_nonneg fun j _ => hr i j), ?_⟩
  intro F _ _ _ hq G δ hd hg
  obtain ⟨_, -, -, hn⟩ := PolyWord.exists_localOpenLift b b hq (row12PolyWord H)
  rw [chartWordMat_row12PolyWord hq] at hn
  rw [← sub_sub_cancel (row12PolyOp F b H) (row12PolyOp F b G)]
  apply Quartet.matOpNormLe_sub hn
  rw [row12PolyOp, row12PolyOp, row12Op_sub_eq, row12CompressedLHS_eq hq]
  refine normSum fun i => normSum fun j => ?_
  obtain ⟨_, -, -, hi⟩ := PolyWord.exists_localOpenLift b b hq (frameColTWord i)
  obtain ⟨_, -, -, hj⟩ := PolyWord.exists_localOpenLift b b hq (frameColWord j)
  rw [chartWordMat_frameColTWord] at hi
  rw [chartWordMat_frameColWord] at hj
  refine Quartet.matOpNormLe_mul (Quartet.matOpNormLe_mul hi
    (Quartet.matOpNormLe_diagonal (by norm_num : (0 : ℝ) ≤ 2) ?_)) hj
  intro x
  have hx : Quartet.vertexV F x ∈ Set.Icc (-2 : ℝ) 2 :=
    abs_le.mp (abs_torusVertexV_le_two hq (localToUnit x))
  rw [Matrix.sub_apply]
  exact (abs_sub_le _ (row12G _ i j) _).trans (by
    rw [abs_sub_comm (row12G _ i j)]
    linarith [hg _ hx i j, hh _ hx i j])

/-- Linear complexity per factor, including the initial identity lift. -/
def pathLength (G : ChebMat4) := 1 + (row12ShiftWord 0 G).cplx

theorem growing_lift (hq : Fintype.card K % 4 = 1) (b M : ℝ) (G : ChebMat4)
    {k : ℕ} (hk : 0 < k) :
    ∃ L : OpenCombo,
      LocalOpenLift hq ((M • (1 : ChartMat K) - row12PolyOp K b G) ^ k) L
        (row12PowRem b M G k) (row12PowNorm b M G k) ∧
      l1Weight L ≤ (row12ShiftWord M G).weight b b ^ k ∧
      ∀ t ∈ L, wordComplexity t.2 ≤ pathLength G * k := by
  obtain ⟨L, hl, hb, -⟩ := exists_row12_shift_pow_lift b M G hq k
  refine ⟨L, hl, hb.1, fun t ht => (hb.2 t ht).2.trans ?_⟩
  rw [pathLength, row12PowCplx, add_mul, one_mul, Nat.mul_comm k]
  omega

theorem rem_exponential (b M : ℝ) (G : ChebMat4) {k : ℕ} (hk : k ≠ 0) :
    row12PowRem b M G k ≤ row12RemBase b M G ^ k := by
  set R := (row12ShiftWord M G).rem b b
  set c := row12ShiftConst b M G
  have hR : 0 ≤ R := rem_nonneg b b _
  have hc : 1 ≤ c := one_le_row12ShiftConst b M G
  have hk2 : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self.le
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hRk : 1 / 2 + k * R ≤ (1 + R) ^ k * 2 ^ k := by
    have h1 : 1 / 2 + k * R ≤ (1 + R) * 2 ^ k := by nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) hk) (by positivity))
  have hrem : row12PowRem b M G k ≤ row12RemBase b M G ^ k := by
    have hck : 0 ≤ c ^ k := by positivity
    calc row12PowRem b M G k = (1 / 2 + k * R) * c ^ k := rfl
      _ ≤ (1 + R) ^ k * 2 ^ k * c ^ k := mul_le_mul_of_nonneg_right hRk hck
      _ = row12RemBase b M G ^ k := by unfold row12RemBase; rw [mul_pow, mul_pow]; ring
  exact hrem

/-- The empty path represents the identity. -/
def identityPart : OpenPath → ℝ
  | [] => 1
  | _ :: _ => 0

/-- A model may also assign a constant part to nonempty, unreduced paths. -/
def mainTerm (p : ℕ) [Fact p.Prime] (model : OpenPath → ℝ) (L : OpenCombo) :=
  torusFactor p * evalLin model L

theorem split_trace (p : ℕ) [Fact p.Prime] (model τ : OpenPath → ℝ) (L : OpenCombo) :
    torusFactor p * evalLin τ L = mainTerm p model L +
      torusFactor p * evalLin (fun w => τ w - model w) L := by
  rw [mainTerm, evalLin_sub, mul_sub]
  ring

/-- Both estimates concern the same expansion at the growing even orders. -/
def PathEstimates (b M e : ℝ) (G : ChebMat4) (model : OpenPath → ℝ) : Prop :=
  ∃ A : ℝ, 1 ≤ A ∧ ∀ T : ℝ, 0 < T → ∃ N : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], N ≤ p → ∀ hp : p % 4 = 1,
      let k := 2 * llExp T (p : ℝ)
      let hq := Row5SineDiagonalization.card_zmod_mod_four p hp
      ∃ L : OpenCombo,
        LocalOpenLift hq ((M • (1 : ChartMat (ZMod p)) - row12PolyOp (ZMod p) b G) ^ k) L
          (row12PowRem b M G k) (row12PowNorm b M G k) ∧
        ComboBound (fun _ => True) L (row12PowWeight b M G k) (row12PowCplx G k) ∧
        mainTerm p model L ≤ e ^ k ∧
        ∀ t ∈ L, t.2 ≠ [] →
          |openPathNormTrace (ZMod p) hq t.2 - model t.2| ≤
            A ^ wordComplexity t.2 / Real.sqrt p

theorem moments_of_pathEstimates {b M e : ℝ} {G : ChebMat4} {model : OpenPath → ℝ}
    (hunit : model [] = 1) (h : PathEstimates b M e G model) :
    Row12OpenComboShiftMoments b M e G := by
  obtain ⟨A, ha, h⟩ := h
  let W := (row12ShiftWord M G).weight b b
  have hw : 0 ≤ W := weight_nonneg b b _
  have ha0 : 0 < A := by linarith
  refine ⟨6 * (1 + W) * A ^ pathLength G, by positivity, fun T ht => ?_⟩
  obtain ⟨N, hn⟩ := h T ht
  refine ⟨max N 40, fun p _ hp hp4 => ?_⟩
  have hp40 : 40 ≤ p := le_of_max_le_right hp
  let k := 2 * llExp T (p : ℝ)
  have hk : 0 < k := Nat.mul_pos (by decide)
    (Nat.ceil_pos.mpr (mul_pos ht (Real.log_pos (one_lt_log_of_forty_le hp40))))
  obtain ⟨L, hl, hb, he, ht'⟩ := hn p (le_of_max_le_left hp) hp4
  refine ⟨L, hl, ?_⟩
  let τ := openPathNormTrace (ZMod p) (Row5SineDiagonalization.card_zmod_mod_four p hp4)
  have hterm : ∀ t ∈ L, |τ t.2 - model t.2| ≤ A ^ (pathLength G * k) / Real.sqrt p := by
    intro t hmem
    by_cases hz : t.2 = []
    · have hτ : τ [] = 1 := by
        simp [τ, openPathNormTrace, Matrix.trace_one]
      rw [hz, hτ, hunit, sub_self, abs_zero]
      positivity
    refine (ht' t hmem hz).trans (div_le_div_of_nonneg_right (pow_le_pow_right₀ ha
      ((hb.2 t hmem).2.trans ?_)) (Real.sqrt_nonneg _))
    change row12PowCplx G k ≤ _
    rw [pathLength, row12PowCplx, add_mul, one_mul, Nat.mul_comm k]
    omega
  rw [split_trace p model]
  apply add_le_add he
  have hW : l1Weight L ≤ (1 + W) ^ k :=
    hb.1.trans (pow_le_pow_left₀ hw (by linarith) k)
  have h6 : torusFactor p ≤ (6 : ℝ) ^ k :=
    (torusFactor_le_six hp4 (by omega)).trans (le_self_pow₀ (by norm_num) hk.ne')
  rw [mul_pow, mul_pow, ← pow_mul, mul_assoc, mul_div_assoc, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ torusFactor_nonneg |>.trans
  · exact mul_le_mul_of_nonneg_right h6 (by positivity)
  exact (le_abs_self _).trans ((abs_evalLin_le (fun w => τ w - model w) L _ hterm).trans
    (mul_le_mul_of_nonneg_right hW (by positivity)))

theorem moments_of_identityPart {b M e : ℝ} {G : ChebMat4}
    (h : PathEstimates b M e G identityPart) : Row12OpenComboShiftMoments b M e G :=
  moments_of_pathEstimates rfl h

/-- Fix witnesses before imposing either the model or the arithmetic estimate. -/
def expansion (b M : ℝ) (G : ChebMat4) (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (k : ℕ) :=
  (exists_row12_shift_pow_lift_zmod b M G p hp k).choose

/-- The identity coefficient in the chart normalization. -/
def identityMain (b M : ℝ) (G : ChebMat4) (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (k : ℕ) :=
  mainTerm p identityPart (expansion b M G p hp k)

/-- Literal cancellation on the nonempty support suffices when the model has only the
empty-path contribution. For paths with nonzero model moments use centered estimates instead. -/
theorem moments_of_nonempty {b M e A : ℝ} {G : ChebMat4} (ha : 1 ≤ A)
    (hedge : ∀ T : ℝ, 0 < T → ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
      ∀ hp : p % 4 = 1, let k := 2 * llExp T (p : ℝ)
      identityMain b M G p hp k ≤ e ^ k)
    (harith : ∀ T : ℝ, 0 < T → ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
      ∀ hp : p % 4 = 1, let k := 2 * llExp T (p : ℝ)
      ∀ t ∈ expansion b M G p hp k, t.2 ≠ [] →
        |openPathNormTrace (ZMod p) (Row5SineDiagonalization.card_zmod_mod_four p hp) t.2| ≤
          A ^ wordComplexity t.2 / Real.sqrt p) :
    Row12OpenComboShiftMoments b M e G := by
  refine moments_of_identityPart ⟨A, ha, fun T ht => ?_⟩
  obtain ⟨N, hn⟩ := hedge T ht
  obtain ⟨N', hn'⟩ := harith T ht
  refine ⟨max N N', fun p _ hp hp4 => ?_⟩
  let k := 2 * llExp T (p : ℝ)
  have hl := (exists_row12_shift_pow_lift_zmod b M G p hp4 k).choose_spec
  refine ⟨expansion b M G p hp4 k, hl.1, hl.2, hn p (le_of_max_le_left hp) hp4, ?_⟩
  intro t ht' hne
  have hz : identityPart t.2 = 0 := by
    cases he : t.2 with
    | nil => exact (hne he).elim
    | cons => rfl
  rw [hz, sub_zero]
  exact hn' p (le_of_max_le_right hp) hp4 t ht' hne

theorem rows5To12_of_pathEstimates {b M : ℝ} {G : ChebMat4} {model : OpenPath → ℝ}
    (hM : 0 ≤ M) (hs : ∀ i j, G i j = G j i)
    (hd : ∀ t ∈ Set.Icc (-2 : ℝ) 2, (evalChebMat4 G t - row12G t).PosSemidef)
    (hunit : model [] = 1) (h : PathEstimates b M M G model) :
    (paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ)) ∧
    paleyCliqueConst < ((68634297 / 100000000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((66936 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((66605 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((66195 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((66066 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((64180 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((63299 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) :=
  rows5To12_full_of_row12 (paleyCliqueConst_lt_fiveEighths_of_openCombo_moments hM hs hd
    (moments_of_pathEstimates hunit h))

open Polynomial

/-- Trace after joining the two diagonal factors at each cut. -/
def pairing (p : ℝ[X]) (A : ChartMat K) (r : ℝ[X]) (B : ChartMat K) :=
  normTrace (D K p * A * D K r * B)

private theorem rotate (A B : ChartMat K) : normTrace (A * B) = normTrace (B * A) := by
  rw [normTrace, trace_mul_comm]
  rfl

private theorem join (a c d f : ℝ[X]) (A B : ChartMat K) :
    normTrace (D K a * A * D K c * (D K d * B * D K f)) =
      pairing (f * a) A (c * d) B := by
  rw [← Matrix.mul_assoc, rotate, pairing, ← D_mul, ← D_mul]
  simp only [Matrix.mul_assoc]

private def vec (K : Type) [Field K] [Fintype K] [DecidableEq K] (p : ℝ[X])
    (x : Spectral.localSet K) := p.eval (Quartet.vertexV K x)

private theorem pair_dot (p r : ℝ[X]) (A B M : ChartMat K) (z : ℝ)
    (h : ∀ x y, A x y * B y x = z * M x y) :
    pairing p A r B = z * (vec K p ⬝ᵥ M *ᵥ vec K r) / Fintype.card (Spectral.localSet K) := by
  unfold pairing normTrace
  congr 1
  rw [Matrix.trace]
  rw [dotProduct, Finset.mul_sum]
  refine sum_congr rfl ?_
  intro x _
  rw [diag_apply, Matrix.mul_apply, mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [D, D, mul_diagonal, diagonal_mul, vec, vec]
  linear_combination p.eval (Quartet.vertexV K x) * r.eval (Quartet.vertexV K y) * h x y

private theorem vec_bound (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (p : ℝ[X]) :
    vec K p ⬝ᵥ vec K p ≤ cap (p * p) * Fintype.card (Spectral.localSet K) := by
  have hs : 1 ≤ Real.sqrt (Fintype.card K) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have : (13 : ℝ) ≤ Fintype.card K := by exact_mod_cast h13
    linarith
  have he : 0 ≤ err (p * p) := chebListErr_nonneg _
  have ht : normTrace (D K (p * p)) ≤ cap (p * p) := by
    unfold cap
    linarith [(abs_le.mp (abs_trace_D hq h13 (p * p))).2,
      div_le_self he hs, le_abs_self (mean (p * p))]
  rcases isEmpty_or_nonempty (Spectral.localSet K) with h | h
  · simp [dotProduct]
  rw [normTrace, div_le_iff₀ (by positivity)] at ht
  simpa [vec, dotProduct, D, Matrix.trace] using ht

def pairScale (p r : ℝ[X]) := Real.sqrt (cap (p * p)) * Real.sqrt (cap (r * r))

private theorem dot_bound (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (p r : ℝ[X]) {M : ChartMat K} {R : ℝ} (hm : Quartet.matOpNormLe M R) :
    |vec K p ⬝ᵥ M *ᵥ vec K r| / (Fintype.card (Spectral.localSet K) : ℝ) ≤
      R * pairScale p r := by
  have hr := hm.1
  rcases isEmpty_or_nonempty (Spectral.localSet K) with h | h
  · simp only [Fintype.card_eq_zero, Nat.cast_zero, div_zero, pairScale]
    positivity
  rw [div_le_iff₀ (by positivity)]
  apply (hm.abs_dotProduct_mulVec_le _ _).trans
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (vec_bound hq h13 p)) hr)
    (Real.sqrt_le_sqrt (vec_bound hq h13 r)) (by positivity) (by positivity)).trans_eq ?_
  rw [Real.sqrt_mul' _ (by positivity), Real.sqrt_mul' _ (by positivity), pairScale]
  ring_nf
  rw [Real.sq_sqrt (by positivity)]
  ring

private theorem toggle (hq : Fintype.card K % 4 = 1) (b : ℝ) (x y : Spectral.localSet K) :
    Spectral.localX K x y * Quartet.opBb K b y x =
      1 / Real.sqrt (Fintype.card K) * Quartet.opBb K (1 - b) x y := by
  rw [show Quartet.opBb K b y x = Quartet.opBb K b x y from
    congrFun (congrFun (opBb_isSymm hq b).eq x) y]
  by_cases h : x = y
  · subst y
    simp [Quartet.opBb, Quartet.opB1, Quartet.opB0]
  have hn : some x.val ≠ some y.val := fun e => h (Subtype.ext (Option.some.inj e))
  simp only [Spectral.localX, of_apply, Spectral.projU, Matrix.smul_apply, smul_eq_mul,
    Quartet.opBb, Matrix.add_apply, Quartet.opB1]
  linear_combination b / Real.sqrt (Fintype.card K) * Quartet.opB0 K x y *
    Spectral.projConfR_sq_eq_one_of_ne hq hn

/-- Multiplication by the conference sign exchanges the two marks. -/
theorem abs_edge_mark (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (b : ℝ) (p r : ℝ[X]) :
    |pairing p (Spectral.localX K) r (Quartet.opBb K b)| ≤
      markedNorm (1 - b) * pairScale p r / Real.sqrt (Fintype.card K) := by
  rw [pair_dot _ _ _ _ _ _ (toggle hq b), abs_div, abs_mul, Nat.abs_cast,
    abs_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt (Fintype.card K)), div_mul_eq_mul_div,
    one_mul, div_right_comm]
  exact div_le_div_of_nonneg_right (dot_bound hq h13 p r (matOpNormLe_opBb hq _))
    (Real.sqrt_nonneg _)

private theorem pair_symm (p r : ℝ[X]) {A B : ChartMat K} (ha : A.IsSymm) (hb : B.IsSymm) :
    pairing p A r B = pairing p B r A := by
  unfold pairing normTrace
  rw [← trace_transpose, transpose_mul, transpose_mul, transpose_mul, ha.eq, hb.eq,
    show (D K p)ᵀ = D K p from Matrix.diagonal_transpose _,
    show (D K r)ᵀ = D K r from Matrix.diagonal_transpose _, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    trace_mul_comm]
  simp only [Matrix.mul_assoc]

private theorem equal_squares (hq : Fintype.card K % 4 = 1) (p r : ℝ[X]) :
    pairing p (Quartet.opB1 K) r (Quartet.opB1 K) =
      pairing p (Quartet.opB0 K) r (Quartet.opB0 K) := by
  let M : ChartMat K := Matrix.of fun x y => Quartet.opB0 K x y * Quartet.opB0 K y x
  rw [pair_dot p r _ _ M 1, pair_dot p r (Quartet.opB0 K) _ M 1]
  · intro x y
    simp [M]
  intro x y
  by_cases h : x = y
  · subst y
    simp [M, Quartet.opB1, Quartet.opB0]
  have hn : some x.val ≠ some y.val := fun e => h (Subtype.ext (Option.some.inj e))
  simp only [Quartet.opB1, of_apply, M, one_mul]
  rw [show Spectral.projConfR K (some y.val) (some x.val) =
    Spectral.projConfR K (some x.val) (some y.val) from
      Spectral.projConfR_symm hq _ _]
  linear_combination Quartet.opB0 K x y * Quartet.opB0 K y x *
    Spectral.projConfR_sq_eq_one_of_ne hq hn

def sameWeight (b c : ℝ) := (1 - b) * (1 - c) + b * c

def crossWeight (b c : ℝ) := (1 - b) * c + b * (1 - c)

/-- Only two weighted correlations occur, including for two different interpolations. -/
theorem marks (hq : Fintype.card K % 4 = 1) (b c : ℝ) (p r : ℝ[X]) :
    pairing p (Quartet.opBb K b) r (Quartet.opBb K c) =
      sameWeight b c * pairing p (Quartet.opB0 K) r (Quartet.opB0 K) +
      crossWeight b c * pairing p (Quartet.opB0 K) r (Quartet.opB1 K) := by
  have h := pair_symm p r (Quartet.opB1_isSymm hq) (Quartet.opB0_isSymm hq)
  have hh := equal_squares hq p r
  unfold pairing at h hh ⊢
  simp only [Quartet.opBb, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    normTrace_add', normTrace_smul', hh, h, sameWeight, crossWeight]
  ring

theorem mark_square (hq : Fintype.card K % 4 = 1) (b : ℝ) :
    normTrace (Quartet.opBb K b ^ 2) =
      sameWeight b b * normTrace (Quartet.opB0 K ^ 2) +
      crossWeight b b * normTrace (Quartet.opB0 K * Quartet.opB1 K) := by
  simpa only [pairing, D_one, Matrix.one_mul, Matrix.mul_one, sq] using marks hq b b 1 1

private theorem rank_bound (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (p r : ℝ[X]) {A : ChartMat K} {R : ℝ} (ha : Quartet.matOpNormLe A R) :
    |3 / (2 * (Fintype.card K : ℝ)) * pairing p A r (ChartToOpenPathComparison.chartOnes K)| ≤
      2 * R * pairScale p r / Real.sqrt (Fintype.card K) := by
  have hj : |pairing p A r (ChartToOpenPathComparison.chartOnes K)| ≤ R * pairScale p r := by
    rw [pair_dot _ _ _ _ A 1 (by simp [ChartToOpenPathComparison.chartOnes]), one_mul,
      abs_div, Nat.abs_cast]
    exact dot_bound hq h13 p r ha
  let q : ℝ := Fintype.card K
  have hq' : 13 ≤ q := by unfold q; exact_mod_cast h13
  have hc : 3 / (2 * q) ≤ 2 / Real.sqrt q := by
    rw [div_le_div_iff₀ (by linarith) (Real.sqrt_pos.mpr (by linarith))]
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ q), sq_nonneg (Real.sqrt q - 1)]
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 / (2 * (Fintype.card K : ℝ)))]
  refine (mul_le_mul hc hj (abs_nonneg _) (by unfold q; positivity)).trans_eq ?_
  unfold q
  ring

/-- All three-edge cycles with an empty gap reduce to a signed mark and a rank-one term. -/
theorem adjacent_three (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (p r : ℝ[X]) :
    |pairing p (Spectral.localX K) r (Spectral.localX K * Spectral.localX K)| ≤
      (markedNorm 1 + 2) * pairScale p r / Real.sqrt (Fintype.card K) := by
  have h := abs_edge_mark hq h13 0 p r
  simp only [Quartet.opBb, sub_zero, one_smul, zero_smul, add_zero] at h
  have hj := rank_bound hq h13 p r (Quartet.matOpNormLe_localX hq)
  let q : ℝ := Fintype.card K
  have he : pairing p (Spectral.localX K) r (Quartet.opB0 K) =
      pairing p (Spectral.localX K) r (Spectral.localX K * Spectral.localX K) +
      3 / (2 * q) * pairing p (Spectral.localX K) r (chartOnes K) := by
    simp only [pairing, opB0_eq_localX_sq hq, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
      normTrace_add', normTrace_smul', trace_DXD hq, mul_zero, add_zero, q]
  rw [eq_sub_iff_add_eq.mpr he.symm]
  apply (abs_sub _ _).trans
  exact (add_le_add h hj).trans_eq (by ring)

/-- The middle polynomial of a two-edge block. -/
def sandwich (K : Type) [Field K] [Fintype K] [DecidableEq K] (s : ℝ[X]) :=
  Spectral.localX K * D K s * Spectral.localX K

private theorem join_two (a c d f s : ℝ[X]) (A : ChartMat K) :
    normTrace (D K a * A * D K c *
      (D K d * Spectral.localX K * D K s * Spectral.localX K * D K f)) =
      pairing (f * a) A (c * d) (sandwich K s) := by
  rw [← join, sandwich]
  simp only [Matrix.mul_assoc]

/-- Cyclic types of all the unpredicted products. -/
inductive Cycle where
  | zero
  | mixed (p r : ℝ[X])
  | triangle (p r s : ℝ[X])
  | marked (p r : ℝ[X])
  | markedTwo (p r s : ℝ[X])
  | four (p t r s : ℝ[X])

def cycle : Block → Block → Cycle
  | .edge a c, .marked d f | .marked d f, .edge a c => .mixed (f * a) (c * d)
  | .edge a c, .two d s f | .two d s f, .edge a c => .triangle (f * a) (c * d) s
  | .marked a c, .marked d f => .marked (f * a) (c * d)
  | .marked a c, .two d s f | .two d s f, .marked a c => .markedTwo (f * a) (c * d) s
  | .two a t c, .two d s f => .four (f * a) t (c * d) s
  | _, _ => .zero

def value (K : Type) [Field K] [Fintype K] [DecidableEq K] (b : ℝ) : Cycle → ℝ
  | .zero => 0
  | .mixed p r => pairing p (Spectral.localX K) r (Quartet.opBb K b)
  | .triangle p r s => pairing p (Spectral.localX K) r (sandwich K s)
  | .marked p r => pairing p (Quartet.opBb K b) r (Quartet.opBb K b)
  | .markedTwo p r s => pairing p (Quartet.opBb K b) r (sandwich K s)
  | .four p t r s => pairing p (sandwich K t) r (sandwich K s)

theorem cycle_eq (b : ℝ) (u v : Block) :
    (if (prediction u v).isSome then 0 else normTrace (realize K b u * realize K b v)) =
      value K b (cycle u v) := by
  cases u <;> cases v <;> simp only [prediction, cycle, value, realize, Option.isSome_some,
    Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  · exact join_two _ _ _ _ _ _
  · exact join _ _ _ _ _ _
  · rw [rotate, join_two]
  · rw [← join_two, sandwich]
    simp only [Matrix.mul_assoc]
  · rw [rotate, join_two]
  · rw [rotate, join]
  · exact join_two _ _ _ _ _ _
  · exact join _ _ _ _ _ _

private theorem triangle_rotate (p r s : ℝ[X]) :
    value K 0 (.triangle p r s) = value K 0 (.triangle r s p) := by
  simp only [value, pairing, sandwich, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc, rotate]
  simp only [Matrix.mul_assoc]

def triangleCost (p r s : ℝ[X]) : ℝ :=
  (markedNorm 1 + 2) * (pairScale p r + pairScale r s + pairScale s p)

private theorem triangle_bound (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (p r s : ℝ[X]) (h : p = 1 ∨ r = 1 ∨ s = 1) :
    |value K 0 (.triangle p r s)| ≤ triangleCost p r s / Real.sqrt (Fintype.card K) := by
  have h1 (u v : ℝ[X]) : |value K 0 (.triangle u v 1)| ≤
      (markedNorm 1 + 2) * pairScale u v / Real.sqrt (Fintype.card K) := by
    simpa only [value, sandwich, D_one, Matrix.mul_one] using adjacent_three hq h13 u v
  have hh (u v : ℝ[X]) : 0 ≤ pairScale u v := by unfold pairScale; positivity
  have hm : 0 ≤ markedNorm 1 := (matOpNormLe_opBb hq 1).1
  unfold triangleCost
  have hA := hh p r
  have hB := hh r s
  have hC := hh s p
  rcases h with rfl | rfl | rfl
  · rw [triangle_rotate]
    exact (h1 r s).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (Real.sqrt_nonneg _))
  · rw [triangle_rotate, triangle_rotate 1]
    exact (h1 s p).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (Real.sqrt_nonneg _))
  · exact (h1 p r).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (Real.sqrt_nonneg _))

/-- Extract the unweighted square from the diagonal weights. -/
def scalarPart (p r : ℝ[X]) := p.eval 0 * r.eval 0

def markMain (b c : ℝ) (p r : ℝ[X]) :=
  sameWeight b c * scalarPart p r * (3 / 64)

def markRest (K : Type) [Field K] [Fintype K] [DecidableEq K] (b c : ℝ) (p r : ℝ[X]) :=
  sameWeight b c * (pairing p (Quartet.opB0 K) r (Quartet.opB0 K) -
    scalarPart p r * normTrace (Quartet.opB0 K ^ 2)) +
  crossWeight b c * pairing p (Quartet.opB0 K) r (Quartet.opB1 K)

theorem markRest_one (b c : ℝ) :
    markRest K b c 1 1 =
      crossWeight b c * normTrace (Quartet.opB0 K * Quartet.opB1 K) := by
  simp [markRest, pairing, D_one, scalarPart, sq]

def varianceCost := Rows9And11PhysicalVarianceFix.exists_abs_normTrace_opB0_sq_sub_le.choose

def markCost (b c : ℝ) (p r : ℝ[X]) := |sameWeight b c * scalarPart p r| * varianceCost

theorem mark_estimate (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (b c : ℝ) (p r : ℝ[X]) :
    |pairing p (Quartet.opBb K b) r (Quartet.opBb K c) -
      markMain b c p r - markRest K b c p r| ≤ markCost b c p r / Real.sqrt (Fintype.card K) := by
  rw [marks hq, markMain, markRest, markCost, mul_div_assoc]
  have h := Rows9And11PhysicalVarianceFix.exists_abs_normTrace_opB0_sq_sub_le.choose_spec.2
    K hq h13
  apply le_trans _ (mul_le_mul_of_nonneg_left h (abs_nonneg _))
  rw [← abs_mul]
  exact le_of_eq (congrArg _ (by ring))

/-- For the bare square only the signed correlation is left.
Its coefficient vanishes at both endpoints. -/
theorem mark_square_estimate (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (b : ℝ) :
    |normTrace (Quartet.opBb K b ^ 2) - ((1 - b) ^ 2 + b ^ 2) * (3 / 64) -
      2 * b * (1 - b) * normTrace (Quartet.opB0 K * Quartet.opB1 K)| ≤
      ((1 - b) ^ 2 + b ^ 2) * varianceCost / Real.sqrt (Fintype.card K) := by
  rw [mark_square hq, mul_div_assoc]
  have h := Rows9And11PhysicalVarianceFix.exists_abs_normTrace_opB0_sq_sub_le.choose_spec.2
    K hq h13
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  conv_rhs => rw [← abs_of_nonneg (by positivity : 0 ≤ (1 - b) ^ 2 + b ^ 2), ← abs_mul]
  unfold sameWeight crossWeight
  exact le_of_eq (congrArg _ (by ring))

theorem mark_two_estimate (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (b : ℝ) (p r : ℝ[X]) :
    |value K b (.markedTwo p r 1) - markMain b 0 p r - markRest K b 0 p r| ≤
      (markCost b 0 p r + 2 * markedNorm b * pairScale p r) / Real.sqrt (Fintype.card K) := by
  have he : pairing p (Quartet.opBb K b) r (Quartet.opBb K 0) =
      value K b (.markedTwo p r 1) + 3 / (2 * (Fintype.card K : ℝ)) *
        pairing p (Quartet.opBb K b) r (ChartToOpenPathComparison.chartOnes K) := by
    rw [show Quartet.opBb K 0 = Quartet.opB0 K by simp [Quartet.opBb]]
    simp only [value, sandwich, D_one, Matrix.mul_one, pairing, opB0_eq_localX_sq hq,
      Matrix.mul_add, Matrix.mul_smul, normTrace_add', normTrace_smul', trace_DBD,
      mul_zero, add_zero]
  rw [eq_sub_iff_add_eq.mpr he.symm, add_div, sub_right_comm _ _ (markMain b 0 p r),
    sub_right_comm _ _ (markRest K b 0 p r)]
  exact (abs_sub _ _).trans (add_le_add (mark_estimate hq h13 b 0 p r)
    (rank_bound hq h13 p r (matOpNormLe_opBb hq b)))

theorem sandwich_bound (t : ℝ[X]) :
    ∃ R : ℝ, ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F % 4 = 1 →
      Quartet.matOpNormLe (sandwich F t) R := by
  have hc : Continuous (fun x : ℝ => t.eval x) := t.continuous
  obtain ⟨R, hr⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s := Set.Icc (-2 : ℝ) 2))
  refine ⟨1 * |R| * 1, fun F _ _ _ hq => ?_⟩
  have hx := Quartet.matOpNormLe_localX hq
  refine Quartet.matOpNormLe_mul (Quartet.matOpNormLe_mul hx
    (Quartet.matOpNormLe_diagonal (abs_nonneg R) ?_)) hx
  intro x
  rw [← Real.norm_eq_abs]
  exact (hr _ (abs_le.mp (abs_torusVertexV_le_two hq (localToUnit x)))).trans (le_abs_self R)

def twoMean (p t r : ℝ[X]) := 1 / 4 * (mean (r * p) * mean t)

def fourCost (p t r : ℝ[X]) :=
  pairErr (r * p) t + |twoMean p t r| + 2 * (sandwich_bound t).choose * pairScale p r

/-- Cutting a four-cycle at an identity gap leaves a marked two-edge cycle. -/
theorem four_estimate (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (p t r : ℝ[X]) :
    |value K 0 (.four p t r 1) - 1 / 4 * twoMean p t r -
      value K 0 (.markedTwo p r t)| ≤ fourCost p t r / Real.sqrt (Fintype.card K) := by
  let q : ℝ := Fintype.card K
  let a := 1 / 4 - 3 / (4 * q)
  let T := normTrace (D K p * sandwich K t * D K r)
  let J := pairing p (sandwich K t) r (ChartToOpenPathComparison.chartOnes K)
  have hs : (sandwich K t).IsSymm := by
    rw [IsSymm, sandwich, transpose_mul, transpose_mul, (Spectral.localX_isSymm hq).eq,
      show (D K t)ᵀ = D K t from Matrix.diagonal_transpose _, Matrix.mul_assoc]
  have he : value K 0 (.markedTwo p r t) =
      value K 0 (.four p t r 1) + (-a) * T + 3 / (2 * q) * J := by
    rw [value, show Quartet.opBb K 0 = Quartet.opB0 K by simp [Quartet.opBb],
      pair_symm p r (Quartet.opB0_isSymm hq) hs]
    have h1 : sandwich K 1 = Spectral.localX K * Spectral.localX K := by
      rw [sandwich, D_one, Matrix.mul_one]
    simp only [value, h1, pairing, opB0_eq_localX_sq hq, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_one, normTrace_add', normTrace_smul', T, J, q, a]
    ring
  have ht : |T - twoMean p t r| ≤ pairErr (r * p) t / Real.sqrt q := by
    unfold T twoMean
    rw [rotate, ← Matrix.mul_assoc, D_mul, sandwich, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    exact abs_trace_DXDX hq h13 _ _
  have hq' : 13 ≤ q := by unfold q; exact_mod_cast h13
  have ha : |a| ≤ 1 := by
    unfold a
    have : 3 / (4 * q) ≤ 1 / 4 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    rw [abs_le]
    constructor <;> linarith [show 0 < 3 / (4 * q) by unfold q; positivity]
  have hc : 3 / (4 * q) ≤ 1 / Real.sqrt q := by
    rw [div_le_div_iff₀ (by linarith) (Real.sqrt_pos.mpr (by linarith))]
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ q), sq_nonneg (Real.sqrt q - 1)]
  have hj := rank_bound hq h13 p r ((sandwich_bound t).choose_spec K hq)
  rw [he, show value K 0 (.four p t r 1) - 1 / 4 * twoMean p t r -
      (value K 0 (.four p t r 1) + -a * T + 3 / (2 * q) * J) =
      a * (T - twoMean p t r) - 3 / (4 * q) * twoMean p t r - 3 / (2 * q) * J by
        unfold a; ring, fourCost, add_div, add_div]
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) hj)
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans ht
  · rw [abs_mul, abs_of_nonneg (by unfold q; positivity : 0 ≤ 3 / (4 * q))]
    exact (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans_eq (by unfold q; ring)

/-- Both the prediction and the error coefficient are field independent. -/
structure Estimate where
  main : ℝ
  cost : ℝ
  rest : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], ℝ

def Estimate.Valid (E : Estimate) (F : Type) [Field F] [Fintype F] [DecidableEq F] (x : ℝ) :=
  |x - E.main - E.rest F| ≤ E.cost / Real.sqrt (Fintype.card F)

def retain (b : ℝ) (w : Cycle) : Estimate := ⟨0, 0, fun F => value F b w⟩

def discard (C : ℝ) : Estimate := ⟨0, C, fun _ => 0⟩

open Classical in
def reduceMarkedTwo (b : ℝ) (p r s : ℝ[X]) : Estimate :=
  if s = 1 then
    ⟨markMain b 0 p r, markCost b 0 p r + 2 * markedNorm b * pairScale p r,
      fun F => markRest F b 0 p r⟩
  else retain b (.markedTwo p r s)

def cutFour (p t r : ℝ[X]) : Estimate :=
  let E := reduceMarkedTwo 0 p r t
  ⟨1 / 4 * twoMean p t r + E.main, fourCost p t r + E.cost, E.rest⟩

open Classical in
def reduceCycle (b : ℝ) : Cycle → Estimate
  | .zero => discard 0
  | .mixed p r => discard (markedNorm (1 - b) * pairScale p r)
  | .triangle p r s =>
    if p = 1 ∨ r = 1 ∨ s = 1 then discard (triangleCost p r s)
    else retain b (.triangle p r s)
  | .marked p r => ⟨markMain b b p r, markCost b b p r, fun F => markRest F b b p r⟩
  | .markedTwo p r s => reduceMarkedTwo b p r s
  | .four p t r s =>
    if s = 1 then cutFour p t r
    else if p = 1 then cutFour t r s
    else if t = 1 then cutFour r s p
    else if r = 1 then cutFour s p t
    else retain b (.four p t r s)

private theorem retain_valid (b : ℝ) (w : Cycle) : (retain b w).Valid K (value K b w) := by
  simp [Estimate.Valid, retain]

private theorem markedTwo_valid (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (b : ℝ) (p r s : ℝ[X]) :
    (reduceMarkedTwo b p r s).Valid K (value K b (.markedTwo p r s)) := by
  unfold reduceMarkedTwo
  split
  · subst s
    exact mark_two_estimate hq h13 b p r
  · exact retain_valid _ _

private theorem cut_valid (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (p t r : ℝ[X]) : (cutFour p t r).Valid K (value K 0 (.four p t r 1)) := by
  have h := markedTwo_valid hq h13 0 p r t
  unfold Estimate.Valid at h ⊢
  simp only [cutFour, add_div]
  refine le_trans ?_ (add_le_add (four_estimate hq h13 p t r) h)
  refine le_trans ?_ (abs_add_le _ _)
  exact le_of_eq (congrArg _ (by ring))

private theorem four_rotate (p t r s : ℝ[X]) :
    value K 0 (.four p t r s) = value K 0 (.four t r s p) := by
  simp only [value, pairing, sandwich, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc, rotate]
  simp only [Matrix.mul_assoc]

theorem reduceCycle_valid (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (b : ℝ) (w : Cycle) : (reduceCycle b w).Valid K (value K b w) := by
  cases w with
  | zero => simp [reduceCycle, Estimate.Valid, value, discard]
  | mixed p r =>
    simpa only [reduceCycle, Estimate.Valid, discard, value, sub_zero] using
      abs_edge_mark hq h13 b p r
  | marked p r => exact mark_estimate hq h13 b b p r
  | markedTwo p r s => exact markedTwo_valid hq h13 b p r s
  | triangle p r s =>
    rw [reduceCycle]
    split
    · rename_i h
      simpa only [Estimate.Valid, discard, value, sub_zero] using triangle_bound hq h13 p r s h
    · exact retain_valid _ _
  | four p t r s =>
    rw [reduceCycle]
    rw [show value K b (.four p t r s) = value K 0 (.four p t r s) by rfl]
    split
    · subst s
      exact cut_valid hq h13 p t r
    · split
      · subst p
        rw [four_rotate]
        exact cut_valid hq h13 t r s
      · split
        · subst t
          rw [four_rotate, four_rotate]
          exact cut_valid hq h13 r s p
        · split
          · subst r
            rw [four_rotate, four_rotate, four_rotate]
            exact cut_valid hq h13 s p t
          · exact retain_valid b (.four p t r s)

def contribution (b : ℝ) (G : ChebMat4) (i j : Index) :=
  reduceCycle b (cycle (term G i).2 (term G j).2)

def correction (b : ℝ) (G : ChebMat4) :=
  ∑ i : Index, ∑ j : Index, (term G i).1 * (term G j).1 * (contribution b G i j).main

def extraCost (b : ℝ) (G : ChebMat4) :=
  ∑ i : Index, ∑ j : Index, |(term G i).1 * (term G j).1| * (contribution b G i j).cost

def reducedRemainder (K : Type) [Field K] [Fintype K] [DecidableEq K] (b : ℝ) (G : ChebMat4) :=
  ∑ i : Index, ∑ j : Index, (term G i).1 * (term G j).1 * (contribution b G i j).rest K

theorem remainder_estimate (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (b : ℝ) (G : ChebMat4) :
    |remainder K b G - correction b G - reducedRemainder K b G| ≤
      extraCost b G / Real.sqrt (Fintype.card K) := by
  simp only [remainder, correction, reducedRemainder, extraCost, ← Finset.sum_sub_distrib,
    Finset.sum_div, cycle_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← mul_sub, ← mul_sub, abs_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (reduceCycle_valid hq h13 b _) (abs_nonneg _)

theorem poly_estimate (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (b : ℝ) (G : ChebMat4) :
    |normTrace (row12PolyOp K b G ^ 2) - (knownSquare G + correction b G) -
      reducedRemainder K b G| ≤ (squareErr G + extraCost b G) / Real.sqrt (Fintype.card K) := by
  rw [add_div]
  refine le_trans ?_ (add_le_add (poly_square_bound hq h13 b G) (remainder_estimate hq h13 b G))
  refine le_trans ?_ (abs_add_le _ _)
  exact le_of_eq (congrArg _ (by ring))

/-- Uniform approximation error for the true square, independent of the Chebyshev list. -/
theorem true_estimate (b : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
      Fintype.card F % 4 = 1 → 13 ≤ Fintype.card F →
      ∀ (G : ChebMat4) (δ : ℝ), 0 ≤ δ → δ ≤ 1 → Approximates G δ → (∀ i j, G i j = G j i) →
      |normTrace (chartCompressed (K := F) chartShift b ^ 2) - (knownSquare G + correction b G) -
        reducedRemainder F b G| ≤ 2 * R * (64 * δ) +
          (squareErr G + extraCost b G) / Real.sqrt (Fintype.card F) := by
  obtain ⟨R, hr, hn⟩ := exists_uniform_radius b
  refine ⟨R + 64, by positivity, ?_⟩
  intro F _ _ _ hq h13 G δ hd hd' hg hs
  have h := hn F hq G δ hd' hg
  have he : |normTrace (chartCompressed (K := F) chartShift b ^ 2) -
      normTrace (row12PolyOp F b G ^ 2)| ≤ 2 * (R + 64) * (64 * δ) := by
    refine squareStability (chartCompressed_isHermitian hq chartShift b)
      (row12PolyOp_isHermitian hq b hs) (by positivity) (by positivity) ?_
      (quadError hq b hd hg)
    intro v
    rw [show chartCompressed chartShift b + row12PolyOp F b G =
      (chartCompressed chartShift b - row12PolyOp F b G) +
        (row12PolyOp F b G + row12PolyOp F b G) by abel, add_mulVec, dotProduct_add]
    refine (abs_add_le _ _).trans ((add_le_add (quadError hq b hd hg v)
      (quadOfNorm (Quartet.matOpNormLe_add h h) v)).trans ?_)
    nlinarith [Quartet.dotProduct_self_nonneg v]
  refine le_trans ?_ (add_le_add he (poly_estimate hq h13 b G))
  refine le_trans ?_ (abs_add_le _ _)
  exact le_of_eq (congrArg _ (by ring))

end Paley.FreeProb.Row12GrowingShiftedMomentsBridge

end
