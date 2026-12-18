/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Row9DilatedComplete
public import Paley.FreeProb.CliqueDilationBridge
public import Paley.FreeProb.Row12TwoCopyOperatorBridge
public import Mathlib.Algebra.Star.Free
import Mathlib.Tactic

/-!
# Row 9 through the unital Boca free product

code review 31 found that the zero-extended Stinespring dilations of
`Row9DilatedFaceBridge` and `Row9DilatedComplete` fail a necessary test. In the limiting model
`B_0 = X² - I/4`, so the word `x = (1 + 4 (B_0 - X²)) Z` has comparison operator `0`, while the
zero-extended letters `W X Wᵀ`, `W B_0 Wᵀ` vanish on `Q = I - W Wᵀ` and the unit does not. This
module records that obstruction exactly and replaces the dilation by the unital Boca free
product of `paper.tex` (`lem:lift`, `thm:faces`), with the order of limits of the paper.

* Section 1, the null word. `nullTestWord = (1 + 4 (B_0 - X²)) Z` is sent to `0` by every
 comparison space with `B_0 = X² - 1/4` (`compWord_nullTestWord_cubic`). On the chart, with
 `β₀ = 0`, `1 + 4 (B_0 - X²) = (3/q) I + (6/q) J` exactly (`chartWordMat_nullFactor`).
* Section 2, the obstruction for the zero-extended fiber dilations. For any fiber isometry
 `W`, the null word `Y` satisfies `Q Y W = Q D W` (`fibQ_mul_null_mul_fibW`) and
 `Φ(Yᵀ Y) = diag(Var_{J_V}(Z)) + Φ(Y)ᵀ Φ(Y)` exactly (`fibCompress_null_gram`), so
 `τ(Φ(Yᵀ Y))` is at least the average fiber variance (`normTrace_fibCompress_null_gram_ge`).
* Section 3, the second factor. `ModelAlg` is the free real `*`-algebra on three self-adjoint
 letters `X, B_0, B_1`, the universal algebra of `lem:lift`, with no relation imposed.
 `freeStarLift` evaluates it at any three self-adjoint elements. A `PointedModel` is a unit
 vector and three self-adjoint operators; it gives the centering state of the Boca product.
* Section 4, the unital Boca map. For a finite field, a fixed polynomial alphabet
 (`AlphabetStage`, the atoms `s_i` and weights `p_i` of `CubicFiber.stage n`) and a pointed
 model, `bocaDil` is the Boca free-product dilation of `Boca.boca`, with factor one the
 Kraus map `f ↦ ∑ f(s_i) p_i(V)` and factor two the arithmetic `*`-representation
 `X, B_0, B_1 ↦ X, B_{β₀}, B_{β₁}`, unital and without zero extension. `bocaMap` is unital,
 `*`-preserving, positive and Kadison–Schwarz, multiplicative on the second factor, sends
 `a(Z)` to `(J^{(n)} a)(V)`, and sandwiches centered letters (`bocaMap_sandwich`).
* Section 5, the regression check. `Φ(nullTestWord) = ((3/q) I + (6/q) J) V'` with
 `V' = ∑ s_i p_i(V)` (`bocaMap_nullTestWord`), and
 `τ(Φ(x)ᵀ Φ(x)) = (9/q) τ(V'²) ≤ 36/q` for every field of order `q ≡ 1 (mod 4)`
 (`tau_bocaMap_nullTestWord_gram_le`).
* Section 6, the fixed-alphabet frames. `bocaFrames seq A M β₀ β₁` has the clique frame,
 the identity positive map and the word sample `Φ_p(x)`. Its moment bounds reduce to
 `BocaFrameMomentBounds`, which follows from the manuscript form
 `τ Φ_p((ŷ* ŷ)^{2k}) ≤ ‖x‖^{4k} + C^{2k}/√p` (`tau_gram_pow_le_bocaMap`).
* Section 7, Row 9. `paleyCliqueConst_lt_65785_of_boca_fixed_alphabet_moments`: the alphabet
 stage `n` is fixed first, the constants may depend on `n`, a state is extracted at each
 `n` as `p → ∞`, and the alphabet limit `n → ∞` is taken last
 (`MatrixFrames.exists_iterated_limit_state`), against comparison families whose norms
 converge to the cubic comparison norm (`StageComparison`).
* Section 8, non-vacuity. A centered pointed model satisfying `B_0 = X² - 1/4` exists
 (`pauliModel`), and the constant family is a `StageComparison` (`StageComparison.const`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.FreeProb.Row9BocaFreeProductRepair

open MeasureTheory Filter Topology TopologicalSpace Set
open Paley.FreeProb Paley.Tree Paley.FreeProb.FiveFaceCliqueBridge
open Paley.FreeProb.CliqueFrameArithmeticBridge Paley.FreeProb.Row9DilatedFaceBridge
open Paley.FreeProb.Row9DilatedComplete
open scoped Matrix RealInnerProductSpace

/-! ## Section 1: the null test word -/

section NullWord

/-- The factor `1 + 4 (B_0 - X²)`, which is `0` in the limiting model. -/
def nullFactor : ChartWord := 1 + (4 : ℝ) • (markedLetter₀ - edgeLetter * edgeLetter)

/-- The regression word `x = (1 + 4 (B_0 - X²)) Z` of . -/
def nullTestWord : ChartWord := nullFactor * vertexWord id continuousOn_id

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem compWord_nullFactor (Z : VertexAlgebra →ₐ[ℝ] (H →L[ℝ] H)) (X B : H →L[ℝ] H) :
    compWord Z X (X * X - (1 / 4 : ℝ) • 1) B nullFactor = 0 := by
  simp only [nullFactor, map_add, map_one, map_smul, map_sub, map_mul, compWord_markedLetter₀,
    compWord_edgeLetter, sub_sub_cancel_left, smul_neg, smul_smul]
  norm_num

/-- The null word is sent to `0` by every comparison space with `B_0 = X² - 1/4`. -/
theorem compWord_nullTestWord (Z : VertexAlgebra →ₐ[ℝ] (H →L[ℝ] H)) (X B : H →L[ℝ] H) :
    compWord Z X (X * X - (1 / 4 : ℝ) • 1) B nullTestWord = 0 := by
  rw [nullTestWord, map_mul, compWord_nullFactor, zero_mul]

/-- The null word vanishes in the cubic comparison space of Row 9. -/
theorem compWord_nullTestWord_cubic :
    compWord (Realization.Z Realization.cubicLaw) (Realization.Xlift Realization.cubicLaw)
      (Realization.B₀lift Realization.cubicLaw) Realization.weightedB nullTestWord = 0 :=
  compWord_nullTestWord _ _ _

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

open Row12TwoCopyOperatorBridge in
/-- `1 + 4 (B_0 - X²) = (3/q) I + (6/q) J` on the chart, from `eq:bzero`. -/
theorem nullMatrix_eq (hq : Fintype.card K % 4 = 1) :
    (1 : ChartMat K) + (4 : ℝ) • (Quartet.opBb K 0 - Spectral.localX K * Spectral.localX K) =
      (3 / (Fintype.card K : ℝ)) • 1 + (6 / (Fintype.card K : ℝ)) • chartOnes := by
  have h := quarter_add_opB0_sub_localX_sq (K := K) hq
  have hb : Quartet.opBb K 0 = Quartet.opB0 K := by simp [Quartet.opBb]
  have he : Quartet.opBb K 0 - Spectral.localX K * Spectral.localX K =
      (3 / (4 * (Fintype.card K : ℝ))) • 1 + (3 / (2 * (Fintype.card K : ℝ))) • chartOnes -
        (1 / 4 : ℝ) • 1 := by
    rw [hb, ← h]
    abel
  rw [he]
  module

open Row12TwoCopyOperatorBridge in
/-- The chart image of the null factor at `β₀ = 0`: its normalized Hilbert–Schmidt norm is `3/√q`
(squared norm `9/q`), though it is not small in operator norm. -/
theorem chartWordMat_nullFactor (hq : Fintype.card K % 4 = 1) (β₁ : ℝ) :
    chartWordMat K 0 β₁ nullFactor =
      (3 / (Fintype.card K : ℝ)) • 1 + (6 / (Fintype.card K : ℝ)) • chartOnes := by
  rw [← nullMatrix_eq hq]
  simp [nullFactor]

end NullWord

/-! ## Section 2: the obstruction for the zero-extended fiber dilations -/

section ZeroExtension

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ → ℝ) (z : ι → ℝ)

/-- The projection `Q = I - W Wᵀ` onto the complement of the chart in the fibered chart. -/
def fibQ : FibMat K ι := 1 - fibW K w * (fibW K w)ᵀ

variable {w} (hw : ∀ i t, 0 ≤ w i t) (hw1 : ∀ t, ∑ i, w i t = 1)
include hw hw1

theorem fibQ_mul_fibW : fibQ (K := K) w * fibW K w = 0 := by
  rw [fibQ, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
    fibW_transpose_mul_self K w hw hw1, Matrix.mul_one, sub_self]

theorem fibW_transpose_mul_fibQ : (fibW K w)ᵀ * fibQ (K := K) w = 0 := by
  rw [fibQ, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    fibW_transpose_mul_self K w hw hw1, Matrix.one_mul, sub_self]

theorem fibQ_mul_fibQ : fibQ (K := K) w * fibQ (K := K) w = fibQ w := by
  nth_rewrite 1 [fibQ]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, fibW_transpose_mul_fibQ hw hw1,
    Matrix.mul_zero, sub_zero]

omit hw hw1 [Fintype ι] in
theorem fibQ_transpose : (fibQ (K := K) w)ᵀ = fibQ w := by
  simp [fibQ, Matrix.transpose_sub, Matrix.transpose_mul]

/-- The zero-extended null factor is `Q` plus the compressed chart null factor. -/
theorem fibWordMat_nullFactor (β₀ β₁ : ℝ) :
    fibWordMat K w z β₀ β₁ nullFactor =
      fibQ w + fibW K w * chartWordMat K β₀ β₁ nullFactor * (fibW K w)ᵀ := by
  have hWW : (fibW K w)ᵀ * fibW K w = 1 := fibW_transpose_mul_self K w hw hw1
  have hsq : fibW K w * Spectral.localX K * (fibW K w)ᵀ *
      (fibW K w * Spectral.localX K * (fibW K w)ᵀ) =
        fibW K w * (Spectral.localX K * Spectral.localX K) * (fibW K w)ᵀ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (fibW K w)ᵀ (fibW K w), hWW, Matrix.one_mul]
  simp only [nullFactor, map_add, map_one, map_smul, map_sub, map_mul, fibWordMat_markedLetter₀,
    fibWordMat_edgeLetter, chartWordMat_markedLetter₀, chartWordMat_edgeLetter]
  rw [hsq, fibQ]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_one]
  abel

/-- `Q Y W = Q D W`: the zero-extended null word leaks the vertex coordinate off the chart. -/
theorem fibQ_mul_null_mul_fibW (β₀ β₁ : ℝ) :
    fibQ (K := K) w * fibWordMat K w z β₀ β₁ nullTestWord * fibW K w =
      fibQ w * fibLift K z id * fibW K w := by
  have h0 : fibQ (K := K) w * (fibW K w * chartWordMat K β₀ β₁ nullFactor * (fibW K w)ᵀ) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, fibQ_mul_fibW hw hw1, Matrix.zero_mul,
      Matrix.zero_mul]
  rw [nullTestWord, map_mul, fibWordMat_nullFactor z hw hw1, fibWordMat_vertexWord,
    ← Matrix.mul_assoc, Matrix.mul_add, fibQ_mul_fibQ hw hw1, h0, add_zero]

omit hw hw1 in
theorem fibLift_mul_fibLift (a b : ℝ → ℝ) :
    fibLift K z a * fibLift K z b = fibLift K z (a * b) := by
  simp [fibLift, Matrix.diagonal_mul_diagonal]

omit hw hw1 [Fintype ι] in
theorem fibLift_transpose (a : ℝ → ℝ) : (fibLift K z a)ᵀ = fibLift K z a := by
  simp [fibLift]

/-- The exact Gram identity for the zero-extended null word: the compression of `Yᵀ Y` is the
diagonal of fiber variances `J(t²) - (J t)²` plus `Φ(Y)ᵀ Φ(Y)`. -/
theorem fibCompress_null_gram (β₀ β₁ : ℝ) :
    let Y := fibWordMat K w z β₀ β₁ nullTestWord
    let N := chartWordMat K β₀ β₁ nullFactor
    fibCompress K w (Yᵀ * Y) =
      diagF K (fun t => fibAvg w z (fun u => u * u) t - fibAvg w z id t * fibAvg w z id t) +
        (N * diagF K (fibAvg w z id))ᵀ * (N * diagF K (fibAvg w z id)) := by
  intro Y N
  set W := fibW K w
  set Q := fibQ (K := K) w
  set D := fibLift K z id
  have hWW : Wᵀ * W = 1 := fibW_transpose_mul_self K w hw hw1
  have hQW : Q * W = 0 := fibQ_mul_fibW hw hw1
  have hWQ : Wᵀ * Q = 0 := fibW_transpose_mul_fibQ hw hw1
  have hQQ : Q * Q = Q := fibQ_mul_fibQ hw hw1
  have hQt : Qᵀ = Q := fibQ_transpose
  have hDt : Dᵀ = D := fibLift_transpose z id
  have hY : Y = (Q + W * N * Wᵀ) * D := by
    change fibWordMat K w z β₀ β₁ (nullFactor * vertexWord id continuousOn_id) = _
    rw [map_mul, fibWordMat_nullFactor z hw hw1, fibWordMat_vertexWord]
  have hC : Wᵀ * D * W = diagF K (fibAvg w z id) := fibW_conj_fibLift K w z hw id
  have hC2 : Wᵀ * (D * D) * W =
      diagF K (fibAvg w z (fun u => u * u)) := by
    rw [fibLift_mul_fibLift]
    exact fibW_conj_fibLift K w z hw _
  have hYtY : Yᵀ * Y = D * Q * D + D * W * (Nᵀ * N) * Wᵀ * D := by
    have hP : (Q + W * N * Wᵀ)ᵀ * (Q + W * N * Wᵀ) = Q + W * (Nᵀ * N) * Wᵀ := by
      have hQW' (X : Matrix (Spectral.localSet K) (FibChart K ι) ℝ) : Q * (W * X) = 0 := by
        rw [← Matrix.mul_assoc, hQW, Matrix.zero_mul]
      have hWW' (X : Matrix (Spectral.localSet K) (FibChart K ι) ℝ) : Wᵀ * (W * X) = X := by
        rw [← Matrix.mul_assoc, hWW, Matrix.one_mul]
      simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, hQt,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hQQ, hQW', hWQ, hWW',
        Matrix.mul_zero, add_zero, zero_add]
    rw [hY, Matrix.transpose_mul, hDt, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ D, hP]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have hQdef : Q = 1 - W * Wᵀ := rfl
  rw [fibCompress_apply, hYtY]
  have e1 : Wᵀ * (D * Q * D) * W = Wᵀ * (D * D) * W - (Wᵀ * D * W) * (Wᵀ * D * W) := by
    rw [hQdef]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
  have e2 : Wᵀ * (D * W * (Nᵀ * N) * Wᵀ * D) * W =
      (Wᵀ * D * W) * (Nᵀ * N) * (Wᵀ * D * W) := by
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_add, Matrix.add_mul, e1, e2, hC, hC2]
  have hdiag : diagF K (fibAvg w z (fun u => u * u)) -
      diagF K (fibAvg w z id) * diagF K (fibAvg w z id) =
        diagF K (fun t => fibAvg w z (fun u => u * u) t -
          fibAvg w z id t * fibAvg w z id t) := by
    simp [diagF, Matrix.diagonal_mul_diagonal]
  rw [hdiag]
  have hCt : (diagF K (fibAvg w z id))ᵀ = diagF K (fibAvg w z id) := by simp [diagF]
  rw [Matrix.transpose_mul, hCt]
  simp only [Matrix.mul_assoc]

omit [DecidableEq ι] in
/-- The fiber variance `J(t²) - (J t)²` is nonnegative. -/
theorem fibAvg_variance_nonneg (t : ℝ) :
    0 ≤ fibAvg w z (fun u => u * u) t - fibAvg w z id t * fibAvg w z id t := by
  set m := fibAvg w z id t with hm
  have hm' : m = ∑ i, w i t * z i := rfl
  have h : ∑ i, w i t * (z i - m) ^ 2 =
      ∑ i, w i t * (z i * z i) - 2 * m * ∑ i, w i t * z i + m ^ 2 * ∑ i, w i t := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have he : fibAvg w z (fun u => u * u) t - m * m = ∑ i, w i t * (z i - m) ^ 2 := by
    rw [h, hw1, ← hm']
    simp only [fibAvg]
    ring
  rw [he]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i t) (sq_nonneg _)

omit [DecidableEq ι] in
/-- The obstruction in trace form: `τ(Φ(Yᵀ Y))` for the zero-extended null word is at least the
average over the chart of the fiber variance `J(t²) - (J t)²` at `t = V_x`, whatever `q`. -/
theorem normTrace_fibCompress_null_gram_ge [DecidableEq ι] (β₀ β₁ : ℝ) :
    normTrace (diagF K (fun t =>
        fibAvg w z (fun u => u * u) t - fibAvg w z id t * fibAvg w z id t)) ≤
      normTrace (fibCompress K w ((fibWordMat K w z β₀ β₁ nullTestWord)ᵀ *
        fibWordMat K w z β₀ β₁ nullTestWord)) := by
  rw [fibCompress_null_gram z hw hw1]
  unfold normTrace
  rw [Matrix.trace_add, add_div]
  have h := (Matrix.posSemidef_conjTranspose_mul_self (chartWordMat K β₀ β₁ nullFactor *
    diagF K (fibAvg w z id))).trace_nonneg
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  linarith [div_nonneg h (Nat.cast_nonneg (Fintype.card (Spectral.localSet K)))]

omit [DecidableEq ι] in
/-- The averaged fiber variance is nonnegative, so the bound above is a genuine floor. -/
theorem normTrace_diagF_variance_nonneg :
    0 ≤ normTrace (diagF K (fun t =>
      fibAvg w z (fun u => u * u) t - fibAvg w z id t * fibAvg w z id t)) := by
  unfold normTrace diagF
  rw [Matrix.trace_diagonal]
  exact div_nonneg (Finset.sum_nonneg fun x _ => fibAvg_variance_nonneg z hw hw1 _)
    (Nat.cast_nonneg _)

end ZeroExtension

/-! ## Section 3: the universal second factor and pointed models -/

section SecondFactor

/-- The free real `*`-algebra on three self-adjoint letters `X, B_0, B_1`: the universal
algebra of `lem:lift`, with no relation of the limiting model imposed. -/
abbrev ModelAlg : Type := FreeAlgebra ℝ (Fin 3)

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℝ B] [StarModule ℝ B]

/-- Evaluation of the universal algebra at three self-adjoint elements, a `*`-homomorphism. -/
def freeStarLift (g : Fin 3 → B) (hg : ∀ j, IsSelfAdjoint (g j)) : ModelAlg →⋆ₐ[ℝ] B :=
  { FreeAlgebra.lift ℝ g with
    map_star' := fun a => by
      change FreeAlgebra.lift ℝ g (star a) = star (FreeAlgebra.lift ℝ g a)
      induction a using FreeAlgebra.induction with
      | grade0 r =>
        rw [FreeAlgebra.star_algebraMap, AlgHom.commutes, ← algebraMap_star_comm, star_trivial]
      | grade1 x => rw [FreeAlgebra.star_ι, FreeAlgebra.lift_ι_apply, (hg x).star_eq]
      | mul a b ha hb => rw [star_mul, map_mul, map_mul, ha, hb, star_mul]
      | add a b ha hb => rw [star_add, map_add, map_add, ha, hb, star_add] }

@[simp] theorem freeStarLift_ι (g : Fin 3 → B) (hg : ∀ j, IsSelfAdjoint (g j)) (j : Fin 3) :
    freeStarLift g hg (FreeAlgebra.ι ℝ j) = g j :=
  FreeAlgebra.lift_ι_apply g j

/-- The null element `1 + 4 (B_0 - X²)` of the universal algebra. -/
def nullModel : ModelAlg :=
  1 + (4 : ℝ) • (FreeAlgebra.ι ℝ 1 - FreeAlgebra.ι ℝ 0 * FreeAlgebra.ι ℝ 0)

theorem freeStarLift_nullModel (g : Fin 3 → B) (hg : ∀ j, IsSelfAdjoint (g j)) :
    freeStarLift g hg nullModel = 1 + (4 : ℝ) • (g 1 - g 0 * g 0) := by
  simp [nullModel]

/-- A pointed model of the second factor: a unit vector and three self-adjoint operators,
evaluating `X, B_0, B_1`. The vector state is the centering state of the Boca product. -/
structure PointedModel where
  D : Type
  [normed : NormedAddCommGroup D]
  [ips : InnerProductSpace ℝ D]
  [complete : CompleteSpace D]
  gen : Fin 3 → D →L[ℝ] D
  gen_sa : ∀ j, IsSelfAdjoint (gen j)
  v : D
  norm_v : ‖v‖ = 1

attribute [instance] PointedModel.normed PointedModel.ips PointedModel.complete

namespace PointedModel

variable (M : PointedModel)

/-- The representation of the universal algebra on the model. -/
def rep : ModelAlg →⋆ₐ[ℝ] (M.D →L[ℝ] M.D) := freeStarLift M.gen M.gen_sa

/-- The vector state `a ↦ ⟪v, a v⟫`, the centering state of the second factor. -/
def state (a : ModelAlg) : ℝ := ⟪M.v, M.rep a M.v⟫

/-- The three letters are centered: `⟪v, X v⟫ = ⟪v, B_0 v⟫ = ⟪v, B_1 v⟫ = 0`, as for the
limiting trace (`paper.tex`, `thm:faces`: the middle letters are centered in the model). -/
def Centered : Prop := ∀ j, ⟪M.v, M.gen j M.v⟫ = 0

/-- The model satisfies the limiting relation `B_0 = X² - 1/4`. -/
def LimitRelation : Prop := M.gen 1 = M.gen 0 * M.gen 0 - (1 / 4 : ℝ) • 1

theorem state_ι (j : Fin 3) : M.state (FreeAlgebra.ι ℝ j) = ⟪M.v, M.gen j M.v⟫ := by
  simp [state, rep]

/-- In a model of the limiting relation the null element acts as zero. -/
theorem rep_nullModel (h : M.LimitRelation) : M.rep nullModel = 0 := by
  rw [rep, freeStarLift_nullModel, h]
  module

end PointedModel

end SecondFactor

/-! ## Section 4: the unital Boca free-product map at a fixed alphabet -/

section BocaDilationData

open Boca

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K] {m : ℕ}

/-- The output of Boca's theorem (`Boca.boca`, Davidson–Kakariadis Theorem 3.4) for a finite
Kraus map `Q` on the first factor and a `*`-representation `π` of the universal second factor,
with centering states `ν` and `τ`: one Hilbert space with an isometry `ι`, `*`-representations
`p`, `r` of the two factors, and the compression `Φ = ι* (·) ι`. -/
structure BocaDilation (Q : Fin m → K →L[ℝ] K) (π : ModelAlg →⋆ₐ[ℝ] (K →L[ℝ] K))
    (ν : Fin m → ℝ) (τ : ModelAlg → ℝ) where
  H : Type
  [normed : NormedAddCommGroup H]
  [ips : InnerProductSpace ℝ H]
  [complete : CompleteSpace H]
  ι : K →L[ℝ] H
  iso : ι.adjoint.comp ι = 1
  p : (Fin m → ℝ) →⋆ₐ[ℝ] (H →L[ℝ] H)
  r : ModelAlg →⋆ₐ[ℝ] (H →L[ℝ] H)
  intertwine : ∀ a x, r a (ι x) = ι (π a x)
  compress₁ : ∀ f, stinespring_ucp2 ι iso (p f) = povm (effects Q) f
  compress₂ : ∀ a, stinespring_ucp2 ι iso (r a) = π a
  mult : ∀ a b S, stinespring_ucp2 ι iso (r a * S * r b) =
    π a * stinespring_ucp2 ι iso S * π b
  alternating : ∀ l : List (Tower.WordLetter m ModelAlg),
    l.IsChain (fun a b => a.isLeft ≠ b.isLeft) → (∀ a ∈ l, Tower.mean ν τ a = 0) →
      stinespring_ucp2 ι iso (l.map (Sum.elim p r)).prod = (l.map (Tower.image Q π)).prod

attribute [instance] BocaDilation.normed BocaDilation.ips BocaDilation.complete

/-- Boca's theorem gives the dilation for every faithful alphabet state and pointed second
factor. -/
theorem BocaDilation.nonempty (Q : Fin m → K →L[ℝ] K) (π : ModelAlg →⋆ₐ[ℝ] (K →L[ℝ] K))
    {ν : Fin m → ℝ} (hu : ∑ i, effects Q i = 1) (hp : ∀ i, 0 < ν i) (hn : ∑ i, ν i = 1)
    {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
    (ρ : ModelAlg →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv : ‖v‖ = 1) :
    Nonempty (BocaDilation Q π ν (fun a => ⟪v, ρ a v⟫)) := by
  obtain ⟨H, i1, i2, i3, j, hj, p₁, r₂, h1, h2, h3, h4, -, h6⟩ := boca Q π hu hp hn ρ v hv
  exact ⟨⟨H, j, hj, p₁, r₂, h1, h2, h3, h4, h6⟩⟩

variable {Q : Fin m → K →L[ℝ] K} {π : ModelAlg →⋆ₐ[ℝ] (K →L[ℝ] K)} {ν : Fin m → ℝ}
  {τ : ModelAlg → ℝ} (D : BocaDilation Q π ν τ)

/-- The compression `Φ = ι* (·) ι`, a unital two-positive map. -/
def BocaDilation.Φ : UCP2 D.H K := stinespring_ucp2 D.ι D.iso

theorem BocaDilation.povm_algebraMap (D : BocaDilation Q π ν τ) (c : ℝ) :
    povm (effects Q) (algebraMap ℝ (Fin m → ℝ) c) = c • 1 := by
  rw [← D.compress₁, AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one, map_smul,
    (stinespring_ucp2 D.ι D.iso).unital]

theorem BocaDilation.p_algebraMap (D : BocaDilation Q π ν τ) (c : ℝ) :
    D.p (algebraMap ℝ (Fin m → ℝ) c) = c • 1 := by
  rw [AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one]

/-- Centered sandwiches: if the middle letter is centered for `τ`, Boca's identity on
alternating centered words and the multiplicative domain give
`Φ(p(f) r(g) p(h)) = θ(f) π(g) θ(h)` for every `f`, `h`. -/
theorem BocaDilation.sandwich (hn : ∑ i, ν i = 1) {g : ModelAlg} (hg : τ g = 0)
    (f h : Fin m → ℝ) :
    D.Φ (D.p f * D.r g * D.p h) = povm (effects Q) f * π g * povm (effects Q) h := by
  set c₁ := ∑ i, ν i * f i
  set c₂ := ∑ i, ν i * h i
  set f₀ : Fin m → ℝ := fun i => f i - c₁
  set h₀ : Fin m → ℝ := fun i => h i - c₂
  have hf : f = f₀ + algebraMap ℝ (Fin m → ℝ) c₁ := by funext i; simp [f₀]
  have hh : h = h₀ + algebraMap ℝ (Fin m → ℝ) c₂ := by funext i; simp [h₀]
  have hmean (u : Fin m → ℝ) :
      Tower.mean ν τ (Sum.inl fun i => u i - ∑ j, ν j * u j) = 0 := by
    simp only [Tower.mean, Sum.elim_inl, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hn,
      one_mul, sub_self]
  have hm₁ : Tower.mean ν τ (Sum.inl f₀) = 0 := hmean f
  have hm₂ : Tower.mean ν τ (Sum.inl h₀) = 0 := hmean h
  have hmg : Tower.mean ν τ (Sum.inr g) = 0 := hg
  have a3 := D.alternating [Sum.inl f₀, Sum.inr g, Sum.inl h₀] (by simp)
    (by simp [hm₁, hm₂, hmg])
  have a2l := D.alternating [Sum.inl f₀, Sum.inr g] (by simp) (by simp [hm₁, hmg])
  have a2r := D.alternating [Sum.inr g, Sum.inl h₀] (by simp) (by simp [hm₂, hmg])
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    Sum.elim_inl, Sum.elim_inr, Tower.image] at a3 a2l a2r
  have e : D.p f * D.r g * D.p h = D.p f₀ * (D.r g * D.p h₀) + c₂ • (D.p f₀ * D.r g) +
      c₁ • (D.r g * D.p h₀) + (c₁ * c₂) • D.r g := by
    rw [hf, hh, map_add, map_add, D.p_algebraMap, D.p_algebraMap]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc]
    module
  have e' : povm (effects Q) f * π g * povm (effects Q) h =
      povm (effects Q) f₀ * (π g * povm (effects Q) h₀) +
        c₂ • (povm (effects Q) f₀ * π g) + c₁ • (π g * povm (effects Q) h₀) +
          (c₁ * c₂) • π g := by
    rw [hf, hh, map_add, map_add, D.povm_algebraMap, D.povm_algebraMap]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc]
    module
  rw [e, e', BocaDilation.Φ, map_add, map_add, map_add, map_smul, map_smul, map_smul, a3, a2l,
    a2r, D.compress₂]

/-- The second factor lies in the multiplicative domain: `Φ(r(b) S) = π(b) Φ(S)`. -/
theorem BocaDilation.mul_left (b : ModelAlg) (S : D.H →L[ℝ] D.H) :
    D.Φ (D.r b * S) = π b * D.Φ S := by
  have h := D.mult b 1 S
  rw [map_one, mul_one, map_one, mul_one] at h
  exact h

theorem BocaDilation.mul_right (b : ModelAlg) (S : D.H →L[ℝ] D.H) :
    D.Φ (S * D.r b) = D.Φ S * π b := by
  have h := D.mult 1 b S
  rw [map_one, one_mul, map_one, one_mul] at h
  exact h

end BocaDilationData

section ChartOperators

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

/-- The chart dimension `|D|`. -/
abbrev chartN : ℕ := Fintype.card (Spectral.localSet F)

/-- The chart Hilbert space `ℝ^D` in the canonical enumeration of the chart. -/
abbrev ChartK : Type := EuclideanSpace ℝ (Fin (chartN F))

/-- Chart matrices as operators on `ℝ^D`. -/
def chartOp : ChartMat F →ₐ[ℝ] (ChartK F →L[ℝ] ChartK F) :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin (chartN F))).toAlgEquiv.toAlgHom.comp
    (toFrameMat F).toAlgHom

variable {F}

theorem chartOp_apply (A : ChartMat F) :
    chartOp F A = Matrix.toEuclideanCLM (𝕜 := ℝ) (toFrameMat F A) := rfl

theorem coords_chartOp (A : ChartMat F) : coords (chartN F) (chartOp F A) = toFrameMat F A := by
  rw [chartOp_apply, coords, StarAlgEquiv.symm_apply_apply]

theorem chartOp_transpose (A : ChartMat F) : chartOp F Aᵀ = star (chartOp F A) := by
  rw [chartOp_apply, chartOp_apply, toFrameMat_transpose, ← map_star,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

theorem isSelfAdjoint_chartOp {A : ChartMat F} (h : A.IsSymm) : IsSelfAdjoint (chartOp F A) := by
  rw [IsSelfAdjoint, ← chartOp_transpose, h.eq]

/-- The arithmetic letters `X, B_{β₀}, B_{β₁}` on the chart. -/
def chartGens (β₀ β₁ : ℝ) : Fin 3 → ChartMat F :=
  ![Spectral.localX F, Quartet.opBb F β₀, Quartet.opBb F β₁]

theorem chartGens_isSymm (hq : Fintype.card F % 4 = 1) (β₀ β₁ : ℝ) (j : Fin 3) :
    (chartGens (F := F) β₀ β₁ j).IsSymm := by
  have hb (b : ℝ) : (Quartet.opBb F b).IsSymm :=
    ((Quartet.opB0_isSymm hq).smul _).add ((Quartet.opB1_isSymm hq).smul _)
  fin_cases j
  · exact Spectral.localX_isSymm hq
  · exact hb β₀
  · exact hb β₁

/-- The unital arithmetic `*`-representation `π₂` of the universal second factor:
`1, X, B_0, B_1 ↦ I, X, B_{β₀}, B_{β₁}` on the whole chart, with no zero extension. -/
def chartRep (hq : Fintype.card F % 4 = 1) (β₀ β₁ : ℝ) :
    ModelAlg →⋆ₐ[ℝ] (ChartK F →L[ℝ] ChartK F) :=
  freeStarLift (fun j => chartOp F (chartGens β₀ β₁ j))
    fun j => isSelfAdjoint_chartOp (chartGens_isSymm hq β₀ β₁ j)

@[simp] theorem chartRep_ι (hq : Fintype.card F % 4 = 1) (β₀ β₁ : ℝ) (j : Fin 3) :
    chartRep hq β₀ β₁ (FreeAlgebra.ι ℝ j) = chartOp F (chartGens β₀ β₁ j) :=
  freeStarLift_ι _ _ j

open Row12TwoCopyOperatorBridge in
/-- At `β₀ = 0` the arithmetic image of the null element is `(3/q) I + (6/q) J`. -/
theorem chartRep_nullModel (hq : Fintype.card F % 4 = 1) (β₁ : ℝ) :
    chartRep hq 0 β₁ nullModel =
      chartOp F ((3 / (Fintype.card F : ℝ)) • 1 + (6 / (Fintype.card F : ℝ)) • chartOnes) := by
  rw [← nullMatrix_eq hq, chartRep, freeStarLift_nullModel]
  simp [chartGens]

/-- The Kraus operators `√(p_i(V))` of the alphabet map `f ↦ ∑ f(s_i) p_i(V)`. -/
def vertexKraus (s : CubicStage) (i : Knot s.size) : ChartK F →L[ℝ] ChartK F :=
  chartOp F (diagF F fun t => Real.sqrt (polyMass s i t))

theorem effects_vertexKraus (s : CubicStage) (i : Knot s.size) :
    Boca.effects (vertexKraus (F := F) s) i = chartOp F (diagF F (polyMass s i)) := by
  rw [Boca.effects, ← ContinuousLinearMap.star_eq_adjoint, vertexKraus, ← chartOp_transpose,
    ← map_mul]
  congr 1
  ext x y
  by_cases h : x = y
  · subst h
    simp [diagF, Real.mul_self_sqrt (polyMass_nonneg s i _)]
  · simp [diagF, Matrix.diagonal_apply_ne _ h]

/-- The alphabet map: `θ(f) = ∑_i f_i p_i(V)`. -/
theorem povm_vertexKraus (s : CubicStage) (f : Knot s.size → ℝ) :
    Boca.povm (Boca.effects (vertexKraus (F := F) s)) f =
      chartOp F (diagF F fun t => ∑ i, polyMass s i t * f i) := by
  rw [Boca.povm_apply]
  simp_rw [effects_vertexKraus, ← map_smul, ← map_sum]
  congr 1
  ext x y
  by_cases h : x = y
  · subst h
    simp [diagF, Matrix.sum_apply, mul_comm]
  · simp [diagF, Matrix.sum_apply, Matrix.diagonal_apply_ne _ h]

theorem sum_effects_vertexKraus (s : CubicStage) :
    ∑ i, Boca.effects (vertexKraus (F := F) s) i = 1 := by
  have h := povm_vertexKraus (F := F) s 1
  simp only [Boca.povm_apply, Pi.one_apply, one_smul, mul_one, sum_polyMass] at h
  rw [h]
  simp [diagF]

/-- `θ(a ∘ s) = (J^{(n)} a)(V)`. -/
theorem povm_vertexKraus_atoms (s : CubicStage) (a : ℝ → ℝ) :
    Boca.povm (Boca.effects (vertexKraus (F := F) s)) (fun i => a (polyAtom s i)) =
      chartOp F (diagF F (polyDilate s a)) :=
  povm_vertexKraus s _

end ChartOperators

section BocaMap

/-- A fixed finite alphabet: a cubic stage (atoms `s_i`, weights `p_i`) and a faithful state
`ν` on the alphabet algebra, the centering state of the first factor. -/
structure AlphabetStage where
  s : CubicStage
  mass : Knot s.size → ℝ
  mass_pos : ∀ i, 0 < mass i
  mass_sum : ∑ i, mass i = 1

/-- The alphabet of `lem:lift` at stage `n`: the atoms and weights of `CubicFiber.stage n` with
the masses `ν_i = ∫ p_i dσ`. -/
def stageAlphabet (n : ℕ) : AlphabetStage :=
  ⟨CubicFiber.stage n, stageMass n, stageMass_pos n, stageMass_sum n⟩

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F % 4 = 1)
  (A : AlphabetStage) (M : PointedModel) (β₀ β₁ : ℝ)

/-- The Boca free-product dilation `Φ_{p,n}` at a fixed alphabet: first factor the alphabet
algebra with the Kraus map `f ↦ ∑ f(s_i) p_i(V)`, second factor the universal algebra with the
unital representation `chartRep`, centering states `ν` and the pointed model. -/
def bocaDil : BocaDilation (vertexKraus (F := F) A.s) (chartRep hq β₀ β₁) A.mass M.state :=
  Classical.choice (BocaDilation.nonempty _ _ (sum_effects_vertexKraus A.s) A.mass_pos
    A.mass_sum M.rep M.v M.norm_v)

/-- The Boca UCP free-product map `Φ_{p,n}` into the chart operators. -/
abbrev bocaMap : UCP2 (bocaDil hq A M β₀ β₁).H (ChartK F) := (bocaDil hq A M β₀ β₁).Φ

/-- Letters in the free product: `a ↦ p(a ∘ s)` and `X, B_0, B_1 ↦ r(X), r(B_0), r(B_1)`. -/
def bocaLetter : ChartLetter → ((bocaDil hq A M β₀ β₁).H →L[ℝ] (bocaDil hq A M β₀ β₁).H) :=
  Sum.elim (fun a => (bocaDil hq A M β₀ β₁).p fun i => a.val (polyAtom A.s i))
    fun j => (bocaDil hq A M β₀ β₁).r (FreeAlgebra.ι ℝ j)

/-- Chart words evaluated in the full free product. -/
def bocaWord : ChartWord →ₐ[ℝ] ((bocaDil hq A M β₀ β₁).H →L[ℝ] (bocaDil hq A M β₀ β₁).H) :=
  FreeAlgebra.lift ℝ (bocaLetter hq A M β₀ β₁)

@[simp] theorem bocaWord_vertexWord (a : ℝ → ℝ) (ha : ContinuousOn a (Icc (-2 : ℝ) 2)) :
    bocaWord hq A M β₀ β₁ (vertexWord a ha) =
      (bocaDil hq A M β₀ β₁).p fun i => a (polyAtom A.s i) := by
  simp [bocaWord, vertexWord, bocaLetter]

@[simp] theorem bocaWord_letter (j : Fin 3) :
    bocaWord hq A M β₀ β₁ (FreeAlgebra.ι ℝ (Sum.inr j)) =
      (bocaDil hq A M β₀ β₁).r (FreeAlgebra.ι ℝ j) := by
  simp [bocaWord, bocaLetter]

theorem bocaWord_nullFactor :
    bocaWord hq A M β₀ β₁ nullFactor = (bocaDil hq A M β₀ β₁).r nullModel := by
  simp [nullFactor, nullModel, edgeLetter, markedLetter₀]

/-- `Φ_{p,n}` is unital. -/
theorem bocaMap_one : bocaMap hq A M β₀ β₁ 1 = 1 := (bocaMap hq A M β₀ β₁).unital

/-- `Φ_{p,n}` preserves adjoints. -/
theorem bocaMap_star (T : (bocaDil hq A M β₀ β₁).H →L[ℝ] (bocaDil hq A M β₀ β₁).H) :
    bocaMap hq A M β₀ β₁ (star T) = star (bocaMap hq A M β₀ β₁ T) :=
  (bocaMap hq A M β₀ β₁).map_star T

/-- `Φ_{p,n}` is positive. -/
theorem bocaMap_positive {T : (bocaDil hq A M β₀ β₁).H →L[ℝ] (bocaDil hq A M β₀ β₁).H}
    (h : T.IsPositive) : (bocaMap hq A M β₀ β₁ T).IsPositive :=
  (bocaMap hq A M β₀ β₁).map_positive h

/-- The Kadison–Schwarz inequality `Φ(T)* Φ(T) ≤ Φ(T* T)`. -/
theorem bocaMap_kadison_schwarz (T : (bocaDil hq A M β₀ β₁).H →L[ℝ] (bocaDil hq A M β₀ β₁).H)
    (u : ChartK F) :
    ⟪u, ((bocaMap hq A M β₀ β₁ T).adjoint * bocaMap hq A M β₀ β₁ T) u⟫ ≤
      ⟪u, bocaMap hq A M β₀ β₁ (T.adjoint * T) u⟫ :=
  kadison_schwarz_form _ T u

/-- `Φ_{p,n}` restricted to the second factor is the representation `π₂`. -/
theorem bocaMap_factorTwo (b : ModelAlg) :
    bocaMap hq A M β₀ β₁ ((bocaDil hq A M β₀ β₁).r b) = chartRep hq β₀ β₁ b :=
  (bocaDil hq A M β₀ β₁).compress₂ b

/-- Multiplicative domain: `Φ(b · S) = π₂(b) Φ(S)` for every `b` in the second factor. -/
theorem bocaMap_mul_left (b : ModelAlg)
    (S : (bocaDil hq A M β₀ β₁).H →L[ℝ] (bocaDil hq A M β₀ β₁).H) :
    bocaMap hq A M β₀ β₁ ((bocaDil hq A M β₀ β₁).r b * S) =
      chartRep hq β₀ β₁ b * bocaMap hq A M β₀ β₁ S :=
  (bocaDil hq A M β₀ β₁).mul_left b S

/-- Multiplicative domain: `Φ(S · b) = Φ(S) π₂(b)`. -/
theorem bocaMap_mul_right (b : ModelAlg)
    (S : (bocaDil hq A M β₀ β₁).H →L[ℝ] (bocaDil hq A M β₀ β₁).H) :
    bocaMap hq A M β₀ β₁ (S * (bocaDil hq A M β₀ β₁).r b) =
      bocaMap hq A M β₀ β₁ S * chartRep hq β₀ β₁ b :=
  (bocaDil hq A M β₀ β₁).mul_right b S

/-- The vertex letters: `Φ(a(Z)) = (J^{(n)} a)(V)`. -/
theorem bocaMap_vertex (a : ℝ → ℝ) (ha : ContinuousOn a (Icc (-2 : ℝ) 2)) :
    bocaMap hq A M β₀ β₁ (bocaWord hq A M β₀ β₁ (vertexWord a ha)) =
      chartOp F (diagF F (polyDilate A.s a)) := by
  rw [bocaWord_vertexWord, bocaMap, BocaDilation.Φ, (bocaDil hq A M β₀ β₁).compress₁,
    povm_vertexKraus_atoms]

/-- Centered sandwiches: `Φ(a(Z) Y b(Z)) = (J^{(n)} a)(V) Y (J^{(n)} b)(V)` for each letter
`Y ∈ {X, B_0, B_1}`, when the pointed model centers the letters. -/
theorem bocaMap_sandwich (hc : M.Centered) (j : Fin 3) (a b : ℝ → ℝ)
    (ha : ContinuousOn a (Icc (-2 : ℝ) 2)) (hb : ContinuousOn b (Icc (-2 : ℝ) 2)) :
    bocaMap hq A M β₀ β₁ (bocaWord hq A M β₀ β₁
        (vertexWord a ha * FreeAlgebra.ι ℝ (Sum.inr j) * vertexWord b hb)) =
      chartOp F (diagF F (polyDilate A.s a) * chartGens β₀ β₁ j *
        diagF F (polyDilate A.s b)) := by
  have hg : M.state (FreeAlgebra.ι ℝ j) = 0 := by rw [PointedModel.state_ι]; exact hc j
  rw [map_mul (bocaWord hq A M β₀ β₁), map_mul (bocaWord hq A M β₀ β₁), bocaWord_vertexWord,
    bocaWord_vertexWord, bocaWord_letter, bocaMap,
    (bocaDil hq A M β₀ β₁).sandwich A.mass_sum hg, povm_vertexKraus_atoms,
    povm_vertexKraus_atoms, chartRep_ι, map_mul (chartOp F), map_mul (chartOp F)]

end BocaMap

/-! ## Section 5: the null-word regression check on the Boca map -/

section NullRegression

open Row12TwoCopyOperatorBridge

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F % 4 = 1)
  (A : AlphabetStage) (M : PointedModel) (β₁ : ℝ)

/-- The Boca image of the null word: the null factor lies in the multiplicative domain, so
`Φ((1 + 4 (B_0 - X²)) Z) = ((3/q) I + (6/q) J) V'` with `V' = ∑ s_i p_i(V)`. There is no
`Q D W` term. -/
theorem bocaMap_nullTestWord :
    bocaMap hq A M 0 β₁ (bocaWord hq A M 0 β₁ nullTestWord) =
      chartOp F (((3 / (Fintype.card F : ℝ)) • 1 + (6 / (Fintype.card F : ℝ)) • chartOnes) *
        diagF F (polyDilate A.s id)) := by
  rw [nullTestWord, map_mul (bocaWord hq A M 0 β₁), bocaWord_nullFactor, bocaMap_mul_left,
    chartRep_nullModel, bocaMap_vertex, map_mul (chartOp F)]

include hq in
/-- The normalized Hilbert–Schmidt norm of `N · diag(d)` for `N = (3/q) I + (6/q) J`:
exactly `(9/q) τ(diag(d)²)`, by `4 |D| = q - 5`. -/
theorem normTrace_null_mul_diagonal_gram (d : Spectral.localSet F → ℝ) :
    normTrace ((((3 / (Fintype.card F : ℝ)) • 1 + (6 / (Fintype.card F : ℝ)) • chartOnes) *
        Matrix.diagonal d)ᵀ *
      (((3 / (Fintype.card F : ℝ)) • 1 + (6 / (Fintype.card F : ℝ)) • chartOnes) *
        Matrix.diagonal d)) =
      9 / (Fintype.card F : ℝ) * ((∑ x, d x ^ 2) / (Fintype.card (Spectral.localSet F) : ℝ)) := by
  have h4 := Spectral.four_mul_card_localSet hq
  have h5 : 5 ≤ Fintype.card F := Basic.card_ge_five_of_card_mod_four hq
  have hn : 4 * (Fintype.card (Spectral.localSet F) : ℝ) = (Fintype.card F : ℝ) - 5 := by
    have h' : 4 * (Spectral.localSet F).card + 5 = Fintype.card F := by omega
    have hc : ((4 * (Spectral.localSet F).card + 5 : ℕ) : ℝ) = (Fintype.card F : ℝ) := by
      exact_mod_cast h'
    push_cast at hc
    have hcard : (Fintype.card (Spectral.localSet F) : ℝ) = ((Spectral.localSet F).card : ℝ) := by
      simp
    rw [hcard]
    linarith
  have hq0 : (0 : ℝ) < Fintype.card F := by
    have : (5 : ℝ) ≤ Fintype.card F := by exact_mod_cast h5
    linarith
  set N : ChartMat F :=
    (3 / (Fintype.card F : ℝ)) • 1 + (6 / (Fintype.card F : ℝ)) • chartOnes with hNdef
  set q : ℝ := (Fintype.card F : ℝ)
  set n : ℝ := (Fintype.card (Spectral.localSet F) : ℝ)
  have hentry (y x : Spectral.localSet F) :
      (N * Matrix.diagonal d) y x = ((3 / q) * (if y = x then 1 else 0) + 6 / q) * d x := by
    rw [Matrix.mul_diagonal]
    simp [N, chartOnes, Matrix.one_apply, q]
  have hrow (x : Spectral.localSet F) :
      ∑ y, ((3 / q) * (if y = x then 1 else 0) + 6 / q) ^ 2 = 9 / q := by
    have hy (y : Spectral.localSet F) : ((3 / q) * (if y = x then 1 else 0) + 6 / q) ^ 2 =
        (if y = x then (3 / q) ^ 2 + 2 * (3 / q) * (6 / q) else 0) + (6 / q) ^ 2 := by
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun y _ => hy y, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (3 / q) ^ 2 + 2 * (3 / q) * (6 / q) + n * (6 / q) ^ 2 = 9 / q
    field_simp
    nlinarith
  unfold normTrace
  rw [Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, hentry]
  have hx (x : Spectral.localSet F) :
      ∑ y, ((3 / q) * (if y = x then 1 else 0) + 6 / q) * d x *
          (((3 / q) * (if y = x then 1 else 0) + 6 / q) * d x) = 9 / q * d x ^ 2 := by
    rw [← hrow x, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [Finset.sum_congr rfl fun x _ => hx x, ← Finset.mul_sum, mul_div_assoc]

/-- The regression check of : for the Boca map,
`τ_p(Φ(x)ᵀ Φ(x)) = (9/q) τ(V'²) ≤ 36/q` for the null word `x`, for every field of order
`q ≡ 1 (mod 4)`. The zero-extended dilations give at least the average fiber variance
instead (`normTrace_fibCompress_null_gram_ge`). -/
theorem tau_bocaMap_nullTestWord_gram_le :
    let Y := (bocaMap hq A M 0 β₁).matrix (bocaWord hq A M 0 β₁ nullTestWord)
    Frame.τ (Yᵀ * Y) ≤ 36 / (Fintype.card F : ℝ) := by
  intro Y
  have hY : Y = toFrameMat F
      (((3 / (Fintype.card F : ℝ)) • 1 + (6 / (Fintype.card F : ℝ)) • chartOnes) *
        Matrix.diagonal fun x => polyDilate A.s id (Quartet.vertexV F x)) := by
    change coords (chartN F) (bocaMap hq A M 0 β₁ (bocaWord hq A M 0 β₁ nullTestWord)) = _
    rw [bocaMap_nullTestWord, coords_chartOp]
    rfl
  rw [hY, ← toFrameMat_transpose, ← map_mul, tau_toFrameMat, normTrace_null_mul_diagonal_gram hq]
  have hq0 : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hd (x : Spectral.localSet F) : polyDilate A.s id (Quartet.vertexV F x) ^ 2 ≤ 4 := by
    have h := abs_polyDilate_le (a := id) (M := 2) (fun y hy => abs_le.mpr hy) A.s
      (Quartet.vertexV F x)
    nlinarith [abs_nonneg (polyDilate A.s id (Quartet.vertexV F x)),
      sq_abs (polyDilate A.s id (Quartet.vertexV F x))]
  have hs : (∑ x, polyDilate A.s id (Quartet.vertexV F x) ^ 2) /
      (Fintype.card (Spectral.localSet F) : ℝ) ≤ 4 := by
    rcases Nat.eq_zero_or_pos (Fintype.card (Spectral.localSet F)) with h0 | hpos
    · rw [h0, Nat.cast_zero, div_zero]
      norm_num
    · rw [div_le_iff₀ (by exact_mod_cast hpos)]
      calc (∑ x, polyDilate A.s id (Quartet.vertexV F x) ^ 2)
          ≤ ∑ _x : Spectral.localSet F, (4 : ℝ) := Finset.sum_le_sum fun x _ => hd x
        _ = 4 * (Fintype.card (Spectral.localSet F) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  calc 9 / (Fintype.card F : ℝ) * ((∑ x, polyDilate A.s id (Quartet.vertexV F x) ^ 2) /
        (Fintype.card (Spectral.localSet F) : ℝ))
      ≤ 9 / (Fintype.card F : ℝ) * 4 := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 36 / (Fintype.card F : ℝ) := by ring

end NullRegression

/-! ## Section 6: the fixed-alphabet Boca frames along a clique sequence -/

section Frames

open ContinuousLinearMap in
/-- Kadison–Schwarz and trace Jensen for a two-positive map into `ℝ^d`:
`τ((Φ(T)ᵀ Φ(T))^m) ≤ τ(Φ(T* T)^m) ≤ τ(Φ((T* T)^m))`. -/
theorem UCP2.tau_gram_pow_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {d : ℕ} (Φ : UCP2 H (EuclideanSpace ℝ (Fin d))) (T : H →L[ℝ] H)
    (m : ℕ) :
    Frame.τ (((Φ.matrix T)ᵀ * Φ.matrix T) ^ m) ≤ Frame.τ (Φ.matrix ((T.adjoint * T) ^ m)) := by
  have hP : ((Φ.matrix T)ᵀ * Φ.matrix T).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (Φ.matrix T)
  have hpos : (Φ (T.adjoint * T) - (Φ T).adjoint * Φ T).IsPositive := by
    refine (isPositive_iff' _).mpr ⟨?_, fun x => ?_⟩
    · rw [← star_eq_adjoint, ← star_eq_adjoint]
      exact (Φ.map_selfAdjoint (IsSelfAdjoint.star_mul_self T)).sub
        (IsSelfAdjoint.star_mul_self (Φ T))
    · rw [real_inner_comm, sub_apply, inner_sub_right, sub_nonneg]
      exact kadison_schwarz_form Φ T x
  have hKS : (Φ.matrix (T.adjoint * T) - (Φ.matrix T)ᵀ * Φ.matrix T).PosSemidef := by
    have e : (Φ.matrix T)ᵀ * Φ.matrix T = coords d ((Φ T).adjoint * Φ T) := by
      rw [← star_eq_adjoint, map_mul (coords d), coords_star, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      rfl
    have e2 : Φ.matrix (T.adjoint * T) = coords d (Φ (T.adjoint * T)) := rfl
    rw [e, e2, ← map_sub]
    exact (coords_positive _).mpr hpos
  have h1 := CliqueBocaFrameBridge.trace_pow_le_of_loewner_le hP hKS m
  have h2 := trace_jensen_shift Φ (M := 0) (Y := T.adjoint * T)
    (by rw [zero_smul, zero_add]; exact isPositive_adjoint_comp_self T) m
  simp only [zero_smul, zero_add] at h2
  exact (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)).trans h2

variable (seq : PrimeCliqueSeq)

theorem card_zmod_mod_four (k : ℕ) [Fact (seq.p k).Prime] :
    Fintype.card (ZMod (seq.p k)) % 4 = 1 := by
  simpa [ZMod.card] using seq.mod_four k

variable (A : AlphabetStage) (M : PointedModel) (β₀ β₁ : ℝ)

/-- The word sample `x ↦ Φ_{p,n}(x)` at step `k`, as a matrix on the chart. -/
def bocaY (k : ℕ) : ChartWord →ₗ[ℝ] Frame.Mat (chartDim seq k) :=
  have : Fact (seq.p k).Prime := seq.prime k
  (bocaMap (card_zmod_mod_four seq k) A M β₀ β₁).matrix.comp
    (bocaWord (card_zmod_mod_four seq k) A M β₀ β₁).toLinearMap

/-- The manuscript moment `τ_p Φ_{p,n}((ŷ* ŷ)^m)` of `eq:dilationmoment` at step `k`. -/
def bocaGramMoment (k : ℕ) (x : ChartWord) (m : ℕ) : ℝ :=
  have : Fact (seq.p k).Prime := seq.prime k
  Frame.τ ((bocaMap (card_zmod_mod_four seq k) A M β₀ β₁).matrix
    (((bocaWord (card_zmod_mod_four seq k) A M β₀ β₁ x).adjoint *
      bocaWord (card_zmod_mod_four seq k) A M β₀ β₁ x) ^ m))

theorem bocaY_apply (k : ℕ) [Fact (seq.p k).Prime] (x : ChartWord) :
    bocaY seq A M β₀ β₁ k x = coords (chartN (ZMod (seq.p k)))
      (bocaMap (card_zmod_mod_four seq k) A M β₀ β₁
        (bocaWord (card_zmod_mod_four seq k) A M β₀ β₁ x)) := rfl

theorem chartFrameAt_eq (k : ℕ) [Fact (seq.p k).Prime] :
    chartFrameAt seq k = toFrameMat (ZMod (seq.p k)) (Spectral.cliqueFrame (seq.S k)) := rfl

theorem bocaY_one (k : ℕ) : bocaY seq A M β₀ β₁ k 1 = 1 := by
  have : Fact (seq.p k).Prime := seq.prime k
  rw [bocaY_apply, map_one, bocaMap_one, map_one]
  rfl

/-- The trace field of the frames is dominated by the manuscript moment. -/
theorem tau_bocaY_gram_le (k : ℕ) (x : ChartWord) (m : ℕ) :
    Frame.τ (((bocaY seq A M β₀ β₁ k x)ᵀ * bocaY seq A M β₀ β₁ k x) ^ m) ≤
      bocaGramMoment seq A M β₀ β₁ k x m := by
  have : Fact (seq.p k).Prime := seq.prime k
  exact UCP2.tau_gram_pow_le _ _ m

theorem bocaY_vertex (k : ℕ) (a : ℝ → ℝ) (ha : ContinuousOn a (Icc (-2 : ℝ) 2)) :
    Frame.τ (chartFrameAt seq k * bocaY seq A M β₀ β₁ k (vertexWord a ha)) =
      seq.vertexTrace k (polyDilate A.s a) := by
  have : Fact (seq.p k).Prime := seq.prime k
  change Frame.τ (toFrameMat (ZMod (seq.p k)) (Spectral.cliqueFrame (seq.S k)) *
    coords (chartN (ZMod (seq.p k))) (bocaMap (card_zmod_mod_four seq k) A M β₀ β₁
      (bocaWord (card_zmod_mod_four seq k) A M β₀ β₁ (vertexWord a ha)))) = _
  rw [bocaMap_vertex, coords_chartOp, tau_toFrameMat_mul]
  rfl

theorem bocaY_sandwich (hc : M.Centered) (k : ℕ) (j : Fin 3) (a b : ℝ → ℝ)
    (ha : ContinuousOn a (Icc (-2 : ℝ) 2)) (hb : ContinuousOn b (Icc (-2 : ℝ) 2)) :
    Frame.τ (chartFrameAt seq k * bocaY seq A M β₀ β₁ k
        (vertexWord a ha * FreeAlgebra.ι ℝ (Sum.inr j) * vertexWord b hb)) =
      (have : Fact (seq.p k).Prime := seq.prime k
       normTrace (Spectral.cliqueFrame (seq.S k) * diagF (ZMod (seq.p k)) (polyDilate A.s a) *
         chartGens β₀ β₁ j * diagF (ZMod (seq.p k)) (polyDilate A.s b))) := by
  have : Fact (seq.p k).Prime := seq.prime k
  change Frame.τ (toFrameMat (ZMod (seq.p k)) (Spectral.cliqueFrame (seq.S k)) *
    coords (chartN (ZMod (seq.p k))) (bocaMap (card_zmod_mod_four seq k) A M β₀ β₁
      (bocaWord (card_zmod_mod_four seq k) A M β₀ β₁
        (vertexWord a ha * FreeAlgebra.ι ℝ (Sum.inr j) * vertexWord b hb)))) = _
  rw [bocaMap_sandwich _ A M β₀ β₁ hc, coords_chartOp, tau_toFrameMat_mul]
  simp only [Matrix.mul_assoc]

theorem bocaY_edge (hc : M.Centered) (k : ℕ) (a b : ℝ → ℝ)
    (ha : ContinuousOn a (Icc (-2 : ℝ) 2)) (hb : ContinuousOn b (Icc (-2 : ℝ) 2)) :
    Frame.τ (chartFrameAt seq k * bocaY seq A M β₀ β₁ k
        (vertexWord a ha * edgeLetter * vertexWord b hb)) =
      seq.edgeTrace k (polyDilate A.s a) (polyDilate A.s b) :=
  bocaY_sandwich seq A M β₀ β₁ hc k 0 a b ha hb

theorem bocaY_marked₀ (hc : M.Centered) (k : ℕ) (a b : ℝ → ℝ)
    (ha : ContinuousOn a (Icc (-2 : ℝ) 2)) (hb : ContinuousOn b (Icc (-2 : ℝ) 2)) :
    Frame.τ (chartFrameAt seq k * bocaY seq A M β₀ β₁ k
        (vertexWord a ha * markedLetter₀ * vertexWord b hb)) =
      seq.markedTrace k β₀ (polyDilate A.s a) (polyDilate A.s b) :=
  bocaY_sandwich seq A M β₀ β₁ hc k 1 a b ha hb

theorem bocaY_marked₁ (hc : M.Centered) (k : ℕ) (a b : ℝ → ℝ)
    (ha : ContinuousOn a (Icc (-2 : ℝ) 2)) (hb : ContinuousOn b (Icc (-2 : ℝ) 2)) :
    Frame.τ (chartFrameAt seq k * bocaY seq A M β₀ β₁ k
        (vertexWord a ha * markedLetter₁ * vertexWord b hb)) =
      seq.markedTrace k β₁ (polyDilate A.s a) (polyDilate A.s b) :=
  bocaY_sandwich seq A M β₀ β₁ hc k 2 a b ha hb

/-- The fixed-alphabet Boca frames: the clique frame `F_p`, the identity positive map, and the
word sample `Φ_{p,n}(x)`, so that the sample is `τ_p(F_p Φ_{p,n}(x))` (`thm:faces`). -/
def bocaFrames : MatrixFrames ChartWord where
  d p := chartDim seq (chartIndex seq p)
  n p := chartDim seq (chartIndex seq p)
  W p := chartFrameAt seq (chartIndex seq p)
  Ψ _ := LinearMap.id
  Y p := bocaY seq A M β₀ β₁ (chartIndex seq p)

theorem bocaFrames_sample {p k : ℕ} (hk : chartIndex seq p = k) (x : ChartWord) :
    (bocaFrames seq A M β₀ β₁).sample p x =
      Frame.τ (chartFrameAt seq k * bocaY seq A M β₀ β₁ k x) := by
  subst hk
  rfl

theorem bocaFrames_gram {p k : ℕ} (hk : chartIndex seq p = k) (x : ChartWord) (m : ℕ) :
    Frame.τ ((bocaFrames seq A M β₀ β₁).Ψ p
      ((((bocaFrames seq A M β₀ β₁).Y p x)ᵀ * (bocaFrames seq A M β₀ β₁).Y p x) ^ m)) =
      Frame.τ (((bocaY seq A M β₀ β₁ k x)ᵀ * bocaY seq A M β₀ β₁ k x) ^ m) := by
  subst hk
  rfl

/-- The moment bounds `eq:dilationmoment` at a fixed alphabet, in frame form:
`τ_p((Φ_p(x)ᵀ Φ_p(x))^{2k}) ≤ ‖x‖^{4k} + C^{2k}/√p` at `k = ⌊K log log p⌋`. The constant may
depend on the word and on the alphabet. -/
structure BocaFrameMomentBounds {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (L : ChartWord →ₗ[ℝ] (G →L[ℝ] G)) : Prop where
  trace : ∀ x : ChartWord, ∃ C_B : ℝ, ∀ K : ℝ, 0 < K → ∀ᶠ k in atTop,
    Frame.τ (((bocaY seq A M β₀ β₁ k x)ᵀ * bocaY seq A M β₀ β₁ k x) ^
        (2 * Frame.momentOrder K (seq.p k))) ≤
      ‖L x‖ ^ (4 * Frame.momentOrder K (seq.p k)) +
        C_B ^ (2 * Frame.momentOrder K (seq.p k)) / Real.sqrt (seq.p k)

/-- The manuscript form of `eq:dilationmoment` at a fixed alphabet:
`τ_p Φ_{p,n}((ŷ* ŷ)^{2k}) ≤ ‖x‖^{4k} + C^{2k}/√p`. -/
structure BocaManuscriptMomentBounds {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] (L : ChartWord →ₗ[ℝ] (G →L[ℝ] G)) : Prop where
  trace : ∀ x : ChartWord, ∃ C_B : ℝ, ∀ K : ℝ, 0 < K → ∀ᶠ k in atTop,
    bocaGramMoment seq A M β₀ β₁ k x (2 * Frame.momentOrder K (seq.p k)) ≤
      ‖L x‖ ^ (4 * Frame.momentOrder K (seq.p k)) +
        C_B ^ (2 * Frame.momentOrder K (seq.p k)) / Real.sqrt (seq.p k)

/-- The manuscript form implies the frame form, by Kadison–Schwarz and trace Jensen for
`Φ_{p,n}`. -/
theorem BocaManuscriptMomentBounds.toFrame {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] {L : ChartWord →ₗ[ℝ] (G →L[ℝ] G)}
    (h : BocaManuscriptMomentBounds seq A M β₀ β₁ L) : BocaFrameMomentBounds seq A M β₀ β₁ L where
  trace x := by
    obtain ⟨C, hC⟩ := h.trace x
    exact ⟨C, fun K hK => (hC K hK).mono fun k hk =>
      (tau_bocaY_gram_le seq A M β₀ β₁ k x _).trans hk⟩

/-- The fixed-alphabet Boca frames satisfy `MatrixFrames.MomentBounds` from the frame-form
moment bounds alone: the frame bound comes from `lem:frame` (`thm:rich`), and the positive-map
conditions hold for the identity. -/
theorem bocaFrames_momentBounds (hmono : StrictMono seq.p) {c : ℝ} (hc : 0 < c)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c))
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {L : ChartWord →ₗ[ℝ] (G →L[ℝ] G)} (hL : L 1 = 1)
    (h : BocaFrameMomentBounds seq A M β₀ β₁ L) :
    (bocaFrames seq A M β₀ β₁).MomentBounds (Filter.map seq.p atTop) 1 L where
  unit := hL
  eval_unit := Eventually.of_forall fun p => bocaY_one seq A M β₀ β₁ (chartIndex seq p)
  frame := by
    obtain ⟨C, hC⟩ := CliqueFrameSecondMoment.chartMomentBounds_frame_of_ratio seq hc hratio
    refine ⟨C, Filter.eventually_map.mpr ?_⟩
    filter_upwards [hC] with k hk
    obtain ⟨h1, h2, h3⟩ := chartFrames_W_props seq β₀ β₁ (chartIndex_p seq hmono k)
    exact ⟨h1, h2, h3.trans_le hk⟩
  positive_map _ := Eventually.of_forall fun _ =>
    ⟨rfl, rfl, fun _ hA => hA, fun B _ => by
      change (B ^ 2 - B ^ 2).PosSemidef
      rw [sub_self]
      exact Matrix.PosSemidef.zero⟩
  trace x := by
    obtain ⟨C, hC⟩ := h.trace x
    refine ⟨C, fun K hK => Filter.eventually_map.mpr ?_⟩
    filter_upwards [hC K hK] with k hk
    change Frame.τ ((bocaFrames seq A M β₀ β₁).Ψ (seq.p k)
      ((((bocaFrames seq A M β₀ β₁).Y (seq.p k) x)ᵀ *
        (bocaFrames seq A M β₀ β₁).Y (seq.p k) x) ^
          (2 * Frame.momentOrder K (seq.p k)))) ≤ _
    rw [bocaFrames_gram seq A M β₀ β₁ (chartIndex_p seq hmono k)]
    exact hk

end Frames

/-! ## Section 7: Row 9 with the order of limits of the manuscript -/

section Row9

/-- Comparison spaces for the fixed alphabets: at stage `n` a representation `L_n` of the chart
words (in the paper, the reduced free product of the stage-`n` alphabet with the second
factor), whose norms converge to those of the cubic comparison space as `n → ∞` (the quantile
coupling of `thm:faces`). -/
structure StageComparison where
  G : ℕ → Type
  [normed : ∀ n, NormedAddCommGroup (G n)]
  [ips : ∀ n, InnerProductSpace ℝ (G n)]
  L : ∀ n, ChartWord →ₗ[ℝ] (G n →L[ℝ] G n)
  unit : ∀ n, L n 1 = 1
  separable : ∀ n, SeparableSpace (LinearMap.range (L n))
  norm_tendsto : ∀ x, Tendsto (fun n => ‖L n x‖) atTop
    (𝓝 ‖compWord (Realization.Z Realization.cubicLaw) (Realization.Xlift Realization.cubicLaw)
      (Realization.B₀lift Realization.cubicLaw) Realization.weightedB x‖)

attribute [instance] StageComparison.normed StageComparison.ips

/-- If the sample at every fixed alphabet `n` converges along the primes to `I n`, and
`I n → I'`, then the iterated limit state takes the value `I'`. -/
theorem iterated_limit_value {σ : ℕ → ℕ → ℕ} {τ : ℕ → ℕ} (hσ : ∀ n, StrictMono (σ n))
    (hτ : StrictMono τ) {s : ℕ → ℕ → ℝ} {a I : ℕ → ℝ} {I' r : ℝ}
    (hin : ∀ n, Tendsto (fun k => s n (σ n k)) atTop (𝓝 (a n)))
    (hs : ∀ n, Tendsto (s n) atTop (𝓝 (I n))) (hI : Tendsto I atTop (𝓝 I'))
    (hout : Tendsto (fun k => a (τ k)) atTop (𝓝 r)) : r = I' := by
  have ha : a = I := funext fun n => tendsto_nhds_unique (hin n)
    ((hs n).comp (hσ n).tendsto_atTop)
  subst ha
  exact tendsto_nhds_unique hout (hI.comp hτ.tendsto_atTop)

/-- Integrals against one probability measure of eventually uniformly close functions. -/
theorem tendsto_integral_of_eventually {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {G : ℕ → X → ℝ} {F : X → ℝ} (hG : ∀ n, Integrable (G n) μ)
    (hF : Integrable F μ) (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᵐ v ∂μ, |G n v - F v| ≤ ε) :
    Tendsto (fun n => ∫ v, G n v ∂μ) atTop (𝓝 (∫ v, F v ∂μ)) := by
  have h := (tendsto_integral_sub_of_eventually (fun _ => μ) (fun _ => inferInstance) hG
    (F := fun _ => F) (fun _ => hF) hb).add_const (∫ v, F v ∂μ)
  simpa only [sub_add_cancel, zero_add] using h

variable (seq : PrimeCliqueSeq) {ν : Measure (Fin 5 → ℝ)} [IsProbabilityMeasure ν]
  (hν : seq.WeaklyConvergesTo ν) {c : ℝ}
  (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c))

include hν in
/-- The fixed-alphabet vertex limit: `τ_p(F_p (J^{(n)} a)(V)) → E[(J^{(n)} a)(V_0)]`. -/
theorem tendsto_vertexTrace_stage (n : ℕ) {a : ℝ → ℝ} :
    Tendsto (fun k => seq.vertexTrace k (polyDilate (CubicFiber.stage n) a)) atTop
      (𝓝 (∫ v, polyDilate (CubicFiber.stage n) a (v 0) ∂ν)) := by
  have : IsProbabilityMeasure (ν.map fun v => v 0) := isProbabilityMeasure_marginal0 ν
  have hcont := (continuous_polyDilate (CubicFiber.stage n) a).continuousOn
    (s := Icc (-2 : ℝ) 2)
  have h := seq.tendsto_vertexTrace hν (integral_marginal0_bcf ν) hcont
  rwa [integral_map_coord_of_continuousOn (limit_fiveFace_support seq hν) hcont 0] at h

/-- The alphabet limit of the vertex integrals, `n → ∞`. -/
theorem tendsto_integral_vertex_stage {a : ℝ → ℝ} (ha : ContinuousOn a (Icc (-2 : ℝ) 2)) :
    Tendsto (fun n => ∫ v, polyDilate (CubicFiber.stage n) a (v 0) ∂ν) atTop
      (𝓝 (∫ v, dilate a (v 0) ∂ν)) := by
  obtain ⟨M, -, hM⟩ := exists_Icc_bound ha
  refine tendsto_integral_of_eventually ν (fun n => ?_) ?_ fun ε hε => ?_
  · exact Integrable.of_bound
      ((continuous_polyDilate _ a).comp (continuous_apply 0)).aestronglyMeasurable M
      (ae_of_all _ fun v => by rw [Real.norm_eq_abs]; exact abs_polyDilate_le hM _ _)
  · exact Integrable.of_bound
      ((continuous_dilate ha).comp (continuous_apply 0)).aestronglyMeasurable M
      (ae_of_all _ fun v => by rw [Real.norm_eq_abs]; exact abs_dilate_le hM _)
  · filter_upwards [eventually_abs_polyDilate_sub_le ha (m := id) tendsto_id hε] with n hn
    exact ae_of_all _ fun v => hn (v 0)

/-- The alphabet limit of the pair integrals. -/
theorem tendsto_integral_pair_stage {a b : ℝ → ℝ} (ha : ContinuousOn a (Icc (-2 : ℝ) 2))
    (hb : ContinuousOn b (Icc (-2 : ℝ) 2)) :
    Tendsto (fun n => ∫ v, polyDilate (CubicFiber.stage n) a (v 0) *
        polyDilate (CubicFiber.stage n) b (v 1) ∂ν) atTop
      (𝓝 (∫ v, dilate a (v 0) * dilate b (v 1) ∂ν)) := by
  obtain ⟨M, -, hMp, hMd, hlim⟩ := exists_pair_bound ha hb (m := id) tendsto_id
  refine tendsto_integral_of_eventually ν (fun n => ?_) ?_ fun ε hε => ?_
  · exact Integrable.of_bound (((continuous_polyDilate _ a).comp (continuous_apply 0)).mul
      ((continuous_polyDilate _ b).comp (continuous_apply 1))).aestronglyMeasurable M
      (ae_of_all _ fun v => by rw [Real.norm_eq_abs]; exact hMp _ _ _)
  · exact Integrable.of_bound (((continuous_dilate ha).comp (continuous_apply 0)).mul
      ((continuous_dilate hb).comp (continuous_apply 1))).aestronglyMeasurable M
      (ae_of_all _ fun v => by rw [Real.norm_eq_abs]; exact hMd _ _)
  · filter_upwards [hlim ε hε] with n hn
    exact ae_of_all _ fun v => hn _ _

include hν in
/-- The alphabet limit of the marked integrals. -/
theorem tendsto_integral_marked_stage {a b : ℝ → ℝ} (ha : ContinuousOn a (Icc (-2 : ℝ) 2))
    (hb : ContinuousOn b (Icc (-2 : ℝ) 2)) :
    Tendsto (fun n => ∫ v, polyDilate (CubicFiber.stage n) a (v 0) *
        polyDilate (CubicFiber.stage n) b (v 1) * v 2 ∂ν) atTop
      (𝓝 (∫ v, dilate a (v 0) * dilate b (v 1) * v 2 ∂ν)) := by
  obtain ⟨M, hM0, hMp, hMd, hlim⟩ := exists_pair_bound ha hb (m := id) tendsto_id
  have hs := limit_fiveFace_support seq hν
  have hthird {u : ℝ} (hu : |u| ≤ M) {v : Fin 5 → ℝ} (hv : ∀ i, v i ∈ Icc (-2 : ℝ) 2) :
      ‖u * v 2‖ ≤ M * 2 := by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hu (abs_le.mpr (hv 2)) (abs_nonneg _) hM0
  refine tendsto_integral_of_eventually ν (fun n => ?_) ?_ fun ε hε => ?_
  · refine Integrable.of_bound ?_ (M * 2) ?_
    · exact ((((continuous_polyDilate _ a).comp (continuous_apply 0)).mul
        ((continuous_polyDilate _ b).comp (continuous_apply 1))).mul
          (continuous_apply 2)).aestronglyMeasurable
    · filter_upwards [hs] with v hv
      exact hthird (hMp _ _ _) hv
  · refine Integrable.of_bound ?_ (M * 2) ?_
    · exact ((((continuous_dilate ha).comp (continuous_apply 0)).mul
        ((continuous_dilate hb).comp (continuous_apply 1))).mul
          (continuous_apply 2)).aestronglyMeasurable
    · filter_upwards [hs] with v hv
      exact hthird (hMd _ _) hv
  · filter_upwards [hlim (ε / 2) (half_pos hε)] with n hn
    filter_upwards [hs] with v hv
    rw [← sub_mul, abs_mul]
    have h2 : |v 2| ≤ 2 := abs_le.mpr (hv 2)
    calc _ ≤ ε / 2 * 2 := mul_le_mul (hn (v 0) (v 1)) h2 (abs_nonneg _) (by positivity)
      _ = ε := by ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (Z : VertexAlgebra →ₐ[ℝ] (H →L[ℝ] H)) (X B₀ B : H →L[ℝ] H)

include hν hratio in
/-- The face identities of `thm:faces` for the lifted laws, from the iterated limit: the
sample at fixed alphabet `n` converges along the primes to the stage-`n` face integral
(`tendsto_vertexTrace`, `tendsto_edgeTrace`, `tendsto_markedTrace`), and these converge to the
lifted face integrals as `n → ∞` (`tendstoUniformly_polyDilate`). -/
theorem faceIdentities_of_stage_limits (hmono : StrictMono seq.p) (M : PointedModel)
    (hc : M.Centered) (β₁ : ℝ) (ρ : (H →L[ℝ] H) →L[ℝ] ℝ)
    (key : ∀ (x : ChartWord) (I : ℕ → ℝ) (I' : ℝ),
      (∀ n, Tendsto (fun k => (bocaFrames seq (stageAlphabet n) M 0 β₁).sample (seq.p k) x)
        atTop (𝓝 (I n))) → Tendsto I atTop (𝓝 I') → ρ (compWord Z X B₀ B x) = I') :
    FaceIdentities (liftedOneFaceLaw ν) (liftedFiveFaceLaw ν) c ρ.toLinearMap Z X B₀ B where
  vertex a ha := by
    have h := key (vertexWord a ha) _ _ (fun n => (tendsto_vertexTrace_stage seq hν n).congr
      fun k => by
        rw [bocaFrames_sample seq _ M 0 β₁ (chartIndex_p seq hmono k), bocaY_vertex]
        rfl) (tendsto_integral_vertex_stage ha)
    rw [compWord_vertexWord] at h
    rw [ContinuousLinearMap.coe_coe, h, integral_liftedOneFaceLaw ν ha]
  edge a b ha hb := by
    have h := key (vertexWord a ha * edgeLetter * vertexWord b hb) _ _
      (fun n => (seq.tendsto_edgeTrace hν hratio
        (continuous_polyDilate (CubicFiber.stage n) a).continuousOn
        (continuous_polyDilate (CubicFiber.stage n) b).continuousOn).congr fun k => by
          rw [bocaFrames_sample seq _ M 0 β₁ (chartIndex_p seq hmono k),
            bocaY_edge seq _ M 0 β₁ hc]
          rfl)
      ((tendsto_integral_pair_stage ha hb).const_mul c)
    simp only [map_mul, compWord_vertexWord, compWord_edgeLetter] at h
    rw [ContinuousLinearMap.coe_coe, h, integral_lifted_pair ν (by decide) ha hb]
  marked Y hY a b ha hb := by
    have hlim := (tendsto_integral_marked_stage seq hν ha hb).const_mul (3 / 4 * c)
    rw [integral_lifted_marked (limit_fiveFace_support seq hν) ha hb]
    rcases hY with rfl | rfl
    · have h := key (vertexWord a ha * markedLetter₀ * vertexWord b hb) _ _
        (fun n => (seq.tendsto_markedTrace hν hratio 0
          (continuous_polyDilate (CubicFiber.stage n) a).continuousOn
          (continuous_polyDilate (CubicFiber.stage n) b).continuousOn).congr fun k => by
            rw [bocaFrames_sample seq _ M 0 β₁ (chartIndex_p seq hmono k),
              bocaY_marked₀ seq _ M 0 β₁ hc]
            rfl) hlim
      simp only [map_mul, compWord_vertexWord, compWord_markedLetter₀] at h
      rw [ContinuousLinearMap.coe_coe, h]
    · have h := key (vertexWord a ha * markedLetter₁ * vertexWord b hb) _ _
        (fun n => (seq.tendsto_markedTrace hν hratio β₁
          (continuous_polyDilate (CubicFiber.stage n) a).continuousOn
          (continuous_polyDilate (CubicFiber.stage n) b).continuousOn).congr fun k => by
            rw [bocaFrames_sample seq _ M 0 β₁ (chartIndex_p seq hmono k),
              bocaY_marked₁ seq _ M 0 β₁ hc]
            rfl) hlim
      simp only [map_mul, compWord_vertexWord, compWord_markedLetter₁] at h
      rw [ContinuousLinearMap.coe_coe, h]

open Realization

/-- Row 9 input with the order of limits of the manuscript (`paper.tex`, `lem:lift` and
`thm:faces`): along every strictly increasing prime clique sequence of ratio `0.65785` with
weakly convergent five-face laws there are a centered pointed model of the second factor, a
parameter `β₁`, and stage comparisons `L_n` with `‖L_n x‖ → ‖x‖_cubic`, such that at every
fixed alphabet stage `n` the Boca map `Φ_{p,n}` (with `β₀ = 0`) satisfies the moment bounds of
`eq:dilationmoment` against `L_n`, with constants depending on the word and on `n`. -/
def Row9BocaFixedAlphabetHypothesis : Prop :=
  ∀ (seq : PrimeCliqueSeq) (ν : ProbabilityMeasure (Fin 5 → ℝ)), StrictMono seq.p →
    Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop
      (𝓝 (65785 / 100000)) →
    Tendsto seq.fiveFaceProb atTop (𝓝 ν) →
    ∃ M : PointedModel, M.Centered ∧ ∃ (β₁ : ℝ) (S : StageComparison),
      ∀ n, BocaFrameMomentBounds seq (stageAlphabet n) M 0 β₁ (S.L n)

/-- Row 9 (`0.65785`) through the unital Boca free product, in the order of limits of the
manuscript: fixed alphabet first (a state at each stage `n` from the frame bound of
`lem:frame` and the fixed-alphabet moment bounds), primes second, alphabet limit last
(`MatrixFrames.exists_iterated_limit_state`). The Boca map, its positivity, the
multiplicative domain, the centered sandwiches, the face limits at fixed alphabet, the
alphabet limit `J^{(n)} → J`, the lifted face laws and the cubic contradiction are proved. -/
theorem paleyCliqueConst_lt_65785_of_boca_fixed_alphabet_moments
    (h : Row9BocaFixedAlphabetHypothesis) :
    paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) := by
  by_contra! hle
  obtain ⟨seq, ν, hmono, _, hratio, hν, _⟩ :=
    Higher.SignedChainBridge.exists_weakLimit_primeCliqueSeq_of_le_paleyCliqueConst
      (by norm_num) hle
  obtain ⟨M, hc, β₁, S, hb⟩ := h seq ν hmono hratio hν
  have hνw := (seq.weaklyConvergesTo_iff_tendsto ν).mpr hν
  have := separableSpace_range_compWord (Z cubicLaw) (Z_symm cubicLaw) (Xlift cubicLaw)
    (B₀lift cubicLaw) weightedB
  have : ∀ n, SeparableSpace (LinearMap.range (S.L n)) := S.separable
  have hMB (n : ℕ) := bocaFrames_momentBounds seq (stageAlphabet n) M 0 β₁ hmono
    (by norm_num) hratio (S.unit n) (hb n)
  obtain ⟨σ, τ, a, ρ, hσ, hτ, -, -, hpos, hin, hout⟩ :=
    MatrixFrames.exists_iterated_limit_state S.L
      (L := (compWord (Z cubicLaw) (Xlift cubicLaw) (B₀lift cubicLaw) weightedB).toLinearMap)
      (compWord (Z cubicLaw) (Xlift cubicLaw) (B₀lift cubicLaw) weightedB).map_one
      S.norm_tendsto (fun n => bocaFrames seq (stageAlphabet n) M 0 β₁) hMB
      hmono.tendsto_atTop tendsto_map
  have hid := faceIdentities_of_stage_limits seq hνw hratio (Z cubicLaw) (Xlift cubicLaw)
    (B₀lift cubicLaw) weightedB hmono M hc β₁ ρ fun x I I' hs hI =>
      iterated_limit_value hσ hτ (s := fun n k =>
        (bocaFrames seq (stageAlphabet n) M 0 β₁).sample (seq.p k) x)
        (fun n => hin n x) hs hI (hout x)
  have : IsProbabilityMeasure ((ν : Measure (Fin 5 → ℝ)).map fun v => v 0) :=
    isProbabilityMeasure_marginal0 ν
  have hfaces := limit_exchangeableFaces seq hνw (integral_marginal0_bcf ν)
  have hlaw := limit_cliqueFaceLaw_fourthMoment seq hνw (integral_marginal0_bcf ν)
    (by norm_num) hratio
  exact weighted_two_projections_contradiction (ρ := ρ.toLinearMap) hpos
    (cliqueFaceLaw_lifted hlaw hfaces) (exchangeableFaces_lifted hfaces) hid

/-- The same conclusion from the manuscript form `τ_p Φ_{p,n}((ŷ* ŷ)^{2k})` of
`eq:dilationmoment`. -/
theorem paleyCliqueConst_lt_65785_of_boca_manuscript_moments
    (h : ∀ (seq : PrimeCliqueSeq) (ν : ProbabilityMeasure (Fin 5 → ℝ)), StrictMono seq.p →
      Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop
        (𝓝 (65785 / 100000)) →
      Tendsto seq.fiveFaceProb atTop (𝓝 ν) →
      ∃ M : PointedModel, M.Centered ∧ ∃ (β₁ : ℝ) (S : StageComparison),
        ∀ n, BocaManuscriptMomentBounds seq (stageAlphabet n) M 0 β₁ (S.L n)) :
    paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_65785_of_boca_fixed_alphabet_moments fun seq ν hmono hratio hν => by
    obtain ⟨M, hc, β₁, S, hb⟩ := h seq ν hmono hratio hν
    exact ⟨M, hc, β₁, S, fun n => (hb n).toFrame⟩

end Row9

/-! ## Section 8: non-vacuity of the structural hypotheses -/

section NonVacuity

open Realization

/-- `X = σ_x / 2` on `ℝ²`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1 / 2; 1 / 2, 0]

theorem pauliX_mul_self : pauliX * pauliX = (1 / 4 : ℝ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem isSelfAdjoint_pauliX : IsSelfAdjoint pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX]

/-- A pointed model with `X = σ_x / 2`, `B_0 = X² - 1/4 = 0`, `B_1 = 0` and `v = e_0`. -/
def pauliModel : PointedModel where
  D := EuclideanSpace ℝ (Fin 2)
  gen := ![Matrix.toEuclideanCLM (𝕜 := ℝ) pauliX, 0, 0]
  gen_sa j := by
    fin_cases j
    · exact isSelfAdjoint_pauliX.map _
    · exact IsSelfAdjoint.zero _
    · exact IsSelfAdjoint.zero _
  v := EuclideanSpace.single 0 1
  norm_v := by simp

/-- The model centers all three letters. -/
theorem pauliModel_centered : pauliModel.Centered := by
  intro j
  fin_cases j
  · change ⟪(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)),
      Matrix.toEuclideanCLM (𝕜 := ℝ) pauliX (EuclideanSpace.single 0 1)⟫ = 0
    simp [pauliX, EuclideanSpace.inner_single_left, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
      dotProduct]
  all_goals
    change ⟪(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)),
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace.single 0 1)⟫ = 0
    simp

/-- The model satisfies the limiting relation `B_0 = X² - 1/4`, so the null element acts as
zero on it (`PointedModel.rep_nullModel`). Centering and the limiting relation are
compatible. -/
theorem pauliModel_limitRelation : pauliModel.LimitRelation := by
  change (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
    Matrix.toEuclideanCLM (𝕜 := ℝ) pauliX * Matrix.toEuclideanCLM (𝕜 := ℝ) pauliX -
      (1 / 4 : ℝ) • 1
  rw [← map_mul, pauliX_mul_self, map_smul, map_one, sub_self]

/-- The constant family is a `StageComparison`: the comparison hypothesis can be met. -/
def StageComparison.const : StageComparison where
  G _ := H cubicLaw
  L _ := (compWord (Z cubicLaw) (Xlift cubicLaw) (B₀lift cubicLaw) weightedB).toLinearMap
  unit _ := (compWord (Z cubicLaw) (Xlift cubicLaw) (B₀lift cubicLaw) weightedB).map_one
  separable _ := separableSpace_range_compWord (Z cubicLaw) (Z_symm cubicLaw) (Xlift cubicLaw)
    (B₀lift cubicLaw) weightedB
  norm_tendsto _ := tendsto_const_nhds

/-- The comparison image of the null word vanishes at every stage of the constant family, so
the moment bound at the null word asks for `τ_p((Φ(x)ᵀ Φ(x))^{2k}) ≤ C^{2k}/√p`, whose first
moment `≤ 36/p` is proved in `tau_bocaMap_nullTestWord_gram_le`. -/
theorem StageComparison.const_nullTestWord (n : ℕ) : StageComparison.const.L n nullTestWord = 0 :=
  compWord_nullTestWord_cubic

end NonVacuity

end Paley.FreeProb.Row9BocaFreeProductRepair
