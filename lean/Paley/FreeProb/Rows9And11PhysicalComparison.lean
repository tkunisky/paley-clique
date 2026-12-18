/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Row9BocaFreeProductRepair
public import Paley.FreeProb.Row11SemicircleFrameBridge
public import Paley.Tree.PhysicalResolventComparison
import Mathlib.Tactic

/-!
# Rows 9 and 11 against a physical comparison space

code review 32 found that the Row 9 and Row 11 moment hypotheses compare the
arithmetic letters `(X, B_0, B_1)` with the deterministic self-energy operators `weightedB` and
`semiweightB`, and that this makes them impossible. The word
`x = 1 - (B_{b'} - (1 - b') B_0)` has unit diagonal on the chart, so `τ_p((Y_pᵀ Y_p)^{2k}) ≥ 1`,
while the deterministic comparison norm of `x` is below `0.973`. asked that the Row 9 Boca
hypothesis require the limiting relation of the pointed model and that the all-powers identity
for the null word be proved. This module does both, and restates Rows 9 and 11 against a
physical comparison space in which `B_1` is centered.

* Section 1, the marked-letter regression word `markedObstructionWord b`. On the chart, for every
 field, every `β₀, β₁, b` and every `m`, its image has unit diagonal, normalized trace `1` and
 `τ((YᵀY)^m) ≥ 1` (`chart_markedObstruction`); the same holds for the Boca image, which lies in
 the second factor, and for the manuscript moment `τ Φ((x* x)^m)` (`boca_markedObstruction`),
 and along the Boca and chart frames (`one_le_tau_bocaY_markedObstruction`,
 `one_le_normTrace_chart_markedObstruction`). On any comparison space with
 `B_{b'} = (1 - b') B_0 + b' B_1` and a unit vector centering `B_1`, the word is `1 - b' B_1`
 and has norm at least `1` (`one_le_norm_compWord_markedObstructionWord`).
* Section 2, Boca words with kernel letters. If every second-factor letter of a pair word
 `p(f₀) r(b₁) p(f₁) ⋯ r(b_k) p(f_k)` lies in a multiplicatively closed set of centered
 elements, the Boca map is multiplicative on it, for arbitrary uncentered alphabet letters
 (`map_pairWord`). The proof splits each uncentered letter into its centered part and its mean
 and merges the neighbouring second-factor letters.
* Section 3, an entrywise bound `tr(D₁ (P D₂)^j P D₁) ≤ 4^{j+1} ((n-1) α^{j+1} + (α+βn)^{j+1})`
 for `P = α I + β J`, `|D₁| ≤ 2`, `0 ≤ D₂ ≤ 4` (`chain_trace_le`).
* Section 4, regression test 2 . Under `PointedModel.LimitRelation`, the kernel of the
 pointed model contains `N* N` for the null element `N = 1 + 4 (B_0 - X²)`, and
 `Φ((Y* Y)^m) = D_1 (N² D_2)^{m-1} N² D_1` exactly for every `m ≥ 1`
 (`bocaMap_nullGram_pow`). Without the relation,
 `Φ(Y* Y) = D_1 N² D_1 + c (D_2 - D_1²)` with `c` the centering value of `N* N`
 (`bocaMap_nullGram_defect`), and `c = 0` under the relation.
* Section 5, the bounds `τ(Φ((Y* Y)^m)) ≤ 36 · 9^{m-1} / q` and
 `τ((Φ(Y)ᵀ Φ(Y))^m) ≤ 36 · 9^{m-1} / q` (`tau_bocaMap_nullGram_pow_le`,
 `tau_bocaMatrix_nullGram_pow_le`), and from them the null-word trace clause of
 `BocaFrameMomentBounds` with `C_B = 9`, against every comparison representation
 (`bocaFrame_nullTestWord_traceBound`).
* Section 6, the physical space. `PhysicalSpace` carries `Z`, `X`, `B_0` with `X² = 1/4 + B_0`,
 `B_1`, `b'` and a unit vector `ξ` with `⟪ξ, B_1 ξ⟫ = 0`; the comparison letter is
 `B_{b'} = (1 - b') B_0 + b' B_1`. Both regression tests hold on every physical space
 (`PhysicalSpace.one_le_norm_markedObstruction`, `PhysicalSpace.L_nullTestWord`).
 `Row9Certificate` and `Row11Certificate` are the hypotheses of
 `Paley.Tree.weighted_two_projections_contradiction` and
 `Paley.Tree.semiweight_two_projections_contradiction` on the physical operators.
 `innerTest_of_conditional_resolvent` derives the inner test for the conditional resolvent
 `E(R)` from the inner test for a deterministic inverse through `conditional_resolvent_le` of
 `Tree.PhysicalResolventComparison`.
* Section 7, the rows. `paleyCliqueConst_lt_65785_of_physical_boca_moments` (Row 9, the Boca
 route with fixed alphabet first, primes second and alphabet limit last, and the limiting
 relation required) and `paleyCliqueConst_lt_63299_of_physical_chart_moments` (Row 11, the
 undilated chart route with the unconditional `lem:frame`).
* Section 8, structural non-vacuity. The semicircle realization with `B_1 = 0` is a physical
 space (`semicirclePhysical`), on which both regression tests hold at once.

## What is not proved

The certificates. No physical space is shown to carry a `Row9Certificate` or a
`Row11Certificate`: the deterministic certificates of `Rows9And11Unconditional` live on
`weightedB` and `semiweightB`, which are not physical (their marked part is bounded below by
the deterministic surplus `d_0 - ∑_{j=1}^8 |d_j| > 0`, about `0.028524` for Row 9 and
`0.030714` for Row 11, proved as exact rationals in `Rows9And11PhysicalVarianceFix`), and
`innerTest_of_conditional_resolvent` controls `E(R)`, not the physical inverse itself. So the
hypotheses of the two row theorems pass both regression tests, but their satisfiability is
open, as is the arithmetic content (`lem:chart`, `thm:open`, `eq:dilationmoment`) of their
moment bounds.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.FreeProb.Rows9And11PhysicalComparisonFix

open MeasureTheory Filter Topology TopologicalSpace Set
open Paley.FreeProb Paley.Tree Paley.FreeProb.FiveFaceCliqueBridge
open Paley.FreeProb.CliqueFrameArithmeticBridge Paley.FreeProb.Row9DilatedFaceBridge
open Paley.FreeProb.Row9DilatedComplete Paley.FreeProb.Row9BocaFreeProductRepair
open scoped Matrix RealInnerProductSpace

/-! ## Section 1: the marked-letter regression word -/

section MarkedWord

/-- The marked-letter regression word `1 - (B_{β₁} - (1 - b) B_{β₀})` of . -/
def markedObstructionWord (b : ℝ) : ChartWord :=
  1 - (markedLetter₁ - (1 - b) • markedLetter₀)

/-- The same element `1 - (B_1 - (1 - b) B_0)` of the universal second factor. -/
def markedObstructionModel (b : ℝ) : ModelAlg :=
  1 - (FreeAlgebra.ι ℝ 2 - (1 - b) • FreeAlgebra.ι ℝ 1)

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Every interpolated marked matrix `B_β` has zero diagonal. -/
theorem opBb_diag (β : ℝ) (x : Spectral.localSet K) : Quartet.opBb K β x x = 0 := by
  simp [Quartet.opBb, Quartet.opB1, Quartet.opB0]

/-- The chart image of the regression word. -/
theorem chartWordMat_markedObstructionWord (β₀ β₁ b : ℝ) :
    chartWordMat K β₀ β₁ (markedObstructionWord b) =
      1 - (Quartet.opBb K β₁ - (1 - b) • Quartet.opBb K β₀) := by
  simp [markedObstructionWord]

/-- The chart image of the regression word has diagonal identically `1`. -/
theorem markedObstructionMat_diag (β₀ β₁ b : ℝ) (x : Spectral.localSet K) :
    (1 - (Quartet.opBb K β₁ - (1 - b) • Quartet.opBb K β₀) : ChartMat K) x x = 1 := by
  simp [Matrix.sub_apply, opBb_diag]

/-- The normalized trace as a linear functional on `Frame.Mat n`. -/
def frameTrace (n : ℕ) : Frame.Mat n →ₗ[ℝ] ℝ := Frame.ρ 1 LinearMap.id

theorem frameTrace_apply {n : ℕ} (A : Frame.Mat n) : frameTrace n A = Frame.τ A := by
  simp [frameTrace, Frame.ρ]

/-- `τ(YᵀY) ≥ 1` for a matrix with unit diagonal. -/
theorem one_le_tau_gram_of_diag {n : ℕ} (hn : 0 < n) {Y : Frame.Mat n}
    (hY : ∀ i, Y i i = 1) : 1 ≤ Frame.τ (Yᵀ * Y) := by
  unfold Frame.τ
  rw [le_div_iff₀ (by exact_mod_cast hn), one_mul, Matrix.trace]
  have hi (i : Fin n) : (1 : ℝ) ≤ (Yᵀ * Y).diag i := by
    rw [Matrix.diag, Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    have h := Finset.single_le_sum (f := fun j => Y j i * Y j i)
      (fun j _ => mul_self_nonneg (Y j i)) (Finset.mem_univ i)
    simp only [hY i, mul_one] at h
    exact h
  calc (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
    _ ≤ ∑ i, (Yᵀ * Y).diag i := Finset.sum_le_sum fun i _ => hi i

/-- `τ((YᵀY)^m) ≥ 1` for every `m` and every matrix with unit diagonal, by trace Jensen. -/
theorem one_le_tau_gram_pow_of_diag {n : ℕ} (hn : 0 < n) {Y : Frame.Mat n}
    (hY : ∀ i, Y i i = 1) (m : ℕ) : 1 ≤ Frame.τ ((Yᵀ * Y) ^ m) := by
  have hpsd : (Yᵀ * Y).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self Y
  have h1 : frameTrace n 1 = 1 := by
    rw [frameTrace_apply]
    unfold Frame.τ
    rw [Matrix.trace_one, Fintype.card_fin]
    exact div_self (by exact_mod_cast hn.ne')
  have hpos : ∀ A : Frame.Mat n, A.PosSemidef → 0 ≤ frameTrace n A := fun A hA => by
    rw [frameTrace_apply]
    exact div_nonneg hA.trace_nonneg (Nat.cast_nonneg _)
  have hj := Frame.state_jensen (frameTrace n) h1 hpos hpsd m
  rw [frameTrace_apply, frameTrace_apply] at hj
  calc (1 : ℝ) = 1 ^ m := (one_pow m).symm
    _ ≤ Frame.τ (Yᵀ * Y) ^ m := pow_le_pow_left₀ zero_le_one (one_le_tau_gram_of_diag hn hY) m
    _ ≤ _ := hj

/-- The chart form: `τ_p((YᵀY)^m) ≥ 1` for every chart matrix with unit diagonal. -/
theorem one_le_normTrace_gram_pow_of_diag (hn : 0 < Fintype.card (Spectral.localSet K))
    {Y : ChartMat K} (hY : ∀ x, Y x x = 1) (m : ℕ) : 1 ≤ normTrace ((Yᵀ * Y) ^ m) := by
  rw [← tau_toFrameMat_gram]
  refine one_le_tau_gram_pow_of_diag hn (fun i => ?_) m
  simp [toFrameMat, hY]

/-- The regression matrix has normalized trace `1` on a nonempty chart. -/
theorem normTrace_markedObstructionMat (hn : 0 < Fintype.card (Spectral.localSet K))
    (β₀ β₁ b : ℝ) :
    normTrace (1 - (Quartet.opBb K β₁ - (1 - b) • Quartet.opBb K β₀) : ChartMat K) = 1 := by
  unfold normTrace
  rw [Matrix.trace]
  simp only [Matrix.diag, markedObstructionMat_diag, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  exact div_self (by exact_mod_cast hn.ne')

/-- Regression test 1, arithmetic side, on the chart: for every field of order `q ≡ 1 (mod 4)`
with a nonempty chart, every `β₀, β₁, b` and every `m`, the chart image `Y_p` of the regression
word has unit diagonal, `τ_p(Y_p) = 1`, and `τ_p((Y_pᵀ Y_p)^m) ≥ 1`. -/
theorem chart_markedObstruction (hn : 0 < Fintype.card (Spectral.localSet K))
    (β₀ β₁ b : ℝ) (m : ℕ) :
    (∀ x, chartWordMat K β₀ β₁ (markedObstructionWord b) x x = 1) ∧
      normTrace (chartWordMat K β₀ β₁ (markedObstructionWord b)) = 1 ∧
      1 ≤ normTrace (((chartWordMat K β₀ β₁ (markedObstructionWord b))ᵀ *
        chartWordMat K β₀ β₁ (markedObstructionWord b)) ^ m) := by
  rw [chartWordMat_markedObstructionWord]
  exact ⟨markedObstructionMat_diag β₀ β₁ b, normTrace_markedObstructionMat hn β₀ β₁ b,
    one_le_normTrace_gram_pow_of_diag hn (markedObstructionMat_diag β₀ β₁ b) m⟩

end MarkedWord

section MarkedBoca

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F % 4 = 1)
  (A : AlphabetStage) (M : PointedModel) (β₀ β₁ : ℝ)

theorem bocaWord_markedObstructionWord (b : ℝ) :
    bocaWord hq A M β₀ β₁ (markedObstructionWord b) =
      (bocaDil hq A M β₀ β₁).r (markedObstructionModel b) := by
  simp [markedObstructionWord, markedObstructionModel, markedLetter₀, markedLetter₁]

/-- The Boca image of the regression word: it lies in the second factor, so the Boca map sends
it to `1 - (B_{β₁} - (1 - b) B_{β₀})` exactly. -/
theorem bocaMap_markedObstructionWord (b : ℝ) :
    bocaMap hq A M β₀ β₁ (bocaWord hq A M β₀ β₁ (markedObstructionWord b)) =
      chartOp F (1 - (Quartet.opBb F β₁ - (1 - b) • Quartet.opBb F β₀)) := by
  rw [bocaWord_markedObstructionWord, bocaMap_factorTwo]
  simp [markedObstructionModel, chartGens]

theorem bocaMatrix_markedObstructionWord (b : ℝ) :
    (bocaMap hq A M β₀ β₁).matrix (bocaWord hq A M β₀ β₁ (markedObstructionWord b)) =
      toFrameMat F (1 - (Quartet.opBb F β₁ - (1 - b) • Quartet.opBb F β₀)) := by
  change coords (chartN F) (bocaMap hq A M β₀ β₁ _) = _
  rw [bocaMap_markedObstructionWord, coords_chartOp]

/-- Regression test 1, arithmetic side, for the Boca map: the image of the regression word has
unit diagonal, normalized trace `1`, and `τ((Φ(x)ᵀ Φ(x))^m) ≥ 1` for every `m`; so does the
manuscript moment `τ Φ((x* x)^m)`. -/
theorem boca_markedObstruction (hn : 0 < chartN F) (b : ℝ) (m : ℕ) :
    let Y := (bocaMap hq A M β₀ β₁).matrix (bocaWord hq A M β₀ β₁ (markedObstructionWord b))
    (∀ i, Y i i = 1) ∧ Frame.τ Y = 1 ∧ 1 ≤ Frame.τ ((Yᵀ * Y) ^ m) ∧
      1 ≤ Frame.τ ((bocaMap hq A M β₀ β₁).matrix
        (((bocaWord hq A M β₀ β₁ (markedObstructionWord b)).adjoint *
          bocaWord hq A M β₀ β₁ (markedObstructionWord b)) ^ m)) := by
  intro Y
  have hY : ∀ i, Y i i = 1 := fun i => by
    change (bocaMap hq A M β₀ β₁).matrix _ i i = 1
    rw [bocaMatrix_markedObstructionWord]
    simp [toFrameMat, opBb_diag]
  have hg := one_le_tau_gram_pow_of_diag hn hY m
  refine ⟨hY, ?_, hg, hg.trans (UCP2.tau_gram_pow_le _ _ m)⟩
  change Frame.τ ((bocaMap hq A M β₀ β₁).matrix _) = 1
  rw [bocaMatrix_markedObstructionWord, tau_toFrameMat]
  exact normTrace_markedObstructionMat hn β₀ β₁ b

end MarkedBoca

section MarkedFrames

variable (seq : PrimeCliqueSeq) (A : AlphabetStage) (M : PointedModel) (β₀ β₁ : ℝ)

/-- Along a clique sequence, the fixed-alphabet Boca frames see the regression word with
`τ_p((Y_pᵀ Y_p)^m) ≥ 1` at every step with a nonempty chart, for every `m`. -/
theorem one_le_tau_bocaY_markedObstruction (k : ℕ) (hk : 0 < chartDim seq k) (b : ℝ)
    (m : ℕ) :
    1 ≤ Frame.τ (((bocaY seq A M β₀ β₁ k (markedObstructionWord b))ᵀ *
      bocaY seq A M β₀ β₁ k (markedObstructionWord b)) ^ m) := by
  have : Fact (seq.p k).Prime := seq.prime k
  exact (boca_markedObstruction (card_zmod_mod_four seq k) A M β₀ β₁ hk b m).2.2.1

/-- The undilated chart frames of Row 11 see the regression word with
`τ_p((Y_pᵀ Y_p)^m) ≥ 1` at every step with a nonempty chart, for every `m`. -/
theorem one_le_normTrace_chart_markedObstruction (k : ℕ) (hk : 0 < chartDim seq k) (b : ℝ)
    (m : ℕ) :
    (have : Fact (seq.p k).Prime := seq.prime k
     1 ≤ normTrace (((chartWordMat (ZMod (seq.p k)) β₀ β₁ (markedObstructionWord b))ᵀ *
       chartWordMat (ZMod (seq.p k)) β₀ β₁ (markedObstructionWord b)) ^ m)) := by
  have : Fact (seq.p k).Prime := seq.prime k
  exact (chart_markedObstruction hk β₀ β₁ b m).2.2

end MarkedFrames

section MarkedPhysical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- On a comparison space with `B = (1 - b) B_0 + b B_1`, the regression word is `1 - b B_1`. -/
theorem compWord_markedObstructionWord (Z : VertexAlgebra →ₐ[ℝ] (H →L[ℝ] H))
    (X B₀ B₁ : H →L[ℝ] H) (b : ℝ) :
    compWord Z X B₀ ((1 - b) • B₀ + b • B₁) (markedObstructionWord b) = 1 - b • B₁ := by
  simp only [markedObstructionWord, map_sub, map_one, map_smul, compWord_markedLetter₀,
    compWord_markedLetter₁]
  module

/-- An operator with `⟪ξ, T ξ⟫ = 1` at a unit vector has norm at least `1`. -/
theorem one_le_opNorm_of_inner {T : H →L[ℝ] H} {ξ : H} (hξ : ‖ξ‖ = 1) (h : ⟪ξ, T ξ⟫ = 1) :
    1 ≤ ‖T‖ := by
  calc (1 : ℝ) = |⟪ξ, T ξ⟫| := by rw [h, abs_one]
    _ ≤ ‖ξ‖ * ‖T ξ‖ := abs_real_inner_le_norm ξ (T ξ)
    _ ≤ ‖ξ‖ * (‖T‖ * ‖ξ‖) := mul_le_mul_of_nonneg_left (T.le_opNorm ξ) (norm_nonneg _)
    _ = ‖T‖ := by rw [hξ, one_mul, mul_one]

/-- Regression test 1, physical side: if `B_1` is centered at a unit vector, `⟪ξ, B_1 ξ⟫ = 0`
(`τ(B_1) = 0`), then the comparison norm of the regression word is at least `1`, so the lower
bound `τ_p((Y_pᵀ Y_p)^{2k}) ≥ 1` is compatible with `‖x‖^{4k} + C^{2k}/√p`. -/
theorem one_le_norm_compWord_markedObstructionWord (Z : VertexAlgebra →ₐ[ℝ] (H →L[ℝ] H))
    (X B₀ B₁ : H →L[ℝ] H) (b : ℝ) {ξ : H} (hξ : ‖ξ‖ = 1) (hc : ⟪ξ, B₁ ξ⟫ = 0) :
    1 ≤ ‖compWord Z X B₀ ((1 - b) • B₀ + b • B₁) (markedObstructionWord b)‖ := by
  rw [compWord_markedObstructionWord]
  refine one_le_opNorm_of_inner hξ ?_
  rw [_root_.sub_apply, one_apply_eq_self, _root_.smul_apply, inner_sub_right,
    real_inner_smul_right, hc, real_inner_self_eq_norm_sq, hξ]
  norm_num

end MarkedPhysical

/-! ## Section 2: Boca words whose second-factor letters vanish in the pointed model -/

section PairWords

variable {m : ℕ} {R : Type*} [Ring R] [Algebra ℝ R]

/-- The word `P(f₀) G(b₁) P(f₁) ⋯ G(b_k) P(f_k)` for a linear map `P` on the alphabet functions
and a map `G` on the second factor. -/
def pairWord (P : (Fin m → ℝ) →ₗ[ℝ] R) (G : ModelAlg → R) (f₀ : Fin m → ℝ)
    (l : List (ModelAlg × (Fin m → ℝ))) : R :=
  P f₀ * (l.map fun e => G e.1 * P e.2).prod

variable {P : (Fin m → ℝ) →ₗ[ℝ] R} {G : ModelAlg → R}

theorem pairWord_nil (f₀ : Fin m → ℝ) : pairWord P G f₀ [] = P f₀ := by
  simp [pairWord]

theorem prod_pair_cons (e : ModelAlg × (Fin m → ℝ)) (l : List (ModelAlg × (Fin m → ℝ))) :
    ((e :: l).map fun e => G e.1 * P e.2).prod = G e.1 * pairWord P G e.2 l := by
  simp [pairWord, mul_assoc]

theorem pairWord_head_split (hP : ∀ c : ℝ, P (algebraMap ℝ (Fin m → ℝ) c) = c • 1)
    (f : Fin m → ℝ) (c : ℝ) (l : List (ModelAlg × (Fin m → ℝ))) :
    pairWord P G (f + algebraMap ℝ (Fin m → ℝ) c) l =
      pairWord P G f l + c • (l.map fun e => G e.1 * P e.2).prod := by
  rw [pairWord, pairWord, map_add, hP, add_mul, smul_mul_assoc, one_mul]

theorem pairWord_mid_split (hP : ∀ c : ℝ, P (algebraMap ℝ (Fin m → ℝ) c) = c • 1)
    (f₀ : Fin m → ℝ) (s t : List (ModelAlg × (Fin m → ℝ))) (b : ModelAlg) (g : Fin m → ℝ)
    (c : ℝ) :
    pairWord P G f₀ (s ++ (b, g + algebraMap ℝ (Fin m → ℝ) c) :: t) =
      pairWord P G f₀ (s ++ (b, g) :: t) +
        c • (pairWord P G f₀ s * G b * (t.map fun e => G e.1 * P e.2).prod) := by
  simp only [pairWord, List.map_append, List.map_cons, List.prod_append, List.prod_cons, map_add,
    hP, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc]

theorem pairWord_merge (hG : ∀ b b', G (b * b') = G b * G b') (f₀ : Fin m → ℝ)
    (s t : List (ModelAlg × (Fin m → ℝ))) (b : ModelAlg) (e : ModelAlg × (Fin m → ℝ)) :
    pairWord P G f₀ s * G b * ((e :: t).map fun e => G e.1 * P e.2).prod =
      pairWord P G f₀ (s ++ (b * e.1, e.2) :: t) := by
  simp only [pairWord, List.map_append, List.map_cons, List.prod_append, List.prod_cons, hG,
    mul_assoc]

/-- The alternating letter list `f₀, b₁, f₁, …, b_k, f_k` of a pair word. -/
def pairLetters (f₀ : Fin m → ℝ) :
    List (ModelAlg × (Fin m → ℝ)) → List (Boca.Tower.WordLetter m ModelAlg)
  | [] => [Sum.inl f₀]
  | e :: l => Sum.inl f₀ :: Sum.inr e.1 :: pairLetters e.2 l

theorem pairLetters_head (f₀ : Fin m → ℝ) (l : List (ModelAlg × (Fin m → ℝ))) :
    ∃ rest, pairLetters f₀ l = Sum.inl f₀ :: rest := by
  cases l with
  | nil => exact ⟨[], rfl⟩
  | cons e l => exact ⟨_, rfl⟩

theorem pairLetters_isChain (f₀ : Fin m → ℝ) (l : List (ModelAlg × (Fin m → ℝ))) :
    (pairLetters f₀ l).IsChain (fun a b => a.isLeft ≠ b.isLeft) := by
  induction l generalizing f₀ with
  | nil => exact List.IsChain.singleton _
  | cons e l ih =>
    obtain ⟨rest, hr⟩ := pairLetters_head e.2 l
    have h := ih e.2
    rw [pairLetters, List.isChain_cons_cons, hr, List.isChain_cons_cons]
    rw [hr] at h
    exact ⟨by simp, by simp, h⟩

omit [Algebra ℝ R] in
theorem pairLetters_prod (P' : (Fin m → ℝ) → R) (G' : ModelAlg → R) (f₀ : Fin m → ℝ)
    (l : List (ModelAlg × (Fin m → ℝ))) :
    ((pairLetters f₀ l).map (Sum.elim P' G')).prod =
      P' f₀ * (l.map fun e => G' e.1 * P' e.2).prod := by
  induction l generalizing f₀ with
  | nil => simp [pairLetters]
  | cons e l ih =>
    simp only [pairLetters, List.map_cons, List.prod_cons, Sum.elim_inl, Sum.elim_inr, ih,
      mul_assoc]

/-- The mean `∑ ν_i f_i` of an alphabet function. -/
def alphaMean (ν : Fin m → ℝ) (f : Fin m → ℝ) : ℝ := ∑ i, ν i * f i

/-- The centered part `f - ∑ ν_i f_i`. -/
def alphaCenter (ν : Fin m → ℝ) (f : Fin m → ℝ) : Fin m → ℝ := fun i => f i - alphaMean ν f

theorem eq_alphaCenter_add (ν f : Fin m → ℝ) :
    f = alphaCenter ν f + algebraMap ℝ (Fin m → ℝ) (alphaMean ν f) := by
  funext i
  simp [alphaCenter]

theorem alphaMean_alphaCenter {ν : Fin m → ℝ} (hn : ∑ i, ν i = 1) (f : Fin m → ℝ) :
    alphaMean ν (alphaCenter ν f) = 0 := by
  simp only [alphaMean, alphaCenter, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hn,
    one_mul, sub_self]

/-- `0` for a centered alphabet letter, `1` otherwise. -/
def uncenteredIndicator (ν f : Fin m → ℝ) : ℕ := if alphaMean ν f = 0 then 0 else 1

/-- The number of uncentered letters in the tail of a pair word. -/
def tailUncentered (ν : Fin m → ℝ) (l : List (ModelAlg × (Fin m → ℝ))) : ℕ :=
  (l.map fun e => uncenteredIndicator ν e.2).sum

theorem tailUncentered_append_cons (ν : Fin m → ℝ) (s t : List (ModelAlg × (Fin m → ℝ)))
    (e : ModelAlg × (Fin m → ℝ)) :
    tailUncentered ν (s ++ e :: t) =
      tailUncentered ν s + uncenteredIndicator ν e.2 + tailUncentered ν t := by
  simp [tailUncentered, add_assoc]

theorem tailUncentered_cons (ν : Fin m → ℝ) (t : List (ModelAlg × (Fin m → ℝ)))
    (e : ModelAlg × (Fin m → ℝ)) :
    tailUncentered ν (e :: t) = uncenteredIndicator ν e.2 + tailUncentered ν t := by
  simp [tailUncentered]

end PairWords

section KernelWords

open Boca

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K] {m : ℕ}
  {Q : Fin m → K →L[ℝ] K} {π : ModelAlg →⋆ₐ[ℝ] (K →L[ℝ] K)} {ν : Fin m → ℝ}
  {τ : ModelAlg → ℝ}

/-- Boca's identity on alternating centered words, in pair form. -/
theorem map_pairWord_centered (D : BocaDilation Q π ν τ) (f₀ : Fin m → ℝ)
    (l : List (ModelAlg × (Fin m → ℝ))) (h₀ : alphaMean ν f₀ = 0)
    (hl : ∀ e ∈ l, τ e.1 = 0 ∧ alphaMean ν e.2 = 0) :
    D.Φ (pairWord D.p.toAlgHom.toLinearMap D.r f₀ l) = pairWord (povm (effects Q)) π f₀ l := by
  have hm : ∀ a ∈ pairLetters f₀ l, Tower.mean ν τ a = 0 := by
    induction l generalizing f₀ with
    | nil =>
      intro a ha
      simp only [pairLetters, List.mem_singleton] at ha
      subst ha
      exact h₀
    | cons e l ih =>
      intro a ha
      simp only [pairLetters, List.mem_cons] at ha
      rcases ha with rfl | rfl | ha
      · exact h₀
      · exact (hl e List.mem_cons_self).1
      · exact ih e.2 (hl e List.mem_cons_self).2 (fun e' he' => hl e' (List.mem_cons_of_mem _ he'))
          a ha
  have h := D.alternating (pairLetters f₀ l) (pairLetters_isChain f₀ l) hm
  rw [pairLetters_prod] at h
  change _ = ((pairLetters f₀ l).map (Sum.elim (povm (effects Q)) π)).prod at h
  rw [pairLetters_prod] at h
  exact h

/-- Boca's map is multiplicative on pair words whose second-factor letters lie in a
multiplicatively closed set of centered elements, such as the kernel of the pointed model:
`Φ(p(f₀) r(b₁) p(f₁) ⋯ r(b_k) p(f_k)) = θ(f₀) π(b₁) θ(f₁) ⋯ π(b_k) θ(f_k)` for arbitrary,
uncentered alphabet letters `f_i`. Each uncentered letter is split into its centered part and
its mean; the mean term merges the adjacent second-factor letters, which stay in the set. -/
theorem map_pairWord (D : BocaDilation Q π ν τ) (hn : ∑ i, ν i = 1)
    {S : ModelAlg → Prop} (hS0 : ∀ b, S b → τ b = 0) (hSmul : ∀ b b', S b → S b' → S (b * b'))
    (f₀ : Fin m → ℝ) (l : List (ModelAlg × (Fin m → ℝ))) (hl : ∀ e ∈ l, S e.1) :
    D.Φ (pairWord D.p.toAlgHom.toLinearMap D.r f₀ l) = pairWord (povm (effects Q)) π f₀ l := by
  have hP : ∀ c : ℝ, D.p.toAlgHom.toLinearMap (algebraMap ℝ (Fin m → ℝ) c) = c • 1 :=
    D.p_algebraMap
  have hT : ∀ c : ℝ, povm (effects Q) (algebraMap ℝ (Fin m → ℝ) c) = c • 1 :=
    D.povm_algebraMap
  have hadd (x y : D.H →L[ℝ] D.H) : D.Φ (x + y) = D.Φ x + D.Φ y := D.Φ.map.map_add x y
  have hsmul (c : ℝ) (x : D.H →L[ℝ] D.H) : D.Φ (c • x) = c • D.Φ x := D.Φ.map.map_smul c x
  suffices H : ∀ N f₀ l, l.length + (uncenteredIndicator ν f₀ + tailUncentered ν l) = N →
      (∀ e ∈ l, S e.1) →
      D.Φ (pairWord D.p.toAlgHom.toLinearMap D.r f₀ l) = pairWord (povm (effects Q)) π f₀ l from
    H _ f₀ l rfl hl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro f₀ l hN hl
  by_cases h₀ : alphaMean ν f₀ = 0
  · by_cases hall : ∀ e ∈ l, alphaMean ν e.2 = 0
    · exact map_pairWord_centered D f₀ l h₀ fun e he => ⟨hS0 _ (hl e he), hall e he⟩
    push Not at hall
    obtain ⟨⟨b, f⟩, he, hne⟩ := hall
    obtain ⟨s, t, rfl⟩ := List.append_of_mem he
    have hi : uncenteredIndicator ν f = 1 := by simp [uncenteredIndicator, hne]
    have hi₀ : uncenteredIndicator ν f₀ = 0 := by simp [uncenteredIndicator, h₀]
    have hg : uncenteredIndicator ν (alphaCenter ν f) = 0 := by
      simp [uncenteredIndicator, alphaMean_alphaCenter hn]
    have hls : ∀ e ∈ s, S e.1 := fun e h' => hl e (List.mem_append_left _ h')
    have hlb : S b := hl (b, f) (List.mem_append_right _ List.mem_cons_self)
    have hlt : ∀ e ∈ t, S e.1 := fun e h' =>
      hl e (List.mem_append_right _ (List.mem_cons_of_mem _ h'))
    simp only [List.length_append, List.length_cons, tailUncentered_append_cons, hi, hi₀]
      at hN
    rw [eq_alphaCenter_add ν f, pairWord_mid_split hP, pairWord_mid_split hT, hadd, hsmul]
    congr 1
    · refine ih _ ?_ f₀ _ rfl fun e h' => ?_
      · rw [← hN, List.length_append, List.length_cons, tailUncentered_append_cons, hg, hi₀]
        omega
      · rcases List.mem_append.mp h' with h' | h'
        · exact hls e h'
        · rcases List.mem_cons.mp h' with rfl | h'
          · exact hlb
          · exact hlt e h'
    · congr 1
      cases t with
      | nil =>
        simp only [List.map_nil, List.prod_nil, mul_one]
        rw [BocaDilation.mul_right]
        congr 1
        refine ih _ ?_ f₀ s rfl hls
        rw [← hN]
        simp only [List.length_nil]
        simp [tailUncentered]
        omega
      | cons e t =>
        rw [pairWord_merge (fun b b' => map_mul D.r b b'),
          pairWord_merge (fun b b' => map_mul π b b')]
        refine ih _ ?_ f₀ _ rfl fun e' h' => ?_
        · rw [← hN]
          simp only [List.length_append, List.length_cons, tailUncentered_append_cons,
            tailUncentered_cons, hi₀]
          omega
        · rcases List.mem_append.mp h' with h' | h'
          · exact hls e' h'
          · rcases List.mem_cons.mp h' with rfl | h'
            · exact hSmul _ _ hlb (hlt e List.mem_cons_self)
            · exact hlt e' (List.mem_cons_of_mem _ h')
  · have hi₀ : uncenteredIndicator ν f₀ = 1 := by simp [uncenteredIndicator, h₀]
    rw [eq_alphaCenter_add ν f₀, pairWord_head_split hP, pairWord_head_split hT, hadd, hsmul]
    have hg : uncenteredIndicator ν (alphaCenter ν f₀) = 0 := by
      simp [uncenteredIndicator, alphaMean_alphaCenter hn]
    congr 1
    · refine ih _ ?_ _ l rfl hl
      rw [← hN, hg, hi₀]
      omega
    · congr 1
      cases l with
      | nil => simp [D.Φ.unital]
      | cons e l =>
        rw [prod_pair_cons, prod_pair_cons]
        change D.Φ (D.r e.1 * _) = _
        rw [BocaDilation.mul_left]
        congr 1
        refine ih _ ?_ e.2 l rfl fun e' h' => hl e' (List.mem_cons_of_mem _ h')
        rw [← hN, hi₀, tailUncentered_cons, List.length_cons]
        omega

end KernelWords

/-! ## Section 3: an entrywise trace bound for `D₁ (P D₂)^j P D₁` -/

section ChainTrace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The all-ones matrix `J`. -/
def onesMat (ι : Type*) : Matrix ι ι ℝ := Matrix.of fun _ _ => 1

omit [DecidableEq ι] in
theorem onesMat_mul_onesMat : onesMat ι * onesMat ι = (Fintype.card ι : ℝ) • onesMat ι := by
  ext x y
  simp [onesMat, Matrix.mul_apply]

/-- The off-diagonal coefficients of the entrywise majorants of `(P D₂)^j P` for
`P = α I + β J`. -/
def chainCoeff (α β n : ℝ) : ℕ → ℝ
  | 0 => β
  | j + 1 => (α + β * n) * chainCoeff α β n j + β * α ^ (j + 1)

theorem chainCoeff_nonneg {α β n : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hn : 0 ≤ n) (j : ℕ) :
    0 ≤ chainCoeff α β n j := by
  induction j with
  | zero => exact hβ
  | succ j ih => simp only [chainCoeff]; positivity

theorem pow_add_mul_chainCoeff (α β n : ℝ) (j : ℕ) :
    α ^ (j + 1) + n * chainCoeff α β n j = (α + β * n) ^ (j + 1) := by
  induction j with
  | zero => simp [chainCoeff]; ring
  | succ j ih =>
    rw [pow_succ (α + β * n) (j + 1), ← ih, chainCoeff]
    ring

omit [Fintype ι] in
theorem smul_one_add_smul_ones_apply (a c : ℝ) (x y : ι) :
    (a • (1 : Matrix ι ι ℝ) + c • onesMat ι) x y = a * (if x = y then 1 else 0) + c := by
  simp [onesMat, Matrix.one_apply]

theorem smul_one_add_smul_ones_mul (a c u g : ℝ) :
    (a • (1 : Matrix ι ι ℝ) + c • onesMat ι) * (u • 1 + g • onesMat ι) =
      (a * u) • (1 : Matrix ι ι ℝ) +
        (a * g + c * u + c * g * (Fintype.card ι : ℝ)) • onesMat ι := by
  simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, onesMat_mul_onesMat,
    smul_smul]
  module

/-- Entrywise majorants: for `P = α I + β J` with `α, β ≥ 0` and `0 ≤ D₂ ≤ 4`,
`0 ≤ ((P D₂)^j P)_{xy} ≤ 4^j (α^{j+1} δ_{xy} + γ_j)`. -/
theorem chain_entry_bound {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (d₂ : ι → ℝ)
    (hd₂ : ∀ x, 0 ≤ d₂ x ∧ d₂ x ≤ 4) (j : ℕ) (x y : ι) :
    0 ≤ (((α • (1 : Matrix ι ι ℝ) + β • onesMat ι) * Matrix.diagonal d₂) ^ j *
        (α • 1 + β • onesMat ι)) x y ∧
      (((α • (1 : Matrix ι ι ℝ) + β • onesMat ι) * Matrix.diagonal d₂) ^ j *
        (α • 1 + β • onesMat ι)) x y ≤
        4 ^ j * (α ^ (j + 1) • (1 : Matrix ι ι ℝ) +
          chainCoeff α β (Fintype.card ι) j • onesMat ι) x y := by
  set P : Matrix ι ι ℝ := α • 1 + β • onesMat ι with hPdef
  have hP (x y : ι) : 0 ≤ P x y := by
    rw [hPdef, smul_one_add_smul_ones_apply]
    split_ifs <;> simp only [mul_one, mul_zero, zero_add] <;> positivity
  have hn : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  induction j generalizing x y with
  | zero =>
    simp only [pow_zero, one_mul, zero_add, pow_one]
    exact ⟨hP x y, by rw [hPdef]; simp [chainCoeff]⟩
  | succ j ih =>
    set U : Matrix ι ι ℝ := α ^ (j + 1) • (1 : Matrix ι ι ℝ) +
      chainCoeff α β (Fintype.card ι) j • onesMat ι with hU
    have hentry (z : ι) :
        ((P * Matrix.diagonal d₂) ^ (j + 1) * P) x y =
          ∑ z, P x z * d₂ z * ((P * Matrix.diagonal d₂) ^ j * P) z y := by
      rw [pow_succ', Matrix.mul_assoc, Matrix.mul_apply]
      simp [Matrix.mul_diagonal]
    rw [hentry x]
    refine ⟨Finset.sum_nonneg fun z _ =>
      mul_nonneg (mul_nonneg (hP x z) (hd₂ z).1) (ih z y).1, ?_⟩
    have hle : ∑ z, P x z * d₂ z * ((P * Matrix.diagonal d₂) ^ j * P) z y ≤
        ∑ z, P x z * (4 * (4 ^ j * U z y)) := by
      refine Finset.sum_le_sum fun z _ => ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hP x z)
      exact mul_le_mul (hd₂ z).2 (ih z y).2 (ih z y).1 (by norm_num)
    refine hle.trans (le_of_eq ?_)
    have hPU : P * U = (α ^ (j + 1 + 1)) • (1 : Matrix ι ι ℝ) +
        chainCoeff α β (Fintype.card ι) (j + 1) • onesMat ι := by
      rw [hPdef, hU, smul_one_add_smul_ones_mul, chainCoeff]
      congr 2
      · ring
      · ring
    have hs : ∑ z, P x z * (4 * (4 ^ j * U z y)) = 4 ^ (j + 1) * (P * U) x y := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [hs, hPU]

/-- The trace bound: `tr(D₁ (P D₂)^j P D₁) ≤ 4^{j+1} ((n - 1) α^{j+1} + (α + β n)^{j+1})`
for `|D₁| ≤ 2` and `0 ≤ D₂ ≤ 4`, where `n = |ι|`. -/
theorem chain_trace_le {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (d₁ d₂ : ι → ℝ)
    (hd₁ : ∀ x, d₁ x ^ 2 ≤ 4) (hd₂ : ∀ x, 0 ≤ d₂ x ∧ d₂ x ≤ 4) (j : ℕ) :
    (Matrix.diagonal d₁ * (((α • (1 : Matrix ι ι ℝ) + β • onesMat ι) *
        Matrix.diagonal d₂) ^ j * (α • 1 + β • onesMat ι)) * Matrix.diagonal d₁).trace ≤
      4 ^ (j + 1) * (((Fintype.card ι : ℝ) - 1) * α ^ (j + 1) +
        (α + β * Fintype.card ι) ^ (j + 1)) := by
  set R := ((α • (1 : Matrix ι ι ℝ) + β • onesMat ι) * Matrix.diagonal d₂) ^ j *
    (α • 1 + β • onesMat ι)
  have hd (x : ι) : (Matrix.diagonal d₁ * R * Matrix.diagonal d₁) x x = d₁ x ^ 2 * R x x := by
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  have hx (x : ι) : d₁ x ^ 2 * R x x ≤
      4 * (4 ^ j * (α ^ (j + 1) + chainCoeff α β (Fintype.card ι) j)) := by
    have h := chain_entry_bound hα hβ d₂ hd₂ j x x
    simp only [smul_one_add_smul_ones_apply, ↓reduceIte, mul_one] at h
    exact mul_le_mul (hd₁ x) h.2 h.1 (by norm_num)
  rw [Matrix.trace]
  simp only [Matrix.diag, hd]
  refine (Finset.sum_le_sum fun x _ => hx x).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← pow_add_mul_chainCoeff α β]
  ring

end ChainTrace

/-! ## Section 4: the all-powers null-word identity under the limiting relation -/

section NullPowers

open Row12TwoCopyOperatorBridge Boca

/-- The chart null matrix `N = (3/q) I + (6/q) J`, the image of `1 + 4 (B_0 - X²)`. -/
def nullMat (F : Type) [Field F] [Fintype F] [DecidableEq F] : ChartMat F :=
  (3 / (Fintype.card F : ℝ)) • 1 + (6 / (Fintype.card F : ℝ)) • chartOnes

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F % 4 = 1)
  (A : AlphabetStage) (M : PointedModel) (β₁ : ℝ)

theorem chartOnes_eq_onesMat : (chartOnes : ChartMat F) = onesMat (Spectral.localSet F) := rfl

theorem nullMat_transpose : (nullMat F)ᵀ = nullMat F := by
  ext x y
  simp [nullMat, chartOnes, Matrix.one_apply, eq_comm]

/-- `N² = (9/q²) I + ((36 + 36 n)/q²) J` with `n = |D|`. -/
theorem nullMat_mul_self :
    nullMat F * nullMat F =
      (9 / (Fintype.card F : ℝ) ^ 2) • (1 : ChartMat F) +
        ((36 + 36 * (Fintype.card (Spectral.localSet F) : ℝ)) / (Fintype.card F : ℝ) ^ 2) •
          onesMat (Spectral.localSet F) := by
  rw [nullMat, chartOnes_eq_onesMat, smul_one_add_smul_ones_mul]
  congr 2
  · ring
  · ring

/-- The alphabet function `i ↦ s_i` of the vertex letter `Z`. -/
def atomFn (A : AlphabetStage) : Knot A.s.size → ℝ := fun i => polyAtom A.s i

/-- The null element `N* N` of the universal second factor. -/
def nullGramModel : ModelAlg := star nullModel * nullModel

theorem bocaWord_nullTestWord :
    bocaWord hq A M 0 β₁ nullTestWord =
      (bocaDil hq A M 0 β₁).r nullModel * (bocaDil hq A M 0 β₁).p (atomFn A) := by
  rw [nullTestWord, map_mul, bocaWord_nullFactor, bocaWord_vertexWord]
  rfl

theorem star_atomFn : star (atomFn A) = atomFn A := by
  funext i
  simp

/-- `Y* Y = p(Z) r(N* N) p(Z)` for the Boca image `Y` of the null word. -/
theorem bocaWord_nullGram :
    (bocaWord hq A M 0 β₁ nullTestWord).adjoint * bocaWord hq A M 0 β₁ nullTestWord =
      (bocaDil hq A M 0 β₁).p (atomFn A) * (bocaDil hq A M 0 β₁).r nullGramModel *
        (bocaDil hq A M 0 β₁).p (atomFn A) := by
  rw [← ContinuousLinearMap.star_eq_adjoint, bocaWord_nullTestWord, star_mul, ← map_star,
    ← map_star, star_atomFn, nullGramModel, map_mul]
  simp only [mul_assoc]

/-- `(Y* Y)^{j+1}` is the pair word `p(Z) [r(N* N) p(Z²)]^j r(N* N) p(Z)`. -/
theorem bocaWord_nullGram_pow (j : ℕ) :
    ((bocaWord hq A M 0 β₁ nullTestWord).adjoint * bocaWord hq A M 0 β₁ nullTestWord) ^ (j + 1) =
      pairWord (bocaDil hq A M 0 β₁).p.toAlgHom.toLinearMap (bocaDil hq A M 0 β₁).r (atomFn A)
        (List.replicate j (nullGramModel, atomFn A * atomFn A) ++
          [(nullGramModel, atomFn A)]) := by
  have hVV (T : (bocaDil hq A M 0 β₁).H →L[ℝ] (bocaDil hq A M 0 β₁).H) :
      (bocaDil hq A M 0 β₁).p (atomFn A) * ((bocaDil hq A M 0 β₁).p (atomFn A) * T) =
        (bocaDil hq A M 0 β₁).p (atomFn A * atomFn A) * T := by
    rw [← mul_assoc, ← map_mul]
  rw [bocaWord_nullGram]
  induction j with
  | zero => simp [pairWord, mul_assoc]
  | succ j ih =>
    rw [pow_succ, ih, List.replicate_succ']
    simp only [pairWord, List.map_append, List.map_replicate, List.map_cons, List.map_nil,
      List.prod_append, List.prod_replicate, List.prod_cons, List.prod_nil, mul_one,
      AlgHom.toLinearMap_apply, StarAlgHom.coe_toAlgHom, mul_assoc, hVV]

/-- Membership in the kernel of the pointed model is preserved by products and forces the
centering state to vanish. -/
theorem state_eq_zero_of_rep_eq_zero {b : ModelAlg} (hb : M.rep b = 0) : M.state b = 0 := by
  simp [PointedModel.state, hb]

theorem rep_nullGramModel (hlim : M.LimitRelation) : M.rep nullGramModel = 0 := by
  rw [nullGramModel, map_mul, M.rep_nullModel hlim, mul_zero]

theorem chartRep_nullGramModel :
    chartRep hq 0 β₁ nullGramModel = chartOp F (nullMat F * nullMat F) := by
  rw [nullGramModel, map_mul, map_star, chartRep_nullModel, ← chartOp_transpose, ← map_mul]
  congr 1
  change (nullMat F)ᵀ * nullMat F = nullMat F * nullMat F
  rw [nullMat_transpose]

/-- Regression test 2 (, ): under the limiting relation `B_0 = X² - 1/4` of the
pointed model, for every `m = j + 1 ≥ 1`,
`Φ((Y* Y)^m) = D_1 (N² D_2)^{m-1} N² D_1` exactly, with `D_1 = (J^{(n)} id)(V)`,
`D_2 = (J^{(n)} t²)(V)` and `N = (3/q) I + (6/q) J`. -/
theorem bocaMap_nullGram_pow (hlim : M.LimitRelation) (j : ℕ) :
    bocaMap hq A M 0 β₁
        (((bocaWord hq A M 0 β₁ nullTestWord).adjoint * bocaWord hq A M 0 β₁ nullTestWord) ^
          (j + 1)) =
      chartOp F (diagF F (polyDilate A.s id) *
        (nullMat F * nullMat F * diagF F (polyDilate A.s fun t => t * t)) ^ j *
          (nullMat F * nullMat F) * diagF F (polyDilate A.s id)) := by
  set D := bocaDil hq A M 0 β₁
  rw [bocaWord_nullGram_pow]
  have hS0 : ∀ b, M.rep b = 0 → M.state b = 0 := fun b hb => state_eq_zero_of_rep_eq_zero M hb
  have hSmul : ∀ b b', M.rep b = 0 → M.rep b' = 0 → M.rep (b * b') = 0 :=
    fun b b' hb _ => by rw [map_mul, hb, zero_mul]
  have hl : ∀ e ∈ List.replicate j (nullGramModel, atomFn A * atomFn A) ++
      [(nullGramModel, atomFn A)], M.rep e.1 = 0 := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · rw [(List.mem_replicate.mp he).2]
      exact rep_nullGramModel M hlim
    · rw [List.mem_singleton.mp he]
      exact rep_nullGramModel M hlim
  have h := map_pairWord D A.mass_sum hS0 hSmul (atomFn A) _ hl
  change D.Φ _ = _
  rw [h]
  have h₁ : povm (effects (vertexKraus (F := F) A.s)) (atomFn A) =
      chartOp F (diagF F (polyDilate A.s id)) := povm_vertexKraus_atoms A.s id
  have h₂ : povm (effects (vertexKraus (F := F) A.s)) (atomFn A * atomFn A) =
      chartOp F (diagF F (polyDilate A.s fun t => t * t)) :=
    povm_vertexKraus_atoms A.s fun t => t * t
  simp only [pairWord, List.map_append, List.map_replicate, List.map_cons, List.map_nil,
    List.prod_append, List.prod_replicate, List.prod_cons, List.prod_nil, mul_one, h₁, h₂,
    chartRep_nullGramModel hq, map_mul, map_pow, mul_assoc]

/-- The centering value of `N* N`. -/
theorem state_nullGramModel_eq_zero (hlim : M.LimitRelation) :
    M.state nullGramModel = 0 :=
  state_eq_zero_of_rep_eq_zero M (rep_nullGramModel M hlim)

/-- The defect formula for the first Gram moment without the limiting relation:
`Φ(Y* Y) = D_1 N² D_1 + c (D_2 - D_1²)` with `c = ⟪v, (N* N) v⟫` the centering value of `N* N`.
Under `LimitRelation`, `c = 0` (`state_nullGramModel_eq_zero`). -/
theorem bocaMap_nullGram_defect :
    bocaMap hq A M 0 β₁
        ((bocaWord hq A M 0 β₁ nullTestWord).adjoint * bocaWord hq A M 0 β₁ nullTestWord) =
      chartOp F (diagF F (polyDilate A.s id) * (nullMat F * nullMat F) *
          diagF F (polyDilate A.s id) +
        M.state nullGramModel • (diagF F (polyDilate A.s fun t => t * t) -
          diagF F (polyDilate A.s id) * diagF F (polyDilate A.s id))) := by
  set D := bocaDil hq A M 0 β₁
  set c := M.state nullGramModel
  set g₀ : ModelAlg := nullGramModel - algebraMap ℝ ModelAlg c
  have hg : nullGramModel = g₀ + algebraMap ℝ ModelAlg c := by simp [g₀]
  have hg₀ : M.state g₀ = 0 := by
    simp only [g₀, PointedModel.state, map_sub, Algebra.algebraMap_eq_smul_one, map_smul,
      map_one, _root_.sub_apply, _root_.smul_apply, inner_sub_right, real_inner_smul_right,
      one_apply_eq_self, real_inner_self_eq_norm_sq, M.norm_v]
    simp [c, PointedModel.state]
  have h₁ : povm (effects (vertexKraus (F := F) A.s)) (atomFn A) =
      chartOp F (diagF F (polyDilate A.s id)) := povm_vertexKraus_atoms A.s id
  have h₂ : povm (effects (vertexKraus (F := F) A.s)) (atomFn A * atomFn A) =
      chartOp F (diagF F (polyDilate A.s fun t => t * t)) :=
    povm_vertexKraus_atoms A.s fun t => t * t
  have hsplit : D.p (atomFn A) * D.r nullGramModel * D.p (atomFn A) =
      D.p (atomFn A) * D.r g₀ * D.p (atomFn A) + c • D.p (atomFn A * atomFn A) := by
    rw [hg, map_add, AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one, map_mul]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one]
  have hsand := D.sandwich A.mass_sum hg₀ (atomFn A) (atomFn A)
  have hπ : chartRep hq 0 β₁ g₀ = chartOp F (nullMat F * nullMat F) - c • 1 := by
    simp only [g₀, map_sub, Algebra.algebraMap_eq_smul_one, map_smul, map_one,
      chartRep_nullGramModel hq]
  rw [bocaWord_nullGram, hsplit]
  change D.Φ (_ + _) = _
  rw [D.Φ.map.map_add, D.Φ.map.map_smul]
  change D.Φ _ + c • D.Φ (D.p _) = _
  rw [hsand, BocaDilation.Φ, D.compress₁, h₁, h₂, hπ]
  simp only [map_add, map_mul, map_smul, map_sub, sub_mul, mul_sub, smul_mul_assoc,
    mul_smul_comm, mul_one, mul_assoc]
  module

end NullPowers

/-! ## Section 5: the trace bound `36 · 9^{m-1} / q` and the null-word moment clause -/

section NullTrace

open Row12TwoCopyOperatorBridge Boca

/-- The scalar inequality behind the null-word trace bound, with `q = 4 n + 5`. -/
theorem null_chain_numeric {n : ℝ} (hn : 1 ≤ n) (j : ℕ) :
    4 ^ (j + 1) * ((n - 1) * (9 / (4 * n + 5) ^ 2) ^ (j + 1) +
      (9 / (4 * n + 5) ^ 2 + (36 + 36 * n) / (4 * n + 5) ^ 2 * n) ^ (j + 1)) ≤
      36 * 9 ^ j * n / (4 * n + 5) := by
  have hq : 0 < 4 * n + 5 := by linarith
  set y : ℝ := 4 / (4 * n + 5) ^ 2 with hydef
  set x : ℝ := (4 * n + 2) ^ 2 / (4 * n + 5) ^ 2 with hxdef
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := by rw [hydef, div_le_one (by positivity)]; nlinarith
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [hxdef, div_le_one (by positivity)]; nlinarith
  have ha : 4 * (9 / (4 * n + 5) ^ 2) = 9 * y := by rw [hydef]; ring
  have hb : 4 * (9 / (4 * n + 5) ^ 2 + (36 + 36 * n) / (4 * n + 5) ^ 2 * n) = 9 * x := by
    rw [hxdef]
    field_simp
    ring
  have hsum : (n - 1) * y + x = 4 * n / (4 * n + 5) := by
    rw [hxdef, hydef]
    field_simp
    ring
  have hpy := pow_le_of_le_one hy0 hy1 (Nat.succ_ne_zero j)
  have hpx := pow_le_of_le_one hx0 hx1 (Nat.succ_ne_zero j)
  calc _ = (n - 1) * (4 * (9 / (4 * n + 5) ^ 2)) ^ (j + 1) +
        (4 * (9 / (4 * n + 5) ^ 2 + (36 + 36 * n) / (4 * n + 5) ^ 2 * n)) ^ (j + 1) := by
          rw [mul_pow, mul_pow]
          ring
    _ = 9 ^ (j + 1) * ((n - 1) * y ^ (j + 1) + x ^ (j + 1)) := by
          rw [ha, hb, mul_pow, mul_pow]
          ring
    _ ≤ 9 ^ (j + 1) * ((n - 1) * y + x) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left hpy (by linarith)) hpx) (by positivity)
    _ = 36 * 9 ^ j * n / (4 * n + 5) := by
          rw [hsum, pow_succ]
          ring

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F % 4 = 1)
  (A : AlphabetStage) (M : PointedModel) (β₁ : ℝ)

include hq in
/-- `τ(D_1 (N² D_2)^j N² D_1) ≤ 36 · 9^j / q` for every `j`. -/
theorem normTrace_null_chain_le (j : ℕ) :
    normTrace (diagF F (polyDilate A.s id) *
      (nullMat F * nullMat F * diagF F (polyDilate A.s fun t => t * t)) ^ j *
        (nullMat F * nullMat F) * diagF F (polyDilate A.s id)) ≤
      36 * 9 ^ j / (Fintype.card F : ℝ) := by
  have h4 := Spectral.four_mul_card_localSet hq
  have h5 : 5 ≤ Fintype.card F := Basic.card_ge_five_of_card_mod_four hq
  set n : ℕ := Fintype.card (Spectral.localSet F) with hndef
  have hcard : (Fintype.card F : ℝ) = 4 * (n : ℝ) + 5 := by
    have hc : n = (Spectral.localSet F).card := by simp [hndef]
    have h' : 4 * n + 5 = Fintype.card F := by omega
    exact_mod_cast h'.symm
  set d₁ : Spectral.localSet F → ℝ := fun x => polyDilate A.s id (Quartet.vertexV F x)
  set d₂ : Spectral.localSet F → ℝ := fun x => polyDilate A.s (fun t => t * t) (Quartet.vertexV F x)
  have hd₁ (x : Spectral.localSet F) : d₁ x ^ 2 ≤ 4 := by
    have h := abs_polyDilate_le (a := id) (M := 2) (fun y hy => abs_le.mpr hy) A.s
      (Quartet.vertexV F x)
    nlinarith [abs_nonneg (d₁ x), sq_abs (d₁ x)]
  have hd₂ (x : Spectral.localSet F) : 0 ≤ d₂ x ∧ d₂ x ≤ 4 := by
    refine ⟨?_, ?_⟩
    · change 0 ≤ ∑ i, polyMass A.s i (Quartet.vertexV F x) * (polyAtom A.s i * polyAtom A.s i)
      exact Finset.sum_nonneg fun i _ => mul_nonneg (polyMass_nonneg _ _ _) (mul_self_nonneg _)
    · have h := abs_polyDilate_le (a := fun t => t * t) (M := 4) (fun y hy => by
        rw [abs_mul_self]
        nlinarith [hy.1, hy.2]) A.s (Quartet.vertexV F x)
      exact (le_abs_self _).trans h
  have hD : diagF F (polyDilate A.s id) = Matrix.diagonal d₁ := rfl
  have hD₂ : diagF F (polyDilate A.s fun t => t * t) = Matrix.diagonal d₂ := rfl
  rw [hD, hD₂, nullMat_mul_self, Matrix.mul_assoc (Matrix.diagonal d₁)]
  have ht := chain_trace_le (by positivity) (by positivity) d₁ d₂ hd₁ hd₂ j
    (α := 9 / (Fintype.card F : ℝ) ^ 2)
    (β := (36 + 36 * (n : ℝ)) / (Fintype.card F : ℝ) ^ 2)
  unfold normTrace
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [← hndef, h0, Nat.cast_zero, div_zero]
    positivity
  · rw [← hndef, div_le_iff₀ (by exact_mod_cast hpos)]
    refine ht.trans ?_
    rw [← hndef, hcard]
    have hnum := null_chain_numeric (n := (n : ℝ)) (by exact_mod_cast hpos) j
    calc _ ≤ 36 * 9 ^ j * (n : ℝ) / (4 * (n : ℝ) + 5) := hnum
      _ = 36 * 9 ^ j / (4 * (n : ℝ) + 5) * (n : ℝ) := by ring

/-- Regression test 2, trace bound: under the limiting relation,
`τ(Φ((Y* Y)^m)) ≤ 36 · 9^{m-1} / q` for every `m = j + 1 ≥ 1`. -/
theorem tau_bocaMap_nullGram_pow_le (hlim : M.LimitRelation) (j : ℕ) :
    Frame.τ ((bocaMap hq A M 0 β₁).matrix
      (((bocaWord hq A M 0 β₁ nullTestWord).adjoint * bocaWord hq A M 0 β₁ nullTestWord) ^
        (j + 1))) ≤ 36 * 9 ^ j / (Fintype.card F : ℝ) := by
  change Frame.τ (coords (chartN F) (bocaMap hq A M 0 β₁ _)) ≤ _
  rw [bocaMap_nullGram_pow hq A M β₁ hlim, coords_chartOp, tau_toFrameMat]
  exact normTrace_null_chain_le hq A j

/-- Regression test 2, compressed form: under the limiting relation,
`τ((Φ(Y)ᵀ Φ(Y))^m) ≤ 36 · 9^{m-1} / q` for every `m = j + 1 ≥ 1`, by Kadison–Schwarz and
trace Jensen. -/
theorem tau_bocaMatrix_nullGram_pow_le (hlim : M.LimitRelation) (j : ℕ) :
    let Y := (bocaMap hq A M 0 β₁).matrix (bocaWord hq A M 0 β₁ nullTestWord)
    Frame.τ ((Yᵀ * Y) ^ (j + 1)) ≤ 36 * 9 ^ j / (Fintype.card F : ℝ) :=
  (UCP2.tau_gram_pow_le _ _ _).trans (tau_bocaMap_nullGram_pow_le hq A M β₁ hlim j)

end NullTrace

section NullClause

variable (seq : PrimeCliqueSeq) (A : AlphabetStage) (M : PointedModel) (β₁ : ℝ)

/-- Regression test 2 in moment-bound form: under the limiting relation, the trace clause of
`BocaFrameMomentBounds` holds unconditionally for the null word, with `C_B = 9`, against every
comparison representation. So the null word imposes no condition on the Row 9 hypothesis. -/
theorem bocaFrame_nullTestWord_traceBound (hmono : StrictMono seq.p) (hlim : M.LimitRelation)
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (L : ChartWord →ₗ[ℝ] (G →L[ℝ] G)) :
    ∃ C_B : ℝ, ∀ K : ℝ, 0 < K → ∀ᶠ k in atTop,
      Frame.τ (((bocaY seq A M 0 β₁ k nullTestWord)ᵀ * bocaY seq A M 0 β₁ k nullTestWord) ^
          (2 * Frame.momentOrder K (seq.p k))) ≤
        ‖L nullTestWord‖ ^ (4 * Frame.momentOrder K (seq.p k)) +
          C_B ^ (2 * Frame.momentOrder K (seq.p k)) / Real.sqrt (seq.p k) := by
  refine ⟨9, fun K _ => ?_⟩
  filter_upwards [hmono.tendsto_atTop.eventually_ge_atTop 16] with k hk
  have : Fact (seq.p k).Prime := seq.prime k
  have hp : (16 : ℝ) ≤ seq.p k := by exact_mod_cast hk
  have hs : 4 ≤ Real.sqrt (seq.p k) := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hspos : 0 < Real.sqrt (seq.p k) := by linarith
  have hnorm : 0 ≤ ‖L nullTestWord‖ ^ (4 * Frame.momentOrder K (seq.p k)) := by positivity
  rcases Nat.eq_zero_or_pos (Frame.momentOrder K (seq.p k)) with h0 | hpos
  · rw [h0, mul_zero, mul_zero, pow_zero, pow_zero, pow_zero]
    have hτ : Frame.τ (1 : Frame.Mat (chartDim seq k)) ≤ 1 := by
      unfold Frame.τ
      rw [Matrix.trace_one, Fintype.card_fin]
      exact div_self_le_one _
    have : (0 : ℝ) ≤ 1 / Real.sqrt (seq.p k) := by positivity
    linarith
  · obtain ⟨j, hj⟩ : ∃ j, 2 * Frame.momentOrder K (seq.p k) = j + 1 :=
      ⟨2 * Frame.momentOrder K (seq.p k) - 1, by omega⟩
    rw [hj]
    have hb := tau_bocaMatrix_nullGram_pow_le (card_zmod_mod_four seq k) A M β₁ hlim j
    rw [ZMod.card] at hb
    change Frame.τ ((((bocaMap (card_zmod_mod_four seq k) A M 0 β₁).matrix
      (bocaWord (card_zmod_mod_four seq k) A M 0 β₁ nullTestWord))ᵀ *
        (bocaMap (card_zmod_mod_four seq k) A M 0 β₁).matrix
          (bocaWord (card_zmod_mod_four seq k) A M 0 β₁ nullTestWord)) ^ (j + 1)) ≤ _
    refine hb.trans ((?_ : _ ≤ (9 : ℝ) ^ (j + 1) / Real.sqrt (seq.p k)).trans
      (le_add_of_nonneg_left hnorm))
    have hp0 : (0 : ℝ) < seq.p k := by linarith
    rw [div_le_div_iff₀ hp0 hspos]
    calc 36 * 9 ^ j * Real.sqrt (seq.p k) = 9 * 9 ^ j * (4 * Real.sqrt (seq.p k)) := by ring
      _ ≤ 9 * 9 ^ j * (Real.sqrt (seq.p k) * Real.sqrt (seq.p k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs hspos.le) (by positivity)
      _ = 9 ^ (j + 1) * seq.p k := by
          rw [Real.mul_self_sqrt hp0.le, pow_succ]
          ring

end NullClause

/-! ## Section 6: the physical comparison space and its certificates -/

section Physical

/-- A physical comparison space for the chart words: a Hilbert space with a symmetric vertex
representation `Z`, the edge letter `X`, the limiting letter `B_0` with `X² = 1/4 + B_0`, a
marked letter `B_1`, the interpolation parameter `b'`, and a unit vector `ξ` that centers `B_1`
(`τ(B_1) = 0`). The comparison letter is `B_{b'} = (1 - b') B_0 + b' B_1`. The deterministic
self-energy operators `weightedB` and `semiweightB` are not of this form: their marked part is
bounded below by the positive deterministic surplus `d_0 - ∑_{j=1}^8 |d_j| > 0`
(`Rows9And11PhysicalVarianceFix.row9_detSurplus`, `row11_detSurplus`; / 34 P3). -/
structure PhysicalSpace where
  G : Type
  [normed : NormedAddCommGroup G]
  [ips : InnerProductSpace ℝ G]
  [complete : CompleteSpace G]
  Z : VertexAlgebra →ₐ[ℝ] (G →L[ℝ] G)
  Z_symm : ∀ f, SymOp (Z f)
  X : G →L[ℝ] G
  B₀ : G →L[ℝ] G
  B₁ : G →L[ℝ] G
  b : ℝ
  limit : X * X = (1 / 4 : ℝ) • 1 + B₀
  ξ : G
  norm_ξ : ‖ξ‖ = 1
  centered : ⟪ξ, B₁ ξ⟫ = 0

attribute [instance] PhysicalSpace.normed PhysicalSpace.ips PhysicalSpace.complete

namespace PhysicalSpace

variable (S : PhysicalSpace)

/-- The physical marked letter `B_{b'} = (1 - b') B_0 + b' B_1`. -/
abbrev B : S.G →L[ℝ] S.G := (1 - S.b) • S.B₀ + S.b • S.B₁

/-- Evaluation of chart words on the physical space. -/
abbrev L : ChartWord →ₐ[ℝ] (S.G →L[ℝ] S.G) := compWord S.Z S.X S.B₀ S.B

theorem separable : SeparableSpace (LinearMap.range S.L.toLinearMap) :=
  separableSpace_range_compWord S.Z S.Z_symm S.X S.B₀ S.B

/-- Regression test 1 on every physical space: the marked-letter word has comparison norm at
least `1`. -/
theorem one_le_norm_markedObstruction : 1 ≤ ‖S.L (markedObstructionWord S.b)‖ :=
  one_le_norm_compWord_markedObstructionWord S.Z S.X S.B₀ S.B₁ S.b S.norm_ξ S.centered

/-- The null word vanishes on every physical space. -/
theorem L_nullTestWord : S.L nullTestWord = 0 := by
  have h : S.B₀ = S.X * S.X - (1 / 4 : ℝ) • 1 := by rw [S.limit]; abel
  change compWord S.Z S.X S.B₀ S.B nullTestWord = 0
  rw [h]
  exact compWord_nullTestWord _ _ _

/-- No contradiction from the marked-letter word: the arithmetic lower bound `1` is below the
physical side `‖x‖^{4k} + C^{2k}/√p` for every `k`, `C ≥ 0` and `p`. -/
theorem markedObstruction_compatible (k : ℕ) {C p : ℝ} (hC : 0 ≤ C) :
    1 ≤ ‖S.L (markedObstructionWord S.b)‖ ^ (4 * k) + C ^ (2 * k) / Real.sqrt p := by
  have h := one_le_pow₀ (n := 4 * k) S.one_le_norm_markedObstruction
  have : 0 ≤ C ^ (2 * k) / Real.sqrt p := by positivity
  linarith

end PhysicalSpace

/-- The Row 9 certificate on a physical space: projections, the inverse of the face precision
`z' - B_{b'} - λ' X`, and the inner and outer tests of
`Paley.Tree.weighted_two_projections_contradiction`, all on the physical operators. -/
structure Row9Certificate (S : PhysicalSpace) where
  P₁ : S.G →L[ℝ] S.G
  P₂ : S.G →L[ℝ] S.G
  Ainv : S.G → S.G
  compression : VertexCompression S.Z P₂ {z | 1 ≤ |(z : ℝ)|} outerRootTrace
  proj₁ : OrthoProj P₁
  proj₂ : OrthoProj P₂
  cover : ∀ x, ⟪x, (1 - P₂) x⟫ ≤ ⟪x, P₁ x⟫
  symm_X : SymOp S.X
  symm_B : SymOp S.B
  pos : PosOp (facePrecision WeightedInverse.weighted S.X S.B)
  inverse : ∀ x, facePrecision WeightedInverse.weighted S.X S.B (Ainv x) = x
  inner : ∀ v, let w := diagAct P₁ v
    ⟪sourceRow S.X w, Ainv (sourceRow S.X w)⟫ ≤ ⟪w, matrixLift WeightedInverse.weighted.M w⟫

/-- The Row 11 certificate on a physical space, for the semicircle outer test. -/
structure Row11Certificate (S : PhysicalSpace) where
  P₁ : S.G →L[ℝ] S.G
  P₂ : S.G →L[ℝ] S.G
  Ainv : S.G → S.G
  compression : VertexCompression S.Z P₂ Set.univ semicircleTrace
  proj₁ : OrthoProj P₁
  proj₂ : OrthoProj P₂
  cover : ∀ x, ⟪x, (1 - P₂) x⟫ ≤ ⟪x, P₁ x⟫
  symm_X : SymOp S.X
  symm_B : SymOp S.B
  pos : PosOp (facePrecision WeightedInverse.semiweight S.X S.B)
  inverse : ∀ x, facePrecision WeightedInverse.semiweight S.X S.B (Ainv x) = x
  inner : ∀ v, let w := diagAct P₁ v
    ⟪sourceRow S.X w, Ainv (sourceRow S.X w)⟫ ≤ ⟪w, matrixLift WeightedInverse.semiweight.M w⟫

variable {S : PhysicalSpace} {μ : Measure ℝ} {ν : Measure (Fin 5 → ℝ)} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν]

/-- The Row 9 (`0.65785`) contradiction on a certified physical space, for any positive linear
functional satisfying the face identities. -/
theorem Row9Certificate.contradiction (C : Row9Certificate S)
    {ρ : (S.G →L[ℝ] S.G) →ₗ[ℝ] ℝ} (hρ : ∀ T : S.G →L[ℝ] S.G, PosOp T → 0 ≤ ρ T)
    (law : CliqueFaceLaw μ (65785 / 100000)) (faces : ExchangeableFaces μ ν)
    (hid : FaceIdentities μ ν (65785 / 100000) ρ S.Z S.X S.B₀ S.B) : False :=
  Paley.Tree.weighted_two_projections_contradiction C.compression C.proj₁ C.proj₂ C.cover
    C.symm_X C.symm_B C.pos C.inverse C.inner hρ law faces hid S.limit

/-- The Row 11 (`0.63299`) contradiction on a certified physical space. -/
theorem Row11Certificate.contradiction (C : Row11Certificate S)
    {ρ : (S.G →L[ℝ] S.G) →ₗ[ℝ] ℝ} (hρ : ∀ T : S.G →L[ℝ] S.G, PosOp T → 0 ≤ ρ T)
    (law : CliqueFaceLaw μ (63299 / 100000)) (faces : ExchangeableFaces μ ν)
    (hid : FaceIdentities μ ν (63299 / 100000) ρ S.Z S.X S.B₀ S.B) : False :=
  Paley.Tree.semiweight_two_projections_contradiction C.compression C.proj₁ C.proj₂ C.cover
    C.symm_X C.symm_B C.pos C.inverse C.inner hρ law faces hid S.limit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The inner test passes down the quadratic-form order: if the physical inverse is dominated by
an operator `T` that passes the inner test, it passes too. -/
theorem innerTest_of_opLe {X R T P₁ : H →L[ℝ] H} {N : Matrix (Fin 2) (Fin 2) ℝ}
    (hle : OpLe R T)
    (hT : ∀ v, let w := diagAct P₁ v
      ⟪sourceRow X w, T (sourceRow X w)⟫ ≤ ⟪w, matrixLift N w⟫) :
    ∀ v, let w := diagAct P₁ v
      ⟪sourceRow X w, R (sourceRow X w)⟫ ≤ ⟪w, matrixLift N w⟫ :=
  fun v => (hle _).trans (hT v)

/-- The link to `Tree.PhysicalResolventComparison`: under subordination and the self-energy
majorant, the conditional expectation `E(R)` of the physical resolvent passes every inner test
that the deterministic inverse `T` of the comparison precision `A` passes
(`conditional_resolvent_le`). -/
theorem innerTest_of_conditional_resolvent {τ : (H →L[ℝ] H) →L[ℝ] ℝ} {C : DetExpectation τ}
    {dₘ A T R X P₁ : H →L[ℝ] H} {energy : (H →L[ℝ] H) → (H →L[ℝ] H)}
    {N : Matrix (Fin 2) (Fin 2) ℝ} (ha : SymOp A) (hp : PosOp A) (ht : ∀ x, A (T x) = x)
    (hsub : ∀ x, (A + dₘ - energy (C.E R)) (C.E R x) = x)
    (hmajor : OpLe (energy (C.E R)) dₘ)
    (hT : ∀ v, let w := diagAct P₁ v
      ⟪sourceRow X w, T (sourceRow X w)⟫ ≤ ⟪w, matrixLift N w⟫) :
    ∀ v, let w := diagAct P₁ v
      ⟪sourceRow X w, C.E R (sourceRow X w)⟫ ≤ ⟪w, matrixLift N w⟫ :=
  innerTest_of_opLe (conditional_resolvent_le ha hp ht hsub hmajor) hT

end Physical

/-! ## Section 7: Rows 9 and 11 against the physical comparison space -/

section Rows

/-- Comparison spaces for the fixed alphabets whose norms converge to the norms of a physical
space (the quantile coupling of `thm:faces`, with the physical space in place of the
deterministic self-energy space). -/
structure PhysicalStageComparison (S : PhysicalSpace) where
  G : ℕ → Type
  [normed : ∀ n, NormedAddCommGroup (G n)]
  [ips : ∀ n, InnerProductSpace ℝ (G n)]
  L : ∀ n, ChartWord →ₗ[ℝ] (G n →L[ℝ] G n)
  unit : ∀ n, L n 1 = 1
  separable : ∀ n, SeparableSpace (LinearMap.range (L n))
  norm_tendsto : ∀ x, Tendsto (fun n => ‖L n x‖) atTop (𝓝 ‖S.L x‖)

attribute [instance] PhysicalStageComparison.normed PhysicalStageComparison.ips

/-- The constant family is a physical stage comparison. -/
def PhysicalStageComparison.const (S : PhysicalSpace) : PhysicalStageComparison S where
  G _ := S.G
  L _ := S.L.toLinearMap
  unit _ := S.L.map_one
  separable _ := S.separable
  norm_tendsto _ := tendsto_const_nhds

/-- Row 9 input against a physical comparison space (, and ): along every
strictly increasing prime clique sequence of ratio `0.65785` with weakly convergent five-face
laws there are a centered pointed model satisfying the limiting relation `B_0 = X² - 1/4`, a
physical space `S` with a Row 9 certificate on its own operators, and stage comparisons with
norms converging to those of `S`, such that at every fixed alphabet stage the Boca map with
`β₀ = 0` and `β₁ = b'` satisfies the moment bounds of `eq:dilationmoment`. -/
def Row9PhysicalBocaHypothesis : Prop :=
  ∀ (seq : PrimeCliqueSeq) (ν : ProbabilityMeasure (Fin 5 → ℝ)), StrictMono seq.p →
    Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop
      (𝓝 (65785 / 100000)) →
    Tendsto seq.fiveFaceProb atTop (𝓝 ν) →
    ∃ M : PointedModel, M.Centered ∧ M.LimitRelation ∧
      ∃ (S : PhysicalSpace) (_ : Row9Certificate S) (T : PhysicalStageComparison S),
        ∀ n, BocaFrameMomentBounds seq (stageAlphabet n) M 0 S.b (T.L n)

/-- Row 9 (`0.65785`) against a certified physical comparison space, in the order of limits of
the manuscript: fixed alphabet first, primes second, alphabet limit last. The positive limiting
state lives on the physical space, whose face identities come from
`faceIdentities_of_stage_limits`, and the contradiction is the Row 9 certificate on the physical
operators. -/
theorem paleyCliqueConst_lt_65785_of_physical_boca_moments (h : Row9PhysicalBocaHypothesis) :
    paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) := by
  by_contra! hle
  obtain ⟨seq, ν, hmono, _, hratio, hν, _⟩ :=
    Higher.SignedChainBridge.exists_weakLimit_primeCliqueSeq_of_le_paleyCliqueConst
      (by norm_num) hle
  obtain ⟨M, hc, -, S, C, T, hb⟩ := h seq ν hmono hratio hν
  have hνw := (seq.weaklyConvergesTo_iff_tendsto ν).mpr hν
  have := S.separable
  have : ∀ n, SeparableSpace (LinearMap.range (T.L n)) := T.separable
  have hMB (n : ℕ) := bocaFrames_momentBounds seq (stageAlphabet n) M 0 S.b hmono
    (by norm_num) hratio (T.unit n) (hb n)
  obtain ⟨σ, τ, a, ρ, hσ, hτ, -, -, hpos, hin, hout⟩ :=
    MatrixFrames.exists_iterated_limit_state T.L (L := S.L.toLinearMap) S.L.map_one
      T.norm_tendsto (fun n => bocaFrames seq (stageAlphabet n) M 0 S.b) hMB
      hmono.tendsto_atTop tendsto_map
  have hid := faceIdentities_of_stage_limits seq hνw hratio S.Z S.X S.B₀ S.B hmono M hc S.b ρ
    fun x I I' hs hI =>
      iterated_limit_value hσ hτ (s := fun n k =>
        (bocaFrames seq (stageAlphabet n) M 0 S.b).sample (seq.p k) x)
        (fun n => hin n x) hs hI (hout x)
  have : IsProbabilityMeasure ((ν : Measure (Fin 5 → ℝ)).map fun v => v 0) :=
    isProbabilityMeasure_marginal0 ν
  have hfaces := limit_exchangeableFaces seq hνw (integral_marginal0_bcf ν)
  have hlaw := limit_cliqueFaceLaw_fourthMoment seq hνw (integral_marginal0_bcf ν)
    (by norm_num) hratio
  exact C.contradiction (ρ := ρ.toLinearMap) hpos (cliqueFaceLaw_lifted hlaw hfaces)
    (exchangeableFaces_lifted hfaces) hid

/-- Row 11 input against a physical comparison space: the undilated chart word moment bounds
(`lem:chart`, `thm:open`) against a physical space with a Row 11 certificate, with
`β₁ = b'`. The frame bound of `lem:frame` is not assumed. -/
def Row11PhysicalChartHypothesis : Prop :=
  ∀ (seq : PrimeCliqueSeq) (ν : ProbabilityMeasure (Fin 5 → ℝ)), StrictMono seq.p →
    Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop
      (𝓝 (63299 / 100000)) →
    Tendsto seq.fiveFaceProb atTop (𝓝 ν) →
    ∃ (β₀ : ℝ) (S : PhysicalSpace) (_ : Row11Certificate S),
      CliqueFrameSecondMoment.ChartWordMomentBounds seq S.L β₀ S.b

/-- Row 11 (`0.63299`) against a certified physical comparison space. Clique extraction, weak
limits, the exact chart matching, the unconditional frame bound of `lem:frame`, the state
extraction and the face identities are proved; the contradiction is the Row 11 certificate on
the physical operators. -/
theorem paleyCliqueConst_lt_63299_of_physical_chart_moments
    (h : Row11PhysicalChartHypothesis) :
    paleyCliqueConst < ((63299 / 100000 : ℝ) : EReal) := by
  by_contra! hle
  obtain ⟨seq, ν, hmono, _, hratio, hν, _⟩ :=
    Higher.SignedChainBridge.exists_weakLimit_primeCliqueSeq_of_le_paleyCliqueConst
      (by norm_num) hle
  obtain ⟨β₀, S, C, hb⟩ := h seq ν hmono hratio hν
  have hνw := (seq.weaklyConvergesTo_iff_tendsto ν).mpr hν
  have := S.separable
  have hM := chartFrames_momentBounds seq hmono
    (CliqueFrameSecondMoment.chartMomentBounds_of_word seq (by norm_num) hratio hb)
  have hmatch := chartFrames_cliqueFrameMatching seq hmono S.Z S.X S.B₀ S.B β₀ S.b
  have : IsProbabilityMeasure ((ν : Measure (Fin 5 → ℝ)).map fun v => v 0) :=
    isProbabilityMeasure_marginal0 ν
  obtain ⟨ρ, -, -, hpos, hid⟩ :=
    exists_state_with_face_identities_of_cliqueFrameMatching seq hνw (integral_marginal0_bcf ν)
      hratio hM hmono.tendsto_atTop tendsto_map hmatch
  exact C.contradiction (ρ := ρ.toLinearMap) hpos
    (limit_cliqueFaceLaw_fourthMoment seq hνw (integral_marginal0_bcf ν) (by norm_num) hratio)
    (limit_exchangeableFaces seq hνw (integral_marginal0_bcf ν)) hid

/-- Both regression tests are built into the Row 9 hypothesis: on the physical space of any
witness the marked-letter word has norm at least `1`, the null word has norm `0`, and the
null-word trace clause holds unconditionally for the Boca frames. -/
theorem row9Physical_regressions (seq : PrimeCliqueSeq) (hmono : StrictMono seq.p)
    (M : PointedModel) (hlim : M.LimitRelation) (S : PhysicalSpace)
    (T : PhysicalStageComparison S) (n : ℕ) :
    1 ≤ ‖S.L (markedObstructionWord S.b)‖ ∧ S.L nullTestWord = 0 ∧
      ∃ C_B : ℝ, ∀ K : ℝ, 0 < K → ∀ᶠ k in atTop,
        Frame.τ (((bocaY seq (stageAlphabet n) M 0 S.b k nullTestWord)ᵀ *
            bocaY seq (stageAlphabet n) M 0 S.b k nullTestWord) ^
            (2 * Frame.momentOrder K (seq.p k))) ≤
          ‖T.L n nullTestWord‖ ^ (4 * Frame.momentOrder K (seq.p k)) +
            C_B ^ (2 * Frame.momentOrder K (seq.p k)) / Real.sqrt (seq.p k) :=
  ⟨S.one_le_norm_markedObstruction, S.L_nullTestWord,
    bocaFrame_nullTestWord_traceBound seq (stageAlphabet n) M S.b hmono hlim (T.L n)⟩

end Rows

/-! ## Section 8: a concrete physical space -/

section NonVacuity

open Realization

/-- A concrete physical space: the semicircle free-product realization, with `Z`, `X` and
`B_0 = X² - 1/4` of `Realization`, the marked letter `B_1 = 0` (centered at the vacuum), and
any parameter `b'`. It carries no certificate. -/
def semicirclePhysical (b : ℝ) : PhysicalSpace where
  G := H semicircle
  Z := Z semicircle
  Z_symm := Z_symm semicircle
  X := Xlift semicircle
  B₀ := B₀lift semicircle
  B₁ := 0
  b := b
  limit := Xlift_sq semicircle
  ξ := productVacuum semicircle
  norm_ξ := by
    have h := productVacuum_unit semicircle
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (productVacuum semicircle)]
  centered := by simp

/-- Structural non-vacuity: on a concrete physical space both regression tests hold at once,
`‖x_marked‖ ≥ 1` and `‖x_null‖ = 0`, and a centered pointed model with the limiting relation
exists (`pauliModel`). -/
theorem semicirclePhysical_regressions (b : ℝ) :
    1 ≤ ‖(semicirclePhysical b).L (markedObstructionWord b)‖ ∧
      (semicirclePhysical b).L nullTestWord = 0 ∧
      pauliModel.Centered ∧ pauliModel.LimitRelation :=
  ⟨(semicirclePhysical b).one_le_norm_markedObstruction,
    (semicirclePhysical b).L_nullTestWord, pauliModel_centered, pauliModel_limitRelation⟩

end NonVacuity

end Paley.FreeProb.Rows9And11PhysicalComparisonFix
