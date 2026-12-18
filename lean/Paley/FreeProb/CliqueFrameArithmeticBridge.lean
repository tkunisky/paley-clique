/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.FiveFaceCliqueBridge
public import Paley.FreeProb.QuartetUnconditionalMellin
public import Paley.Higher.CliqueLimitBridge
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Algebra.Star.Free
import Mathlib.Tactic

/-!
# Concrete clique-chart frames and the arithmetic inputs of Rows 7, 9 and 11

This module builds the concrete finite-field frames of `thm:faces` (`paper.tex`, Section 12)
on the whole local chart `D = localSet (ZMod p)` and connects them to the abstract frame
interfaces of `Paley.FreeProb.CliqueStateExtraction` and
`Paley.FreeProb.FiveFaceCliqueBridge`.

* `ChartWord` is the free real algebra on the chart alphabet: one letter for every vertex test
 function continuous on `[-2, 2]`, and the three letters `X`, `B_{β₀}`, `B_{β₁}`.
 `chartWordMat` evaluates a word on the finite chart and `compWord` on a comparison space.
* `chartFrames seq β₀ β₁` is the concrete `MatrixFrames` family whose frame at the prime
 `seq.p k` is the normalized clique frame `F = cliqueFrame (seq.S k)` of `lem:frame`, with
 the identity positive map, so that its sample is `ρ_p(Y) = τ_p(F Y)` as in the proof of
 `thm:faces`.
* Unconditional finite-field facts: `F` is positive semidefinite with `τ(F) = 1`
 (`posSemidef_cliqueFrame`, `normTrace_cliqueFrame`); the letters have operator norms
 bounded uniformly in `p` by Hasse (`‖V‖ ≤ 2`) and the Mellin bound (`‖B₁‖ ≤ 3/2`)
 (`matOpNormLe_chartLetterMat`); the `B₀ ↦ X² - 1/4` chart replacement costs
 `O(1/p)` in every frame sample (`abs_chartFrames_marked_sub_centered_le`).
* `chartFrames_cliqueFrameMatching`: `FiveFaceCliqueBridge.CliqueFrameMatching` holds exactly,
 with every difference identically zero, along any prime clique sequence with strictly
 increasing primes. This is pure finite-field clique algebra and has no arithmetic input.
* `separableSpace_range_compWord`: the range of `compWord` on a comparison space whose vertex
 operators are symmetric is separable, which the state extraction requires.
* `chartFrames_momentBounds`: `MatrixFrames.MomentBounds` for the concrete frames reduces to
 `ChartMomentBounds`, which consists of the frame bound `τ(F²) = O(log p)` of `lem:frame`
 and the logarithmic-order trace moment bounds of the chart words, the finite-field content
 of `lem:chart`, `thm:open` and `lem:marginal`.
* `paleyCliqueConst_lt_63299_of_chart_moment_bounds` (Row 11) and
 `paleyCliqueConst_lt_65785_of_chart_moment_bounds` (Row 9) conclude from these chart
 moment bounds alone.
* `paleyCliqueConst_lt_66605_of_chart_boca_bounds` (Row 7) discharges `hsign`, `hB_sa`,
 `hB_norm`, `hπb` and `hlow` of
 `CliqueBocaFrameBridge.row7_bound_of_boca_dilated_moments_of_lt_forcing` with a concrete
 finite-field realization of `row7SignOp` on the chart (letters `a ↦ P (B_b + λ X) P`,
 `b ↦ P (η' X + γ'/2) P`, `B = V`; `row7_hsign`), and the Mellin hypothesis with
 `QuartetUnconditionalMellin.nontrivialMellinBound_unconditional`. Only the dilated stage
 moments `Row7ChartStageBounds` (`hstage`) remain, together with the choice of the comparison
 representation `ρ` of the free `*`-algebra on two self-adjoint letters.

The Row 9 hypothesis is stated for the undilated chart frame with the identity positive map.
The paper reaches Row 9 through the dilation `Φ_p` of `lem:lift`; whether the undilated
moment bounds hold against the cubic comparison space is not established here.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.FreeProb.CliqueFrameArithmeticBridge

open MeasureTheory Filter Topology TopologicalSpace Set
open Paley.FreeProb Paley.Tree Paley.FreeProb.FiveFaceCliqueBridge
open scoped Matrix Matrix.Norms.L2Operator Pointwise RealInnerProductSpace

/-! ## Section 1: the chart alphabet and its two evaluations -/

section Alphabet

/-- A vertex test function, continuous on the Hasse interval `[-2, 2]`. -/
abbrev VertexLetter : Type := {a : ℝ → ℝ // ContinuousOn a (Set.Icc (-2 : ℝ) 2)}

/-- The chart alphabet: vertex test functions and the three letters `X`, `B_{β₀}`, `B_{β₁}`. -/
abbrev ChartLetter : Type := VertexLetter ⊕ Fin 3

/-- Real words in the chart alphabet. -/
abbrev ChartWord : Type := FreeAlgebra ℝ ChartLetter

/-- The vertex letter `a(V)`. -/
def vertexWord (a : ℝ → ℝ) (ha : ContinuousOn a (Set.Icc (-2 : ℝ) 2)) : ChartWord :=
  FreeAlgebra.ι ℝ (Sum.inl ⟨a, ha⟩)

/-- The edge letter `X`. -/
def edgeLetter : ChartWord := FreeAlgebra.ι ℝ (Sum.inr 0)

/-- The first marked letter `B_{β₀}`. -/
def markedLetter₀ : ChartWord := FreeAlgebra.ι ℝ (Sum.inr 1)

/-- The second marked letter `B_{β₁}`. -/
def markedLetter₁ : ChartWord := FreeAlgebra.ι ℝ (Sum.inr 2)

variable (K : Type*) [Field K] [Fintype K] [DecidableEq K]

/-- Real matrices on the local chart `D = localSet K`. -/
abbrev ChartMat : Type _ := Matrix (Spectral.localSet K) (Spectral.localSet K) ℝ

/-- Letters as chart matrices: `a ↦ a(V)`, then `X`, `B_{β₀}`, `B_{β₁}`. -/
def chartLetterMat (β₀ β₁ : ℝ) : ChartLetter → ChartMat K :=
  Sum.elim (fun a => diagF K a.val) ![Spectral.localX K, Quartet.opBb K β₀, Quartet.opBb K β₁]

/-- Evaluation of chart words on the finite chart. -/
def chartWordMat (β₀ β₁ : ℝ) : ChartWord →ₐ[ℝ] ChartMat K :=
  FreeAlgebra.lift ℝ (chartLetterMat K β₀ β₁)

variable {K}

@[simp] theorem chartWordMat_vertexWord (β₀ β₁ : ℝ) (a : ℝ → ℝ)
    (ha : ContinuousOn a (Set.Icc (-2 : ℝ) 2)) :
    chartWordMat K β₀ β₁ (vertexWord a ha) = diagF K a := by
  simp [chartWordMat, vertexWord, chartLetterMat]

@[simp] theorem chartWordMat_edgeLetter (β₀ β₁ : ℝ) :
    chartWordMat K β₀ β₁ edgeLetter = Spectral.localX K := by
  simp [chartWordMat, edgeLetter, chartLetterMat]

@[simp] theorem chartWordMat_markedLetter₀ (β₀ β₁ : ℝ) :
    chartWordMat K β₀ β₁ markedLetter₀ = Quartet.opBb K β₀ := by
  simp [chartWordMat, markedLetter₀, chartLetterMat]

@[simp] theorem chartWordMat_markedLetter₁ (β₀ β₁ : ℝ) :
    chartWordMat K β₀ β₁ markedLetter₁ = Quartet.opBb K β₁ := by
  simp [chartWordMat, markedLetter₁, chartLetterMat]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Letters as operators on a comparison space. -/
def compLetter (Z : VertexAlgebra →ₐ[ℝ] (H →L[ℝ] H)) (X B₀ B : H →L[ℝ] H) :
    ChartLetter → (H →L[ℝ] H) :=
  Sum.elim (fun a => Z (vertexFn a.val a.property)) ![X, B₀, B]

/-- Evaluation of chart words on a comparison space. -/
def compWord (Z : VertexAlgebra →ₐ[ℝ] (H →L[ℝ] H)) (X B₀ B : H →L[ℝ] H) :
    ChartWord →ₐ[ℝ] (H →L[ℝ] H) :=
  FreeAlgebra.lift ℝ (compLetter Z X B₀ B)

variable (Z : VertexAlgebra →ₐ[ℝ] (H →L[ℝ] H)) (X B₀ B : H →L[ℝ] H)

@[simp] theorem compWord_vertexWord (a : ℝ → ℝ) (ha : ContinuousOn a (Set.Icc (-2 : ℝ) 2)) :
    compWord Z X B₀ B (vertexWord a ha) = Z (vertexFn a ha) := by
  simp [compWord, vertexWord, compLetter]

@[simp] theorem compWord_edgeLetter : compWord Z X B₀ B edgeLetter = X := by
  simp [compWord, edgeLetter, compLetter]

@[simp] theorem compWord_markedLetter₀ : compWord Z X B₀ B markedLetter₀ = B₀ := by
  simp [compWord, markedLetter₀, compLetter]

@[simp] theorem compWord_markedLetter₁ : compWord Z X B₀ B markedLetter₁ = B := by
  simp [compWord, markedLetter₁, compLetter]

end Alphabet

/-! ## Section 2: unconditional finite-field facts on the chart -/

section FiniteChart

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The clique frame is positive semidefinite for every finite set of projective points. -/
theorem posSemidef_cliqueFrame (S : Finset (Option K)) :
    (Spectral.cliqueFrame S).PosSemidef := by
  have heq : Spectral.cliqueFrame S =
      (((Spectral.localSet K).card : ℝ) / ((Spectral.orderedTriples S).card : ℝ)) •
        ∑ T ∈ Spectral.orderedTriples S,
          Matrix.vecMulVec (Spectral.cliqueChartVec S T) (star (Spectral.cliqueChartVec S T)) := by
    ext x y
    simp [Spectral.cliqueFrame, Matrix.vecMulVec_apply, Matrix.sum_apply]
  rw [heq]
  refine Matrix.PosSemidef.smul ?_ (by positivity)
  exact Matrix.posSemidef_sum _ fun T _ => Matrix.posSemidef_vecMulVec_self_star _

/-- The clique frame has normalized trace one: `cliqueFrame_vertex` at the constant `1`. -/
theorem normTrace_cliqueFrame (hq : Fintype.card K % 4 = 1) {S : Finset (Option K)}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Spectral.projConfR K x y = 1) (hn : 5 ≤ S.card) :
    normTrace (Spectral.cliqueFrame S) = 1 := by
  have h := cliqueFrame_vertex hq hS hn (fun _ => 1)
  have hd : diagF K (fun _ => 1) = 1 := Matrix.diagonal_one
  rw [hd, Matrix.mul_one] at h
  rw [h, fiveFaceAvg]
  have hne : ((orderedFiveTuples S).card : ℝ) ≠ 0 := by
    exact_mod_cast (orderedFiveTuples_nonempty hn).card_pos.ne'
  simp [hne]

end FiniteChart

/-! ## Section 3: the concrete clique-chart frames along a prime clique sequence -/

section ChartFrames

variable (K : Type*) [Field K] [Fintype K] [DecidableEq K]

/-- Chart matrices as `Frame.Mat` by the canonical enumeration of the chart. -/
def toFrameMat : ChartMat K ≃ₐ[ℝ] Frame.Mat (Fintype.card (Spectral.localSet K)) :=
  Matrix.reindexAlgEquiv ℝ ℝ (Fintype.equivFin (Spectral.localSet K))

variable {K}

theorem tau_toFrameMat (A : ChartMat K) : Frame.τ (toFrameMat K A) = normTrace A := by
  unfold Frame.τ normTrace
  congr 1
  simp only [toFrameMat, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.trace,
    Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp (Fintype.equivFin (Spectral.localSet K)).symm (fun x => A x x)

theorem toFrameMat_transpose (A : ChartMat K) : toFrameMat K Aᵀ = (toFrameMat K A)ᵀ := by
  simp [toFrameMat]

theorem tau_toFrameMat_mul (A B : ChartMat K) :
    Frame.τ (toFrameMat K A * toFrameMat K B) = normTrace (A * B) := by
  rw [← map_mul, tau_toFrameMat]

theorem tau_toFrameMat_pow (A : ChartMat K) (n : ℕ) :
    Frame.τ (toFrameMat K A ^ n) = normTrace (A ^ n) := by
  rw [← map_pow, tau_toFrameMat]

theorem tau_toFrameMat_gram (A : ChartMat K) (n : ℕ) :
    Frame.τ (((toFrameMat K A)ᵀ * toFrameMat K A) ^ n) = normTrace ((Aᵀ * A) ^ n) := by
  rw [← toFrameMat_transpose, ← map_mul, ← map_pow, tau_toFrameMat]

theorem posSemidef_toFrameMat {A : ChartMat K} (hA : A.PosSemidef) :
    (toFrameMat K A).PosSemidef := by
  rw [toFrameMat, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply]
  exact hA.submatrix _

variable (seq : PrimeCliqueSeq)

/-- The chart dimension `|D|` at step `k`. -/
def chartDim (k : ℕ) : ℕ :=
  have : Fact (seq.p k).Prime := seq.prime k
  Fintype.card (Spectral.localSet (ZMod (seq.p k)))

/-- The normalized clique frame `F_k = cliqueFrame (seq.S k)` at step `k`. -/
def chartFrameAt (k : ℕ) : Frame.Mat (chartDim seq k) :=
  have : Fact (seq.p k).Prime := seq.prime k
  toFrameMat (ZMod (seq.p k)) (Spectral.cliqueFrame (seq.S k))

/-- Evaluation of chart words at step `k`. -/
def chartWordAt (β₀ β₁ : ℝ) (k : ℕ) : ChartWord →ₐ[ℝ] Frame.Mat (chartDim seq k) :=
  have : Fact (seq.p k).Prime := seq.prime k
  (toFrameMat (ZMod (seq.p k))).toAlgHom.comp (chartWordMat (ZMod (seq.p k)) β₀ β₁)

/-- The step whose prime is `p`, or `0` if there is none. -/
def chartIndex (p : ℕ) : ℕ := by
  classical
  exact if h : ∃ k, seq.p k = p then Nat.find h else 0

theorem chartIndex_p (hmono : StrictMono seq.p) (k : ℕ) : chartIndex seq (seq.p k) = k := by
  classical
  have h : ∃ j, seq.p j = seq.p k := ⟨k, rfl⟩
  unfold chartIndex
  split_ifs
  exact hmono.injective (Nat.find_spec h)

/-- The concrete clique-chart frames: frame `F_k`, identity positive map, word evaluation on
the chart, indexed by the prime `p = seq.p k`. -/
def chartFrames (β₀ β₁ : ℝ) : MatrixFrames ChartWord where
  d p := chartDim seq (chartIndex seq p)
  n p := chartDim seq (chartIndex seq p)
  W p := chartFrameAt seq (chartIndex seq p)
  Ψ _ := LinearMap.id
  Y p := (chartWordAt seq β₀ β₁ (chartIndex seq p)).toLinearMap

/-- The frame sample at step `k`, `τ(F_k Y_k(x))`. -/
def chartSample (β₀ β₁ : ℝ) (k : ℕ) (x : ChartWord) : ℝ :=
  Frame.τ (chartFrameAt seq k * chartWordAt seq β₀ β₁ k x)

theorem chartFrames_sample (β₀ β₁ : ℝ) (p : ℕ) (x : ChartWord) :
    (chartFrames seq β₀ β₁).sample p x = chartSample seq β₀ β₁ (chartIndex seq p) x := rfl

theorem chartSample_eq (β₀ β₁ : ℝ) (k : ℕ) (x : ChartWord) :
    chartSample seq β₀ β₁ k x =
      (have : Fact (seq.p k).Prime := seq.prime k
       normTrace (Spectral.cliqueFrame (seq.S k) * chartWordMat (ZMod (seq.p k)) β₀ β₁ x)) := by
  have : Fact (seq.p k).Prime := seq.prime k
  exact tau_toFrameMat_mul _ _

/-- Along strictly increasing primes, the sample at `seq.p k` is the clique-frame trace of the
chart word at step `k`. -/
theorem chartFrames_sample_seq (hmono : StrictMono seq.p) (β₀ β₁ : ℝ) (k : ℕ)
    (x : ChartWord) :
    (chartFrames seq β₀ β₁).sample (seq.p k) x =
      (have : Fact (seq.p k).Prime := seq.prime k
       normTrace (Spectral.cliqueFrame (seq.S k) * chartWordMat (ZMod (seq.p k)) β₀ β₁ x)) := by
  rw [chartFrames_sample, chartIndex_p seq hmono, chartSample_eq]

theorem posSemidef_chartFrameAt (k : ℕ) : (chartFrameAt seq k).PosSemidef := by
  have : Fact (seq.p k).Prime := seq.prime k
  exact posSemidef_toFrameMat (posSemidef_cliqueFrame _)

theorem tau_chartFrameAt (k : ℕ) : Frame.τ (chartFrameAt seq k) = 1 := by
  have : Fact (seq.p k).Prime := seq.prime k
  have hq : Fintype.card (ZMod (seq.p k)) % 4 = 1 := by simpa [ZMod.card] using seq.mod_four k
  exact (tau_toFrameMat _).trans (normTrace_cliqueFrame hq (seq.clique k) (seq.card_ge_five k))

theorem tau_chartFrameAt_sq (k : ℕ) :
    Frame.τ (chartFrameAt seq k ^ 2) =
      (have : Fact (seq.p k).Prime := seq.prime k
       normTrace (Spectral.cliqueFrame (seq.S k) ^ 2)) := by
  have : Fact (seq.p k).Prime := seq.prime k
  exact tau_toFrameMat_pow _ 2

theorem tau_chartWordAt_gram (β₀ β₁ : ℝ) (k : ℕ) (x : ChartWord) (m : ℕ) :
    Frame.τ (((chartWordAt seq β₀ β₁ k x)ᵀ * chartWordAt seq β₀ β₁ k x) ^ m) =
      (have : Fact (seq.p k).Prime := seq.prime k
       normTrace (((chartWordMat (ZMod (seq.p k)) β₀ β₁ x)ᵀ *
         chartWordMat (ZMod (seq.p k)) β₀ β₁ x) ^ m)) := by
  have : Fact (seq.p k).Prime := seq.prime k
  exact tau_toFrameMat_gram _ m

end ChartFrames

/-! ## Section 4: exact clique-frame matching -/

section Matching

variable (seq : PrimeCliqueSeq)
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `CliqueFrameMatching` for the concrete chart frames holds with every difference identically
zero. It uses only the definitions of the clique-frame traces in `FiveFaceCliqueBridge`. -/
theorem chartFrames_cliqueFrameMatching (hmono : StrictMono seq.p)
    (Z : VertexAlgebra →ₐ[ℝ] (H →L[ℝ] H)) (X B₀ B : H →L[ℝ] H) (β₀ β₁ : ℝ) :
    CliqueFrameMatching seq (chartFrames seq β₀ β₁) (compWord Z X B₀ B).toLinearMap Z X B₀ B
      β₀ β₁ where
  vertex a ha := by
    refine ⟨vertexWord a ha, by simp, tendsto_const_nhds.congr fun k => ?_⟩
    have : Fact (seq.p k).Prime := seq.prime k
    rw [chartFrames_sample_seq seq hmono]
    simp [PrimeCliqueSeq.vertexTrace]
  edge a b ha hb := by
    refine ⟨vertexWord a ha * edgeLetter * vertexWord b hb, by simp,
      tendsto_const_nhds.congr fun k => ?_⟩
    have : Fact (seq.p k).Prime := seq.prime k
    rw [chartFrames_sample_seq seq hmono]
    simp [PrimeCliqueSeq.edgeTrace, Matrix.mul_assoc]
  marked₀ a b ha hb := by
    refine ⟨vertexWord a ha * markedLetter₀ * vertexWord b hb, by simp,
      tendsto_const_nhds.congr fun k => ?_⟩
    have : Fact (seq.p k).Prime := seq.prime k
    rw [chartFrames_sample_seq seq hmono]
    simp [PrimeCliqueSeq.markedTrace, Matrix.mul_assoc]
  marked₁ a b ha hb := by
    refine ⟨vertexWord a ha * markedLetter₁ * vertexWord b hb, by simp,
      tendsto_const_nhds.congr fun k => ?_⟩
    have : Fact (seq.p k).Prime := seq.prime k
    rw [chartFrames_sample_seq seq hmono]
    simp [PrimeCliqueSeq.markedTrace, Matrix.mul_assoc]

end Matching

/-! ## Section 5: separability of the comparison words -/

section Separable

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A real algebra map from `C([-2, 2])` with symmetric values is a contraction. -/
theorem norm_apply_le_of_symOp (Z : VertexAlgebra →ₐ[ℝ] (H →L[ℝ] H))
    (hZ : ∀ f, SymOp (Z f)) (f : VertexAlgebra) : ‖Z f‖ ≤ ‖f‖ := by
  have hpos (g : VertexAlgebra) (hg : ∀ t, 0 ≤ g t) (x : H) : 0 ≤ ⟪x, Z g x⟫ := by
    let s : VertexAlgebra := ⟨fun t => Real.sqrt (g t), Real.continuous_sqrt.comp g.continuous⟩
    have hs : s * s = g := by
      ext t
      simp [s, Real.mul_self_sqrt (hg t)]
    rw [← hs, map_mul]
    change 0 ≤ ⟪x, Z s (Z s x)⟫
    rw [← hZ s x (Z s x)]
    exact real_inner_self_nonneg
  have hle (t) : |f t| ≤ ‖f‖ := by
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f t
  refine opNorm_eq_numerical_radius (hZ f) (norm_nonneg f) fun x => ?_
  have h₁ := hpos (‖f‖ • 1 - f) (fun t => by
    have := (abs_le.mp (hle t)).2
    simp
    linarith) x
  have h₂ := hpos (‖f‖ • 1 + f) (fun t => by
    have := (abs_le.mp (hle t)).1
    simp
    linarith) x
  simp [inner_sub_right, inner_add_right, real_inner_smul_right] at h₁ h₂
  rw [real_inner_self_eq_norm_sq]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable {A : Type*} [NormedRing A]

/-- Products of `n` elements of `G`. -/
def monomials (G : Set A) : ℕ → Set A
  | 0 => {1}
  | n + 1 => Set.image2 (· * ·) G (monomials G n)

theorem mul_mem_monomials {G : Set A} {n m : ℕ} {a b : A} (ha : a ∈ monomials G n)
    (hb : b ∈ monomials G m) : a * b ∈ monomials G (n + m) := by
  induction n generalizing a with
  | zero =>
    obtain rfl : a = 1 := ha
    simpa using hb
  | succ n ih =>
    obtain ⟨g, hg, s, hs, rfl⟩ := ha
    rw [Nat.succ_add, mul_assoc]
    exact ⟨g, hg, s * b, ih hs, rfl⟩

theorem isSeparable_monomials {G : Set A} (hG : IsSeparable G) (n : ℕ) :
    IsSeparable (monomials G n) := by
  induction n with
  | zero => exact (Set.finite_singleton _).isSeparable
  | succ n ih =>
    change IsSeparable (Set.image2 (· * ·) G (monomials G n))
    rw [← Set.image_prod]
    exact (hG.prod ih).image continuous_mul

variable [NormedAlgebra ℝ A]

theorem mul_mem_span_monomials {G : Set A} {a b : A}
    (ha : a ∈ Submodule.span ℝ (⋃ n, monomials G n))
    (hb : b ∈ Submodule.span ℝ (⋃ n, monomials G n)) :
    a * b ∈ Submodule.span ℝ (⋃ n, monomials G n) := by
  have h := Submodule.mul_mem_mul ha hb
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨i, hx⟩ := Set.mem_iUnion.mp hx
  obtain ⟨j, hy⟩ := Set.mem_iUnion.mp hy
  exact Set.mem_iUnion.mpr ⟨i + j, mul_mem_monomials hx hy⟩

/-- Every value of a free-algebra map lies in the span of the products of its letters. -/
theorem lift_mem_span_monomials {α : Type*} (f : α → A) (w : FreeAlgebra ℝ α) :
    FreeAlgebra.lift ℝ f w ∈ Submodule.span ℝ (⋃ n, monomials (Set.range f) n) := by
  induction w using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_iUnion.mpr ⟨0, rfl⟩))
  | grade1 x =>
    refine Submodule.subset_span (Set.mem_iUnion.mpr ⟨1, ?_⟩)
    exact ⟨f x, ⟨x, rfl⟩, 1, rfl, by simp⟩
  | mul a b ha hb =>
    rw [map_mul]
    exact mul_mem_span_monomials ha hb
  | add a b ha hb =>
    rw [map_add]
    exact add_mem ha hb

/-- The range of a free-algebra map with a separable set of letter values is separable. -/
theorem isSeparable_range_lift {α : Type*} (f : α → A) (hf : IsSeparable (Set.range f)) :
    IsSeparable (Set.range (FreeAlgebra.lift ℝ f)) := by
  refine (IsSeparable.span (R := ℝ)
    (IsSeparable.iUnion fun n => isSeparable_monomials hf n)).mono ?_
  rintro _ ⟨w, rfl⟩
  exact lift_mem_span_monomials f w

/-- The range of `compWord` is separable when the vertex operators are symmetric. -/
theorem separableSpace_range_compWord (Z : VertexAlgebra →ₐ[ℝ] (H →L[ℝ] H))
    (hZ : ∀ f, SymOp (Z f)) (X B₀ B : H →L[ℝ] H) :
    SeparableSpace (LinearMap.range (compWord Z X B₀ B).toLinearMap) := by
  have hZc : Continuous (fun f : VertexAlgebra => Z f) :=
    (LinearMap.mkContinuous Z.toLinearMap 1 fun f => by
      rw [one_mul]
      exact norm_apply_le_of_symOp Z hZ f).continuous
  have hG : IsSeparable (Set.range (compLetter Z X B₀ B)) := by
    have hsub : Set.range (compLetter Z X B₀ B) ⊆
        Set.range (fun f : VertexAlgebra => Z f) ∪ {X, B₀, B} := by
      rintro _ ⟨a | i, rfl⟩
      · exact Or.inl ⟨_, rfl⟩
      · right
        fin_cases i <;> simp [compLetter]
    refine ((isSeparable_range hZc).union ?_).mono hsub
    exact ((Set.finite_singleton B).insert B₀ |>.insert X).isSeparable
  have h := isSeparable_range_lift (compLetter Z X B₀ B) hG
  have hr : ((LinearMap.range (compWord Z X B₀ B).toLinearMap : Submodule ℝ (H →L[ℝ] H)) :
      Set (H →L[ℝ] H)) = Set.range (FreeAlgebra.lift ℝ (compLetter Z X B₀ B)) := by
    ext T
    simp [compWord]
  rw [← hr] at h
  exact h.separableSpace

end Separable

/-! ## Section 6: reduction of `MomentBounds` to chart moment bounds -/

section Moments

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The finite-field inputs of `thm:faces` for the concrete chart frames: the frame bound
`τ(F²) = O(log p)` of `lem:frame`, and the logarithmic-order trace moment bounds of every
chart word against its norm in the comparison space (`lem:chart`, `thm:open`,
`lem:marginal`). -/
structure ChartMomentBounds (seq : PrimeCliqueSeq) (L : ChartWord →ₐ[ℝ] (H →L[ℝ] H))
    (β₀ β₁ : ℝ) : Prop where
  frame : ∃ C_F : ℝ, ∀ᶠ k in atTop,
    (have : Fact (seq.p k).Prime := seq.prime k
     normTrace (Spectral.cliqueFrame (seq.S k) ^ 2)) ≤ C_F * Real.log (seq.p k)
  trace : ∀ x : ChartWord, ∃ C_B : ℝ, ∀ K : ℝ, 0 < K → ∀ᶠ k in atTop,
    (have : Fact (seq.p k).Prime := seq.prime k
     normTrace (((chartWordMat (ZMod (seq.p k)) β₀ β₁ x)ᵀ *
       chartWordMat (ZMod (seq.p k)) β₀ β₁ x) ^ (2 * Frame.momentOrder K (seq.p k)))) ≤
      ‖L x‖ ^ (4 * Frame.momentOrder K (seq.p k)) +
        C_B ^ (2 * Frame.momentOrder K (seq.p k)) / Real.sqrt (seq.p k)

variable (seq : PrimeCliqueSeq)

theorem chartFrames_W_props (β₀ β₁ : ℝ) {p k : ℕ} (hk : chartIndex seq p = k) :
    ((chartFrames seq β₀ β₁).W p).PosSemidef ∧ Frame.τ ((chartFrames seq β₀ β₁).W p) = 1 ∧
      Frame.τ ((chartFrames seq β₀ β₁).W p ^ 2) =
        (have : Fact (seq.p k).Prime := seq.prime k
         normTrace (Spectral.cliqueFrame (seq.S k) ^ 2)) := by
  subst hk
  exact ⟨posSemidef_chartFrameAt seq _, tau_chartFrameAt seq _, tau_chartFrameAt_sq seq _⟩

theorem chartFrames_Y_gram (β₀ β₁ : ℝ) {p k : ℕ} (hk : chartIndex seq p = k) (x : ChartWord)
    (m : ℕ) :
    Frame.τ ((((chartFrames seq β₀ β₁).Y p x)ᵀ * (chartFrames seq β₀ β₁).Y p x) ^ m) =
      (have : Fact (seq.p k).Prime := seq.prime k
       normTrace (((chartWordMat (ZMod (seq.p k)) β₀ β₁ x)ᵀ *
         chartWordMat (ZMod (seq.p k)) β₀ β₁ x) ^ m)) := by
  subst hk
  exact tau_chartWordAt_gram seq β₀ β₁ _ x m

/-- The concrete chart frames satisfy `MatrixFrames.MomentBounds` along the primes of `seq`
as soon as the chart moment bounds hold. Normalization, positivity of the frame, the trace
normalization `τ(F) = 1` and the positive-map conditions are unconditional. -/
theorem chartFrames_momentBounds (hmono : StrictMono seq.p) {L : ChartWord →ₐ[ℝ] (H →L[ℝ] H)}
    {β₀ β₁ : ℝ} (h : ChartMomentBounds seq L β₀ β₁) :
    (chartFrames seq β₀ β₁).MomentBounds (Filter.map seq.p atTop) 1 L.toLinearMap where
  unit := map_one L
  eval_unit := Eventually.of_forall fun p => (chartWordAt seq β₀ β₁ (chartIndex seq p)).map_one
  frame := by
    obtain ⟨C, hC⟩ := h.frame
    refine ⟨C, Filter.eventually_map.mpr ?_⟩
    filter_upwards [hC] with k hk
    obtain ⟨h1, h2, h3⟩ := chartFrames_W_props seq β₀ β₁ (chartIndex_p seq hmono k)
    exact ⟨h1, h2, h3.trans_le hk⟩
  positive_map _ := Eventually.of_forall fun _ =>
    ⟨rfl, rfl, fun _ hA => hA, fun A _ => by
      change (A ^ 2 - A ^ 2).PosSemidef
      rw [sub_self]
      exact Matrix.PosSemidef.zero⟩
  trace x := by
    obtain ⟨C, hC⟩ := h.trace x
    refine ⟨C, fun K hK => Filter.eventually_map.mpr ?_⟩
    filter_upwards [hC K hK] with k hk
    change Frame.τ ((((chartFrames seq β₀ β₁).Y (seq.p k) x)ᵀ *
      (chartFrames seq β₀ β₁).Y (seq.p k) x) ^ (2 * Frame.momentOrder K (seq.p k))) ≤ _
    rw [chartFrames_Y_gram seq β₀ β₁ (chartIndex_p seq hmono k)]
    exact hk

end Moments

/-! ## Section 7: uniform letter norms and the chart replacement of `B₀` -/

section LetterNorms

variable {p : ℕ} [Fact p.Prime]

/-- Hasse: `‖V‖ ≤ 2` on the chart of every prime field `ZMod p` with `p ≡ 1 (mod 4)`. -/
theorem matOpNormLe_opV_chart (hp4 : p % 4 = 1) : Quartet.matOpNormLe (Quartet.opV (ZMod p)) 2 :=
  Quartet.matOpNormLe_opV (Arithmetic.legendre_hasse_bound hp4)

/-- A vertex letter `a(V)` has norm at most any bound for `|a|` on `[-2, 2]`, by Hasse. -/
theorem matOpNormLe_diagF_chart (hp4 : p % 4 = 1) {a : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ t ∈ Set.Icc (-2 : ℝ) 2, |a t| ≤ M) : Quartet.matOpNormLe (diagF (ZMod p) a) M :=
  Quartet.matOpNormLe_diagonal hM fun x =>
    ha _ (abs_le.mp (Arithmetic.legendre_hasse_bound hp4 x))

/-- The edge letter `X` has norm at most `1`. -/
theorem matOpNormLe_localX_chart (hp4 : p % 4 = 1) :
    Quartet.matOpNormLe (Spectral.localX (ZMod p)) 1 :=
  Quartet.matOpNormLe_localX (by simpa [ZMod.card] using hp4)

/-- A marked letter `B_β = (1 - β) B₀ + β B₁` has norm at most `3 |1 - β| + (3/2) |β|`, using
the unconditional Mellin bound for `B₁`. -/
theorem matOpNormLe_opBb_chart (hp4 : p % 4 = 1) (β : ℝ) :
    Quartet.matOpNormLe (Quartet.opBb (ZMod p) β) (|1 - β| * 3 + |β| * (3 / 2)) :=
  Quartet.matOpNormLe_add
    (Quartet.matOpNormLe_smul (Quartet.matOpNormLe_opB0 (by simpa [ZMod.card] using hp4)) _)
    (Quartet.matOpNormLe_smul
      (QuartetUnconditionalMellin.matOpNormLe_opB1_unconditional p hp4) _)

/-- Every non-vertex chart letter has a norm bound independent of `p`. -/
theorem matOpNormLe_chartLetterMat_inr (hp4 : p % 4 = 1) (β₀ β₁ : ℝ) (i : Fin 3) :
    Quartet.matOpNormLe (chartLetterMat (ZMod p) β₀ β₁ (Sum.inr i))
      (max 1 (max (|1 - β₀| * 3 + |β₀| * (3 / 2)) (|1 - β₁| * 3 + |β₁| * (3 / 2)))) := by
  have hmono {A : ChartMat (ZMod p)} {c c' : ℝ} (h : Quartet.matOpNormLe A c) (hc : c ≤ c') :
      Quartet.matOpNormLe A c' := by
    refine ⟨h.1.trans hc, fun v => (h.2 v).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.1 hc 2)
      (Quartet.dotProduct_self_nonneg v)
  fin_cases i
  · exact hmono (matOpNormLe_localX_chart hp4) (le_max_left _ _)
  · exact hmono (matOpNormLe_opBb_chart hp4 β₀)
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact hmono (matOpNormLe_opBb_chart hp4 β₁)
      ((le_max_right _ _).trans (le_max_right _ _))

end LetterNorms

section ChartReplacement

variable (seq : PrimeCliqueSeq)

/-- `lem:chart`, first step: in the concrete frames with `β₀ = 0`, replacing the marked letter
`B₀` by `X² - 1/4` changes the sample of `a(V) B₀ b(V)` by at most
`‖b(V) F a(V)‖ · 9 / (4 p)`. -/
theorem abs_chartFrames_marked_sub_centered_le (hmono : StrictMono seq.p) (β₁ : ℝ) (k : ℕ)
    (a b : ℝ → ℝ) (ha : ContinuousOn a (Set.Icc (-2 : ℝ) 2))
    (hb : ContinuousOn b (Set.Icc (-2 : ℝ) 2)) :
    |(chartFrames seq 0 β₁).sample (seq.p k) (vertexWord a ha * markedLetter₀ * vertexWord b hb) -
        (chartFrames seq 0 β₁).sample (seq.p k)
          (vertexWord a ha * (edgeLetter ^ 2 - (1 / 4 : ℝ) • 1) * vertexWord b hb)| ≤
      (have : Fact (seq.p k).Prime := seq.prime k
       ‖diagF (ZMod (seq.p k)) b * Spectral.cliqueFrame (seq.S k) *
         diagF (ZMod (seq.p k)) a‖) * (9 / (4 * (seq.p k : ℝ))) := by
  have : Fact (seq.p k).Prime := seq.prime k
  have h := seq.abs_markedTrace_zero_sub_centeredSqTrace_le k a b
  rw [chartFrames_sample_seq seq hmono, chartFrames_sample_seq seq hmono]
  simpa [PrimeCliqueSeq.markedTrace, PrimeCliqueSeq.centeredSqTrace, Matrix.mul_assoc] using h

end ChartReplacement

/-! ## Section 8: Rows 11 and 9 from the chart moment bounds -/

section Rows9And11

open Realization

/-- Row 11 input: along every strictly increasing prime clique sequence of ratio `0.63299` with
weakly convergent five-face laws, the concrete chart frames satisfy the chart moment bounds
against the semicircle comparison space for some interpolation parameters. -/
def Row11ChartMomentHypothesis : Prop :=
  ∀ (seq : PrimeCliqueSeq) (ν : ProbabilityMeasure (Fin 5 → ℝ)), StrictMono seq.p →
    Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop
      (𝓝 (63299 / 100000)) →
    Tendsto seq.fiveFaceProb atTop (𝓝 ν) →
    ∃ β₀ β₁ : ℝ, ChartMomentBounds seq
      (compWord (Z semicircle) (Xlift semicircle) (B₀lift semicircle) semiweightB) β₀ β₁

/-- Row 9 input on the cubic comparison space; see `Row11ChartMomentHypothesis`. -/
def Row9ChartMomentHypothesis : Prop :=
  ∀ (seq : PrimeCliqueSeq) (ν : ProbabilityMeasure (Fin 5 → ℝ)), StrictMono seq.p →
    Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop
      (𝓝 (65785 / 100000)) →
    Tendsto seq.fiveFaceProb atTop (𝓝 ν) →
    ∃ β₀ β₁ : ℝ, ChartMomentBounds seq
      (compWord (Z cubicLaw) (Xlift cubicLaw) (B₀lift cubicLaw) weightedB) β₀ β₁

/-- Row 11 (`0.63299`) from the chart moment bounds alone. Clique extraction, weak limits,
the exact clique-frame matching, separability, positivity and normalization of the frame and
the semicircle contradiction are all proved. -/
theorem paleyCliqueConst_lt_63299_of_chart_moment_bounds (h : Row11ChartMomentHypothesis) :
    paleyCliqueConst < ((63299 / 100000 : ℝ) : EReal) := by
  by_contra! hle
  obtain ⟨seq, ν, hmono, _, hratio, hν, _⟩ :=
    Higher.SignedChainBridge.exists_weakLimit_primeCliqueSeq_of_le_paleyCliqueConst
      (by norm_num) hle
  obtain ⟨β₀, β₁, hb⟩ := h seq ν hmono hratio hν
  have := separableSpace_range_compWord (Z semicircle) (Z_symm semicircle)
    (Xlift semicircle) (B₀lift semicircle) semiweightB
  have hp : Tendsto seq.p atTop (Filter.map seq.p atTop) := tendsto_map
  exact row11_contradiction_of_weak_limit seq hν hratio (chartFrames_momentBounds seq hmono hb)
    hmono.tendsto_atTop hp (chartFrames_cliqueFrameMatching seq hmono _ _ _ _ β₀ β₁)

/-- Row 9 (`0.65785`) from the chart moment bounds alone on the cubic comparison space. -/
theorem paleyCliqueConst_lt_65785_of_chart_moment_bounds (h : Row9ChartMomentHypothesis) :
    paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) := by
  by_contra! hle
  obtain ⟨seq, ν, hmono, _, hratio, hν, _⟩ :=
    Higher.SignedChainBridge.exists_weakLimit_primeCliqueSeq_of_le_paleyCliqueConst
      (by norm_num) hle
  obtain ⟨β₀, β₁, hb⟩ := h seq ν hmono hratio hν
  have := separableSpace_range_compWord (Z cubicLaw) (Z_symm cubicLaw)
    (Xlift cubicLaw) (B₀lift cubicLaw) weightedB
  have hp : Tendsto seq.p atTop (Filter.map seq.p atTop) := tendsto_map
  exact row9_contradiction_of_weak_limit seq hν hratio (chartFrames_momentBounds seq hmono hb)
    hmono.tendsto_atTop hp (chartFrames_cliqueFrameMatching seq hmono _ _ _ _ β₀ β₁)

end Rows9And11

/-! ## Section 9: a concrete chart realization for Row 7 -/

section Row7

open CliqueBocaFrameBridge CliqueDilationBridge

/-- The quadratic-form bound of `matOpNormLe` bounds the Euclidean operator norm. -/
theorem norm_toEuclideanCLM_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    (h : Quartet.matOpNormLe M c) : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ h.1 fun x => ?_
  have hx := h.2 (WithLp.ofLp x)
  have e1 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M x‖ ^ 2 =
      dotProduct (M *ᵥ WithLp.ofLp x) (M *ᵥ WithLp.ofLp x) := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
      Matrix.ofLp_toEuclideanCLM, star_trivial]
  have e2 : ‖x‖ ^ 2 = dotProduct (WithLp.ofLp x) (WithLp.ofLp x) := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M x‖ ^ 2 ≤ (c * ‖x‖) ^ 2 := by
    rw [e1, mul_pow, e2]
    exact hx
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg h.1 (norm_nonneg _))
    two_ne_zero).mp hsq

variable (p : ℕ) [Fact p.Prime]

/-- Chart matrices as operators on `LocalH p`. -/
def chartCLM (A : ChartMat (ZMod p)) : LocalH p →L[ℝ] LocalH p :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (reindexLocal p A)

theorem reindexLocal_eq (A : ChartMat (ZMod p)) :
    reindexLocal p A = Matrix.reindexAlgEquiv ℝ ℝ (localEquiv p) A := rfl

theorem coords_chartCLM (A : ChartMat (ZMod p)) :
    coords (Spectral.localSet (ZMod p)).card (chartCLM p A) = reindexLocal p A :=
  StarAlgEquiv.symm_apply_apply _ _

variable {p}

theorem isSelfAdjoint_chartCLM {A : ChartMat (ZMod p)} (hA : A.IsSymm) :
    IsSelfAdjoint (chartCLM p A) := by
  have hH : (reindexLocal p A).IsHermitian := by
    have h : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
    exact h.submatrix _
  unfold chartCLM
  rw [IsSelfAdjoint, ← map_star, Matrix.star_eq_conjTranspose, hH.eq]

theorem norm_chartCLM_le {A : ChartMat (ZMod p)} {c : ℝ} (hA : Quartet.matOpNormLe A c) :
    ‖chartCLM p A‖ ≤ c :=
  norm_toEuclideanCLM_le (Quartet.matOpNormLe_submatrix hA _ (localEquiv p).symm.injective)

variable (p)

/-- The first Row 7 letter `a ↦ P (B_b + λ X) P`, the sign compression with no vertex term. -/
def row7AMat : ChartMat (ZMod p) :=
  Quartet.signOp (608788268242 / 1000000000000) (18185 / 1000000000000) 0 0 p

/-- The second Row 7 letter `b ↦ P (η' X + (γ'/2) I) P`, so that the Boca bilinear form with
`B = V` restores `γ V + η (X V + V X)` inside the sign compression. -/
def row7BMat : ChartMat (ZMod p) :=
  Quartet.signProj (ZMod p) *
    ((92075206593 / 1000000000000 : ℝ) • Spectral.localX (ZMod p) +
      ((13878429826 / 1000000000000 : ℝ) / 2) • 1) * Quartet.signProj (ZMod p)

variable {p}

theorem row7AMat_isSymm (hp4 : p % 4 = 1) : (row7AMat p).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (Quartet.signOp_isHermitian hp4)

theorem row7BMat_isSymm (hp4 : p % 4 = 1) : (row7BMat p).IsSymm := by
  have hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp4
  have hP := (Quartet.signProj_isSymm (K := ZMod p)).eq
  have hX := (Spectral.localX_isSymm hq).eq
  unfold row7BMat Matrix.IsSymm
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hP, Matrix.transpose_add,
    Matrix.transpose_smul, Matrix.transpose_smul, hX, Matrix.transpose_one, Matrix.mul_assoc]

theorem matOpNormLe_row7BMat (hp4 : p % 4 = 1) :
    Quartet.matOpNormLe (row7BMat p)
      (92075206593 / 1000000000000 + 13878429826 / 1000000000000 / 2) := by
  have hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp4
  have hP : Quartet.matOpNormLe (Quartet.signProj (ZMod p)) 1 :=
    QuartetFreeMoments.matOpNormLe_of_isSymm_idempotent Quartet.signProj_isSymm
      (Quartet.signProj_mul_self hq)
  have hY := Quartet.matOpNormLe_add
    (Quartet.matOpNormLe_smul (matOpNormLe_localX_chart hp4) (92075206593 / 1000000000000))
    (Quartet.matOpNormLe_smul (Quartet.matOpNormLe_one (α := Spectral.localSet (ZMod p)))
      ((13878429826 / 1000000000000 : ℝ) / 2))
  have h := Quartet.matOpNormLe_mul (Quartet.matOpNormLe_mul hP hY) hP
  have hc : (1 * (|(92075206593 / 1000000000000 : ℝ)| * 1 +
      |(13878429826 / 1000000000000 : ℝ) / 2| * 1) * 1 : ℝ) =
      92075206593 / 1000000000000 + 13878429826 / 1000000000000 / 2 := by
    rw [abs_of_pos (by norm_num), abs_of_pos (by norm_num)]
    ring
  rw [hc] at h
  exact h

/-- The matrix identity behind `hsign`: with `B = V`, the Boca bilinear form of the two Row 7
letters is exactly `row7SignOp`. It uses only that the sign projection commutes with `V`. -/
theorem row7_bilinear_matrix_eq (hp4 : p % 4 = 1) :
    row7AMat p + ((1 / Tree.Degree8.scale) • Quartet.opV (ZMod p)) * row7BMat p +
        row7BMat p * ((1 / Tree.Degree8.scale) • Quartet.opV (ZMod p)) =
      row7SignOp p := by
  have hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp4
  set P := Quartet.signProj (ZMod p)
  set V := Quartet.opV (ZMod p)
  set X := Spectral.localX (ZMod p)
  set Y : ChartMat (ZMod p) :=
    (92075206593 / 1000000000000 : ℝ) • X + ((13878429826 / 1000000000000 : ℝ) / 2) • 1
  have hVP : V * P = P * V := (Quartet.commute_signProj_opV hq).symm
  have h1 : V * (P * Y * P) = P * (V * Y) * P := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hVP, Matrix.mul_assoc P V Y]
  have h2 : P * Y * P * V = P * (Y * V) * P := by
    rw [Matrix.mul_assoc (P * Y) P V, ← hVP, ← Matrix.mul_assoc, Matrix.mul_assoc P Y V]
  have hB : row7BMat p = P * Y * P := rfl
  unfold row7AMat row7SignOp Quartet.signOp
  rw [hB, smul_mul_assoc, mul_smul_comm, h1, h2]
  simp only [Quartet.forcingY, Y, Tree.Degree8.scale, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  module

/-- The Row 7 alphabet algebra: the free real `*`-algebra on two self-adjoint letters. -/
abbrev Row7Alg : Type := FreeAlgebra ℝ Bool

/-- The letter `a`. -/
def row7a : Row7Alg := FreeAlgebra.ι ℝ true

/-- The letter `b`. -/
def row7b : Row7Alg := FreeAlgebra.ι ℝ false

theorem row7a_isSelfAdjoint : IsSelfAdjoint row7a := FreeAlgebra.star_ι true

theorem row7b_isSelfAdjoint : IsSelfAdjoint row7b := FreeAlgebra.star_ι false

/-- A free-algebra map sending the letters to self-adjoint elements is a `*`-map. -/
def row7StarLift {E : Type*} [Ring E] [StarRing E] [Algebra ℝ E] [StarModule ℝ E]
    (f : Bool → E) (hf : ∀ i, IsSelfAdjoint (f i)) : Row7Alg →⋆ₐ[ℝ] E where
  toAlgHom := FreeAlgebra.lift ℝ f
  map_star' w := by
    change FreeAlgebra.lift ℝ f (star w) = star (FreeAlgebra.lift ℝ f w)
    induction w using FreeAlgebra.induction with
    | grade0 r =>
      rw [FreeAlgebra.star_algebraMap, AlgHom.commutes, ← algebraMap_star_comm, star_trivial]
    | grade1 x =>
      rw [FreeAlgebra.star_ι, FreeAlgebra.lift_ι_apply]
      exact (hf x).star_eq.symm
    | mul a b ha hb => rw [star_mul, map_mul, map_mul, ha, hb, star_mul]
    | add a b ha hb => rw [star_add, map_add, map_add, ha, hb, star_add]

theorem row7StarLift_ι {E : Type*} [Ring E] [StarRing E] [Algebra ℝ E] [StarModule ℝ E]
    (f : Bool → E) (hf : ∀ i, IsSelfAdjoint (f i)) (i : Bool) :
    row7StarLift f hf (FreeAlgebra.ι ℝ i) = f i :=
  FreeAlgebra.lift_ι_apply f i

/-- The Row 7 letters as chart operators. -/
def row7Letter (p : ℕ) [Fact p.Prime] : Bool → (LocalH p →L[ℝ] LocalH p)
  | true => chartCLM p (row7AMat p)
  | false => chartCLM p (row7BMat p)

/-- The concrete chart representation `π_p` of the Row 7 alphabet. -/
def row7ChartRep (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    Row7Alg →⋆ₐ[ℝ] (LocalH p →L[ℝ] LocalH p) :=
  row7StarLift (row7Letter p) fun i => by
    cases i
    · exact isSelfAdjoint_chartCLM (row7BMat_isSymm hp4)
    · exact isSelfAdjoint_chartCLM (row7AMat_isSymm hp4)

/-- The chart vertex potential `V` as an operator on `LocalH p`. -/
def row7Vertex (p : ℕ) [Fact p.Prime] : LocalH p →L[ℝ] LocalH p :=
  chartCLM p (Quartet.opV (ZMod p))

theorem row7Vertex_isSelfAdjoint (p : ℕ) [Fact p.Prime] : IsSelfAdjoint (row7Vertex p) :=
  isSelfAdjoint_chartCLM (Matrix.diagonal_transpose _)

/-- Hasse: `‖V‖ ≤ 2` as an operator on `LocalH p`. -/
theorem norm_row7Vertex_le (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) : ‖row7Vertex p‖ ≤ 2 :=
  norm_chartCLM_le (matOpNormLe_opV_chart hp4)

theorem row7ChartRep_a (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    row7ChartRep p hp4 row7a = chartCLM p (row7AMat p) :=
  row7StarLift_ι (row7Letter p) _ true

theorem row7ChartRep_b (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    row7ChartRep p hp4 row7b = chartCLM p (row7BMat p) :=
  row7StarLift_ι (row7Letter p) _ false

/-- The norm of `π_p(b)` is bounded independently of `p`. -/
theorem norm_row7ChartRep_b_le (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    ‖row7ChartRep p hp4 row7b‖ ≤ 92075206593 / 1000000000000 + 13878429826 / 1000000000000 / 2 := by
  rw [row7ChartRep_b]
  exact norm_chartCLM_le (matOpNormLe_row7BMat hp4)

/-- `hsign` of `CliqueBocaFrameBridge`: the concrete realization reproduces `row7SignOp`. -/
theorem row7_hsign (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    coords (Spectral.localSet (ZMod p)).card
        (bilinearOp (row7ChartRep p hp4) (row7Vertex p) row7a row7b) =
      reindexLocal p (row7SignOp p) := by
  rw [← row7_bilinear_matrix_eq hp4, bilinearOp, row7ChartRep_a, row7ChartRep_b, row7Vertex]
  simp only [map_add, map_mul, map_smul, coords_chartCLM, reindexLocal_eq]

/-- The uniform bound `R` on `‖π_p(b)‖`. -/
def row7BRadius : ℝ := 92075206593 / 1000000000000 + 13878429826 / 1000000000000 / 2

/-- The prime-independent spectral radius of `row7SignOp` from the Hasse and Mellin bounds. -/
def row7Radius : ℝ :=
  QuartetFreeMoments.signOpRadius (608788268242 / 1000000000000) (18185 / 1000000000000)
    ((13878429826 / 1000000000000) / (1497 / 1000)) ((92075206593 / 1000000000000) / (1497 / 1000))

/-- `hlow` with `M = row7Radius`, unconditionally. -/
theorem row7_hlow (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (i : Spectral.localSet (ZMod p)) :
    -row7Radius ≤ (row7SignOp_isHermitian hp4).eigenvalues i :=
  (abs_le.mp (QuartetUnconditionalMellin.abs_eigenvalue_signOp_le_unconditional _ _ _ _ p hp4
    i)).1

/-- The stage-`m` Boca-dilated shifted moments of the concrete Row 7 chart realization, the
dilation part of `lem:lift` (`eq:dilationmoment`) that remains an input. -/
def Row7ChartStageBounds {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [CompleteSpace D] (ρ : Row7Alg →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv_norm : ‖v‖ = 1)
    (M : ℝ) (e_seq : ℕ → ℝ) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∃ C : ℝ, 0 < C ∧
    (∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1),
      ((M + 2 * row7BRadius * (6 / ((m + 1 : ℝ) * Tree.Degree8.scale))) •
          (1 : stageBocaH m (LocalH p) ρ v hv_norm →L[ℝ] stageBocaH m (LocalH p) ρ v hv_norm) +
        stageBocaBilinearOp m (row7Vertex_isSelfAdjoint p) (norm_row7Vertex_le p hp4)
          (row7ChartRep p hp4) ρ v hv_norm row7a row7b).IsPositive) ∧
    (∀ K : ℝ, 0 < K → ∃ N : ℕ,
      ∀ (p : ℕ) [Fact p.Prime], N ≤ p → ∀ (hp4 : p % 4 = 1),
        let k := ⌈K * Real.log (Real.log p)⌉₊
        Tree.Frame.τ ((stageBocaUCP m (row7ChartRep p hp4) ρ v hv_norm).matrix
            (((M + 2 * row7BRadius * (6 / ((m + 1 : ℝ) * Tree.Degree8.scale))) •
                (1 : stageBocaH m (LocalH p) ρ v hv_norm →L[ℝ]
                  stageBocaH m (LocalH p) ρ v hv_norm) +
              stageBocaBilinearOp m (row7Vertex_isSelfAdjoint p) (norm_row7Vertex_le p hp4)
                (row7ChartRep p hp4) ρ v hv_norm row7a row7b) ^ k)) ≤
          (M + (e_seq m + 2 * row7BRadius * (6 / ((m + 1 : ℝ) * Tree.Degree8.scale)))) ^ k +
            C ^ k / Real.sqrt p)

/-- Row 7 (`0.66605`) from the dilated stage moments of the concrete chart realization, for any
lower spectral bound `M`. The sign identity `hsign`, `B = V` with `‖V‖ ≤ 2` (Hasse), the bound
on `‖π_p(b)‖` and the Mellin hypothesis are discharged. -/
theorem paleyCliqueConst_lt_66605_of_chart_boca_bounds_of_lower
    {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
    (ρ : Row7Alg →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv_norm : ‖v‖ = 1)
    {M e : ℝ} {e_seq : ℕ → ℝ} (he_lim : Tendsto e_seq atTop (𝓝 e))
    (he_lt : e < row7ForcingValue) (hMe : 0 < M + e)
    (hlow : ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (i : Spectral.localSet (ZMod p)),
      -M ≤ (row7SignOp_isHermitian hp4).eigenvalues i)
    (hstage : Row7ChartStageBounds ρ v hv_norm M e_seq) :
    paleyCliqueConst < ((66605 / 100000 : ℝ) : EReal) :=
  row7_bound_of_boca_dilated_moments_of_lt_forcing
    QuartetUnconditionalMellin.nontrivialMellinBound_unconditional ρ v hv_norm
    row7a_isSelfAdjoint row7b_isSelfAdjoint (fun p _ _ => row7Vertex p)
    (fun p _ _ => row7Vertex_isSelfAdjoint p) (fun p _ hp4 => norm_row7Vertex_le p hp4)
    (fun p _ hp4 => row7ChartRep p hp4) (R := row7BRadius)
    (fun p _ hp4 => norm_row7ChartRep_b_le p hp4) (fun p _ hp4 => row7_hsign p hp4)
    he_lim he_lt hMe hlow hstage

/-- Row 7 (`0.66605`) from the dilated stage moments of the concrete chart realization alone:
with `M = row7Radius` the lower spectral bound is also unconditional. -/
theorem paleyCliqueConst_lt_66605_of_chart_boca_bounds
    {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
    (ρ : Row7Alg →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv_norm : ‖v‖ = 1)
    {e : ℝ} {e_seq : ℕ → ℝ} (he_lim : Tendsto e_seq atTop (𝓝 e))
    (he_lt : e < row7ForcingValue) (hMe : 0 < row7Radius + e)
    (hstage : Row7ChartStageBounds ρ v hv_norm row7Radius e_seq) :
    paleyCliqueConst < ((66605 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_66605_of_chart_boca_bounds_of_lower ρ v hv_norm he_lim he_lt hMe
    row7_hlow hstage

end Row7

end Paley.FreeProb.CliqueFrameArithmeticBridge
