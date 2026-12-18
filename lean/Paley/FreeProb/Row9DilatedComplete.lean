/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Row9DilatedFaceBridge
public import Paley.FreeProb.CliqueFrameSecondMoment
import Mathlib.Tactic

/-!
# The dilated Row 9 bridge: frame bound and finite polynomial alphabets

> **Status (— superseded by `Row9BocaFreeProductRepair`):** The zero-extended
> finite-fiber Stinespring dilation `W Y Wᵀ` constructed here fails the null-word test
> `(1 + 4 (B₀ - X²)) Z` (`Row9BocaFreeProductRepair.normTrace_fibCompress_null_gram_ge`).
> Retained for its polynomial-alphabet utilities (`polyDilate`, `tendstoUniformly_polyDilate`)
> and obstruction witness; use `Row9BocaFreeProductRepair` for the unital Boca UCP free-product
> Row 9 interface.

`Row9DilatedFaceBridge` reduces Row 9 (`0.65785`) to `Row9DilatedMomentHypothesis`, which carries
two caveats: the frame bound `τ(F²) = O(log p)` of `lem:frame` is a field of the hypothesis, and
the moment bounds `eq:dilationmoment` are stated for the limiting cubic-fiber kernel `J`, while
`paper.tex` (`lem:lift`) proves them for finite alphabets `J^{(n)}` with polynomial weights and
passes to the limit in the alphabet. This module removes both caveats.

* Section 1, the frame bound. `CliqueFrameSecondMoment.chartMomentBounds_frame_of_ratio`
 (from the sealed `Paley.rich_projectivities`, `thm:rich`) discharges the frame field of
 `DilatedChartMomentBounds` (`dilatedChartMomentBounds_of_word`,
 `dilatedChartMomentBounds_iff_word`). `paleyCliqueConst_lt_65785_of_dilated_word_moments`
 is Row 9 from the dilated chart word moment bounds alone.
* Section 2, finite-fiber Stinespring dilations. For atoms `z_i` and weights `w_i(t) ≥ 0` with
 `∑ w_i = 1`, the chart `D × ι` carries the isometry `W e_x = ∑_i √(w_i(V_x)) e_{(x, i)}`, the
 vertex letter `a(Ẑ) = diag(a(z_i))` and the letters `W Y Wᵀ`. The compression `Wᵀ (·) W` is
 unital, transpose-compatible, positive and Schwarz (`fibFrameCompress_props`) and sends
 `a(Ẑ)` to `(∑_i w_i a(z_i))(V)` (`fibCompress_fibLift`).
* Section 3, the polynomial alphabets. For a `CubicStage` `s` (Bernstein approximation of the
 barycentric hat weights, `CubicFiberDilation`) the atoms are the mesh knots
 `s_i ∈ [-2, -1] ∪ [1, 2]` and the weights are the polynomials `p_i` of degree `≤ 3N + 1` in
 the allowed characters (`polyMass_eq_eval`, `polyWeight_natDegree`, `polyWeight_allowed`).
 `polyDilate s a = J^{(n)} a = ∑_i a(s_i) p_i`, and along `CubicFiber.stage n` it converges
 to `dilate a = J a` uniformly on `ℝ` (`tendstoUniformly_polyDilate`), which is the limit
 `J^{(n)} → J` of `lem:lift`. The alphabet barycenter `V' = ∑_i s_i p_i(V)` is within
 `6 · loss` of `V` (`abs_polyDilate_id_sub_le`).
* Section 4, the polynomial-dilated frames. `polyDilatedChartFrames seq m` uses the stage
 `CubicFiber.stage (m k)` at step `k`; every word is evaluated as a finite matrix word in the
 diagonal alphabet `diag(a(s_i))` and the letters `W X Wᵀ`, `W B_β Wᵀ`.
* Section 5, the matching. Along any schedule `m k → ∞` the polynomial-dilated frames satisfy
 `DilatedCliqueFrameMatching` (`polyDilatedChartFrames_matching`): the sample differences
 are integrals against the empirical face laws of uniformly small functions, by the exact
 clique-frame trace formulas.
* Section 6, Row 9. `polyDilatedChartFrames_momentBounds` assembles `MatrixFrames.MomentBounds`
 from `PolyDilatedWordMomentBounds` alone (frame bound and every positive-map condition
 proved), and `paleyCliqueConst_lt_65785_of_poly_dilated_word_moments` concludes Row 9 from
 the polynomial-word trace moment bounds along some schedule of alphabets.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.FreeProb.Row9DilatedComplete

open MeasureTheory Filter Topology TopologicalSpace Set
open Paley.FreeProb Paley.Tree Paley.FreeProb.FiveFaceCliqueBridge
open Paley.FreeProb.CliqueFrameArithmeticBridge Paley.FreeProb.Row9DilatedFaceBridge
open scoped Matrix

/-! ## Section 1: the frame bound of `lem:frame` in the dilated Row 9 interface -/

section FrameDischarge

variable (seq : PrimeCliqueSeq) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The word part of `DilatedChartMomentBounds`: the moment bounds `eq:dilationmoment` for the
dilated chart words. The frame part is a theorem along every sequence of positive ratio. -/
structure DilatedChartWordMomentBounds (L : ChartWord →ₐ[ℝ] (H →L[ℝ] H)) (β₀ β₁ : ℝ) :
    Prop where
  trace : ∀ x : ChartWord, ∃ C_B : ℝ, ∀ K : ℝ, 0 < K → ∀ᶠ k in atTop,
    (have : Fact (seq.p k).Prime := seq.prime k
     normTrace (compress (ZMod (seq.p k)) (((dilWordMat (ZMod (seq.p k)) β₀ β₁ x)ᵀ *
       dilWordMat (ZMod (seq.p k)) β₀ β₁ x) ^ (2 * Frame.momentOrder K (seq.p k))))) ≤
      ‖L x‖ ^ (4 * Frame.momentOrder K (seq.p k)) +
        C_B ^ (2 * Frame.momentOrder K (seq.p k)) / Real.sqrt (seq.p k)

/-- The word moment bounds give the full `DilatedChartMomentBounds` along every sequence of
positive limiting ratio: `lem:frame` is unconditional by `thm:rich`. -/
theorem dilatedChartMomentBounds_of_word {c : ℝ} (hc : 0 < c)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c))
    {L : ChartWord →ₐ[ℝ] (H →L[ℝ] H)} {β₀ β₁ : ℝ}
    (h : DilatedChartWordMomentBounds seq L β₀ β₁) : DilatedChartMomentBounds seq L β₀ β₁ :=
  ⟨CliqueFrameSecondMoment.chartMomentBounds_frame_of_ratio seq hc hratio, h.trace⟩

theorem dilatedChartMomentBounds_iff_word {c : ℝ} (hc : 0 < c)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c))
    {L : ChartWord →ₐ[ℝ] (H →L[ℝ] H)} {β₀ β₁ : ℝ} :
    DilatedChartMomentBounds seq L β₀ β₁ ↔ DilatedChartWordMomentBounds seq L β₀ β₁ :=
  ⟨fun h => ⟨h.trace⟩, dilatedChartMomentBounds_of_word seq hc hratio⟩

open Realization in
/-- Row 9 input through the dilation without the frame field. -/
def Row9DilatedWordMomentHypothesis : Prop :=
  ∀ (seq : PrimeCliqueSeq) (ν : ProbabilityMeasure (Fin 5 → ℝ)), StrictMono seq.p →
    Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop
      (𝓝 (65785 / 100000)) →
    Tendsto seq.fiveFaceProb atTop (𝓝 ν) →
    ∃ β₀ β₁ : ℝ, DilatedChartWordMomentBounds seq
      (compWord (Z cubicLaw) (Xlift cubicLaw) (B₀lift cubicLaw) weightedB) β₀ β₁

theorem row9DilatedMomentHypothesis_of_word (h : Row9DilatedWordMomentHypothesis) :
    Row9DilatedMomentHypothesis := fun seq ν hmono hratio hν => by
  obtain ⟨β₀, β₁, hb⟩ := h seq ν hmono hratio hν
  exact ⟨β₀, β₁, dilatedChartMomentBounds_of_word seq (by norm_num) hratio hb⟩

/-- Row 9 (`0.65785`) through the dilation of `lem:lift` from the dilated chart word moment
bounds alone: the frame bound `τ(F²) = O(log p)` is no longer a hypothesis. -/
theorem paleyCliqueConst_lt_65785_of_dilated_word_moments
    (h : Row9DilatedWordMomentHypothesis) :
    paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_65785_of_dilated_frame (row9DilatedMomentHypothesis_of_word h)

end FrameDischarge

/-! ## Section 2: Stinespring dilations through a finite fiber alphabet -/

section FiberDilation

variable (K : Type*) [Field K] [Fintype K] [DecidableEq K]
variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The fibered chart: every chart point carries a copy of the alphabet `ι`. -/
abbrev FibChart : Type _ := Spectral.localSet K × ι

/-- Real matrices on the fibered chart. -/
abbrev FibMat : Type _ := Matrix (FibChart K ι) (FibChart K ι) ℝ

variable {ι}

/-- The isometry `W e_x = ∑_i √(w_i(V_x)) e_{(x, i)}`. -/
def fibW (w : ι → ℝ → ℝ) : Matrix (FibChart K ι) (Spectral.localSet K) ℝ :=
  fun y x => if y.1 = x then Real.sqrt (w y.2 (Quartet.vertexV K x)) else 0

/-- The alphabet letter `a(Ẑ) = diag(a(z_i))`, which does not depend on the chart point. -/
def fibLift (z : ι → ℝ) (a : ℝ → ℝ) : FibMat K ι :=
  Matrix.diagonal fun y => a (z y.2)

variable {K}

/-- The finite kernel `(J^{w} a)(t) = ∑_i w_i(t) a(z_i)`. -/
def fibAvg (w : ι → ℝ → ℝ) (z : ι → ℝ) (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i, w i t * a (z i)

variable (K)
variable (w : ι → ℝ → ℝ) (z : ι → ℝ)

theorem fibW_conj_diagonal (hw : ∀ i t, 0 ≤ w i t) (d : FibChart K ι → ℝ) :
    (fibW K w)ᵀ * Matrix.diagonal d * fibW K w =
      Matrix.diagonal fun x => ∑ i, w i (Quartet.vertexV K x) * d (x, i) := by
  ext x x'
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.diagonal_apply, fibW,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (by simp)]
  by_cases h : x = x'
  · subst h
    simp only [ite_true]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_right_comm, Real.mul_self_sqrt (hw _ _)]
  · simp [h]

omit [DecidableEq ι] in
theorem fibW_transpose_mul_self (hw : ∀ i t, 0 ≤ w i t) (hw1 : ∀ t, ∑ i, w i t = 1) :
    (fibW K w)ᵀ * fibW K w = 1 := by
  classical
  have h := fibW_conj_diagonal K w hw fun _ => 1
  simp only [Matrix.diagonal_one, Matrix.mul_one, mul_one, hw1] at h
  exact h

/-- `Wᵀ a(Ẑ) W = (J^{w} a)(V)`. -/
theorem fibW_conj_fibLift (hw : ∀ i t, 0 ≤ w i t) (a : ℝ → ℝ) :
    (fibW K w)ᵀ * fibLift K z a * fibW K w = diagF K (fibAvg w z a) :=
  fibW_conj_diagonal K w hw _

/-- The compression `Φ(A) = Wᵀ A W`. -/
def fibCompress : FibMat K ι →ₗ[ℝ] ChartMat K where
  toFun A := (fibW K w)ᵀ * A * fibW K w
  map_add' A B := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' r A := by simp [Matrix.mul_smul, Matrix.smul_mul]

omit [DecidableEq ι] in
theorem fibCompress_apply (A : FibMat K ι) :
    fibCompress K w A = (fibW K w)ᵀ * A * fibW K w := rfl

variable (hw : ∀ i t, 0 ≤ w i t) (hw1 : ∀ t, ∑ i, w i t = 1)

include hw hw1 in
theorem fibCompress_one : fibCompress K w 1 = 1 := by
  rw [fibCompress_apply, Matrix.mul_one, fibW_transpose_mul_self K w hw hw1]

omit [DecidableEq ι] in
theorem fibCompress_transpose (A : FibMat K ι) :
    fibCompress K w Aᵀ = (fibCompress K w A)ᵀ := by
  simp [fibCompress_apply, Matrix.transpose_mul, Matrix.mul_assoc]

omit [DecidableEq ι] in
theorem fibCompress_posSemidef {A : FibMat K ι} (hA : A.PosSemidef) :
    (fibCompress K w A).PosSemidef := by
  have h := hA.conjTranspose_mul_mul_same (fibW K w)
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h

include hw hw1 in
/-- The Schwarz inequality `Φ(A²) ≥ Φ(A)²` for the compression. -/
theorem fibCompress_schwarz {A : FibMat K ι} (hA : A.IsHermitian) :
    (fibCompress K w (A ^ 2) - fibCompress K w A ^ 2).PosSemidef := by
  set W := fibW K w
  set P : FibMat K ι := 1 - W * Wᵀ with hPdef
  have hWW : Wᵀ * W = 1 := fibW_transpose_mul_self K w hw hw1
  have hPt : Pᴴ = P := by
    simp [hPdef, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
  have hPP : Pᴴ * P = P := by
    rw [hPt, hPdef, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc W, ← Matrix.mul_assoc Wᵀ, hWW,
      Matrix.one_mul]
    abel
  have hP : P.PosSemidef := hPP ▸ Matrix.posSemidef_conjTranspose_mul_self P
  have hAt : Aᵀ = A := by
    have h := hA.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have key : fibCompress K w (A ^ 2) - fibCompress K w A ^ 2 = (A * W)ᴴ * P * (A * W) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hAt]
    simp only [fibCompress_apply, sq, hPdef, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_assoc, W]
  rw [key]
  exact hP.conjTranspose_mul_mul_same _

/-- Letters on the fibered chart: `a ↦ a(Ẑ)`, and `Y ↦ W Y Wᵀ` for `X`, `B_{β₀}`, `B_{β₁}`. -/
def fibLetterMat (β₀ β₁ : ℝ) : ChartLetter → FibMat K ι :=
  Sum.elim (fun a => fibLift K z a.val)
    ![fibW K w * Spectral.localX K * (fibW K w)ᵀ, fibW K w * Quartet.opBb K β₀ * (fibW K w)ᵀ,
      fibW K w * Quartet.opBb K β₁ * (fibW K w)ᵀ]

/-- Evaluation of chart words on the fibered chart, a real algebra homomorphism: every word is
a finite matrix word in the alphabet `diag(a(z_i))` and the compressed letters. -/
def fibWordMat (β₀ β₁ : ℝ) : ChartWord →ₐ[ℝ] FibMat K ι :=
  FreeAlgebra.lift ℝ (fibLetterMat K w z β₀ β₁)

variable {K w z}

@[simp] theorem fibWordMat_vertexWord (β₀ β₁ : ℝ) (a : ℝ → ℝ)
    (ha : ContinuousOn a (Icc (-2 : ℝ) 2)) :
    fibWordMat K w z β₀ β₁ (vertexWord a ha) = fibLift K z a := by
  simp [fibWordMat, vertexWord, fibLetterMat]

@[simp] theorem fibWordMat_edgeLetter (β₀ β₁ : ℝ) :
    fibWordMat K w z β₀ β₁ edgeLetter = fibW K w * Spectral.localX K * (fibW K w)ᵀ := by
  simp [fibWordMat, edgeLetter, fibLetterMat]

@[simp] theorem fibWordMat_markedLetter₀ (β₀ β₁ : ℝ) :
    fibWordMat K w z β₀ β₁ markedLetter₀ = fibW K w * Quartet.opBb K β₀ * (fibW K w)ᵀ := by
  simp [fibWordMat, markedLetter₀, fibLetterMat]

@[simp] theorem fibWordMat_markedLetter₁ (β₀ β₁ : ℝ) :
    fibWordMat K w z β₀ β₁ markedLetter₁ = fibW K w * Quartet.opBb K β₁ * (fibW K w)ᵀ := by
  simp [fibWordMat, markedLetter₁, fibLetterMat]

include hw in
theorem fibCompress_fibLift (a : ℝ → ℝ) :
    fibCompress K w (fibLift K z a) = diagF K (fibAvg w z a) :=
  fibW_conj_fibLift K w z hw a

include hw in
/-- Sandwiches compress letter by letter:
`Φ(a(Ẑ) (W Y Wᵀ) b(Ẑ)) = (J^{w} a)(V) Y (J^{w} b)(V)`. -/
theorem fibCompress_sandwich (a b : ℝ → ℝ) (Y : ChartMat K) :
    fibCompress K w (fibLift K z a * (fibW K w * Y * (fibW K w)ᵀ) * fibLift K z b) =
      diagF K (fibAvg w z a) * Y * diagF K (fibAvg w z b) := by
  rw [fibCompress_apply, ← fibW_conj_fibLift K w z hw, ← fibW_conj_fibLift K w z hw]
  simp only [Matrix.mul_assoc]

omit [Fintype ι] in
/-- An alphabet letter vanishing at every atom acts as zero. -/
theorem fibLift_eq_zero {a : ℝ → ℝ} (h0 : ∀ i, a (z i) = 0) : fibLift K z a = 0 := by
  simp [fibLift, h0]

variable (K ι)

/-- Fibered chart matrices as `Frame.Mat` by the canonical enumeration. -/
def fibToFrame : FibMat K ι ≃ₐ[ℝ] Frame.Mat (Fintype.card (FibChart K ι)) :=
  Matrix.reindexAlgEquiv ℝ ℝ (Fintype.equivFin (FibChart K ι))

variable (w)

/-- The compression as a map of `Frame.Mat`. -/
def fibFrameCompress :
    Frame.Mat (Fintype.card (FibChart K ι)) →ₗ[ℝ] Frame.Mat (Fintype.card (Spectral.localSet K)) :=
  (toFrameMat K).toLinearMap ∘ₗ fibCompress K w ∘ₗ (fibToFrame K ι).symm.toLinearMap

variable {K ι w}

omit [DecidableEq ι] in
theorem fibFrameCompress_fibToFrame (A : FibMat K ι) :
    fibFrameCompress K ι w (fibToFrame K ι A) = toFrameMat K (fibCompress K w A) := by
  simp [fibFrameCompress]

omit [DecidableEq ι] in
theorem fibToFrame_symm_apply (A : Frame.Mat (Fintype.card (FibChart K ι))) :
    (fibToFrame K ι).symm A =
      A.submatrix (Fintype.equivFin (FibChart K ι)) (Fintype.equivFin (FibChart K ι)) :=
  rfl

omit [DecidableEq ι] in
theorem fibToFrame_transpose (A : FibMat K ι) : fibToFrame K ι Aᵀ = (fibToFrame K ι A)ᵀ := by
  simp [fibToFrame]

omit [DecidableEq ι] in
theorem tau_fibFrameCompress_sample (F : ChartMat K) (M : FibMat K ι) :
    Frame.τ (toFrameMat K F * fibFrameCompress K ι w (fibToFrame K ι M)) =
      normTrace (F * fibCompress K w M) := by
  classical
  rw [fibFrameCompress_fibToFrame, tau_toFrameMat_mul]

theorem tau_fibFrameCompress_gram (M : FibMat K ι) (m : ℕ) :
    Frame.τ (fibFrameCompress K ι w (((fibToFrame K ι M)ᵀ * fibToFrame K ι M) ^ m)) =
      normTrace (fibCompress K w ((Mᵀ * M) ^ m)) := by
  rw [← fibToFrame_transpose, ← map_mul, ← map_pow, fibFrameCompress_fibToFrame,
    tau_toFrameMat]

omit [DecidableEq ι] in
include hw hw1 in
/-- The positive-map conditions of `MatrixFrames.MomentBounds` for the compression. -/
theorem fibFrameCompress_props :
    fibFrameCompress K ι w 1 = 1 ∧
    (∀ A, fibFrameCompress K ι w Aᵀ = (fibFrameCompress K ι w A)ᵀ) ∧
    (∀ A, A.PosSemidef → (fibFrameCompress K ι w A).PosSemidef) ∧
    (∀ A, A.IsHermitian →
      (fibFrameCompress K ι w (A ^ 2) - (fibFrameCompress K ι w A) ^ 2).PosSemidef) := by
  classical
  refine ⟨?_, fun A => ?_, fun A hA => ?_, fun A hA => ?_⟩
  · simp [fibFrameCompress, fibCompress_one K w hw hw1]
  · change toFrameMat K (fibCompress K w ((fibToFrame K ι).symm Aᵀ)) =
      (toFrameMat K (fibCompress K w ((fibToFrame K ι).symm A)))ᵀ
    rw [fibToFrame_symm_apply, fibToFrame_symm_apply, ← Matrix.transpose_submatrix,
      fibCompress_transpose, toFrameMat_transpose]
  · simp only [fibFrameCompress, LinearMap.coe_comp, Function.comp_apply,
      AlgEquiv.toLinearMap_apply]
    exact posSemidef_toFrameMat (fibCompress_posSemidef K w (by
      rw [fibToFrame_symm_apply]
      exact hA.submatrix _))
  · change (toFrameMat K (fibCompress K w ((fibToFrame K ι).symm (A ^ 2))) -
      toFrameMat K (fibCompress K w ((fibToFrame K ι).symm A)) ^ 2).PosSemidef
    rw [map_pow (fibToFrame K ι).symm, ← map_pow (toFrameMat K), ← map_sub]
    exact posSemidef_toFrameMat (fibCompress_schwarz K w hw hw1
      (A := (fibToFrame K ι).symm A) (by
        rw [fibToFrame_symm_apply]
        exact hA.submatrix _))

end FiberDilation

/-! ## Section 3: the finite polynomial alphabets `J^{(n)}` and their limit `J` -/

section PolyAlphabet

variable (s : CubicStage)

/-- The polynomial weight `p_i` of the stage: the Bernstein approximation of the barycentric
hat weight, regularized and symmetrized. -/
def polyWeight (i : Knot s.size) : Polynomial ℝ :=
  s.weights.p s.degree s.error i

/-- The weight `p_i(t)`, with `t` clipped to `[-2, 2]`. -/
def polyMass (i : Knot s.size) (t : ℝ) : ℝ :=
  (polyWeight s i).eval (Realization.clip t).val

/-- The atoms of the alphabet: the mesh knots `s_i ∈ [-2, -1] ∪ [1, 2]`. -/
def polyAtom (i : Knot s.size) : ℝ := s.grid.knots i

/-- The finite polynomial kernel `J^{(n)} a = ∑_i a(s_i) p_i`. -/
def polyDilate (a : ℝ → ℝ) : ℝ → ℝ := fibAvg (polyMass s) (polyAtom s) a

theorem polyWeight_natDegree (i : Knot s.size) :
    (polyWeight s i).natDegree ≤ 3 * s.degree + 1 :=
  s.weights.p_degree _ _ i

theorem polyWeight_allowed (i : Knot s.size) : polyWeight s i ∈ allowedCharacters :=
  s.weights.p_allowed _ _ i

/-- On `[-2, 2]` the weights are genuine polynomials. -/
theorem polyMass_eq_eval (i : Knot s.size) {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) 2) :
    polyMass s i t = (polyWeight s i).eval t := by
  rw [polyMass, Realization.clip_eq ht]

theorem polyMass_nonneg (i : Knot s.size) (t : ℝ) : 0 ≤ polyMass s i t :=
  s.weights.p_nonneg _ _ s.positive.le s.fits i _

theorem sum_polyMass (t : ℝ) : ∑ i, polyMass s i t = 1 := by
  simp only [polyMass, polyWeight]
  rw [← Polynomial.eval_finsetSum, s.weights.p_total _ _ s.positive.le, Polynomial.eval_one]

theorem continuous_polyMass (i : Knot s.size) : Continuous (polyMass s i) :=
  (Polynomial.continuous _).comp (continuous_subtypeVal.comp Realization.clip_cont)

theorem polyAtom_mem_twoComp (i : Knot s.size) : polyAtom s i ∈ twoCompSet :=
  s.grid.knots_mem i

theorem continuous_polyDilate (a : ℝ → ℝ) : Continuous (polyDilate s a) := by
  unfold polyDilate fibAvg
  exact continuous_finsetSum _ fun i _ => (continuous_polyMass s i).mul continuous_const

/-- A vertex function vanishing on `{1 ≤ |t| ≤ 2}` acts as zero in every polynomial alphabet. -/
theorem polyLift_eq_zero {K : Type*} [Field K] [Fintype K] [DecidableEq K] {a : ℝ → ℝ}
    (h0 : ∀ t ∈ twoCompSet, a t = 0) : fibLift K (polyAtom s) a = 0 :=
  fibLift_eq_zero fun i => h0 _ (polyAtom_mem_twoComp s i)

/-- A vertex function continuous on `[-2, 2]` restricted to `[-2, -1] ∪ [1, 2]`. -/
def restrictTwo (a : ℝ → ℝ) (ha : ContinuousOn a (Icc (-2 : ℝ) 2)) : C(TwoComp, ℝ) :=
  ⟨fun y => a y.val,
    ha.comp_continuous continuous_subtypeVal fun y => twoCompSet_subset_Icc y.property⟩

/-- `polyDilate` is the stage approximation `CubicStage.approx` of the kernel. -/
theorem polyDilate_eq_approx (a : ℝ → ℝ) (ha : ContinuousOn a (Icc (-2 : ℝ) 2)) (t : ℝ) :
    polyDilate s a t = s.approx (restrictTwo a ha) (Realization.clip t) := by
  simp only [polyDilate, fibAvg, CubicStage.approx, CubicStage.apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The alphabet barycenter `V' = ∑_i s_i p_i(V)` is within `6 · loss` of the clipped `V`. -/
theorem abs_polyDilate_id_sub_le (t : ℝ) :
    |polyDilate s (fun y => y) t - (Realization.clip t).val| ≤ 3 * 2 * s.loss := by
  have h := s.coord_bound (Realization.clip t)
  have he : polyDilate s (fun y => y) t = s.coord (Realization.clip t) := by
    simp only [polyDilate, fibAvg, CubicStage.coord, CubicStage.apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rwa [he]

/-- The limit `J^{(n)} → J` of `lem:lift`: along `CubicFiber.stage n` the polynomial kernels
converge to the cubic-fiber average uniformly on `ℝ`. -/
theorem tendstoUniformly_polyDilate {a : ℝ → ℝ} (ha : ContinuousOn a (Icc (-2 : ℝ) 2)) :
    TendstoUniformly (fun n => polyDilate (CubicFiber.stage n) a) (dilate a) atTop := by
  have h := (CubicStage.kernel_uniform CubicFiber.J CubicFiber.stage CubicFiber.stage_loss
    TwoCompGrid.uniform_mesh_tendsto CubicFiber.stage_represents (restrictTwo a ha)).comp
    Realization.clip
  have e1 : (fun n => polyDilate (CubicFiber.stage n) a) =
      fun n => (CubicFiber.stage n).approx (restrictTwo a ha) ∘ Realization.clip := by
    funext n x
    exact polyDilate_eq_approx _ a ha x
  have e2 : dilate a =
      (fun t => ∫ y, restrictTwo a ha y ∂CubicFiber.J t) ∘ Realization.clip := by
    funext x
    exact dilate_eq_integral_J a x
  rw [e1, e2]
  exact h

/-- A convex combination of values bounded by `M` is bounded by `M`. -/
theorem abs_sum_mul_le {ι : Type*} [Fintype ι] {u v : ι → ℝ} {M : ℝ} (hu : ∀ i, 0 ≤ u i)
    (hu1 : ∑ i, u i = 1) (hv : ∀ i, |v i| ≤ M) : |∑ i, u i * v i| ≤ M :=
  calc |∑ i, u i * v i| ≤ ∑ i, |u i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, u i * M := Finset.sum_le_sum fun i _ => by
        rw [abs_mul, abs_of_nonneg (hu i)]
        exact mul_le_mul_of_nonneg_left (hv i) (hu i)
    _ = M := by rw [← Finset.sum_mul, hu1, one_mul]

theorem exists_Icc_bound {a : ℝ → ℝ} (ha : ContinuousOn a (Icc (-2 : ℝ) 2)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Icc (-2 : ℝ) 2, |a y| ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  refine ⟨max C 0, le_max_right _ _, fun y hy => ?_⟩
  have h := hC y hy
  rw [Real.norm_eq_abs] at h
  exact h.trans (le_max_left _ _)

variable {s}

theorem abs_polyDilate_le {a : ℝ → ℝ} {M : ℝ} (hM : ∀ y ∈ Icc (-2 : ℝ) 2, |a y| ≤ M)
    (s : CubicStage) (t : ℝ) : |polyDilate s a t| ≤ M :=
  abs_sum_mul_le (fun i => polyMass_nonneg s i t) (sum_polyMass s t)
    fun i => hM _ (twoCompSet_subset_Icc (polyAtom_mem_twoComp s i))

theorem abs_dilate_le {a : ℝ → ℝ} {M : ℝ} (hM : ∀ y ∈ Icc (-2 : ℝ) 2, |a y| ≤ M) (t : ℝ) :
    |dilate a t| ≤ M :=
  abs_sum_mul_le (fun b => fiberMass_nonneg b _) (sum_fiberMass _)
    fun b => hM _ (fiberRoot_mem_Icc b _)

/-- Along any schedule `m k → ∞`, `J^{(m k)} a` is eventually uniformly within `ε` of `J a`. -/
theorem eventually_abs_polyDilate_sub_le {a : ℝ → ℝ} (ha : ContinuousOn a (Icc (-2 : ℝ) 2))
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x, |polyDilate (CubicFiber.stage (m k)) a x - dilate a x| ≤ ε := by
  have h := Metric.tendstoUniformly_iff.mp (tendstoUniformly_polyDilate ha) ε hε
  filter_upwards [hm.eventually h] with k hk x
  rw [← Real.dist_eq, dist_comm]
  exact (hk x).le

theorem abs_mul_sub_mul_le {a b c d M e : ℝ} (h1 : |a - c| ≤ e) (h2 : |b - d| ≤ e)
    (hb : |b| ≤ M) (hc : |c| ≤ M) : |a * b - c * d| ≤ 2 * M * e := by
  have he : 0 ≤ e := (abs_nonneg _).trans h1
  have hM : 0 ≤ M := (abs_nonneg _).trans hb
  rw [show a * b - c * d = (a - c) * b + c * (b - d) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  nlinarith [mul_le_mul h1 hb (abs_nonneg _) he, mul_le_mul hc h2 (abs_nonneg _) hM]

/-- Products of two polynomial kernels converge uniformly to the products of the limits, with
a common bound. -/
theorem exists_pair_bound {a b : ℝ → ℝ} (ha : ContinuousOn a (Icc (-2 : ℝ) 2))
    (hb : ContinuousOn b (Icc (-2 : ℝ) 2)) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ (s : CubicStage) x y, |polyDilate s a x * polyDilate s b y| ≤ M) ∧
      (∀ x y, |dilate a x * dilate b y| ≤ M) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x y,
        |polyDilate (CubicFiber.stage (m k)) a x * polyDilate (CubicFiber.stage (m k)) b y -
          dilate a x * dilate b y| ≤ ε := by
  obtain ⟨Ma, hMa0, hMa⟩ := exists_Icc_bound ha
  obtain ⟨Mb, hMb0, hMb⟩ := exists_Icc_bound hb
  set M := max Ma Mb with hMdef
  have hM0 : 0 ≤ M := le_max_of_le_left hMa0
  have hA : ∀ y ∈ Icc (-2 : ℝ) 2, |a y| ≤ M := fun y hy => (hMa y hy).trans (le_max_left _ _)
  have hB : ∀ y ∈ Icc (-2 : ℝ) 2, |b y| ≤ M := fun y hy => (hMb y hy).trans (le_max_right _ _)
  have hprod {u v : ℝ} (hu : |u| ≤ M) (hv : |v| ≤ M) : |u * v| ≤ M * M := by
    rw [abs_mul]
    exact mul_le_mul hu hv (abs_nonneg _) hM0
  refine ⟨M * M, mul_nonneg hM0 hM0,
    fun s x y => hprod (abs_polyDilate_le hA s x) (abs_polyDilate_le hB s y),
    fun x y => hprod (abs_dilate_le hA x) (abs_dilate_le hB y), fun ε hε => ?_⟩
  have he : 0 < ε / (2 * M + 1) := by positivity
  filter_upwards [eventually_abs_polyDilate_sub_le ha hm he,
    eventually_abs_polyDilate_sub_le hb hm he] with k hka hkb x y
  refine (abs_mul_sub_mul_le (hka x) (hkb y) (abs_polyDilate_le hB _ y)
    (abs_dilate_le hA x)).trans ?_
  have hc : (2 * M + 1) * (ε / (2 * M + 1)) = ε := mul_div_cancel₀ _ (by positivity)
  nlinarith

end PolyAlphabet

/-! ## Section 4: the polynomial-dilated chart frames along a clique sequence -/

section PolyFrames

variable (seq : PrimeCliqueSeq) (m : ℕ → ℕ)

/-- The polynomial alphabet used at step `k`. -/
abbrev stageAt (k : ℕ) : CubicStage := CubicFiber.stage (m k)

/-- The compression `Φ^{(n)}` of the polynomial alphabet `n` on the chart of `K`. -/
abbrev polyCompress (K : Type*) [Field K] [Fintype K] [DecidableEq K] (s : CubicStage) :
    FibMat K (Knot s.size) →ₗ[ℝ] ChartMat K :=
  fibCompress K (polyMass s)

/-- Word evaluation in the polynomial alphabet `n` on the chart of `K`. -/
abbrev polyWordMat (K : Type*) [Field K] [Fintype K] [DecidableEq K] (s : CubicStage)
    (β₀ β₁ : ℝ) : ChartWord →ₐ[ℝ] FibMat K (Knot s.size) :=
  fibWordMat K (polyMass s) (polyAtom s) β₀ β₁

/-- The polynomial-dilated chart dimension `|D| · 2 (n + 2)` at step `k`. -/
def polyDim (k : ℕ) : ℕ :=
  have : Fact (seq.p k).Prime := seq.prime k
  Fintype.card (FibChart (ZMod (seq.p k)) (Knot (stageAt m k).size))

/-- Evaluation of chart words in the polynomial alphabet at step `k`. -/
def polyWordAt (β₀ β₁ : ℝ) (k : ℕ) : ChartWord →ₐ[ℝ] Frame.Mat (polyDim seq m k) :=
  have : Fact (seq.p k).Prime := seq.prime k
  (fibToFrame (ZMod (seq.p k)) (Knot (stageAt m k).size)).toAlgHom.comp
    (polyWordMat (ZMod (seq.p k)) (stageAt m k) β₀ β₁)

/-- The compression `Φ_p^{(m k)}` at step `k`. -/
def polyCompressAt (k : ℕ) : Frame.Mat (polyDim seq m k) →ₗ[ℝ] Frame.Mat (chartDim seq k) :=
  have : Fact (seq.p k).Prime := seq.prime k
  fibFrameCompress (ZMod (seq.p k)) (Knot (stageAt m k).size) (polyMass (stageAt m k))

/-- The polynomial-dilated clique-chart frames: frame `F_k = cliqueFrame (seq.S k)`, the
compression `Φ_p = Wᵀ (·) W` of the alphabet `J^{(m k)}` as positive map, and word evaluation
in the finite alphabet, so that the sample is `τ_p(F Φ_p(Y))`. -/
def polyDilatedChartFrames (β₀ β₁ : ℝ) : MatrixFrames ChartWord where
  d p := polyDim seq m (chartIndex seq p)
  n p := chartDim seq (chartIndex seq p)
  W p := chartFrameAt seq (chartIndex seq p)
  Ψ p := polyCompressAt seq m (chartIndex seq p)
  Y p := (polyWordAt seq m β₀ β₁ (chartIndex seq p)).toLinearMap

theorem polyDilatedChartFrames_sample (β₀ β₁ : ℝ) {p k : ℕ} (hk : chartIndex seq p = k)
    [Fact (seq.p k).Prime] (x : ChartWord) :
    (polyDilatedChartFrames seq m β₀ β₁).sample p x =
      normTrace (Spectral.cliqueFrame (seq.S k) *
        polyCompress (ZMod (seq.p k)) (stageAt m k)
          (polyWordMat (ZMod (seq.p k)) (stageAt m k) β₀ β₁ x)) := by
  subst hk
  exact tau_fibFrameCompress_sample _ _

theorem polyDilatedChartFrames_gram (β₀ β₁ : ℝ) {p k : ℕ} (hk : chartIndex seq p = k)
    (x : ChartWord) (n : ℕ) :
    Frame.τ ((polyDilatedChartFrames seq m β₀ β₁).Ψ p
      ((((polyDilatedChartFrames seq m β₀ β₁).Y p x)ᵀ *
        (polyDilatedChartFrames seq m β₀ β₁).Y p x) ^ n)) =
      (have : Fact (seq.p k).Prime := seq.prime k
       normTrace (polyCompress (ZMod (seq.p k)) (stageAt m k)
         (((polyWordMat (ZMod (seq.p k)) (stageAt m k) β₀ β₁ x)ᵀ *
           polyWordMat (ZMod (seq.p k)) (stageAt m k) β₀ β₁ x) ^ n))) := by
  subst hk
  have : Fact (seq.p (chartIndex seq p)).Prime := seq.prime _
  exact tau_fibFrameCompress_gram _ _

end PolyFrames

/-! ## Section 5: the polynomial-dilated frames match the limiting dilation -/

section PolyMatching

/-- Integrals against probability measures of eventually uniformly close functions have
vanishing differences. -/
theorem tendsto_integral_sub_of_eventually {X : Type*} [MeasurableSpace X]
    (μ : ℕ → Measure X) (hμ : ∀ k, IsProbabilityMeasure (μ k)) {G F : ℕ → X → ℝ}
    (hG : ∀ k, Integrable (G k) (μ k)) (hF : ∀ k, Integrable (F k) (μ k))
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᵐ v ∂μ k, |G k v - F k v| ≤ ε) :
    Tendsto (fun k => ∫ v, G k v ∂μ k - ∫ v, F k v ∂μ k) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hb (ε / 2) (half_pos hε)] with k hk
  have := hμ k
  rw [Real.dist_eq, sub_zero, ← integral_sub (hG k) (hF k)]
  have h := norm_integral_le_of_norm_le_const (μ := μ k) (f := fun v => G k v - F k v)
    (C := ε / 2) (by filter_upwards [hk] with v hv; rwa [Real.norm_eq_abs])
  rw [Real.norm_eq_abs, probReal_univ, mul_one] at h
  linarith

variable (seq : PrimeCliqueSeq) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
include hm

theorem tendsto_vertexTrace_poly_sub {a : ℝ → ℝ} (ha : ContinuousOn a (Icc (-2 : ℝ) 2)) :
    Tendsto (fun k => seq.vertexTrace k (polyDilate (stageAt m k) a) -
      seq.vertexTrace k (dilate a)) atTop (𝓝 0) := by
  obtain ⟨M, -, hM⟩ := exists_Icc_bound ha
  have hμ := seq.oneFace_isProbabilityMeasure
  refine (tendsto_integral_sub_of_eventually seq.oneFace hμ
    (G := fun k x => polyDilate (stageAt m k) a x) (F := fun _ x => dilate a x)
    (fun k => ?_) (fun k => ?_) fun ε hε => ?_).congr fun k => ?_
  · have := hμ k
    exact Integrable.of_bound (continuous_polyDilate _ a).aestronglyMeasurable M
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact abs_polyDilate_le hM _ x)
  · have := hμ k
    exact Integrable.of_bound (continuous_dilate ha).aestronglyMeasurable M
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact abs_dilate_le hM x)
  · filter_upwards [eventually_abs_polyDilate_sub_le ha hm hε] with k hk
    exact ae_of_all _ hk
  · rw [seq.vertexTrace_eq, seq.vertexTrace_eq]

variable {c : ℝ}
  (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c))
include hratio

theorem tendsto_edgeTrace_poly_sub {a b : ℝ → ℝ} (ha : ContinuousOn a (Icc (-2 : ℝ) 2))
    (hb : ContinuousOn b (Icc (-2 : ℝ) 2)) :
    Tendsto (fun k => seq.edgeTrace k (polyDilate (stageAt m k) a)
      (polyDilate (stageAt m k) b) - seq.edgeTrace k (dilate a) (dilate b)) atTop (𝓝 0) := by
  obtain ⟨M, -, hMp, hMd, hlim⟩ := exists_pair_bound ha hb hm
  have hμ := seq.fiveFace_isProbabilityMeasure
  have hI := tendsto_integral_sub_of_eventually seq.fiveFace hμ
    (G := fun k v => polyDilate (stageAt m k) a (v 0) * polyDilate (stageAt m k) b (v 1))
    (F := fun _ v => dilate a (v 0) * dilate b (v 1)) (fun k => ?_) (fun k => ?_)
    fun ε hε => ?_
  · have h := (seq.sub_four_div_sqrt_tendsto hratio).mul hI
    rw [mul_zero] at h
    refine h.congr fun k => ?_
    rw [seq.edgeTrace_eq, seq.edgeTrace_eq, mul_sub]
  · have := hμ k
    refine Integrable.of_bound ?_ M (ae_of_all _ fun v => by
      rw [Real.norm_eq_abs]; exact hMp _ _ _)
    exact (((continuous_polyDilate _ a).comp (continuous_apply 0)).mul
      ((continuous_polyDilate _ b).comp (continuous_apply 1))).aestronglyMeasurable
  · have := hμ k
    refine Integrable.of_bound ?_ M (ae_of_all _ fun v => by
      rw [Real.norm_eq_abs]; exact hMd _ _)
    exact (((continuous_dilate ha).comp (continuous_apply 0)).mul
      ((continuous_dilate hb).comp (continuous_apply 1))).aestronglyMeasurable
  · filter_upwards [hlim ε hε] with k hk
    exact ae_of_all _ fun v => hk _ _

theorem tendsto_markedTrace_poly_sub (β : ℝ) {a b : ℝ → ℝ}
    (ha : ContinuousOn a (Icc (-2 : ℝ) 2)) (hb : ContinuousOn b (Icc (-2 : ℝ) 2)) :
    Tendsto (fun k => seq.markedTrace k β (polyDilate (stageAt m k) a)
      (polyDilate (stageAt m k) b) - seq.markedTrace k β (dilate a) (dilate b)) atTop
      (𝓝 0) := by
  obtain ⟨M, hM0, hMp, hMd, hlim⟩ := exists_pair_bound ha hb hm
  have hμ := seq.fiveFace_isProbabilityMeasure
  have hthird {u : ℝ} (hu : |u| ≤ M) {v : Fin 5 → ℝ} (hv : ∀ i, v i ∈ Icc (-2 : ℝ) 2) :
      ‖u * v 2‖ ≤ M * 2 := by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hu (abs_le.mpr (hv 2)) (abs_nonneg _) hM0
  have hI := tendsto_integral_sub_of_eventually seq.fiveFace hμ
    (G := fun k v => polyDilate (stageAt m k) a (v 0) * polyDilate (stageAt m k) b (v 1) * v 2)
    (F := fun _ v => dilate a (v 0) * dilate b (v 1) * v 2) (fun k => ?_) (fun k => ?_)
    fun ε hε => ?_
  · have hc := ((seq.sub_four_div_sqrt_tendsto hratio).const_mul (3 / 4 : ℝ)).mul hI
    rw [mul_zero] at hc
    refine hc.congr fun k => ?_
    rw [seq.markedTrace_eq, seq.markedTrace_eq, mul_sub]
  · have := hμ k
    refine Integrable.of_bound ?_ (M * 2) ?_
    · exact ((((continuous_polyDilate _ a).comp (continuous_apply 0)).mul
        ((continuous_polyDilate _ b).comp (continuous_apply 1))).mul
          (continuous_apply 2)).aestronglyMeasurable
    · filter_upwards [seq.fiveFace_ae_mem_Icc k] with v hv
      exact hthird (hMp _ _ _) hv
  · have := hμ k
    refine Integrable.of_bound ?_ (M * 2) ?_
    · exact ((((continuous_dilate ha).comp (continuous_apply 0)).mul
        ((continuous_dilate hb).comp (continuous_apply 1))).mul
          (continuous_apply 2)).aestronglyMeasurable
    · filter_upwards [seq.fiveFace_ae_mem_Icc k] with v hv
      exact hthird (hMd _ _) hv
  · filter_upwards [hlim (ε / 2) (half_pos hε)] with k hk
    filter_upwards [seq.fiveFace_ae_mem_Icc k] with v hv
    rw [← sub_mul, abs_mul]
    have h2 : |v 2| ≤ 2 := abs_le.mpr (hv 2)
    nlinarith [hk (v 0) (v 1), abs_nonneg (v 2),
      abs_nonneg (polyDilate (stageAt m k) a (v 0) * polyDilate (stageAt m k) b (v 1) -
        dilate a (v 0) * dilate b (v 1))]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The polynomial-dilated chart frames satisfy `DilatedCliqueFrameMatching` along every
schedule of alphabets `m k → ∞`: the sample is the clique-frame trace of the polynomial kernel
`J^{(m k)}`, which converges to that of `J` by `tendstoUniformly_polyDilate`. -/
theorem polyDilatedChartFrames_matching (hmono : StrictMono seq.p)
    (Z : VertexAlgebra →ₐ[ℝ] (H →L[ℝ] H)) (X B₀ B : H →L[ℝ] H) (β₀ β₁ : ℝ) :
    DilatedCliqueFrameMatching seq (polyDilatedChartFrames seq m β₀ β₁)
      (compWord Z X B₀ B).toLinearMap Z X B₀ B β₀ β₁ where
  vertex a ha := by
    refine ⟨vertexWord a ha, by simp,
      (tendsto_vertexTrace_poly_sub seq hm ha).congr fun k => ?_⟩
    have : Fact (seq.p k).Prime := seq.prime k
    rw [polyDilatedChartFrames_sample seq m β₀ β₁ (chartIndex_p seq hmono k),
      fibWordMat_vertexWord, fibCompress_fibLift (polyMass_nonneg _)]
    rfl
  edge a b ha hb := by
    refine ⟨vertexWord a ha * edgeLetter * vertexWord b hb, by simp,
      (tendsto_edgeTrace_poly_sub seq hm hratio ha hb).congr fun k => ?_⟩
    have : Fact (seq.p k).Prime := seq.prime k
    rw [polyDilatedChartFrames_sample seq m β₀ β₁ (chartIndex_p seq hmono k),
      map_mul (polyWordMat (ZMod (seq.p k)) (stageAt m k) β₀ β₁),
      map_mul (polyWordMat (ZMod (seq.p k)) (stageAt m k) β₀ β₁),
      fibWordMat_vertexWord, fibWordMat_vertexWord, fibWordMat_edgeLetter,
      fibCompress_sandwich (polyMass_nonneg _)]
    simp [PrimeCliqueSeq.edgeTrace, polyDilate, Matrix.mul_assoc]
  marked₀ a b ha hb := by
    refine ⟨vertexWord a ha * markedLetter₀ * vertexWord b hb, by simp,
      (tendsto_markedTrace_poly_sub seq hm hratio β₀ ha hb).congr fun k => ?_⟩
    have : Fact (seq.p k).Prime := seq.prime k
    rw [polyDilatedChartFrames_sample seq m β₀ β₁ (chartIndex_p seq hmono k),
      map_mul (polyWordMat (ZMod (seq.p k)) (stageAt m k) β₀ β₁),
      map_mul (polyWordMat (ZMod (seq.p k)) (stageAt m k) β₀ β₁),
      fibWordMat_vertexWord, fibWordMat_vertexWord, fibWordMat_markedLetter₀,
      fibCompress_sandwich (polyMass_nonneg _)]
    simp [PrimeCliqueSeq.markedTrace, polyDilate, Matrix.mul_assoc]
  marked₁ a b ha hb := by
    refine ⟨vertexWord a ha * markedLetter₁ * vertexWord b hb, by simp,
      (tendsto_markedTrace_poly_sub seq hm hratio β₁ ha hb).congr fun k => ?_⟩
    have : Fact (seq.p k).Prime := seq.prime k
    rw [polyDilatedChartFrames_sample seq m β₀ β₁ (chartIndex_p seq hmono k),
      map_mul (polyWordMat (ZMod (seq.p k)) (stageAt m k) β₀ β₁),
      map_mul (polyWordMat (ZMod (seq.p k)) (stageAt m k) β₀ β₁),
      fibWordMat_vertexWord, fibWordMat_vertexWord, fibWordMat_markedLetter₁,
      fibCompress_sandwich (polyMass_nonneg _)]
    simp [PrimeCliqueSeq.markedTrace, polyDilate, Matrix.mul_assoc]

end PolyMatching

/-! ## Section 6: Row 9 from the polynomial-word moment bounds -/

section Row9

variable (seq : PrimeCliqueSeq) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The moment bounds `eq:dilationmoment` for the polynomial-dilated words along the schedule
`m`: `τ_p(Φ_p^{(m k)}((Y*Y)^{2k'})) ≤ ‖L x‖^{4k'} + C^{2k'}/√p` at `k' = ⌊K log log p⌋`, where
`Y` is a finite matrix word in `diag(a(s_i))`, `W X Wᵀ` and `W B_β Wᵀ`. -/
structure PolyDilatedWordMomentBounds (m : ℕ → ℕ) (L : ChartWord →ₐ[ℝ] (H →L[ℝ] H))
    (β₀ β₁ : ℝ) : Prop where
  trace : ∀ x : ChartWord, ∃ C_B : ℝ, ∀ K : ℝ, 0 < K → ∀ᶠ k in atTop,
    (have : Fact (seq.p k).Prime := seq.prime k
     normTrace (polyCompress (ZMod (seq.p k)) (stageAt m k)
       (((polyWordMat (ZMod (seq.p k)) (stageAt m k) β₀ β₁ x)ᵀ *
         polyWordMat (ZMod (seq.p k)) (stageAt m k) β₀ β₁ x) ^
           (2 * Frame.momentOrder K (seq.p k))))) ≤
      ‖L x‖ ^ (4 * Frame.momentOrder K (seq.p k)) +
        C_B ^ (2 * Frame.momentOrder K (seq.p k)) / Real.sqrt (seq.p k)

/-- The polynomial-dilated frames satisfy `MatrixFrames.MomentBounds` from the
polynomial-word moment bounds alone: the frame bound comes from `thm:rich`, and every
positive-map condition on `Φ_p^{(m k)}` is proved. -/
theorem polyDilatedChartFrames_momentBounds (hmono : StrictMono seq.p) {c : ℝ} (hc : 0 < c)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c))
    {m : ℕ → ℕ} {L : ChartWord →ₐ[ℝ] (H →L[ℝ] H)} {β₀ β₁ : ℝ}
    (h : PolyDilatedWordMomentBounds seq m L β₀ β₁) :
    (polyDilatedChartFrames seq m β₀ β₁).MomentBounds (Filter.map seq.p atTop) 1
      L.toLinearMap where
  unit := map_one L
  eval_unit := Eventually.of_forall fun p => (polyWordAt seq m β₀ β₁ (chartIndex seq p)).map_one
  frame := by
    obtain ⟨C, hC⟩ := CliqueFrameSecondMoment.chartMomentBounds_frame_of_ratio seq hc hratio
    refine ⟨C, Filter.eventually_map.mpr ?_⟩
    filter_upwards [hC] with k hk
    obtain ⟨h1, h2, h3⟩ := chartFrames_W_props seq β₀ β₁ (chartIndex_p seq hmono k)
    exact ⟨h1, h2, h3.trans_le hk⟩
  positive_map _ := Eventually.of_forall fun p => by
    have : Fact (seq.p (chartIndex seq p)).Prime := seq.prime _
    obtain ⟨h1, h2, h3, h4⟩ := fibFrameCompress_props
      (K := ZMod (seq.p (chartIndex seq p))) (ι := Knot (stageAt m (chartIndex seq p)).size)
      (w := polyMass (stageAt m (chartIndex seq p))) (polyMass_nonneg _) (sum_polyMass _)
    exact ⟨h1, h2 _, h3, h4⟩
  trace x := by
    obtain ⟨C, hC⟩ := h.trace x
    refine ⟨C, fun K hK => Filter.eventually_map.mpr ?_⟩
    filter_upwards [hC K hK] with k hk
    change Frame.τ ((polyDilatedChartFrames seq m β₀ β₁).Ψ (seq.p k)
      ((((polyDilatedChartFrames seq m β₀ β₁).Y (seq.p k) x)ᵀ *
        (polyDilatedChartFrames seq m β₀ β₁).Y (seq.p k) x) ^
          (2 * Frame.momentOrder K (seq.p k)))) ≤ _
    rw [polyDilatedChartFrames_gram seq m β₀ β₁ (chartIndex_p seq hmono k)]
    exact hk

open Realization

/-- Row 9 input in the polynomial alphabets: along every strictly increasing prime clique
sequence of ratio `0.65785` with weakly convergent five-face laws, some schedule of alphabets
`m k → ∞` and some interpolation parameters give the polynomial-word moment bounds against the
cubic comparison space. -/
def Row9PolyDilatedWordMomentHypothesis : Prop :=
  ∀ (seq : PrimeCliqueSeq) (ν : ProbabilityMeasure (Fin 5 → ℝ)), StrictMono seq.p →
    Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop
      (𝓝 (65785 / 100000)) →
    Tendsto seq.fiveFaceProb atTop (𝓝 ν) →
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ ∃ β₀ β₁ : ℝ, PolyDilatedWordMomentBounds seq m
      (compWord (Z cubicLaw) (Xlift cubicLaw) (B₀lift cubicLaw) weightedB) β₀ β₁

/-- Row 9 (`0.65785`) from the polynomial-word trace moment bounds alone. The frame bound of
`lem:frame`, the exact compression identities and the Schwarz inequality of `lem:lift`, the
limit `J^{(n)} → J`, the matching with the lifted face law `Z_i ∼ J_{V_i}`, and the cubic
contradiction are proved. -/
theorem paleyCliqueConst_lt_65785_of_poly_dilated_word_moments
    (h : Row9PolyDilatedWordMomentHypothesis) :
    paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) := by
  by_contra! hle
  obtain ⟨seq, ν, hmono, _, hratio, hν, _⟩ :=
    Higher.SignedChainBridge.exists_weakLimit_primeCliqueSeq_of_le_paleyCliqueConst
      (by norm_num) hle
  obtain ⟨m, hm, β₀, β₁, hb⟩ := h seq ν hmono hratio hν
  have := separableSpace_range_compWord (Z cubicLaw) (Z_symm cubicLaw)
    (Xlift cubicLaw) (B₀lift cubicLaw) weightedB
  exact row9_contradiction_of_dilated_matching seq
    ((seq.weaklyConvergesTo_iff_tendsto ν).mpr hν) hratio
    (polyDilatedChartFrames_momentBounds seq hmono (by norm_num) hratio hb)
    hmono.tendsto_atTop tendsto_map
    (polyDilatedChartFrames_matching seq hm hratio hmono _ _ _ _ β₀ β₁)

end Row9

end Paley.FreeProb.Row9DilatedComplete
