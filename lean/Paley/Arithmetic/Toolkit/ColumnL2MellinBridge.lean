/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Toolkit.MellinMultiStep
import all Paley.Arithmetic.Toolkit.AdmissiblePaths

/-!
# Appendix C: prepared columns, trace pairing and Euclidean Mellin steps

This module formalizes the bookkeeping in the completion of the path estimate for `thm:open`
(`paper.tex`, "Induction and boundary errors", ): averaging the pairings of prepared
unitary columns with their images under the path, the Euclidean error of following a column, and
the cost of deleting or restoring boundary stalks. It works for every finite field with
`q ≡ 1 (mod 4)`; nothing here uses that `q` is prime.

1. **The Mellin letters (Section 1).** For all `a, b, c, d`:
 `d₀ E_{a,b} d₀ = E_{b,a}` (`d0_mellinOp_d0`, from `k_{b,a}(t) = χ(t) k_{a,b}(t)`,
 `mellinKernel_swap`), `R_j E_{a,b} R_j = E_{a,b}` (`Rj_mellinOp_Rj`, from
 `k_{a,b}(t⁻¹) = k_{a,b}(t)`), and `E_{a,b} E_{c,d} = E_{c,d} E_{a,b}` (`mellinOp_mul_comm`);
 the symmetry `E_{a,b}ᵀ = E_{a,b}` is `mellinOp_transpose`. In the normalized Euclidean norm
 `E_{a,b}` has norm at most `(a + 1)(b + 1)` and masks, permutations and the conference step
 `U` are contractions (`torusL2_mellinOp_mulVec_le`, `torusL2_evalDetLetter_mulVec_le`). In
 particular `‖U‖ ≤ 1` exactly on `Kˣ`, with no `1 + 1/√q` loss: `U` on `Kˣ` is a compression of
 the orthogonal conference matrix on `ℙ¹(K)`.
2. **Trace defects (Sections 2–3).** `TraceDefect D δ` says `|Tr(M D)| ≤ c δ` whenever
 `‖M‖ ≤ c`; it holds for `u uᵀ` with `δ = u ⬝ u` and for nonnegative diagonals with `δ` the
 sum of the entries, and is kept by sums and by conjugation with contractions.
 `GramDefect Q δ` says `Q` is a contraction with `Q Qᵀ = 1 - D`, `D` of trace defect `δ`;
 defects add along products (`GramDefect.mul`), and then `|Tr(Qᵀ M Q) - Tr M| ≤ ‖M‖ δ`
 (`abs_trace_conj_sub_le`). Each letter has Gram defect at most `2`: a mask at most `1` (only
 `d₁` loses the stalk at `x = 1`), and `U` and every permutation at most `2`, as restrictions to
 `Kˣ` of orthogonal matrices on `ℙ¹(K)`, which lose the two coordinates `0, ∞`
 (`gramDefect_submatrix_of_orthogonal`). So a deterministic word of length `n` has Gram defect
 at most `2 n` (`gramDefect_evalOpenPath_det`), and conjugating any open path by it changes
 the normalized trace by at most `2 n ‖w‖ / (q - 1)` (`abs_normTrace_conj_det_sub_le`).
3. **The trace-pairing bound (Sections 4–5).** With prepared columns
 `c_y = √(q - 1) Q e_y`, of normalized norm `‖Q e_y‖ ≤ 1`, the exact identity
 `ntr(w) = (q - 1)⁻¹ ∑_y ⟨c_y, M(w) c_y⟩ + Tr(M(w) D) / (q - 1)` holds, with no error when `Q`
 is orthogonal (`openPathNormTrace_eq_avg_prepCol`). If off a set `Bad` each `c_y` is within
 `ε₀` of an initial column `f y`, `M(w) c_y` is within `ε₁` of a terminal column `g y`, and
 `|⟨f y, g y⟩| ≤ β`, then with `C = openPathNormBound w`
 `|ntr(w)| ≤ |Bad| C / (q - 1) + C ε₀ + (1 + ε₀) ε₁ + β + C δ / (q - 1)`
 (`abs_openPathNormTrace_le_of_sheaf_columns`). The columns may be real traces of Euclidean
 stages (`abs_openPathNormTrace_le_of_l2Stage_columns`); for a conference chain
 `U g₁ ⋯ U gₘ` the terminal stages and `ε₁ = ε₀ + 4 (3^m - 1) r / √(q - 1)` come from
 `L2Stage.chain` (`abs_openPathNormTrace_chainPath_le`).
4. **Boundary stalks and the `E_{a,b}` step (Section 6).** Changing a column on `b` points by at
 most `r` each changes its normalized norm by at most `√b r / √(q - 1)`
 (`torusL2_le_of_supported`, `torusL2_restore_sub_le`). For every `(a, b)`, if a kernel sheaf
 realizes the kernel of `E_{a,b}`, convolving a Euclidean stage with error `ε` and then
 restoring `b'` boundary stalks of size at most `ρ` gives error at most
 `(a + 1)(b + 1) ε + √b' ρ / √(q - 1)`; the convolution adds no error of its own
 (`l2Stage_mellin_restore_sub_le`, and `torusL2_mellin_restore_sub_le` on vectors).
 `torusL2_step_sub_le` is the general one-step recursion
 `‖s' - A v‖ ≤ ‖s' - A s‖ + ‖A‖ ‖s - v‖`.
5. **The Mellin transform of the kernel (Section 7).** For every character `η`,
 `∑_t η(t) k_{a,b}(t) = U_a(h₀(η) / 2) U_b(h₁(η) / 2)` (`sum_mulChar_mellinKernel`), from the
 invariance of the multiplier under `η ↦ η⁻¹` (`mellinMult_inv`). So `E_{a,b}` acts on each
 character by this Chebyshev eigenvalue.
6. **Examples (Section 8).** `[d₀, E_{a,b}, d₀, E_{c,d}]` and `[E_{b,a}, E_{c,d}]` have the same
 trace, as do `[R_j, E_{a,b}, R_j, E_{c,d}]` and `[E_{a,b}, E_{c,d}]`; adjacent Mellin letters
 can be swapped in any path; and the preparation `U d₁ R_r` changes every normalized trace by
 at most `6 ‖w‖ / (q - 1)`.

Proved unconditionally: everything above, as stated. The trace-pairing bounds are implications
whose hypotheses carry the geometry.

Not done here:
- **The pairing bound `β`.** The paper gets `β = O((L + 1) r₁ r₂ / √q)` from the fact that the
 terminal and initial columns are nonisomorphic simple geometric sheaves (the terminal one has
 strictly larger extra defect), with the tame Euler formula and the weight bound. None of this
 is formalized; `β` is a hypothesis.
- **The initial and terminal columns.** That the prepared column `Q e_y` is within `ε₀` of the
 trace of a simple sheaf, and that every letter of a general path, in particular the ordinary
 insertions and the conference step on the regular locus, is followed by a Euclidean stage, is
 not proved here. For conference chains it reduces to `MCClosed`, which is a hypothesis of
 `L2Stage.chain`.
- **Kernel sheaves for `E_{a,b}`.** A sheaf whose trace function is `mellinKernel K hq a b` is a
 hypothesis of the `E_{a,b}` step; it is constructed only for `E_{1,0}` and `E_{0,1}`
 (`AppendixAMellinSheafStep`). The output `A ⋆ j_! F` is a complex on `𝔾_m`, not an `L2Stage`
 on `Y`, and the middle-extension column `s'` and its stalk bound `ρ` at the punctures are
 hypotheses. The Katz bound on Mellin coefficients and the count of bad twists used in the
 paper for signed insertions are not formalized.
- **`MellinMultConv.marginalTerms`.** The Mellin transform of the kernel is identified with the
 Chebyshev multiplier, not with the marginal-term expansion of `MellinMultConv`.
- The Gram-defect bound `2` for `U` and the permutations is not sharp: for `U` the defect is the
 trace `2 (q - 1) / q` of the rank-two remainder `confRem`, and a mark permutation loses at most
 one point of `Kˣ`. Neither sharper value is formalized.
- `MellinOnlyOpenWordCancellationStmt` and the Row 5 bound are not proved.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.AppendixAColumnL2

open AppendixAAdmissible AppendixAMellinStep AppendixAL2 Polynomial Chebyshev
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics (vecNorm vecNorm_nonneg matOpNormLe_transpose
  sum_option_eq_punct)
open scoped Matrix MatrixGroups

/-! ## Section 1: the algebra of the Mellin letters `E_{a,b}` -/

section MellinAlgebra

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The quadratic character of `K` as a complex multiplicative character. -/
abbrev chiC (K : Type) [Field K] [Fintype K] [DecidableEq K] : MulChar K ℂ :=
  (quadraticChar K).ringHomComp (Int.castRingHom ℂ)

theorem chiC_mul_self : chiC K * chiC K = 1 := by
  refine MulChar.ext fun u ↦ ?_
  rw [MulChar.coeToFun_mul, Pi.mul_apply, MulChar.one_apply_coe]
  simp only [MulChar.ringHomComp_apply, eq_intCast]
  rw [← Int.cast_mul, ← sq, quadraticChar_sq_one u.ne_zero, Int.cast_one]

/-- Twisting by `χ` swaps the two Mellin axes: `m_{a,b}(η χ) = m_{b,a}(η)`. -/
theorem mellinMult_mul_chiC (hq : Fintype.card K % 4 = 1) (a b : ℕ) (η : MulChar K ℂ) :
    mellinMult K hq a b (η * chiC K) = mellinMult K hq b a η := by
  simp only [mellinMult]
  rw [mul_assoc, chiC_mul_self, mul_one, mul_comm]

/-- The kernel of `E_{b,a}` is the quadratic twist of the kernel of `E_{a,b}`. -/
theorem mellinKernel_swap (hq : Fintype.card K % 4 = 1) (a b : ℕ) (t : Kˣ) :
    AppendixASheaf.mellinKernel K hq b a t =
      (quadraticChar K (t : K) : ℝ) * AppendixASheaf.mellinKernel K hq a b t := by
  let _ : Fintype (MulChar K ℂ) := mulCharFintype K
  unfold AppendixASheaf.mellinKernel
  have hsum : ∑ η : MulChar K ℂ, (mellinMult K hq b a η : ℂ) * η (t : K) =
      ((quadraticChar K (t : K) : ℝ) : ℂ) *
        ∑ η : MulChar K ℂ, (mellinMult K hq a b η : ℂ) * η (t : K) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight (chiC K)) _ _ fun η ↦ ?_
    simp only [Equiv.coe_mulRight]
    rw [mellinMult_mul_chiC, MulChar.coeToFun_mul, Pi.mul_apply]
    simp only [MulChar.ringHomComp_apply, eq_intCast, Complex.ofReal_intCast]
    have hχ : ((quadraticChar K (t : K) : ℤ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast quadraticChar_sq_one t.ne_zero
    linear_combination (-(mellinMult K hq b a η : ℂ) * η (t : K)) * hχ
  simp only
  rw [hsum, mul_left_comm, Complex.re_ofReal_mul]

/-- **`d₀ E_{a,b} d₀ = E_{b,a}`**: conjugation by the mask `d₀` swaps the two Mellin axes. -/
theorem d0_mellinOp_d0 (hq : Fintype.card K % 4 = 1) (a b : ℕ) :
    maskMat K true false * mellinOp K hq a b * maskMat K true false = mellinOp K hq b a := by
  rw [mellinOp_eq_convMat_mellinKernel, mellinOp_eq_convMat_mellinKernel]
  ext x y
  simp only [convMat_apply, maskMat, Matrix.diagonal_mul, Matrix.mul_diagonal, maskVal,
    ite_true, Bool.false_eq_true, ite_false, mul_one, mellinKernel_swap hq a b,
    quadraticChar_mul_inv_units]
  ring

theorem mconv_comm (g h : Kˣ → ℝ) : mconv g h = mconv h g := by
  funext t
  unfold mconv
  have hinv (s : Kˣ) : t * (t * s⁻¹)⁻¹ = s := by
    rw [mul_inv_rev, inv_inv, mul_comm s, mul_inv_cancel_left]
  let e : Kˣ ≃ Kˣ := ⟨fun s ↦ t * s⁻¹, fun s ↦ t * s⁻¹, hinv, hinv⟩
  refine Fintype.sum_equiv e _ _ fun s ↦ ?_
  simp only [e, Equiv.coe_fn_mk]
  rw [hinv, mul_comm]

/-- **All Mellin letters commute**: `E_{a,b} E_{c,d} = E_{c,d} E_{a,b}`. -/
theorem mellinOp_mul_comm (hq : Fintype.card K % 4 = 1) (a b c d : ℕ) :
    mellinOp K hq a b * mellinOp K hq c d = mellinOp K hq c d * mellinOp K hq a b := by
  simp only [mellinOp_eq_convMat_mellinKernel, convMat_mul, mconv_comm]

/-- The kernel of `E_{a,b}` is invariant under inversion, by the symmetry `E_{a,b}ᵀ = E_{a,b}`. -/
theorem mellinKernel_inv (hq : Fintype.card K % 4 = 1) (a b : ℕ) (t : Kˣ) :
    AppendixASheaf.mellinKernel K hq a b t⁻¹ = AppendixASheaf.mellinKernel K hq a b t := by
  have h := congrFun (congrFun (mellinOp_transpose hq a b) t) 1
  rw [Matrix.transpose_apply, AppendixASheaf.mellinOp_apply,
    AppendixASheaf.mellinOp_apply] at h
  simpa using h

theorem permRj_mul_apply (A : Matrix Kˣ Kˣ ℝ) (x z : Kˣ) :
    (permTorusMat K permRj * A) x z = A x⁻¹ z := by
  rw [Matrix.mul_apply]
  simp_rw [AppendixASheaf.permTorusMat_permRj_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single x⁻¹
    (fun y _ hy ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Units.ext (by simpa using h)) hy)
    (by simp)]
  simp

theorem mul_permRj_apply (A : Matrix Kˣ Kˣ ℝ) (x z : Kˣ) :
    (A * permTorusMat K permRj) x z = A x z⁻¹ := by
  rw [Matrix.mul_apply]
  simp_rw [AppendixASheaf.permTorusMat_permRj_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single z⁻¹
    (fun y _ hy ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Units.ext (by
      rw [Units.val_inv_eq_inv_val, h, inv_inv])) hy)
    (by simp)]
  simp

/-- **`R_j E_{a,b} R_j = E_{a,b}`**: the inversion commutes with every Mellin letter. -/
theorem Rj_mellinOp_Rj (hq : Fintype.card K % 4 = 1) (a b : ℕ) :
    permTorusMat K permRj * mellinOp K hq a b * permTorusMat K permRj = mellinOp K hq a b := by
  ext x z
  rw [mul_permRj_apply, permRj_mul_apply, AppendixASheaf.mellinOp_apply,
    AppendixASheaf.mellinOp_apply, ← mellinKernel_inv hq a b (x * z⁻¹)]
  congr 1
  rw [mul_inv_rev, inv_inv, mul_comm]

/-- `‖E_{a,b} v‖ ≤ (a + 1)(b + 1) ‖v‖` in the normalized Euclidean norm, for every `(a, b)`. -/
theorem torusL2_mellinOp_mulVec_le (hq : Fintype.card K % 4 = 1) (a b : ℕ) (v : Kˣ → ℝ) :
    torusL2 (mellinOp K hq a b *ᵥ v) ≤ ((a : ℝ) + 1) * ((b : ℝ) + 1) * torusL2 v :=
  torusL2_mulVec_le (matOpNormLe_mellinOp_uncond hq a b) v

theorem matOpNormLe_evalDetLetter (hq : Fintype.card K % 4 = 1) (l : DetLetter) :
    Quartet.matOpNormLe (evalDetLetter K l) 1 := by
  cases l with
  | mask b₀ b₁ => exact matOpNormLe_maskMat K b₀ b₁
  | perm π => exact matOpNormLe_permTorusMat K π
  | confStep => exact matOpNormLe_confTorusOp hq

/-- Masks, permutations and the conference step `U` are contractions of the normalized Euclidean
norm on `Kˣ`. -/
theorem torusL2_evalDetLetter_mulVec_le (hq : Fintype.card K % 4 = 1) (l : DetLetter)
    (v : Kˣ → ℝ) : torusL2 (evalDetLetter K l *ᵥ v) ≤ torusL2 v := by
  simpa using torusL2_mulVec_le (matOpNormLe_evalDetLetter hq l) v

end MellinAlgebra

/-! ## Section 2: trace defects and near-orthogonal preparation words -/

section Defect

variable {α : Type*} [Fintype α]

/-- `D` has **trace defect** at most `δ` if `|Tr(M D)| ≤ c δ` for every `M` of operator norm at
most `c`. For a positive semidefinite `D` this holds with `δ = Tr D`. -/
def TraceDefect (D : Matrix α α ℝ) (δ : ℝ) : Prop :=
  ∀ (M : Matrix α α ℝ) (c : ℝ), Quartet.matOpNormLe M c → |(M * D).trace| ≤ c * δ

theorem TraceDefect.zero : TraceDefect (0 : Matrix α α ℝ) 0 := fun M c _ ↦ by simp

theorem TraceDefect.mono {D : Matrix α α ℝ} {δ δ' : ℝ} (h : TraceDefect D δ) (hδ : δ ≤ δ') :
    TraceDefect D δ' := fun M c hM ↦ (h M c hM).trans (mul_le_mul_of_nonneg_left hδ hM.1)

theorem TraceDefect.add {D₁ D₂ : Matrix α α ℝ} {δ₁ δ₂ : ℝ} (h₁ : TraceDefect D₁ δ₁)
    (h₂ : TraceDefect D₂ δ₂) : TraceDefect (D₁ + D₂) (δ₁ + δ₂) := fun M c hM ↦ by
  rw [Matrix.mul_add, Matrix.trace_add, mul_add]
  exact (abs_add_le _ _).trans (add_le_add (h₁ M c hM) (h₂ M c hM))

/-- Conjugating by a contraction keeps the trace defect. -/
theorem TraceDefect.conj {D A : Matrix α α ℝ} {δ : ℝ} (h : TraceDefect D δ)
    (hA : Quartet.matOpNormLe A 1) : TraceDefect (A * D * Aᵀ) δ := fun M c hM ↦ by
  have htr : (M * (A * D * Aᵀ)).trace = (Aᵀ * M * A * D).trace := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc]
  have hM' : Quartet.matOpNormLe (Aᵀ * M * A) c := by
    simpa using Quartet.matOpNormLe_mul (Quartet.matOpNormLe_mul (matOpNormLe_transpose hA) hM) hA
  rw [htr]
  exact h _ c hM'

/-- A rank-one projection-like term `u uᵀ` has trace defect `u ⬝ u`. -/
theorem TraceDefect.vecMulVec (u : α → ℝ) : TraceDefect (Matrix.vecMulVec u u) (u ⬝ᵥ u) :=
  fun M c hM ↦ by
  have htr : (M * Matrix.vecMulVec u u).trace = u ⬝ᵥ (M *ᵥ u) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
      Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [htr]
  refine (hM.abs_dotProduct_mulVec_le u u).trans (le_of_eq ?_)
  rw [mul_assoc, Real.mul_self_sqrt (Quartet.dotProduct_self_nonneg u)]

theorem abs_diag_le_of_matOpNormLe {M : Matrix α α ℝ} {c : ℝ} (hM : Quartet.matOpNormLe M c)
    (x : α) : |M x x| ≤ c := by
  classical
  have h := hM.abs_dotProduct_mulVec_le (Pi.single x 1) (Pi.single x 1)
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h

variable [DecidableEq α]

/-- A nonnegative diagonal matrix has trace defect at most the sum of its entries. -/
theorem TraceDefect.diagonal {d : α → ℝ} (hd : ∀ x, 0 ≤ d x) :
    TraceDefect (Matrix.diagonal d) (∑ x, d x) := fun M c hM ↦ by
  rw [Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_diagonal]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [abs_mul, abs_of_nonneg (hd x)]
  exact mul_le_mul_of_nonneg_right (abs_diag_le_of_matOpNormLe hM x) (hd x)

/-- **Near-orthogonal preparation.** `Q` is a contraction with `Q Qᵀ = 1 - D` for some `D` of
trace defect at most `δ`. -/
def GramDefect (Q : Matrix α α ℝ) (δ : ℝ) : Prop :=
  Quartet.matOpNormLe Q 1 ∧ ∃ D : Matrix α α ℝ, Q * Qᵀ = 1 - D ∧ TraceDefect D δ

theorem GramDefect.mono {Q : Matrix α α ℝ} {δ δ' : ℝ} (h : GramDefect Q δ) (hδ : δ ≤ δ') :
    GramDefect Q δ' :=
  ⟨h.1, h.2.choose, h.2.choose_spec.1, h.2.choose_spec.2.mono hδ⟩

theorem GramDefect.one : GramDefect (1 : Matrix α α ℝ) 0 :=
  ⟨Quartet.matOpNormLe_one, 0, by simp, TraceDefect.zero⟩

/-- An orthogonal matrix has Gram defect zero. -/
theorem GramDefect.of_orthogonal {Q : Matrix α α ℝ} (hQ : Q * Qᵀ = 1) : GramDefect Q 0 := by
  refine ⟨⟨zero_le_one, fun v ↦ ?_⟩, 0, by simpa using hQ, TraceDefect.zero⟩
  have hQ' : Qᵀ * Q = 1 := mul_eq_one_comm.mp hQ
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ',
    Matrix.one_mulVec]
  simp

/-- **Gram defects add along products.** -/
theorem GramDefect.mul {A B : Matrix α α ℝ} {δ₁ δ₂ : ℝ} (hA : GramDefect A δ₁)
    (hB : GramDefect B δ₂) : GramDefect (A * B) (δ₁ + δ₂) := by
  obtain ⟨hA1, DA, hAD, hDA⟩ := hA
  obtain ⟨hB1, DB, hBD, hDB⟩ := hB
  refine ⟨by simpa using Quartet.matOpNormLe_mul hA1 hB1, DA + A * DB * Aᵀ, ?_,
    hDA.add (hDB.conj hA1)⟩
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B, hBD, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.one_mul, hAD, Matrix.mul_assoc]
  abel

/-- **Conjugation changes the trace by the defect.** If `Q Qᵀ = 1 - D` then
`Tr(Qᵀ M Q) = Tr M - Tr(M D)`. -/
theorem trace_transpose_mul_mul {Q D : Matrix α α ℝ} (hQ : Q * Qᵀ = 1 - D)
    (M : Matrix α α ℝ) : (Qᵀ * M * Q).trace = M.trace - (M * D).trace := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hQ, Matrix.mul_sub,
    Matrix.mul_one, Matrix.trace_sub]

theorem abs_trace_conj_sub_le {Q M : Matrix α α ℝ} {δ c : ℝ} (hQ : GramDefect Q δ)
    (hM : Quartet.matOpNormLe M c) : |(Qᵀ * M * Q).trace - M.trace| ≤ c * δ := by
  obtain ⟨_, D, hD, hδ⟩ := hQ
  rw [trace_transpose_mul_mul hD, sub_sub_cancel_left, abs_neg]
  exact hδ M c hM

end Defect

/-! ## Section 3: Gram defects of the deterministic letters on `Kˣ` -/

section DetDefect

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The inclusion `Kˣ → ℙ¹(K)`. -/
def torusIncl (K : Type) [Field K] : Kˣ → Option K := fun x ↦ some (x : K)

omit [Fintype K] [DecidableEq K] in
theorem torusIncl_injective : Function.Injective (torusIncl K) :=
  fun _ _ h ↦ Units.ext (Option.some.inj h)

/-- **Restriction of an orthogonal matrix on `ℙ¹(K)` to the torus.** If `F Fᵀ = 1` on
`ℙ¹(K) = Option K`, its restriction to `Kˣ` has Gram defect at most `2`: removing the two
coordinates `∞` and `0` subtracts two rank-one terms built from columns of norm at most one. -/
theorem gramDefect_submatrix_of_orthogonal {F : Matrix (Option K) (Option K) ℝ}
    (hF : F * Fᵀ = 1) : GramDefect (F.submatrix (torusIncl K) (torusIncl K)) 2 := by
  have hF' : Fᵀ * F = 1 := mul_eq_one_comm.mp hF
  set c : Option K → Kˣ → ℝ := fun w x ↦ F (some (x : K)) w with hc
  have hnorm : Quartet.matOpNormLe F 1 := (GramDefect.of_orthogonal hF).1
  have hcol (w : Option K) : c w ⬝ᵥ c w ≤ 1 := by
    have h1 : ∑ v : Option K, F v w * F v w = 1 := by
      have := congrFun (congrFun hF' w) w
      simpa [Matrix.mul_apply] using this
    rw [sum_option_eq_punct] at h1
    have hn : 0 ≤ F none w * F none w := mul_self_nonneg _
    have h0 : 0 ≤ F (some 0) w * F (some 0) w := mul_self_nonneg _
    simp only [dotProduct, hc]
    linarith
  refine ⟨Quartet.matOpNormLe_submatrix hnorm _ torusIncl_injective,
    Matrix.vecMulVec (c none) (c none) + Matrix.vecMulVec (c (some 0)) (c (some 0)), ?_, ?_⟩
  · ext x z
    have h := congrFun (congrFun hF (some (x : K))) (some (z : K))
    rw [Matrix.mul_apply, sum_option_eq_punct] at h
    have hone : (1 : Matrix (Option K) (Option K) ℝ) (some (x : K)) (some (z : K)) =
        (1 : Matrix Kˣ Kˣ ℝ) x z := by
      by_cases hxz : x = z
      · subst hxz
        simp
      · rw [Matrix.one_apply_ne (fun h ↦ hxz (Units.ext (Option.some.inj h))),
          Matrix.one_apply_ne hxz]
    rw [hone] at h
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, torusIncl,
      Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply, hc] at h ⊢
    linarith
  · exact ((TraceDefect.vecMulVec _).add (TraceDefect.vecMulVec _)).mono
      (by linarith [hcol none, hcol (some 0)])

/-- The conference step `U` restricted to `Kˣ` has Gram defect at most `2`
(`U Uᵀ = U² = 1 - confRem` with `confRem` of rank two). -/
theorem gramDefect_confTorusOp (hq : Fintype.card K % 4 = 1) : GramDefect (confTorusOp K) 2 := by
  have h : Spectral.projU K * (Spectral.projU K)ᵀ = 1 := by
    rw [(Spectral.projU_isSymm hq).eq, Spectral.projU_mul_self hq]
  exact gramDefect_submatrix_of_orthogonal h

/-- The projective permutation matrix of a Möbius transformation. -/
def projPermMat (g : PGL(Fin 2, K)) : Matrix (Option K) (Option K) ℝ :=
  Matrix.of fun u v ↦ if Spectral.pgl2Act g v = u then 1 else 0

theorem projPermMat_mul_transpose (g : PGL(Fin 2, K)) :
    projPermMat g * (projPermMat g)ᵀ = 1 := by
  ext u u'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, projPermMat, Matrix.of_apply]
  have hinv : Spectral.pgl2Act g (Spectral.pgl2Act g⁻¹ u) = u := by
    rw [← Spectral.pgl2Act_mul, mul_inv_cancel, Spectral.pgl2Act_one]
  rw [Finset.sum_eq_single (Spectral.pgl2Act g⁻¹ u)]
  · rw [hinv]
    by_cases h : u = u'
    · subst h
      simp
    · rw [Matrix.one_apply_ne h]
      simp [h]
  · intro v _ hv
    have hne : Spectral.pgl2Act g v ≠ u := fun h ↦ hv (by
      rw [← h, ← Spectral.pgl2Act_mul, inv_mul_cancel, Spectral.pgl2Act_one])
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Every mark permutation restricted to `Kˣ` has Gram defect at most `2`. -/
theorem gramDefect_permTorusMat (π : Equiv.Perm (Fin 3)) : GramDefect (permTorusMat K π) 2 := by
  have h : permTorusMat K π =
      (projPermMat (Quartet.permPGL π)).submatrix (torusIncl K) (torusIncl K) := by
    ext x y
    simp only [permTorusMat, projPermMat, torusIncl, Matrix.of_apply, Matrix.submatrix_apply]
  rw [h]
  exact gramDefect_submatrix_of_orthogonal (projPermMat_mul_transpose _)

theorem maskVal_sq_of_ne_one (b₀ b₁ : Bool) {x : Kˣ} (hx : x ≠ 1) : maskVal K b₀ b₁ x ^ 2 = 1 := by
  have h0 : (quadraticChar K (x : K) : ℝ) ^ 2 = 1 := by
    exact_mod_cast quadraticChar_sq_one x.ne_zero
  have h1 : (quadraticChar K (1 - (x : K)) : ℝ) ^ 2 = 1 := by
    have hne : 1 - (x : K) ≠ 0 := sub_ne_zero.mpr fun h ↦ hx (Units.ext h.symm)
    exact_mod_cast quadraticChar_sq_one hne
  unfold maskVal
  rw [mul_pow]
  cases b₀ <;> cases b₁ <;>
    simp only [Bool.false_eq_true, ite_true, ite_false, one_pow, h0, h1, mul_one]

/-- Every Klein mask on `Kˣ` has Gram defect at most `1`: only `d₁` loses the point `x = 1`. -/
theorem gramDefect_maskMat (b₀ b₁ : Bool) : GramDefect (maskMat K b₀ b₁) 1 := by
  refine ⟨matOpNormLe_maskMat K b₀ b₁, Matrix.diagonal fun x ↦ 1 - maskVal K b₀ b₁ x ^ 2,
    ?_, ?_⟩
  · rw [maskMat, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one,
      Matrix.diagonal_sub]
    congr 1
    funext x
    ring
  · have hd (x : Kˣ) : 0 ≤ 1 - maskVal K b₀ b₁ x ^ 2 := by
      have h := AppendixAMellinStep.abs_maskVal_le_one (K := K) b₀ b₁ x
      nlinarith [abs_nonneg (maskVal K b₀ b₁ x), sq_abs (maskVal K b₀ b₁ x)]
    refine (TraceDefect.diagonal hd).mono ?_
    rw [Finset.sum_eq_single 1 (fun x _ hx ↦ by rw [maskVal_sq_of_ne_one b₀ b₁ hx, sub_self])
      (by simp)]
    nlinarith [sq_nonneg (maskVal K b₀ b₁ 1)]

theorem gramDefect_evalDetLetter (hq : Fintype.card K % 4 = 1) (l : DetLetter) :
    GramDefect (evalDetLetter K l) 2 := by
  cases l with
  | mask b₀ b₁ => exact (gramDefect_maskMat b₀ b₁).mono (by norm_num)
  | perm π => exact gramDefect_permTorusMat π
  | confStep => exact gramDefect_confTorusOp hq

/-- **Every deterministic preparation word is near-orthogonal**: a word of `n` masks,
permutations and conference steps has Gram defect at most `2 n`. -/
theorem gramDefect_evalOpenPath_det (hq : Fintype.card K % 4 = 1) (g : List DetLetter) :
    GramDefect (evalOpenPath K hq (g.map .det)) (2 * g.length) := by
  induction g with
  | nil => simpa [evalOpenPath] using (GramDefect.one (α := Kˣ))
  | cons l g ih =>
    rw [List.map_cons, evalOpenPath, List.length_cons, Nat.cast_succ, mul_add_one, add_comm]
    exact (gramDefect_evalDetLetter hq l).mul ih

end DetDefect

/-! ## Section 4: prepared columns and the trace-pairing bound -/

section Columns

variable {α : Type*} [Fintype α]

/-- The normalized pairing `|α|⁻¹ ∑ₓ u(x) v(x)`. -/
def npair (u v : α → ℝ) : ℝ := (Fintype.card α : ℝ)⁻¹ * ∑ x, u x * v x

theorem npair_comm (u v : α → ℝ) : npair u v = npair v u := by
  simp only [npair, mul_comm (u _)]

/-- Cauchy–Schwarz for the normalized pairing. -/
theorem abs_npair_le (u v : α → ℝ) : |npair u v| ≤ torusL2 u * torusL2 v := by
  simpa [npair] using AppendixAL2.abs_pairing_sub_le u 0 v

/-- The prepared column `√|α| · Q e_y`. Its normalized Euclidean norm is the Euclidean norm of
the column `Q e_y`, so it is at most one when `Q` is a contraction. -/
def prepCol (Q : Matrix α α ℝ) (y : α) : α → ℝ :=
  fun x ↦ Real.sqrt (Fintype.card α) * Q x y

theorem torusL2Sq_prepCol [Nonempty α] (Q : Matrix α α ℝ) (y : α) :
    torusL2Sq (prepCol Q y) = ∑ x, Q x y ^ 2 := by
  have hN : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  simp only [torusL2Sq, prepCol, mul_pow, Real.sq_sqrt hN.le, ← Finset.mul_sum]
  rw [← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul]

theorem torusL2_prepCol_le [Nonempty α] {Q : Matrix α α ℝ}
    (hQ : Quartet.matOpNormLe Q 1) (y : α) : torusL2 (prepCol Q y) ≤ 1 := by
  classical
  have hcol : Q *ᵥ Pi.single y 1 = fun x ↦ Q x y := by
    funext x
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have h := hQ.2 (Pi.single y 1)
  rw [hcol] at h
  have h1 : (Pi.single y 1 : α → ℝ) ⬝ᵥ Pi.single y 1 = 1 := by
    simp [dotProduct, Pi.single_apply]
  rw [h1, one_pow, mul_one] at h
  rw [torusL2, torusL2Sq_prepCol, ← Real.sqrt_one]
  refine Real.sqrt_le_sqrt ?_
  simpa [dotProduct, sq] using h

/-- **Column form of the conjugated trace**: `∑_y ⟨Q e_y, M Q e_y⟩ = Tr(Qᵀ M Q)`, with each
pairing written as a normalized pairing of prepared columns. -/
theorem sum_npair_prepCol [Nonempty α] (Q M : Matrix α α ℝ) :
    ∑ y, npair (prepCol Q y) (M *ᵥ prepCol Q y) = (Qᵀ * M * Q).trace := by
  have hN : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hs := Real.mul_self_sqrt hN.le
  have hcol (y : α) : npair (prepCol Q y) (M *ᵥ prepCol Q y) =
      ∑ x, ∑ z, Q x y * M x z * Q z y := by
    simp only [npair, prepCol, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
    calc (Fintype.card α : ℝ)⁻¹ * (Real.sqrt (Fintype.card α) * Q x y *
          (M x z * (Real.sqrt (Fintype.card α) * Q z y)))
        = (Fintype.card α : ℝ)⁻¹ * (Real.sqrt (Fintype.card α) * Real.sqrt (Fintype.card α)) *
            (Q x y * M x z * Q z y) := by ring
      _ = Q x y * M x z * Q z y := by rw [hs, inv_mul_cancel₀ hN.ne', one_mul]
  simp only [hcol, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm

/-- **Exact trace averaging.** If `Q Qᵀ = 1 - D`, the normalized trace of `M` is the average of
the pairings of the prepared columns with their images under `M`, plus `Tr(M D) / |α|`. -/
theorem trace_div_eq_avg_prepCol [Nonempty α] [DecidableEq α] {Q D : Matrix α α ℝ}
    (hQ : Q * Qᵀ = 1 - D) (M : Matrix α α ℝ) :
    M.trace / Fintype.card α =
      (Fintype.card α : ℝ)⁻¹ * ∑ y, npair (prepCol Q y) (M *ᵥ prepCol Q y) +
        (M * D).trace / Fintype.card α := by
  rw [sum_npair_prepCol, trace_transpose_mul_mul hQ]
  ring

/-- **The trace-pairing bound for prepared columns.** Let `Q` be a preparation of Gram defect
`δ` and `M` an operator of norm at most `C`. Suppose that for every `y` outside an excluded set
`Bad`, the prepared column `c_y` is within `ε₀` of a column `f y`, its image `M c_y` is within
`ε₁` of a column `g y`, and `|⟨f y, g y⟩| ≤ β`, all in the normalized Euclidean norm. Then
`|Tr M| / |α| ≤ |Bad| C / |α| + (C ε₀ + (1 + ε₀) ε₁ + β) + C δ / |α|`. -/
theorem abs_trace_div_le_of_columns [Nonempty α] [DecidableEq α] {M Q : Matrix α α ℝ}
    {C δ ε₀ ε₁ β : ℝ} (hM : Quartet.matOpNormLe M C) (hQ : GramDefect Q δ) (Bad : Finset α)
    (f g : α → α → ℝ) (hε₀ : 0 ≤ ε₀) (hε₁ : 0 ≤ ε₁) (hβ : 0 ≤ β)
    (hf : ∀ y ∉ Bad, torusL2 (prepCol Q y - f y) ≤ ε₀)
    (hg : ∀ y ∉ Bad, torusL2 (M *ᵥ prepCol Q y - g y) ≤ ε₁)
    (hpair : ∀ y ∉ Bad, |npair (f y) (g y)| ≤ β) :
    |M.trace / Fintype.card α| ≤
      Bad.card * C / Fintype.card α + (C * ε₀ + (1 + ε₀) * ε₁ + β) +
        C * δ / Fintype.card α := by
  obtain ⟨hQ1, D, hD, hδ⟩ := hQ
  have hN : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  set X := C * ε₀ + (1 + ε₀) * ε₁ + β with hX
  have hX0 : 0 ≤ X := by have := hM.1; positivity
  have hterm (y : α) : |npair (prepCol Q y) (M *ᵥ prepCol Q y)| ≤
      (if y ∈ Bad then C else 0) + X := by
    have hc := torusL2_prepCol_le hQ1 y
    have hMc : torusL2 (M *ᵥ prepCol Q y) ≤ C :=
      (torusL2_mulVec_le hM _).trans (by nlinarith [hM.1, torusL2_nonneg (prepCol Q y)])
    by_cases hy : y ∈ Bad
    · simp only [hy, ite_true]
      refine (abs_npair_le _ _).trans ?_
      nlinarith [torusL2_nonneg (prepCol Q y), torusL2_nonneg (M *ᵥ prepCol Q y)]
    · simp only [hy, ite_false, zero_add]
      have h1 := AppendixAL2.abs_pairing_sub_le (prepCol Q y) (f y) (M *ᵥ prepCol Q y)
      have h2 := AppendixAL2.abs_pairing_sub_le (M *ᵥ prepCol Q y) (g y) (f y)
      have hfn : torusL2 (f y) ≤ 1 + ε₀ := by
        have h := torusL2_add_le (prepCol Q y) (f y - prepCol Q y)
        rw [add_sub_cancel, torusL2_sub_comm] at h
        linarith [hf y hy]
      have e1 : npair (prepCol Q y) (M *ᵥ prepCol Q y) =
          (npair (prepCol Q y) (M *ᵥ prepCol Q y) - npair (f y) (M *ᵥ prepCol Q y)) +
            (npair (M *ᵥ prepCol Q y) (f y) - npair (g y) (f y)) + npair (f y) (g y) := by
        rw [npair_comm (M *ᵥ prepCol Q y), npair_comm (g y)]
        ring
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      refine add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (hpair y hy)
      · refine h1.trans ?_
        rw [mul_comm]
        exact mul_le_mul hMc (hf y hy) (torusL2_nonneg _) (by linarith [hM.1])
      · refine h2.trans ?_
        rw [mul_comm]
        exact mul_le_mul hfn (hg y hy) (torusL2_nonneg _) (by linarith)
  have hsum : |∑ y, npair (prepCol Q y) (M *ᵥ prepCol Q y)| ≤
      Bad.card * C + Fintype.card α * X := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun y _ ↦ hterm y).trans
      (le_of_eq ?_))
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
  rw [trace_div_eq_avg_prepCol hD M]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_inv, abs_of_pos hN, abs_div, abs_of_pos hN]
  have hDb := hδ M C hM
  calc (Fintype.card α : ℝ)⁻¹ * |∑ y, npair (prepCol Q y) (M *ᵥ prepCol Q y)| +
        |(M * D).trace| / Fintype.card α
      ≤ (Fintype.card α : ℝ)⁻¹ * (Bad.card * C + Fintype.card α * X) +
          C * δ / Fintype.card α := by
        gcongr
    _ = Bad.card * C / Fintype.card α + X + C * δ / Fintype.card α := by
        field_simp

end Columns

/-! ## Section 5: open paths and Euclidean sheaf columns -/

section OpenPathColumns

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- **Exact trace averaging for open paths.** If the preparation satisfies `Q Qᵀ = 1 - D`, the
normalized trace of `w` is the average over `y ∈ Kˣ` of the pairings of the prepared columns with
their images under `w`, plus `Tr(M(w) D) / (q - 1)`. -/
theorem openPathNormTrace_eq_avg_prepCol (hq : Fintype.card K % 4 = 1) (w : OpenPath)
    {Q D : Matrix Kˣ Kˣ ℝ} (hQ : Q * Qᵀ = 1 - D) :
    openPathNormTrace K hq w =
      (Fintype.card Kˣ : ℝ)⁻¹ *
          ∑ y, npair (prepCol Q y) (evalOpenPath K hq w *ᵥ prepCol Q y) +
        (evalOpenPath K hq w * D).trace / Fintype.card Kˣ :=
  trace_div_eq_avg_prepCol hQ _

/-- For an orthogonal preparation the averaging identity is exact. -/
theorem openPathNormTrace_eq_avg_prepCol_of_orthogonal (hq : Fintype.card K % 4 = 1)
    (w : OpenPath) {Q : Matrix Kˣ Kˣ ℝ} (hQ : Q * Qᵀ = 1) :
    openPathNormTrace K hq w =
      (Fintype.card Kˣ : ℝ)⁻¹ *
        ∑ y, npair (prepCol Q y) (evalOpenPath K hq w *ᵥ prepCol Q y) := by
  rw [openPathNormTrace_eq_avg_prepCol hq w (D := 0) (by simpa using hQ)]
  simp

/-- **Conjugating an open path by a deterministic preparation word.** For every deterministic
word `g` of length `n`, the normalized traces of `gᵀ M(w) g` and `M(w)` differ by at most
`2 n ‖w‖ / (q - 1)`. -/
theorem abs_normTrace_conj_det_sub_le (hq : Fintype.card K % 4 = 1) (w : OpenPath)
    (g : List DetLetter) :
    |((evalOpenPath K hq (g.map .det))ᵀ * evalOpenPath K hq w *
          evalOpenPath K hq (g.map .det)).trace / Fintype.card Kˣ -
        openPathNormTrace K hq w| ≤
      openPathNormBound w * (2 * g.length) / Fintype.card Kˣ := by
  have hN : (0 : ℝ) < Fintype.card Kˣ := Nat.cast_pos.mpr Fintype.card_pos
  rw [openPathNormTrace, ← sub_div, abs_div, abs_of_pos hN]
  exact div_le_div_of_nonneg_right (abs_trace_conj_sub_le (gramDefect_evalOpenPath_det hq g)
    (matOpNormLe_evalOpenPath_uncond hq w)) hN.le

/-- **Trace-pairing bound for an open path** (`paper.tex`, completion of the path estimate).
Let `Q` be a preparation of Gram defect `δ`. Suppose that for every `y ∈ Kˣ` outside `Bad`, the
prepared column is within `ε₀` of an initial column `f y`, its image under the path is within
`ε₁` of a terminal column `g y`, and `|⟨f y, g y⟩| ≤ β`, in the normalized Euclidean norm. Then
with `C = openPathNormBound w`,
`|ntr(w)| ≤ |Bad| C / (q - 1) + C ε₀ + (1 + ε₀) ε₁ + β + C δ / (q - 1)`. -/
theorem abs_openPathNormTrace_le_of_sheaf_columns (hq : Fintype.card K % 4 = 1) (w : OpenPath)
    {Q : Matrix Kˣ Kˣ ℝ} {δ ε₀ ε₁ β : ℝ} (hQ : GramDefect Q δ) (Bad : Finset Kˣ)
    (f g : Kˣ → Kˣ → ℝ) (hε₀ : 0 ≤ ε₀) (hε₁ : 0 ≤ ε₁) (hβ : 0 ≤ β)
    (hf : ∀ y ∉ Bad, torusL2 (prepCol Q y - f y) ≤ ε₀)
    (hg : ∀ y ∉ Bad, torusL2 (evalOpenPath K hq w *ᵥ prepCol Q y - g y) ≤ ε₁)
    (hpair : ∀ y ∉ Bad, |npair (f y) (g y)| ≤ β) :
    |openPathNormTrace K hq w| ≤
      Bad.card * openPathNormBound w / ((Fintype.card K : ℝ) - 1) +
        (openPathNormBound w * ε₀ + (1 + ε₀) * ε₁ + β) +
          openPathNormBound w * δ / ((Fintype.card K : ℝ) - 1) := by
  rw [← card_units_real hq]
  exact abs_trace_div_le_of_columns (matOpNormLe_evalOpenPath_uncond hq w) hQ Bad f g hε₀ hε₁ hβ
    hf hg hpair

section Stages

open AlgebraicGeometry LegendreSheaf

variable {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)] (ι : PadicAlgCl l →+* ℂ)

/-- **Trace-pairing bound from Euclidean stages.** The columns of
`abs_openPathNormTrace_le_of_sheaf_columns` may be the real traces of Euclidean stages on
`Y = 𝔸¹ \ {0, 1}`: an initial stage `F y` approximating the prepared column within `ε₀`, and a
terminal stage `G y` approximating its image under the path within `ε₁` (for example from
`L2Stage.chain`). The pairing bound `β` on their real traces is a hypothesis. -/
theorem abs_openPathNormTrace_le_of_l2Stage_columns (hq : Fintype.card K % 4 = 1)
    (w : OpenPath) {Q : Matrix Kˣ Kˣ ℝ} {δ ε₀ ε₁ β : ℝ} (hQ : GramDefect Q δ)
    (Bad : Finset Kˣ) (F G : Kˣ → WeilSheaf K l (legendreBase K)) (wF wG : Kˣ → ℝ)
    (rF rG : Kˣ → ℕ) (hε₀ : 0 ≤ ε₀) (hε₁ : 0 ≤ ε₁) (hβ : 0 ≤ β)
    (pF : ∀ y ∉ Bad, L2Stage ι (F y) (wF y) (rF y) (prepCol Q y) ε₀)
    (pG : ∀ y ∉ Bad,
      L2Stage ι (G y) (wG y) (rG y) (evalOpenPath K hq w *ᵥ prepCol Q y) ε₁)
    (hpair : ∀ y ∉ Bad, |npair (realTrace ι (F y)) (realTrace ι (G y))| ≤ β) :
    |openPathNormTrace K hq w| ≤
      Bad.card * openPathNormBound w / ((Fintype.card K : ℝ) - 1) +
        (openPathNormBound w * ε₀ + (1 + ε₀) * ε₁ + β) +
          openPathNormBound w * δ / ((Fintype.card K : ℝ) - 1) := by
  refine abs_openPathNormTrace_le_of_sheaf_columns hq w hQ Bad (fun y ↦ realTrace ι (F y))
    (fun y ↦ realTrace ι (G y)) hε₀ hε₁ hβ (fun y hy ↦ ?_) (fun y hy ↦ ?_) hpair
  · rw [torusL2_sub_comm]
    exact (pF y hy).approx
  · rw [torusL2_sub_comm]
    exact (pG y hy).approx

/-- **Conference chains: the column error is supplied by `L2Stage.chain`.** For the chain path
`w = U g₁ ⋯ U gₘ` with mask-and-permutation gaps and a class `P` closed under the chain steps, if
the prepared columns (off `Bad`) are approximated within `ε₀` by stages in `P` of weight `0` and
rank `r`, then the terminal stages exist with error `ε₁ = ε₀ + 4 (3^m - 1) r / √(q - 1)`, and the
trace bound holds whenever every such terminal stage pairs with the initial one to at most `β`.
The pairing hypothesis (nonisomorphic simple columns, Euler formula and weights) is not proved
here, and neither is `MCClosed`. -/
theorem abs_openPathNormTrace_chainPath_le [Fact (ringChar K ≠ 2)]
    (hq : Fintype.card K % 4 = 1) {ψ : AddChar K (PadicAlgCl l)} (hψ : ψ ≠ 1)
    {P : WeilSheaf K l (legendreBase K) → Prop} (hC : MCClosed ι ψ P) (gs : List (List DetLetter))
    (hgs : ∀ g ∈ gs, AppendixAS3.IsMaskPermWord g)
    {Q : Matrix Kˣ Kˣ ℝ} {δ ε₀ β : ℝ} (hQ : GramDefect Q δ) (Bad : Finset Kˣ)
    (F : Kˣ → WeilSheaf K l (legendreBase K)) (r : ℕ) (hε₀ : 0 ≤ ε₀) (hβ : 0 ≤ β)
    (hP : ∀ y ∉ Bad, P (F y)) (pF : ∀ y ∉ Bad, L2Stage ι (F y) 0 r (prepCol Q y) ε₀)
    (hpair : ∀ y ∉ Bad, ∀ (G : WeilSheaf K l (legendreBase K)) (r' : ℕ), P G →
      r' ≤ 3 ^ gs.length * r →
      L2Stage ι G 0 r' (evalOpenPath K hq (chainPath gs) *ᵥ prepCol Q y)
        (ε₀ + 4 * ((3 : ℝ) ^ gs.length - 1) * r / Real.sqrt (Fintype.card Kˣ)) →
      |npair (realTrace ι (F y)) (realTrace ι G)| ≤ β) :
    |openPathNormTrace K hq (chainPath gs)| ≤
      Bad.card * openPathNormBound (chainPath gs) / ((Fintype.card K : ℝ) - 1) +
        (openPathNormBound (chainPath gs) * ε₀ +
          (1 + ε₀) * (ε₀ + 4 * ((3 : ℝ) ^ gs.length - 1) * r / Real.sqrt (Fintype.card Kˣ)) +
            β) +
          openPathNormBound (chainPath gs) * δ / ((Fintype.card K : ℝ) - 1) := by
  classical
  set ε₁ := ε₀ + 4 * ((3 : ℝ) ^ gs.length - 1) * r / Real.sqrt (Fintype.card Kˣ) with hε₁def
  have hε₁ : 0 ≤ ε₁ := by
    have h3 : (1 : ℝ) ≤ 3 ^ gs.length := one_le_pow₀ (by norm_num)
    have : 0 ≤ 4 * ((3 : ℝ) ^ gs.length - 1) * r / Real.sqrt (Fintype.card Kˣ) := by
      have : 0 ≤ (3 : ℝ) ^ gs.length - 1 := by linarith
      positivity
    linarith
  have hch : ∀ y ∉ Bad, ∃ (G : WeilSheaf K l (legendreBase K)) (r' : ℕ), P G ∧
      r' ≤ 3 ^ gs.length * r ∧
        L2Stage ι G 0 r' (evalOpenPath K hq (chainPath gs) *ᵥ prepCol Q y) ε₁ :=
    fun y hy ↦ L2Stage.chain hq hψ hC gs hgs (hP y hy) (pF y hy)
  let g : Kˣ → Kˣ → ℝ := fun y ↦
    if h : y ∈ Bad then 0 else realTrace ι (hch y h).choose
  refine abs_openPathNormTrace_le_of_sheaf_columns hq (chainPath gs) hQ Bad
    (fun y ↦ realTrace ι (F y)) g hε₀ hε₁ hβ (fun y hy ↦ ?_) (fun y hy ↦ ?_) (fun y hy ↦ ?_)
  · rw [torusL2_sub_comm]
    exact (pF y hy).approx
  · obtain ⟨r', -, -, p⟩ := (hch y hy).choose_spec
    simp only [g, hy, dite_false]
    rw [torusL2_sub_comm]
    exact p.approx
  · obtain ⟨r', hPG, hr', p⟩ := (hch y hy).choose_spec
    simp only [g, hy, dite_false]
    exact hpair y hy _ r' hPG hr' p

end Stages

end OpenPathColumns

/-! ## Section 6: boundary stalks and the Euclidean `E_{a,b}` step -/

section Boundary

variable {α : Type*} [Fintype α]

/-- A vector supported on `S` with entries at most `ρ` has Euclidean norm at most `√|S| ρ`. -/
theorem vecNorm_le_of_supported (S : Finset α) {u : α → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hS : ∀ x ∉ S, u x = 0) (hu : ∀ x ∈ S, |u x| ≤ ρ) :
    vecNorm u ≤ Real.sqrt S.card * ρ := by
  have hsum : u ⬝ᵥ u ≤ S.card * ρ ^ 2 := by
    rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ by
      rw [hS x hx, mul_zero]]
    calc ∑ x ∈ S, u x * u x ≤ ∑ _x ∈ S, ρ ^ 2 := Finset.sum_le_sum fun x hx ↦ by
          rw [← sq, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hu x hx) 2
      _ = S.card * ρ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [vecNorm, ← Real.sqrt_sq hρ, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.sqrt_le_sqrt hsum

/-- **Boundary-stalk restoration** (`paper.tex`, completion of the path estimate). Changing a
column on a set `S` of `b` points by at most `ρ` at each changes its normalized Euclidean norm
by at most `√b ρ / √|α|`; for a trace column on `Kˣ` with `ρ = r`, this is `√b r / √(q - 1)`. -/
theorem torusL2_le_of_supported (S : Finset α) {u : α → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hS : ∀ x ∉ S, u x = 0) (hu : ∀ x ∈ S, |u x| ≤ ρ) :
    torusL2 u ≤ Real.sqrt S.card * ρ / Real.sqrt (Fintype.card α) := by
  rw [torusL2_eq]
  exact div_le_div_of_nonneg_right (vecNorm_le_of_supported S hρ hS hu) (Real.sqrt_nonneg _)

/-- Replacing a column `s` by `s'`, equal to it off `S` and within `ρ` of it on `S`, costs at most
`√|S| ρ / √|α|` in the distance to any `v`. -/
theorem torusL2_restore_sub_le (S : Finset α) {s s' v : α → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hS : ∀ x ∉ S, s' x = s x) (hu : ∀ x ∈ S, |s' x - s x| ≤ ρ) :
    torusL2 (s' - v) ≤
      torusL2 (s - v) + Real.sqrt S.card * ρ / Real.sqrt (Fintype.card α) := by
  have h := torusL2_add_le (s - v) (s' - s)
  rw [sub_add_sub_cancel', add_comm] at h
  rw [add_comm (torusL2 (s - v))]
  refine h.trans (add_le_add (torusL2_le_of_supported S hρ (fun x hx ↦ ?_) fun x hx ↦ ?_) le_rfl)
  · simp [hS x hx]
  · simpa using hu x hx

/-- **One Euclidean step.** For an operator `A` of norm at most `c`, the distance from a new
column `s'` to `A v` is at most the step error `‖s' - A s‖` plus `c` times the incoming error. -/
theorem torusL2_step_sub_le {A : Matrix α α ℝ} {c : ℝ} (hA : Quartet.matOpNormLe A c)
    (s s' v : α → ℝ) :
    torusL2 (s' - A *ᵥ v) ≤ torusL2 (s' - A *ᵥ s) + c * torusL2 (s - v) := by
  have h := torusL2_add_le (s' - A *ᵥ s) (A *ᵥ (s - v))
  have hA' := torusL2_mulVec_le hA (s - v)
  rw [Matrix.mulVec_sub, sub_add_sub_cancel] at h
  rw [Matrix.mulVec_sub] at hA'
  exact h.trans (add_le_add le_rfl hA')

end Boundary

section MellinStep

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- **The `E_{a,b}` step with boundary restoration, on vectors.** If `s` is within `ε` of `v`,
and `s'` differs from `E_{a,b} s` only on a set `S` of punctures, by at most `ρ` there, then `s'`
is within `(a + 1)(b + 1) ε + √|S| ρ / √(q - 1)` of `E_{a,b} v`. -/
theorem torusL2_mellin_restore_sub_le (hq : Fintype.card K % 4 = 1) (a b : ℕ)
    (S : Finset Kˣ) {s s' v : Kˣ → ℝ} {ε ρ : ℝ} (hρ : 0 ≤ ρ) (hs : torusL2 (s - v) ≤ ε)
    (hS : ∀ x ∉ S, s' x = (mellinOp K hq a b *ᵥ s) x)
    (hu : ∀ x ∈ S, |s' x - (mellinOp K hq a b *ᵥ s) x| ≤ ρ) :
    torusL2 (s' - mellinOp K hq a b *ᵥ v) ≤
      ((a : ℝ) + 1) * ((b : ℝ) + 1) * ε +
        Real.sqrt S.card * ρ / Real.sqrt (Fintype.card Kˣ) := by
  refine (torusL2_restore_sub_le S hρ hS hu).trans (add_le_add ?_ le_rfl)
  rw [← Matrix.mulVec_sub]
  exact (torusL2_mellinOp_mulVec_le hq a b _).trans
    (mul_le_mul_of_nonneg_left hs (by positivity))

open AlgebraicGeometry MellinMultConv in
/-- **The geometric `E_{a,b}` step with boundary restoration**, for every `(a, b)`. Let `F` be a
Euclidean stage approximating `v` within `ε`, and `A` a kernel sheaf whose trace function is the
kernel of `E_{a,b}`. If a column `s'` (for example the real trace of a middle extension of the
output) agrees with the real trace of `A ⋆ j_! F` off a set `S` of punctures and is within `ρ` of
it on `S`, then `s'` is within `(a + 1)(b + 1) ε + √|S| ρ / √(q - 1)` of `E_{a,b} v`. The
convolution itself adds no error. -/
theorem l2Stage_mellin_restore_sub_le {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)]
    (ι : PadicAlgCl l →+* ℂ) (hq : Fintype.card K % 4 = 1) (a b : ℕ)
    {F : WeilSheaf K l (LegendreSheaf.legendreBase K)} {w : ℝ} {r : ℕ} {v : Kˣ → ℝ} {ε : ℝ}
    (p : L2Stage ι F w r v ε) (A : Kernel K l)
    (hA : MellinMultConv.trace ι A.extend =
      fun z ↦ (AppendixASheaf.mellinKernel K hq a b z : ℂ))
    (S : Finset Kˣ) {s' : Kˣ → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hS : ∀ x ∉ S, s' x = realTraceGm ι (multConv A (fromParameter K F p.lisse).extend) x)
    (hu : ∀ x ∈ S,
      |s' x - realTraceGm ι (multConv A (fromParameter K F p.lisse).extend) x| ≤ ρ) :
    torusL2 (s' - mellinOp K hq a b *ᵥ v) ≤
      ((a : ℝ) + 1) * ((b : ℝ) + 1) * ε +
        Real.sqrt S.card * ρ / Real.sqrt (Fintype.card Kˣ) :=
  (torusL2_restore_sub_le S hρ hS hu).trans
    (add_le_add (l2Stage_mellin_sub_le ι hq a b p A hA) le_rfl)

end MellinStep

/-! ## Section 7: the Mellin transform of the kernel of `E_{a,b}` -/

section MellinTransform

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem chiC_inv : (chiC K)⁻¹ = chiC K := inv_eq_of_mul_eq_one_right chiC_mul_self

theorem re_mellinSignedSum_inv (hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) :
    (Paley.mellinSignedSum K hq η⁻¹).re = (Paley.mellinSignedSum K hq η).re := by
  rw [mellinSignedSum_eq_sum_units, mellinSignedSum_eq_sum_units, ← Complex.conj_re, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [map_mul, Complex.conj_ofReal, mulChar_conj_eq_inv η⁻¹ t.ne_zero, MulChar.inv_apply',
    inv_inv]

/-- The multiplier of `E_{a,b}` is invariant under `η ↦ η⁻¹`. -/
theorem mellinMult_inv (hq : Fintype.card K % 4 = 1) (a b : ℕ) (η : MulChar K ℂ) :
    mellinMult K hq a b η⁻¹ = mellinMult K hq a b η := by
  have h : η⁻¹ * chiC K = (η * chiC K)⁻¹ := by rw [mul_inv, chiC_inv]
  simp only [mellinMult]
  rw [h, re_mellinSignedSum_inv, re_mellinSignedSum_inv]

/-- The kernel of `E_{a,b}` is the inverse Mellin transform of its multiplier, with no real part
needed: the complex inverse transform is already real. -/
theorem ofReal_mellinKernel (hq : Fintype.card K % 4 = 1) (a b : ℕ) (t : Kˣ) :
    let _ : Fintype (MulChar K ℂ) := mulCharFintype K
    (AppendixASheaf.mellinKernel K hq a b t : ℂ) =
      (Fintype.card Kˣ : ℂ)⁻¹ * ∑ ψ : MulChar K ℂ, (mellinMult K hq a b ψ : ℂ) * ψ (t : K) := by
  intro _
  set z : ℂ := (Fintype.card Kˣ : ℂ)⁻¹ *
    ∑ ψ : MulChar K ℂ, (mellinMult K hq a b ψ : ℂ) * ψ (t : K) with hz
  have hconj : starRingEnd ℂ z = z := by
    rw [hz, map_mul, map_inv₀, map_natCast, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.inv _) _ _ fun ψ ↦ ?_
    rw [map_mul, Complex.conj_ofReal, mulChar_conj_eq_inv ψ t.ne_zero, Equiv.inv_apply,
      mellinMult_inv, MulChar.inv_apply']
  have h := Complex.conj_eq_iff_re.mp hconj
  unfold AppendixASheaf.mellinKernel
  exact h

/-- **The Mellin transform of the kernel of `E_{a,b}` is its multiplier**: for every character
`η`, `∑_{t ∈ Kˣ} η(t) k_{a,b}(t) = U_a(h₀(η) / 2) U_b(h₁(η) / 2)`, where
`h₀(η) = Re h(η)` and `h₁(η) = Re h(η χ)`. So `E_{a,b}` acts on the character `η` by this
eigenvalue, which has modulus at most `(a + 1)(b + 1)` (`abs_mellinMult_le`). -/
theorem sum_mulChar_mellinKernel (hq : Fintype.card K % 4 = 1) (a b : ℕ) (η : MulChar K ℂ) :
    ∑ t : Kˣ, η (t : K) * (AppendixASheaf.mellinKernel K hq a b t : ℂ) =
      mellinMult K hq a b η := by
  classical
  let _ : Fintype (MulChar K ℂ) := mulCharFintype K
  have hN : (Fintype.card Kˣ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hinner (ψ : MulChar K ℂ) : ∑ t : Kˣ, η (t : K) * ψ (t : K) =
      if ψ = η⁻¹ then (Fintype.card Kˣ : ℂ) else 0 := by
    have he : ∀ t : Kˣ, η (t : K) * ψ (t : K) = (η * ψ) (t : K) := fun t ↦ by
      rw [MulChar.coeToFun_mul, Pi.mul_apply]
    simp_rw [he]
    by_cases h : ψ = η⁻¹
    · simp only [h, ite_true, mul_inv_cancel]
      simp
    · simp only [h, ite_false]
      refine sum_units_mulChar_eq_zero fun h1 ↦ h ?_
      exact (eq_inv_of_mul_eq_one_right h1)
  simp_rw [ofReal_mellinKernel hq a b]
  calc ∑ t : Kˣ, η (t : K) * ((Fintype.card Kˣ : ℂ)⁻¹ *
        ∑ ψ : MulChar K ℂ, (mellinMult K hq a b ψ : ℂ) * ψ (t : K))
      = (Fintype.card Kˣ : ℂ)⁻¹ * ∑ ψ : MulChar K ℂ, (mellinMult K hq a b ψ : ℂ) *
          ∑ t : Kˣ, η (t : K) * ψ (t : K) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ψ _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
    _ = (Fintype.card Kˣ : ℂ)⁻¹ * ((mellinMult K hq a b η⁻¹ : ℂ) * Fintype.card Kˣ) := by
        simp_rw [hinner, mul_ite, mul_zero]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ = mellinMult K hq a b η := by
        rw [mellinMult_inv]
        field_simp

end MellinTransform

/-! ## Section 8: concrete multi-step consequences -/

section Examples

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- Every deterministic word is a contraction of the normalized Euclidean norm. -/
theorem torusL2_evalOpenPath_det_mulVec_le (hq : Fintype.card K % 4 = 1) (g : List DetLetter)
    (v : Kˣ → ℝ) : torusL2 (evalOpenPath K hq (g.map .det) *ᵥ v) ≤ torusL2 v := by
  have h := torusL2_mulVec_le (matOpNormLe_evalOpenPath_uncond hq (g.map .det)) v
  rwa [openPathNormBound_map_det, one_mul] at h

/-- `[d₀, E_{a,b}, d₀, E_{c,d}]` has the trace of `[E_{b,a}, E_{c,d}]`. -/
theorem openPathNormTrace_d0_mellin_d0_mellin (hq : Fintype.card K % 4 = 1) (a b c d : ℕ) :
    openPathNormTrace K hq [.det (.mask true false), .mellin a b, .det (.mask true false),
      .mellin c d] = openPathNormTrace K hq [.mellin b a, .mellin c d] := by
  simp only [openPathNormTrace, evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_one]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, d0_mellinOp_d0]

/-- `[R_j, E_{a,b}, R_j, E_{c,d}]` has the trace of `[E_{a,b}, E_{c,d}]`. -/
theorem openPathNormTrace_Rj_mellin_Rj_mellin (hq : Fintype.card K % 4 = 1) (a b c d : ℕ) :
    openPathNormTrace K hq [.det (.perm permRj), .mellin a b, .det (.perm permRj),
      .mellin c d] = openPathNormTrace K hq [.mellin a b, .mellin c d] := by
  simp only [openPathNormTrace, evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_one]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Rj_mellinOp_Rj]

/-- Mellin letters can be reordered anywhere in a path. -/
theorem evalOpenPath_mellin_swap (hq : Fintype.card K % 4 = 1) (a b c d : ℕ)
    (w₁ w₂ : OpenPath) :
    evalOpenPath K hq (w₁ ++ .mellin a b :: .mellin c d :: w₂) =
      evalOpenPath K hq (w₁ ++ .mellin c d :: .mellin a b :: w₂) := by
  simp only [evalOpenPath_append, evalOpenPath, evalOpenLetter, ← Matrix.mul_assoc,
    mellinOp_mul_comm hq a b c d]

/-- A preparation word `U d₁ R_r` has Gram defect at most `6`, so conjugating any open path by it
changes the normalized trace by at most `6 ‖w‖ / (q - 1)`. -/
theorem abs_normTrace_conj_conf_d1_Rr_sub_le (hq : Fintype.card K % 4 = 1) (w : OpenPath) :
    let Q := evalOpenPath K hq [.det .confStep, .det (.mask false true), .det (.perm permRr)]
    |(Qᵀ * evalOpenPath K hq w * Q).trace / Fintype.card Kˣ - openPathNormTrace K hq w| ≤
      openPathNormBound w * 6 / Fintype.card Kˣ := by
  intro Q
  have h := abs_normTrace_conj_det_sub_le hq w [.confStep, .mask false true, .perm permRr]
  norm_num at h
  exact h

end Examples

end Paley.Arithmetic.AppendixAColumnL2
