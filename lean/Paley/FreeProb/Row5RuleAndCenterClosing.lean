/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Row5PunctureAndRuleCombinatorics
public import Paley.FreeProb.Row5DetAndAltOpenPaths
import all Paley.Spectral.ProjectiveChart
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Tactic

/-!
# Row 5: Chebyshev reduction and mark conjugation on the full torus

, toward `lem:rule` and `lem:center` (the manuscript lines
1215–1335). It builds on the puncture calculus of `Row5PunctureAndRuleCombinatorics` (`RemBound`,
`confTorusOp_mul_self`, `maskMat_mul_maskMat`, `permTorusMat_mul_permTorusMat`) and on the zero
extension `torusExt` of `Row5DetAndAltOpenPaths`.

* Section 1 (`Spectral`): for a real symmetric contraction `C` and `|p| ≤ M` on `[-1, 1]`,
 `‖p(C)‖ ≤ M` (`matOpNormLe_aeval_of_symm`, by the spectral theorem); hence
 `‖U_n(C)‖ ≤ n + 1` (`matOpNormLe_chebU`). The perturbed Chebyshev recursion
 `E_{k+2} = 2 C E_{k+1} - E_k + G_k`, `E₀ = E₁ = 0`, has the solution
 `E_{k+1} = ∑_{j<k} U_{k-1-j}(C) G_j` (`eq_sum_chebU_of_recursion`), so remainders of weight
 `w` in `G` give a remainder of weight `w k²` in `E_k` (`remBound_of_chebRecursion`), not an
 exponential one.
* Section 2 (`ChebTorus`): with `d₀ = maskMat true false`, `U = confTorusOp`,
 `Q₊ = torusSqProj`, the matrix `C = (d₀ U + U d₀) / 2` is a symmetric contraction commuting
 with `d₀` and `Q₊`, and `torusExt (p(sqChartU)) = Q₊ p(C) Q₊` for every polynomial `p`
 (`torusExt_aeval_sqChartU`). Since `(U d₀)(d₀ U) = 1 - confRem` and
 `(d₀ U)(U d₀) = 1 - d₀ confRem d₀`, the defect `2 T_k(C) - (d₀ U)^k - (U d₀)^k` satisfies the
 perturbed recursion with forcing of weight `4`. Result (`remBound_torusExt_chebT`):
 `torusExt (T_k(sqChartU)) = Q₊ U (d₀ U)^{k-1} Q₊` (`Q₊` for `k = 0`) up to `RemBound (2 k²)`,
 on the whole square chart. As an open-path lift (`chebT_lift_with_remainder`): the
 deterministic combination `chebCombo k` has weight one and complexity `2 k + 2`; in trace form
 the error is at most `2 k² ‖A‖ ‖B‖ / (q - 1)` (`abs_normTrace_chebT_sub_le`).
* Section 3 (`MarkAction`): `R_r` (`r = swap 1 2`) acts as `x ↦ 1 - x` (`pgl2Act_permR_some`);
 the six mark permutations are `1, j, r, j r, r j, j r j` (`perm_fin_three_cases`), acting on
 the torus by `x ↦ x, 1/x, 1 - x, 1/(1 - x), 1 - 1/x, x/(x - 1)`. **Mask commutation is exact on
 `Kˣ` for every `π`** (`permTorusMat_mul_maskMat`):
 `R_π d₀^{b₀} d₁^{b₁} = d₀^{b₀'} d₁^{b₁'} R_π`, with `(b₀', b₁') = maskPermB π (b₀, b₁)`, namely
 `(b₀ ⊕ b₁, b₁)` for `j`, `(b₁, b₀)` for `r`, `(b₀ ⊕ b₁, b₀)` for `j r`, `(b₁, b₀ ⊕ b₁)` for
 `r j` and `(b₀, b₀ ⊕ b₁)` for `j r j`. A column whose image is a puncture is zero on both sides,
 and the only point where `d₁` vanishes, `x = 1`, is fixed exactly by `1` and `j`. Conjugation
 `R_π m R_{π⁻¹}` therefore equals `m' (1 - permRem π π⁻¹)`, within `RemBound 2` of `m'`
 (`remBound_permTorusMat_maskMat_conj`). For the conference step,
 `R_r² = 1 - E₁` and `R_r U R_r = (1 - E₁) U (1 - E₁)` exactly (`permR_mul_permR`,
 `permR_confTorusOp_permR`), where `E₁ = unitPunct` is the point `x = 1` sent to the puncture
 `0`; so `R_r U R_r = U` up to `RemBound 2`. With the exact `R_j` relations of
 `Row5PunctureAndRuleCombinatorics`, the conjugation of `U` by the composite permutations
 follows through `permTorusMat_mul_permTorusMat` at the cost of further `permRem` remainders;
 that bookkeeping is not stated here.

What is not proved here. Neither `Row5CenteringAndRule.CenteredOpenPathLiftStmt` (`lem:center`)
nor a reduction of `Row5CenteringAndRule.DetWordRuleStmt` (`lem:rule`) to a statement about
non-retained paths is proved. Both need the combinatorial identity that the retained terms of
the expansion of `w(P, s)` (permutation `g ∈ {1, j}` after moving permutations right, no `d₁`
mask) sum to `detExpOfInner detInnerExp w`, where `detInnerExp` counts reduced words in the free
product of four involutions (the tree model). The Chebyshev reduction of Section 2 is the
analytic half of that identity: it identifies each retained word `Q₊ U (d₀ U)^{m-1} Q₊` with
`T_m(s)`, up to `RemBound (2 m²)`. The counting half — that the `12^k` pair choices of the tree
model match the signed `S₃` expansion of the `k` copies of
`P = ((1/6) ∑_π sgn(π) D₊ R_π D₊)|_{Q_q}` term by term — is not formalized. The lift for
`lem:center` would further need that every non-retained gap leaves the pair stabilizer in the
sense of `isOutsidePairStabGap` (a statement about `detNormalForm`), and that the cancellation
against `E_s` is exact up to puncture remainders.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Row5RuleAndCenterClosing

open Paley Paley.Arithmetic.AppendixAAdmissible Paley.FreeProb.Row5PunctureAndRuleCombinatorics
open Paley.FreeProb.Row5DetAndAltOpenPaths Paley.FreeProb.Row5SineSpaceModel
open Polynomial
open scoped Matrix

/-! ## Section 1: polynomial calculus of symmetric contractions -/

section Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem dotProduct_mulVec_orth {O : Matrix ι ι ℝ} (hO : Oᵀ * O = 1) (v : ι → ℝ) :
    (O *ᵥ v) ⬝ᵥ (O *ᵥ v) = v ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hO,
    Matrix.one_mulVec]

theorem matOpNormLe_of_orth {O : Matrix ι ι ℝ} (hO : Oᵀ * O = 1) : Quartet.matOpNormLe O 1 :=
  ⟨zero_le_one, fun v => by rw [dotProduct_mulVec_orth hO, one_pow, one_mul]⟩

omit [Fintype ι] [DecidableEq ι] in
theorem isHermitian_of_transpose_eq {C : Matrix ι ι ℝ} (hC : Cᵀ = C) : C.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hC]

theorem abs_eigenvalues_le_one {C : Matrix ι ι ℝ} (hC : C.IsHermitian)
    (h1 : Quartet.matOpNormLe C 1) (i : ι) : |hC.eigenvalues i| ≤ 1 := by
  set v : ι → ℝ := ⇑(hC.eigenvectorBasis i)
  have hv : C *ᵥ v = hC.eigenvalues i • v := by
    simpa [v] using hC.mulVec_eigenvectorBasis i
  have hvv : v ⬝ᵥ v = 1 := by
    have h := (hC.eigenvectorBasis).orthonormal.1 i
    rw [EuclideanSpace.norm_eq] at h
    have h2 : ∑ x, ‖(hC.eigenvectorBasis i) x‖ ^ 2 = 1 := by
      rw [Real.sqrt_eq_one] at h
      exact h
    simpa [v, dotProduct, Real.norm_eq_abs, sq_abs, sq] using h2
  have h := h1.2 v
  rw [hv, smul_dotProduct, dotProduct_smul, hvv, smul_eq_mul, smul_eq_mul] at h
  rw [abs_le_one_iff_mul_self_le_one]
  nlinarith

theorem aeval_eq_conj_diagonal {C : Matrix ι ι ℝ} (hH : C.IsHermitian) (p : ℝ[X]) :
    aeval C p = (hH.eigenvectorUnitary : Matrix ι ι ℝ) *
      Matrix.diagonal (fun i => p.eval (hH.eigenvalues i)) *
        (hH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  have hspec := hH.spectral_theorem
  conv_lhs => rw [hspec]
  rw [aeval_algHom_apply, Unitary.conjStarAlgAut_apply]
  have h := aeval_algHom_apply (Matrix.diagonalAlgHom ℝ : (ι → ℝ) →ₐ[ℝ] Matrix ι ι ℝ)
    (RCLike.ofReal ∘ hH.eigenvalues) p
  simp only [Matrix.diagonalAlgHom_apply] at h
  rw [h, aeval_pi_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  simp only [coe_aeval_eq_eval, Function.comp_apply, RCLike.ofReal_real_eq_id, id]

/-- **Spectral bound.** If `C` is a real symmetric contraction and `|p| ≤ M` on `[-1, 1]`, then
`‖p(C)‖ ≤ M`. -/
theorem matOpNormLe_aeval_of_symm {C : Matrix ι ι ℝ} (hC : Cᵀ = C)
    (h1 : Quartet.matOpNormLe C 1) (p : ℝ[X]) {M : ℝ} (hM : 0 ≤ M)
    (hp : ∀ x : ℝ, |x| ≤ 1 → |p.eval x| ≤ M) :
    Quartet.matOpNormLe (aeval C p) M := by
  have hH := isHermitian_of_transpose_eq hC
  rw [aeval_eq_conj_diagonal hH]
  set u : Matrix ι ι ℝ := (hH.eigenvectorUnitary : Matrix ι ι ℝ)
  have hstar : star u = uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hu1 : uᵀ * u = 1 := by
    rw [← hstar]; exact Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hu2 : (uᵀ)ᵀ * uᵀ = 1 := by
    rw [Matrix.transpose_transpose, ← hstar]; exact Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hD : Quartet.matOpNormLe (Matrix.diagonal fun i => p.eval (hH.eigenvalues i)) M :=
    Quartet.matOpNormLe_diagonal hM fun i => hp _ (abs_eigenvalues_le_one hH h1 i)
  simpa using Quartet.matOpNormLe_mul (Quartet.matOpNormLe_mul (matOpNormLe_of_orth hu1) hD)
    (matOpNormLe_of_orth hu2)

/-- `|U_n(x)| ≤ n + 1` on `[-1, 1]`, from `U_{n+1} = x U_n + T_{n+1}` and `|T_m| ≤ 1`. -/
theorem abs_eval_U_le (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |(Chebyshev.U ℝ (n : ℤ)).eval x| ≤ n + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Chebyshev.U_eq_X_mul_U_add_T ℝ (n : ℤ)
    have hT := Chebyshev.abs_eval_T_real_le_one ((n : ℤ) + 1) hx
    rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring, h, eval_add, eval_mul,
      eval_X]
    calc |x * (Chebyshev.U ℝ (n : ℤ)).eval x + (Chebyshev.T ℝ ((n : ℤ) + 1)).eval x|
        ≤ |x| * |(Chebyshev.U ℝ (n : ℤ)).eval x| + 1 := by
          rw [← abs_mul]; exact (abs_add_le _ _).trans (by linarith)
      _ ≤ 1 * (n + 1) + 1 := by
          gcongr
      _ = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring

/-- `‖U_n(C)‖ ≤ n + 1` for a real symmetric contraction `C`. -/
theorem matOpNormLe_chebU {C : Matrix ι ι ℝ} (hC : Cᵀ = C) (h1 : Quartet.matOpNormLe C 1)
    (n : ℕ) : Quartet.matOpNormLe (aeval C (Chebyshev.U ℝ (n : ℤ))) (n + 1) :=
  matOpNormLe_aeval_of_symm hC h1 _ (by positivity) fun _ hx => abs_eval_U_le n hx

omit [DecidableEq ι] in
theorem remBound_sum {α : Type*} (s : Finset α) (f : α → Matrix ι ι ℝ) (g : α → ℝ)
    (h : ∀ j ∈ s, RemBound (f j) (g j)) : RemBound (∑ j ∈ s, f j) (∑ j ∈ s, g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (remBound_zero (ι := ι))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

omit [DecidableEq ι] in
theorem remBound_smul {R : Matrix ι ι ℝ} {W : ℝ} (hR : RemBound R W) (c : ℝ) :
    RemBound (c • R) (|c| * W) := by
  classical
  have h := hR.mul_left (Quartet.matOpNormLe_smul Quartet.matOpNormLe_one c)
  simpa [Matrix.smul_mul] using h

/-- The Chebyshev-`U` evaluation `U_n(C)`. -/
abbrev chebUOf (C : Matrix ι ι ℝ) (n : ℕ) : Matrix ι ι ℝ := aeval C (Chebyshev.U ℝ (n : ℤ))

theorem chebUOf_add_two (C : Matrix ι ι ℝ) (n : ℕ) :
    chebUOf C (n + 2) = 2 * C * chebUOf C (n + 1) - chebUOf C n := by
  have h := Chebyshev.U_add_two ℝ (n : ℤ)
  simp only [chebUOf]
  rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring,
    show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring, h]
  simp only [map_sub, map_mul, aeval_X, map_ofNat]

theorem chebUOf_zero (C : Matrix ι ι ℝ) : chebUOf C 0 = 1 := by
  simp [chebUOf]

theorem chebUOf_one (C : Matrix ι ι ℝ) : chebUOf C 1 = 2 * C := by
  simp only [chebUOf, Nat.cast_one, Chebyshev.U_one, map_mul, aeval_X, map_ofNat]

/-- **Solution of the perturbed Chebyshev recursion.** If `E₀ = E₁ = 0` and
`E_{k+2} = 2 C E_{k+1} - E_k + G_k`, then `E_{k+1} = ∑_{j<k} U_{k-1-j}(C) G_j`. -/
theorem eq_sum_chebU_of_recursion (C : Matrix ι ι ℝ) (E G : ℕ → Matrix ι ι ℝ) (h0 : E 0 = 0)
    (h1 : E 1 = 0) (hrec : ∀ k, E (k + 2) = 2 * C * E (k + 1) - E k + G k) (k : ℕ) :
    E (k + 1) = ∑ j ∈ Finset.range k, chebUOf C (k - 1 - j) * G j := by
  suffices h : ∀ k, (E (k + 1) = ∑ j ∈ Finset.range k, chebUOf C (k - 1 - j) * G j) ∧
      E (k + 2) = ∑ j ∈ Finset.range (k + 1), chebUOf C (k + 1 - 1 - j) * G j from (h k).1
  intro k
  induction k with
  | zero =>
    refine ⟨by simpa using h1, ?_⟩
    rw [hrec, h1, h0]
    simp [chebUOf_zero]
  | succ k ih =>
    obtain ⟨ih0, ih1⟩ := ih
    refine ⟨ih1, ?_⟩
    have key : ∀ j ∈ Finset.range k, chebUOf C (k + 1 + 1 - 1 - j) * G j =
        2 * C * (chebUOf C (k + 1 - 1 - j) * G j) - chebUOf C (k - 1 - j) * G j := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      obtain ⟨n, rfl⟩ : ∃ n, k = j + 1 + n := ⟨k - 1 - j, by omega⟩
      rw [show j + 1 + n + 1 + 1 - 1 - j = n + 2 by omega,
        show j + 1 + n + 1 - 1 - j = n + 1 by omega, show j + 1 + n - 1 - j = n by omega,
        chebUOf_add_two, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    rw [show k + 1 + 2 = k + 3 by ring, show k + 3 = (k + 1) + 2 by ring, hrec, ih1, ih0,
      Finset.sum_range_succ (fun j => chebUOf C (k + 1 - 1 - j) * G j) k,
      Finset.sum_range_succ (fun j => chebUOf C (k + 1 + 1 - 1 - j) * G j) (k + 1),
      Finset.sum_range_succ (fun j => chebUOf C (k + 1 + 1 - 1 - j) * G j) k,
      Finset.sum_congr rfl key, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [show k + 1 + 1 - 1 - (k + 1) = 0 by omega, show k + 1 + 1 - 1 - k = 1 by omega,
      show k + 1 - 1 - k = 0 by omega, chebUOf_zero, chebUOf_one]
    simp only [Matrix.one_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel

/-- **Polynomial remainder for the perturbed Chebyshev recursion.** If `C` is a symmetric
contraction, `E₀ = E₁ = 0`, `E_{k+2} = 2 C E_{k+1} - E_k + G_k` and every `G_k` is a low-rank
remainder of weight at most `w`, then `E_k` is a low-rank remainder of weight at most `w k²`. -/
theorem remBound_of_chebRecursion {C : Matrix ι ι ℝ} (hC : Cᵀ = C)
    (hC1 : Quartet.matOpNormLe C 1) (E G : ℕ → Matrix ι ι ℝ) (h0 : E 0 = 0) (h1 : E 1 = 0)
    (hrec : ∀ k, E (k + 2) = 2 * C * E (k + 1) - E k + G k) {w : ℝ}
    (hG : ∀ k, RemBound (G k) w) (k : ℕ) : RemBound (E k) (w * k ^ 2) := by
  have hw : 0 ≤ w := (hG 0).nonneg
  cases k with
  | zero => simpa [h0] using (remBound_zero (ι := ι))
  | succ k =>
    rw [eq_sum_chebU_of_recursion C E G h0 h1 hrec k]
    refine (remBound_sum _ _ (fun j => (((k - 1 - j : ℕ) : ℝ) + 1) * w)
      fun j _ => (hG j).mul_left (matOpNormLe_chebU hC hC1 _)).mono ?_
    calc ∑ j ∈ Finset.range k, (((k - 1 - j : ℕ) : ℝ) + 1) * w
        ≤ ∑ _j ∈ Finset.range k, (k : ℝ) * w := by
          refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ hw
          have hj' := Finset.mem_range.mp hj
          have : ((k - 1 - j : ℕ) : ℝ) + 1 = ((k - j : ℕ) : ℝ) := by
            rw [show k - j = (k - 1 - j) + 1 by omega]; push_cast; ring
          rw [this]
          exact_mod_cast Nat.sub_le k j
      _ = (k : ℝ) * k * w := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ w * ((k + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]

end Spectral


/-! ## Section 2: `T_k(s) = Q₊ U (d₀ U)^{k-1} Q₊` on the full torus, up to punctures -/

section ChebTorus

/-- An abstract ring identity behind the Chebyshev step: if `W V = 1 - R` and `V W = 1 - R'`, then
`(V + W)(V^{k+1} + W^{k+1}) = V^{k+2} + W^{k+2} + (V^k + W^k) - (R V^k + R' W^k)`. -/
theorem add_mul_pow_add_pow {A : Type*} [Ring A] (V W R R' : A) (hWV : W * V = 1 - R)
    (hVW : V * W = 1 - R') (k : ℕ) :
    (V + W) * (V ^ (k + 1) + W ^ (k + 1)) =
      V ^ (k + 2) + W ^ (k + 2) + (V ^ k + W ^ k) - (R * V ^ k + R' * W ^ k) := by
  have e1 : V * V ^ (k + 1) = V ^ (k + 2) := (pow_succ' V (k + 1)).symm
  have e2 : W * W ^ (k + 1) = W ^ (k + 2) := (pow_succ' W (k + 1)).symm
  have e3 : V * W ^ (k + 1) = (1 - R') * W ^ k := by rw [pow_succ', ← mul_assoc, hVW]
  have e4 : W * V ^ (k + 1) = (1 - R) * V ^ k := by rw [pow_succ', ← mul_assoc, hWV]
  rw [add_mul, mul_add, mul_add, e1, e2, e3, e4, sub_mul, sub_mul, one_mul, one_mul]
  abel

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem maskMat_false_false : maskMat K false false = 1 := by
  ext x y
  simp [maskMat, maskVal, Matrix.diagonal_apply, Matrix.one_apply]

theorem maskD0_mul_self : maskMat K true false * maskMat K true false = 1 := by
  rw [maskMat_mul_maskMat]
  simp [maskMat_false_false]

theorem transpose_maskMat (b₀ b₁ : Bool) : (maskMat K b₀ b₁)ᵀ = maskMat K b₀ b₁ :=
  Matrix.diagonal_transpose _

theorem transpose_confTorusOp (hq : Fintype.card K % 4 = 1) :
    (confTorusOp K)ᵀ = confTorusOp K := by
  ext x y
  simp only [Matrix.transpose_apply, confTorusOp, Matrix.submatrix_apply]
  exact (Spectral.projU_isSymm hq).apply _ _

theorem torusSqProj_mul_maskD0 : torusSqProj K * maskMat K true false = torusSqProj K := by
  rw [torusSqProj, Matrix.smul_mul, Matrix.add_mul, maskD0_mul_self, Matrix.one_mul, add_comm]

theorem maskD0_mul_torusSqProj : maskMat K true false * torusSqProj K = torusSqProj K := by
  rw [torusSqProj, Matrix.mul_smul, Matrix.mul_add, maskD0_mul_self, Matrix.mul_one, add_comm]

theorem torusSqProj_mul_self : torusSqProj K * torusSqProj K = torusSqProj K := by
  nth_rewrite 1 [torusSqProj]
  rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, maskD0_mul_torusSqProj, ← two_smul ℝ,
    smul_smul]
  norm_num

theorem matOpNormLe_torusSqProj : Quartet.matOpNormLe (torusSqProj K) 1 := by
  have h := Quartet.matOpNormLe_smul (Quartet.matOpNormLe_add Quartet.matOpNormLe_one
    (matOpNormLe_maskMat K true false)) (1 / 2 : ℝ)
  rw [show |(1 / 2 : ℝ)| * (1 + 1) = 1 by norm_num] at h
  exact h

/-- The symmetric part `C = (d₀ U + U d₀) / 2` of the alternating step `d₀ U`. -/
def altCenter (K : Type) [Field K] [Fintype K] [DecidableEq K] : Matrix Kˣ Kˣ ℝ :=
  (1 / 2 : ℝ) • (maskMat K true false * confTorusOp K + confTorusOp K * maskMat K true false)

theorem two_mul_altCenter : 2 * altCenter K =
    maskMat K true false * confTorusOp K + confTorusOp K * maskMat K true false := by
  rw [two_mul, altCenter, ← add_smul]
  norm_num

theorem transpose_altCenter (hq : Fintype.card K % 4 = 1) : (altCenter K)ᵀ = altCenter K := by
  rw [altCenter, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_mul, transpose_maskMat, transpose_confTorusOp hq, add_comm]

theorem matOpNormLe_altCenter (hq : Fintype.card K % 4 = 1) :
    Quartet.matOpNormLe (altCenter K) 1 := by
  have hd := matOpNormLe_maskMat K true false
  have hU := matOpNormLe_confTorusOp hq
  have h := Quartet.matOpNormLe_smul (Quartet.matOpNormLe_add (Quartet.matOpNormLe_mul hd hU)
    (Quartet.matOpNormLe_mul hU hd)) (1 / 2 : ℝ)
  rw [show |(1 / 2 : ℝ)| * (1 * 1 + 1 * 1) = 1 by norm_num] at h
  exact h

theorem maskD0_mul_altCenter :
    maskMat K true false * altCenter K = altCenter K * maskMat K true false := by
  simp only [altCenter, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    ← Matrix.mul_assoc, maskD0_mul_self, Matrix.one_mul]
  simp only [Matrix.mul_assoc, maskD0_mul_self, Matrix.mul_one]
  rw [add_comm]

theorem torusSqProj_mul_altCenter : torusSqProj K * altCenter K = altCenter K * torusSqProj K := by
  simp only [torusSqProj, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, maskD0_mul_altCenter]

theorem torusSqProj_conf_torusSqProj :
    torusSqProj K * confTorusOp K * torusSqProj K =
      torusSqProj K * altCenter K * torusSqProj K := by
  have h1 : torusSqProj K * (maskMat K true false * confTorusOp K) * torusSqProj K =
      torusSqProj K * confTorusOp K * torusSqProj K := by
    rw [← Matrix.mul_assoc, torusSqProj_mul_maskD0]
  have h2 : torusSqProj K * (confTorusOp K * maskMat K true false) * torusSqProj K =
      torusSqProj K * confTorusOp K * torusSqProj K := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ (torusSqProj K), maskD0_mul_torusSqProj]
  rw [altCenter, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, h1, h2,
    ← two_smul ℝ, smul_smul]
  norm_num

theorem torusExt_sqChartU :
    torusExt (Row5FiniteFieldChart.sqChartU K) = torusSqProj K * altCenter K * torusSqProj K := by
  rw [sqChartU_eq_torusRestrict, torusExt_torusRestrict, torusSqProj_conf_torusSqProj]

theorem torusExt_sqChartU_pow (n : ℕ) :
    torusExt (Row5FiniteFieldChart.sqChartU K ^ n) =
      torusSqProj K * altCenter K ^ n * torusSqProj K := by
  induction n with
  | zero => rw [pow_zero, pow_zero, torusExt_one, Matrix.mul_one, torusSqProj_mul_self]
  | succ n ih =>
    rw [pow_succ, torusExt_mul, ih, torusExt_sqChartU, pow_succ]
    have hc : torusSqProj K * altCenter K = altCenter K * torusSqProj K :=
      torusSqProj_mul_altCenter
    calc torusSqProj K * altCenter K ^ n * torusSqProj K *
          (torusSqProj K * altCenter K * torusSqProj K)
        = torusSqProj K * altCenter K ^ n * (torusSqProj K * torusSqProj K) * altCenter K *
            torusSqProj K := by simp only [Matrix.mul_assoc]
      _ = torusSqProj K * altCenter K ^ n * (altCenter K * torusSqProj K) * torusSqProj K := by
          rw [torusSqProj_mul_self, ← hc]; simp only [Matrix.mul_assoc]
      _ = torusSqProj K * (altCenter K ^ n * altCenter K) * (torusSqProj K * torusSqProj K) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [torusSqProj_mul_self]

/-- The zero extension of any polynomial in the square-chart conference operator is the
`Q₊`-compression of the same polynomial in `C = (d₀ U + U d₀) / 2`. -/
theorem torusExt_aeval_sqChartU (p : ℝ[X]) :
    torusExt (aeval (Row5FiniteFieldChart.sqChartU K) p) =
      torusSqProj K * aeval (altCenter K) p * torusSqProj K := by
  rw [aeval_eq_sum_range (R := ℝ) (p := p) (Row5FiniteFieldChart.sqChartU K),
    aeval_eq_sum_range (R := ℝ) (p := p) (altCenter K)]
  have hlin : ∀ (s : Finset ℕ) (f : ℕ → Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ),
      torusExt (∑ i ∈ s, f i) = ∑ i ∈ s, torusExt (f i) := fun s f => by
    simp only [torusExt, Matrix.mul_sum, Matrix.sum_mul]
  rw [hlin]
  simp only [torusExt_smul, torusExt_sqChartU_pow, Finset.mul_sum, Finset.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul]

/-- The alternating conference product `U (d₀ U)^{k-1}` (`1` for `k = 0`). -/
def altConfMat (K : Type) [Field K] [Fintype K] [DecidableEq K] : ℕ → Matrix Kˣ Kˣ ℝ
  | 0 => 1
  | k + 1 => confTorusOp K * (maskMat K true false * confTorusOp K) ^ k

theorem pow_succ_conf_maskD0 (k : ℕ) :
    (confTorusOp K * maskMat K true false) ^ (k + 1) =
      confTorusOp K * (maskMat K true false * confTorusOp K) ^ k * maskMat K true false := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [Matrix.mul_assoc]

theorem torusSqProj_pow_d0U (k : ℕ) :
    torusSqProj K * (maskMat K true false * confTorusOp K) ^ k * torusSqProj K =
      torusSqProj K * altConfMat K k * torusSqProj K := by
  cases k with
  | zero => simp [altConfMat]
  | succ k =>
    rw [pow_succ', altConfMat, ← Matrix.mul_assoc, ← Matrix.mul_assoc, torusSqProj_mul_maskD0,
      Matrix.mul_assoc (torusSqProj K)]

theorem torusSqProj_pow_Ud0 (k : ℕ) :
    torusSqProj K * (confTorusOp K * maskMat K true false) ^ k * torusSqProj K =
      torusSqProj K * altConfMat K k * torusSqProj K := by
  cases k with
  | zero => simp [altConfMat]
  | succ k =>
    rw [pow_succ_conf_maskD0, altConfMat]
    simp only [Matrix.mul_assoc, maskD0_mul_torusSqProj]

theorem Ud0_mul_d0U (hq : Fintype.card K % 4 = 1) :
    (confTorusOp K * maskMat K true false) * (maskMat K true false * confTorusOp K) =
      1 - confRem K := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (maskMat K true false), maskD0_mul_self,
    Matrix.one_mul, confTorusOp_mul_self hq]

theorem d0U_mul_Ud0 (hq : Fintype.card K % 4 = 1) :
    (maskMat K true false * confTorusOp K) * (confTorusOp K * maskMat K true false) =
      1 - maskMat K true false * confRem K * maskMat K true false := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (confTorusOp K), confTorusOp_mul_self hq,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, maskD0_mul_self, Matrix.mul_assoc]

/-- The doubled Chebyshev defect `2 T_k(C) - (d₀ U)^k - (U d₀)^k`. -/
def chebDefect (K : Type) [Field K] [Fintype K] [DecidableEq K] (k : ℕ) : Matrix Kˣ Kˣ ℝ :=
  2 * evalChebT (altCenter K) k -
    ((maskMat K true false * confTorusOp K) ^ k + (confTorusOp K * maskMat K true false) ^ k)

/-- The puncture forcing term of the Chebyshev defect recursion. -/
def chebForce (K : Type) [Field K] [Fintype K] [DecidableEq K] (k : ℕ) : Matrix Kˣ Kˣ ℝ :=
  -(confRem K * (maskMat K true false * confTorusOp K) ^ k +
    maskMat K true false * confRem K * (maskMat K true false * (confTorusOp K *
      maskMat K true false) ^ k))

theorem chebDefect_zero : chebDefect K 0 = 0 := by
  simp only [chebDefect, evalChebT_zero, pow_zero]
  norm_num [two_mul]

theorem chebDefect_one : chebDefect K 1 = 0 := by
  have h1 : evalChebT (altCenter K) 1 = altCenter K := by
    simp [evalChebT, Chebyshev.T_one]
  rw [chebDefect, h1, two_mul_altCenter, pow_one, pow_one, sub_self]

theorem chebDefect_add_two (hq : Fintype.card K % 4 = 1) (k : ℕ) :
    chebDefect K (k + 2) =
      2 * altCenter K * chebDefect K (k + 1) - chebDefect K k + chebForce K k := by
  have h := add_mul_pow_add_pow _ _ _ _ (Ud0_mul_d0U hq) (d0U_mul_Ud0 hq) k
  rw [← two_mul_altCenter] at h
  have hT : evalChebT (altCenter K) (k + 2) =
      2 * altCenter K * evalChebT (altCenter K) (k + 1) - evalChebT (altCenter K) k := by
    rw [evalChebT_add_two, two_smul, two_mul, Matrix.add_mul]
  simp only [chebDefect, chebForce]
  rw [hT, Matrix.mul_sub (2 * altCenter K), h]
  noncomm_ring

theorem remBound_chebForce (hq : Fintype.card K % 4 = 1) (k : ℕ) :
    RemBound (chebForce K k) 4 := by
  have hd := matOpNormLe_maskMat K true false
  have hU := matOpNormLe_confTorusOp hq
  have hV := QuartetWordExpansion.matOpNormLe_pow (Quartet.matOpNormLe_mul hd hU) k
  have hW := Quartet.matOpNormLe_mul hd
    (QuartetWordExpansion.matOpNormLe_pow (Quartet.matOpNormLe_mul hU hd) k)
  have h1 := (remBound_confRem hq).mul_right hV
  have h2 := ((remBound_confRem hq).mul_left hd).mul_right hW
  refine (h1.add h2).neg.mono ?_
  norm_num

theorem remBound_chebDefect (hq : Fintype.card K % 4 = 1) (k : ℕ) :
    RemBound (chebDefect K k) (4 * k ^ 2) :=
  remBound_of_chebRecursion (transpose_altCenter hq) (matOpNormLe_altCenter hq) _ _
    chebDefect_zero chebDefect_one (chebDefect_add_two hq) (remBound_chebForce hq) k

/-- **Chebyshev reduction on the full torus.** The zero extension of `T_k(s)` from the square
chart is `Q₊ U (d₀ U)^{k-1} Q₊` (and `Q₊` for `k = 0`) up to a low-rank remainder of weight at
most `2 k²`, supported on the punctures `0, ∞` (`paper.tex`, proof of `lem:rule`: "use
`Q₊ U (d₀ U)^{m-1} Q₊ = T_m(s)`"). The identity holds on the whole square chart, not only on
the sine space. -/
theorem remBound_torusExt_chebT (hq : Fintype.card K % 4 = 1) (k : ℕ) :
    RemBound (torusExt (evalChebT (Row5FiniteFieldChart.sqChartU K) k) -
      torusSqProj K * altConfMat K k * torusSqProj K) (2 * k ^ 2) := by
  have hext : torusExt (evalChebT (Row5FiniteFieldChart.sqChartU K) k) =
      torusSqProj K * evalChebT (altCenter K) k * torusSqProj K :=
    torusExt_aeval_sqChartU _
  have hid : torusExt (evalChebT (Row5FiniteFieldChart.sqChartU K) k) -
      torusSqProj K * altConfMat K k * torusSqProj K =
      (1 / 2 : ℝ) • (torusSqProj K * chebDefect K k * torusSqProj K) := by
    have e1 := torusSqProj_pow_d0U (K := K) k
    have e2 := torusSqProj_pow_Ud0 (K := K) k
    rw [hext, chebDefect, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, e1, e2]
    have e3 : torusSqProj K * (2 * evalChebT (altCenter K) k) * torusSqProj K =
        (2 : ℝ) • (torusSqProj K * evalChebT (altCenter K) k * torusSqProj K) := by
      rw [two_smul, two_mul, Matrix.mul_add, Matrix.add_mul]
    rw [e3, ← two_smul ℝ (torusSqProj K * altConfMat K k * torusSqProj K), ← smul_sub,
      smul_smul]
    norm_num
  rw [hid]
  have h := remBound_smul (((remBound_chebDefect hq k).mul_left matOpNormLe_torusSqProj).mul_right
    matOpNormLe_torusSqProj) (1 / 2 : ℝ)
  refine h.mono (le_of_eq ?_)
  norm_num
  ring

/-! ### The reduction as a deterministic open-path combination -/

/-- The deterministic word `(d₀ U)^k`. -/
def altTailPath : ℕ → OpenPath
  | 0 => []
  | k + 1 => .det (.mask true false) :: .det .confStep :: altTailPath k

/-- The deterministic word `U (d₀ U)^{k-1}` (empty for `k = 0`). -/
def altConfPath : ℕ → OpenPath
  | 0 => []
  | k + 1 => .det .confStep :: altTailPath k

/-- The combination `Q₊ [U (d₀ U)^{k-1}] Q₊`. -/
def chebCombo (k : ℕ) : OpenCombo := compressCombo [(1, altConfPath k)]

theorem evalOpenPath_altTailPath (hq : Fintype.card K % 4 = 1) (k : ℕ) :
    evalOpenPath K hq (altTailPath k) = (maskMat K true false * confTorusOp K) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [altTailPath, evalOpenPath, evalOpenLetter, evalDetLetter, ih, pow_succ',
      Matrix.mul_assoc]

theorem evalOpenPath_altConfPath (hq : Fintype.card K % 4 = 1) (k : ℕ) :
    evalOpenPath K hq (altConfPath k) = altConfMat K k := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [altConfPath, evalOpenPath, evalOpenLetter, evalDetLetter,
      evalOpenPath_altTailPath, altConfMat]

theorem evalCombo_chebCombo (hq : Fintype.card K % 4 = 1) (k : ℕ) :
    evalCombo K hq (chebCombo k) = torusSqProj K * altConfMat K k * torusSqProj K := by
  rw [chebCombo, compressCombo, evalCombo_comboMul, evalCombo_comboMul, evalCombo_qPlusCombo]
  simp [evalCombo, evalOpenPath_altConfPath]

theorem isDetPath_altTailPath (k : ℕ) : IsDetPath (altTailPath k) := by
  induction k with
  | zero => exact isDetPath_nil
  | succ k ih =>
    exact isDetPath_append (isDetPath_singleton _) (isDetPath_append (isDetPath_singleton _) ih)

theorem isDetPath_altConfPath (k : ℕ) : IsDetPath (altConfPath k) := by
  cases k with
  | zero => exact isDetPath_nil
  | succ k => exact isDetPath_append (isDetPath_singleton _) (isDetPath_altTailPath k)

theorem wordComplexity_altTailPath (k : ℕ) : wordComplexity (altTailPath k) = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [altTailPath, wordComplexity_cons, ih, OpenLetter.complexity]
    ring

theorem wordComplexity_altConfPath_le (k : ℕ) : wordComplexity (altConfPath k) ≤ 2 * k := by
  cases k with
  | zero => exact le_rfl
  | succ k =>
    simp only [altConfPath, wordComplexity_cons, wordComplexity_altTailPath,
      OpenLetter.complexity]
    omega

theorem comboBound_chebCombo (k : ℕ) : ComboBound IsDetPath (chebCombo k) 1 (2 * k + 2) := by
  refine ComboBound.compress (fun u v hu hv => isDetPath_append hu hv)
    (fun u v hu hv => isDetPath_append hu hv)
    ⟨by norm_num [AmalgamatedCentering.l1Weight], fun t ht => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  subst ht
  exact ⟨isDetPath_altConfPath k, wordComplexity_altConfPath_le k⟩

/-- **Chebyshev reduction as an open-path lift with puncture remainder.** The zero extension of
`T_k(s)` is the deterministic combination `Q₊ [U (d₀ U)^{k-1}] Q₊` (weight one, complexity
`2 k + 2`) up to a remainder of weight `2 k²`. -/
theorem chebT_lift_with_remainder (hq : Fintype.card K % 4 = 1) (k : ℕ) :
    ComboBound IsDetPath (chebCombo k) 1 (2 * k + 2) ∧
      RemBound (torusExt (evalChebT (Row5FiniteFieldChart.sqChartU K) k) -
        evalCombo K hq (chebCombo k)) (2 * k ^ 2) := by
  rw [evalCombo_chebCombo]
  exact ⟨comboBound_chebCombo k, remBound_torusExt_chebT hq k⟩

/-- **Trace form.** For all bounded `A, B` on `Kˣ`, the normalized traces of
`A torusExt(T_k(s)) B` and `A Q₊ U (d₀ U)^{k-1} Q₊ B` differ by at most
`2 k² ‖A‖ ‖B‖ / (q - 1)`. -/
theorem abs_normTrace_chebT_sub_le (hq : Fintype.card K % 4 = 1) (k : ℕ)
    {A B : Matrix Kˣ Kˣ ℝ} {a b : ℝ} (hA : Quartet.matOpNormLe A a)
    (hB : Quartet.matOpNormLe B b) :
    |(A * torusExt (evalChebT (Row5FiniteFieldChart.sqChartU K) k) * B).trace /
        (Fintype.card Kˣ : ℝ) -
      (A * (torusSqProj K * altConfMat K k * torusSqProj K) * B).trace /
        (Fintype.card Kˣ : ℝ)| ≤
      2 * k ^ 2 * a * b / ((Fintype.card K : ℝ) - 1) := by
  have hR := (remBound_torusExt_chebT hq k).abs_normTrace_mul_mul_le hA hB
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, sub_div, card_units_eq_sub_one] at hR
  rw [card_units_eq_sub_one]
  exact hR.trans_eq (by ring)

end ChebTorus

/-! ## Section 3: the mark permutations on the full torus -/

section MarkAction

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The reflection `r = swap 1 2`, which fixes `∞` and swaps the marks `0, 1`. -/
abbrev permR : Equiv.Perm (Fin 3) := Equiv.swap 1 2

omit [Fintype K] [DecidableEq K] in
/-- `R_r` acts on the affine chart as `x ↦ 1 - x`. -/
theorem pgl2Act_permR_some (x : K) :
    Spectral.pgl2Act (Quartet.permPGL (K := K) permR) (some x) = some (1 - x) := by
  obtain ⟨G, hG⟩ := Matrix.ProjGenLinGroup.mk_surjective (Quartet.permPGL (K := K) permR)
  have hn : Spectral.pgl2Act (Matrix.ProjGenLinGroup.mk G) none = none := by
    rw [hG]
    have h := Quartet.pgl2Act_permPGL (K := K) permR 0
    rw [show permR 0 = 0 by decide] at h
    simpa [Quartet.refMark] using h
  have hz : Spectral.pgl2Act (Matrix.ProjGenLinGroup.mk G) (some 0) = some 1 := by
    rw [hG]
    have h := Quartet.pgl2Act_permPGL (K := K) permR 1
    rw [show permR 1 = 2 by decide] at h
    simpa [Quartet.refMark] using h
  have ho : Spectral.pgl2Act (Matrix.ProjGenLinGroup.mk G) (some 1) = some 0 := by
    rw [hG]
    have h := Quartet.pgl2Act_permPGL (K := K) permR 2
    rw [show permR 2 = 1 by decide] at h
    simpa [Quartet.refMark] using h
  have e0 := Spectral.switchScale_spec G none
  have e1 := Spectral.switchScale_spec G (some 0)
  have e2 := Spectral.switchScale_spec G (some 1)
  rw [hn] at e0
  rw [hz] at e1
  rw [ho] at e2
  have e00 := congrFun e0 0
  have e01 := congrFun e0 1
  have e10 := congrFun e1 0
  have e11 := congrFun e1 1
  have e20 := congrFun e2 0
  have e21 := congrFun e2 1
  simp only [Spectral.optionRep, Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, mul_zero, mul_one, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, add_zero, zero_add] at e00 e01 e10 e11 e20 e21
  have hs1 := (Spectral.switchScale G (some 0)).ne_zero
  rw [← hG]
  have e := Spectral.switchScale_spec G (some x)
  cases hgy : Spectral.pgl2Act (Matrix.ProjGenLinGroup.mk G) (some x) with
  | none =>
    rw [hgy] at e
    have e3 := congrFun e 1
    simp only [Spectral.optionRep, Fin.isValue, Pi.smul_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, smul_eq_mul, mul_zero, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.cons_val_zero, mul_one] at e3
    exact absurd (by linear_combination e11 - e3 + x * e01) hs1
  | some y =>
    rw [hgy] at e
    have e3 := congrFun e 0
    have e4 := congrFun e 1
    simp only [Spectral.optionRep, Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero,
        smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_one] at e3 e4
    rw [Option.some_inj]
    have hsx : (Spectral.switchScale G (some x) : K) = (Spectral.switchScale G (some 0) : K) := by
      linear_combination e4 - x * e01 - e11
    have hy : (Spectral.switchScale G (some 0) : K) * y =
        (Spectral.switchScale G (some 0) : K) * (1 - x) := by
      linear_combination e3 - y * hsx - e10 + x * e10 - x * e20
    exact mul_left_cancel₀ hs1 hy

omit [Fintype K] [DecidableEq K] in
theorem pgl2Act_permJ_zero :
    Spectral.pgl2Act (Quartet.permPGL (K := K) permJ) (some 0) = none := by
  have h := Quartet.pgl2Act_permPGL (K := K) permJ 1
  rw [show permJ 1 = 0 by decide] at h
  simpa [Quartet.refMark] using h

omit [Fintype K] [DecidableEq K] in
theorem pgl2Act_permPGL_mul (π₁ π₂ : Equiv.Perm (Fin 3)) (u : Option K) :
    Spectral.pgl2Act (Quartet.permPGL (K := K) (π₁ * π₂)) u =
      Spectral.pgl2Act (Quartet.permPGL π₁) (Spectral.pgl2Act (Quartet.permPGL π₂) u) := by
  rw [Quartet.permPGL_mul, Spectral.pgl2Act_mul]

omit [Fintype K] [DecidableEq K] in
theorem pgl2Act_permJ_some_eq {y x : K} (hy : y ≠ 0)
    (h : Spectral.pgl2Act (Quartet.permPGL (K := K) permJ) (some y) = some x) : x = y⁻¹ := by
  rw [Row5SineDiagonalization.pgl2Act_swap01_some y hy] at h
  exact (Option.some_inj.mp h).symm

omit [Fintype K] [DecidableEq K] in
theorem pgl2Act_permR_some_eq {y x : K}
    (h : Spectral.pgl2Act (Quartet.permPGL (K := K) permR) (some y) = some x) : x = 1 - y := by
  rw [pgl2Act_permR_some] at h
  exact (Option.some_inj.mp h).symm

omit [Fintype K] [DecidableEq K] in
theorem pgl2Act_permJR_some_eq {y x : K}
    (h : Spectral.pgl2Act (Quartet.permPGL (K := K) (permJ * permR)) (some y) = some x) :
    1 - y ≠ 0 ∧ x = (1 - y)⁻¹ := by
  rw [pgl2Act_permPGL_mul, pgl2Act_permR_some] at h
  have hne : 1 - y ≠ 0 := by
    intro h0
    rw [h0, pgl2Act_permJ_zero] at h
    cases h
  exact ⟨hne, pgl2Act_permJ_some_eq hne h⟩

omit [Fintype K] [DecidableEq K] in
theorem pgl2Act_permRJ_some_eq {y x : K} (hy : y ≠ 0)
    (h : Spectral.pgl2Act (Quartet.permPGL (K := K) (permR * permJ)) (some y) = some x) :
    x = 1 - y⁻¹ := by
  rw [pgl2Act_permPGL_mul, Row5SineDiagonalization.pgl2Act_swap01_some y hy] at h
  exact pgl2Act_permR_some_eq h

omit [Fintype K] [DecidableEq K] in
theorem pgl2Act_permJRJ_some_eq {y x : K} (hy : y ≠ 0)
    (h : Spectral.pgl2Act (Quartet.permPGL (K := K) (permJ * permR * permJ)) (some y) =
      some x) :
    1 - y⁻¹ ≠ 0 ∧ x = (1 - y⁻¹)⁻¹ := by
  rw [pgl2Act_permPGL_mul, Row5SineDiagonalization.pgl2Act_swap01_some y hy] at h
  exact pgl2Act_permJR_some_eq h

/-- The six mark permutations are `1, j, r, j r, r j, j r j`. -/
theorem perm_fin_three_cases (π : Equiv.Perm (Fin 3)) :
    π = 1 ∨ π = permJ ∨ π = permR ∨ π = permJ * permR ∨ π = permR * permJ ∨
      π = permJ * permR * permJ := by
  revert π
  decide

/-- The action of a mark permutation on the Klein-group masks `d₀^{b₀} d₁^{b₁}`:
`R_π d₀^{b₀} d₁^{b₁} = d₀^{b₀'} d₁^{b₁'} R_π` with `(b₀', b₁') = maskPermB π (b₀, b₁)`. -/
def maskPermB (π : Equiv.Perm (Fin 3)) (b₀ b₁ : Bool) : Bool × Bool :=
  if π = permJ then (xor b₀ b₁, b₁)
  else if π = permR then (b₁, b₀)
  else if π = permJ * permR then (xor b₀ b₁, b₀)
  else if π = permR * permJ then (b₁, xor b₀ b₁)
  else if π = permJ * permR * permJ then (b₀, xor b₀ b₁)
  else (b₀, b₁)

theorem maskVal_eq_ite (b₀ b₁ : Bool) (x : Kˣ) :
    maskVal K b₀ b₁ x = (if b₀ then (quadraticChar K (x : K) : ℝ) else 1) *
      (if b₁ then (quadraticChar K (1 - (x : K)) : ℝ) else 1) := rfl

private theorem bool_id_j (a e : ℝ) (ha : a * a = 1) (b₀ b₁ : Bool) :
    (if b₀ then a else 1) * (if b₁ then e else 1) =
      (if xor b₀ b₁ then a else 1) * (if b₁ then e * a else 1) := by
  cases b₀ <;> cases b₁
  · rfl
  · change (1 : ℝ) * e = a * (e * a)
    linear_combination (-e) * ha
  · rfl
  · change a * e = 1 * (e * a)
    ring

private theorem bool_id_r (a e : ℝ) (b₀ b₁ : Bool) :
    (if b₀ then a else 1) * (if b₁ then e else 1) =
      (if b₁ then e else 1) * (if b₀ then a else 1) := mul_comm _ _

private theorem bool_id_jr (a e : ℝ) (he : e * e = 1) (b₀ b₁ : Bool) :
    (if b₀ then a else 1) * (if b₁ then e else 1) =
      (if xor b₀ b₁ then e else 1) * (if b₀ then a * e else 1) := by
  cases b₀ <;> cases b₁
  · rfl
  · change (1 : ℝ) * e = e * 1
    ring
  · change a * 1 = e * (a * e)
    linear_combination (-a) * he
  · change a * e = 1 * (a * e)
    ring

private theorem bool_id_rj (a e : ℝ) (ha : a * a = 1) (b₀ b₁ : Bool) :
    (if b₀ then a else 1) * (if b₁ then e else 1) =
      (if b₁ then e * a else 1) * (if xor b₀ b₁ then a else 1) := by
  cases b₀ <;> cases b₁
  · rfl
  · change (1 : ℝ) * e = e * a * a
    linear_combination (-e) * ha
  · change a * 1 = 1 * a
    ring
  · change a * e = e * a * 1
    ring

private theorem bool_id_jrj (a e : ℝ) (he : e * e = 1) (b₀ b₁ : Bool) :
    (if b₀ then a else 1) * (if b₁ then e else 1) =
      (if b₀ then e * a else 1) * (if xor b₀ b₁ then e else 1) := by
  cases b₀ <;> cases b₁
  · rfl
  · rfl
  · change a * 1 = e * a * e
    linear_combination (-a) * he
  · change a * e = e * a * 1
    ring

/-- **Pointwise mask transport.** If `R_π` sends the torus point `y` to the torus point `x`, then
`d₀^{b₀} d₁^{b₁}(y) = d₀^{b₀'} d₁^{b₁'}(x)` with `(b₀', b₁') = maskPermB π (b₀, b₁)`. -/
theorem maskVal_transport (hq : Fintype.card K % 4 = 1) (π : Equiv.Perm (Fin 3))
    (b₀ b₁ : Bool) {x y : Kˣ}
    (h : Spectral.pgl2Act (Quartet.permPGL (K := K) π) (some (y : K)) = some (x : K)) :
    maskVal K b₀ b₁ y = maskVal K (maskPermB π b₀ b₁).1 (maskPermB π b₀ b₁).2 x := by
  have hy := y.ne_zero
  have ha : (quadraticChar K (y : K) : ℝ) * (quadraticChar K (y : K) : ℝ) = 1 :=
    quadraticChar_mul_self_unit _ hy
  set a := (quadraticChar K (y : K) : ℝ)
  set e := (quadraticChar K (1 - (y : K)) : ℝ)
  have hsc : ∀ u v : K, (quadraticChar K (u - v) : ℝ) = (quadraticChar K (v - u) : ℝ) :=
    fun u v => by rw [Basic.quadraticChar_sub_comm hq]
  rcases perm_fin_three_cases π with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [permPGL_one, Spectral.pgl2Act_one] at h
    rw [Units.ext (Option.some_inj.mp h)]
    simp only [maskPermB, show (1 : Equiv.Perm (Fin 3)) ≠ permJ by decide,
      show (1 : Equiv.Perm (Fin 3)) ≠ permR by decide,
      show (1 : Equiv.Perm (Fin 3)) ≠ permJ * permR by decide,
      show (1 : Equiv.Perm (Fin 3)) ≠ permR * permJ by decide,
      show (1 : Equiv.Perm (Fin 3)) ≠ permJ * permR * permJ by decide, ↓reduceIte]
  · have hx := pgl2Act_permJ_some_eq hy h
    have h1 : (quadraticChar K (x : K) : ℝ) = a := by
      rw [hx, quadraticChar_inv_real _ hy]
    have h2 : (quadraticChar K (1 - (x : K)) : ℝ) = e * a := by
      rw [hx, show 1 - (y : K)⁻¹ = ((y : K) - 1) * (y : K)⁻¹ by field_simp, map_mul,
        Int.cast_mul, quadraticChar_inv_real _ hy, hsc]
    simp only [maskPermB, ↓reduceIte]
    rw [maskVal_eq_ite, maskVal_eq_ite, h1, h2]
    exact bool_id_j a e ha b₀ b₁
  · have hx := pgl2Act_permR_some_eq h
    have h1 : (quadraticChar K (x : K) : ℝ) = e := by rw [hx]
    have h2 : (quadraticChar K (1 - (x : K)) : ℝ) = a := by rw [hx, sub_sub_cancel]
    simp only [maskPermB, show permR ≠ permJ by decide, ↓reduceIte]
    rw [maskVal_eq_ite, maskVal_eq_ite, h1, h2]
    exact bool_id_r a e b₀ b₁
  · obtain ⟨hne, hx⟩ := pgl2Act_permJR_some_eq h
    have he : e * e = 1 := quadraticChar_mul_self_unit _ hne
    have h1 : (quadraticChar K (x : K) : ℝ) = e := by rw [hx, quadraticChar_inv_real _ hne]
    have h2 : (quadraticChar K (1 - (x : K)) : ℝ) = a * e := by
      rw [hx, show 1 - (1 - (y : K))⁻¹ = (0 - (y : K)) * (1 - (y : K))⁻¹ by field_simp; ring,
        map_mul, Int.cast_mul, quadraticChar_inv_real _ hne, hsc, sub_zero]
    simp only [maskPermB, show permJ * permR ≠ permJ by decide,
      show permJ * permR ≠ permR by decide, ↓reduceIte]
    rw [maskVal_eq_ite, maskVal_eq_ite, h1, h2]
    exact bool_id_jr a e he b₀ b₁
  · have hx := pgl2Act_permRJ_some_eq hy h
    have h1 : (quadraticChar K (x : K) : ℝ) = e * a := by
      rw [hx, show 1 - (y : K)⁻¹ = ((y : K) - 1) * (y : K)⁻¹ by field_simp, map_mul,
        Int.cast_mul, quadraticChar_inv_real _ hy, hsc]
    have h2 : (quadraticChar K (1 - (x : K)) : ℝ) = a := by
      rw [hx, sub_sub_cancel, quadraticChar_inv_real _ hy]
    simp only [maskPermB, show permR * permJ ≠ permJ by decide,
      show permR * permJ ≠ permR by decide, show permR * permJ ≠ permJ * permR by decide,
      ↓reduceIte]
    rw [maskVal_eq_ite, maskVal_eq_ite, h1, h2]
    exact bool_id_rj a e ha b₀ b₁
  · obtain ⟨hne, hx⟩ := pgl2Act_permJRJ_some_eq hy h
    have hy1 : 1 - (y : K) ≠ 0 := by
      intro h0
      apply hne
      rw [show (y : K) = 1 by linear_combination -h0, inv_one, sub_self]
    have he : e * e = 1 := quadraticChar_mul_self_unit _ hy1
    have h1 : (quadraticChar K (x : K) : ℝ) = e * a := by
      rw [hx, quadraticChar_inv_real _ hne, show 1 - (y : K)⁻¹ = ((y : K) - 1) * (y : K)⁻¹ by
        field_simp, map_mul, Int.cast_mul, quadraticChar_inv_real _ hy, hsc]
    have h2 : (quadraticChar K (1 - (x : K)) : ℝ) = e := by
      have h3 : (y : K) - 1 ≠ 0 := fun h0 => hy1 (by linear_combination -h0)
      have h4 : 1 - (1 - (y : K)⁻¹)⁻¹ = (1 - (y : K))⁻¹ := by
        rw [show 1 - (y : K)⁻¹ = ((y : K) - 1) / (y : K) by field_simp, inv_div]
        field_simp
        ring
      rw [hx, h4, quadraticChar_inv_real _ hy1]
    simp only [maskPermB, show permJ * permR * permJ ≠ permJ by decide,
      show permJ * permR * permJ ≠ permR by decide,
      show permJ * permR * permJ ≠ permJ * permR by decide,
      show permJ * permR * permJ ≠ permR * permJ by decide, ↓reduceIte]
    rw [maskVal_eq_ite, maskVal_eq_ite, h1, h2]
    exact bool_id_jrj a e he b₀ b₁

/-- **Exact mask commutation on `Kˣ`.** For every mark permutation `π`,
`R_π d₀^{b₀} d₁^{b₁} = d₀^{b₀'} d₁^{b₁'} R_π` with `(b₀', b₁') = maskPermB π (b₀, b₁)`, with no
puncture error: a column of `R_π` whose image is a puncture is zero on both sides. -/
theorem permTorusMat_mul_maskMat (hq : Fintype.card K % 4 = 1) (π : Equiv.Perm (Fin 3))
    (b₀ b₁ : Bool) :
    permTorusMat K π * maskMat K b₀ b₁ =
      maskMat K (maskPermB π b₀ b₁).1 (maskPermB π b₀ b₁).2 * permTorusMat K π := by
  ext x y
  rw [maskMat, maskMat, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [permTorusMat, Matrix.of_apply]
  split_ifs with h
  · rw [one_mul, mul_one, maskVal_transport hq π b₀ b₁ h]
  · rw [zero_mul, mul_zero]

theorem permTorusMat_mul_inv (π : Equiv.Perm (Fin 3)) :
    permTorusMat K π * permTorusMat K π⁻¹ = 1 - permRem K π π⁻¹ := by
  rw [permTorusMat_mul_permTorusMat, mul_inv_cancel, permTorusMat_one]

/-- **Mask conjugation on `Kˣ`.** `R_π d₀^{b₀} d₁^{b₁} R_{π⁻¹} = d₀^{b₀'} d₁^{b₁'} (1 - permRem)`,
where `permRem π π⁻¹` is the rank-two puncture remainder of `R_π R_{π⁻¹} = 1`; the difference
from `d₀^{b₀'} d₁^{b₁'}` has weight at most two. -/
theorem permTorusMat_maskMat_conj (hq : Fintype.card K % 4 = 1) (π : Equiv.Perm (Fin 3))
    (b₀ b₁ : Bool) :
    permTorusMat K π * maskMat K b₀ b₁ * permTorusMat K π⁻¹ =
      maskMat K (maskPermB π b₀ b₁).1 (maskPermB π b₀ b₁).2 -
        maskMat K (maskPermB π b₀ b₁).1 (maskPermB π b₀ b₁).2 * permRem K π π⁻¹ := by
  rw [permTorusMat_mul_maskMat hq, Matrix.mul_assoc, permTorusMat_mul_inv, Matrix.mul_sub,
    Matrix.mul_one]

theorem remBound_permTorusMat_maskMat_conj (hq : Fintype.card K % 4 = 1)
    (π : Equiv.Perm (Fin 3)) (b₀ b₁ : Bool) :
    RemBound (permTorusMat K π * maskMat K b₀ b₁ * permTorusMat K π⁻¹ -
      maskMat K (maskPermB π b₀ b₁).1 (maskPermB π b₀ b₁).2) 2 := by
  rw [permTorusMat_maskMat_conj hq, sub_sub_cancel_left]
  have h := (remBound_permRem (K := K) π π⁻¹).mul_left (matOpNormLe_maskMat K
    (maskPermB π b₀ b₁).1 (maskPermB π b₀ b₁).2)
  simpa using h.neg

/-- `R_r` on the full torus: `x ↦ 1 - x`, with the column of `y = 1` (sent to the puncture `0`)
equal to zero. -/
theorem permTorusMat_permR_apply (x y : Kˣ) :
    permTorusMat K permR x y = if (x : K) = 1 - (y : K) then 1 else 0 := by
  simp only [permTorusMat, Matrix.of_apply, pgl2Act_permR_some, Option.some_inj]
  by_cases h : (x : K) = 1 - (y : K)
  · rw [ite_eq_left h.symm, ite_eq_left h]
  · rw [ite_eq_right (fun h' => h h'.symm), ite_eq_right h]

/-- The diagonal projection `1 - E₁` that deletes the torus point `x = 1`. -/
def delOne (K : Type) [Field K] [Fintype K] [DecidableEq K] : Matrix Kˣ Kˣ ℝ := 1 - unitPunct K

theorem delOne_apply (x y : Kˣ) : delOne K x y = if x = y ∧ x ≠ 1 then 1 else 0 := by
  simp only [delOne, unitPunct, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply]
  by_cases hxy : x = y
  · subst hxy
    by_cases hx : x = 1 <;> simp [hx]
  · by_cases hx : x = 1
    · have hy : y ≠ 1 := fun hy => hxy (hx.trans hy.symm)
      simp [hxy, hy]
    · simp [hxy, hx]

omit [Fintype K] [DecidableEq K] in
theorem one_sub_unit_eq_iff (x y : Kˣ) : (x : K) = 1 - (y : K) ↔ (y : K) = 1 - (x : K) := by
  constructor <;> intro h <;> linear_combination h

/-- `R_r² = 1 - E₁` on `Kˣ`: the point `1` is sent to the puncture `0`. -/
theorem permR_mul_permR : permTorusMat K permR * permTorusMat K permR = delOne K := by
  ext x y
  rw [Matrix.mul_apply, delOne_apply]
  by_cases hx : x = 1
  · rw [Finset.sum_eq_zero]
    · simp [hx]
    · intro z _
      rw [permTorusMat_permR_apply, ite_eq_right]
      · rw [zero_mul]
      · intro h
        exact z.ne_zero (by rw [hx, Units.val_one] at h; linear_combination h)
  · have hz : (1 - (x : K)) ≠ 0 := fun h => hx (Units.ext (by
      rw [Units.val_one]; linear_combination -h))
    rw [Finset.sum_eq_single (Units.mk0 _ hz)]
    · rw [permTorusMat_permR_apply, permTorusMat_permR_apply, Units.val_mk0, ite_eq_left (by ring),
        one_mul]
      by_cases hxy : x = y
      · subst hxy
        simp [hx]
      · rw [ite_eq_right, ite_eq_right]
        · exact fun h => hxy h.1
        · intro h
          apply hxy
          exact Units.ext (by linear_combination -h)
    · intro z _ hz'
      rw [permTorusMat_permR_apply, ite_eq_right, zero_mul]
      intro h
      exact hz' (Units.ext (by rw [Units.val_mk0]; linear_combination h))
    · intro h
      exact absurd (Finset.mem_univ _) h

theorem delOne_eq_diagonal : delOne K = Matrix.diagonal fun x => if x = 1 then 0 else 1 := by
  ext x y
  rw [delOne_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    by_cases hx : x = 1 <;> simp [hx]
  · simp [hxy]

theorem permR_mul_apply_of (M : Matrix Kˣ Kˣ ℝ) {x x' : Kˣ} (hx' : (x' : K) = 1 - (x : K))
    (z : Kˣ) : (permTorusMat K permR * M) x z = M x' z := by
  rw [Matrix.mul_apply, Finset.sum_eq_single x']
  · rw [permTorusMat_permR_apply, ite_eq_left (by rw [hx']; ring), one_mul]
  · intro a _ ha
    rw [permTorusMat_permR_apply, ite_eq_right, zero_mul]
    intro h
    exact ha (Units.ext (by rw [hx']; linear_combination h))
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem permR_mul_apply_one (M : Matrix Kˣ Kˣ ℝ) (z : Kˣ) :
    (permTorusMat K permR * M) 1 z = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [permTorusMat_permR_apply, ite_eq_right, zero_mul]
  intro h
  exact a.ne_zero (by rw [Units.val_one] at h; linear_combination h)

theorem mul_permR_apply_of (M : Matrix Kˣ Kˣ ℝ) {y y' : Kˣ} (hy' : (y' : K) = 1 - (y : K))
    (z : Kˣ) : (M * permTorusMat K permR) z y = M z y' := by
  rw [Matrix.mul_apply, Finset.sum_eq_single y']
  · rw [permTorusMat_permR_apply, ite_eq_left hy', mul_one]
  · intro a _ ha
    rw [permTorusMat_permR_apply, ite_eq_right, mul_zero]
    intro h
    exact ha (Units.ext (by rw [hy', h]))
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem mul_permR_apply_one (M : Matrix Kˣ Kˣ ℝ) (z : Kˣ) :
    (M * permTorusMat K permR) z 1 = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [permTorusMat_permR_apply, ite_eq_right, mul_zero]
  intro h
  exact a.ne_zero (by rw [Units.val_one] at h; linear_combination h)

omit [Fintype K] [DecidableEq K] in
theorem exists_one_sub {x : Kˣ} (hx : x ≠ 1) : ∃ x' : Kˣ, (x' : K) = 1 - (x : K) :=
  ⟨Units.mk0 (1 - (x : K)) fun h => hx (Units.ext (by rw [Units.val_one]; linear_combination -h)),
    rfl⟩

/-- **Conference conjugation by `R_r`, exactly**: `R_r U R_r = (1 - E₁) U (1 - E₁)`. The paper's
statement "conjugation by `r` fixes `U`" holds on `Kˣ` up to the rank-two matrix supported on the
row and column of `x = 1`. -/
theorem permR_confTorusOp_permR (hq : Fintype.card K % 4 = 1) :
    permTorusMat K permR * confTorusOp K * permTorusMat K permR =
      delOne K * confTorusOp K * delOne K := by
  ext x y
  rw [delOne_eq_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hx : x = 1
  · subst hx
    rw [Matrix.mul_assoc, permR_mul_apply_one]
    simp
  by_cases hy : y = 1
  · subst hy
    rw [mul_permR_apply_one]
    simp
  obtain ⟨x', hx'⟩ := exists_one_sub hx
  obtain ⟨y', hy'⟩ := exists_one_sub hy
  rw [mul_permR_apply_of _ hy', permR_mul_apply_of _ hx', confTorusOp_apply hq,
    confTorusOp_apply hq, hx', hy', ite_eq_right hx, ite_eq_right hy, one_mul, mul_one,
    show 1 - (x : K) - (1 - (y : K)) = (y : K) - (x : K) by ring, Basic.quadraticChar_sub_comm hq]

theorem matOpNormLe_delOne : Quartet.matOpNormLe (delOne K) 1 := by
  rw [delOne_eq_diagonal]
  refine Quartet.matOpNormLe_diagonal zero_le_one fun x => ?_
  split_ifs <;> norm_num

/-- `R_r U R_r = U` on `Kˣ` up to a low-rank remainder of weight at most two, supported on the row
and column of the point `x = 1`, which `r` sends to the puncture `0`. -/
theorem remBound_permR_confTorusOp_permR (hq : Fintype.card K % 4 = 1) :
    RemBound (permTorusMat K permR * confTorusOp K * permTorusMat K permR - confTorusOp K) 2 := by
  have hU := matOpNormLe_confTorusOp hq
  have e : permTorusMat K permR * confTorusOp K * permTorusMat K permR - confTorusOp K =
      -(unitPunct K * (confTorusOp K * delOne K)) - confTorusOp K * unitPunct K := by
    rw [permR_confTorusOp_permR hq]
    simp only [delOne, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc]
    abel
  rw [e]
  have h1 := (remBound_unitPunct (K := K)).mul_right (Quartet.matOpNormLe_mul hU matOpNormLe_delOne)
  have h2 := (remBound_unitPunct (K := K)).mul_left hU
  exact (h1.neg.sub h2).mono (by norm_num)

end MarkAction

end Paley.FreeProb.Row5RuleAndCenterClosing
