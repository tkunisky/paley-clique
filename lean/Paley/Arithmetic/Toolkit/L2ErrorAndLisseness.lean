/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Toolkit.S3AndMCChiStep
public import Paley.Arithmetic.MellinMultConv
public import Paley.FreeProb.Row5PunctureAndRuleCombinatorics

/-!
# Appendix C: Euclidean error propagation and chains of conference steps

This module addresses two gaps left by the pointwise stages of the Appendix C geometric chain
(`paper.tex`, and ): the factor `√q` lost on a pointwise error by the conference
step, and the passage from one conference step to several.

1. **Normalized Euclidean norms (Section 1).** `torusL2 v = (|α|⁻¹ ∑ₓ v(x)²)^{1/2}` satisfies the
 triangle inequality (`torusL2_add_le`), is multiplied by at most `c` by an operator of norm
 `c` (`torusL2_mulVec_le`), is at most a uniform bound (`torusL2_le_of_abs_le`), and controls
 normalized pairings by Cauchy–Schwarz (`abs_pairing_sub_le`). The normalized Frobenius norm
 `normFrob` controls normalized traces (`abs_trace_div_le_normFrob`) and is multiplied by at
 most `a` and `b` by operators of norms `a` and `b` on either side, so that
 `|ntr(A M B) - ntr(A N B)| ≤ a ‖M - N‖_F b` (`abs_normTrace_sandwich_sub_le`).
2. **Open paths, unconditionally (Section 2).** Every open path has operator norm at most
 `openPathNormBound w`, with the Hasse and Mellin bounds discharged
 (`matOpNormLe_evalOpenPath_uncond`), so Euclidean vector errors and Frobenius matrix errors
 pass through any open path with at most that factor (`torusL2_evalOpenPath_sub_le`,
 `abs_normTrace_evalOpenPath_sandwich_sub_le`).
3. **Euclidean stages (Sections 3–4).** `L2Stage` is a lisse, pure, geometrically irreducible
 sheaf on `Y = 𝔸¹ \ {0, 1}` of constant rank whose real torus trace is within `ε` of a vector
 in `torusL2`. Masks, all six permutations and every mask-and-permutation word act with no
 error growth (`L2Stage.mask`, `.perm`, `.word`). **The conference step adds `4r/√q` to the
 error instead of multiplying it by `√q`** (`L2Stage.torusL2_conf_sub_h_mc_le`), because the
 conference kernel has operator norm at most one, given the correction-rank bound `≤ 2r`.
4. **Chains (Section 5).** If the output of `MC_χ` is presented on `Y` by a sheaf `G` of rank
 `r'` (`MCOutputOnY`), then `G` is a Euclidean stage for `U v` with error
 `ε + 4r/√q + r'/√(q - 1)` (`L2Stage.conf`); the last term pays for `x = 1`, using the bound
 `|h_mc E x| ≤ rank` from purity (`abs_h_mc_le`). For a class `P` of sheaves closed under the
 chain steps (`MCClosed`), `m` conference steps with arbitrary mask-and-permutation gaps give
 rank at most `3^m r` and error at most `ε + 4 (3^m - 1) r / √(q - 1)` (`L2Stage.chain`).
5. **Ordinary insertions (Section 6).** The normalized `Sym^k` of the Legendre sheaf is an exact
 Euclidean stage (`l2Stage_normSymPower`), so if it lies in an `MCClosed` class, the vector
 `(-1)^k U g₁ ⋯ U gₘ g₀ U_k(V/2) 1_Y` is within `4 (3^m - 1)(k + 1)/√(q - 1)` of the trace of a
 stage on `Y` of rank at most `3^m (k + 1)` (`exists_l2Stage_chain_normSymPower`).

Proved unconditionally: Sections 1–3, the mask, permutation and word steps, the conference step
in `torusL2` given the correction-rank bound, and the chain theorem given `MCClosed`.

Not done here:
- `MCClosed` is a hypothesis. It asks, for a class of sheaves on `Y` containing the inputs, that
 some `MC_χ` partner have correction rank at most `2r` and be presented on `Y` by a sheaf of the
 class of rank at most `3r`. For tame sheaves this is Katz's theorem that middle convolution
 keeps the singular locus `{0, 1, ∞}`, with the Euler–Poincaré rank count; neither is
 formalized. The necklace proof obtains the analogous facts from its own chain data:
 `RegularExpansion` (private to `NecklaceKatzSealing`, for `l = 2` only) gives lisseness of the
 forward transform on `𝔾_m`, and the presentation of the inverse transform on the punctured
 line uses the rank checks recorded in `Prefix`, which are specific to Kummer chains. So the
 necklace argument does not transfer as one lemma.
- Whether `Sym^k` of the Legendre sheaf has a regular expansion is not settled here. Heuristic:
 its trace over `𝔽_{q^n}` is a polynomial in the Legendre trace `a_n(x)` and `q^n`, products of
 quadratic character sums are character sums in more variables, so the trace should lie in the
 `Expansion` class; but that class is private, and a regular expansion alone gives only the
 forward step.
- The normalized trace of a full open path is not bounded from stage vectors: a trace with an
 ordinary insertion is `∑ₓ W(x, x) d(x)`, not a pairing of a row vector. The Frobenius
 sandwich bound applies once a matrix-level approximation is available.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

universe u

namespace Paley.Arithmetic.AppendixAL2

open Matrix
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics (vecNorm vecNorm_nonneg vecNorm_mulVec_le
  matOpNormLe_transpose)

/-! ## Section 1: the normalized Euclidean norm and the normalized Frobenius norm -/

section Euclid

variable {α : Type*} [Fintype α]

/-- The normalized squared Euclidean norm `|α|⁻¹ ∑ₓ v(x)²`. -/
def torusL2Sq (v : α → ℝ) : ℝ := (Fintype.card α : ℝ)⁻¹ * ∑ x, v x ^ 2

/-- The normalized Euclidean norm `(|α|⁻¹ ∑ₓ v(x)²)^{1/2}`. -/
def torusL2 (v : α → ℝ) : ℝ := Real.sqrt (torusL2Sq v)

theorem torusL2_nonneg (v : α → ℝ) : 0 ≤ torusL2 v := Real.sqrt_nonneg _

theorem torusL2_eq (v : α → ℝ) : torusL2 v = vecNorm v / Real.sqrt (Fintype.card α) := by
  rw [torusL2, torusL2Sq, Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg _)), Real.sqrt_inv,
    div_eq_inv_mul, vecNorm, dotProduct]
  simp_rw [sq]

theorem vecNorm_add_le (u v : α → ℝ) : vecNorm (u + v) ≤ vecNorm u + vecNorm v := by
  have ha := vecNorm_nonneg u
  have hb := vecNorm_nonneg v
  have hu : vecNorm u ^ 2 = u ⬝ᵥ u := Real.sq_sqrt (Quartet.dotProduct_self_nonneg u)
  have hv : vecNorm v ^ 2 = v ⬝ᵥ v := Real.sq_sqrt (Quartet.dotProduct_self_nonneg v)
  have hcs : u ⬝ᵥ v ≤ vecNorm u * vecNorm v :=
    (le_abs_self _).trans (Quartet.abs_dotProduct_le_sqrt u v)
  have hexp : (u + v) ⬝ᵥ (u + v) = u ⬝ᵥ u + 2 * (u ⬝ᵥ v) + v ⬝ᵥ v := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm v u]
    ring
  calc vecNorm (u + v) ≤ Real.sqrt ((vecNorm u + vecNorm v) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        rw [hexp]
        nlinarith
    _ = vecNorm u + vecNorm v := Real.sqrt_sq (add_nonneg ha hb)

/-- The triangle inequality for the normalized Euclidean norm. -/
theorem torusL2_add_le (u v : α → ℝ) : torusL2 (u + v) ≤ torusL2 u + torusL2 v := by
  rw [torusL2_eq, torusL2_eq, torusL2_eq, ← add_div]
  gcongr
  exact vecNorm_add_le u v

/-- **Operator-norm step.** A matrix of Euclidean operator norm at most `c` multiplies the
normalized Euclidean norm by at most `c`. -/
theorem torusL2_mulVec_le {A : Matrix α α ℝ} {c : ℝ} (hA : Quartet.matOpNormLe A c)
    (v : α → ℝ) : torusL2 (A *ᵥ v) ≤ c * torusL2 v := by
  rw [torusL2_eq, torusL2_eq, ← mul_div_assoc]
  gcongr
  exact vecNorm_mulVec_le hA v

/-- A uniform bound gives the same normalized Euclidean bound. -/
theorem torusL2_le_of_abs_le [Nonempty α] {v : α → ℝ} {ε : ℝ} (h : ∀ x, |v x| ≤ ε) :
    torusL2 v ≤ ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h (Classical.arbitrary α))
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [torusL2, torusL2Sq]
  calc Real.sqrt ((Fintype.card α : ℝ)⁻¹ * ∑ x, v x ^ 2)
      ≤ Real.sqrt ((Fintype.card α : ℝ)⁻¹ * ∑ _x : α, ε ^ 2) := by
        refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hc.le))
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h x) 2
    _ = ε := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hc.ne', one_mul, Real.sqrt_sq hε]

/-- A vector vanishing off one point `x₀` has normalized Euclidean norm `|v x₀| / √|α|`. -/
theorem torusL2_le_of_eq_zero_off {v : α → ℝ} (x₀ : α)
    (h : ∀ x, x ≠ x₀ → v x = 0) :
    torusL2 v ≤ |v x₀| / Real.sqrt (Fintype.card α) := by
  classical
  rw [torusL2_eq, vecNorm, dotProduct, Finset.sum_eq_single x₀ (fun x _ hx ↦ by
    rw [h x hx, mul_zero]) (fun h ↦ absurd (Finset.mem_univ _) h), ← sq, Real.sqrt_sq_eq_abs]

/-- **Cauchy–Schwarz pairing.** Replacing `a` by `b` in a normalized pairing with `w` costs at
most `‖a - b‖ ‖w‖` in normalized Euclidean norms. -/
theorem abs_pairing_sub_le (a b w : α → ℝ) :
    |(Fintype.card α : ℝ)⁻¹ * ∑ x, a x * w x - (Fintype.card α : ℝ)⁻¹ * ∑ x, b x * w x| ≤
      torusL2 (a - b) * torusL2 w := by
  have hc : (0 : ℝ) ≤ Fintype.card α := Nat.cast_nonneg _
  have h1 : ∑ x, (a x * w x - b x * w x) = (a - b) ⬝ᵥ w := by
    simp [dotProduct, sub_mul]
  rw [← mul_sub, ← Finset.sum_sub_distrib, h1, abs_mul, abs_inv, abs_of_nonneg hc,
    torusL2_eq, torusL2_eq, div_mul_div_comm, Real.mul_self_sqrt hc, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (Quartet.abs_dotProduct_le_sqrt (a - b) w)
    (inv_nonneg.mpr hc)

/-- The squared Frobenius norm `∑ᵢ ∑ⱼ M(i, j)²`. -/
def frobSq (M : Matrix α α ℝ) : ℝ := ∑ i, ∑ j, M i j ^ 2

/-- The normalized Frobenius norm `(|α|⁻¹ ∑ᵢ ∑ⱼ M(i, j)²)^{1/2}`; the identity has norm one. -/
def normFrob (M : Matrix α α ℝ) : ℝ := Real.sqrt ((Fintype.card α : ℝ)⁻¹ * frobSq M)

theorem normFrob_nonneg (M : Matrix α α ℝ) : 0 ≤ normFrob M := Real.sqrt_nonneg _

theorem frobSq_nonneg (M : Matrix α α ℝ) : 0 ≤ frobSq M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem frobSq_transpose (M : Matrix α α ℝ) : frobSq Mᵀ = frobSq M := by
  rw [frobSq, frobSq, Finset.sum_comm]
  rfl

theorem normFrob_transpose (M : Matrix α α ℝ) : normFrob Mᵀ = normFrob M := by
  rw [normFrob, normFrob, frobSq_transpose]

theorem frobSq_eq_sum_col (M : Matrix α α ℝ) :
    frobSq M = ∑ j, (fun i ↦ M i j) ⬝ᵥ (fun i ↦ M i j) := by
  rw [frobSq, Finset.sum_comm]
  simp [dotProduct, sq]

theorem frobSq_mul_left_le {A : Matrix α α ℝ} {a : ℝ} (hA : Quartet.matOpNormLe A a)
    (R : Matrix α α ℝ) : frobSq (A * R) ≤ a ^ 2 * frobSq R := by
  rw [frobSq_eq_sum_col, frobSq_eq_sum_col, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hcol : (fun i ↦ (A * R) i j) = A *ᵥ (fun i ↦ R i j) := by
    funext i
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hcol]
  exact hA.2 _

/-- Left multiplication by an operator of norm at most `a` multiplies the normalized Frobenius
norm by at most `a`. -/
theorem normFrob_mul_left_le {A : Matrix α α ℝ} {a : ℝ} (hA : Quartet.matOpNormLe A a)
    (R : Matrix α α ℝ) : normFrob (A * R) ≤ a * normFrob R := by
  rw [normFrob, normFrob, ← Real.sqrt_sq hA.1, ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (frobSq_mul_left_le hA R) (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Right multiplication by an operator of norm at most `b` multiplies the normalized Frobenius
norm by at most `b`. -/
theorem normFrob_mul_right_le {B : Matrix α α ℝ} {b : ℝ} (hB : Quartet.matOpNormLe B b)
    (R : Matrix α α ℝ) : normFrob (R * B) ≤ normFrob R * b := by
  rw [← normFrob_transpose, transpose_mul, mul_comm, ← normFrob_transpose R]
  exact normFrob_mul_left_le (matOpNormLe_transpose hB) Rᵀ

/-- **Normalized trace from the normalized Frobenius norm.** `|tr R| / |α| ≤ ‖R‖_F / √|α|`. -/
theorem abs_trace_div_le_normFrob (R : Matrix α α ℝ) :
    |R.trace / (Fintype.card α : ℝ)| ≤ normFrob R := by
  set c : ℝ := (Fintype.card α : ℝ) with hcdef
  have hc : 0 ≤ c := Nat.cast_nonneg _
  have hdiag : ∑ i, R i i ^ 2 ≤ frobSq R :=
    Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum (f := fun j ↦ R i j ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hcs : R.trace ^ 2 ≤ c * frobSq R := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ R i i) (fun _ ↦ (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    rw [Matrix.trace]
    exact h.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hdiag hc)
  refine Real.abs_le_sqrt ?_
  rcases eq_or_ne c 0 with h0 | h0
  · rw [h0, div_zero]
    have h := mul_nonneg (inv_nonneg.mpr hc) (frobSq_nonneg R)
    rw [zero_pow two_ne_zero]
    exact h
  · calc (R.trace / c) ^ 2 = c⁻¹ * (c⁻¹ * R.trace ^ 2) := by ring
      _ ≤ c⁻¹ * (c⁻¹ * (c * frobSq R)) := by gcongr
      _ = c⁻¹ * frobSq R := by field_simp

/-- **Frobenius error through bounded sandwiches.** If `M ≈ N` in normalized Frobenius norm,
then for all `A, B` of operator norms `a, b` the normalized traces of `A M B` and `A N B` differ
by at most `a ‖M - N‖_F b`. -/
theorem abs_normTrace_sandwich_sub_le {A B : Matrix α α ℝ} {a b : ℝ}
    (hA : Quartet.matOpNormLe A a) (hB : Quartet.matOpNormLe B b) (M N : Matrix α α ℝ) :
    |(A * M * B).trace / (Fintype.card α : ℝ) - (A * N * B).trace / (Fintype.card α : ℝ)| ≤
      a * normFrob (M - N) * b := by
  rw [← sub_div, ← Matrix.trace_sub, ← Matrix.sub_mul, ← Matrix.mul_sub]
  refine (abs_trace_div_le_normFrob _).trans ?_
  refine (normFrob_mul_right_le hB _).trans (mul_le_mul_of_nonneg_right ?_ hB.1)
  exact normFrob_mul_left_le hA _

end Euclid

/-! ## Section 2: unconditional Euclidean bounds for open paths -/

section OpenPath

open AppendixAAdmissible Polynomial Chebyshev

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The Hasse bound `|V(x)| ≤ 2` on the whole torus, from purity of the Legendre sheaf. -/
theorem abs_torusVertexV_le_two (hq : Fintype.card K % 4 = 1) (x : Kˣ) :
    |torusVertexV K x| ≤ 2 := by
  have : Fact (ringChar K ≠ 2) := ⟨Paley.Basic.ringChar_ne_two_of_card_mod_four hq⟩
  have h := AppendixAS3.abs_chebyshev_torus_le (K := K) 1 x
  rw [← AppendixASheaf.torusVertexV_eq_legendreV hq x] at h
  simp only [Nat.cast_one, U_one, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X] at h
  convert h using 2
  · ring
  · norm_num

/-- **Unconditional operator-norm bound for every open path**, with the Hasse bound and the
uniform Mellin bound discharged. -/
theorem matOpNormLe_evalOpenPath_uncond (hq : Fintype.card K % 4 = 1) (w : OpenPath) :
    Quartet.matOpNormLe (evalOpenPath K hq w) (openPathNormBound w) :=
  matOpNormLe_evalOpenPath hq (abs_torusVertexV_le_two hq)
    (MellinMultConv.norm_mellinSignedSum_le_two hq) w

theorem openPathNormBound_map_det (g : List DetLetter) : openPathNormBound (g.map .det) = 1 := by
  induction g with
  | nil => simp [openPathNormBound]
  | cons a g ih =>
    simp only [openPathNormBound, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih, openLetterNormBound, mul_one]

/-- **Euclidean error through an open path.** The normalized Euclidean distance of two vectors
grows by at most the operator-norm bound of the path, for every open path, unconditionally. -/
theorem torusL2_evalOpenPath_sub_le (hq : Fintype.card K % 4 = 1) (w : OpenPath)
    (u v : Kˣ → ℝ) :
    torusL2 (evalOpenPath K hq w *ᵥ u - evalOpenPath K hq w *ᵥ v) ≤
      openPathNormBound w * torusL2 (u - v) := by
  rw [← mulVec_sub]
  exact torusL2_mulVec_le (matOpNormLe_evalOpenPath_uncond hq w) _

/-- **Frobenius error inside open paths.** For all open paths `w₁, w₂` and matrices `M, N`, the
normalized traces of `w₁ M w₂` and `w₁ N w₂` differ by at most
`‖w₁‖ ‖M - N‖_F ‖w₂‖`, with normalized Frobenius norm, unconditionally. -/
theorem abs_normTrace_evalOpenPath_sandwich_sub_le (hq : Fintype.card K % 4 = 1)
    (w₁ w₂ : OpenPath) (M N : Matrix Kˣ Kˣ ℝ) :
    |(evalOpenPath K hq w₁ * M * evalOpenPath K hq w₂).trace / (Fintype.card Kˣ : ℝ) -
        (evalOpenPath K hq w₁ * N * evalOpenPath K hq w₂).trace / (Fintype.card Kˣ : ℝ)| ≤
      openPathNormBound w₁ * normFrob (M - N) * openPathNormBound w₂ :=
  abs_normTrace_sandwich_sub_le (matOpNormLe_evalOpenPath_uncond hq w₁)
    (matOpNormLe_evalOpenPath_uncond hq w₂) M N

end OpenPath

/-! ## Section 3: real torus traces of mask and permutation operators -/

section RealTrace

open AlgebraicGeometry CategoryTheory
open TameCurveBound LegendreSheaf AppendixAAdmissible AppendixASheaf AppendixAS3

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K]
  {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)]

/-- The real part of the torus trace of a sheaf on `Y`, extended by zero at `x = 1`. -/
def realTrace (ι : PadicAlgCl l →+* ℂ) (F : WeilSheaf K l (legendreBase K)) (x : Kˣ) : ℝ :=
  (torusTrace ι F x).re

omit [Fintype K] [DecidableEq K] in
theorem torusUnit_coe {x : Kˣ} (hx : (x : K) ∉ punctures K) : torusUnit hx = x :=
  Units.ext rfl

theorem torusTrace_of_mem (ι : PadicAlgCl l →+* ℂ) (F : WeilSheaf K l (legendreBase K)) {x : Kˣ}
    (hx : (x : K) ∈ punctures K) : torusTrace ι F x = 0 :=
  dite_eq_right_of_eq_false (eq_false (not_not.mpr hx)) ..

theorem torusTrace_of_not_mem (ι : PadicAlgCl l →+* ℂ) (F : WeilSheaf K l (legendreBase K))
    {x : Kˣ} (hx : (x : K) ∉ punctures K) :
    torusTrace ι F x =
      ι (F.traceFunction 1 (puncturedAffineLinePoint K (punctures K) x hx)) :=
  dite_eq_left hx

omit [Fintype K] [DecidableEq K] in
theorem one_mem_punctures : (1 : K) ∈ punctures K := by
  simp [punctures]

/-- The real torus trace vanishes at `x = 1`. -/
theorem realTrace_one (ι : PadicAlgCl l →+* ℂ) (F : WeilSheaf K l (legendreBase K)) :
    realTrace ι F 1 = 0 := by
  rw [realTrace, torusTrace_of_mem ι F (by exact one_mem_punctures), Complex.zero_re]

theorem permTorusMat_eq_zero_of_mem (π : Equiv.Perm (Fin 3)) {x z : Kˣ}
    (hx : (x : K) ∈ punctures K) (hz : (z : K) ∉ punctures K) : permTorusMat K π x z = 0 := by
  rw [permTorusMat_apply]
  refine ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ ?_)
  have hm : IsMark (some (x : K)) := (isMark_some_iff_mem_punctures _).mpr hx
  rw [← h, isMark_pgl2Act_iff] at hm
  exact hz ((isMark_some_iff_mem_punctures _).mp hm)

theorem realTrace_openPermSheaf (ι : PadicAlgCl l →+* ℂ) (π : Equiv.Perm (Fin 3))
    (F : WeilSheaf K l (legendreBase K)) :
    realTrace ι (openPermSheaf π F) = permTorusMat K π *ᵥ realTrace ι F := by
  funext x
  have h : torusTrace ι (openPermSheaf π F) x =
      ∑ y : Kˣ, (permTorusMat K π x y : ℂ) * torusTrace ι F y := by
    by_cases hx : (x : K) ∈ punctures K
    · rw [torusTrace_of_mem ι _ hx]
      refine (Finset.sum_eq_zero fun z _ ↦ ?_).symm
      by_cases hz : (z : K) ∈ punctures K
      · rw [torusTrace_of_mem ι _ hz, mul_zero]
      · rw [permTorusMat_eq_zero_of_mem π hx hz, Complex.ofReal_zero, zero_mul]
    · rw [torusTrace_of_not_mem ι _ hx, map_traceFunction_openPermSheaf, torusUnit_coe]
  rw [realTrace, h, Complex.re_sum, Matrix.mulVec, dotProduct]
  simp_rw [Complex.re_ofReal_mul, realTrace]

variable [Fact (ringChar K ≠ 2)]

theorem realTrace_openMaskSheaf (hq : Fintype.card K % 4 = 1) (ι : PadicAlgCl l →+* ℂ)
    (b₀ b₁ : Bool) (F : WeilSheaf K l (legendreBase K)) :
    realTrace ι (openMaskSheaf b₀ b₁ F) = maskMat K b₀ b₁ *ᵥ realTrace ι F := by
  funext x
  have h : torusTrace ι (openMaskSheaf b₀ b₁ F) x =
      (maskVal K b₀ b₁ x : ℂ) * torusTrace ι F x := by
    by_cases hx : (x : K) ∈ punctures K
    · rw [torusTrace_of_mem ι _ hx, torusTrace_of_mem ι _ hx, mul_zero]
    · rw [torusTrace_of_not_mem ι _ hx, torusTrace_of_not_mem ι _ hx,
        map_traceFunction_openMaskSheaf hq, torusUnit_coe]
  rw [realTrace, h, Complex.re_ofReal_mul, maskMat, Matrix.mulVec_diagonal, realTrace]

/-- Mask-and-permutation words act on real torus traces by their matrices. -/
theorem realTrace_openMaskPermSheaf (hq : Fintype.card K % 4 = 1) (ι : PadicAlgCl l →+* ℂ)
    (F : WeilSheaf K l (legendreBase K)) :
    ∀ g : List DetLetter, IsMaskPermWord g →
      realTrace ι (openMaskPermSheaf g F) = evalOpenPath K hq (g.map .det) *ᵥ realTrace ι F
  | [], _ => by simp [openMaskPermSheaf]
  | l :: g, hg => by
    have ih := realTrace_openMaskPermSheaf hq ι F g fun l' hl' ↦ hg l' (List.mem_cons_of_mem _ hl')
    have hl : l ≠ .confStep := hg l List.mem_cons_self
    rw [List.map_cons, evalOpenPath, ← Matrix.mulVec_mulVec, ← ih]
    cases l with
    | mask b₀ b₁ => exact realTrace_openMaskSheaf hq ι b₀ b₁ _
    | perm π => exact realTrace_openPermSheaf ι π _
    | confStep => exact absurd rfl hl

end RealTrace

/-! ## Section 4: Euclidean stages on `Y` and the conference step -/

section Stage

open AlgebraicGeometry CategoryTheory
open TameCurveBound LegendreSheaf AppendixAAdmissible AppendixASheaf AppendixAS3

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)]

theorem torusL2_neg {α : Type*} [Fintype α] (v : α → ℝ) : torusL2 (-v) = torusL2 v := by
  simp [torusL2, torusL2Sq]

theorem torusL2_sub_comm {α : Type*} [Fintype α] (a b : α → ℝ) :
    torusL2 (a - b) = torusL2 (b - a) := by
  rw [← neg_sub, torusL2_neg]

/-- **A Euclidean stage on `Y = 𝔸¹ \ {0, 1}`.** As a pointwise stage, but the real torus trace
is within `ε` of `v` in the normalized Euclidean norm on `Kˣ`, not at every point. -/
structure L2Stage (ι : PadicAlgCl l →+* ℂ) (F : WeilSheaf K l (legendreBase K)) (w : ℝ)
    (r : ℕ) (v : Kˣ → ℝ) (ε : ℝ) : Prop where
  lisse : F.IsLisse
  pure : F.IsPunctuallyPureOfWeight ι w
  geom : F.IsGeometricallyIrreducible
  rank : ∀ y, Module.finrank (PadicAlgCl l) (F.stalk y).carrier = r
  approx : torusL2 (realTrace ι F - v) ≤ ε

omit [Fact (ringChar K ≠ 2)] [Fact l.Prime] [Fact (ringChar K ≠ l)] in
/-- Mask-and-permutation words have Euclidean operator norm at most one. -/
theorem matOpNormLe_evalOpenPath_maskPerm (hq : Fintype.card K % 4 = 1) :
    ∀ g : List DetLetter, IsMaskPermWord g →
      Quartet.matOpNormLe (evalOpenPath K hq (g.map .det)) 1
  | [], _ => by simpa [evalOpenPath] using Quartet.matOpNormLe_one (α := Kˣ)
  | l :: g, hg => by
    have ih := matOpNormLe_evalOpenPath_maskPerm hq g fun l' hl' ↦
      hg l' (List.mem_cons_of_mem _ hl')
    have hl : l ≠ .confStep := hg l List.mem_cons_self
    rw [List.map_cons, evalOpenPath, ← one_mul (1 : ℝ)]
    refine Quartet.matOpNormLe_mul ?_ ih
    cases l with
    | mask b₀ b₁ => exact matOpNormLe_maskMat K b₀ b₁
    | perm π => exact matOpNormLe_permTorusMat K π
    | confStep => exact absurd rfl hl

namespace L2Stage

variable {ι : PadicAlgCl l →+* ℂ} {F : WeilSheaf K l (legendreBase K)} {w : ℝ} {r : ℕ}
  {v : Kˣ → ℝ} {ε : ℝ}

omit [Fact (ringChar K ≠ 2)] in
theorem mono (p : L2Stage ι F w r v ε) {ε' : ℝ} (h : ε ≤ ε') : L2Stage ι F w r v ε' :=
  { p with approx := p.approx.trans h }

omit [Fact (ringChar K ≠ 2)] in
/-- A pointwise stage is a Euclidean stage with the same error. -/
theorem of_abs_le (hl : F.IsLisse) (hp : F.IsPunctuallyPureOfWeight ι w)
    (hg : F.IsGeometricallyIrreducible)
    (hr : ∀ y, Module.finrank (PadicAlgCl l) (F.stalk y).carrier = r)
    (h : ∀ x, |realTrace ι F x - v x| ≤ ε) : L2Stage ι F w r v ε :=
  ⟨hl, hp, hg, hr, torusL2_le_of_abs_le h⟩

/-- **Masks act on Euclidean stages with no error growth.** -/
theorem mask (hq : Fintype.card K % 4 = 1) (p : L2Stage ι F w r v ε) (b₀ b₁ : Bool) :
    L2Stage ι (openMaskSheaf b₀ b₁ F) w r (maskMat K b₀ b₁ *ᵥ v) ε where
  lisse := isLisse_openMaskSheaf b₀ b₁ p.lisse
  pure := isPunctuallyPureOfWeight_openMaskSheaf b₀ b₁ p.pure
  geom := isGeometricallyIrreducible_openMaskSheaf b₀ b₁ p.geom
  rank y := by rw [finrank_stalk_openMaskSheaf, p.rank]
  approx := by
    rw [realTrace_openMaskSheaf hq, ← mulVec_sub]
    exact (torusL2_mulVec_le (matOpNormLe_maskMat K b₀ b₁) _).trans (by simpa using p.approx)

omit [Fact (ringChar K ≠ 2)] in
/-- **All six mark permutations act on Euclidean stages with no error growth.** -/
theorem perm (p : L2Stage ι F w r v ε) (π : Equiv.Perm (Fin 3)) :
    L2Stage ι (openPermSheaf π F) w r (permTorusMat K π *ᵥ v) ε where
  lisse := isLisse_openPermSheaf π p.lisse
  pure := isPunctuallyPureOfWeight_openPermSheaf π p.pure
  geom := isGeometricallyIrreducible_openPermSheaf π p.geom
  rank := finrank_stalk_openPermSheaf π p.rank
  approx := by
    rw [realTrace_openPermSheaf, ← mulVec_sub]
    exact (torusL2_mulVec_le (matOpNormLe_permTorusMat K π) _).trans (by simpa using p.approx)

/-- **Mask-and-permutation words act on Euclidean stages with no error growth.** -/
theorem word (hq : Fintype.card K % 4 = 1) (p : L2Stage ι F w r v ε) (g : List DetLetter)
    (hg : IsMaskPermWord g) :
    L2Stage ι (openMaskPermSheaf g F) w r (evalOpenPath K hq (g.map .det) *ᵥ v) ε where
  lisse := isLisse_openMaskPermSheaf g p.lisse
  pure := isPunctuallyPureOfWeight_openMaskPermSheaf g p.pure
  geom := isGeometricallyIrreducible_openMaskPermSheaf g p.geom
  rank := finrank_stalk_openMaskPermSheaf g p.rank
  approx := by
    rw [realTrace_openMaskPermSheaf hq ι F g hg, ← mulVec_sub]
    refine (torusL2_mulVec_le (matOpNormLe_evalOpenPath_maskPerm hq g hg) _).trans ?_
    rw [one_mul]
    exact p.approx

omit [Fact (ringChar K ≠ 2)] in
/-- **Pairing with a Euclidean stage.** Replacing the stage vector by the real trace in a
normalized pairing with any `z` costs at most `ε ‖z‖`. -/
theorem abs_pairing_sub_le (p : L2Stage ι F w r v ε) (z : Kˣ → ℝ) :
    |(Fintype.card Kˣ : ℝ)⁻¹ * ∑ x, v x * z x -
        (Fintype.card Kˣ : ℝ)⁻¹ * ∑ x, realTrace ι F x * z x| ≤ ε * torusL2 z := by
  refine (AppendixAL2.abs_pairing_sub_le v (realTrace ι F) z).trans ?_
  rw [torusL2_sub_comm]
  exact mul_le_mul_of_nonneg_right p.approx (torusL2_nonneg z)

end L2Stage

omit [DecidableEq K] [Fact (ringChar K ≠ 2)] in
/-- Any property of sheaves on punctured lines is carried along `transportPunctures`. -/
theorem transportPunctures_of {S S' : Finset K} (e : S = S')
    (P : ∀ T : Finset K, WeilSheaf K l (puncturedAffineLine K T) → Prop)
    {F : WeilSheaf K l (puncturedAffineLine K S)} (h : P S F) :
    P S' (transportPunctures e F) := by
  subst e
  exact h

/-- The Katz input datum of a sheaf on `Y`, on `𝔸¹ \ insert 0 {1}` with the empty mask. -/
abbrev katzDatum (F : WeilSheaf K l (legendreBase K))
    (hF : (transportPunctures (punctures_eq K) F).IsLisse) : WeilSheaf.LisseOnDenseOpen K l :=
  NecklaceMC.maskedDatum _ ∅ (Finset.empty_subset _) (transportPunctures (punctures_eq K) F) hF

/-- The pointwise conference comparison for a sheaf of weight `0` and rank `r` on `Y`, with an
explicit intermediate Fourier partner `Q`. -/
theorem abs_conf_realTrace_sub_h_mc_le (hq : Fintype.card K % 4 = 1)
    {ι : PadicAlgCl l →+* ℂ} {F : WeilSheaf K l (legendreBase K)} {r : ℕ}
    (hw : F.IsPunctuallyPureOfWeight ι 0)
    (hr : ∀ y, Module.finrank (PadicAlgCl l) (F.stalk y).carrier = r)
    {hF : (transportPunctures (punctures_eq K) F).IsLisse}
    {ψ : AddChar K (PadicAlgCl l)} (hψ : ψ ≠ 1) {Q E : WeilSheaf.LisseOnDenseOpen K l}
    (hFT : (katzDatum F hF).IsFourierPartner ψ Q)
    (hInv : Q.kummerTwist.IsFourierPartner ψ⁻¹ E)
    (hc : NecklaceMC.correctionRank Q ≤ 2 * r) (x : Kˣ) :
    |(confTorusOp K *ᵥ realTrace ι F) x - NecklaceMC.h_mc ι ψ E x| ≤
      4 * r / Real.sqrt (Fintype.card K) := by
  have hw' : (transportPunctures (punctures_eq K) F).IsPunctuallyPureOfWeight ι 0 :=
    transportPunctures_of (punctures_eq K) (fun _ G ↦ G.IsPunctuallyPureOfWeight ι 0) hw
  obtain ⟨a, ha⟩ := (puncturedAffineLine K (insert 0 {1}) ↘ Spec (.of K)).exists_mem_finitePoints
  have hrk : Module.finrank (PadicAlgCl l)
      ((transportPunctures (punctures_eq K) F).stalk ⟨a, ha⟩).carrier ≤ r :=
    (transportPunctures_of (punctures_eq K)
      (fun _ G ↦ ∀ a, Module.finrank (PadicAlgCl l) (G.stalk a).carrier = r) hr _).le
  have h := NecklaceMC.regular_step_bound_of_partners (z := 1) hψ hw' hFT hInv hrk hc (by simp) x
  have h2 : ∑ y : Kˣ, confTorusOp K x y * (torusTrace ι F y).re =
      convOp (fun t ↦ NecklaceMC.h_raw ι (transportPunctures (punctures_eq K) F) t) x := by
    simp_rw [re_torusTrace, ← h_raw_transportPunctures ι (punctures_eq K) F]
    exact sum_confTorusOp_h_raw hq (Finset.mem_insert_self 0 {1}) ι _ x
  change |∑ y : Kˣ, confTorusOp K x y * (torusTrace ι F y).re - NecklaceMC.h_mc ι ψ E x| ≤ _
  rw [h2]
  simp only [Paley.Arithmetic.mask, Finset.prod_empty, one_mul, Finset.card_singleton] at h
  exact h.trans (le_of_eq (by norm_num))

namespace L2Stage

variable {ι : PadicAlgCl l →+* ℂ} {F : WeilSheaf K l (legendreBase K)} {r : ℕ}
  {v : Kˣ → ℝ} {ε : ℝ}

/-- **The conference step in the Euclidean norm, with additive error.** If the stage vector
`v` is within `ε` of the real trace of a weight-`0` stage of rank `r`, and the intermediate
Fourier partner of a Katz partner `E` has correction rank at most `2r`, then the conference
kernel applied to `v` is within `ε + 4r/√q` of the normalized trace `h_mc E`. The error
adds `4r/√q`; it is not multiplied by `√q`, because the conference kernel has operator norm at
most one. -/
theorem torusL2_conf_sub_h_mc_le (hq : Fintype.card K % 4 = 1) (p : L2Stage ι F 0 r v ε)
    {hF : (transportPunctures (punctures_eq K) F).IsLisse}
    {ψ : AddChar K (PadicAlgCl l)} (hψ : ψ ≠ 1) {Q E : WeilSheaf.LisseOnDenseOpen K l}
    (hFT : (katzDatum F hF).IsFourierPartner ψ Q)
    (hInv : Q.kummerTwist.IsFourierPartner ψ⁻¹ E)
    (hc : NecklaceMC.correctionRank Q ≤ 2 * r) :
    torusL2 (confTorusOp K *ᵥ v - fun x : Kˣ ↦ NecklaceMC.h_mc ι ψ E x) ≤
      ε + 4 * r / Real.sqrt (Fintype.card K) := by
  have hsplit : confTorusOp K *ᵥ v - (fun x : Kˣ ↦ NecklaceMC.h_mc ι ψ E x) =
      confTorusOp K *ᵥ (v - realTrace ι F) +
        (confTorusOp K *ᵥ realTrace ι F - fun x : Kˣ ↦ NecklaceMC.h_mc ι ψ E x) := by
    rw [mulVec_sub]
    abel
  rw [hsplit]
  refine (torusL2_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (torusL2_mulVec_le (matOpNormLe_confTorusOp hq) _).trans ?_
    rw [one_mul, torusL2_sub_comm]
    exact p.approx
  · exact torusL2_le_of_abs_le fun x ↦
      abs_conf_realTrace_sub_h_mc_le hq p.pure p.rank hψ hFT hInv hc x

end L2Stage

end Stage

/-! ## Section 5: the output of `MC_χ` as the next stage, and chains of conference steps -/

section Chain

open AlgebraicGeometry CategoryTheory
open TameCurveBound LegendreSheaf AppendixAAdmissible AppendixASheaf AppendixAS3

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)]

/-- The normalized `MC_χ` trace is bounded by the generic rank of the normalized output, at
every rational point of `𝔸¹`, when the normalized output is pure of weight `0`. -/
theorem abs_h_mc_le {ι : PadicAlgCl l →+* ℂ} {ψ : AddChar K (PadicAlgCl l)} (hψ : ψ ≠ 1)
    {E : WeilSheaf.LisseOnDenseOpen K l}
    (hw : (KatzMC.normalize E).sheaf.IsPunctuallyPureOfWeight ι 0)
    (a : (KatzMC.normalize E).U.finitePoints) (x : K) :
    |NecklaceMC.h_mc ι ψ E x| ≤
      Module.finrank (PadicAlgCl l) ((KatzMC.normalize E).sheaf.stalk a).carrier := by
  rw [NecklaceMC.h_mc_eq_normalize, one_mul]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, NecklaceMC.norm_gaussPhase hψ, one_mul]
  refine (NecklaceMC.norm_lineValue_le hw x).trans ?_
  exact_mod_cast NecklaceMC.finrank_stalk_directImage_le _ a _

/-- **The `MC_χ` output as a sheaf on `Y`.** The data that let the Katz output `E` serve as the
next stage: a lisse, pure of weight `0`, geometrically irreducible sheaf `G` on
`Y = 𝔸¹ \ {0, 1}` of constant rank `r'` whose real trace is the normalized `MC_χ` trace
`h_mc E` at every point of `Y(K)`, with the Tate-normalized output pure of weight `0` and of
generic rank at most `r'`. This is what "`MC_χ(F)` is lisse on `Y` of rank `r'`" provides. -/
structure MCOutputOnY (ι : PadicAlgCl l →+* ℂ) (ψ : AddChar K (PadicAlgCl l))
    (E : WeilSheaf.LisseOnDenseOpen K l) (G : WeilSheaf K l (legendreBase K)) (r' : ℕ) :
    Prop where
  lisse : G.IsLisse
  pure : G.IsPunctuallyPureOfWeight ι 0
  geom : G.IsGeometricallyIrreducible
  rank : ∀ y, Module.finrank (PadicAlgCl l) (G.stalk y).carrier = r'
  trace : ∀ x : Kˣ, (x : K) ∉ punctures K → realTrace ι G x = NecklaceMC.h_mc ι ψ E x
  normPure : (KatzMC.normalize E).sheaf.IsPunctuallyPureOfWeight ι 0
  normRank : ∃ a, Module.finrank (PadicAlgCl l) ((KatzMC.normalize E).sheaf.stalk a).carrier ≤ r'

namespace L2Stage

variable {ι : PadicAlgCl l →+* ℂ} {F : WeilSheaf K l (legendreBase K)} {r : ℕ}
  {v : Kˣ → ℝ} {ε : ℝ}

/-- **One conference step, stage to stage.** If `MC_χ(F)` is presented on `Y` by `G` of rank
`r'`, then `G` is a Euclidean stage for the vector `U v`, with error
`ε + 4r/√q + r'/√(q - 1)`. The last term pays for the point `x = 1`, where the stage trace is
extended by zero but `h_mc E` need not vanish. -/
theorem conf (hq : Fintype.card K % 4 = 1) (p : L2Stage ι F 0 r v ε)
    {hF : (transportPunctures (punctures_eq K) F).IsLisse}
    {ψ : AddChar K (PadicAlgCl l)} (hψ : ψ ≠ 1) {Q E : WeilSheaf.LisseOnDenseOpen K l}
    (hFT : (katzDatum F hF).IsFourierPartner ψ Q)
    (hInv : Q.kummerTwist.IsFourierPartner ψ⁻¹ E)
    (hc : NecklaceMC.correctionRank Q ≤ 2 * r)
    {G : WeilSheaf K l (legendreBase K)} {r' : ℕ} (hG : MCOutputOnY ι ψ E G r') :
    L2Stage ι G 0 r' (confTorusOp K *ᵥ v)
      (ε + 4 * r / Real.sqrt (Fintype.card K) + r' / Real.sqrt (Fintype.card Kˣ)) where
  lisse := hG.lisse
  pure := hG.pure
  geom := hG.geom
  rank := hG.rank
  approx := by
    set h : Kˣ → ℝ := fun x ↦ NecklaceMC.h_mc ι ψ E x
    have hsplit : realTrace ι G - confTorusOp K *ᵥ v =
        (realTrace ι G - h) + (h - confTorusOp K *ᵥ v) := by abel
    have h1 : torusL2 (realTrace ι G - h) ≤ r' / Real.sqrt (Fintype.card Kˣ) := by
      refine (torusL2_le_of_eq_zero_off 1 fun x hx ↦ ?_).trans ?_
      · have hx' : (x : K) ∉ punctures K :=
          not_mem_punctures_of_ne_one fun h ↦ hx (Units.val_eq_one.mp h)
        rw [Pi.sub_apply, hG.trace x hx', sub_self]
      · rw [Pi.sub_apply, realTrace_one, zero_sub, abs_neg]
        obtain ⟨a, ha⟩ := hG.normRank
        gcongr
        exact (abs_h_mc_le hψ hG.normPure a _).trans (by exact_mod_cast ha)
    have h2 := p.torusL2_conf_sub_h_mc_le hq hψ hFT hInv hc
    rw [torusL2_sub_comm] at h2
    rw [hsplit]
    refine (torusL2_add_le _ _).trans ?_
    linarith

end L2Stage

/-- The open path `U g₁ U g₂ ⋯ U gₘ` of `m` conference steps separated by deterministic gaps
(`gs = [g₁, …, gₘ]`; the conference step `U` of `g₁` is applied last). -/
def chainPath : List (List DetLetter) → OpenPath
  | [] => []
  | g :: gs => .det .confStep :: (g.map .det ++ chainPath gs)

/-- **The isolated geometric input: a class of sheaves on `Y` closed under the chain steps.**
`P` is closed under mask-and-permutation words, and for every sheaf in `P` that is lisse on
`Y`, pure of weight `0`, geometrically irreducible and of constant rank `r`, some Katz `MC_χ`
partner `E` has correction rank at most `2r` and is presented on `Y` by a sheaf in `P` of rank
at most `3r`. For a class of tame sheaves this is Katz's theorem that middle convolution keeps
the singular locus `{0, 1, ∞}`, with the Euler–Poincaré rank count; neither is formalized. -/
structure MCClosed (ι : PadicAlgCl l →+* ℂ) (ψ : AddChar K (PadicAlgCl l))
    (P : WeilSheaf K l (legendreBase K) → Prop) : Prop where
  word : ∀ F g, IsMaskPermWord g → P F → P (openMaskPermSheaf g F)
  mc : ∀ F r, P F → F.IsLisse → F.IsPunctuallyPureOfWeight ι 0 →
    F.IsGeometricallyIrreducible →
    (∀ y, Module.finrank (PadicAlgCl l) (F.stalk y).carrier = r) →
    ∃ (hF : (transportPunctures (punctures_eq K) F).IsLisse)
      (Q E : WeilSheaf.LisseOnDenseOpen K l),
      (katzDatum F hF).IsFourierPartner ψ Q ∧ Q.kummerTwist.IsFourierPartner ψ⁻¹ E ∧
        NecklaceMC.correctionRank Q ≤ 2 * r ∧
        ∃ (G : WeilSheaf K l (legendreBase K)) (r' : ℕ), r' ≤ 3 * r ∧ P G ∧
          MCOutputOnY ι ψ E G r'

omit [Fact (ringChar K ≠ 2)] [Fact l.Prime] [Fact (ringChar K ≠ l)] in
theorem evalOpenPath_chainPath_cons (hq : Fintype.card K % 4 = 1) (g : List DetLetter)
    (gs : List (List DetLetter)) (v : Kˣ → ℝ) :
    evalOpenPath K hq (chainPath (g :: gs)) *ᵥ v =
      confTorusOp K *ᵥ (evalOpenPath K hq (g.map .det) *ᵥ (evalOpenPath K hq (chainPath gs) *ᵥ v))
    := by
  rw [chainPath, evalOpenPath, evalOpenPath_append]
  simp only [← mulVec_mulVec]
  rfl

omit [Fact (ringChar K ≠ 2)] in
theorem sqrt_card_units_le : Real.sqrt (Fintype.card Kˣ) ≤ Real.sqrt (Fintype.card K) := by
  refine Real.sqrt_le_sqrt ?_
  have h : Fintype.card Kˣ ≤ Fintype.card K := by
    rw [Fintype.card_units]
    exact Nat.sub_le _ _
  exact_mod_cast h

namespace L2Stage

variable {ι : PadicAlgCl l →+* ℂ}

/-- **Chaining `m` conference steps.** For a class `P` closed under the chain steps, a
Euclidean stage `F ∈ P` of rank `r` and error `ε` for `v`, and `m` mask-and-permutation gaps,
there is a stage `G ∈ P` of rank at most `3^m r` for the vector `U g₁ ⋯ U gₘ v` with Euclidean
error at most `ε + 4 (3^m - 1) r / √(q - 1)`. The errors add; nothing is multiplied by `√q`. -/
theorem chain (hq : Fintype.card K % 4 = 1) {ψ : AddChar K (PadicAlgCl l)} (hψ : ψ ≠ 1)
    {P : WeilSheaf K l (legendreBase K) → Prop} (hC : MCClosed ι ψ P) :
    ∀ gs : List (List DetLetter), (∀ g ∈ gs, IsMaskPermWord g) →
      ∀ {F : WeilSheaf K l (legendreBase K)} {r : ℕ} {v : Kˣ → ℝ} {ε : ℝ},
        P F → L2Stage ι F 0 r v ε →
        ∃ (G : WeilSheaf K l (legendreBase K)) (r' : ℕ), P G ∧ r' ≤ 3 ^ gs.length * r ∧
          L2Stage ι G 0 r' (evalOpenPath K hq (chainPath gs) *ᵥ v)
            (ε + 4 * ((3 : ℝ) ^ gs.length - 1) * r / Real.sqrt (Fintype.card Kˣ))
  | [], _, F, r, v, ε, hF, p => ⟨F, r, hF, by simp, by simpa [chainPath, evalOpenPath] using p⟩
  | g :: gs, hgs, F, r, v, ε, hF, p => by
    obtain ⟨G₁, r₁, hG₁, hr₁, p₁⟩ :=
      chain hq hψ hC gs (fun g' hg' ↦ hgs g' (List.mem_cons_of_mem _ hg')) hF p
    have hg : IsMaskPermWord g := hgs g List.mem_cons_self
    have p₂ := p₁.word hq g hg
    obtain ⟨hF₂, Q, E, hFT, hInv, hc, G, r', hr', hG, hGE⟩ :=
      hC.mc _ r₁ (hC.word _ g hg hG₁) p₂.lisse p₂.pure p₂.geom p₂.rank
    have p₃ := p₂.conf hq hψ hFT hInv hc hGE
    refine ⟨G, r', hG, ?_, ?_⟩
    · rw [List.length_cons, pow_succ]
      calc r' ≤ 3 * r₁ := hr'
        _ ≤ 3 * (3 ^ gs.length * r) := Nat.mul_le_mul_left 3 hr₁
        _ = 3 ^ gs.length * 3 * r := by ring
    rw [evalOpenPath_chainPath_cons]
    refine p₃.mono ?_
    have hs : 0 < Real.sqrt (Fintype.card Kˣ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
    have h4 : 4 * (r₁ : ℝ) / Real.sqrt (Fintype.card K) ≤
        4 * (r₁ : ℝ) / Real.sqrt (Fintype.card Kˣ) :=
      div_le_div_of_nonneg_left (by positivity) hs sqrt_card_units_le
    have hr₁' : (r₁ : ℝ) ≤ 3 ^ gs.length * r := by exact_mod_cast hr₁
    have hr'' : (r' : ℝ) ≤ 3 * r₁ := by exact_mod_cast hr'
    have hX : 0 ≤ (3 : ℝ) ^ gs.length * r := by positivity
    have hsum : 4 * ((3 : ℝ) ^ gs.length - 1) * r / Real.sqrt (Fintype.card Kˣ) +
        4 * (r₁ : ℝ) / Real.sqrt (Fintype.card Kˣ) + (r' : ℝ) / Real.sqrt (Fintype.card Kˣ) ≤
        4 * ((3 : ℝ) ^ (gs.length + 1) - 1) * r / Real.sqrt (Fintype.card Kˣ) := by
      rw [← add_div, ← add_div, div_le_div_iff_of_pos_right hs, pow_succ]
      nlinarith
    rw [List.length_cons]
    linarith

end L2Stage

end Chain

/-! ## Section 6: ordinary insertions as the start of a chain -/

section SymPower

open AlgebraicGeometry CategoryTheory Polynomial Chebyshev
open TameCurveBound LegendreSheaf LegendreSymPower AppendixAAdmissible AppendixASheaf AppendixAS3

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)]

/-- The indicator of `Y(K) = K \ {0, 1}` on the torus `Kˣ`. -/
def yInd (K : Type*) [Field K] [DecidableEq K] (x : Kˣ) : ℝ :=
  if (x : K) ∈ punctures K then 0 else 1

omit [Fact (ringChar K ≠ 2)] [Fact l.Prime] [Fact (ringChar K ≠ l)] in
theorem evalOpenPath_singleton_ordinary (hq : Fintype.card K % 4 = 1) (d : ℕ) :
    evalOpenPath K hq [.ordinary d] = ordinaryOp K d := by
  simp [evalOpenPath, evalOpenLetter]

/-- `Sym^k` of the Legendre sheaf, Tate-normalized to weight `0` by `q^{-k/2}`. -/
def normSymPower (ι : PadicAlgCl l →+* ℂ) (k : ℕ) : WeilSheaf K l (legendreBase K) :=
  (legendreSymPower K l k).constantTwist (MellinMultConv.halfTwist K l ι ^ k)

variable (ι : PadicAlgCl l →+* ℂ) (k : ℕ)

omit [DecidableEq K] [Fact (ringChar K ≠ 2)] [Fact (ringChar K ≠ l)] in
theorem norm_map_halfTwist_pow :
    ‖ι ((MellinMultConv.halfTwist K l ι ^ k : (PadicAlgCl l)ˣ) : PadicAlgCl l)‖ =
      (Nat.card K : ℝ) ^ (-(k : ℝ) / 2) := by
  rw [Units.val_pow_eq_pow_val, map_pow, MellinMultConv.map_halfTwist, norm_pow, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Nat.card_eq_fintype_card, Real.sqrt_eq_rpow, neg_div, Real.rpow_neg (by positivity),
    inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 2
  ring

/-- **Exact trace of the normalized symmetric power.** On the torus its real trace is
`(-1)^k U_k(V/2)` on `Y(K)` and `0` at `x = 1`. -/
theorem realTrace_normSymPower (hq : Fintype.card K % 4 = 1) :
    realTrace ι (normSymPower ι k) = (-1 : ℝ) ^ k • (ordinaryOp K (k + 1) *ᵥ yInd K) := by
  funext x
  rw [Pi.smul_apply, smul_eq_mul, ordinaryOp, mulVec_diagonal, yInd]
  by_cases hx : (x : K) ∈ punctures K
  · rw [realTrace, torusTrace_of_mem ι _ hx, ite_eq_left_of_eq_true _ _ (eq_true hx)]
    simp
  · rw [realTrace, torusTrace_of_not_mem ι _ hx, ite_eq_right_of_eq_false _ _ (eq_false hx),
      normSymPower,
      WeilSheaf.traceFunction_constantTwist, pow_one, map_mul, ← legendreBasePoint_eq hx,
      map_traceFunction_legendreSymPower_signed ι k (x : K), Units.val_pow_eq_pow_val, map_pow,
      MellinMultConv.map_halfTwist, ← torusVertexV_eq_legendreV hq]
    have hs : (Real.sqrt (Fintype.card K)) ^ k = (Fintype.card K : ℝ) ^ ((k : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1
      ring
    have hpos : 0 < (Real.sqrt (Fintype.card K)) ^ k := by
      have : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
      positivity
    rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, Complex.re_ofReal_mul, ← hs]
    simp only [Nat.add_sub_cancel, Complex.ofReal_re, inv_pow]
    field_simp

/-- **The ordinary insertion as an exact Euclidean stage** of weight `0` and rank `k + 1` with
vector `(-1)^k U_k(V/2) 1_Y`. -/
theorem l2Stage_normSymPower (hq : Fintype.card K % 4 = 1) :
    L2Stage ι (normSymPower ι k) 0 (k + 1)
      ((-1 : ℝ) ^ k • (ordinaryOp K (k + 1) *ᵥ yInd K)) 0 := by
  refine L2Stage.of_abs_le
    (WeilSheaf.isLisse_constantTwist.mpr (isLisse_legendreSymPower K l k))
    ((isPunctuallyPureOfWeight_legendreSymPower K l ι k).constantTwist_zero
      (norm_map_halfTwist_pow ι k))
    (LegendreSymIrred.isGeometricallyIrreducible_legendreSymPower K l k) (fun y ↦ ?_)
    (fun x ↦ by rw [realTrace_normSymPower ι k hq, sub_self, abs_zero])
  obtain ⟨e⟩ := (legendreSymPower K l k).nonempty_equiv_stalk_constantTwist
    (MellinMultConv.halfTwist K l ι ^ k) y
  exact e.toLinearEquiv.finrank_eq.trans (finrank_stalk_legendreSymPower K l k y)

/-- **Conference chains after an ordinary insertion.** Let `P` be a class of sheaves on `Y`
closed under the chain steps (`MCClosed`) that contains the normalized `Sym^k` of the Legendre
sheaf. For every mask-and-permutation word `g₀` and gaps `gs = [g₁, …, gₘ]`, the open-path
vector `(-1)^k U g₁ ⋯ U gₘ g₀ U_k(V/2) 1_Y` is within `4 (3^m - 1)(k + 1)/√(q - 1)` in
normalized Euclidean norm of the real trace of a lisse, pure, geometrically irreducible sheaf on
`Y` in `P` of rank at most `3^m (k + 1)`. -/
theorem exists_l2Stage_chain_normSymPower (hq : Fintype.card K % 4 = 1) (g₀ : List DetLetter)
    (hg₀ : IsMaskPermWord g₀) (gs : List (List DetLetter)) (hgs : ∀ g ∈ gs, IsMaskPermWord g)
    {ψ : AddChar K (PadicAlgCl l)} (hψ : ψ ≠ 1) {P : WeilSheaf K l (legendreBase K) → Prop}
    (hC : MCClosed ι ψ P) (hS : P (normSymPower ι k)) :
    ∃ (G : WeilSheaf K l (legendreBase K)) (r' : ℕ), P G ∧ r' ≤ 3 ^ gs.length * (k + 1) ∧
      L2Stage ι G 0 r'
        ((-1 : ℝ) ^ k • (evalOpenPath K hq (chainPath gs ++ g₀.map .det ++ [.ordinary (k + 1)])
          *ᵥ yInd K))
        (4 * ((3 : ℝ) ^ gs.length - 1) * ((k + 1 : ℕ) : ℝ) / Real.sqrt (Fintype.card Kˣ)) := by
  have p := (l2Stage_normSymPower ι k hq).word hq g₀ hg₀
  obtain ⟨G, r', hG, hr, pG⟩ := L2Stage.chain hq hψ hC gs hgs (hC.word _ g₀ hg₀ hS) p
  refine ⟨G, r', hG, hr, ?_⟩
  rw [mulVec_smul, mulVec_smul, mulVec_mulVec, mulVec_mulVec,
    ← evalOpenPath_singleton_ordinary hq, ← evalOpenPath_append, ← evalOpenPath_append,
    zero_add] at pG
  exact pG

end SymPower

end Paley.Arithmetic.AppendixAL2
