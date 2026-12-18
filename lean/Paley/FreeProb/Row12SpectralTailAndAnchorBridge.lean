/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Row12TwoCopyOperatorBridge

import Mathlib.Tactic

/-!
# Row 12 (`5 / 8`): the spectral tail of the chart operator and the row split of `hcomp`

Closes the operator input left open in `Row12TwoCopyOperatorBridge` and reduces its comparison
hypothesis `hcomp` to two row-shape matched halves.

* `SpectralCalculus`: for a real symmetric `A`, `specFun hA f = U diag(f ∘ λ) U*` built from
 `Matrix.IsHermitian.spectral_theorem`, with `specFun hA id = A`, additivity, multiplicativity,
 powers, `tr f(A) = ∑ᵢ f(λᵢ)`, symmetry, and `f(A) ⪰ 0` when `f ≥ 0` on the spectrum.
* `SpectralTail`: the tail `E_ε = ∑_{λᵢ < -ε} (-λᵢ) uᵢ uᵢ*` (`tailPart`) and the negative part
 `(-A)_+ = E_0` (`negPart`). Exactly, `A + ε I + E_ε ⪰ 0`, `A + (-A)_+ ⪰ 0`,
 `τ((-A)_+²) = |ι|⁻¹ ∑ᵢ max (-λᵢ) 0 ²` and `τ((M I - A)^n) = |ι|⁻¹ ∑ᵢ (M - λᵢ)^n`. Markov on the
 eigenvalues below `-ε` gives `τ(E_ε²) (M + ε)^(m+2) ≤ (M + ε)² τ((M I - A)^(m+2))` whenever
 every `(M - λᵢ)^(m+2) ≥ 0` (`normTrace_tailPart_sq_mul_le`); for even exponents this holds for
 every `A`, so `exists_tail_majorant` needs no norm bound on `A`.
* `ChartSymm`: `𝓓* T_p 𝓓` is symmetric (`chartCompressed_isSymm`), from the symmetry of `B_b`,
 `X`, `P₀`, `N₀`, `R` and `Q(t)⁻¹` on `[-2, 2]`.
* `DoublyLog`: with `m(x) = ⌈K log log x⌉₊`, for each `0 ≤ r < 1` there is `K > 0` such that for
 every `c` and `η > 0`, eventually `m(x) ≥ 1` and `log x · (r^(2m) + c^(2m) / √x) ≤ η`
 (`exists_llExp_decay`).
* `ShiftedMoments`: the shifted frame bound `E_T ⟨v₂, T_p v₂⟩ ≥ -ε - √(τ(F²) τ(E²))` whenever
 `𝓓* T_p 𝓓 + ε I + E ⪰ 0` (`neg_sub_sqrt_le_chartOperatorForm`). The shift costs `ε τ(F) = ε`
 with no `√(log p)` factor. With `ChartShiftedMoments` (the even shifted moments
 `τ_p((M I - 𝓓* T_p 𝓓)^(2m)) ≤ M^(2m) + C^(2m) / √p` at `m = ⌈K log log p⌉₊`),
 `paleyCliqueConst_lt_fiveEighths_of_shifted_moments` proves `paleyCliqueConst < 5 / 8`
 from `hcomp` and the moments alone: the hypothesis `hop` of
 `paleyCliqueConst_lt_fiveEighths_of_twoCopy_operator_lower` is derived.
* `AnchorSplit`: the exact row split of `eq:twocol` on the chart. At a clique point the stacked
 row is `ℓ (1, D(V(x)), c_T(x), w₄(x))` with `ℓ = (|S| - 3)^(-1/2)`,
 `c_T(x) = (|S| - 4) / √q` (`chartInteriorRow_two`, using `|supp v_T| = |S| - 3`,
 `card_chartSupp`) and `w₄(x) = q^(-1/2) ∑_{y ∈ supp v_T, y ≠ x} D(V(y))`; off the support it is
 `(0, 0, (X v)(x), (X D(V) v)(x))`. Hence `chartTwoCopyEnergy = chartInteriorEnergy +
 chartExteriorEnergy` (`chartTwoCopyEnergy_eq_split`), and
 `paleyCliqueConst_lt_fiveEighths_of_shifted_moments_split` takes the interior and exterior
 comparisons separately.

## What remains open

Two hypotheses remain. The first is `ChartShiftedMoments`, the shifted moment bound itself for
the compressed chart operator. The second is the comparison: `finiteInteriorEnergy` against
`chartInteriorEnergy` and `finiteExteriorEnergy` against `chartExteriorEnergy`, each up to
`o(1)`. The rows now have the same shapes on both sides: `(1, t - c, c, c m)` against
`ℓ (1, D(V), c_S, w₄)` with `c_S = (|S| - 4) / √q → 5 / 8`, and `(0, 0, w, w')` on both sides.
What is not proved is the passage from one chart per ordered triple to independent marks
`(i, j, k, a)` on `S⁴`: identifying the chart vertex `V(x)` with `vertex S i j k a` (they differ
by `3 / √q` and the clamp), the fourth coordinate `w₄` with `c · mean S i j k`, and the chart
exterior rows with the masked rows `weight`, `weight'` over `z ∉ S` (the anchor resampling of
`lem:exmean`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Row12SpectralTailAndAnchorBridge

open Finset Filter Matrix Topology Unitary

/-! ## Spectral calculus for real symmetric matrices -/

section SpectralCalculus

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

/-- The spectral calculus `f(A) = U diag(f ∘ λ) U*` of a real symmetric matrix `A`. -/
def specFun (hA : A.IsHermitian) (f : ℝ → ℝ) : Matrix ι ι ℝ :=
  conjStarAlgAut ℝ _ hA.eigenvectorUnitary (diagonal (f ∘ hA.eigenvalues))

variable (hA : A.IsHermitian)

theorem specFun_id : specFun hA id = A := by
  conv_rhs => rw [hA.spectral_theorem]
  rfl

theorem specFun_add (f g : ℝ → ℝ) : specFun hA (f + g) = specFun hA f + specFun hA g := by
  rw [specFun, specFun, specFun, ← map_add, diagonal_add]
  rfl

theorem specFun_smul (c : ℝ) (f : ℝ → ℝ) : specFun hA (c • f) = c • specFun hA f := by
  rw [specFun, specFun, ← map_smul, ← diagonal_smul]
  rfl

theorem specFun_neg (f : ℝ → ℝ) : specFun hA (-f) = -specFun hA f := by
  rw [specFun, specFun, ← map_neg, diagonal_neg]
  rfl

theorem specFun_one : specFun hA 1 = 1 := by
  rw [specFun, ← map_one (conjStarAlgAut ℝ (Matrix ι ι ℝ) hA.eigenvectorUnitary),
    ← diagonal_one]
  rfl

theorem specFun_const (c : ℝ) : specFun hA (fun _ => c) = c • 1 := by
  rw [show (fun _ : ℝ => c) = c • (1 : ℝ → ℝ) by ext; simp, specFun_smul, specFun_one]

theorem specFun_mul (f g : ℝ → ℝ) : specFun hA (f * g) = specFun hA f * specFun hA g := by
  rw [specFun, specFun, specFun, ← map_mul, diagonal_mul_diagonal]
  rfl

theorem specFun_pow (f : ℝ → ℝ) (n : ℕ) : specFun hA (f ^ n) = specFun hA f ^ n := by
  rw [specFun, specFun, ← map_pow, diagonal_pow]
  rfl

theorem trace_specFun (f : ℝ → ℝ) : (specFun hA f).trace = ∑ i, f (hA.eigenvalues i) := by
  rw [specFun, conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul,
    trace_diagonal]
  rfl

theorem specFun_posSemidef {f : ℝ → ℝ} (hf : ∀ i, 0 ≤ f (hA.eigenvalues i)) :
    (specFun hA f).PosSemidef := by
  rw [specFun, conjStarAlgAut_apply, star_eq_conjTranspose]
  exact (posSemidef_diagonal_iff.mpr fun i => hf i).mul_mul_conjTranspose_same _

theorem specFun_isHermitian (f : ℝ → ℝ) : (specFun hA f).IsHermitian := by
  rw [IsHermitian, ← star_eq_conjTranspose, specFun, ← map_star, star_eq_conjTranspose,
    diagonal_conjTranspose]
  rfl

theorem specFun_isSymm (f : ℝ → ℝ) : (specFun hA f).IsSymm := by
  have h := specFun_isHermitian hA f
  rwa [isHermitian_iff_isSymm] at h

end SpectralCalculus

/-! ## The spectral tail below `-ε` and the shifted-moment majorant -/

section SpectralTail

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian)

/-- The negative tail profile `x ↦ -x` for `x < -ε`, and `0` otherwise. -/
def tailFun (ε : ℝ) (x : ℝ) : ℝ := if x < -ε then -x else 0

/-- The spectral tail `E_ε = ∑_{λᵢ < -ε} (-λᵢ) uᵢ uᵢ*` of `A` below `-ε`. -/
def tailPart (ε : ℝ) : Matrix ι ι ℝ := specFun hA (tailFun ε)

/-- The negative part `(-A)_+ = ∑ᵢ max (-λᵢ) 0 uᵢ uᵢ*`, the tail at `ε = 0`. -/
def negPart : Matrix ι ι ℝ := tailPart hA 0

theorem tailFun_nonneg {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) : 0 ≤ tailFun ε x := by
  unfold tailFun
  split_ifs with h <;> linarith

theorem tailFun_zero (x : ℝ) : tailFun 0 x = max (-x) 0 := by
  unfold tailFun
  split_ifs with h
  · rw [max_eq_left (by linarith)]
  · rw [max_eq_right (by linarith)]

theorem tailPart_isSymm (ε : ℝ) : (tailPart hA ε).IsSymm := specFun_isSymm hA _

theorem tailPart_posSemidef {ε : ℝ} (hε : 0 ≤ ε) : (tailPart hA ε).PosSemidef :=
  specFun_posSemidef hA fun _ => tailFun_nonneg hε _

/-- `A + ε I + E_ε ⪰ 0`: the eigenvalues are `λᵢ + ε ≥ 0` above `-ε` and `ε` below. -/
theorem add_smul_one_add_tailPart_posSemidef {ε : ℝ} (hε : 0 ≤ ε) :
    (A + ε • 1 + tailPart hA ε).PosSemidef := by
  have he : A + ε • 1 + tailPart hA ε = specFun hA (id + (fun _ => ε) + tailFun ε) := by
    rw [specFun_add, specFun_add, specFun_id, specFun_const, tailPart]
  rw [he]
  refine specFun_posSemidef hA fun i => ?_
  simp only [Pi.add_apply, id, tailFun]
  split_ifs with h <;> linarith

/-- `A + (-A)_+ ⪰ 0`. -/
theorem add_negPart_posSemidef : (A + negPart hA).PosSemidef := by
  simpa [negPart] using add_smul_one_add_tailPart_posSemidef hA (le_refl 0)

theorem negPart_isSymm : (negPart hA).IsSymm := tailPart_isSymm hA 0

theorem normTrace_tailPart_sq (ε : ℝ) :
    normTrace (tailPart hA ε * tailPart hA ε) =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, tailFun ε (hA.eigenvalues i) ^ 2 := by
  rw [tailPart, ← specFun_mul, normTrace, trace_specFun, div_eq_inv_mul]
  simp only [Pi.mul_apply, sq]

/-- `τ((-A)_+²) = |ι|⁻¹ ∑ᵢ (max (-λᵢ) 0)²`. -/
theorem normTrace_negPart_sq :
    normTrace (negPart hA * negPart hA) =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, max (-hA.eigenvalues i) 0 ^ 2 := by
  rw [negPart, normTrace_tailPart_sq]
  simp only [tailFun_zero]

/-- `τ((M I - A)^n) = |ι|⁻¹ ∑ᵢ (M - λᵢ)^n`. -/
theorem normTrace_shift_pow (M : ℝ) (n : ℕ) :
    normTrace ((M • 1 - A) ^ n) = (Fintype.card ι : ℝ)⁻¹ * ∑ i, (M - hA.eigenvalues i) ^ n := by
  have he : M • 1 - A = specFun hA ((fun _ => M) - id) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, specFun_add, specFun_neg, specFun_const, specFun_id]
  rw [he, ← specFun_pow, normTrace, trace_specFun, div_eq_inv_mul]
  simp only [Pi.pow_apply, Pi.sub_apply, id]

/-- The scalar Markov step: below `-ε`, `λ² (M + ε)^(m + 2) ≤ (M + ε)² (M - λ)^(m + 2)`. -/
theorem tailFun_sq_mul_le {M ε x : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε) (m : ℕ)
    (hx : 0 ≤ (M - x) ^ (m + 2)) :
    tailFun ε x ^ 2 * (M + ε) ^ (m + 2) ≤ (M + ε) ^ 2 * (M - x) ^ (m + 2) := by
  unfold tailFun
  split_ifs with h
  · have h1 : M + ε ≤ M - x := by linarith
    have h2 : (-x) ^ 2 ≤ (M - x) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h3 : (M + ε) ^ m ≤ (M - x) ^ m := pow_le_pow_left₀ (by linarith) h1 m
    have h4 : (-x) ^ 2 * (M + ε) ^ m ≤ (M - x) ^ 2 * (M - x) ^ m :=
      mul_le_mul h2 h3 (by positivity) (sq_nonneg _)
    calc (-x) ^ 2 * (M + ε) ^ (m + 2) = (M + ε) ^ 2 * ((-x) ^ 2 * (M + ε) ^ m) := by ring
      _ ≤ (M + ε) ^ 2 * ((M - x) ^ 2 * (M - x) ^ m) :=
          mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
      _ = (M + ε) ^ 2 * (M - x) ^ (m + 2) := by ring
  · rw [sq (0 : ℝ), zero_mul, zero_mul]
    exact mul_nonneg (sq_nonneg _) hx

/-- Moment-to-tail transfer: if every `(M - λᵢ)^(m + 2) ≥ 0` (automatic when `m` is even), then
`τ(E_ε²) (M + ε)^(m + 2) ≤ (M + ε)² τ((M I - A)^(m + 2))`. -/
theorem normTrace_tailPart_sq_mul_le {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε) (m : ℕ)
    (hpow : ∀ i, 0 ≤ (M - hA.eigenvalues i) ^ (m + 2)) :
    normTrace (tailPart hA ε * tailPart hA ε) * (M + ε) ^ (m + 2) ≤
      (M + ε) ^ 2 * normTrace ((M • 1 - A) ^ (m + 2)) := by
  rw [normTrace_tailPart_sq hA, normTrace_shift_pow hA]
  have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    tailFun_sq_mul_le hM hε m (hpow i)
  rw [← Finset.sum_mul, ← Finset.mul_sum] at h
  have hc : 0 ≤ (Fintype.card ι : ℝ)⁻¹ := by positivity
  calc _ = (Fintype.card ι : ℝ)⁻¹ *
        ((∑ i, tailFun ε (hA.eigenvalues i) ^ 2) * (M + ε) ^ (m + 2)) := by ring
    _ ≤ (Fintype.card ι : ℝ)⁻¹ * ((M + ε) ^ 2 * ∑ i, (M - hA.eigenvalues i) ^ (m + 2)) :=
        mul_le_mul_of_nonneg_left h hc
    _ = _ := by ring

theorem pow_nonneg_of_even_shift (M : ℝ) {n : ℕ} (hn : Even n) (i : ι) :
    0 ≤ (M - hA.eigenvalues i) ^ n := hn.pow_nonneg _

theorem pow_nonneg_of_eigenvalues_le {M : ℝ} (hM : ∀ i, hA.eigenvalues i ≤ M) (n : ℕ) (i : ι) :
    0 ≤ (M - hA.eigenvalues i) ^ n := pow_nonneg (sub_nonneg.mpr (hM i)) n

include hA in
/-- Target 1, finite form. For every real symmetric `A`, `ε ≥ 0`, `M ≥ 0` and even exponent
`2 (m + 1)`, there is a symmetric `E` with `A + ε I + E ⪰ 0` and
`τ(E²) (M + ε)^(2m + 2) ≤ (M + ε)² τ((M I - A)^(2m + 2))`. No norm bound on `A` is needed. -/
theorem exists_tail_majorant {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε) (m : ℕ) :
    ∃ E : Matrix ι ι ℝ, E.IsSymm ∧ (A + ε • 1 + E).PosSemidef ∧
      normTrace (E * E) * (M + ε) ^ (2 * m + 2) ≤
        (M + ε) ^ 2 * normTrace ((M • 1 - A) ^ (2 * m + 2)) :=
  ⟨tailPart hA ε, tailPart_isSymm hA ε, add_smul_one_add_tailPart_posSemidef hA hε,
    normTrace_tailPart_sq_mul_le hA hM hε (2 * m)
      (pow_nonneg_of_even_shift hA M (by exact ⟨m + 1, by ring⟩))⟩

end SpectralTail

/-! ## The compressed chart operator is symmetric -/

section ChartSymm

open Row12TwoCopyOperatorBridge CliqueFrameArithmeticBridge Paley.Tree
open scoped Kronecker

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

theorem isSymm_of_isHermitian {ι : Type*} {B : Matrix ι ι ℝ} (h : B.IsHermitian) : B.IsSymm :=
  isHermitian_iff_isSymm.mp h

theorem opBb_isSymm (hq : Fintype.card K % 4 = 1) (b : ℝ) : (Quartet.opBb K b).IsSymm := by
  rw [Quartet.opBb, IsSymm, transpose_add, transpose_smul, transpose_smul,
    (Quartet.opB0_isSymm hq).eq, (Quartet.opB1_isSymm hq).eq]

theorem chartAplus_isSymm (hq : Fintype.card K % 4 = 1) (b : ℝ) : (chartAplus K b).IsSymm := by
  rw [chartAplus, IsSymm, transpose_sub, transpose_sub, transpose_smul, transpose_smul,
    transpose_one, (opBb_isSymm hq b).eq, (Spectral.localX_isSymm hq).eq]

theorem chartAminus_isSymm (hq : Fintype.card K % 4 = 1) : (chartAminus K).IsSymm := by
  rw [chartAminus, IsSymm, transpose_add, transpose_mul, transpose_one,
    (Spectral.localX_isSymm hq).eq]

theorem kronecker_isSymm {ι : Type*} {A : Matrix ι ι ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.IsSymm) (hP : P.IsSymm) : (A ⊗ₖ P).IsSymm := by
  rw [IsSymm, ← kroneckerMap_transpose, hA.eq, hP.eq]

theorem chartRHS_isSymm (hq : Fintype.card K % 4 = 1) (b : ℝ) : (chartRHS K b).IsSymm := by
  rw [chartRHS, twoCopyRHS]
  exact (kronecker_isSymm (chartAplus_isSymm hq b)
    (isSymm_of_isHermitian fiveCert_weights_posDef.1.isHermitian)).add
    (kronecker_isSymm (chartAminus_isSymm hq)
      (isSymm_of_isHermitian fiveCert_weights_posDef.2.isHermitian))

theorem neg_two_le_clamp2 (x : ℝ) : -2 ≤ FiveFaceCliqueBridge.clamp2 x := le_max_left _ _

theorem clamp2_le_two (x : ℝ) : FiveFaceCliqueBridge.clamp2 x ≤ 2 :=
  max_le (by norm_num) (min_le_left _ _)

theorem chartG_isSymm (x : Spectral.localSet K) : (chartG K x).IsSymm := by
  have hR : fiveCertRᵀ = fiveCertR := (isSymm_of_isHermitian fiveCertR_posDef.isHermitian).eq
  have hQ := (isSymm_of_isHermitian
    (fiveCertQ_posDef (neg_two_le_clamp2 (Quartet.vertexV K x))
      (clamp2_le_two (Quartet.vertexV K x))).isHermitian).eq
  rw [chartG, twoCopiesG, IsSymm, transpose_sub, transpose_mul, transpose_mul, hR,
    transpose_nonsing_inv, hQ, Matrix.mul_assoc]

theorem blockDiag_isSymm {ι : Type*} [DecidableEq ι] {G : ι → Matrix (Fin 4) (Fin 4) ℝ}
    (hG : ∀ x, (G x).IsSymm) : (Row12TwoCopyOperatorBridge.blockDiag G).IsSymm := by
  ext p q
  simp only [transpose_apply, Row12TwoCopyOperatorBridge.blockDiag]
  by_cases h : p.1 = q.1
  · rw [ite_eq_left h.symm, ite_eq_left h, h, ← transpose_apply (G q.1) q.2 p.2, (hG q.1).eq]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

theorem chartLHS_isSymm : (chartLHS K).IsSymm := by
  rw [chartLHS, twoCopyLHS, IsSymm, transpose_mul, transpose_mul, transpose_transpose,
    (blockDiag_isSymm chartG_isSymm).eq, ← Matrix.mul_assoc]

theorem chartTp_isSymm (hq : Fintype.card K % 4 = 1) (b : ℝ) : (chartTp K b).IsSymm := by
  rw [chartTp, IsSymm, transpose_sub, (chartRHS_isSymm hq b).eq, (chartLHS_isSymm (K := K)).eq]

/-- The compressed chart operator `𝓓* T_p 𝓓` is symmetric. -/
theorem chartCompressed_isSymm (hq : Fintype.card K % 4 = 1) (d : ℝ → ℝ) (b : ℝ) :
    (chartCompressed (K := K) d b).IsSymm := by
  rw [chartCompressed, IsSymm, transpose_mul, transpose_mul, transpose_transpose,
    (chartTp_isSymm hq b).eq, Matrix.mul_assoc]

theorem chartCompressed_isHermitian (hq : Fintype.card K % 4 = 1) (d : ℝ → ℝ) (b : ℝ) :
    (chartCompressed (K := K) d b).IsHermitian :=
  isHermitian_iff_isSymm.mpr (chartCompressed_isSymm hq d b)

end ChartSymm

/-! ## Doubly logarithmic decay of the shifted-moment majorant -/

section DoublyLog

/-- The exponent `m(x) = ⌈K log log x⌉₊` of `prop:transfer`. -/
def llExp (K x : ℝ) : ℕ := ⌈K * Real.log (Real.log x)⌉₊

theorem pow_eq_exp_mul_log {r : ℝ} (hr : 0 < r) (m : ℕ) :
    r ^ m = Real.exp (m * Real.log r) := by
  rw [Real.exp_natCast_mul, Real.exp_log hr]

/-- The geometric term: for `0 < r < 1` and `K = 2 / log (1 / r)`, `r^(2 m(x)) ≤ (log x)⁻²`. -/
theorem pow_llExp_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {x : ℝ} (hx : 1 < Real.log x) :
    r ^ (2 * llExp (2 / -Real.log r) x) ≤ (Real.log x)⁻¹ ^ 2 := by
  set L := Real.log x with hLdef
  have hL0 : 0 < L := by linarith
  have hLL : 0 < Real.log L := Real.log_pos hx
  have hlr : Real.log r < 0 := Real.log_neg hr0 hr1
  set m := llExp (2 / -Real.log r) x with hmdef
  have hm : 2 / -Real.log r * Real.log L ≤ m := Nat.le_ceil _
  have h1 : r ^ (2 * m) ≤ r ^ m := pow_le_pow_of_le_one hr0.le hr1.le (by omega)
  have h2 : (m : ℝ) * Real.log r ≤ 2 / -Real.log r * Real.log L * Real.log r :=
    mul_le_mul_of_nonpos_right hm hlr.le
  have h3 : 2 / -Real.log r * Real.log L * Real.log r = -Real.log L + -Real.log L := by
    have hne : Real.log r ≠ 0 := hlr.ne
    field_simp
    ring
  calc r ^ (2 * m) ≤ r ^ m := h1
    _ = Real.exp (m * Real.log r) := pow_eq_exp_mul_log hr0 m
    _ ≤ Real.exp (-Real.log L + -Real.log L) := Real.exp_le_exp.mpr (h2.trans h3.le)
    _ = L⁻¹ ^ 2 := by rw [Real.exp_add, Real.exp_neg, Real.exp_log hL0, sq]

/-- The arithmetic term: for `c' ≥ 1` and `K ≥ 0`, `c'^(2 m(x)) ≤ c'² (log x)^(2 K log c')`. -/
theorem pow_llExp_le_rpow {c : ℝ} (hc : 1 ≤ c) {K : ℝ} (hK : 0 ≤ K) {x : ℝ}
    (hx : 1 < Real.log x) :
    c ^ (2 * llExp K x) ≤ c ^ 2 * Real.log x ^ (2 * Real.log c * K) := by
  set L := Real.log x with hLdef
  have hL0 : 0 < L := by linarith
  have hLL : 0 < Real.log L := Real.log_pos hx
  have hb : 0 ≤ Real.log c := Real.log_nonneg hc
  have hc0 : 0 < c := by linarith
  have hm : (llExp K x : ℝ) < K * Real.log L + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hK hLL.le)
  have h1 : ((2 * llExp K x : ℕ) : ℝ) * Real.log c ≤
      2 * Real.log c + Real.log L * (2 * Real.log c * K) := by
    push_cast
    nlinarith
  calc c ^ (2 * llExp K x) = Real.exp (((2 * llExp K x : ℕ) : ℝ) * Real.log c) :=
        pow_eq_exp_mul_log hc0 _
    _ ≤ Real.exp (2 * Real.log c + Real.log L * (2 * Real.log c * K)) :=
        Real.exp_le_exp.mpr h1
    _ = c ^ 2 * L ^ (2 * Real.log c * K) := by
        rw [Real.exp_add, Real.rpow_def_of_pos hL0, ← Real.log_rpow hc0, Real.exp_log
          (by positivity)]
        norm_num

/-- `prop:transfer` in the form needed here. For every `0 ≤ r < 1` there is `K > 0` such that for
every `c` and `η > 0`, eventually `m(x) ≥ 1` and
`log x · (r^(2 m(x)) + c^(2 m(x)) / √x) ≤ η` with `m(x) = ⌈K log log x⌉₊`. -/
theorem exists_llExp_decay {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ c η : ℝ, 0 < η → ∀ᶠ x : ℝ in atTop,
      1 ≤ llExp K x ∧
        Real.log x * (r ^ (2 * llExp K x) + c ^ (2 * llExp K x) / Real.sqrt x) ≤ η := by
  set r' := max r (1 / 2) with hr'
  have hr'0 : 0 < r' := lt_max_of_lt_right (by norm_num)
  have hr'1 : r' < 1 := max_lt hr1 (by norm_num)
  have hlr : Real.log r' < 0 := Real.log_neg hr'0 hr'1
  refine ⟨2 / -Real.log r', div_pos two_pos (neg_pos.mpr hlr), fun c η hη => ?_⟩
  set K := 2 / -Real.log r' with hK
  have hK0 : 0 < K := div_pos two_pos (neg_pos.mpr hlr)
  set c' := max |c| 1 with hc'
  have hc'1 : 1 ≤ c' := le_max_right _ _
  set s := 1 + 2 * Real.log c' * K with hs
  have hlo := (isLittleO_log_rpow_rpow_atTop s
    (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have hsmall : ∀ᶠ x : ℝ in atTop,
      c' ^ 2 * (Real.log x ^ s / x ^ (1 / (2 : ℝ))) ≤ η / 2 := by
    have ht := hlo.const_mul (c' ^ 2)
    rw [mul_zero] at ht
    exact ht.eventually (ge_mem_nhds (by positivity))
  have hlog := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 2 (2 / η)))
  filter_upwards [hsmall, hlog, eventually_gt_atTop 0] with x hx1 hx2 hx0
  set L := Real.log x with hL
  have hL2 : 2 ≤ L := (le_max_left _ _).trans hx2
  have hLη : 2 / η ≤ L := (le_max_right _ _).trans hx2
  have hL1 : 1 < L := by linarith
  have hL0 : 0 < L := by linarith
  have hLL : 0 < Real.log L := Real.log_pos hL1
  refine ⟨Nat.one_le_iff_ne_zero.mpr fun h0 => ?_, ?_⟩
  · have := Nat.ceil_eq_zero.mp h0
    have : 0 < K * Real.log L := mul_pos hK0 hLL
    linarith
  set m := llExp K x with hm
  have ht1 : r ^ (2 * m) ≤ L⁻¹ ^ 2 :=
    (pow_le_pow_left₀ hr0 (le_max_left _ _) _).trans (pow_llExp_le hr'0 hr'1 hL1)
  have ht2 : c ^ (2 * m) ≤ c' ^ 2 * L ^ (2 * Real.log c' * K) := by
    rw [← (even_two_mul m).pow_abs]
    exact (pow_le_pow_left₀ (abs_nonneg c) (le_max_left _ _) _).trans
      (pow_llExp_le_rpow hc'1 hK0.le hL1)
  have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hT1 : L * r ^ (2 * m) ≤ η / 2 := by
    calc L * r ^ (2 * m) ≤ L * L⁻¹ ^ 2 := mul_le_mul_of_nonneg_left ht1 hL0.le
      _ = L⁻¹ := by field_simp
      _ ≤ η / 2 := by
          rw [inv_le_comm₀ hL0 (by positivity)]
          calc (η / 2)⁻¹ = 2 / η := by field_simp
            _ ≤ L := hLη
  have hT2 : L * (c ^ (2 * m) / Real.sqrt x) ≤ η / 2 := by
    calc L * (c ^ (2 * m) / Real.sqrt x) ≤ L * (c' ^ 2 * L ^ (2 * Real.log c' * K) /
          Real.sqrt x) := by gcongr
      _ = c' ^ 2 * (L ^ s / x ^ (1 / (2 : ℝ))) := by
          rw [hs, Real.rpow_add hL0, Real.rpow_one, ← Real.sqrt_eq_rpow]
          ring
      _ ≤ η / 2 := hx1
  rw [mul_add]
  linarith

end DoublyLog

/-! ## The shifted frame bound and Row 12 from shifted moments -/

section ShiftedMoments

open Row12TwoCopyOperatorBridge CliqueFrameArithmeticBridge TwoCopiesRowLimitBridge
open FiveFaceCliqueBridge

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Shifted spectral-tail bound. If `E` is symmetric and `𝓓* T_p 𝓓 + ε I + E ⪰ 0`, then
`E_T ⟨v₂, T_p v₂⟩ ≥ -ε - √(τ(F²) τ(E²))`. The shift costs only `ε τ(F) = ε`, with no
`√(log p)` factor, because the clique frame is positive semidefinite of normalized trace one. -/
theorem neg_sub_sqrt_le_chartOperatorForm (hq : Fintype.card K % 4 = 1)
    {S : Finset (Option K)} (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Spectral.projConfR K x y = 1)
    (hn : 5 ≤ S.card) {d : ℝ → ℝ} {b ε : ℝ} {E : ChartMat K} (hE : E.IsSymm)
    (hpos : (chartCompressed d b + ε • 1 + E).PosSemidef) :
    -ε - Real.sqrt (normTrace (Spectral.cliqueFrame S * Spectral.cliqueFrame S) *
      normTrace (E * E)) ≤ chartOperatorForm d b S := by
  have hsum : 0 ≤ normTrace (Spectral.cliqueFrame S * (chartCompressed d b + ε • 1 + E)) := by
    rw [normTrace_cliqueFrame_mul]
    exact Finset.expect_nonneg fun T _ => by
      simpa only [star_trivial] using hpos.dotProduct_mulVec_nonneg (Spectral.cliqueChartVec S T)
  have hF1 := normTrace_cliqueFrame hq hS hn
  have hsmul : normTrace (Spectral.cliqueFrame S * (ε • (1 : ChartMat K))) =
      ε * normTrace (Spectral.cliqueFrame S) := by
    rw [Matrix.mul_smul, Matrix.mul_one, normTrace, normTrace, trace_smul, smul_eq_mul,
      mul_div_assoc]
  rw [Matrix.mul_add, Matrix.mul_add, normTrace_add, normTrace_add, hsmul, hF1,
    ← chartOperatorForm_eq_normTrace] at hsum
  have hcs := Real.abs_le_sqrt (normTrace_mul_sq_le (Spectral.cliqueFrame_isSymm S) hE)
  have := le_abs_self (normTrace (Spectral.cliqueFrame S * E))
  rw [mul_one] at hsum
  linarith

/-- Finite form of the moment-to-tail step on the chart: from the even shifted moment
`τ((M I - 𝓓* T_p 𝓓)^(2m))` with `m ≥ 1`, a symmetric `E` with `𝓓* T_p 𝓓 + ε I + E ⪰ 0` and
`τ(E²) (M + ε)^(2m) ≤ (M + ε)² τ((M I - 𝓓* T_p 𝓓)^(2m))`. -/
theorem exists_chart_tail_majorant (hq : Fintype.card K % 4 = 1) (d : ℝ → ℝ) (b : ℝ)
    {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε) {m : ℕ} (hm : 1 ≤ m) :
    ∃ E : ChartMat K, E.IsSymm ∧ (chartCompressed d b + ε • 1 + E).PosSemidef ∧
      normTrace (E * E) * (M + ε) ^ (2 * m) ≤
        (M + ε) ^ 2 * normTrace ((M • 1 - chartCompressed (K := K) d b) ^ (2 * m)) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  rw [show 2 * (j + 1) = 2 * j + 2 by ring]
  exact exists_tail_majorant (chartCompressed_isHermitian hq d b) hM hε j

/-- The even shifted-moment bound of `prop:transfer` for the compressed chart operator along a
prime clique sequence: for some `M ≥ 0` and every `K > 0` there is `C` with, eventually,
`τ_p((M I - 𝓓* T_p 𝓓)^(2m)) ≤ M^(2m) + C^(2m) / √p` at `m = ⌈K log log p⌉₊`. -/
def ChartShiftedMoments (d : ℝ → ℝ) (b : ℝ) (seq : PrimeCliqueSeq) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ K : ℝ, 0 < K → ∃ C : ℝ, ∀ᶠ k in atTop,
    have : Fact (seq.p k).Prime := seq.prime k
    normTrace ((M • 1 - chartCompressed (K := ZMod (seq.p k)) d b) ^
        (2 * llExp K (seq.p k : ℝ))) ≤
      M ^ (2 * llExp K (seq.p k : ℝ)) +
        C ^ (2 * llExp K (seq.p k : ℝ)) / Real.sqrt (seq.p k : ℝ)

/-- Row 12 (`5 / 8`) from the shifted moments of the compressed chart operator. Along every
prime clique sequence at ratio `5 / 8` it suffices that

* (`hcomp`) the finite independent-mark energy exceeds the chart energy by at most `o(1)`, and
* (`hmom`) for some `M ≥ 0` and every `K > 0` there is `C` with, eventually,
 `τ_p((M I - 𝓓* T_p 𝓓)^(2m)) ≤ M^(2m) + C^(2m) / √p` at `m = ⌈K log log p⌉₊`.

The moment-to-tail step (spectral theorem and Markov on the eigenvalues below `-ε`), the
symmetry of `𝓓* T_p 𝓓`, `lem:frame` (`τ(F²) ≤ C log p`, unconditional) and the shifted frame
bound are proved here; no norm bound on `𝓓* T_p 𝓓` is needed because the exponent is even. -/
theorem paleyCliqueConst_lt_fiveEighths_of_shifted_moments (d : ℝ → ℝ) (b : ℝ)
    (h : ∀ seq : PrimeCliqueSeq,
      StrictMono seq.p →
      Tendsto seq.p atTop atTop →
      Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 (5 / 8)) →
      (∀ ε > 0, ∀ᶠ k in atTop,
        have : Fact (seq.p k).Prime := seq.prime k
        finiteInteriorEnergy (seq.S k) + finiteExteriorEnergy (seq.S k) ≤
          chartTwoCopyEnergy d (seq.S k) + ε) ∧
      ChartShiftedMoments d b seq) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) := by
  obtain ⟨CF, hCF, hF⟩ :=
    CliqueFrameSecondMoment.tau_cliqueFrame_sq_le_unconditional (1 / 2) (by norm_num)
  refine paleyCliqueConst_lt_fiveEighths_of_twoCopy_operator_lower d b
    fun seq hmono hp_top hratio => ⟨(h seq hmono hp_top hratio).1, fun η hη => ?_⟩
  have : ∀ k, Fact (seq.p k).Prime := seq.prime
  obtain ⟨M, hM, hmom⟩ := (h seq hmono hp_top hratio).2
  set ε := η / 2 with hεdef
  have hε : 0 < ε := by positivity
  have hMε : 0 < M + ε := by linarith
  have hr0 : 0 ≤ M / (M + ε) := div_nonneg hM hMε.le
  have hr1 : M / (M + ε) < 1 := (div_lt_one hMε).mpr (by linarith)
  obtain ⟨K, hK, hdecay⟩ := exists_llExp_decay hr0 hr1
  obtain ⟨C, hC⟩ := hmom K hK
  set η' := ε ^ 2 / (CF * (M + ε) ^ 2) with hη'
  have hη'0 : 0 < η' := by positivity
  have hpR : Tendsto (fun k => (seq.p k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hp_top
  have hdk := hpR.eventually (hdecay (C / (M + ε)) η' hη'0)
  have hsix : ∀ᶠ k in atTop, 6 ≤ (seq.S k).card :=
    seq.card_tendsto.eventually (eventually_ge_atTop 6)
  have hhalf : ∀ᶠ k in atTop, (1 / 2 : ℝ) < ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ) :=
    hratio.eventually (lt_mem_nhds (by norm_num))
  filter_upwards [hC, hdk, hsix, hhalf] with k hCk hdk hk6 hkh
  obtain ⟨hm1, hdec⟩ := hdk
  simp only at hCk ⊢
  have hq : Fintype.card (ZMod (seq.p k)) % 4 = 1 := by
    rw [ZMod.card]
    exact seq.mod_four k
  set m := llExp K (seq.p k : ℝ) with hmdef
  obtain ⟨E, hEs, hEpos, hEle⟩ := exists_chart_tail_majorant hq d b hM hε.le hm1
  have hE0 := normTrace_mul_self_nonneg hEs
  have hpow : 0 < (M + ε) ^ (2 * m) := pow_pos hMε _
  have hsqrtp : 0 < Real.sqrt (seq.p k : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (seq.prime k).out.pos)
  -- `τ(E²) ≤ (M + ε)² (r^(2m) + c^(2m) / √p)`
  have hEtau : normTrace (E * E) ≤ (M + ε) ^ 2 * ((M / (M + ε)) ^ (2 * m) +
      (C / (M + ε)) ^ (2 * m) / Real.sqrt (seq.p k : ℝ)) := by
    calc normTrace (E * E) ≤ (M + ε) ^ 2 * normTrace ((M • 1 - chartCompressed d b) ^ (2 * m)) /
          (M + ε) ^ (2 * m) := (le_div_iff₀ hpow).mpr hEle
      _ ≤ (M + ε) ^ 2 * (M ^ (2 * m) + C ^ (2 * m) / Real.sqrt (seq.p k : ℝ)) /
          (M + ε) ^ (2 * m) := by gcongr
      _ = _ := by
          rw [div_pow, div_pow]
          field_simp
  have hcard : (1 / 2 : ℝ) * Real.sqrt (seq.p k : ℝ) ≤ (seq.S k).card := by
    rw [lt_div_iff₀ hsqrtp] at hkh
    exact hkh.le
  have hFk := hF (seq.p k) (seq.mod_four k) (seq.S k) (seq.clique k) hk6 hcard
  rw [sq] at hFk
  have hlogp : 0 ≤ Real.log (seq.p k : ℝ) := Real.log_nonneg (by
    exact_mod_cast (seq.prime k).out.one_lt.le)
  have hbound : normTrace (Spectral.cliqueFrame (seq.S k) * Spectral.cliqueFrame (seq.S k)) *
      normTrace (E * E) ≤ ε ^ 2 := by
    calc _ ≤ CF * Real.log (seq.p k : ℝ) * normTrace (E * E) :=
          mul_le_mul_of_nonneg_right hFk hE0
      _ ≤ CF * Real.log (seq.p k : ℝ) * ((M + ε) ^ 2 * ((M / (M + ε)) ^ (2 * m) +
          (C / (M + ε)) ^ (2 * m) / Real.sqrt (seq.p k : ℝ))) :=
          mul_le_mul_of_nonneg_left hEtau (by positivity)
      _ = CF * (M + ε) ^ 2 * (Real.log (seq.p k : ℝ) * ((M / (M + ε)) ^ (2 * m) +
          (C / (M + ε)) ^ (2 * m) / Real.sqrt (seq.p k : ℝ))) := by ring
      _ ≤ CF * (M + ε) ^ 2 * η' := mul_le_mul_of_nonneg_left hdec (by positivity)
      _ = ε ^ 2 := by rw [hη']; field_simp
  have hroot : Real.sqrt (normTrace (Spectral.cliqueFrame (seq.S k) *
      Spectral.cliqueFrame (seq.S k)) * normTrace (E * E)) ≤ ε := by
    rw [Real.sqrt_le_left hε.le]
    exact hbound
  have hlow := neg_sub_sqrt_le_chartOperatorForm hq (seq.clique k) (by omega) hEs hEpos
  linarith

end ShiftedMoments

/-! ## The chart energy split into interior and exterior rows -/

section AnchorSplit

open Row12TwoCopyOperatorBridge CliqueFrameArithmeticBridge Paley.Tree
open scoped BigOperators

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The common value `(√(|S| - 3))⁻¹` of `v_T` on its support. -/
def chartLevel (S : Finset (Option K)) : ℝ := (Real.sqrt ((S.card - 3 : ℕ) : ℝ))⁻¹

/-- The support of `v_T` on the chart. -/
def chartSupp (S : Finset (Option K)) (T : Option K × Option K × Option K) :
    Finset (Spectral.localSet K) :=
  univ.filter fun x => Spectral.cliqueChartVec S T x ≠ 0

theorem cliqueChartVec_eq_chartLevel {S : Finset (Option K)}
    {T : Option K × Option K × Option K} {x : Spectral.localSet K}
    (h : Spectral.cliqueChartVec S T x ≠ 0) : Spectral.cliqueChartVec S T x = chartLevel S := by
  by_cases hT : T ∈ Spectral.orderedTriples S
  · simp only [Spectral.cliqueChartVec, hT, ↓reduceDIte] at h ⊢
    split_ifs at h ⊢
    · rfl
    · exact absurd rfl h
  · simp [Spectral.cliqueChartVec, hT] at h

theorem mem_orderedTriples_of_cliqueChartVec {S : Finset (Option K)}
    {T : Option K × Option K × Option K} {x : Spectral.localSet K}
    (h : Spectral.cliqueChartVec S T x ≠ 0) : T ∈ Spectral.orderedTriples S := by
  by_contra hT
  apply h
  simp [Spectral.cliqueChartVec, hT]

theorem fiveCertEnergy_smul (t a : ℝ) (w : Fin 4 → ℝ) :
    fiveCertEnergy t (a • w) = a ^ 2 * fiveCertEnergy t w := by
  simp only [fiveCertEnergy, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- On the clique support every chart entry `X x y v(y)` is `ℓ / √q` off the diagonal. -/
theorem localX_mul_cliqueChartVec (hq : Fintype.card K % 4 = 1) {S : Finset (Option K)}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Spectral.projConfR K x y = 1)
    {T : Option K × Option K × Option K} {x : Spectral.localSet K}
    (hx : Spectral.cliqueChartVec S T x ≠ 0) (y : Spectral.localSet K) :
    Spectral.localX K x y * Spectral.cliqueChartVec S T y =
      if y ∈ (chartSupp S T).erase x then
        chartLevel S / Real.sqrt (Fintype.card K : ℝ) else 0 := by
  have hT := mem_orderedTriples_of_cliqueChartVec hx
  by_cases hy : Spectral.cliqueChartVec S T y = 0
  · have hn : y ∉ (chartSupp S T).erase x := by simp [chartSupp, hy]
    rw [ite_eq_right hn, hy, mul_zero]
  by_cases hxy : y = x
  · subst hxy
    have hn : y ∉ (chartSupp S T).erase y := Finset.notMem_erase y _
    rw [ite_eq_right hn]
    simp [Spectral.localX, Spectral.projU, Spectral.projConfR_diag hq]
  · have hm : y ∈ (chartSupp S T).erase x := by simp [chartSupp, hy, hxy]
    rw [ite_eq_left hm, cliqueChartVec_eq_chartLevel hy]
    have h1 := projConfR_eq_one_of_cliqueChartVec hq hS hT hx hy (Ne.symm hxy)
    simp only [Spectral.localX, Spectral.projU, of_apply, Matrix.smul_apply, h1, smul_eq_mul]
    ring

/-- The interior row `(1, D(V(x)), c_T(x), w₄(x))` of `eq:twocol` at a clique point `x`, with
`c_T(x) = |supp v_T \ {x}| / √q` and `w₄(x) = q^(-1/2) ∑_{y ∈ supp v_T \ {x}} D(V(y))`. -/
def chartInteriorRow (d : ℝ → ℝ) (S : Finset (Option K)) (T : Option K × Option K × Option K)
    (x : Spectral.localSet K) : Fin 4 → ℝ :=
  ![1, d (Quartet.vertexV K x),
    ((chartSupp S T).erase x).card / Real.sqrt (Fintype.card K : ℝ),
    (∑ y ∈ (chartSupp S T).erase x, d (Quartet.vertexV K y)) / Real.sqrt (Fintype.card K : ℝ)]

/-- The exterior row `(0, 0, w, w')` of `eq:twocol` at a point `x` off the clique support, with
`w = (X v_T)(x)` and `w' = (X D(V) v_T)(x)`. -/
def chartExteriorRow (d : ℝ → ℝ) (S : Finset (Option K)) (T : Option K × Option K × Option K)
    (x : Spectral.localSet K) : Fin 4 → ℝ :=
  ![0, 0, (Spectral.localX K *ᵥ Spectral.cliqueChartVec S T) x,
    (Spectral.localX K *ᵥ (diagF K d *ᵥ Spectral.cliqueChartVec S T)) x]

theorem diagF_mulVec_apply (d : ℝ → ℝ) (v : Spectral.localSet K → ℝ) (x : Spectral.localSet K) :
    (diagF K d *ᵥ v) x = d (Quartet.vertexV K x) * v x := by
  rw [diagF, mulVec_diagonal]

/-- Exactly, the stacked row at a clique point is `ℓ` times the interior row. -/
theorem stackVec_eq_interior (hq : Fintype.card K % 4 = 1) {S : Finset (Option K)}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Spectral.projConfR K x y = 1) (d : ℝ → ℝ)
    {T : Option K × Option K × Option K} {x : Spectral.localSet K}
    (hx : Spectral.cliqueChartVec S T x ≠ 0) :
    stackVec (Spectral.localX K) (chartPair d S T) x =
      chartLevel S • chartInteriorRow d S T x := by
  have hX : ∀ y, Spectral.localX K x y * Spectral.cliqueChartVec S T y =
      if y ∈ (chartSupp S T).erase x then
        chartLevel S / Real.sqrt (Fintype.card K : ℝ) else 0 :=
    localX_mul_cliqueChartVec hq hS hx
  have h3 : (Spectral.localX K *ᵥ Spectral.cliqueChartVec S T) x =
      chartLevel S * (((chartSupp S T).erase x).card / Real.sqrt (Fintype.card K : ℝ)) := by
    rw [mulVec, dotProduct]
    simp only [hX, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    ring
  have h4 : (Spectral.localX K *ᵥ (diagF K d *ᵥ Spectral.cliqueChartVec S T)) x =
      chartLevel S * ((∑ y ∈ (chartSupp S T).erase x, d (Quartet.vertexV K y)) /
        Real.sqrt (Fintype.card K : ℝ)) := by
    rw [mulVec, dotProduct]
    have he : ∀ y, Spectral.localX K x y * (diagF K d *ᵥ Spectral.cliqueChartVec S T) y =
        d (Quartet.vertexV K y) * (if y ∈ (chartSupp S T).erase x then
          chartLevel S / Real.sqrt (Fintype.card K : ℝ) else 0) := fun y => by
      rw [diagF_mulVec_apply, ← hX]
      ring
    simp only [he, mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_mul]
    ring
  ext i
  fin_cases i
  · simp [stackVec, twoCopiesRow, chartPair, chartInteriorRow,
      cliqueChartVec_eq_chartLevel hx]
  · simp [stackVec, twoCopiesRow, chartPair, chartInteriorRow, diagF_mulVec_apply,
      cliqueChartVec_eq_chartLevel hx, mul_comm]
  · simp [stackVec, twoCopiesRow, chartPair, chartInteriorRow, h3]
  · simp [stackVec, twoCopiesRow, chartPair, chartInteriorRow, h4]

/-- Exactly, the stacked row off the clique support is the exterior row `(0, 0, w, w')`. -/
theorem stackVec_eq_exterior (d : ℝ → ℝ) {S : Finset (Option K)}
    {T : Option K × Option K × Option K} {x : Spectral.localSet K}
    (hx : Spectral.cliqueChartVec S T x = 0) :
    stackVec (Spectral.localX K) (chartPair d S T) x = chartExteriorRow d S T x := by
  ext i
  fin_cases i <;>
    simp [stackVec, twoCopiesRow, chartPair, chartExteriorRow, diagF_mulVec_apply, hx]

/-- The support of `v_T` has exactly `|S| - 3` points: the chart of `T` sends every other point
of the projective clique `S` into `D = localSet K`. -/
theorem card_chartSupp (hq : Fintype.card K % 4 = 1) {S : Finset (Option K)}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Spectral.projConfR K x y = 1)
    {T : Option K × Option K × Option K} (hT : T ∈ Spectral.orderedTriples S) :
    (chartSupp S T).card = S.card - 3 := by
  have hTf := Finset.mem_filter.mp hT
  obtain ⟨ht0, ht1, ht2⟩ : T.1 ∈ S ∧ T.2.1 ∈ S ∧ T.2.2 ∈ S := by
    simpa only [Finset.mem_product] using hTf.1
  obtain ⟨h01, h02, h12⟩ := hTf.2
  have hspec := Spectral.tripleChart_spec h01 h02 h12
  set g := Spectral.tripleChart h01 h02 h12 with hg
  set rem : Finset (Option K) := S \ {T.1, T.2.1, T.2.2} with hrem
  have hsub : ({T.1, T.2.1, T.2.2} : Finset (Option K)) ⊆ S := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have h3 : ({T.1, T.2.1, T.2.2} : Finset (Option K)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  have hrem_card : rem.card = S.card - 3 := by
    rw [hrem, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, h3]
  have hv : ∀ x : Spectral.localSet K, Spectral.cliqueChartVec S T x =
      if Spectral.pgl2Act g⁻¹ (some x.val) ∈ rem then chartLevel S else 0 := fun x => by
    simp only [Spectral.cliqueChartVec, hT, ↓reduceDIte]
    rfl
  rw [← hrem_card]
  refine Finset.card_bij (fun x _ => Spectral.pgl2Act g⁻¹ (some x.val)) ?_ ?_ ?_
  · intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    rw [hv] at hx'
    by_contra hn
    exact hx' (ite_eq_right hn)
  · intro x₁ _ x₂ _ heq
    exact Subtype.ext (Option.some.inj ((Spectral.pgl2Act_bijective g⁻¹).1 heq))
  · intro u hu
    obtain ⟨huS, hun⟩ := Finset.mem_sdiff.mp hu
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hun
    obtain ⟨x, hxD, hgu⟩ := Spectral.projConfR_maps_to_localSet hq hspec.1 hspec.2.1 hspec.2.2
      (hS _ ht0 _ ht1 h01) (hS _ ht0 _ ht2 h02) (hS _ ht1 _ ht2 h12)
      (hS _ ht0 _ huS (Ne.symm hun.1)) (hS _ ht1 _ huS (Ne.symm hun.2.1))
      (hS _ ht2 _ huS (Ne.symm hun.2.2))
    have hback : Spectral.pgl2Act g⁻¹ (some x) = u := by
      rw [← hgu, ← Spectral.pgl2Act_mul, inv_mul_cancel, Spectral.pgl2Act_one]
    have hlev : chartLevel S ≠ 0 := by
      have h4 : 4 ≤ S.card := by
        have := Finset.card_pos.mpr ⟨u, hu⟩
        omega
      have hpos : (0 : ℝ) < ((S.card - 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < S.card - 3)
      exact inv_ne_zero (Real.sqrt_pos.mpr hpos).ne'
    refine ⟨⟨x, hxD⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hback⟩
    rw [hv]
    simp only [hback, hu, ↓reduceIte]
    exact hlev

/-- At a clique point the third interior coordinate is exactly `c_S = (|S| - 4) / √q`, the
finite analogue of the coordinate `c = 5 / 8` of `W(t) (1, m)`. -/
theorem chartInteriorRow_two (hq : Fintype.card K % 4 = 1) {S : Finset (Option K)}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Spectral.projConfR K x y = 1) (d : ℝ → ℝ)
    {T : Option K × Option K × Option K} {x : Spectral.localSet K}
    (hx : Spectral.cliqueChartVec S T x ≠ 0) :
    chartInteriorRow d S T x 2 = ((S.card - 4 : ℕ) : ℝ) / Real.sqrt (Fintype.card K : ℝ) := by
  have hmem : x ∈ chartSupp S T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  have hc := card_chartSupp hq hS (mem_orderedTriples_of_cliqueChartVec hx)
  simp only [chartInteriorRow, Matrix.cons_val, Finset.card_erase_of_mem hmem, hc]
  congr 2

omit [Field K] [Fintype K] [DecidableEq K] in
/-- The squared level is `ℓ² = 1 / (|S| - 3)`. -/
theorem chartLevel_sq (S : Finset (Option K)) :
    chartLevel S ^ 2 = (((S.card - 3 : ℕ) : ℝ))⁻¹ := by
  rw [chartLevel, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- The interior part of the chart energy, `ℓ² ∑_{x ∈ supp v_T} E(V(x), interior row)`. -/
def chartInteriorRowEnergy (d : ℝ → ℝ) (S : Finset (Option K))
    (T : Option K × Option K × Option K) : ℝ :=
  chartLevel S ^ 2 * ∑ x ∈ chartSupp S T,
    fiveCertEnergy (FiveFaceCliqueBridge.clamp2 (Quartet.vertexV K x)) (chartInteriorRow d S T x)

/-- The exterior part of the chart energy, `∑_{x ∉ supp v_T} E(V(x), (0, 0, w, w'))`. -/
def chartExteriorRowEnergy (d : ℝ → ℝ) (S : Finset (Option K))
    (T : Option K × Option K × Option K) : ℝ :=
  ∑ x ∈ univ.filter (fun x => Spectral.cliqueChartVec S T x = 0),
    fiveCertEnergy (FiveFaceCliqueBridge.clamp2 (Quartet.vertexV K x)) (chartExteriorRow d S T x)

/-- `eq:twocol` on the chart, split exactly by rows: interior rows of the shape
`ℓ (1, D(V), c_T, w₄)` and exterior rows of the shape `(0, 0, w, w')`. -/
theorem chartRowEnergy_eq_split (hq : Fintype.card K % 4 = 1) {S : Finset (Option K)}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Spectral.projConfR K x y = 1) (d : ℝ → ℝ)
    (T : Option K × Option K × Option K) :
    chartRowEnergy d S T = chartInteriorRowEnergy d S T + chartExteriorRowEnergy d S T := by
  rw [chartRowEnergy_eq_sum_fiveCertEnergy, chartInteriorRowEnergy, chartExteriorRowEnergy,
    chartSupp, ← Finset.sum_filter_add_sum_filter_not univ
      (fun x => Spectral.cliqueChartVec S T x ≠ 0), Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := (Finset.mem_filter.mp hx).2
    rw [stackVec_eq_interior hq hS d hx', fiveCertEnergy_smul]
  · simp only [not_not]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [stackVec_eq_exterior d (Finset.mem_filter.mp hx).2]

/-- The averaged interior chart energy `E_T ℓ² ∑_{x ∈ supp v_T} E(V(x), interior row)`. -/
def chartInteriorEnergy (d : ℝ → ℝ) (S : Finset (Option K)) : ℝ :=
  𝔼 T ∈ Spectral.orderedTriples S, chartInteriorRowEnergy d S T

/-- The averaged exterior chart energy `E_T ∑_{x ∉ supp v_T} E(V(x), (0, 0, w, w'))`. -/
def chartExteriorEnergy (d : ℝ → ℝ) (S : Finset (Option K)) : ℝ :=
  𝔼 T ∈ Spectral.orderedTriples S, chartExteriorRowEnergy d S T

theorem chartTwoCopyEnergy_eq_split (hq : Fintype.card K % 4 = 1) {S : Finset (Option K)}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Spectral.projConfR K x y = 1) (d : ℝ → ℝ) :
    chartTwoCopyEnergy d S = chartInteriorEnergy d S + chartExteriorEnergy d S := by
  rw [chartTwoCopyEnergy, chartInteriorEnergy, chartExteriorEnergy, ← Finset.expect_add_distrib]
  exact Finset.expect_congr rfl fun T _ => chartRowEnergy_eq_split hq hS d T

end AnchorSplit

/-! ## Row 12 with the anchor comparison split by rows -/

section SplitComparison

open Row12TwoCopyOperatorBridge TwoCopiesRowLimitBridge FiveFaceCliqueBridge

/-- Row 12 (`5 / 8`) from the shifted chart moments, with `hcomp` split into its two row-shape
matched halves: the finite interior energy against the chart interior rows
`ℓ (1, D(V), c_T, w₄)`, and the finite exterior energy against the chart exterior rows
`(0, 0, w, w')`. The split of the chart energy is exact (`chartTwoCopyEnergy_eq_split`). -/
theorem paleyCliqueConst_lt_fiveEighths_of_shifted_moments_split (d : ℝ → ℝ) (b : ℝ)
    (h : ∀ seq : PrimeCliqueSeq,
      StrictMono seq.p →
      Tendsto seq.p atTop atTop →
      Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 (5 / 8)) →
      (∀ ε > 0, ∀ᶠ k in atTop,
        have : Fact (seq.p k).Prime := seq.prime k
        finiteInteriorEnergy (seq.S k) ≤ chartInteriorEnergy d (seq.S k) + ε) ∧
      (∀ ε > 0, ∀ᶠ k in atTop,
        have : Fact (seq.p k).Prime := seq.prime k
        finiteExteriorEnergy (seq.S k) ≤ chartExteriorEnergy d (seq.S k) + ε) ∧
      ChartShiftedMoments d b seq) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) := by
  refine paleyCliqueConst_lt_fiveEighths_of_shifted_moments d b
    fun seq hmono hp_top hratio => ?_
  have : ∀ k, Fact (seq.p k).Prime := seq.prime
  obtain ⟨hi, he, hm⟩ := h seq hmono hp_top hratio
  refine ⟨fun ε hε => ?_, hm⟩
  filter_upwards [hi (ε / 2) (by positivity), he (ε / 2) (by positivity)] with k h1 h2
  have hq : Fintype.card (ZMod (seq.p k)) % 4 = 1 := by
    rw [ZMod.card]
    exact seq.mod_four k
  simp only at h1 h2 ⊢
  rw [chartTwoCopyEnergy_eq_split hq (seq.clique k)]
  linarith

end SplitComparison

end Paley.FreeProb.Row12SpectralTailAndAnchorBridge

end
