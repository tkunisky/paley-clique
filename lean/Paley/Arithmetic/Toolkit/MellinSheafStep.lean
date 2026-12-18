/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Toolkit.L2ErrorAndLisseness
public import Paley.Arithmetic.Toolkit.SheafOperators
public import Paley.Arithmetic.MellinSealing
import all Paley.Arithmetic.Toolkit.AdmissiblePaths

/-!
# The Mellin insertion step of Appendix C

This module studies the Mellin letters `E_{a,b} = mellinOp K hq a b` of the Appendix C open paths
(`paper.tex`, and ) on the full torus `Kˣ`, for every finite field with
`q ≡ 1 (mod 4)`. Nothing here uses that `q` is prime.

1. **Convolution matrices (Section 1).** `E_{a,b}` is the multiplicative convolution matrix
 `convMat` of its kernel, and if its multiplier is the Mellin transform of a real kernel `g`,
 then `E_{a,b} = convMat g` (`mellinOp_eq_convMat_of`).
2. **Explicit kernels (Section 2).** `E_{1,0}` is convolution by the signed Legendre kernel
 `k(t) = q⁻¹ χ(1 - t) a(t)` (`mellinOp_one_zero_eq`), `E_{0,1}` is convolution by `χ(t) k(t)`
 (`mellinOp_zero_one_eq`), and `E_{0,1} = d₀ E_{1,0} d₀` (`mellinOp_zero_one_eq_d0_conj`).
3. **Products (Section 3).** `E_{2,0} = E_{1,0}² - 1`, `E_{1,1} = E_{1,0} E_{0,1}` and
 `E_{0,2} = E_{0,1}² - 1 = d₀ (E_{1,0}² - 1) d₀`.
4. **Single Mellin letters (Sections 4–6).** The normalized trace of `[E_{a,b}]` is
 `mellinKernel K hq a b 1`. For `0 < a + b ≤ 2` it is at most
 `(48 c + 4)(a + 1)(b + 1) / √q` with `c = marginalCost a b 0`, unconditionally
 (`abs_openPathNormTrace_mellin_le`), from `norm_admissible_marginal_through_two` and the at
 most four characters with `η⁴ = 1`. Exactly, `[E_{1,0}]` and `[E_{0,1}]` have trace `0`, and
 `[E_{2,0}]` and `[E_{0,2}]` have trace `-(2q + 3) / q²`. Klein masks on both sides multiply the
 trace by a mean of absolute value at most one (`abs_openPathNormTrace_mask_mellin_mask_le`).
 For the generators of the pair stabilizer and every `(a, b)`, `[d₀, E_{a,b}]` and
 `[U, E_{a,b}]` have trace `0`, and `[R_j, E_{a,b}]` has trace at most
 `2 (a + 1)(b + 1) / (q - 1)`.
5. **The geometric step (Section 7).** If a kernel sheaf `A` has trace function
 `mellinKernel K hq a b`, convolution with `A` acts on real traces as `E_{a,b}` and multiplies
 normalized Euclidean errors by at most `(a + 1)(b + 1)` (`torusL2_multConv_sub_le`). The
 extension by zero of a sheaf on `Y = 𝔸¹ \ {0, 1}` has the torus trace of that sheaf
 (`trace_fromParameter_eq_torusTrace`), so the step applies to every `L2Stage` with no puncture
 error (`l2Stage_mellin_sub_le`). For `E_{1,0}` and `E_{0,1}` the kernel hypothesis is
 discharged: `legendreKernel` and its quadratic twist realize the two kernels
 (`trace_legendreKernel_eq_mellinKernel`, `trace_quadTwist_legendreKernel_eq_mellinKernel`),
 and `E_{2,0}`, `E_{1,1}` and `E_{0,2}` act as composites of these two convolutions. Finally
 `E_{1,0} v` is `q⁻¹` times two `MC_χ` steps (`chiStep`) of `v` twisted by `χ(y)³ χ(x - y)`,
 a twist that moves with the output `x` (`mellinOp_one_zero_mulVec_eq_chiStep`).
6. **Two Mellin letters (Section 8).** `[E_{1,0}, d₁, E_{1,0}]` has trace at most `1 / q`
 (proved in `AppendixAAdmissiblePaths`), and `[E_{1,0}, R_r, E_{1,0}]` has trace exactly
 `(4 / q² - c(-1)) / (q - 1)` with `|c(-1)| ≤ 1`, so at most `2 / (q - 1)`.
7. **Hadamard form (Section 9).** Entrywise, `E_{1,0} = √q · U ⊙ (U d₀ U)`
 (`mellinOp_one_zero_eq_hadamard`). The factor `χ(x - y)` comes from `χ(1 - x / y)` in `h₀`,
 so this is a Hadamard product, not the matrix product `U d₀ U d₀`.

Not done here:
- The output of the geometric step is a complex `A ⋆ j_! F` on `𝔾_m`, not a sheaf on `Y`, so it
 is not an `L2Stage`: its lisseness, purity, irreducibility and rank on `Y` are not proved.
- Kernel sheaves realizing `E_{a,b}` and trace bounds for `[E_{a,b}]` with `a + b ≥ 3`; the
 latter need `RemainingMixedHigh`.
- Pair-stabilizer words other than masks and the single letters `U`, `d₀`, `R_j`, and two-Mellin
 paths other than `[E_{1,0}, g, E_{1,0}]` with `g = d₁` or `g = R_r`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.AppendixAMellinStep

open AppendixAAdmissible Polynomial Chebyshev
open scoped Matrix

/-! ## Section 1: convolution matrices on the torus -/

section ConvMat

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The multiplicative convolution matrix of a kernel `g` on `Kˣ`, with `(x, y)` entry
`g (y x⁻¹)`. -/
def convMat (g : Kˣ → ℝ) : Matrix Kˣ Kˣ ℝ := Matrix.of fun x y ↦ g (y * x⁻¹)

omit [Fintype K] [DecidableEq K] in
@[simp]
theorem convMat_apply (g : Kˣ → ℝ) (x y : Kˣ) : convMat g x y = g (y * x⁻¹) := rfl

/-- Multiplicative convolution of two real kernels on `Kˣ`. -/
def mconv (g h : Kˣ → ℝ) (t : Kˣ) : ℝ := ∑ s : Kˣ, g s * h (t * s⁻¹)

/-- The point mass at `1`. -/
def unitDelta (t : Kˣ) : ℝ := if t = 1 then 1 else 0

theorem convMat_mul (g h : Kˣ → ℝ) : convMat g * convMat h = convMat (mconv g h) := by
  ext x z
  rw [Matrix.mul_apply, convMat_apply, mconv]
  refine Fintype.sum_equiv (Equiv.mulRight x⁻¹) _ _ fun y ↦ ?_
  simp only [convMat_apply, Equiv.coe_mulRight]
  congr 2
  group

omit [Fintype K] in
theorem convMat_unitDelta : convMat (K := K) unitDelta = 1 := by
  ext x y
  simp only [convMat_apply, unitDelta, Matrix.one_apply, mul_inv_eq_one]
  exact if_congr ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩ rfl rfl

omit [Fintype K] [DecidableEq K] in
theorem convMat_sub (g h : Kˣ → ℝ) : convMat (g - h) = convMat g - convMat h := by
  ext x y
  simp

theorem trace_convMat (g : Kˣ → ℝ) :
    (convMat g).trace = (Fintype.card Kˣ : ℝ) * g 1 := by
  simp [Matrix.trace, mul_inv_cancel]

theorem sum_mulChar_mconv (g h : Kˣ → ℝ) (η : MulChar K ℂ) :
    ∑ t : Kˣ, η (t : K) * (mconv g h t : ℂ) =
      (∑ t : Kˣ, η (t : K) * (g t : ℂ)) * ∑ t : Kˣ, η (t : K) * (h t : ℂ) := by
  rw [Finset.sum_mul_sum]
  simp only [mconv, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  symm
  refine Fintype.sum_equiv (Equiv.mulRight s) _ _ fun u ↦ ?_
  simp only [Equiv.coe_mulRight, mul_inv_cancel_right, Units.val_mul, map_mul]
  ring

theorem sum_mulChar_unitDelta (η : MulChar K ℂ) :
    ∑ t : Kˣ, η (t : K) * (unitDelta t : ℂ) = 1 := by
  rw [Finset.sum_eq_single (1 : Kˣ) (fun t _ ht ↦ by simp [unitDelta, ht]) (by simp)]
  simp [unitDelta]

/-- **Mellin inversion for `mellinOp`.** If the multiplier of `mellinOp K hq a b` is the Mellin
transform of a real kernel `g`, then `mellinOp K hq a b` is the convolution matrix of `g`. -/
theorem mellinOp_eq_convMat_of (hq : Fintype.card K % 4 = 1) (a b : ℕ) (g : Kˣ → ℝ)
    (hg : ∀ η : MulChar K ℂ, (mellinMult K hq a b η : ℂ) = ∑ t : Kˣ, η (t : K) * (g t : ℂ)) :
    mellinOp K hq a b = convMat g := by
  let _ : Fintype (MulChar K ℂ) := mulCharFintype K
  ext x y
  rw [convMat_apply]
  change (((Fintype.card Kˣ : ℂ)⁻¹) *
    ∑ η : MulChar K ℂ, (mellinMult K hq a b η : ℂ) * η ((x : K) / (y : K))).re = g (y * x⁻¹)
  have hsum : ((Fintype.card Kˣ : ℂ)⁻¹) *
      ∑ η : MulChar K ℂ, (mellinMult K hq a b η : ℂ) * η ((x : K) / (y : K)) =
        (g (y * x⁻¹) : ℂ) := by
    have hstep : ∑ η : MulChar K ℂ, (mellinMult K hq a b η : ℂ) * η ((x : K) / (y : K)) =
        ∑ t : Kˣ, (g t : ℂ) * ∑ η : MulChar K ℂ, η (((t * (x * y⁻¹) : Kˣ) : K)) := by
      have hterm (η : MulChar K ℂ) : (mellinMult K hq a b η : ℂ) * η ((x : K) / (y : K)) =
          ∑ t : Kˣ, (g t : ℂ) * η (((t * (x * y⁻¹) : Kˣ) : K)) := by
        rw [hg η, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hval : ((t * (x * y⁻¹) : Kˣ) : K) = (t : K) * ((x : K) / (y : K)) := by
          simp [Units.val_mul, Units.val_inv_eq_inv_val, div_eq_mul_inv]
        rw [hval, map_mul]
        ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [← Finset.mul_sum]
    rw [hstep]
    have hinner (t : Kˣ) : (g t : ℂ) * ∑ η : MulChar K ℂ, η (((t * (x * y⁻¹) : Kˣ) : K)) =
        if t = y * x⁻¹ then (g (y * x⁻¹) : ℂ) * (Fintype.card Kˣ : ℂ) else 0 := by
      rw [sum_mulChar_units_eq (t * (x * y⁻¹))]
      have hiff : t * (x * y⁻¹) = 1 ↔ t = y * x⁻¹ := by
        rw [mul_eq_one_iff_eq_inv, mul_inv_rev, inv_inv]
      by_cases ht : t = y * x⁻¹
      · simp [ht]
      · simp [ht, mt hiff.mp ht]
    simp_rw [hinner]
    rw [Finset.sum_ite_eq' Finset.univ (y * x⁻¹), ite_eq_left (Finset.mem_univ _)]
    have hne : (Fintype.card Kˣ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    field_simp [hne]
  rw [hsum, Complex.ofReal_re]

/-- `mellinOp` is the convolution matrix of `mellinKernel`. -/
theorem mellinOp_eq_convMat_mellinKernel (hq : Fintype.card K % 4 = 1) (a b : ℕ) :
    mellinOp K hq a b = convMat (AppendixASheaf.mellinKernel K hq a b) := by
  ext x y
  rw [convMat_apply, ← mellinOp_transpose hq a b, Matrix.transpose_apply,
    AppendixASheaf.mellinOp_apply]

end ConvMat

/-! ## Section 2: the explicit kernels of `mellinOp` for `a + b ≤ 2` -/

section Explicit

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The signed Legendre kernel `k(t) = q⁻¹ χ(1 - t) a(t)` on `Kˣ`, where
`a(t) = ∑_z χ(z (z - 1) (z - t))` is the Legendre trace sum. Its Mellin transform is `h₀`. -/
def legendreKer (t : Kˣ) : ℝ :=
  (Fintype.card K : ℝ)⁻¹ * (quadraticChar K (1 - (t : K)) : ℝ) *
    (LegendreSecondMoment.legendreTraceSum K (t : K) : ℝ)

/-- The quadratic twist `χ(t) k(t)` of the Legendre kernel. Its Mellin transform is `h₁`. -/
def quadKer (t : Kˣ) : ℝ := (quadraticChar K (t : K) : ℝ) * legendreKer t

theorem legendreKer_one : legendreKer (K := K) 1 = 0 := by
  simp [legendreKer]

theorem quadKer_one : quadKer (K := K) 1 = 0 := by
  simp [quadKer, legendreKer_one]

private theorem mellinMult_zero_one_cast (hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) :
    (mellinMult K hq 0 1 η : ℂ) = Paley.mellinSignedSum K hq
      (η * (quadraticChar K).ringHomComp (Int.castRingHom ℂ)) := by
  have hmult : mellinMult K hq 0 1 η = (Paley.mellinSignedSum K hq
      (η * (quadraticChar K).ringHomComp (Int.castRingHom ℂ))).re := by
    simp only [mellinMult, Nat.cast_zero, Nat.cast_one, U_zero, U_one, eval_one, eval_mul,
      eval_ofNat, eval_X, one_mul]
    ring
  rw [hmult]
  exact Complex.conj_eq_iff_re.mp (Paley.Arithmetic.mellinSignedSum_real_of_quad hq _)

theorem mellinMult_one_zero_eq_sum (hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) :
    (mellinMult K hq 1 0 η : ℂ) = ∑ t : Kˣ, η (t : K) * (legendreKer t : ℂ) := by
  rw [mellinMult_one_zero_cast hq η, mellinSignedSum_eq_sum_units hq η]
  rfl

theorem mellinMult_zero_one_eq_sum (hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) :
    (mellinMult K hq 0 1 η : ℂ) = ∑ t : Kˣ, η (t : K) * (quadKer t : ℂ) := by
  rw [mellinMult_zero_one_cast hq η, mellinSignedSum_eq_sum_units hq]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [MulChar.mul_apply, MulChar.ringHomComp_apply, eq_intCast, quadKer, legendreKer,
    Complex.ofReal_mul, Complex.ofReal_intCast]
  ring

/-- **`E_{1,0}` is convolution by the signed Legendre kernel.** -/
theorem mellinOp_one_zero_eq (hq : Fintype.card K % 4 = 1) :
    mellinOp K hq 1 0 = convMat legendreKer :=
  mellinOp_eq_convMat_of hq 1 0 _ (mellinMult_one_zero_eq_sum hq)

/-- **`E_{0,1}` is convolution by the quadratic twist of the Legendre kernel.** -/
theorem mellinOp_zero_one_eq (hq : Fintype.card K % 4 = 1) :
    mellinOp K hq 0 1 = convMat quadKer :=
  mellinOp_eq_convMat_of hq 0 1 _ (mellinMult_zero_one_eq_sum hq)

/-- The kernel `mellinKernel K hq 1 0` is the signed Legendre kernel. -/
theorem mellinKernel_one_zero (hq : Fintype.card K % 4 = 1) (z : Kˣ) :
    AppendixASheaf.mellinKernel K hq 1 0 z = legendreKer z := by
  have h := congrFun (congrFun ((mellinOp_eq_convMat_mellinKernel hq 1 0).symm.trans
    (mellinOp_one_zero_eq hq)) 1) z
  simpa using h

/-- The kernel `mellinKernel K hq 0 1` is the quadratic twist of the Legendre kernel. -/
theorem mellinKernel_zero_one (hq : Fintype.card K % 4 = 1) (z : Kˣ) :
    AppendixASheaf.mellinKernel K hq 0 1 z = quadKer z := by
  have h := congrFun (congrFun ((mellinOp_eq_convMat_mellinKernel hq 0 1).symm.trans
    (mellinOp_zero_one_eq hq)) 1) z
  simpa using h

theorem quadraticChar_mul_inv_units (x y : Kˣ) :
    (quadraticChar K ((y * x⁻¹ : Kˣ) : K) : ℝ) =
      (quadraticChar K (x : K) : ℝ) * (quadraticChar K (y : K) : ℝ) := by
  have hx : (quadraticChar K (x : K) : ℝ) ^ 2 = 1 := by
    exact_mod_cast quadraticChar_sq_one x.ne_zero
  have hinv : (quadraticChar K ((x⁻¹ : Kˣ) : K) : ℝ) * (quadraticChar K (x : K) : ℝ) = 1 := by
    rw [← Int.cast_mul, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one,
      Int.cast_one]
  rw [Units.val_mul, map_mul, Int.cast_mul]
  linear_combination (quadraticChar K (y : K) : ℝ) * (quadraticChar K (x : K) : ℝ) * hinv -
    (quadraticChar K (y : K) : ℝ) * (quadraticChar K ((x⁻¹ : Kˣ) : K) : ℝ) * hx

/-- **`E_{0,1} = d₀ E_{1,0} d₀`** on the full torus. -/
theorem mellinOp_zero_one_eq_d0_conj (hq : Fintype.card K % 4 = 1) :
    mellinOp K hq 0 1 = maskMat K true false * mellinOp K hq 1 0 * maskMat K true false := by
  rw [mellinOp_zero_one_eq hq, mellinOp_one_zero_eq hq]
  ext x y
  simp only [convMat_apply, quadKer, maskMat, Matrix.diagonal_mul, Matrix.mul_diagonal,
    maskVal, ite_true, Bool.false_eq_true, ite_false, mul_one, quadraticChar_mul_inv_units]
  ring

/-- `d₀² = 1` on the torus. -/
theorem maskMat_d0_mul_self : maskMat K true false * maskMat K true false = 1 := by
  rw [maskMat, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext x
  simp only [maskVal, ite_true, Bool.false_eq_true, ite_false, mul_one]
  rw [← sq]
  exact_mod_cast quadraticChar_sq_one x.ne_zero

end Explicit

/-! ## Section 3: products of Mellin letters of degree at most two -/

section Products

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

private theorem U_two_eval_half (r : ℝ) : (U ℝ ((2 : ℕ) : ℤ)).eval (r / 2) = r ^ 2 - 1 := by
  rw [Nat.cast_ofNat, U_two]
  simp only [eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X, eval_one]
  ring

private theorem U_one_eval_half (r : ℝ) : (U ℝ ((1 : ℕ) : ℤ)).eval (r / 2) = r := by
  simp only [Nat.cast_one, U_one, eval_mul, eval_ofNat, eval_X]
  ring

private theorem U_zero_eval (r : ℝ) : (U ℝ ((0 : ℕ) : ℤ)).eval r = 1 := by
  simp

theorem mellinMult_two_zero (hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) :
    mellinMult K hq 2 0 η = mellinMult K hq 1 0 η * mellinMult K hq 1 0 η - 1 := by
  simp only [mellinMult, U_two_eval_half, U_one_eval_half, U_zero_eval]
  ring

theorem mellinMult_one_one (hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) :
    mellinMult K hq 1 1 η = mellinMult K hq 1 0 η * mellinMult K hq 0 1 η - 0 := by
  simp only [mellinMult, U_one_eval_half, U_zero_eval]
  ring

theorem mellinMult_zero_two (hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) :
    mellinMult K hq 0 2 η = mellinMult K hq 0 1 η * mellinMult K hq 0 1 η - 1 := by
  simp only [mellinMult, U_two_eval_half, U_one_eval_half, U_zero_eval]
  ring

omit [Fintype K] [DecidableEq K] in
theorem convMat_smul (c : ℝ) (g : Kˣ → ℝ) : convMat (c • g) = c • convMat g := by
  ext x y
  simp

/-- **Multiplicativity of Mellin letters.** If the multiplier of `(a, b)` is the product of the
multipliers of `(c, d)` and `(e, f)` minus a constant `s`, and the last two are Mellin
transforms of real kernels, then `E_{a,b} = E_{c,d} E_{e,f} - s`. -/
theorem mellinOp_eq_mul_sub (hq : Fintype.card K % 4 = 1) {a b c d e f : ℕ} (s : ℝ)
    {g h : Kˣ → ℝ}
    (hg : ∀ η : MulChar K ℂ, (mellinMult K hq c d η : ℂ) = ∑ t : Kˣ, η (t : K) * (g t : ℂ))
    (hh : ∀ η : MulChar K ℂ, (mellinMult K hq e f η : ℂ) = ∑ t : Kˣ, η (t : K) * (h t : ℂ))
    (hm : ∀ η : MulChar K ℂ,
      mellinMult K hq a b η = mellinMult K hq c d η * mellinMult K hq e f η - s) :
    mellinOp K hq a b = mellinOp K hq c d * mellinOp K hq e f - s • 1 := by
  rw [mellinOp_eq_convMat_of hq c d g hg, mellinOp_eq_convMat_of hq e f h hh,
    convMat_mul, ← convMat_unitDelta, ← convMat_smul, ← convMat_sub]
  refine mellinOp_eq_convMat_of hq a b _ fun η ↦ ?_
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul,
    mul_sub, Finset.sum_sub_distrib]
  rw [sum_mulChar_mconv, ← hg, ← hh, hm η]
  have hd : ∑ t : Kˣ, η (t : K) * ((s : ℂ) * (unitDelta t : ℂ)) = s := by
    simp_rw [mul_left_comm _ (s : ℂ)]
    rw [← Finset.mul_sum, sum_mulChar_unitDelta, mul_one]
  rw [hd]
  push_cast
  ring

/-- **`E_{2,0} = E_{1,0}² - 1`.** -/
theorem mellinOp_two_zero (hq : Fintype.card K % 4 = 1) :
    mellinOp K hq 2 0 = mellinOp K hq 1 0 * mellinOp K hq 1 0 - 1 := by
  simpa using mellinOp_eq_mul_sub hq 1 (mellinMult_one_zero_eq_sum hq)
    (mellinMult_one_zero_eq_sum hq) (mellinMult_two_zero hq)

/-- **`E_{1,1} = E_{1,0} E_{0,1}`.** -/
theorem mellinOp_one_one (hq : Fintype.card K % 4 = 1) :
    mellinOp K hq 1 1 = mellinOp K hq 1 0 * mellinOp K hq 0 1 := by
  simpa using mellinOp_eq_mul_sub hq 0 (mellinMult_one_zero_eq_sum hq)
    (mellinMult_zero_one_eq_sum hq) (mellinMult_one_one hq)

/-- **`E_{0,2} = E_{0,1}² - 1`.** -/
theorem mellinOp_zero_two (hq : Fintype.card K % 4 = 1) :
    mellinOp K hq 0 2 = mellinOp K hq 0 1 * mellinOp K hq 0 1 - 1 := by
  simpa using mellinOp_eq_mul_sub hq 1 (mellinMult_zero_one_eq_sum hq)
    (mellinMult_zero_one_eq_sum hq) (mellinMult_zero_two hq)

/-- `E_{0,2} = d₀ (E_{1,0}² - 1) d₀`. -/
theorem mellinOp_zero_two_eq_d0_conj (hq : Fintype.card K % 4 = 1) :
    mellinOp K hq 0 2 =
      maskMat K true false * (mellinOp K hq 1 0 * mellinOp K hq 1 0 - 1) *
        maskMat K true false := by
  rw [mellinOp_zero_two hq, mellinOp_zero_one_eq_d0_conj hq]
  set D := maskMat K true false
  set M := mellinOp K hq 1 0
  have hD : D * D = 1 := maskMat_d0_mul_self
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hD]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc D D, hD, Matrix.one_mul]

end Products

/-! ## Section 4: normalized traces of single Mellin letters -/

section Traces

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

open MellinMultConv in
/-- The real Chebyshev value cast to `ℂ` is the complex Chebyshev value at the cast. -/
theorem ofReal_eval_U (n : ℕ) (r : ℝ) :
    (((U ℝ (n : ℤ)).eval r : ℝ) : ℂ) = (U ℂ (n : ℤ)).eval (r : ℂ) := by
  rw [← map_U Complex.ofRealHom, eval_map]
  exact (eval₂_at_apply Complex.ofRealHom r).symm

theorem card_units_real_pos : (0 : ℝ) < Fintype.card Kˣ := Nat.cast_pos.mpr Fintype.card_pos

theorem card_units_real (hq : Fintype.card K % 4 = 1) :
    (Fintype.card Kˣ : ℝ) = Fintype.card K - 1 := by
  have := hq
  rw [Fintype.card_units, Nat.cast_sub Fintype.one_lt_card.le, Nat.cast_one]

omit [DecidableEq K] in
theorem five_le_card (hq : Fintype.card K % 4 = 1) : (5 : ℝ) ≤ Fintype.card K := by
  have h1 : 1 < Fintype.card K := Fintype.one_lt_card
  exact_mod_cast (show 5 ≤ Fintype.card K by omega)

/-- The normalized trace of the one-letter path `[E_{a,b}]` is the kernel value at `1`. -/
theorem openPathNormTrace_mellin (hq : Fintype.card K % 4 = 1) (a b : ℕ) :
    openPathNormTrace K hq [.mellin a b] = AppendixASheaf.mellinKernel K hq a b 1 := by
  simp only [openPathNormTrace, evalOpenPath, evalOpenLetter, Matrix.mul_one]
  rw [mellinOp_eq_convMat_mellinKernel, trace_convMat,
    mul_div_cancel_left₀ _ card_units_real_pos.ne']

/-- The kernel value at `1` is the average of the multiplier over all characters. -/
theorem mellinKernel_one_eq_avg (hq : Fintype.card K % 4 = 1) (a b : ℕ) :
    let _ : Fintype (MulChar K ℂ) := mulCharFintype K
    AppendixASheaf.mellinKernel K hq a b 1 =
      (Fintype.card Kˣ : ℝ)⁻¹ * ∑ η : MulChar K ℂ, mellinMult K hq a b η := by
  intro _
  unfold AppendixASheaf.mellinKernel
  simp only [Units.val_one, MulChar.map_one, mul_one]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_sum,
    ← Complex.ofReal_mul, Complex.ofReal_re]

theorem abs_mellinMult_le (hq : Fintype.card K % 4 = 1) (a b : ℕ) (η : MulChar K ℂ) :
    |mellinMult K hq a b η| ≤ ((a : ℝ) + 1) * ((b : ℝ) + 1) := by
  unfold mellinMult
  rw [abs_mul]
  have hre (ψ : MulChar K ℂ) : |(Paley.mellinSignedSum K hq ψ).re / 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 := (Complex.abs_re_le_norm (Paley.mellinSignedSum K hq ψ)).trans
      (MellinMultConv.norm_mellinSignedSum_le_two hq ψ)
    linarith
  have ha := abs_chebyshev_U_eval_le a (hre η)
  have hb := abs_chebyshev_U_eval_le b
    (hre (η * (quadraticChar K).ringHomComp (Int.castRingHom ℂ)))
  push_cast at ha hb
  exact mul_le_mul ha hb (abs_nonneg _) (by positivity)

/-- **Unconditional single-Mellin bound.** For `0 < a + b ≤ 2` the normalized trace of `[E_{a,b}]`
is at most `(48 c + 4)(a + 1)(b + 1) / √q`, with `c = marginalCost a b 0`. -/
theorem abs_mellinKernel_one_le (hq : Fintype.card K % 4 = 1) (a b : ℕ) (hpos : a ≠ 0 ∨ b ≠ 0)
    (hab : a + b ≤ 2) :
    |AppendixASheaf.mellinKernel K hq a b 1| ≤
      (48 * MellinMultConv.marginalCost a b 0 + 4) * (((a : ℝ) + 1) * ((b : ℝ) + 1)) /
        Real.sqrt (Fintype.card K) := by
  let _ : Fintype (MulChar K ℂ) := mulCharFintype K
  let _ : DecidableEq (MulChar K ℂ) := Classical.decEq _
  set D : ℝ := ((a : ℝ) + 1) * ((b : ℝ) + 1) with hDdef
  set c : ℝ := MellinMultConv.marginalCost a b 0
  set m : MulChar K ℂ → ℝ := fun η ↦ mellinMult K hq a b η
  have hD : 0 ≤ D := by positivity
  have hc : 0 ≤ c := by
    simp only [c, MellinMultConv.marginalCost]
    positivity
  have hq5 := five_le_card hq
  have hsq : 0 < Real.sqrt (Fintype.card K) := Real.sqrt_pos.mpr (by linarith)
  have hsqle : Real.sqrt (Fintype.card K) ≤ Fintype.card K - 1 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  let adm := Finset.univ.filter (fun η : MulChar K ℂ ↦ η ^ 4 ≠ 1)
  let bad := Finset.univ.filter (fun η : MulChar K ℂ ↦ η ^ 4 = 1)
  have hcyc : IsCyclic (MulChar K ℂ) :=
    (MulChar.mulEquiv_units K ℂ).some.isCyclic.mpr inferInstance
  have hbadc : bad.card ≤ 4 := IsCyclic.card_pow_eq_one_le (by decide)
  have hcardM : Fintype.card (MulChar K ℂ) = Fintype.card Kˣ :=
    Fintype.card_congr (MulChar.mulEquiv_units K ℂ).some.toEquiv
  have hadmc : (adm.card : ℝ) ≤ Fintype.card Kˣ := by
    rw [← hcardM]
    exact_mod_cast Finset.card_filter_le _ _
  have hsplit : ∑ η, m η = ∑ η ∈ bad, m η + ∑ η ∈ adm, m η :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun η : MulChar K ℂ ↦ η ^ 4 = 1) m).symm
  have hbad : |∑ η ∈ bad, m η| ≤ 4 * D := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun η _ ↦ abs_mellinMult_le hq a b η).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbadc) hD
  have hadm : |∑ η ∈ adm, m η| ≤ (Fintype.card Kˣ : ℝ) * (48 * (D * c) /
      Real.sqrt (Fintype.card K)) := by
    by_cases hne : adm.Nonempty
    · have h := MellinMultConv.norm_admissible_marginal_through_two hq a b 0
        (by omega) hab hne
      simp only [zpow_zero, mul_one] at h
      have hterm (η : MulChar K ℂ) :
          (U ℂ (a : ℤ)).eval (Paley.mellinSignedSum K hq η / 2) *
            (U ℂ (b : ℤ)).eval (Paley.mellinSignedSum K hq
              (η * (quadraticChar K).ringHomComp (Int.castRingHom ℂ)) / 2) = (m η : ℂ) := by
        have h0 := Complex.conj_eq_iff_re.mp (Paley.Arithmetic.mellinSignedSum_real_of_quad hq η)
        have h1 := Complex.conj_eq_iff_re.mp (Paley.Arithmetic.mellinSignedSum_real_of_quad hq
          (η * (quadraticChar K).ringHomComp (Int.castRingHom ℂ)))
        simp only [m, mellinMult, Complex.ofReal_mul, ofReal_eval_U]
        push_cast
        rw [h0, h1]
      simp only [hterm] at h
      rw [← Complex.ofReal_sum, norm_mul, norm_inv, Complex.norm_natCast,
        Complex.norm_real, Real.norm_eq_abs] at h
      have hpos : (0 : ℝ) < adm.card := by exact_mod_cast hne.card_pos
      rw [inv_mul_le_iff₀ hpos] at h
      refine h.trans (mul_le_mul_of_nonneg_right hadmc (by positivity)) |>.trans_eq ?_
      ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, abs_zero]
      positivity
  rw [mellinKernel_one_eq_avg hq a b, abs_mul, abs_inv, abs_of_pos card_units_real_pos]
  change _ * |∑ η, m η| ≤ _
  rw [hsplit, inv_mul_le_iff₀ card_units_real_pos]
  refine (abs_add_le _ _).trans ((add_le_add hbad hadm).trans ?_)
  rw [card_units_real hq]
  have hinv : 4 * D ≤ ((Fintype.card K : ℝ) - 1) * (4 * D / Real.sqrt (Fintype.card K)) := by
    rw [mul_div_assoc', le_div_iff₀ hsq]
    have := mul_le_mul_of_nonneg_left hsqle (by positivity : (0 : ℝ) ≤ 4 * D)
    linarith
  calc 4 * D + ((Fintype.card K : ℝ) - 1) * (48 * (D * c) / Real.sqrt (Fintype.card K))
      ≤ ((Fintype.card K : ℝ) - 1) * (4 * D / Real.sqrt (Fintype.card K)) +
          ((Fintype.card K : ℝ) - 1) * (48 * (D * c) / Real.sqrt (Fintype.card K)) := by
        linarith
    _ = ((Fintype.card K : ℝ) - 1) * ((48 * c + 4) * D / Real.sqrt (Fintype.card K)) := by
        ring

/-- **Unconditional single-Mellin trace bound** for every `E_{a,b}` with `0 < a + b ≤ 2`. -/
theorem abs_openPathNormTrace_mellin_le (hq : Fintype.card K % 4 = 1) (a b : ℕ)
    (hpos : a ≠ 0 ∨ b ≠ 0) (hab : a + b ≤ 2) :
    |openPathNormTrace K hq [.mellin a b]| ≤
      (48 * MellinMultConv.marginalCost a b 0 + 4) * (((a : ℝ) + 1) * ((b : ℝ) + 1)) /
        Real.sqrt (Fintype.card K) := by
  rw [openPathNormTrace_mellin]
  exact abs_mellinKernel_one_le hq a b hpos hab

end Traces

/-! ## Section 5: exact traces, masks, and the pair-stabilizer generators -/

section ExactTraces

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- `[E_{1,0}]` has normalized trace exactly zero. -/
theorem openPathNormTrace_mellin_one_zero (hq : Fintype.card K % 4 = 1) :
    openPathNormTrace K hq [.mellin 1 0] = 0 := by
  rw [openPathNormTrace_mellin, mellinKernel_one_zero, legendreKer_one]

/-- `[E_{0,1}]` has normalized trace exactly zero. -/
theorem openPathNormTrace_mellin_zero_one (hq : Fintype.card K % 4 = 1) :
    openPathNormTrace K hq [.mellin 0 1] = 0 := by
  rw [openPathNormTrace_mellin, mellinKernel_zero_one, quadKer_one]

theorem trace_mellinOp_one_zero_sq (hq : Fintype.card K % 4 = 1) :
    (mellinOp K hq 1 0 * mellinOp K hq 1 0).trace =
      (Fintype.card Kˣ : ℝ) *
        (((Fintype.card K : ℝ) ^ 2 - 2 * Fintype.card K - 3) / (Fintype.card K : ℝ) ^ 2) := by
  rw [Matrix.trace]
  simp only [Matrix.diag, mellinOp_one_zero_sq_diag hq, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]

/-- `[E_{2,0}]` has normalized trace exactly `-(2q + 3) / q²`. -/
theorem openPathNormTrace_mellin_two_zero (hq : Fintype.card K % 4 = 1) :
    openPathNormTrace K hq [.mellin 2 0] =
      -(2 * (Fintype.card K : ℝ) + 3) / (Fintype.card K : ℝ) ^ 2 := by
  have hq0 : (Fintype.card K : ℝ) ≠ 0 := by linarith [five_le_card hq]
  simp only [openPathNormTrace, evalOpenPath, evalOpenLetter, Matrix.mul_one]
  rw [mellinOp_two_zero hq, Matrix.trace_sub, trace_mellinOp_one_zero_sq hq, Matrix.trace_one,
    Fintype.card_units, ← Fintype.card_units, ← mul_sub_one,
    mul_div_cancel_left₀ _ card_units_real_pos.ne']
  field_simp
  ring

/-- `[E_{0,2}]` has normalized trace exactly `-(2q + 3) / q²`. -/
theorem openPathNormTrace_mellin_zero_two (hq : Fintype.card K % 4 = 1) :
    openPathNormTrace K hq [.mellin 0 2] =
      -(2 * (Fintype.card K : ℝ) + 3) / (Fintype.card K : ℝ) ^ 2 := by
  rw [← openPathNormTrace_mellin_two_zero hq]
  simp only [openPathNormTrace, evalOpenPath, evalOpenLetter, Matrix.mul_one]
  rw [mellinOp_zero_two_eq_d0_conj hq, mellinOp_two_zero hq, Matrix.trace_mul_cycle,
    maskMat_d0_mul_self, Matrix.one_mul]

/-- The trace of `diag(d) E_{a,b} diag(e)` is `k(1) ∑ₓ d(x) e(x)`. -/
theorem trace_diagonal_mellinOp_diagonal (hq : Fintype.card K % 4 = 1) (a b : ℕ)
    (d e : Kˣ → ℝ) :
    (Matrix.diagonal d * (mellinOp K hq a b * Matrix.diagonal e)).trace =
      AppendixASheaf.mellinKernel K hq a b 1 * ∑ x, d x * e x := by
  rw [mellinOp_eq_convMat_mellinKernel, Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Matrix.diag, Matrix.diagonal_mul, Matrix.mul_diagonal, convMat_apply,
    mul_inv_cancel]
  ring

theorem abs_maskVal_le_one (b₀ b₁ : Bool) (x : Kˣ) : |maskVal K b₀ b₁ x| ≤ 1 := by
  unfold maskVal
  rw [abs_mul]
  have h₀ : |(if b₀ then (quadraticChar K (x : K) : ℝ) else 1)| ≤ 1 := by
    split_ifs
    · exact abs_quadraticChar_le_one _
    · simp
  have h₁ : |(if b₁ then (quadraticChar K (1 - (x : K)) : ℝ) else 1)| ≤ 1 := by
    split_ifs
    · exact abs_quadraticChar_le_one _
    · simp
  exact (mul_le_mul h₀ h₁ (abs_nonneg _) zero_le_one).trans (by norm_num)

/-- **Masks around a Mellin letter.** For all Klein masks `m, m'` the normalized trace of
`[m, E_{a,b}, m']` is `k(1)` times the normalized mean of `m m'`. -/
theorem openPathNormTrace_mask_mellin_mask (hq : Fintype.card K % 4 = 1)
    (b₀ b₁ c₀ c₁ : Bool) (a b : ℕ) :
    openPathNormTrace K hq [.det (.mask b₀ b₁), .mellin a b, .det (.mask c₀ c₁)] =
      AppendixASheaf.mellinKernel K hq a b 1 *
        ((Fintype.card Kˣ : ℝ)⁻¹ * ∑ x, maskVal K b₀ b₁ x * maskVal K c₀ c₁ x) := by
  simp only [openPathNormTrace, evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_one,
    maskMat]
  rw [trace_diagonal_mellinOp_diagonal]
  ring

theorem abs_openPathNormTrace_mask_mellin_mask_le (hq : Fintype.card K % 4 = 1)
    (b₀ b₁ c₀ c₁ : Bool) (a b : ℕ) :
    |openPathNormTrace K hq [.det (.mask b₀ b₁), .mellin a b, .det (.mask c₀ c₁)]| ≤
      |AppendixASheaf.mellinKernel K hq a b 1| := by
  rw [openPathNormTrace_mask_mellin_mask, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  rw [abs_mul, abs_inv, abs_of_pos card_units_real_pos, inv_mul_le_iff₀ card_units_real_pos,
    mul_one]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ x ∈ Finset.univ, |maskVal K b₀ b₁ x * maskVal K c₀ c₁ x| ≤ 1 := fun x _ ↦ by
    rw [abs_mul]
    exact (mul_le_mul (abs_maskVal_le_one _ _ x) (abs_maskVal_le_one _ _ x) (abs_nonneg _)
      zero_le_one).trans (by norm_num)
  refine (Finset.sum_le_sum h).trans ?_
  simp

/-- **Masked single-Mellin bound**, unconditional for `0 < a + b ≤ 2`. -/
theorem abs_openPathNormTrace_mask_mellin_mask_le_sqrt (hq : Fintype.card K % 4 = 1)
    (b₀ b₁ c₀ c₁ : Bool) (a b : ℕ) (hpos : a ≠ 0 ∨ b ≠ 0) (hab : a + b ≤ 2) :
    |openPathNormTrace K hq [.det (.mask b₀ b₁), .mellin a b, .det (.mask c₀ c₁)]| ≤
      (48 * MellinMultConv.marginalCost a b 0 + 4) * (((a : ℝ) + 1) * ((b : ℝ) + 1)) /
        Real.sqrt (Fintype.card K) :=
  (abs_openPathNormTrace_mask_mellin_mask_le hq b₀ b₁ c₀ c₁ a b).trans
    (abs_mellinKernel_one_le hq a b hpos hab)

theorem sum_units_quadraticChar (hq : Fintype.card K % 4 = 1) :
    ∑ x : Kˣ, (quadraticChar K (x : K) : ℝ) = 0 := by
  have h := quadraticChar_sum_zero (Paley.Basic.ringChar_ne_two_of_card_mod_four hq)
  have he : ∑ x : Kˣ, (quadraticChar K (x : K) : ℝ) = ∑ z : K, (quadraticChar K z : ℝ) := by
    refine Fintype.sum_of_injective Units.val Units.val_injective _ _ (fun z hz ↦ ?_)
      fun _ ↦ rfl
    have hz0 : z = 0 := by
      by_contra h'
      exact hz ⟨Units.mk0 z h', rfl⟩
    simp [hz0]
  rw [he]
  exact_mod_cast h

/-- **`d₀` before a Mellin letter kills the trace:** `[d₀, E_{a,b}]` has normalized trace `0`. -/
theorem openPathNormTrace_d0_mellin (hq : Fintype.card K % 4 = 1) (a b : ℕ) :
    openPathNormTrace K hq [.det (.mask true false), .mellin a b] = 0 := by
  have h := openPathNormTrace_mask_mellin_mask hq true false false false a b
  simp only [openPathNormTrace, evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_one]
    at h ⊢
  have h1 : maskMat K false false = 1 := by
    rw [maskMat, ← Matrix.diagonal_one]
    congr 1
    funext x
    simp [maskVal]
  rw [h1, Matrix.mul_one] at h
  rw [h]
  simp only [maskVal, ite_true, Bool.false_eq_true, ite_false, mul_one,
    sum_units_quadraticChar hq, mul_zero]

/-- **The conference step before a Mellin letter kills the trace:** `[U, E_{a,b}]` has normalized
trace `0` for every `(a, b)`, since `∑_{y ∈ Kˣ} χ(y) = 0`. -/
theorem openPathNormTrace_conf_mellin (hq : Fintype.card K % 4 = 1) (a b : ℕ) :
    openPathNormTrace K hq [.det .confStep, .mellin a b] = 0 := by
  set k := AppendixASheaf.mellinKernel K hq a b
  set C : ℝ := ∑ t : Kˣ, (Real.sqrt (Fintype.card K))⁻¹ *
    (quadraticChar K ((t : K) - 1) : ℝ) * k t
  simp only [openPathNormTrace, evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_one]
  rw [mellinOp_eq_convMat_mellinKernel, div_eq_zero_iff]
  left
  change ∑ x : Kˣ, ∑ y : Kˣ, confTorusOp K x y * convMat k y x = 0
  rw [Finset.sum_comm]
  have hy (y : Kˣ) : ∑ x : Kˣ, confTorusOp K x y * convMat k y x =
      (quadraticChar K (y : K) : ℝ) * C := by
    rw [← Fintype.sum_equiv (Equiv.mulRight y) (fun t ↦ confTorusOp K (t * y) y *
      convMat k y (t * y)) _ fun _ ↦ rfl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [AppendixASheaf.confTorusOp_apply hq, convMat_apply, mul_inv_cancel_right,
      show ((t * y : Kˣ) : K) - y = ((t : K) - 1) * y by rw [Units.val_mul]; ring, map_mul,
      Int.cast_mul]
    ring
  simp_rw [hy]
  rw [← Finset.sum_mul, sum_units_quadraticChar hq, zero_mul]

end ExactTraces

/-! ## Section 6: the inversion `R_j` before a Mellin letter -/

section Inversion

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The trace of `R_j E_{a,b}` is the kernel summed over the squares `x²`. -/
theorem trace_Rj_mellinOp (hq : Fintype.card K % 4 = 1) (a b : ℕ) :
    (permTorusMat K permRj * mellinOp K hq a b).trace =
      ∑ x : Kˣ, AppendixASheaf.mellinKernel K hq a b (x * x) := by
  rw [mellinOp_eq_convMat_mellinKernel]
  change ∑ x : Kˣ, ∑ y : Kˣ, permTorusMat K permRj x y * convMat _ y x = _
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp_rw [AppendixASheaf.permTorusMat_permRj_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single x⁻¹
    (fun y _ hy ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Units.ext (by simpa using h)) hy)
    (by simp), ite_eq_left_iff.mpr (fun h ↦ absurd (by simp) h), convMat_apply, inv_inv]

/-- The kernel summed over the squares is the sum of the multiplier over the characters of order
dividing two. -/
theorem sum_mellinKernel_sq (hq : Fintype.card K % 4 = 1) (a b : ℕ) :
    let _ : Fintype (MulChar K ℂ) := mulCharFintype K
    let _ : DecidableEq (MulChar K ℂ) := Classical.decEq _
    ∑ x : Kˣ, AppendixASheaf.mellinKernel K hq a b (x * x) =
      ∑ η ∈ Finset.univ.filter (fun η : MulChar K ℂ ↦ η ^ 2 = 1), mellinMult K hq a b η := by
  intro _ _
  have hinner (η : MulChar K ℂ) : ∑ x : Kˣ, η ((x * x : Kˣ) : K) =
      if η ^ 2 = 1 then (Fintype.card Kˣ : ℂ) else 0 := by
    have hx (x : Kˣ) : η ((x * x : Kˣ) : K) = (η ^ 2) (x : K) := by
      rw [MulChar.pow_apply_coe, Units.val_mul, map_mul, sq]
    simp_rw [hx]
    split_ifs with h
    · simp [h]
    · exact sum_units_mulChar_eq_zero h
  have hc : ∑ x : Kˣ, ((Fintype.card Kˣ : ℂ)⁻¹ *
      ∑ η : MulChar K ℂ, (mellinMult K hq a b η : ℂ) * η ((x * x : Kˣ) : K)) =
      ((∑ η ∈ Finset.univ.filter (fun η : MulChar K ℂ ↦ η ^ 2 = 1),
        mellinMult K hq a b η : ℝ) : ℂ) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hinner, mul_ite, mul_zero]
    rw [← Finset.sum_filter, Complex.ofReal_sum, ← Finset.sum_mul]
    have hne : (Fintype.card Kˣ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    field_simp
  unfold AppendixASheaf.mellinKernel
  rw [← Complex.re_sum, hc, Complex.ofReal_re]

/-- **`R_j` before a Mellin letter:** for every `(a, b)`, the normalized trace of
`[R_j, E_{a,b}]` is at most `2 (a + 1)(b + 1) / (q - 1)`, unconditionally. -/
theorem abs_openPathNormTrace_Rj_mellin_le (hq : Fintype.card K % 4 = 1) (a b : ℕ) :
    |openPathNormTrace K hq [.det (.perm permRj), .mellin a b]| ≤
      2 * (((a : ℝ) + 1) * ((b : ℝ) + 1)) / ((Fintype.card K : ℝ) - 1) := by
  let _ : Fintype (MulChar K ℂ) := mulCharFintype K
  let _ : DecidableEq (MulChar K ℂ) := Classical.decEq _
  simp only [openPathNormTrace, evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_one]
  rw [trace_Rj_mellinOp, sum_mellinKernel_sq, abs_div, abs_of_pos card_units_real_pos,
    card_units_real hq]
  have hq1 : 0 < (Fintype.card K : ℝ) - 1 := by linarith [five_le_card hq]
  refine div_le_div_of_nonneg_right ?_ hq1.le
  have hcyc : IsCyclic (MulChar K ℂ) :=
    (MulChar.mulEquiv_units K ℂ).some.isCyclic.mpr inferInstance
  have hc : (Finset.univ.filter (fun η : MulChar K ℂ ↦ η ^ 2 = 1)).card ≤ 2 :=
    IsCyclic.card_pow_eq_one_le (by decide)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun η _ ↦ abs_mellinMult_le hq a b η).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

end Inversion

/-! ## Section 7: the geometric Mellin step on Euclidean stages -/

section SheafStep

open AlgebraicGeometry MellinMultConv

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

section General

variable {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)] (ι : PadicAlgCl l →+* ℂ)

/-- The real part of the degree-one trace of a complex on `𝔾_m`, as a vector on `Kˣ`. -/
def realTraceGm (B : WeilComplex K l (QuadraticKummer.gmScheme K)) (x : Kˣ) : ℝ :=
  (MellinMultConv.trace ι B x).re

/-- If a kernel sheaf has trace function `mellinKernel K hq a b`, multiplicative convolution with
it acts on real traces as `E_{a,b}`. -/
theorem realTraceGm_multConv (hq : Fintype.card K % 4 = 1) (a b : ℕ) (A : Kernel K l)
    (B : WeilComplex K l (QuadraticKummer.gmScheme K))
    (hA : MellinMultConv.trace ι A.extend =
      fun z ↦ (AppendixASheaf.mellinKernel K hq a b z : ℂ)) :
    realTraceGm ι (multConv A B) = mellinOp K hq a b *ᵥ realTraceGm ι B := by
  funext x
  rw [realTraceGm, AppendixASheaf.trace_multConv_eq_mellinOp hq a b ι A B hA x, Complex.re_sum]
  simp only [Complex.re_ofReal_mul, Matrix.mulVec, dotProduct, realTraceGm]

/-- `‖E_{a,b}‖₂ ≤ (a + 1)(b + 1)`, unconditionally. -/
theorem matOpNormLe_mellinOp_uncond (hq : Fintype.card K % 4 = 1) (a b : ℕ) :
    Quartet.matOpNormLe (mellinOp K hq a b) (((a : ℝ) + 1) * ((b : ℝ) + 1)) := by
  have h := matOpNormLe_mellinOp hq (MellinMultConv.norm_mellinSignedSum_le_two hq) a b
  push_cast at h
  exact h

/-- **Euclidean Mellin step.** If the real trace of `B` is within `ε` of `v` in the normalized
Euclidean norm, then the real trace of `A ⋆ B` is within `(a + 1)(b + 1) ε` of `E_{a,b} v`,
for any kernel sheaf `A` realizing `mellinKernel K hq a b`. -/
theorem torusL2_multConv_sub_le (hq : Fintype.card K % 4 = 1) (a b : ℕ) (A : Kernel K l)
    (B : WeilComplex K l (QuadraticKummer.gmScheme K))
    (hA : MellinMultConv.trace ι A.extend =
      fun z ↦ (AppendixASheaf.mellinKernel K hq a b z : ℂ))
    (v : Kˣ → ℝ) {ε : ℝ} (hB : AppendixAL2.torusL2 (realTraceGm ι B - v) ≤ ε) :
    AppendixAL2.torusL2 (realTraceGm ι (multConv A B) - mellinOp K hq a b *ᵥ v) ≤
      (((a : ℝ) + 1) * ((b : ℝ) + 1)) * ε := by
  rw [realTraceGm_multConv ι hq a b A B hA, ← Matrix.mulVec_sub]
  exact (AppendixAL2.torusL2_mulVec_le (matOpNormLe_mellinOp_uncond hq a b) _).trans
    (mul_le_mul_of_nonneg_left hB (by positivity))

/-- The extension by zero of a lisse sheaf on `Y = 𝔸¹ \ {0, 1}` to `𝔾_m` has the torus trace of
that sheaf. -/
theorem trace_fromParameter_eq_torusTrace (F : WeilSheaf K l (LegendreSheaf.legendreBase K))
    (hF : F.IsLisse) :
    MellinMultConv.trace ι (fromParameter K F hF).extend = AppendixASheaf.torusTrace ι F := by
  funext x
  by_cases hx : (x : K) = 1
  · have h1 : x = 1 := Units.ext hx
    subst h1
    rw [trace_fromParameter_one, AppendixAL2.torusTrace_of_mem ι F
      (by exact AppendixAL2.one_mem_punctures)]
  · have hxp : (x : K) ∉ LegendreSheaf.punctures K :=
      (AppendixASheaf.not_mem_punctures_iff _).mpr ⟨x.ne_zero, hx⟩
    rw [trace_fromParameter ι F hF x hx, AppendixAL2.torusTrace_of_not_mem ι F hxp,
      AppendixASheaf.legendreBasePoint_eq]

theorem realTraceGm_fromParameter (F : WeilSheaf K l (LegendreSheaf.legendreBase K))
    (hF : F.IsLisse) :
    realTraceGm ι (fromParameter K F hF).extend = AppendixAL2.realTrace ι F := by
  funext x
  rw [realTraceGm, trace_fromParameter_eq_torusTrace, AppendixAL2.realTrace]

/-- **Mellin step on a Euclidean stage.** For a Euclidean stage `F` on `Y` approximating `v` and
a kernel sheaf `A` realizing `mellinKernel K hq a b`, the convolution of `A` with the extension by
zero of `F` has real trace within `(a + 1)(b + 1) ε` of `E_{a,b} v`. -/
theorem l2Stage_mellin_sub_le (hq : Fintype.card K % 4 = 1) (a b : ℕ)
    {F : WeilSheaf K l (LegendreSheaf.legendreBase K)} {w : ℝ} {r : ℕ} {v : Kˣ → ℝ} {ε : ℝ}
    (p : AppendixAL2.L2Stage ι F w r v ε) (A : Kernel K l)
    (hA : MellinMultConv.trace ι A.extend =
      fun z ↦ (AppendixASheaf.mellinKernel K hq a b z : ℂ)) :
    AppendixAL2.torusL2 (realTraceGm ι (multConv A (fromParameter K F p.lisse).extend) -
        mellinOp K hq a b *ᵥ v) ≤ (((a : ℝ) + 1) * ((b : ℝ) + 1)) * ε := by
  refine torusL2_multConv_sub_le ι hq a b A _ hA v ?_
  rw [realTraceGm_fromParameter]
  exact p.approx

end General

section Legendre

variable [Fact (ringChar K ≠ 2)] (ι : PadicAlgCl 2 →+* ℂ)

/-- **The kernel sheaf of `E_{1,0}`.** The signed Legendre kernel `legendreKernel` has trace
function exactly `mellinKernel K hq 1 0`. -/
theorem trace_legendreKernel_eq_mellinKernel (hq : Fintype.card K % 4 = 1) :
    MellinMultConv.trace ι (legendreKernel K 2 ι).extend =
      fun z ↦ (AppendixASheaf.mellinKernel K hq 1 0 z : ℂ) := by
  funext z
  rw [trace_legendreKernel, mellinKernel_one_zero, legendreKer]
  simp only [MellinMultConv.cubic, LegendreSecondMoment.legendreTraceSum,
    MulChar.ringHomComp_apply, eq_intCast]
  push_cast
  ring

/-- **The kernel sheaf of `E_{0,1}`.** The quadratic twist of the Legendre kernel has trace
function exactly `mellinKernel K hq 0 1`. -/
theorem trace_quadTwist_legendreKernel_eq_mellinKernel (hq : Fintype.card K % 4 = 1) :
    MellinMultConv.trace ι (quadTwist (legendreKernel K 2 ι)).extend =
      fun z ↦ (AppendixASheaf.mellinKernel K hq 0 1 z : ℂ) := by
  funext z
  simp only [trace_quadTwist, trace_legendreKernel_eq_mellinKernel ι hq, mellinKernel_zero_one,
    mellinKernel_one_zero, quadKer, MulChar.ringHomComp_apply, eq_intCast]
  push_cast
  ring

/-- `E_{1,0}` on real traces is convolution with the Legendre kernel sheaf. -/
theorem realTraceGm_legendreKernel (hq : Fintype.card K % 4 = 1)
    (B : WeilComplex K 2 (QuadraticKummer.gmScheme K)) :
    realTraceGm ι (multConv (legendreKernel K 2 ι) B) = mellinOp K hq 1 0 *ᵥ realTraceGm ι B :=
  realTraceGm_multConv ι hq 1 0 _ B (trace_legendreKernel_eq_mellinKernel ι hq)

/-- `E_{0,1}` on real traces is convolution with the twisted Legendre kernel sheaf. -/
theorem realTraceGm_quadTwist_legendreKernel (hq : Fintype.card K % 4 = 1)
    (B : WeilComplex K 2 (QuadraticKummer.gmScheme K)) :
    realTraceGm ι (multConv (quadTwist (legendreKernel K 2 ι)) B) =
      mellinOp K hq 0 1 *ᵥ realTraceGm ι B :=
  realTraceGm_multConv ι hq 0 1 _ B (trace_quadTwist_legendreKernel_eq_mellinKernel ι hq)

/-- `E_{2,0}` on real traces: two Legendre convolutions minus the identity. -/
theorem mellinOp_two_zero_mulVec_realTraceGm (hq : Fintype.card K % 4 = 1)
    (B : WeilComplex K 2 (QuadraticKummer.gmScheme K)) :
    mellinOp K hq 2 0 *ᵥ realTraceGm ι B =
      realTraceGm ι (multConv (legendreKernel K 2 ι) (multConv (legendreKernel K 2 ι) B)) -
        realTraceGm ι B := by
  rw [realTraceGm_legendreKernel ι hq, realTraceGm_legendreKernel ι hq, Matrix.mulVec_mulVec,
    mellinOp_two_zero hq, Matrix.sub_mulVec, Matrix.one_mulVec]

/-- `E_{1,1}` on real traces: a twisted and an untwisted Legendre convolution. -/
theorem mellinOp_one_one_mulVec_realTraceGm (hq : Fintype.card K % 4 = 1)
    (B : WeilComplex K 2 (QuadraticKummer.gmScheme K)) :
    mellinOp K hq 1 1 *ᵥ realTraceGm ι B =
      realTraceGm ι (multConv (legendreKernel K 2 ι)
        (multConv (quadTwist (legendreKernel K 2 ι)) B)) := by
  rw [realTraceGm_legendreKernel ι hq, realTraceGm_quadTwist_legendreKernel ι hq,
    Matrix.mulVec_mulVec, mellinOp_one_one hq]

/-- `E_{0,2}` on real traces: two twisted Legendre convolutions minus the identity. -/
theorem mellinOp_zero_two_mulVec_realTraceGm (hq : Fintype.card K % 4 = 1)
    (B : WeilComplex K 2 (QuadraticKummer.gmScheme K)) :
    mellinOp K hq 0 2 *ᵥ realTraceGm ι B =
      realTraceGm ι (multConv (quadTwist (legendreKernel K 2 ι))
        (multConv (quadTwist (legendreKernel K 2 ι)) B)) - realTraceGm ι B := by
  rw [realTraceGm_quadTwist_legendreKernel ι hq, realTraceGm_quadTwist_legendreKernel ι hq,
    Matrix.mulVec_mulVec, mellinOp_zero_two hq, Matrix.sub_mulVec, Matrix.one_mulVec]

/-- **Unconditional Mellin step `E_{1,0}` on Euclidean stages**, realized by the Legendre kernel
sheaf, with error growth at most `2`. -/
theorem l2Stage_legendreKernel_sub_le (hq : Fintype.card K % 4 = 1)
    {F : WeilSheaf K 2 (LegendreSheaf.legendreBase K)} {w : ℝ} {r : ℕ} {v : Kˣ → ℝ} {ε : ℝ}
    (p : AppendixAL2.L2Stage ι F w r v ε) :
    AppendixAL2.torusL2 (realTraceGm ι
        (multConv (legendreKernel K 2 ι) (fromParameter K F p.lisse).extend) -
        mellinOp K hq 1 0 *ᵥ v) ≤ 2 * ε := by
  have h := l2Stage_mellin_sub_le ι hq 1 0 p _
    (trace_legendreKernel_eq_mellinKernel ι hq)
  norm_num at h
  linarith

/-- **Unconditional Mellin step `E_{0,1}` on Euclidean stages**, realized by the twisted Legendre
kernel sheaf, with error growth at most `2`. -/
theorem l2Stage_quadTwist_legendreKernel_sub_le (hq : Fintype.card K % 4 = 1)
    {F : WeilSheaf K 2 (LegendreSheaf.legendreBase K)} {w : ℝ} {r : ℕ} {v : Kˣ → ℝ} {ε : ℝ}
    (p : AppendixAL2.L2Stage ι F w r v ε) :
    AppendixAL2.torusL2 (realTraceGm ι
        (multConv (quadTwist (legendreKernel K 2 ι)) (fromParameter K F p.lisse).extend) -
        mellinOp K hq 0 1 *ᵥ v) ≤ 2 * ε := by
  have h := l2Stage_mellin_sub_le ι hq 0 1 p _
    (trace_quadTwist_legendreKernel_eq_mellinKernel ι hq)
  norm_num at h
  linarith

/-- **`E_{1,0}` as two `MC_χ` steps.** For every input `v` on `Kˣ` and output `a`, the action of
`E_{1,0}` is `q⁻¹` times two quadratic middle-convolution steps of `v` twisted by
`χ(y)³ χ(a - y)`, a twist that moves with the output. -/
theorem mellinOp_one_zero_mulVec_eq_chiStep (hq : Fintype.card K % 4 = 1) (v : Kˣ → ℝ)
    (x : Kˣ) :
    ((mellinOp K hq 1 0 *ᵥ v) x : ℂ) =
      (Fintype.card K : ℂ)⁻¹ * chiStep (chiStep (fun y : K ↦
        (quadraticChar K y : ℂ) ^ 3 * (quadraticChar K ((x : K) - y) : ℂ) *
          extendUnits (fun z ↦ (v z : ℂ)) y)) (x : K) := by
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  rw [← conv_legendre_eq_chiStep ι hq, trace_legendreKernel_eq_mellinKernel ι hq,
    ← AppendixASheaf.sum_mellinOp_mul_eq_conv]
  simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]

end Legendre

end SheafStep

/-! ## Section 8: the first two-Mellin open paths -/

section TwoMellin

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- **`[E_{1,0}, d₁, E_{1,0}]`** (already proved in `AppendixAAdmissiblePaths`): normalized trace
at most `1 / q`, unconditionally. -/
theorem abs_openPathNormTrace_mellin_d1_mellin_le (hq : Fintype.card K % 4 = 1) :
    |openPathNormTrace K hq [.mellin 1 0, .det (.mask false true), .mellin 1 0]| ≤
      1 / (Fintype.card K : ℝ) :=
  abs_openPathNormTrace_regWordP02_le hq

/-- The trace of `R_r C_g` is the sum of `g` over `Kˣ \ {-1}`, through `x ↦ x / (1 - x)`. -/
theorem trace_Rr_convMat (g : Kˣ → ℝ) :
    (permTorusMat K permRr * convMat g).trace = ∑ u : Kˣ, g u - g (-1) := by
  change ∑ x : Kˣ, ∑ y : Kˣ, permTorusMat K permRr x y * convMat g y x = _
  simp_rw [AppendixASheaf.permTorusMat_permRr_apply, ite_mul, one_mul, zero_mul, convMat_apply]
  have h1 : ∑ y : Kˣ, (if (y : K) = 1 - ((1 : Kˣ) : K) then g (1 * y⁻¹) else 0) = 0 :=
    Finset.sum_eq_zero fun y _ ↦ ite_eq_right_iff.mpr fun h ↦ by simp at h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Kˣ)), h1, zero_add,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ (-1 : Kˣ)), add_sub_cancel_right]
  have hx1 {x : Kˣ} (hx : x ∈ Finset.univ.erase 1) : (1 : K) - x ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hx).1 (Units.ext h.symm)
  have hu1 {u : Kˣ} (hu : u ∈ Finset.univ.erase (-1)) : (1 : K) + u ≠ 0 := by
    intro h
    refine (Finset.mem_erase.mp hu).1 (Units.ext ?_)
    rw [Units.val_neg, Units.val_one]
    linear_combination h
  refine Finset.sum_bij' (fun x hx ↦ Units.mk0 ((x : K) / (1 - x))
      (div_ne_zero x.ne_zero (hx1 hx)))
    (fun u hu ↦ Units.mk0 ((u : K) / (1 + u)) (div_ne_zero u.ne_zero (hu1 hu)))
    (fun x hx ↦ ?_) (fun u hu ↦ ?_) (fun x hx ↦ ?_) (fun u hu ↦ ?_) (fun x hx ↦ ?_)
  · refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩
    have h' := congrArg Units.val h
    rw [Units.val_mk0, Units.val_neg, Units.val_one, div_eq_iff (hx1 hx)] at h'
    exact one_ne_zero (by linear_combination h' : (1 : K) = 0)
  · refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩
    have h' := congrArg Units.val h
    rw [Units.val_mk0, Units.val_one, div_eq_iff (hu1 hu)] at h'
    exact one_ne_zero (by linear_combination -h' : (1 : K) = 0)
  · refine Units.ext ?_
    simp only [Units.val_mk0]
    have := hx1 hx
    field_simp
    ring
  · refine Units.ext ?_
    simp only [Units.val_mk0]
    have := hu1 hu
    field_simp
    ring
  · rw [Finset.sum_eq_single (Units.mk0 (1 - (x : K)) (hx1 hx))]
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by simp) h)]
      congr 1
      refine Units.ext ?_
      simp [div_eq_mul_inv]
    · intro y _ hy
      exact ite_eq_right_iff.mpr fun h ↦ absurd (Units.ext h) hy
    · simp

/-- The sum of the Legendre kernel over `Kˣ` is `h₀(1) = 2 / q`. -/
theorem sum_legendreKer (hq : Fintype.card K % 4 = 1) :
    ∑ t : Kˣ, legendreKer t = 2 / (Fintype.card K : ℝ) := by
  have h := mellinMult_one_zero_eq_sum hq 1
  simp only [MulChar.one_apply_coe, one_mul] at h
  rw [mellinMult_one_zero_cast hq, Paley.Arithmetic.mellinSignedSum_one_eq hq] at h
  have h' : ((∑ t : Kˣ, legendreKer t : ℝ) : ℂ) = ((2 / (Fintype.card K : ℝ) : ℝ) : ℂ) := by
    push_cast
    exact h.symm
  exact_mod_cast h'

/-- `|(E_{1,0}²)_{x, z}| ≤ (q² - 2q - 3) / q²` for all `x, z`. -/
theorem abs_mellinOp_one_zero_sq_le (hq : Fintype.card K % 4 = 1) (x z : Kˣ) :
    |(mellinOp K hq 1 0 * mellinOp K hq 1 0) x z| ≤
      ((Fintype.card K : ℝ) ^ 2 - 2 * Fintype.card K - 3) / (Fintype.card K : ℝ) ^ 2 := by
  set M := mellinOp K hq 1 0
  have hs (y : Kˣ) : M y z = M z y := by
    rw [← Matrix.transpose_apply M z y, mellinOp_transpose]
  have hd (w : Kˣ) : (M * M) w w = ∑ y, M w y ^ 2 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [sq, ← Matrix.transpose_apply M w y, mellinOp_transpose]
  rw [← mellinOp_one_zero_sq_diag hq x, Matrix.mul_apply]
  have hb : ∑ y, |M x y * M y z| ≤ ((M * M) x x + (M * M) z z) / 2 := by
    rw [hd, hd, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    rw [hs, abs_mul]
    nlinarith [sq_nonneg (|M x y| - |M z y|), sq_abs (M x y), sq_abs (M z y)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (hb.trans (le_of_eq ?_))
  rw [mellinOp_one_zero_sq_diag hq x, mellinOp_one_zero_sq_diag hq z]
  ring

/-- **`[E_{1,0}, R_r, E_{1,0}]`**, the two-Mellin path through `R_r` (outside the pair
stabilizer): its normalized trace is exactly `(4 / q² - c(-1)) / (q - 1)`, where `c(-1)` is an
entry of `E_{1,0}²`, so it is at most `2 / (q - 1)`, unconditionally. -/
theorem abs_openPathNormTrace_mellin_Rr_mellin_le (hq : Fintype.card K % 4 = 1) :
    |openPathNormTrace K hq [.mellin 1 0, .det (.perm permRr), .mellin 1 0]| ≤
      2 / ((Fintype.card K : ℝ) - 1) := by
  have hq5 := five_le_card hq
  have hMM : mellinOp K hq 1 0 * mellinOp K hq 1 0 = convMat (mconv legendreKer legendreKer) := by
    rw [mellinOp_one_zero_eq hq, convMat_mul]
  have hc1 : mconv (legendreKer (K := K)) legendreKer (-1) =
      (mellinOp K hq 1 0 * mellinOp K hq 1 0) 1 (-1) := by
    rw [hMM, convMat_apply, inv_one, mul_one]
  have hsum : ∑ u : Kˣ, mconv legendreKer legendreKer u = (2 / (Fintype.card K : ℝ)) ^ 2 := by
    rw [← sum_legendreKer hq, sq]
    simp only [mconv, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulRight s⁻¹) _ _ fun u ↦ rfl
  have htr : (evalOpenPath K hq [.mellin 1 0, .det (.perm permRr), .mellin 1 0]).trace =
      (2 / (Fintype.card K : ℝ)) ^ 2 - mconv (legendreKer (K := K)) legendreKer (-1) := by
    simp only [evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_one]
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, hMM, trace_Rr_convMat, hsum]
  rw [openPathNormTrace, htr, card_units_real hq, abs_div,
    abs_of_pos (by linarith : (0 : ℝ) < Fintype.card K - 1)]
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  have hc := abs_mellinOp_one_zero_sq_le hq 1 (-1 : Kˣ)
  rw [← hc1] at hc
  have hq0 : (0 : ℝ) < Fintype.card K := by linarith
  have h1 : ((Fintype.card K : ℝ) ^ 2 - 2 * Fintype.card K - 3) / (Fintype.card K : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have h2 : (2 / (Fintype.card K : ℝ)) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (by positivity)]
    nlinarith
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by positivity)]
  linarith

end TwoMellin

/-! ## Section 9: `E_{1,0}` is a Hadamard product, not a word in `U` and `d₀` -/

section Hadamard

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

private theorem hadamard_key (hq : Fintype.card K % 4 = 1) (x y : Kˣ) :
    quadraticChar K (1 - ((y * x⁻¹ : Kˣ) : K)) *
        LegendreSecondMoment.legendreTraceSum K ((y * x⁻¹ : Kˣ) : K) =
      quadraticChar K ((x : K) - y) * ∑ u : Kˣ, quadraticChar K ((x : K) - u) *
        quadraticChar K (u : K) * quadraticChar K ((u : K) - y) := by
  have hx : (x : K) ≠ 0 := x.ne_zero
  have h0 : ∑ u : Kˣ, quadraticChar K ((x : K) - u) * quadraticChar K (u : K) *
        quadraticChar K ((u : K) - y) =
      ∑ u : K, quadraticChar K ((x : K) - u) * quadraticChar K u * quadraticChar K (u - y) := by
    refine Fintype.sum_of_injective Units.val Units.val_injective _ _ (fun z hz ↦ ?_)
      fun _ ↦ rfl
    have hz0 : z = 0 := by
      by_contra h'
      exact hz ⟨Units.mk0 z h', rfl⟩
    simp [hz0]
  rw [h0, LegendreSecondMoment.legendreTraceSum, Finset.mul_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight₀ (x : K) hx) _ _ fun z ↦ ?_
  simp only [Equiv.mulRight₀_apply]
  have hP : (1 - ((y * x⁻¹ : Kˣ) : K)) * (z * (z - 1) * (z - ((y * x⁻¹ : Kˣ) : K))) =
      ((x : K) - y) * (((x : K) - z * x) * (z * x) * (z * x - y)) * (-1) *
        ((x : K)⁻¹ ^ 2) ^ 2 := by
    simp only [Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp
    ring
  rw [← map_mul, hP, map_mul, map_mul, Paley.Basic.quadraticChar_neg_one_of_card_mod_four hq,
    quadraticChar_sq_one' (pow_ne_zero 2 (inv_ne_zero hx)), mul_one, mul_one]
  simp only [map_mul]

/-- **`E_{1,0} = √q · U ⊙ (U d₀ U)`.** Entrywise, `E_{1,0}` is `√q` times the Hadamard product
of the conference step `U` with the word `U d₀ U`. The extra factor `χ(x - y)` comes from
`χ(1 - x/y)` in `h₀`, so `E_{1,0}` is not the matrix product `U d₀ U d₀`. -/
theorem mellinOp_one_zero_eq_hadamard (hq : Fintype.card K % 4 = 1) :
    mellinOp K hq 1 0 = Real.sqrt (Fintype.card K) •
      (confTorusOp K ⊙ (confTorusOp K * maskMat K true false * confTorusOp K)) := by
  have hq0 : (0 : ℝ) < Fintype.card K := by linarith [five_le_card hq]
  have hs : Real.sqrt (Fintype.card K) ≠ 0 := (Real.sqrt_pos.mpr hq0).ne'
  have hss : Real.sqrt (Fintype.card K) ^ 2 = Fintype.card K := Real.sq_sqrt hq0.le
  ext x y
  rw [mellinOp_one_zero_eq hq, convMat_apply, Matrix.smul_apply, Matrix.hadamard_apply,
    Matrix.mul_apply]
  simp only [maskMat, Matrix.mul_diagonal, AppendixASheaf.confTorusOp_apply hq, maskVal,
    ite_true, Bool.false_eq_true, ite_false, mul_one, smul_eq_mul]
  have hk := congrArg (Int.cast : ℤ → ℝ) (hadamard_key hq x y)
  simp only [Int.cast_mul, Int.cast_sum] at hk
  have hsum : ∑ u : Kˣ, (Real.sqrt (Fintype.card K))⁻¹ * (quadraticChar K ((x : K) - u) : ℝ) *
        (quadraticChar K (u : K) : ℝ) *
        ((Real.sqrt (Fintype.card K))⁻¹ * (quadraticChar K ((u : K) - y) : ℝ)) =
      (Real.sqrt (Fintype.card K))⁻¹ ^ 2 * ∑ u : Kˣ, (quadraticChar K ((x : K) - u) : ℝ) *
        (quadraticChar K (u : K) : ℝ) * (quadraticChar K ((u : K) - y) : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  rw [hsum, legendreKer, mul_assoc, hk]
  field_simp
  rw [hss]
  ring

end Hadamard

end Paley.Arithmetic.AppendixAMellinStep

end
