/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Toolkit.AdmissiblePaths
public import Paley.Arithmetic.LegendreSatoTateUnconditional
public import Paley.Arithmetic.NecklaceMiddleConvStep
public import Paley.Arithmetic.MellinMultConv
import all Paley.Spectral.ProjectiveChart

/-!
# Sheaf operators for the letters of Appendix C open paths

This module starts the sheaf-to-trace bridge for `thm:open` ( and
).
The base is the Legendre base `Y = 𝔸¹ \ {0, 1}` (`LegendreSheaf.legendreBase`, which is
`puncturedAffineLine K (punctures K)` with `punctures K = {0, 1}`).
For the letters of `AppendixAAdmissible.OpenLetter` we build Weil-sheaf operators on `Y` and
prove that their Frobenius trace functions match the full-torus matrices
`AppendixAAdmissible.evalOpenLetter` at the rational points `x ∈ K \ {0, 1}`.

1. **Masks (`openMaskSheaf`).** Twisting by `ℒ_χ(x)^{b₀} ⊗ ℒ_χ(x - 1)^{b₁}` preserves lissity,
 rank, punctual purity and (geometric) irreducibility, and multiplies the trace function by
 `maskVal K b₀ b₁ x` (`map_traceFunction_openMaskSheaf`); for `q ≡ 1 (mod 4)` the factor
 `χ(x - 1)` equals the `χ(1 - x)` of `maskVal`.
2. **Ordinary insertions (`openOrdinarySheaf`).** Tensoring with `Sym^k` of the Legendre sheaf
 multiplies the rank by `k + 1`, raises the weight by `k`, and multiplies the trace by
 `(-1)^k q^{k/2} U_k(V(x)/2)`, which is `(-1)^k q^{k/2}` times the diagonal entry of
 `ordinaryOp K (k + 1)` (the letter `.ordinary d` has matrix `U_{d-1}(V/2)`, so `d = k + 1`).
 The torus potential satisfies `torusVertexV = legendreV` everywhere, and `V(1) = -1/√q`.
 For the one-letter word `[.ordinary (k + 1)]` we prove the exact decomposition of
 `openPathNormTrace` into the puncture term `U_k(-1/(2√q)) / (q - 1)` plus the normalized Weil
 trace sum of `Sym^k` over `Y` (`openPathNormTrace_ordinary_succ_eq_sheaf`), and, with the
 unconditional Sato–Tate cancellation, the bound `(k + 1)(1 + √q) / (q - 1)` for `k ≥ 1`
 (`abs_openPathNormTrace_ordinary_succ_le`).
3. **Möbius automorphisms (`mobiusOneSub`, `mobiusInv`).** Scheme automorphisms `x ↦ 1 - x` and
 `x ↦ 1 / x` of `Y` over `K`, built from units of `Γ(Y, 𝒪)`, which generate the `S₃` of mark
 permutations.
 Pullback preserves lissity, constant rank, punctual purity and geometric irreducibility, and the
 pulled-back trace is the matrix action of `permTorusMat K permRr` (for `x ↦ 1 - x`) and
 `permTorusMat K permRj` (for `x ↦ 1 / x`) on the trace extended by zero to `Kˣ`
 (`map_traceFunction_openOneSubSheaf_eq_permTorusMat`, `..._openInvSheaf_eq_permTorusMat`).
 The `PGL₂` computations use the body of `Spectral.optionRep`, hence `import all` of
 `Paley.Spectral.ProjectiveChart`.
 The conference kernel `confTorusOp` is `q^{-1/2}` times the trace of the translated Kummer
 sheaf `ℒ_χ(x - y)` (`confTorusOp_eq_shiftKummer`), and `mellinOp` is the group-algebra
 convolution with `mellinKernel`, so it acts on trace functions as `MellinMultConv.multConv`
 with any kernel sheaf whose trace is `mellinKernel` (`trace_multConv_eq_mellinOp`).
4. **Step error bridge.** For a lisse sheaf on `Y`, pure of weight `0` with vanishing geometric
 coinvariants, any function on `Kˣ` that agrees with its trace off `x = 1` has normalized
 full-torus sum at most `(|g(1)| + h¹_c(Y, F) √q) / (q - 1)` (`norm_torusMean_le`).

Not done here: the Klein-mask letter `d₁` at `x = 1`, where `maskVal` vanishes, is handled only
through the extension by zero; the conference step is matched at the kernel level, not by a
single sheaf operator on `Y`; and the geometric Mellin bridge assumes a kernel sheaf with the
prescribed trace function.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

namespace Paley.Arithmetic.AppendixASheaf

open TameCurveBound LegendreSheaf LegendreSymPower AppendixAAdmissible

/-! ## Rational points of the Legendre base -/

section Points

variable {K : Type u} [Field K]

theorem mem_punctures_iff (x : K) : x ∈ punctures K ↔ x = 0 ∨ x = 1 := by
  simp [punctures]

theorem not_mem_punctures_iff (x : K) : x ∉ punctures K ↔ x ≠ 0 ∧ x ≠ 1 := by
  simp [punctures]

theorem ne_zero_of_not_mem_punctures {x : K} (hx : x ∉ punctures K) : x ≠ 0 :=
  ((not_mem_punctures_iff x).mp hx).1

theorem ne_one_of_not_mem_punctures {x : K} (hx : x ∉ punctures K) : x ≠ 1 :=
  ((not_mem_punctures_iff x).mp hx).2

/-- The unit of the torus `Kˣ` underlying a point of `Y = 𝔸¹ \ {0, 1}`. -/
def torusUnit {x : K} (hx : x ∉ punctures K) : Kˣ :=
  Units.mk0 x (ne_zero_of_not_mem_punctures hx)

@[simp]
theorem torusUnit_val {x : K} (hx : x ∉ punctures K) : (torusUnit hx : K) = x := rfl

variable [Finite K]

theorem legendreBasePoint_eq {x : K} (hx : x ∉ punctures K) :
    legendreBasePoint K x (ne_zero_of_not_mem_punctures hx) (ne_one_of_not_mem_punctures hx) =
      puncturedAffineLinePoint K (punctures K) x hx := rfl

end Points

/-! ## Section 1: mask-twist sheaf operators -/

section Mask

variable {K : Type u} [Field K]

/-- The punctures `{0}^{b₀} ∪ {1}^{b₁}` whose Kummer lines realize the Klein mask. -/
def maskSet : Bool → Bool → Finset K
  | false, false => ∅
  | true, false => {0}
  | false, true => {1}
  | true, true => punctures K

theorem maskSet_subset (b₀ b₁ : Bool) : maskSet b₀ b₁ ⊆ punctures K := by
  intro z hz
  rw [mem_punctures_iff]
  cases b₀ <;> cases b₁ <;> simp_all [maskSet, mem_punctures_iff]

section Sheaf

variable [Finite K] {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)] [Fact (ringChar K ≠ 2)]
  {F : WeilSheaf K l (legendreBase K)}

/-- The mask letter `d₀^{b₀} d₁^{b₁}` as a twist by `ℒ_χ(x)^{b₀} ⊗ ℒ_χ(x - 1)^{b₁}` on `Y`. -/
def openMaskSheaf (b₀ b₁ : Bool) (F : WeilSheaf K l (legendreBase K)) :
    WeilSheaf K l (legendreBase K) :=
  NecklaceMC.maskTwistOnPunctured (punctures K) (maskSet b₀ b₁) (maskSet_subset b₀ b₁) F

theorem isLisse_openMaskSheaf (b₀ b₁ : Bool) (hF : F.IsLisse) :
    (openMaskSheaf b₀ b₁ F).IsLisse :=
  NecklaceMC.isLisse_maskTwistOnPunctured _ _ _ hF

theorem finrank_stalk_openMaskSheaf (b₀ b₁ : Bool) (F : WeilSheaf K l (legendreBase K))
    (x : (legendreBase K).finitePoints) :
    Module.finrank (PadicAlgCl l) ((openMaskSheaf b₀ b₁ F).stalk x).carrier =
      Module.finrank (PadicAlgCl l) (F.stalk x).carrier :=
  NecklaceMC.finrank_stalk_maskTwistOnPunctured _ _ _ F x

theorem isPunctuallyPureOfWeight_openMaskSheaf (b₀ b₁ : Bool) {ι : PadicAlgCl l →+* ℂ}
    {w : ℝ} (hF : F.IsPunctuallyPureOfWeight ι w) :
    (openMaskSheaf b₀ b₁ F).IsPunctuallyPureOfWeight ι w :=
  NecklaceMC.isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ _ hF

theorem isIrreducibleLisse_openMaskSheaf (b₀ b₁ : Bool) (hF : F.IsIrreducibleLisse) :
    (openMaskSheaf b₀ b₁ F).IsIrreducibleLisse :=
  NecklaceMC.isIrreducibleLisse_maskTwistOnPunctured _ _ _ hF

theorem isGeometricallyIrreducible_openMaskSheaf (b₀ b₁ : Bool)
    (hF : F.IsGeometricallyIrreducible) :
    (openMaskSheaf b₀ b₁ F).IsGeometricallyIrreducible :=
  NecklaceMC.isGeometricallyIrreducible_maskTwistOnPunctured _ _ _ hF

end Sheaf

section Trace

variable [Fintype K] [DecidableEq K]

/-- The product of Kummer characters over `maskSet b₀ b₁` is the mask with `x - 1` in place of
`1 - x`. -/
theorem prod_maskSet {R : Type*} [CommRing R] (b₀ b₁ : Bool) (x : K) :
    ∏ z ∈ maskSet b₀ b₁, (quadraticChar K (x - z) : R) =
      (if b₀ then (quadraticChar K x : R) else 1) *
        (if b₁ then (quadraticChar K (x - 1) : R) else 1) := by
  cases b₀ <;> cases b₁ <;> simp [maskSet, punctures]

/-- With `q ≡ 1 (mod 4)` the Kummer mask is exactly `maskVal` on the torus. -/
theorem prod_maskSet_eq_maskVal (hq : Fintype.card K % 4 = 1) (b₀ b₁ : Bool) (x : Kˣ) :
    ∏ z ∈ maskSet b₀ b₁, (quadraticChar K ((x : K) - z) : ℝ) = maskVal K b₀ b₁ x := by
  rw [prod_maskSet, maskVal, Basic.quadraticChar_sub_comm hq (x : K) 1]

variable {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)] [Fact (ringChar K ≠ 2)]

/-- Exact trace identity of the mask twist, in the coefficient field. -/
theorem traceFunction_openMaskSheaf (b₀ b₁ : Bool) (F : WeilSheaf K l (legendreBase K))
    (x : K) (hx : x ∉ punctures K) :
    (openMaskSheaf b₀ b₁ F).traceFunction 1 (puncturedAffineLinePoint K (punctures K) x hx) =
      ((if b₀ then (quadraticChar K x : PadicAlgCl l) else 1) *
        (if b₁ then (quadraticChar K (x - 1) : PadicAlgCl l) else 1)) *
        F.traceFunction 1 (puncturedAffineLinePoint K (punctures K) x hx) := by
  rw [openMaskSheaf, NecklaceMC.traceFunction_maskTwistOnPunctured, prod_maskSet]

/-- **Mask trace identity.** At every `x ∈ K \ {0, 1}` the twisted trace is
`maskVal K b₀ b₁ x` times the trace of `F`. -/
theorem map_traceFunction_openMaskSheaf (hq : Fintype.card K % 4 = 1) (ι : PadicAlgCl l →+* ℂ)
    (b₀ b₁ : Bool) (F : WeilSheaf K l (legendreBase K)) (x : K) (hx : x ∉ punctures K) :
    ι ((openMaskSheaf b₀ b₁ F).traceFunction 1
        (puncturedAffineLinePoint K (punctures K) x hx)) =
      (maskVal K b₀ b₁ (torusUnit hx) : ℂ) *
        ι (F.traceFunction 1 (puncturedAffineLinePoint K (punctures K) x hx)) := by
  rw [traceFunction_openMaskSheaf, map_mul, ← prod_maskSet_eq_maskVal hq, prod_maskSet]
  congr 1
  cases b₀ <;> cases b₁ <;> simp

/-- The same identity read as the diagonal entry of `maskMat`. -/
theorem map_traceFunction_openMaskSheaf_eq_maskMat (hq : Fintype.card K % 4 = 1)
    (ι : PadicAlgCl l →+* ℂ) (b₀ b₁ : Bool) (F : WeilSheaf K l (legendreBase K)) (x : K)
    (hx : x ∉ punctures K) :
    ι ((openMaskSheaf b₀ b₁ F).traceFunction 1
        (puncturedAffineLinePoint K (punctures K) x hx)) =
      (evalOpenLetter K hq (.det (.mask b₀ b₁)) (torusUnit hx) (torusUnit hx) : ℂ) *
        ι (F.traceFunction 1 (puncturedAffineLinePoint K (punctures K) x hx)) := by
  rw [map_traceFunction_openMaskSheaf hq]
  simp [evalOpenLetter, evalDetLetter, maskMat]

end Trace

end Mask

/-! ## Section 2: ordinary insertion sheaf operators -/

section Ordinary

open Polynomial Chebyshev

section Sheaf

variable {K : Type u} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
  {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)] {F : WeilSheaf K l (legendreBase K)}

/-- The ordinary insertion of symmetric degree `k`: tensor with `Sym^k` of the Legendre sheaf.
It realizes the letter `.ordinary (k + 1)`, whose matrix is `U_k(V / 2)`. -/
def openOrdinarySheaf (k : ℕ) (F : WeilSheaf K l (legendreBase K)) :
    WeilSheaf K l (legendreBase K) :=
  (legendreSymPower K l k).tensorObj F (isLisse_legendreSymPower K l k)

theorem isLisse_openOrdinarySheaf (k : ℕ) (hF : F.IsLisse) :
    (openOrdinarySheaf k F).IsLisse :=
  (isLisse_legendreSymPower K l k).tensorObj hF

theorem finrank_stalk_openOrdinarySheaf (k : ℕ) (F : WeilSheaf K l (legendreBase K))
    (x : (legendreBase K).finitePoints) :
    Module.finrank (PadicAlgCl l) ((openOrdinarySheaf k F).stalk x).carrier =
      (k + 1) * Module.finrank (PadicAlgCl l) (F.stalk x).carrier := by
  rw [openOrdinarySheaf, KatzMC.finrank_stalk_tensorObj, finrank_stalk_legendreSymPower]

/-- The ordinary insertion raises the weight by `k`. -/
theorem isPunctuallyPureOfWeight_openOrdinarySheaf (k : ℕ) {ι : PadicAlgCl l →+* ℂ} {w : ℝ}
    (hF : F.IsPunctuallyPureOfWeight ι w) :
    (openOrdinarySheaf k F).IsPunctuallyPureOfWeight ι (k + w) :=
  WeilSheaf.IsPunctuallyPureOfWeight.tensorObj (isLisse_legendreSymPower K l k)
    (isPunctuallyPureOfWeight_legendreSymPower K l ι k) hF

/-- Exact trace identity of the ordinary insertion, in the coefficient field. -/
theorem traceFunction_openOrdinarySheaf (k : ℕ) (F : WeilSheaf K l (legendreBase K))
    (x : K) (hx : x ∉ punctures K) :
    (openOrdinarySheaf k F).traceFunction 1 (puncturedAffineLinePoint K (punctures K) x hx) =
      (legendreSymPower K l k).traceFunction 1
          (puncturedAffineLinePoint K (punctures K) x hx) *
        F.traceFunction 1 (puncturedAffineLinePoint K (punctures K) x hx) := by
  rw [openOrdinarySheaf, WeilSheaf.traceFunction_tensorObj, mul_comm]

end Sheaf

section Trace

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K]

/-- The vertex potential on the full torus is the normalized Legendre cubic sum, including at
`x = 1`. -/
theorem torusVertexV_eq_legendreV (hq : Fintype.card K % 4 = 1) (x : Kˣ) :
    torusVertexV K x = legendreV K x := by
  rw [torusVertexV, Quartet.quartetV, Fintype.sum_option, legendreV, one_div, div_eq_inv_mul]
  simp only [Spectral.projConfR_diag hq, zero_mul, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Spectral.projConfR_none_some hq, Spectral.projConfR_some_some hq,
    Spectral.projConfR_some_some hq, Spectral.projConfR_some_some hq,
    Basic.quadraticChar_sub_comm hq 0 z, Basic.quadraticChar_sub_comm hq 1 z,
    Basic.quadraticChar_sub_comm hq (x : K) z, sub_zero, one_mul, map_mul, map_mul,
    Int.cast_mul, Int.cast_mul]

/-- The diagonal entry of `ordinaryOp K (k + 1)` is `U_k(V(x) / 2)`. -/
theorem ordinaryOp_succ_apply_self (k : ℕ) (x : Kˣ) :
    ordinaryOp K (k + 1) x x = (U ℝ k).eval (torusVertexV K x / 2) := by
  simp [ordinaryOp]

/-- `ordinaryOp` is diagonal. -/
theorem ordinaryOp_apply_of_ne (d : ℕ) {x y : Kˣ} (h : x ≠ y) : ordinaryOp K d x y = 0 := by
  simp [ordinaryOp, h]

/-- At the puncture `x = 1` the Legendre cubic sum is `-1`, so `V(1) = -1 / √q`. -/
theorem legendreV_one [Fact (ringChar K ≠ 2)] :
    legendreV K 1 = -1 / Real.sqrt (Fintype.card K) := by
  rw [legendreV]
  congr 1
  have hterm : ∀ t : K, (quadraticChar K (t * (t - 1) * (t - 1)) : ℝ) =
      (quadraticChar K t : ℝ) - if t = 1 then 1 else 0 := by
    intro t
    by_cases ht : t = 1
    · subst ht
      simp
    · have hs : t - 1 ≠ 0 := sub_ne_zero.mpr ht
      rw [mul_assoc, ← sq, map_mul, quadraticChar_sq_one' hs]
      simp [ht]
  simp_rw [hterm]
  have h0 : ∑ t : K, (quadraticChar K t : ℝ) = 0 := by
    have h := quadraticChar_sum_zero (Fact.out : ringChar K ≠ 2)
    exact_mod_cast h
  rw [Finset.sum_sub_distrib, h0, Finset.sum_ite_eq' Finset.univ (1 : K) (fun _ ↦ (1 : ℝ))]
  simp

/-- A sum over the torus splits as the puncture `x = 1` plus a sum over `K \ {0, 1}`. -/
theorem sum_units_eq_one_add {M : Type*} [AddCommMonoid M] (f : K → M) :
    ∑ x : Kˣ, f x = f 1 + ∑ a ∈ (Finset.univ.erase (0 : K)).erase 1, f a := by
  have h1 : (1 : K) ∈ Finset.univ.erase (0 : K) :=
    Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩
  rw [Finset.add_sum_erase _ _ h1]
  refine Finset.sum_bij (fun (x : Kˣ) _ ↦ (x : K))
    (fun x _ ↦ Finset.mem_erase.mpr ⟨Units.ne_zero x, Finset.mem_univ _⟩)
    (fun x₁ _ x₂ _ h ↦ Units.ext h)
    (fun a ha ↦ ⟨Units.mk0 a (Finset.mem_erase.mp ha).1, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- The diagonal of the one-letter word `[.ordinary (k + 1)]` summed over the torus: the
puncture `x = 1`, where `V(1) = -1 / √q`, plus the Legendre sum over `K \ {0, 1}`. -/
theorem trace_evalOpenPath_ordinary_succ (hq : Fintype.card K % 4 = 1)
    [Fact (ringChar K ≠ 2)] (k : ℕ) :
    (evalOpenPath K hq [.ordinary (k + 1)]).trace =
      (U ℝ k).eval (-1 / (2 * Real.sqrt (Fintype.card K))) +
        ∑ a ∈ (Finset.univ.erase (0 : K)).erase 1, (U ℝ k).eval (legendreV K a / 2) := by
  have h : (evalOpenPath K hq [.ordinary (k + 1)]).trace =
      ∑ x : Kˣ, (U ℝ k).eval (legendreV K x / 2) := by
    simp only [evalOpenPath, evalOpenLetter, Matrix.mul_one, ordinaryOp, Matrix.trace_diagonal,
      Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [torusVertexV_eq_legendreV hq]
  rw [h, sum_units_eq_one_add (fun a : K ↦ (U ℝ k).eval (legendreV K a / 2)), legendreV_one,
    div_div, mul_comm (Real.sqrt _) 2]

/-- **Exact trace of `[.ordinary (k + 1)]`.** The normalized full-torus trace is the puncture
term `U_k(-1 / (2√q)) / (q - 1)` plus the normalized Legendre Chebyshev sum over `K \ {0, 1}`. -/
theorem openPathNormTrace_ordinary_succ (hq : Fintype.card K % 4 = 1)
    [Fact (ringChar K ≠ 2)] (k : ℕ) :
    openPathNormTrace K hq [.ordinary (k + 1)] =
      ((U ℝ k).eval (-1 / (2 * Real.sqrt (Fintype.card K))) +
        ∑ a ∈ (Finset.univ.erase (0 : K)).erase 1, (U ℝ k).eval (legendreV K a / 2)) /
        (Fintype.card K - 1) := by
  rw [openPathNormTrace, trace_evalOpenPath_ordinary_succ hq k, Fintype.card_units,
    Nat.cast_sub Fintype.one_lt_card.le, Nat.cast_one]

omit [DecidableEq K] in
private lemma filter_not_mem_punctures [DecidableEq K] :
    Finset.univ.filter (· ∉ punctures K) = (Finset.univ.erase (0 : K)).erase 1 := by
  ext a
  simp [punctures, and_comm]

variable [Fact (ringChar K ≠ 2)] {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)]

/-- **Ordinary trace identity.** At every `x ∈ K \ {0, 1}` the trace of the ordinary insertion
is `(-1)^k q^{k/2}` times the diagonal entry of `ordinaryOp K (k + 1)` times the trace of `F`. -/
theorem map_traceFunction_openOrdinarySheaf (hq : Fintype.card K % 4 = 1)
    (ι : PadicAlgCl l →+* ℂ) (k : ℕ) (F : WeilSheaf K l (legendreBase K)) (x : K)
    (hx : x ∉ punctures K) :
    ι ((openOrdinarySheaf k F).traceFunction 1
        (puncturedAffineLinePoint K (punctures K) x hx)) =
      (((-1 : ℝ) ^ k * (Fintype.card K : ℝ) ^ ((k : ℝ) / 2) *
          ordinaryOp K (k + 1) (torusUnit hx) (torusUnit hx) : ℝ) : ℂ) *
        ι (F.traceFunction 1 (puncturedAffineLinePoint K (punctures K) x hx)) := by
  rw [traceFunction_openOrdinarySheaf, map_mul, ← legendreBasePoint_eq hx,
    map_traceFunction_legendreSymPower_signed ι k x, ordinaryOp_succ_apply_self,
    torusVertexV_eq_legendreV hq]
  rfl

/-- The Weil trace sum of `Sym^k` over `Y = K \ {0, 1}` is `(-1)^k q^{k/2}` times the
Legendre Chebyshev sum. -/
theorem sum_map_traceFunction_legendreSymPower (ι : PadicAlgCl l →+* ℂ) (k : ℕ) :
    (∑ x ∈ Finset.univ.filter (· ∉ punctures K),
      if hx : x ∉ punctures K then
        ι ((legendreSymPower K l k).traceFunction 1
          (puncturedAffineLinePoint K (punctures K) x hx)) else 0) =
      (((-1 : ℝ) ^ k * (Fintype.card K : ℝ) ^ ((k : ℝ) / 2) *
        ∑ a ∈ (Finset.univ.erase (0 : K)).erase 1, (U ℝ k).eval (legendreV K a / 2) : ℝ) : ℂ) := by
  rw [filter_not_mem_punctures, Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hne : a ∉ punctures K := by
    rw [← filter_not_mem_punctures] at ha
    exact (Finset.mem_filter.mp ha).2
  rw [dite_eq_left hne, ← legendreBasePoint_eq hne,
    map_traceFunction_legendreSymPower_signed ι k a]

/-- **Sheaf-to-trace decomposition of `[.ordinary (k + 1)]`.** The normalized full-torus trace
is the explicit puncture term at `x = 1` plus `(-1)^k q^{-k/2} / (q - 1)` times the Weil trace
sum of `Sym^k` of the Legendre sheaf over `Y = 𝔸¹ \ {0, 1}`. -/
theorem openPathNormTrace_ordinary_succ_eq_sheaf (hq : Fintype.card K % 4 = 1)
    (ι : PadicAlgCl l →+* ℂ) (k : ℕ) :
    (openPathNormTrace K hq [.ordinary (k + 1)] : ℂ) =
      (((U ℝ k).eval (-1 / (2 * Real.sqrt (Fintype.card K))) / (Fintype.card K - 1) : ℝ) : ℂ) +
        (((-1 : ℝ) ^ k * ((Fintype.card K : ℝ) ^ ((k : ℝ) / 2))⁻¹ /
          (Fintype.card K - 1) : ℝ) : ℂ) *
        ∑ x ∈ Finset.univ.filter (· ∉ punctures K),
          if hx : x ∉ punctures K then
            ι ((legendreSymPower K l k).traceFunction 1
              (puncturedAffineLinePoint K (punctures K) x hx)) else 0 := by
  rw [sum_map_traceFunction_legendreSymPower, openPathNormTrace_ordinary_succ hq k,
    ← Complex.ofReal_mul, ← Complex.ofReal_add]
  congr 1
  rw [add_div]
  congr 1
  set Q := (Fintype.card K : ℝ) ^ ((k : ℝ) / 2)
  set S := ∑ a ∈ (Finset.univ.erase (0 : K)).erase 1, (U ℝ k).eval (legendreV K a / 2)
  have hq0 : Q ≠ 0 := (Real.rpow_pos_of_pos (by exact_mod_cast Fintype.card_pos) _).ne'
  have hs : (-1 : ℝ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  calc S / (Fintype.card K - 1) =
        ((-1) ^ k * (-1) ^ k) * (Q⁻¹ * Q) * S / (Fintype.card K - 1) := by
          rw [hs, inv_mul_cancel₀ hq0]; ring
    _ = _ := by ring

omit [Fact l.Prime] [Fact (ringChar K ≠ l)] in
/-- **Unconditional bound for `[.ordinary d]`, `d ≥ 2`.** Combining the exact decomposition with
the unconditional Sato–Tate cancellation for `Sym^{d-1}` on `Y`:
`|openPathNormTrace K hq [.ordinary (k + 1)]| ≤ (k + 1)(1 + √q) / (q - 1)`. -/
theorem abs_openPathNormTrace_ordinary_succ_le (hq : Fintype.card K % 4 = 1) (k : ℕ)
    (hk : 1 ≤ k) :
    |openPathNormTrace K hq [.ordinary (k + 1)]| ≤
      (k + 1 : ℝ) * (1 + Real.sqrt (Fintype.card K)) / (Fintype.card K - 1) := by
  have hq1 : (1 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.one_lt_card
  have hden : (0 : ℝ) < Fintype.card K - 1 := by linarith
  have hsq : 1 ≤ Real.sqrt (Fintype.card K) := Real.one_le_sqrt.mpr hq1.le
  have ht : |(-1 / (2 * Real.sqrt (Fintype.card K)))| ≤ 1 := by
    rw [abs_div, abs_neg, abs_one, abs_of_pos (by positivity)]
    rw [div_le_one (by positivity)]
    linarith
  have h1 := abs_chebyshev_U_eval_le k ht
  have h2 := LegendreSatoTate.norm_sum_legendreV_le K k hk
  rw [openPathNormTrace_ordinary_succ hq k, abs_div, abs_of_pos hden,
    div_le_div_iff_of_pos_right hden]
  refine (abs_add_le _ _).trans ?_
  push_cast at h1
  nlinarith

end Trace

end Ordinary

/-! ## Section 3: Möbius automorphisms of `Y = 𝔸¹ \ {0, 1}` -/

section PGL

variable {K : Type*} [Field K]

theorem pgl2Act_mk_some (G : GL (Fin 2) K) (y : K)
    (h : (G : Matrix (Fin 2) (Fin 2) K) 1 0 * y + (G : Matrix (Fin 2) (Fin 2) K) 1 1 ≠ 0) :
    Spectral.pgl2Act (Matrix.ProjGenLinGroup.mk G) (some y) =
      some (((G : Matrix (Fin 2) (Fin 2) K) 0 0 * y + (G : Matrix (Fin 2) (Fin 2) K) 0 1) /
        ((G : Matrix (Fin 2) (Fin 2) K) 1 0 * y + (G : Matrix (Fin 2) (Fin 2) K) 1 1)) := by
  have hs := Spectral.switchScale_spec G (some y)
  have h0 := congrFun hs 0
  have h1 := congrFun hs 1
  cases hp : Spectral.pgl2Act (Matrix.ProjGenLinGroup.mk G) (some y) with
  | none =>
    rw [hp] at h1
    simp only [Spectral.optionRep, Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, mul_zero, mul_one, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two] at h1
    exact absurd h1.symm h
  | some z =>
    rw [hp] at h0 h1
    simp only [Spectral.optionRep, Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, mul_one, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two] at h0 h1
    rw [← h0, ← h1, mul_div_cancel_left₀ _ (by rw [h1]; exact h)]

theorem pgl2Act_mk_some_eq_none (G : GL (Fin 2) K) (y : K)
    (h : (G : Matrix (Fin 2) (Fin 2) K) 1 0 * y + (G : Matrix (Fin 2) (Fin 2) K) 1 1 = 0) :
    Spectral.pgl2Act (Matrix.ProjGenLinGroup.mk G) (some y) = none := by
  have hs := Spectral.switchScale_spec G (some y)
  have h1 := congrFun hs 1
  cases hp : Spectral.pgl2Act (Matrix.ProjGenLinGroup.mk G) (some y) with
  | none => rfl
  | some z =>
    rw [hp] at h1
    simp only [Spectral.optionRep, Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, mul_one, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two] at h1
    exact absurd (h1.trans h) (Units.ne_zero _)

theorem pgl2Act_mk_none (G : GL (Fin 2) K) (h : (G : Matrix (Fin 2) (Fin 2) K) 1 0 = 0) :
    Spectral.pgl2Act (Matrix.ProjGenLinGroup.mk G) none = none := by
  have hs := Spectral.switchScale_spec G none
  have h1 := congrFun hs 1
  cases hp : Spectral.pgl2Act (Matrix.ProjGenLinGroup.mk G) none with
  | none => rfl
  | some z =>
    rw [hp] at h1
    simp only [Spectral.optionRep, Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, mul_zero, mul_one, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, add_zero] at h1
    exact absurd (h1.trans h) (Units.ne_zero _)

theorem pgl2Act_mk_none_of_ne (G : GL (Fin 2) K) (h : (G : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0) :
    Spectral.pgl2Act (Matrix.ProjGenLinGroup.mk G) none =
      some ((G : Matrix (Fin 2) (Fin 2) K) 0 0 / (G : Matrix (Fin 2) (Fin 2) K) 1 0) := by
  have hs := Spectral.switchScale_spec G none
  have h0 := congrFun hs 0
  have h1 := congrFun hs 1
  cases hp : Spectral.pgl2Act (Matrix.ProjGenLinGroup.mk G) none with
  | none =>
    rw [hp] at h1
    simp only [Spectral.optionRep, Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, mul_zero, mul_one, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, add_zero] at h1
    exact absurd h1.symm h
  | some z =>
    rw [hp] at h0 h1
    simp only [Spectral.optionRep, Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, mul_zero, mul_one, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, add_zero] at h0 h1
    rw [← h0, ← h1, mul_div_cancel_left₀ _ (by rw [h1]; exact h)]

/-- The matrix `[[-1, 1], [0, 1]]` of `x ↦ 1 - x`. -/
def oneSubGL : GL (Fin 2) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1] (by simp)

/-- The matrix `[[0, 1], [1, 0]]` of `x ↦ 1 / x`. -/
def invGL : GL (Fin 2) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp)

/-- The mark permutation `permRr` (swapping the marks `0` and `1`) acts by `x ↦ 1 - x`. -/
theorem permPGL_permRr :
    Quartet.permPGL (K := K) permRr = Matrix.ProjGenLinGroup.mk oneSubGL := by
  refine Spectral.pgl2Act_eq_of_eq_three
    (by simp : (none : Option K) ≠ some 0)
    (by simp : (none : Option K) ≠ some 1)
    (by simp : (some (0 : K) : Option K) ≠ some 1) ?_ ?_ ?_
  · rw [show (none : Option K) = Quartet.refMark 0 from rfl, Quartet.pgl2Act_permPGL,
      show permRr 0 = 0 by decide]
    change (none : Option K) = Spectral.pgl2Act _ none
    rw [pgl2Act_mk_none _ (by simp [oneSubGL])]
  · rw [show (some 0 : Option K) = Quartet.refMark 1 from rfl, Quartet.pgl2Act_permPGL,
      show permRr 1 = 2 by decide]
    change (some 1 : Option K) = Spectral.pgl2Act _ (some 0)
    rw [pgl2Act_mk_some _ _ (by simp [oneSubGL])]
    simp [oneSubGL]
  · rw [show (some 1 : Option K) = Quartet.refMark 2 from rfl, Quartet.pgl2Act_permPGL,
      show permRr 2 = 1 by decide]
    change (some 0 : Option K) = Spectral.pgl2Act _ (some 1)
    rw [pgl2Act_mk_some _ _ (by simp [oneSubGL])]
    simp [oneSubGL]

/-- The mark permutation `permRj` (swapping the marks `∞` and `0`) acts by `x ↦ 1 / x`. -/
theorem permPGL_permRj :
    Quartet.permPGL (K := K) permRj = Matrix.ProjGenLinGroup.mk invGL := by
  refine Spectral.pgl2Act_eq_of_eq_three
    (by simp : (none : Option K) ≠ some 0)
    (by simp : (none : Option K) ≠ some 1)
    (by simp : (some (0 : K) : Option K) ≠ some 1) ?_ ?_ ?_
  · rw [show (none : Option K) = Quartet.refMark 0 from rfl, Quartet.pgl2Act_permPGL,
      show permRj 0 = 1 by decide]
    change (some 0 : Option K) = Spectral.pgl2Act _ none
    rw [pgl2Act_mk_none_of_ne _ (by simp [invGL])]
    simp [invGL]
  · rw [show (some 0 : Option K) = Quartet.refMark 1 from rfl, Quartet.pgl2Act_permPGL,
      show permRj 1 = 0 by decide]
    change (none : Option K) = Spectral.pgl2Act _ (some 0)
    rw [pgl2Act_mk_some_eq_none _ _ (by simp [invGL])]
  · rw [show (some 1 : Option K) = Quartet.refMark 2 from rfl, Quartet.pgl2Act_permPGL,
      show permRj 2 = 2 by decide]
    change (some 1 : Option K) = Spectral.pgl2Act _ (some 1)
    rw [pgl2Act_mk_some _ _ (by simp [invGL])]
    simp [invGL]

theorem pgl2Act_oneSubGL (y : K) :
    Spectral.pgl2Act (Matrix.ProjGenLinGroup.mk oneSubGL) (some y) = some (1 - y) := by
  rw [pgl2Act_mk_some _ _ (by simp [oneSubGL])]
  congr 1
  simp [oneSubGL]
  ring

theorem pgl2Act_invGL {y : K} (hy : y ≠ 0) :
    Spectral.pgl2Act (Matrix.ProjGenLinGroup.mk invGL) (some y) = some y⁻¹ := by
  rw [pgl2Act_mk_some _ _ (by simpa [invGL] using hy)]
  congr 1
  simp [invGL]

variable [Fintype K] [DecidableEq K]

theorem permTorusMat_permRr_apply (x y : Kˣ) :
    permTorusMat K permRr x y = if (y : K) = 1 - x then 1 else 0 := by
  simp only [permTorusMat, Matrix.of_apply, permPGL_permRr, pgl2Act_oneSubGL, Option.some.injEq]
  exact if_congr ⟨fun e ↦ by rw [← e]; ring, fun e ↦ by rw [e]; ring⟩ rfl rfl

theorem permTorusMat_permRj_apply (x y : Kˣ) :
    permTorusMat K permRj x y = if (y : K) = (x : K)⁻¹ then 1 else 0 := by
  simp only [permTorusMat, Matrix.of_apply, permPGL_permRj, pgl2Act_invGL y.ne_zero,
    Option.some.injEq]
  exact if_congr ⟨fun e ↦ by rw [← e, inv_inv], fun e ↦ by rw [e, inv_inv]⟩ rfl rfl

end PGL


section Mobius

variable (K : Type u) [Field K]

section Maps

variable {U : Scheme.{u}} [U.Over (Spec (.of K))]

private lemma appTop_const (g : U ⟶ affineLine K)
    (hg : g ≫ affineLine K ↘ (Spec (.of K)) = U ↘ (Spec (.of K))) (c : K) :
    g.appTop ((affineLine K ↘ (Spec (.of K))).appTop ((Scheme.ΓSpecIso (.of K)).inv.hom c)) =
      (U ↘ (Spec (.of K))).appTop ((Scheme.ΓSpecIso (.of K)).inv.hom c) := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hg]

/-- Pulling back the puncture polynomial `X (X - 1)` along the section `f` gives `f (f - 1)`. -/
theorem homOfSection_appTop_puncturePolynomial (f : Γ(U, ⊤)) :
    (affineLine.homOfSection K f).appTop (puncturePolynomial K (punctures K)) =
      f * (f - 1) := by
  have hc := appTop_const K (affineLine.homOfSection K f) (AffineSpace.homOfVector_over _ _)
  rw [puncturePolynomial, punctures, Finset.prod_cons, Finset.prod_singleton, map_mul,
    map_sub, map_sub, hc, hc, affineLine.homOfSection, AffineSpace.homOfVector_appTop_coord]
  simp

/-- The morphism `U ⟶ Y` given by a function `f` such that `f` and `f - 1` are units. -/
def toBase (f : Γ(U, ⊤)) (h₀ : IsUnit f) (h₁ : IsUnit (f - 1)) : U ⟶ legendreBase K :=
  IsOpenImmersion.lift (puncturedAffineLineIncl K (punctures K))
    (affineLine.homOfSection K f) (by
      rintro _ ⟨x, rfl⟩
      change x ∈ (affineLine.homOfSection K f) ⁻¹ᵁ
        (puncturedAffineLineOpen K (punctures K)).ι.opensRange
      rw [Scheme.Opens.opensRange_ι, puncturedAffineLineOpen, Scheme.preimage_basicOpen_top,
        homOfSection_appTop_puncturePolynomial,
        Scheme.basicOpen_of_isUnit _ (h₀.mul h₁)]
      exact trivial)

@[reassoc]
theorem toBase_incl (f : Γ(U, ⊤)) (h₀ : IsUnit f) (h₁ : IsUnit (f - 1)) :
    toBase K f h₀ h₁ ≫ puncturedAffineLineIncl K (punctures K) = affineLine.homOfSection K f :=
  IsOpenImmersion.lift_fac _ _ _

instance (f : Γ(U, ⊤)) (h₀ : IsUnit f) (h₁ : IsUnit (f - 1)) :
    (toBase K f h₀ h₁).IsOver (Spec (.of K)) := by
  constructor
  change _ ≫ puncturedAffineLineIncl K (punctures K) ≫ affineLine K ↘ (Spec (.of K)) = _
  rw [toBase_incl_assoc, comp_over]

@[simp]
theorem toBase_parameter (f : Γ(U, ⊤)) (h₀ : IsUnit f) (h₁ : IsUnit (f - 1)) :
    (toBase K f h₀ h₁).appTop (parameter K) = f := by
  rw [parameter, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, toBase_incl,
    affineLine.homOfSection, AffineSpace.homOfVector_appTop_coord]

omit [U.Over (Spec (.of K))] in
/-- Morphisms into `Y` over `K` agree when they pull back the coordinate to the same function. -/
theorem base_ext {g g' : U ⟶ legendreBase K}
    (h₁ : g ≫ legendreBase K ↘ (Spec (.of K)) = g' ≫ legendreBase K ↘ (Spec (.of K)))
    (h₂ : g.appTop (parameter K) = g'.appTop (parameter K)) : g = g' := by
  apply (cancel_mono (puncturedAffineLineIncl K (punctures K))).mp
  refine AffineSpace.hom_ext ?_ fun _ ↦ ?_
  · rw [Category.assoc, Category.assoc]
    exact h₁
  · rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
    exact h₂

end Maps

/-- The coordinate `x` is a unit on `Y`. -/
theorem isUnit_param : IsUnit (parameter K) := isUnit_parameter K

/-- The function `1 - x` on `Y`. -/
def oneSubParam : Γ(legendreBase K, ⊤) := 1 - parameter K

theorem isUnit_oneSubParam : IsUnit (oneSubParam K) := by
  rw [oneSubParam, ← neg_sub]
  exact (isUnit_parameter_sub_one K).neg

theorem isUnit_oneSubParam_sub_one : IsUnit (oneSubParam K - 1) := by
  rw [oneSubParam, sub_sub_cancel_left]
  exact (isUnit_parameter K).neg

/-- The function `1 / x` on `Y`. -/
def invParam : Γ(legendreBase K, ⊤) := ((isUnit_parameter K).unit⁻¹ : _)

theorem isUnit_invParam : IsUnit (invParam K) := Units.isUnit _

theorem invParam_mul : invParam K * parameter K = 1 :=
  (isUnit_parameter K).val_inv_mul

theorem isUnit_invParam_sub_one : IsUnit (invParam K - 1) := by
  have h : invParam K - 1 = -(invParam K * (parameter K - 1)) := by
    rw [mul_sub, invParam_mul, mul_one]; ring
  rw [h]
  exact ((isUnit_invParam K).mul (isUnit_parameter_sub_one K)).neg

/-- The Möbius automorphism `x ↦ 1 - x` of `Y`, which swaps the marks `0` and `1`. -/
def mobiusOneSub : legendreBase K ⟶ legendreBase K :=
  toBase K (oneSubParam K) (isUnit_oneSubParam K) (isUnit_oneSubParam_sub_one K)

/-- The Möbius automorphism `x ↦ 1 / x` of `Y`, which swaps the marks `∞` and `0`. -/
def mobiusInv : legendreBase K ⟶ legendreBase K :=
  toBase K (invParam K) (isUnit_invParam K) (isUnit_invParam_sub_one K)

instance : (mobiusOneSub K).IsOver (Spec (.of K)) := by
  unfold mobiusOneSub; infer_instance

instance : (mobiusInv K).IsOver (Spec (.of K)) := by
  unfold mobiusInv; infer_instance

@[simp]
theorem mobiusOneSub_parameter : (mobiusOneSub K).appTop (parameter K) = 1 - parameter K := by
  rw [mobiusOneSub, toBase_parameter]
  rfl

@[simp]
theorem mobiusInv_parameter : (mobiusInv K).appTop (parameter K) = invParam K := by
  rw [mobiusInv, toBase_parameter]

theorem mobiusOneSub_comp_self : mobiusOneSub K ≫ mobiusOneSub K = 𝟙 _ := by
  refine base_ext K (by rw [Category.assoc, comp_over, comp_over, Category.id_comp]) ?_
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, mobiusOneSub_parameter, map_sub, map_one,
    mobiusOneSub_parameter, Scheme.Hom.id_appTop]
  simp

theorem mobiusInv_comp_self : mobiusInv K ≫ mobiusInv K = 𝟙 _ := by
  refine base_ext K (by rw [Category.assoc, comp_over, comp_over, Category.id_comp]) ?_
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, mobiusInv_parameter,
    Scheme.Hom.id_appTop]
  have h := congrArg (mobiusInv K).appTop.hom (invParam_mul K)
  rw [map_mul, map_one, mobiusInv_parameter] at h
  change _ = parameter K
  calc (mobiusInv K).appTop (invParam K)
      = (mobiusInv K).appTop (invParam K) * (invParam K * parameter K) := by
        rw [invParam_mul, mul_one]
    _ = parameter K := by rw [← mul_assoc, h, one_mul]

/-- `x ↦ 1 - x` as an automorphism of `Y`. -/
def mobiusOneSubIso : legendreBase K ≅ legendreBase K :=
  ⟨mobiusOneSub K, mobiusOneSub K, mobiusOneSub_comp_self K, mobiusOneSub_comp_self K⟩

/-- `x ↦ 1 / x` as an automorphism of `Y`. -/
def mobiusInvIso : legendreBase K ≅ legendreBase K :=
  ⟨mobiusInv K, mobiusInv K, mobiusInv_comp_self K, mobiusInv_comp_self K⟩

section FieldPoints

variable {K} (L : Type u) [Field L] [Algebra K L]

/-- The affine coordinate of an `L`-point of `Y`. -/
def baseCoord (x : (legendreBase K ↘ (Spec (.of K))).fieldPoints L) : L :=
  AffineSpace.fieldPointsEquiv K L ((puncturedAffineLineIncl K (punctures K)).mapFieldPoints L x)

theorem baseCoord_eq (x : (legendreBase K ↘ (Spec (.of K))).fieldPoints L) :
    baseCoord L x = (Scheme.ΓSpecIso (.of L)).hom.hom (x.val.appTop (parameter K)) := by
  rw [baseCoord, AffineSpace.fieldPointsEquiv_apply, Scheme.Hom.mapFieldPoints_coe,
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  rfl

theorem baseCoord_injective : Function.Injective (baseCoord (K := K) L) := by
  intro x y h
  exact Subtype.ext ((cancel_mono (puncturedAffineLineIncl K (punctures K))).mp
    (congrArg Subtype.val ((AffineSpace.fieldPointsEquiv K L).injective h)))

theorem baseCoord_mapFieldPoints (φ : legendreBase K ⟶ legendreBase K)
    [φ.IsOver (Spec (.of K))] (x : (legendreBase K ↘ (Spec (.of K))).fieldPoints L) :
    baseCoord L (φ.mapFieldPoints L x) =
      (Scheme.ΓSpecIso (.of L)).hom.hom (x.val.appTop (φ.appTop (parameter K))) := by
  rw [baseCoord_eq, Scheme.Hom.mapFieldPoints_coe, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply]

theorem baseCoord_mobiusOneSub (x : (legendreBase K ↘ (Spec (.of K))).fieldPoints L) :
    baseCoord L ((mobiusOneSub K).mapFieldPoints L x) = 1 - baseCoord L x := by
  rw [baseCoord_mapFieldPoints, mobiusOneSub_parameter, baseCoord_eq, map_sub, map_one, map_sub,
    map_one]

theorem baseCoord_mobiusInv (x : (legendreBase K ↘ (Spec (.of K))).fieldPoints L) :
    baseCoord L ((mobiusInv K).mapFieldPoints L x) = (baseCoord L x)⁻¹ := by
  rw [baseCoord_mapFieldPoints, mobiusInv_parameter, baseCoord_eq]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← map_mul, ← map_mul, invParam_mul, map_one, map_one]

theorem one_sub_not_mem_punctures {x : K} (hx : x ∉ punctures K) : 1 - x ∉ punctures K := by
  rw [not_mem_punctures_iff] at hx ⊢
  exact ⟨sub_ne_zero.mpr (Ne.symm hx.2), fun h ↦ hx.1 (by linear_combination -h)⟩

theorem inv_not_mem_punctures {x : K} (hx : x ∉ punctures K) : x⁻¹ ∉ punctures K := by
  rw [not_mem_punctures_iff] at hx ⊢
  exact ⟨inv_ne_zero hx.1, fun h ↦ hx.2 (inv_eq_one.mp h)⟩

variable [Finite K]

local notation "L₁" => FiniteField.galoisExtension K 1

theorem baseCoord_puncturedAffineLinePoint (x : K) (hx : x ∉ punctures K) :
    baseCoord L₁ (puncturedAffineLinePoint K (punctures K) x hx) = algebraMap K L₁ x :=
  fieldPointsEquiv_puncturedAffineLinePoint K (punctures K) x hx

/-- `x ↦ 1 - x` on the rational points of `Y`. -/
theorem mobiusOneSub_mapFieldPoints (x : K) (hx : x ∉ punctures K) :
    (mobiusOneSub K).mapFieldPoints L₁ (puncturedAffineLinePoint K (punctures K) x hx) =
      puncturedAffineLinePoint K (punctures K) (1 - x) (one_sub_not_mem_punctures hx) := by
  apply baseCoord_injective
  rw [baseCoord_mobiusOneSub, baseCoord_puncturedAffineLinePoint,
    baseCoord_puncturedAffineLinePoint, map_sub, map_one]

/-- `x ↦ 1 / x` on the rational points of `Y`. -/
theorem mobiusInv_mapFieldPoints (x : K) (hx : x ∉ punctures K) :
    (mobiusInv K).mapFieldPoints L₁ (puncturedAffineLinePoint K (punctures K) x hx) =
      puncturedAffineLinePoint K (punctures K) x⁻¹ (inv_not_mem_punctures hx) := by
  apply baseCoord_injective
  rw [baseCoord_mobiusInv, baseCoord_puncturedAffineLinePoint,
    baseCoord_puncturedAffineLinePoint, map_inv₀]

end FieldPoints

section Pullback

variable {K} [Finite K] {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)]

/-- Pullback along an isomorphism over `K` preserves geometric irreducibility. -/
theorem isGeometricallyIrreducible_upperStar_of_inv {X Y : Scheme.{u}} [X.Over (Spec (.of K))]
    [Y.Over (Spec (.of K))] (φ : X ⟶ Y) [φ.IsOver (Spec (.of K))] (ψ : Y ⟶ X)
    (h₁ : φ ≫ ψ = 𝟙 X) (h₂ : ψ ≫ φ = 𝟙 Y) {F : WeilSheaf K l Y}
    (hF : F.IsGeometricallyIrreducible) :
    ((WeilSheaf.upperStar φ).obj F).IsGeometricallyIrreducible := by
  let E := Scheme.Hom.geometricFiberMapIso ⟨φ, ψ, h₁, h₂⟩ (comp_over φ (Spec (.of K)))
  exact (ProEtale.IsIrreducibleAdicLocalSystem.adicLowerStar_of_iso E.symm hF).of_iso
    ((ProEtale.adicUpperStarIsoLowerStarInv l E).app _).symm

/-- Pullback along any morphism over `K` preserves a constant stalk rank. -/
theorem finrank_stalk_upperStar_of_const {X Y : Scheme.{u}} [X.Over (Spec (.of K))]
    [Y.Over (Spec (.of K))] (φ : X ⟶ Y) [φ.IsOver (Spec (.of K))] {F : WeilSheaf K l Y}
    {r : ℕ} (hr : ∀ y, Module.finrank (PadicAlgCl l) (F.stalk y).carrier = r)
    (x : X.finitePoints) :
    Module.finrank (PadicAlgCl l) (((WeilSheaf.upperStar φ).obj F).stalk x).carrier = r := by
  rw [WeilSheaf.finrank_stalk_upperStar, hr]

variable {F : WeilSheaf K l (legendreBase K)}

/-- Pullback along `x ↦ 1 - x`. -/
def openOneSubSheaf (F : WeilSheaf K l (legendreBase K)) : WeilSheaf K l (legendreBase K) :=
  (WeilSheaf.upperStar (mobiusOneSub K)).obj F

/-- Pullback along `x ↦ 1 / x`. -/
def openInvSheaf (F : WeilSheaf K l (legendreBase K)) : WeilSheaf K l (legendreBase K) :=
  (WeilSheaf.upperStar (mobiusInv K)).obj F

theorem isLisse_openOneSubSheaf (hF : F.IsLisse) : (openOneSubSheaf F).IsLisse :=
  hF.upperStar _

theorem isLisse_openInvSheaf (hF : F.IsLisse) : (openInvSheaf F).IsLisse :=
  hF.upperStar _

theorem isPunctuallyPureOfWeight_openOneSubSheaf {ι : PadicAlgCl l →+* ℂ} {w : ℝ}
    (hF : F.IsPunctuallyPureOfWeight ι w) : (openOneSubSheaf F).IsPunctuallyPureOfWeight ι w :=
  hF.upperStar _

theorem isPunctuallyPureOfWeight_openInvSheaf {ι : PadicAlgCl l →+* ℂ} {w : ℝ}
    (hF : F.IsPunctuallyPureOfWeight ι w) : (openInvSheaf F).IsPunctuallyPureOfWeight ι w :=
  hF.upperStar _

theorem finrank_stalk_openOneSubSheaf {r : ℕ}
    (hr : ∀ y, Module.finrank (PadicAlgCl l) (F.stalk y).carrier = r)
    (x : (legendreBase K).finitePoints) :
    Module.finrank (PadicAlgCl l) ((openOneSubSheaf F).stalk x).carrier = r :=
  finrank_stalk_upperStar_of_const _ hr x

theorem finrank_stalk_openInvSheaf {r : ℕ}
    (hr : ∀ y, Module.finrank (PadicAlgCl l) (F.stalk y).carrier = r)
    (x : (legendreBase K).finitePoints) :
    Module.finrank (PadicAlgCl l) ((openInvSheaf F).stalk x).carrier = r :=
  finrank_stalk_upperStar_of_const _ hr x

theorem isGeometricallyIrreducible_openOneSubSheaf (hF : F.IsGeometricallyIrreducible) :
    (openOneSubSheaf F).IsGeometricallyIrreducible :=
  isGeometricallyIrreducible_upperStar_of_inv _ _ (mobiusOneSub_comp_self K)
    (mobiusOneSub_comp_self K) hF

theorem isGeometricallyIrreducible_openInvSheaf (hF : F.IsGeometricallyIrreducible) :
    (openInvSheaf F).IsGeometricallyIrreducible :=
  isGeometricallyIrreducible_upperStar_of_inv _ _ (mobiusInv_comp_self K)
    (mobiusInv_comp_self K) hF

/-- Exact trace of the pullback along `x ↦ 1 - x`. -/
theorem traceFunction_openOneSubSheaf (F : WeilSheaf K l (legendreBase K)) (x : K)
    (hx : x ∉ punctures K) :
    (openOneSubSheaf F).traceFunction 1 (puncturedAffineLinePoint K (punctures K) x hx) =
      F.traceFunction 1 (puncturedAffineLinePoint K (punctures K) (1 - x)
        (one_sub_not_mem_punctures hx)) := by
  rw [openOneSubSheaf, WeilSheaf.traceFunction_upperStar, mobiusOneSub_mapFieldPoints]

/-- Exact trace of the pullback along `x ↦ 1 / x`. -/
theorem traceFunction_openInvSheaf (F : WeilSheaf K l (legendreBase K)) (x : K)
    (hx : x ∉ punctures K) :
    (openInvSheaf F).traceFunction 1 (puncturedAffineLinePoint K (punctures K) x hx) =
      F.traceFunction 1 (puncturedAffineLinePoint K (punctures K) x⁻¹
        (inv_not_mem_punctures hx)) := by
  rw [openInvSheaf, WeilSheaf.traceFunction_upperStar, mobiusInv_mapFieldPoints]

end Pullback

section MatrixMatch

variable {K} [Fintype K] [DecidableEq K] {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)]

/-- The trace function of a sheaf on `Y`, extended by zero to the full torus `Kˣ`. -/
def torusTrace (ι : PadicAlgCl l →+* ℂ) (F : WeilSheaf K l (legendreBase K)) (y : Kˣ) : ℂ :=
  if h : (y : K) ∉ punctures K then
    ι (F.traceFunction 1 (puncturedAffineLinePoint K (punctures K) y h)) else 0

theorem torusTrace_torusUnit (ι : PadicAlgCl l →+* ℂ) (F : WeilSheaf K l (legendreBase K))
    {x : K} (hx : x ∉ punctures K) :
    torusTrace ι F (torusUnit hx) =
      ι (F.traceFunction 1 (puncturedAffineLinePoint K (punctures K) x hx)) :=
  dite_eq_left hx

/-- **Permutation trace identity for `x ↦ 1 - x`.** The trace of the pullback is the matrix action
of `permTorusMat K permRr` on the torus trace of `F`. -/
theorem map_traceFunction_openOneSubSheaf_eq_permTorusMat (ι : PadicAlgCl l →+* ℂ)
    (F : WeilSheaf K l (legendreBase K)) (x : K) (hx : x ∉ punctures K) :
    ι ((openOneSubSheaf F).traceFunction 1 (puncturedAffineLinePoint K (punctures K) x hx)) =
      ∑ y : Kˣ, (permTorusMat K permRr (torusUnit hx) y : ℂ) * torusTrace ι F y := by
  simp_rw [permTorusMat_permRr_apply, torusUnit_val]
  rw [Finset.sum_eq_single (torusUnit (one_sub_not_mem_punctures hx)) (fun y _ hy ↦ ?_)
    (by simp), torusTrace_torusUnit, traceFunction_openOneSubSheaf]
  · simp
  · have hne : ¬ ((y : K) = ((torusUnit (one_sub_not_mem_punctures hx) : Kˣ) : K)) :=
      fun h ↦ hy (Units.ext h)
    rw [torusUnit_val] at hne
    simp [hne]

/-- **Permutation trace identity for `x ↦ 1 / x`.** The trace of the pullback is the matrix action
of `permTorusMat K permRj` on the torus trace of `F`. -/
theorem map_traceFunction_openInvSheaf_eq_permTorusMat (ι : PadicAlgCl l →+* ℂ)
    (F : WeilSheaf K l (legendreBase K)) (x : K) (hx : x ∉ punctures K) :
    ι ((openInvSheaf F).traceFunction 1 (puncturedAffineLinePoint K (punctures K) x hx)) =
      ∑ y : Kˣ, (permTorusMat K permRj (torusUnit hx) y : ℂ) * torusTrace ι F y := by
  simp_rw [permTorusMat_permRj_apply, torusUnit_val]
  rw [Finset.sum_eq_single (torusUnit (inv_not_mem_punctures hx)) (fun y _ hy ↦ ?_)
    (by simp), torusTrace_torusUnit, traceFunction_openInvSheaf]
  · simp
  · have hne : ¬ ((y : K) = ((torusUnit (inv_not_mem_punctures hx) : Kˣ) : K)) :=
      fun h ↦ hy (Units.ext h)
    rw [torusUnit_val] at hne
    simp [hne]

end MatrixMatch

end Mobius

/-! ### Conference and Mellin kernels -/

section Kernels

open QuadraticGauss

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K]

/-- The conference step on the torus is the kernel `q^{-1/2} χ(x - y)`. -/
theorem confTorusOp_apply (hq : Fintype.card K % 4 = 1) (x y : Kˣ) :
    confTorusOp K x y = (Real.sqrt (Fintype.card K))⁻¹ * (quadraticChar K (x - y) : ℝ) := by
  simp [confTorusOp, Spectral.projU, Spectral.projConfR_some_some hq]

/-- **Conference kernel identity.** For a column `y` in the puncture set `S` and a row `x` off it,
the conference entry is `q^{-1/2}` times the trace of the translated Kummer sheaf `ℒ_χ(x - y)` on
`𝔸¹ \ S`, the input of the Katz additive convolution. -/
theorem confTorusOp_eq_shiftKummer (hq : Fintype.card K % 4 = 1) [Fact (ringChar K ≠ 2)]
    {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)] (ι : PadicAlgCl l →+* ℂ) (S : Finset K)
    (y : Kˣ) (hy : (y : K) ∈ S) (x : Kˣ) (hx : (x : K) ∉ S) :
    (confTorusOp K x y : ℂ) = ((Real.sqrt (Fintype.card K))⁻¹ : ℝ) *
      ι ((shiftKummerOnPunctured K l S y hy).traceFunction 1
        (puncturedAffineLinePoint K S x hx)) := by
  rw [confTorusOp_apply hq, traceFunction_shiftKummerOnPunctured, map_intCast]
  push_cast
  rfl

variable (K) in
/-- The convolution kernel of `mellinOp K hq a b` on the torus. -/
def mellinKernel (hq : Fintype.card K % 4 = 1) (a b : ℕ) (z : Kˣ) : ℝ :=
  let _ : Fintype (MulChar K ℂ) := mulCharFintype K
  (((Fintype.card Kˣ : ℂ)⁻¹) * ∑ η : MulChar K ℂ, (mellinMult K hq a b η : ℂ) * η z).re

/-- `mellinOp` is a multiplicative convolution operator: its `(x, y)` entry depends on `x / y`. -/
theorem mellinOp_apply (hq : Fintype.card K % 4 = 1) (a b : ℕ) (x y : Kˣ) :
    mellinOp K hq a b x y = mellinKernel K hq a b (x * y⁻¹) := by
  simp [mellinOp, mellinKernel, div_eq_mul_inv]

end Kernels

section MellinGeometric

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- **Mellin kernel identity.** The matrix action of `mellinOp` is the group-algebra convolution
`MellinMultConv.conv` with `mellinKernel`. -/
theorem sum_mellinOp_mul_eq_conv (hq : Fintype.card K % 4 = 1) (a b : ℕ) (f : Kˣ → ℂ)
    (x : Kˣ) :
    ∑ y : Kˣ, (mellinOp K hq a b x y : ℂ) * f y =
      MellinMultConv.conv (fun z ↦ (mellinKernel K hq a b z : ℂ)) f x := by
  let e : Kˣ ≃ Kˣ :=
    ⟨fun y ↦ x * y⁻¹, fun y ↦ x * y⁻¹, fun y ↦ by simp, fun y ↦ by simp⟩
  refine Fintype.sum_equiv e _ _ fun y ↦ ?_
  simp [e, mellinOp_apply]

variable {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)]

/-- **Geometric Mellin bridge.** If a kernel `A` on the torus has trace function `mellinKernel`,
then geometric multiplicative convolution with `A` acts on trace functions exactly as the matrix
`mellinOp K hq a b`. -/
theorem trace_multConv_eq_mellinOp (hq : Fintype.card K % 4 = 1) (a b : ℕ)
    (ι : PadicAlgCl l →+* ℂ) (A : MellinMultConv.Kernel K l)
    (B : WeilComplex K l (QuadraticKummer.gmScheme K))
    (hA : MellinMultConv.trace ι A.extend = fun z ↦ (mellinKernel K hq a b z : ℂ)) (x : Kˣ) :
    MellinMultConv.trace ι (MellinMultConv.multConv A B) x =
      ∑ y : Kˣ, (mellinOp K hq a b x y : ℂ) * MellinMultConv.trace ι B y := by
  rw [MellinMultConv.trace_multConv, hA, sum_mellinOp_mul_eq_conv]

end MellinGeometric

/-! ## Section 4: sheaf-to-trace step error bridge -/

section StepError

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] {l : ℕ} [Fact l.Prime]
  [Fact (ringChar K ≠ l)]

/-- The torus sum of the extended trace is the Weil trace sum over `Y`. -/
theorem sum_torusTrace (ι : PadicAlgCl l →+* ℂ) (F : WeilSheaf K l (legendreBase K)) :
    ∑ y : Kˣ, torusTrace ι F y =
      ∑ x ∈ Finset.univ.filter (· ∉ punctures K),
        if hx : x ∉ punctures K then
          ι (F.traceFunction 1 (puncturedAffineLinePoint K (punctures K) x hx)) else 0 := by
  have h := sum_units_eq_one_add (fun a : K ↦ if hx : a ∉ punctures K then
    ι (F.traceFunction 1 (puncturedAffineLinePoint K (punctures K) a hx)) else 0)
  have h1 : (1 : K) ∈ punctures K := (mem_punctures_iff 1).mpr (Or.inr rfl)
  rw [dite_eq_right_of_eq_false (eq_false (not_not_intro h1)), zero_add] at h
  rw [filter_not_mem_punctures, ← h]
  rfl

/-- **Exact step decomposition.** A function on the full torus that agrees with the trace of `F`
away from `x = 1` sums to its value at the puncture plus the Weil trace sum over `Y`. -/
theorem sum_units_eq_puncture_add (ι : PadicAlgCl l →+* ℂ) (F : WeilSheaf K l (legendreBase K))
    (g : Kˣ → ℂ) (hg : ∀ y : Kˣ, (y : K) ≠ 1 → g y = torusTrace ι F y) :
    ∑ y : Kˣ, g y = g 1 +
      ∑ x ∈ Finset.univ.filter (· ∉ punctures K),
        if hx : x ∉ punctures K then
          ι (F.traceFunction 1 (puncturedAffineLinePoint K (punctures K) x hx)) else 0 := by
  have ht1 : torusTrace ι F 1 = 0 := by
    have h1 : (1 : K) ∈ punctures K := (mem_punctures_iff 1).mpr (Or.inr rfl)
    exact dite_eq_right_of_eq_false (eq_false (not_not_intro h1))
  rw [← sum_torusTrace, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Kˣ)),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Kˣ)), ht1, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun y hy ↦ hg y fun h ↦ ?_
  exact (Finset.mem_erase.mp hy).1 (Units.ext h)

/-- **Step error bridge.** Let `F` be a lisse sheaf on `Y = 𝔸¹ \ {0, 1}`, punctually pure of
weight `0`, with vanishing geometric coinvariants. For any function `g` on the full torus `Kˣ`
that agrees with the trace of `F` away from `x = 1`, the normalized full-torus sum is at most the
puncture term `|g(1)| / (q - 1)` plus `h¹_c(Y, F) √q / (q - 1)`. -/
theorem norm_torusMean_le (ι : PadicAlgCl l →+* ℂ) {F : WeilSheaf K l (legendreBase K)}
    (hF : F.IsLisse) (hcoinv : Subsingleton (F.geometricCoinvariants hF).carrier)
    (hw : F.IsPunctuallyPureOfWeight ι 0) (g : Kˣ → ℂ)
    (hg : ∀ y : Kˣ, (y : K) ≠ 1 → g y = torusTrace ι F y) :
    ‖(Fintype.card Kˣ : ℂ)⁻¹ * ∑ y : Kˣ, g y‖ ≤
      (‖g 1‖ + (Module.finrank (PadicAlgCl l) (F.compactlySupportedCohomology 1).carrier : ℝ) *
        Real.sqrt (Fintype.card K)) / (Fintype.card K - 1) := by
  have hb := norm_sum_puncturedAffineLine_le_finrank_h1 hF hcoinv hw
  rw [zero_add, Nat.card_eq_fintype_card, ← Real.sqrt_eq_rpow] at hb
  have hq1 : (1 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.one_lt_card
  have hcard : (Fintype.card Kˣ : ℝ) = Fintype.card K - 1 := by
    rw [Fintype.card_units, Nat.cast_sub Fintype.one_lt_card.le, Nat.cast_one]
  rw [sum_units_eq_puncture_add ι F g hg, norm_mul, norm_inv, Complex.norm_natCast, hcard,
    inv_mul_eq_div]
  exact div_le_div_of_nonneg_right ((norm_add_le _ _).trans (by linarith)) (by linarith)

end StepError

end Paley.Arithmetic.AppendixASheaf
