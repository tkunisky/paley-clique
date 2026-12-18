/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Toolkit.AdmissiblePaths
public import Paley.Arithmetic.LegendreSatoTateUnconditional
public import Paley.Arithmetic.MellinBoundUnconditional
public import Paley.Arithmetic.MellinRankBound
public import Paley.Mellin.PureMellinLaw
public import Paley.Spectral.WeakConvergence
public import Paley.Spectral.FirstSecondMoment
public import Paley.FreeProb.FiveFaceCliqueBridge
public import Paley.Higher.CliqueLimitBridge
import Mathlib.Tactic

/-!
# Finite-field bridges for Rows 6–23: the arithmetic input and what it gives

This module ties the arithmetic statements of the paper to the finite-field clique bridges.

* `ArithmeticOpenWordInput` bundles the three arithmetic theorems that remain open in Lean:
 `thm:neck` (`Spectral.NecklaceEstimateHyp`), `lem:marginal` (`Mellin.MellinMarginalStmt`)
 and `thm:open` (`OpenWordCancellationStmt`, uniform `O(C^L / √q)` cancellation of the
 full-torus normalized trace `AppendixAAdmissible.openPathNormTrace` on every
 `AdmissibleOpenPath`, over fields of characteristic `> 3`).
* From the bundle we derive `thm:weak`, `thm:pure`, `NecklaceAtTwo`, and the first and second
 moment bounds `c_* ≤ √3 / 2` and `c_* ≤ √(2/3)` (the latter two also using
 `RichProjectivitiesStmt`, which is not arithmetic in the sense above).
* Unconditionally, using the Sato–Tate bound of `LegendreSatoTateUnconditional`, we prove
 `thm:open` on every single ordinary insertion `[.ordinary d]` over prime fields:
 `|openPathNormTrace (ZMod p) [.ordinary d]| ≤ 2 d / √p`.
* From `lem:marginal` together with the unconditional Mellin bound of `MellinBoundUnconditional`
 we prove `thm:open` on every single Mellin insertion `[.mellin a b]` over prime fields.
 The four characters with `η ^ 4 = 1`, which `lem:marginal` excludes, are handled by the
 uniform bound `‖h(η)‖ ≤ 2` and contribute `O(1 / p)`.
* Rows 9 and 11: the frame realization hypotheses of `FiveFaceCliqueBridge`
 (`MomentBounds` and `CliqueFrameMatching` along each limiting clique sequence) are packaged
 as single propositions, and each yields the corresponding bound on `paleyCliqueConst`.

## What this module does not do

`CliqueFrameMatching`, `MomentBounds` and the fields of
`Higher.SignedChainBridge.FinalCliqueRealizationData` assert the existence of matrix frames and
positive states realizing the clique-frame traces.
They encode `lem:chart` and `thm:faces` (Sections 13–15 of the paper): the construction of the
dilation `Φ_p`, the clique-frame state `ρ_p(Y) = τ_p(F Φ_p(Y))`, and the passage to the limit.
None of their fields is a consequence of the three arithmetic statements alone without that
construction, so they stay as hypotheses here.
In particular the one-face measure `oneFaceMeasure` averages over a clique `S`, not over the
whole field, and its moments are not small: `integral_oneFaceMeasure_id_ge` shows its mean is
at least about `c`.
The ambient Chebyshev averages over the whole field are small, and that is what we prove.

The Mellin discharges of `Higher.NontrivialMellinBound` in Row 7 and the Row 12 bridge are
already in `Paley.FreeProb.QuartetUnconditionalMellin` and are not repeated here.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Rows6To23

open Filter Topology MeasureTheory
open Paley.Arithmetic.AppendixAAdmissible

/-! ## Section 1: the arithmetic input bundle -/

section ArithmeticInput

/-- Theorem 12.1 (`thm:open`) for the concrete full-torus realization:
there are constants `C > 0` and `C_Q ≥ 1` such that every admissible open path `w` (at least one
insertion, with the gap conditions of `lem:restricted`) has full-torus normalized trace at most
`C * C_Q ^ L / √q`, where `L = wordComplexity w`, over every finite field `K` with
`|K| ≡ 1 (mod 4)` and characteristic greater than `3`. -/
def OpenWordCancellationStmt : Prop :=
  ∃ C C_Q : ℝ, 0 < C ∧ 1 ≤ C_Q ∧
    ∀ (w : OpenPath), AdmissibleOpenPath w →
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (hq : Fintype.card K % 4 = 1),
      3 < ringChar K →
      |openPathNormTrace K hq w| ≤
        C * C_Q ^ (wordComplexity w) / Real.sqrt (Fintype.card K : ℝ)

/-- The three arithmetic theorems on which Rows 6–23 rest: `thm:neck`, `lem:marginal`, and
`thm:open`. -/
structure ArithmeticOpenWordInput : Prop where
  /-- Theorem 2.1 (`thm:neck`). -/
  neck : Spectral.NecklaceEstimateHyp
  /-- Lemma 8.1 (`lem:marginal`). -/
  marginal : Mellin.MellinMarginalStmt
  /-- Theorem 12.1 (`thm:open`). -/
  openWord : OpenWordCancellationStmt

/-- `thm:neck` at `a = 2` is the hypothesis `NecklaceAtTwo` used by the moment bounds. -/
theorem necklaceAtTwo_of_necklace (h : Spectral.NecklaceEstimateHyp) :
    Spectral.NecklaceAtTwo := by
  obtain ⟨C, hC, hbound⟩ := h 2
  refine ⟨C, hC, fun K _ _ _ hq B hB k hk Z hZ => ?_⟩
  have := hbound K hq B hB k hk Z hZ
  simpa using this

namespace ArithmeticOpenWordInput

variable (A : ArithmeticOpenWordInput)

include A in
/-- Theorem 1.2 (`thm:weak`) from the arithmetic input. -/
theorem weak :
    ∀ (a : ℕ) (ha : 1 ≤ a),
    ∀ (f : BoundedContinuousFunction ℝ ℝ) (ε : ℝ), 0 < ε →
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), P₀ ≤ p →
      let G := paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4)
      ∀ (I : Finset (ZMod p)), G.IsNIndepSet a I →
        let V := {v : ZMod p // v ∉ I ∧ ∀ u ∈ I, ¬ G.Adj v u}
        letI : DecidablePred (fun v : ZMod p => v ∉ I ∧ ∀ u ∈ I, ¬ G.Adj v u) :=
          Classical.decPred _
        letI : DecidableRel (indepLocalization G I).Adj := Classical.decRel _
        let M : Matrix V V ℝ :=
          ((2 : ℝ) ^ (a + 1) / Real.sqrt (p : ℝ)) • (indepLocalization G I).adjMatrix ℝ
        have hM : M.IsHermitian := by
          simp [M, Matrix.IsHermitian]
        have hd : (2 : ℝ) ≤ (2 : ℝ) ^ a :=
          le_self_pow₀ (by norm_num) (Nat.one_le_iff_ne_zero.mp ha)
        Nonempty V ∧
          |(Fintype.card V : ℝ)⁻¹ * ∑ i : Fin (Fintype.card V), f (hM.eigenvalues₀ i) -
            ∫ x in (-2 * Real.sqrt ((2 : ℝ) ^ a - 1))..(2 * Real.sqrt ((2 : ℝ) ^ a - 1)),
              f x * kestenMcKayDensity ((2 : ℝ) ^ a) hd x| < ε :=
  Spectral.weak_spectral_pseudorandomness_of_necklace A.neck

include A in
/-- Theorem 1.4 (`thm:pure`) from the arithmetic input. -/
theorem pure :
    ∀ (f : MvPolynomial (Fin 3) ℂ), ∃ C : ℝ, 0 < C ∧
      ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K]
        (hq : Fintype.card K % 4 = 1),
        let _ : Fintype (MulChar K ℂ) := Fintype.ofFinite _
        let _ : DecidableEq (MulChar K ℂ) := Classical.decEq _
        let adm : Finset (MulChar K ℂ) := Finset.univ.filter (fun η => η ^ 4 ≠ 1)
        adm.Nonempty →
        let χℂ : MulChar K ℂ := (quadraticChar K).ringHomComp (Int.castRingHom ℂ)
        ‖(adm.card : ℂ)⁻¹ *
          (∑ η ∈ adm,
            MvPolynomial.eval
              ![mellinAdjEig K hq η, mellinSignedSum K hq η,
                mellinSignedSum K hq (η * χℂ)] f) -
          ∫ x in (-1 : ℝ)..1,
            ((1 / (Real.pi * Real.sqrt (1 - x ^ 2)) : ℝ) : ℂ) *
              ∫ y in (-2 : ℝ)..2,
                ((Real.sqrt (4 - y ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
                  ∫ z in (-2 : ℝ)..2,
                    ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
                      MvPolynomial.eval ![(x : ℂ), (y : ℂ), (z : ℂ)] f‖ ≤
          C / Real.sqrt (Fintype.card K : ℝ) :=
  Mellin.pure_mellin_law_of_marginal A.marginal

include A in
/-- `NecklaceAtTwo` from the arithmetic input. -/
theorem necklaceAtTwo : Spectral.NecklaceAtTwo := necklaceAtTwo_of_necklace A.neck

include A in
/-- The first moment bound `c_* ≤ √3 / 2` (`thm:firstmoment`) from the arithmetic input and
the rich projectivities estimate. -/
theorem paleyCliqueConst_le_sqrt3_div_2 (hrich : Spectral.RichProjectivitiesStmt) :
    paleyCliqueConst ≤ ((Real.sqrt 3 / 2 : ℝ) : EReal) :=
  Spectral.paleyCliqueConst_le_sqrt3_div_2_of_rich_and_neck hrich A.necklaceAtTwo

include A in
/-- The second moment bound `c_* ≤ √(2/3)` (`thm:second`) from the arithmetic input and the
rich projectivities estimate. -/
theorem paleyCliqueConst_le_sqrt_two_thirds (hrich : Spectral.RichProjectivitiesStmt) :
    paleyCliqueConst ≤ ((Real.sqrt (2 / 3) : ℝ) : EReal) :=
  Spectral.paleyCliqueConst_le_sqrt_2_div_3_of_rich_and_neck hrich A.necklaceAtTwo

end ArithmeticOpenWordInput

end ArithmeticInput

/-! ## Section 2: unconditional `thm:open` on single ordinary insertions -/

section OrdinaryInsertion

open Polynomial.Chebyshev

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The full-torus vertex potential is the normalized Legendre trace `legendreV`. -/
theorem torusVertexV_eq_legendreV (hq : Fintype.card K % 4 = 1) (x : Kˣ) :
    torusVertexV K x = Arithmetic.LegendreSymPower.legendreV K (x : K) := by
  rw [torusVertexV, Quartet.quartetV, Fintype.sum_option,
    Arithmetic.LegendreSymPower.legendreV, one_div, div_eq_inv_mul]
  simp only [Spectral.projConfR_diag hq, zero_mul, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Spectral.projConfR_none_some hq, Spectral.projConfR_some_some hq,
    Spectral.projConfR_some_some hq, Spectral.projConfR_some_some hq,
    Basic.quadraticChar_sub_comm hq 0 z, Basic.quadraticChar_sub_comm hq 1 z,
    Basic.quadraticChar_sub_comm hq (x : K) z, sub_zero, one_mul, map_mul, map_mul,
    Int.cast_mul, Int.cast_mul]

/-- A sum over the torus `Kˣ` is the sum over the nonzero elements of `K`. -/
theorem sum_units_eq_sum_erase_zero (f : K → ℝ) :
    ∑ x : Kˣ, f (x : K) = ∑ a ∈ Finset.univ.erase (0 : K), f a := by
  refine Finset.sum_bij' (fun x _ => (x : K))
    (fun a ha => Units.mk0 a (Finset.ne_of_mem_erase ha)) ?_ ?_ ?_ ?_ ?_ <;> simp

/-- Exact trace of a single ordinary insertion: the torus average of `U_{d-1}(V / 2)`. -/
theorem openPathNormTrace_ordinary_eq (hq : Fintype.card K % 4 = 1) (d : ℕ) :
    openPathNormTrace K hq [.ordinary d] =
      (∑ x : Kˣ, (U ℝ ((d - 1 : ℕ) : ℤ)).eval
          (Arithmetic.LegendreSymPower.legendreV K (x : K) / 2)) /
        (Fintype.card Kˣ : ℝ) := by
  simp only [openPathNormTrace, evalOpenPath, evalOpenLetter, ordinaryOp, Matrix.mul_one,
    Matrix.trace_diagonal, torusVertexV_eq_legendreV hq]

/-- Unconditional `thm:open` for a single ordinary insertion over a prime field:
`|openPathNormTrace (ZMod p) [.ordinary d]| ≤ d (√p + 1) / (p - 1)` for `d ≥ 2`.
The proof is the Sato–Tate bound of `LegendreSatoTateUnconditional` on `a ≠ 0, 1` and the Hasse
bound at `a = 1`. -/
theorem abs_openPathNormTrace_ordinary_le_exact {p : ℕ} [Fact p.Prime]
    (hq : Fintype.card (ZMod p) % 4 = 1) {d : ℕ} (hd : 2 ≤ d) :
    |openPathNormTrace (ZMod p) hq [.ordinary d]| ≤
      (d : ℝ) * (Real.sqrt p + 1) / ((p : ℝ) - 1) := by
  have hp4 : p % 4 = 1 := by simpa [ZMod.card] using hq
  have hp5 : 5 ≤ p := by simpa only [ZMod.card] using Basic.card_ge_five_of_card_mod_four hq
  set k : ℕ := d - 1 with hk_def
  have hk : 1 ≤ k := by omega
  have hdk : ((k : ℝ) + 1) = d := by
    have : k + 1 = d := by omega
    exact_mod_cast this
  set f : ZMod p → ℝ := fun a =>
    (U ℝ (k : ℤ)).eval (Arithmetic.LegendreSymPower.legendreV (ZMod p) a / 2) with hf
  have hsum : ∑ x : (ZMod p)ˣ, f (x : ZMod p) =
      f 1 + ∑ a ∈ (Finset.univ.erase (0 : ZMod p)).erase 1, f a := by
    rw [sum_units_eq_sum_erase_zero, Finset.add_sum_erase]
    exact Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩
  have hST : |∑ a ∈ (Finset.univ.erase (0 : ZMod p)).erase 1, f a| ≤
      (k + 1 : ℝ) * Real.sqrt (p : ℝ) :=
    Arithmetic.LegendreSatoTate.norm_sum_legendreV_prime_le p hp4 k hk
  have hone : |f 1| ≤ (k + 1 : ℝ) := by
    have hV := torusVertexV_hasse_bound hp4 (1 : (ZMod p)ˣ)
    rw [torusVertexV_eq_legendreV hq, Units.val_one] at hV
    have h1 : |Arithmetic.LegendreSymPower.legendreV (ZMod p) 1 / 2| ≤ 1 := by
      rw [abs_div, abs_two]; linarith
    have := abs_chebyshev_U_eval_le k h1
    simpa [hf] using this
  have hcard : (Fintype.card (ZMod p)ˣ : ℝ) = (p : ℝ) - 1 := by
    rw [ZMod.card_units p, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    linarith
  rw [openPathNormTrace_ordinary_eq hq d, hcard]
  change |(∑ x : (ZMod p)ˣ, f (x : ZMod p)) / ((p : ℝ) - 1)| ≤ _
  rw [hsum, abs_div, abs_of_pos hp1, ← hdk]
  refine div_le_div_of_nonneg_right ?_ hp1.le
  calc |f 1 + ∑ a ∈ (Finset.univ.erase (0 : ZMod p)).erase 1, f a|
      ≤ |f 1| + |∑ a ∈ (Finset.univ.erase (0 : ZMod p)).erase 1, f a| := abs_add_le _ _
    _ ≤ (k + 1 : ℝ) + (k + 1 : ℝ) * Real.sqrt (p : ℝ) := add_le_add hone hST
    _ = ((k : ℝ) + 1) * (Real.sqrt p + 1) := by ring

/-- Unconditional `thm:open` for a single ordinary insertion over a prime field, in the form
`|openPathNormTrace (ZMod p) [.ordinary d]| ≤ 2 d / √p` for `d ≥ 2`. -/
theorem abs_openPathNormTrace_ordinary_le {p : ℕ} [Fact p.Prime]
    (hq : Fintype.card (ZMod p) % 4 = 1) {d : ℕ} (hd : 2 ≤ d) :
    |openPathNormTrace (ZMod p) hq [.ordinary d]| ≤ 2 * d / Real.sqrt p := by
  have hp5 : 5 ≤ p := by simpa only [ZMod.card] using Basic.card_ge_five_of_card_mod_four hq
  refine (abs_openPathNormTrace_ordinary_le_exact hq hd).trans ?_
  set s := Real.sqrt (p : ℝ) with hs_def
  have hs2 : s ^ 2 = p := Real.sq_sqrt (by positivity)
  have hp5' : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have hs_ge : 2 ≤ s := by nlinarith [Real.sqrt_nonneg (p : ℝ)]
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hspos : 0 < s := by linarith
  have hd0 : (0 : ℝ) ≤ d := by positivity
  rw [div_le_div_iff₀ hp1 hspos]
  nlinarith [mul_nonneg hd0 (mul_nonneg (by linarith : (0 : ℝ) ≤ s - 2)
    (by linarith : (0 : ℝ) ≤ s + 1))]

/-- `thm:open` on the single ordinary words, in the exact shape of `OpenWordCancellationStmt`
with `C = 2` and `C_Q = 2`, over every prime field. -/
theorem openWord_ordinary_unconditional {p : ℕ} [Fact p.Prime]
    (hq : Fintype.card (ZMod p) % 4 = 1) (d : ℕ)
    (hw : AdmissibleOpenPath [.ordinary d]) :
    |openPathNormTrace (ZMod p) hq [.ordinary d]| ≤
      2 * (2 : ℝ) ^ (wordComplexity [.ordinary d]) / Real.sqrt (Fintype.card (ZMod p) : ℝ) := by
  have hd : 2 ≤ d := hw.2.1
  have hL : wordComplexity [.ordinary d] = d := by
    simp [wordComplexity, OpenLetter.complexity]
  rw [hL, ZMod.card]
  refine (abs_openPathNormTrace_ordinary_le hq hd).trans ?_
  have hdpow : (d : ℝ) ≤ 2 ^ d := by exact_mod_cast (Nat.lt_two_pow_self).le
  exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

/-- Along any sequence of primes `p_k → ∞`, `p_k ≡ 1 (mod 4)`, the trace of a fixed single
ordinary insertion tends to `0`. -/
theorem tendsto_openPathNormTrace_ordinary {p : ℕ → ℕ} [∀ k, Fact (p k).Prime]
    (hq : ∀ k, Fintype.card (ZMod (p k)) % 4 = 1) (hp : Tendsto p atTop atTop)
    {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun k => openPathNormTrace (ZMod (p k)) (hq k) [.ordinary d]) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun k => Real.sqrt (p k : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hp)
  have hbound : Tendsto (fun k => 2 * (d : ℝ) / Real.sqrt (p k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt
  refine squeeze_zero_norm (fun k => ?_) hbound
  rw [Real.norm_eq_abs]
  exact abs_openPathNormTrace_ordinary_le (hq k) hd

end OrdinaryInsertion

/-! ## Section 3: `lem:marginal` gives `thm:open` on single Mellin insertions -/

section MellinInsertion

open Polynomial.Chebyshev

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Exact trace of a single Mellin insertion: the average of the multiplier over all
multiplicative characters, normalized by `|Kˣ|`. -/
theorem openPathNormTrace_mellin_eq (hq : Fintype.card K % 4 = 1) (a b : ℕ) :
    openPathNormTrace K hq [.mellin a b] =
      (∑ η ∈ (mulCharFintype K).elems, mellinMult K hq a b η) / (Fintype.card Kˣ : ℝ) := by
  have hdiag : ∀ x : Kˣ, mellinOp K hq a b x x =
      (Fintype.card Kˣ : ℝ)⁻¹ * ∑ η ∈ (mulCharFintype K).elems, mellinMult K hq a b η := by
    intro x
    have hx : ((x : K) / (x : K)) = 1 := div_self (Units.ne_zero x)
    simp only [mellinOp, Matrix.of_apply, hx, MulChar.map_one, mul_one]
    have : ((Fintype.card Kˣ : ℂ)⁻¹ *
        ∑ η ∈ (mulCharFintype K).elems, (mellinMult K hq a b η : ℂ)) =
        (((Fintype.card Kˣ : ℝ)⁻¹ *
          ∑ η ∈ (mulCharFintype K).elems, mellinMult K hq a b η : ℝ) : ℂ) := by
      push_cast; rfl
    exact (congrArg Complex.re this).trans (Complex.ofReal_re _)
  have hpos : (0 : ℝ) < Fintype.card Kˣ := Nat.cast_pos.mpr Fintype.card_pos
  simp only [openPathNormTrace, evalOpenPath, evalOpenLetter, Matrix.mul_one, Matrix.trace,
    Matrix.diag, hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- The signed Mellin coefficients are real. -/
theorem mellinSignedSum_eq_ofReal_re (hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) :
    Paley.mellinSignedSum K hq η = ((Paley.mellinSignedSum K hq η).re : ℂ) := by
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp (Arithmetic.mellinSignedSum_real_of_quad hq η)
  rw [hr, Complex.ofReal_re]

/-- Complex Chebyshev polynomials at real points are the real ones. -/
theorem chebyshevU_eval_ofReal (n : ℤ) (x : ℝ) :
    (U ℂ n).eval (x : ℂ) = (((U ℝ n).eval x : ℝ) : ℂ) := by
  rw [← map_U (algebraMap ℝ ℂ) n, Polynomial.eval_map]
  exact Polynomial.eval₂_at_apply (algebraMap ℝ ℂ) x

/-- The real multiplier `mellinMult` is the complex Chebyshev product of `lem:marginal` with
`j = 0`. -/
theorem ofReal_mellinMult (hq : Fintype.card K % 4 = 1) (a b : ℕ) (η : MulChar K ℂ) :
    ((mellinMult K hq a b η : ℝ) : ℂ) =
      (U ℂ (a : ℤ)).eval (Paley.mellinSignedSum K hq η / 2) *
        (U ℂ (b : ℤ)).eval (Paley.mellinSignedSum K hq
          (η * (quadraticChar K).ringHomComp (Int.castRingHom ℂ)) / 2) := by
  rw [mellinSignedSum_eq_ofReal_re hq η,
    mellinSignedSum_eq_ofReal_re hq (η * (quadraticChar K).ringHomComp (Int.castRingHom ℂ))]
  have h2 : ∀ r : ℝ, (r : ℂ) / 2 = ((r / 2 : ℝ) : ℂ) := fun r => by push_cast; ring
  rw [h2, h2, chebyshevU_eval_ofReal, chebyshevU_eval_ofReal, mellinMult]
  push_cast
  rfl

omit [Fintype K] [DecidableEq K] in
/-- A finset of multiplicative characters whose values on `Kˣ` are all `n`-th roots of unity has
at most `n` elements: a character is determined by its value at a generator of `Kˣ`. -/
theorem card_mulChar_le_of_pow_eq_one [Finite K] (s : Finset (MulChar K ℂ)) {n : ℕ} (hn : 0 < n)
    (h : ∀ η ∈ s, ∀ x : Kˣ, η (x : K) ^ n = 1) : s.card ≤ n := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hval : ∀ (η : MulChar K ℂ) (m : ℤ),
      η ((g ^ m : Kˣ) : K) = ((η.toUnitHom g ^ m : ℂˣ) : ℂ) := by
    intro η m
    rw [← map_zpow, MulChar.coe_toUnitHom]
  have hinj : Set.InjOn (fun η : MulChar K ℂ => η (g : K)) s := by
    intro η₁ _ η₂ _ heq
    refine MulChar.ext fun u => ?_
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
    rw [hval, hval]
    congr 2
    exact Units.ext (by simpa [MulChar.coe_toUnitHom] using heq)
  calc s.card ≤ (Polynomial.nthRootsFinset n (1 : ℂ)).card :=
        Finset.card_le_card_of_injOn _
          (fun η hη => (Polynomial.mem_nthRootsFinset hn 1).mpr (h η hη g)) hinj
    _ ≤ n := (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots n 1)

/-- There are at most `|Kˣ|` multiplicative characters. -/
theorem card_mulChar_le_card_units (s : Finset (MulChar K ℂ)) : s.card ≤ Fintype.card Kˣ := by
  refine card_mulChar_le_of_pow_eq_one s Fintype.card_pos fun η _ x => ?_
  rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, MulChar.map_one]

omit [Fintype K] [DecidableEq K] in
/-- There are at most four multiplicative characters with `η ^ 4 = 1`. -/
theorem card_mulChar_pow_four_le [Finite K] (s : Finset (MulChar K ℂ)) (h : ∀ η ∈ s, η ^ 4 = 1) :
    s.card ≤ 4 := by
  refine card_mulChar_le_of_pow_eq_one s (by norm_num) fun η hη x => ?_
  rw [← MulChar.pow_apply' η (by norm_num), h η hη, MulChar.one_apply_coe]

/-- The multiplier is bounded by `(a + 1) (b + 1)` whenever both Mellin coefficients satisfy the
uniform bound `‖h‖ ≤ 2`. -/
theorem abs_mellinMult_le (hq : Fintype.card K % 4 = 1) (a b : ℕ) (η : MulChar K ℂ)
    (h₀ : ‖Paley.mellinSignedSum K hq η‖ ≤ 2)
    (h₁ : ‖Paley.mellinSignedSum K hq
      (η * (quadraticChar K).ringHomComp (Int.castRingHom ℂ))‖ ≤ 2) :
    |mellinMult K hq a b η| ≤ ((a + 1 : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ) := by
  have hre : ∀ z : ℂ, ‖z‖ ≤ 2 → |z.re / 2| ≤ 1 := fun z hz => by
    rw [abs_div, abs_two, div_le_one (by norm_num)]
    exact (Complex.abs_re_le_norm z).trans hz
  rw [mellinMult, abs_mul]
  exact mul_le_mul (abs_chebyshev_U_eval_le a (hre _ h₀)) (abs_chebyshev_U_eval_le b (hre _ h₁))
    (abs_nonneg _) (by positivity)

/-- `lem:marginal`, together with the unconditional uniform Mellin bound
`‖h(η)‖ ≤ 2` (`MellinBoundUnconditional`), gives `thm:open` on every single Mellin insertion
`[.mellin a b]` with `a + b > 0` over every prime field `p ≡ 1 (mod 4)`.
The admissible characters `η ^ 4 ≠ 1` are controlled by `lem:marginal` at `j = 0`; the at most
four characters with `η ^ 4 = 1` contribute at most `4 (a + 1) (b + 1) / (p - 1)`. -/
theorem openWord_mellin_of_marginal (hM : Mellin.MellinMarginalStmt) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (hq : Fintype.card (ZMod p) % 4 = 1) (a b : ℕ), 0 < a + b →
        |openPathNormTrace (ZMod p) hq [.mellin a b]| ≤
          (C * ((a + 1 : ℝ) * (b + 1 : ℝ) * (1 + (a : ℝ) * (a + 2) + (b : ℝ) * (b + 2))) +
            4 * ((a + 1 : ℝ) * (b + 1 : ℝ))) / Real.sqrt p := by
  obtain ⟨C, hC, hmarg⟩ := hM
  refine ⟨C, hC, fun p _ hq a b hab => ?_⟩
  have hp4 : p % 4 = 1 := by simpa [ZMod.card] using hq
  have hp5 : 5 ≤ p := by simpa only [ZMod.card] using Basic.card_ge_five_of_card_mod_four hq
  let _ : Fintype (MulChar (ZMod p) ℂ) := Fintype.ofFinite _
  let _ : DecidableEq (MulChar (ZMod p) ℂ) := Classical.decEq _
  set χℂ : MulChar (ZMod p) ℂ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
    with hχ
  set adm : Finset (MulChar (ZMod p) ℂ) := Finset.univ.filter (fun η => η ^ 4 ≠ 1) with hadm
  set P : ℝ := (a + 1 : ℝ) * (b + 1 : ℝ) * (1 + (a : ℝ) * (a + 2) + (b : ℝ) * (b + 2))
    with hP
  set Q : ℝ := (a + 1 : ℝ) * (b + 1 : ℝ) with hQ
  set m : MulChar (ZMod p) ℂ → ℝ := mellinMult (ZMod p) hq a b with hm
  set s : ℝ := Real.sqrt (p : ℝ) with hs
  have hs2 : s ^ 2 = p := Real.sq_sqrt (by positivity)
  have hp5' : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have hs_ge : 2 ≤ s := by nlinarith [Real.sqrt_nonneg (p : ℝ)]
  have hspos : 0 < s := by linarith
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hcard : (Fintype.card (ZMod p)ˣ : ℝ) = (p : ℝ) - 1 := by
    rw [ZMod.card_units p, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have hPnn : 0 ≤ P := by positivity
  have hQnn : 0 ≤ Q := by positivity
  -- Split the full character sum into admissible and exceptional characters.
  have hsplit : ∑ η ∈ (mulCharFintype (ZMod p)).elems, m η =
      ∑ η ∈ adm, m η + ∑ η ∈ Finset.univ.filter (fun η => ¬ η ^ 4 ≠ 1), m η :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  -- Admissible characters: `lem:marginal` at `j = 0`.
  have hA : |∑ η ∈ adm, m η| ≤ ((p : ℝ) - 1) * (C * P / s) := by
    by_cases hne : adm.Nonempty
    · have h := hmarg (ZMod p) hq hne a b 0 (by omega)
      have hsum : (∑ η ∈ adm,
          (U ℂ (a : ℤ)).eval (Paley.mellinSignedSum (ZMod p) hq η / 2) *
            (U ℂ (b : ℤ)).eval (Paley.mellinSignedSum (ZMod p) hq (η * χℂ) / 2) *
            (jacobiPhase (ZMod p) hq η) ^ (0 : ℤ)) = ((∑ η ∈ adm, m η : ℝ) : ℂ) := by
        push_cast
        refine Finset.sum_congr rfl fun η _ => ?_
        rw [zpow_zero, mul_one, hm, ofReal_mellinMult]
      have hcpos : (0 : ℝ) < adm.card := Nat.cast_pos.mpr hne.card_pos
      have hcle : (adm.card : ℝ) ≤ (p : ℝ) - 1 := by
        rw [← hcard]; exact_mod_cast card_mulChar_le_card_units adm
      change ‖(adm.card : ℂ)⁻¹ * _‖ ≤ _ at h
      rw [hsum, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real,
        Real.norm_eq_abs, ZMod.card] at h
      simp only [Int.cast_zero, abs_zero, add_zero] at h
      rw [inv_mul_le_iff₀ hcpos] at h
      refine h.trans (mul_le_mul_of_nonneg_right hcle ?_)
      exact div_nonneg (mul_nonneg hC.le hPnn) hspos.le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, abs_zero]
      exact mul_nonneg hp1.le (div_nonneg (mul_nonneg hC.le hPnn) hspos.le)
  -- Exceptional characters: at most four, each bounded by `(a + 1) (b + 1)`.
  have hB : |∑ η ∈ Finset.univ.filter (fun η : MulChar (ZMod p) ℂ => ¬ η ^ 4 ≠ 1), m η| ≤
      4 * Q := by
    set E := Finset.univ.filter (fun η : MulChar (ZMod p) ℂ => ¬ η ^ 4 ≠ 1)
    have hE : E.card ≤ 4 := card_mulChar_pow_four_le E fun η hη => by
      simpa [E] using hη
    have hterm : ∀ η ∈ E, |m η| ≤ Q := fun η _ => by
      have := abs_mellinMult_le hq a b η
        (Arithmetic.MellinBound.norm_mellinSignedSum_le_two p hp4 η)
        (Arithmetic.MellinBound.norm_mellinSignedSum_le_two p hp4 (η * χℂ))
      simpa [hm, hQ] using this
    calc |∑ η ∈ E, m η| ≤ ∑ η ∈ E, |m η| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ E.card • Q := Finset.sum_le_card_nsmul _ _ _ hterm
      _ = (E.card : ℝ) * Q := nsmul_eq_mul _ _
      _ ≤ 4 * Q := mul_le_mul_of_nonneg_right (by exact_mod_cast hE) hQnn
  -- Assemble.
  rw [openPathNormTrace_mellin_eq hq a b, hcard]
  change |(∑ η ∈ (mulCharFintype (ZMod p)).elems, m η) / ((p : ℝ) - 1)| ≤ _
  rw [hsplit, abs_div, abs_of_pos hp1, div_le_iff₀ hp1]
  have hps : s ≤ (p : ℝ) - 1 := by nlinarith
  have hQs : 4 * Q ≤ ((p : ℝ) - 1) * (4 * Q / s) := by
    rw [mul_div_assoc', le_div_iff₀ hspos]
    nlinarith
  calc |∑ η ∈ adm, m η + ∑ η ∈ Finset.univ.filter (fun η => ¬ η ^ 4 ≠ 1), m η|
      ≤ |∑ η ∈ adm, m η| + |∑ η ∈ Finset.univ.filter (fun η => ¬ η ^ 4 ≠ 1), m η| :=
        abs_add_le _ _
    _ ≤ ((p : ℝ) - 1) * (C * P / s) + ((p : ℝ) - 1) * (4 * Q / s) := add_le_add hA (hB.trans hQs)
    _ = (C * P + 4 * Q) / s * ((p : ℝ) - 1) := by ring

end MellinInsertion

/-! ## Section 4: single insertions are consistent with the `thm:open` field -/

section SingleInsertion

private lemma natCast_le_two_pow (n : ℕ) : (n : ℝ) ≤ 2 ^ n := by
  exact_mod_cast (Nat.lt_two_pow_self).le

private lemma cube_le_eight_pow (n : ℕ) : ((n : ℝ)) ^ 3 ≤ 8 ^ n := by
  have h := pow_le_pow_left₀ (Nat.cast_nonneg n) (natCast_le_two_pow n) 3
  calc ((n : ℝ)) ^ 3 ≤ ((2 : ℝ) ^ n) ^ 3 := h
    _ = 8 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

/-- The polynomial weight of `lem:marginal` is at most `2 * 8 ^ L`, where `L` is the complexity
of the Mellin letter `E_{a,b}`. -/
theorem marginalWeight_le_eight_pow {a b : ℕ} (hab : 0 < a + b) :
    (a + 1 : ℝ) * (b + 1 : ℝ) * (1 + (a : ℝ) * (a + 2) + (b : ℝ) * (b + 2)) ≤
      2 * 8 ^ (OpenLetter.mellin a b).complexity := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hb : 0 < b := by omega
    have hL : (OpenLetter.mellin 0 b).complexity = b + 1 := by
      simp [OpenLetter.complexity, hb]
    rw [hL]
    have h := cube_le_eight_pow (b + 1)
    push_cast at h ⊢
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 8) (b + 1)]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have hL : (OpenLetter.mellin a 0).complexity = a + 1 := by
      simp [OpenLetter.complexity, ha]
    rw [hL]
    have h := cube_le_eight_pow (a + 1)
    push_cast at h ⊢
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 8) (a + 1)]
  have hL : (OpenLetter.mellin a b).complexity = (a + 1) + (b + 1) := by
    simp [OpenLetter.complexity, ha, hb]
  rw [hL]
  set u : ℝ := (a + 1 : ℝ)
  set v : ℝ := (b + 1 : ℝ)
  set U : ℝ := 2 ^ (a + 1)
  set V : ℝ := 2 ^ (b + 1)
  have hu1 : 1 ≤ u := by simp [u]
  have hv1 : 1 ≤ v := by simp [v]
  have huU : u ≤ U := by simpa [u, U] using natCast_le_two_pow (a + 1)
  have hvV : v ≤ V := by simpa [v, V] using natCast_le_two_pow (b + 1)
  have hU1 : 1 ≤ U := hu1.trans huU
  have hV1 : 1 ≤ V := hv1.trans hvV
  have h8 : (8 : ℝ) ^ ((a + 1) + (b + 1)) = U ^ 3 * V ^ 3 := by
    simp only [U, V]
    rw [← pow_mul, ← pow_mul, ← pow_add, show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul]
    ring_nf
  have hP : (a + 1 : ℝ) * (b + 1 : ℝ) * (1 + (a : ℝ) * (a + 2) + (b : ℝ) * (b + 2)) ≤
      u * v * (u ^ 2 + v ^ 2) := by
    simp only [u, v]; nlinarith
  have hmono : u * v * (u ^ 2 + v ^ 2) ≤ U * V * (U ^ 2 + V ^ 2) := by
    have h1 : u * v ≤ U * V := mul_le_mul huU hvV (by linarith) (by linarith)
    have h2 : u ^ 2 + v ^ 2 ≤ U ^ 2 + V ^ 2 := by nlinarith
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hfin : U * V * (U ^ 2 + V ^ 2) ≤ 2 * (U ^ 3 * V ^ 3) := by
    have hUV : U ^ 2 + V ^ 2 ≤ 2 * (U ^ 2 * V ^ 2) := by
      have : 1 ≤ U ^ 2 := one_le_pow₀ hU1
      have : 1 ≤ V ^ 2 := one_le_pow₀ hV1
      nlinarith
    have hpos : 0 ≤ U * V := by positivity
    calc U * V * (U ^ 2 + V ^ 2) ≤ U * V * (2 * (U ^ 2 * V ^ 2)) :=
          mul_le_mul_of_nonneg_left hUV hpos
      _ = 2 * (U ^ 3 * V ^ 3) := by ring
  rw [h8]
  exact hP.trans (hmono.trans hfin)

/-- Every single-insertion word satisfies the `thm:open` bound over prime fields, with
`C_Q = 8`, given `lem:marginal`: ordinary letters unconditionally (Sato–Tate), Mellin letters
from `lem:marginal` and the uniform Mellin bound.
This is the part of `OpenWordCancellationStmt` that is proved here, and shows the field is
consistent with everything available on one-letter words. -/
theorem singleInsertion_openWord_of_marginal (hM : Mellin.MellinMarginalStmt) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (s : OpenLetter), AdmissibleOpenPath [s] →
      ∀ (p : ℕ) [Fact p.Prime] (hq : Fintype.card (ZMod p) % 4 = 1),
        |openPathNormTrace (ZMod p) hq [s]| ≤
          C * 8 ^ (wordComplexity [s]) / Real.sqrt (Fintype.card (ZMod p) : ℝ) := by
  obtain ⟨C, hC, hmel⟩ := openWord_mellin_of_marginal hM
  refine ⟨2 * (C + 4), by linarith, fun s hw p _ hq => ?_⟩
  rw [ZMod.card]
  have hL : wordComplexity [s] = s.complexity := by simp [wordComplexity]
  rw [hL]
  have hsq : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
  rcases s with l | d | ⟨a, b⟩
  · obtain ⟨⟨x, hx, hins⟩, _⟩ := hw
    simp only [List.mem_singleton] at hx
    subst hx
    simp [OpenLetter.isInsertion] at hins
  · have hd : 2 ≤ d := hw.2.1
    refine (abs_openPathNormTrace_ordinary_le hq hd).trans
      (div_le_div_of_nonneg_right ?_ hsq)
    have h2 : (d : ℝ) ≤ 8 ^ d := by
      refine (natCast_le_two_pow d).trans ?_
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) d
    simp only [OpenLetter.complexity]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 8) d]
  · have hab : 0 < a + b := hw.2.1
    refine (hmel p hq a b hab).trans (div_le_div_of_nonneg_right ?_ hsq)
    have hP := marginalWeight_le_eight_pow hab
    have hQP : (a + 1 : ℝ) * (b + 1 : ℝ) ≤
        (a + 1 : ℝ) * (b + 1 : ℝ) * (1 + (a : ℝ) * (a + 2) + (b : ℝ) * (b + 2)) := by
      have h0 : 0 ≤ (a + 1 : ℝ) * (b + 1 : ℝ) := by positivity
      have h1 : 0 ≤ (a : ℝ) * (a + 2) + (b : ℝ) * (b + 2) := by positivity
      nlinarith
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 8) (OpenLetter.mellin a b).complexity]

end SingleInsertion

/-! ## Section 5: consequences of the `thm:open` field -/

section OpenWordConsequences

/-- Under `thm:open`, the full-torus trace of any fixed admissible open path tends to `0` along
every sequence of primes `p_k → ∞` with `p_k ≡ 1 (mod 4)`.
Primes `p ≡ 1 (mod 4)` have characteristic at least `5`, so the characteristic hypothesis of
`thm:open` holds. -/
theorem tendsto_openPathNormTrace_of_openWord (h : OpenWordCancellationStmt)
    {w : OpenPath} (hw : AdmissibleOpenPath w)
    {p : ℕ → ℕ} [∀ k, Fact (p k).Prime] (hq : ∀ k, Fintype.card (ZMod (p k)) % 4 = 1)
    (hp : Tendsto p atTop atTop) :
    Tendsto (fun k => openPathNormTrace (ZMod (p k)) (hq k) w) atTop (𝓝 0) := by
  obtain ⟨C, C_Q, _, _, hbound⟩ := h
  have hsqrt : Tendsto (fun k => Real.sqrt (p k : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hp)
  have hlim : Tendsto (fun k => C * C_Q ^ (wordComplexity w) / Real.sqrt (p k : ℝ))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hsqrt
  refine squeeze_zero_norm (fun k => ?_) hlim
  have hchar : 3 < ringChar (ZMod (p k)) := by
    rw [ZMod.ringChar_zmod_n]
    have := Basic.card_ge_five_of_card_mod_four (hq k)
    rw [ZMod.card] at this
    omega
  rw [Real.norm_eq_abs]
  simpa only [ZMod.card] using hbound w hw (ZMod (p k)) (hq k) hchar

end OpenWordConsequences

/-! ## Section 6: Rows 9 and 11 from frame realizations along limiting clique sequences -/

section Rows9And11

open Paley.FreeProb.FiveFaceCliqueBridge Paley.Tree Paley.Tree.Realization

/-- Row 11 (`0.63299`) frame realization: along every strictly increasing prime clique sequence
at ratio `0.63299` whose five-face laws converge weakly, there are matrix frames with the
logarithmic moment bounds of `lem:chart`/`thm:faces` (`MomentBounds`) that match the
clique-frame vertex, edge and marked-pair traces on the semicircle comparison space
(`CliqueFrameMatching`).
This is the content of `lem:chart` and `thm:faces` that `FiveFaceCliqueBridge` takes as input;
it is not a consequence of the arithmetic statements alone. -/
def Row11FrameRealization : Prop :=
  ∀ (seq : PrimeCliqueSeq) (ν : ProbabilityMeasure (Fin 5 → ℝ)),
    StrictMono seq.p →
    Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop
      (𝓝 (63299 / 100000)) →
    Tendsto seq.fiveFaceProb atTop (𝓝 ν) →
    ∃ (P : Type) (_ : AddCommGroup P) (_ : Module ℝ P) (F : MatrixFrames P) (l : Filter ℕ)
      (u : P) (L : P →ₗ[ℝ] (Realization.H semicircle →L[ℝ] Realization.H semicircle))
      (_ : TopologicalSpace.SeparableSpace (LinearMap.range L)) (β₀ β₁ : ℝ),
      F.MomentBounds l u L ∧ l ≤ atTop ∧ Tendsto seq.p atTop l ∧
      CliqueFrameMatching seq F L (Realization.Z semicircle) (Realization.Xlift semicircle)
        (Realization.B₀lift semicircle) Realization.semiweightB β₀ β₁

/-- Row 9 (`0.65785`) frame realization on the cubic comparison space; see
`Row11FrameRealization`. -/
def Row9FrameRealization : Prop :=
  ∀ (seq : PrimeCliqueSeq) (ν : ProbabilityMeasure (Fin 5 → ℝ)),
    StrictMono seq.p →
    Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop
      (𝓝 (65785 / 100000)) →
    Tendsto seq.fiveFaceProb atTop (𝓝 ν) →
    ∃ (P : Type) (_ : AddCommGroup P) (_ : Module ℝ P) (F : MatrixFrames P) (l : Filter ℕ)
      (u : P) (L : P →ₗ[ℝ] (Realization.H cubicLaw →L[ℝ] Realization.H cubicLaw))
      (_ : TopologicalSpace.SeparableSpace (LinearMap.range L)) (β₀ β₁ : ℝ),
      F.MomentBounds l u L ∧ l ≤ atTop ∧ Tendsto seq.p atTop l ∧
      CliqueFrameMatching seq F L (Realization.Z cubicLaw) (Realization.Xlift cubicLaw)
        (Realization.B₀lift cubicLaw) Realization.weightedB β₀ β₁

/-- Row 11: `c_* < 0.63299` from the frame realization.
Clique extraction, Prokhorov compactness, the face identities and the semicircle contradiction
are all unconditional; only `Row11FrameRealization` is assumed. -/
theorem paleyCliqueConst_lt_63299_of_frameRealization (h : Row11FrameRealization) :
    paleyCliqueConst < ((63299 / 100000 : ℝ) : EReal) := by
  by_contra! hle
  obtain ⟨seq, ν, hmono, _, hratio, hν, _⟩ :=
    Higher.SignedChainBridge.exists_weakLimit_primeCliqueSeq_of_le_paleyCliqueConst
      (by norm_num) hle
  obtain ⟨P, _, _, F, l, u, L, _, β₀, β₁, hM, hl, hp, hmatch⟩ := h seq ν hmono hratio hν
  exact row11_contradiction_of_weak_limit seq hν hratio hM hl hp hmatch

/-- Row 9: `c_* < 0.65785` from the frame realization on the cubic comparison space. -/
theorem paleyCliqueConst_lt_65785_of_frameRealization (h : Row9FrameRealization) :
    paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) := by
  by_contra! hle
  obtain ⟨seq, ν, hmono, _, hratio, hν, _⟩ :=
    Higher.SignedChainBridge.exists_weakLimit_primeCliqueSeq_of_le_paleyCliqueConst
      (by norm_num) hle
  obtain ⟨P, _, _, F, l, u, L, _, β₀, β₁, hM, hl, hp, hmatch⟩ := h seq ν hmono hratio hν
  exact row9_contradiction_of_weak_limit seq hν hratio hM hl hp hmatch

end Rows9And11

end Paley.FreeProb.Rows6To23
